module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.CayleyDegree
public import Papers.arxiv_2203_15496.CombinatorialLimits
public import Papers.arxiv_2203_15496.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Erdős–Rényi Random Graph Tree-Component Asymptotics (`arXiv:2203.15496`)

This module proves the random-graph asymptotics for `G_{n, ⌊λn⌋} = H^2_{n, ⌊λn⌋}` used in
Sections 4.2 and 4.4 of `arXiv:2203.15496`, completely unconditionally under standard Lean axioms
(combining `SimpleGraph.card_labeledTrees`, `SimpleGraph.IsTree.card_edgeFinset`, and
`CombinatorialLimits`):

- **Exact first and second factorial moments** of the number `treeCompCount H s` of isolated
  `s`-vertex tree components in `H ∈ erHypergraphs 2 n m`.
- **Law of large numbers via Chebyshev** (`treeCompCount_tendsto_in_prob`):
  `treeCompCount H s / n → treeCompDensity λ s` in probability.
- **Subcritical edge-in-bounded-tree exhaustion** (`erGraph_subcritical_edge_in_bounded_tree`):
  for `λ ∈ (0, 1/2)`, a uniformly random edge of `G_{n, ⌊λn⌋}` belongs w.h.p. to an isolated tree
  component of size at most `K(ε)`.
- **Supercritical linear cyclic excess** (`erGraph_supercritical_cyclic_excess`):
  for `λ > 1/2`, deleting all isolated tree components of size at most `K(λ)` leaves a union of
  connected components `(nonTreeVerts H K, nonTreeEdges H K)` with excess
  `|E_cyc| - |V_cyc| ≥ δ n` w.h.p.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

section TreeComponents

/-! ### Isolated tree components of a `2`-uniform hypergraph -/

/-- The `Finset` of `2`-element vertex subsets corresponding to the edges of a simple graph `T`
on a vertex subset `S : Finset (Fin n)`. -/
noncomputable def treeEdgeSet {n : ℕ} (S : Finset (Fin n)) (T : SimpleGraph S) :
    Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun e ↦ ∃ u v : S, T.Adj u v ∧ e = {u.1, v.1})
    (Classical.decPred _) (S.powersetCard 2)

/-- Membership characterization of `treeEdgeSet S T`. -/
theorem mem_treeEdgeSet_iff {n : ℕ} {S : Finset (Fin n)} {T : SimpleGraph S}
    {e : Finset (Fin n)} :
    e ∈ treeEdgeSet S T ↔ ∃ u v : S, T.Adj u v ∧ e = {u.1, v.1} := by
  dsimp only [treeEdgeSet]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨u, v, hadj, rfl⟩
    refine ⟨?_, ⟨u, v, hadj, rfl⟩⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (fun h ↦ hadj.ne (Subtype.ext h))⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact u.2
    · exact v.2

/-- Every edge of `treeEdgeSet S T` is a `2`-element subset of `S`. -/
theorem treeEdgeSet_subset_powersetCard {n : ℕ} (S : Finset (Fin n)) (T : SimpleGraph S) :
    treeEdgeSet S T ⊆ S.powersetCard 2 := by
  intro e he
  exact ((@Finset.mem_filter _ _ (Classical.decPred _)).mp he).1

/-- Every edge in `treeEdgeSet S T` is a subset of `S`. -/
theorem subset_of_mem_treeEdgeSet {n : ℕ} {S : Finset (Fin n)} {T : SimpleGraph S}
    {e : Finset (Fin n)} (he : e ∈ treeEdgeSet S T) : e ⊆ S :=
  (Finset.mem_powersetCard.mp (treeEdgeSet_subset_powersetCard S T he)).1

/-- Every edge in `treeEdgeSet S T` has cardinality `2`. -/
theorem card_eq_two_of_mem_treeEdgeSet {n : ℕ} {S : Finset (Fin n)} {T : SimpleGraph S}
    {e : Finset (Fin n)} (he : e ∈ treeEdgeSet S T) : e.card = 2 :=
  (Finset.mem_powersetCard.mp (treeEdgeSet_subset_powersetCard S T he)).2

/-- `treeEdgeSet S` is injective on simple graphs on `S`. -/
theorem treeEdgeSet_injective {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (treeEdgeSet S) := by
  intro T₁ T₂ h
  ext u v
  have hiff : ∀ T : SimpleGraph S, T.Adj u v ↔ {u.1, v.1} ∈ treeEdgeSet S T := by
    intro T
    rw [mem_treeEdgeSet_iff]
    constructor
    · intro hadj; exact ⟨u, v, hadj, rfl⟩
    · rintro ⟨a, b, hadj, heq⟩
      have hmem1 : u.1 ∈ ({a.1, b.1} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u.1 {v.1}
      have hmem2 : v.1 ∈ ({a.1, b.1} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_uv : u ≠ v := by
        intro huv
        subst huv
        have hc := Finset.card_pair (fun hab ↦ hadj.ne (Subtype.ext hab))
        rw [← heq] at hc
        simp at hc
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exfalso; exact hne_uv (Subtype.ext (h1.trans h2.symm))
      · rwa [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2]; exact hadj.symm
      · exfalso; exact hne_uv (Subtype.ext (h1.trans h2.symm))
  rw [hiff T₁, hiff T₂, h]

/-- Cardinality of `treeEdgeSet S T` equals `S.card - 1` when `T` is a tree. -/
theorem card_treeEdgeSet_of_isTree {n : ℕ} {S : Finset (Fin n)} {T : SimpleGraph S}
    (hT : T.IsTree) : (treeEdgeSet S T).card = S.card - 1 := by
  classical
  let f : Sym2 S → Finset (Fin n) :=
    Sym2.lift ⟨fun u v ↦ {u.1, v.1}, fun _ _ ↦ Finset.pair_comm _ _⟩
  have hbij : (treeEdgeSet S T).card = T.edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ ↦ f e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact mem_treeEdgeSet_iff.mpr ⟨u, v, he, rfl⟩
    · intro e₁ h1 e₂ h2 heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1 h2
          dsimp only [f] at heq
          rw [Sym2.lift_mk, Sym2.lift_mk] at heq
          dsimp only at heq
          have h1u : u₁.1 ∈ ({u₂.1, v₂.1} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_self u₁.1 {v₁.1}
          have h1v : v₁.1 ∈ ({u₂.1, v₂.1} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁.1)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1u h1v
          rcases h1u with hu | hu <;> rcases h1v with hv | hv
          · exfalso; exact h1.ne (Subtype.ext (hu.trans hv.symm))
          · rw [Subtype.ext hu, Subtype.ext hv]
          · rw [Subtype.ext hu, Subtype.ext hv, Sym2.eq_swap]
          · exfalso; exact h1.ne (Subtype.ext (hu.trans hv.symm))
    · intro e he
      obtain ⟨u, v, hadj, rfl⟩ := mem_treeEdgeSet_iff.mp he
      exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  have hcard := hT.card_edgeFinset
  rw [Fintype.card_coe] at hcard
  omega

/-- `S` with tree `T` is an **isolated tree component** of the `2`-uniform hypergraph `H`. -/
@[expose] def IsIsoTreeComp {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (S : Finset (Fin n))
    (T : SimpleGraph S) : Prop :=
  T.IsTree ∧ treeEdgeSet S T ⊆ H.edges ∧
    ∀ e ∈ H.edges, (e ∩ S).Nonempty → e ∈ treeEdgeSet S T

/-- Two isolated tree components of `H` either have disjoint vertex sets or are identical. -/
theorem isIsoTreeComp_disjoint_or_eq {n : ℕ} {H : TauCeti.UniformHypergraph 2 (Fin n)}
    {S₁ S₂ : Finset (Fin n)} {T₁ : SimpleGraph S₁} {T₂ : SimpleGraph S₂}
    (h1 : IsIsoTreeComp H S₁ T₁) (h2 : IsIsoTreeComp H S₂ T₂) :
    Disjoint S₁ S₂ ∨ S₁ = S₂ := by
  classical
  by_cases hdisj : Disjoint S₁ S₂
  · exact Or.inl hdisj
  · right
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨v₀, hv₀1, hv₀2⟩ := hdisj
    have hsub : ∀ {A B : Finset (Fin n)} {TA : SimpleGraph A} {TB : SimpleGraph B},
        IsIsoTreeComp H A TA → IsIsoTreeComp H B TB → ∀ v ∈ A, v ∈ B → A ⊆ B := by
      intro A B TA TB hA hB v hvA hvB w hwA
      obtain ⟨p⟩ := hA.1.connected ⟨v, hvA⟩ ⟨w, hwA⟩
      have hwalk : ∀ {a b : A} (q : TA.Walk a b), a.1 ∈ B → b.1 ∈ B := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hadj _ ih =>
          intro hxB
          apply ih
          have he_mem : ({x.1, y.1} : Finset (Fin n)) ∈ treeEdgeSet A TA :=
            mem_treeEdgeSet_iff.mpr ⟨x, y, hadj, rfl⟩
          have he_H : ({x.1, y.1} : Finset (Fin n)) ∈ H.edges := hA.2.1 he_mem
          have he_inter : (({x.1, y.1} : Finset (Fin n)) ∩ B).Nonempty :=
            ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxB⟩⟩
          have he_B : ({x.1, y.1} : Finset (Fin n)) ∈ treeEdgeSet B TB := hB.2.2 _ he_H he_inter
          exact subset_of_mem_treeEdgeSet he_B
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hwalk p hvB
    exact Finset.Subset.antisymm (hsub h1 h2 v₀ hv₀1 hv₀2) (hsub h2 h1 v₀ hv₀2 hv₀1)

/-- The tree structure on an isolated tree component vertex set `S` is unique. -/
theorem isIsoTreeComp_unique_tree {n : ℕ} {H : TauCeti.UniformHypergraph 2 (Fin n)}
    {S : Finset (Fin n)} {T₁ T₂ : SimpleGraph S}
    (h1 : IsIsoTreeComp H S T₁) (h2 : IsIsoTreeComp H S T₂) : T₁ = T₂ := by
  apply treeEdgeSet_injective S
  ext e
  constructor
  · intro he
    have heH : e ∈ H.edges := h1.2.1 he
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet he]; omega)
    obtain ⟨v, hv⟩ := he_ne
    have hvS : v ∈ S := subset_of_mem_treeEdgeSet he hv
    exact h2.2.2 e heH ⟨v, Finset.mem_inter.mpr ⟨hv, hvS⟩⟩
  · intro he
    have heH : e ∈ H.edges := h2.2.1 he
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet he]; omega)
    obtain ⟨v, hv⟩ := he_ne
    have hvS : v ∈ S := subset_of_mem_treeEdgeSet he hv
    exact h1.2.2 e heH ⟨v, Finset.mem_inter.mpr ⟨hv, hvS⟩⟩

/-- Distinct isolated tree components have disjoint edge sets. -/
theorem isIsoTreeComp_edge_disjoint {n : ℕ} {H : TauCeti.UniformHypergraph 2 (Fin n)}
    {S₁ S₂ : Finset (Fin n)} {T₁ : SimpleGraph S₁} {T₂ : SimpleGraph S₂}
    (h1 : IsIsoTreeComp H S₁ T₁) (h2 : IsIsoTreeComp H S₂ T₂) (hne : S₁ ≠ S₂) :
    Disjoint (treeEdgeSet S₁ T₁) (treeEdgeSet S₂ T₂) := by
  have hdisjS : Disjoint S₁ S₂ := (isIsoTreeComp_disjoint_or_eq h1 h2).resolve_right hne
  rw [Finset.disjoint_left]
  intro e he1 he2
  have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet he1]; omega)
  obtain ⟨v, hv⟩ := he_ne
  exact Finset.disjoint_left.mp hdisjS (subset_of_mem_treeEdgeSet he1 hv)
    (subset_of_mem_treeEdgeSet he2 hv)

/-- The `Finset` of `s`-element vertex sets forming isolated tree components of `H`. -/
noncomputable def isoTreeComps {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (s : ℕ) :
    Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun S ↦ ∃ T : SimpleGraph S, IsIsoTreeComp H S T)
    (Classical.decPred _) ((Finset.univ : Finset (Fin n)).powersetCard s)

/-- Number of isolated `s`-vertex tree components of `H`. -/
noncomputable def treeCompCount {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (s : ℕ) : ℕ :=
  (isoTreeComps H s).card

theorem mem_isoTreeComps_iff {n : ℕ} {H : TauCeti.UniformHypergraph 2 (Fin n)} {s : ℕ}
    {S : Finset (Fin n)} :
    S ∈ isoTreeComps H s ↔ S.card = s ∧ ∃ T : SimpleGraph S, IsIsoTreeComp H S T := by
  dsimp only [isoTreeComps]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard]
  simp

theorem treeCompCount_eq_card {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (s : ℕ) :
    treeCompCount H s = (isoTreeComps H s).card := by
  rfl

/-! ### Exact first and second factorial moments of `treeCompCount` -/

/-- Exact count of `H ∈ erHypergraphs 2 n m` having `(S, T)` as an isolated tree component:
`((n - s).choose 2).choose (m - (s - 1))`. -/
private lemma card_erHypergraphs_with_isoTree {n m s : ℕ} {S : Finset (Fin n)}
    (hScard : S.card = s) {T : SimpleGraph S} (hT : T.IsTree) (hm : s - 1 ≤ m) :
    (@Finset.filter _ (fun H ↦ IsIsoTreeComp H S T) (Classical.decPred _)
      (erHypergraphs 2 n m)).card = ((n - s).choose 2).choose (m - (s - 1)) := by
  classical
  have hTcard : (treeEdgeSet S T).card = s - 1 := by
    rw [card_treeEdgeSet_of_isTree hT, hScard]
  let P_out : Finset (Finset (Finset (Fin n))) :=
    ((Sᶜ : Finset (Fin n)).powersetCard 2).powersetCard (m - (s - 1))
  have hP_card : P_out.card = ((n - s).choose 2).choose (m - (s - 1)) := by
    dsimp only [P_out]
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      hScard]
  rw [← hP_card]
  refine Finset.card_bij
    (fun H _ ↦ H.edges \ treeEdgeSet S T)
    (fun H hH ↦ ?_)
    (fun H₁ h1 H₂ h2 heq ↦ ?_)
    (fun E_out hE_out ↦ ?_)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hH
    have hcardH : H.edges.card = m := mem_erHypergraphs_iff.mp hH.1
    have hiso := hH.2
    rw [Finset.mem_powersetCard]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff] at he
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv ↦ ?_, H.edge_card e he.1⟩
      rw [Finset.mem_compl]
      intro hvS
      exact he.2 (hiso.2.2 e he.1 ⟨v, Finset.mem_inter.mpr ⟨hv, hvS⟩⟩)
    · rw [Finset.card_sdiff_of_subset hiso.2.1, hcardH, hTcard]
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at h1 h2
    have he1 : H₁.edges = (H₁.edges \ treeEdgeSet S T) ∪ treeEdgeSet S T :=
      (Finset.sdiff_union_of_subset h1.2.2.1).symm
    have he2 : H₂.edges = (H₂.edges \ treeEdgeSet S T) ∪ treeEdgeSet S T :=
      (Finset.sdiff_union_of_subset h2.2.2.1).symm
    have hedges : H₁.edges = H₂.edges :=
      he1.trans ((congrArg (· ∪ treeEdgeSet S T) heq).trans he2.symm)
    cases H₁; cases H₂
    simp only at hedges
    congr 1
  · rw [Finset.mem_powersetCard] at hE_out
    have hdisj : Disjoint E_out (treeEdgeSet S T) := by
      rw [Finset.disjoint_left]
      intro e he_out he_T
      have he_sub_c : e ⊆ Sᶜ := (Finset.mem_powersetCard.mp (hE_out.1 he_out)).1
      have he_sub_S : e ⊆ S := subset_of_mem_treeEdgeSet he_T
      have he_ne : e.Nonempty :=
        Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet he_T]; omega)
      obtain ⟨v, hv⟩ := he_ne
      exact Finset.mem_compl.mp (he_sub_c hv) (he_sub_S hv)
    let H : TauCeti.UniformHypergraph 2 (Fin n) :=
      ⟨E_out ∪ treeEdgeSet S T, fun e he ↦ by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (Finset.mem_powersetCard.mp (hE_out.1 h1)).2
        · exact card_eq_two_of_mem_treeEdgeSet h2⟩
    refine ⟨H, ?_, ?_⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_erHypergraphs_iff]
      refine ⟨?_, ⟨hT, Finset.subset_union_right, fun e he hne ↦ ?_⟩⟩
      · dsimp only [H]
        rw [Finset.card_union_of_disjoint hdisj, hE_out.2, hTcard]
        omega
      · dsimp only [H] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exfalso
          obtain ⟨v, hv⟩ := hne
          rw [Finset.mem_inter] at hv
          exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp (hE_out.1 h1)).1 hv.1) hv.2
        · exact h2
    · dsimp only [H]
      exact Finset.union_sdiff_cancel_right hdisj

/-- Exact count of `H ∈ erHypergraphs 2 n m` having two disjoint isolated tree components
`(S₁, T₁)` and `(S₂, T₂)` of size `s`: `((n - 2 * s).choose 2).choose (m - 2 * (s - 1))`. -/
private lemma card_erHypergraphs_with_two_isoTrees {n m s : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS1 : S₁.card = s) (hS2 : S₂.card = s) (hdisjS : Disjoint S₁ S₂)
    {T₁ : SimpleGraph S₁} {T₂ : SimpleGraph S₂} (hT1 : T₁.IsTree) (hT2 : T₂.IsTree)
    (hm : 2 * (s - 1) ≤ m) :
    (@Finset.filter _ (fun H ↦ IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂)
      (Classical.decPred _) (erHypergraphs 2 n m)).card =
      ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
  classical
  have hT1c : (treeEdgeSet S₁ T₁).card = s - 1 := by rw [card_treeEdgeSet_of_isTree hT1, hS1]
  have hT2c : (treeEdgeSet S₂ T₂).card = s - 1 := by rw [card_treeEdgeSet_of_isTree hT2, hS2]
  have hdisjE : Disjoint (treeEdgeSet S₁ T₁) (treeEdgeSet S₂ T₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have he_ne : e.Nonempty :=
      Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet he1]; omega)
    obtain ⟨v, hv⟩ := he_ne
    exact Finset.disjoint_left.mp hdisjS (subset_of_mem_treeEdgeSet he1 hv)
      (subset_of_mem_treeEdgeSet he2 hv)
  let E_in := treeEdgeSet S₁ T₁ ∪ treeEdgeSet S₂ T₂
  have hEin_card : E_in.card = 2 * (s - 1) := by
    dsimp only [E_in]
    rw [Finset.card_union_of_disjoint hdisjE, hT1c, hT2c]; omega
  let P_out : Finset (Finset (Finset (Fin n))) :=
    (((S₁ ∪ S₂)ᶜ : Finset (Fin n)).powersetCard 2).powersetCard (m - 2 * (s - 1))
  have hP_card : P_out.card = ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
    dsimp only [P_out]
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisjS, hS1, hS2, show s + s = 2 * s by omega]
  rw [← hP_card]
  refine Finset.card_bij
    (fun H _ ↦ H.edges \ E_in)
    (fun H hH ↦ ?_)
    (fun H₁ h1 H₂ h2 heq ↦ ?_)
    (fun E_out hE_out ↦ ?_)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hH
    have hcardH : H.edges.card = m := mem_erHypergraphs_iff.mp hH.1
    have ⟨hiso1, hiso2⟩ := hH.2
    have hsub_in : E_in ⊆ H.edges := Finset.union_subset hiso1.2.1 hiso2.2.1
    rw [Finset.mem_powersetCard]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff] at he
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv ↦ ?_, H.edge_card e he.1⟩
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hv1 | hv2)
      · exact he.2 (Finset.mem_union_left _ (hiso1.2.2 e he.1 ⟨v, Finset.mem_inter.mpr ⟨hv, hv1⟩⟩))
      · exact he.2 (Finset.mem_union_right _ (hiso2.2.2 e he.1 ⟨v, Finset.mem_inter.mpr ⟨hv, hv2⟩⟩))
    · rw [Finset.card_sdiff_of_subset hsub_in, hcardH, hEin_card]
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at h1 h2
    have hsub1 : E_in ⊆ H₁.edges := Finset.union_subset h1.2.1.2.1 h1.2.2.2.1
    have hsub2 : E_in ⊆ H₂.edges := Finset.union_subset h2.2.1.2.1 h2.2.2.2.1
    have he1 : H₁.edges = (H₁.edges \ E_in) ∪ E_in := (Finset.sdiff_union_of_subset hsub1).symm
    have he2 : H₂.edges = (H₂.edges \ E_in) ∪ E_in := (Finset.sdiff_union_of_subset hsub2).symm
    have hedges : H₁.edges = H₂.edges := he1.trans ((congrArg (· ∪ E_in) heq).trans he2.symm)
    cases H₁; cases H₂
    simp only at hedges
    congr 1
  · rw [Finset.mem_powersetCard] at hE_out
    have hdisj_out : Disjoint E_out E_in := by
      rw [Finset.disjoint_left]
      intro e he_out he_in
      have he_sub_c : e ⊆ (S₁ ∪ S₂)ᶜ := (Finset.mem_powersetCard.mp (hE_out.1 he_out)).1
      rcases Finset.mem_union.mp he_in with h1 | h2
      · have he_ne : e.Nonempty :=
          Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet h1]; omega)
        obtain ⟨v, hv⟩ := he_ne
        exact Finset.mem_compl.mp (he_sub_c hv)
          (Finset.mem_union_left _ (subset_of_mem_treeEdgeSet h1 hv))
      · have he_ne : e.Nonempty :=
          Finset.card_pos.mp (by rw [card_eq_two_of_mem_treeEdgeSet h2]; omega)
        obtain ⟨v, hv⟩ := he_ne
        exact Finset.mem_compl.mp (he_sub_c hv)
          (Finset.mem_union_right _ (subset_of_mem_treeEdgeSet h2 hv))
    let H : TauCeti.UniformHypergraph 2 (Fin n) :=
      ⟨E_out ∪ E_in, fun e he ↦ by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (Finset.mem_powersetCard.mp (hE_out.1 h1)).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact card_eq_two_of_mem_treeEdgeSet h2a
          · exact card_eq_two_of_mem_treeEdgeSet h2b⟩
    refine ⟨H, ?_, ?_⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_erHypergraphs_iff]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [H]
        rw [Finset.card_union_of_disjoint hdisj_out, hE_out.2, hEin_card]; omega
      · refine ⟨hT1, Finset.subset_union_left.trans Finset.subset_union_right, fun e he hne ↦ ?_⟩
        dsimp only [H] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exfalso
          obtain ⟨v, hv⟩ := hne; rw [Finset.mem_inter] at hv
          exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp (hE_out.1 h1)).1 hv.1)
            (Finset.mem_union_left _ hv.2)
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact h2a
          · exfalso
            obtain ⟨v, hv⟩ := hne; rw [Finset.mem_inter] at hv
            exact Finset.disjoint_left.mp hdisjS hv.2 (subset_of_mem_treeEdgeSet h2b hv.1)
      · refine ⟨hT2, Finset.subset_union_right.trans Finset.subset_union_right, fun e he hne ↦ ?_⟩
        dsimp only [H] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exfalso
          obtain ⟨v, hv⟩ := hne; rw [Finset.mem_inter] at hv
          exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp (hE_out.1 h1)).1 hv.1)
            (Finset.mem_union_right _ hv.2)
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exfalso
            obtain ⟨v, hv⟩ := hne; rw [Finset.mem_inter] at hv
            exact Finset.disjoint_left.mp hdisjS (subset_of_mem_treeEdgeSet h2a hv.1) hv.2
          · exact h2b
    · dsimp only [H]
      exact Finset.union_sdiff_cancel_right hdisj_out

/-- **Exact first moment** of `treeCompCount H s` over `erHypergraphs 2 n m`. -/
theorem sum_treeCompCount {n m s : ℕ} (hs : 1 ≤ s) (hm : s - 1 ≤ m) :
    ∑ H ∈ erHypergraphs 2 n m, treeCompCount H s =
      n.choose s * s ^ (s - 2) * ((n - s).choose 2).choose (m - (s - 1)) := by
  classical
  have h1 : ∀ H ∈ erHypergraphs 2 n m,
      treeCompCount H s = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ T ∈ SimpleGraph.labeledTrees S, if IsIsoTreeComp H S T then 1 else 0 := by
    intro H _
    rw [treeCompCount_eq_card]
    dsimp only [isoTreeComps]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hex : ∃ T : SimpleGraph S, IsIsoTreeComp H S T
    · obtain ⟨T₀, hT₀⟩ := hex
      have hT₀_mem : T₀ ∈ SimpleGraph.labeledTrees S := SimpleGraph.mem_labeledTrees.mpr hT₀.1
      have huniq : ∀ T ∈ SimpleGraph.labeledTrees S, IsIsoTreeComp H S T ↔ T = T₀ := fun T _ ↦
        ⟨fun hT ↦ isIsoTreeComp_unique_tree hT hT₀, fun h ↦ h ▸ hT₀⟩
      have hsum_eq : (∑ T ∈ SimpleGraph.labeledTrees S, if IsIsoTreeComp H S T then 1 else 0) =
          ∑ T ∈ SimpleGraph.labeledTrees S, if T = T₀ then 1 else 0 :=
        Finset.sum_congr rfl fun T hT ↦ by simp only [huniq T hT]
      rw [hsum_eq, Finset.sum_ite_eq' _ T₀, ite_eq_left hT₀_mem, ite_eq_left ⟨T₀, hT₀⟩]
    · have hzero : ∀ T ∈ SimpleGraph.labeledTrees S, ¬ IsIsoTreeComp H S T := fun T _ hT ↦
        hex ⟨T, hT⟩
      rw [ite_eq_right (fun h ↦ False.elim (hex h))]
      symm
      exact Finset.sum_eq_zero fun T hT ↦ ite_eq_right (fun h ↦ False.elim (hzero T hT h))
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (∑ H ∈ erHypergraphs 2 n m,
        ∑ T ∈ SimpleGraph.labeledTrees S, if IsIsoTreeComp H S T then 1 else 0) =
      s ^ (s - 2) * ((n - s).choose 2).choose (m - (s - 1)) := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_comm]
    have hterm : ∀ T ∈ SimpleGraph.labeledTrees S,
        (∑ H ∈ erHypergraphs 2 n m, if IsIsoTreeComp H S T then 1 else 0) =
        ((n - s).choose 2).choose (m - (s - 1)) := by
      intro T hT
      have hT_tree : T.IsTree := SimpleGraph.mem_labeledTrees.mp hT
      rw [← Finset.card_filter]
      have hcongr : (erHypergraphs 2 n m).filter (fun H ↦ IsIsoTreeComp H S T) =
          @Finset.filter _ (fun H ↦ IsIsoTreeComp H S T) (Classical.decPred _)
            (erHypergraphs 2 n m) := by ext H; simp
      rw [hcongr]
      exact card_erHypergraphs_with_isoTree hScard hT_tree hm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hcard_trees : (SimpleGraph.labeledTrees S).card = s ^ (s - 2) := by
      have hcardS : 1 ≤ Fintype.card S := by rw [Fintype.card_coe, hScard]; exact hs
      have hc := SimpleGraph.card_labeledTrees S hcardS
      rwa [Fintype.card_coe, hScard] at hc
    rw [hcard_trees]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- **Exact second factorial moment** of `treeCompCount H s` over `erHypergraphs 2 n m`. -/
theorem sum_treeCompCount_factorial_two {n m s : ℕ} (hs : 1 ≤ s) (hm : 2 * (s - 1) ≤ m) :
    ∑ H ∈ erHypergraphs 2 n m, treeCompCount H s * (treeCompCount H s - 1) =
      n.choose s * (n - s).choose s * s ^ (s - 2) * s ^ (s - 2) *
        ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
  classical
  have h1 : ∀ H ∈ erHypergraphs 2 n m,
      treeCompCount H s * (treeCompCount H s - 1) =
        ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ S₂ ∈ (S₁ᶜ : Finset (Fin n)).powersetCard s,
            ∑ T₁ ∈ SimpleGraph.labeledTrees S₁,
              ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
                if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0 := by
    intro H _
    have hoff : treeCompCount H s * (treeCompCount H s - 1) = (isoTreeComps H s).offDiag.card := by
      rw [treeCompCount_eq_card, Finset.offDiag_card]
      have hsq : (isoTreeComps H s).card * (isoTreeComps H s).card - (isoTreeComps H s).card =
          (isoTreeComps H s).card * ((isoTreeComps H s).card - 1) := by
        cases (isoTreeComps H s).card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      exact hsq.symm
    rw [hoff]
    let P_pairs := (Finset.univ : Finset (Fin n)).powersetCard s |>.biUnion fun S₁ ↦
      ((S₁ᶜ : Finset (Fin n)).powersetCard s).image fun S₂ ↦ (S₁, S₂)
    have hoff_eq : (isoTreeComps H s).offDiag.card =
        ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ S₂ ∈ (S₁ᶜ : Finset (Fin n)).powersetCard s,
            if S₁ ∈ isoTreeComps H s ∧ S₂ ∈ isoTreeComps H s then 1 else 0 := by
      have hcard_f : (isoTreeComps H s).offDiag =
          P_pairs.filter (fun p ↦ p.1 ∈ isoTreeComps H s ∧ p.2 ∈ isoTreeComps H s) := by
        ext ⟨S₁, S₂⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter, P_pairs, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hne⟩
          obtain ⟨hS1, T₁, hT1⟩ := mem_isoTreeComps_iff.mp h1
          obtain ⟨hS2, T₂, hT2⟩ := mem_isoTreeComps_iff.mp h2
          have hdisj : Disjoint S₁ S₂ := (isIsoTreeComp_disjoint_or_eq hT1 hT2).resolve_right hne
          exact ⟨⟨S₁, hS1, S₂, ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj, hS2⟩,
            ⟨rfl, rfl⟩⟩, h1, h2⟩
        · rintro ⟨⟨S₁', hS1', S₂', ⟨hsub2, _⟩, rfl, rfl⟩, h1, h2⟩
          refine ⟨h1, h2, fun heq ↦ ?_⟩
          subst heq
          have hne : S₁'.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hne
          exact Finset.mem_compl.mp (hsub2 hv) hv
      rw [hcard_f, Finset.card_filter]
      dsimp only [P_pairs]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
        rw [Finset.sum_image]
        intro a _ b _ hab; exact (Prod.mk.inj hab).2
      · intro S₁ _ S₁' _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hoff_eq]
    refine Finset.sum_congr rfl fun S₁ hS1 ↦ Finset.sum_congr rfl fun S₂ hS2 ↦ ?_
    have hS1c : S₁.card = s := (Finset.mem_powersetCard.mp hS1).2
    have hS2c : S₂.card = s := (Finset.mem_powersetCard.mp hS2).2
    by_cases hmem : S₁ ∈ isoTreeComps H s ∧ S₂ ∈ isoTreeComps H s
    · obtain ⟨_, T₁₀, hT1₀⟩ := mem_isoTreeComps_iff.mp hmem.1
      obtain ⟨_, T₂₀, hT2₀⟩ := mem_isoTreeComps_iff.mp hmem.2
      have h1m : T₁₀ ∈ SimpleGraph.labeledTrees S₁ := SimpleGraph.mem_labeledTrees.mpr hT1₀.1
      have h2m : T₂₀ ∈ SimpleGraph.labeledTrees S₂ := SimpleGraph.mem_labeledTrees.mpr hT2₀.1
      have hiff : ∀ T₁ ∈ SimpleGraph.labeledTrees S₁, ∀ T₂ ∈ SimpleGraph.labeledTrees S₂,
          (IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂) ↔ (T₁ = T₁₀ ∧ T₂ = T₂₀) :=
        fun T₁ _ T₂ _ ↦ ⟨fun ⟨a, b⟩ ↦ ⟨isIsoTreeComp_unique_tree a hT1₀,
          isIsoTreeComp_unique_tree b hT2₀⟩, fun ⟨a, b⟩ ↦ ⟨a ▸ hT1₀, b ▸ hT2₀⟩⟩
      rw [ite_eq_left hmem]
      symm
      calc (∑ T₁ ∈ SimpleGraph.labeledTrees S₁, ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
            if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0)
          = ∑ T₁ ∈ SimpleGraph.labeledTrees S₁, ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
              if T₁ = T₁₀ ∧ T₂ = T₂₀ then 1 else 0 :=
            Finset.sum_congr rfl fun T₁ h1 ↦ Finset.sum_congr rfl fun T₂ h2 ↦ by
              simp only [hiff T₁ h1 T₂ h2]
        _ = 1 := by
            rw [Finset.sum_eq_single T₁₀]
            · simp [h2m]
            · intro T₁ _ hne; simp [hne]
            · intro h; exact absurd h1m h
    · rw [ite_eq_right (fun h ↦ hmem h)]
      symm
      refine Finset.sum_eq_zero fun T₁ _ ↦ Finset.sum_eq_zero fun T₂ _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨hT1, hT2⟩
      exact hmem ⟨mem_isoTreeComps_iff.mpr ⟨hS1c, T₁, hT1⟩,
        mem_isoTreeComps_iff.mpr ⟨hS2c, T₂, hT2⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have houter : ∀ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (∑ H ∈ erHypergraphs 2 n m,
        ∑ S₂ ∈ (S₁ᶜ : Finset (Fin n)).powersetCard s,
          ∑ T₁ ∈ SimpleGraph.labeledTrees S₁, ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
            if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0) =
      (n - s).choose s * s ^ (s - 2) * s ^ (s - 2) *
        ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
    intro S₁ hS1
    have hS1c : S₁.card = s := (Finset.mem_powersetCard.mp hS1).2
    rw [Finset.sum_comm]
    have hmid : ∀ S₂ ∈ (S₁ᶜ : Finset (Fin n)).powersetCard s,
        (∑ H ∈ erHypergraphs 2 n m,
          ∑ T₁ ∈ SimpleGraph.labeledTrees S₁, ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
            if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0) =
        s ^ (s - 2) * s ^ (s - 2) * ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
      intro S₂ hS2
      have hS2m := Finset.mem_powersetCard.mp hS2
      have hS2c : S₂.card = s := hS2m.2
      have hdisjS : Disjoint S₁ S₂ := Finset.subset_compl_iff_disjoint_left.mp hS2m.1
      rw [Finset.sum_comm]
      have hT1_sum : ∀ T₁ ∈ SimpleGraph.labeledTrees S₁,
          (∑ H ∈ erHypergraphs 2 n m, ∑ T₂ ∈ SimpleGraph.labeledTrees S₂,
            if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0) =
          s ^ (s - 2) * ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
        intro T₁ hT1
        rw [Finset.sum_comm]
        have hT2_sum : ∀ T₂ ∈ SimpleGraph.labeledTrees S₂,
            (∑ H ∈ erHypergraphs 2 n m,
              if IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂ then 1 else 0) =
            ((n - 2 * s).choose 2).choose (m - 2 * (s - 1)) := by
          intro T₂ hT2
          rw [← Finset.card_filter]
          have hcongr : (erHypergraphs 2 n m).filter
              (fun H ↦ IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂) =
              @Finset.filter _ (fun H ↦ IsIsoTreeComp H S₁ T₁ ∧ IsIsoTreeComp H S₂ T₂)
                (Classical.decPred _) (erHypergraphs 2 n m) := by ext H; simp
          rw [hcongr]
          exact card_erHypergraphs_with_two_isoTrees hS1c hS2c hdisjS
            (SimpleGraph.mem_labeledTrees.mp hT1) (SimpleGraph.mem_labeledTrees.mp hT2) hm
        rw [Finset.sum_congr rfl hT2_sum, Finset.sum_const, smul_eq_mul]
        have hc2 : (SimpleGraph.labeledTrees S₂).card = s ^ (s - 2) := by
          have hc := SimpleGraph.card_labeledTrees S₂ (by rw [Fintype.card_coe, hS2c]; exact hs)
          rwa [Fintype.card_coe, hS2c] at hc
        rw [hc2]
      rw [Finset.sum_congr rfl hT1_sum, Finset.sum_const, smul_eq_mul]
      have hc1 : (SimpleGraph.labeledTrees S₁).card = s ^ (s - 2) := by
        have hc := SimpleGraph.card_labeledTrees S₁ (by rw [Fintype.card_coe, hS1c]; exact hs)
        rwa [Fintype.card_coe, hS1c] at hc
      rw [hc1, mul_assoc]
    rw [Finset.sum_congr rfl hmid, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin, hS1c]
    ring
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  ring

/-! ### Moment convergence and Chebyshev concentration for `treeCompCount H s / n` -/

/-- `E[treeCompCount H s / n] → treeCompDensity lam s` for `G_{n, ⌊λn⌋}`. -/
theorem tendsto_expect_treeCompCount_div {lam : ℝ} (hlam : 0 < lam) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ ↦
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)))
      atTop (𝓝 (treeCompDensity lam s)) := by
  have hratio := tendsto_choose_ratio_hypergraph (k := 2) (le_rfl) hlam s (s - 1)
  have hch := tendsto_choose_div_pow s
  have hmul : Tendsto (fun n : ℕ ↦
      ((n.choose s : ℝ) / (n : ℝ) ^ s) * ((s : ℝ) ^ (s - 2)) *
        ((((n - s).choose 2).choose (Nat.floor (lam * (n : ℝ)) - (s - 1)) : ℝ) /
          ((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ) *
          (n : ℝ) ^ ((2 - 1) * (s - 1))))
      atTop (𝓝 ((1 / (s.factorial : ℝ)) * ((s : ℝ) ^ (s - 2)) *
        (((Nat.factorial 2 : ℝ) * lam) ^ (s - 1) * Real.exp (-(2 : ℝ) * lam * (s : ℝ))))) :=
    (hch.mul_const _).mul hratio
  have hlim_eq : (1 / (s.factorial : ℝ)) * ((s : ℝ) ^ (s - 2)) *
      (((Nat.factorial 2 : ℝ) * lam) ^ (s - 1) * Real.exp (-(2 : ℝ) * lam * (s : ℝ))) =
      treeCompDensity lam s := by
    have hsne : s ≠ 0 := by omega
    rw [treeCompDensity_of_ne_zero hsne]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    have hexp : -(2 : ℝ) * lam * (s : ℝ) = -(2 * lam * (s : ℝ)) := by ring
    rw [hexp]; ring
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  have hN0 : ∀ᶠ n : ℕ in atTop, s - 1 ≤ Nat.floor (lam * (n : ℝ)) ∧ 1 ≤ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((s : ℝ) / lam) + 1)] with n hn
    refine ⟨?_, by omega⟩
    rw [Nat.le_floor_iff (by positivity)]
    have hc : (s : ℝ) / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((s : ℝ) / lam) ≤ n))
    have h1 : (s : ℝ) ≤ lam * (n : ℝ) := by
      have := (div_le_iff₀ hlam).mp hc; linarith
    have h2 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
    linarith
  filter_upwards [hN0] with n ⟨hm, hn1⟩
  rw [finsetExpect_eq_div, card_erHypergraphs, ← Finset.sum_div, ← Nat.cast_sum,
    sum_treeCompCount hs hm]
  push_cast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ s = (n : ℝ) * (n : ℝ) ^ ((2 - 1) * (s - 1)) := by
    have he : 1 + (2 - 1) * (s - 1) = s := by omega
    rw [← pow_succ', show (2 - 1) * (s - 1) + 1 = s by omega]
  rw [hpow]
  field_simp [hn_pos.ne', (pow_pos hn_pos ((2 - 1) * (s - 1))).ne']

/-- Second factorial moment: `E[X_s (X_s - 1) / n^2] → (treeCompDensity lam s)^2`. -/
theorem tendsto_second_factorial_treeCompCount_div {lam : ℝ} (hlam : 0 < lam) {s : ℕ}
    (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ ↦
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ ((treeCompCount H s * (treeCompCount H s - 1) : ℕ) : ℝ) / (n : ℝ) ^ 2))
      atTop (𝓝 ((treeCompDensity lam s) ^ 2)) := by
  have hratio := tendsto_choose_ratio_hypergraph (k := 2) (le_rfl) hlam (2 * s) (2 * (s - 1))
  have hch1 := tendsto_choose_div_pow s
  have hch2 := tendsto_choose_sub_div_pow s s
  have hmul : Tendsto (fun n : ℕ ↦
      ((n.choose s : ℝ) / (n : ℝ) ^ s) * (((n - s).choose s : ℝ) / (n : ℝ) ^ s) *
        ((s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2)) *
        ((((n - 2 * s).choose 2).choose (Nat.floor (lam * (n : ℝ)) - 2 * (s - 1)) : ℝ) /
          ((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ) *
          (n : ℝ) ^ ((2 - 1) * (2 * (s - 1)))))
      atTop (𝓝 ((1 / (s.factorial : ℝ)) * (1 / (s.factorial : ℝ)) *
        ((s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2)) *
        (((Nat.factorial 2 : ℝ) * lam) ^ (2 * (s - 1)) *
          Real.exp (-(2 : ℝ) * lam * ((2 * s : ℕ) : ℝ))))) :=
    ((hch1.mul hch2).mul_const _).mul hratio
  have hlim_eq : (1 / (s.factorial : ℝ)) * (1 / (s.factorial : ℝ)) *
      ((s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2)) *
      (((Nat.factorial 2 : ℝ) * lam) ^ (2 * (s - 1)) *
        Real.exp (-(2 : ℝ) * lam * ((2 * s : ℕ) : ℝ))) =
      (treeCompDensity lam s) ^ 2 := by
    have hsne : s ≠ 0 := by omega
    rw [treeCompDensity_of_ne_zero hsne]
    simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_mul]
    have hpow2 : (2 * lam) ^ (2 * (s - 1)) = ((2 * lam) ^ (s - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm 2 (s - 1)]
    have hexp2 : Real.exp (-(2 : ℝ) * lam * (2 * (s : ℝ))) =
        (Real.exp (-(2 * lam * (s : ℝ)))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hpow2, hexp2]; ring
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  have hN0 : ∀ᶠ n : ℕ in atTop, 2 * (s - 1) ≤ Nat.floor (lam * (n : ℝ)) ∧ 1 ≤ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((2 * (s : ℝ)) / lam) + 1)] with n hn
    refine ⟨?_, by omega⟩
    rw [Nat.le_floor_iff (by positivity)]
    have hc : (2 * (s : ℝ)) / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 * (s : ℝ)) / lam) ≤ n))
    have h1 : 2 * (s : ℝ) ≤ lam * (n : ℝ) := by
      have := (div_le_iff₀ hlam).mp hc; linarith
    have h2 : ((2 * (s - 1) : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      have : 2 * (s - 1) ≤ 2 * s := by omega
      exact_mod_cast this
    linarith
  filter_upwards [hN0] with n ⟨hm, hn1⟩
  rw [finsetExpect_eq_div, card_erHypergraphs, ← Finset.sum_div, ← Nat.cast_sum,
    sum_treeCompCount_factorial_two hs hm]
  push_cast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ s * (n : ℝ) ^ s = (n : ℝ) ^ 2 * (n : ℝ) ^ ((2 - 1) * (2 * (s - 1))) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_ne : (n : ℝ) ^ s ≠ 0 := (pow_pos hn_pos s).ne'
  have hpow2_ne : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hn_pos 2).ne'
  have hden : (((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ)) =
      (((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ)) := rfl
  calc ((n.choose s : ℝ) / (n : ℝ) ^ s) * (((n - s).choose s : ℝ) / (n : ℝ) ^ s) *
        ((s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2)) *
        ((((n - 2 * s).choose 2).choose (Nat.floor (lam * (n : ℝ)) - 2 * (s - 1)) : ℝ) /
          ((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ) *
          (n : ℝ) ^ ((2 - 1) * (2 * (s - 1))))
      = ((n.choose s : ℝ) * ((n - s).choose s : ℝ) * (s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2) *
          (((n - 2 * s).choose 2).choose (Nat.floor (lam * (n : ℝ)) - 2 * (s - 1)) : ℝ)) *
        ((n : ℝ) ^ ((2 - 1) * (2 * (s - 1))) / ((n : ℝ) ^ s * (n : ℝ) ^ s)) /
        ((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ) := by ring
    _ = ((n.choose s : ℝ) * ((n - s).choose s : ℝ) * (s : ℝ) ^ (s - 2) * (s : ℝ) ^ (s - 2) *
          (((n - 2 * s).choose 2).choose (Nat.floor (lam * (n : ℝ)) - 2 * (s - 1)) : ℝ)) /
        (n : ℝ) ^ 2 / ((n.choose 2).choose (Nat.floor (lam * (n : ℝ))) : ℝ) := by
        rw [hpow]
        have hpe : (n : ℝ) ^ ((2 - 1) * (2 * (s - 1))) ≠ 0 :=
          (pow_pos hn_pos _).ne'
        field_simp [hpow2_ne, hpe]

/-- **Chebyshev concentration** of `treeCompCount H s / n` around `treeCompDensity lam s` in
`G_{n, ⌊λn⌋}`. -/
theorem treeCompCount_tendsto_in_prob {lam : ℝ} (hlam : 0 < lam) {s : ℕ} (hs : 1 ≤ s)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ δ ≤ |(treeCompCount H s : ℝ) / (n : ℝ) - treeCompDensity lam s|))
      atTop (𝓝 0) := by
  set μ := treeCompDensity lam s
  have h1 := tendsto_expect_treeCompCount_div hlam hs
  have h2 := tendsto_second_factorial_treeCompCount_div hlam hs
  have h3 : Tendsto (fun n : ℕ ↦
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    h1.div_atTop tendsto_natCast_atTop_atTop
  have hmse : Tendsto (fun n : ℕ ↦
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ ((treeCompCount H s : ℝ) / (n : ℝ) - μ) ^ 2))
      atTop (𝓝 0) := by
    have hcomb : Tendsto (fun n : ℕ ↦
        finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ ((treeCompCount H s * (treeCompCount H s - 1) : ℕ) : ℝ) / (n : ℝ) ^ 2) +
        finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)) / (n : ℝ) -
        2 * μ * finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)) + μ ^ 2)
        atTop (𝓝 (μ ^ 2 + 0 - 2 * μ * μ + μ ^ 2)) :=
      ((h2.add h3).sub (h1.const_mul (2 * μ))).add tendsto_const_nhds
    have hval : μ ^ 2 + 0 - 2 * μ * μ + μ ^ 2 = 0 := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    have hev_ne : ∀ᶠ n : ℕ in atTop,
        0 < (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card ∧ 1 ≤ n := by
      have hsub : Tendsto (fun n : ℕ ↦
          ((n.choose 2 : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ 2)
          atTop (𝓝 (1 / (Nat.factorial 2 : ℝ))) := by
        have hm0 : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) := by
          have hle : ∀ᶠ n : ℕ in atTop,
              (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2 ≤ lam / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hfl : (Nat.floor (lam * (n : ℝ)) : ℝ) ≤ lam * (n : ℝ) :=
              Nat.floor_le (by positivity)
            rw [sq, div_le_div_iff₀ (mul_pos hn_pos hn_pos) hn_pos]
            nlinarith
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa [sub_div, sub_zero] using (tendsto_choose_div_pow 2).sub hm0
      have hpos := hsub.eventually
        (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (Nat.factorial 2 : ℝ)))
      filter_upwards [hpos, eventually_ge_atTop 1] with n hp hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlt : (Nat.floor (lam * (n : ℝ)) : ℝ) < (n.choose 2 : ℝ) := by
        have := (div_pos_iff_of_pos_right (pow_pos hn_pos 2)).mp hp; linarith
      have hle : Nat.floor (lam * (n : ℝ)) ≤ n.choose 2 := by exact_mod_cast hlt.le
      rw [card_erHypergraphs]
      exact ⟨Nat.choose_pos hle, hn1⟩
    filter_upwards [hev_ne] with n ⟨hcard_pos, hn1⟩
    have hc_ne : ((erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card : ℝ) ≠ 0 := by
      exact_mod_cast hcard_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [finsetExpect_eq_div, finsetExpect_eq_div, finsetExpect_eq_div]
    have hpt : ∀ H ∈ erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))),
        ((treeCompCount H s : ℝ) / (n : ℝ) - μ) ^ 2 =
        ((treeCompCount H s * (treeCompCount H s - 1) : ℕ) : ℝ) / (n : ℝ) ^ 2 +
        ((treeCompCount H s : ℝ) / (n : ℝ)) / (n : ℝ) -
        2 * μ * ((treeCompCount H s : ℝ) / (n : ℝ)) + μ ^ 2 := by
      intro H _
      have hnat : ((treeCompCount H s * (treeCompCount H s - 1) : ℕ) : ℝ) =
          (treeCompCount H s : ℝ) ^ 2 - (treeCompCount H s : ℝ) := by
        cases hX : treeCompCount H s with
        | zero => simp
        | succ k => push_cast; ring
      rw [hnat]
      field_simp [hn_ne]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp_rw [← Finset.sum_div]
    field_simp [hc_ne, hn_ne]
  have hbd : ∀ n : ℕ,
      finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ δ ≤ |(treeCompCount H s : ℝ) / (n : ℝ) - μ|) ≤
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ ((treeCompCount H s : ℝ) / (n : ℝ) - μ) ^ 2) / δ ^ 2 := by
    intro n
    have hmark := finsetProb_markov
      (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
      (fun H ↦ ((treeCompCount H s : ℝ) / (n : ℝ) - μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (pow_pos hδ 2)
    rw [finsetExpect_eq_div, div_div, mul_comm _ (δ ^ 2)]
    refine (finsetProb_mono _ fun H _ hH ↦ ?_).trans hmark
    have hsq : δ ^ 2 ≤ |(treeCompCount H s : ℝ) / (n : ℝ) - μ| ^ 2 :=
      pow_le_pow_left₀ hδ.le hH 2
    rwa [sq_abs] at hsq
  exact squeeze_zero (fun _ ↦ finsetProb_nonneg _ _) hbd
    (by simpa [zero_div] using hmse.div_const (δ ^ 2))

/-! ### Subcritical edge-in-bounded-tree exhaustion (`λ ∈ (0, 1/2)`) -/

/-- Event that edge `e` of `H` belongs to an isolated tree component of vertex size `≤ K`. -/
@[expose] def edgeInBoundedTree {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ)
    (e : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), ∃ T : SimpleGraph S,
    2 ≤ S.card ∧ S.card ≤ K ∧ IsIsoTreeComp H S T ∧ e ∈ treeEdgeSet S T

/-- Exact number of edges of `H` belonging to isolated tree components of size `≤ K`. -/
theorem card_edges_in_bounded_tree {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    (@Finset.filter _ (edgeInBoundedTree H K) (Classical.decPred _) H.edges).card =
      ∑ s ∈ Finset.Icc 1 K, (s - 1) * treeCompCount H s := by
  classical
  let edgeOf : (S : Finset (Fin n)) → Finset (Finset (Fin n)) := fun S ↦
    if h : ∃ T : SimpleGraph S, IsIsoTreeComp H S T then treeEdgeSet S h.choose else ∅
  have hset_eq : @Finset.filter _ (edgeInBoundedTree H K) (Classical.decPred _) H.edges =
      (Finset.Icc 1 K).biUnion fun s ↦ (isoTreeComps H s).biUnion edgeOf := by
    ext e
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_biUnion]
    constructor
    · rintro ⟨_, S, T, h2, hK, hiso, heT⟩
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨by omega, hK⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨S, mem_isoTreeComps_iff.mpr ⟨rfl, T, hiso⟩, ?_⟩
      dsimp only [edgeOf]
      have hex : ∃ T' : SimpleGraph S, IsIsoTreeComp H S T' := ⟨T, hiso⟩
      simp only [hex, ↓reduceDIte]
      have heqT : hex.choose = T := isIsoTreeComp_unique_tree hex.choose_spec hiso
      rwa [heqT]
    · rintro ⟨s, hs, hmem⟩
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨S, hS, he⟩ := hmem
      obtain ⟨hScard, T, hiso⟩ := mem_isoTreeComps_iff.mp hS
      dsimp only [edgeOf] at he
      have hex : ∃ T' : SimpleGraph S, IsIsoTreeComp H S T' := ⟨T, hiso⟩
      simp only [hex, ↓reduceDIte] at he
      have heqT : hex.choose = T := isIsoTreeComp_unique_tree hex.choose_spec hiso
      rw [heqT] at he
      have h2 : 2 ≤ S.card := by
        have hsub := subset_of_mem_treeEdgeSet he
        have hc := card_eq_two_of_mem_treeEdgeSet he
        calc 2 = e.card := hc.symm
          _ ≤ S.card := Finset.card_le_card hsub
      exact ⟨hiso.2.1 he, S, T, h2, by rw [hScard]; exact (Finset.mem_Icc.mp hs).2, hiso, he⟩
  rw [hset_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_biUnion]
    · have hconst : ∀ S ∈ isoTreeComps H s, (edgeOf S).card = s - 1 := by
        intro S hS
        obtain ⟨hScard, T, hiso⟩ := mem_isoTreeComps_iff.mp hS
        dsimp only [edgeOf]
        have hex : ∃ T' : SimpleGraph S, IsIsoTreeComp H S T' := ⟨T, hiso⟩
        simp only [hex, ↓reduceDIte]
        rw [card_treeEdgeSet_of_isTree hex.choose_spec.1, hScard]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        treeCompCount_eq_card]
    · intro S₁ h1 S₂ h2 hne
      change Disjoint _ _
      obtain ⟨_, T₁, hiso1⟩ := mem_isoTreeComps_iff.mp h1
      obtain ⟨_, T₂, hiso2⟩ := mem_isoTreeComps_iff.mp h2
      dsimp only [edgeOf]
      have hex1 : ∃ T : SimpleGraph S₁, IsIsoTreeComp H S₁ T := ⟨T₁, hiso1⟩
      have hex2 : ∃ T : SimpleGraph S₂, IsIsoTreeComp H S₂ T := ⟨T₂, hiso2⟩
      simp only [hex1, hex2, ↓reduceDIte]
      exact isIsoTreeComp_edge_disjoint hex1.choose_spec hex2.choose_spec hne
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨S₁, hS1, he1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨S₂, hS2, he2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨hS1c, T₁, hiso1⟩ := mem_isoTreeComps_iff.mp hS1
    obtain ⟨hS2c, T₂, hiso2⟩ := mem_isoTreeComps_iff.mp hS2
    have hS_ne : S₁ ≠ S₂ := fun h ↦ hne (hS1c.symm.trans ((congrArg Finset.card h).trans hS2c))
    dsimp only [edgeOf] at he1 he2
    have hex1 : ∃ T : SimpleGraph S₁, IsIsoTreeComp H S₁ T := ⟨T₁, hiso1⟩
    have hex2 : ∃ T : SimpleGraph S₂, IsIsoTreeComp H S₂ T := ⟨T₂, hiso2⟩
    simp only [hex1, ↓reduceDIte] at he1
    simp only [hex2, ↓reduceDIte] at he2
    exact Finset.disjoint_left.mp
      (isIsoTreeComp_edge_disjoint hex1.choose_spec hex2.choose_spec hS_ne) he1 he2

/-- **Subcritical edge-in-bounded-tree exhaustion (Section 4.2)**:
for `0 < λ < 1/2` and `ε > 0`, there exist `K` and `n₀` such that for all `n ≥ n₀`, the
probability that a uniformly random edge of a uniformly random graph `G_{n, ⌊λn⌋}` belongs to an
isolated tree component of size `≤ K` is at least `1 - ε`. -/
theorem erGraph_subcritical_edge_in_bounded_tree {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K n₀ : ℕ, ∀ n ≥ n₀,
      1 - ε ≤ finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetProb H.edges (edgeInBoundedTree H K)) := by
  obtain ⟨K, hK⟩ := subcritical_tree_edge_fraction hlam0 hlam1 (half_pos hε)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) *
        finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)))
      atTop (𝓝 (∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s)) :=
    tendsto_finsetSum (Finset.Icc 1 K) fun s hs ↦
      (tendsto_expect_treeCompCount_div hlam0 (Finset.mem_Icc.mp hs).1).const_mul _
  have hM_div : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ))
      atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ lam - 1 / (n : ℝ)) (h := fun _ ↦ lam) ?_ tendsto_const_nhds ?_ ?_
    · simpa [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hn_pos]
      have h1 : (lam - 1 / (n : ℝ)) * (n : ℝ) = lam * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith [Nat.sub_one_lt_floor (lam * (n : ℝ))]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (by positivity)
  have hquot : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / (Nat.floor (lam * (n : ℝ)) : ℝ)) *
        ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) *
          finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
            (fun H ↦ (treeCompCount H s : ℝ) / (n : ℝ)))
      atTop (𝓝 ((1 / lam) * ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (Nat.floor (lam * (n : ℝ)) : ℝ))
        atTop (𝓝 (1 / lam)) := by
      have hi := hM_div.inv₀ hlam0.ne'
      rw [← one_div] at hi
      exact hi.congr fun n ↦ inv_div _ _
    exact hinv.mul hsum_tend
  have hlim_exp : Tendsto (fun n : ℕ ↦
      finsetExpect (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetProb H.edges (edgeInBoundedTree H K)))
      atTop (𝓝 ((1 / lam) * ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s)) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / lam) + 2)] with n hn
    have hM_pos : 0 < Nat.floor (lam * (n : ℝ)) := by
      rw [Nat.floor_pos]
      have hc : 1 / lam ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / lam) ≤ n))
      have := (div_le_iff₀ hlam0).mp hc; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hMr_pos : (0 : ℝ) < (Nat.floor (lam * (n : ℝ)) : ℝ) := by exact_mod_cast hM_pos
    rw [finsetExpect_eq_div]
    simp_rw [finsetExpect_eq_div, ← Finset.sum_div]
    have hnum : ∀ H ∈ erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))),
        finsetProb H.edges (edgeInBoundedTree H K) =
          (∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * (treeCompCount H s : ℝ)) /
            (Nat.floor (lam * (n : ℝ)) : ℝ) := by
      intro H hH
      classical
      rw [finsetProb_eq_div, card_edges_in_bounded_tree, mem_erHypergraphs_iff.mp hH]
      push_cast; rfl
    rw [Finset.sum_congr rfl hnum, ← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hmul_div : ∀ s ∈ Finset.Icc 1 K,
        ((s - 1 : ℕ) : ℝ) *
          ((∑ x ∈ erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))), (treeCompCount x s : ℝ)) /
            (n : ℝ) / ((erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card : ℝ)) =
        (((s - 1 : ℕ) : ℝ) *
          ∑ x ∈ erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))), (treeCompCount x s : ℝ)) /
          (n : ℝ) / ((erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card : ℝ) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hmul_div, ← Finset.sum_div, ← Finset.sum_div]
    field_simp [hn_pos.ne', hMr_pos.ne']
  have hev := hlim_exp.eventually (Ioi_mem_nhds (by linarith : 1 - ε < _))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  exact ⟨K, n₀, fun n hn ↦ (hn₀ n hn).le⟩

/-! ### Supercritical cyclic excess (`λ > 1/2`) -/

/-- Vertices of `H` belonging to isolated tree components of size `≤ K`. -/
noncomputable def boundedTreeVerts {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    Finset (Fin n) :=
  (Finset.Icc 1 K).biUnion fun s ↦ (isoTreeComps H s).biUnion id

/-- Non-tree (cyclic / large-component) vertices `V_cyc = Fin n \ boundedTreeVerts H K`. -/
noncomputable def nonTreeVerts {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    Finset (Fin n) :=
  Finset.univ \ boundedTreeVerts H K

/-- Edges of `H` contained in `nonTreeVerts H K`. -/
noncomputable def nonTreeEdges {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    Finset (Finset (Fin n)) :=
  H.edges.filter fun e ↦ e ⊆ nonTreeVerts H K

theorem mem_nonTreeEdges_iff {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n))
    (K : ℕ) {e : Finset (Fin n)} :
    e ∈ nonTreeEdges H K ↔ e ∈ H.edges ∧ e ⊆ nonTreeVerts H K := by
  dsimp only [nonTreeEdges]; rw [Finset.mem_filter]

/-- `(nonTreeVerts H K, nonTreeEdges H K)` is a union of connected components of `H`:
no edge of `H` crosses between `nonTreeVerts H K` and `boundedTreeVerts H K`. -/
theorem mem_nonTreeEdges_iff_inter_nonempty {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n))
    (K : ℕ) {e : Finset (Fin n)} (he : e ∈ H.edges) :
    e ∈ nonTreeEdges H K ↔ (e ∩ nonTreeVerts H K).Nonempty := by
  dsimp only [nonTreeEdges]
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hsub⟩
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    obtain ⟨v, hv⟩ := he_ne
    exact ⟨v, Finset.mem_inter.mpr ⟨hv, hsub hv⟩⟩
  · rintro ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    refine ⟨he, fun w hw ↦ ?_⟩
    dsimp only [nonTreeVerts]
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ w, fun hw_tree ↦ ?_⟩
    dsimp only [boundedTreeVerts] at hw_tree
    obtain ⟨s, _, hw_s⟩ := Finset.mem_biUnion.mp hw_tree
    obtain ⟨S, hS, hwS⟩ := Finset.mem_biUnion.mp hw_s
    obtain ⟨_, T, hiso⟩ := mem_isoTreeComps_iff.mp hS
    have heT : e ∈ treeEdgeSet S T := hiso.2.2 e he ⟨w, Finset.mem_inter.mpr ⟨hw, hwS⟩⟩
    have hvS : v ∈ S := subset_of_mem_treeEdgeSet heT hv.1
    have hv_tree : v ∈ boundedTreeVerts H K :=
      Finset.mem_biUnion.mpr ⟨s, ‹s ∈ Finset.Icc 1 K›, Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩⟩
    exact (Finset.mem_sdiff.mp hv.2).2 hv_tree

/-- Exact cardinality of `boundedTreeVerts H K`: `∑_{s=1}^K s * treeCompCount H s`. -/
theorem card_boundedTreeVerts {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    (boundedTreeVerts H K).card = ∑ s ∈ Finset.Icc 1 K, s * treeCompCount H s := by
  classical
  dsimp only [boundedTreeVerts]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_biUnion]
    · have hconst : ∀ S ∈ isoTreeComps H s, (id S).card = s := fun S hS ↦
        (mem_isoTreeComps_iff.mp hS).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        treeCompCount_eq_card]
    · intro S₁ h1 S₂ h2 hne
      change Disjoint _ _
      obtain ⟨_, T₁, hiso1⟩ := mem_isoTreeComps_iff.mp h1
      obtain ⟨_, T₂, hiso2⟩ := mem_isoTreeComps_iff.mp h2
      exact (isIsoTreeComp_disjoint_or_eq hiso1 hiso2).resolve_right hne
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨S₁, hS1, hv1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨S₂, hS2, hv2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨hS1c, T₁, hiso1⟩ := mem_isoTreeComps_iff.mp hS1
    obtain ⟨hS2c, T₂, hiso2⟩ := mem_isoTreeComps_iff.mp hS2
    have hS_ne : S₁ ≠ S₂ := fun h ↦ hne (hS1c.symm.trans ((congrArg Finset.card h).trans hS2c))
    exact Finset.disjoint_left.mp
      ((isIsoTreeComp_disjoint_or_eq hiso1 hiso2).resolve_right hS_ne) hv1 hv2

/-- Exact excess formula for `(nonTreeVerts H K, nonTreeEdges H K)`:
`|E_cyc| - |V_cyc| = |E(H)| - n + ∑_{s=1}^K treeCompCount H s`. -/
theorem card_nonTreeEdges_sub_card_nonTreeVerts {n : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin n)) (K : ℕ) :
    ((nonTreeEdges H K).card : ℝ) - ((nonTreeVerts H K).card : ℝ) =
      (H.edges.card : ℝ) - (n : ℝ) + ∑ s ∈ Finset.Icc 1 K, (treeCompCount H s : ℝ) := by
  classical
  have hV : (nonTreeVerts H K).card + (boundedTreeVerts H K).card = n := by
    dsimp only [nonTreeVerts]
    have hsub : boundedTreeVerts H K ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_add_card_eq_card hsub, Finset.card_univ, Fintype.card_fin]
  have hE_compl : H.edges \ nonTreeEdges H K =
      @Finset.filter _ (edgeInBoundedTree H K) (Classical.decPred _) H.edges := by
    ext e
    rw [Finset.mem_sdiff, @Finset.mem_filter _ _ (Classical.decPred _)]
    constructor
    · rintro ⟨heH, hnot⟩
      refine ⟨heH, ?_⟩
      have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; omega)
      obtain ⟨v, hv⟩ := he_ne
      have hv_not : v ∉ nonTreeVerts H K := fun hv_nt ↦
        hnot ((mem_nonTreeEdges_iff_inter_nonempty H K heH).mpr
          ⟨v, Finset.mem_inter.mpr ⟨hv, hv_nt⟩⟩)
      have hv_tr : v ∈ boundedTreeVerts H K := by
        dsimp only [nonTreeVerts] at hv_not
        simpa using hv_not
      obtain ⟨s, hs, hv_s⟩ := Finset.mem_biUnion.mp hv_tr
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hv_s
      obtain ⟨hScard, T, hiso⟩ := mem_isoTreeComps_iff.mp hS
      have heT : e ∈ treeEdgeSet S T := hiso.2.2 e heH ⟨v, Finset.mem_inter.mpr ⟨hv, hvS⟩⟩
      have h2 : 2 ≤ S.card := by
        calc 2 = e.card := (card_eq_two_of_mem_treeEdgeSet heT).symm
          _ ≤ S.card := Finset.card_le_card (subset_of_mem_treeEdgeSet heT)
      exact ⟨S, T, h2, by rw [hScard]; exact (Finset.mem_Icc.mp hs).2, hiso, heT⟩
    · rintro ⟨heH, S, T, h2, hK, hiso, heT⟩
      refine ⟨heH, fun hnt ↦ ?_⟩
      obtain ⟨v, hv⟩ := (mem_nonTreeEdges_iff_inter_nonempty H K heH).mp hnt
      rw [Finset.mem_inter] at hv
      have hvS : v ∈ S := subset_of_mem_treeEdgeSet heT hv.1
      have hv_tr : v ∈ boundedTreeVerts H K :=
        Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨by omega, hK⟩,
          Finset.mem_biUnion.mpr ⟨S, mem_isoTreeComps_iff.mpr ⟨rfl, T, hiso⟩, hvS⟩⟩
      exact (Finset.mem_sdiff.mp hv.2).2 hv_tr
  have hE : (nonTreeEdges H K).card +
      (@Finset.filter _ (edgeInBoundedTree H K) (Classical.decPred _) H.edges).card =
      H.edges.card := by
    rw [← hE_compl, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hVr : ((nonTreeVerts H K).card : ℝ) =
      (n : ℝ) - ∑ s ∈ Finset.Icc 1 K, (s : ℝ) * (treeCompCount H s : ℝ) := by
    have h1 : ((nonTreeVerts H K).card : ℝ) + ((boundedTreeVerts H K).card : ℝ) = (n : ℝ) := by
      exact_mod_cast hV
    rw [card_boundedTreeVerts] at h1
    push_cast at h1; linarith
  have hEr : ((nonTreeEdges H K).card : ℝ) =
      (H.edges.card : ℝ) - ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * (treeCompCount H s : ℝ) := by
    have h1 : ((nonTreeEdges H K).card : ℝ) +
        ((@Finset.filter _ (edgeInBoundedTree H K) (Classical.decPred _) H.edges).card : ℝ) =
        (H.edges.card : ℝ) := by exact_mod_cast hE
    rw [card_edges_in_bounded_tree] at h1
    push_cast at h1; linarith
  rw [hEr, hVr]
  have hdiff : ∑ s ∈ Finset.Icc 1 K, (s : ℝ) * (treeCompCount H s : ℝ) -
      ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * (treeCompCount H s : ℝ) =
      ∑ s ∈ Finset.Icc 1 K, (treeCompCount H s : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [Nat.cast_sub hs1, Nat.cast_one]; ring
  linarith

/-- **Supercritical linear cyclic excess (Section 4.4)**:
for every `λ > 1/2`, there exist `δ > 0` and `K : ℕ` such that for every `ε > 0`, eventually
in `n`, the non-tree subgraph `(nonTreeVerts H K, nonTreeEdges H K)` of `G_{n, ⌊λn⌋}` has
excess `|E_cyc| - |V_cyc| ≥ δ * n` with probability at least `1 - ε`. -/
theorem erGraph_supercritical_cyclic_excess {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      1 - ε ≤ finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ δ * (n : ℝ) ≤ ((nonTreeEdges H K).card : ℝ) - ((nonTreeVerts H K).card : ℝ)) := by
  obtain ⟨K, hK⟩ := supercritical_tree_excess_pos hlam
  have hlam0 : 0 < lam := by linarith
  set gap : ℝ := (∑ s ∈ Finset.Icc 1 K, treeCompDensity lam s) - (1 - lam)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  refine ⟨gap / 3, K, by linarith, fun {ε} hε ↦ ?_⟩
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty] at hK gap
    have hev_dom : ∀ᶠ n : ℕ in atTop,
        0 < (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card ∧
        (gap / 3) * (n : ℝ) ≤ (Nat.floor (lam * (n : ℝ)) : ℝ) - (n : ℝ) := by
      have hsub : Tendsto (fun n : ℕ ↦
          ((n.choose 2 : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ 2)
          atTop (𝓝 (1 / (Nat.factorial 2 : ℝ))) := by
        have hm0 : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) := by
          have hle : ∀ᶠ n : ℕ in atTop,
              (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2 ≤ lam / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [sq, div_le_div_iff₀ (mul_pos hn_pos hn_pos) hn_pos]
            nlinarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ lam * (n : ℝ))]
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa [sub_div, sub_zero] using (tendsto_choose_div_pow 2).sub hm0
      have hpos := hsub.eventually
        (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (Nat.factorial 2 : ℝ)))
      filter_upwards [hpos, eventually_ge_atTop (Nat.ceil (3 / gap) + 2)] with n hp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlt : (Nat.floor (lam * (n : ℝ)) : ℝ) < (n.choose 2 : ℝ) := by
        have := (div_pos_iff_of_pos_right (pow_pos hn_pos 2)).mp hp; linarith
      have hle : Nat.floor (lam * (n : ℝ)) ≤ n.choose 2 := by exact_mod_cast hlt.le
      rw [card_erHypergraphs]
      refine ⟨Nat.choose_pos hle, ?_⟩
      have hc : 3 / gap ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 / gap) ≤ n))
      have h1 : 1 ≤ (gap / 3) * (n : ℝ) := by
        have := (div_le_iff₀ hgap).mp hc; linarith
      have hfl := Nat.sub_one_lt_floor (lam * (n : ℝ))
      have hgap_eq : gap = lam - 1 := by
        dsimp only [gap]
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        ring
      rw [hgap_eq] at h1 ⊢
      linarith
    rw [Filter.eventually_atTop] at hev_dom
    obtain ⟨n₀, hn₀⟩ := hev_dom
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨hcard_pos, hgap_n⟩ := hn₀ n hn
    have hall : finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ (gap / 3) * (n : ℝ) ≤
          ((nonTreeEdges H 0).card : ℝ) - ((nonTreeVerts H 0).card : ℝ)) = 1 := by
      rw [finsetProb_eq_div]
      have hfilt : @Finset.filter _
          (fun H ↦ (gap / 3) * (n : ℝ) ≤
            ((nonTreeEdges H 0).card : ℝ) - ((nonTreeVerts H 0).card : ℝ))
          (Classical.decPred _) (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))) =
          erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))) := by
        ext H
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨fun h ↦ h.1, fun hH ↦ ⟨hH, ?_⟩⟩
        rw [card_nonTreeEdges_sub_card_nonTreeVerts, mem_erHypergraphs_iff.mp hH]
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
        exact hgap_n
      rw [hfilt, div_self (by exact_mod_cast hcard_pos.ne')]
    linarith
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hδ_pos : 0 < gap / (3 * (K : ℝ)) := div_pos hgap (by positivity)
    have hsum_prob : Tendsto (fun n : ℕ ↦
        ∑ s ∈ Finset.Icc 1 K,
          finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
            (fun H ↦ gap / (3 * (K : ℝ)) ≤
              |(treeCompCount H s : ℝ) / (n : ℝ) - treeCompDensity lam s|))
        atTop (𝓝 0) := by
      have hs := tendsto_finsetSum (Finset.Icc 1 K) fun s hs ↦
        treeCompCount_tendsto_in_prob hlam0 (Finset.mem_Icc.mp hs).1 hδ_pos
      simpa using hs
    have hev_p := hsum_prob.eventually (Iio_mem_nhds hε)
    have hev_dom : ∀ᶠ n : ℕ in atTop,
        0 < (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).card ∧ 1 ≤ n ∧
        1 ≤ (gap / 3) * (n : ℝ) := by
      have hsub : Tendsto (fun n : ℕ ↦
          ((n.choose 2 : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ 2)
          atTop (𝓝 (1 / (Nat.factorial 2 : ℝ))) := by
        have hm0 : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) := by
          have hle : ∀ᶠ n : ℕ in atTop,
              (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ 2 ≤ lam / (n : ℝ) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            rw [sq, div_le_div_iff₀ (mul_pos hn_pos hn_pos) hn_pos]
            nlinarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ lam * (n : ℝ))]
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa [sub_div, sub_zero] using (tendsto_choose_div_pow 2).sub hm0
      have hpos := hsub.eventually
        (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (Nat.factorial 2 : ℝ)))
      filter_upwards [hpos, eventually_ge_atTop (Nat.ceil (3 / gap) + 2)] with n hp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlt : (Nat.floor (lam * (n : ℝ)) : ℝ) < (n.choose 2 : ℝ) := by
        have := (div_pos_iff_of_pos_right (pow_pos hn_pos 2)).mp hp; linarith
      have hle : Nat.floor (lam * (n : ℝ)) ≤ n.choose 2 := by exact_mod_cast hlt.le
      rw [card_erHypergraphs]
      refine ⟨Nat.choose_pos hle, by omega, ?_⟩
      have hc : 3 / gap ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 / gap) ≤ n))
      have := (div_le_iff₀ hgap).mp hc; linarith
    have hev := hev_p.and hev_dom
    rw [Filter.eventually_atTop] at hev
    obtain ⟨n₀, hn₀⟩ := hev
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨hsum_lt, hcard_pos, hn1, h1_le⟩ := hn₀ n hn
    have hne : (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ)))).Nonempty :=
      Finset.card_pos.mp hcard_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hcomp := finsetProb_not hne
      (fun H ↦ (gap / 3) * (n : ℝ) ≤
        ((nonTreeEdges H K).card : ℝ) - ((nonTreeVerts H K).card : ℝ))
    have hbad_le : finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ ¬ ((gap / 3) * (n : ℝ) ≤
          ((nonTreeEdges H K).card : ℝ) - ((nonTreeVerts H K).card : ℝ))) ≤ ε := by
      have himp : finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
          (fun H ↦ ¬ ((gap / 3) * (n : ℝ) ≤
            ((nonTreeEdges H K).card : ℝ) - ((nonTreeVerts H K).card : ℝ))) ≤
          finsetProb (erHypergraphs 2 n (Nat.floor (lam * (n : ℝ))))
            (fun H ↦ ∃ s ∈ Finset.Icc 1 K, gap / (3 * (K : ℝ)) ≤
              |(treeCompCount H s : ℝ) / (n : ℝ) - treeCompDensity lam s|) := by
        refine finsetProb_mono _ fun H hH hnot ↦ ?_
        by_contra hall
        push Not at hall
        apply hnot
        rw [card_nonTreeEdges_sub_card_nonTreeVerts, mem_erHypergraphs_iff.mp hH]
        have hsum_lo : ∑ s ∈ Finset.Icc 1 K, (treeCompCount H s : ℝ) ≥
            (∑ s ∈ Finset.Icc 1 K, treeCompDensity lam s - gap / 3) * (n : ℝ) := by
          have hterm : ∀ s ∈ Finset.Icc 1 K,
              (treeCompDensity lam s - gap / (3 * (K : ℝ))) * (n : ℝ) ≤
                (treeCompCount H s : ℝ) := by
            intro s hs
            have habs := hall s hs
            have h1 : treeCompDensity lam s - gap / (3 * (K : ℝ)) ≤
                (treeCompCount H s : ℝ) / (n : ℝ) := by
              linarith [(abs_lt.mp habs).1]
            exact (le_div_iff₀ hn_pos).mp h1
          have hs_le := Finset.sum_le_sum hterm
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            show K + 1 - 1 = K by omega, nsmul_eq_mul] at hs_le
          have hKcancel : (K : ℝ) * (gap / (3 * (K : ℝ))) = gap / 3 := by
            have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
            field_simp [hKr]
          rwa [hKcancel] at hs_le
        have hfl := Nat.sub_one_lt_floor (lam * (n : ℝ))
        have hgap_def : ∑ s ∈ Finset.Icc 1 K, treeCompDensity lam s = 1 - lam + gap := by
          dsimp only [gap]; ring
        rw [hgap_def] at hsum_lo
        nlinarith
      exact himp.trans ((finsetProb_exists_le _ _ _).trans hsum_lt.le)
    linarith

end TreeComponents

end Papers.arxiv_2203_15496
