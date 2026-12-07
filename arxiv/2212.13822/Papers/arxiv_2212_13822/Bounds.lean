module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni, "Hypergraphs with Polynomial
Representation: Introducing r-splits", arXiv:2212.13822 (v3), https://arxiv.org/abs/2212.13822.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2212_13822.Orthogonality
public import Papers.arxiv_2212_13822.PolynomialRep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Cross-Free Hypergraphs and Representation Bounds

This module formalizes Section 4 (and the restated Theorems 2–3 from Section 1.2) of Pitois,
Haddad, Seba, and Togni, *Hypergraphs with Polynomial Representation: Introducing $r$-splits*
(`arXiv:2212.13822v3`), establishing:

* Singleton $r$-closures (`Papers.arxiv_2212_13822.rClosure_singleton`) and the $r$-orthogonality
  closure equivalence (`Papers.arxiv_2212_13822.isROrthogonal_iff_rClosure_pair_eq_union`).
* Union decomposition (`Papers.arxiv_2212_13822.IsRCrossFree.rClosure_eq_biUnion_singleton`,
  `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_eq`), closure cardinality upper bounds
  (`Papers.arxiv_2212_13822.IsRCrossFree.rClosure_size_le`), and core-difference inequalities
  (`Papers.arxiv_2212_13822.IsRCrossFree.size_sdiff_rClosure_empty`) for $r$-cross-free
  hypergraphs.
* Invariance of $r$-cross-freeness under $\langle \cdot \rangle_r$
  (`Papers.arxiv_2212_13822.isRCrossFree_rClosure_iff`).
* Representation transfer and $\mathcal{O}(n^{r+1})$ upper bound for $r$-cross-free hypergraphs
  (`Papers.arxiv_2212_13822.exists_size_le_of_isKr_of_isRCrossFree_of_omega`,
  `Papers.arxiv_2212_13822.IsRCrossFree.size_le_pow`,
  `Papers.arxiv_2212_13822.exists_size_le_pow_of_isRCrossFree` — Theorem 2).
* Explicit modular hypergraph family `Papers.arxiv_2212_13822.lowerBoundHypergraph` achieving
  $\Omega(n^r)$ representation lower bounds
  (`Papers.arxiv_2212_13822.exists_isRCrossFree_family_omega`,
  `Papers.arxiv_2212_13822.exists_isRCrossFree_isRClosed_omega_rep` — Theorem 3).

## Source correspondence

*  (`introducing-r-splits.tex`):
  `Papers.arxiv_2212_13822.rClosure_singleton`,
  `Papers.arxiv_2212_13822.mem_rClosure_singleton_iff`.
* : `Papers.arxiv_2212_13822.union`,
  `Papers.arxiv_2212_13822.isROrthogonal_iff_rClosure_pair_eq_union`.
* :
  `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_eq_biUnion_singleton`.
* : `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_eq`,
  `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_size_le_binomial`,
  `Papers.arxiv_2212_13822.IsRCrossFree.rClosure_size_le`.
* :
  `Papers.arxiv_2212_13822.IsRCrossFree.size_sdiff_rClosure_empty`.
* : `Papers.arxiv_2212_13822.isRCrossFree_rClosure_iff`.
* Unnumbered Theorem (lines 1311–1314):
  `Papers.arxiv_2212_13822.IsRCrossFree.size_le_of_isKr_of_rep_bound`,
  `Papers.arxiv_2212_13822.exists_size_le_of_isKr_of_isRCrossFree_of_omega`.
*  (Theorem 2, lines 553–557 and 1322–1323):
  `Papers.arxiv_2212_13822.IsRCrossFree.size_le_pow`,
  `Papers.arxiv_2212_13822.exists_size_le_pow_of_isRCrossFree`.
*  (lines 1327–1330):
  `Papers.arxiv_2212_13822.lowerBoundCoreHypergraph`,
  `Papers.arxiv_2212_13822.lowerBoundHypergraph`,
  `Papers.arxiv_2212_13822.exists_isRCrossFree_family_omega`.
*  (Theorem 3, lines 559–563) and Unnumbered Theorem (lines 1371–1373):
  `Papers.arxiv_2212_13822.exists_isRCrossFree_isRClosed_omega_rep`,
  `Papers.arxiv_2212_13822.theorem3_r1_n6_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13822

open Hypergraph

section UnionAndSingletonClosure

variable {V : Type*}

/-- Binary union of two hypergraphs: union of vertex sets and union of hyperedge sets. -/
@[expose]
def union (H₁ H₂ : Hypergraph V) : Hypergraph V where
  vertexSet := V(H₁) ∪ V(H₂)
  edgeSet := E(H₁) ∪ E(H₂)
  subset_vertexSet_of_mem_edgeSet' _ he :=
    he.elim
      (fun h ↦ (H₁.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left)
      (fun h ↦ (H₂.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_right)

/-- Definitional unfolding of `union`. -/
lemma union_def (H₁ H₂ : Hypergraph V) :
    union H₁ H₂ = ⟨V(H₁) ∪ V(H₂), E(H₁) ∪ E(H₂), fun _ he ↦
      he.elim
        (fun h ↦ (H₁.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left)
        (fun h ↦ (H₂.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_right)⟩ := rfl

/-- The vertex set of `union H₁ H₂` is `V(H₁) ∪ V(H₂)`. -/
@[simp]
theorem union_vertexSet (H₁ H₂ : Hypergraph V) : V(union H₁ H₂) = V(H₁) ∪ V(H₂) := rfl

/-- The hyperedge set of `union H₁ H₂` is `E(H₁) ∪ E(H₂)`. -/
@[simp]
theorem union_edgeSet (H₁ H₂ : Hypergraph V) : E(union H₁ H₂) = E(H₁) ∪ E(H₂) := rfl

/-- Membership characterization for `E(union H₁ H₂)`. -/
@[grind =]
theorem mem_union_edgeSet_iff {H₁ H₂ : Hypergraph V} {A : Set V} :
    A ∈ E(union H₁ H₂) ↔ A ∈ E(H₁) ∨ A ∈ E(H₂) := Iff.rfl

private lemma isKr_emptyClosureUnionPair [Finite V] (r : ℕ) (A : Set V) :
    IsKr (ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, Aᶜ})) r := by
  rw [isKr_ofEdgeSet_iff, isKrEdgeSet_def]
  refine ⟨fun X hX ↦ Or.inl (mem_rClosure_of_ncard_le r _ hX), ?_, ?_⟩
  · rintro C (hC | hC)
    · exact Or.inl (compl_mem_rClosure hC)
    · rcases hC with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (compl_compl A))
  · intro C hC D hD hinter
    by_cases hCsmall : C.ncard ≤ r
    · have hsub : C ∩ D = C := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (hCsmall.trans hinter) (Set.toFinite C)
      have hunion : C ∪ D = D := Set.union_eq_right.mpr (hsub ▸ Set.inter_subset_right)
      simpa [hunion] using hD
    by_cases hDsmall : D.ncard ≤ r
    · have hsub : C ∩ D = D := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
        (hDsmall.trans hinter) (Set.toFinite D)
      have hunion : C ∪ D = C := Set.union_eq_left.mpr (hsub ▸ Set.inter_subset_left)
      simpa [hunion] using hC
    by_cases hCcompl : Cᶜ.ncard ≤ r
    · exact Or.inl ((isKr_rClosure r _).mem_of_compl_ncard_le
        ((Set.ncard_le_ncard (compl_le_compl Set.subset_union_left) (Set.toFinite _)).trans
          hCcompl))
    by_cases hDcompl : Dᶜ.ncard ≤ r
    · exact Or.inl ((isKr_rClosure r _).mem_of_compl_ncard_le
        ((Set.ncard_le_ncard (compl_le_compl Set.subset_union_right) (Set.toFinite _)).trans
          hDcompl))
    have hCE : C ∈ E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, Aᶜ} := hC
    have hDE : D ∈ E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, Aᶜ} := hD
    simp only [Set.mem_union, mem_rClosure_trivialOn_univ_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, hCsmall, hCcompl, or_self, false_or, hDsmall, hDcompl] at hCE hDE
    rcases hCE with hCA | hCA <;> rcases hDE with hDA | hDA
    · rw [hCA, hDA]
      simp
    · have hu : A ∪ Aᶜ = Set.univ := Set.union_compl_self A
      rw [hCA, hDA, hu]
      exact Or.inl ((isKr_rClosure r _).mem_of_compl_ncard_le (by simp))
    · have hu : Aᶜ ∪ A = Set.univ := Set.compl_union_self A
      rw [hCA, hDA, hu]
      exact Or.inl ((isKr_rClosure r _).mem_of_compl_ncard_le (by simp))
    · rw [hCA, hDA]
      simp

/-- Lemma: on a finite vertex type `V`, the $r$-closure of
the singleton hypergraph `{A}` equals `\clh{\emptyset} \cup \{A, \overline{A}\}`. -/
theorem rClosure_singleton [Finite V] (r : ℕ) (A : Set V) :
    rClosure r (ofEdgeSet {A}) =
      ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, Aᶜ}) := by
  let H' : Hypergraph V :=
    ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, Aᶜ})
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (ofEdgeSet {A}).IsSubhypergraph H' := by
      refine ⟨Set.Subset.rfl, ?_⟩
      intro C hC
      rw [ofEdgeSet_edgeSet, Set.mem_singleton_iff] at hC
      simp [H', hC]
    exact (rClosure_min hsub (isKr_emptyClosureUnionPair r A)).2
  · rintro C (hC | hC)
    · have hsub0 : (trivialOn (Set.univ : Set V)).IsSubhypergraph (ofEdgeSet {A}) :=
        ⟨Set.Subset.rfl, Set.empty_subset _⟩
      exact (rClosure_mono hsub0).2 hC
    · have hA : A ∈ E(rClosure r (ofEdgeSet {A})) :=
        mem_rClosure_of_mem (H := ofEdgeSet {A}) rfl
      rcases hC with rfl | rfl
      · exact hA
      · exact compl_mem_rClosure hA

/-- Membership characterization for `E(rClosure r (ofEdgeSet {A}))`. -/
theorem mem_rClosure_singleton_iff [Finite V] {r : ℕ} {A C : Set V} :
    C ∈ E(rClosure r (ofEdgeSet {A})) ↔
      (C.ncard ≤ r ∨ Cᶜ.ncard ≤ r) ∨ C = A ∨ C = Aᶜ := by
  rw [rClosure_singleton, ofEdgeSet_edgeSet, Set.mem_union, mem_rClosure_trivialOn_univ_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Lemma: two vertex sets `A` and `B` are $r$-orthogonal if
and only if `\clh{\{A, B\}} = \clh{\{A\}} \cup \clh{\{B\}}`. -/
theorem isROrthogonal_iff_rClosure_pair_eq_union [Finite V] (r : ℕ) (A B : Set V) :
    IsROrthogonal r A B ↔
      rClosure r (ofEdgeSet {A, B}) =
        union (rClosure r (ofEdgeSet {A})) (rClosure r (ofEdgeSet {B})) := by
  have hunion : union (rClosure r (ofEdgeSet {A})) (rClosure r (ofEdgeSet {B})) =
      rCircClosure r (ofEdgeSet {A, B}) := by
    refine Hypergraph.ext (by simp) ?_
    rw [union_edgeSet, rClosure_singleton, rClosure_singleton, rCircClosure_pair]
    simp only [ofEdgeSet_edgeSet]
    ext C
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [isROrthogonal_iff, hunion]

end UnionAndSingletonClosure

section CrossFreeStructure

variable {V : Type*}

/-- Lemma: if `H` is $r$-cross-free on a finite vertex type
`V` and has at least one hyperedge, then `\clh{H} = \bigcup_{A \in E(H)} \clh{\{A\}}`. -/
theorem IsRCrossFree.rClosure_eq_biUnion_singleton [Finite V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) (hne : E(H).Nonempty) :
    rClosure r H = ofEdgeSet (⋃ A ∈ E(H), E(rClosure r (ofEdgeSet {A}))) := by
  let UE : Set (Set V) := ⋃ A ∈ E(H), E(rClosure r (ofEdgeSet {A}))
  let U : Hypergraph V := ofEdgeSet UE
  have hUE_sub : UE ⊆ E(rClosure r H) := by
    intro C hC
    rw [Set.mem_iUnion₂] at hC
    obtain ⟨A, hA, hCA⟩ := hC
    have hsubA : E(ofEdgeSet {A}) ⊆ E(H) := Set.singleton_subset_iff.mpr hA
    exact (rClosureOp V r).monotone hsubA hCA
  have hUKr : IsKr U r := by
    rw [isKr_ofEdgeSet_iff, isKrEdgeSet_def]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      obtain ⟨A, hA⟩ := hne
      exact Set.mem_iUnion₂.mpr ⟨A, hA, mem_rClosure_of_ncard_le r _ hX⟩
    · intro C hC
      change C ∈ UE at hC
      rw [Set.mem_iUnion₂] at hC
      obtain ⟨A, hA, hCA⟩ := hC
      exact Set.mem_iUnion₂.mpr ⟨A, hA, compl_mem_rClosure hCA⟩
    · intro C hC D hD hinter
      change C ∈ UE at hC
      change D ∈ UE at hD
      rw [Set.mem_iUnion₂] at hC hD
      obtain ⟨A', hA', hCA'⟩ := hC
      obtain ⟨B', hB', hDB'⟩ := hD
      by_cases hCempty : C ∈ E(rClosure r (trivialOn (Set.univ : Set V)))
      · rw [mem_rClosure_trivialOn_univ_iff] at hCempty
        rcases hCempty with hCsmall | hCcompl
        · have hsub : C ∩ D = C := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
            (hCsmall.trans hinter) (Set.toFinite C)
          have hunion : C ∪ D = D := Set.union_eq_right.mpr (hsub ▸ Set.inter_subset_right)
          rw [hunion]
          exact Set.mem_iUnion₂.mpr ⟨B', hB', hDB'⟩
        · have hcompl : (C ∪ D)ᶜ.ncard ≤ r :=
            (Set.ncard_le_ncard (compl_le_compl Set.subset_union_left) (Set.toFinite _)).trans
              hCcompl
          exact Set.mem_iUnion₂.mpr
            ⟨A', hA', (isKr_rClosure r _).mem_of_compl_ncard_le hcompl⟩
      · have hortho : IsROrthogonal r A' B' := (isRCrossFree_iff.mp hH) A' hA' B' hB'
        have hpair : rClosure r (ofEdgeSet {A', B'}) =
            union (rClosure r (ofEdgeSet {A'})) (rClosure r (ofEdgeSet {B'})) :=
          (isROrthogonal_iff_rClosure_pair_eq_union r A' B').mp hortho
        have hCp : C ∈ E(rClosure r (ofEdgeSet {A', B'})) := by
          rw [hpair]
          exact Or.inl hCA'
        have hDp : D ∈ E(rClosure r (ofEdgeSet {A', B'})) := by
          rw [hpair]
          exact Or.inr hDB'
        have hunion : C ∪ D ∈ E(rClosure r (ofEdgeSet {A', B'})) :=
          union_mem_rClosure hCp hDp hinter
        rw [hpair, mem_union_edgeSet_iff] at hunion
        rcases hunion with hL | hR
        · exact Set.mem_iUnion₂.mpr ⟨A', hA', hL⟩
        · exact Set.mem_iUnion₂.mpr ⟨B', hB', hR⟩
  have hH_sub_U : E(H) ⊆ UE := fun A hA ↦
    Set.mem_iUnion₂.mpr ⟨A, hA, mem_rClosure_of_mem (H := ofEdgeSet {A}) rfl⟩
  have hrcl_sub : E(rClosure r H) ⊆ UE :=
    (rClosureOp V r).closure_min hH_sub_U (isKr_ofEdgeSet_iff.mp hUKr)
  exact Hypergraph.ext rfl (Set.Subset.antisymm hrcl_sub hUE_sub)

/-- Lemma (, equality part): for any $r$-cross-free
hypergraph `H` on a finite vertex type `V`,
`\clh{H} = \clh{\emptyset} \cup \bigcup_{A \in E(H)} \{A, \overline{A}\}`. -/
theorem IsRCrossFree.rClosure_eq [Finite V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) :
    rClosure r H =
      ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪
        ⋃ A ∈ E(H), ({A, Aᶜ} : Set (Set V))) := by
  by_cases hne : E(H).Nonempty
  · rw [hH.rClosure_eq_biUnion_singleton hne]
    refine Hypergraph.ext rfl ?_
    ext C
    simp only [ofEdgeSet_edgeSet, Set.mem_union, Set.mem_iUnion, rClosure_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨A, hA, hC | hC⟩
      · exact Or.inl hC
      · exact Or.inr ⟨A, hA, hC⟩
    · rintro (hC | ⟨A, hA, hC⟩)
      · obtain ⟨A, hA⟩ := hne
        exact ⟨A, hA, Or.inl hC⟩
      · exact ⟨A, hA, Or.inr hC⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcl : rClosure r H = rClosure r (trivialOn (Set.univ : Set V)) := by
      refine Hypergraph.ext rfl ?_
      simp [rClosure_def, hne]
    rw [hcl]
    refine Hypergraph.ext rfl ?_
    ext C
    simp [hne]

private noncomputable def smallFinsets (V : Type*) [Fintype V] (r : ℕ) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (fun s ↦ s.card ≤ r)

private lemma smallFinsets_card_le [Fintype V] (r : ℕ) :
    (smallFinsets V r).card ≤ ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i := by
  classical
  have hsub : smallFinsets V r ⊆
      (Finset.range (r + 1)).biUnion (fun i ↦ (Finset.univ : Finset V).powersetCard i) := by
    intro s hs
    rw [smallFinsets, Finset.mem_filter, Finset.mem_powerset] at hs
    rw [Finset.mem_biUnion]
    exact ⟨s.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2),
      Finset.mem_powersetCard.mpr ⟨hs.1, rfl⟩⟩
  calc
    (smallFinsets V r).card
      ≤ ((Finset.range (r + 1)).biUnion
          (fun i ↦ (Finset.univ : Finset V).powersetCard i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (r + 1), ((Finset.univ : Finset V).powersetCard i).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finset.card_powersetCard]

private lemma mem_coe_smallFinsets_of_ncard_le [Fintype V] {r : ℕ}
    {A : Set V} (hA : A.ncard ≤ r) :
    A ∈ (fun s : Finset V ↦ (s : Set V)) '' (smallFinsets V r : Set (Finset V)) := by
  classical
  have hAfin : A.Finite := Set.toFinite A
  have hcard : hAfin.toFinset.card ≤ r := by
    rwa [← Set.ncard_coe_finset, hAfin.coe_toFinset]
  rw [Set.mem_image]
  refine ⟨hAfin.toFinset, ?_, hAfin.coe_toFinset⟩
  rw [Finset.mem_coe, smallFinsets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ _, hcard⟩

/-- Binomial cardinality bound on `E(rClosure r (trivialOn Set.univ))`. -/
theorem rClosure_trivialOn_univ_size_le_binomial [Fintype V] (r : ℕ) :
    (rClosure r (trivialOn (Set.univ : Set V))).size ≤
      2 * ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i := by
  let S : Set (Set V) := (fun s : Finset V ↦ (s : Set V)) '' (smallFinsets V r : Set (Finset V))
  have hsub : E(rClosure r (trivialOn (Set.univ : Set V))) ⊆ S ∪ compl '' S := by
    intro A hA
    rw [mem_rClosure_trivialOn_univ_iff] at hA
    rcases hA with hle | hcle
    · exact Or.inl (mem_coe_smallFinsets_of_ncard_le hle)
    · exact Or.inr ⟨Aᶜ, mem_coe_smallFinsets_of_ncard_le hcle, compl_compl A⟩
  have hScard : S.ncard ≤ (smallFinsets V r).card := by
    calc
      S.ncard
        ≤ (smallFinsets V r : Set (Finset V)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = (smallFinsets V r).card := Set.ncard_coe_finset _
  have hnc : E(rClosure r (trivialOn (Set.univ : Set V))).ncard ≤ 2 * (smallFinsets V r).card := by
    calc
      E(rClosure r (trivialOn (Set.univ : Set V))).ncard
        ≤ (S ∪ compl '' S).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ S.ncard + (compl '' S).ncard := Set.ncard_union_le S (compl '' S)
      _ ≤ S.ncard + S.ncard := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite S)) _
      _ ≤ (smallFinsets V r).card + (smallFinsets V r).card := Nat.add_le_add hScard hScard
      _ = 2 * (smallFinsets V r).card := by omega
  rw [size_def]
  exact hnc.trans (Nat.mul_le_mul_left 2 (smallFinsets_card_le r))

/-- Polynomial cardinality bound on `E(rClosure r (trivialOn Set.univ))` when `V` is nonempty. -/
theorem rClosure_trivialOn_univ_size_le [Fintype V] [Nonempty V] (r : ℕ) :
    (rClosure r (trivialOn (Set.univ : Set V))).size ≤ 2 * (r + 1) * (Fintype.card V) ^ r := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hsum : ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i ≤
      (r + 1) * (Fintype.card V) ^ r := by
    calc
      ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i
        ≤ ∑ _i ∈ Finset.range (r + 1), (Fintype.card V) ^ r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (Nat.choose_le_pow (Fintype.card V) i).trans
            (Nat.pow_le_pow_right hpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ = (r + 1) * (Fintype.card V) ^ r := by simp
  calc
    (rClosure r (trivialOn (Set.univ : Set V))).size
      ≤ 2 * ∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i :=
        rClosure_trivialOn_univ_size_le_binomial r
    _ ≤ 2 * ((r + 1) * (Fintype.card V) ^ r) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * (r + 1) * (Fintype.card V) ^ r := (Nat.mul_assoc 2 (r + 1) _).symm

private lemma biUnion_pair_compl_eq (E : Set (Set V)) :
    (⋃ A ∈ E, ({A, Aᶜ} : Set (Set V))) = E ∪ compl '' E := by
  ext B
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop,
    Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨A, hA, rfl | rfl⟩
    · exact Or.inl hA
    · exact Or.inr ⟨A, hA, rfl⟩
  · rintro (hB | ⟨A, hA, rfl⟩)
    · exact ⟨B, hB, Or.inl rfl⟩
    · exact ⟨A, hA, Or.inr rfl⟩

/-- Binomial closure cardinality bound for any $r$-cross-free hypergraph on a finite vertex
type `V`. -/
theorem IsRCrossFree.rClosure_size_le_binomial [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) :
    (rClosure r H).size ≤
      2 * (∑ i ∈ Finset.range (r + 1), (Fintype.card V).choose i) + 2 * H.size := by
  rw [size_def, hH.rClosure_eq, ofEdgeSet_edgeSet, biUnion_pair_compl_eq]
  have h1 := Set.ncard_union_le
    E(rClosure r (trivialOn (Set.univ : Set V))) (E(H) ∪ compl '' E(H))
  have h2 : (E(H) ∪ compl '' E(H)).ncard ≤ 2 * H.size := by
    calc
      (E(H) ∪ compl '' E(H)).ncard
        ≤ E(H).ncard + (compl '' E(H)).ncard := Set.ncard_union_le E(H) (compl '' E(H))
      _ ≤ E(H).ncard + E(H).ncard := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
      _ = 2 * H.size := by
        rw [size_def]
        omega
  exact h1.trans (Nat.add_le_add (rClosure_trivialOn_univ_size_le_binomial r) h2)

/-- Lemma (, cardinality bound): for any $r$-cross-free
hypergraph `H` on a finite nonempty vertex type `V`,
`|\clh{H}| \le 2(r + 1) n^r + 2|H|`. -/
theorem IsRCrossFree.rClosure_size_le [Fintype V] [Nonempty V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) :
    (rClosure r H).size ≤ 2 * (r + 1) * (Fintype.card V) ^ r + 2 * H.size := by
  rw [size_def, hH.rClosure_eq, ofEdgeSet_edgeSet, biUnion_pair_compl_eq]
  have h1 := Set.ncard_union_le
    E(rClosure r (trivialOn (Set.univ : Set V))) (E(H) ∪ compl '' E(H))
  have h2 : (E(H) ∪ compl '' E(H)).ncard ≤ 2 * H.size := by
    calc
      (E(H) ∪ compl '' E(H)).ncard
        ≤ E(H).ncard + (compl '' E(H)).ncard := Set.ncard_union_le E(H) (compl '' E(H))
      _ ≤ E(H).ncard + E(H).ncard := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
      _ = 2 * H.size := by
        rw [size_def]
        omega
  exact h1.trans (Nat.add_le_add (rClosure_trivialOn_univ_size_le r) h2)

/-- Lemma: for any $r$-cross-free hypergraph `H` on a
finite vertex type `V`,
`|H \setminus \clh{\emptyset}| \le |\clh{H} \setminus \clh{\emptyset}| \le
2 |H \setminus \clh{\emptyset}|`. -/
theorem IsRCrossFree.size_sdiff_rClosure_empty [Finite V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) :
    (E(H) \ E(rClosure r (trivialOn (Set.univ : Set V)))).ncard ≤
      (E(rClosure r H) \ E(rClosure r (trivialOn (Set.univ : Set V)))).ncard ∧
    (E(rClosure r H) \ E(rClosure r (trivialOn (Set.univ : Set V)))).ncard ≤
      2 * (E(H) \ E(rClosure r (trivialOn (Set.univ : Set V)))).ncard := by
  let E₀ : Set (Set V) := E(rClosure r (trivialOn (Set.univ : Set V)))
  let E' : Set (Set V) := E(H) \ E₀
  let U' : Set (Set V) := E' ∪ compl '' E'
  have hE₀_compl : ∀ {B : Set V}, B ∈ E₀ ↔ Bᶜ ∈ E₀ := fun {B} ↦ by
    constructor
    · exact compl_mem_rClosure
    · intro hBc
      simpa [E₀, compl_compl] using compl_mem_rClosure hBc
  have hsdiff_eq : E(rClosure r H) \ E₀ = U' := by
    rw [hH.rClosure_eq, ofEdgeSet_edgeSet, biUnion_pair_compl_eq]
    ext B
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image, U', E']
    constructor
    · rintro ⟨(hB0 | hBH | ⟨A, hAH, rfl⟩), hnB0⟩
      · exact absurd hB0 hnB0
      · exact Or.inl ⟨hBH, hnB0⟩
      · refine Or.inr ⟨A, ⟨hAH, fun hA0 ↦ hnB0 (hE₀_compl.mp hA0)⟩, rfl⟩
    · rintro (⟨hBH, hnB0⟩ | ⟨A, ⟨hAH, hnA0⟩, rfl⟩)
      · exact ⟨Or.inr (Or.inl hBH), hnB0⟩
      · exact ⟨Or.inr (Or.inr ⟨A, hAH, rfl⟩), fun hAc0 ↦ hnA0 (hE₀_compl.mpr hAc0)⟩
  change E'.ncard ≤ (E(rClosure r H) \ E₀).ncard ∧
    (E(rClosure r H) \ E₀).ncard ≤ 2 * E'.ncard
  rw [hsdiff_eq]
  refine ⟨Set.ncard_le_ncard Set.subset_union_left (Set.toFinite U'), ?_⟩
  calc
    U'.ncard
      ≤ E'.ncard + (compl '' E').ncard := Set.ncard_union_le E' (compl '' E')
    _ ≤ E'.ncard + E'.ncard := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite E')) _
    _ = 2 * E'.ncard := by omega

/-- Lemma: on a finite vertex type `V`, `\clh{H}` is
$r$-cross-free if and only if `H` is $r$-cross-free. -/
theorem isRCrossFree_rClosure_iff [Finite V] (r : ℕ) (H : Hypergraph V) :
    IsRCrossFree (rClosure r H) r ↔ IsRCrossFree H r := by
  refine ⟨fun hcl ↦ hcl.mono (isSubhypergraph_rClosure r H), fun hH ↦ ?_⟩
  rw [isRCrossFree_iff]
  intro A hA B hB
  rw [hH.rClosure_eq, ofEdgeSet_edgeSet, biUnion_pair_compl_eq] at hA hB
  have hmem_empty : ∀ C ∈ E(rClosure r (trivialOn (Set.univ : Set V))),
      ∀ D : Set V, IsROrthogonal r C D := by
    intro C hC D
    rw [mem_rClosure_trivialOn_univ_iff] at hC
    rcases hC with hle | hcle
    · exact isROrthogonal_of_ncard_le hle
    · simpa [compl_compl] using (isROrthogonal_of_ncard_le hcle).compl_left
  rcases hA with hA0 | hA'
  · exact hmem_empty A hA0 B
  rcases hB with hB0 | hB'
  · exact (hmem_empty B hB0 A).symm
  obtain ⟨A', hA'H, hAA'⟩ : ∃ A' ∈ E(H), A = A' ∨ A = A'ᶜ := by
    rcases hA' with hAH | ⟨A', hA'H, rfl⟩
    · exact ⟨A, hAH, Or.inl rfl⟩
    · exact ⟨A', hA'H, Or.inr rfl⟩
  obtain ⟨B', hB'H, hBB'⟩ : ∃ B' ∈ E(H), B = B' ∨ B = B'ᶜ := by
    rcases hB' with hBH | ⟨B', hB'H, rfl⟩
    · exact ⟨B, hBH, Or.inl rfl⟩
    · exact ⟨B', hB'H, Or.inr rfl⟩
  exact ((isRCrossFree_iff.mp hH) A' hA'H B' hB'H).compl_cases hAA' hBB'

end CrossFreeStructure

section RepresentationBounds

variable {V : Type*}

/-- Unnumbered Theorem (Section 4.2, finite transfer form): if every hypergraph in
`\mathbb{K}_r(n)` admits an $r$-closure generator of size at most `f n`, then every
$r$-cross-free hypergraph `H ∈ \mathbb{K}_r(n)` satisfies `H.size ≤ 2(r + 1)n^r + 2 f n`. -/
theorem IsRCrossFree.size_le_of_isKr_of_rep_bound [Fintype V] [Nonempty V]
    {H : Hypergraph V} {r : ℕ} (_hKr : IsKr H r) (hcf : IsRCrossFree H r)
    (f : ℕ → ℕ)
    (hrep : ∃ H' : Hypergraph V, rClosure r H' = H ∧ H'.size ≤ f (Fintype.card V)) :
    H.size ≤ 2 * (r + 1) * (Fintype.card V) ^ r + 2 * f (Fintype.card V) := by
  obtain ⟨H', hcl, hsz⟩ := hrep
  have hcf' : IsRCrossFree H' r :=
    (isRCrossFree_rClosure_iff r H').mp (hcl ▸ hcf)
  have hbound := hcf'.rClosure_size_le
  rw [hcl] at hbound
  exact hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsz) _)

/-- Unnumbered Theorem (Section 4.2, lines 1311–1314, asymptotic transfer form): if every
hypergraph `H ∈ \mathbb{K}_r(n)` is generated under `\clh{\cdot}` by at most `f n` hyperedges and
`f n = \Omega(n^r)`, then every $r$-cross-free hypergraph `H ∈ \mathbb{K}_r(n)` satisfies
`|H| = \mathcal{O}(f n)`. -/
theorem exists_size_le_of_isKr_of_isRCrossFree_of_omega (r : ℕ) (f : ℕ → ℚ)
    (homega : ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℚ) ^ r ≤ f n)
    (hrep : ∀ {V : Type} [Fintype V] (K : Hypergraph V), IsKr K r →
      ∃ H' : Hypergraph V, rClosure r H' = K ∧ (H'.size : ℚ) ≤ f (Fintype.card V)) :
    ∃ C : ℚ, 0 < C ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V], N ≤ Fintype.card V →
      ∀ H : Hypergraph V, IsKr H r → IsRCrossFree H r →
        (H.size : ℚ) ≤ C * f (Fintype.card V) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := homega
  have hrpos : (0 : ℚ) < (r : ℚ) + 1 := by exact_mod_cast Nat.succ_pos r
  have hCpos : 0 < 2 * ((r : ℚ) + 1) / c + 2 :=
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (by norm_num) hrpos.le) hc.le) (by norm_num)
  refine ⟨2 * ((r : ℚ) + 1) / c + 2, hCpos, max N₀ 1,
    fun {V} _ hn H hKr hcf ↦ ?_⟩
  have hn1 : 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn1
  have hn0 : N₀ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  obtain ⟨H', hcl, hsz⟩ := hrep H hKr
  have hcf' : IsRCrossFree H' r := (isRCrossFree_rClosure_iff r H').mp (hcl ▸ hcf)
  have hbound : H.size ≤ 2 * (r + 1) * (Fintype.card V) ^ r + 2 * H'.size := by
    simpa [hcl] using hcf'.rClosure_size_le
  have hboundQ : (H.size : ℚ) ≤
      2 * ((r : ℚ) + 1) * (Fintype.card V : ℚ) ^ r + 2 * (H'.size : ℚ) := by
    exact_mod_cast hbound
  have hpowQ : (Fintype.card V : ℚ) ^ r ≤ (1 / c) * f (Fintype.card V) := by
    have h1 := hN₀ (Fintype.card V) hn0
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  calc
    (H.size : ℚ)
      ≤ 2 * ((r : ℚ) + 1) * (Fintype.card V : ℚ) ^ r + 2 * (H'.size : ℚ) := hboundQ
    _ ≤ 2 * ((r : ℚ) + 1) * ((1 / c) * f (Fintype.card V)) +
          2 * f (Fintype.card V) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsz (by norm_num))
        exact mul_le_mul_of_nonneg_left hpowQ (mul_nonneg (by norm_num) hrpos.le)
    _ = (2 * ((r : ℚ) + 1) / c + 2) * f (Fintype.card V) := by ring

/-- Theorem 2 (, explicit polynomial bound): every $r$-cross-free hypergraph
`H` on a finite nonempty vertex type `V` has at most `(2 * r + 4) * (Fintype.card V) ^ (r + 1)`
hyperedges. -/
theorem IsRCrossFree.size_le_pow [Fintype V] [Nonempty V] {H : Hypergraph V} {r : ℕ}
    (hH : IsRCrossFree H r) :
    H.size ≤ (2 * r + 4) * (Fintype.card V) ^ (r + 1) := by
  have hclKr : IsKr (rClosure r H) r := isKr_rClosure r H
  have hclCf : IsRCrossFree (rClosure r H) r := (isRCrossFree_rClosure_iff r H).mpr hH
  obtain ⟨H', hcl', _, hpow'⟩ := hclKr.exists_rClosure_eq_and_size_le
  have hcf' : IsRCrossFree H' r := (isRCrossFree_rClosure_iff r H').mp (hcl' ▸ hclCf)
  have hle_rcl : H.size ≤ (rClosure r H).size := by
    rw [size_def, size_def]
    exact Set.ncard_le_ncard (isSubhypergraph_rClosure r H).2 (Set.toFinite _)
  have hrcl_le : (rClosure r H).size ≤
      2 * (r + 1) * (Fintype.card V) ^ r + 2 * (Fintype.card V) ^ (r + 1) := by
    have h1 := hcf'.rClosure_size_le
    rw [hcl'] at h1
    exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpow') _)
  have hpow_mono : (Fintype.card V) ^ r ≤ (Fintype.card V) ^ (r + 1) :=
    Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ r)
  calc
    H.size
      ≤ (rClosure r H).size := hle_rcl
    _ ≤ 2 * (r + 1) * (Fintype.card V) ^ r + 2 * (Fintype.card V) ^ (r + 1) := hrcl_le
    _ ≤ 2 * (r + 1) * (Fintype.card V) ^ (r + 1) + 2 * (Fintype.card V) ^ (r + 1) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow_mono) _
    _ = (2 * r + 4) * (Fintype.card V) ^ (r + 1) := by ring

/-- Theorem 2 (, asymptotic form, lines 553–557 and 1322–1323): for every
`r : ℕ`, there exists `C > 0` such that every $r$-cross-free hypergraph `H` on a finite nonempty
vertex type `V` satisfies `(H.size : ℚ) ≤ C * (Fintype.card V : ℚ) ^ (r + 1)`. -/
theorem exists_size_le_pow_of_isRCrossFree (r : ℕ) :
    ∃ C : ℚ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (H : Hypergraph V),
        IsRCrossFree H r → (H.size : ℚ) ≤ C * (Fintype.card V : ℚ) ^ (r + 1) := by
  have hrpos : (0 : ℚ) < (r : ℚ) + 1 := by exact_mod_cast Nat.succ_pos r
  refine ⟨2 * (r : ℚ) + 4, by linarith, fun {V} _ _ H hH ↦ ?_⟩
  have hnat : H.size ≤ (2 * r + 4) * (Fintype.card V) ^ (r + 1) := hH.size_le_pow
  have hrat : (H.size : ℚ) ≤ (((2 * r + 4) * (Fintype.card V) ^ (r + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hrat
  exact hrat

end RepresentationBounds

section LowerBoundFamily

variable {V : Type*}

/-- Vertex type `(ZMod k × Fin (r + 1)) ⊕ Fin m` for the lower-bound hypergraph construction on
`n = k * (r + 1) + m` vertices. -/
abbrev LowerBoundVertex (r k m : ℕ) : Type :=
  (ZMod k × Fin (r + 1)) ⊕ Fin m

/-- Vertex-coloring map sending `v : Fin r → ZMod k` to the `(r + 1)`-tuple in
`ZMod k × Fin (r + 1)` whose coordinates sum to `0` in `ZMod k`. -/
@[expose]
def tupleVertex (r k : ℕ) (v : Fin r → ZMod k) : Fin (r + 1) → ZMod k × Fin (r + 1) :=
  Fin.snoc (fun i : Fin r ↦ (v i, i.castSucc)) (- ∑ i : Fin r, v i, Fin.last r)

private lemma tupleVertex_snd (r k : ℕ) (v : Fin r → ZMod k) (j : Fin (r + 1)) :
    (tupleVertex r k v j).2 = j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [tupleVertex]
  · simp [tupleVertex]

private lemma tupleVertex_injective (r k : ℕ) (v : Fin r → ZMod k) :
    Function.Injective (tupleVertex r k v) := by
  intro j₁ j₂ h
  have h2 := congrArg Prod.snd h
  rwa [tupleVertex_snd, tupleVertex_snd] at h2

/-- Modular `(r + 1)`-element hyperedge associated to `v : Fin r → ZMod k`. -/
@[expose]
def lowerBoundCoreEdge (r k : ℕ) (v : Fin r → ZMod k) : Set (ZMod k × Fin (r + 1)) :=
  Set.range (tupleVertex r k v)

private lemma lowerBoundCoreEdge_injective (r k : ℕ) :
    Function.Injective (lowerBoundCoreEdge r k) := by
  intro v w hvw
  ext i
  have hi : (v i, i.castSucc) ∈ lowerBoundCoreEdge r k v := ⟨i.castSucc, by simp [tupleVertex]⟩
  rw [hvw] at hi
  rw [lowerBoundCoreEdge] at hi
  obtain ⟨j, hj⟩ := hi
  have hj2 : j = i.castSucc := by
    have h2 := congrArg Prod.snd hj
    rwa [tupleVertex_snd] at h2
  subst hj2
  have h1 := congrArg Prod.fst hj
  simp only [tupleVertex, Fin.snoc_castSucc] at h1
  exact h1.symm

private lemma lowerBoundCoreEdge_ncard (r k : ℕ) (v : Fin r → ZMod k) :
    (lowerBoundCoreEdge r k v).ncard = r + 1 := by
  rw [lowerBoundCoreEdge, Set.ncard_range_of_injective (tupleVertex_injective r k v),
    Nat.card_fin]

private lemma lowerBoundCoreEdge_inter_ncard_le {r k : ℕ} (hr : 1 ≤ r)
    {v w : Fin r → ZMod k} (hvw : v ≠ w) :
    (lowerBoundCoreEdge r k v ∩ lowerBoundCoreEdge r k w).ncard ≤ r - 1 := by
  let I : Set (Fin (r + 1)) := {j : Fin (r + 1) | tupleVertex r k v j = tupleVertex r k w j}
  have hinter : lowerBoundCoreEdge r k v ∩ lowerBoundCoreEdge r k w = (tupleVertex r k v) '' I := by
    ext x
    simp only [lowerBoundCoreEdge, Set.mem_inter_iff, Set.mem_range, Set.mem_image, I]
    constructor
    · rintro ⟨⟨j₁, rfl⟩, ⟨j₂, hj₂⟩⟩
      have h : j₁ = j₂ := by
        have h2 := congrArg Prod.snd hj₂
        simpa [tupleVertex_snd] using h2.symm
      subst h
      exact ⟨j₁, hj₂.symm, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, ⟨j, hj.symm⟩⟩
  rw [hinter, Set.ncard_image_of_injective _ (tupleVertex_injective r k v)]
  by_contra! hgt
  have hrle : r ≤ I.ncard := by omega
  have hI_le : I.ncard ≤ r + 1 := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ I) (Set.toFinite _)
  have hcast : ∀ i : Fin r, i.castSucc ∈ I → v i = w i := by
    intro i hi
    have hi' : tupleVertex r k v i.castSucc = tupleVertex r k w i.castSucc := hi
    have h1 := congrArg Prod.fst hi'
    simpa [tupleVertex] using h1
  rcases eq_or_lt_of_le hI_le with hIeq | hIlt
  · have hIuniv : I = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ I) (by simp [hIeq]) (Set.toFinite _)
    exact hvw (funext fun i ↦ hcast i (hIuniv ▸ Set.mem_univ _))
  · have hIr : I.ncard = r := by omega
    have hIc : Iᶜ.ncard = 1 := by
      have hsum : I.ncard + Iᶜ.ncard = r + 1 := by
        simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl I
      omega
    by_cases hlast : Fin.last r ∈ I
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∈ Iᶜ :=
        (Set.ncard_pos (Set.toFinite Iᶜ)).mp (by omega)
      have hj₀_ne : j₀ ≠ Fin.last r := fun h ↦ hj₀ (h ▸ hlast)
      obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj₀_ne
      have hother : ∀ i : Fin r, i ≠ i₀ → v i = w i := by
        intro i hii₀
        refine hcast i ?_
        by_contra hiI
        have hsub : ({i₀.castSucc, i.castSucc} : Set (Fin (r + 1))) ⊆ Iᶜ := by
          rintro j (rfl | rfl)
          · exact hj₀
          · exact hiI
        have hpair : ({i₀.castSucc, i.castSucc} : Set (Fin (r + 1))).ncard = 2 :=
          Set.ncard_pair (Fin.castSucc_injective r |>.ne hii₀.symm)
        have hle2 := Set.ncard_le_ncard hsub (Set.toFinite Iᶜ)
        omega
      have hlast' : tupleVertex r k v (Fin.last r) = tupleVertex r k w (Fin.last r) := hlast
      have hsum_eq : ∑ i : Fin r, v i = ∑ i : Fin r, w i := by
        have h1 := congrArg Prod.fst hlast'
        simp only [tupleVertex, Fin.snoc_last] at h1
        exact neg_inj.mp h1
      have hsum_v : ∑ i : Fin r, v i = v i₀ + ∑ i ∈ Finset.univ.erase i₀, v i :=
        (Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀)).symm
      have hsum_w : ∑ i : Fin r, w i = w i₀ + ∑ i ∈ Finset.univ.erase i₀, w i :=
        (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)).symm
      have herase : ∑ i ∈ Finset.univ.erase i₀, v i = ∑ i ∈ Finset.univ.erase i₀, w i :=
        Finset.sum_congr rfl fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
      have hi₀_eq : v i₀ = w i₀ := by
        rw [hsum_v, hsum_w, herase] at hsum_eq
        exact add_right_cancel hsum_eq
      exact hvw (funext fun i ↦ if hi : i = i₀ then hi ▸ hi₀_eq else hother i hi)
    · have hIc_sub : Iᶜ ⊆ {Fin.last r} := by
        intro j hj
        by_contra hjne
        have hsub : ({Fin.last r, j} : Set (Fin (r + 1))) ⊆ Iᶜ := by
          rintro x (rfl | rfl)
          · exact hlast
          · exact hj
        have hpair : ({Fin.last r, j} : Set (Fin (r + 1))).ncard = 2 :=
          Set.ncard_pair (Ne.symm hjne)
        have hle2 := Set.ncard_le_ncard hsub (Set.toFinite Iᶜ)
        omega
      exact hvw (funext fun i ↦ hcast i (by
        by_contra hiI
        have hmem : i.castSucc = Fin.last r := Set.mem_singleton_iff.mp (hIc_sub hiI)
        exact Fin.castSucc_lt_last i |>.ne hmem))

private lemma isROrthogonal_of_ncard_eq_succ_of_inter_le [Finite V] {r : ℕ} (hr : 1 ≤ r)
    {A B : Set V} (hA : A.ncard = r + 1) (hB : B.ncard = r + 1)
    (hinter : (A ∩ B).ncard ≤ r - 1) :
    IsROrthogonal r A B := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  have hilt : (A ∩ B).ncard < r := by omega
  refine ⟨Or.inl hilt, ?_⟩
  have hs1 : (A \ B).ncard + (A ∩ B).ncard = r + 1 := by
    have hu : (A \ B) ∪ (A ∩ B) = A := Set.sdiff_union_inter A B
    have hd : Disjoint (A \ B) (A ∩ B) :=
      Set.disjoint_left.mpr fun _ ⟨_, hnB⟩ ⟨_, hB'⟩ ↦ hnB hB'
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu, hA]
  have hs2 : (B \ A).ncard + (B ∩ A).ncard = r + 1 := by
    have hu : (B \ A) ∪ (B ∩ A) = B := Set.sdiff_union_inter B A
    have hd : Disjoint (B \ A) (B ∩ A) :=
      Set.disjoint_left.mpr fun _ ⟨_, hnA⟩ ⟨_, hA'⟩ ↦ hnA hA'
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu, hB]
  have hcomm : (B ∩ A).ncard = (A ∩ B).ncard := by rw [Set.inter_comm]
  rcases Nat.lt_trichotomy (A ∩ B).ncard 1 with hm0 | hm1 | hm2
  · have hi0 : A ∩ B = ∅ := (Set.ncard_eq_zero (Set.toFinite (A ∩ B))).mp (by omega)
    exact Or.inr (Or.inl hi0)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · exact Or.inl (by omega)

/-- Core modular hypergraph `lowerBoundCoreHypergraph r k` on `ZMod k × Fin (r + 1)` with `k ^ r`
pairwise $r$-orthogonal hyperedges of size `r + 1` (Section 4.2, proof of Lemma
). -/
@[expose]
def lowerBoundCoreHypergraph (r k : ℕ) : Hypergraph (ZMod k × Fin (r + 1)) :=
  ofEdgeSet (Set.range (lowerBoundCoreEdge r k))

/-- Every hyperedge of `lowerBoundCoreHypergraph r k` has cardinality `r + 1`. -/
theorem lowerBoundCoreHypergraph_edge_ncard (r k : ℕ)
    {A : Set (ZMod k × Fin (r + 1))} (hA : A ∈ E(lowerBoundCoreHypergraph r k)) :
    A.ncard = r + 1 := by
  rw [lowerBoundCoreHypergraph, ofEdgeSet_edgeSet] at hA
  obtain ⟨v, rfl⟩ := hA
  exact lowerBoundCoreEdge_ncard r k v

/-- `lowerBoundCoreHypergraph r k` is $r$-cross-free for all `1 ≤ r` and `k ≥ 1`. -/
theorem isRCrossFree_lowerBoundCoreHypergraph {r k : ℕ} [NeZero k] (hr : 1 ≤ r) :
    IsRCrossFree (lowerBoundCoreHypergraph r k) r := by
  rw [isRCrossFree_iff]
  intro A hA B hB
  rw [lowerBoundCoreHypergraph, ofEdgeSet_edgeSet] at hA hB
  obtain ⟨v, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hB
  by_cases hvw : v = w
  · subst hvw
    exact isROrthogonal_self r _
  · exact isROrthogonal_of_ncard_eq_succ_of_inter_le hr
      (lowerBoundCoreEdge_ncard r k v) (lowerBoundCoreEdge_ncard r k w)
      (lowerBoundCoreEdge_inter_ncard_le hr hvw)

/-- `lowerBoundCoreHypergraph r k` has `k ^ r` hyperedges when `k ≥ 1`. -/
theorem lowerBoundCoreHypergraph_size (r k : ℕ) [NeZero k] :
    (lowerBoundCoreHypergraph r k).size = k ^ r := by
  rw [size_def, lowerBoundCoreHypergraph, ofEdgeSet_edgeSet,
    Set.ncard_range_of_injective (lowerBoundCoreEdge_injective r k)]
  simp

/-- Padded $n$-vertex hypergraph `lowerBoundHypergraph r k m` on `LowerBoundVertex r k m`
(`n = k * (r + 1) + m` vertices) obtained by embedding `lowerBoundCoreHypergraph r k` via
`Sum.inl`. -/
@[expose]
def lowerBoundHypergraph (r k m : ℕ) : Hypergraph (LowerBoundVertex r k m) :=
  ofEdgeSet ((fun A : Set (ZMod k × Fin (r + 1)) ↦ Sum.inl '' A) ''
    E(lowerBoundCoreHypergraph r k))

/-- Every hyperedge of `lowerBoundHypergraph r k m` has cardinality `r + 1`. -/
theorem lowerBoundHypergraph_edge_ncard (r k m : ℕ)
    {A : Set (LowerBoundVertex r k m)} (hA : A ∈ E(lowerBoundHypergraph r k m)) :
    A.ncard = r + 1 := by
  rw [lowerBoundHypergraph, ofEdgeSet_edgeSet] at hA
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  exact lowerBoundCoreHypergraph_edge_ncard r k hA₀

/-- `lowerBoundHypergraph r k m` is $r$-cross-free for all `1 ≤ r` and `k ≥ 1`. -/
theorem isRCrossFree_lowerBoundHypergraph {r k m : ℕ} [NeZero k] (hr : 1 ≤ r) :
    IsRCrossFree (lowerBoundHypergraph r k m) r := by
  rw [isRCrossFree_iff]
  intro A hA B hB
  rw [lowerBoundHypergraph, ofEdgeSet_edgeSet] at hA hB
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  rw [lowerBoundCoreHypergraph, ofEdgeSet_edgeSet] at hA₀ hB₀
  obtain ⟨v, rfl⟩ := hA₀
  obtain ⟨w, rfl⟩ := hB₀
  by_cases hvw : v = w
  · subst hvw
    exact isROrthogonal_self r _
  · have hinter : ((Sum.inl '' lowerBoundCoreEdge r k v : Set (LowerBoundVertex r k m)) ∩
        Sum.inl '' lowerBoundCoreEdge r k w).ncard ≤ r - 1 := by
      rw [← Set.image_inter Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact lowerBoundCoreEdge_inter_ncard_le hr hvw
    exact isROrthogonal_of_ncard_eq_succ_of_inter_le hr
      (by simpa [Set.ncard_image_of_injective _ Sum.inl_injective] using
        lowerBoundCoreEdge_ncard r k v)
      (by simpa [Set.ncard_image_of_injective _ Sum.inl_injective] using
        lowerBoundCoreEdge_ncard r k w)
      hinter

/-- `lowerBoundHypergraph r k m` has `k ^ r` hyperedges when `k ≥ 1`. -/
theorem lowerBoundHypergraph_size (r k m : ℕ) [NeZero k] :
    (lowerBoundHypergraph r k m).size = k ^ r := by
  rw [size_def, lowerBoundHypergraph, ofEdgeSet_edgeSet,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inl_injective)]
  exact lowerBoundCoreHypergraph_size r k

/-- Exact multiple-of-`(r + 1)` identity `(H.size : ℚ) = (1 / (r + 1 : ℚ) ^ r) * n ^ r` for
`lowerBoundCoreHypergraph r k` (matching lines 1367–1368 of the paper). -/
theorem lowerBoundCoreHypergraph_size_rat (r k : ℕ) [NeZero k] :
    ((lowerBoundCoreHypergraph r k).size : ℚ) =
      (1 / ((r : ℚ) + 1) ^ r) * (Fintype.card (ZMod k × Fin (r + 1)) : ℚ) ^ r := by
  rw [lowerBoundCoreHypergraph_size]
  have hcard : (Fintype.card (ZMod k × Fin (r + 1)) : ℚ) = (k : ℚ) * ((r : ℚ) + 1) := by
    simp
  have hrpos : ((r : ℚ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  rw [hcard, mul_pow, one_div, mul_comm ((k : ℚ) ^ r), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero r hrpos), one_mul]
  push_cast
  rfl

private lemma nat_le_two_mul_succ_mul_div (r n : ℕ) (hn : 2 * r + 2 ≤ n) :
    n ≤ (2 * r + 2) * (n / (r + 1)) := by
  let k : ℕ := n / (r + 1)
  let m : ℕ := n % (r + 1)
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by omega)
  have hm : m ≤ r := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos r))
  have hdiv : k * (r + 1) + m = n := Nat.div_add_mod' n (r + 1)
  calc
    n = k * (r + 1) + m := hdiv.symm
    _ ≤ k * (r + 1) + r := Nat.add_le_add_left hm _
    _ ≤ k * (r + 1) + k * (r + 1) := by nlinarith
    _ = (2 * r + 2) * k := by ring

/-- Lemma (, lines 1327–1330): for every `r > 0`, there exists an
infinite family `{H_n}` of $r$-cross-free hypergraphs (one `n`-vertex hypergraph for every
`n ≥ 2 * r + 2`) with `|H_n| = \Omega(n^r)` as `n \to \infty`. -/
theorem exists_isRCrossFree_family_omega {r : ℕ} (hr : 0 < r) :
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ V : Type, ∃ _ : Fintype V, Fintype.card V = n ∧
        ∃ H : Hypergraph V, IsRCrossFree H r ∧ c * (n : ℚ) ^ r ≤ (H.size : ℚ) := by
  have hrpos : (0 : ℚ) < 2 * (r : ℚ) + 2 := by exact_mod_cast (by omega : 0 < 2 * r + 2)
  have hden : (0 : ℚ) < (2 * (r : ℚ) + 2) ^ r := pow_pos hrpos r
  refine ⟨1 / (2 * (r : ℚ) + 2) ^ r, one_div_pos.mpr hden, 2 * r + 2, fun n hn ↦ ?_⟩
  let k : ℕ := n / (r + 1)
  let m : ℕ := n % (r + 1)
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by omega)
  have hk_ne : NeZero k := ⟨by omega⟩
  refine ⟨LowerBoundVertex r k m, inferInstance, ?_, lowerBoundHypergraph r k m,
    isRCrossFree_lowerBoundHypergraph hr, ?_⟩
  · have hdiv := Nat.div_add_mod' n (r + 1)
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact hdiv
  · rw [lowerBoundHypergraph_size]
    have hn_le : n ≤ (2 * r + 2) * k := nat_le_two_mul_succ_mul_div r n hn
    have hpow : n ^ r ≤ ((2 * r + 2) * k) ^ r := Nat.pow_le_pow_left hn_le r
    have hpowQ : (n : ℚ) ^ r ≤ (2 * (r : ℚ) + 2) ^ r * (k : ℚ) ^ r := by
      have h1 : ((n ^ r : ℕ) : ℚ) ≤ ((((2 * r + 2) * k) ^ r : ℕ) : ℚ) := by exact_mod_cast hpow
      push_cast at h1
      simpa [mul_pow] using h1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hden]
    simpa [mul_comm] using hpowQ

/-- Theorem 3 (, lines 559–563) and Unnumbered Theorem (lines 1371–1373):
for every `r > 0`, there exist `c > 0` and `N : ℕ` such that for every `n ≥ N`, there is an
`n`-vertex hypergraph `H` that is both $r$-cross-free and $r$-closed (`\clh{H} = H`) such that
every hypergraph `H'` (in particular every subhypergraph of `H`) satisfying `\clh{H'} = H` has
at least `c * n ^ r` (`\Omega(n^r)`) hyperedges. -/
theorem exists_isRCrossFree_isRClosed_omega_rep {r : ℕ} (hr : 0 < r) :
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ V : Type, ∃ _ : Fintype V, Fintype.card V = n ∧
        ∃ H : Hypergraph V, V(H) = Set.univ ∧ IsRCrossFree H r ∧ IsRClosed H r ∧
          ∀ H' : Hypergraph V, rClosure r H' = H → c * (n : ℚ) ^ r ≤ (H'.size : ℚ) := by
  have hrpos : (0 : ℚ) < 2 * (r : ℚ) + 2 := by exact_mod_cast (by omega : 0 < 2 * r + 2)
  have hden : (0 : ℚ) < 2 * (2 * (r : ℚ) + 2) ^ r := mul_pos (by norm_num) (pow_pos hrpos r)
  refine ⟨1 / (2 * (2 * (r : ℚ) + 2) ^ r), one_div_pos.mpr hden, 2 * r + 2, fun n hn ↦ ?_⟩
  let k : ℕ := n / (r + 1)
  let m : ℕ := n % (r + 1)
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by omega)
  have hk_ne : NeZero k := ⟨by omega⟩
  have hcard : Fintype.card (LowerBoundVertex r k m) = n := by
    have hdiv := Nat.div_add_mod' n (r + 1)
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact hdiv
  let H₀ : Hypergraph (LowerBoundVertex r k m) := lowerBoundHypergraph r k m
  refine ⟨LowerBoundVertex r k m, inferInstance, hcard, rClosure r H₀, rfl,
    (isRCrossFree_rClosure_iff r H₀).mpr (isRCrossFree_lowerBoundHypergraph hr),
    isRClosed_iff_isKr.mpr (isKr_rClosure r H₀), fun H' hcl' ↦ ?_⟩
  have hcf' : IsRCrossFree H' r :=
    (isRCrossFree_rClosure_iff r H').mp
      (hcl' ▸ (isRCrossFree_rClosure_iff r H₀).mpr (isRCrossFree_lowerBoundHypergraph hr))
  have hineq := hcf'.size_sdiff_rClosure_empty.2
  rw [hcl'] at hineq
  let E₀ : Set (Set (LowerBoundVertex r k m)) := E(rClosure r (trivialOn (Set.univ : Set _)))
  have hsub_sdiff : E(H₀) ⊆ E(rClosure r H₀) \ E₀ := by
    intro A hA
    refine ⟨(isSubhypergraph_rClosure r H₀).2 hA, ?_⟩
    rw [mem_rClosure_trivialOn_univ_iff]
    have hAnc : A.ncard = r + 1 := lowerBoundHypergraph_edge_ncard r k m hA
    have hAcnc : Aᶜ.ncard = n - (r + 1) := by
      have hsum : A.ncard + Aᶜ.ncard = Fintype.card (LowerBoundVertex r k m) := by
        simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl A
      omega
    omega
  have h2H' : H₀.size ≤ 2 * H'.size := by
    calc
      H₀.size
        = E(H₀).ncard := rfl
      _ ≤ (E(rClosure r H₀) \ E₀).ncard := Set.ncard_le_ncard hsub_sdiff (Set.toFinite _)
      _ ≤ 2 * (E(H') \ E₀).ncard := hineq
      _ ≤ 2 * E(H').ncard :=
          Nat.mul_le_mul_left 2 (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
      _ = 2 * H'.size := rfl
  have hn_le : n ≤ (2 * r + 2) * k := nat_le_two_mul_succ_mul_div r n hn
  have hpow : n ^ r ≤ ((2 * r + 2) * k) ^ r := Nat.pow_le_pow_left hn_le r
  have hH₀sz : H₀.size = k ^ r := lowerBoundHypergraph_size r k m
  have hn_le_2H' : n ^ r ≤ (2 * r + 2) ^ r * (2 * H'.size) := by
    calc
      n ^ r ≤ ((2 * r + 2) * k) ^ r := hpow
      _ = (2 * r + 2) ^ r * k ^ r := Nat.mul_pow (2 * r + 2) k r
      _ = (2 * r + 2) ^ r * H₀.size := by rw [hH₀sz]
      _ ≤ (2 * r + 2) ^ r * (2 * H'.size) := Nat.mul_le_mul_left _ h2H'
  have hQ : (n : ℚ) ^ r ≤ 2 * (2 * (r : ℚ) + 2) ^ r * (H'.size : ℚ) := by
    have h1 : ((n ^ r : ℕ) : ℚ) ≤ (((2 * r + 2) ^ r * (2 * H'.size) : ℕ) : ℚ) := by
      exact_mod_cast hn_le_2H'
    push_cast at h1
    linarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hden]
  linarith

/-- Intended-domain witness for `lowerBoundCoreHypergraph` and Theorem 3
when `r = 1` and `n = 6` (`k = 3`, `m = 0`): `rClosure 1 (lowerBoundHypergraph 1 3 0)` is
`1`-cross-free and `1`-closed on `6` vertices, and every hypergraph `H'` generating it has at
least `2` hyperedges (`1 / 4 * 6 ≤ H'.size`). -/
theorem theorem3_r1_n6_witness :
    let H : Hypergraph (LowerBoundVertex 1 3 0) :=
      rClosure 1 (lowerBoundHypergraph 1 3 0)
    Fintype.card (LowerBoundVertex 1 3 0) = 6 ∧
    IsRCrossFree H 1 ∧
    IsRClosed H 1 ∧
    ∀ H' : Hypergraph (LowerBoundVertex 1 3 0), rClosure 1 H' = H → 2 ≤ H'.size := by
  intro H
  refine ⟨by decide, (isRCrossFree_rClosure_iff 1 _).mpr (isRCrossFree_lowerBoundHypergraph le_rfl),
    isRClosed_iff_isKr.mpr (isKr_rClosure 1 _), fun H' hcl' ↦ ?_⟩
  have hcf' : IsRCrossFree H' 1 :=
    (isRCrossFree_rClosure_iff 1 H').mp
      (hcl' ▸ (isRCrossFree_rClosure_iff 1 _).mpr (isRCrossFree_lowerBoundHypergraph le_rfl))
  have hineq := hcf'.size_sdiff_rClosure_empty.2
  rw [hcl'] at hineq
  let E₀ : Set (Set (LowerBoundVertex 1 3 0)) := E(rClosure 1 (trivialOn (Set.univ : Set _)))
  have hsub_sdiff : E(lowerBoundHypergraph 1 3 0) ⊆ E(H) \ E₀ := by
    intro A hA
    refine ⟨(isSubhypergraph_rClosure 1 (lowerBoundHypergraph 1 3 0)).2 hA, ?_⟩
    rw [mem_rClosure_trivialOn_univ_iff]
    have hAnc : A.ncard = 2 := lowerBoundHypergraph_edge_ncard 1 3 0 hA
    have hAcnc : Aᶜ.ncard = 4 := by
      have hsum : A.ncard + Aᶜ.ncard = Fintype.card (LowerBoundVertex 1 3 0) := by
        simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl A
      have hc : Fintype.card (LowerBoundVertex 1 3 0) = 6 := by decide
      omega
    omega
  have hsz : (lowerBoundHypergraph 1 3 0).size = 3 := by
    simp [lowerBoundHypergraph_size]
  have h2H' : 3 ≤ 2 * H'.size := by
    calc
      3 = (lowerBoundHypergraph 1 3 0).size := hsz.symm
      _ = E(lowerBoundHypergraph 1 3 0).ncard := rfl
      _ ≤ (E(H) \ E₀).ncard := Set.ncard_le_ncard hsub_sdiff (Set.toFinite _)
      _ ≤ 2 * (E(H') \ E₀).ncard := hineq
      _ ≤ 2 * E(H').ncard :=
          Nat.mul_le_mul_left 2 (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
      _ = 2 * H'.size := rfl
  omega

end LowerBoundFamily

end Papers.arxiv_2212_13822
