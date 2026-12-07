module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni, "Hypergraphs with Polynomial
Representation: Introducing r-splits", arXiv:2212.13822 (v3), https://arxiv.org/abs/2212.13822.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Closure

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# The Closure Systems $\mathbb{K}_r(n)$ and $\mathbb{K}_r^\circ(n)$, $r$-Orthogonality,
and $r$-Cross-Freeness

This module formalizes Section 1.2 (Definitions 4–5, Lemmas 4–5, Example 2) and Section 3
definitions (Definitions 7–10, Lemma 11) of Pitois, Haddad, Seba, and Togni,
*Hypergraphs with Polynomial Representation: Introducing $r$-splits* (`arXiv:2212.13822v3`),
using `Hypergraph V` (`PaperLib.Combinatorics.Hypergraph.Defs`) and `ClosureOperator`
(`Mathlib.Order.Closure`).

## Main declarations

* `Papers.arxiv_2212_13822.ofEdgeSet`, `Papers.arxiv_2212_13822.inter`,
  `Papers.arxiv_2212_13822.sInter`: spanning hypergraphs on `Set.univ` and hypergraph
  intersections.
* `Papers.arxiv_2212_13822.IsKr`: membership in $\mathbb{K}_r(n)$ (closed under subsets of size
  $\le r$, complements, and unions of pairs intersecting in $\ge r$ vertices).
* `Papers.arxiv_2212_13822.IsKr.mem_of_sub_ncard_le`,
  `Papers.arxiv_2212_13822.IsKr.inter_mem_of_le_compl_union_ncard`,
  `Papers.arxiv_2212_13822.IsKr.sdiff_mem_of_le_sdiff_ncard`: derived closure rules
  $\mathbf{P}_\ge$, $\mathbf{P}_\cap$, and $\mathbf{P}_\setminus$.
* `Papers.arxiv_2212_13822.isKr_completeOn_univ`, `Papers.arxiv_2212_13822.IsKr.inter`,
  `Papers.arxiv_2212_13822.IsKr.sInter`, `Papers.arxiv_2212_13822.rClosureOp`,
  `Papers.arxiv_2212_13822.rClosure`, `Papers.arxiv_2212_13822.IsRClosed`: closure system
  structure of $\mathbb{K}_r(n)$, induced closure operator $\langle H \rangle_r$, and
  $r$-closedness.
* `Papers.arxiv_2212_13822.example2Hypergraph`,
  `Papers.arxiv_2212_13822.example2_closure_edgeSet`: concrete verification of Example 2
  (`Fin 8`, $r = 2$).
* `Papers.arxiv_2212_13822.IsKrCirc`, `Papers.arxiv_2212_13822.rCircClosureOp`,
  `Papers.arxiv_2212_13822.rCircClosure`, `Papers.arxiv_2212_13822.IsROrthogonal`,
  `Papers.arxiv_2212_13822.IsRCrossFree`: the complement-only closure system
  $\mathbb{K}_r^\circ(n)$, closure operator $\langle H \rangle_r^\circ$, $r$-orthogonality
  $A \perp_r B$, and $r$-cross-free hypergraphs.

## Source correspondence

*  (`introducing-r-splits.tex`):
  `Papers.arxiv_2212_13822.ofEdgeSet`, `Papers.arxiv_2212_13822.IsKr`,
  `Papers.arxiv_2212_13822.isKr_def`, `Papers.arxiv_2212_13822.isKr_ofEdgeSet_iff`.
*  (Lemma 4): `Papers.arxiv_2212_13822.IsKr.mem_of_sub_ncard_le`,
  `Papers.arxiv_2212_13822.IsKr.mem_of_compl_ncard_le`,
  `Papers.arxiv_2212_13822.IsKr.inter_mem_of_le_compl_union_ncard`,
  `Papers.arxiv_2212_13822.IsKr.sdiff_mem_of_le_sdiff_ncard`.
*  (Lemma 5): `Papers.arxiv_2212_13822.inter`,
  `Papers.arxiv_2212_13822.sInter`, `Papers.arxiv_2212_13822.isKr_completeOn_univ`,
  `Papers.arxiv_2212_13822.IsKr.inter`, `Papers.arxiv_2212_13822.IsKr.sInter`.
*  (Definition 5): `Papers.arxiv_2212_13822.rClosureOp`,
  `Papers.arxiv_2212_13822.rClosure`, `Papers.arxiv_2212_13822.IsRClosed`,
  `Papers.arxiv_2212_13822.mem_rClosure_edgeSet_iff`,
  `Papers.arxiv_2212_13822.isKr_rClosure`,
  `Papers.arxiv_2212_13822.isSubhypergraph_rClosure`,
  `Papers.arxiv_2212_13822.rClosure_mono`, `Papers.arxiv_2212_13822.rClosure_idempotent`,
  `Papers.arxiv_2212_13822.rClosure_min`, `Papers.arxiv_2212_13822.isRClosed_iff_isKr`.
* Example 2 (lines 491–503): `Papers.arxiv_2212_13822.example2Hypergraph`,
  `Papers.arxiv_2212_13822.example2_closure_edgeSet`.
*  and  (Definition 7): `Papers.arxiv_2212_13822.IsKrCirc`,
  `Papers.arxiv_2212_13822.isKrCirc_def`, `Papers.arxiv_2212_13822.IsKr.isKrCirc`.
*  (Lemma 11):
  `Papers.arxiv_2212_13822.isKrCirc_completeOn_univ`, `Papers.arxiv_2212_13822.IsKrCirc.inter`,
  `Papers.arxiv_2212_13822.IsKrCirc.sInter`.
*  (Definition 8): `Papers.arxiv_2212_13822.rCircClosureOp`,
  `Papers.arxiv_2212_13822.rCircClosure`,
  `Papers.arxiv_2212_13822.mem_rCircClosure_edgeSet_iff`,
  `Papers.arxiv_2212_13822.isKrCirc_rCircClosure`,
  `Papers.arxiv_2212_13822.isSubhypergraph_rCircClosure`,
  `Papers.arxiv_2212_13822.rCircClosure_mono`,
  `Papers.arxiv_2212_13822.rCircClosure_idempotent`,
  `Papers.arxiv_2212_13822.rCircClosure_min`.
*  and  (Definition 9):
  `Papers.arxiv_2212_13822.IsROrthogonal`, `Papers.arxiv_2212_13822.isROrthogonal_def`,
  `Papers.arxiv_2212_13822.isROrthogonal_iff`.
*  and  (Definition 10):
  `Papers.arxiv_2212_13822.IsRCrossFree`, `Papers.arxiv_2212_13822.isRCrossFree_def`,
  `Papers.arxiv_2212_13822.isRCrossFree_iff`, `Papers.arxiv_2212_13822.IsRCrossFree.mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13822

open Hypergraph

section SpanningAndIntersection

variable {V : Type*}

/-- Construct a hypergraph with vertex set `Set.univ` and hyperedge set `E`. -/
@[expose]
def ofEdgeSet (E : Set (Set V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := E
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `ofEdgeSet`. -/
lemma ofEdgeSet_def (E : Set (Set V)) :
    ofEdgeSet E = ⟨Set.univ, E, fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- The vertex set of `ofEdgeSet E` is `Set.univ`. -/
@[simp]
theorem ofEdgeSet_vertexSet (E : Set (Set V)) : V(ofEdgeSet E) = Set.univ := rfl

/-- The edge set of `ofEdgeSet E` is `E`. -/
@[simp]
theorem ofEdgeSet_edgeSet (E : Set (Set V)) : E(ofEdgeSet E) = E := rfl

/-- Membership in `E(ofEdgeSet E)` reduces to membership in `E`. -/
@[grind =]
theorem mem_ofEdgeSet_edgeSet_iff {E : Set (Set V)} {A : Set V} :
    A ∈ E(ofEdgeSet E) ↔ A ∈ E := Iff.rfl

/-- `ofEdgeSet ∅` is `trivialOn Set.univ`. -/
@[simp]
theorem ofEdgeSet_empty : ofEdgeSet (∅ : Set (Set V)) = trivialOn Set.univ := by
  ext <;> simp

/-- `ofEdgeSet Set.univ` is `completeOn Set.univ`. -/
@[simp]
theorem ofEdgeSet_univ : ofEdgeSet (Set.univ : Set (Set V)) = completeOn Set.univ := by
  ext <;> simp

/-- Binary intersection of two hypergraphs: intersection of vertex sets and edge sets. -/
@[expose]
def inter (H₁ H₂ : Hypergraph V) : Hypergraph V where
  vertexSet := V(H₁) ∩ V(H₂)
  edgeSet := E(H₁) ∩ E(H₂)
  subset_vertexSet_of_mem_edgeSet' _ he :=
    Set.subset_inter
      (H₁.subset_vertexSet_of_mem_edgeSet he.1)
      (H₂.subset_vertexSet_of_mem_edgeSet he.2)

/-- Definitional unfolding of `inter`. -/
lemma inter_def (H₁ H₂ : Hypergraph V) :
    inter H₁ H₂ = ⟨V(H₁) ∩ V(H₂), E(H₁) ∩ E(H₂), fun _ he ↦
      Set.subset_inter
        (H₁.subset_vertexSet_of_mem_edgeSet he.1)
        (H₂.subset_vertexSet_of_mem_edgeSet he.2)⟩ := rfl

/-- The vertex set of `inter H₁ H₂` is `V(H₁) ∩ V(H₂)`. -/
@[simp]
theorem inter_vertexSet (H₁ H₂ : Hypergraph V) : V(inter H₁ H₂) = V(H₁) ∩ V(H₂) := rfl

/-- The edge set of `inter H₁ H₂` is `E(H₁) ∩ E(H₂)`. -/
@[simp]
theorem inter_edgeSet (H₁ H₂ : Hypergraph V) : E(inter H₁ H₂) = E(H₁) ∩ E(H₂) := rfl

/-- Membership in `E(inter H₁ H₂)`. -/
@[grind =]
theorem mem_inter_edgeSet_iff {H₁ H₂ : Hypergraph V} {A : Set V} :
    A ∈ E(inter H₁ H₂) ↔ A ∈ E(H₁) ∧ A ∈ E(H₂) := Iff.rfl

/-- Intersection of a family `S : Set (Hypergraph V)` of hypergraphs on vertex set `Set.univ`. -/
@[expose]
def sInter (S : Set (Hypergraph V)) : Hypergraph V :=
  ofEdgeSet (⋂ H ∈ S, E(H))

/-- Definitional unfolding of `sInter`. -/
lemma sInter_def (S : Set (Hypergraph V)) : sInter S = ofEdgeSet (⋂ H ∈ S, E(H)) := rfl

/-- The vertex set of `sInter S` is `Set.univ`. -/
@[simp]
theorem sInter_vertexSet (S : Set (Hypergraph V)) : V(sInter S) = Set.univ := rfl

/-- The edge set of `sInter S` is `⋂ H ∈ S, E(H)`. -/
@[simp]
theorem sInter_edgeSet (S : Set (Hypergraph V)) : E(sInter S) = ⋂ H ∈ S, E(H) := rfl

/-- Membership in `E(sInter S)`. -/
@[grind =]
theorem mem_sInter_edgeSet_iff {S : Set (Hypergraph V)} {A : Set V} :
    A ∈ E(sInter S) ↔ ∀ H ∈ S, A ∈ E(H) := by
  simp [sInter_def]

end SpanningAndIntersection

section ClassKrAndClosure

variable {V : Type*}

/-- Edge-set predicate for the closure system $\mathbb{K}_r(n)$: closed under subsets of
cardinality `≤ r`, complements, and unions of pairs intersecting in `≥ r` vertices. -/
def IsKrEdgeSet (V : Type*) (r : ℕ) (E : Set (Set V)) : Prop :=
  (∀ X : Set V, X.ncard ≤ r → X ∈ E) ∧
  (∀ A ∈ E, Aᶜ ∈ E) ∧
  (∀ A ∈ E, ∀ B ∈ E, r ≤ (A ∩ B).ncard → A ∪ B ∈ E)

/-- Definitional unfolding of `IsKrEdgeSet`. -/
lemma isKrEdgeSet_def (V : Type*) (r : ℕ) (E : Set (Set V)) :
    IsKrEdgeSet V r E ↔
      (∀ X : Set V, X.ncard ≤ r → X ∈ E) ∧
      (∀ A ∈ E, Aᶜ ∈ E) ∧
      (∀ A ∈ E, ∀ B ∈ E, r ≤ (A ∩ B).ncard → A ∪ B ∈ E) := Iff.rfl

/-- A hypergraph `H : Hypergraph V` belongs to the class $\mathbb{K}_r(n)$ if its vertex set is
`Set.univ` and its edge set satisfies `IsKrEdgeSet V r E(H)`. -/
def IsKr (H : Hypergraph V) (r : ℕ) : Prop :=
  V(H) = Set.univ ∧ IsKrEdgeSet V r E(H)

/-- Definitional unfolding of `IsKr`. -/
lemma isKr_def (H : Hypergraph V) (r : ℕ) :
    IsKr H r ↔
      V(H) = Set.univ ∧
      (∀ X : Set V, X.ncard ≤ r → X ∈ E(H)) ∧
      (∀ A ∈ E(H), Aᶜ ∈ E(H)) ∧
      (∀ A ∈ E(H), ∀ B ∈ E(H), r ≤ (A ∩ B).ncard → A ∪ B ∈ E(H)) := Iff.rfl

/-- Characterization of `IsKr` on `ofEdgeSet E`. -/
@[simp]
theorem isKr_ofEdgeSet_iff {E : Set (Set V)} {r : ℕ} :
    IsKr (ofEdgeSet E) r ↔ IsKrEdgeSet V r E := by
  simp [isKr_def, isKrEdgeSet_def]

/-- A hypergraph in $\mathbb{K}_r(n)$ has vertex set `Set.univ`. -/
theorem IsKr.vertexSet_eq {H : Hypergraph V} {r : ℕ} (hH : IsKr H r) : V(H) = Set.univ :=
  hH.1

/-- Rule $\mathbf{R}_\le$: every subset `X` with `X.ncard ≤ r` is a hyperedge of
`H ∈ \mathbb{K}_r(n)`. -/
theorem IsKr.mem_of_ncard_le {H : Hypergraph V} {r : ℕ} (hH : IsKr H r) {X : Set V}
    (hX : X.ncard ≤ r) : X ∈ E(H) :=
  hH.2.1 X hX

/-- Rule $\mathbf{R}_\neg$: hyperedges of `H ∈ \mathbb{K}_r(n)` are closed under complementation. -/
theorem IsKr.compl_mem {H : Hypergraph V} {r : ℕ} (hH : IsKr H r) {A : Set V}
    (hA : A ∈ E(H)) : Aᶜ ∈ E(H) :=
  hH.2.2.1 A hA

/-- Rule $\mathbf{R}_\cup$: if `A, B ∈ E(H)` and `r ≤ (A ∩ B).ncard`, then `A ∪ B ∈ E(H)`. -/
theorem IsKr.union_mem_of_le_inter_ncard {H : Hypergraph V} {r : ℕ} (hH : IsKr H r)
    {A B : Set V} (hA : A ∈ E(H)) (hB : B ∈ E(H)) (hinter : r ≤ (A ∩ B).ncard) :
    A ∪ B ∈ E(H) :=
  hH.2.2.2 A hA B hB hinter

/-- Every subset `X` with `Xᶜ.ncard ≤ r` is a hyperedge of `H ∈ \mathbb{K}_r(n)`. -/
theorem IsKr.mem_of_compl_ncard_le {H : Hypergraph V} {r : ℕ} (hH : IsKr H r) {X : Set V}
    (hXc : Xᶜ.ncard ≤ r) : X ∈ E(H) := by
  rw [← compl_compl X]
  exact hH.compl_mem (hH.mem_of_ncard_le hXc)

/-- Property $\mathbf{P}_\ge$: for `H ∈ \mathbb{K}_r(n)` on a finite vertex type `V`, every
subset `X` with `Fintype.card V - r ≤ X.ncard` is a hyperedge of `H`. -/
theorem IsKr.mem_of_sub_ncard_le [Fintype V] {H : Hypergraph V} {r : ℕ} (hH : IsKr H r)
    {X : Set V} (hX : Fintype.card V - r ≤ X.ncard) : X ∈ E(H) := by
  have hXc : Xᶜ.ncard ≤ r := by
    have hsum : X.ncard + Xᶜ.ncard = Fintype.card V := by
      simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl X
    omega
  exact hH.mem_of_compl_ncard_le hXc

/-- Property $\mathbf{P}_\cap$: for `H ∈ \mathbb{K}_r(n)`, if `A, B ∈ E(H)` and
`r ≤ (A ∪ B)ᶜ.ncard`, then `A ∩ B ∈ E(H)`. -/
theorem IsKr.inter_mem_of_le_compl_union_ncard {H : Hypergraph V} {r : ℕ} (hH : IsKr H r)
    {A B : Set V} (hA : A ∈ E(H)) (hB : B ∈ E(H)) (hcu : r ≤ (A ∪ B)ᶜ.ncard) :
    A ∩ B ∈ E(H) := by
  have hinter : r ≤ (Aᶜ ∩ Bᶜ).ncard := by
    rwa [← Set.compl_union]
  have hunion : Aᶜ ∪ Bᶜ ∈ E(H) :=
    hH.union_mem_of_le_inter_ncard (hH.compl_mem hA) (hH.compl_mem hB) hinter
  have hcompl := hH.compl_mem hunion
  rwa [Set.compl_union, compl_compl, compl_compl] at hcompl

/-- Property $\mathbf{P}_\setminus$: for `H ∈ \mathbb{K}_r(n)`, if `A, B ∈ E(H)` and
`r ≤ (A \ B).ncard`, then `B \ A ∈ E(H)`. -/
theorem IsKr.sdiff_mem_of_le_sdiff_ncard {H : Hypergraph V} {r : ℕ} (hH : IsKr H r)
    {A B : Set V} (hA : A ∈ E(H)) (hB : B ∈ E(H)) (hsd : r ≤ (A \ B).ncard) :
    B \ A ∈ E(H) := by
  have hinter : r ≤ (A ∩ Bᶜ).ncard := by
    simpa [Set.sdiff_eq] using hsd
  have hunion : A ∪ Bᶜ ∈ E(H) :=
    hH.union_mem_of_le_inter_ncard hA (hH.compl_mem hB) hinter
  have hcompl := hH.compl_mem hunion
  simpa [Set.compl_union, compl_compl, Set.sdiff_eq, Set.inter_comm] using hcompl

/-- The complete hypergraph `completeOn Set.univ` belongs to $\mathbb{K}_r(n)$. -/
theorem isKr_completeOn_univ (V : Type*) (r : ℕ) :
    IsKr (completeOn (Set.univ : Set V)) r := by
  refine ⟨rfl, fun X _ ↦ ?_, fun A _ ↦ ?_, fun A _ B _ _ ↦ ?_⟩ <;> simp

/-- $\mathbb{K}_r(n)$ is closed under binary hypergraph intersection. -/
theorem IsKr.inter {H₁ H₂ : Hypergraph V} {r : ℕ} (h₁ : IsKr H₁ r) (h₂ : IsKr H₂ r) :
    IsKr (inter H₁ H₂) r := by
  refine ⟨by simp [h₁.vertexSet_eq, h₂.vertexSet_eq], ?_, ?_, ?_⟩
  · intro X hX
    exact ⟨h₁.mem_of_ncard_le hX, h₂.mem_of_ncard_le hX⟩
  · rintro A ⟨hA₁, hA₂⟩
    exact ⟨h₁.compl_mem hA₁, h₂.compl_mem hA₂⟩
  · rintro A ⟨hA₁, hA₂⟩ B ⟨hB₁, hB₂⟩ hinter
    exact ⟨h₁.union_mem_of_le_inter_ncard hA₁ hB₁ hinter,
      h₂.union_mem_of_le_inter_ncard hA₂ hB₂ hinter⟩

/-- Arbitrary intersection of $\mathbb{K}_r(n)$ edge sets belongs to $\mathbb{K}_r(n)$. -/
theorem isKrEdgeSet_sInter {V : Type*} {r : ℕ} (S : Set (Set (Set V)))
    (hS : ∀ E ∈ S, IsKrEdgeSet V r E) : IsKrEdgeSet V r (⋂₀ S) := by
  refine ⟨fun X hX E hES ↦ (hS E hES).1 X hX,
    fun A hA E hES ↦ (hS E hES).2.1 A (hA E hES),
    fun A hA B hB hinter E hES ↦ (hS E hES).2.2 A (hA E hES) B (hB E hES) hinter⟩

/-- $\mathbb{K}_r(n)$ is closed under arbitrary family intersections `sInter`. -/
theorem IsKr.sInter {S : Set (Hypergraph V)} {r : ℕ} (hS : ∀ H ∈ S, IsKr H r) :
    IsKr (sInter S) r := by
  refine ⟨rfl, fun X hX ↦ ?_, fun A hA ↦ ?_, fun A hA B hB hinter ↦ ?_⟩
  · simp only [mem_sInter_edgeSet_iff]
    exact fun H hHS ↦ (hS H hHS).mem_of_ncard_le hX
  · simp only [mem_sInter_edgeSet_iff] at hA ⊢
    exact fun H hHS ↦ (hS H hHS).compl_mem (hA H hHS)
  · simp only [mem_sInter_edgeSet_iff] at hA hB ⊢
    exact fun H hHS ↦ (hS H hHS).union_mem_of_le_inter_ncard (hA H hHS) (hB H hHS) hinter

/-- The closure operator on hyperedge families `Set (Set V)` induced by $\mathbb{K}_r(n)$. -/
@[expose]
def rClosureOp (V : Type*) (r : ℕ) : ClosureOperator (Set (Set V)) :=
  ClosureOperator.ofCompletePred (IsKrEdgeSet V r) (fun _ ↦ isKrEdgeSet_sInter _)

/-- Definitional unfolding of `rClosureOp`. -/
lemma rClosureOp_def (V : Type*) (r : ℕ) :
    rClosureOp V r =
      ClosureOperator.ofCompletePred (IsKrEdgeSet V r) (fun _ ↦ isKrEdgeSet_sInter _) := rfl

/-- The closure $\langle H \rangle_r$ of a hypergraph `H` in $\mathbb{K}_r(n)$: the smallest
hypergraph on `Set.univ` containing `H` and belonging to $\mathbb{K}_r(n)$. -/
@[expose]
def rClosure (r : ℕ) (H : Hypergraph V) : Hypergraph V :=
  ofEdgeSet (rClosureOp V r E(H))

/-- Definitional unfolding of `rClosure`. -/
lemma rClosure_def (r : ℕ) (H : Hypergraph V) :
    rClosure r H = ofEdgeSet (rClosureOp V r E(H)) := rfl

/-- The vertex set of `rClosure r H` is `Set.univ`. -/
@[simp]
theorem rClosure_vertexSet (r : ℕ) (H : Hypergraph V) : V(rClosure r H) = Set.univ := rfl

/-- A hypergraph `H` is *$r$-closed* if `rClosure r H = H`. -/
def IsRClosed (H : Hypergraph V) (r : ℕ) : Prop :=
  rClosure r H = H

/-- Definitional unfolding of `IsRClosed`. -/
lemma isRClosed_def (H : Hypergraph V) (r : ℕ) :
    IsRClosed H r ↔ rClosure r H = H := Iff.rfl

/-- `rClosure r H` belongs to $\mathbb{K}_r(n)$. -/
theorem isKr_rClosure (r : ℕ) (H : Hypergraph V) : IsKr (rClosure r H) r := by
  rw [rClosure_def, isKr_ofEdgeSet_iff]
  exact (rClosureOp V r).isClosed_closure E(H)

/-- Extensivity: every hypergraph `H` is a subhypergraph of `rClosure r H`. -/
theorem isSubhypergraph_rClosure (r : ℕ) (H : Hypergraph V) :
    H.IsSubhypergraph (rClosure r H) :=
  ⟨Set.subset_univ _, (rClosureOp V r).le_closure E(H)⟩

/-- Every hyperedge of `H` is a hyperedge of `rClosure r H`. -/
theorem mem_rClosure_of_mem {r : ℕ} {H : Hypergraph V} {A : Set V} (hA : A ∈ E(H)) :
    A ∈ E(rClosure r H) :=
  (isSubhypergraph_rClosure r H).2 hA

/-- Monotonicity of `rClosure r` under subhypergraph inclusion. -/
theorem rClosure_mono {r : ℕ} {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂) :
    (rClosure r H₁).IsSubhypergraph (rClosure r H₂) :=
  ⟨Set.Subset.rfl, (rClosureOp V r).monotone hsub.2⟩

/-- Idempotence of `rClosure r`. -/
@[simp]
theorem rClosure_idempotent (r : ℕ) (H : Hypergraph V) :
    rClosure r (rClosure r H) = rClosure r H :=
  Hypergraph.ext rfl ((rClosureOp V r).idempotent E(H))

/-- Minimality of `rClosure r H`: if `H` is a subhypergraph of `H'` and `H' ∈ \mathbb{K}_r(n)`,
then `rClosure r H` is a subhypergraph of `H'`. -/
theorem rClosure_min {r : ℕ} {H H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (hKr : IsKr H' r) : (rClosure r H).IsSubhypergraph H' :=
  ⟨hKr.vertexSet_eq ▸ Set.Subset.rfl, (rClosureOp V r).closure_min hsub.2 hKr.2⟩

/-- Membership characterization for `E(rClosure r H)`: `A ∈ E(rClosure r H)` iff `A ∈ E(H')` for
every `H' ∈ \mathbb{K}_r(n)` containing `H` as a subhypergraph. -/
theorem mem_rClosure_edgeSet_iff {r : ℕ} {H : Hypergraph V} {A : Set V} :
    A ∈ E(rClosure r H) ↔
      ∀ H' : Hypergraph V, H.IsSubhypergraph H' → IsKr H' r → A ∈ E(H') := by
  refine ⟨fun hA H' hsub hKr ↦ (rClosure_min hsub hKr).2 hA, fun h ↦ ?_⟩
  rw [rClosure_def, ofEdgeSet_edgeSet]
  have hmem : ∀ E' : Set (Set V), E(H) ⊆ E' → IsKrEdgeSet V r E' → A ∈ E' := by
    intro E' hsub hE'
    exact h (ofEdgeSet E') ⟨Set.subset_univ _, hsub⟩ (isKr_ofEdgeSet_iff.mpr hE')
  exact hmem (rClosureOp V r E(H)) ((rClosureOp V r).le_closure E(H))
    ((rClosureOp V r).isClosed_closure E(H))

/-- Every subset `X` with `X.ncard ≤ r` belongs to `E(rClosure r H)`. -/
theorem mem_rClosure_of_ncard_le (r : ℕ) (H : Hypergraph V) {X : Set V} (hX : X.ncard ≤ r) :
    X ∈ E(rClosure r H) :=
  (isKr_rClosure r H).mem_of_ncard_le hX

/-- `E(rClosure r H)` is closed under complements. -/
theorem compl_mem_rClosure {r : ℕ} {H : Hypergraph V} {A : Set V} (hA : A ∈ E(rClosure r H)) :
    Aᶜ ∈ E(rClosure r H) :=
  (isKr_rClosure r H).compl_mem hA

/-- `E(rClosure r H)` is closed under unions of pairs intersecting in `≥ r` vertices. -/
theorem union_mem_rClosure {r : ℕ} {H : Hypergraph V} {A B : Set V}
    (hA : A ∈ E(rClosure r H)) (hB : B ∈ E(rClosure r H)) (hinter : r ≤ (A ∩ B).ncard) :
    A ∪ B ∈ E(rClosure r H) :=
  (isKr_rClosure r H).union_mem_of_le_inter_ncard hA hB hinter

/-- If `H ∈ \mathbb{K}_r(n)`, then `rClosure r H = H`. -/
theorem IsKr.rClosure_eq {r : ℕ} {H : Hypergraph V} (hH : IsKr H r) : rClosure r H = H :=
  Hypergraph.ext hH.vertexSet_eq.symm ((rClosureOp V r).isClosed_iff.mp hH.2)

/-- A hypergraph `H` is `r`-closed if and only if `H ∈ \mathbb{K}_r(n)`. -/
theorem isRClosed_iff_isKr {r : ℕ} {H : Hypergraph V} : IsRClosed H r ↔ IsKr H r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rClosure_eq⟩
  rw [isRClosed_def] at h
  rw [← h]
  exact isKr_rClosure r H

end ClassKrAndClosure

section ExampleTwo

/-- Hypergraph on `Fin 8` (0-indexed `{0, 1, 2}` and `{1, 2, 3, 4}`) for Example 2. -/
@[expose]
def example2Hypergraph : Hypergraph (Fin 8) :=
  ofEdgeSet ({{0, 1, 2}, {1, 2, 3, 4}} : Set (Set (Fin 8)))

private def example2Finsets : Finset (Finset (Fin 8)) :=
  {{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7}, {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}}

private def example2FinsetPred (s : Finset (Fin 8)) : Bool :=
  decide (s.card ≤ 2 ∨ (Finset.univ \ s).card ≤ 2 ∨ s ∈ example2Finsets)

private lemma example2FinsetPred_compl {s : Finset (Fin 8)}
    (hs : example2FinsetPred s = true) : example2FinsetPred (Finset.univ \ s) = true := by
  rw [example2FinsetPred, decide_eq_true_eq] at hs ⊢
  have hsdiff : Finset.univ \ (Finset.univ \ s) = s := by
    ext x; simp
  rcases hs with h1 | h2 | hmem
  · exact Or.inr (Or.inl (by simpa [hsdiff] using h1))
  · exact Or.inl h2
  · refine Or.inr (Or.inr ?_)
    simp only [example2Finsets, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma example2FinsetPred_union_mem {s t : Finset (Fin 8)}
    (hs : s ∈ example2Finsets) (ht : t ∈ example2Finsets) (hinter : 2 ≤ (s ∩ t).card) :
    example2FinsetPred (s ∪ t) = true := by
  simp only [example2Finsets, Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma mem_example2Set_iff (A : Set (Fin 8)) :
    A ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
      {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8))) ↔
      ∃ s ∈ example2Finsets, (s : Set (Fin 8)) = A := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, example2Finsets,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1, 2}, Or.inl rfl, by ext x; simp⟩
    · exact ⟨{1, 2, 3, 4}, Or.inr (Or.inl rfl), by ext x; simp⟩
    · exact ⟨{3, 4, 5, 6, 7}, Or.inr (Or.inr (Or.inl rfl)), by ext x; simp⟩
    · exact ⟨{0, 5, 6, 7}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ext x; simp⟩
    · exact ⟨{0, 1, 2, 3, 4}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ext x; simp⟩
    · exact ⟨{5, 6, 7}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by ext x; simp⟩
  · rintro ⟨s, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by ext x; simp)
    · exact Or.inr (Or.inl (by ext x; simp))
    · exact Or.inr (Or.inr (Or.inl (by ext x; simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; simp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; simp)))))

private lemma example2FinsetPred_iff_set {s : Finset (Fin 8)} :
    example2FinsetPred s = true ↔
      (s : Set (Fin 8)).ncard ≤ 2 ∨ ((s : Set (Fin 8))ᶜ).ncard ≤ 2 ∨
        (s : Set (Fin 8)) ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
          {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8))) := by
  have hc : ((s : Set (Fin 8))ᶜ).ncard = (Finset.univ \ s).card := by
    have hcoe : ((s : Set (Fin 8))ᶜ) = ((Finset.univ \ s : Finset (Fin 8)) : Set (Fin 8)) := by
      ext x; simp
    rw [hcoe, Set.ncard_coe_finset]
  have hmem : (s : Set (Fin 8)) ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
      {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8))) ↔
      s ∈ example2Finsets := by
    rw [mem_example2Set_iff]
    exact ⟨fun ⟨t, ht, hst⟩ ↦ (Finset.coe_inj.mp hst) ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩
  rw [example2FinsetPred, decide_eq_true_eq, Set.ncard_coe_finset, hc, hmem]

private lemma isKr_example2Expected :
    IsKr (ofEdgeSet {A : Set (Fin 8) | A.ncard ≤ 2 ∨ Aᶜ.ncard ≤ 2 ∨
      A ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
        {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8)))}) 2 := by
  rw [isKr_ofEdgeSet_iff, isKrEdgeSet_def]
  refine ⟨fun X hX ↦ Or.inl hX, ?_, ?_⟩
  · intro A hA
    obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 8), (s : Set (Fin 8)) = A :=
      ⟨(Set.toFinite A).toFinset, (Set.toFinite A).coe_toFinset⟩
    have hc : ((s : Set (Fin 8))ᶜ) = ((Finset.univ \ s : Finset (Fin 8)) : Set (Fin 8)) := by
      ext x; simp
    change _ ∈ _
    rw [Set.mem_ofPred_eq, hc, ← example2FinsetPred_iff_set]
    exact example2FinsetPred_compl (example2FinsetPred_iff_set.mpr hA)
  · intro A hA B hB hinter
    rw [Set.mem_ofPred_eq]
    by_cases hA2 : A.ncard ≤ 2
    · have hsub : A ∩ B = A := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (hA2.trans hinter) (Set.toFinite A)
      have hunion : A ∪ B = B := Set.union_eq_right.mpr (hsub ▸ Set.inter_subset_right)
      simpa [hunion] using hB
    by_cases hB2 : B.ncard ≤ 2
    · have hsub : A ∩ B = B := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
        (hB2.trans hinter) (Set.toFinite B)
      have hunion : A ∪ B = A := Set.union_eq_left.mpr (hsub ▸ Set.inter_subset_left)
      simpa [hunion] using hA
    by_cases hAc2 : Aᶜ.ncard ≤ 2
    · exact Or.inr (Or.inl ((Set.ncard_le_ncard (compl_le_compl Set.subset_union_left)).trans hAc2))
    by_cases hBc2 : Bᶜ.ncard ≤ 2
    · exact Or.inr (Or.inl
        ((Set.ncard_le_ncard (compl_le_compl Set.subset_union_right)).trans hBc2))
    obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 8), (s : Set (Fin 8)) = A :=
      ⟨(Set.toFinite A).toFinset, (Set.toFinite A).coe_toFinset⟩
    obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin 8), (t : Set (Fin 8)) = B :=
      ⟨(Set.toFinite B).toFinset, (Set.toFinite B).coe_toFinset⟩
    have hsMem : s ∈ example2Finsets := by
      have hA' := hA
      change _ ∈ _ at hA'
      rw [Set.mem_ofPred_eq] at hA'
      obtain ⟨s', hs', hss'⟩ := (mem_example2Set_iff _).mp
        ((hA'.resolve_left hA2).resolve_left hAc2)
      exact (Finset.coe_inj.mp hss') ▸ hs'
    have htMem : t ∈ example2Finsets := by
      have hB' := hB
      change _ ∈ _ at hB'
      rw [Set.mem_ofPred_eq] at hB'
      obtain ⟨t', ht', htt'⟩ := (mem_example2Set_iff _).mp
        ((hB'.resolve_left hB2).resolve_left hBc2)
      exact (Finset.coe_inj.mp htt') ▸ ht'
    have hinter' : 2 ≤ (s ∩ t).card := by
      rwa [← Set.ncard_coe_finset, Finset.coe_inter]
    rw [← Finset.coe_union, ← example2FinsetPred_iff_set]
    exact example2FinsetPred_union_mem hsMem htMem hinter'

/-- Explicit characterization of the `2`-closure `E(rClosure 2 example2Hypergraph)` in Example 2. -/
theorem example2_closure_edgeSet :
    E(rClosure 2 example2Hypergraph) =
      {A : Set (Fin 8) | A.ncard ≤ 2 ∨ Aᶜ.ncard ≤ 2 ∨
        A ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
          {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8)))} := by
  ext A
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · have hsub : example2Hypergraph.IsSubhypergraph
        (ofEdgeSet {B : Set (Fin 8) | B.ncard ≤ 2 ∨ Bᶜ.ncard ≤ 2 ∨
          B ∈ ({{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5, 6, 7},
            {0, 5, 6, 7}, {0, 1, 2, 3, 4}, {5, 6, 7}} : Set (Set (Fin 8)))}) := by
      refine ⟨Set.Subset.rfl, fun B hB ↦ ?_⟩
      rcases hB with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    exact (rClosure_min hsub isKr_example2Expected).2 hA
  · have h123 : ({0, 1, 2} : Set (Fin 8)) ∈ E(rClosure 2 example2Hypergraph) :=
      mem_rClosure_of_mem (Or.inl rfl)
    have h2345 : ({1, 2, 3, 4} : Set (Fin 8)) ∈ E(rClosure 2 example2Hypergraph) :=
      mem_rClosure_of_mem (Or.inr rfl)
    have h12345 : ({0, 1, 2, 3, 4} : Set (Fin 8)) ∈ E(rClosure 2 example2Hypergraph) := by
      have hu : ({0, 1, 2} : Set (Fin 8)) ∪ {1, 2, 3, 4} = {0, 1, 2, 3, 4} := by
        ext x; fin_cases x <;> simp
      have hi : 2 ≤ (({0, 1, 2} : Set (Fin 8)) ∩ {1, 2, 3, 4}).ncard := by
        have hcoe : (({0, 1, 2} : Set (Fin 8)) ∩ {1, 2, 3, 4}) =
            (({1, 2} : Finset (Fin 8)) : Set (Fin 8)) := by
          ext x; fin_cases x <;> simp
        rw [hcoe, Set.ncard_coe_finset]
        decide
      rw [← hu]
      exact union_mem_rClosure h123 h2345 hi
    rcases hA with hle | hcle | hmem
    · exact mem_rClosure_of_ncard_le 2 example2Hypergraph hle
    · exact (isKr_rClosure 2 example2Hypergraph).mem_of_compl_ncard_le hcle
    · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h123
      · exact h2345
      · have hc : ({0, 1, 2} : Set (Fin 8))ᶜ = {3, 4, 5, 6, 7} := by
          ext x; fin_cases x <;> simp
        exact hc ▸ compl_mem_rClosure h123
      · have hc : ({1, 2, 3, 4} : Set (Fin 8))ᶜ = {0, 5, 6, 7} := by
          ext x; fin_cases x <;> simp
        exact hc ▸ compl_mem_rClosure h2345
      · exact h12345
      · have hc : ({0, 1, 2, 3, 4} : Set (Fin 8))ᶜ = {5, 6, 7} := by
          ext x; fin_cases x <;> simp
        exact hc ▸ compl_mem_rClosure h12345

end ExampleTwo

section ClassKrCircAndOrthogonality

variable {V : Type*}

/-- Edge-set predicate for the complement-only closure system $\mathbb{K}_r^\circ(n)$: closed
under subsets of cardinality `≤ r` and complements. -/
def IsKrCircEdgeSet (V : Type*) (r : ℕ) (E : Set (Set V)) : Prop :=
  (∀ X : Set V, X.ncard ≤ r → X ∈ E) ∧ (∀ A ∈ E, Aᶜ ∈ E)

/-- Definitional unfolding of `IsKrCircEdgeSet`. -/
lemma isKrCircEdgeSet_def (V : Type*) (r : ℕ) (E : Set (Set V)) :
    IsKrCircEdgeSet V r E ↔
      (∀ X : Set V, X.ncard ≤ r → X ∈ E) ∧ (∀ A ∈ E, Aᶜ ∈ E) := Iff.rfl

/-- A hypergraph `H : Hypergraph V` belongs to $\mathbb{K}_r^\circ(n)$ if its vertex set is
`Set.univ` and its edge set satisfies `IsKrCircEdgeSet V r E(H)`. -/
def IsKrCirc (H : Hypergraph V) (r : ℕ) : Prop :=
  V(H) = Set.univ ∧ IsKrCircEdgeSet V r E(H)

/-- Definitional unfolding of `IsKrCirc`. -/
lemma isKrCirc_def (H : Hypergraph V) (r : ℕ) :
    IsKrCirc H r ↔
      V(H) = Set.univ ∧
      (∀ X : Set V, X.ncard ≤ r → X ∈ E(H)) ∧
      (∀ A ∈ E(H), Aᶜ ∈ E(H)) := Iff.rfl

/-- Characterization of `IsKrCirc` on `ofEdgeSet E`. -/
@[simp]
theorem isKrCirc_ofEdgeSet_iff {E : Set (Set V)} {r : ℕ} :
    IsKrCirc (ofEdgeSet E) r ↔ IsKrCircEdgeSet V r E := by
  simp [isKrCirc_def, isKrCircEdgeSet_def]

/-- Every hypergraph in $\mathbb{K}_r(n)$ also belongs to $\mathbb{K}_r^\circ(n)$. -/
theorem IsKr.isKrCirc {H : Hypergraph V} {r : ℕ} (hH : IsKr H r) : IsKrCirc H r :=
  ⟨hH.1, hH.2.1, hH.2.2.1⟩

/-- The complete hypergraph `completeOn Set.univ` belongs to $\mathbb{K}_r^\circ(n)$. -/
theorem isKrCirc_completeOn_univ (V : Type*) (r : ℕ) :
    IsKrCirc (completeOn (Set.univ : Set V)) r :=
  (isKr_completeOn_univ V r).isKrCirc

/-- $\mathbb{K}_r^\circ(n)$ is closed under binary hypergraph intersection. -/
theorem IsKrCirc.inter {H₁ H₂ : Hypergraph V} {r : ℕ}
    (h₁ : IsKrCirc H₁ r) (h₂ : IsKrCirc H₂ r) : IsKrCirc (inter H₁ H₂) r := by
  refine ⟨by simp [h₁.1, h₂.1],
    fun X hX ↦ ⟨h₁.2.1 X hX, h₂.2.1 X hX⟩,
    fun A ⟨hA₁, hA₂⟩ ↦ ⟨h₁.2.2 A hA₁, h₂.2.2 A hA₂⟩⟩

/-- Arbitrary intersection of $\mathbb{K}_r^\circ(n)$ edge sets belongs to
$\mathbb{K}_r^\circ(n)$. -/
theorem isKrCircEdgeSet_sInter {V : Type*} {r : ℕ} (S : Set (Set (Set V)))
    (hS : ∀ E ∈ S, IsKrCircEdgeSet V r E) : IsKrCircEdgeSet V r (⋂₀ S) :=
  ⟨fun X hX E hES ↦ (hS E hES).1 X hX, fun A hA E hES ↦ (hS E hES).2 A (hA E hES)⟩

/-- $\mathbb{K}_r^\circ(n)$ is closed under arbitrary family intersections `sInter`. -/
theorem IsKrCirc.sInter {S : Set (Hypergraph V)} {r : ℕ} (hS : ∀ H ∈ S, IsKrCirc H r) :
    IsKrCirc (sInter S) r := by
  refine ⟨rfl, fun X hX ↦ ?_, fun A hA ↦ ?_⟩
  · simp only [mem_sInter_edgeSet_iff]
    exact fun H hHS ↦ (hS H hHS).2.1 X hX
  · simp only [mem_sInter_edgeSet_iff] at hA ⊢
    exact fun H hHS ↦ (hS H hHS).2.2 A (hA H hHS)

/-- The closure operator on hyperedge families `Set (Set V)` induced by $\mathbb{K}_r^\circ(n)$. -/
@[expose]
def rCircClosureOp (V : Type*) (r : ℕ) : ClosureOperator (Set (Set V)) :=
  ClosureOperator.ofCompletePred (IsKrCircEdgeSet V r) (fun _ ↦ isKrCircEdgeSet_sInter _)

/-- Definitional unfolding of `rCircClosureOp`. -/
lemma rCircClosureOp_def (V : Type*) (r : ℕ) :
    rCircClosureOp V r =
      ClosureOperator.ofCompletePred (IsKrCircEdgeSet V r) (fun _ ↦ isKrCircEdgeSet_sInter _) :=
  rfl

/-- The closure $\langle H \rangle_r^\circ$ of a hypergraph `H` in $\mathbb{K}_r^\circ(n)$. -/
@[expose]
def rCircClosure (r : ℕ) (H : Hypergraph V) : Hypergraph V :=
  ofEdgeSet (rCircClosureOp V r E(H))

/-- Definitional unfolding of `rCircClosure`. -/
lemma rCircClosure_def (r : ℕ) (H : Hypergraph V) :
    rCircClosure r H = ofEdgeSet (rCircClosureOp V r E(H)) := rfl

/-- The vertex set of `rCircClosure r H` is `Set.univ`. -/
@[simp]
theorem rCircClosure_vertexSet (r : ℕ) (H : Hypergraph V) :
    V(rCircClosure r H) = Set.univ := rfl

/-- `rCircClosure r H` belongs to $\mathbb{K}_r^\circ(n)$. -/
theorem isKrCirc_rCircClosure (r : ℕ) (H : Hypergraph V) : IsKrCirc (rCircClosure r H) r := by
  rw [rCircClosure_def, isKrCirc_ofEdgeSet_iff]
  exact (rCircClosureOp V r).isClosed_closure E(H)

/-- Extensivity: every hypergraph `H` is a subhypergraph of `rCircClosure r H`. -/
theorem isSubhypergraph_rCircClosure (r : ℕ) (H : Hypergraph V) :
    H.IsSubhypergraph (rCircClosure r H) :=
  ⟨Set.subset_univ _, (rCircClosureOp V r).le_closure E(H)⟩

/-- Every hyperedge of `H` is a hyperedge of `rCircClosure r H`. -/
theorem mem_rCircClosure_of_mem {r : ℕ} {H : Hypergraph V} {A : Set V} (hA : A ∈ E(H)) :
    A ∈ E(rCircClosure r H) :=
  (isSubhypergraph_rCircClosure r H).2 hA

/-- Monotonicity of `rCircClosure r` under subhypergraph inclusion. -/
theorem rCircClosure_mono {r : ℕ} {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂) :
    (rCircClosure r H₁).IsSubhypergraph (rCircClosure r H₂) :=
  ⟨Set.Subset.rfl, (rCircClosureOp V r).monotone hsub.2⟩

/-- Idempotence of `rCircClosure r`. -/
@[simp]
theorem rCircClosure_idempotent (r : ℕ) (H : Hypergraph V) :
    rCircClosure r (rCircClosure r H) = rCircClosure r H :=
  Hypergraph.ext rfl ((rCircClosureOp V r).idempotent E(H))

/-- Minimality of `rCircClosure r H` among hypergraphs in $\mathbb{K}_r^\circ(n)$ containing `H`. -/
theorem rCircClosure_min {r : ℕ} {H H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (hKr : IsKrCirc H' r) : (rCircClosure r H).IsSubhypergraph H' :=
  ⟨hKr.1 ▸ Set.Subset.rfl, (rCircClosureOp V r).closure_min hsub.2 hKr.2⟩

/-- Membership characterization for `E(rCircClosure r H)`. -/
theorem mem_rCircClosure_edgeSet_iff {r : ℕ} {H : Hypergraph V} {A : Set V} :
    A ∈ E(rCircClosure r H) ↔
      ∀ H' : Hypergraph V, H.IsSubhypergraph H' → IsKrCirc H' r → A ∈ E(H') := by
  refine ⟨fun hA H' hsub hKr ↦ (rCircClosure_min hsub hKr).2 hA, fun h ↦ ?_⟩
  rw [rCircClosure_def, ofEdgeSet_edgeSet]
  have hmem : ∀ E' : Set (Set V), E(H) ⊆ E' → IsKrCircEdgeSet V r E' → A ∈ E' := by
    intro E' hsub hE'
    exact h (ofEdgeSet E') ⟨Set.subset_univ _, hsub⟩ (isKrCirc_ofEdgeSet_iff.mpr hE')
  exact hmem (rCircClosureOp V r E(H)) ((rCircClosureOp V r).le_closure E(H))
    ((rCircClosureOp V r).isClosed_closure E(H))

/-- Every subset `X` with `X.ncard ≤ r` belongs to `E(rCircClosure r H)`. -/
theorem mem_rCircClosure_of_ncard_le (r : ℕ) (H : Hypergraph V) {X : Set V}
    (hX : X.ncard ≤ r) : X ∈ E(rCircClosure r H) :=
  (isKrCirc_rCircClosure r H).2.1 X hX

/-- `E(rCircClosure r H)` is closed under complements. -/
theorem compl_mem_rCircClosure {r : ℕ} {H : Hypergraph V} {A : Set V}
    (hA : A ∈ E(rCircClosure r H)) : Aᶜ ∈ E(rCircClosure r H) :=
  (isKrCirc_rCircClosure r H).2.2 A hA

/-- Two vertex subsets `A, B : Set V` are *$r$-orthogonal* (`IsROrthogonal r A B`) if the
$\mathbb{K}_r$-closure and $\mathbb{K}_r^\circ$-closure of `{A, B}` coincide. -/
def IsROrthogonal (r : ℕ) (A B : Set V) : Prop :=
  rClosure r (ofEdgeSet {A, B}) = rCircClosure r (ofEdgeSet {A, B})

/-- Definitional unfolding of `IsROrthogonal`. -/
lemma isROrthogonal_def (r : ℕ) (A B : Set V) :
    IsROrthogonal r A B ↔
      rClosure r (ofEdgeSet {A, B}) = rCircClosure r (ofEdgeSet {A, B}) := Iff.rfl

/-- Characterization of `IsROrthogonal`. -/
@[simp, grind =]
theorem isROrthogonal_iff {r : ℕ} {A B : Set V} :
    IsROrthogonal r A B ↔
      rClosure r (ofEdgeSet {A, B}) = rCircClosure r (ofEdgeSet {A, B}) := Iff.rfl

/-- A hypergraph `H : Hypergraph V` is *$r$-cross-free* if every pair of hyperedges
`A, B ∈ E(H)` is $r$-orthogonal. -/
def IsRCrossFree (H : Hypergraph V) (r : ℕ) : Prop :=
  ∀ A ∈ E(H), ∀ B ∈ E(H), IsROrthogonal r A B

/-- Definitional unfolding of `IsRCrossFree`. -/
lemma isRCrossFree_def (H : Hypergraph V) (r : ℕ) :
    IsRCrossFree H r ↔ ∀ A ∈ E(H), ∀ B ∈ E(H), IsROrthogonal r A B := Iff.rfl

/-- Characterization of `IsRCrossFree`. -/
@[grind =]
theorem isRCrossFree_iff {H : Hypergraph V} {r : ℕ} :
    IsRCrossFree H r ↔ ∀ A ∈ E(H), ∀ B ∈ E(H), IsROrthogonal r A B := Iff.rfl

/-- Every subhypergraph of an $r$-cross-free hypergraph is $r$-cross-free. -/
theorem IsRCrossFree.mono {r : ℕ} {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂)
    (hH₂ : IsRCrossFree H₂ r) : IsRCrossFree H₁ r :=
  fun A hA B hB ↦ hH₂ A (hsub.2 hA) B (hsub.2 hB)

end ClassKrCircAndOrthogonality

end Papers.arxiv_2212_13822
