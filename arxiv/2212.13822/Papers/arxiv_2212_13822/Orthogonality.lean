module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Pitois, Mohammed Haddad, Hamida Seba, Olivier Togni, "Hypergraphs with Polynomial
Representation: Introducing r-splits", arXiv:2212.13822 (v1), https://arxiv.org/abs/2212.13822.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2212_13822.ClosureSystem

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Characterization and Properties of $r$-Orthogonal Hyperedges

This module formalizes Section 3 (Lemmas 12–15, Observation 1, Corollary 5, the $r = 1$
specialization for $n > 4$, and Example 3) of Pitois, Haddad, Seba, and Togni,
*Hypergraphs with Polynomial Representation: Introducing $r$-splits* (`arXiv:2212.13822v1`).

## Main declarations

* `Papers.arxiv_2212_13822.rCircClosure_trivialOn_univ`,
  `Papers.arxiv_2212_13822.rClosure_trivialOn_univ`,
  `Papers.arxiv_2212_13822.rCircClosure_trivialOn_univ_eq_rClosure`,
  `Papers.arxiv_2212_13822.mem_rClosure_trivialOn_univ_iff`,
  `Papers.arxiv_2212_13822.mem_rCircClosure_trivialOn_univ_iff`: Lemma 12, explicit
  characterization of $\langle \emptyset \rangle_r^\circ = \langle \emptyset \rangle_r$.
* `Papers.arxiv_2212_13822.rCircClosure_pair`,
  `Papers.arxiv_2212_13822.mem_rCircClosure_pair_iff`: Lemma 13, explicit characterization of
  $\langle \{A, B\} \rangle_r^\circ$.
* `Papers.arxiv_2212_13822.isSubhypergraph_rCircClosure_rClosure`: Observation 1,
  $\langle H \rangle_r^\circ \subseteq \langle H \rangle_r$.
* `Papers.arxiv_2212_13822.isROrthogonal_iff_four_imp`: Lemma 14, four-implication
  characterization of $A \perp_r B$.
* `Papers.arxiv_2212_13822.isROrthogonal_iff_sdiff_and_compl`: Corollary 5, symmetric
  set-difference and complement characterization of $A \perp_r B$.
* `Papers.arxiv_2212_13822.isROrthogonal_one_iff`,
  `Papers.arxiv_2212_13822.not_isROrthogonal_one_iff_fin_four`: the $r = 1$ non-crossing
  specialization for $n > 4$ and its $n = 4$ sharpness witness.
* `Papers.arxiv_2212_13822.example3_isROrthogonal_AB`,
  `Papers.arxiv_2212_13822.example3_isROrthogonal_CD`: verification of Example 3
  (`Fin 12`, $r = 3$).
* `Papers.arxiv_2212_13822.isROrthogonal_of_ncard_le`,
  `Papers.arxiv_2212_13822.isROrthogonal_self`,
  `Papers.arxiv_2212_13822.isROrthogonal_compl_self`,
  `Papers.arxiv_2212_13822.IsROrthogonal.symm`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_right`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_left`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_cases`,
  `Papers.arxiv_2212_13822.IsROrthogonal.succ`,
  `Papers.arxiv_2212_13822.IsROrthogonal.mono`: all seven parts of Lemma 15.

## Source correspondence

*  (Lemma 12):
  `Papers.arxiv_2212_13822.rCircClosure_trivialOn_univ`,
  `Papers.arxiv_2212_13822.rClosure_trivialOn_univ`,
  `Papers.arxiv_2212_13822.rCircClosure_trivialOn_univ_eq_rClosure`,
  `Papers.arxiv_2212_13822.mem_rClosure_trivialOn_univ_iff`,
  `Papers.arxiv_2212_13822.mem_rCircClosure_trivialOn_univ_iff`.
*  (Lemma 13): `Papers.arxiv_2212_13822.rCircClosure_pair`,
  `Papers.arxiv_2212_13822.mem_rCircClosure_pair_iff`.
*  (Observation 1):
  `Papers.arxiv_2212_13822.isSubhypergraph_rCircClosure_rClosure`.
*  (Lemma 14):
  `Papers.arxiv_2212_13822.isROrthogonal_iff_four_imp`.
*  (Corollary 5):
  `Papers.arxiv_2212_13822.isROrthogonal_iff_sdiff_and_compl`.
* Lines 1030–1033 ($r = 1$ specialization for $n > 4$):
  `Papers.arxiv_2212_13822.isROrthogonal_one_iff`,
  `Papers.arxiv_2212_13822.not_isROrthogonal_one_iff_fin_four`.
*  and lines 1061–1067 (Example 3):
  `Papers.arxiv_2212_13822.example3_isROrthogonal_AB`,
  `Papers.arxiv_2212_13822.example3_isROrthogonal_CD`.
*  (Lemma 15, parts 1–7):
  `Papers.arxiv_2212_13822.isROrthogonal_of_ncard_le`,
  `Papers.arxiv_2212_13822.isROrthogonal_self`,
  `Papers.arxiv_2212_13822.isROrthogonal_compl_self`,
  `Papers.arxiv_2212_13822.IsROrthogonal.symm`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_right`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_left`,
  `Papers.arxiv_2212_13822.IsROrthogonal.compl_cases`,
  `Papers.arxiv_2212_13822.IsROrthogonal.succ`,
  `Papers.arxiv_2212_13822.IsROrthogonal.mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13822

open Hypergraph

section EmptyAndPairClosures

variable {V : Type*}

private lemma isKr_smallOrLarge [Finite V] (r : ℕ) :
    IsKr (ofEdgeSet {A : Set V | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r}) r := by
  rw [isKr_ofEdgeSet_iff, isKrEdgeSet_def]
  refine ⟨fun X hX ↦ Or.inl hX, ?_, ?_⟩
  · rintro A (hA | hAc)
    · exact Or.inr (by simpa [compl_compl] using hA)
    · exact Or.inl hAc
  · rintro A (hA | hAc) B _ hinter
    · have hsub : A ∩ B = A := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (hA.trans hinter) (Set.toFinite A)
      have hunion : A ∪ B = B := Set.union_eq_right.mpr (hsub ▸ Set.inter_subset_right)
      simpa [hunion]
    · exact Or.inr
        ((Set.ncard_le_ncard (compl_le_compl Set.subset_union_left) (Set.toFinite _)).trans hAc)

/-- Lemma 12 (, `\clho \emptyset` part): on a finite vertex
type `V`, `rCircClosure r (trivialOn Set.univ)` has edge set `{A | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r}`.
-/
theorem rCircClosure_trivialOn_univ [Finite V] (r : ℕ) :
    rCircClosure r (trivialOn (Set.univ : Set V)) =
      ofEdgeSet {A : Set V | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r} := by
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (trivialOn (Set.univ : Set V)).IsSubhypergraph
        (ofEdgeSet {A : Set V | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r}) :=
      ⟨Set.Subset.rfl, Set.empty_subset _⟩
    exact (rCircClosure_min hsub (isKr_smallOrLarge r).isKrCirc).2
  · rintro A (hA | hAc)
    · exact mem_rCircClosure_of_ncard_le r _ hA
    · simpa [compl_compl] using compl_mem_rCircClosure (mem_rCircClosure_of_ncard_le r _ hAc)

/-- Lemma 12 (, `\clh \emptyset` part): on a finite vertex
type `V`, `rClosure r (trivialOn Set.univ)` has edge set `{A | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r}`. -/
theorem rClosure_trivialOn_univ [Finite V] (r : ℕ) :
    rClosure r (trivialOn (Set.univ : Set V)) =
      ofEdgeSet {A : Set V | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r} := by
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (trivialOn (Set.univ : Set V)).IsSubhypergraph
        (ofEdgeSet {A : Set V | A.ncard ≤ r ∨ Aᶜ.ncard ≤ r}) :=
      ⟨Set.Subset.rfl, Set.empty_subset _⟩
    exact (rClosure_min hsub (isKr_smallOrLarge r)).2
  · rintro A (hA | hAc)
    · exact mem_rClosure_of_ncard_le r _ hA
    · simpa [compl_compl] using compl_mem_rClosure (mem_rClosure_of_ncard_le r _ hAc)

/-- Equality `\clho \emptyset = \clh \emptyset` in Lemma 12.
-/
theorem rCircClosure_trivialOn_univ_eq_rClosure [Finite V] (r : ℕ) :
    rCircClosure r (trivialOn (Set.univ : Set V)) =
      rClosure r (trivialOn (Set.univ : Set V)) := by
  rw [rCircClosure_trivialOn_univ, rClosure_trivialOn_univ]

/-- Membership characterization for `E(rClosure r (trivialOn Set.univ))`. -/
@[simp, grind =]
theorem mem_rClosure_trivialOn_univ_iff [Finite V] {r : ℕ} {A : Set V} :
    A ∈ E(rClosure r (trivialOn (Set.univ : Set V))) ↔ A.ncard ≤ r ∨ Aᶜ.ncard ≤ r := by
  rw [rClosure_trivialOn_univ, ofEdgeSet_edgeSet, Set.mem_ofPred_eq]

/-- Membership characterization for `E(rCircClosure r (trivialOn Set.univ))`. -/
@[simp, grind =]
theorem mem_rCircClosure_trivialOn_univ_iff [Finite V] {r : ℕ} {A : Set V} :
    A ∈ E(rCircClosure r (trivialOn (Set.univ : Set V))) ↔ A.ncard ≤ r ∨ Aᶜ.ncard ≤ r := by
  rw [rCircClosure_trivialOn_univ, ofEdgeSet_edgeSet, Set.mem_ofPred_eq]

/-- Lemma 13: on a finite vertex type `V`,
`rCircClosure r (ofEdgeSet {A, B})` equals `ofEdgeSet (E(rClosure r (trivialOn Set.univ)) ∪
{A, B, Aᶜ, Bᶜ})`. -/
theorem rCircClosure_pair [Finite V] (r : ℕ) (A B : Set V) :
    rCircClosure r (ofEdgeSet {A, B}) =
      ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ}) := by
  let H' : Hypergraph V :=
    ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ})
  have hKrCirc : IsKrCirc H' r := by
    rw [isKrCirc_ofEdgeSet_iff, isKrCircEdgeSet_def]
    refine ⟨fun X hX ↦ Or.inl (mem_rClosure_of_ncard_le r _ hX), ?_⟩
    rintro C (hC | hC)
    · exact Or.inl (compl_mem_rClosure hC)
    · refine Or.inr ?_
      rcases hC with rfl | rfl | rfl | rfl <;> simp [compl_compl]
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (ofEdgeSet {A, B}).IsSubhypergraph H' := by
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro C (rfl | rfl) <;> simp [H']
    exact (rCircClosure_min hsub hKrCirc).2
  · rintro C (hC | hC)
    · have hsub0 : (trivialOn (Set.univ : Set V)).IsSubhypergraph (ofEdgeSet {A, B}) :=
        ⟨Set.Subset.rfl, Set.empty_subset _⟩
      rw [← rCircClosure_trivialOn_univ_eq_rClosure] at hC
      exact (rCircClosure_mono hsub0).2 hC
    · have hA : A ∈ E(rCircClosure r (ofEdgeSet {A, B})) :=
        mem_rCircClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inl rfl)
      have hB : B ∈ E(rCircClosure r (ofEdgeSet {A, B})) :=
        mem_rCircClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inr rfl)
      rcases hC with rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact compl_mem_rCircClosure hA
      · exact compl_mem_rCircClosure hB

/-- Membership characterization for `E(rCircClosure r (ofEdgeSet {A, B}))`. -/
theorem mem_rCircClosure_pair_iff [Finite V] {r : ℕ} {A B C : Set V} :
    C ∈ E(rCircClosure r (ofEdgeSet {A, B})) ↔
      (C.ncard ≤ r ∨ Cᶜ.ncard ≤ r) ∨ C = A ∨ C = B ∨ C = Aᶜ ∨ C = Bᶜ := by
  rw [rCircClosure_pair, ofEdgeSet_edgeSet, Set.mem_union, mem_rClosure_trivialOn_univ_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Observation 1: for every hypergraph `H`, `rCircClosure r H` is a
subhypergraph of `rClosure r H`. -/
theorem isSubhypergraph_rCircClosure_rClosure (r : ℕ) (H : Hypergraph V) :
    (rCircClosure r H).IsSubhypergraph (rClosure r H) :=
  rCircClosure_min (isSubhypergraph_rClosure r H) (isKr_rClosure r H).isKrCirc

end EmptyAndPairClosures

section OrthogonalityCharacterizations

variable {V : Type*}

private lemma rClosure_pair_compl_left (r : ℕ) (A B : Set V) :
    rClosure r (ofEdgeSet {Aᶜ, B}) = rClosure r (ofEdgeSet {A, B}) := by
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (ofEdgeSet {Aᶜ, B}).IsSubhypergraph (rClosure r (ofEdgeSet {A, B})) := by
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro C (hC | hC) <;> rw [hC]
      · exact compl_mem_rClosure (mem_rClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inl rfl))
      · exact mem_rClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inr rfl)
    exact (rClosure_min hsub (isKr_rClosure r (ofEdgeSet {A, B}))).2
  · have hsub : (ofEdgeSet {A, B}).IsSubhypergraph (rClosure r (ofEdgeSet {Aᶜ, B})) := by
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro C (hC | hC) <;> rw [hC]
      · simpa [compl_compl] using
          compl_mem_rClosure (mem_rClosure_of_mem (H := ofEdgeSet {Aᶜ, B}) (Or.inl rfl))
      · exact mem_rClosure_of_mem (H := ofEdgeSet {Aᶜ, B}) (Or.inr rfl)
    exact (rClosure_min hsub (isKr_rClosure r (ofEdgeSet {Aᶜ, B}))).2

private lemma rCircClosure_pair_compl_left (r : ℕ) (A B : Set V) :
    rCircClosure r (ofEdgeSet {Aᶜ, B}) = rCircClosure r (ofEdgeSet {A, B}) := by
  refine Hypergraph.ext rfl ?_
  apply Set.Subset.antisymm
  · have hsub : (ofEdgeSet {Aᶜ, B}).IsSubhypergraph (rCircClosure r (ofEdgeSet {A, B})) := by
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro C (hC | hC) <;> rw [hC]
      · exact compl_mem_rCircClosure
          (mem_rCircClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inl rfl))
      · exact mem_rCircClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inr rfl)
    exact (rCircClosure_min hsub (isKrCirc_rCircClosure r (ofEdgeSet {A, B}))).2
  · have hsub : (ofEdgeSet {A, B}).IsSubhypergraph (rCircClosure r (ofEdgeSet {Aᶜ, B})) := by
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro C (hC | hC) <;> rw [hC]
      · simpa [compl_compl] using
          compl_mem_rCircClosure (mem_rCircClosure_of_mem (H := ofEdgeSet {Aᶜ, B}) (Or.inl rfl))
      · exact mem_rCircClosure_of_mem (H := ofEdgeSet {Aᶜ, B}) (Or.inr rfl)
    exact (rCircClosure_min hsub (isKrCirc_rCircClosure r (ofEdgeSet {Aᶜ, B}))).2

private lemma isROrthogonal_compl_left_iff (r : ℕ) (A B : Set V) :
    IsROrthogonal r Aᶜ B ↔ IsROrthogonal r A B := by
  simp only [isROrthogonal_iff, rClosure_pair_compl_left, rCircClosure_pair_compl_left]

private lemma isROrthogonal_symm_iff (r : ℕ) (A B : Set V) :
    IsROrthogonal r A B ↔ IsROrthogonal r B A := by
  simp only [isROrthogonal_iff, Set.pair_comm A B]

private lemma isROrthogonal_compl_right_iff (r : ℕ) (A B : Set V) :
    IsROrthogonal r A Bᶜ ↔ IsROrthogonal r A B := by
  rw [isROrthogonal_symm_iff, isROrthogonal_compl_left_iff, isROrthogonal_symm_iff]

private lemma isROrthogonal_compl_compl_iff (r : ℕ) (A B : Set V) :
    IsROrthogonal r Aᶜ Bᶜ ↔ IsROrthogonal r A B := by
  rw [isROrthogonal_compl_left_iff, isROrthogonal_compl_right_iff]

private lemma ortho_imp_union_eq_or_compl_inter_le [Finite V] {r : ℕ} {A B : Set V}
    (hortho : IsROrthogonal r A B) (hinter : r ≤ (A ∩ B).ncard) :
    A ∪ B = A ∨ A ∪ B = B ∨ (Aᶜ ∩ Bᶜ).ncard ≤ r := by
  have hunion : A ∪ B ∈ E(rClosure r (ofEdgeSet {A, B})) :=
    union_mem_rClosure (mem_rClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inl rfl))
      (mem_rClosure_of_mem (H := ofEdgeSet {A, B}) (Or.inr rfl)) hinter
  rw [isROrthogonal_iff] at hortho
  rw [hortho, mem_rCircClosure_pair_iff] at hunion
  rcases hunion with (hle | hcle) | hA | hB | hAc | hBc
  · have heq : A ∩ B = A ∪ B := Set.eq_of_subset_of_ncard_le
      (Set.inter_subset_left.trans Set.subset_union_left)
      (hle.trans hinter) (Set.toFinite _)
    have hAB : A = B := by
      apply Set.Subset.antisymm
      · intro x hx
        have hx' : x ∈ A ∩ B := heq ▸ Set.mem_union_left B hx
        exact hx'.2
      · intro x hx
        have hx' : x ∈ A ∩ B := heq ▸ Set.mem_union_right A hx
        exact hx'.1
    exact Or.inl (by simp [hAB])
  · exact Or.inr (Or.inr (by simpa [Set.compl_union] using hcle))
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · have hAempty : A = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hxc : x ∈ Aᶜ := hAc ▸ Set.mem_union_left B hx
      exact hxc hx
    have hBuniv : B = Set.univ := by simpa [hAempty] using hAc
    exact Or.inr (Or.inl (by simp [hAempty, hBuniv]))
  · have hBempty : B = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hxc : x ∈ Bᶜ := hBc ▸ Set.mem_union_right A hx
      exact hxc hx
    have hAuniv : A = Set.univ := by simpa [hBempty] using hBc
    exact Or.inl (by simp [hAuniv, hBempty])

private lemma pair_union_mem_of_imp [Finite V] {r : ℕ} (A B : Set V) (H' : Hypergraph V)
    (hE' : E(H') = E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ})
    {C D : Set V} (hC : C ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)))
    (hD : D ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)))
    (himp : r ≤ (C ∩ D).ncard → C ∪ D = C ∨ C ∪ D = D ∨ (Cᶜ ∩ Dᶜ).ncard ≤ r)
    (hcd : r ≤ (C ∩ D).ncard) : C ∪ D ∈ E(H') := by
  rw [hE']
  rcases himp hcd with h1 | h2 | h3
  · rw [h1]
    exact Or.inr hC
  · rw [h2]
    exact Or.inr hD
  · refine Or.inl (mem_rClosure_trivialOn_univ_iff.mpr (Or.inr ?_))
    simpa [Set.compl_union] using h3

private lemma pair_union_mem_of_imp_symm [Finite V] {r : ℕ} (A B : Set V) (H' : Hypergraph V)
    (hE' : E(H') = E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ})
    {C D : Set V} (hC : C ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)))
    (hD : D ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)))
    (himp : r ≤ (D ∩ C).ncard → D ∪ C = D ∨ D ∪ C = C ∨ (Dᶜ ∩ Cᶜ).ncard ≤ r)
    (hcd : r ≤ (C ∩ D).ncard) : C ∪ D ∈ E(H') := by
  rw [Set.union_comm]
  exact pair_union_mem_of_imp A B H' hE' hD hC himp (by rw [Set.inter_comm]; exact hcd)

/-- Lemma 14: explicit four-implication characterization of
$r$-orthogonality `IsROrthogonal r A B` on a finite vertex type `V`. -/
theorem isROrthogonal_iff_four_imp [Finite V] (r : ℕ) (A B : Set V) :
    IsROrthogonal r A B ↔
      (r ≤ (A ∩ B).ncard → A ∪ B = A ∨ A ∪ B = B ∨ (Aᶜ ∩ Bᶜ).ncard ≤ r) ∧
      (r ≤ (Aᶜ ∩ Bᶜ).ncard → Aᶜ ∪ Bᶜ = Aᶜ ∨ Aᶜ ∪ Bᶜ = Bᶜ ∨ (A ∩ B).ncard ≤ r) ∧
      (r ≤ (Aᶜ ∩ B).ncard → Aᶜ ∪ B = Aᶜ ∨ Aᶜ ∪ B = B ∨ (A ∩ Bᶜ).ncard ≤ r) ∧
      (r ≤ (A ∩ Bᶜ).ncard → A ∪ Bᶜ = A ∨ A ∪ Bᶜ = Bᶜ ∨ (Aᶜ ∩ B).ncard ≤ r) := by
  constructor
  · intro hortho
    refine ⟨ortho_imp_union_eq_or_compl_inter_le hortho, ?_, ?_, ?_⟩
    · have h1 := ortho_imp_union_eq_or_compl_inter_le
        ((isROrthogonal_compl_compl_iff r A B).mpr hortho)
      simpa [compl_compl] using h1
    · have h2 := ortho_imp_union_eq_or_compl_inter_le
        ((isROrthogonal_compl_left_iff r A B).mpr hortho)
      simpa [compl_compl] using h2
    · have h3 := ortho_imp_union_eq_or_compl_inter_le
        ((isROrthogonal_compl_right_iff r A B).mpr hortho)
      simpa [compl_compl] using h3
  · rintro ⟨hAB, hAcBc, hAcB, hABc⟩
    rw [isROrthogonal_iff]
    refine Hypergraph.ext rfl ?_
    apply Set.Subset.antisymm
    · let H' : Hypergraph V :=
        ofEdgeSet (E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ})
      have hE' : E(H') = E(rClosure r (trivialOn (Set.univ : Set V))) ∪ {A, B, Aᶜ, Bᶜ} := rfl
      have hKr : IsKr H' r := by
        rw [isKr_ofEdgeSet_iff, isKrEdgeSet_def]
        refine ⟨fun X hX ↦ Or.inl (mem_rClosure_of_ncard_le r _ hX), ?_, ?_⟩
        · rintro C (hC | hC)
          · exact Or.inl (compl_mem_rClosure hC)
          · refine Or.inr ?_
            rcases hC with rfl | rfl | rfl | rfl <;> simp [compl_compl]
        · intro C hC D hD hinter
          rcases hC with hC0 | hCmem
          · rw [mem_rClosure_trivialOn_univ_iff] at hC0
            rcases hC0 with hle | hcle
            · have hsub : C ∩ D = C := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
                (hle.trans hinter) (Set.toFinite C)
              have hunion : C ∪ D = D := Set.union_eq_right.mpr (hsub ▸ Set.inter_subset_right)
              simpa [hunion] using hD
            · refine Or.inl (mem_rClosure_trivialOn_univ_iff.mpr (Or.inr ?_))
              exact (Set.ncard_le_ncard (compl_le_compl Set.subset_union_left)
                (Set.toFinite _)).trans hcle
          · rcases hD with hD0 | hDmem
            · rw [mem_rClosure_trivialOn_univ_iff] at hD0
              rcases hD0 with hle | hcle
              · have hsub : C ∩ D = D := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
                  (hle.trans hinter) (Set.toFinite D)
                have hunion : C ∪ D = C := Set.union_eq_left.mpr (hsub ▸ Set.inter_subset_left)
                rw [hunion]
                exact Or.inr hCmem
              · refine Or.inl (mem_rClosure_trivialOn_univ_iff.mpr (Or.inr ?_))
                exact (Set.ncard_le_ncard (compl_le_compl Set.subset_union_right)
                  (Set.toFinite _)).trans hcle
            · have hmemA : A ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)) := by simp
              have hmemB : B ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)) := by simp
              have hmemAc : Aᶜ ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)) := by simp
              have hmemBc : Bᶜ ∈ ({A, B, Aᶜ, Bᶜ} : Set (Set V)) := by simp
              have huniv : (Set.univ : Set V) ∈ E(H') := by
                refine Or.inl (mem_rClosure_trivialOn_univ_iff.mpr (Or.inr ?_))
                simp
              have hAcBc' : r ≤ (Aᶜ ∩ Bᶜ).ncard →
                  Aᶜ ∪ Bᶜ = Aᶜ ∨ Aᶜ ∪ Bᶜ = Bᶜ ∨ (Aᶜᶜ ∩ Bᶜᶜ).ncard ≤ r := by
                simpa [compl_compl] using hAcBc
              have hAcB' : r ≤ (Aᶜ ∩ B).ncard →
                  Aᶜ ∪ B = Aᶜ ∨ Aᶜ ∪ B = B ∨ (Aᶜᶜ ∩ Bᶜ).ncard ≤ r := by
                simpa [compl_compl] using hAcB
              have hABc' : r ≤ (A ∩ Bᶜ).ncard →
                  A ∪ Bᶜ = A ∨ A ∪ Bᶜ = Bᶜ ∨ (Aᶜ ∩ Bᶜᶜ).ncard ≤ r := by
                simpa [compl_compl] using hABc
              rcases hCmem with hC | hC | hC | hC <;>
                rcases hDmem with hD | hD | hD | hD <;>
                rw [hC, hD] at hinter ⊢
              all_goals first
                | (rw [Set.union_self]; exact Or.inr (by simp))
                | (rw [Set.union_compl_self]; exact huniv)
                | (rw [Set.compl_union_self]; exact huniv)
                | exact pair_union_mem_of_imp A B H' hE' hmemA hmemB hAB hinter
                | exact pair_union_mem_of_imp A B H' hE' hmemA hmemBc hABc' hinter
                | exact pair_union_mem_of_imp A B H' hE' hmemAc hmemB hAcB' hinter
                | exact pair_union_mem_of_imp A B H' hE' hmemAc hmemBc hAcBc' hinter
                | exact pair_union_mem_of_imp_symm A B H' hE' hmemB hmemA hAB hinter
                | exact pair_union_mem_of_imp_symm A B H' hE' hmemB hmemAc hAcB' hinter
                | exact pair_union_mem_of_imp_symm A B H' hE' hmemBc hmemA hABc' hinter
                | exact pair_union_mem_of_imp_symm A B H' hE' hmemBc hmemAc hAcBc' hinter
      have hsub : (ofEdgeSet {A, B}).IsSubhypergraph H' := by
        refine ⟨Set.Subset.rfl, ?_⟩
        rintro C (rfl | rfl) <;> simp [H']
      have hle := (rClosure_min hsub hKr).2
      rw [rCircClosure_pair]
      exact hle
    · exact (isSubhypergraph_rCircClosure_rClosure r (ofEdgeSet {A, B})).2

private lemma two_imp_iff_lt_or_eq (r x y : ℕ) (P : Prop) :
    ((r ≤ x → P ∨ y ≤ r) ∧ (r ≤ y → P ∨ x ≤ r)) ↔
      (x < r ∨ P ∨ y < r ∨ (x = r ∧ y = r)) := by
  by_cases hP : P
  · simp [hP]
  · simp only [hP, false_or]
    omega

/-- Corollary 5: symmetric set-difference and complement
characterization of `IsROrthogonal r A B` on a finite vertex type `V`. -/
theorem isROrthogonal_iff_sdiff_and_compl [Finite V] (r : ℕ) (A B : Set V) :
    IsROrthogonal r A B ↔
      ((A ∩ B).ncard < r ∨ A ⊆ B ∨ B ⊆ A ∨ (A ∪ B)ᶜ.ncard < r ∨
        ((A ∩ B).ncard = r ∧ (A ∪ B)ᶜ.ncard = r)) ∧
      ((A \ B).ncard < r ∨ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅ ∨ (B \ A).ncard < r ∨
        ((A \ B).ncard = r ∧ (B \ A).ncard = r)) := by
  rw [isROrthogonal_iff_four_imp]
  have h1 : A ∪ B = A ∨ A ∪ B = B ↔ A ⊆ B ∨ B ⊆ A := by
    rw [Set.union_eq_left, Set.union_eq_right, or_comm]
  have h2 : Aᶜ ∪ Bᶜ = Aᶜ ∨ Aᶜ ∪ Bᶜ = Bᶜ ↔ A ⊆ B ∨ B ⊆ A := by
    rw [Set.union_eq_left, Set.union_eq_right, Set.compl_subset_compl, Set.compl_subset_compl]
  have h3 : Aᶜ ∪ B = Aᶜ ∨ Aᶜ ∪ B = B ↔ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅ := by
    rw [Set.union_eq_left, Set.union_eq_right, Set.subset_compl_iff_disjoint_left,
      Set.disjoint_iff_inter_eq_empty, Set.compl_subset_iff_union, Set.compl_empty_iff]
  have h4 : A ∪ Bᶜ = A ∨ A ∪ Bᶜ = Bᶜ ↔ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅ := by
    rw [Set.union_eq_left, Set.union_eq_right, Set.compl_subset_iff_union, Set.compl_empty_iff,
      Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
      Set.union_comm B A, or_comm]
  have hc1 : (Aᶜ ∩ Bᶜ).ncard = (A ∪ B)ᶜ.ncard := by rw [Set.compl_union]
  have hc2 : (Aᶜ ∩ B).ncard = (B \ A).ncard := by rw [Set.sdiff_eq, Set.inter_comm]
  have hc3 : (A ∩ Bᶜ).ncard = (A \ B).ncard := by rw [Set.sdiff_eq]
  have hL1 : (A ∪ B = A ∨ A ∪ B = B ∨ (Aᶜ ∩ Bᶜ).ncard ≤ r) ↔
      (A ⊆ B ∨ B ⊆ A) ∨ (A ∪ B)ᶜ.ncard ≤ r := by
    rw [← or_assoc, h1, hc1]
  have hL2 : (Aᶜ ∪ Bᶜ = Aᶜ ∨ Aᶜ ∪ Bᶜ = Bᶜ ∨ (A ∩ B).ncard ≤ r) ↔
      (A ⊆ B ∨ B ⊆ A) ∨ (A ∩ B).ncard ≤ r := by
    rw [← or_assoc, h2]
  have hR1 : (Aᶜ ∪ B = Aᶜ ∨ Aᶜ ∪ B = B ∨ (A ∩ Bᶜ).ncard ≤ r) ↔
      (A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅) ∨ (A \ B).ncard ≤ r := by
    rw [← or_assoc, h3, hc3]
  have hR2 : (A ∪ Bᶜ = A ∨ A ∪ Bᶜ = Bᶜ ∨ (Aᶜ ∩ B).ncard ≤ r) ↔
      (A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅) ∨ (B \ A).ncard ≤ r := by
    rw [← or_assoc, h4, hc2]
  rw [hL1, hL2, hR1, hR2, hc1, hc2, hc3]
  have ha := two_imp_iff_lt_or_eq r (A ∩ B).ncard (A ∪ B)ᶜ.ncard (A ⊆ B ∨ B ⊆ A)
  have hb := (and_comm.trans
    (two_imp_iff_lt_or_eq r (A \ B).ncard (B \ A).ncard (A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅)))
  simpa only [← or_assoc, ← and_assoc] using and_congr ha hb

/-- Compiled $r = 1$ specialization (Section 3, lines 1030–1033): when `4 < Fintype.card V`,
`IsROrthogonal 1 A B` holds if and only if `A ⊆ B ∨ B ⊆ A ∨ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅`. -/
theorem isROrthogonal_one_iff [Fintype V] (hn : 4 < Fintype.card V) (A B : Set V) :
    IsROrthogonal 1 A B ↔ A ⊆ B ∨ B ⊆ A ∨ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅ := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  have hi0 : (A ∩ B).ncard < 1 ↔ A ∩ B = ∅ := by
    rw [Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite _)]
  have hcu0 : (A ∪ B)ᶜ.ncard < 1 ↔ (A ∪ B)ᶜ = ∅ := by
    rw [Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite _)]
  have hs10 : (A \ B).ncard < 1 ↔ A ⊆ B := by
    rw [Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty]
  have hs20 : (B \ A).ncard < 1 ↔ B ⊆ A := by
    rw [Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty]
  rw [hi0, hcu0, hs10, hs20]
  constructor
  · rintro ⟨hL, hR⟩
    by_contra hnone
    have hAB : ¬ A ⊆ B := fun h ↦ hnone (Or.inl h)
    have hBA : ¬ B ⊆ A := fun h ↦ hnone (Or.inr (Or.inl h))
    have hi : ¬ A ∩ B = ∅ := fun h ↦ hnone (Or.inr (Or.inr (Or.inl h)))
    have hcu : ¬ (A ∪ B)ᶜ = ∅ := fun h ↦ hnone (Or.inr (Or.inr (Or.inr h)))
    have hL' : (A ∩ B).ncard = 1 ∧ (A ∪ B)ᶜ.ncard = 1 := by
      rcases hL with h | h | h | h | h
      · exact absurd h hi
      · exact absurd h hAB
      · exact absurd h hBA
      · exact absurd h hcu
      · exact h
    have hR' : (A \ B).ncard = 1 ∧ (B \ A).ncard = 1 := by
      rcases hR with h | h | h | h | h
      · exact absurd h hAB
      · exact absurd h hi
      · exact absurd h hcu
      · exact absurd h hBA
      · exact h
    have hunion : (A ∪ B).ncard = (A \ B).ncard + (A ∩ B).ncard + (B \ A).ncard := by
      have h1 : A ∪ B = (A \ B) ∪ (A ∩ B) ∪ (B \ A) := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
      have hd1 : Disjoint (A \ B) (A ∩ B) :=
        Set.disjoint_left.mpr fun x ⟨_, hxB⟩ ⟨_, hxB'⟩ ↦ hxB hxB'
      have hd2 : Disjoint ((A \ B) ∪ (A ∩ B)) (B \ A) := by
        rw [Set.disjoint_union_left]
        exact ⟨Set.disjoint_left.mpr fun x ⟨hxA, _⟩ ⟨_, hxA'⟩ ↦ hxA' hxA,
          Set.disjoint_left.mpr fun x ⟨hxA, _⟩ ⟨_, hxA'⟩ ↦ hxA' hxA⟩
      rw [h1, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)]
    have hsum : (A ∪ B).ncard + (A ∪ B)ᶜ.ncard = Fintype.card V := by
      simpa [Set.ncard_univ] using Set.ncard_add_ncard_compl (A ∪ B)
    omega
  · rintro (h | h | h | h) <;> simp [h]

/-- Sharpness of `n > 4` in `isROrthogonal_one_iff`: on `Fin 4`, `{0, 1}` and `{1, 2}` are
`1`-orthogonal even though none of `A ⊆ B`, `B ⊆ A`, `A ∩ B = ∅`, or `(A ∪ B)ᶜ = ∅` holds. -/
theorem not_isROrthogonal_one_iff_fin_four :
    let A : Set (Fin 4) := {0, 1}
    let B : Set (Fin 4) := {1, 2}
    IsROrthogonal 1 A B ∧ ¬ (A ⊆ B ∨ B ⊆ A ∨ A ∩ B = ∅ ∨ (A ∪ B)ᶜ = ∅) := by
  intro A B
  have hi : A ∩ B = (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [A, B]
  have hcu : (A ∪ B)ᶜ = (({3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [A, B]
  have hs1 : A \ B = (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [A, B]
  have hs2 : B \ A = (({2} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext x; fin_cases x <;> simp [A, B]
  refine ⟨?_, ?_⟩
  · rw [isROrthogonal_iff_sdiff_and_compl, hi, hcu, hs1, hs2]
    simp
  · rintro (h | h | h | h)
    · have : (0 : Fin 4) ∈ B := h (by simp [A])
      simp [B] at this
    · have : (2 : Fin 4) ∈ A := h (by simp [B])
      simp [A] at this
    · have : (1 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ (by simp [A, B])
      simp at this
    · have : (3 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ (by simp [A, B])
      simp at this

end OrthogonalityCharacterizations

section ExampleThreeAndLemma15

variable {V : Type*}

/-- Example 3 (, first pair): on `Fin 12` with `r = 3`, `A = {0, 1, 2}`
and `B = {1, 2, 3, 4, 5}` (0-indexed `{1, 2, 3}` and `{2, 3, 4, 5, 6}`) are `3`-orthogonal. -/
theorem example3_isROrthogonal_AB :
    IsROrthogonal 3 ({0, 1, 2} : Set (Fin 12)) {1, 2, 3, 4, 5} := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  have hi : ({0, 1, 2} : Set (Fin 12)) ∩ {1, 2, 3, 4, 5} =
      (({1, 2} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  have hsd : ({0, 1, 2} : Set (Fin 12)) \ {1, 2, 3, 4, 5} =
      (({0} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  simp [hi, hsd]

/-- Example 3 (, second pair): on `Fin 12` with `r = 3`,
`C = {0, 1, 2, 3, 4, 5}` and `D = {3, 4, 5, 6, 7, 8}` are `3`-orthogonal. -/
theorem example3_isROrthogonal_CD :
    IsROrthogonal 3 ({0, 1, 2, 3, 4, 5} : Set (Fin 12)) {3, 4, 5, 6, 7, 8} := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  have hi : ({0, 1, 2, 3, 4, 5} : Set (Fin 12)) ∩ {3, 4, 5, 6, 7, 8} =
      (({3, 4, 5} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  have hcu : (({0, 1, 2, 3, 4, 5} : Set (Fin 12)) ∪ {3, 4, 5, 6, 7, 8})ᶜ =
      (({9, 10, 11} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  have hsd1 : ({0, 1, 2, 3, 4, 5} : Set (Fin 12)) \ {3, 4, 5, 6, 7, 8} =
      (({0, 1, 2} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  have hsd2 : ({3, 4, 5, 6, 7, 8} : Set (Fin 12)) \ {0, 1, 2, 3, 4, 5} =
      (({6, 7, 8} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext x; fin_cases x <;> simp
  simp [hi, hsd1, hsd2]

/-- Lemma 15(1): if `A.ncard ≤ r`, then `IsROrthogonal r A B`. -/
theorem isROrthogonal_of_ncard_le [Finite V] {r : ℕ} {A B : Set V} (hA : A.ncard ≤ r) :
    IsROrthogonal r A B := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  have hi : (A ∩ B).ncard ≤ r :=
    (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite A)).trans hA
  have hsd : (A \ B).ncard ≤ r :=
    (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite A)).trans hA
  refine ⟨?_, ?_⟩
  · rcases lt_or_eq_of_le hi with hlt | heq
    · exact Or.inl hlt
    · have hsub : A ∩ B = A :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hA.trans_eq heq.symm) (Set.toFinite A)
      exact Or.inr (Or.inl (hsub ▸ Set.inter_subset_right))
  · rcases lt_or_eq_of_le hsd with hlt | heq
    · exact Or.inl hlt
    · have hsub : A \ B = A :=
        Set.eq_of_subset_of_ncard_le Set.sdiff_subset (hA.trans_eq heq.symm) (Set.toFinite A)
      have hdisj : A ∩ B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxA hxB
        have hx : x ∈ A \ B := hsub.symm.subset hxA
        exact hx.2 hxB
      exact Or.inr (Or.inl hdisj)

/-- Lemma 15(2): reflexivity `IsROrthogonal r A A`. -/
theorem isROrthogonal_self [Finite V] (r : ℕ) (A : Set V) : IsROrthogonal r A A := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  refine ⟨Or.inr (Or.inl Set.Subset.rfl), ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  · exact Or.inl (by simp [hr])

/-- Lemma 15(3): complement-reflexivity `IsROrthogonal r A Aᶜ`. -/
theorem isROrthogonal_compl_self [Finite V] (r : ℕ) (A : Set V) : IsROrthogonal r A Aᶜ := by
  rw [isROrthogonal_iff_sdiff_and_compl]
  refine ⟨?_, Or.inr (Or.inl (Set.inter_compl_self A))⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  · exact Or.inl (by simp [hr])

/-- Lemma 15(4): symmetry `IsROrthogonal r A B → IsROrthogonal r B A`.
-/
theorem IsROrthogonal.symm {r : ℕ} {A B : Set V} (h : IsROrthogonal r A B) :
    IsROrthogonal r B A :=
  (isROrthogonal_symm_iff r A B).mp h

/-- Lemma 15(5): right complement stability
`IsROrthogonal r A B → IsROrthogonal r A Bᶜ`. -/
theorem IsROrthogonal.compl_right {r : ℕ} {A B : Set V} (h : IsROrthogonal r A B) :
    IsROrthogonal r A Bᶜ :=
  (isROrthogonal_compl_right_iff r A B).mpr h

/-- Left complement stability `IsROrthogonal r A B → IsROrthogonal r Aᶜ B`. -/
theorem IsROrthogonal.compl_left {r : ℕ} {A B : Set V} (h : IsROrthogonal r A B) :
    IsROrthogonal r Aᶜ B :=
  (isROrthogonal_compl_left_iff r A B).mpr h

/-- Lemma 15(6): full complement invariance across `{A, Aᶜ}` and
`{B, Bᶜ}`. -/
theorem IsROrthogonal.compl_cases {r : ℕ} {A B A' B' : Set V} (h : IsROrthogonal r A B)
    (hA : A' = A ∨ A' = Aᶜ) (hB : B' = B ∨ B' = Bᶜ) : IsROrthogonal r A' B' := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact h
  · exact h.compl_right
  · exact h.compl_left
  · exact h.compl_left.compl_right

/-- Lemma 15(7): step monotonicity
`IsROrthogonal r A B → IsROrthogonal (r + 1) A B`. -/
theorem IsROrthogonal.succ [Finite V] {r : ℕ} {A B : Set V} (h : IsROrthogonal r A B) :
    IsROrthogonal (r + 1) A B := by
  rw [isROrthogonal_iff_sdiff_and_compl] at h ⊢
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rcases h1 with hlt | hsub1 | hsub2 | hcu | ⟨heq1, heq2⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl hsub1)
    · exact Or.inr (Or.inr (Or.inl hsub2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inl (by omega)
  · rcases h2 with hlt | hinter | hcu | hsd | ⟨heq1, heq2⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl hinter)
    · exact Or.inr (Or.inr (Or.inl hcu))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inl (by omega)

/-- Order monotonicity of $r$-orthogonality: `r ≤ s → IsROrthogonal r A B → IsROrthogonal s A B`.
-/
theorem IsROrthogonal.mono [Finite V] {r s : ℕ} (hrs : r ≤ s) {A B : Set V}
    (h : IsROrthogonal r A B) : IsROrthogonal s A B := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact ih.succ

end ExampleThreeAndLemma15

end Papers.arxiv_2212_13822
