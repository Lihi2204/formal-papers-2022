module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic van der Zypen, "Counterexample to a
   conjecture of Aharoni and Korman", arXiv:2205.02296, https://arxiv.org/abs/2205.02296.
   Original paper copyright (c) 2022 Dominic van der Zypen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EdgeCover

/-!
# Counterexample to a Conjecture of Aharoni and Korman

Formalization of Dominic van der Zypen, *Counterexample to a conjecture of Aharoni and Korman*
(`main.tex`, `arXiv:2205.02296`), constructed in Lean 4 under
standard Lean axioms on top of `Mathlib` and the reusable edge-cover API in
`PaperLib.Combinatorics.Hypergraph.EdgeCover`.

All declarations live in `namespace Papers.arxiv_2205_02296`.

## Main declarations

- `isMinimalEdgeCover_of_isStronglyMinimalEdgeCover`: Observation 1.1, showing that every
  strongly minimal edge cover is inclusion-minimal.
- `Papers.arxiv_2205_02296.omegaFiniteHypergraph`,
  `Papers.arxiv_2205_02296.omegaFiniteHypergraph_def`,
  `Papers.arxiv_2205_02296.omegaFiniteHypergraph_vertexSet`,
  `Papers.arxiv_2205_02296.omegaFiniteHypergraph_edgeSet`,
  `Papers.arxiv_2205_02296.mem_omegaFiniteHypergraph_edgeSet_iff`,
  `Papers.arxiv_2205_02296.omegaFiniteHypergraph_hasFiniteEdges`,
  `Papers.arxiv_2205_02296.sUnion_edgeSet_omegaFiniteHypergraph`,
  `Papers.arxiv_2205_02296.exists_isEdgeCover_omegaFiniteHypergraph`,
  `Papers.arxiv_2205_02296.isMinimalEdgeCover_singletons_omegaFiniteHypergraph`: the hypergraph
  on `ℕ` whose hyperedges are all finite subsets of `ℕ`, together with its finite-edge, covering,
  and inclusion-minimal-edge-cover witnesses.
- `Papers.arxiv_2205_02296.exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges`: every
  edge cover of a finite-edge hypergraph with an infinite vertex set contains at least two distinct
  hyperedges.
- `Papers.arxiv_2205_02296.exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn`:
  given an inclusion-minimal edge cover `M` of `finiteSubsetsOn s` for an infinite set `s`,
  replacing two distinct edges `a, b ∈ M` by `a ∪ b` produces an edge cover `K` with
  `#(K \ M) = 1 < 2 = #(M \ K)`.
- `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite`,
  `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`,
  `Papers.arxiv_2205_02296.not_exists_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`: Lemma
  2.1, proving nonexistence of strongly minimal edge covers on
  `finiteSubsetsOn s` for infinite `s`, and in particular on `omegaFiniteHypergraph`.
- `Papers.arxiv_2205_02296.AharoniKormanConjecture`,
  `Papers.arxiv_2205_02296.aharoniKormanConjecture_def`,
  `Papers.arxiv_2205_02296.not_aharoniKormanConjecture`,
  `Papers.arxiv_2205_02296.not_aharoniKormanConjecture_type0`: universe-polymorphic formulation
  and refutation of Conjecture 5.4 of Aharoni and Korman.

## Source correspondence

- `main.tex`:
  - Section 1 (`Introduction`, lines 41–60):
    - Definitions of hypergraph, edge cover, and strongly minimal cover: `Hypergraph`,
      `Hypergraph.IsEdgeCover`, `Hypergraph.IsMinimalEdgeCover`,
      `Hypergraph.IsStronglyMinimalEdgeCover` (`Mathlib.Combinatorics.Hypergraph.Basic` and
      `PaperLib.Combinatorics.Hypergraph.EdgeCover`).
    - Observation 1.1 (`\label{minobs}`, lines 53–59):
      `Papers.arxiv_2205_02296.isMinimalEdgeCover_of_isStronglyMinimalEdgeCover`.
  - Section 2 (`The counterexample`, lines 62–88):
    - Conjecture 5.4 of Aharoni and Korman (lines 63–65):
      `Papers.arxiv_2205_02296.AharoniKormanConjecture`,
      `Papers.arxiv_2205_02296.aharoniKormanConjecture_def`,
      `Papers.arxiv_2205_02296.not_aharoniKormanConjecture`,
      `Papers.arxiv_2205_02296.not_aharoniKormanConjecture_type0`.
    - Lemma 2.1 (`\label{mainlemma}`, lines 66–87):
      `Papers.arxiv_2205_02296.omegaFiniteHypergraph`,
      `Papers.arxiv_2205_02296.exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges`,
      `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite`,
      `Papers.arxiv_2205_02296.not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`,
      `Papers.arxiv_2205_02296.not_exists_isStronglyMinimalEdgeCover_omegaFiniteHypergraph`
      (via `exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn`).

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02296

open Hypergraph
open scoped Cardinal

/-! ### Section 1: Observation 1.1 -/

section Observation

/-- **Observation 1.1** (`\label{minobs}`, `main.tex`, lines 53–59):
if `M` is a strongly minimal edge cover of a hypergraph `H`, then `M` is minimal with respect to
set inclusion. -/
theorem isMinimalEdgeCover_of_isStronglyMinimalEdgeCover {V : Type*} {H : Hypergraph V}
    {M : Set (Set V)} (hM : H.IsStronglyMinimalEdgeCover M) : H.IsMinimalEdgeCover M :=
  hM.isMinimalEdgeCover

end Observation

/-! ### The finite-subsets hypergraph on `ℕ` -/

section OmegaHypergraph

/-- The hypergraph on `ℕ` whose vertex set is `Set.univ` and whose hyperedges are all finite
subsets of `ℕ`. -/
def omegaFiniteHypergraph : Hypergraph ℕ :=
  finiteSubsetsOn (Set.univ : Set ℕ)

/-- Definitional unfolding of `Papers.arxiv_2205_02296.omegaFiniteHypergraph`. -/
lemma omegaFiniteHypergraph_def :
    omegaFiniteHypergraph = finiteSubsetsOn (Set.univ : Set ℕ) :=
  rfl

/-- The vertex set of `omegaFiniteHypergraph` is `Set.univ : Set ℕ`. -/
@[simp]
theorem omegaFiniteHypergraph_vertexSet : V(omegaFiniteHypergraph) = Set.univ := by
  rw [omegaFiniteHypergraph_def, finiteSubsetsOn_vertexSet]

/-- The hyperedge set of `omegaFiniteHypergraph` consists of all finite subsets of `ℕ`. -/
theorem omegaFiniteHypergraph_edgeSet :
    E(omegaFiniteHypergraph) = {e : Set ℕ | e.Finite} := by
  rw [omegaFiniteHypergraph_def, finiteSubsetsOn_edgeSet]
  ext e
  simp

/-- Membership characterization for hyperedges of `omegaFiniteHypergraph`. -/
@[simp, grind =]
theorem mem_omegaFiniteHypergraph_edgeSet_iff {e : Set ℕ} :
    e ∈ E(omegaFiniteHypergraph) ↔ e.Finite := by
  rw [omegaFiniteHypergraph_def, mem_finiteSubsetsOn_univ_edgeSet_iff]

/-- Every hyperedge of `omegaFiniteHypergraph` is finite. -/
theorem omegaFiniteHypergraph_hasFiniteEdges : omegaFiniteHypergraph.HasFiniteEdges := by
  rw [omegaFiniteHypergraph_def]
  exact hasFiniteEdges_finiteSubsetsOn (Set.univ : Set ℕ)

/-- Every vertex of `omegaFiniteHypergraph` belongs to at least one hyperedge. -/
theorem sUnion_edgeSet_omegaFiniteHypergraph :
    ⋃₀ E(omegaFiniteHypergraph) = V(omegaFiniteHypergraph) := by
  rw [omegaFiniteHypergraph_def, sUnion_edgeSet_finiteSubsetsOn, finiteSubsetsOn_vertexSet]

/-- `omegaFiniteHypergraph` admits at least one edge cover. -/
theorem exists_isEdgeCover_omegaFiniteHypergraph :
    ∃ K, omegaFiniteHypergraph.IsEdgeCover K :=
  (exists_isEdgeCover_iff omegaFiniteHypergraph).mpr sUnion_edgeSet_omegaFiniteHypergraph

/-- The family of all singleton sets `{{n} | n : ℕ}` is an inclusion-minimal edge cover of
`omegaFiniteHypergraph`. -/
theorem isMinimalEdgeCover_singletons_omegaFiniteHypergraph :
    omegaFiniteHypergraph.IsMinimalEdgeCover (Set.range (fun n : ℕ ↦ ({n} : Set ℕ))) := by
  rw [isMinimalEdgeCover_iff_forall_private_vertex]
  refine ⟨isEdgeCover_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact mem_omegaFiniteHypergraph_edgeSet_iff.mpr (Set.finite_singleton n)
  · rw [omegaFiniteHypergraph_vertexSet]
    ext n
    simp
  · rintro _ ⟨n, rfl⟩
    refine ⟨n, Set.mem_singleton n, ?_⟩
    rintro _ ⟨m, rfl⟩ hn
    rw [Set.mem_singleton_iff] at hn
    rw [hn]

end OmegaHypergraph

/-! ### Replacement construction and nonexistence of strongly minimal covers -/

section Replacement

/-- Every edge cover of a finite-edge hypergraph with an infinite vertex set contains at least
two distinct hyperedges. -/
theorem exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges {V : Type*}
    {H : Hypergraph V} (hfin : H.HasFiniteEdges) (hV : V(H).Infinite) {M : Set (Set V)}
    (hM : H.IsEdgeCover M) : ∃ a ∈ M, ∃ b ∈ M, a ≠ b := by
  by_contra hno
  push Not at hno
  obtain ⟨v, hv⟩ := hV.nonempty
  obtain ⟨a, haM, -⟩ := hM.exists_mem hv
  have ha_fin : a.Finite := hfin.finite_of_mem (hM.subset_edgeSet haM)
  have hV_sub : V(H) ⊆ a := by
    intro w hw
    obtain ⟨b, hbM, hwb⟩ := hM.exists_mem hw
    exact (hno b hbM a haM) ▸ hwb
  exact hV (ha_fin.subset hV_sub)

/-- Given an inclusion-minimal edge cover `M` of `finiteSubsetsOn s` for an infinite set `s`,
replacing two distinct edges `a, b ∈ M` by `a ∪ b` yields an edge cover `K` satisfying
`#(K \ M) = 1`, `#(M \ K) = 2`, and `#(K \ M) < #(M \ K)`. -/
theorem exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn {V : Type*}
    {s : Set V} (hs : s.Infinite) {M : Set (Set V)}
    (hM : (finiteSubsetsOn s).IsMinimalEdgeCover M) :
    ∃ K : Set (Set V),
      (finiteSubsetsOn s).IsEdgeCover K ∧
      #(K \ M : Set (Set V)) = 1 ∧
      #(M \ K : Set (Set V)) = 2 ∧
      #(K \ M : Set (Set V)) < #(M \ K : Set (Set V)) := by
  have hV : V(finiteSubsetsOn s).Infinite := by
    rw [finiteSubsetsOn_vertexSet]
    exact hs
  obtain ⟨a, haM, b, hbM, hab_ne⟩ :=
    exists_two_mem_of_isEdgeCover_of_infinite_hasFiniteEdges
      (hasFiniteEdges_finiteSubsetsOn s) hV hM.isEdgeCover
  have hna : ¬ a ⊆ b := hM.not_subset_of_ne haM hbM hab_ne
  have hnb : ¬ b ⊆ a := hM.not_subset_of_ne hbM haM hab_ne.symm
  have hunion_notMem : a ∪ b ∉ M := hM.union_notMem haM hbM hab_ne
  have ha_ne_union : a ≠ a ∪ b := fun h ↦ hnb (h ▸ Set.subset_union_right)
  have hb_ne_union : b ≠ a ∪ b := fun h ↦ hna (h ▸ Set.subset_union_left)
  let K : Set (Set V) := insert (a ∪ b) (M \ {a, b})
  have hK_cov : (finiteSubsetsOn s).IsEdgeCover K := by
    refine isEdgeCover_iff_subset_sUnion.mpr ⟨?_, ?_⟩
    · intro e he
      rcases he with rfl | ⟨heM, -⟩
      · obtain ⟨ha_sub, ha_fin⟩ :=
          mem_finiteSubsetsOn_edgeSet_iff.mp (hM.isEdgeCover.subset_edgeSet haM)
        obtain ⟨hb_sub, hb_fin⟩ :=
          mem_finiteSubsetsOn_edgeSet_iff.mp (hM.isEdgeCover.subset_edgeSet hbM)
        exact mem_finiteSubsetsOn_edgeSet_iff.mpr
          ⟨Set.union_subset ha_sub hb_sub, ha_fin.union hb_fin⟩
      · exact hM.isEdgeCover.subset_edgeSet heM
    · intro x hx
      obtain ⟨e, heM, hxe⟩ := hM.isEdgeCover.exists_mem hx
      by_cases hea : e = a
      · exact Set.mem_sUnion_of_mem (Set.mem_union_left b (hea ▸ hxe)) (Or.inl rfl)
      · by_cases heb : e = b
        · exact Set.mem_sUnion_of_mem (Set.mem_union_right a (heb ▸ hxe)) (Or.inl rfl)
        · refine Set.mem_sUnion_of_mem hxe (Or.inr ⟨heM, ?_⟩)
          rintro (rfl | rfl)
          · exact hea rfl
          · exact heb rfl
  have hKM_eq : K \ M = {a ∪ b} := by
    ext e
    simp only [K, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨heM, -⟩, he_notM⟩
      · rfl
      · exact absurd heM he_notM
    · rintro rfl
      exact ⟨Or.inl rfl, hunion_notMem⟩
  have hMK_eq : M \ K = {a, b} := by
    ext e
    simp only [K, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨heM, hnot⟩
      by_contra hnot_ab
      exact hnot (Or.inr ⟨heM, hnot_ab⟩)
    · rintro (rfl | rfl)
      · refine ⟨haM, ?_⟩
        rintro (h | ⟨-, h⟩)
        · exact ha_ne_union h
        · exact h (Or.inl rfl)
      · refine ⟨hbM, ?_⟩
        rintro (h | ⟨-, h⟩)
        · exact hb_ne_union h
        · exact h (Or.inr rfl)
  have hcardKM : #(K \ M : Set (Set V)) = 1 := by
    rw [hKM_eq, Cardinal.mk_singleton]
  have hcardMK : #(M \ K : Set (Set V)) = 2 := by
    rw [hMK_eq, Cardinal.mk_insert (fun h ↦ hab_ne (Set.mem_singleton_iff.mp h)),
      Cardinal.mk_singleton, one_add_one_eq_two]
  refine ⟨K, hK_cov, hcardKM, hcardMK, ?_⟩
  rw [hcardKM, hcardMK]
  exact Cardinal.one_lt_two

/-- For any infinite set `s : Set V`, the hypergraph `finiteSubsetsOn s` admits no strongly
minimal edge cover. -/
theorem not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite {V : Type*} {s : Set V}
    (hs : s.Infinite) (M : Set (Set V)) :
    ¬ (finiteSubsetsOn s).IsStronglyMinimalEdgeCover M := by
  intro hsm
  have hmin : (finiteSubsetsOn s).IsMinimalEdgeCover M :=
    isMinimalEdgeCover_of_isStronglyMinimalEdgeCover hsm
  obtain ⟨K, hK, -, -, hlt⟩ :=
    exists_edgeCover_card_sdiff_lt_of_isMinimalEdgeCover_finiteSubsetsOn hs hmin
  exact hlt.not_ge (hsm.card_sdiff_le hK)

/-- No family `M : Set (Set ℕ)` is a strongly minimal edge cover of `omegaFiniteHypergraph`. -/
theorem not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph (M : Set (Set ℕ)) :
    ¬ omegaFiniteHypergraph.IsStronglyMinimalEdgeCover M := by
  rw [omegaFiniteHypergraph_def]
  exact not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite Set.infinite_univ M

/-- **Lemma 2.1** (`\label{mainlemma}`, `main.tex`, lines 66–87):
the hypergraph `omegaFiniteHypergraph` admits no strongly minimal edge cover. -/
theorem not_exists_isStronglyMinimalEdgeCover_omegaFiniteHypergraph :
    ¬ ∃ M : Set (Set ℕ), omegaFiniteHypergraph.IsStronglyMinimalEdgeCover M := by
  rintro ⟨M, hM⟩
  exact not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph M hM

end Replacement

/-! ### Refutation of the Aharoni–Korman conjecture -/

section Conjecture

universe u

/-- Conjecture 5.4 of Aharoni and Korman (`main.tex`, lines 63–65),
asserting that every hypergraph `H` on `Type u` with finite hyperedges and no isolated vertices
(`⋃₀ E(H) = V(H)`) admits a strongly minimal edge cover. -/
def AharoniKormanConjecture : Prop :=
  ∀ {V : Type u} (H : Hypergraph V),
    H.HasFiniteEdges → ⋃₀ E(H) = V(H) → ∃ M : Set (Set V), H.IsStronglyMinimalEdgeCover M

/-- Definitional unfolding of `Papers.arxiv_2205_02296.AharoniKormanConjecture`. -/
lemma aharoniKormanConjecture_def :
    AharoniKormanConjecture.{u} ↔
      ∀ {V : Type u} (H : Hypergraph V),
        H.HasFiniteEdges → ⋃₀ E(H) = V(H) → ∃ M : Set (Set V), H.IsStronglyMinimalEdgeCover M :=
  Iff.rfl

/-- Refutation of `AharoniKormanConjecture` at every universe level `u`, witnessed by
`finiteSubsetsOn (Set.univ : Set (ULift.{u} ℕ))`. -/
theorem not_aharoniKormanConjecture : ¬ AharoniKormanConjecture.{u} := by
  intro hconj
  rw [aharoniKormanConjecture_def] at hconj
  let H : Hypergraph (ULift.{u} ℕ) := finiteSubsetsOn (Set.univ : Set (ULift.{u} ℕ))
  have hcov : ⋃₀ E(H) = V(H) := by
    rw [sUnion_edgeSet_finiteSubsetsOn, finiteSubsetsOn_vertexSet]
  obtain ⟨M, hM⟩ := hconj H (hasFiniteEdges_finiteSubsetsOn (Set.univ : Set (ULift.{u} ℕ))) hcov
  have hinf : (Set.univ : Set (ULift.{u} ℕ)).Infinite :=
    Set.infinite_univ_iff.mpr (Infinite.of_injective ULift.up ULift.up_injective)
  exact not_isStronglyMinimalEdgeCover_finiteSubsetsOn_of_infinite hinf M hM

/-- Refutation of `AharoniKormanConjecture` at universe level `0`, witnessed directly by
`omegaFiniteHypergraph`. -/
theorem not_aharoniKormanConjecture_type0 : ¬ AharoniKormanConjecture.{0} := by
  intro hconj
  rw [aharoniKormanConjecture_def] at hconj
  obtain ⟨M, hM⟩ :=
    hconj omegaFiniteHypergraph omegaFiniteHypergraph_hasFiniteEdges
      sUnion_edgeSet_omegaFiniteHypergraph
  exact not_isStronglyMinimalEdgeCover_omegaFiniteHypergraph M hM

end Conjecture

end Papers.arxiv_2205_02296
