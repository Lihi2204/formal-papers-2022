module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Phan, "Quasiperfect graph",
   arXiv:2208.14894, https://arxiv.org/abs/2208.14894. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14894.Basic
public import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect

/-!
# Perfect Graphs are Quasiperfect

This module formalizes Subsection 3.1 of Veronica Phan, *"Quasiperfect graph"*
(`arXiv:2208.14894`, `main.tex`), showing that every finite
Berge-perfect simple graph is quasiperfect under standard Lean axioms:

1. **Prime cliques and prime independent sets in perfect graphs**:
   - `Papers.arxiv_2208_14894.exists_isPrimeClique_of_isPerfect`: deduced from Lovász's
     Clique-Hitting Lemma (`SimpleGraph.IsPerfect.exists_clique_hitting_maximumIndepSets`, proved
     via Lovász's clique-replication graph in
     `PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect`).
   - `Papers.arxiv_2208_14894.exists_isPrimeIndepSet_of_isPerfect`: deduced by complement duality
     from `SimpleGraph.IsPerfect.compl_of_weakPerfect` and `isPrimeClique_compl_iff`.
2. **Subsumption of perfect graphs and standard subclasses**:
   - `Papers.arxiv_2208_14894.isQuasiperfect_of_isPerfect`: every finite Berge-perfect simple
     graph is quasiperfect, proved by strong induction on `Nat.card V`.
   - `Papers.arxiv_2208_14894.isQuasiperfect_of_isChordal`,
     `Papers.arxiv_2208_14894.isQuasiperfect_of_isAcyclic`,
     `Papers.arxiv_2208_14894.isQuasiperfect_of_colorable_two`: immediate corollaries for finite
     chordal, acyclic (forest), and `2`-colorable (bipartite) simple graphs.

## Main declarations

- `Papers.arxiv_2208_14894.exists_isPrimeClique_of_isPerfect`
- `Papers.arxiv_2208_14894.exists_isPrimeIndepSet_of_isPerfect`
- `Papers.arxiv_2208_14894.isQuasiperfect_of_isPerfect`
- `Papers.arxiv_2208_14894.isQuasiperfect_of_isChordal`
- `Papers.arxiv_2208_14894.isQuasiperfect_of_isAcyclic`
- `Papers.arxiv_2208_14894.isQuasiperfect_of_colorable_two`

## Source correspondence

- `main.tex`:
  - Subsection 3.1 (*"The perfect graphs"*, lines 57–62):
    `exists_isPrimeClique_of_isPerfect`, `exists_isPrimeIndepSet_of_isPerfect`,
    `isQuasiperfect_of_isPerfect`, `isQuasiperfect_of_isChordal`, `isQuasiperfect_of_isAcyclic`,
    `isQuasiperfect_of_colorable_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_14894

open SimpleGraph

section PrimeSetsOfPerfect

/-! ### Prime cliques and prime independent sets in finite perfect graphs -/

/-- Every nonempty finite Berge-perfect simple graph admits a prime clique. -/
theorem exists_isPrimeClique_of_isPerfect {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsPerfect) : ∃ PK : Finset V, IsPrimeClique G PK := by
  classical
  obtain ⟨PK, hPKcl, hPKhit, hPKmem⟩ := hG.exists_clique_hitting_maximumIndepSets
  refine ⟨PK, (isPrimeClique_iff G PK).mpr ⟨hPKcl, fun I hI ↦ ?_, hPKmem⟩⟩
  obtain ⟨v, hv⟩ := hPKhit I hI
  rw [Finset.mem_inter] at hv
  exact ⟨v, hv.1, hv.2⟩

/-- Every nonempty finite Berge-perfect simple graph admits a prime independent set. -/
theorem exists_isPrimeIndepSet_of_isPerfect {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsPerfect) : ∃ PI : Finset V, IsPrimeIndepSet G PI := by
  obtain ⟨PI, hPI⟩ := exists_isPrimeClique_of_isPerfect hG.compl_of_weakPerfect
  exact ⟨PI, (isPrimeClique_compl_iff G PI).mp hPI⟩

end PrimeSetsOfPerfect

section PerfectSubsumption

/-! ### Subsumption of finite perfect, chordal, acyclic, and bipartite graphs -/

private lemma isQuasiperfect_of_isPerfect_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsPerfect → IsQuasiperfect G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hG
    rcases isEmpty_or_nonempty V with hV | hV
    · exact isQuasiperfect_of_isEmpty G
    · rw [isQuasiperfect_iff_exists_isPrime]
      obtain ⟨PI, hPI⟩ := exists_isPrimeIndepSet_of_isPerfect hG
      obtain ⟨PK, hPK⟩ := exists_isPrimeClique_of_isPerfect hG
      refine ⟨⟨PI, hPI, ih (Nat.card ↥((PI : Set V)ᶜ)) ?_ rfl (hG.induce _)⟩,
        ⟨PK, hPK, ih (Nat.card ↥((PK : Set V)ᶜ)) ?_ rfl (hG.induce _)⟩⟩
      · obtain ⟨C, hC⟩ := G.maximumClique_exists
        obtain ⟨v, hv, _⟩ := ((isPrimeIndepSet_iff G PI).mp hPI).2.1 C hC
        exact hn ▸ Finite.card_subtype_lt (not_not.mpr hv)
      · obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
        obtain ⟨v, hv, _⟩ := ((isPrimeClique_iff G PK).mp hPK).2.1 I hI
        exact hn ▸ Finite.card_subtype_lt (not_not.mpr hv)

/-- Every finite Berge-perfect simple graph is quasiperfect. -/
theorem isQuasiperfect_of_isPerfect {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : IsQuasiperfect G :=
  isQuasiperfect_of_isPerfect_aux (Nat.card V) rfl hG

/-- Every finite chordal simple graph is quasiperfect. -/
theorem isQuasiperfect_of_isChordal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : IsQuasiperfect G :=
  isQuasiperfect_of_isPerfect hG.isPerfect

/-- Every finite acyclic simple graph (forest) is quasiperfect. -/
theorem isQuasiperfect_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : IsQuasiperfect G :=
  isQuasiperfect_of_isChordal hG.isChordal

private lemma isPerfect_of_colorable_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.IsPerfect := by
  rw [isPerfect_iff]
  intro S hS
  have : Finite S := hS.to_subtype
  obtain ⟨c⟩ := hG
  set H := G.induce S
  have hH2 : H.Colorable 2 := ⟨c.comp (Embedding.induce S).toHom⟩
  have hle2 : H.chromaticNumber ≤ (2 : ℕ) := chromaticNumber_le_iff_colorable.mpr hH2
  by_cases hempty : IsEmpty S
  · rw [chromaticNumber_eq_zero_of_isEmpty, H.cliqueNum_of_isEmpty, Nat.cast_zero]
  · have : Nonempty S := not_isEmpty_iff.mp hempty
    by_cases hbot : H = ⊥
    · rw [hbot, chromaticNumber_bot, cliqueNum_bot, Nat.cast_one]
    · obtain ⟨u, v, hadj⟩ : ∃ u v : S, H.Adj u v := by
        by_contra! hall
        refine hbot (SimpleGraph.ext ?_)
        exact funext₂ fun x y ↦ propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩
      have h2le : 2 ≤ H.cliqueNum := by
        classical
        let t : Finset S := {u, v}
        have hcl : H.IsClique (t : Set S) := by
          rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
          exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
        have hcard : t.card = 2 := Finset.card_pair hadj.ne
        simpa [hcard] using hcl.card_le_cliqueNum
      exact le_antisymm (hle2.trans (Nat.cast_le.mpr h2le)) H.cliqueNum_le_chromaticNumber

/-- Every finite `2`-colorable (bipartite) simple graph is quasiperfect. -/
theorem isQuasiperfect_of_colorable_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : IsQuasiperfect G :=
  isQuasiperfect_of_isPerfect (isPerfect_of_colorable_two hG)

end PerfectSubsumption

end Papers.arxiv_2208_14894
