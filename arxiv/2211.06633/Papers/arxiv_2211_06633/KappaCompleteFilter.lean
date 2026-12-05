module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasha Zusmanovich, "On the utility of
   Robinson-Amitsur ultrafilters. III", arXiv:2211.06633 (v1), https://arxiv.org/abs/2211.06633,
   DOI: https://doi.org/10.1007/s10998-021-00445-3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Kappa-Complete Ultrafilters and Partition Completeness

This module develops general ultrafilter constructions and the partition characterization of
κ-complete ultrafilters (`CardinalInterFilter`), abstracting the filter-theoretic core of
Pasha Zusmanovich, *On the utility of Robinson--Amitsur ultrafilters. III* (`arXiv:2211.06633`).

## Main declarations

- `Papers.arxiv_2211_06633.ofFactoringSets`: builds an ultrafilter directly from an upward-closed,
  finite-intersection-closed family of subsets containing `Set.univ` and containing exactly one
  of each subset and its complement.
- `Papers.arxiv_2211_06633.ofFactoringSets_def`: definitional unfolding of `ofFactoringSets`.
- `Papers.arxiv_2211_06633.mem_ofFactoringSets_iff`: `@[simp, grind =]` membership
  characterization for `ofFactoringSets`.
- `Papers.arxiv_2211_06633.ofComplNotMem`: extends the proper filter of sets whose complements
  lie outside a finitely irreducible, upward-closed family containing `Set.univ` and excluding `∅`
  to an ultrafilter.
- `Papers.arxiv_2211_06633.ofComplNotMem_def`: definitional unfolding of `ofComplNotMem`.
- `Papers.arxiv_2211_06633.mem_ofComplNotMem_subset`: every member of `ofComplNotMem` belongs to
  the generating family.
- `Papers.arxiv_2211_06633.exists_mem_of_partition_of_cardinalInterFilter`: any `< κ`-indexed
  cover of `Set.univ` has a piece belonging to a κ-complete ultrafilter.
- `Papers.arxiv_2211_06633.exists_singleton_mem_of_cardinalInterFilter`: any κ-complete
  ultrafilter on an index type of cardinality `< κ` contains a singleton.
- `Papers.arxiv_2211_06633.cardinalInterFilter_of_forall_partition`: deduces
  `CardinalInterFilter (U : Filter I) κ` for `Cardinal.aleph0 ≤ κ` from the property that every
  pairwise-disjoint `< κ`-indexed partition of `Set.univ` has a member in `U`.
- `Papers.arxiv_2211_06633.cardinalInterFilter_iff_exists_mem_of_partition`: equivalence between
  `CardinalInterFilter (U : Filter I) κ` and the `< κ`-partition property for an ultrafilter `U`
  when `Cardinal.aleph0 ≤ κ`.

## Source correspondence

- Section  (*Embedding into an ultraproduct*) of `arXiv:2211.06633`:
  - `Papers.arxiv_2211_06633.ofFactoringSets`, `Papers.arxiv_2211_06633.ofFactoringSets_def`,
    and `Papers.arxiv_2211_06633.mem_ofFactoringSets_iff` capture the ultrafilter structure of
    the factoring family in the proof of the main embedding theorem.
  - `Papers.arxiv_2211_06633.ofComplNotMem`, `Papers.arxiv_2211_06633.ofComplNotMem_def`, and
    `Papers.arxiv_2211_06633.mem_ofComplNotMem_subset` abstract the κ = ω ultrafilter extension
    argument referenced via `[ultra]`.
  - `Papers.arxiv_2211_06633.exists_mem_of_partition_of_cardinalInterFilter`,
    `Papers.arxiv_2211_06633.exists_singleton_mem_of_cardinalInterFilter`,
    `Papers.arxiv_2211_06633.cardinalInterFilter_of_forall_partition`, and
    `Papers.arxiv_2211_06633.cardinalInterFilter_iff_exists_mem_of_partition` formalize the
    equivalence between κ-completeness and the `< κ`-partition property used in .

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06633

open Set Filter Cardinal Function

/-- Construct an `Ultrafilter I` directly from an upward-closed, finite-intersection-closed
family `S : Set (Set I)` containing `Set.univ` such that for every `J : Set I`, exactly one of
`J` and `Jᶜ` belongs to `S`. -/
def ofFactoringSets {I : Type*} (S : Set (Set I)) (huniv : Set.univ ∈ S)
    (hup : IsUpperSet S) (hinter : ∀ {J K : Set I}, J ∈ S → K ∈ S → J ∩ K ∈ S)
    (hcompl : ∀ J : Set I, (J ∈ S ∧ Jᶜ ∉ S) ∨ (J ∉ S ∧ Jᶜ ∈ S)) : Ultrafilter I :=
  let F : Filter I :=
    { sets := S
      univ_sets := huniv
      sets_of_superset := fun hx hxy ↦ hup hxy hx
      inter_sets := hinter }
  Ultrafilter.ofComplNotMemIff F fun J ↦ by
    rcases hcompl J with ⟨hJ, hJc⟩ | ⟨hJ, hJc⟩
    · exact iff_of_true hJc hJ
    · exact iff_of_false (not_not.mpr hJc) hJ

/-- Definitional unfolding of `ofFactoringSets`. -/
theorem ofFactoringSets_def {I : Type*} (S : Set (Set I)) (huniv : Set.univ ∈ S)
    (hup : IsUpperSet S) (hinter : ∀ {J K : Set I}, J ∈ S → K ∈ S → J ∩ K ∈ S)
    (hcompl : ∀ J : Set I, (J ∈ S ∧ Jᶜ ∉ S) ∨ (J ∉ S ∧ Jᶜ ∈ S)) :
    ofFactoringSets S huniv hup hinter hcompl =
      Ultrafilter.ofComplNotMemIff
        { sets := S
          univ_sets := huniv
          sets_of_superset := fun hx hxy ↦ hup hxy hx
          inter_sets := hinter }
        fun J ↦ by
          rcases hcompl J with ⟨hJ, hJc⟩ | ⟨hJ, hJc⟩
          · exact iff_of_true hJc hJ
          · exact iff_of_false (not_not.mpr hJc) hJ :=
  rfl

/-- Membership in `ofFactoringSets S huniv hup hinter hcompl` is equivalent to membership in the
generating family `S`. -/
@[simp, grind =]
theorem mem_ofFactoringSets_iff {I : Type*} {S : Set (Set I)}
    {huniv : Set.univ ∈ S} {hup : IsUpperSet S}
    {hinter : ∀ {J K : Set I}, J ∈ S → K ∈ S → J ∩ K ∈ S}
    {hcompl : ∀ J : Set I, (J ∈ S ∧ Jᶜ ∉ S) ∨ (J ∉ S ∧ Jᶜ ∈ S)} {J : Set I} :
    J ∈ ofFactoringSets S huniv hup hinter hcompl ↔ J ∈ S :=
  Iff.rfl

/-- Given an upward-closed family `S : Set (Set I)` containing `Set.univ`, excluding `∅`, and
satisfying the finite irreducibility condition `J ∪ K ∈ S → J ∈ S ∨ K ∈ S`, construct an
ultrafilter extending the proper filter `{T | Tᶜ ∉ S}`. -/
noncomputable def ofComplNotMem {I : Type*} (S : Set (Set I)) (huniv : Set.univ ∈ S)
    (hempty : ∅ ∉ S) (hup : IsUpperSet S)
    (hunion : ∀ {J K : Set I}, J ∪ K ∈ S → J ∈ S ∨ K ∈ S) : Ultrafilter I :=
  let G : Filter I :=
    { sets := {T | Tᶜ ∉ S}
      univ_sets := fun h ↦ hempty (Set.compl_univ ▸ h)
      sets_of_superset := fun hx hxy hy ↦ hx (hup (Set.compl_subset_compl.mpr hxy) hy)
      inter_sets := fun {x y} hx hy hxy ↦ (hunion (Set.compl_inter x y ▸ hxy)).elim hx hy }
  have : G.NeBot := Filter.neBot_iff.mpr fun hbot ↦
    (Filter.empty_mem_iff_bot.mpr hbot : (∅ : Set I) ∈ G) (Set.compl_empty ▸ huniv)
  Ultrafilter.of G

/-- Definitional unfolding of `ofComplNotMem`. -/
theorem ofComplNotMem_def {I : Type*} (S : Set (Set I)) (huniv : Set.univ ∈ S)
    (hempty : ∅ ∉ S) (hup : IsUpperSet S)
    (hunion : ∀ {J K : Set I}, J ∪ K ∈ S → J ∈ S ∨ K ∈ S) :
    ofComplNotMem S huniv hempty hup hunion =
      @Ultrafilter.of I
        { sets := {T | Tᶜ ∉ S}
          univ_sets := fun h ↦ hempty (Set.compl_univ ▸ h)
          sets_of_superset := fun hx hxy hy ↦ hx (hup (Set.compl_subset_compl.mpr hxy) hy)
          inter_sets := fun {x y} hx hy hxy ↦ (hunion (Set.compl_inter x y ▸ hxy)).elim hx hy }
        ⟨fun hbot ↦
          (Filter.empty_mem_iff_bot.mpr hbot : (∅ : Set I) ∈ _) (Set.compl_empty ▸ huniv)⟩ :=
  rfl

/-- Every set belonging to `ofComplNotMem S huniv hempty hup hunion` belongs to the generating
family `S`. -/
theorem mem_ofComplNotMem_subset {I : Type*} {S : Set (Set I)} {huniv : Set.univ ∈ S}
    {hempty : ∅ ∉ S} {hup : IsUpperSet S}
    {hunion : ∀ {J K : Set I}, J ∪ K ∈ S → J ∈ S ∨ K ∈ S}
    {T : Set I} (hT : T ∈ ofComplNotMem S huniv hempty hup hunion) : T ∈ S := by
  by_contra hTS
  have hTcU : Tᶜ ∈ ofComplNotMem S huniv hempty hup hunion := by
    dsimp only [ofComplNotMem]
    refine @Ultrafilter.of_le I _ ⟨fun hbot ↦ ?_⟩ Tᶜ ?_
    · exact (Filter.empty_mem_iff_bot.mpr hbot : (∅ : Set I) ∈ _) (Set.compl_empty ▸ huniv)
    · simpa using hTS
  exact (Ultrafilter.compl_notMem_iff.mpr hT) hTcU

universe u

/-- If `U : Ultrafilter I` satisfies `CardinalInterFilter (U : Filter I) κ`, then every
`< κ`-indexed cover `(⋃ j, P j) = Set.univ` contains at least one piece `P j ∈ U`. -/
theorem exists_mem_of_partition_of_cardinalInterFilter {I : Type u} (U : Ultrafilter I)
    {κ : Cardinal.{u}} [CardinalInterFilter (U : Filter I) κ] {ι : Type u} (hι : #ι < κ)
    {P : ι → Set I} (hcov : (⋃ j, P j) = Set.univ) : ∃ j, P j ∈ U := by
  by_contra hnot
  push Not at hnot
  have hcompl : ∀ j, (P j)ᶜ ∈ (U : Filter I) :=
    fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnot j)
  have hinter : (⋂ j, (P j)ᶜ) ∈ (U : Filter I) :=
    (Filter.cardinal_iInter_mem hι).mpr hcompl
  rw [← Set.compl_iUnion, hcov, Set.compl_univ] at hinter
  exact U.empty_notMem hinter

/-- Any `κ`-complete ultrafilter `U : Ultrafilter ι` on an index type `ι` of cardinality `#ι < κ`
contains some singleton `{i₀}`. -/
theorem exists_singleton_mem_of_cardinalInterFilter {ι : Type u}
    (U : Ultrafilter ι) {κ : Cardinal.{u}} [CardinalInterFilter (U : Filter ι) κ]
    (hι : #ι < κ) : ∃ i₀ : ι, ({i₀} : Set ι) ∈ U :=
  exists_mem_of_partition_of_cardinalInterFilter U hι (Set.iUnion_of_singleton ι)

/-- For an infinite cardinal `κ` (`Cardinal.aleph0 ≤ κ`), if every `< κ`-indexed pairwise
disjoint partition of `Set.univ` has a piece in `U : Ultrafilter I`, then
`CardinalInterFilter (U : Filter I) κ` holds. -/
theorem cardinalInterFilter_of_forall_partition {I : Type u} (U : Ultrafilter I)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hpart : ∀ {ι : Type u}, #ι < κ → ∀ P : ι → Set I, Pairwise (Disjoint on P) →
      (⋃ j, P j) = Set.univ → ∃ j, P j ∈ U) :
    CardinalInterFilter (U : Filter I) κ := by
  refine ⟨fun S hS hSU ↦ ?_⟩
  let β : Type u := (#S).ord.ToType
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (#S))
  let P : Option β → Set I
    | none => ⋂₀ S
    | some b => ((e b).1)ᶜ ∩ ⋂ (a : β) (_ : a < b), (e a).1
  have hβ_lt : #β < κ := by simpa [β] using hS
  have hcard : #(Option β) < κ := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt hκ hβ_lt (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)
  have hdisj : Pairwise (Disjoint on P) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases i with _ | a <;> rcases j with _ | b
    · exact hij rfl
    · exact hxj.1 (Set.mem_sInter.mp hxi (e b).1 (e b).2)
    · exact hxi.1 (Set.mem_sInter.mp hxj (e a).1 (e a).2)
    · have hab : a ≠ b := fun h ↦ hij (congrArg some h)
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hxi.1 (Set.mem_iInter₂.mp hxj.2 a hlt)
      · exact hxj.1 (Set.mem_iInter₂.mp hxi.2 b hlt)
  have hcov : (⋃ j, P j) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx : x ∈ ⋂₀ S
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
    · simp only [Set.mem_sInter, not_forall, exists_prop] at hx
      rcases hx with ⟨s, hs, hxs⟩
      have hne : {b : β | x ∉ (e b).1}.Nonempty :=
        ⟨e.symm ⟨s, hs⟩, by simpa using hxs⟩
      let b : β := wellFounded_lt.min {b : β | x ∉ (e b).1} hne
      have hxb : x ∉ (e b).1 := wellFounded_lt.min_mem {b : β | x ∉ (e b).1} hne
      have hmin : ∀ a : β, a < b → x ∈ (e a).1 := by
        intro a ha
        by_contra hxa
        exact wellFounded_lt.not_lt_min {b : β | x ∉ (e b).1} hxa ha
      exact Set.mem_iUnion.mpr ⟨some b, hxb, Set.mem_iInter₂.mpr hmin⟩
  rcases hpart hcard P hdisj hcov with ⟨j, hj⟩
  rcases j with _ | b
  · exact hj
  · have hcompl : ((e b).1)ᶜ ∈ (U : Filter I) :=
      Filter.mem_of_superset hj Set.inter_subset_left
    exact absurd hcompl (Filter.compl_notMem (hSU (e b).1 (e b).2))

/-- For an infinite cardinal `κ` (`Cardinal.aleph0 ≤ κ`), an ultrafilter `U : Ultrafilter I`
satisfies `CardinalInterFilter (U : Filter I) κ` if and only if every `< κ`-indexed pairwise
disjoint partition of `Set.univ` has a piece in `U`. -/
theorem cardinalInterFilter_iff_exists_mem_of_partition {I : Type u} (U : Ultrafilter I)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    CardinalInterFilter (U : Filter I) κ ↔
      ∀ {ι : Type u}, #ι < κ → ∀ P : ι → Set I, Pairwise (Disjoint on P) →
        (⋃ j, P j) = Set.univ → ∃ j, P j ∈ U :=
  ⟨fun _ _ hι _ _ hcov ↦ exists_mem_of_partition_of_cardinalInterFilter U hι hcov,
    fun hpart ↦ cardinalInterFilter_of_forall_partition U hκ hpart⟩

end Papers.arxiv_2211_06633
