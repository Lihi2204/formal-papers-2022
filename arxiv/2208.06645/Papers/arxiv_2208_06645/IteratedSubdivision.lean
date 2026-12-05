module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import Mathlib.Data.Fintype.OfMap
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
import TauCeti.Order.Chain

/-!
# Iterated Barycentric Subdivision and Subcomplex Transport

Iterated barycentric subdivision `sd^m K` of an abstract simplicial complex `K`, canonical
realization homeomorphisms `|sd^m K| ≃ₜ |K|`, purity preservation under barycentric subdivision,
and transport of subcomplexes, skeletons, and singleton vertices across `m` subdivisions for
Aceti–Brazas (`arXiv:2208.06645v1`).

## Main declarations

- `Papers.arxiv_2208_06645.isPure_barycentricSubdivision`: barycentric subdivision preserves
  purity of dimension `d` on a `PreAbstractSimplicialComplex`.
- `Papers.arxiv_2208_06645.iteratedSubdivisionVertex`,
  `Papers.arxiv_2208_06645.iteratedBarycentricSubdivision`,
  `Papers.arxiv_2208_06645.iteratedSingletonVertex`,
  `Papers.arxiv_2208_06645.iteratedBarycentricSubdivisionHomeomorph`: the `m`-th iterated
  barycentric subdivision `sd^m K`, its singleton vertex embedding, and the canonical realization
  homeomorphism `|sd^m K| ≃ₜ |K|`.
- `Papers.arxiv_2208_06645.isPure_iteratedBarycentricSubdivision`,
  `Papers.arxiv_2208_06645.card_le_of_mem_iteratedBarycentricSubdivision`: preservation of
  dimension-`d` purity and face-cardinality bounds across `m` subdivisions.
- `Papers.arxiv_2208_06645.subdivisionSubcomplex_le`,
  `Papers.arxiv_2208_06645.subdivisionSubcomplex_mono`,
  `Papers.arxiv_2208_06645.subdivisionSubcomplex_simplex_singleton`,
  `Papers.arxiv_2208_06645.iteratedSubdivisionSubcomplex`: single-step and `m`-fold subcomplex
  transport `sd^m P ⊆ sd^m K`, together with polyhedron, skeleton, and singleton-vertex transport.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 2.1, lines 225–236; Section 4, lines 418–440; Section 5, proof of
  , lines 459–462; Section 6, proof of ,
  lines 535–540): skeletons `K_r`, iterated barycentric subdivisions `sd^m K`, subcomplex
  subdivisions `sd^m L ⊆ sd^m K`, and purity of `sd^m Δ_{n+1}` and `sd^m ∂Δ_{n+1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Set Topology
open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (isPure_iff simplex)
open TauCeti.PreAbstractSimplicialComplex
  (barycentricSubdivision card_le_of_mem_barycentricSubdivision mem_barycentricSubdivision_iff
    subset_or_subset_of_mem_barycentricSubdivision)

universe u

namespace Papers.arxiv_2208_06645

/-! ### Purity preservation under barycentric subdivision -/

private theorem card_chain_le_of_forall_card_le {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} {D : ℕ} {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : ρ ∈ barycentricSubdivision K) (hD : ∀ σ ∈ ρ, σ.1.card ≤ D) : ρ.card ≤ D := by
  have hmaps : Set.MapsTo (fun σ : TauCeti.SetLike.Face K ↦ σ.1.card) ρ (Finset.Icc 1 D) :=
    fun σ hσ ↦ Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2), hD σ hσ⟩
  have hinj : Set.InjOn (fun σ : TauCeti.SetLike.Face K ↦ σ.1.card) ρ := fun σ hσ τ hτ hστ ↦ by
    apply Subtype.ext
    rcases subset_or_subset_of_mem_barycentricSubdivision hρ hσ hτ with h | h
    · exact Finset.eq_of_subset_of_card_le h hστ.ge
    · exact (Finset.eq_of_subset_of_card_le h hστ.le).symm
  simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn _ hmaps hinj

private theorem exists_insert_chain_of_card_lt {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {T : Finset ι} (hTK : T ∈ K)
    {ρ : Finset (TauCeti.SetLike.Face K)}
    (hchain : IsChain (· ≤ ·) (↑ρ : Set (TauCeti.SetLike.Face K)))
    (hρT : ∀ σ ∈ ρ, σ.1 ⊆ T) (hlt : ρ.card < T.card) :
    ∃ η : TauCeti.SetLike.Face K, η ∉ ρ ∧ η.1 ⊆ T ∧
      IsChain (· ≤ ·) (↑(insert η ρ) : Set (TauCeti.SetLike.Face K)) := by
  let cards : Finset ℕ := ρ.image fun σ ↦ σ.1.card
  have hcards_sub : cards ⊆ Finset.Icc 1 T.card := fun c hc ↦ by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2),
        Finset.card_le_card (hρT σ hσ)⟩
  have hcards_ssub : cards ⊂ Finset.Icc 1 T.card := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hcards_sub, fun heq ↦ ?_⟩
    have hle : cards.card ≤ ρ.card := Finset.card_image_le
    rw [heq, Nat.card_Icc] at hle; omega
  obtain ⟨k, hkIcc, hk_notMem⟩ := Finset.exists_of_ssubset hcards_ssub
  obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hkIcc
  have hk_ne : ∀ σ ∈ ρ, σ.1.card ≠ k := fun σ hσ hcard ↦
    hk_notMem (Finset.mem_image.mpr ⟨σ, hσ, hcard⟩)
  let ρ_lt : Finset (TauCeti.SetLike.Face K) := ρ.filter fun σ ↦ σ.1.card < k
  let ρ_gt : Finset (TauCeti.SetLike.Face K) := ρ.filter fun σ ↦ k < σ.1.card
  have hA : ∃ A : Finset ι, A.card < k ∧ A ⊆ T ∧
      (∀ σ ∈ ρ, σ.1.card < k → σ.1 ⊆ A) ∧ ∀ τ ∈ ρ, k < τ.1.card → A ⊆ τ.1 := by
    by_cases hlt_ne : ρ_lt.Nonempty
    · obtain ⟨σ₁, hσ₁, hmax₁⟩ :=
        (hchain.mono fun _ hσ ↦ (Finset.mem_filter.mp hσ).1).exists_isGreatest
          ρ_lt.finite_toSet hlt_ne
      obtain ⟨hσ₁ρ, hσ₁k⟩ := Finset.mem_filter.mp hσ₁
      refine ⟨σ₁.1, hσ₁k, hρT σ₁ hσ₁ρ,
        fun σ hσ hσk ↦ hmax₁ (Finset.mem_filter.mpr ⟨hσ, hσk⟩), fun τ hτ hkτ ↦ ?_⟩
      rcases hchain.total hσ₁ρ hτ with hle | hle
      · exact hle
      · exact absurd (Finset.card_le_card hle) (by omega)
    · refine ⟨∅, by rw [Finset.card_empty]; omega, Finset.empty_subset T,
        fun σ hσ hσk ↦ (hlt_ne ⟨σ, Finset.mem_filter.mpr ⟨hσ, hσk⟩⟩).elim,
        fun _ _ _ ↦ Finset.empty_subset _⟩
  obtain ⟨A, hAk, hAT, hA_low, hA_high⟩ := hA
  have hB : ∃ B : Finset ι, k ≤ B.card ∧ A ⊆ B ∧ B ⊆ T ∧ ∀ τ ∈ ρ, k < τ.1.card → B ⊆ τ.1 := by
    by_cases hgt_ne : ρ_gt.Nonempty
    · obtain ⟨σ₂, hσ₂, hmin₂⟩ :=
        (hchain.mono fun _ hσ ↦ (Finset.mem_filter.mp hσ).1).exists_isLeast
          ρ_gt.finite_toSet hgt_ne
      obtain ⟨hσ₂ρ, hkσ₂⟩ := Finset.mem_filter.mp hσ₂
      exact ⟨σ₂.1, by omega, hA_high σ₂ hσ₂ρ hkσ₂, hρT σ₂ hσ₂ρ,
        fun τ hτ hkτ ↦ hmin₂ (Finset.mem_filter.mpr ⟨hτ, hkτ⟩)⟩
    · exact ⟨T, hkT, hAT, Finset.Subset.rfl,
        fun τ hτ hkτ ↦ (hgt_ne ⟨τ, Finset.mem_filter.mpr ⟨hτ, hkτ⟩⟩).elim⟩
  obtain ⟨B, hkB, hAB, hBT, hB_high⟩ := hB
  obtain ⟨C, hAC, hCB, hCcard⟩ := Finset.exists_subsuperset_card_eq hAB hAk.le hkB
  let η : TauCeti.SetLike.Face K :=
    ⟨C, K.isRelLowerSet_faces.mem_of_le hTK (hCB.trans hBT) (Finset.card_pos.mp (by omega))⟩
  refine ⟨η, fun hη ↦ hk_ne η hη hCcard, hCB.trans hBT, ?_⟩
  rw [Finset.coe_insert]
  refine hchain.insert fun σ hσ _ ↦ ?_
  rcases Nat.lt_or_gt_of_ne (hk_ne σ hσ) with hσk | hkσ
  · exact Or.inr ((hA_low σ hσ hσk).trans hAC)
  · exact Or.inl (hCB.trans (hB_high σ hσ hkσ))

private theorem exists_chain_card_eq {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} {T : Finset ι} (hTK : T ∈ K) :
    ∀ (r : ℕ) {ρ : Finset (TauCeti.SetLike.Face K)},
      ρ.Nonempty → IsChain (· ≤ ·) (↑ρ : Set (TauCeti.SetLike.Face K)) →
      (∀ σ ∈ ρ, σ.1 ⊆ T) → T.card - ρ.card = r →
      ∃ ω ∈ barycentricSubdivision K, ρ ⊆ ω ∧ ω.card = T.card
  | 0, ρ, hρne, hchain, hρT, hr => by
    have hρ : ρ ∈ barycentricSubdivision K := mem_barycentricSubdivision_iff.mpr ⟨hρne, hchain⟩
    have hle := card_chain_le_of_forall_card_le hρ fun σ hσ ↦ Finset.card_le_card (hρT σ hσ)
    exact ⟨ρ, hρ, Finset.Subset.rfl, by omega⟩
  | r + 1, ρ, _, hchain, hρT, hr => by
    classical
    obtain ⟨η, hη_notMem, hηT, hchain'⟩ :=
      exists_insert_chain_of_card_lt hTK hchain hρT (by omega)
    have hρ'T : ∀ σ ∈ insert η ρ, σ.1 ⊆ T := fun σ hσ ↦ by
      rcases Finset.mem_insert.mp hσ with rfl | hσρ
      · exact hηT
      · exact hρT σ hσρ
    have hcard' : T.card - (insert η ρ).card = r := by
      rw [Finset.card_insert_of_notMem hη_notMem]; omega
    obtain ⟨ω, hω, hsub, hcard⟩ :=
      exists_chain_card_eq hTK r (Finset.insert_nonempty η ρ) hchain' hρ'T hcard'
    exact ⟨ω, hω, (Finset.subset_insert η ρ).trans hsub, hcard⟩

/-- Barycentric subdivision preserves purity: if a precomplex `K` is pure of dimension `d`, then
its first barycentric subdivision is also pure of dimension `d`. -/
theorem isPure_barycentricSubdivision {ι : Type u} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPure d) :
    (barycentricSubdivision K).toPreAbstractSimplicialComplex.IsPure d := by
  classical
  rw [isPure_iff]
  intro ρ hρ
  rw [mem_toPreAbstractSimplicialComplex, mem_barycentricSubdivision_iff] at hρ
  obtain ⟨hρne, hchain⟩ := hρ
  obtain ⟨σ_max, _, hmax⟩ := hchain.exists_isGreatest ρ.finite_toSet hρne
  obtain ⟨T, hTK, hσT, hTcard⟩ := hK.exists_coface σ_max.2
  obtain ⟨ω, hω, hρω, hωcard⟩ := exists_chain_card_eq hTK (T.card - ρ.card) hρne hchain
    (fun σ hσ ↦ Finset.Subset.trans (hmax hσ) hσT) rfl
  exact ⟨ω, hω, hρω, hωcard.trans hTcard⟩

/-! ### Singleton vertices under one barycentric subdivision -/

section SingleSubdivision

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- The canonical subdivision realization map sends a singleton face-vertex `{v}` to `vertex K v`.
-/
@[scoped simp]
theorem barycentricSubdivisionRealizationMap_vertex_singleton (v : ι) :
    barycentricSubdivisionRealizationMap K
      (vertex (barycentricSubdivision K.toPreAbstractSimplicialComplex)
        ⟨{v}, K.singleton_mem v⟩) = vertex K v := by
  classical
  apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_vertex]
  ext w; simp [Finsupp.single_apply, eq_comm]

/-- The canonical subdivision homeomorphism sends a singleton face-vertex `{v}` to `vertex K v`. -/
theorem barycentricSubdivisionRealizationHomeomorph_vertex_singleton (v : ι) :
    barycentricSubdivisionRealizationHomeomorph K
      (vertex (barycentricSubdivision K.toPreAbstractSimplicialComplex)
        ⟨{v}, K.singleton_mem v⟩) = vertex K v := by
  rw [barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_vertex_singleton]

/-- The inverse subdivision homeomorphism sends `vertex K v` to the singleton face-vertex `{v}`. -/
@[scoped simp]
theorem barycentricSubdivisionRealizationHomeomorph_symm_vertex (v : ι) :
    (barycentricSubdivisionRealizationHomeomorph K).symm (vertex K v) =
      vertex (barycentricSubdivision K.toPreAbstractSimplicialComplex)
        ⟨{v}, K.singleton_mem v⟩ :=
  (barycentricSubdivisionRealizationHomeomorph K).symm_apply_eq.mpr
    (barycentricSubdivisionRealizationHomeomorph_vertex_singleton K v).symm

end SingleSubdivision

/-! ### Iterated barycentric subdivision -/

/-- The ambient vertex type of the `m`-th iterated barycentric subdivision `sd^m K` of an abstract
simplicial complex `K`, defined recursively by shifting `K` to its first barycentric subdivision. -/
@[expose] def iteratedSubdivisionVertex {ι : Type u} (K : AbstractSimplicialComplex ι) :
    ℕ → Type u
  | 0 => ι
  | m + 1 => iteratedSubdivisionVertex (barycentricSubdivision K.toPreAbstractSimplicialComplex) m

/-- At `m = 0`, the iterated-subdivision vertex type of `K` is the original vertex type `ι`. -/
@[simp]
theorem iteratedSubdivisionVertex_zero {ι : Type u} (K : AbstractSimplicialComplex ι) :
    iteratedSubdivisionVertex K 0 = ι := by rfl

/-- At `m + 1`, the iterated-subdivision vertex type shifts `K` to its first subdivision. -/
theorem iteratedSubdivisionVertex_succ {ι : Type u} (K : AbstractSimplicialComplex ι) (m : ℕ) :
    iteratedSubdivisionVertex K (m + 1) =
      iteratedSubdivisionVertex (barycentricSubdivision K.toPreAbstractSimplicialComplex) m := by
  rfl

/-- The `m`-th iterated barycentric subdivision `sd^m K` of an abstract simplicial complex `K`. -/
@[expose] def iteratedBarycentricSubdivision {ι : Type u} (K : AbstractSimplicialComplex ι) :
    (m : ℕ) → AbstractSimplicialComplex (iteratedSubdivisionVertex K m)
  | 0 => K
  | m + 1 =>
    iteratedBarycentricSubdivision (barycentricSubdivision K.toPreAbstractSimplicialComplex) m

/-- The `0`-th iterated barycentric subdivision of `K` is `K` itself. -/
@[simp]
theorem iteratedBarycentricSubdivision_zero {ι : Type u} (K : AbstractSimplicialComplex ι) :
    iteratedBarycentricSubdivision K 0 = K := by rfl

/-- The `(m + 1)`-st iterated barycentric subdivision shifts `K` to its first subdivision. -/
@[simp]
theorem iteratedBarycentricSubdivision_succ {ι : Type u} (K : AbstractSimplicialComplex ι)
    (m : ℕ) :
    iteratedBarycentricSubdivision K (m + 1) =
      iteratedBarycentricSubdivision
        (barycentricSubdivision K.toPreAbstractSimplicialComplex) m := by rfl

/-- Embedding of an original vertex `v : ι` of `K` as the iterated singleton vertex in `sd^m K`. -/
@[expose] def iteratedSingletonVertex {ι : Type u} (K : AbstractSimplicialComplex ι) :
    (m : ℕ) → ι → iteratedSubdivisionVertex K m
  | 0, v => v
  | m + 1, v =>
    iteratedSingletonVertex (barycentricSubdivision K.toPreAbstractSimplicialComplex) m
      ⟨{v}, K.singleton_mem v⟩

/-- At `m = 0`, `iteratedSingletonVertex` is the identity on `ι`. -/
@[simp]
theorem iteratedSingletonVertex_zero {ι : Type u} (K : AbstractSimplicialComplex ι) (v : ι) :
    iteratedSingletonVertex K 0 v = v := by rfl

/-- At `m + 1`, `iteratedSingletonVertex` embeds `{v}` as an iterated singleton in `sd K`. -/
@[simp]
theorem iteratedSingletonVertex_succ {ι : Type u} (K : AbstractSimplicialComplex ι) (m : ℕ)
    (v : ι) :
    iteratedSingletonVertex K (m + 1) v =
      iteratedSingletonVertex (barycentricSubdivision K.toPreAbstractSimplicialComplex) m
        ⟨{v}, K.singleton_mem v⟩ := by rfl

/-- Distinct vertices of `K` map to distinct iterated singleton vertices in `sd^m K`. -/
theorem iteratedSingletonVertex_injective {ι : Type u} (K : AbstractSimplicialComplex ι) (m : ℕ) :
    Function.Injective (iteratedSingletonVertex K m) := by
  induction m generalizing ι with
  | zero => exact Function.injective_id
  | succ _ ih => exact fun _ _ huv ↦ Finset.singleton_injective (congrArg Subtype.val (ih _ huv))

/-- The canonical homeomorphism `|sd^m K| ≃ₜ |K|` obtained by iterating the barycentric-subdivision
realization homeomorphism `m` times. -/
def iteratedBarycentricSubdivisionHomeomorph {ι : Type u} (K : AbstractSimplicialComplex ι) :
    (m : ℕ) → Realization (iteratedBarycentricSubdivision K m) ≃ₜ Realization K
  | 0 => Homeomorph.refl (Realization K)
  | m + 1 =>
    (iteratedBarycentricSubdivisionHomeomorph
      (barycentricSubdivision K.toPreAbstractSimplicialComplex) m).trans
        (barycentricSubdivisionRealizationHomeomorph K)

/-- At `m = 0`, the iterated subdivision homeomorphism is the identity homeomorphism on `|K|`. -/
@[simp]
theorem iteratedBarycentricSubdivisionHomeomorph_zero {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    iteratedBarycentricSubdivisionHomeomorph K 0 = Homeomorph.refl (Realization K) := by rfl

/-- At `m + 1`, the iterated subdivision homeomorphism composes the `m`-step homeomorphism on
`sd K` with `barycentricSubdivisionRealizationHomeomorph K`. -/
theorem iteratedBarycentricSubdivisionHomeomorph_succ {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    iteratedBarycentricSubdivisionHomeomorph K (m + 1) =
      (iteratedBarycentricSubdivisionHomeomorph
        (barycentricSubdivision K.toPreAbstractSimplicialComplex) m).trans
          (barycentricSubdivisionRealizationHomeomorph K) := by rfl

/-- Pointwise evaluation of `iteratedBarycentricSubdivisionHomeomorph` at step `m + 1`. -/
@[simp]
theorem iteratedBarycentricSubdivisionHomeomorph_succ_apply {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ)
    (x : Realization (iteratedBarycentricSubdivision K (m + 1))) :
    iteratedBarycentricSubdivisionHomeomorph K (m + 1) x =
      barycentricSubdivisionRealizationHomeomorph K
        (iteratedBarycentricSubdivisionHomeomorph
          (barycentricSubdivision K.toPreAbstractSimplicialComplex) m x) := by rfl

/-- The canonical homeomorphism `|sd^m K| ≃ₜ |K|` sends the realization of an iterated singleton
vertex to the realization of the original vertex. -/
@[simp]
theorem iteratedBarycentricSubdivisionHomeomorph_vertex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) (v : ι) :
    iteratedBarycentricSubdivisionHomeomorph K m
        (vertex (iteratedBarycentricSubdivision K m) (iteratedSingletonVertex K m v)) =
      vertex K v := by
  induction m generalizing ι with
  | zero => rfl
  | succ m ih =>
    rw [iteratedBarycentricSubdivisionHomeomorph_succ_apply]
    change barycentricSubdivisionRealizationHomeomorph K
      (iteratedBarycentricSubdivisionHomeomorph
        (barycentricSubdivision K.toPreAbstractSimplicialComplex) m
          (vertex _ (iteratedSingletonVertex
            (barycentricSubdivision K.toPreAbstractSimplicialComplex) m
              ⟨{v}, K.singleton_mem v⟩))) = vertex K v
    rw [ih, barycentricSubdivisionRealizationHomeomorph_vertex_singleton]

/-- The inverse homeomorphism `|K| ≃ₜ |sd^m K|` sends `vertex K v` to the realization of its
iterated singleton vertex. -/
@[simp]
theorem iteratedBarycentricSubdivisionHomeomorph_symm_vertex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) (v : ι) :
    (iteratedBarycentricSubdivisionHomeomorph K m).symm (vertex K v) =
      vertex (iteratedBarycentricSubdivision K m) (iteratedSingletonVertex K m v) :=
  (iteratedBarycentricSubdivisionHomeomorph K m).symm_apply_eq.mpr
    (iteratedBarycentricSubdivisionHomeomorph_vertex K m v).symm

/-- Iterated barycentric subdivision preserves finiteness of the vertex type. -/
instance instFiniteIteratedSubdivisionVertex {ι : Type u} [Finite ι]
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    Finite (iteratedSubdivisionVertex K m) := by
  induction m generalizing ι with
  | zero => exact ‹Finite ι›
  | succ _ ih => let _ : Fintype ι := Fintype.ofFinite ι; exact ih _

/-- Iterated barycentric subdivision preserves nonemptiness of the vertex type. -/
instance instNonemptyIteratedSubdivisionVertex {ι : Type u} [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    Nonempty (iteratedSubdivisionVertex K m) :=
  Nonempty.map (iteratedSingletonVertex K m) ‹Nonempty ι›

/-- Iterated barycentric subdivision preserves emptiness of the vertex type. -/
instance instIsEmptyIteratedSubdivisionVertex {ι : Type u} [IsEmpty ι]
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsEmpty (iteratedSubdivisionVertex K m) := by
  induction m generalizing ι with
  | zero => exact ‹IsEmpty ι›
  | succ _ ih =>
    have : IsEmpty (TauCeti.SetLike.Face K) := ⟨fun τ ↦ by
      obtain ⟨x, -⟩ := K.isRelLowerSet_faces.prop_of_mem τ.2; exact isEmptyElim x⟩
    exact ih _

/-- Iterated barycentric subdivision preserves any upper bound `D` on face cardinalities. -/
theorem card_le_of_mem_iteratedBarycentricSubdivision {ι : Type u}
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ) :
    ∀ ⦃ρ : Finset (iteratedSubdivisionVertex K m)⦄,
      ρ ∈ iteratedBarycentricSubdivision K m → ρ.card ≤ D := by
  induction m generalizing ι with
  | zero => exact fun ρ hρ ↦ hD ρ hρ
  | succ _ ih => exact ih _ fun _ hτ ↦ card_le_of_mem_barycentricSubdivision hD hτ

/-- Iterated barycentric subdivision preserves purity of dimension `d`. -/
theorem isPure_iteratedBarycentricSubdivision {ι : Type u} (K : AbstractSimplicialComplex ι)
    {d : ℕ} (hK : K.toPreAbstractSimplicialComplex.IsPure d) (m : ℕ) :
    (iteratedBarycentricSubdivision K m).toPreAbstractSimplicialComplex.IsPure d := by
  induction m generalizing ι with
  | zero => exact hK
  | succ _ ih => exact ih _ (isPure_barycentricSubdivision hK)

/-! ### Subcomplex transport across iterated subdivisions -/

section SubcomplexTransport

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- The subdivided subcomplex `subdivisionSubcomplex K P` is a subcomplex of `sd K`. -/
theorem subdivisionSubcomplex_le (P : PreAbstractSimplicialComplex ι) :
    subdivisionSubcomplex K P ≤
      (barycentricSubdivision K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  fun _ hρ ↦ ((mem_subdivisionSubcomplex_iff K P).mp hρ).1

/-- Subcomplex subdivision is monotone in the precomplex `P`. -/
theorem subdivisionSubcomplex_mono {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    subdivisionSubcomplex K P ≤ subdivisionSubcomplex K Q := by
  intro ρ hρ
  change ρ ∈ subdivisionSubcomplex K P at hρ
  change ρ ∈ subdivisionSubcomplex K Q
  rw [mem_subdivisionSubcomplex_iff] at hρ ⊢
  exact ⟨hρ.1, fun σ hσ ↦ hPQ (hρ.2 σ hσ)⟩

/-- If every face of `P` has at most `D` vertices, then every face of `subdivisionSubcomplex K P`
has at most `D` vertices. -/
theorem card_le_of_mem_subdivisionSubcomplex {P : PreAbstractSimplicialComplex ι} {D : ℕ}
    (hD : ∀ σ ∈ P, σ.card ≤ D) {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : ρ ∈ subdivisionSubcomplex K P) : ρ.card ≤ D := by
  obtain ⟨hρK, hρP⟩ := (mem_subdivisionSubcomplex_iff K P).mp hρ
  exact card_chain_le_of_forall_card_le hρK fun σ hσ ↦ hD σ.1 (hρP σ hσ)

/-- Subdividing a singleton-vertex subcomplex `{v₀}` inside `K` yields the singleton-vertex
subcomplex `{⟨{v₀}, _⟩}` inside `sd K`. -/
@[scoped simp]
theorem subdivisionSubcomplex_simplex_singleton (v₀ : ι) :
    subdivisionSubcomplex K (simplex {v₀}) = simplex {⟨{v₀}, K.singleton_mem v₀⟩} := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_subdivisionSubcomplex_iff, PreAbstractSimplicialComplex.mem_simplex,
    mem_barycentricSubdivision_iff]
  constructor
  · rintro ⟨⟨hne, -⟩, hP⟩
    refine ⟨hne, fun σ hσ ↦ Finset.mem_singleton.mpr (Subtype.ext ?_)⟩
    exact (K.isRelLowerSet_faces.prop_of_mem σ.2).subset_singleton_iff.mp
      (PreAbstractSimplicialComplex.mem_simplex.mp (hP σ hσ)).2
  · rintro ⟨hne, hsub⟩
    refine ⟨⟨hne, Set.Subsingleton.isChain fun a ha b hb ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp (hsub ha), Finset.mem_singleton.mp (hsub hb)]
    · rw [Finset.mem_singleton.mp (hsub hσ)]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨Finset.singleton_nonempty v₀, Finset.Subset.rfl⟩

end SubcomplexTransport

/-- The `m`-th iterated subdivision `sd^m P` of a precomplex `P` inside `sd^m K`. At `m = 0` it is
`P ⊓ K.toPreAbstractSimplicialComplex` (which equals `P` whenever `P ≤ K`), so that it is
unconditionally a subcomplex of `sd^m K` for every `m`. -/
@[expose] def iteratedSubdivisionSubcomplex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    (m : ℕ) → PreAbstractSimplicialComplex (iteratedSubdivisionVertex K m)
  | 0 => P ⊓ K.toPreAbstractSimplicialComplex
  | m + 1 =>
    iteratedSubdivisionSubcomplex (barycentricSubdivision K.toPreAbstractSimplicialComplex)
      (subdivisionSubcomplex K P) m

/-- At `m = 0`, `iteratedSubdivisionSubcomplex K P 0` is `P ⊓ K.toPreAbstractSimplicialComplex`. -/
@[simp]
theorem iteratedSubdivisionSubcomplex_zero {ι : Type u} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) :
    iteratedSubdivisionSubcomplex K P 0 = P ⊓ K.toPreAbstractSimplicialComplex := by rfl

/-- When `P ≤ K`, the `0`-th iterated subdivision subcomplex of `P` in `K` is `P` itself. -/
theorem iteratedSubdivisionSubcomplex_zero_of_le {ι : Type u} {K : AbstractSimplicialComplex ι}
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    iteratedSubdivisionSubcomplex K P 0 = P :=
  inf_of_le_left hP

/-- At `m + 1`, `iteratedSubdivisionSubcomplex` transports `subdivisionSubcomplex K P` across the
remaining `m` subdivisions of `sd K`. -/
@[simp]
theorem iteratedSubdivisionSubcomplex_succ {ι : Type u} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    iteratedSubdivisionSubcomplex K P (m + 1) =
      iteratedSubdivisionSubcomplex (barycentricSubdivision K.toPreAbstractSimplicialComplex)
        (subdivisionSubcomplex K P) m := by rfl

/-- Iterated subcomplex subdivision is monotone in `P`. -/
theorem iteratedSubdivisionSubcomplex_mono {ι : Type u} (K : AbstractSimplicialComplex ι)
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) (m : ℕ) :
    iteratedSubdivisionSubcomplex K P m ≤ iteratedSubdivisionSubcomplex K Q m := by
  induction m generalizing ι with
  | zero => exact inf_le_inf_right _ hPQ
  | succ _ ih => exact ih _ (subdivisionSubcomplex_mono K hPQ)

/-- For every `P` and `m`, `iteratedSubdivisionSubcomplex K P m` is a subcomplex of `sd^m K`. -/
theorem iteratedSubdivisionSubcomplex_le {ι : Type u} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    iteratedSubdivisionSubcomplex K P m ≤
      (iteratedBarycentricSubdivision K m).toPreAbstractSimplicialComplex := by
  induction m generalizing ι with
  | zero => exact inf_le_right
  | succ _ ih => exact ih _ _

/-- Subdividing the ambient complex `K` as a subcomplex of itself yields `sd^m K`. -/
@[simp]
theorem iteratedSubdivisionSubcomplex_self {ι : Type u} (K : AbstractSimplicialComplex ι) (m : ℕ) :
    iteratedSubdivisionSubcomplex K K.toPreAbstractSimplicialComplex m =
      (iteratedBarycentricSubdivision K m).toPreAbstractSimplicialComplex := by
  induction m generalizing ι with
  | zero => exact inf_idem _
  | succ _ ih =>
    have hself : subdivisionSubcomplex K K.toPreAbstractSimplicialComplex =
        (barycentricSubdivision K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
      SetLike.ext fun ρ ↦ by
        rw [mem_subdivisionSubcomplex_iff, mem_toPreAbstractSimplicialComplex]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun σ _ ↦ σ.2⟩⟩
    rw [iteratedSubdivisionSubcomplex_succ, hself]
    exact ih _

/-- A point `x` of `|sd^m K|` maps into the polyhedron of `P` under `|sd^m K| ≃ₜ |K|` if and only
if `x` lies in the polyhedron of `iteratedSubdivisionSubcomplex K P m`. -/
theorem mem_iteratedSubdivisionSubcomplex_support_iff {ι : Type u}
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    ∀ x : Realization (iteratedBarycentricSubdivision K m),
      (iteratedBarycentricSubdivisionHomeomorph K m x).1.support ∈ P ↔
        x.1.support ∈ iteratedSubdivisionSubcomplex K P m := by
  induction m generalizing ι with
  | zero => exact fun x ↦ ⟨fun h ↦ ⟨h, support_mem K x⟩, fun h ↦ h.1⟩
  | succ m ih =>
    intro x
    rw [iteratedBarycentricSubdivisionHomeomorph_succ_apply,
      barycentricSubdivisionRealizationHomeomorph_apply,
      support_barycentricSubdivisionRealizationMap_mem_iff]
    let y := iteratedBarycentricSubdivisionHomeomorph
      (barycentricSubdivision K.toPreAbstractSimplicialComplex) m x
    exact (Set.ext_iff.mp (setOf_support_mem_subdivisionSubcomplex K P) y).symm.trans
      (ih _ (subdivisionSubcomplex K P) x)

/-- The preimage of the polyhedron of `P` under `|sd^m K| ≃ₜ |K|` is the polyhedron of
`iteratedSubdivisionSubcomplex K P m`. -/
theorem preimage_iteratedBarycentricSubdivisionHomeomorph_subcomplex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    iteratedBarycentricSubdivisionHomeomorph K m ⁻¹' {y : Realization K | y.1.support ∈ P} =
      {x | x.1.support ∈ iteratedSubdivisionSubcomplex K P m} :=
  Set.ext (mem_iteratedSubdivisionSubcomplex_support_iff K P m)

/-- The canonical homeomorphism `|sd^m K| ≃ₜ |K|` carries the polyhedron of
`iteratedSubdivisionSubcomplex K P m` onto the polyhedron of `P`. -/
theorem image_iteratedBarycentricSubdivisionHomeomorph_subcomplex {ι : Type u}
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    iteratedBarycentricSubdivisionHomeomorph K m ''
        {x | x.1.support ∈ iteratedSubdivisionSubcomplex K P m} =
      {y : Realization K | y.1.support ∈ P} := by
  rw [← preimage_iteratedBarycentricSubdivisionHomeomorph_subcomplex, Homeomorph.image_preimage]

/-- If every face of `P` has at most `k + 1` vertices (dimension at most `k`), then
`iteratedSubdivisionSubcomplex K P m` lies in the `k`-skeleton of `sd^m K`. -/
theorem iteratedSubdivisionSubcomplex_le_skeleton {ι : Type u} (K : AbstractSimplicialComplex ι)
    {P : PreAbstractSimplicialComplex ι} {k : ℕ} (hP : ∀ σ ∈ P, σ.card ≤ k + 1) (m : ℕ) :
    iteratedSubdivisionSubcomplex K P m ≤
      ((iteratedBarycentricSubdivision K m).skeleton k).toPreAbstractSimplicialComplex := by
  induction m generalizing ι with
  | zero =>
    intro σ hσ
    change σ ∈ P ⊓ K.toPreAbstractSimplicialComplex at hσ
    change σ ∈ (K.skeleton k).toPreAbstractSimplicialComplex
    exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσ.2, hP σ hσ.1⟩
  | succ _ ih => exact ih _ fun _ hρ ↦ card_le_of_mem_subdivisionSubcomplex _ hP hρ

/-- Iterated subdivision transports a singleton-vertex subcomplex `{v₀}` to the singleton-vertex
subcomplex `{iteratedSingletonVertex K m v₀}` of `sd^m K`. -/
@[simp]
theorem iteratedSubdivisionSubcomplex_simplex_singleton {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) (v₀ : ι) :
    iteratedSubdivisionSubcomplex K (simplex {v₀}) m =
      simplex {iteratedSingletonVertex K m v₀} := by
  induction m generalizing ι with
  | zero =>
    exact iteratedSubdivisionSubcomplex_zero_of_le
      (PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ K.singleton_mem v₀)
  | succ _ ih =>
    rw [iteratedSubdivisionSubcomplex_succ, subdivisionSubcomplex_simplex_singleton]
    exact ih _ _

end Papers.arxiv_2208_06645
end
end
