module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "On
   generalisations of the Aharoni–Pouzet base exchange theorem", arXiv:2204.09326,
   https://arxiv.org/abs/2204.09326, DOI: https://doi.org/10.1112/blms.12808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Submodel Chain and Contraction-Gluing Lemmas for Infinite Matroids

This module formalizes the contraction-gluing lemmas for mutually spanning subsets of two bases
and the continuous transfinite submodel chain lemma of Jankó and Joó (`arXiv:2204.09326`),
reducing uncountable base-partition exchange problems in matroids without uncountable circuits to
countable minors.

## Main declarations

* `Papers.arxiv_2204_09326.contract_restrict_isBase_sdiff_left`,
  `Papers.arxiv_2204_09326.contract_restrict_isBase_sdiff_right`:
  for nested mutually spanning subsets `A₀ ⊆ C₀ ⊆ B₀` and `A₁ ⊆ C₁ ⊆ B₁`, the differences
  `C₀ \ A₀` and `C₁ \ A₁` are both bases of `(M ↾ (C₀ ∪ C₁)) ／ A₀`.
* `Papers.arxiv_2204_09326.isBase_union_of_contract_restrict_isBase`: any base `K` of
  `(M ↾ (C₀ ∪ C₁)) ／ A₀` yields a base `K ∪ A₀` of `M ↾ (C₀ ∪ C₁)` disjoint from `A₀`, and
  extends to bases `K ∪ A₀ ∪ (B₀ \ C₀)` and `K ∪ A₀ ∪ (B₁ \ C₁)` of `M`.
* `Papers.arxiv_2204_09326.submodel_chain_mono`: monotonicity on `Set.Iio o` for any
  ordinal-indexed chain of sets increasing at successor steps and continuous at limit ordinals.
* `Papers.arxiv_2204_09326.exists_submodel_chain`: for any matroid without uncountable circuits,
  bases `B₀, B₁` with `ℵ₀ < #B₀`, and a partition of `B₀` into countable sets `X i`, there exists
  a continuous increasing chain `(B0 α, B1 α)` for `α < (#B₀).ord` starting at `(∅, ∅)` with
  union `(B₀, B₁)`, countably infinite successor increments, equal closures at every stage, and
  no `X i` split by any `B0 α`.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{lem: elementarySubmodel}`: `exists_submodel_chain`.
* Proof of `\label{thm: GreeneMagnanti}` (contraction/gluing of mutually spanning pieces):
  `contract_restrict_isBase_sdiff_left`, `contract_restrict_isBase_sdiff_right`,
  `isBase_union_of_contract_restrict_isBase`, `submodel_chain_mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

open Function Matroid Set
open scoped Cardinal Matroid

section MutuallySpanning

variable {α : Type*} {M : Matroid α}

/-- Replacing an independent set `J` by an independent set `I` with the same closure preserves
independence of `K ∪ J` whenever `K` is disjoint from `M.closure J`. -/
private lemma indep_union_of_closure_eq {I J K : Set α}
    (hI : M.Indep I) (hJ : M.Indep J) (hIJ : M.closure I = M.closure J)
    (hK : M.Indep (K ∪ J)) (hKd : Disjoint K (M.closure J)) :
    M.Indep (K ∪ I) := by
  have hKJ : Disjoint K J := hKd.mono_right (M.subset_closure J)
  have hKI : Disjoint K I := hKd.mono_right (hIJ ▸ M.subset_closure I)
  have h1 : (M ／ J).Indep K := hJ.contract_indep_iff.2 ⟨hKJ, hK⟩
  have h2 : (M ／ M.closure J).Indep K := by
    rw [contract_closure_eq_contract_delete, delete_indep_iff]
    exact ⟨h1, hKd.mono_right sdiff_subset⟩
  rw [← hIJ, contract_closure_eq_contract_delete, delete_indep_iff] at h2
  exact (hI.contract_indep_iff.1 h2.1).2

/-- Intersecting a base `B` with the closure of a subset `A ⊆ B` recovers `A`. -/
private lemma inter_closure_subset_eq {B A : Set α}
    (hB : M.IsBase B) (hAB : A ⊆ B) : B ∩ M.closure A = A := by
  rw [inter_comm]
  exact hB.indep.closure_inter_eq_self_of_subset hAB

/-- If `A₀ ⊆ C₀ ⊆ B₀` and `C₁ ⊆ B₁` for bases `B₀, B₁` with `M.closure C₀ = M.closure C₁`,
then `C₀ \ A₀` is a base of `(M ↾ (C₀ ∪ C₁)) ／ A₀`. -/
theorem contract_restrict_isBase_sdiff_left {B₀ B₁ A₀ C₀ C₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hAC₀ : A₀ ⊆ C₀) (hCB₀ : C₀ ⊆ B₀) (hCB₁ : C₁ ⊆ B₁)
    (hC : M.closure C₀ = M.closure C₁) :
    ((M ↾ (C₀ ∪ C₁)) ／ A₀).IsBase (C₀ \ A₀) := by
  have hA₀_ind : (M ↾ (C₀ ∪ C₁)).Indep A₀ :=
    (hB₀.indep.subset (hAC₀.trans hCB₀)).indep_restrict_of_subset (hAC₀.trans subset_union_left)
  have hCE : C₀ ∪ C₁ ⊆ M.E :=
    union_subset (hCB₀.trans hB₀.subset_ground) (hCB₁.trans hB₁.subset_ground)
  rw [hA₀_ind.contract_isBase_iff, sdiff_union_of_subset hAC₀, isBase_restrict_iff hCE]
  refine ⟨(hB₀.indep.subset hCB₀).isBasis_of_subset_of_subset_closure subset_union_left ?_,
    disjoint_sdiff_left⟩
  exact union_subset (M.subset_closure C₀) ((M.subset_closure C₁).trans_eq hC.symm)

/-- If `A₀ ⊆ C₀ ⊆ B₀` and `A₁ ⊆ C₁ ⊆ B₁` for bases `B₀, B₁` with `M.closure A₀ = M.closure A₁`
and `M.closure C₀ = M.closure C₁`, then `C₁ \ A₁` is a base of `(M ↾ (C₀ ∪ C₁)) ／ A₀`. -/
theorem contract_restrict_isBase_sdiff_right {B₀ B₁ A₀ A₁ C₀ C₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hAC₀ : A₀ ⊆ C₀) (hCB₀ : C₀ ⊆ B₀)
    (hAC₁ : A₁ ⊆ C₁) (hCB₁ : C₁ ⊆ B₁)
    (hA : M.closure A₀ = M.closure A₁) (hC : M.closure C₀ = M.closure C₁) :
    ((M ↾ (C₀ ∪ C₁)) ／ A₀).IsBase (C₁ \ A₁) := by
  have hA₀_indM : M.Indep A₀ := hB₀.indep.subset (hAC₀.trans hCB₀)
  have hA₁_indM : M.Indep A₁ := hB₁.indep.subset (hAC₁.trans hCB₁)
  have hA₀_ind : (M ↾ (C₀ ∪ C₁)).Indep A₀ :=
    hA₀_indM.indep_restrict_of_subset (hAC₀.trans subset_union_left)
  have hCE : C₀ ∪ C₁ ⊆ M.E :=
    union_subset (hCB₀.trans hB₀.subset_ground) (hCB₁.trans hB₁.subset_ground)
  have hdj_cl : Disjoint (C₁ \ A₁) (M.closure A₁) := by
    rw [disjoint_left]
    intro x hx hxcl
    have hxA₁ : x ∈ A₁ := by
      rw [← inter_closure_subset_eq hB₁ (hAC₁.trans hCB₁)]
      exact ⟨hCB₁ hx.1, hxcl⟩
    exact hx.2 hxA₁
  have hdj_A₀ : Disjoint (C₁ \ A₁) A₀ := hdj_cl.mono_right (hA ▸ M.subset_closure A₀)
  have hind : M.Indep ((C₁ \ A₁) ∪ A₀) := by
    refine indep_union_of_closure_eq hA₀_indM hA₁_indM hA ?_ hdj_cl
    rw [sdiff_union_of_subset hAC₁]
    exact hB₁.indep.subset hCB₁
  have hcl : M.closure ((C₁ \ A₁) ∪ A₀) = M.closure C₁ := by
    rw [← M.closure_union_closure_right_eq, hA, M.closure_union_closure_right_eq,
      sdiff_union_of_subset hAC₁]
  rw [hA₀_ind.contract_isBase_iff, isBase_restrict_iff hCE]
  refine ⟨hind.isBasis_of_subset_of_subset_closure
    (union_subset (sdiff_subset.trans subset_union_right) (hAC₀.trans subset_union_left)) ?_,
    hdj_A₀⟩
  rw [hcl]
  exact union_subset ((M.subset_closure C₀).trans_eq hC) (M.subset_closure C₁)

/-- For bases `B₀, B₁`, subsets `A₀ ⊆ C₀ ⊆ B₀` and `C₁ ⊆ B₁` with `M.closure C₀ = M.closure C₁`,
any base `K` of `(M ↾ (C₀ ∪ C₁)) ／ A₀` satisfies:
1. `(M ↾ (C₀ ∪ C₁)).IsBase (K ∪ A₀)` and `Disjoint K A₀`,
2. `M.IsBase (K ∪ A₀ ∪ (B₀ \ C₀))`,
3. `M.IsBase (K ∪ A₀ ∪ (B₁ \ C₁))`. -/
theorem isBase_union_of_contract_restrict_isBase {B₀ B₁ A₀ C₀ C₁ K : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hAC₀ : A₀ ⊆ C₀) (hCB₀ : C₀ ⊆ B₀) (hCB₁ : C₁ ⊆ B₁)
    (hC : M.closure C₀ = M.closure C₁)
    (hK : ((M ↾ (C₀ ∪ C₁)) ／ A₀).IsBase K) :
    (M ↾ (C₀ ∪ C₁)).IsBase (K ∪ A₀) ∧ Disjoint K A₀ ∧
      M.IsBase (K ∪ A₀ ∪ (B₀ \ C₀)) ∧ M.IsBase (K ∪ A₀ ∪ (B₁ \ C₁)) := by
  have hA₀_ind : (M ↾ (C₀ ∪ C₁)).Indep A₀ :=
    (hB₀.indep.subset (hAC₀.trans hCB₀)).indep_restrict_of_subset (hAC₀.trans subset_union_left)
  have hCE : C₀ ∪ C₁ ⊆ M.E :=
    union_subset (hCB₀.trans hB₀.subset_ground) (hCB₁.trans hB₁.subset_ground)
  obtain ⟨hKA_base, hdj⟩ := hA₀_ind.contract_isBase_iff.1 hK
  have hKA_basis : M.IsBasis (K ∪ A₀) (C₀ ∪ C₁) := (isBase_restrict_iff hCE).1 hKA_base
  have hcl_union : M.closure (C₀ ∪ C₁) = M.closure C₀ := by
    refine subset_antisymm ?_ (M.closure_subset_closure subset_union_left)
    rw [closure_subset_closure_iff_subset_closure]
    exact union_subset (M.subset_closure C₀) ((M.subset_closure C₁).trans_eq hC.symm)
  have hcl_KA_C₀ : M.closure (K ∪ A₀) = M.closure C₀ :=
    hKA_basis.closure_eq_closure.trans hcl_union
  have hcl_KA_C₁ : M.closure (K ∪ A₀) = M.closure C₁ := hcl_KA_C₀.trans hC
  have hglue : ∀ {B C : Set α}, M.IsBase B → C ⊆ B → M.closure (K ∪ A₀) = M.closure C →
      M.IsBase (K ∪ A₀ ∪ (B \ C)) := by
    intro B C hB hCB hcl_eq
    have hdj_cl : Disjoint (B \ C) (M.closure C) := by
      rw [disjoint_left]
      intro x hx hxcl
      have hxC : x ∈ C := by
        rw [← inter_closure_subset_eq hB hCB]
        exact ⟨hx.1, hxcl⟩
      exact hx.2 hxC
    have hind : M.Indep (K ∪ A₀ ∪ (B \ C)) := by
      rw [union_comm]
      refine indep_union_of_closure_eq hKA_basis.indep (hB.indep.subset hCB) hcl_eq ?_ hdj_cl
      rw [sdiff_union_of_subset hCB]
      exact hB.indep
    refine isBase_iff_indep_closure_eq.2 ⟨hind, ?_⟩
    rw [← M.closure_union_closure_left_eq, hcl_eq, M.closure_union_closure_left_eq,
      union_comm, sdiff_union_of_subset hCB, hB.closure_eq]
  exact ⟨hKA_base, hdj, hglue hB₀ hCB₀ hcl_KA_C₀, hglue hB₁ hCB₁ hcl_KA_C₁⟩

end MutuallySpanning

section ChainMonotonicity

variable {α : Type*}

/-- Any ordinal-indexed chain of sets below `o` that is increasing at successor steps and
continuous at limit ordinals is monotone on `Set.Iio o`. -/
theorem submodel_chain_mono {o : Ordinal} {f : Ordinal → Set α}
    (hsucc : ∀ γ < o, f γ ⊆ f (Order.succ γ))
    (hlim : ∀ γ < o, Order.IsSuccLimit γ → f γ = ⋃ β : Set.Iio γ, f β) :
    ∀ ⦃β γ : Ordinal⦄, β ≤ γ → γ < o → f β ⊆ f γ := by
  intro β γ
  refine Ordinal.limitRecOn γ ?_ ?_ ?_
  · intro hβ0 _
    rw [le_zero_iff.1 hβ0]
  · intro δ ih hβδ hδo
    rcases eq_or_lt_of_le hβδ with rfl | hlt
    · exact Subset.rfl
    · have hβle : β ≤ δ := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one])
      have hδlt : δ < o := (Order.lt_succ δ).trans (by rwa [Order.succ_eq_add_one])
      exact (ih hβle hδlt).trans (by rw [← Order.succ_eq_add_one]; exact hsucc δ hδlt)
  · intro δ hlimδ _ hβδ hδo
    rcases eq_or_lt_of_le hβδ with rfl | hlt
    · exact Subset.rfl
    · rw [hlim δ hδo hlimδ]
      exact subset_iUnion_of_subset ⟨β, hlt⟩ Subset.rfl

end ChainMonotonicity

section SubmodelChain

universe u v

/-- Any ground element lies in the closure of `M.fundCircuit x B ∩ B` for any base `B`. -/
private lemma mem_closure_fundCircuit_inter {α : Type*} {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {x : α} (hxE : x ∈ M.E) :
    x ∈ M.closure (M.fundCircuit x B ∩ B) := by
  by_cases hxB : x ∈ B
  · rw [M.fundCircuit_eq_of_mem hxB, singleton_inter_of_mem hxB]
    exact M.mem_closure_of_mem (mem_singleton x) (singleton_subset_iff.2 hxE)
  · rw [← M.fundCircuit_sdiff_eq_inter hxB]
    exact (hB.fundCircuit_isCircuit hxE hxB).mem_closure_sdiff_singleton_of_mem
      (M.mem_fundCircuit x B)

/-- In a matroid without uncountable circuits, `M.fundCircuit x B ∩ B` is countable for every
base `B` and ground element `x`. -/
private lemma countable_fundCircuit_inter {α : Type*} {M : Matroid α}
    (hcirc : ∀ C, M.IsCircuit C → C.Countable) {B : Set α}
    (hB : M.IsBase B) {x : α} (hxE : x ∈ M.E) :
    (M.fundCircuit x B ∩ B).Countable := by
  by_cases hxB : x ∈ B
  · rw [M.fundCircuit_eq_of_mem hxB, singleton_inter_of_mem hxB]
    exact countable_singleton x
  · exact (hcirc _ (hB.fundCircuit_isCircuit hxE hxB)).mono inter_subset_left

/-- For a pairwise disjoint family `S` of sets and any set `T`, the subfamily of blocks meeting `T`
has cardinality at most `#T`. -/
private lemma card_hitting_le {α : Type u} {S : Set (Set α)}
    (hS_disj : S.PairwiseDisjoint id) (T : Set α) :
    #{s ∈ S | (T ∩ s).Nonempty} ≤ #T := by
  classical
  let f : {s ∈ S | (T ∩ s).Nonempty} → T :=
    fun s ↦ ⟨s.2.2.some, s.2.2.some_mem.1⟩
  refine Cardinal.mk_le_of_injective (f := f) ?_
  intro s₁ s₂ hEq
  have hmem₁ : (f s₁).1 ∈ s₁.1 := s₁.2.2.some_mem.2
  have hmem₂ : (f s₁).1 ∈ s₂.1 := by
    rw [hEq]
    exact s₂.2.2.some_mem.2
  apply Subtype.ext
  by_contra hne
  exact (disjoint_left.1 (hS_disj s₁.2.1 s₂.2.1 hne)) hmem₁ hmem₂

/-- A partition of a set `B₀` of uncountable cardinality into nonempty countable blocks has the
same cardinality as `B₀`. -/
private lemma card_blocks_eq {α : Type u} {B₀ : Set α} {S : Set (Set α)}
    (hS_disj : S.PairwiseDisjoint id)
    (hS_ne : ∀ s ∈ S, s.Nonempty)
    (hS_count : ∀ s ∈ S, s.Countable)
    (hS_union : ⋃₀ S = B₀)
    (hκ : ℵ₀ < #B₀) :
    #S = #B₀ := by
  classical
  refine le_antisymm ?_ ?_
  · let f : S → B₀ := fun s ↦
      ⟨(hS_ne s.1 s.2).some, hS_union ▸ ⟨s.1, s.2, (hS_ne s.1 s.2).some_mem⟩⟩
    refine Cardinal.mk_le_of_injective (f := f) ?_
    intro s₁ s₂ hEq
    have h1 : (f s₁).1 ∈ s₁.1 := (hS_ne s₁.1 s₁.2).some_mem
    have h2 : (f s₁).1 ∈ s₂.1 := by
      rw [hEq]
      exact (hS_ne s₂.1 s₂.2).some_mem
    apply Subtype.ext
    by_contra hne
    exact (disjoint_left.1 (hS_disj s₁.2 s₂.2 hne)) h1 h2
  · have hB₀_eq : B₀ = ⋃ s : S, (s : Set α) := by
      rw [← hS_union, sUnion_eq_iUnion]
    have hle : #B₀ ≤ #S * ⨆ s : S, #(s : Set α) := by
      rw [hB₀_eq]
      exact Cardinal.mk_iUnion_le (fun s : S ↦ (s : Set α))
    have hsup : (⨆ s : S, #(s : Set α)) ≤ ℵ₀ :=
      ciSup_le' fun s ↦ Cardinal.le_aleph0_iff_set_countable.2 (hS_count s.1 s.2)
    have hmul : #B₀ ≤ #S * ℵ₀ := hle.trans (mul_le_mul_right hsup #S)
    have hS_inf : ℵ₀ ≤ #S := by
      by_contra hlt
      push Not at hlt
      have hbad : #B₀ ≤ ℵ₀ := by
        calc #B₀ ≤ #S * ℵ₀ := hmul
          _ ≤ ℵ₀ * ℵ₀ := mul_le_mul_left hlt.le ℵ₀
          _ = ℵ₀ := Cardinal.mul_eq_self le_rfl
      exact hκ.not_ge hbad
    calc #B₀ ≤ #S * ℵ₀ := hmul
      _ = max #S ℵ₀ := Cardinal.mul_eq_max hS_inf le_rfl
      _ = #S := max_eq_left hS_inf

/-- If `S` is a pairwise disjoint family of uncountably many sets (`#S = #B₀ > ℵ₀`) and
`#A < #B₀`, then infinitely many blocks in `S` are disjoint from `A`. -/
private lemma infinite_disjoint_blocks {α : Type u} {B₀ A : Set α} {S : Set (Set α)}
    (hS_disj : S.PairwiseDisjoint id)
    (hS_card : #S = #B₀) (hκ : ℵ₀ < #B₀) (hA : #A < #B₀) :
    {s ∈ S | Disjoint A s}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hS_sub : S ⊆ {s ∈ S | (A ∩ s).Nonempty} ∪ {s ∈ S | Disjoint A s} := by
    intro s hs
    by_cases h : (A ∩ s).Nonempty
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)⟩
  have h1 : #{s ∈ S | (A ∩ s).Nonempty} < #B₀ := (card_hitting_le hS_disj A).trans_lt hA
  have h2 : #{s ∈ S | Disjoint A s} < #B₀ :=
    (Cardinal.lt_aleph0_iff_set_finite.2 hfin).trans hκ
  have hle : #S ≤ #{s ∈ S | (A ∩ s).Nonempty} + #{s ∈ S | Disjoint A s} :=
    (Cardinal.mk_le_mk_of_subset hS_sub).trans (Cardinal.mk_union_le _ _)
  have hlt : #{s ∈ S | (A ∩ s).Nonempty} + #{s ∈ S | Disjoint A s} < #B₀ :=
    Cardinal.add_lt_of_lt hκ.le h1 h2
  exact (hle.trans_lt hlt).ne hS_card

/-- Seed construction for the successor step: adjoins a target block `s₀ ∈ S` together with
countably infinitely many blocks in `S` disjoint from `A₀`, producing a superset `seed ⊆ B₀`
with countably infinite increment `seed \ A₀` that splits no block in `S`. -/
private lemma exists_submodel_seed {α : Type u} {B₀ A₀ s₀ : Set α} {S : Set (Set α)}
    (hS_disj : S.PairwiseDisjoint id)
    (hS_ne : ∀ s ∈ S, s.Nonempty)
    (hS_count : ∀ s ∈ S, s.Countable)
    (hS_union : ⋃₀ S = B₀)
    (hA₀B₀ : A₀ ⊆ B₀)
    (hA₀_S : ∀ s ∈ S, (A₀ ∩ s).Nonempty → s ⊆ A₀)
    (hs₀ : s₀ ∈ S)
    (hinf : {s ∈ S | Disjoint A₀ s}.Infinite) :
    ∃ seed : Set α,
      A₀ ⊆ seed ∧ seed ⊆ B₀ ∧ s₀ ⊆ seed ∧
      (seed \ A₀).Countable ∧ (seed \ A₀).Infinite ∧
      (∀ s ∈ S, (seed ∩ s).Nonempty → s ⊆ seed) := by
  classical
  have : Infinite {s ∈ S | Disjoint A₀ s} := hinf.to_subtype
  let emb : ℕ ↪ {s ∈ S | Disjoint A₀ s} := Infinite.natEmbedding _
  let seed : Set α := A₀ ∪ s₀ ∪ ⋃ n : ℕ, (emb n).1
  have hS_sub_B₀ : ∀ s ∈ S, s ⊆ B₀ := fun s hs ↦ by
    rw [← hS_union]
    exact subset_sUnion_of_mem hs
  have hseed_sub : seed ⊆ B₀ :=
    union_subset (union_subset hA₀B₀ (hS_sub_B₀ s₀ hs₀))
      (iUnion_subset fun n ↦ hS_sub_B₀ _ (emb n).2.1)
  have hseed_count : (seed \ A₀).Countable := by
    refine ((hS_count s₀ hs₀).union (countable_iUnion fun n ↦ hS_count _ (emb n).2.1)).mono ?_
    rintro x ⟨(hx | hx) | hx, hxA₀⟩
    · exact (hxA₀ hx).elim
    · exact Or.inl hx
    · exact Or.inr hx
  have hseed_inf : (seed \ A₀).Infinite := by
    let g : ℕ → α := fun n ↦ (hS_ne _ (emb n).2.1).some
    have hg_mem : ∀ n, g n ∈ (emb n).1 := fun n ↦ (hS_ne _ (emb n).2.1).some_mem
    have hg_inj : Injective g := by
      intro m n hmn
      by_contra hne
      have hSne : (emb m).1 ≠ (emb n).1 := fun h ↦ hne (emb.injective (Subtype.ext h))
      exact (disjoint_left.1 (hS_disj (emb m).2.1 (emb n).2.1 hSne)) (hg_mem m) (hmn ▸ hg_mem n)
    have hg_range : range g ⊆ seed \ A₀ := by
      rintro _ ⟨n, rfl⟩
      refine ⟨Or.inr (mem_iUnion.2 ⟨n, hg_mem n⟩), ?_⟩
      exact disjoint_right.1 (emb n).2.2 (hg_mem n)
    exact (infinite_range_of_injective hg_inj).mono hg_range
  have hseed_S : ∀ s ∈ S, (seed ∩ s).Nonempty → s ⊆ seed := by
    intro s hs ⟨x, hxseed, hxs⟩
    rcases hxseed with (hxA₀ | hxs₀) | hxU
    · exact (hA₀_S s hs ⟨x, hxA₀, hxs⟩).trans (subset_union_left.trans subset_union_left)
    · have hEq : s = s₀ := by
        by_contra hne
        exact (disjoint_left.1 (hS_disj hs hs₀ hne)) hxs hxs₀
      rw [hEq]
      exact subset_union_right.trans subset_union_left
    · obtain ⟨n, hxn⟩ := mem_iUnion.1 hxU
      have hEq : s = (emb n).1 := by
        by_contra hne
        exact (disjoint_left.1 (hS_disj hs (emb n).2.1 hne)) hxs hxn
      rw [hEq]
      exact (subset_iUnion (fun k ↦ (emb k).1) n).trans subset_union_right
  exact ⟨seed, subset_union_left.trans subset_union_left, hseed_sub,
    subset_union_right.trans subset_union_left, hseed_count, hseed_inf, hseed_S⟩

/-- Single successor step of the submodel chain construction: given mutually spanning `A₀ ⊆ B₀`
and `A₁ ⊆ B₁` such that `A₀` splits no block in `S`, a target block `s₀ ∈ S`, and infinitely many
blocks in `S` disjoint from `A₀`, produces mutually spanning extensions `A₀' ⊆ B₀` and `A₁' ⊆ B₁`
containing `s₀` with countably infinite increments `A₀' \ A₀` and `A₁' \ A₁` and no block in `S`
split by `A₀'`. -/
private lemma exists_submodel_step {α : Type u} {M : Matroid α}
    (hcirc : ∀ C, M.IsCircuit C → C.Countable)
    {B₀ B₁ A₀ A₁ s₀ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {S : Set (Set α)}
    (hS_disj : S.PairwiseDisjoint id)
    (hS_ne : ∀ s ∈ S, s.Nonempty)
    (hS_count : ∀ s ∈ S, s.Countable)
    (hS_union : ⋃₀ S = B₀)
    (hA₀B₀ : A₀ ⊆ B₀) (hA₁B₁ : A₁ ⊆ B₁)
    (hA_cl : M.closure A₀ = M.closure A₁)
    (hA₀_S : ∀ s ∈ S, (A₀ ∩ s).Nonempty → s ⊆ A₀)
    (hs₀ : s₀ ∈ S)
    (hinf : {s ∈ S | Disjoint A₀ s}.Infinite) :
    ∃ A₀' A₁' : Set α,
      A₀ ⊆ A₀' ∧ A₀' ⊆ B₀ ∧ s₀ ⊆ A₀' ∧ #(A₀' \ A₀ : Set α) = ℵ₀ ∧
      A₁ ⊆ A₁' ∧ A₁' ⊆ B₁ ∧ #(A₁' \ A₁ : Set α) = ℵ₀ ∧
      M.closure A₀' = M.closure A₁' ∧
      (∀ s ∈ S, (A₀' ∩ s).Nonempty → s ⊆ A₀') := by
  classical
  obtain ⟨seed, hA₀_seed, hseed_sub, hs₀_seed, hseed_count, hseed_inf, hseed_S⟩ :=
    exists_submodel_seed hS_disj hS_ne hS_count hS_union hA₀B₀ hA₀_S hs₀ hinf
  have hS_sub_B₀ : ∀ s ∈ S, s ⊆ B₀ := fun s hs ↦ by
    rw [← hS_union]
    exact subset_sUnion_of_mem hs
  -- Alternating ω-closure starting from `(seed, A₁)`.
  let step : Set α × Set α → Set α × Set α := fun p ↦
    let b' := p.2 ∪ ⋃ x ∈ p.1 \ A₀, M.fundCircuit x B₁ ∩ B₁
    let T := ⋃ y ∈ b' \ A₁, M.fundCircuit y B₀ ∩ B₀
    let a' := p.1 ∪ ⋃ s ∈ {s ∈ S | (T ∩ s).Nonempty}, s
    (a', b')
  let seq : ℕ → Set α × Set α := fun n ↦ Nat.rec (seed, A₁) (fun _ p ↦ step p) n
  let a : ℕ → Set α := fun n ↦ (seq n).1
  let b : ℕ → Set α := fun n ↦ (seq n).2
  have ha_step : ∀ n, a (n + 1) = a n ∪
      ⋃ s ∈ {s ∈ S | ((⋃ y ∈ b (n + 1) \ A₁, M.fundCircuit y B₀ ∩ B₀) ∩ s).Nonempty}, s :=
    fun _ ↦ rfl
  have hb_step : ∀ n, b (n + 1) = b n ∪ ⋃ x ∈ a n \ A₀, M.fundCircuit x B₁ ∩ B₁ :=
    fun _ ↦ rfl
  have hinv : ∀ n, a n ⊆ B₀ ∧ b n ⊆ B₁ ∧ (a n \ A₀).Countable ∧ (b n \ A₁).Countable ∧
      (∀ s ∈ S, (a n ∩ s).Nonempty → s ⊆ a n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hseed_sub, hA₁B₁, hseed_count, by simp [b, seq], hseed_S⟩
    | succ n ih =>
      rcases ih with ⟨haB₀, hbB₁, ha_cnt, hb_cnt, ha_S⟩
      have hb1_B₁ : b (n + 1) ⊆ B₁ := by
        rw [hb_step]
        exact union_subset hbB₁ (iUnion₂_subset fun _ _ ↦ inter_subset_right)
      have hb1_cnt : (b (n + 1) \ A₁).Countable := by
        rw [hb_step, union_sdiff_distrib]
        refine hb_cnt.union ?_
        refine (ha_cnt.biUnion fun x hx ↦
          countable_fundCircuit_inter hcirc hB₁ (hB₀.subset_ground (haB₀ hx.1))).mono sdiff_subset
      let T := ⋃ y ∈ b (n + 1) \ A₁, M.fundCircuit y B₀ ∩ B₀
      have hT_cnt : T.Countable :=
        hb1_cnt.biUnion fun y hy ↦
          countable_fundCircuit_inter hcirc hB₀ (hB₁.subset_ground (hb1_B₁ hy.1))
      have hhit_cnt : {s ∈ S | (T ∩ s).Nonempty}.Countable :=
        Cardinal.le_aleph0_iff_set_countable.1
          ((card_hitting_le hS_disj T).trans (Cardinal.le_aleph0_iff_set_countable.2 hT_cnt))
      have ha1_B₀ : a (n + 1) ⊆ B₀ := by
        rw [ha_step]
        exact union_subset haB₀ (iUnion₂_subset fun s hs ↦ hS_sub_B₀ s hs.1)
      have ha1_cnt : (a (n + 1) \ A₀).Countable := by
        rw [ha_step, union_sdiff_distrib]
        exact ha_cnt.union ((hhit_cnt.biUnion fun s hs ↦ hS_count s hs.1).mono sdiff_subset)
      have ha1_S : ∀ s ∈ S, (a (n + 1) ∩ s).Nonempty → s ⊆ a (n + 1) := by
        intro s hs ⟨x, hxa1, hxs⟩
        rw [ha_step] at hxa1 ⊢
        rcases hxa1 with hxa | hxU
        · exact (ha_S s hs ⟨x, hxa, hxs⟩).trans subset_union_left
        · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxU
          have hEq : s = t := by
            by_contra hne
            exact (disjoint_left.1 (hS_disj hs ht.1 hne)) hxs hxt
          rw [hEq]
          exact (subset_biUnion_of_mem (u := id) ht).trans subset_union_right
      exact ⟨ha1_B₀, hb1_B₁, ha1_cnt, hb1_cnt, ha1_S⟩
  let A₀' : Set α := ⋃ n, a n
  let A₁' : Set α := ⋃ n, b n
  have hA₀_sub : A₀ ⊆ A₀' := hA₀_seed.trans (subset_iUnion a 0)
  have hA₁_sub : A₁ ⊆ A₁' := subset_iUnion b 0
  have hs₀_sub : s₀ ⊆ A₀' := hs₀_seed.trans (subset_iUnion a 0)
  have hA₀'_B₀ : A₀' ⊆ B₀ := iUnion_subset fun n ↦ (hinv n).1
  have hA₁'_B₁ : A₁' ⊆ B₁ := iUnion_subset fun n ↦ (hinv n).2.1
  have hA₀'_S : ∀ s ∈ S, (A₀' ∩ s).Nonempty → s ⊆ A₀' := by
    intro s hs ⟨x, hxA, hxs⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.1 hxA
    exact ((hinv n).2.2.2.2 s hs ⟨x, hxn, hxs⟩).trans (subset_iUnion a n)
  have hA₀'_cnt : (A₀' \ A₀).Countable := by
    rw [iUnion_sdiff]
    exact countable_iUnion fun n ↦ (hinv n).2.2.1
  have hA₁'_cnt : (A₁' \ A₁).Countable := by
    rw [iUnion_sdiff]
    exact countable_iUnion fun n ↦ (hinv n).2.2.2.1
  have hA₀'_inf : (A₀' \ A₀).Infinite :=
    hseed_inf.mono (sdiff_subset_sdiff_left (subset_iUnion a 0))
  have hA₀'_card : #(A₀' \ A₀ : Set α) = ℵ₀ :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.2 hA₀'_cnt)
      (Cardinal.aleph0_le_mk_iff.2 hA₀'_inf.to_subtype)
  have hcl_eq : M.closure A₀' = M.closure A₁' := by
    refine subset_antisymm (M.closure_subset_closure_of_subset_closure ?_)
      (M.closure_subset_closure_of_subset_closure ?_)
    · intro x hx
      obtain ⟨n, hxn⟩ := mem_iUnion.1 hx
      by_cases hxA₀ : x ∈ A₀
      · exact M.closure_subset_closure hA₁_sub
          (hA_cl ▸ M.subset_closure A₀ (hA₀B₀.trans hB₀.subset_ground) hxA₀)
      · have hfc_sub : M.fundCircuit x B₁ ∩ B₁ ⊆ A₁' := by
          refine Subset.trans ?_ (subset_iUnion b (n + 1))
          rw [hb_step]
          have hx' : x ∈ a n \ A₀ := ⟨hxn, hxA₀⟩
          exact (subset_biUnion_of_mem (u := fun y ↦ M.fundCircuit y B₁ ∩ B₁)
            hx').trans subset_union_right
        exact M.closure_subset_closure hfc_sub
          (mem_closure_fundCircuit_inter hB₁ (hB₀.subset_ground (hA₀'_B₀ hx)))
    · intro y hy
      obtain ⟨n, hyn⟩ := mem_iUnion.1 hy
      by_cases hyA₁ : y ∈ A₁
      · exact M.closure_subset_closure hA₀_sub
          (hA_cl.symm ▸ M.subset_closure A₁ (hA₁B₁.trans hB₁.subset_ground) hyA₁)
      · cases n with
        | zero => exact (hyA₁ hyn).elim
        | succ k =>
          have hfc_sub : M.fundCircuit y B₀ ∩ B₀ ⊆ A₀' := by
            intro z hz
            have hzS : z ∈ ⋃₀ S := hS_union.symm ▸ hz.2
            obtain ⟨s, hsS, hzs⟩ := hzS
            refine mem_iUnion.2 ⟨k + 1, ?_⟩
            rw [ha_step]
            refine Or.inr (mem_iUnion₂.2 ⟨s, ⟨hsS, ⟨z, ?_, hzs⟩⟩, hzs⟩)
            exact mem_iUnion₂.2 ⟨y, ⟨hyn, hyA₁⟩, hz⟩
          exact M.closure_subset_closure hfc_sub
            (mem_closure_fundCircuit_inter hB₀ (hB₁.subset_ground (hA₁'_B₁ hy)))
  have hbase₀ := contract_restrict_isBase_sdiff_left hB₀ hB₁ hA₀_sub hA₀'_B₀ hA₁'_B₁ hcl_eq
  have hbase₁ := contract_restrict_isBase_sdiff_right hB₀ hB₁ hA₀_sub hA₀'_B₀ hA₁_sub hA₁'_B₁
    hA_cl hcl_eq
  have hA₁'_inf : (A₁' \ A₁).Infinite := hbase₀.infinite_of_infinite hA₀'_inf hbase₁
  have hA₁'_card : #(A₁' \ A₁ : Set α) = ℵ₀ :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.2 hA₁'_cnt)
      (Cardinal.aleph0_le_mk_iff.2 hA₁'_inf.to_subtype)
  exact ⟨A₀', A₁', hA₀_sub, hA₀'_B₀, hs₀_sub, hA₀'_card, hA₁_sub, hA₁'_B₁, hA₁'_card, hcl_eq,
    hA₀'_S⟩

/-- If an ordinal-indexed chain `(B0 α, B1 α)` below `o` has `B1 α ⊆ B₁` and
`M.closure (B0 α) = M.closure (B1 α)` at every stage `α < o`, and `⋃ α < o, B0 α = B₀`, then
also `⋃ α < o, B1 α = B₁` (even when `o` is a singular cardinal). -/
private lemma iUnion_right_eq_of_iUnion_left_eq {α : Type u} {M : Matroid α}
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {o : Ordinal.{u}} {B0 B1 : Ordinal.{u} → Set α}
    (hU₀ : (⋃ γ : Set.Iio o, B0 γ) = B₀)
    (hB1_sub : ∀ γ < o, B1 γ ⊆ B₁)
    (hcl : ∀ γ < o, M.closure (B0 γ) = M.closure (B1 γ)) :
    (⋃ γ : Set.Iio o, B1 γ) = B₁ := by
  have hB0_E : ∀ γ < o, B0 γ ⊆ M.E := fun γ hγ ↦
    (subset_iUnion (fun δ : Set.Iio o ↦ B0 δ) ⟨γ, hγ⟩).trans
      (hU₀.subset.trans hB₀.subset_ground)
  refine subset_antisymm (iUnion_subset fun γ ↦ hB1_sub γ.1 γ.2) ?_
  intro e heB₁
  by_cases heB₀ : e ∈ B₀
  · rw [← hU₀] at heB₀
    obtain ⟨⟨γ, hγ⟩, heγ⟩ := mem_iUnion.1 heB₀
    have heB1γ : e ∈ B1 γ := by
      rw [← inter_closure_subset_eq hB₁ (hB1_sub γ hγ)]
      exact ⟨heB₁, hcl γ hγ ▸ M.subset_closure (B0 γ) (hB0_E γ hγ) heγ⟩
    exact mem_iUnion.2 ⟨⟨γ, hγ⟩, heB1γ⟩
  · have hex : ∃ a ∈ B₀, a ∉ M.closure (B₁ \ {e}) := by
      by_contra h
      push Not at h
      have hE : M.E ⊆ M.closure (B₁ \ {e}) := by
        calc M.E = M.closure B₀ := hB₀.closure_eq.symm
          _ ⊆ M.closure (M.closure (B₁ \ {e})) := M.closure_subset_closure h
          _ = M.closure (B₁ \ {e}) := M.closure_closure _
      have he_sdiff : e ∈ B₁ \ {e} := by
        rw [← inter_closure_subset_eq hB₁ sdiff_subset]
        exact ⟨heB₁, hE (hB₁.subset_ground heB₁)⟩
      exact he_sdiff.2 rfl
    obtain ⟨a, haB₀, ha_not_cl⟩ := hex
    have hae : a ≠ e := fun h ↦ heB₀ (h ▸ haB₀)
    have haB₁ : a ∉ B₁ := fun ha ↦
      ha_not_cl (M.subset_closure (B₁ \ {e}) (sdiff_subset.trans hB₁.subset_ground) ⟨ha, hae⟩)
    have he_fc : e ∈ M.fundCircuit a B₁ := by
      rw [hB₁.indep.mem_fundCircuit_iff (hB₁.closure_eq ▸ hB₀.subset_ground haB₀) haB₁]
      rw [← insert_sdiff_singleton_comm hae]
      rw [(hB₁.indep.sdiff {e}).insert_indep_iff_of_notMem (fun h ↦ haB₁ h.1)]
      exact ⟨hB₀.subset_ground haB₀, ha_not_cl⟩
    rw [← hU₀] at haB₀
    obtain ⟨⟨γ, hγ⟩, haγ⟩ := mem_iUnion.1 haB₀
    have ha_clγ : a ∈ M.closure (B1 γ) :=
      hcl γ hγ ▸ M.subset_closure (B0 γ) (hB0_E γ hγ) haγ
    have ha_not_B1γ : a ∉ B1 γ := fun h ↦ haB₁ (hB1_sub γ hγ h)
    have hfc_eq : M.fundCircuit a (B1 γ) = M.fundCircuit a B₁ :=
      ((hB₁.indep.subset (hB1_sub γ hγ)).fundCircuit_isCircuit ha_clγ
        ha_not_B1γ).eq_fundCircuit_of_subset hB₁.indep
        ((M.fundCircuit_subset_insert a (B1 γ)).trans (insert_subset_insert (hB1_sub γ hγ)))
    have he_ins : e ∈ insert a (B1 γ) :=
      M.fundCircuit_subset_insert a (B1 γ) (hfc_eq.symm ▸ he_fc)
    rcases mem_insert_iff.1 he_ins with rfl | heB1γ
    · exact (hae rfl).elim
    · exact mem_iUnion.2 ⟨⟨γ, hγ⟩, heB1γ⟩

/-- Cardinality bound at limit stages: if `#(f β) ≤ max ℵ₀ β.card` for every `β < δ`, then
`#(⋃ β : Set.Iio δ, f β) ≤ max ℵ₀ δ.card`. -/
private lemma card_iUnion_Iio_le {α : Type u} {δ : Ordinal.{u}} {f : Ordinal.{u} → Set α}
    (hf : ∀ β < δ, #(f β) ≤ max ℵ₀ β.card) :
    #(⋃ β : Set.Iio δ, f β) ≤ max ℵ₀ δ.card := by
  have hU_eq : (⋃ β : Set.Iio δ, f β) = ⋃ i : δ.ToType, f (Ordinal.ToType.toOrd i) := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨β, hβ⟩ ↦ ⟨Ordinal.ToType.mk β, by simpa using hβ⟩,
      fun ⟨i, hi⟩ ↦ ⟨Ordinal.ToType.toOrd i, hi⟩⟩
  rw [hU_eq]
  have hsup : (⨆ i : δ.ToType, #(f (Ordinal.ToType.toOrd i))) ≤ max ℵ₀ δ.card :=
    ciSup_le' fun i ↦ (hf _ (Ordinal.ToType.toOrd i).2).trans
      (max_le_max_left ℵ₀ (Ordinal.card_le_card (Ordinal.ToType.toOrd i).2.le))
  calc #(⋃ i : δ.ToType, f (Ordinal.ToType.toOrd i))
      ≤ #(δ.ToType) * ⨆ i : δ.ToType, #(f (Ordinal.ToType.toOrd i)) :=
        Cardinal.mk_iUnion_le _
    _ ≤ max ℵ₀ δ.card * max ℵ₀ δ.card := by
        rw [Cardinal.mk_toType]
        exact mul_le_mul' (le_max_right _ _) hsup
    _ = max ℵ₀ δ.card := Cardinal.mul_eq_self (le_max_left _ _)

/-- Equal closures are preserved by taking unions along an initial segment `Set.Iio δ`. -/
private lemma closure_iUnion_Iio_eq {α : Type u} {M : Matroid α} {δ : Ordinal.{u}}
    {f g : Ordinal.{u} → Set α}
    (hf : ∀ β < δ, f β ⊆ M.E) (hg : ∀ β < δ, g β ⊆ M.E)
    (hcl : ∀ β < δ, M.closure (f β) = M.closure (g β)) :
    M.closure (⋃ β : Set.Iio δ, f β) = M.closure (⋃ β : Set.Iio δ, g β) := by
  refine subset_antisymm (M.closure_subset_closure_of_subset_closure ?_)
    (M.closure_subset_closure_of_subset_closure ?_)
  · refine iUnion_subset fun β ↦ ?_
    exact (M.subset_closure (f β) (hf β.1 β.2)).trans
      (hcl β.1 β.2 ▸ M.closure_subset_closure (subset_iUnion (fun i : Set.Iio δ ↦ g i) β))
  · refine iUnion_subset fun β ↦ ?_
    exact (M.subset_closure (g β) (hg β.1 β.2)).trans
      ((hcl β.1 β.2).symm ▸ M.closure_subset_closure (subset_iUnion (fun i : Set.Iio δ ↦ f i) β))

/-- For any matroid `M` without uncountable circuits, bases `B₀, B₁` with `ℵ₀ < #B₀`, and a
partition of `B₀` into countable sets `X i`, there exists a continuous increasing transfinite chain
`(B0 α, B1 α)` indexed by `α < (#B₀).ord` starting from `(∅, ∅)` whose unions are `B₀` and `B₁`,
with countably infinite successor increments, equal closures at every stage, and no block `X i`
split by any `B0 α`. -/
theorem exists_submodel_chain {α : Type u} {ι : Type v} {M : Matroid α}
    (hcirc : ∀ C, M.IsCircuit C → C.Countable)
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hκ : Cardinal.aleph0 < #B₀)
    {X : ι → Set α} (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_count : ∀ i, (X i).Countable) :
    ∃ (B0 B1 : Ordinal.{u} → Set α),
      B0 0 = ∅ ∧ B1 0 = ∅ ∧
      (⋃ γ : Set.Iio (#B₀).ord, B0 γ) = B₀ ∧
      (⋃ γ : Set.Iio (#B₀).ord, B1 γ) = B₁ ∧
      (∀ γ < (#B₀).ord, B0 γ ⊆ B0 (Order.succ γ) ∧
        #(B0 (Order.succ γ) \ B0 γ : Set α) = Cardinal.aleph0) ∧
      (∀ γ < (#B₀).ord, B1 γ ⊆ B1 (Order.succ γ) ∧
        #(B1 (Order.succ γ) \ B1 γ : Set α) = Cardinal.aleph0) ∧
      (∀ γ < (#B₀).ord, Order.IsSuccLimit γ → B0 γ = ⋃ β : Set.Iio γ, B0 β) ∧
      (∀ γ < (#B₀).ord, Order.IsSuccLimit γ → B1 γ = ⋃ β : Set.Iio γ, B1 β) ∧
      (∀ γ < (#B₀).ord, M.closure (B0 γ) = M.closure (B1 γ)) ∧
      (∀ γ < (#B₀).ord, ∀ i, (B0 γ ∩ X i).Nonempty → X i ⊆ B0 γ) := by
  classical
  let S : Set (Set α) := {s : Set α | s.Nonempty ∧ ∃ i : ι, X i = s}
  have hS_ne : ∀ s ∈ S, s.Nonempty := fun _ hs ↦ hs.1
  have hS_count : ∀ s ∈ S, s.Countable := fun _ ⟨_, i, hi⟩ ↦ hi ▸ hX_count i
  have hS_disj : S.PairwiseDisjoint id := by
    rintro s₁ ⟨_, i₁, rfl⟩ s₂ ⟨_, i₂, rfl⟩ hne
    exact hX_disj (fun h ↦ hne (congrArg X h))
  have hS_union : ⋃₀ S = B₀ := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨s, ⟨_, i, rfl⟩, hxs⟩
      rw [← hX_union]
      exact mem_iUnion.2 ⟨i, hxs⟩
    · intro x hx
      rw [← hX_union] at hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact ⟨X i, ⟨⟨x, hxi⟩, i, rfl⟩, hxi⟩
  have hS_card : #S = #B₀ := card_blocks_eq hS_disj hS_ne hS_count hS_union hκ
  have hcard_eq : #((#B₀).ord.ToType) = #S := by
    rw [Cardinal.mk_toType, Cardinal.card_ord, hS_card]
  let enumS : Set.Iio (#B₀).ord ≃ S :=
    Ordinal.ToType.mk.toEquiv.trans (Classical.choice (Cardinal.eq.1 hcard_eq))
  let succStep : Ordinal.{u} → Set α × Set α → Set α × Set α := fun γ p ↦
    if h : γ < (#B₀).ord ∧ p.1 ⊆ B₀ ∧ p.2 ⊆ B₁ ∧ M.closure p.1 = M.closure p.2 ∧
        (∀ s ∈ S, (p.1 ∩ s).Nonempty → s ⊆ p.1) ∧ #p.1 < #B₀ then
      let hex := exists_submodel_step hcirc hB₀ hB₁ hS_disj hS_ne hS_count hS_union
        h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (enumS ⟨γ, h.1⟩).2
        (infinite_disjoint_blocks hS_disj hS_card hκ h.2.2.2.2.2)
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else p
  let chain : Ordinal.{u} → Set α × Set α := fun γ ↦
    Ordinal.limitRecOn γ (∅, ∅) succStep
      (fun δ _ f ↦ (⋃ β : Set.Iio δ, (f β.1 β.2).1, ⋃ β : Set.Iio δ, (f β.1 β.2).2))
  let B0 : Ordinal.{u} → Set α := fun γ ↦ (chain γ).1
  let B1 : Ordinal.{u} → Set α := fun γ ↦ (chain γ).2
  have hzero : B0 0 = ∅ ∧ B1 0 = ∅ := by
    simp [B0, B1, chain]
  have hlimit : ∀ γ, Order.IsSuccLimit γ →
      B0 γ = (⋃ β : Set.Iio γ, B0 β) ∧ B1 γ = (⋃ β : Set.Iio γ, B1 β) := by
    intro γ hlim
    have hch : chain γ =
        (⋃ β : Set.Iio γ, (chain β.1).1, ⋃ β : Set.Iio γ, (chain β.1).2) := by
      simpa [chain] using Ordinal.limitRecOn_limit γ (∅, ∅) succStep
        (fun δ _ f ↦ (⋃ β : Set.Iio δ, (f β.1 β.2).1, ⋃ β : Set.Iio δ, (f β.1 β.2).2)) hlim
    exact ⟨congrArg Prod.fst hch, congrArg Prod.snd hch⟩
  have hinv : ∀ γ : Ordinal.{u},
      B0 γ ⊆ B₀ ∧ B1 γ ⊆ B₁ ∧ M.closure (B0 γ) = M.closure (B1 γ) ∧
      (∀ s ∈ S, (B0 γ ∩ s).Nonempty → s ⊆ B0 γ) ∧
      #(B0 γ) ≤ max ℵ₀ γ.card := by
    intro γ
    refine Ordinal.limitRecOn γ ?_ ?_ ?_
    · rw [hzero.1, hzero.2]
      exact ⟨empty_subset _, empty_subset _, rfl, fun _ _ ⟨_, hx, _⟩ ↦ hx.elim, by simp⟩
    · intro δ ih
      rcases ih with ⟨h0, h1, hcl, hS, hcard⟩
      have hch : chain (δ + 1) = succStep δ (chain δ) := Ordinal.limitRecOn_add_one δ _ _ _
      by_cases hcond : δ < (#B₀).ord ∧ (chain δ).1 ⊆ B₀ ∧ (chain δ).2 ⊆ B₁ ∧
          M.closure (chain δ).1 = M.closure (chain δ).2 ∧
          (∀ s ∈ S, ((chain δ).1 ∩ s).Nonempty → s ⊆ (chain δ).1) ∧ #((chain δ).1) < #B₀
      · have hex := exists_submodel_step hcirc hB₀ hB₁ hS_disj hS_ne hS_count hS_union
          hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1 (enumS ⟨δ, hcond.1⟩).2
          (infinite_disjoint_blocks hS_disj hS_card hκ hcond.2.2.2.2.2)
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        let A₀' : Set α := Classical.choose hex
        let A₁' : Set α := Classical.choose (Classical.choose_spec hex)
        have hch_eq : chain (δ + 1) = (A₀', A₁') := hch.trans (dite_eq_left hcond)
        rw [show B0 (δ + 1) = A₀' from congrArg Prod.fst hch_eq,
          show B1 (δ + 1) = A₁' from congrArg Prod.snd hch_eq]
        refine ⟨hspec.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2, ?_⟩
        have hEq : A₀' = B0 δ ∪ (A₀' \ B0 δ) := (union_sdiff_cancel hspec.1).symm
        calc #A₀'
            = #(B0 δ ∪ (A₀' \ B0 δ) : Set α) := by rw [← hEq]
          _ ≤ #(B0 δ) + #(A₀' \ B0 δ : Set α) := Cardinal.mk_union_le _ _
          _ ≤ max ℵ₀ δ.card + ℵ₀ := by rw [hspec.2.2.2.1]; exact add_le_add_left hcard ℵ₀
          _ = max (max ℵ₀ δ.card) ℵ₀ := Cardinal.add_eq_max (le_max_left _ _)
          _ = max ℵ₀ δ.card := max_eq_left (le_max_left _ _)
          _ ≤ max ℵ₀ (δ + 1).card := max_le_max_left ℵ₀ (Ordinal.card_le_card (Order.le_succ δ))
      · have hch_eq : chain (δ + 1) = chain δ := hch.trans (dite_eq_right hcond)
        rw [show B0 (δ + 1) = B0 δ from congrArg Prod.fst hch_eq,
          show B1 (δ + 1) = B1 δ from congrArg Prod.snd hch_eq]
        exact ⟨h0, h1, hcl, hS,
          hcard.trans (max_le_max_left ℵ₀ (Ordinal.card_le_card (Order.le_succ δ)))⟩
    · intro δ hlim ih
      obtain ⟨hB0lim, hB1lim⟩ := hlimit δ hlim
      rw [hB0lim, hB1lim]
      refine ⟨iUnion_subset fun β ↦ (ih β.1 β.2).1, iUnion_subset fun β ↦ (ih β.1 β.2).2.1,
        closure_iUnion_Iio_eq (fun β hβ ↦ (ih β hβ).1.trans hB₀.subset_ground)
          (fun β hβ ↦ (ih β hβ).2.1.trans hB₁.subset_ground) (fun β hβ ↦ (ih β hβ).2.2.1),
        fun s hs ⟨x, hx, hxs⟩ ↦ by
          obtain ⟨β, hxβ⟩ := mem_iUnion.1 hx
          exact ((ih β.1 β.2).2.2.2.1 s hs ⟨x, hxβ, hxs⟩).trans
            (subset_iUnion (fun i : Set.Iio δ ↦ B0 i) β),
        card_iUnion_Iio_le fun β hβ ↦ (ih β hβ).2.2.2.2⟩
  -- Extract the exact successor specification for every `γ < (#B₀).ord`.
  have hsucc_spec : ∀ γ, ∀ hγ : γ < (#B₀).ord,
      B0 γ ⊆ B0 (Order.succ γ) ∧ #(B0 (Order.succ γ) \ B0 γ : Set α) = ℵ₀ ∧
      B1 γ ⊆ B1 (Order.succ γ) ∧ #(B1 (Order.succ γ) \ B1 γ : Set α) = ℵ₀ ∧
      (enumS ⟨γ, hγ⟩).1 ⊆ B0 (Order.succ γ) := by
    intro γ hγ
    obtain ⟨h0, h1, hcl, hS, hcard⟩ := hinv γ
    have hlt : #(B0 γ) < #B₀ := hcard.trans_lt (max_lt hκ (Cardinal.lt_ord.1 hγ))
    have hcond : γ < (#B₀).ord ∧ (chain γ).1 ⊆ B₀ ∧ (chain γ).2 ⊆ B₁ ∧
        M.closure (chain γ).1 = M.closure (chain γ).2 ∧
        (∀ s ∈ S, ((chain γ).1 ∩ s).Nonempty → s ⊆ (chain γ).1) ∧ #((chain γ).1) < #B₀ :=
      ⟨hγ, h0, h1, hcl, hS, hlt⟩
    have hex := exists_submodel_step hcirc hB₀ hB₁ hS_disj hS_ne hS_count hS_union
      h0 h1 hcl hS (enumS ⟨γ, hγ⟩).2 (infinite_disjoint_blocks hS_disj hS_card hκ hlt)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hch : chain (Order.succ γ) = succStep γ (chain γ) := by
      rw [Order.succ_eq_add_one]
      exact Ordinal.limitRecOn_add_one γ _ _ _
    have hch_eq : chain (Order.succ γ) =
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex)) := by
      rw [hch]
      exact dite_eq_left hcond
    have hB0s : B0 (Order.succ γ) = Classical.choose hex := congrArg Prod.fst hch_eq
    have hB1s : B1 (Order.succ γ) = Classical.choose (Classical.choose_spec hex) :=
      congrArg Prod.snd hch_eq
    rw [hB0s, hB1s]
    exact ⟨hspec.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.1⟩
  have hU₀ : (⋃ γ : Set.Iio (#B₀).ord, B0 γ) = B₀ := by
    refine subset_antisymm (iUnion_subset fun γ ↦ (hinv γ.1).1) ?_
    intro x hxB₀
    have hxS : x ∈ ⋃₀ S := hS_union.symm ▸ hxB₀
    obtain ⟨s, hsS, hxs⟩ := hxS
    let γ := enumS.symm ⟨s, hsS⟩
    have hs_eq : (enumS γ).1 = s := congrArg Subtype.val (enumS.apply_symm_apply ⟨s, hsS⟩)
    have hsucc_lt : Order.succ γ.1 < (#B₀).ord := (Cardinal.isSuccLimit_ord hκ.le).succ_lt γ.2
    exact mem_iUnion.2 ⟨⟨Order.succ γ.1, hsucc_lt⟩, (hsucc_spec γ.1 γ.2).2.2.2.2 (hs_eq.symm ▸ hxs)⟩
  have hU₁ : (⋃ γ : Set.Iio (#B₀).ord, B1 γ) = B₁ :=
    iUnion_right_eq_of_iUnion_left_eq hB₀ hB₁ hU₀ (fun γ _ ↦ (hinv γ).2.1)
      (fun γ _ ↦ (hinv γ).2.2.1)
  refine ⟨B0, B1, hzero.1, hzero.2, hU₀, hU₁,
    fun γ hγ ↦ ⟨(hsucc_spec γ hγ).1, (hsucc_spec γ hγ).2.1⟩,
    fun γ hγ ↦ ⟨(hsucc_spec γ hγ).2.2.1, (hsucc_spec γ hγ).2.2.2.1⟩,
    fun γ _ hlim ↦ (hlimit γ hlim).1,
    fun γ _ hlim ↦ (hlimit γ hlim).2,
    fun γ _ ↦ (hinv γ).2.2.1,
    fun γ _ i hne ↦ (hinv γ).2.2.2.1 (X i) ⟨hne.mono inter_subset_right, i, rfl⟩ hne⟩

end SubmodelChain

end Papers.arxiv_2204_09326
