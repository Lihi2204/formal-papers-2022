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

public import Mathlib.Combinatorics.Matroid.Closure

import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Tactic.FinCases
import Papers.arxiv_2204_09326.EdmondsFulkerson

/-!
# Symmetric Subset Base Exchange and Finite-Partition Exchange

This module formalizes the arbitrary-matroid results of Jankó and Joó (`arXiv:2204.09326`):

1. **Symmetric Finite/Cofinite Subset Base Exchange**: for any two bases `B₀, B₁` of an arbitrary
   matroid `M` and any finite or cofinite subset `X ⊆ B₀`, there exists `Y ⊆ B₁` such that
   `(B₀ \ X) ∪ Y` and `(B₁ \ Y) ∪ X` are both bases of `M`.
2. **Finite-Partition Base Exchange with at Most One Infinite Piece**: for any two bases `B₀, B₁`
   of an arbitrary matroid `M` and a finite partition `B₀ = ⋃ i : Fin (n + 1), X i` in which all
   but at most one piece is finite, there exists a partition `B₁ = ⋃ i : Fin (n + 1), Y i` such
   that `(B₀ \ X i) ∪ Y i` and `(⋃ j < i, X j) ∪ (⋃ j ≥ i, Y j)` are bases of `M` for every
   `i`.

## Main declarations

* `Papers.arxiv_2204_09326.exists_exchange_barrier_of_min_uncovered`: spanning-barrier claim for
  disjoint independent subsets `Y, Z ⊆ B₁` minimizing the finite uncovered set `B₁ \ (Y ∪ Z)`.
* `Papers.arxiv_2204_09326.exists_symmetric_exchange_of_finite`: symmetric subset base exchange
  for a finite subset `X ⊆ B₀` of a base of an arbitrary matroid.
* `Papers.arxiv_2204_09326.exists_symmetric_exchange_of_finite_or_cofinite`: symmetric subset
  base exchange for a finite or cofinite subset `X ⊆ B₀` of a base of an arbitrary matroid.
* `Papers.arxiv_2204_09326.exists_partition_exchange_fin`: finite-partition base exchange when
  all but at most one piece is finite.
* `Papers.arxiv_2204_09326.not_finManyPieces_strict_lt`: counterexample showing that replacing
  `j ≥ i` with strict `j > i` in the second exchange condition fails even on `freeOn {0, 1}`.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{lem: eqbase weak}`: Mathlib `Matroid.IsBase.encard_sdiff_comm`,
  `Matroid.IsBase.ncard_sdiff_comm`, `Matroid.IsBase.sdiff_finite_comm`.
* `\label{prop: InfFinBipartition}` (and internal `Claim` at line 446):
  `exists_exchange_barrier_of_min_uncovered`, `exists_symmetric_exchange_of_finite`,
  `exists_symmetric_exchange_of_finite_or_cofinite`.
* `\label{cor: finManyPieces}`: `exists_partition_exchange_fin`,
  `not_finManyPieces_strict_lt`.

## Formalization Notes

In `Base_exchange.tex:583`, the
second base-exchange condition is printed as `(\bigcup_{j<i} X_j) \cup \bigcup_{i<j\le n} Y_j`
with strict inequality `i < j`, omitting both `X_i` and `Y_i`. On `freeOn {0, 1}` with
`B₀ = B₁ = {0, 1}`, `n = 1`, `X 0 = {0}`, and `X 1 = {1}`, the literal strict-inequality statement
fails (proved in `not_finManyPieces_strict_lt`), whereas the non-strict inequality `j ≥ i`
matches the proof of `\label{thm: GreeneMagnanti}` at line 492 and holds in full generality
(`exists_partition_exchange_fin`).
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

open Function Matroid Set
open scoped Matroid

section SymmetricBaseExchange

private lemma isBase_sdiff_union_of_ncard_eq {α : Type*} {M : Matroid α} {B₀ X Y : Set α}
    (hB₀ : M.IsBase B₀) (hX : X ⊆ B₀) (hXfin : X.Finite)
    (hdisj : Disjoint B₀ Y) (hind : M.Indep ((B₀ \ X) ∪ Y)) :
    Y.Finite ∧ Y.ncard ≤ X.ncard ∧ (M.IsBase ((B₀ \ X) ∪ Y) ↔ Y.ncard = X.ncard) := by
  obtain ⟨B', hB', hsub⟩ := hind.exists_isBase_superset
  have hB₀_sdiff_sub : B₀ \ B' ⊆ X := by
    intro x ⟨hxB₀, hxB'⟩
    by_contra hxX
    exact hxB' (hsub (Or.inl ⟨hxB₀, hxX⟩))
  have hB₀B'_fin : (B₀ \ B').Finite := hXfin.subset hB₀_sdiff_sub
  have hB'B₀_fin : (B' \ B₀).Finite := (hB₀.sdiff_finite_comm hB').mp hB₀B'_fin
  have hY_sub : Y ⊆ B' \ B₀ := fun y hy ↦ ⟨hsub (Or.inr hy), Set.disjoint_right.mp hdisj hy⟩
  have hYfin : Y.Finite := hB'B₀_fin.subset hY_sub
  have hcard_eq : (B' \ B₀).ncard = (B₀ \ B').ncard := hB'.ncard_sdiff_comm hB₀
  have hY_le_diff : Y.ncard ≤ (B' \ B₀).ncard := Set.ncard_le_ncard hY_sub hB'B₀_fin
  have hdiff_le_X : (B₀ \ B').ncard ≤ X.ncard := Set.ncard_le_ncard hB₀_sdiff_sub hXfin
  have hYle : Y.ncard ≤ X.ncard := by omega
  refine ⟨hYfin, hYle, ?_⟩
  constructor
  · intro hBase
    have h1 : B₀ \ ((B₀ \ X) ∪ Y) = X := by
      ext x; simp only [mem_sdiff, mem_union]
      have hx_notY : x ∈ B₀ → x ∉ Y := fun hxB₀ ↦ Set.disjoint_left.mp hdisj hxB₀
      have hx_sub := @hX x; tauto
    have h2 : ((B₀ \ X) ∪ Y) \ B₀ = Y := by
      ext x; simp only [mem_sdiff, mem_union]
      have hx_notB₀ : x ∈ Y → x ∉ B₀ := fun hxY ↦ Set.disjoint_right.mp hdisj hxY
      tauto
    have := hBase.ncard_sdiff_comm hB₀
    rwa [h1, h2] at this
  · intro hcard
    have hYeq : Y = B' \ B₀ :=
      Set.eq_of_subset_of_ncard_le hY_sub (by omega) hB'B₀_fin
    have hXeq : B₀ \ B' = X :=
      Set.eq_of_subset_of_ncard_le hB₀_sdiff_sub (by omega) hXfin
    have hBeq : (B₀ \ X) ∪ Y = B' := by
      ext x
      constructor
      · exact fun hx ↦ hsub hx
      · intro hxB'
        by_cases hxB₀ : x ∈ B₀
        · left
          refine ⟨hxB₀, fun hxX ↦ ?_⟩
          rw [← hXeq] at hxX
          exact hxX.2 hxB'
        · right; rw [hYeq]; exact ⟨hxB', hxB₀⟩
    rwa [hBeq]

private lemma isBase_union_of_sdiff_ncard_eq {α : Type*} {M : Matroid α} {B₁ X Z : Set α}
    (hB₁ : M.IsBase B₁) (hZ : Z ⊆ B₁) (hdisj : Disjoint X B₁)
    (hind : M.Indep (X ∪ Z)) (hcard : (B₁ \ Z).ncard = X.ncard) (hfin : (B₁ \ Z).Finite) :
    M.IsBase (X ∪ Z) := by
  have h := isBase_sdiff_union_of_ncard_eq hB₁ (X := B₁ \ Z) (Y := X) sdiff_subset hfin
    hdisj.symm (by rwa [sdiff_sdiff_eq_self hZ, union_comm])
  rw [sdiff_sdiff_eq_self hZ, union_comm] at h
  exact h.2.2.mpr hcard.symm

private lemma false_of_exchange_barrier {α : Type*} {M : Matroid α}
    {B₀ B₁ X Y Z S : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hdisj : Disjoint B₀ B₁) (hX : X ⊆ B₀) (hXfin : X.Finite)
    (hYB₁ : Y ⊆ B₁) (hYZ : Disjoint Y Z) (hIZ : M.Indep (X ∪ Z))
    (hYfin : Y.Finite) (hUfin : (B₁ \ (Y ∪ Z)).Finite)
    (hUnonempty : (B₁ \ (Y ∪ Z)).Nonempty)
    (hUS : B₁ \ (Y ∪ Z) ⊆ S) (hSB₁ : S ⊆ B₁)
    (hS_cl_Z : S ⊆ M.closure ((Z ∩ S) ∪ X))
    (hS_cl_Y : S ⊆ M.closure ((Y ∩ S) ∪ (B₀ \ X))) : False := by
  let U : Set α := B₁ \ (Y ∪ Z)
  have hXind : M.Indep X := hB₀.indep.subset hX
  have hB₀X_ind : M.Indep (B₀ \ X) := hB₀.indep.subset sdiff_subset
  have hXdisjB₁ : Disjoint X B₁ := disjoint_of_subset_left hX hdisj
  have hXZS_base : (M ↾ (X ∪ S)).IsBase (X ∪ (Z ∩ S)) := by
    rw [isBase_restrict_iff (union_subset hXind.subset_ground (hSB₁.trans hB₁.subset_ground))]
    refine (hIZ.subset
      (union_subset_union_right X inter_subset_left)).isBasis_of_subset_of_subset_closure
      (union_subset_union_right X inter_subset_right) ?_
    refine union_subset ?_ (by rwa [union_comm])
    exact M.subset_closure_of_subset' subset_union_left hXind.subset_ground
  have hS_ind : (M ↾ (X ∪ S)).Indep S :=
    restrict_indep_iff.mpr ⟨hB₁.indep.subset hSB₁, subset_union_right⟩
  obtain ⟨B₂, hB₂_base, hSB₂⟩ := hS_ind.exists_isBase_superset
  have hB₂_sub : B₂ ⊆ X ∪ S := hB₂_base.subset_ground
  let X' : Set α := B₂ \ S
  have hX'sub : X' ⊆ X := fun x ⟨hxB₂, hxS⟩ ↦ (hB₂_sub hxB₂).resolve_right hxS
  have hB₂_eq : X' ∪ S = B₂ := sdiff_union_of_subset hSB₂
  have hXdisjS : Disjoint X S := disjoint_of_subset_right hSB₁ hXdisjB₁
  have hS_part : S \ (Z ∩ S) = (Y ∩ S) ∪ U := by
    ext x; simp only [U, mem_sdiff, mem_inter_iff, mem_union]
    have hxSB₁ : x ∈ S → x ∈ B₁ := fun hx ↦ hSB₁ hx
    have hxUS : x ∈ B₁ ∧ ¬ (x ∈ Y ∨ x ∈ Z) → x ∈ S := fun hx ↦ hUS hx
    have hxYZ : x ∈ Y → x ∉ Z := fun hy ↦ Set.disjoint_left.mp hYZ hy
    tauto
  have hB₂_sdiff : B₂ \ (X ∪ (Z ∩ S)) = (Y ∩ S) ∪ U := by
    rw [← hB₂_eq, ← hS_part]
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    have hxX'X : x ∈ X' → x ∈ X := fun hx ↦ hX'sub hx
    have hxXS : x ∈ X → x ∉ S := fun hx ↦ Set.disjoint_left.mp hXdisjS hx
    tauto
  have hXZS_sdiff : (X ∪ (Z ∩ S)) \ B₂ = X \ X' := by
    rw [← hB₂_eq]
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    have hxXS : x ∈ X → x ∉ S := fun hx ↦ Set.disjoint_left.mp hXdisjS hx
    tauto
  have hcard_comm : ((Y ∩ S) ∪ U).ncard = (X \ X').ncard := by
    have h := hB₂_base.ncard_sdiff_comm hXZS_base
    rwa [hB₂_sdiff, hXZS_sdiff] at h
  have hYS_fin : (Y ∩ S).Finite := hYfin.subset inter_subset_left
  have hYS_disj_U : Disjoint (Y ∩ S) U := disjoint_left.mpr fun x hxYS hxU ↦
    hxU.2 (Or.inl hxYS.1)
  have hUpos : 0 < U.ncard := (Set.ncard_pos hUfin).mpr hUnonempty
  have hYSU_card : ((Y ∩ S) ∪ U).ncard = (Y ∩ S).ncard + U.ncard :=
    Set.ncard_union_eq hYS_disj_U hYS_fin hUfin
  have hB₂_cl : X ⊆ M.closure (X' ∪ S) := by
    rw [hB₂_eq]
    have hbasis : M.IsBasis B₂ (X ∪ S) :=
      (isBase_restrict_iff (union_subset hXind.subset_ground
        (hSB₁.trans hB₁.subset_ground))).mp hB₂_base
    exact subset_union_left.trans hbasis.subset_closure
  let W : Set α := (Y ∩ S) ∪ (B₀ \ X) ∪ X'
  have hW_cl_S : S ⊆ M.closure W :=
    hS_cl_Y.trans (M.closure_subset_closure subset_union_left)
  have hW_cl_X'S : X' ∪ S ⊆ M.closure W := union_subset
    (M.subset_closure_of_subset' subset_union_right (hX'sub.trans hXind.subset_ground))
    hW_cl_S
  have hW_cl_X : X ⊆ M.closure W :=
    hB₂_cl.trans (M.closure_subset_closure_of_subset_closure hW_cl_X'S)
  have hW_cl_B₀ : B₀ ⊆ M.closure W := fun x hxB₀ ↦ by
    by_cases hxX : x ∈ X
    · exact hW_cl_X hxX
    · exact M.subset_closure_of_subset'
        (subset_union_right.trans subset_union_left) hB₀X_ind.subset_ground ⟨hxB₀, hxX⟩
  have hW_subE : W ⊆ M.E := union_subset
    (union_subset (inter_subset_left.trans (hYB₁.trans hB₁.subset_ground))
      hB₀X_ind.subset_ground)
    (hX'sub.trans hXind.subset_ground)
  have hW_span : M.Spanning W := by
    rw [spanning_iff]
    refine ⟨subset_antisymm (M.closure_subset_ground W) ?_, hW_subE⟩
    rw [← hB₀.closure_eq]
    exact M.closure_subset_closure_of_subset_closure hW_cl_B₀
  obtain ⟨B₃, hB₃_base, hB₀X_B₃, hB₃_W⟩ :=
    hB₀X_ind.exists_isBase_subset_spanning hW_span
      (subset_union_right.trans subset_union_left)
  have hB₃_sdiff_B₀ : B₃ \ B₀ ⊆ Y ∩ S := by
    intro x ⟨hxB₃, hxB₀⟩
    rcases hB₃_W hxB₃ with (hxYS | hxB₀X) | hxX'
    · exact hxYS
    · exact (hxB₀ hxB₀X.1).elim
    · exact (hxB₀ (hX (hX'sub hxX'))).elim
  have hB₀_sdiff_B₃ : X \ X' ⊆ B₀ \ B₃ := by
    intro x ⟨hxX, hxX'⟩
    refine ⟨hX hxX, fun hxB₃ ↦ ?_⟩
    rcases hB₃_W hxB₃ with (hxYS | hxB₀X) | hxX'_in
    · exact Set.disjoint_left.mp hXdisjB₁ hxX (hYB₁ hxYS.1)
    · exact hxB₀X.2 hxX
    · exact hxX' hxX'_in
  have hB₃B₀_le : (B₃ \ B₀).ncard ≤ (Y ∩ S).ncard :=
    Set.ncard_le_ncard hB₃_sdiff_B₀ hYS_fin
  have hB₀B₃_sub_X : B₀ \ B₃ ⊆ X := fun x ⟨hxB₀, hxB₃⟩ ↦ by
    by_contra hxX; exact hxB₃ (hB₀X_B₃ ⟨hxB₀, hxX⟩)
  have hB₀B₃_ge : (X \ X').ncard ≤ (B₀ \ B₃).ncard :=
    Set.ncard_le_ncard hB₀_sdiff_B₃ (hXfin.subset hB₀B₃_sub_X)
  have hB₃_comm : (B₃ \ B₀).ncard = (B₀ \ B₃).ncard := hB₃_base.ncard_sdiff_comm hB₀
  omega

/-- **Spanning Barrier Claim**: if `B₀, B₁` are disjoint bases of `M`, `X ⊆ B₀`, and disjoint
subsets `Y, Z ⊆ B₁` satisfy `M.Indep ((B₀ \ X) ∪ Y)`, `M.Indep (X ∪ Z)`, and minimize the
cardinality of the finite uncovered set `B₁ \ (Y ∪ Z)` among all such pairs, then there exists `S`
with `B₁ \ (Y ∪ Z) ⊆ S ⊆ B₁` spanned in `M` by both `(Y ∩ S) ∪ (B₀ \ X)` and `(Z ∩ S) ∪ X`. -/
theorem exists_exchange_barrier_of_min_uncovered {α : Type*} {M : Matroid α}
    {B₀ B₁ X Y Z : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdisj : Disjoint B₀ B₁)
    (hX : X ⊆ B₀) (hYB₁ : Y ⊆ B₁) (hZB₁ : Z ⊆ B₁) (hYZ : Disjoint Y Z)
    (hIY : M.Indep ((B₀ \ X) ∪ Y)) (hIZ : M.Indep (X ∪ Z))
    (hUfin : (B₁ \ (Y ∪ Z)).Finite)
    (hmin : ∀ Y' Z', Y' ⊆ B₁ → Z' ⊆ B₁ → Disjoint Y' Z' → M.Indep ((B₀ \ X) ∪ Y') →
      M.Indep (X ∪ Z') → (B₁ \ (Y' ∪ Z')).Finite →
      (B₁ \ (Y ∪ Z)).ncard ≤ (B₁ \ (Y' ∪ Z')).ncard) :
    ∃ S : Set α, B₁ \ (Y ∪ Z) ⊆ S ∧ S ⊆ B₁ ∧
      S ⊆ M.closure ((Y ∩ S) ∪ (B₀ \ X)) ∧ S ⊆ M.closure ((Z ∩ S) ∪ X) := by
  classical
  have hXind : M.Indep X := hB₀.indep.subset hX
  have hB₀X_ind : M.Indep (B₀ \ X) := hB₀.indep.subset sdiff_subset
  have hXdisjB₁ : Disjoint X B₁ := disjoint_of_subset_left hX hdisj
  have hB₀X_disjB₁ : Disjoint (B₀ \ X) B₁ := disjoint_of_subset_left sdiff_subset hdisj
  let Mf : Bool → Matroid α := fun b ↦ if b then (M ／ (B₀ \ X)) ↾ B₁ else (M ／ X) ↾ B₁
  let If : Bool → Set α := fun b ↦ if b then Y else Z
  have hMf_E : ∀ b, (Mf b).E = B₁ := fun b ↦ by cases b <;> simp [Mf]
  have hMf_I : ∀ b, (Mf b).Indep (If b) := fun b ↦ by
    cases b
    · rw [show Mf false = (M ／ X) ↾ B₁ from rfl, show If false = Z from rfl,
        restrict_indep_iff, hXind.contract_indep_iff, union_comm]
      exact ⟨⟨disjoint_of_subset_left hZB₁ hXdisjB₁.symm, hIZ⟩, hZB₁⟩
    · rw [show Mf true = (M ／ (B₀ \ X)) ↾ B₁ from rfl, show If true = Y from rfl,
        restrict_indep_iff, hB₀X_ind.contract_indep_iff, union_comm]
      exact ⟨⟨disjoint_of_subset_left hYB₁ hB₀X_disjB₁.symm, hIY⟩, hYB₁⟩
  have hIf_disj : Pairwise (Disjoint on If) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact hYZ.symm
    · exact hYZ
    · exact (hne rfl).elim
  have hIf_union : (⋃ b, If b) = Y ∪ Z := by ext x; simp [If, Bool.exists_bool, or_comm]
  have haug := exists_augment_or_spanning_of_pairwiseDisjoint_indep Mf hMf_E If hMf_I hIf_disj
  rcases haug with ⟨Jf, e, heU, hJf_ind, hJf_disj, hJf_union⟩ | ⟨S, hUS, hSB₁, hSspan⟩
  · rw [hIf_union] at heU hJf_union
    have hJtrue_sub : Jf true ⊆ B₁ := (restrict_indep_iff.mp (hJf_ind true)).2
    have hJfalse_sub : Jf false ⊆ B₁ := (restrict_indep_iff.mp (hJf_ind false)).2
    have hJtrue_ind : M.Indep ((B₀ \ X) ∪ Jf true) := by
      have h := (hB₀X_ind.contract_indep_iff.mp (restrict_indep_iff.mp (hJf_ind true)).1).2
      rwa [union_comm] at h
    have hJfalse_ind : M.Indep (X ∪ Jf false) := by
      have h := (hXind.contract_indep_iff.mp (restrict_indep_iff.mp (hJf_ind false)).1).2
      rwa [union_comm] at h
    have hJunion_eq : Jf true ∪ Jf false = insert e (Y ∪ Z) := by
      have : (⋃ b, Jf b) = Jf true ∪ Jf false := by ext x; simp [Bool.exists_bool, or_comm]
      rwa [← this]
    have hU' : B₁ \ (Jf true ∪ Jf false) = (B₁ \ (Y ∪ Z)) \ {e} := by
      rw [hJunion_eq]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
    have hle := hmin (Jf true) (Jf false) hJtrue_sub hJfalse_sub (hJf_disj (by decide))
      hJtrue_ind hJfalse_ind (by rw [hU']; exact hUfin.subset sdiff_subset)
    rw [hU'] at hle
    exact (not_lt_of_ge hle (Set.ncard_sdiff_singleton_lt_of_mem heU hUfin)).elim
  · rw [hIf_union] at hUS
    have hSB₁_contract : ∀ C ⊆ B₀, B₁ ⊆ (M ／ C).E := fun C hCB₀ ↦ by
      rw [contract_ground]
      exact subset_sdiff.mpr ⟨hB₁.subset_ground, disjoint_of_subset_right hCB₀ hdisj.symm⟩
    have hS_cl_Z : S ⊆ M.closure ((Z ∩ S) ∪ X) := by
      have h0 : S ⊆ ((M ／ X) ↾ B₁).closure (Z ∩ S) := hSspan false
      rw [restrict_closure_eq _ (inter_subset_right.trans hSB₁) (hSB₁_contract X hX),
        contract_closure_eq] at h0
      exact h0.trans (inter_subset_left.trans sdiff_subset)
    have hS_cl_Y : S ⊆ M.closure ((Y ∩ S) ∪ (B₀ \ X)) := by
      have h0 : S ⊆ ((M ／ (B₀ \ X)) ↾ B₁).closure (Y ∩ S) := hSspan true
      rw [restrict_closure_eq _ (inter_subset_right.trans hSB₁)
        (hSB₁_contract (B₀ \ X) sdiff_subset), contract_closure_eq] at h0
      exact h0.trans (inter_subset_left.trans sdiff_subset)
    exact ⟨S, hUS, hSB₁, hS_cl_Y, hS_cl_Z⟩

private lemma exists_symmetric_exchange_of_disjoint_finite {α : Type*} {M : Matroid α}
    {B₀ B₁ X : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdisj : Disjoint B₀ B₁)
    (hX : X ⊆ B₀) (hXfin : X.Finite) :
    ∃ Y ⊆ B₁, M.IsBase ((B₀ \ X) ∪ Y) ∧ M.IsBase ((B₁ \ Y) ∪ X) := by
  classical
  have hXind : M.Indep X := hB₀.indep.subset hX
  have hB₀X_ind : M.Indep (B₀ \ X) := hB₀.indep.subset sdiff_subset
  have hXdisjB₁ : Disjoint X B₁ := disjoint_of_subset_left hX hdisj
  let Good (Y Z : Set α) : Prop :=
    Y ⊆ B₁ ∧ Z ⊆ B₁ ∧ Disjoint Y Z ∧ M.Indep ((B₀ \ X) ∪ Y) ∧ M.Indep (X ∪ Z) ∧
      (B₁ \ (Y ∪ Z)).Finite
  have hex_good : ∃ Y Z, Good Y Z := by
    obtain ⟨B', hB', hXB', hB'sub⟩ := hXind.exists_isBase_subset_union_isBase hB₁
    have hXB'eq : X ∪ (B' \ X) = B' := by
      ext x; simp only [mem_union, mem_sdiff]; have := @hXB' x; tauto
    refine ⟨∅, B' \ X, empty_subset _, ?_, Set.empty_disjoint _, by simpa using hB₀X_ind,
      by rw [hXB'eq]; exact hB'.indep, ?_⟩
    · intro x ⟨hxB', hxX⟩
      exact (hB'sub hxB').resolve_left hxX
    · have hsub : B₁ \ (∅ ∪ (B' \ X)) ⊆ B₁ \ B' := by
        intro x ⟨hxB₁, hx⟩
        refine ⟨hxB₁, fun hxB' ↦ hx (Or.inr ⟨hxB', fun hxX ↦ ?_⟩)⟩
        exact Set.disjoint_left.mp hXdisjB₁ hxX hxB₁
      have hB'B₁ : B' \ B₁ ⊆ X := fun x ⟨hxB', hxB₁⟩ ↦ (hB'sub hxB').resolve_right hxB₁
      have hfin : (B₁ \ B').Finite :=
        (hB'.sdiff_finite_comm hB₁).mp (hXfin.subset hB'B₁)
      exact hfin.subset hsub
  have hex_u : ∃ n, ∃ Y Z, Good Y Z ∧ (B₁ \ (Y ∪ Z)).ncard = n := by
    obtain ⟨Y, Z, hG⟩ := hex_good
    exact ⟨(B₁ \ (Y ∪ Z)).ncard, Y, Z, hG, rfl⟩
  let u₀ := Nat.find hex_u
  have hu₀_min : ∀ Y Z, Good Y Z → u₀ ≤ (B₁ \ (Y ∪ Z)).ncard := fun Y Z hG ↦
    Nat.find_min' hex_u ⟨Y, Z, hG, rfl⟩
  have hex_d : ∃ d, ∃ Y Z, Good Y Z ∧ (B₁ \ (Y ∪ Z)).ncard = u₀ ∧ X.ncard - Y.ncard = d := by
    obtain ⟨Y, Z, hG, hu⟩ := Nat.find_spec hex_u
    exact ⟨X.ncard - Y.ncard, Y, Z, hG, hu, rfl⟩
  obtain ⟨Y, Z, hGood, hUcard, hDmin_eq⟩ := Nat.find_spec hex_d
  have hDmin : ∀ Y' Z', Good Y' Z' → (B₁ \ (Y' ∪ Z')).ncard = u₀ →
      X.ncard - Y.ncard ≤ X.ncard - Y'.ncard := fun Y' Z' hG' hu' ↦
    hDmin_eq ▸ Nat.find_min' hex_d ⟨Y', Z', hG', hu', rfl⟩
  obtain ⟨hYB₁, hZB₁, hYZ, hIY, hIZ, hUfin⟩ := hGood
  let U : Set α := B₁ \ (Y ∪ Z)
  have hYprops := isBase_sdiff_union_of_ncard_eq hB₀ hX hXfin
    (disjoint_of_subset_right hYB₁ hdisj) hIY
  have hYfin : Y.Finite := hYprops.1
  have hYleX : Y.ncard ≤ X.ncard := hYprops.2.1
  have hYeqX : Y.ncard = X.ncard := by
    by_contra hne
    have hnotBase : ¬ M.IsBase ((B₀ \ X) ∪ Y) := fun h ↦ hne (hYprops.2.2.mp h)
    obtain ⟨e, he, heInd⟩ := hIY.exists_insert_of_not_isBase hnotBase hB₁
    have heB₁ : e ∈ B₁ := he.1
    have heY : e ∉ Y := fun hy ↦ he.2 (Or.inr hy)
    have heZ : e ∈ Z := by
      by_contra henotZ
      have heU : e ∈ U := ⟨heB₁, fun h ↦ h.elim heY henotZ⟩
      have hG' : Good (insert e Y) Z := by
        refine ⟨insert_subset heB₁ hYB₁, hZB₁, disjoint_insert_left.mpr ⟨henotZ, hYZ⟩,
          by rwa [union_insert], hIZ, hUfin.subset (sdiff_subset_sdiff_right
            (union_subset_union_left Z (subset_insert e Y)))⟩
      have hU' : B₁ \ (insert e Y ∪ Z) = U \ {e} := by
        ext x; simp only [U, mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
      have hle := hu₀_min (insert e Y) Z hG'
      rw [hU', ← hUcard] at hle
      exact not_lt_of_ge hle (Set.ncard_sdiff_singleton_lt_of_mem heU hUfin)
    have hUZ_eq : insert e Y ∪ (Z \ {e}) = Y ∪ Z := by
      ext x; simp only [mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      by_cases hxe : x = e
      · subst hxe; simp [heZ]
      · simp [hxe]
    have hG' : Good (insert e Y) (Z \ {e}) := by
      refine ⟨insert_subset heB₁ hYB₁, sdiff_subset.trans hZB₁,
        disjoint_insert_left.mpr ⟨fun h ↦ h.2 rfl, disjoint_of_subset_right sdiff_subset hYZ⟩,
        by rwa [union_insert], hIZ.subset (union_subset_union_right X sdiff_subset),
        by rwa [hUZ_eq]⟩
    have hle := hDmin (insert e Y) (Z \ {e}) hG' (by rwa [hUZ_eq])
    rw [Set.ncard_insert_of_notMem heY hYfin] at hle
    omega
  have hBase₁ : M.IsBase ((B₀ \ X) ∪ Y) := hYprops.2.2.mpr hYeqX
  have hUempty : U = ∅ := by
    by_contra hUne
    obtain ⟨S, hUS, hSB₁, hS_cl_Y, hS_cl_Z⟩ :=
      exists_exchange_barrier_of_min_uncovered hB₀ hB₁ hdisj hX hYB₁ hZB₁ hYZ hIY hIZ hUfin
        fun Y' Z' h1 h2 h3 h4 h5 h6 ↦ hUcard.symm ▸ hu₀_min Y' Z' ⟨h1, h2, h3, h4, h5, h6⟩
    exact false_of_exchange_barrier hB₀ hB₁ hdisj hX hXfin hYB₁ hYZ hIZ hYfin hUfin
      (Set.nonempty_iff_ne_empty.mpr hUne) hUS hSB₁ hS_cl_Z hS_cl_Y
  have hZeq : Z = B₁ \ Y := by
    ext x; constructor
    · intro hxZ
      exact ⟨hZB₁ hxZ, fun hxY ↦ Set.disjoint_left.mp hYZ hxY hxZ⟩
    · rintro ⟨hxB₁, hxY⟩
      by_contra hxZ
      have hxU : x ∈ U := ⟨hxB₁, fun h ↦ h.elim hxY hxZ⟩
      rw [hUempty] at hxU
      exact notMem_empty x hxU
  have hBase₂ : M.IsBase ((B₁ \ Y) ∪ X) := by
    rw [← hZeq, union_comm]
    refine isBase_union_of_sdiff_ncard_eq hB₁ hZB₁ hXdisjB₁ hIZ ?_ ?_
    · rw [hZeq, sdiff_sdiff_eq_self hYB₁]; exact hYeqX
    · rw [hZeq, sdiff_sdiff_eq_self hYB₁]; exact hYfin
  exact ⟨Y, hYB₁, hBase₁, hBase₂⟩

private lemma exists_symmetric_exchange_of_finite_inter {α : Type*} {M : Matroid α}
    {B₀ B₁ X : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hX : X ⊆ B₀) (hXfin : X.Finite) :
    ∃ Y ⊆ B₁, B₁ ∩ X ⊆ Y ∧ Disjoint Y (B₀ \ X) ∧
      M.IsBase ((B₀ \ X) ∪ Y) ∧ M.IsBase ((B₁ \ Y) ∪ X) := by
  let C : Set α := B₀ ∩ B₁
  have hCind : M.Indep C := hB₀.indep.subset inter_subset_left
  have hB₀' : (M ／ C).IsBase (B₀ \ B₁) := by
    rw [hCind.contract_isBase_iff]
    refine ⟨?_, disjoint_left.mpr fun x hx hxC ↦ hx.2 hxC.2⟩
    have : (B₀ \ B₁) ∪ C = B₀ := by ext x; simp only [C, mem_union, mem_sdiff, mem_inter_iff]; tauto
    rwa [this]
  have hB₁' : (M ／ C).IsBase (B₁ \ B₀) := by
    rw [hCind.contract_isBase_iff]
    refine ⟨?_, disjoint_left.mpr fun x hx hxC ↦ hx.2 hxC.1⟩
    have : (B₁ \ B₀) ∪ C = B₁ := by ext x; simp only [C, mem_union, mem_sdiff, mem_inter_iff]; tauto
    rwa [this]
  have hdisj' : Disjoint (B₀ \ B₁) (B₁ \ B₀) := disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  obtain ⟨Y', hY'sub, hY'base₀, hY'base₁⟩ := exists_symmetric_exchange_of_disjoint_finite hB₀' hB₁'
    hdisj' (sdiff_subset_sdiff_left hX) (hXfin.subset sdiff_subset)
  let Y : Set α := Y' ∪ (C ∩ X)
  refine ⟨Y, union_subset (hY'sub.trans sdiff_subset) (inter_subset_left.trans inter_subset_right),
    fun x ⟨hxB₁, hxX⟩ ↦ Or.inr ⟨⟨hX hxX, hxB₁⟩, hxX⟩,
    disjoint_left.mpr fun x hxY hxB₀X ↦ hxY.elim (fun h ↦ (hY'sub h).2 hxB₀X.1)
      fun h ↦ hxB₀X.2 h.2, ?_, ?_⟩
  · have h := (hCind.contract_isBase_iff.mp hY'base₀).1
    have heq : (((B₀ \ B₁) \ (X \ B₁)) ∪ Y') ∪ C = (B₀ \ X) ∪ Y := by
      ext x
      simp only [Y, C, mem_union, mem_sdiff, mem_inter_iff]
      have hx_sub := @hX x
      have hxY' : x ∈ Y' → x ∈ B₁ ∧ x ∉ B₀ := fun hx ↦ hY'sub hx
      tauto
    rwa [heq] at h
  · have h := (hCind.contract_isBase_iff.mp hY'base₁).1
    have heq : (((B₁ \ B₀) \ Y') ∪ (X \ B₁)) ∪ C = (B₁ \ Y) ∪ X := by
      ext x
      simp only [Y, C, mem_union, mem_sdiff, mem_inter_iff]
      have hx_sub := @hX x
      have hxY' : x ∈ Y' → x ∈ B₁ ∧ x ∉ B₀ := fun hx ↦ hY'sub hx
      tauto
    rwa [heq] at h

/-- **Symmetric Subset Base Exchange (finite case)**: for any two bases `B₀, B₁` of an arbitrary
matroid `M` and any finite subset `X ⊆ B₀`, there exists `Y ⊆ B₁` such that `(B₀ \ X) ∪ Y` and
`(B₁ \ Y) ∪ X` are both bases of `M`. -/
theorem exists_symmetric_exchange_of_finite {α : Type*} {M : Matroid α}
    {B₀ B₁ X : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hX : X ⊆ B₀) (hXfin : X.Finite) :
    ∃ Y ⊆ B₁, M.IsBase ((B₀ \ X) ∪ Y) ∧ M.IsBase ((B₁ \ Y) ∪ X) := by
  obtain ⟨Y, hYB₁, _, _, h1, h2⟩ := exists_symmetric_exchange_of_finite_inter hB₀ hB₁ hX hXfin
  exact ⟨Y, hYB₁, h1, h2⟩

private lemma exists_symmetric_exchange_of_finite_or_cofinite_inter {α : Type*} {M : Matroid α}
    {B₀ B₁ X : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hX : X ⊆ B₀) (hXfc : X.Finite ∨ (B₀ \ X).Finite) :
    ∃ Y ⊆ B₁, B₁ ∩ X ⊆ Y ∧ M.IsBase ((B₀ \ X) ∪ Y) ∧ M.IsBase ((B₁ \ Y) ∪ X) := by
  rcases hXfc with hXfin | hcofin
  · obtain ⟨Y, hYB₁, hYinter, _, h1, h2⟩ :=
      exists_symmetric_exchange_of_finite_inter hB₀ hB₁ hX hXfin
    exact ⟨Y, hYB₁, hYinter, h1, h2⟩
  · obtain ⟨Y', hY'sub, _, hY'disj, h1, h2⟩ :=
      exists_symmetric_exchange_of_finite_inter hB₀ hB₁ sdiff_subset hcofin
    refine ⟨B₁ \ Y', sdiff_subset, fun x ⟨hxB₁, hxX⟩ ↦ ⟨hxB₁, ?_⟩, ?_, ?_⟩
    · intro hxY'
      exact Set.disjoint_left.mp hY'disj hxY' (by rwa [sdiff_sdiff_eq_self hX])
    · rwa [union_comm] at h2
    · rw [sdiff_sdiff_eq_self hY'sub, union_comm]
      rwa [sdiff_sdiff_eq_self hX] at h1

/-- **Symmetric Subset Base Exchange (finite or cofinite case)**: for any two bases `B₀, B₁` of an
arbitrary matroid `M` and any subset `X ⊆ B₀` such that either `X` or `B₀ \ X` is finite, there
exists `Y ⊆ B₁` such that `(B₀ \ X) ∪ Y` and `(B₁ \ Y) ∪ X` are both bases of `M`. -/
theorem exists_symmetric_exchange_of_finite_or_cofinite {α : Type*} {M : Matroid α}
    {B₀ B₁ X : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    (hX : X ⊆ B₀) (hXfc : X.Finite ∨ (B₀ \ X).Finite) :
    ∃ Y ⊆ B₁, M.IsBase ((B₀ \ X) ∪ Y) ∧ M.IsBase ((B₁ \ Y) ∪ X) := by
  obtain ⟨Y, hYB₁, _, h1, h2⟩ :=
    exists_symmetric_exchange_of_finite_or_cofinite_inter hB₀ hB₁ hX hXfc
  exact ⟨Y, hYB₁, h1, h2⟩

end SymmetricBaseExchange

section FinitePartitionExchange

private lemma exists_partition_exchange_nat {α : Type*} :
    ∀ (n : ℕ) {M : Matroid α} {B₀ B₁ : Set α}, M.IsBase B₀ → M.IsBase B₁ →
      ∀ {X : Fin (n + 1) → Set α}, Pairwise (Disjoint on X) →
      (⋃ i, X i) = B₀ → (∃ k : Fin (n + 1), ∀ i ≠ k, (X i).Finite) →
      ∃ Y : Fin (n + 1) → Set α,
        Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
        (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
        (∀ i, M.IsBase ((⋃ j < i, X j) ∪ (⋃ j ≥ i, Y j)))
  | 0, M, B₀, B₁, _, hB₁, X, _, hX_union, _ => by
    refine ⟨fun _ ↦ B₁, fun i j hij ↦ (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim,
      ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨0, hx⟩⟩
    · have hXi : X i = B₀ := by
        rw [← hX_union]
        ext x; simp only [mem_iUnion]
        exact ⟨fun h ↦ ⟨i, h⟩, fun ⟨j, hj⟩ ↦ by rwa [Fin.eq_zero j, ← Fin.eq_zero i] at hj⟩
      rw [hXi, Set.sdiff_self, empty_union]; exact hB₁
    · have h1 : (⋃ j < i, X j) = ∅ := by
        ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        intro j hji _
        rw [Fin.eq_zero j, Fin.eq_zero i] at hji
        exact lt_irrefl _ hji
      have h2 : (⋃ j ≥ i, B₁) = B₁ := by
        ext x; simp only [mem_iUnion]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨i, le_rfl, hx⟩⟩
      rw [h1, h2, empty_union]; exact hB₁
  | n + 1, M, B₀, B₁, hB₀, hB₁, X, hX_disj, hX_union, hX_fin => by
    have hX0_sub : X 0 ⊆ B₀ := by rw [← hX_union]; exact subset_iUnion X 0
    have hB0_sdiff : B₀ \ X 0 = ⋃ i : Fin (n + 1), X i.succ := by
      rw [← hX_union]
      ext x; simp only [mem_sdiff, mem_iUnion]
      constructor
      · rintro ⟨⟨j, hxj⟩, hnot0⟩
        refine Fin.cases ?_ (fun j' hxj' ↦ ⟨j', hxj'⟩) j hxj
        intro hx0; exact (hnot0 hx0).elim
      · rintro ⟨j, hxj⟩
        exact ⟨⟨j.succ, hxj⟩, fun hx0 ↦
          Set.disjoint_left.mp (hX_disj (Fin.succ_ne_zero j)) hxj hx0⟩
    have hX0_fc : (X 0).Finite ∨ (B₀ \ X 0).Finite := by
      obtain ⟨k, hk⟩ := hX_fin
      by_cases hk0 : k = 0
      · right; rw [hB0_sdiff]
        exact Set.finite_iUnion fun j ↦ hk j.succ (hk0 ▸ Fin.succ_ne_zero j)
      · exact Or.inl (hk 0 (Ne.symm hk0))
    obtain ⟨Y₀, hY₀_sub, hY₀_inter, hBase_Y₀, hBase_X₀⟩ :=
      exists_symmetric_exchange_of_finite_or_cofinite_inter hB₀ hB₁ hX0_sub hX0_fc
    have hX0_ind : M.Indep (X 0) := hB₀.indep.subset hX0_sub
    have hB₀'_base : (M ／ X 0).IsBase (B₀ \ X 0) := by
      rw [hX0_ind.contract_isBase_iff]
      exact ⟨by rwa [sdiff_union_of_subset hX0_sub], disjoint_sdiff_left⟩
    have hB₁'_base : (M ／ X 0).IsBase (B₁ \ Y₀) := by
      rw [hX0_ind.contract_isBase_iff]
      exact ⟨hBase_X₀, disjoint_left.mpr fun x hxB₁Y₀ hxX₀ ↦ hxB₁Y₀.2 (hY₀_inter ⟨hxB₁Y₀.1, hxX₀⟩)⟩
    let X' : Fin (n + 1) → Set α := fun i ↦ X i.succ
    have hX'_disj : Pairwise (Disjoint on X') := fun i j hij ↦
      hX_disj (fun h ↦ hij (Fin.succ_injective _ h))
    have hX'_fin : ∃ k : Fin (n + 1), ∀ i ≠ k, (X' i).Finite := by
      obtain ⟨k, hk⟩ := hX_fin
      refine Fin.cases ?_ (fun k' hk' ↦
        ⟨k', fun i hi ↦ hk' i.succ (fun h ↦ hi (Fin.succ_injective _ h))⟩) k hk
      intro h0
      exact ⟨0, fun i _ ↦ h0 i.succ (Fin.succ_ne_zero i)⟩
    obtain ⟨Y', hY'_disj, hY'_union, hY'_ex, hY'_pref⟩ :=
      exists_partition_exchange_nat n hB₀'_base hB₁'_base hX'_disj hB0_sdiff.symm hX'_fin
    let Y : Fin (n + 2) → Set α := Fin.cases Y₀ Y'
    have hY'_sub : ∀ i, Y' i ⊆ B₁ \ Y₀ := fun i ↦ by rw [← hY'_union]; exact subset_iUnion Y' i
    have hY_disj : Pairwise (Disjoint on Y) := by
      intro i j hij
      change Disjoint (Y i) (Y j)
      revert hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
        exact disjoint_of_subset_right (hY'_sub j') disjoint_sdiff_right
      · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
        · exact disjoint_of_subset_left (hY'_sub i') disjoint_sdiff_left
        · exact hY'_disj (fun h ↦ hij' (congr_arg Fin.succ h))
    have hY_union : (⋃ i, Y i) = B₁ := by
      ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hxi⟩
        exact Fin.cases (fun hx0 ↦ hY₀_sub hx0) (fun i' hxi' ↦ (hY'_sub i' hxi').1) i hxi
      · intro hxB₁
        by_cases hxY₀ : x ∈ Y₀
        · exact ⟨0, hxY₀⟩
        · have hx' : x ∈ ⋃ i, Y' i := hY'_union.symm ▸ ⟨hxB₁, hxY₀⟩
          obtain ⟨i', hxi'⟩ := mem_iUnion.mp hx'
          exact ⟨i'.succ, hxi'⟩
    have hY_ex : ∀ i, M.IsBase ((B₀ \ X i) ∪ Y i) := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hBase_Y₀
      · have h := (hX0_ind.contract_isBase_iff.mp (hY'_ex i')).1
        have heq : (((B₀ \ X 0) \ X' i') ∪ Y' i') ∪ X 0 = (B₀ \ X i'.succ) ∪ Y i'.succ := by
          ext x; simp only [Y, X', Fin.cases_succ, mem_union, mem_sdiff]
          have hdisj0 : x ∈ X 0 → x ∉ X i'.succ := fun hx0 ↦
            Set.disjoint_left.mp (hX_disj (Fin.succ_ne_zero i').symm) hx0
          have hx0_sub := @hX0_sub x
          tauto
        rwa [heq] at h
    have hY_pref : ∀ i, M.IsBase ((⋃ j < i, X j) ∪ (⋃ j ≥ i, Y j)) := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · have h1 : (⋃ j < (0 : Fin (n + 2)), X j) = ∅ := by simp
        have h2 : (⋃ j ≥ (0 : Fin (n + 2)), Y j) = B₁ := by
          rw [← hY_union]; ext x; simp only [mem_iUnion]
          exact ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j, Fin.zero_le j, hx⟩⟩
        rw [h1, h2, empty_union]; exact hB₁
      · have h := (hX0_ind.contract_isBase_iff.mp (hY'_pref i')).1
        have heq : ((⋃ j < i', X' j) ∪ (⋃ j ≥ i', Y' j)) ∪ X 0 =
            (⋃ j < i'.succ, X j) ∪ (⋃ j ≥ i'.succ, Y j) := by
          ext x; simp only [mem_union, mem_iUnion, X', Y]
          constructor
          · rintro ((⟨j, hji', hxj⟩ | ⟨j, hji', hxj⟩) | hx0)
            · exact Or.inl ⟨j.succ, Fin.succ_lt_succ_iff.mpr hji', hxj⟩
            · exact Or.inr ⟨j.succ, Fin.succ_le_succ_iff.mpr hji', hxj⟩
            · exact Or.inl ⟨0, Fin.succ_pos i', hx0⟩
          · rintro (⟨j, hji, hxj⟩ | ⟨j, hji, hxj⟩)
            · refine Fin.cases (fun _ hx0 ↦ Or.inr hx0)
                (fun j' hlt hxj' ↦ Or.inl (Or.inl ⟨j', Fin.succ_lt_succ_iff.mp hlt, hxj'⟩))
                j hji hxj
            · refine Fin.cases (fun hle _ ↦ absurd hle (not_le_of_gt (Fin.succ_pos i')))
                (fun j' hle hxj' ↦ Or.inl (Or.inr ⟨j', Fin.succ_le_succ_iff.mp hle, hxj'⟩))
                j hji hxj
        rwa [heq] at h
    exact ⟨Y, hY_disj, hY_union, hY_ex, hY_pref⟩

/-- **Finite-Partition Base Exchange**: for any two bases `B₀, B₁` of an arbitrary matroid `M`
and any finite partition `B₀ = ⋃ i : Fin (n + 1), X i` in which all but at most one piece is
finite, there exists a partition `B₁ = ⋃ i : Fin (n + 1), Y i` such that `(B₀ \ X i) ∪ Y i` and
`(⋃ j < i, X j) ∪ (⋃ j ≥ i, Y j)` are bases of `M` for every `i`. -/
theorem exists_partition_exchange_fin {α : Type*} {M : Matroid α} {B₀ B₁ : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) {n : ℕ} {X : Fin (n + 1) → Set α}
    (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∃ k : Fin (n + 1), ∀ i ≠ k, (X i).Finite) :
    ∃ Y : Fin (n + 1) → Set α,
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
      (∀ i, M.IsBase ((⋃ j < i, X j) ∪ (⋃ j ≥ i, Y j))) :=
  exists_partition_exchange_nat n hB₀ hB₁ hX_disj hX_union hX_fin

/-- Replacing `j ≥ i` with strict `j > i` in the second base-exchange condition of
finite-partition base exchange fails even on the rank-2 free matroid `freeOn {0, 1}` with
`B₀ = B₁ = {0, 1}`, `n = 1`, `X 0 = {0}`, and `X 1 = {1}`. -/
theorem not_finManyPieces_strict_lt :
    let E : Set (Fin 2) := {0, 1}
    let M : Matroid (Fin 2) := freeOn E
    let X : Fin 2 → Set (Fin 2) := fun i ↦ {i}
    M.IsBase E ∧ Pairwise (Disjoint on X) ∧ (⋃ i, X i) = E ∧
    (∃ k : Fin 2, ∀ i ≠ k, (X i).Finite) ∧
    ¬ ∃ Y : Fin 2 → Set (Fin 2),
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = E ∧
      (∀ i, M.IsBase ((E \ X i) ∪ Y i)) ∧
      (∀ i, M.IsBase ((⋃ j < i, X j) ∪ (⋃ j > i, Y j))) := by
  intro E M X
  refine ⟨freeOn_isBase_iff.mpr rfl, ?_, ?_, ⟨0, fun _ _ ↦ Set.finite_singleton _⟩, ?_⟩
  · intro i j hij
    exact disjoint_singleton.mpr hij
  · ext x; fin_cases x <;> simp [E, X]
  · rintro ⟨Y, _, _, _, hstrict⟩
    have h1 := freeOn_isBase_iff.mp (hstrict 1)
    have h1_eq : X 0 = E := by
      have hlt1 : (⋃ j < (1 : Fin 2), X j) = X 0 := by
        ext x; simp only [mem_iUnion, Fin.exists_fin_two]
        constructor
        · rintro (⟨_, hx⟩ | ⟨h, _⟩)
          · exact hx
          · exact absurd h (by decide)
        · intro hx; exact Or.inl ⟨by decide, hx⟩
      have hgt1 : (⋃ j > (1 : Fin 2), Y j) = ∅ := by
        ext x
        simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists, Fin.forall_fin_two]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      rwa [hlt1, hgt1, union_empty] at h1
    have hmem : (1 : Fin 2) ∈ X 0 := h1_eq.symm ▸ Or.inr rfl
    exact absurd hmem (by simp [X])

end FinitePartitionExchange

end Papers.arxiv_2204_09326
