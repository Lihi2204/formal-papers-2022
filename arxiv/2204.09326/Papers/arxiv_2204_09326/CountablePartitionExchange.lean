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

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Papers.arxiv_2204_09326.SymmetricExchange

/-!
# Countable Sequential Partition Base Exchange in Finitary Matroids

This module formalizes the countable (`κ ≤ ℵ₀`) case of the sequential finite-piece partition
base exchange theorem of Jankó and Joó (`arXiv:2204.09326`): for any two bases `B₀, B₁` of a
finitary matroid `M` and a countable partition `B₀ = ⋃ n, X n` into finite pieces, there exists
a partition `B₁ = ⋃ n, Y n` with `(B₀ \ X n) ∪ Y n` and `(B₀ \ ⋃ j ≥ n, X j) ∪ ⋃ j ≥ n, Y j`
bases for every `n`, together with the `Set.Iio κ.ord`-indexed version for `κ ≤ ℵ₀`.

## Main declarations

* `Papers.arxiv_2204_09326.exists_partition_exchange_nat`: countable (`ℕ`-indexed) sequential
  partition base exchange with identity permutation.
* `Papers.arxiv_2204_09326.exists_partition_exchange_le_aleph0`: ordinal-indexed sequential
  partition base exchange for `κ ≤ ℵ₀` with identity permutation.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{thm: GreeneMagnanti}` (`κ ≤ ω` case): `exists_partition_exchange_nat`,
  `exists_partition_exchange_le_aleph0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

universe u

open Function Matroid Set
open scoped Cardinal Matroid

section CountableHelpers

private lemma eq_empty_of_isBase_empty {α : Type*} {M : Matroid α} {B₁ : Set α}
    (h0 : M.IsBase ∅) (hB₁ : M.IsBase B₁) : B₁ = ∅ := by
  simpa using hB₁.encard_sdiff_comm h0

private lemma iUnion_orderIso_ge {α ι₁ ι₂ : Type*} [Preorder ι₁] [Preorder ι₂]
    (e : ι₁ ≃o ι₂) (F : ι₂ → Set α) (i : ι₂) :
    (⋃ j ≥ i, F j) = ⋃ k ≥ e.symm i, F (e k) := by
  ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨j, hji, hxj⟩ ↦ ⟨e.symm j, e.symm.le_iff_le.2 hji, by simpa using hxj⟩,
    fun ⟨k, hk, hxk⟩ ↦ ⟨e k, e.symm_apply_le.1 hk, hxk⟩⟩

private lemma inter_subset_of_symmetric_exchange {α : Type*} {M : Matroid α} {B₀ B₁ X Y : Set α}
    (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hX : X ⊆ B₀) (hXfin : X.Finite) (hY : Y ⊆ B₁)
    (h1 : M.IsBase ((B₀ \ X) ∪ Y)) (h2 : M.IsBase ((B₁ \ Y) ∪ X)) : B₁ ∩ X ⊆ Y := by
  have hB₀_diff : B₀ \ ((B₀ \ X) ∪ Y) = X \ Y := by
    ext x; simp only [mem_sdiff, mem_union]; have := @hX x; tauto
  have h1_diff : ((B₀ \ X) ∪ Y) \ B₀ = Y \ B₀ := by ext x; simp only [mem_sdiff, mem_union]; tauto
  have hB₁_diff : B₁ \ ((B₁ \ Y) ∪ X) = Y \ X := by
    ext x; simp only [mem_sdiff, mem_union]; have := @hY x; tauto
  have h2_diff : ((B₁ \ Y) ∪ X) \ B₁ = X \ B₁ := by ext x; simp only [mem_sdiff, mem_union]; tauto
  have hXY_fin : (X \ Y).Finite := hXfin.subset sdiff_subset
  have hYX_fin : (Y \ X).Finite := by
    have := (h2.sdiff_finite_comm hB₁).mp (h2_diff.symm ▸ hXfin.subset sdiff_subset)
    rwa [hB₁_diff] at this
  have hcard1 : (Y \ B₀).ncard = (X \ Y).ncard := by
    have := h1.ncard_sdiff_comm hB₀; rwa [h1_diff, hB₀_diff] at this
  have hcard2 : (Y \ X).ncard = (X \ B₁).ncard := by
    have := hB₁.ncard_sdiff_comm h2; rwa [hB₁_diff, h2_diff] at this
  have hle1 := Set.ncard_le_ncard (sdiff_subset_sdiff_right hX) hYX_fin
  have hle2 := Set.ncard_le_ncard (sdiff_subset_sdiff_right hY) hXY_fin
  have heq_X : X \ B₁ = X \ Y :=
    Set.eq_of_subset_of_ncard_le (sdiff_subset_sdiff_right hY) (by omega) hXY_fin
  intro x ⟨hxB₁, hxX⟩; by_contra hxY
  have hx : x ∈ X \ Y := ⟨hxX, hxY⟩; rw [← heq_X] at hx; exact hx.2 hxB₁

private noncomputable def finOrderIsoIio (n : ℕ) : Fin n ≃o Set.Iio (n : Ordinal.{u}) :=
  OrderIso.ofSurjective
    ⟨⟨fun k ↦ ⟨(k.1 : Ordinal.{u}), Set.mem_Iio.2 (Nat.cast_lt.2 k.2)⟩,
        fun _ _ h ↦ Fin.ext (Nat.cast_injective (congrArg Subtype.val h))⟩,
      fun {_ _} ↦ by change ((_ : ℕ) : Ordinal.{u}) ≤ _ ↔ _; exact Nat.cast_le⟩
    fun x ↦ by
      have hx : x.1 < (n : Ordinal.{u}) := x.2
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (hx.trans (Ordinal.natCast_lt_omega0 n))
      exact ⟨⟨k, Nat.cast_lt.1 (hk ▸ hx)⟩, Subtype.ext hk.symm⟩

private noncomputable def natOrderIsoIioOmega0 : ℕ ≃o Set.Iio (Ordinal.omega0.{u}) :=
  OrderIso.ofSurjective
    ⟨⟨fun n ↦ ⟨(n : Ordinal.{u}), Set.mem_Iio.2 (Ordinal.natCast_lt_omega0 n)⟩,
        fun _ _ h ↦ Nat.cast_injective (congrArg Subtype.val h)⟩,
      fun {_ _} ↦ by change ((_ : ℕ) : Ordinal.{u}) ≤ _ ↔ _; exact Nat.cast_le⟩
    fun x ↦ let ⟨n, hn⟩ := Ordinal.lt_omega0.1 x.2; ⟨n, Subtype.ext hn.symm⟩

end CountableHelpers

section CountablePartitionExchange

/-- **Countable Sequential Partition Base Exchange**: for any two bases `B₀, B₁` of a finitary
matroid `M` and a countable partition `B₀ = ⋃ n : ℕ, X n` into finite pieces, there exists a
partition `B₁ = ⋃ n : ℕ, Y n` such that `(B₀ \ X n) ∪ Y n` and
`(B₀ \ ⋃ j ≥ n, X j) ∪ ⋃ j ≥ n, Y j` are bases of `M` for every `n : ℕ`. -/
theorem exists_partition_exchange_nat {α : Type*} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {X : ℕ → Set α} (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ n, X n) = B₀)
    (hX_fin : ∀ n, (X n).Finite) :
    ∃ Y : ℕ → Set α,
      Pairwise (Disjoint on Y) ∧ (⋃ n, Y n) = B₁ ∧
      (∀ n, M.IsBase ((B₀ \ X n) ∪ Y n)) ∧
      (∀ n, M.IsBase ((B₀ \ ⋃ j ≥ n, X j) ∪ ⋃ j ≥ n, Y j)) := by
  classical
  let P : ℕ → Set α := fun n ↦ ⋃ j < n, X j
  have hP_sub : ∀ n, P n ⊆ B₀ := fun n ↦ iUnion₂_subset fun j _ ↦ hX_union ▸ subset_iUnion X j
  have hP_ind : ∀ n, M.Indep (P n) := fun n ↦ hB₀.indep.subset (hP_sub n)
  have hB₀_contract : ∀ n, (M ／ P n).IsBase (B₀ \ P n) := fun n ↦
    (hP_ind n).contract_isBase_iff.2
      ⟨by rwa [sdiff_union_of_subset (hP_sub n)], disjoint_sdiff_left⟩
  have hXn_sub : ∀ n, X n ⊆ B₀ \ P n := fun n x hx ↦
    ⟨hX_union ▸ mem_iUnion.2 ⟨n, hx⟩, fun hP ↦ by
      obtain ⟨j, hjn, hxj⟩ := mem_iUnion₂.1 hP
      exact disjoint_left.1 (hX_disj (ne_of_gt hjn)) hx hxj⟩
  have hP_succ : ∀ n, P (n + 1) = P n ∪ X n := fun n ↦ by
    ext x; simp only [P, mem_iUnion, mem_union]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hj).elim
      (fun h ↦ Or.inl ⟨j, h, hxj⟩) (fun h ↦ Or.inr (h ▸ hxj)),
      fun h ↦ h.elim (fun ⟨j, hj, hxj⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hxj⟩)
        (fun hxn ↦ ⟨n, Nat.lt_succ_self n, hxn⟩)⟩
  let Inv (n : ℕ) (pref : Fin n → Set α) : Prop :=
    (∀ j : Fin n, pref j ⊆ B₁) ∧ Pairwise (Disjoint on pref) ∧
      (∀ j : Fin n, M.IsBase ((B₀ \ X j.1) ∪ pref j)) ∧
      (M ／ ⋃ j < n, X j).IsBase (B₁ \ ⋃ j : Fin n, pref j)
  let init : { pref : Fin 0 → Set α // Inv 0 pref } :=
    ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by
      have hP0 : (⋃ j < 0, X j) = ∅ := by simp
      have hY0 : (⋃ j : Fin 0, (Fin.elim0 j : Set α)) = ∅ := by simp
      rw [hP0, hY0, contract_empty, sdiff_empty]; exact hB₁⟩
  let step : ∀ n, (s : { pref : Fin n → Set α // Inv n pref }) →
      { s' : { pref : Fin (n + 1) → Set α // Inv (n + 1) pref } //
        ∀ j : Fin n, s'.1 j.castSucc = s.1 j } := fun n s ↦ by
    have hex := exists_symmetric_exchange_of_finite (hB₀_contract n) s.2.2.2.2
      (hXn_sub n) (hX_fin n)
    let Yn := Classical.choose hex; have hspec := Classical.choose_spec hex
    have hRX_sub := inter_subset_of_symmetric_exchange (hB₀_contract n) s.2.2.2.2
      (hXn_sub n) (hX_fin n) hspec.1 hspec.2.1 hspec.2.2
    let pref' : Fin (n + 1) → Set α := Fin.snoc s.1 Yn
    have hU_succ : (⋃ j : Fin (n + 1), pref' j) = (⋃ j : Fin n, s.1 j) ∪ Yn := by
      ext x; simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun h ↦ Or.inr (by simpa [pref'] using h))
          (fun j' h ↦ Or.inl ⟨j', by simpa [pref'] using h⟩) j hj,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simpa [pref'] using hj⟩)
          (fun hx ↦ ⟨Fin.last n, by simpa [pref'] using hx⟩)⟩
    have hYn_base : M.IsBase ((B₀ \ X n) ∪ Yn) := by
      have h := ((hP_ind n).contract_isBase_iff.1 hspec.2.1).1
      have heq : (((B₀ \ P n) \ X n) ∪ Yn) ∪ P n = (B₀ \ X n) ∪ Yn := by
        ext x; simp only [mem_union, mem_sdiff]
        have := @hP_sub n x; have : x ∈ P n → x ∉ X n := fun hP hX ↦ (hXn_sub n hX).2 hP; tauto
      rwa [heq] at h
    have htail' : (M ／ ⋃ j < n + 1, X j).IsBase (B₁ \ ⋃ j : Fin (n + 1), pref' j) := by
      change (M ／ P (n + 1)).IsBase (B₁ \ ⋃ j : Fin (n + 1), pref' j)
      rw [hP_succ n, ← contract_contract, hU_succ, ← sdiff_sdiff,
        ((hB₀_contract n).indep.subset (hXn_sub n)).contract_isBase_iff]
      exact ⟨hspec.2.2, disjoint_left.2 fun _ hxR hxX ↦ hxR.2 (hRX_sub ⟨hxR.1, hxX⟩)⟩
    refine ⟨⟨pref',
      fun j ↦ Fin.lastCases (by simpa [pref'] using hspec.1.trans sdiff_subset)
        (fun j' ↦ by simpa [pref'] using s.2.1 j') j,
      fun i j hij ↦ by
        change Disjoint (pref' i) (pref' j); revert hij
        refine Fin.lastCases (Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j)
          (fun i' ↦ Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j) i
        · simp only [pref', Fin.snoc_last, Fin.snoc_castSucc]
          exact disjoint_left.2 fun _ hxYn hxj' ↦ (hspec.1 hxYn).2 (mem_iUnion.2 ⟨j', hxj'⟩)
        · simp only [pref', Fin.snoc_last, Fin.snoc_castSucc]
          exact disjoint_right.2 fun _ hxYn hxi' ↦ (hspec.1 hxYn).2 (mem_iUnion.2 ⟨i', hxi'⟩)
        · simp only [pref', Fin.snoc_castSucc]
          exact s.2.2.1 (fun h ↦ hij' (congrArg Fin.castSucc h)),
      fun j ↦ Fin.lastCases (by simpa [pref'] using hYn_base)
        (fun j' ↦ by simpa [pref'] using s.2.2.2.1 j') j,
      htail'⟩, fun j ↦ by simp [pref']⟩
  let recState : ∀ n, { pref : Fin n → Set α // Inv n pref } :=
    Nat.rec init (fun n s ↦ (step n s).1)
  let Y : ℕ → Set α := fun n ↦ (recState (n + 1)).1 (Fin.last n)
  have hY_agree : ∀ {m n : ℕ} (h : n < m), (recState m).1 ⟨n, h⟩ = Y n := by
    intro m; induction m with
    | zero => intro n h; exact (Nat.not_lt_zero n h).elim
    | succ m ih =>
      intro n h
      exact (Nat.lt_succ_iff_lt_or_eq.1 h).elim
        (fun hlt ↦ ((step m (recState m)).2 ⟨n, hlt⟩).trans (ih hlt))
        (fun hEq ↦ by subst hEq; rfl)
  have hY_disj : Pairwise (Disjoint on Y) := fun m n hmn ↦ by
    change Disjoint (Y m) (Y n)
    rw [← hY_agree (Nat.lt_succ_of_le (le_max_left m n)),
      ← hY_agree (Nat.lt_succ_of_le (le_max_right m n))]
    exact (recState (max m n + 1)).2.2.1 (fun h ↦ hmn (congrArg Fin.val h))
  have htail_contract : ∀ n, (M ／ P n).IsBase (B₁ \ ⋃ j < n, Y j) := fun n ↦ by
    have hU : (⋃ j : Fin n, (recState n).1 j) = ⋃ j < n, Y j := by
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hY_agree j.2 ▸ hj⟩,
        fun ⟨j, hjn, hj⟩ ↦ ⟨⟨j, hjn⟩, (hY_agree hjn).symm ▸ hj⟩⟩
    rw [← hU]; exact (recState n).2.2.2.2
  have hY_union : (⋃ n, Y n) = B₁ := by
    refine subset_antisymm (iUnion_subset fun n ↦ (recState (n + 1)).2.1 (Fin.last n))
      fun e heB₁ ↦ ?_
    by_cases heB₀ : e ∈ B₀
    · rw [← hX_union] at heB₀; obtain ⟨m, hem⟩ := mem_iUnion.1 heB₀
      by_contra hnot
      exact ((htail_contract (m + 1)).subset_ground ⟨heB₁, fun h ↦ by
          obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 h; exact hnot (mem_iUnion.2 ⟨j, hj⟩)⟩).2
        (mem_iUnion₂.2 ⟨m, Nat.lt_succ_self m, hem⟩)
    · have hC := hB₀.fundCircuit_isCircuit (hB₁.subset_ground heB₁) heB₀
      let F : Set α := M.fundCircuit e B₀ \ {e}
      have hF_fin : F.Finite := hC.finite.subset sdiff_subset
      have hidx : ∀ x : α, x ∈ B₀ → ∃ k, x ∈ X k := fun x hx ↦ mem_iUnion.1 (hX_union.symm ▸ hx)
      let idx : α → ℕ := fun x ↦ if hx : x ∈ B₀ then Classical.choose (hidx x hx) else 0
      let i : ℕ := hF_fin.toFinset.sup idx + 1
      have hF_sub_P : F ⊆ P i := fun x hxF ↦ by
        have hxB₀ : x ∈ B₀ := (M.fundCircuit_subset_insert e B₀ hxF.1).resolve_left hxF.2
        have hxX : x ∈ X (idx x) := by simpa [idx, hxB₀] using Classical.choose_spec (hidx x hxB₀)
        exact mem_iUnion₂.2 ⟨idx x, Nat.lt_succ_of_le
          (Finset.le_sup (f := idx) (hF_fin.mem_toFinset.2 hxF)), hxX⟩
      by_contra hnot
      have hbase_M := ((hP_ind i).contract_isBase_iff.1 (htail_contract i)).1
      exact hC.dep.not_indep (hbase_M.indep.subset fun x hxC ↦ by
        by_cases hxe : x = e
        · subst hxe; exact Or.inl ⟨heB₁, fun h ↦ by
            obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 h; exact hnot (mem_iUnion.2 ⟨j, hj⟩)⟩
        · exact Or.inr (hF_sub_P ⟨hxC, hxe⟩))
  refine ⟨Y, hY_disj, hY_union, fun n ↦ (recState (n + 1)).2.2.2.1 (Fin.last n), fun n ↦ ?_⟩
  have hbase_M := ((hP_ind n).contract_isBase_iff.1 (htail_contract n)).1
  have hX_part : B₀ \ ⋃ j ≥ n, X j = P n := by
    rw [← hX_union]; ext x; simp only [P, mem_sdiff, mem_iUnion]
    exact ⟨fun ⟨⟨j, hxj⟩, hnot⟩ ↦ ⟨j, lt_of_not_ge fun hge ↦ hnot ⟨j, hge, hxj⟩, hxj⟩,
      fun ⟨j, hjn, hxj⟩ ↦ ⟨⟨j, hxj⟩, fun ⟨k, hkn, hxk⟩ ↦
        disjoint_left.1 (hX_disj (ne_of_lt (hjn.trans_le hkn))) hxj hxk⟩⟩
  have hY_part : B₁ \ ⋃ j < n, Y j = ⋃ j ≥ n, Y j := by
    rw [← hY_union]; ext x; simp only [mem_sdiff, mem_iUnion]
    exact ⟨fun ⟨⟨j, hxj⟩, hnot⟩ ↦ ⟨j, le_of_not_gt fun hlt ↦ hnot ⟨j, hlt, hxj⟩, hxj⟩,
      fun ⟨j, hjn, hxj⟩ ↦ ⟨⟨j, hxj⟩, fun ⟨k, hkn, hxk⟩ ↦
        disjoint_left.1 (hY_disj (ne_of_gt (hkn.trans_le hjn))) hxj hxk⟩⟩
  rwa [union_comm, ← hX_part, hY_part] at hbase_M


/-- **Countable-Cardinal Sequential Partition Base Exchange**: for any two bases `B₀, B₁` of
a finitary matroid `M`, any cardinal `κ ≤ ℵ₀`, and a partition `B₀ = ⋃ i : Set.Iio κ.ord, X i`
into finite pieces, there exists a partition `B₁ = ⋃ i : Set.Iio κ.ord, Y i` such that
`(B₀ \ X i) ∪ Y i` and `(B₀ \ ⋃ j ≥ i, X j) ∪ ⋃ j ≥ i, Y j` are bases of `M` for every
`i : Set.Iio κ.ord`. -/
theorem exists_partition_exchange_le_aleph0 {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {κ : Cardinal.{u}} (hκ : κ ≤ Cardinal.aleph0) {X : Set.Iio κ.ord → Set α}
    (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite) :
    ∃ Y : Set.Iio κ.ord → Set α,
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
      (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X j) ∪ ⋃ j ≥ i, Y j)) := by
  classical
  rcases lt_or_eq_of_le hκ with hκ_fin | rfl
  · by_cases hκ0 : κ = 0
    · subst hκ0
      have hno : ∀ i : Set.Iio (0 : Cardinal.{u}).ord, False := fun i ↦
        not_lt_zero (a := i.1) (by simpa [Cardinal.ord_zero] using i.2)
      have hB₀_empty : B₀ = ∅ := by
        rw [← hX_union]; ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        exact fun i _ ↦ hno i
      have hB₁_empty := eq_empty_of_isBase_empty (hB₀_empty ▸ hB₀) hB₁
      exact ⟨fun _ ↦ ∅, fun i ↦ (hno i).elim, by rw [hB₁_empty]; simp,
        fun i ↦ (hno i).elim, fun i ↦ (hno i).elim⟩
    · obtain ⟨n, hn⟩ :=
        Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Cardinal.toNat_pos.2 ⟨hκ0, hκ_fin⟩))
      have hord_eq : κ.ord = ((n + 1 : ℕ) : Ordinal.{u}) := by
        rw [← Cardinal.ord_natCast, ← Nat.succ_eq_add_one, ← hn,
          Cardinal.cast_toNat_of_lt_aleph0 hκ_fin]
      let e := (finOrderIsoIio (n + 1)).trans
        (Set.orderIsoOfEq (Set.Iio ((n + 1 : ℕ) : Ordinal.{u})) (Set.Iio κ.ord) (by rw [hord_eq]))
      have hX'_U : (⋃ k : Fin (n + 1), X (e k)) = B₀ := by
        rw [← hX_union, e.surjective.iUnion_comp X]
      obtain ⟨Y', hY'_disj, hY'_U, hY'_single, hY'_pref⟩ := exists_partition_exchange_fin hB₀ hB₁
        (fun _ _ hab ↦ hX_disj (fun h ↦ hab (e.injective h))) hX'_U ⟨0, fun k _ ↦ hX_fin (e k)⟩
      let Y : Set.Iio κ.ord → Set α := fun i ↦ Y' (e.symm i)
      refine ⟨Y, fun _ _ hab ↦ hY'_disj (fun h ↦ hab (e.symm.injective h)),
        by rw [← hY'_U]; exact e.symm.surjective.iUnion_comp Y',
        fun i ↦ by simpa [Y] using hY'_single (e.symm i), fun i ↦ ?_⟩
      have hX_part : B₀ \ ⋃ j ≥ i, X j = ⋃ k < e.symm i, X (e k) := by
        rw [← hX_union]; ext x; simp only [mem_sdiff, mem_iUnion]
        exact ⟨fun ⟨⟨j, hxj⟩, hnot⟩ ↦ ⟨e.symm j,
            lt_of_not_ge fun hge ↦ hnot ⟨j, e.symm.le_iff_le.1 hge, hxj⟩, by simpa using hxj⟩,
          fun ⟨k, hk, hxk⟩ ↦ ⟨⟨e k, hxk⟩, fun ⟨j, hji, hxj⟩ ↦
            disjoint_left.1 (hX_disj (ne_of_lt ((e.lt_iff_lt.2 hk).trans_eq
              (e.apply_symm_apply i) |>.trans_le hji))) hxk hxj⟩⟩
      rw [hX_part, iUnion_orderIso_ge e Y i]; simpa [Y] using hY'_pref (e.symm i)
  · let e := natOrderIsoIioOmega0.trans
      (Set.orderIsoOfEq (Set.Iio Ordinal.omega0.{u}) (Set.Iio (Cardinal.aleph0.{u}).ord)
        (by rw [Cardinal.ord_aleph0]))
    have hX'_U : (⋃ n : ℕ, X (e n)) = B₀ := by rw [← hX_union, e.surjective.iUnion_comp X]
    obtain ⟨Y', hY'_disj, hY'_U, hY'_single, hY'_tail⟩ := exists_partition_exchange_nat hB₀ hB₁
      (fun _ _ hab ↦ hX_disj (fun h ↦ hab (e.injective h))) hX'_U (fun n ↦ hX_fin (e n))
    let Y : Set.Iio (Cardinal.aleph0.{u}).ord → Set α := fun i ↦ Y' (e.symm i)
    refine ⟨Y, fun _ _ hab ↦ hY'_disj (fun h ↦ hab (e.symm.injective h)),
      by rw [← hY'_U]; exact e.symm.surjective.iUnion_comp Y',
      fun i ↦ by simpa [Y] using hY'_single (e.symm i), fun i ↦ ?_⟩
    rw [iUnion_orderIso_ge e X i, iUnion_orderIso_ge e Y i]; simpa [Y] using hY'_tail (e.symm i)

end CountablePartitionExchange

end Papers.arxiv_2204_09326
