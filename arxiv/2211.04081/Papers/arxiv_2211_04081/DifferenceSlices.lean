module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, Sayan Goswami, "A note on
   distinct differences in $t$-intersecting families", arXiv:2211.04081 (v1),
   https://arxiv.org/abs/2211.04081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.Wilson
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Difference Slices, Pairwise Disjoint Differences, and `t`-Star Reduction

Difference-slice decompositions and matching criteria for `t`-intersecting set families,
formalizing the introductory background theorems and Section 2 preliminaries of
Jagannath Bhanja and Sayan Goswami, *A note on distinct differences in $t$-intersecting families*
(`arXiv:2211.04081v1`).

## Main declarations

- `Papers.arxiv_2211_04081.card_le_choose_sub_of_sized_isTIntersecting_fin`,
  `Papers.arxiv_2211_04081.exists_threshold_card_le_choose_sub`,
  `Papers.arxiv_2211_04081.forall_fin_card_le_choose_sub_iff`: unconditional
  `(t + 1) * (k - t + 1)` upper bound, existential threshold form, and sharp Wilson-threshold
  equivalence for `t`-intersecting Erdős–Ko–Rado families on `Fin n`.
- `Papers.arxiv_2211_04081.empty_mem_diffs_self_iff`,
  `Papers.arxiv_2211_04081.card_le_card_diffs_fin`: membership of `∅` in `ℱ \\ ℱ` and the
  Marica–Schönheim lower bound `#ℱ ≤ #(ℱ \\ ℱ)` on `Fin n`.
- `Papers.arxiv_2211_04081.mem_diffs_slice_iff`,
  `Papers.arxiv_2211_04081.card_le_sub_of_mem_diffs_of_sized_isTIntersecting`,
  `Papers.arxiv_2211_04081.diffs_slice_eq_empty_of_gt`,
  `Papers.arxiv_2211_04081.card_diffs_eq_sum_slice_fin`,
  `Papers.arxiv_2211_04081.card_diffs_eq_sum_slice_of_sized_isTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_slice_zero_le`,
  `Papers.arxiv_2211_04081.card_diffs_slice_le_choose`: slice decomposition of `ℱ \\ ℱ`,
  support bound `ℓ ≤ k - t`, and universal bounds on `0`-slices and `ℓ`-slices.
- `Papers.arxiv_2211_04081.isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice`,
  `Papers.arxiv_2211_04081.isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice`,
  `Papers.arxiv_2211_04081.exists_pairwiseDisjoint_diffs_slice_witness`: sharpened `k + 3`
  matching criterion, the `k + t + 2` pairwise-disjoint `(k - t)`-difference criterion forcing a
  `k`-uniform `t`-intersecting family to be a `t`-star, and its non-degenerate witness at
  `(n, k, t) = (6, 2, 1)`.
- `Papers.arxiv_2211_04081.diffs_slice_subset_powersetCard_sdiff_of_subset`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_isTriviallyTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_trivialIntersectingStar_eq_sum_choose_iff`,
  `Papers.arxiv_2211_04081.exists_trivialIntersectingStar_card_diffs_lt_sum_choose`: `t`-star
  difference upper bound, exact `2 * k - t ≤ n` equality criterion for the full `t`-star, and
  `Fin 4` boundary counterexample when `2 * k - t > n`.
- `Papers.arxiv_2211_04081.forall_card_diffs_le_sum_choose_iff_not_isTriviallyTIntersecting`,
  `Papers.arxiv_2211_04081.forall_card_diffs_le_sum_choose_iff`: equivalences reducing the
  distinct-difference upper bound across all `k`-uniform `t`-intersecting families on `Fin n` to
  non-`t`-stars and to families whose `(k - t)`-slice contains fewer than `k + t + 2` pairwise
  disjoint members.

## Source correspondence

From `main.tex` (`arXiv:2211.04081v1`):
- :
  `Papers.arxiv_2211_04081.card_le_choose_sub_of_sized_isTIntersecting_fin`,
  `Papers.arxiv_2211_04081.exists_threshold_card_le_choose_sub`,
  `Papers.arxiv_2211_04081.forall_fin_card_le_choose_sub_iff`.
- : `Papers.arxiv_2211_04081.empty_mem_diffs_self_iff`,
  `Papers.arxiv_2211_04081.card_le_card_diffs_fin`.
- : `Papers.arxiv_2211_04081.card_diffs_slice_zero_le`.
- :
  `Papers.arxiv_2211_04081.isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice`,
  `Papers.arxiv_2211_04081.isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice`,
  `Papers.arxiv_2211_04081.exists_pairwiseDisjoint_diffs_slice_witness`.
- :
  `Papers.arxiv_2211_04081.diffs_slice_subset_powersetCard_sdiff_of_subset`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_isTriviallyTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_trivialIntersectingStar_eq_sum_choose_iff`,
  `Papers.arxiv_2211_04081.exists_trivialIntersectingStar_card_diffs_lt_sum_choose`,
  `Papers.arxiv_2211_04081.forall_card_diffs_le_sum_choose_iff_not_isTriviallyTIntersecting`,
  `Papers.arxiv_2211_04081.forall_card_diffs_le_sum_choose_iff`.

## Formalization Notes

In the paragraph preceding Corollary 1 (`main.tex` lines 137–138, `arXiv:2211.04081v1`),
`|\mathcal{D}(\mathcal{F})| \le \sum_{\ell=0}^{k-t} |\mathcal{D}^{(\ell)}(\mathcal{F})|` is a
typographical slip for `|\mathcal{D}(\mathcal{F})| \le \sum_{\ell=0}^{k-t} \binom{n - t}{\ell}`,
and equality for the full `t`-star holds if and only if `2 * k - t ≤ n` (witnessed strictly `<` at
`(n, k, t) = (4, 3, 1)` by
`Papers.arxiv_2211_04081.exists_trivialIntersectingStar_card_diffs_lt_sum_choose`).
-/

public section

namespace Papers.arxiv_2211_04081

open Finset
open scoped Finset FinsetFamily

/-! ### 1. Introductory Erdős–Ko–Rado and Marica–Schönheim results -/

section IntroBackground

/-- Upper bound of the `t`-intersecting Erdős–Ko–Rado theorem on `Fin n` at Wilson's threshold:
whenever `(t + 1) * (k - t + 1) ≤ n`, every `k`-sized `t`-intersecting family `ℱ` on `Fin n`
satisfies `#ℱ ≤ (n - t).choose (k - t)`. -/
theorem card_le_choose_sub_of_sized_isTIntersecting_fin {n k t : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hn : (t + 1) * (k - t + 1) ≤ n)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    #ℱ ≤ (n - t).choose (k - t) := by
  by_cases htk : t ≤ k
  · simpa using card_le_choose_sub_of_sized_isTIntersecting (α := Fin n) htk
      (by simpa using hn) hsz hint
  · have hempty : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun F hF ↦ by
      have hFk : #F = k := hsz hF
      have hFF : t ≤ #(F ∩ F) := Set.isTIntersecting_iff.mp hint hF hF
      rw [inter_self] at hFF
      omega
    simp [hempty]

/-- Existential threshold form of the `t`-intersecting Erdős–Ko–Rado theorem on `Fin n`: for all
`k` and `t`, there exists `n₀` such that whenever `n₀ ≤ n`, every `k`-sized `t`-intersecting
family `ℱ` on `Fin n` satisfies `#ℱ ≤ (n - t).choose (k - t)`. -/
theorem exists_threshold_card_le_choose_sub (k t : ℕ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
      #ℱ ≤ (n - t).choose (k - t) :=
  ⟨(t + 1) * (k - t + 1), fun _n hn _ℱ hsz hint ↦
    card_le_choose_sub_of_sized_isTIntersecting_fin hn hsz hint⟩

/-- Exact Wilson threshold characterization on `Fin n`: for `t < k < n`, every `k`-sized
`t`-intersecting family `ℱ` on `Fin n` satisfies `#ℱ ≤ (n - t).choose (k - t)` if and only if
`(t + 1) * (k - t + 1) ≤ n`. -/
theorem forall_fin_card_le_choose_sub_iff {n k t : ℕ} (htk : t < k) (hkn : k < n) :
    (∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t → #ℱ ≤ (n - t).choose (k - t)) ↔
    (t + 1) * (k - t + 1) ≤ n := by
  simpa using forall_card_le_choose_sub_iff (α := Fin n) htk (by simpa using hkn)

/-- The empty set belongs to the difference family `ℱ \\ ℱ` if and only if `ℱ` is nonempty. -/
theorem empty_mem_diffs_self_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    ∅ ∈ ℱ \\ ℱ ↔ ℱ.Nonempty := by
  refine ⟨fun h ↦ (diffs_nonempty.mp ⟨∅, h⟩).1, fun ⟨F, hF⟩ ↦ ?_⟩
  simpa using sdiff_mem_diffs hF hF

/-- Marica–Schönheim theorem on `Fin n`: every family `ℱ` of subsets of `Fin n` satisfies
`#ℱ ≤ #(ℱ \\ ℱ)`. -/
theorem card_le_card_diffs_fin {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    #ℱ ≤ #(ℱ \\ ℱ) :=
  card_le_card_diffs ℱ

end IntroBackground

/-! ### 2. Difference slices and cardinality decomposition -/

section DifferenceSliceDecomp

/-- Membership in the `ℓ`-th difference slice `(ℱ \\ ℱ) # ℓ`: `D` has cardinality `ℓ` and equals
`F \ G` for some `F, G ∈ ℱ`. -/
theorem mem_diffs_slice_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {ℓ : ℕ}
    {D : Finset α} :
    D ∈ (ℱ \\ ℱ) # ℓ ↔ #D = ℓ ∧ ∃ F ∈ ℱ, ∃ G ∈ ℱ, F \ G = D := by
  rw [mem_slice, mem_diffs, and_comm]

/-- Every setwise difference `D ∈ ℱ \\ ℱ` of a `k`-sized `t`-intersecting family has cardinality
at most `k - t`. -/
theorem card_le_sub_of_mem_diffs_of_sized_isTIntersecting {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k t : ℕ} {D : Finset α} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) (hD : D ∈ ℱ \\ ℱ) :
    #D ≤ k - t := by
  obtain ⟨F, hF, G, hG, rfl⟩ := mem_diffs.mp hD
  have hsum := card_sdiff_add_card_inter F G
  have hFk : #F = k := hsz hF
  have hFG : t ≤ #(F ∩ G) := Set.isTIntersecting_iff.mp hint hF hG
  omega

/-- For a `k`-sized `t`-intersecting family `ℱ`, every difference slice `(ℱ \\ ℱ) # ℓ` with
`k - t < ℓ` is empty. -/
theorem diffs_slice_eq_empty_of_gt {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {k t ℓ : ℕ} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) (hℓ : k - t < ℓ) :
    (ℱ \\ ℱ) # ℓ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun D hD ↦ ?_
  have hmem := mem_slice.mp hD
  have hle := card_le_sub_of_mem_diffs_of_sized_isTIntersecting hsz hint hmem.1
  omega

/-- Slice decomposition of `#(ℱ \\ ℱ)` for an arbitrary family `ℱ` of subsets of `Fin n`. -/
theorem card_diffs_eq_sum_slice_fin {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    #(ℱ \\ ℱ) = ∑ ℓ ∈ range (n + 1), #((ℱ \\ ℱ) # ℓ) := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (n + 1)) fun D _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using D.card_le_univ))]
  rfl

/-- Slice decomposition of `#(ℱ \\ ℱ)` over `0 ≤ ℓ ≤ k - t` for a `k`-sized `t`-intersecting
family `ℱ`. -/
theorem card_diffs_eq_sum_slice_of_sized_isTIntersecting {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k t : ℕ} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #(ℱ \\ ℱ) = ∑ ℓ ∈ range (k - t + 1), #((ℱ \\ ℱ) # ℓ) := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k - t + 1)) fun D hD ↦
    mem_range.mpr (Nat.lt_succ_of_le
      (card_le_sub_of_mem_diffs_of_sized_isTIntersecting hsz hint hD))]
  rfl

/-- The `0`-slice `(ℱ \\ ℱ) # 0` has cardinality at most `m.choose 0 = 1`. -/
theorem card_diffs_slice_zero_le {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (m : ℕ) :
    #((ℱ \\ ℱ) # 0) ≤ m.choose 0 := by
  rw [Nat.choose_zero_right]
  refine (card_le_card (t := ({∅} : Finset (Finset α))) fun D hD ↦ ?_).trans_eq (card_singleton ∅)
  exact mem_singleton.mpr (card_eq_zero.mp (mem_slice.mp hD).2)

/-- Every `ℓ`-th difference slice `(ℱ \\ ℱ) # ℓ` on a finite type `α` has cardinality at most
`(Fintype.card α).choose ℓ`. -/
theorem card_diffs_slice_le_choose {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) (ℓ : ℕ) :
    #((ℱ \\ ℱ) # ℓ) ≤ (Fintype.card α).choose ℓ := by
  refine (card_le_card (t := (univ : Finset α).powersetCard ℓ) fun D hD ↦ ?_).trans_eq
    (by simp)
  exact mem_powersetCard.mpr ⟨subset_univ D, (mem_slice.mp hD).2⟩

end DifferenceSliceDecomp

/-! ### 3. Pairwise disjoint `(k - t)`-differences force a `t`-star -/

section DisjointDiffsStar

private lemma exists_witness_inter_of_mem_diffs_slice {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k t : ℕ} {D : Finset α} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) (htk : t ≤ k)
    (hD : D ∈ (ℱ \\ ℱ) # (k - t)) :
    ∃ X : Finset α, #X = t ∧ Disjoint D X ∧ D ∪ X ∈ ℱ := by
  obtain ⟨hDcard, F, hF, G, hG, rfl⟩ := mem_diffs_slice_iff.mp hD
  refine ⟨F ∩ G, ?_, disjoint_sdiff_inter F G, by rwa [sdiff_union_inter]⟩
  have hsum := card_sdiff_add_card_inter F G
  have hFk : #F = k := hsz hF
  have hFG : t ≤ #(F ∩ G) := Set.isTIntersecting_iff.mp hint hF hG
  omega

private lemma card_filter_not_disjoint_le_card {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (hdisj : (𝒜 : Set (Finset α)).PairwiseDisjoint id) (X : Finset α) :
    #({D ∈ 𝒜 | ¬ Disjoint X D}) ≤ #X := by
  set ℬ := {D ∈ 𝒜 | ¬ Disjoint X D}
  have hsub : ℬ.biUnion (fun D ↦ X ∩ D) ⊆ X :=
    biUnion_subset.mpr fun _ _ ↦ inter_subset_left
  have hbi : #(ℬ.biUnion (fun D ↦ X ∩ D)) = ∑ D ∈ ℬ, #(X ∩ D) :=
    card_biUnion fun D₁ hD₁ D₂ hD₂ hne ↦
      (hdisj (mem_filter.mp hD₁).1 (mem_filter.mp hD₂).1 hne).mono
        inter_subset_right inter_subset_right
  have hge : #ℬ ≤ ∑ D ∈ ℬ, #(X ∩ D) := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun D hD ↦
      Nat.succ_le_of_lt (card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hD).2))
  exact (hge.trans_eq hbi.symm).trans (card_le_card hsub)

/-- Sharpened `t`-star criterion: if `ℱ` is a `k`-sized `t`-intersecting family and
`(ℱ \\ ℱ) # (k - t)` has matching number at least `k + 3`, then `ℱ` is a `t`-star
(`Set.IsTriviallyTIntersecting t`). -/
theorem isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k t : ℕ} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hm : k + 3 ≤ setMatchingNum ((ℱ \\ ℱ) # (k - t))) :
    (ℱ : Set (Finset α)).IsTriviallyTIntersecting t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Set.isTriviallyTIntersecting_iff.mpr ⟨∅, card_empty, fun _ _ ↦ empty_subset _⟩
  obtain ⟨ℳ₀, hℳ₀, hℳ₀card⟩ := exists_isSetMatching_card_eq_setMatchingNum ((ℱ \\ ℱ) # (k - t))
  obtain ⟨ℳ, hℳsub₀, hℳcard⟩ := exists_subset_card_eq (s := ℳ₀) (by omega : k + 3 ≤ #ℳ₀)
  have hℳ : IsSetMatching ℳ ((ℱ \\ ℱ) # (k - t)) := hℳ₀.subset hℳsub₀
  obtain ⟨hℳslice, hℳdisj⟩ := isSetMatching_iff.mp hℳ
  have htk : t < k := by
    by_contra! hle
    have hk0 : k - t = 0 := Nat.sub_eq_zero_of_le hle
    have h1 : #ℳ ≤ 1 := (card_le_card hℳslice).trans
      (hk0 ▸ card_diffs_slice_zero_le ℱ 0)
    omega
  have hex (D : Finset α) (hD : D ∈ ℳ) :
      ∃ X : Finset α, #X = t ∧ Disjoint D X ∧ D ∪ X ∈ ℱ :=
    exists_witness_inter_of_mem_diffs_slice hsz hint htk.le (hℳslice hD)
  let X : Finset α → Finset α := fun D ↦ if hD : D ∈ ℳ then (hex D hD).choose else ∅
  have hX_spec {D : Finset α} (hD : D ∈ ℳ) :
      #(X D) = t ∧ Disjoint D (X D) ∧ D ∪ X D ∈ ℱ := by
    simpa only [X, hD, ↓reduceDIte] using (hex D hD).choose_spec
  obtain ⟨D₀, hD₀⟩ := card_pos.mp (by omega : 0 < #ℳ)
  set ℳ' := ℳ.erase D₀
  have hℳ'card : #ℳ' = k + 2 := by rw [card_erase_of_mem hD₀, hℳcard]; omega
  have hℳ'sub : ℳ' ⊆ ℳ := erase_subset D₀ ℳ
  have hℳ'disj : (ℳ' : Set (Finset α)).PairwiseDisjoint id :=
    fun A hA B hB hne ↦ hℳdisj A (hℳ'sub hA) B (hℳ'sub hB) hne
  set 𝒞 := {D ∈ ℳ' | Disjoint (X D₀) D}
  have h𝒞card : k - t + 2 ≤ #𝒞 := by
    have hpart : #𝒞 + #({D ∈ ℳ' | ¬ Disjoint (X D₀) D}) = #ℳ' :=
      card_filter_add_card_filter_not (s := ℳ') (fun D ↦ Disjoint (X D₀) D)
    have hbad := card_filter_not_disjoint_le_card hℳ'disj (X D₀)
    have hX₀t : #(X D₀) = t := (hX_spec hD₀).1
    have hk : k - t + t = k := Nat.sub_add_cancel htk.le
    omega
  have hdisj_base {D : Finset α} (hD : D ∈ 𝒞) : Disjoint (D₀ ∪ X D₀) D := by
    have hD' : D ∈ ℳ' := (mem_filter.mp hD).1
    have hne : D₀ ≠ D := by rintro rfl; exact notMem_erase D₀ ℳ hD'
    exact disjoint_union_left.mpr ⟨hℳdisj D₀ hD₀ D (hℳ'sub hD') hne, (mem_filter.mp hD).2⟩
  have hX_sub {D : Finset α} (hD : D ∈ 𝒞) : X D ⊆ D₀ ∪ X D₀ := by
    have hDM : D ∈ ℳ := hℳ'sub (mem_filter.mp hD).1
    have hinter : (D₀ ∪ X D₀) ∩ (D ∪ X D) = (D₀ ∪ X D₀) ∩ X D := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp (hdisj_base hD), empty_union]
    have hge : t ≤ #((D₀ ∪ X D₀) ∩ X D) := by
      rw [← hinter]
      exact Set.isTIntersecting_iff.mp hint (hX_spec hD₀).2.2 (hX_spec hDM).2.2
    have heq := eq_of_subset_of_card_le (inter_subset_right : (D₀ ∪ X D₀) ∩ X D ⊆ X D)
      (by rw [(hX_spec hDM).1]; exact hge)
    exact heq ▸ inter_subset_left
  have hXD_disj {D₁ D₂ : Finset α} (h₁ : D₁ ∈ 𝒞) (h₂ : D₂ ∈ 𝒞) : Disjoint (X D₁) D₂ :=
    (hdisj_base h₂).mono_left (hX_sub h₁)
  obtain ⟨D₁, hD₁⟩ := card_pos.mp (by omega : 0 < #𝒞)
  have hD₁M : D₁ ∈ ℳ := hℳ'sub (mem_filter.mp hD₁).1
  have hX_eq {D : Finset α} (hD : D ∈ 𝒞) : X D = X D₁ := by
    by_cases hEq : D = D₁
    · rw [hEq]
    · have hDM : D ∈ ℳ := hℳ'sub (mem_filter.mp hD).1
      have hinter : (D₁ ∪ X D₁) ∩ (D ∪ X D) = X D₁ ∩ X D := by
        have hdd : Disjoint D₁ D := hℳdisj D₁ hD₁M D hDM (Ne.symm hEq)
        have h1 : (D₁ ∪ X D₁) ∩ D = ∅ :=
          disjoint_iff_inter_eq_empty.mp (disjoint_union_left.mpr ⟨hdd, hXD_disj hD₁ hD⟩)
        have h2 : D₁ ∩ X D = ∅ := disjoint_iff_inter_eq_empty.mp (hXD_disj hD hD₁).symm
        rw [inter_union_distrib_left, h1, empty_union, union_inter_distrib_right, h2, empty_union]
      have hge : t ≤ #(X D₁ ∩ X D) := by
        rw [← hinter]
        exact Set.isTIntersecting_iff.mp hint (hX_spec hD₁M).2.2 (hX_spec hDM).2.2
      exact (eq_of_subset_of_card_le inter_subset_right
          (by rw [(hX_spec hDM).1]; exact hge)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [(hX_spec hD₁M).1]; exact hge))
  refine Set.isTriviallyTIntersecting_iff.mpr ⟨X D₁, (hX_spec hD₁M).1, fun F hF ↦ ?_⟩
  by_contra hnot
  set r := #(F ∩ X D₁)
  have hr_lt : r < t := by
    refine lt_of_le_of_ne ((card_le_card inter_subset_right).trans_eq (hX_spec hD₁M).1) fun hEq ↦ ?_
    have heq := eq_of_subset_of_card_le (inter_subset_right : F ∩ X D₁ ⊆ X D₁)
      (by rw [(hX_spec hD₁M).1]; exact hEq.symm.le)
    exact hnot (heq ▸ inter_subset_left)
  have hFD_ge {D : Finset α} (hD : D ∈ 𝒞) : t - r ≤ #(F ∩ D) := by
    have hDM : D ∈ ℳ := hℳ'sub (mem_filter.mp hD).1
    have hmemF : D ∪ X D₁ ∈ ℱ := hX_eq hD ▸ (hX_spec hDM).2.2
    have hge : t ≤ #(F ∩ (D ∪ X D₁)) := Set.isTIntersecting_iff.mp hint hF hmemF
    have hle : #(F ∩ (D ∪ X D₁)) ≤ #(F ∩ D) + r := by
      rw [inter_union_distrib_left]
      exact card_union_le (F ∩ D) (F ∩ X D₁)
    omega
  have hbi_sub : 𝒞.biUnion (fun D ↦ F ∩ D) ⊆ F \ X D₁ := by
    refine biUnion_subset.mpr fun D hD x hx ↦ mem_sdiff.mpr ⟨(mem_inter.mp hx).1, fun hxX ↦ ?_⟩
    exact disjoint_left.mp (hXD_disj hD₁ hD) hxX (mem_inter.mp hx).2
  have hbi_card : #(𝒞.biUnion (fun D ↦ F ∩ D)) = ∑ D ∈ 𝒞, #(F ∩ D) :=
    card_biUnion fun A hA B hB hne ↦
      (hℳ'disj (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne).mono
        inter_subset_right inter_subset_right
  have hsum_ge : #𝒞 * (t - r) ≤ ∑ D ∈ 𝒞, #(F ∩ D) := by
    simpa only [sum_const, smul_eq_mul] using sum_le_sum fun D hD ↦ hFD_ge hD
  have hsdiff_card : #(F \ X D₁) = k - r := by
    have h1 := card_sdiff_add_card_inter F (X D₁)
    have hFk : #F = k := hsz hF
    omega
  have htot : #𝒞 * (t - r) ≤ k - r :=
    (hsum_ge.trans_eq hbi_card.symm).trans ((card_le_card hbi_sub).trans_eq hsdiff_card)
  have hmul_gt : k - r < #𝒞 * (t - r) := by
    have htr : 1 ≤ t - r := by omega
    calc k - r = (k - t) + (t - r) := by omega
      _ < (k - t + 1) * (t - r) + (t - r) := by nlinarith
      _ = (k - t + 2) * (t - r) := by ring
      _ ≤ #𝒞 * (t - r) := Nat.mul_le_mul_right (t - r) h𝒞card
  omega

/-- If `ℱ` is a `k`-sized `t`-intersecting family on `Fin n` and `(ℱ \\ ℱ) # (k - t)` contains a
pairwise-disjoint subcollection `𝒟` of cardinality `k + t + 2`, then `ℱ` is a `t`-star
(`Set.IsTriviallyTIntersecting t`). -/
theorem isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice {n k t : ℕ}
    {ℱ 𝒟 : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (h𝒟sub : 𝒟 ⊆ (ℱ \\ ℱ) # (k - t))
    (h𝒟disj : (𝒟 : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h𝒟card : #𝒟 = k + t + 2) :
    (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Set.isTriviallyTIntersecting_iff.mpr ⟨∅, card_empty, fun _ _ ↦ empty_subset _⟩
  · refine isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice hsz hint ?_
    have hle : #𝒟 ≤ setMatchingNum ((ℱ \\ ℱ) # (k - t)) :=
      le_setMatchingNum_of_isSetMatching ⟨h𝒟sub, h𝒟disj⟩
    omega

/-- Non-degenerate joint-hypothesis witness for
`isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice` at `(n, k, t) = (6, 2, 1)`: the full
`1`-star `trivialIntersectingStar {0} 2` on `Fin 6` is nonempty, `2`-sized, `1`-intersecting, and
its `(2 - 1)`-difference slice contains `2 + 1 + 2 = 5` pairwise disjoint sets (and is a
`1`-star). -/
theorem exists_pairwiseDisjoint_diffs_slice_witness :
    ∃ ℱ 𝒟 : Finset (Finset (Fin 6)),
      ℱ.Nonempty ∧
      (ℱ : Set (Finset (Fin 6))).Sized 2 ∧
      (ℱ : Set (Finset (Fin 6))).IsTIntersecting 1 ∧
      𝒟 ⊆ (ℱ \\ ℱ) # (2 - 1) ∧
      (𝒟 : Set (Finset (Fin 6))).PairwiseDisjoint id ∧
      #𝒟 = 2 + 1 + 2 ∧
      (ℱ : Set (Finset (Fin 6))).IsTriviallyTIntersecting 1 := by
  let ℱ : Finset (Finset (Fin 6)) := trivialIntersectingStar ({0} : Finset (Fin 6)) 2
  let 𝒟 : Finset (Finset (Fin 6)) := ((univ : Finset (Fin 6)).erase 0).powersetCard 1
  have hne : ℱ.Nonempty := ⟨{0, 1}, mem_trivialIntersectingStar.mpr ⟨by decide, by decide⟩⟩
  have hsz : (ℱ : Set (Finset (Fin 6))).Sized 2 :=
    sized_trivialIntersectingStar ({0} : Finset (Fin 6)) 2
  have htriv : (ℱ : Set (Finset (Fin 6))).IsTriviallyTIntersecting 1 :=
    isTriviallyTIntersecting_trivialIntersectingStar (card_singleton (0 : Fin 6)) 2
  have hint : (ℱ : Set (Finset (Fin 6))).IsTIntersecting 1 := htriv.isTIntersecting
  have h𝒟sub : 𝒟 ⊆ (ℱ \\ ℱ) # (2 - 1) := by
    intro D hD
    obtain ⟨hDsub, hDcard⟩ := mem_powersetCard.mp hD
    obtain ⟨a, rfl⟩ := card_eq_one.mp hDcard
    have ha0 : a ≠ 0 := (mem_erase.mp (hDsub (mem_singleton_self a))).1
    let b : Fin 6 := if a = 1 then 2 else 1
    have hb0 : b ≠ 0 := by
      dsimp only [b]
      split_ifs <;> decide
    have hba : a ≠ b := by
      dsimp only [b]
      split_ifs with ha1
      · subst ha1; decide
      · exact ha1
    have hF : ({0, a} : Finset (Fin 6)) ∈ ℱ :=
      mem_trivialIntersectingStar.mpr
        ⟨card_pair ha0.symm, singleton_subset_iff.mpr (mem_insert_self 0 {a})⟩
    have hG : ({0, b} : Finset (Fin 6)) ∈ ℱ :=
      mem_trivialIntersectingStar.mpr
        ⟨card_pair hb0.symm, singleton_subset_iff.mpr (mem_insert_self 0 {b})⟩
    have hFG : ({0, a} : Finset (Fin 6)) \ ({0, b} : Finset (Fin 6)) = {a} := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inl rfl))
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun h ↦ h.elim ha0 hba⟩
    exact mem_diffs_slice_iff.mpr ⟨card_singleton a, {0, a}, hF, {0, b}, hG, hFG⟩
  have h𝒟disj : (𝒟 : Set (Finset (Fin 6))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
    obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hB).2
    exact disjoint_singleton.mpr fun hab ↦ hAB (congrArg singleton hab)
  have h𝒟card : #𝒟 = 2 + 1 + 2 := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ (0 : Fin 6)), card_univ, Fintype.card_fin]
    rfl
  exact ⟨ℱ, 𝒟, hne, hsz, hint, h𝒟sub, h𝒟disj, h𝒟card,
    isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice hsz hint h𝒟sub h𝒟disj h𝒟card⟩

end DisjointDiffsStar

/-! ### 4. Difference bounds for `t`-stars, full `t`-stars, and matching reduction -/

section StarBoundsAndReduction

/-- If every member of a family `ℱ` on `α` contains `X`, then every `ℓ`-element difference in
`(ℱ \\ ℱ) # ℓ` is an `ℓ`-subset of `univ \ X`. -/
theorem diffs_slice_subset_powersetCard_sdiff_of_subset {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {X : Finset α} (hX : ∀ ⦃F⦄, F ∈ ℱ → X ⊆ F) (ℓ : ℕ) :
    (ℱ \\ ℱ) # ℓ ⊆ (univ \ X).powersetCard ℓ := by
  intro D hD
  obtain ⟨hDcard, F, hF, G, hG, rfl⟩ := mem_diffs_slice_iff.mp hD
  refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hDcard⟩
  rw [mem_sdiff] at hx ⊢
  exact ⟨mem_univ x, fun hxX ↦ hx.2 (hX hG hxX)⟩

/-- Every `k`-sized `t`-star `ℱ` on `α` satisfies
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ`. -/
theorem card_diffs_le_sum_choose_of_isTriviallyTIntersecting {α : Type*} [Fintype α]
    [DecidableEq α] {ℱ : Finset (Finset α)} {k t : ℕ}
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ := by
  rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz htriv.isTIntersecting]
  obtain ⟨X, hXcard, hXsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
  refine sum_le_sum fun ℓ _ ↦ ?_
  have hsub := card_le_card (diffs_slice_subset_powersetCard_sdiff_of_subset hXsub ℓ)
  rwa [card_powersetCard, card_sdiff_of_subset (subset_univ X), card_univ, hXcard] at hsub

/-- Exact characterization of when the full `t`-star `trivialIntersectingStar X k` (`#X = t`,
`t ≤ k ≤ Fintype.card α`) attains
`#(ℱ \\ ℱ) = ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ`:
equality holds if and only if `2 * k - t ≤ Fintype.card α`. -/
theorem card_diffs_trivialIntersectingStar_eq_sum_choose_iff {α : Type*} [Fintype α]
    [DecidableEq α] {X : Finset α} {k t : ℕ} (hX : #X = t) (htk : t ≤ k)
    (hkn : k ≤ Fintype.card α) :
    #(trivialIntersectingStar X k \\ trivialIntersectingStar X k) =
      ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ ↔
    2 * k - t ≤ Fintype.card α := by
  set ℱ := trivialIntersectingStar X k
  have hsz : (ℱ : Set (Finset α)).Sized k := sized_trivialIntersectingStar X k
  have htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t :=
    isTriviallyTIntersecting_trivialIntersectingStar hX k
  have hXsub : ∀ ⦃F⦄, F ∈ ℱ → X ⊆ F := fun _F hF ↦ (mem_trivialIntersectingStar.mp hF).2
  have hUcard : #(univ \ X) = Fintype.card α - t := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  have hslice_le (ℓ : ℕ) : #((ℱ \\ ℱ) # ℓ) ≤ (Fintype.card α - t).choose ℓ := by
    simpa [hUcard] using card_le_card (diffs_slice_subset_powersetCard_sdiff_of_subset hXsub ℓ)
  rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz htriv.isTIntersecting]
  refine ⟨fun heq ↦ ?_, fun h2k ↦ sum_congr rfl fun ℓ hℓ ↦ ?_⟩
  · by_contra! hlt
    have hpos : 0 < (Fintype.card α - t).choose (k - t) := Nat.choose_pos (by omega)
    have hempty : (ℱ \\ ℱ) # (k - t) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun D hD ↦ ?_
      obtain ⟨hDcard, F, hF, G, hG, rfl⟩ := mem_diffs_slice_iff.mp hD
      have hFX : #(F \ X) = k - t := by
        rw [card_sdiff_of_subset (hXsub hF), hsz hF, hX]
      have hGX : #(G \ X) = k - t := by
        rw [card_sdiff_of_subset (hXsub hG), hsz hG, hX]
      have hFG_eq : (F \ X) \ (G \ X) = F \ G := by
        ext x; rw [mem_sdiff, mem_sdiff, mem_sdiff, mem_sdiff]; tauto
      have hdisj : Disjoint (F \ X) (G \ X) := by
        have h1 := card_sdiff_add_card_inter (F \ X) (G \ X)
        rw [hFG_eq, hDcard, hFX] at h1
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have hunion : (F \ X) ∪ (G \ X) ⊆ univ \ X :=
        union_subset (sdiff_subset_sdiff (subset_univ F) Subset.rfl)
          (sdiff_subset_sdiff (subset_univ G) Subset.rfl)
      have hle_u := (card_le_card hunion).trans_eq hUcard
      rw [card_union_of_disjoint hdisj, hFX, hGX] at hle_u
      omega
    have hlt_top : #((ℱ \\ ℱ) # (k - t)) < (Fintype.card α - t).choose (k - t) := by
      simpa [hempty] using hpos
    have hsum_lt : ∑ ℓ ∈ range (k - t + 1), #((ℱ \\ ℱ) # ℓ) <
        ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ :=
      sum_lt_sum (fun ℓ _ ↦ hslice_le ℓ) ⟨k - t, mem_range.mpr (by omega), hlt_top⟩
    omega
  · rw [mem_range] at hℓ
    refine le_antisymm (hslice_le ℓ) ?_
    rw [← hUcard, ← card_powersetCard]
    refine card_le_card fun D hD ↦ ?_
    obtain ⟨hDU, hDcard⟩ := mem_powersetCard.mp hD
    obtain ⟨R, hRU, hRcard⟩ := exists_subset_card_eq (s := (univ \ X) \ D)
      (show k - t - ℓ ≤ #((univ \ X) \ D) by
        rw [card_sdiff_of_subset hDU, hUcard, hDcard]; omega)
    obtain ⟨S, hSU, hScard⟩ := exists_subset_card_eq (s := ((univ \ X) \ D) \ R)
      (show ℓ ≤ #(((univ \ X) \ D) \ R) by
        rw [card_sdiff_of_subset hRU, card_sdiff_of_subset hDU, hUcard, hDcard, hRcard]; omega)
    have hXD : Disjoint X D := disjoint_sdiff_self_right.mono_right hDU
    have hXR : Disjoint X R := disjoint_sdiff_self_right.mono_right (hRU.trans sdiff_subset)
    have hXS : Disjoint X S :=
      disjoint_sdiff_self_right.mono_right (hSU.trans (sdiff_subset.trans sdiff_subset))
    have hDR : Disjoint D R := disjoint_sdiff_self_right.mono_right hRU
    have hDS : Disjoint D S := disjoint_sdiff_self_right.mono_right (hSU.trans sdiff_subset)
    have hRS : Disjoint R S := disjoint_sdiff_self_right.mono_right hSU
    set F := X ∪ D ∪ R
    set G := X ∪ S ∪ R
    have hFmem : F ∈ ℱ := mem_trivialIntersectingStar.mpr
      ⟨by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXR, hDR⟩),
            card_union_of_disjoint hXD, hX, hDcard, hRcard]; omega,
       subset_union_left.trans subset_union_left⟩
    have hGmem : G ∈ ℱ := mem_trivialIntersectingStar.mpr
      ⟨by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXR, hRS.symm⟩),
            card_union_of_disjoint hXS, hX, hScard, hRcard]; omega,
       subset_union_left.trans subset_union_left⟩
    have hFG : F \ G = D := by
      ext x
      simp only [F, G, mem_sdiff, mem_union]
      refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, fun hxD ↦ ⟨Or.inl (Or.inr hxD), ?_⟩⟩
      · rcases hx with (hxX | hxD) | hxR
        · exact False.elim (hnot (Or.inl (Or.inl hxX)))
        · exact hxD
        · exact False.elim (hnot (Or.inr hxR))
      · rintro ((hxX | hxS) | hxR)
        · exact disjoint_left.mp hXD hxX hxD
        · exact disjoint_left.mp hDS hxD hxS
        · exact disjoint_left.mp hDR hxD hxR
    exact mem_diffs_slice_iff.mpr ⟨hDcard, F, hFmem, G, hGmem, hFG⟩

/-- Concrete boundary counterexample at `(n, k, t) = (4, 3, 1)` (`1 ≤ t`, `0 ≤ k ≤ n`,
`2 * k - t = 5 > 4`): the full `1`-star `trivialIntersectingStar {0} 3` on `Fin 4` satisfies
`#(ℱ \\ ℱ) = 4 < 7 = ∑ ℓ ∈ range 3, 3.choose ℓ`. -/
theorem exists_trivialIntersectingStar_card_diffs_lt_sum_choose :
    ∃ T : Finset (Fin 4), #T = 1 ∧
      #(trivialIntersectingStar T 3 \\ trivialIntersectingStar T 3) = 4 ∧
      ∑ ℓ ∈ range (3 - 1 + 1), (4 - 1).choose ℓ = 7 ∧
      #(trivialIntersectingStar T 3 \\ trivialIntersectingStar T 3) <
        ∑ ℓ ∈ range (3 - 1 + 1), (4 - 1).choose ℓ := by
  refine ⟨{0}, card_singleton 0, by decide, by decide, by decide⟩

/-- Non-`t`-star reduction of the distinct-difference upper bound on `Fin n`: the bound
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ` holds for all `k`-sized `t`-intersecting
families `ℱ` on `Fin n` if and only if it holds for all `k`-sized `t`-intersecting families on
`Fin n` that are not `t`-stars (`¬ Set.IsTriviallyTIntersecting t`). -/
theorem forall_card_diffs_le_sum_choose_iff_not_isTriviallyTIntersecting {n k t : ℕ} :
    (∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
      #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ) ↔
    (∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
      ¬ (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t →
      #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ) := by
  refine ⟨fun hall ℱ hsz hint _ ↦ hall ℱ hsz hint, fun hred ℱ hsz hint ↦ ?_⟩
  by_cases htriv : (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t
  · simpa only [Fintype.card_fin] using
      card_diffs_le_sum_choose_of_isTriviallyTIntersecting hsz htriv
  · exact hred ℱ hsz hint htriv

/-- Matching reduction of the distinct-difference upper bound on `Fin n`: the bound
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ` holds for all `k`-sized `t`-intersecting
families `ℱ` on `Fin n` if and only if it holds for those whose `(k - t)`-difference slice has
matching number strictly less than `k + t + 2`. -/
theorem forall_card_diffs_le_sum_choose_iff {n k t : ℕ} :
    (∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
      #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ) ↔
    (∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
      setMatchingNum ((ℱ \\ ℱ) # (k - t)) < k + t + 2 →
      #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ) := by
  refine ⟨fun hall ℱ hsz hint _ ↦ hall ℱ hsz hint, fun hred ℱ hsz hint ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa only [Fintype.card_fin] using card_diffs_le_sum_choose_of_isTriviallyTIntersecting hsz
      (Set.isTriviallyTIntersecting_iff.mpr ⟨∅, card_empty, fun _ _ ↦ empty_subset _⟩)
  · by_cases hlt : setMatchingNum ((ℱ \\ ℱ) # (k - t)) < k + t + 2
    · exact hred ℱ hsz hint hlt
    · have hge : k + 3 ≤ setMatchingNum ((ℱ \\ ℱ) # (k - t)) := by omega
      simpa only [Fintype.card_fin] using card_diffs_le_sum_choose_of_isTriviallyTIntersecting hsz
        (isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice hsz hint hge)

end StarBoundsAndReduction

end Papers.arxiv_2211_04081
