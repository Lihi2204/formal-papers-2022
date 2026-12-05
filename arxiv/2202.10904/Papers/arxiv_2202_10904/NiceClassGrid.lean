module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Huge-Class Ordering, Certificate Power Grid, and Nice Solutions (`arXiv:2202.10904v1`, §3.1–3.2)

Defines the canonical non-increasing ordering of each huge-item class $\mathcal{H}_\psi$, prefix
and suffix item sets `firstItems` and `lastItems`, the certificate power grid
`CertPowerGrid`, and Definition 1 (`IsNiceSolution`).

## Main declarations

- `nonHugeFinset`, `hugeFinset`, `hugeClassList`, `firstItems`, `lastItems`: non-increasing
  huge-class ordering and `S(\psi, 2)`/`S(\psi, 1)` prefix/suffix selections.
- `hugeClassListAsc`, `firstItemsAsc`, `lastItemsAsc`, `IsNiceSolutionAsc`: non-decreasing
  ordering variants matching literal line 158, retained solely for the Section 3 erratum
  counterexample.
- `CertPowerGrid`, `CertificateVec`, `IsValidCert`, `IsNiceSolution`: Definition 1
  (`nice1`–`nice5`).

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.1 (lines 155–160) and Section 3.2 Definition 1 (lines 162–175).

## Formalization Notes

- Line 158 states non-decreasing size order on $\mathcal{H}_\psi$, which reverses the replacement
  directions at line 197 and falsifies Lemma 1. This module sorts each class non-increasingly
  (`hugeClassList`) while preserving `hugeClassListAsc` and `IsNiceSolutionAsc` for the
  explicit counterexample in `NiceOrderErratum.lean`.
- Definition 1 (line 169) writes `≤ 1 + 3\delta` for type-2 bins while line 197 proves
  `< 1 + 3\delta` and line 213 defines $\mathrm{opt}_2$ over `[1, 1 + 3\delta)`. We use
  `IsGoodBinI2` (`< 1 + 3\delta`) consistently.
-/

public section

namespace Papers.arxiv_2202_10904

section HugeClassOrdering

/-- Non-huge item finset `{j | s j < 1 / k}`. -/
noncomputable def nonHugeFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ¬ isHuge (1 / (k : ℝ)) s j

@[simp]
theorem mem_nonHugeFinset_iff {k n : ℕ} {s : Fin n → ℝ} {j : Fin n} :
    j ∈ nonHugeFinset k s ↔ ¬ isHuge (1 / (k : ℝ)) s j := by
  classical
  simp [nonHugeFinset]

/-- Huge item finset `{j | 1 / k ≤ s j}`. -/
noncomputable def hugeFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ isHuge (1 / (k : ℝ)) s j

@[simp]
theorem mem_hugeFinset_iff {k n : ℕ} {s : Fin n → ℝ} {j : Fin n} :
    j ∈ hugeFinset k s ↔ isHuge (1 / (k : ℝ)) s j := by
  classical
  simp [hugeFinset]

theorem disjoint_nonHugeFinset_hugeFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    Disjoint (nonHugeFinset k s) (hugeFinset k s) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  exact (mem_nonHugeFinset_iff.mp h1) (mem_hugeFinset_iff.mp h2)

theorem hugeClassFinset_subset_hugeFinset (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (ψ : Fin (hugeClassCount k)) :
    hugeClassFinset k s ψ ⊆ hugeFinset k s := by
  intro j hj
  exact mem_hugeFinset_iff.mpr (mem_hugeClassFinset_iff.mp hj).1

/-- Any two items in the same huge class differ in size by less than `1 / k ^ 3`. -/
theorem hugeClassFinset_size_diff_lt {k n : ℕ} (hk : 2 ≤ k) {s : Fin n → ℝ}
    (hs : IsValidSizes s) {ψ : Fin (hugeClassCount k)} {j₁ j₂ : Fin n}
    (h1 : j₁ ∈ hugeClassFinset k s ψ) (h2 : j₂ ∈ hugeClassFinset k s ψ) :
    |s j₁ - s j₂| < 1 / (k : ℝ) ^ 3 := by
  rw [mem_hugeClassFinset_iff] at h1 h2
  have hb1 := hugeClassIdx_bounds hk (isHuge_iff.mp h1.1) (isValidSizes_iff.mp hs j₁).2
  have hb2 := hugeClassIdx_bounds hk (isHuge_iff.mp h2.1) (isValidSizes_iff.mp hs j₂).2
  rw [h1.2] at hb1; rw [h2.2] at hb2
  have h1hi : s j₁ < 1 / (k : ℝ) + (ψ.1 : ℝ) / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 := by
    have := hb1.2; ring_nf at this ⊢; exact this
  have h2hi : s j₂ < 1 / (k : ℝ) + (ψ.1 : ℝ) / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 := by
    have := hb2.2; ring_nf at this ⊢; exact this
  rw [abs_lt]; constructor <;> linarith [hb1.1, hb2.1, h1hi, h2hi]

private noncomputable def sortedByKey {n : ℕ} {α : Type*} [LinearOrder α]
    (S : Finset (Fin n)) (key : Fin n → α) (proj : α → Fin n) : List (Fin n) := by
  classical
  exact ((S.image key).sort (· ≤ ·)).map proj

private theorem length_sortedByKey {n : ℕ} {α : Type*} [LinearOrder α]
    {S : Finset (Fin n)} {key : Fin n → α} {proj : α → Fin n}
    (hproj : ∀ j, proj (key j) = j) :
    (sortedByKey S key proj).length = S.card := by
  classical
  have hinj : Function.Injective key := fun a b h ↦ by simpa [hproj] using congrArg proj h
  rw [sortedByKey, List.length_map, Finset.length_sort, Finset.card_image_of_injective _ hinj]

private theorem mem_sortedByKey_iff {n : ℕ} {α : Type*} [LinearOrder α]
    {S : Finset (Fin n)} {key : Fin n → α} {proj : α → Fin n}
    (hproj : ∀ j, proj (key j) = j) {j : Fin n} :
    j ∈ sortedByKey S key proj ↔ j ∈ S := by
  classical
  simp only [sortedByKey, List.mem_map, Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ (by simpa [hproj] using h) ▸ ha,
    fun hj ↦ ⟨key j, ⟨j, hj, rfl⟩, hproj j⟩⟩

private theorem nodup_sortedByKey {n : ℕ} {α : Type*} [LinearOrder α]
    {S : Finset (Fin n)} {key : Fin n → α} {proj : α → Fin n}
    (hproj : ∀ j, proj (key j) = j) :
    (sortedByKey S key proj).Nodup := by
  classical
  refine ((S.image key).sort_nodup (· ≤ ·)).map_on fun x hx y hy hxy ↦ ?_
  rw [Finset.mem_sort, Finset.mem_image] at hx hy
  rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩
  rw [show a = b by simpa [hproj] using hxy]

private theorem mono_sortedByKey {n : ℕ} {α : Type*} [LinearOrder α]
    {S : Finset (Fin n)} {key : Fin n → α} {proj : α → Fin n}
    (hproj : ∀ j, proj (key j) = j) {i j : ℕ}
    (hij : i ≤ j) (hj : j < (sortedByKey S key proj).length) :
    key (sortedByKey S key proj)[i] ≤ key (sortedByKey S key proj)[j] := by
  classical
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · let L := (S.image key).sort (· ≤ ·)
    have hlen : (sortedByKey S key proj).length = L.length := by simp [sortedByKey, L]
    have hiL : i < L.length := by omega
    have hjL : j < L.length := by omega
    have hle := List.pairwise_iff_getElem.mp
      (Finset.pairwise_sort (S.image key) (· ≤ ·)) i j hiL hjL hlt
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL))
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjL))
    have hi_eq : (sortedByKey S key proj)[i] = a := by
      have hsub : (sortedByKey S key proj)[i] = proj L[i] := by simp [sortedByKey, L]
      rw [hsub, ← ha, hproj]
    have hj_eq : (sortedByKey S key proj)[j] = b := by
      have hsub : (sortedByKey S key proj)[j] = proj L[j] := by simp [sortedByKey, L]
      rw [hsub, ← hb, hproj]
    rw [hi_eq, hj_eq]; simpa [ha, hb] using hle

private def descKey {n : ℕ} (s : Fin n → ℝ) (j : Fin n) :
    Lex (OrderDual ℝ × OrderDual (Fin n)) :=
  toLex (OrderDual.toDual (s j), OrderDual.toDual j)

private def ascKey {n : ℕ} (s : Fin n → ℝ) (j : Fin n) : Lex (ℝ × OrderDual (Fin n)) :=
  toLex (s j, OrderDual.toDual j)

private def keyProj {n : ℕ} {α : Type*} (x : Lex (α × OrderDual (Fin n))) : Fin n :=
  OrderDual.ofDual (ofLex x).2

/-- Canonical non-increasing sorted list of items in huge class `ψ`, breaking ties by decreasing
item index. -/
noncomputable def hugeClassList (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (ψ : Fin (hugeClassCount k)) : List (Fin n) :=
  sortedByKey (hugeClassFinset k s ψ) (descKey s) keyProj

/-- Non-decreasing sorted list of items in huge class `ψ` (matching literal line 158 of the
source), retained solely to state `lemma1_nondecreasing_order_counterexample`. -/
noncomputable def hugeClassListAsc (k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (ψ : Fin (hugeClassCount k)) : List (Fin n) :=
  sortedByKey (hugeClassFinset k s ψ) (ascKey s) keyProj

theorem length_hugeClassList {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} :
    (hugeClassList k s ψ).length = (hugeClassFinset k s ψ).card :=
  length_sortedByKey fun _ ↦ rfl

theorem mem_hugeClassList_iff {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {j : Fin n} :
    j ∈ hugeClassList k s ψ ↔ j ∈ hugeClassFinset k s ψ :=
  mem_sortedByKey_iff fun _ ↦ rfl

theorem nodup_hugeClassList {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} :
    (hugeClassList k s ψ).Nodup :=
  nodup_sortedByKey fun _ ↦ rfl

theorem antitone_hugeClassList_size {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)}
    {i j : ℕ} (hij : i ≤ j) (hj : j < (hugeClassList k s ψ).length) :
    s (hugeClassList k s ψ)[j] ≤ s (hugeClassList k s ψ)[i] := by
  have hle := mono_sortedByKey (S := hugeClassFinset k s ψ) (key := descKey s) (proj := keyProj)
    (fun _ ↦ rfl) hij hj
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
  · exact OrderDual.ofDual_le_ofDual.mpr hlt.le
  · exact OrderDual.ofDual_le_ofDual.mpr heq.le

theorem length_hugeClassListAsc {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} :
    (hugeClassListAsc k s ψ).length = (hugeClassFinset k s ψ).card :=
  length_sortedByKey fun _ ↦ rfl

theorem mem_hugeClassListAsc_iff {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)}
    {j : Fin n} :
    j ∈ hugeClassListAsc k s ψ ↔ j ∈ hugeClassFinset k s ψ :=
  mem_sortedByKey_iff fun _ ↦ rfl

theorem nodup_hugeClassListAsc {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} :
    (hugeClassListAsc k s ψ).Nodup :=
  nodup_sortedByKey fun _ ↦ rfl

theorem monotone_hugeClassListAsc_size {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)}
    {i j : ℕ} (hij : i ≤ j) (hj : j < (hugeClassListAsc k s ψ).length) :
    s (hugeClassListAsc k s ψ)[i] ≤ s (hugeClassListAsc k s ψ)[j] := by
  have hle := mono_sortedByKey (S := hugeClassFinset k s ψ) (key := ascKey s) (proj := keyProj)
    (fun _ ↦ rfl) hij hj
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- The first `u` (largest) items `S(ψ, 2)` of huge class `ψ` under non-increasing order. -/
noncomputable def firstItems (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k))
    (u : ℕ) : Finset (Fin n) := by
  classical exact ((hugeClassList k s ψ).take u).toFinset

/-- The last `v` (smallest) items `S(ψ, 1)` of huge class `ψ` under non-increasing order. -/
noncomputable def lastItems (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k))
    (v : ℕ) : Finset (Fin n) := by
  classical exact ((hugeClassList k s ψ).drop ((hugeClassFinset k s ψ).card - v)).toFinset

/-- The first `u` items under non-decreasing order (for the L158 counterexample). -/
noncomputable def firstItemsAsc (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k))
    (u : ℕ) : Finset (Fin n) := by
  classical exact ((hugeClassListAsc k s ψ).take u).toFinset

/-- The last `v` items under non-decreasing order (for the L158 counterexample). -/
noncomputable def lastItemsAsc (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k))
    (v : ℕ) : Finset (Fin n) := by
  classical exact ((hugeClassListAsc k s ψ).drop ((hugeClassFinset k s ψ).card - v)).toFinset

theorem firstItems_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k)) (u : ℕ) :
    firstItems k s ψ u = ((hugeClassList k s ψ).take u).toFinset := by rfl

theorem lastItems_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k)) (v : ℕ) :
    lastItems k s ψ v =
      ((hugeClassList k s ψ).drop ((hugeClassFinset k s ψ).card - v)).toFinset := by rfl

theorem firstItemsAsc_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k))
    (u : ℕ) :
    firstItemsAsc k s ψ u = ((hugeClassListAsc k s ψ).take u).toFinset := by rfl

theorem lastItemsAsc_def (k : ℕ) {n : ℕ} (s : Fin n → ℝ) (ψ : Fin (hugeClassCount k)) (v : ℕ) :
    lastItemsAsc k s ψ v =
      ((hugeClassListAsc k s ψ).drop ((hugeClassFinset k s ψ).card - v)).toFinset := by rfl

@[simp]
theorem mem_firstItemsAsc_iff {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ}
    {j : Fin n} :
    j ∈ firstItemsAsc k s ψ u ↔ j ∈ (hugeClassListAsc k s ψ).take u := by
  rw [firstItemsAsc_def, List.mem_toFinset]

@[simp]
theorem mem_lastItemsAsc_iff {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ}
    {j : Fin n} :
    j ∈ lastItemsAsc k s ψ v ↔
      j ∈ (hugeClassListAsc k s ψ).drop ((hugeClassFinset k s ψ).card - v) := by
  rw [lastItemsAsc_def, List.mem_toFinset]

theorem firstItems_subset {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ} :
    firstItems k s ψ u ⊆ hugeClassFinset k s ψ := fun _ hj ↦ by
  classical exact mem_hugeClassList_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))

theorem lastItems_subset {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ} :
    lastItems k s ψ v ⊆ hugeClassFinset k s ψ := fun _ hj ↦ by
  classical exact mem_hugeClassList_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hj))

theorem card_firstItems_eq {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ}
    (hu : u ≤ (hugeClassFinset k s ψ).card) : (firstItems k s ψ u).card = u := by
  classical
  rw [firstItems, List.toFinset_card_of_nodup nodup_hugeClassList.take, List.length_take,
    length_hugeClassList, min_eq_left hu]

theorem card_firstItems_le {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ} :
    (firstItems k s ψ u).card ≤ u := by
  classical exact (List.toFinset_card_le _).trans (List.length_take_le u _)

theorem card_lastItems_eq {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ}
    (hv : v ≤ (hugeClassFinset k s ψ).card) : (lastItems k s ψ v).card = v := by
  classical
  rw [lastItems, List.toFinset_card_of_nodup nodup_hugeClassList.drop, List.length_drop,
    length_hugeClassList]
  omega

theorem card_lastItems_le {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ} :
    (lastItems k s ψ v).card ≤ v := by
  classical
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_drop, length_hugeClassList]; omega

theorem disjoint_firstItems_lastItems {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)}
    {u v : ℕ} (huv : u + v ≤ (hugeClassFinset k s ψ).card) :
    Disjoint (firstItems k s ψ u) (lastItems k s ψ v) := by
  classical
  rw [Finset.disjoint_left]; intro j hj1 hj2
  rw [firstItems, List.mem_toFinset, List.mem_iff_getElem] at hj1
  rw [lastItems, List.mem_toFinset, List.mem_iff_getElem] at hj2
  rcases hj1 with ⟨i₁, hi1, hget1⟩; rcases hj2 with ⟨i₂, hi2, hget2⟩
  rw [List.length_take, length_hugeClassList] at hi1
  rw [List.length_drop, length_hugeClassList] at hi2
  rw [List.getElem_take] at hget1; rw [List.getElem_drop] at hget2
  have heq := (List.Nodup.getElem_inj_iff nodup_hugeClassList).mp (hget1.trans hget2.symm)
  have hi1_lt : i₁ < u := lt_of_lt_of_le hi1 (min_le_left _ _)
  omega

theorem size_le_of_mem_firstItems {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ}
    {x y : Fin n} (hx : x ∈ firstItems k s ψ u) (hy : y ∈ hugeClassFinset k s ψ)
    (hy_not : y ∉ firstItems k s ψ u) :
    s y ≤ s x := by
  classical
  rw [firstItems, List.mem_toFinset, List.mem_iff_getElem] at hx
  rcases hx with ⟨ix, hix, hgetx⟩
  rw [List.length_take, length_hugeClassList] at hix; rw [List.getElem_take] at hgetx
  rcases List.mem_iff_getElem.mp (mem_hugeClassList_iff.mpr hy) with ⟨iy, hiy, hgety⟩
  have hu_le_iy : u ≤ iy := by
    by_contra hlt; rw [not_le] at hlt; apply hy_not
    rw [firstItems, List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨iy, ?_, by rw [List.getElem_take]; exact hgety⟩
    rw [List.length_take, length_hugeClassList]; exact lt_min hlt (length_hugeClassList ▸ hiy)
  rw [← hgetx, ← hgety]
  exact antitone_hugeClassList_size
    (le_trans (lt_of_lt_of_le hix (min_le_left _ _)).le hu_le_iy) hiy

theorem size_le_of_mem_lastItems {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ}
    {x y : Fin n} (hx : x ∈ lastItems k s ψ v) (hy : y ∈ hugeClassFinset k s ψ)
    (hy_not : y ∉ lastItems k s ψ v) :
    s x ≤ s y := by
  classical
  rw [lastItems, List.mem_toFinset, List.mem_iff_getElem] at hx
  rcases hx with ⟨ix, hix, hgetx⟩
  rw [List.length_drop, length_hugeClassList] at hix; rw [List.getElem_drop] at hgetx
  rcases List.mem_iff_getElem.mp (mem_hugeClassList_iff.mpr hy) with ⟨iy, hiy, hgety⟩
  have hiy_lt : iy < (hugeClassFinset k s ψ).card - v := by
    by_contra hge; rw [not_lt] at hge; apply hy_not
    rw [lastItems, List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨iy - ((hugeClassFinset k s ψ).card - v), ?_, ?_⟩
    · rw [List.length_drop, length_hugeClassList]; rw [length_hugeClassList] at hiy; omega
    · rw [List.getElem_drop]
      simp_rw [show (hugeClassFinset k s ψ).card - v +
        (iy - ((hugeClassFinset k s ψ).card - v)) = iy by omega]; exact hgety
  rw [← hgetx, ← hgety]
  exact antitone_hugeClassList_size (by omega) (by rw [length_hugeClassList]; omega)

theorem firstItemsAsc_subset {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ} :
    firstItemsAsc k s ψ u ⊆ hugeClassFinset k s ψ := fun _ hj ↦ by
  classical exact mem_hugeClassListAsc_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))

theorem lastItemsAsc_subset {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ} :
    lastItemsAsc k s ψ v ⊆ hugeClassFinset k s ψ := fun _ hj ↦ by
  classical exact mem_hugeClassListAsc_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hj))

theorem card_firstItemsAsc_le {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {u : ℕ} :
    (firstItemsAsc k s ψ u).card ≤ u := by
  classical exact (List.toFinset_card_le _).trans (List.length_take_le u _)

theorem card_lastItemsAsc_le {k n : ℕ} {s : Fin n → ℝ} {ψ : Fin (hugeClassCount k)} {v : ℕ} :
    (lastItemsAsc k s ψ v).card ≤ v := by
  classical
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_drop, length_hugeClassListAsc]; omega

end HugeClassOrdering

section CertGridAndNiceDef

/-- Rounded power grid `{\lfloor (1 + \varepsilon \delta^3)^t \rfloor : t \in \mathbb{Z}}`. -/
def CertPowerGrid (ε δ : ℝ) (m : ℕ) : Prop :=
  ∃ t : ℤ, m = Nat.floor ((1 + ε * δ ^ 3) ^ t)

theorem certPowerGrid_def (ε δ : ℝ) (m : ℕ) :
    CertPowerGrid ε δ m = (∃ t : ℤ, m = Nat.floor ((1 + ε * δ ^ 3) ^ t)) := by rfl

@[simp]
theorem certPowerGrid_iff {ε δ : ℝ} {m : ℕ} :
    CertPowerGrid ε δ m ↔ ∃ t : ℤ, m = Nat.floor ((1 + ε * δ ^ 3) ^ t) := Iff.rfl

theorem one_mem_certPowerGrid (ε δ : ℝ) : CertPowerGrid ε δ 1 :=
  ⟨0, by simp⟩

theorem zero_mem_certPowerGrid {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3) : CertPowerGrid ε δ 0 := by
  refine ⟨-1, ?_⟩
  have hinv : (1 + ε * δ ^ 3) ^ (-1 : ℤ) < 1 := by
    rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ (by linarith)
  exact (Nat.floor_eq_zero.mpr hinv).symm

private theorem exists_pow_gt_real {r : ℝ} (hr : 1 < r) (B : ℝ) : ∃ k : ℕ, B < r ^ k := by
  let k := Nat.ceil (max B 0 / (r - 1))
  have hbern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) k
  have hmul : max B 0 ≤ (k : ℝ) * (r - 1) := (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
  exact ⟨k, by linarith [le_max_left B 0]⟩

private theorem floor_pow_succ_le_two_mul {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 3 / 2) (k : ℕ) :
    Nat.floor (r ^ (k + 1)) ≤ 2 * Nat.floor (r ^ k) := by
  set a := Nat.floor (r ^ k)
  have ha_pos : 1 ≤ a := Nat.le_floor (by simpa using one_le_pow₀ hr1.le)
  have hmul : r * r ^ k < (3 / 2 : ℝ) * ((a : ℝ) + 1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by linarith))
      (mul_le_mul_of_nonneg_right hr2 (by positivity))
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
  have hfl : Nat.floor (r ^ (k + 1)) < 2 * a + 1 := (Nat.floor_lt (by positivity)).mpr <| by
    rw [pow_succ', show ((2 * a + 1 : ℕ) : ℝ) = 2 * (a : ℝ) + 1 by push_cast; ring]; linarith
  omega

theorem exists_largest_certPowerGrid_le {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3) (m : ℕ) :
    ∃ m' ≤ m, CertPowerGrid ε δ m' ∧ ∀ x ≤ m, CertPowerGrid ε δ x → x ≤ m' := by
  classical
  let S := (Finset.range (m + 1)).filter (CertPowerGrid ε δ)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), zero_mem_certPowerGrid hpos⟩⟩
  have hm := Finset.mem_filter.mp (S.max'_mem hne)
  exact ⟨S.max' hne, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2, fun x hxm hx ↦
    S.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hxm), hx⟩)⟩

theorem exists_smallest_certPowerGrid_ge {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3) (m : ℕ) :
    ∃ m' ≥ m, CertPowerGrid ε δ m' ∧ ∀ x ≥ m, CertPowerGrid ε δ x → m' ≤ x := by
  classical
  obtain ⟨k₀, hk0⟩ := exists_pow_gt_real (by linarith : 1 < 1 + ε * δ ^ 3) (m : ℝ)
  let N := Nat.floor ((1 + ε * δ ^ 3) ^ k₀)
  let S := (Finset.Icc m N).filter (CertPowerGrid ε δ)
  have hne : S.Nonempty := ⟨N, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.le_floor hk0.le, le_rfl⟩, ⟨(k₀ : ℤ), by simp [N]⟩⟩⟩
  have hm := Finset.mem_filter.mp (S.min'_mem hne)
  exact ⟨S.min' hne, (Finset.mem_Icc.mp hm.1).1, hm.2, fun x hmx hx ↦ by
    by_cases hxN : x ≤ N
    · exact S.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmx, hxN⟩, hx⟩)
    · have := (Finset.mem_Icc.mp hm.1).2; omega⟩

theorem smallest_certPowerGrid_ge_div_two_le {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3)
    (hle : ε * δ ^ 3 ≤ 1 / 2) {m m' : ℕ} (_hm : m ≤ m') (_hgrid : CertPowerGrid ε δ m')
    (hmin : ∀ x ≥ m, CertPowerGrid ε δ x → m' ≤ x) :
    (m' : ℝ) / 2 ≤ (m : ℝ) := by
  classical
  rcases m with _ | _ | m₀
  · have : m' = 0 := Nat.eq_zero_of_le_zero (hmin 0 le_rfl (zero_mem_certPowerGrid hpos))
    subst this; norm_num
  · have : m' ≤ 1 := hmin 1 le_rfl (one_mem_certPowerGrid ε δ)
    have : m' = 1 := by omega
    subst this; norm_num
  · set m := m₀ + 2
    have hr1 : 1 < 1 + ε * δ ^ 3 := by linarith
    obtain ⟨k₀, hk0⟩ := exists_pow_gt_real hr1 (m : ℝ)
    let K := (Finset.range (k₀ + 1)).filter fun k ↦ m ≤ Nat.floor ((1 + ε * δ ^ 3) ^ k)
    have hK_ne : K.Nonempty := ⟨k₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Nat.le_floor hk0.le⟩⟩
    let k := K.min' hK_ne
    have hk_mem := Finset.mem_filter.mp (K.min'_mem hK_ne)
    have hk_pos : 0 < k := by
      by_contra hk0'; have hfl : m ≤ Nat.floor ((1 + ε * δ ^ 3) ^ k) := hk_mem.2
      rw [show k = 0 by omega, pow_zero, Nat.floor_one] at hfl; omega
    have hk_prev : Nat.floor ((1 + ε * δ ^ 3) ^ (k - 1)) < m := by
      by_contra hge; rw [not_lt] at hge
      have := K.min'_le (k - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk_mem.1; omega), hge⟩); omega
    have hm'_le : m' ≤ Nat.floor ((1 + ε * δ ^ 3) ^ k) := hmin _ hk_mem.2 ⟨(k : ℤ), by simp⟩
    have hsucc := floor_pow_succ_le_two_mul hr1 (by linarith) (k - 1)
    rw [show k - 1 + 1 = k by omega] at hsucc
    have : (m' : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m' ≤ 2 * m)
    linarith

theorem largest_certPowerGrid_lt_bounds {ε δ : ℝ} (hpos : 0 < ε * δ ^ 3)
    {m m' : ℕ} (hlt : m' < m) (hgrid : CertPowerGrid ε δ m')
    (hmax : ∀ x ≤ m, CertPowerGrid ε δ x → x ≤ m') :
    1 ≤ m' ∧ (1 : ℝ) < ε * δ ^ 3 * (m : ℝ) ∧ (m : ℝ) - (m' : ℝ) < ε * δ ^ 3 * (m : ℝ) := by
  classical
  have hr1 : 1 < 1 + ε * δ ^ 3 := by linarith
  have hm'1 : 1 ≤ m' := hmax 1 (by omega) (one_mem_certPowerGrid ε δ)
  obtain ⟨k₀, hk0⟩ := exists_pow_gt_real hr1 ((m' : ℝ) + 1)
  rcases hgrid with ⟨t₀, ht0_eq⟩
  have ht0_nonneg : 0 ≤ t₀ := by
    by_contra htneg
    have hpow : (1 + ε * δ ^ 3) ^ t₀ < 1 := by simpa using zpow_lt_zpow_right₀ hr1 (not_le.mp htneg)
    rw [Nat.floor_eq_zero.mpr hpow] at ht0_eq; omega
  lift t₀ to ℕ using ht0_nonneg
  have ht0_lt_k0 : t₀ < k₀ := by
    by_contra hge
    have hfl := Nat.le_floor (show ((m' + 1 : ℕ) : ℝ) ≤ (1 + ε * δ ^ 3) ^ t₀ by
      push_cast; linarith [pow_le_pow_right₀ hr1.le (not_lt.mp hge)])
    have : m' = Nat.floor ((1 + ε * δ ^ 3) ^ t₀) := by simpa using ht0_eq
    omega
  let T := (Finset.range (k₀ + 1)).filter fun t : ℕ ↦ Nat.floor ((1 + ε * δ ^ 3) ^ t) = m'
  have hT_ne : T.Nonempty := ⟨t₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using ht0_eq.symm⟩⟩
  let t : ℕ := T.max' hT_ne
  have ht_mem := Finset.mem_filter.mp (T.max'_mem hT_ne)
  have ht : m' = Nat.floor ((1 + ε * δ ^ 3) ^ t) := ht_mem.2.symm
  have ht_lt_k0 : t < k₀ := by
    by_contra hge
    have hfl := Nat.le_floor (show ((m' + 1 : ℕ) : ℝ) ≤ (1 + ε * δ ^ 3) ^ t by
      push_cast; linarith [pow_le_pow_right₀ hr1.le (not_lt.mp hge)])
    omega
  have hsucc_ne : Nat.floor ((1 + ε * δ ^ 3) ^ (t + 1)) ≠ m' := fun heq ↦ by
    have := T.le_max' (t + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    change t + 1 ≤ t at this; omega
  have hsucc_ge : m' ≤ Nat.floor ((1 + ε * δ ^ 3) ^ (t + 1)) := by
    rw [ht]; exact Nat.floor_mono (pow_le_pow_right₀ hr1.le (Nat.le_succ t))
  have hnext_gt : m < Nat.floor ((1 + ε * δ ^ 3) ^ (t + 1)) := by
    by_contra hle; have := hmax _ (not_lt.mp hle) ⟨((t + 1 : ℕ) : ℤ), by norm_cast⟩; omega
  have hrt_lt_m : (1 + ε * δ ^ 3) ^ t < (m : ℝ) :=
    lt_of_lt_of_le (ht ▸ Nat.lt_floor_add_one _) (by exact_mod_cast hlt)
  have hm_succ_le : (m : ℝ) + 1 ≤ (1 + ε * δ ^ 3) ^ (t + 1) := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ (Nat.floor ((1 + ε * δ ^ 3) ^ (t + 1)) : ℝ) :=
      by exact_mod_cast hnext_gt
    push_cast at h1; linarith [Nat.floor_le (by positivity : 0 ≤ (1 + ε * δ ^ 3) ^ (t + 1))]
  have hgap : (m : ℝ) - (m' : ℝ) < ε * δ ^ 3 * (m : ℝ) := by
    have h2 : (1 + ε * δ ^ 3) ^ (t + 1) - (1 + ε * δ ^ 3) ^ t =
        ε * δ ^ 3 * (1 + ε * δ ^ 3) ^ t := by rw [pow_succ]; ring
    linarith [ht ▸ Nat.lt_floor_add_one ((1 + ε * δ ^ 3) ^ t),
      mul_lt_mul_of_pos_left hrt_lt_m hpos]
  have hm_sub_pos : (1 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by
    have : ((m' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  exact ⟨hm'1, lt_of_le_of_lt hm_sub_pos hgap, hgap⟩

/-- Certificate vector `(v_ψ, u_ψ)_{ψ ∈ Ψ}` for `hugeClassCount k` huge-item classes. -/
abbrev CertificateVec (k : ℕ) : Type := Fin (hugeClassCount k) → ℕ × ℕ

/-- Property `nice4`: each class satisfies `u_ψ + v_ψ ≤ |H_ψ|` and both components lie in
`CertPowerGrid ε δ`. -/
def IsValidCert (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec (invDeltaNat Δ)) : Prop :=
  ∀ ψ : Fin (hugeClassCount (invDeltaNat Δ)),
    (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card ∧
      CertPowerGrid ε (afptasDelta Δ) (cert ψ).1 ∧
      CertPowerGrid ε (afptasDelta Δ) (cert ψ).2

theorem isValidCert_def (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec (invDeltaNat Δ)) :
    IsValidCert Δ ε s cert =
      (∀ ψ : Fin (hugeClassCount (invDeltaNat Δ)),
        (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card ∧
          CertPowerGrid ε (afptasDelta Δ) (cert ψ).1 ∧
          CertPowerGrid ε (afptasDelta Δ) (cert ψ).2) := by rfl

@[simp]
theorem isValidCert_iff {Δ ε : ℝ} {n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec (invDeltaNat Δ)} :
    IsValidCert Δ ε s cert ↔
      ∀ ψ : Fin (hugeClassCount (invDeltaNat Δ)),
        (cert ψ).2 + (cert ψ).1 ≤ (hugeClassFinset (invDeltaNat Δ) s ψ).card ∧
          CertPowerGrid ε (afptasDelta Δ) (cert ψ).1 ∧
          CertPowerGrid ε (afptasDelta Δ) (cert ψ).2 := Iff.rfl

private def IsNiceSolutionGen (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec (invDeltaNat Δ))
    (firstFn lastFn : Fin (hugeClassCount (invDeltaNat Δ)) → ℕ → Finset (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop := by
  classical
  exact ∃ T₁ T₂ : Finset (Finset (Fin n)), Disjoint T₁ T₂ ∧
    T₁ ∪ T₂ = P.parts.filter (IsNearExactBin Δ s) ∧
    (∀ B ∈ T₁, IsGoodBinI1 Δ (afptasDelta Δ) s B) ∧
    (∀ B ∈ T₂, IsGoodBinI2 (afptasDelta Δ) s B) ∧
    (∀ B ∈ T₁, ∀ j ∈ B, isHuge (afptasDelta Δ) s j) ∧
    (∀ ψ, ∀ B ∈ T₁, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
      j ∈ lastFn ψ (cert ψ).1) ∧
    (∀ ψ, ∀ B ∈ T₂, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
      j ∈ firstFn ψ (cert ψ).2) ∧
    IsValidCert Δ ε s cert ∧
    (∀ ψ, ((cert ψ).1 : ℝ) / 2 ≤ ∑ B ∈ T₁, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card) ∧
    (∀ ψ, ((cert ψ).2 : ℝ) / 2 ≤ ∑ B ∈ T₂, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card)

/-- Definition 1 (`nice1`–`nice5`): `P` is a nice solution with certificate `cert` under
non-increasing huge-class ordering. Type-2 bins use `< 1 + 3 * δ` (`IsGoodBinI2`) to align line
169 (`≤ 1 + 3δ`) with line 197 (`< 1 + 3δ`) and line 213 (`[1, 1 + 3δ)`). -/
def IsNiceSolution (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec (invDeltaNat Δ))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  IsNiceSolutionGen Δ ε s cert (firstItems (invDeltaNat Δ) s) (lastItems (invDeltaNat Δ) s) P

theorem isNiceSolution_iff {Δ ε : ℝ} {n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec (invDeltaNat Δ)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    IsNiceSolution Δ ε s cert P ↔
      ∃ T₁ T₂ : Finset (Finset (Fin n)), Disjoint T₁ T₂ ∧
        T₁ ∪ T₂ = @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s)
          (Classical.decPred _) P.parts ∧
        (∀ B ∈ T₁, IsGoodBinI1 Δ (afptasDelta Δ) s B) ∧
        (∀ B ∈ T₂, IsGoodBinI2 (afptasDelta Δ) s B) ∧
        (∀ B ∈ T₁, ∀ j ∈ B, isHuge (afptasDelta Δ) s j) ∧
        (∀ ψ, ∀ B ∈ T₁, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
          j ∈ lastItems (invDeltaNat Δ) s ψ (cert ψ).1) ∧
        (∀ ψ, ∀ B ∈ T₂, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
          j ∈ firstItems (invDeltaNat Δ) s ψ (cert ψ).2) ∧
        IsValidCert Δ ε s cert ∧
        (∀ ψ, ((cert ψ).1 : ℝ) / 2 ≤ ∑ B ∈ T₁, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card) ∧
        (∀ ψ, ((cert ψ).2 : ℝ) / 2 ≤ ∑ B ∈ T₂, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card) := by
  rfl

/-- Variant of Definition 1 using the literal line-158 non-decreasing huge-class ordering,
retained solely to state `lemma1_nondecreasing_order_counterexample`. -/
def IsNiceSolutionAsc (Δ ε : ℝ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec (invDeltaNat Δ))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  IsNiceSolutionGen Δ ε s cert (firstItemsAsc (invDeltaNat Δ) s)
    (lastItemsAsc (invDeltaNat Δ) s) P

theorem isNiceSolutionAsc_iff {Δ ε : ℝ} {n : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec (invDeltaNat Δ)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    IsNiceSolutionAsc Δ ε s cert P ↔
      ∃ T₁ T₂ : Finset (Finset (Fin n)), Disjoint T₁ T₂ ∧
        T₁ ∪ T₂ = @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s)
          (Classical.decPred _) P.parts ∧
        (∀ B ∈ T₁, IsGoodBinI1 Δ (afptasDelta Δ) s B) ∧
        (∀ B ∈ T₂, IsGoodBinI2 (afptasDelta Δ) s B) ∧
        (∀ B ∈ T₁, ∀ j ∈ B, isHuge (afptasDelta Δ) s j) ∧
        (∀ ψ, ∀ B ∈ T₁, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
          j ∈ lastItemsAsc (invDeltaNat Δ) s ψ (cert ψ).1) ∧
        (∀ ψ, ∀ B ∈ T₂, ∀ j ∈ B, j ∈ hugeClassFinset (invDeltaNat Δ) s ψ →
          j ∈ firstItemsAsc (invDeltaNat Δ) s ψ (cert ψ).2) ∧
        IsValidCert Δ ε s cert ∧
        (∀ ψ, ((cert ψ).1 : ℝ) / 2 ≤ ∑ B ∈ T₁, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card) ∧
        (∀ ψ, ((cert ψ).2 : ℝ) / 2 ≤ ∑ B ∈ T₂, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ).card) := by
  rfl

end CertGridAndNiceDef

end Papers.arxiv_2202_10904
