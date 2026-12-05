module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.HoneycombStrip

/-!
# Breakability and Unbreakable Block Decomposition of Honeycomb Strip Tilings

Formalization of breakability of honeycomb strip tilings (`IsBreakableAt`, `IsUnbreakable`),
concatenation (`appendTiling`), the four canonical unbreakable monomer-dimer blocks `M, D, T, V`
(`UnbreakableBlock`), Lemma 1 (`exists_isBreakableAt_of_four_lt`, `isUnbreakable_mdTiling_iff`),
and the canonical bijection between monomer-dimer tilings of $H_n$ and block words of total
length `n` (`tilingOfBlocks`, `mdTilingsEquivBlockList`).

## Main declarations

* `IsBreakableAt`, `IsUnbreakable`, `appendTiling`, `isBreakableAt_iff_exists_appendTiling`:
  breakability and strip concatenation.
* `UnbreakableBlock`, `UnbreakableBlock.toTiling`, `exists_isBreakableAt_of_four_lt`,
  `isUnbreakable_mdTiling_iff`: classification of unbreakable monomer-dimer tilings (Lemma 1).
* `tilingOfBlocks`, `mdTilingsEquivBlockList`, `mdTilingsEquivBlockList_append`,
  `mdTilingsEquivBlockList_cons`: canonical bijection with block lists and concatenation laws.
* `mdTilingCount_three_one`, `mdTilingCount_four_two`: concrete counts $c_{3,1} = 3$ and
  $c_{4,2} = 2$.

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1, Section 2 (lines 588–716):
* Lines 588–637 & Figure 5: `IsBreakableAt`, `IsUnbreakable`, `appendTiling`,
  `isBreakableAt_iff_exists_appendTiling`.
* Lemma 1 (lines 640–676) & Figure 6: `UnbreakableBlock`, `exists_isBreakableAt_of_four_lt`,
  `isUnbreakable_mdTiling_iff`.
* Lines 677–716 & Figure 7: `tilingOfBlocks`, `mdTilingsEquivBlockList`,
  `mdTilingsEquivBlockList_append`, `mdTilingsEquivBlockList_cons`.
-/

public section

namespace Papers.arxiv_2203_11761

open Finset

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

private lemma parts_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    (h ▸ T : Finpartition (Finset.Icc 1 n)).parts = T.parts := by subst h; rfl

/-! ### 1. Breakability and Concatenation of Tilings -/

section Breakability

/-- A partition `T` of `Finset.Icc 1 n` is breakable at position `k` if `0 < k < n` and every
block lies wholly in `{1, ..., k}` or wholly in `{k + 1, ..., n}`. -/
def IsBreakableAt {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x ≤ k) ∨ (∀ x ∈ I, k < x)

/-- Definitional unfolding of `IsBreakableAt`. -/
theorem isBreakableAt_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (k : ℕ) :
    IsBreakableAt T k =
      (0 < k ∧ k < n ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x ≤ k) ∨ (∀ x ∈ I, k < x)) := by rfl

@[simp, grind =] theorem isBreakableAt_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} {k : ℕ} :
    IsBreakableAt T k ↔
      0 < k ∧ k < n ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x ≤ k) ∨ (∀ x ∈ I, k < x) := by rfl

/-- Decidability of `IsBreakableAt`. -/
instance instDecidableIsBreakableAt {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (k : ℕ) :
    Decidable (IsBreakableAt T k) :=
  decidable_of_iff (0 < k ∧ k < n ∧ ∀ I ∈ T.parts, (∀ x ∈ I, x ≤ k) ∨ (∀ x ∈ I, k < x))
    isBreakableAt_iff.symm

/-- A partition `T` of `Finset.Icc 1 n` is unbreakable if `0 < n` and `T` is not breakable at any
position `k`. -/
def IsUnbreakable {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) : Prop :=
  0 < n ∧ ∀ k, ¬ IsBreakableAt T k

/-- Definitional unfolding of `IsUnbreakable`. -/
theorem isUnbreakable_def {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    IsUnbreakable T = (0 < n ∧ ∀ k, ¬ IsBreakableAt T k) := by rfl

@[simp, grind =] theorem isUnbreakable_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    IsUnbreakable T ↔ 0 < n ∧ ∀ k, ¬ IsBreakableAt T k := by rfl

/-- Concatenation of two honeycomb-strip partitions `T₁` of `[1, m]` and `T₂` of `[1, n]`,
shifting the blocks of `T₂` by `+ m`. -/
def appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) : Finpartition (Finset.Icc 1 (m + n)) where
  parts := T₁.parts ∪ T₂.parts.image fun I ↦ I.image (· + m)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    change Disjoint A B; rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hA hB
    rcases hA with hA1 | ⟨I, hI, rfl⟩ <;> rcases hB with hB1 | ⟨J, hJ, rfl⟩
    · exact Finset.disjoint_left.mp (T₁.supIndep.pairwiseDisjoint hA1 hB1 hAB) hxA hxB
    · rcases Finset.mem_image.mp hxB with ⟨y, hyJ, rfl⟩
      have := (Finset.mem_Icc.mp (T₁.subset hA1 hxA)).2
      have := (Finset.mem_Icc.mp (T₂.subset hJ hyJ)).1; omega
    · rcases Finset.mem_image.mp hxA with ⟨y, hyI, rfl⟩
      have := (Finset.mem_Icc.mp (T₁.subset hB1 hxB)).2
      have := (Finset.mem_Icc.mp (T₂.subset hI hyI)).1; omega
    · have hIJ : I ≠ J := fun h ↦ hAB (by rw [h])
      rcases Finset.mem_image.mp hxA with ⟨a, haI, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨b, hbJ, hba⟩
      exact Finset.disjoint_left.mp (T₂.supIndep.pairwiseDisjoint hI hJ hIJ) haI
        (Nat.add_right_cancel hba.symm ▸ hbJ)
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq, Finset.mem_Icc]
    refine ⟨fun ⟨A, hA, hx⟩ ↦ ?_, fun ⟨hx1, hxmn⟩ ↦ ?_⟩
    · rcases hA with hA1 | ⟨I, hI, rfl⟩
      · have := Finset.mem_Icc.mp (T₁.subset hA1 hx); omega
      · rcases Finset.mem_image.mp hx with ⟨y, hyI, rfl⟩
        have := Finset.mem_Icc.mp (T₂.subset hI hyI); omega
    · by_cases hxm : x ≤ m
      · rcases T₁.exists_mem (Finset.mem_Icc.mpr ⟨hx1, hxm⟩) with ⟨I, hI, hxI⟩
        exact ⟨I, Or.inl hI, hxI⟩
      · rcases T₂.exists_mem (a := x - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with
          ⟨I, hI, hxI⟩
        exact ⟨I.image (· + m), Or.inr ⟨I, hI, rfl⟩,
          Finset.mem_image.mpr ⟨x - m, hxI, by omega⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_union, Finset.mem_image, not_or]
    exact ⟨T₁.bot_notMem, fun ⟨I, hI, hIe⟩ ↦ ((T₂.nonempty_of_mem_parts hI).image _).ne_empty hIe⟩

theorem parts_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    (appendTiling T₁ T₂).parts = T₁.parts ∪ T₂.parts.image fun I ↦ I.image (· + m) := by rfl

@[simp] theorem mem_parts_appendTiling_iff {m n : ℕ} {T₁ : Finpartition (Finset.Icc 1 m)}
    {T₂ : Finpartition (Finset.Icc 1 n)} {I : Finset ℕ} :
    I ∈ (appendTiling T₁ T₂).parts ↔ I ∈ T₁.parts ∨ ∃ J ∈ T₂.parts, J.image (· + m) = I := by
  simp [parts_appendTiling]

private lemma disjoint_parts_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    Disjoint T₁.parts (T₂.parts.image fun I ↦ I.image (· + m)) := by
  rw [Finset.disjoint_left]; intro A hA1 hA2
  rcases Finset.mem_image.mp hA2 with ⟨J, hJ, rfl⟩
  rcases T₂.nonempty_of_mem_parts hJ with ⟨y, hy⟩
  have := (Finset.mem_Icc.mp (T₁.subset hA1 (Finset.mem_image_of_mem _ hy))).2
  have := (Finset.mem_Icc.mp (T₂.subset hJ hy)).1; omega

private lemma isMDTile_image_add_iff {m : ℕ} {I : Finset ℕ} (hpos : ∀ x ∈ I, 1 ≤ x) :
    IsMDTile (I.image (· + m)) ↔ IsMDTile I := by
  have hinj : Function.Injective (· + m) := fun _ _ h ↦ Nat.add_right_cancel h
  have hImg_eq : ∀ s : Finset ℕ, I.image (· + m) = s.image (· + m) → I = s := fun s h ↦
    Finset.ext fun x ↦ by
      have := Finset.ext_iff.mp h (x + m); simpa [Finset.mem_image, hinj.eq_iff] using this
  have hpair_img : ∀ a d : ℕ, ({a, a + d} : Finset ℕ).image (· + m) = {a + m, a + m + d} :=
    fun a d ↦ Finset.ext fun x ↦ by
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by omega, fun hx ↦ hx.elim
        (fun h ↦ h ▸ ⟨a, Or.inl rfl, rfl⟩) (fun h ↦ ⟨a + d, Or.inr rfl, by omega⟩)⟩
  simp only [isMDTile_iff, isMonomer_iff, isDimer_iff, isSlantedDimer_iff, isHorizDimer_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨i, _, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, heq⟩
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_singleton_self i) with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, hpos a ha, hImg_eq {a} (by simpa using heq)⟩
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_insert_self i _) with ⟨a, ha, rfl⟩
      exact Or.inr (Or.inl ⟨a, hpos a ha, hImg_eq {a, a + 1} (heq.trans (hpair_img a 1).symm)⟩)
    · rcases Finset.mem_image.mp (heq ▸ Finset.mem_insert_self i _) with ⟨a, ha, rfl⟩
      exact Or.inr (Or.inr ⟨a, hpos a ha, hImg_eq {a, a + 2} (heq.trans (hpair_img a 2).symm)⟩)
  · rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + m, by omega, by simp⟩
    · exact Or.inr (Or.inl ⟨i + m, by omega, hpair_img i 1⟩)
    · exact Or.inr (Or.inr ⟨i + m, by omega, hpair_img i 2⟩)

/-- Concatenating `T₁` and `T₂` gives a monomer-dimer tiling iff both `T₁` and `T₂` are
monomer-dimer tilings. -/
theorem isMDTiling_appendTiling_iff {m n : ℕ} {T₁ : Finpartition (Finset.Icc 1 m)}
    {T₂ : Finpartition (Finset.Icc 1 n)} :
    IsMDTiling (appendTiling T₁ T₂) ↔ IsMDTiling T₁ ∧ IsMDTiling T₂ := by
  simp only [isMDTiling_iff, mem_parts_appendTiling_iff]
  refine ⟨fun h ↦ ⟨fun I hI ↦ h I (Or.inl hI), fun J hJ ↦ ?_⟩, fun ⟨h1, h2⟩ I hI ↦ ?_⟩
  · exact (isMDTile_image_add_iff (fun x hx ↦ (Finset.mem_Icc.mp (T₂.subset hJ hx)).1)).mp
      (h _ (Or.inr ⟨J, hJ, rfl⟩))
  · exact hI.elim (fun hI1 ↦ h1 I hI1) fun ⟨J, hJ, hJI⟩ ↦ hJI ▸
      (isMDTile_image_add_iff (fun x hx ↦ (Finset.mem_Icc.mp (T₂.subset hJ hx)).1)).mpr (h2 J hJ)

private lemma card_filter_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) (c : ℕ) :
    #((appendTiling T₁ T₂).parts.filter fun I ↦ #I = c) =
      #(T₁.parts.filter fun I ↦ #I = c) + #(T₂.parts.filter fun I ↦ #I = c) := by
  rw [parts_appendTiling, Finset.filter_union,
    Finset.card_union_of_disjoint ((disjoint_parts_appendTiling T₁ T₂).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  have hinj_add : Function.Injective (· + m) := fun _ _ h ↦ Nat.add_right_cancel h
  have hinj_img : Function.Injective (fun I : Finset ℕ ↦ I.image (· + m)) := fun I J h ↦ by
    ext x; have := Finset.ext_iff.mp h (x + m)
    simpa [Finset.mem_image, hinj_add.eq_iff] using this
  have hfilt : (T₂.parts.image fun I ↦ I.image (· + m)).filter (fun I ↦ #I = c) =
      (T₂.parts.filter fun I ↦ #I = c).image (fun I ↦ I.image (· + m)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨I, hI, hIA⟩, hc⟩ ↦ ⟨I, ⟨hI, by
        rw [← hIA, Finset.card_image_of_injective I hinj_add] at hc; exact hc⟩, hIA⟩,
      fun ⟨I, ⟨hI, hc⟩, hIA⟩ ↦ ⟨⟨I, hI, hIA⟩, by
        rw [← hIA, Finset.card_image_of_injective I hinj_add]; exact hc⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj_img]

@[simp] theorem dimerCount_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    dimerCount (appendTiling T₁ T₂) = dimerCount T₁ + dimerCount T₂ := by
  rw [dimerCount_def, dimerCount_def, dimerCount_def]
  exact card_filter_appendTiling T₁ T₂ 2

@[simp] theorem monomerCount_appendTiling {m n : ℕ} (T₁ : Finpartition (Finset.Icc 1 m))
    (T₂ : Finpartition (Finset.Icc 1 n)) :
    monomerCount (appendTiling T₁ T₂) = monomerCount T₁ + monomerCount T₂ := by
  rw [monomerCount_def, monomerCount_def, monomerCount_def]
  exact card_filter_appendTiling T₁ T₂ 1

@[simp] theorem dimerCount_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    dimerCount (h ▸ T : Finpartition (Finset.Icc 1 n)) = dimerCount T := by subst h; rfl

@[simp] theorem monomerCount_cast {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    monomerCount (h ▸ T : Finpartition (Finset.Icc 1 n)) = monomerCount T := by subst h; rfl

theorem isMDTiling_cast_iff {m n : ℕ} (h : m = n) (T : Finpartition (Finset.Icc 1 m)) :
    IsMDTiling (h ▸ T : Finpartition (Finset.Icc 1 n)) ↔ IsMDTiling T := by subst h; rfl

/-- If `0 < m` and `0 < n`, `appendTiling T₁ T₂` is breakable at `m`. -/
theorem isBreakableAt_appendTiling {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (T₁ : Finpartition (Finset.Icc 1 m)) (T₂ : Finpartition (Finset.Icc 1 n)) :
    IsBreakableAt (appendTiling T₁ T₂) m :=
  ⟨hm, by omega, fun I hI ↦ (mem_parts_appendTiling_iff.mp hI).imp
    (fun h1 x hx ↦ (Finset.mem_Icc.mp (T₁.subset h1 hx)).2) fun ⟨J, hJ, hJI⟩ x hx ↦ by
      rcases Finset.mem_image.mp (hJI ▸ hx) with ⟨y, hy, rfl⟩
      have := (Finset.mem_Icc.mp (T₂.subset hJ hy)).1; omega⟩

/-- A partition `T` of `Finset.Icc 1 n` is breakable at `k` (`0 < k < n`) iff `T` is a cast of
`appendTiling T₁ T₂` for partitions `T₁` of `[1, k]` and `T₂` of `[1, n - k]`. -/
theorem isBreakableAt_iff_exists_appendTiling {n k : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (hk0 : 0 < k) (hkn : k < n) :
    IsBreakableAt T k ↔
      ∃ (T₁ : Finpartition (Finset.Icc 1 k)) (T₂ : Finpartition (Finset.Icc 1 (n - k))),
        T = (show k + (n - k) = n by omega) ▸ appendTiling T₁ T₂ := by
  have hsum : k + (n - k) = n := by omega
  refine ⟨fun hbr ↦ ⟨{ parts := T.parts.filter fun I ↦ ∀ x ∈ I, x ≤ k
                       supIndep := T.supIndep.subset (Finset.filter_subset _ _)
                       sup_parts := by
                         rw [Finset.sup_eq_biUnion]; ext x; simp only [Finset.mem_biUnion,
                           Finset.mem_filter, id_eq, Finset.mem_Icc]
                         refine ⟨fun ⟨I, ⟨hI, hle⟩, hx⟩ ↦
                           ⟨(Finset.mem_Icc.mp (T.subset hI hx)).1, hle x hx⟩, fun ⟨hx1, _⟩ ↦ ?_⟩
                         rcases T.exists_mem (Finset.mem_Icc.mpr ⟨hx1, by omega⟩) with ⟨I, hI, hxI⟩
                         exact (hbr.2.2 I hI).elim (fun hle ↦ ⟨I, ⟨hI, hle⟩, hxI⟩)
                           (fun hgt ↦ absurd (hgt x hxI) (by omega))
                       bot_notMem := fun h ↦ T.bot_notMem (Finset.mem_filter.mp h).1 },
      { parts := (T.parts.filter fun I ↦ ∀ x ∈ I, k < x).image fun I ↦ I.image (· - k)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at hA hB
          rcases hA with ⟨I, ⟨hI, hIgt⟩, rfl⟩; rcases hB with ⟨J, ⟨hJ, hJgt⟩, rfl⟩
          change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxI hxJ
          rcases Finset.mem_image.mp hxI with ⟨a, haI, rfl⟩
          rcases Finset.mem_image.mp hxJ with ⟨b, hbJ, hba⟩
          have hba' : b - k = a - k := hba
          have hab : a = b := by have := hIgt a haI; have := hJgt b hbJ; omega
          exact Finset.disjoint_left.mp
            (T.supIndep.pairwiseDisjoint hI hJ fun h ↦ hAB (by rw [h])) haI (hab ▸ hbJ)
        sup_parts := by
          rw [Finset.sup_eq_biUnion]; ext x; simp only [Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_filter, id_eq, Finset.mem_Icc]
          refine ⟨fun ⟨_, ⟨I, ⟨hI, hIgt⟩, rfl⟩, hx⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
          · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            have := hIgt y hy; have := (Finset.mem_Icc.mp (T.subset hI hy)).2; omega
          · rcases T.exists_mem (a := x + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with
              ⟨I, hI, hxI⟩
            exact (hbr.2.2 I hI).elim (fun hle ↦ absurd (hle (x + k) hxI) (by omega)) fun hgt ↦
              ⟨I.image (· - k), ⟨I, ⟨hI, hgt⟩, rfl⟩, Finset.mem_image.mpr ⟨x + k, hxI, by omega⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_filter]
          exact fun ⟨I, ⟨hI, _⟩, hIe⟩ ↦ ((T.nonempty_of_mem_parts hI).image _).ne_empty hIe },
      eq_of_parts_subset fun I hI ↦ ?_⟩, fun ⟨T₁, T₂, hT⟩ ↦ ?_⟩
  · rw [parts_cast hsum, mem_parts_appendTiling_iff]
    refine (hbr.2.2 I hI).imp (fun hle ↦ Finset.mem_filter.mpr ⟨hI, hle⟩) fun hgt ↦ ?_
    refine ⟨I.image (· - k), Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hgt⟩, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ ?_, fun hx ↦ ⟨x - k, ⟨x, hx, rfl⟩, ?_⟩⟩
    · have hzx' : z - k + k = x := hzx; have := hgt z hz; exact (show z = x by omega) ▸ hz
    · have := hgt x hx; omega
  · have hbr := isBreakableAt_appendTiling hk0 (by omega : 0 < n - k) T₁ T₂
    rw [hT]; refine ⟨hk0, hkn, fun I hI ↦ ?_⟩; rw [parts_cast hsum] at hI; exact hbr.2.2 I hI

end Breakability

/-! ### 2. Unbreakable Blocks and Lemma 1 -/

section UnbreakableBlocks

/-- The four canonical unbreakable monomer-dimer blocks of $H_n$ from Lemma 1:
`M` (length 1, one monomer), `D` (length 2, one slanted dimer), `T` (length 3, one horizontal
dimer and one monomer), and `V` (length 4, two interlocking horizontal dimers). -/
inductive UnbreakableBlock : Type | M | D | T | V deriving DecidableEq, Repr

namespace UnbreakableBlock

/-- The length (number of hexagons) of an unbreakable block: `1, 2, 3, 4`. -/
@[expose] def length : UnbreakableBlock → ℕ | M => 1 | D => 2 | T => 3 | V => 4
@[simp] theorem length_M : M.length = 1 := by rfl
@[simp] theorem length_D : D.length = 2 := by rfl
@[simp] theorem length_T : T.length = 3 := by rfl
@[simp] theorem length_V : V.length = 4 := by rfl

/-- Every unbreakable block has positive length. -/
theorem length_pos (b : UnbreakableBlock) : 0 < b.length := by cases b <;> decide

/-- Number of dimers in an unbreakable block: `0, 1, 1, 2`. -/
@[expose] def dimers : UnbreakableBlock → ℕ | M => 0 | D => 1 | T => 1 | V => 2
@[simp] theorem dimers_M : M.dimers = 0 := by rfl
@[simp] theorem dimers_D : D.dimers = 1 := by rfl
@[simp] theorem dimers_T : T.dimers = 1 := by rfl
@[simp] theorem dimers_V : V.dimers = 2 := by rfl

/-- Number of monomers in an unbreakable block: `1, 0, 1, 0`. -/
@[expose] def monomers : UnbreakableBlock → ℕ | M => 1 | D => 0 | T => 1 | V => 0
@[simp] theorem monomers_M : M.monomers = 1 := by rfl
@[simp] theorem monomers_D : D.monomers = 0 := by rfl
@[simp] theorem monomers_T : T.monomers = 1 := by rfl
@[simp] theorem monomers_V : V.monomers = 0 := by rfl

/-- Each unbreakable block satisfies `b.monomers + 2 * b.dimers = b.length`. -/
theorem monomers_add_two_mul_dimers (b : UnbreakableBlock) :
    b.monomers + 2 * b.dimers = b.length := by cases b <;> decide

private lemma supIndep_pair {A B : Finset ℕ} (h : Disjoint A B) :
    ({A, B} : Finset (Finset ℕ)).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]; intro X hX Y hY hXY
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact (hXY rfl).elim
  · exact h
  · exact h.symm
  · exact (hXY rfl).elim

/-- The canonical monomer-dimer tiling associated with each unbreakable block `b`. -/
def toTiling : (b : UnbreakableBlock) → Finpartition (Finset.Icc 1 b.length)
  | M => { parts := {{1}}, supIndep := by simp, sup_parts := by decide, bot_notMem := by decide }
  | D => { parts := {{1, 2}}, supIndep := by simp, sup_parts := by decide, bot_notMem := by decide }
  | T => { parts := {{1, 3}, {2}}, supIndep := supIndep_pair (by decide),
           sup_parts := by decide, bot_notMem := by decide }
  | V => { parts := {{1, 3}, {2, 4}}, supIndep := supIndep_pair (by decide),
           sup_parts := by decide, bot_notMem := by decide }

/-- Each `UnbreakableBlock.toTiling` is a monomer-dimer tiling. -/
theorem isMDTiling_toTiling (b : UnbreakableBlock) : IsMDTiling b.toTiling := by
  simp only [isMDTiling_iff, isMDTile_iff, isMonomer_iff, isDimer_iff,
    isSlantedDimer_iff, isHorizDimer_iff]
  cases b <;> intro I hI <;> simp only [toTiling, Finset.mem_insert, Finset.mem_singleton] at hI
  · subst hI; exact Or.inl ⟨1, le_rfl, rfl⟩
  · subst hI; exact Or.inr (Or.inl ⟨1, le_rfl, rfl⟩)
  · exact hI.elim (fun h ↦ h ▸ Or.inr (Or.inr ⟨1, le_rfl, rfl⟩))
      (fun h ↦ h ▸ Or.inl ⟨2, by omega, rfl⟩)
  · exact hI.elim (fun h ↦ h ▸ Or.inr (Or.inr ⟨1, le_rfl, rfl⟩))
      (fun h ↦ h ▸ Or.inr (Or.inr ⟨2, by omega, rfl⟩))

/-- Each `UnbreakableBlock.toTiling` is unbreakable. -/
theorem isUnbreakable_toTiling (b : UnbreakableBlock) : IsUnbreakable b.toTiling := by
  refine ⟨b.length_pos, fun k ⟨hk0, hkl, hsplit⟩ ↦ ?_⟩
  cases b
  · rw [length_M] at hkl; omega
  · rw [length_D] at hkl
    exact (hsplit {1, 2} (by simp [toTiling])).elim (fun hle ↦ by have := hle 2 (by simp); omega)
      (fun hgt ↦ by have := hgt 1 (by simp); omega)
  · rw [length_T] at hkl
    exact (hsplit {1, 3} (by simp [toTiling])).elim (fun hle ↦ by have := hle 3 (by simp); omega)
      (fun hgt ↦ by have := hgt 1 (by simp); omega)
  · rw [length_V] at hkl
    rcases hsplit {1, 3} (by simp [toTiling]) with hle1 | hgt1
    · have h3 := hle1 3 (by simp)
      exact (hsplit {2, 4} (by simp [toTiling])).elim
        (fun hle2 ↦ by have := hle2 4 (by simp); omega)
        (fun hgt2 ↦ by have := hgt2 2 (by simp); omega)
    · have := hgt1 1 (by simp); omega

@[simp] theorem dimerCount_toTiling (b : UnbreakableBlock) : dimerCount b.toTiling = b.dimers := by
  rw [dimerCount_def]; cases b <;> decide

@[simp] theorem monomerCount_toTiling (b : UnbreakableBlock) :
    monomerCount b.toTiling = b.monomers := by rw [monomerCount_def]; cases b <;> decide

end UnbreakableBlock

private lemma exists_prefix_block {n : ℕ} (hn : 1 ≤ n) {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) :
    ∃ (b : UnbreakableBlock), b.length ≤ n ∧ (∀ I ∈ b.toTiling.parts, I ∈ T.parts) ∧
      (b.length < n → IsBreakableAt T b.length) := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hpart1 := T.part_mem.mpr h1mem; have hself1 := T.mem_part_self.mpr h1mem
  have hbreak : ∀ (b : UnbreakableBlock),
      (∀ I ∈ b.toTiling.parts, I ∈ T.parts) → b.length < n → IsBreakableAt T b.length :=
    fun b hsub hlt ↦ ⟨b.length_pos, hlt, fun I hI ↦
      if hIb : I ∈ b.toTiling.parts then
        Or.inl fun x hx ↦ (Finset.mem_Icc.mp (b.toTiling.subset hIb hx)).2
      else Or.inr fun x hx ↦ by
        by_contra hle; push Not at hle
        rcases b.toTiling.exists_mem
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (T.subset hI hx)).1, hle⟩) with ⟨J, hJ, hxJ⟩
        exact hIb (T.eq_of_mem_parts hI (hsub J hJ) hx hxJ ▸ hJ)⟩
  have ht1 := isMDTile_iff.mp (isMDTiling_iff.mp hT _ hpart1)
  rw [isMonomer_iff, isDimer_iff, isSlantedDimer_iff, isHorizDimer_iff] at ht1
  rcases ht1 with ⟨i, _, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, heq⟩
  · rw [show i = 1 from (Finset.mem_singleton.mp (heq ▸ hself1)).symm] at heq
    have hsub : ∀ I ∈ UnbreakableBlock.M.toTiling.parts, I ∈ T.parts := fun I hI ↦ by
      simp only [UnbreakableBlock.toTiling, Finset.mem_singleton] at hI; exact hI ▸ heq ▸ hpart1
    exact ⟨.M, hn, hsub, hbreak .M hsub⟩
  · have hi1 : i = 1 := by
      rw [heq] at hself1; simp only [Finset.mem_insert, Finset.mem_singleton] at hself1; omega
    subst hi1
    have h2le := (Finset.mem_Icc.mp (T.part_subset 1 (heq ▸ by simp : 2 ∈ T.part 1))).2
    have hsub : ∀ I ∈ UnbreakableBlock.D.toTiling.parts, I ∈ T.parts := fun I hI ↦ by
      simp only [UnbreakableBlock.toTiling, Finset.mem_singleton] at hI; exact hI ▸ heq ▸ hpart1
    exact ⟨.D, h2le, hsub, hbreak .D hsub⟩
  · have hi1 : i = 1 := by
      rw [heq] at hself1; simp only [Finset.mem_insert, Finset.mem_singleton] at hself1; omega
    subst hi1
    have h3le := (Finset.mem_Icc.mp (T.part_subset 1 (heq ▸ by simp : 3 ∈ T.part 1))).2
    have h2mem : (2 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpart2 := T.part_mem.mpr h2mem; have hself2 := T.mem_part_self.mpr h2mem
    have hne12 : T.part 2 ≠ {1, 3} := fun h ↦ by rw [h] at hself2; simp at hself2
    have ht2 := isMDTile_iff.mp (isMDTiling_iff.mp hT _ hpart2)
    rw [isMonomer_iff, isDimer_iff, isSlantedDimer_iff, isHorizDimer_iff] at ht2
    rcases ht2 with ⟨j, _, heq2⟩ | ⟨j, _, heq2⟩ | ⟨j, _, heq2⟩
    · rw [show j = 2 from (Finset.mem_singleton.mp (heq2 ▸ hself2)).symm] at heq2
      have hsub : ∀ I ∈ UnbreakableBlock.T.toTiling.parts, I ∈ T.parts := fun I hI ↦ by
        simp only [UnbreakableBlock.toTiling, Finset.mem_insert, Finset.mem_singleton] at hI
        exact hI.elim (fun h ↦ h ▸ heq ▸ hpart1) (fun h ↦ h ▸ heq2 ▸ hpart2)
      exact ⟨.T, h3le, hsub, hbreak .T hsub⟩
    · exfalso; rw [heq2] at hself2; simp only [Finset.mem_insert, Finset.mem_singleton] at hself2
      rcases hself2 with h1 | h2
      · exact hne12 (heq ▸ T.eq_of_mem_parts hpart2 hpart1
          (by rw [heq2, ← h1]; simp : 3 ∈ T.part 2) (by rw [heq]; simp))
      · exact hne12 (heq ▸ T.eq_of_mem_parts hpart2 hpart1
          (by rw [heq2, show j = 1 by omega]; simp : 1 ∈ T.part 2) hself1)
    · rw [heq2] at hself2; simp only [Finset.mem_insert, Finset.mem_singleton] at hself2
      rw [show j = 2 by omega] at heq2
      have h4le := (Finset.mem_Icc.mp (T.part_subset 2 (heq2 ▸ by simp : 4 ∈ T.part 2))).2
      have hsub : ∀ I ∈ UnbreakableBlock.V.toTiling.parts, I ∈ T.parts := fun I hI ↦ by
        simp only [UnbreakableBlock.toTiling, Finset.mem_insert, Finset.mem_singleton] at hI
        exact hI.elim (fun h ↦ h ▸ heq ▸ hpart1) (fun h ↦ h ▸ heq2 ▸ hpart2)
      exact ⟨.V, h4le, hsub, hbreak .V hsub⟩

/-- **Lemma 1 (Breakability bound)**: Every monomer-dimer tiling of $H_n$ with `4 < n` is
breakable at some position `k` (`0 < k < n`). -/
theorem exists_isBreakableAt_of_four_lt {n : ℕ} (hn : 4 < n)
    {T : Finpartition (Finset.Icc 1 n)} (hT : IsMDTiling T) :
    ∃ k, IsBreakableAt T k := by
  rcases exists_prefix_block (by omega) hT with ⟨b, _, _, hbr⟩
  exact ⟨b.length, hbr (by cases b <;> simp <;> omega)⟩

/-- **Lemma 1 (Classification of unbreakable tilings)**: A monomer-dimer tiling `T` of $H_n$ is
unbreakable iff it equals one of the four canonical unbreakable blocks `M, D, T, V`. -/
theorem isUnbreakable_mdTiling_iff {n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsMDTiling T) :
    IsUnbreakable T ↔ ∃ (b : UnbreakableBlock) (h : b.length = n), T = h ▸ b.toTiling := by
  refine ⟨fun ⟨hn, hnotbr⟩ ↦ ?_, fun ⟨b, h, hEq⟩ ↦ ?_⟩
  · rcases exists_prefix_block (by omega) hT with ⟨b, hbl, hsub, hbr⟩
    have hEq : b.length = n := (lt_or_eq_of_le hbl).resolve_left fun hlt ↦ hnotbr b.length (hbr hlt)
    exact ⟨b, hEq, (eq_of_parts_subset fun I hI ↦ by
      rw [parts_cast hEq] at hI; exact hsub I hI).symm⟩
  · subst h; rw [hEq]; exact b.isUnbreakable_toTiling

/-- The monomer-dimer tiling obtained by concatenating a list of unbreakable blocks `L`. -/
@[expose] def tilingOfBlocks : (L : List UnbreakableBlock) →
    Finpartition (Finset.Icc 1 (L.map UnbreakableBlock.length).sum)
  | [] => ⊥
  | b :: L => appendTiling b.toTiling (tilingOfBlocks L)

@[simp] theorem tilingOfBlocks_nil : tilingOfBlocks [] = (⊥ : Finpartition (Finset.Icc 1 0)) := rfl

@[simp] theorem tilingOfBlocks_cons (b : UnbreakableBlock) (L : List UnbreakableBlock) :
    tilingOfBlocks (b :: L) = appendTiling b.toTiling (tilingOfBlocks L) := rfl

/-- Every `tilingOfBlocks L` is a monomer-dimer tiling. -/
theorem isMDTiling_tilingOfBlocks (L : List UnbreakableBlock) : IsMDTiling (tilingOfBlocks L) := by
  induction L with
  | nil =>
    change IsMDTiling (⊥ : Finpartition (Finset.Icc 1 0))
    rw [isMDTiling_iff]
    intro I hI
    rw [(⊥ : Finpartition (Finset.Icc 1 0)).parts_eq_empty_iff.mpr (by simp)] at hI
    exact (Finset.notMem_empty I hI).elim
  | cons b L ih => exact isMDTiling_appendTiling_iff.mpr ⟨b.isMDTiling_toTiling, ih⟩

@[simp] theorem dimerCount_tilingOfBlocks (L : List UnbreakableBlock) :
    dimerCount (tilingOfBlocks L) = (L.map UnbreakableBlock.dimers).sum := by
  induction L with
  | nil => rw [dimerCount_def]; decide
  | cons b L ih =>
    change dimerCount (appendTiling b.toTiling (tilingOfBlocks L)) = _
    rw [dimerCount_appendTiling, UnbreakableBlock.dimerCount_toTiling, List.map_cons,
      List.sum_cons, ih]

@[simp] theorem monomerCount_tilingOfBlocks (L : List UnbreakableBlock) :
    monomerCount (tilingOfBlocks L) = (L.map UnbreakableBlock.monomers).sum := by
  induction L with
  | nil => rw [monomerCount_def]; decide
  | cons b L ih =>
    change monomerCount (appendTiling b.toTiling (tilingOfBlocks L)) = _
    rw [monomerCount_appendTiling, UnbreakableBlock.monomerCount_toTiling, List.map_cons,
      List.sum_cons, ih]

/-- Concatenating two block lists corresponds to `appendTiling` (up to casting along
`List.sum_append`). -/
theorem tilingOfBlocks_append (L₁ L₂ : List UnbreakableBlock) :
    tilingOfBlocks (L₁ ++ L₂) =
      (show (L₁.map UnbreakableBlock.length).sum + (L₂.map UnbreakableBlock.length).sum =
          ((L₁ ++ L₂).map UnbreakableBlock.length).sum by simp) ▸
        appendTiling (tilingOfBlocks L₁) (tilingOfBlocks L₂) := by
  induction L₁ with
  | nil =>
    refine eq_of_parts_subset fun I hI ↦ ?_
    rw [parts_cast (by simp), mem_parts_appendTiling_iff]; exact Or.inr ⟨I, hI, by simp⟩
  | cons b L₁ ih =>
    refine eq_of_parts_subset fun I hI ↦ ?_
    rw [List.cons_append, tilingOfBlocks_cons, mem_parts_appendTiling_iff] at hI
    rw [parts_cast (by simp [Nat.add_assoc]), mem_parts_appendTiling_iff]
    rcases hI with hb | ⟨J, hJ, rfl⟩
    · exact Or.inl (mem_parts_appendTiling_iff.mpr (Or.inl hb))
    · rw [ih, parts_cast (by simp), mem_parts_appendTiling_iff] at hJ
      exact hJ.imp (fun hJ1 ↦ mem_parts_appendTiling_iff.mpr (Or.inr ⟨J, hJ1, rfl⟩))
        fun ⟨K, hK, hKJ⟩ ↦ ⟨K, hK, by
          rw [← hKJ, Finset.image_image]; congr 1; funext x; dsimp
          simp only [List.map_cons, List.sum_cons]; omega⟩

private lemma appendTiling_injective_first_block {b₁ b₂ : UnbreakableBlock} {n₁ n₂ : ℕ}
    {T₁ : Finpartition (Finset.Icc 1 n₁)} {T₂ : Finpartition (Finset.Icc 1 n₂)}
    (hlen : b₁.length + n₁ = b₂.length + n₂)
    (heq : appendTiling b₁.toTiling T₁ = hlen.symm ▸ appendTiling b₂.toTiling T₂) :
    b₁ = b₂ := by
  have hparts : (appendTiling b₁.toTiling T₁).parts = (appendTiling b₂.toTiling T₂).parts := by
    rw [heq, parts_cast]
  have htag : ∀ (b : UnbreakableBlock) {m : ℕ} (U : Finpartition (Finset.Icc 1 m)),
      (if ({1} : Finset ℕ) ∈ (appendTiling b.toTiling U).parts then UnbreakableBlock.M
        else if ({1, 2} : Finset ℕ) ∈ (appendTiling b.toTiling U).parts then .D
        else if ({2} : Finset ℕ) ∈ (appendTiling b.toTiling U).parts then .T else .V) = b := by
    intro b m U
    have hmem : ∀ I ∈ b.toTiling.parts, I ∈ (appendTiling b.toTiling U).parts :=
      fun I hI ↦ mem_parts_appendTiling_iff.mpr (Or.inl hI)
    have hnot : ∀ I J : Finset ℕ, J ∈ b.toTiling.parts → (I ∩ J).Nonempty → I ≠ J →
        I ∉ (appendTiling b.toTiling U).parts := fun I J hJ ⟨x, hx⟩ hne hI ↦ by
      rw [Finset.mem_inter] at hx
      exact hne ((appendTiling b.toTiling U).eq_of_mem_parts hI (hmem J hJ) hx.1 hx.2)
    have hn1 : ∀ J ∈ b.toTiling.parts, 1 ∈ J → ∀ I : Finset ℕ, 1 ∈ I → I ≠ J →
        I ∉ (appendTiling b.toTiling U).parts := fun J hJ h1J I h1I hne ↦
      hnot I J hJ ⟨1, Finset.mem_inter.mpr ⟨h1I, h1J⟩⟩ hne
    cases b
    · simp [hmem {1} (by simp [UnbreakableBlock.toTiling])]
    · simp [hn1 {1, 2} (by simp [UnbreakableBlock.toTiling]) (by decide) {1} (by decide)
        (by decide), hmem {1, 2} (by simp [UnbreakableBlock.toTiling])]
    · simp [hn1 {1, 3} (by simp [UnbreakableBlock.toTiling]) (by decide) {1} (by decide)
        (by decide), hn1 {1, 3} (by simp [UnbreakableBlock.toTiling]) (by decide) {1, 2}
        (by decide) (by decide), hmem {2} (by simp [UnbreakableBlock.toTiling])]
    · simp [hn1 {1, 3} (by simp [UnbreakableBlock.toTiling]) (by decide) {1} (by decide)
        (by decide), hn1 {1, 3} (by simp [UnbreakableBlock.toTiling]) (by decide) {1, 2}
        (by decide) (by decide),
        hnot {2} {2, 4} (by simp [UnbreakableBlock.toTiling]) ⟨2, by decide⟩ (by decide)]
  rw [← htag b₁ T₁, hparts, htag b₂ T₂]

private lemma appendTiling_cancel_left {m n : ℕ} {T : Finpartition (Finset.Icc 1 m)}
    {U₁ U₂ : Finpartition (Finset.Icc 1 n)}
    (h : appendTiling T U₁ = appendTiling T U₂) : U₁ = U₂ := by
  refine eq_of_parts_subset fun I hI ↦ ?_
  have himg : I.image (· + m) ∈ (appendTiling T U₁).parts :=
    mem_parts_appendTiling_iff.mpr (Or.inr ⟨I, hI, rfl⟩)
  rw [h, mem_parts_appendTiling_iff] at himg
  rcases himg with h1 | ⟨J, hJ, hJI⟩
  · exact (Finset.disjoint_left.mp (disjoint_parts_appendTiling T U₁) h1
      (Finset.mem_image_of_mem _ hI)).elim
  · have hinj : Function.Injective (· + m) := fun _ _ he ↦ Nat.add_right_cancel he
    have hIJ : J = I := Finset.ext fun x ↦ by
      have := Finset.ext_iff.mp hJI (x + m); simpa [Finset.mem_image, hinj.eq_iff] using this
    exact hIJ ▸ hJ

/-- `tilingOfBlocks` is injective (up to casting between equal total lengths). -/
theorem tilingOfBlocks_injective {n : ℕ}
    {L₁ L₂ : {L : List UnbreakableBlock // (L.map UnbreakableBlock.length).sum = n}}
    (h : (L₁.2 ▸ tilingOfBlocks L₁.1 : Finpartition (Finset.Icc 1 n)) =
      (L₂.2 ▸ tilingOfBlocks L₂.1 : Finpartition (Finset.Icc 1 n))) : L₁ = L₂ := by
  rcases L₁ with ⟨L₁, h₁⟩; rcases L₂ with ⟨L₂, h₂⟩; apply Subtype.ext; dsimp
  have hparts_eq : (tilingOfBlocks L₁).parts = (tilingOfBlocks L₂).parts := by
    have := congrArg Finpartition.parts h; rwa [parts_cast, parts_cast] at this
  clear h; induction L₁ generalizing n L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => have := b.length_pos; simp at h₁ h₂; omega
  | cons b₁ L₁ ih =>
    cases L₂ with
    | nil => have := b₁.length_pos; simp at h₁ h₂; omega
    | cons b₂ L₂ =>
      simp only [List.map_cons, List.sum_cons] at h₁ h₂
      have hlen := h₁.trans h₂.symm
      rw [tilingOfBlocks_cons, tilingOfBlocks_cons] at hparts_eq
      have hb : b₁ = b₂ := appendTiling_injective_first_block hlen
        (eq_of_parts_subset fun I hI ↦ by rw [parts_cast, ← hparts_eq]; exact hI)
      subst hb
      have hsum : (L₁.map UnbreakableBlock.length).sum = (L₂.map UnbreakableBlock.length).sum := by
        omega
      have htail : tilingOfBlocks L₁ = hsum.symm ▸ tilingOfBlocks L₂ :=
        appendTiling_cancel_left (eq_of_parts_subset fun I hI ↦ by
          rw [hparts_eq] at hI; rw [mem_parts_appendTiling_iff] at hI ⊢
          exact hI.imp id fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [parts_cast], hJI⟩)
      congr 1; exact ih rfl (L₂ := L₂) hsum.symm (by rw [htail, parts_cast])

/-- Every monomer-dimer tiling of $H_n$ is `tilingOfBlocks L` (cast to `n`) for some block list
`L` of total length `n`. -/
theorem exists_blockList_of_isMDTiling (n : ℕ) (T : Finpartition (Finset.Icc 1 n))
    (hT : IsMDTiling T) :
    ∃ (L : List UnbreakableBlock) (hL : (L.map UnbreakableBlock.length).sum = n),
      T = hL ▸ tilingOfBlocks L := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases hn : n = 0
  · subst hn; refine ⟨[], rfl, eq_of_parts_subset fun I hI ↦ ?_⟩
    rw [T.parts_eq_empty_iff.mpr (by simp)] at hI; exact (Finset.notMem_empty I hI).elim
  · rcases exists_prefix_block (Nat.pos_of_ne_zero hn) hT with ⟨b, hbl, hsub, hbr⟩
    rcases eq_or_lt_of_le hbl with hbeq | hblt
    · refine ⟨[b], by simp [hbeq], eq_of_parts_subset fun I hI ↦ ?_⟩
      have hTb : T = hbeq ▸ b.toTiling :=
        (eq_of_parts_subset fun J hJ ↦ by rw [parts_cast hbeq] at hJ; exact hsub J hJ).symm
      rw [hTb, parts_cast hbeq] at hI
      rw [parts_cast (by simp [hbeq]), tilingOfBlocks_cons, mem_parts_appendTiling_iff]
      exact Or.inl hI
    · rcases (isBreakableAt_iff_exists_appendTiling T b.length_pos hblt).mp (hbr hblt) with
        ⟨T₁, T₂, hTsplit⟩
      have hT12 : IsMDTiling T₁ ∧ IsMDTiling T₂ := by
        rw [hTsplit, isMDTiling_cast_iff, isMDTiling_appendTiling_iff] at hT; exact hT
      have hT1eq : T₁ = b.toTiling := (eq_of_parts_subset fun I hI ↦ by
        have hIT := hsub I hI; rw [hTsplit, parts_cast, mem_parts_appendTiling_iff] at hIT
        refine hIT.resolve_right fun ⟨J, hJ, hJI⟩ ↦ ?_
        rcases b.toTiling.nonempty_of_mem_parts hI with ⟨x, hx⟩
        have := (Finset.mem_Icc.mp (b.toTiling.subset hI hx)).2
        rcases Finset.mem_image.mp (hJI ▸ hx) with ⟨y, hy, rfl⟩
        have := (Finset.mem_Icc.mp (T₂.subset hJ hy)).1; omega).symm
      rcases ih (n - b.length) (by have := b.length_pos; omega) T₂ hT12.2 with ⟨L, hL, hT2⟩
      have hsum : ((b :: L).map UnbreakableBlock.length).sum = n := by
        simp only [List.map_cons, List.sum_cons, hL]; omega
      refine ⟨b :: L, hsum, eq_of_parts_subset fun I hI ↦ ?_⟩
      rw [hTsplit, hT1eq, hT2, parts_cast, mem_parts_appendTiling_iff] at hI
      rw [parts_cast hsum, tilingOfBlocks_cons, mem_parts_appendTiling_iff]
      exact hI.imp id fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [parts_cast hL] at hJ, hJI⟩

/-- Canonical bijection between monomer-dimer tilings of $H_n$ and lists of unbreakable blocks
`M, D, T, V` whose lengths sum to `n`. -/
noncomputable def mdTilingsEquivBlockList (n : ℕ) :
    {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T} ≃
      {L : List UnbreakableBlock // (L.map UnbreakableBlock.length).sum = n} :=
  (Equiv.ofBijective
    (fun L : {L : List UnbreakableBlock // (L.map UnbreakableBlock.length).sum = n} ↦
      ⟨L.2 ▸ tilingOfBlocks L.1, (isMDTiling_cast_iff L.2 _).mpr (isMDTiling_tilingOfBlocks L.1)⟩)
    ⟨fun _ _ h ↦ tilingOfBlocks_injective (congrArg Subtype.val h), fun ⟨T, hT⟩ ↦ by
      rcases exists_blockList_of_isMDTiling n T hT with ⟨L, hL, hTeq⟩
      exact ⟨⟨L, hL⟩, Subtype.ext hTeq.symm⟩⟩).symm

@[simp] theorem coe_mdTilingsEquivBlockList_symm_apply {n : ℕ}
    (L : {L : List UnbreakableBlock // (L.map UnbreakableBlock.length).sum = n}) :
    ((mdTilingsEquivBlockList n).symm L : Finpartition (Finset.Icc 1 n)) =
      L.2 ▸ tilingOfBlocks L.1 := by rfl

/-- `mdTilingsEquivBlockList` preserves dimer counts. -/
theorem dimerCount_eq_sum_dimers_blockList {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) :
    dimerCount T.1 = ((mdTilingsEquivBlockList n T).1.map UnbreakableBlock.dimers).sum := by
  have h : dimerCount (((mdTilingsEquivBlockList n).symm (mdTilingsEquivBlockList n T)).1) =
      dimerCount T.1 := congrArg (fun x ↦ dimerCount x.1)
    ((mdTilingsEquivBlockList n).symm_apply_apply T)
  rwa [coe_mdTilingsEquivBlockList_symm_apply, dimerCount_cast, dimerCount_tilingOfBlocks,
    eq_comm] at h

/-- `mdTilingsEquivBlockList` preserves monomer counts. -/
theorem monomerCount_eq_sum_monomers_blockList {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) :
    monomerCount T.1 = ((mdTilingsEquivBlockList n T).1.map UnbreakableBlock.monomers).sum := by
  have h : monomerCount (((mdTilingsEquivBlockList n).symm (mdTilingsEquivBlockList n T)).1) =
      monomerCount T.1 := congrArg (fun x ↦ monomerCount x.1)
    ((mdTilingsEquivBlockList n).symm_apply_apply T)
  rwa [coe_mdTilingsEquivBlockList_symm_apply, monomerCount_cast, monomerCount_tilingOfBlocks,
    eq_comm] at h

/-- `mdTilingsEquivBlockList` maps `appendTiling` to list concatenation `++`. -/
theorem mdTilingsEquivBlockList_append {m n : ℕ}
    (T₁ : {T : Finpartition (Finset.Icc 1 m) // IsMDTiling T})
    (T₂ : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) :
    (mdTilingsEquivBlockList (m + n)
      ⟨appendTiling T₁.1 T₂.1, isMDTiling_appendTiling_iff.mpr ⟨T₁.2, T₂.2⟩⟩).1 =
      (mdTilingsEquivBlockList m T₁).1 ++ (mdTilingsEquivBlockList n T₂).1 := by
  let L₁ := mdTilingsEquivBlockList m T₁; let L₂ := mdTilingsEquivBlockList n T₂
  have hsum : ((L₁.1 ++ L₂.1).map UnbreakableBlock.length).sum = m + n := by simp [L₁.2, L₂.2]
  have h1 : T₁.1 = L₁.2 ▸ tilingOfBlocks L₁.1 :=
    (congrArg Subtype.val ((mdTilingsEquivBlockList m).symm_apply_apply T₁)).symm
  have h2 : T₂.1 = L₂.2 ▸ tilingOfBlocks L₂.1 :=
    (congrArg Subtype.val ((mdTilingsEquivBlockList n).symm_apply_apply T₂)).symm
  have happ : appendTiling T₁.1 T₂.1 = hsum ▸ tilingOfBlocks (L₁.1 ++ L₂.1) :=
    eq_of_parts_subset fun I hI ↦ by
      rw [parts_cast hsum, tilingOfBlocks_append, parts_cast, mem_parts_appendTiling_iff]
      exact (mem_parts_appendTiling_iff.mp hI).imp (fun hI1 ↦ by rwa [h1, parts_cast L₁.2] at hI1)
        fun ⟨J, hJ, hJI⟩ ↦ ⟨J, by rwa [h2, parts_cast L₂.2] at hJ, by rw [L₁.2, hJI]⟩
  rw [show (⟨appendTiling T₁.1 T₂.1, isMDTiling_appendTiling_iff.mpr ⟨T₁.2, T₂.2⟩⟩ :
    {T : Finpartition (Finset.Icc 1 (m + n)) // IsMDTiling T}) =
    (mdTilingsEquivBlockList (m + n)).symm ⟨L₁.1 ++ L₂.1, hsum⟩ from Subtype.ext happ,
    (mdTilingsEquivBlockList (m + n)).apply_symm_apply]

/-- `mdTilingsEquivBlockList` maps prepending a single unbreakable block `b` to `b :: L`. -/
theorem mdTilingsEquivBlockList_cons {n : ℕ} (b : UnbreakableBlock)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsMDTiling T}) :
    (mdTilingsEquivBlockList (b.length + n)
      ⟨appendTiling b.toTiling T.1,
        isMDTiling_appendTiling_iff.mpr ⟨b.isMDTiling_toTiling, T.2⟩⟩).1 =
      b :: (mdTilingsEquivBlockList n T).1 := by
  have hlen : ([b].map UnbreakableBlock.length).sum = b.length := by simp
  have hb : (mdTilingsEquivBlockList b.length ⟨b.toTiling, b.isMDTiling_toTiling⟩).1 = [b] := by
    rw [show (⟨b.toTiling, b.isMDTiling_toTiling⟩ :
      {T : Finpartition (Finset.Icc 1 b.length) // IsMDTiling T}) =
      (mdTilingsEquivBlockList b.length).symm ⟨[b], hlen⟩ from Subtype.ext
        (eq_of_parts_subset fun I hI ↦ by
          rw [coe_mdTilingsEquivBlockList_symm_apply, parts_cast hlen, tilingOfBlocks_cons,
            mem_parts_appendTiling_iff]; exact Or.inl hI),
      (mdTilingsEquivBlockList b.length).apply_symm_apply]
  rw [mdTilingsEquivBlockList_append ⟨b.toTiling, b.isMDTiling_toTiling⟩ T, hb]; rfl

private lemma mdTilingCount_eq_card_blockLists {n k : ℕ} (S : Finset (List UnbreakableBlock))
    (hS : ∀ L : List UnbreakableBlock,
      L ∈ S ↔ (L.map UnbreakableBlock.length).sum = n ∧ (L.map UnbreakableBlock.dimers).sum = k) :
    mdTilingCount n k = #S := by
  rw [mdTilingCount_def]
  exact Finset.card_bij
    (fun T hT ↦ (mdTilingsEquivBlockList n ⟨T, (mem_mdTilingsWithDimers_iff.mp hT).1⟩).1)
    (fun T hT ↦ by
      rcases mem_mdTilingsWithDimers_iff.mp hT with ⟨hm, hd⟩
      exact (hS _).mpr ⟨(mdTilingsEquivBlockList n ⟨T, hm⟩).2,
        (dimerCount_eq_sum_dimers_blockList ⟨T, hm⟩).symm.trans hd⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((mdTilingsEquivBlockList n).injective (Subtype.ext h)))
    fun L hL ↦ let ⟨hl, hd⟩ := (hS L).mp hL; let T := (mdTilingsEquivBlockList n).symm ⟨L, hl⟩
      have hL' := congrArg Subtype.val ((mdTilingsEquivBlockList n).apply_symm_apply ⟨L, hl⟩)
      ⟨T.1, mem_mdTilingsWithDimers_iff.mpr
        ⟨T.2, by rw [dimerCount_eq_sum_dimers_blockList T, hL']; exact hd⟩, hL'⟩

private lemma nil_of_sum_len_zero (L : List UnbreakableBlock)
    (h : (L.map UnbreakableBlock.length).sum = 0) : L = [] := by
  cases L with | nil => rfl | cons b _ => have := b.length_pos; simp at h; omega

/-- Concrete count witness: $c_{3,1} = 3$. -/
theorem mdTilingCount_three_one : mdTilingCount 3 1 = 3 := by
  rw [mdTilingCount_eq_card_blockLists {[UnbreakableBlock.D, .M], [.M, .D], [.T]}]
  · decide
  · intro L; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩, fun ⟨hl, hd⟩ ↦ ?_⟩
    rcases L with _ | ⟨b₁, L₁⟩; · simp at hl
    cases b₁
    · rcases L₁ with _ | ⟨b₂, L₂⟩; · simp at hl
      cases b₂
      · rcases L₂ with _ | ⟨b₃, L₃⟩; · simp at hl
        cases b₃
        · rw [nil_of_sum_len_zero L₃ (by simp at hl; omega)] at hd; simp at hd
        all_goals simp at hl; omega
      · rw [nil_of_sum_len_zero L₂ (by simp at hl; omega)]; exact Or.inr (Or.inl rfl)
      all_goals simp at hl; omega
    · rcases L₁ with _ | ⟨b₂, L₂⟩; · simp at hl
      cases b₂
      · rw [nil_of_sum_len_zero L₂ (by simp at hl; omega)]; exact Or.inl rfl
      all_goals simp at hl; omega
    · rw [nil_of_sum_len_zero L₁ (by simp at hl; omega)]; exact Or.inr (Or.inr rfl)
    · simp at hl; omega

/-- Concrete count witness: $c_{4,2} = 2$. -/
theorem mdTilingCount_four_two : mdTilingCount 4 2 = 2 := by
  rw [mdTilingCount_eq_card_blockLists {[UnbreakableBlock.D, .D], [.V]}]
  · decide
  · intro L; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩, fun ⟨hl, hd⟩ ↦ ?_⟩
    have hm : (L.map UnbreakableBlock.monomers).sum = 0 := by
      have htot : ∀ M : List UnbreakableBlock, (M.map UnbreakableBlock.monomers).sum +
          2 * (M.map UnbreakableBlock.dimers).sum = (M.map UnbreakableBlock.length).sum := by
        intro M; induction M with
        | nil => rfl
        | cons b M ih =>
          have := b.monomers_add_two_mul_dimers; simp only [List.map_cons, List.sum_cons]; omega
      have := htot L; omega
    rcases L with _ | ⟨b₁, L₁⟩; · simp at hl
    cases b₁
    · simp at hm
    · rcases L₁ with _ | ⟨b₂, L₂⟩; · simp at hl
      cases b₂
      · simp at hm
      · rw [nil_of_sum_len_zero L₂ (by simp at hl; omega)]; exact Or.inl rfl
      · simp at hm
      · simp at hl; omega
    · simp at hm
    · rw [nil_of_sum_len_zero L₁ (by simp at hl; omega)]; exact Or.inr rfl

end UnbreakableBlocks

end Papers.arxiv_2203_11761
