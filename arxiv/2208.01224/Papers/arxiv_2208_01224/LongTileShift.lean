module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks and Dean C. Wills,
   "Sums of k-bonacci Numbers", arXiv:2208.01224 (2022-08-02),
   https://arxiv.org/abs/2208.01224 (DOI: https://doi.org/10.1080/00150517.2023.12427409).
   Original paper copyright (c) 2022 Harold R. Parks and Dean C. Wills, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01224.RulerHashMarks

import Mathlib.Data.Fintype.Lattice

/-!
# Long-Tile Shifting and Intersection-Sum Identity

This module formalizes the hash-mark shifting bijection used in the inclusion-exclusion
evaluation of partial sums of $k$-bonacci numbers, proving that the sum of cardinalities of
$i$-fold intersections of long-tile sets equals $\binom{n - ik}{i} 2^{n - i(k+1)}$.

## Main declarations

- `Papers.arxiv_2208_01224.shiftHashUp`, `Papers.arxiv_2208_01224.shiftHashDown`:
  hash-mark shifting maps translating positions upward/downward by $k$ for each marked tile end
  at or to the left of the given coordinate.
- `Papers.arxiv_2208_01224.strictMono_shiftHashUp`,
  `Papers.arxiv_2208_01224.shiftHashUp_injective`,
  `Papers.arxiv_2208_01224.shiftHashDown_shiftHashUp`: monotonicity, injectivity, and left
  cancellation for the upward hash-mark shift.
- `Papers.arxiv_2208_01224.sum_powersetCard_inf_longTileSet`: the intersection-sum identity
  $\sum_{|J| = i} \#(\bigcap_{j \in J} U_j) = \binom{n - ik}{i} 2^{n - i(k + 1)}$.
- `Papers.arxiv_2208_01224.exists_fig_red_marks_witness`: concrete witness for the shifting
  construction at $n = 11$, $k = 3$, $i = 2$.

## Source correspondence

- `K-Nacci-2021-FQR3b-preprint.tex`:
  -  and  (Section 2, lines 434–454, 523–532):
    `Papers.arxiv_2208_01224.shiftHashUp`, `Papers.arxiv_2208_01224.shiftHashDown`,
    `Papers.arxiv_2208_01224.sum_powersetCard_inf_longTileSet`.
  -  (Section 2, Figure 3, lines 465–521):
    `Papers.arxiv_2208_01224.exists_fig_red_marks_witness`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_01224

open scoped Finset

/-! ### Shifted hash marks and intersection-sum identity -/

/-- Shifts a hash-mark position `x` upward by `k` for each dashed mark in `R` at or to the left
of `x`. -/
def shiftHashUp (k : ℕ) (R : Finset ℕ) (x : ℕ) : ℕ :=
  x + #(R.filter (· ≤ x)) * k

/-- Explicit formula for `Papers.arxiv_2208_01224.shiftHashUp`. -/
theorem shiftHashUp_def (k : ℕ) (R : Finset ℕ) (x : ℕ) :
    shiftHashUp k R x = x + #(R.filter (· ≤ x)) * k := by
  simp [shiftHashUp]

/-- Inverse shift of a hash-mark position `y` downward by `k` for each marked position in `J` at
or to the left of `y`. -/
def shiftHashDown (k : ℕ) (J : Finset ℕ) (y : ℕ) : ℕ :=
  y - #(J.filter (· ≤ y)) * k

/-- Explicit formula for `Papers.arxiv_2208_01224.shiftHashDown`. -/
theorem shiftHashDown_def (k : ℕ) (J : Finset ℕ) (y : ℕ) :
    shiftHashDown k J y = y - #(J.filter (· ≤ y)) * k := by
  simp [shiftHashDown]

/-- `shiftHashUp k R` is strictly monotone on `ℕ`. -/
theorem strictMono_shiftHashUp (k : ℕ) (R : Finset ℕ) : StrictMono (shiftHashUp k R) := by
  intro a b hab
  have hsub : R.filter (· ≤ a) ⊆ R.filter (· ≤ b) := by
    intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (le_of_lt hab)⟩
  have hcard : #(R.filter (· ≤ a)) ≤ #(R.filter (· ≤ b)) := Finset.card_le_card hsub
  rw [shiftHashUp_def, shiftHashUp_def]
  exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_right k hcard)

/-- `shiftHashUp k R` is injective on `ℕ`. -/
theorem shiftHashUp_injective (k : ℕ) (R : Finset ℕ) : Function.Injective (shiftHashUp k R) :=
  (strictMono_shiftHashUp k R).injective

/-- Shifting upward by `R` and then downward by the shifted image of `R` recovers `x`. -/
@[simp]
theorem shiftHashDown_shiftHashUp (k : ℕ) (R : Finset ℕ) (x : ℕ) :
    shiftHashDown k (R.image (shiftHashUp k R)) (shiftHashUp k R x) = x := by
  have hfilt :
      (R.image (shiftHashUp k R)).filter (· ≤ shiftHashUp k R x) =
        (R.filter (· ≤ x)).image (shiftHashUp k R) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hle⟩
      exact ⟨r, ⟨hr, (strictMono_shiftHashUp k R).le_iff_le.mp hle⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hle⟩, rfl⟩
      exact ⟨⟨r, hr, rfl⟩, (strictMono_shiftHashUp k R).le_iff_le.mpr hle⟩
  rw [shiftHashDown_def, hfilt, Finset.card_image_of_injective _ (shiftHashUp_injective k R),
    shiftHashUp_def, Nat.add_sub_cancel]

private theorem card_filter_le_mul_lt {k : ℕ} {J : Finset ℕ}
    (hpos : ∀ j ∈ J, k < j) (hsep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂)
    {y : ℕ} (hy : 1 ≤ y) :
    #(J.filter (· ≤ y)) * k < y := by
  set D := J.filter (· ≤ y)
  by_cases hD : D.Nonempty
  · have hmin : 0 + k < D.min' hD := by
      simpa using hpos (D.min' hD) (Finset.mem_filter.mp (Finset.min'_mem D hD)).1
    have hsepD : ∀ j₁ ∈ D, ∀ j₂ ∈ D, j₁ < j₂ → j₁ + k < j₂ :=
      fun j₁ hj₁ j₂ hj₂ hlt ↦
        hsep j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hlt
    have hbound := card_mul_succ_add_le_max' hD hmin hsepD
    have hmax_le : D.max' hD ≤ y := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
    have hcard_pos : 1 ≤ #D := Finset.card_pos.mpr hD
    have hmul : #D * (k + 1) = #D * k + #D := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    rw [hD, Finset.card_empty, zero_mul]
    exact hy

private theorem shiftHashDown_strictMono_on {k : ℕ} {J S : Finset ℕ}
    (hS_pos : ∀ y ∈ S, 1 ≤ y) (hJ_pos : ∀ j ∈ J, k < j)
    (hJ_sep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂)
    (hS_sep : ∀ j ∈ J, ∀ r ∈ S, r < j → r + k < j)
    {y₁ y₂ : ℕ} (hy₁ : y₁ ∈ S) (hy_lt : y₁ < y₂) :
    shiftHashDown k J y₁ < shiftHashDown k J y₂ := by
  let D := J.filter fun j ↦ y₁ < j ∧ j ≤ y₂
  have hpart : J.filter (· ≤ y₂) = J.filter (· ≤ y₁) ∪ D := by
    ext j
    by_cases hj : j ∈ J
    · simp only [D, Finset.mem_union, Finset.mem_filter, hj, true_and]
      omega
    · simp [D, hj]
  have hdisj : Disjoint (J.filter (· ≤ y₁)) D := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj
    simp only [D, Finset.mem_filter] at hj₁ hj
    omega
  have hcard2 : #(J.filter (· ≤ y₂)) = #(J.filter (· ≤ y₁)) + #D := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hc1_lt : #(J.filter (· ≤ y₁)) * k < y₁ :=
    card_filter_le_mul_lt hJ_pos hJ_sep (hS_pos y₁ hy₁)
  rw [shiftHashDown_def, shiftHashDown_def, hcard2, Nat.add_mul]
  by_cases hD : D.Nonempty
  · have hmin : y₁ + k < D.min' hD := by
      have hm := Finset.mem_filter.mp (Finset.min'_mem D hD)
      exact hS_sep _ hm.1 y₁ hy₁ hm.2.1
    have hsepD : ∀ j₁ ∈ D, ∀ j₂ ∈ D, j₁ < j₂ → j₁ + k < j₂ :=
      fun j₁ hj₁ j₂ hj₂ hlt ↦
        hJ_sep j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hlt
    have hbound := card_mul_succ_add_le_max' hD hmin hsepD
    have hmax_le : D.max' hD ≤ y₂ := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2.2
    have hcard_pos : 1 ≤ #D := Finset.card_pos.mpr hD
    have hmul : #D * (k + 1) = #D * k + #D := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    rw [hD, Finset.card_empty, zero_mul, add_zero]
    omega

private theorem shiftHashDown_le_sub {k n : ℕ} {J S : Finset ℕ}
    (hJ_sub : J ⊆ Finset.Icc 1 n)
    (hJ_sep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂)
    (hS_sep : ∀ j ∈ J, ∀ r ∈ S, r < j → r + k < j)
    {y : ℕ} (hy : y ∈ S) (hy_le : y ≤ n) :
    shiftHashDown k J y ≤ n - #J * k := by
  let D := J.filter (y < ·)
  have hpart : J = J.filter (· ≤ y) ∪ D := by
    ext j
    by_cases hj : j ∈ J
    · simp only [D, Finset.mem_union, Finset.mem_filter, hj, true_and, true_iff]
      omega
    · simp [D, hj]
  have hdisj : Disjoint (J.filter (· ≤ y)) D := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj
    simp only [D, Finset.mem_filter] at hj₁ hj
    omega
  have hcardJ : #J = #(J.filter (· ≤ y)) + #D := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
  rw [shiftHashDown_def, hcardJ, Nat.add_mul]
  by_cases hD : D.Nonempty
  · have hmin : y + k < D.min' hD := by
      have hm := Finset.mem_filter.mp (Finset.min'_mem D hD)
      exact hS_sep _ hm.1 y hy hm.2
    have hsepD : ∀ j₁ ∈ D, ∀ j₂ ∈ D, j₁ < j₂ → j₁ + k < j₂ :=
      fun j₁ hj₁ j₂ hj₂ hlt ↦
        hJ_sep j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hlt
    have hbound := card_mul_succ_add_le_max' hD hmin hsepD
    have hmax_le : D.max' hD ≤ n :=
      (Finset.mem_Icc.mp (hJ_sub (Finset.mem_filter.mp (Finset.max'_mem D hD)).1)).2
    have hmul : #D * (k + 1) = #D * k + #D := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    rw [hD, Finset.card_empty, zero_mul, add_zero]
    omega

private theorem shiftHashUp_shiftHashDown {k : ℕ} {J S : Finset ℕ}
    (hJ_sub : J ⊆ S) (hS_pos : ∀ y ∈ S, 1 ≤ y) (hJ_pos : ∀ j ∈ J, k < j)
    (hJ_sep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ < j₂ → j₁ + k < j₂)
    (hS_sep : ∀ j ∈ J, ∀ r ∈ S, r < j → r + k < j)
    {y : ℕ} (hy : y ∈ S) :
    shiftHashUp k (J.image (shiftHashDown k J)) (shiftHashDown k J y) = y := by
  have hfilt :
      (J.image (shiftHashDown k J)).filter (· ≤ shiftHashDown k J y) =
        (J.filter (· ≤ y)).image (shiftHashDown k J) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hle⟩
      refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      by_contra hlt
      have hgt : y < j := lt_of_not_ge hlt
      have hstrict :=
        shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep hy hgt
      omega
    · rintro ⟨j, ⟨hj, hle⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep (hJ_sub hj) hlt)
  have hinj : (J.filter (· ≤ y) : Set ℕ).InjOn (shiftHashDown k J) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hJ_sub (Finset.mem_filter.mp hj₁).1
    have h2 := hJ_sub (Finset.mem_filter.mp hj₂).1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact ((ne_of_lt (shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep h1 hlt)) heq).elim
    · rfl
    · exact ((ne_of_gt (shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep h2 hgt)) heq).elim
  have hc_lt : #(J.filter (· ≤ y)) * k < y :=
    card_filter_le_mul_lt hJ_pos hJ_sep (hS_pos y hy)
  rw [shiftHashUp_def, hfilt, Finset.card_image_of_injOn hinj, shiftHashDown_def]
  omega

/-- For each $i \in \mathbb{N}$, the sum over all $i$-element subsets $J \subseteq \{1, \dots, n\}$
of the cardinalities of $\bigcap_{j \in J} U_j$ equals $\binom{n - ik}{i} 2^{n - i(k+1)}$. -/
theorem sum_powersetCard_inf_longTileSet (k n i : ℕ) :
    ∑ J ∈ (Finset.Icc 1 n).powersetCard i, #(J.inf (longTileSet k n)) =
      (n - i * k).choose i * 2 ^ (n - i * (k + 1)) := by
  by_cases hbound : i * (k + 1) ≤ n
  · have hmul_eq : i * (k + 1) = i * k + i := by rw [Nat.mul_add, Nat.mul_one]
    let A : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
      ((Finset.Icc 1 (n - i * k)).powersetCard i).sigma fun R ↦
        ((Finset.Icc 1 (n - i * k)) \ R).powerset
    let B : Finset (Σ _ : Finset ℕ, Σ m : Fin (n + 1), Composition m.1) :=
      ((Finset.Icc 1 n).powersetCard i).sigma fun J ↦ J.inf (longTileSet k n)
    have hA_card : #A = (n - i * k).choose i * 2 ^ (n - i * (k + 1)) := by
      rw [Finset.card_sigma]
      have hconst :
          ∑ R ∈ (Finset.Icc 1 (n - i * k)).powersetCard i,
              #(((Finset.Icc 1 (n - i * k)) \ R).powerset) =
            ∑ _R ∈ (Finset.Icc 1 (n - i * k)).powersetCard i, 2 ^ (n - i * (k + 1)) := by
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        rw [Finset.mem_powersetCard] at hR
        rw [Finset.card_powerset, Finset.card_sdiff_of_subset hR.1, Nat.card_Icc, hR.2]
        have hsub : n - i * k + 1 - 1 - i = n - i * (k + 1) := by omega
        rw [hsub]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc]
      have hsub2 : n - i * k + 1 - 1 = n - i * k := by omega
      rw [hsub2, smul_eq_mul]
    have hB_card :
        #B = ∑ J ∈ (Finset.Icc 1 n).powersetCard i, #(J.inf (longTileSet k n)) :=
      Finset.card_sigma _ _
    rw [← hB_card, ← hA_card]
    have hi_sub :
        ∀ p ∈ A, (p.1 ∪ p.2).image (shiftHashUp k p.1) ⊆ Finset.Icc 1 n := by
      intro p hp
      rcases p with ⟨R, M⟩
      simp only [A, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.subset_sdiff] at hp
      rcases hp with ⟨⟨hR_sub, hR_card⟩, ⟨hM_sub, _⟩⟩
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx_Icc : x ∈ Finset.Icc 1 (n - i * k) := by
        rcases Finset.mem_union.mp hx with hxR | hxM
        · exact hR_sub hxR
        · exact hM_sub hxM
      rw [Finset.mem_Icc] at hx_Icc ⊢
      have hc_le : #(R.filter (· ≤ x)) ≤ i := hR_card ▸ Finset.card_filter_le R (· ≤ x)
      rw [shiftHashUp_def]
      dsimp only
      have hmul_le : #(R.filter (· ≤ x)) * k ≤ i * k := Nat.mul_le_mul_right k hc_le
      have hik : i * k ≤ n := by
        rw [hmul_eq] at hbound
        omega
      omega
    symm
    refine Finset.card_bij'
      (fun p hp ↦ ⟨p.1.image (shiftHashUp k p.1),
        (rulerTilingHashEquiv n).symm ⟨_, Finset.mem_powerset.mpr (hi_sub p hp)⟩⟩)
      (fun q _ ↦ ⟨q.1.image (shiftHashDown k q.1),
        ((hashMarks q.2).image (shiftHashDown k q.1)) \ (q.1.image (shiftHashDown k q.1))⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      have hp0 := hp
      rcases p with ⟨R, M⟩
      simp only [A, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.subset_sdiff] at hp
      rcases hp with ⟨⟨hR_sub, hR_card⟩, ⟨hM_sub, _⟩⟩
      set J := R.image (shiftHashUp k R)
      set S := (R ∪ M).image (shiftHashUp k R)
      set t := (rulerTilingHashEquiv n).symm ⟨S, Finset.mem_powerset.mpr (hi_sub ⟨R, M⟩ hp0)⟩
      have ht_hash : hashMarks t = S := hashMarks_rulerTilingHashEquiv_symm n _
      have hJ_sub_S : J ⊆ S := Finset.image_subset_image Finset.subset_union_left
      have hJ_Icc : J ⊆ Finset.Icc 1 n := hJ_sub_S.trans (hi_sub ⟨R, M⟩ hp0)
      have hJ_card : #J = i := by
        rw [Finset.card_image_of_injective _ (shiftHashUp_injective k R), hR_card]
      simp only [B, Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨hJ_Icc, hJ_card⟩, ?_⟩
      rw [Finset.mem_inf]
      intro j hj
      rw [mem_longTileSet_iff_hashMarks, ht_hash]
      refine ⟨hJ_sub_S hj, ?_, ?_⟩
      · rw [Finset.mem_image] at hj
        rcases hj with ⟨r, hrR, rfl⟩
        have hr_Icc : r ∈ Finset.Icc 1 (n - i * k) := hR_sub hrR
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_Icc).1
        have hr_filt : r ∈ R.filter (· ≤ r) := Finset.mem_filter.mpr ⟨hrR, le_rfl⟩
        have hc1 : 1 ≤ #(R.filter (· ≤ r)) := Finset.card_pos.mpr ⟨r, hr_filt⟩
        have hk_le : k ≤ #(R.filter (· ≤ r)) * k := by
          simpa using Nat.mul_le_mul_right k hc1
        rw [shiftHashUp_def]
        omega
      · intro y hy hy_lt
        rw [Finset.mem_image] at hj hy
        rcases hj with ⟨r, hrR, rfl⟩
        rcases hy with ⟨x, _, rfl⟩
        have hxr : x < r := (strictMono_shiftHashUp k R).lt_iff_lt.mp hy_lt
        have hsub : R.filter (· ≤ x) ⊆ (R.filter (· ≤ r)).erase r := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_erase] at hz ⊢
          exact ⟨by omega, hz.1, le_trans hz.2 (le_of_lt hxr)⟩
        have hmem_rr : r ∈ R.filter (· ≤ r) := Finset.mem_filter.mpr ⟨hrR, le_rfl⟩
        have hcard_lt : #(R.filter (· ≤ x)) + 1 ≤ #(R.filter (· ≤ r)) := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem_rr] at h1
          have hc_pos : 1 ≤ #(R.filter (· ≤ r)) := Finset.card_pos.mpr ⟨r, hmem_rr⟩
          omega
        rw [shiftHashUp_def, shiftHashUp_def]
        have hmul : (#(R.filter (· ≤ x)) + 1) * k ≤ #(R.filter (· ≤ r)) * k :=
          Nat.mul_le_mul_right k hcard_lt
        have hadd : #(R.filter (· ≤ x)) * k + k = (#(R.filter (· ≤ x)) + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    · intro q hq
      rcases q with ⟨J, t⟩
      simp only [B, Finset.mem_sigma, Finset.mem_powersetCard] at hq
      rcases hq with ⟨⟨hJ_Icc, hJ_card⟩, ht_inf⟩
      have hcond := nonempty_inf_longTileSet_conditions hJ_Icc ⟨t, ht_inf⟩
      have hJ_pos := hcond.1
      have hJ_sep := hcond.2.1
      rw [Finset.mem_inf] at ht_inf
      set S := hashMarks t
      have hS_Icc : S ⊆ Finset.Icc 1 n := hashMarks_subset_Icc t
      have hS_pos : ∀ y ∈ S, 1 ≤ y := fun y hy ↦ (Finset.mem_Icc.mp (hS_Icc hy)).1
      have hJ_sub_S : J ⊆ S := fun j hj ↦ (mem_longTileSet_iff_hashMarks.mp (ht_inf j hj)).1
      have hS_sep : ∀ j ∈ J, ∀ r ∈ S, r < j → r + k < j :=
        fun j hj r hr hlt ↦ (mem_longTileSet_iff_hashMarks.mp (ht_inf j hj)).2.2 r hr hlt
      set R := J.image (shiftHashDown k J)
      have hinjJ : (J : Set ℕ).InjOn (shiftHashDown k J) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exact ((ne_of_lt (shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep
            (hJ_sub_S hj₁) hlt)) heq).elim
        · rfl
        · exact ((ne_of_gt (shiftHashDown_strictMono_on hS_pos hJ_pos hJ_sep hS_sep
            (hJ_sub_S hj₂) hgt)) heq).elim
      have hR_card : #R = i := by
        rw [Finset.card_image_of_injOn hinjJ, hJ_card]
      have hS_down_Icc : S.image (shiftHashDown k J) ⊆ Finset.Icc 1 (n - i * k) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨y, hyS, rfl⟩
        have hy_Icc := hS_Icc hyS
        rw [Finset.mem_Icc] at hy_Icc ⊢
        have hc_lt : #(J.filter (· ≤ y)) * k < y :=
          card_filter_le_mul_lt hJ_pos hJ_sep hy_Icc.1
        have hle_sub := shiftHashDown_le_sub hJ_Icc hJ_sep hS_sep hyS hy_Icc.2
        rw [hJ_card, shiftHashDown_def] at hle_sub
        rw [shiftHashDown_def]
        omega
      have hR_Icc : R ⊆ Finset.Icc 1 (n - i * k) :=
        (Finset.image_subset_image hJ_sub_S).trans hS_down_Icc
      simp only [A, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
      refine ⟨⟨hR_Icc, hR_card⟩, ?_⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hS_down_Icc hx.1, hx.2⟩
    · intro p hp
      rcases p with ⟨R, M⟩
      simp only [A, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
        Finset.subset_sdiff] at hp
      rcases hp with ⟨_, ⟨_, hdisj⟩⟩
      set J := R.image (shiftHashUp k R)
      set S := (R ∪ M).image (shiftHashUp k R)
      have hhash :
          hashMarks ((rulerTilingHashEquiv n).symm
            ⟨S, Finset.mem_powerset.mpr (hi_sub ⟨R, M⟩ hp)⟩) = S :=
        hashMarks_rulerTilingHashEquiv_symm n _
      have h1 : J.image (shiftHashDown k J) = R := by
        ext x
        simp only [J, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          rw [shiftHashDown_shiftHashUp]
          exact hr
        · intro hx
          exact ⟨shiftHashUp k R x, ⟨x, hx, rfl⟩, shiftHashDown_shiftHashUp k R x⟩
      have h2 : (S.image (shiftHashDown k J)) \ (J.image (shiftHashDown k J)) = M := by
        rw [h1]
        have hS_down : S.image (shiftHashDown k J) = R ∪ M := by
          ext x
          simp only [S, J, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            rw [shiftHashDown_shiftHashUp]
            exact hy
          · intro hx
            exact ⟨shiftHashUp k R x, ⟨x, hx, rfl⟩, shiftHashDown_shiftHashUp k R x⟩
        rw [hS_down, Finset.union_sdiff_cancel_left hdisj.symm]
      refine Sigma.ext h1 (heq_of_eq ?_)
      simpa [hhash] using h2
    · intro q hq
      rcases q with ⟨J, t⟩
      simp only [B, Finset.mem_sigma, Finset.mem_powersetCard] at hq
      rcases hq with ⟨⟨hJ_Icc, hJ_card⟩, ht_inf⟩
      have hcond := nonempty_inf_longTileSet_conditions hJ_Icc ⟨t, ht_inf⟩
      have hJ_pos := hcond.1
      have hJ_sep := hcond.2.1
      rw [Finset.mem_inf] at ht_inf
      set S := hashMarks t
      have hS_Icc : S ⊆ Finset.Icc 1 n := hashMarks_subset_Icc t
      have hS_pos : ∀ y ∈ S, 1 ≤ y := fun y hy ↦ (Finset.mem_Icc.mp (hS_Icc hy)).1
      have hJ_sub_S : J ⊆ S := fun j hj ↦ (mem_longTileSet_iff_hashMarks.mp (ht_inf j hj)).1
      have hS_sep : ∀ j ∈ J, ∀ r ∈ S, r < j → r + k < j :=
        fun j hj r hr hlt ↦ (mem_longTileSet_iff_hashMarks.mp (ht_inf j hj)).2.2 r hr hlt
      set R := J.image (shiftHashDown k J)
      set S' := S.image (shiftHashDown k J)
      have hR_sub_S' : R ⊆ S' := Finset.image_subset_image hJ_sub_S
      have h1 : R.image (shiftHashUp k R) = J := by
        ext j
        simp only [R, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨j₀, hj₀, rfl⟩, rfl⟩
          rw [shiftHashUp_shiftHashDown hJ_sub_S hS_pos hJ_pos hJ_sep hS_sep (hJ_sub_S hj₀)]
          exact hj₀
        · intro hj
          exact ⟨shiftHashDown k J j, ⟨j, hj, rfl⟩,
            shiftHashUp_shiftHashDown hJ_sub_S hS_pos hJ_pos hJ_sep hS_sep (hJ_sub_S hj)⟩
      have h2 : (R ∪ (S' \ R)).image (shiftHashUp k R) = S := by
        rw [Finset.union_sdiff_of_subset hR_sub_S']
        ext y
        simp only [S', R, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
          rw [shiftHashUp_shiftHashDown hJ_sub_S hS_pos hJ_pos hJ_sep hS_sep hy₀]
          exact hy₀
        · intro hy
          exact ⟨shiftHashDown k J y, ⟨y, hy, rfl⟩,
            shiftHashUp_shiftHashDown hJ_sub_S hS_pos hJ_pos hJ_sep hS_sep hy⟩
      refine Sigma.ext h1 (heq_of_eq ?_)
      have hS_sub : (R ∪ (S' \ R)).image (shiftHashUp k R) ⊆ Finset.Icc 1 n := by
        rw [h2]
        exact hS_Icc
      have hsub_eq :
          (⟨(R ∪ (S' \ R)).image (shiftHashUp k R),
              Finset.mem_powerset.mpr hS_sub⟩ : ↥((Finset.Icc 1 n).powerset)) =
            rulerTilingHashEquiv n t := by
        apply Subtype.ext
        simpa [rulerTilingHashEquiv_apply, S] using h2
      rw [hsub_eq, Equiv.symm_apply_apply]
  · have hsum0 :
        ∑ J ∈ (Finset.Icc 1 n).powersetCard i, #(J.inf (longTileSet k n)) = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      rw [Finset.mem_powersetCard] at hJ
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have hle := (nonempty_inf_longTileSet_conditions hJ.1 ⟨t, ht⟩).2.2
      rw [hJ.2] at hle
      exact hbound hle
    have hlt : n - i * k < i := by
      have hi_pos : 0 < i := by
        by_contra hi0
        have hi_eq : i = 0 := by omega
        subst hi_eq
        simp at hbound
      have hmul_eq : i * (k + 1) = i * k + i := by rw [Nat.mul_add, Nat.mul_one]
      have hlt_add : n < i * k + i := hmul_eq ▸ Nat.lt_of_not_ge hbound
      omega
    rw [hsum0, Nat.choose_eq_zero_of_lt hlt, zero_mul]

/-! ### Concrete witness for the dashed-mark shifting construction -/

/-- Concrete witness for the dashed-hash-mark shifting construction with $n = 11$, $k = 3$, and
$i = 2$: starting from dashed marks $R = \{2, 4\}$ and normal mark $M = \{3\}$ on a length-$5$
ruler (giving preimage `[2, 1, 1]` of total length $4 \le 5$), shifting up produces marked
positions $\{5, 10\}$ and tiling `[5, 1, 4]` of total length $10 \le 11$ in
`longTileSet 3 11 5 ∩ longTileSet 3 11 10`. -/
theorem exists_fig_red_marks_witness :
    ∃ (t₀ : Σ m : Fin 6, Composition m.1) (t : Σ m : Fin 12, Composition m.1),
      let R : Finset ℕ := {2, 4}
      let M : Finset ℕ := {3}
      R ∈ (Finset.Icc 1 (11 - 2 * 3)).powersetCard 2 ∧
      M ∈ ((Finset.Icc 1 (11 - 2 * 3)) \ R).powerset ∧
      t₀.1.1 = 4 ∧ t₀.2.blocks = [2, 1, 1] ∧
      hashMarks t₀ = R ∪ M ∧
      R.image (shiftHashUp 3 R) = {5, 10} ∧
      (R ∪ M).image (shiftHashUp 3 R) = hashMarks t ∧
      t.1.1 = 10 ∧ t.2.blocks = [5, 1, 4] ∧
      t ∈ longTileSet 3 11 5 ∩ longTileSet 3 11 10 ∧
      (hashMarks t).image (shiftHashDown 3 {5, 10}) = hashMarks t₀ := by
  let t₀ : Σ m : Fin 6, Composition m.1 := ⟨4, ⟨[2, 1, 1], by decide, by decide⟩⟩
  let t : Σ m : Fin 12, Composition m.1 := ⟨10, ⟨[5, 1, 4], by decide, by decide⟩⟩
  refine ⟨t₀, t, ?_⟩
  simp only [Finset.mem_powersetCard, Finset.mem_powerset, Finset.mem_inter, mem_longTileSet_iff,
    hashMarks_def]
  decide

end Papers.arxiv_2208_01224
