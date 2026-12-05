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

public import Papers.arxiv_2211_04081.DifferenceSlices
public import Papers.arxiv_2211_04081.BlockMatching

import Papers.arxiv_2211_04081.SliceArithmetic
import Mathlib.Tactic.Positivity

/-!
# Distinct Setwise Differences in `t`-Intersecting Uniform Set Families

Upper bounds on the number of distinct setwise differences `#(ℱ \\ ℱ)` for `k`-uniform
`t`-intersecting families, formalizing Section 3 and the main theorems of Jagannath Bhanja and
Sayan Goswami, *A note on distinct differences in $t$-intersecting families* (`arXiv:2211.04081v1`),
together with tightness witnesses and counterexamples clarifying the intermediate slice bounds,
using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_04081.mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting`
  and `Papers.arxiv_2211_04081.card_diffs_slice_lt_one_sub_inv_mul_choose_real`: strict upper
  bound `#((ℱ \\ ℱ) # (k - t)) < (1 - 1 / (k + t + 3)) * (n - t).choose (k - t)` on the top
  difference slice of a non-`t`-star `k`-uniform `t`-intersecting family above
  `distinctDiffThreshold k t`.
- `Papers.arxiv_2211_04081.exists_counterexample_top_slice_bound_of_setMatchingNum_lt`: concrete
  `Fin 8` witness (`(n, k, t) = (8, 3, 2)`) showing that replacing
  `¬ Set.IsTriviallyTIntersecting t` with the matching bound
  `setMatchingNum ((ℱ \\ ℱ) # (k - t)) < k + t + 2` alone admits `t`-stars exceeding
  `(1 - 1 / (k + t + 3)) * (n - t).choose (k - t)`.
- `Papers.arxiv_2211_04081.card_diffs_slice_le_choose_pred_add`,
  `Papers.arxiv_2211_04081.diffs_slice_one_akFirstFamily_eq_powersetCard_one`,
  `Papers.arxiv_2211_04081.card_diffs_slice_one_akFirstFamily`,
  `Papers.arxiv_2211_04081.exists_counterexample_lower_slice_bound`: Pascal form of the `t = 1`
  lower-slice bound, exact `1`-slice evaluation
  `(akFirstFamily X t (t + 2) \\ akFirstFamily X t (t + 2)) # 1 = univ.powersetCard 1`, and
  concrete `Fin 18` witness (`(n, k, t, ℓ) = (18, 4, 2, 1)`) showing that
  `#((ℱ \\ ℱ) # ℓ) ≤ (n - t + 1).choose ℓ` need not hold for `t ≥ 2`.
- `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_distinctDiffThreshold_le`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_sized_isTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_sized_isTIntersecting_int_floor`: main
  upper bound `#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ` on `[Fintype α]` and
  `Fin n` (in both natural-floor and signed integer-floor `zpow` forms).
- `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_sub_one_of_sized_intersecting`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_pred_of_sized_intersecting`: Frankl's `t = 1`
  distinct-difference bound for `k`-uniform intersecting families on `Fin n` when
  `k * (k + 3) ≤ n`.
- `Papers.arxiv_2211_04081.exists_sized_isTIntersecting_card_diffs_eq_sum_choose`,
  `Papers.arxiv_2211_04081.exists_nontrivial_isTIntersecting_witness_main_theorem`: exact
  attainment of the upper bound by full `t`-stars and a non-`t`-star `Fin 18` witness satisfying
  strict inequality.

## Source correspondence

From `main.tex` (`arXiv:2211.04081v1`):
- :
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_pred_of_sized_intersecting`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_sub_one_of_sized_intersecting`.
- :
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_sized_isTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_sized_isTIntersecting_int_floor`,
  `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_distinctDiffThreshold_le`,
  `Papers.arxiv_2211_04081.exists_sized_isTIntersecting_card_diffs_eq_sum_choose`,
  `Papers.arxiv_2211_04081.exists_nontrivial_isTIntersecting_witness_main_theorem`.
- :
`Papers.arxiv_2211_04081.mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting`,
  `Papers.arxiv_2211_04081.card_diffs_slice_lt_one_sub_inv_mul_choose_real`,
  `Papers.arxiv_2211_04081.exists_counterexample_top_slice_bound_of_setMatchingNum_lt`.
- : `Papers.arxiv_2211_04081.card_diffs_slice_le_choose_pred_add`,
  `Papers.arxiv_2211_04081.diffs_slice_one_akFirstFamily_eq_powersetCard_one`,
  `Papers.arxiv_2211_04081.card_diffs_slice_one_akFirstFamily`,
  `Papers.arxiv_2211_04081.exists_counterexample_lower_slice_bound`.

## Formalization Notes

1. In Section 3 (`main.tex` lines 151–167, `arXiv:2211.04081v1`), reducing to families with
   `setMatchingNum ((ℱ \\ ℱ) # (k - t)) < k + t + 2` alone does not exclude full `t`-stars when
   `(n - t).choose (k - t) < k + t + 2`; at `(n, k, t) = (8, 3, 2)`, the full `2`-star
   `trivialIntersectingStar {0, 1} 3` has `setMatchingNum ((ℱ \\ ℱ) # 1) = 6 < 7` while
   `#((ℱ \\ ℱ) # 1) = 6 > 42 / 8`
   (`Papers.arxiv_2211_04081.exists_counterexample_top_slice_bound_of_setMatchingNum_lt`).
   Assuming `¬ (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t` yields the sharpened matching
   bound `setMatchingNum ((ℱ \\ ℱ) # (k - t)) ≤ k + 2`, under which  holds
   for all parameters
   (`Papers.arxiv_2211_04081.card_diffs_slice_lt_one_sub_inv_mul_choose_real`), while `t`-stars
   satisfy  directly
   (`Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_isTriviallyTIntersecting`).
2. In Section 3 (`main.tex` lines 174–178, , `arXiv:2211.04081v1`), the
   intermediate bound `|\mathcal{D}^{(\ell)}(\mathcal{F})| \le \binom{n - t + 1}{\ell}` holds at
   `t = 1` (`Papers.arxiv_2211_04081.card_diffs_slice_le_choose_pred_add`) because
   `\binom{n}{\ell} = \binom{n - 1}{\ell} + \binom{n - 1}{\ell - 1}`, whereas for `t ≥ 2` it need
   not hold even for non-`t`-star `t`-intersecting families above `distinctDiffThreshold k t`: at
   `(n, k, t, ℓ) = (18, 4, 2, 1)`, `akFirstFamily (finBlockArc 18 4 0) 2 4` satisfies all hypotheses
   with `#((ℱ \\ ℱ) # 1) = 18 > 17 = (18 - 2 + 1).choose 1`
   (`Papers.arxiv_2211_04081.exists_counterexample_lower_slice_bound`). Combining the universal
   bound `#((ℱ \\ ℱ) # ℓ) ≤ n.choose ℓ` with
   `Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le` establishes
    unconditionally across all parameters.
-/

public section

namespace Papers.arxiv_2211_04081

open Finset
open scoped Finset FinsetFamily

/-! ### 1. Top difference-slice bound and matching-only counterexample -/

section TopSliceBound

/-- For `1 ≤ t < k` and `distinctDiffThreshold k t ≤ n`, every `k`-sized `t`-intersecting family
`ℱ` on `Fin n` that is not a `t`-star satisfies the strict integer top-slice inequality
`(k + t + 3) * #((ℱ \\ ℱ) # (k - t)) < (k + t + 2) * (n - t).choose (k - t)`. -/
theorem mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting
    {n k t : ℕ} {ℱ : Finset (Finset (Fin n))} (ht : 1 ≤ t) (htk : t < k)
    (hn : distinctDiffThreshold k t ≤ n)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hnot : ¬ (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t) :
    (k + t + 3) * #((ℱ \\ ℱ) # (k - t)) < (k + t + 2) * (n - t).choose (k - t) := by
  have hm : setMatchingNum ((ℱ \\ ℱ) # (k - t)) ≤ k + 2 := by
    by_contra hlt
    exact hnot (isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice hsz hint (by omega))
  have h𝒜sz : (((ℱ \\ ℱ) # (k - t)) : Set (Finset (Fin n))).Sized (k - t) :=
    fun _D hD ↦ (mem_slice.mp hD).2
  set M := (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))
  have hM : M * (k - t) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    calc M * (k - t)
        = (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)) := by ring
      _ = distinctDiffThreshold k t := (distinctDiffThreshold_def k t).symm
      _ ≤ n := hn
  have hle : M * #((ℱ \\ ℱ) # (k - t)) ≤ (k + 2) * n.choose (k - t) := by
    simpa only [Fintype.card_fin] using
      mul_card_le_mul_choose_of_sized_setMatchingNum_le (by omega : 1 ≤ k - t) h𝒜sz hM hm
  exact mul_lt_mul_choose_sub_of_mul_le ht htk hn hle

/-- Real-valued top difference-slice upper bound: for `1 ≤ t < k` and
`distinctDiffThreshold k t ≤ n`, every `k`-sized `t`-intersecting family `ℱ` on `Fin n` that is not
a `t`-star satisfies
`(#((ℱ \\ ℱ) # (k - t)) : ℝ) < (1 - 1 / (k + t + 3 : ℝ)) * ((n - t).choose (k - t) : ℝ)`. -/
theorem card_diffs_slice_lt_one_sub_inv_mul_choose_real
    {n k t : ℕ} {ℱ : Finset (Finset (Fin n))} (ht : 1 ≤ t) (htk : t < k)
    (hn : distinctDiffThreshold k t ≤ n)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hnot : ¬ (ℱ : Set (Finset (Fin n))).IsTriviallyTIntersecting t) :
    (#((ℱ \\ ℱ) # (k - t)) : ℝ) <
      (1 - 1 / (k + t + 3 : ℝ)) * ((n - t).choose (k - t) : ℝ) := by
  have hnat :=
    mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting ht htk hn hsz hint hnot
  have hreal : ((k + t + 3 : ℕ) : ℝ) * (#((ℱ \\ ℱ) # (k - t)) : ℝ) <
      ((k + t + 2 : ℕ) : ℝ) * ((n - t).choose (k - t) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (k : ℝ) + t + 3 := by positivity
  have hrhs : (1 - 1 / (k + t + 3 : ℝ)) * ((n - t).choose (k - t) : ℝ) =
      (((k : ℝ) + t + 2) * ((n - t).choose (k - t) : ℝ)) / ((k : ℝ) + t + 3) := by
    field_simp
    ring
  rw [hrhs, lt_div_iff₀ hpos]
  push_cast at hreal
  linarith

/-- Concrete counterexample at `(n, k, t) = (8, 3, 2)` showing that the condition
`setMatchingNum ((ℱ \\ ℱ) # (k - t)) < k + t + 2` alone (without excluding `t`-stars) does not
imply `(#((ℱ \\ ℱ) # (k - t)) : ℝ) < (1 - 1 / (k + t + 3 : ℝ)) * (n - t).choose (k - t)`:
the full `2`-star `trivialIntersectingStar {0, 1} 3` on `Fin 8` satisfies
`setMatchingNum ((ℱ \\ ℱ) # 1) < 7` while `#((ℱ \\ ℱ) # 1) = 6 > 42 / 8`. -/
theorem exists_counterexample_top_slice_bound_of_setMatchingNum_lt :
    ∃ ℱ : Finset (Finset (Fin 8)),
      (ℱ : Set (Finset (Fin 8))).Sized 3 ∧
      (ℱ : Set (Finset (Fin 8))).IsTIntersecting 2 ∧
      distinctDiffThreshold 3 2 ≤ 8 ∧
      setMatchingNum ((ℱ \\ ℱ) # (3 - 2)) < 3 + 2 + 2 ∧
      (1 - 1 / (3 + 2 + 3 : ℝ)) * ((8 - 2).choose (3 - 2) : ℝ) <
        (#((ℱ \\ ℱ) # (3 - 2)) : ℝ) := by
  let X : Finset (Fin 8) := {0, 1}
  have hX : #X = 2 := card_pair (by decide : (0 : Fin 8) ≠ 1)
  let ℱ : Finset (Finset (Fin 8)) := trivialIntersectingStar X 3
  have hsz : (ℱ : Set (Finset (Fin 8))).Sized 3 := sized_trivialIntersectingStar X 3
  have hint : (ℱ : Set (Finset (Fin 8))).IsTIntersecting 2 :=
    (isTriviallyTIntersecting_trivialIntersectingStar hX 3).isTIntersecting
  have hthr : distinctDiffThreshold 3 2 ≤ 8 := by
    rw [distinctDiffThreshold_def]
    norm_num
  have htot : #(ℱ \\ ℱ) = 7 := by
    have heq := (card_diffs_trivialIntersectingStar_eq_sum_choose_iff hX (by norm_num : 2 ≤ 3)
      (by simp : 3 ≤ Fintype.card (Fin 8))).mpr (by simp)
    have h7 : ∑ ℓ ∈ range (3 - 2 + 1), (8 - 2).choose ℓ = 7 := by decide
    simpa [ℱ, h7] using heq
  have hsum : #(ℱ \\ ℱ) = #((ℱ \\ ℱ) # 0) + #((ℱ \\ ℱ) # 1) := by
    rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz hint]
    simp [sum_range_succ]
  have h0 : #((ℱ \\ ℱ) # 0) ≤ 1 := by
    simpa using card_diffs_slice_zero_le ℱ 0
  have h1_le : #((ℱ \\ ℱ) # 1) ≤ 6 := by
    have hsub := card_le_card (diffs_slice_subset_powersetCard_sdiff_of_subset
      (ℱ := ℱ) (X := X) (fun _F hF ↦ (mem_trivialIntersectingStar.mp hF).2) 1)
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin,
      hX] at hsub
    simpa using hsub
  have h1 : #((ℱ \\ ℱ) # (3 - 2)) = 6 := by
    change #((ℱ \\ ℱ) # 1) = 6
    omega
  have hm_le : setMatchingNum ((ℱ \\ ℱ) # (3 - 2)) ≤ #((ℱ \\ ℱ) # (3 - 2)) :=
    setMatchingNum_le_iff.mpr fun _M hM ↦ card_le_card hM.1
  refine ⟨ℱ, hsz, hint, hthr, by omega, ?_⟩
  rw [h1]
  norm_num

end TopSliceBound

/-! ### 2. Lower difference-slice bound (`t = 1`) and `t ≥ 2` counterexample -/

section LowerSliceBound

/-- Pascal decomposition of the universal slice bound at `t = 1`: for `1 ≤ n` and `1 ≤ ℓ`, every
family `ℱ` on `Fin n` satisfies `#((ℱ \\ ℱ) # ℓ) ≤ (n - 1).choose ℓ + (n - 1).choose (ℓ - 1)`. -/
theorem card_diffs_slice_le_choose_pred_add {n ℓ : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    #((ℱ \\ ℱ) # ℓ) ≤ (n - 1).choose ℓ + (n - 1).choose (ℓ - 1) := by
  have hle : #((ℱ \\ ℱ) # ℓ) ≤ n.choose ℓ := by
    simpa only [Fintype.card_fin] using card_diffs_slice_le_choose ℱ ℓ
  have hpascal : n.choose ℓ = (n - 1).choose ℓ + (n - 1).choose (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, ← Nat.sub_add_cancel hℓ]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ, add_comm]
  exact hle.trans_eq hpascal

/-- For any `X : Finset α` with `#X = t + 2` on a finite type `α` satisfying
`t + 4 ≤ Fintype.card α`, every singleton `{x}` occurs as a setwise difference in the
Ahlswede–Khachatrian family `akFirstFamily X t (t + 2)`, so its `1`-slice equals
`(univ : Finset α).powersetCard 1`. -/
theorem diffs_slice_one_akFirstFamily_eq_powersetCard_one {α : Type*} [Fintype α]
    [DecidableEq α] {X : Finset α} {t : ℕ} (hX : #X = t + 2)
    (hn : t + 4 ≤ Fintype.card α) :
    (akFirstFamily X t (t + 2) \\ akFirstFamily X t (t + 2)) # 1 =
      (univ : Finset α).powersetCard 1 := by
  set ℱ := akFirstFamily X t (t + 2)
  refine Subset.antisymm (fun D hD ↦ mem_powersetCard.mpr ⟨subset_univ D, (mem_slice.mp hD).2⟩)
    fun D hD ↦ ?_
  obtain ⟨_, hD1⟩ := mem_powersetCard.mp hD
  obtain ⟨x, rfl⟩ := card_eq_one.mp hD1
  rw [mem_diffs_slice_iff]
  refine ⟨card_singleton x, ?_⟩
  have hUX : #(univ \ X) = Fintype.card α - (t + 2) := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  by_cases hxX : x ∈ X
  · have hXe : #(X.erase x) = t + 1 := by
      rw [card_erase_of_mem hxX, hX]
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(X.erase x))
    have hyX : y ∈ X := mem_of_mem_erase hy
    have hyx : y ≠ x := ne_of_mem_erase hy
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #(univ \ X))
    have huX : u ∉ X := (mem_sdiff.mp hu).2
    let F : Finset α := X.erase y ∪ {u}
    let G : Finset α := X.erase x ∪ {u}
    have hXey : #(X.erase y) = t + 1 := by
      rw [card_erase_of_mem hyX, hX]
      omega
    have hdisjF : Disjoint (X.erase y) {u} :=
      disjoint_singleton_right.mpr fun h ↦ huX (mem_of_mem_erase h)
    have hdisjG : Disjoint (X.erase x) {u} :=
      disjoint_singleton_right.mpr fun h ↦ huX (mem_of_mem_erase h)
    have hFmem : F ∈ ℱ := mem_akFirstFamily.mpr
      ⟨by rw [card_union_of_disjoint hdisjF, hXey, card_singleton],
       hXey ▸ card_le_card (subset_inter subset_union_left (erase_subset y X))⟩
    have hGmem : G ∈ ℱ := mem_akFirstFamily.mpr
      ⟨by rw [card_union_of_disjoint hdisjG, hXe, card_singleton],
       hXe ▸ card_le_card (subset_inter subset_union_left (erase_subset x X))⟩
    refine ⟨F, hFmem, G, hGmem, ?_⟩
    ext z
    simp only [F, G, mem_sdiff, mem_union, mem_erase, mem_singleton]
    refine ⟨fun ⟨hzF, hzG⟩ ↦ ?_, fun hzx ↦ ?_⟩
    · rcases hzF with ⟨hzy, hzX⟩ | rfl
      · by_contra hzx
        exact hzG (Or.inl ⟨hzx, hzX⟩)
      · exact (hzG (Or.inr rfl)).elim
    · subst hzx
      exact ⟨Or.inl ⟨hyx.symm, hxX⟩, fun h ↦
        h.elim (fun ⟨hne, _⟩ ↦ hne rfl) (fun hxu ↦ huX (hxu ▸ hxX))⟩
  · have hxUX : x ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ x, hxX⟩
    have hUXe : #((univ \ X).erase x) = Fintype.card α - (t + 2) - 1 := by
      rw [card_erase_of_mem hxUX, hUX]
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #((univ \ X).erase x))
    have hux : u ≠ x := ne_of_mem_erase hu
    have huX : u ∉ X := (mem_sdiff.mp (mem_of_mem_erase hu)).2
    obtain ⟨A, hAX, hAcard⟩ := exists_subset_card_eq (s := X) (by omega : t + 1 ≤ #X)
    let F : Finset α := A ∪ {x}
    let G : Finset α := A ∪ {u}
    have hdisjF : Disjoint A {x} := disjoint_singleton_right.mpr fun h ↦ hxX (hAX h)
    have hdisjG : Disjoint A {u} := disjoint_singleton_right.mpr fun h ↦ huX (hAX h)
    have hFmem : F ∈ ℱ := mem_akFirstFamily.mpr
      ⟨by rw [card_union_of_disjoint hdisjF, hAcard, card_singleton],
       hAcard ▸ card_le_card (subset_inter subset_union_left hAX)⟩
    have hGmem : G ∈ ℱ := mem_akFirstFamily.mpr
      ⟨by rw [card_union_of_disjoint hdisjG, hAcard, card_singleton],
       hAcard ▸ card_le_card (subset_inter subset_union_left hAX)⟩
    refine ⟨F, hFmem, G, hGmem, ?_⟩
    ext z
    simp only [F, G, mem_sdiff, mem_union, mem_singleton]
    refine ⟨fun ⟨hzF, hzG⟩ ↦ ?_, fun hzx ↦ ?_⟩
    · rcases hzF with hzA | rfl
      · exact (hzG (Or.inl hzA)).elim
      · rfl
    · subst hzx
      exact ⟨Or.inr rfl, fun h ↦
        h.elim (fun hxA ↦ hxX (hAX hxA)) (fun hxu ↦ hux hxu.symm)⟩

/-- For any `X : Finset α` with `#X = t + 2` and `t + 4 ≤ Fintype.card α`, the `1`-st difference
slice of `akFirstFamily X t (t + 2)` has cardinality `Fintype.card α`. -/
theorem card_diffs_slice_one_akFirstFamily {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} {t : ℕ} (hX : #X = t + 2) (hn : t + 4 ≤ Fintype.card α) :
    #((akFirstFamily X t (t + 2) \\ akFirstFamily X t (t + 2)) # 1) = Fintype.card α := by
  rw [diffs_slice_one_akFirstFamily_eq_powersetCard_one hX hn, card_powersetCard, card_univ,
    Nat.choose_one_right]

/-- Concrete counterexample at `(n, k, t, ℓ) = (18, 4, 2, 1)` showing that the lower-slice bound
`#((ℱ \\ ℱ) # ℓ) ≤ (n - t + 1).choose ℓ` does not hold in general for `t ≥ 2`, even for
non-`t`-star `k`-sized `t`-intersecting families above `distinctDiffThreshold k t` whose top slice
has matching number strictly below `k + t + 2`. -/
theorem exists_counterexample_lower_slice_bound :
    ∃ ℱ : Finset (Finset (Fin 18)),
      (ℱ : Set (Finset (Fin 18))).Sized 4 ∧
      (ℱ : Set (Finset (Fin 18))).IsTIntersecting 2 ∧
      ¬ (ℱ : Set (Finset (Fin 18))).IsTriviallyTIntersecting 2 ∧
      distinctDiffThreshold 4 2 ≤ 18 ∧
      setMatchingNum ((ℱ \\ ℱ) # (4 - 2)) < 4 + 2 + 2 ∧
      (18 - 2 + 1).choose 1 < #((ℱ \\ ℱ) # 1) := by
  let X : Finset (Fin 18) := finBlockArc 18 4 0
  have hX : #X = 4 := card_finBlockArc (by norm_num : (0 + 1) * 4 ≤ 18)
  let ℱ : Finset (Finset (Fin 18)) := akFirstFamily X 2 4
  have hsz : (ℱ : Set (Finset (Fin 18))).Sized 4 := sized_akFirstFamily X 2 4
  have hint : (ℱ : Set (Finset (Fin 18))).IsTIntersecting 2 :=
    isTIntersecting_akFirstFamily hX.le 4
  have hnot : ¬ (ℱ : Set (Finset (Fin 18))).IsTriviallyTIntersecting 2 :=
    (isNontriviallyTIntersecting_akFirstFamily (by norm_num : 1 ≤ 2) (by norm_num : 2 < 4)
      (by simp : 4 < Fintype.card (Fin 18)) hX).not_isTriviallyTIntersecting
  have hthr : distinctDiffThreshold 4 2 ≤ 18 := by
    rw [distinctDiffThreshold_def]
    norm_num
  have hm : setMatchingNum ((ℱ \\ ℱ) # (4 - 2)) < 4 + 2 + 2 := by
    by_contra hge
    exact hnot (isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice hsz hint (by omega))
  have hcard1 : #((ℱ \\ ℱ) # 1) = 18 := by
    simpa [ℱ] using card_diffs_slice_one_akFirstFamily (t := 2) hX
      (by simp : 2 + 4 ≤ Fintype.card (Fin 18))
  refine ⟨ℱ, hsz, hint, hnot, hthr, hm, ?_⟩
  rw [hcard1]
  norm_num

end LowerSliceBound

/-! ### 3. Main distinct-difference upper bounds -/

section MainBounds

/-- Distinct-difference upper bound on an arbitrary finite ground type `α`: whenever `ℱ` is a
`k`-sized `t`-intersecting family on `α` with `distinctDiffThreshold k t ≤ Fintype.card α`,
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ`. -/
theorem card_diffs_le_sum_choose_of_distinctDiffThreshold_le {α : Type*} [Fintype α]
    [DecidableEq α] {ℱ : Finset (Finset α)} {k t : ℕ}
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hn : distinctDiffThreshold k t ≤ Fintype.card α) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (Fintype.card α - t).choose ℓ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact card_diffs_le_sum_choose_of_isTriviallyTIntersecting hsz
      (Set.isTriviallyTIntersecting_iff.mpr ⟨∅, card_empty, fun _ _ ↦ empty_subset _⟩)
  by_cases htriv : (ℱ : Set (Finset α)).IsTriviallyTIntersecting t
  · exact card_diffs_le_sum_choose_of_isTriviallyTIntersecting hsz htriv
  by_cases htk : t < k
  · set n := Fintype.card α
    have hm : setMatchingNum ((ℱ \\ ℱ) # (k - t)) ≤ k + 2 := by
      by_contra hlt
      exact htriv (isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice hsz hint (by omega))
    have h𝒜sz : (((ℱ \\ ℱ) # (k - t)) : Set (Finset α)).Sized (k - t) :=
      fun _D hD ↦ (mem_slice.mp hD).2
    set M := (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))
    have hM : M * (k - t) ≤ n := by
      calc M * (k - t)
          = (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)) := by ring
        _ = distinctDiffThreshold k t := (distinctDiffThreshold_def k t).symm
        _ ≤ n := hn
    have hA : M * #((ℱ \\ ℱ) # (k - t)) ≤ (k + 2) * n.choose (k - t) :=
      mul_card_le_mul_choose_of_sized_setMatchingNum_le (by omega : 1 ≤ k - t) h𝒜sz hM hm
    rcases eq_or_lt_of_le (show t + 1 ≤ k by omega) with rfl | hkt2
    · have hsub1 : t + 1 - t = 1 := Nat.add_sub_cancel_left t 1
      rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz hint, hsub1, sum_range_succ,
        sum_range_one, sum_range_succ, sum_range_one]
      have h0 : #((ℱ \\ ℱ) # 0) ≤ (n - t).choose 0 := card_diffs_slice_zero_le ℱ (n - t)
      have hlt1 := mul_lt_mul_choose_sub_of_mul_le ht htk hn hA
      rw [hsub1] at hlt1
      have h1 : #((ℱ \\ ℱ) # 1) ≤ (n - t).choose 1 := by
        have hmul : (t + 1 + t + 3) * #((ℱ \\ ℱ) # 1) ≤ (t + 1 + t + 3) * (n - t).choose 1 := by
          calc (t + 1 + t + 3) * #((ℱ \\ ℱ) # 1)
              ≤ (t + 1 + t + 2) * (n - t).choose 1 := hlt1.le
            _ ≤ (t + 1 + t + 3) * (n - t).choose 1 :=
                Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      exact Nat.add_le_add h0 h1
    · rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz hint, sum_range_succ]
      have hlow : ∑ ℓ ∈ range (k - t), #((ℱ \\ ℱ) # ℓ) ≤ ∑ ℓ ∈ range (k - t), n.choose ℓ :=
        sum_le_sum fun ℓ _ ↦ card_diffs_slice_le_choose ℱ ℓ
      calc (∑ ℓ ∈ range (k - t), #((ℱ \\ ℱ) # ℓ)) + #((ℱ \\ ℱ) # (k - t))
          ≤ #((ℱ \\ ℱ) # (k - t)) + ∑ ℓ ∈ range (k - t), n.choose ℓ := by omega
        _ ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ :=
            add_sum_choose_le_sum_choose_sub_of_mul_le ht hkt2 hn hA
  · by_cases hempty : ℱ = ∅
    · simp [hempty]
    · obtain ⟨F, hF⟩ := nonempty_iff_ne_empty.mpr hempty
      have hFk : #F = k := hsz hF
      have hFF : t ≤ #(F ∩ F) := Set.isTIntersecting_iff.mp hint hF hF
      rw [inter_self] at hFF
      have hkt_eq : k = t := by omega
      refine (htriv (Set.isTriviallyTIntersecting_iff.mpr
        ⟨F, hFk.trans hkt_eq, fun G hG ↦ ?_⟩)).elim
      have hFG : t ≤ #(F ∩ G) := Set.isTIntersecting_iff.mp hint hF hG
      have heq := eq_of_subset_of_card_le (inter_subset_left : F ∩ G ⊆ F) (by omega)
      exact heq ▸ inter_subset_right

/-- Main distinct-difference upper bound on `Fin n`: if `ℱ` is a `k`-sized `t`-intersecting family
of subsets of `Fin n` and
`(k - t) * (k + t + 3) * ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)⌋₊ ≤ n`, then
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ`. -/
theorem card_diffs_le_sum_choose_of_sized_isTIntersecting {n k t : ℕ}
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hn : (k - t) * (k + t + 3) *
      ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)⌋₊ ≤ n) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ := by
  have hn' : distinctDiffThreshold k t ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, distinctDiffThreshold_eq_mul_natFloor]
    exact hn
  simpa only [Fintype.card_fin] using
    card_diffs_le_sum_choose_of_distinctDiffThreshold_le hsz hint hn'

/-- Signed integer-floor `zpow` formulation of the distinct-difference upper bound on `Fin n`: for
`1 ≤ t`, every `k`-sized `t`-intersecting family `ℱ` on `Fin n` with
`((k : ℤ) - t) * (k + t + 3) * ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ ((t : ℤ) - 1)⌋ ≤ n`
satisfies `#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ`. -/
theorem card_diffs_le_sum_choose_of_sized_isTIntersecting_int_floor {n k t : ℕ}
    {ℱ : Finset (Finset (Fin n))} (ht : 1 ≤ t)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hn : ((k : ℤ) - t) * (k + t + 3) *
      ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ ((t : ℤ) - 1)⌋ ≤ n) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ := by
  have hn' : distinctDiffThreshold k t ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (distinctDiffThreshold_le_iff_int_floor_le ht).mpr hn
  simpa only [Fintype.card_fin] using
    card_diffs_le_sum_choose_of_distinctDiffThreshold_le hsz hint hn'

/-- Frankl's distinct-difference upper bound (`range (k - 1 + 1)` indexing): if `ℱ` is a `k`-sized
intersecting family on `Fin n` with `k * (k + 3) ≤ n`, then
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - 1 + 1), (n - 1).choose ℓ`. -/
theorem card_diffs_le_sum_choose_sub_one_of_sized_intersecting {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hn : k * (k + 3) ≤ n) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range (k - 1 + 1), (n - 1).choose ℓ := by
  have hthr : distinctDiffThreshold k 1 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, distinctDiffThreshold_one_right]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hid : (k' + 1) * (k' + 1 + 3) = (k' + 1 - 1) * (k' + 1 + 4) + 4 := by
        rw [Nat.add_sub_cancel]
        ring
      omega
  simpa only [Fintype.card_fin] using
    card_diffs_le_sum_choose_of_distinctDiffThreshold_le hsz
      (Set.isTIntersecting_one_iff.mpr hint) hthr

/-- Frankl's distinct-difference upper bound (`range k` indexing): if `ℱ` is a `k`-sized
intersecting family on `Fin n` with `k * (k + 3) ≤ n`, then
`#(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range k, (n - 1).choose ℓ`. -/
theorem card_diffs_le_sum_choose_pred_of_sized_intersecting {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hn : k * (k + 3) ≤ n) :
    #(ℱ \\ ℱ) ≤ ∑ ℓ ∈ range k, (n - 1).choose ℓ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun F hF ↦ by
      have hF0 : F = ∅ := card_eq_zero.mp (hsz hF)
      exact hint hF hF (hF0 ▸ disjoint_empty_left ∅)
    simp [hempty]
  · rw [show range k = range (k - 1 + 1) by rw [Nat.sub_add_cancel hk]]
    exact card_diffs_le_sum_choose_sub_one_of_sized_intersecting hsz hint hn

end MainBounds

/-! ### 4. Tightness attainment and non-`t`-star intended-domain witness -/

section TightnessAndWitnesses

/-- Tightness of the distinct-difference upper bound across all `t ≤ k ≤ n` with
`distinctDiffThreshold k t ≤ n`: there exists a nonempty `k`-sized `t`-intersecting family `ℱ` on
`Fin n` attaining `#(ℱ \\ ℱ) = ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ`. -/
theorem exists_sized_isTIntersecting_card_diffs_eq_sum_choose {n k t : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n) (hn : distinctDiffThreshold k t ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      ℱ.Nonempty ∧
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      (ℱ : Set (Finset (Fin n))).IsTIntersecting t ∧
      #(ℱ \\ ℱ) = ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (by simpa using htk.trans hkn)
  let ℱ : Finset (Finset (Fin n)) := trivialIntersectingStar X k
  have hne : ℱ.Nonempty := by
    refine card_pos.mp ?_
    rw [card_trivialIntersectingStar hX htk, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have h2k : 2 * k - t ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    rcases eq_or_lt_of_le htk with rfl | hlt
    · omega
    · have hmul : (k - t) * (k + t + 3) ≤ n := by
        calc (k - t) * (k + t + 3)
            = (k - t) * (k + t + 3) * 1 := (Nat.mul_one _).symm
          _ ≤ (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)) :=
              Nat.mul_le_mul_left _ (one_le_div_pow_threshold k t)
          _ = distinctDiffThreshold k t := (distinctDiffThreshold_def k t).symm
          _ ≤ n := hn
      obtain ⟨d, hd⟩ : ∃ d, k = t + d + 1 := ⟨k - t - 1, by omega⟩
      have hprod : 2 * (t + d + 1) ≤ t + (d + 1) * (2 * t + d + 4) := by nlinarith
      rw [hd, show t + d + 1 - t = d + 1 by omega,
        show t + d + 1 + t + 3 = 2 * t + d + 4 by omega] at hmul
      omega
  refine ⟨ℱ, hne, sized_trivialIntersectingStar X k,
    (isTriviallyTIntersecting_trivialIntersectingStar hX k).isTIntersecting, ?_⟩
  simpa only [Fintype.card_fin] using
    (card_diffs_trivialIntersectingStar_eq_sum_choose_iff hX htk (by simpa using hkn)).mpr h2k

/-- Concrete non-degenerate witness on `Fin 18` at `(k, t) = (4, 2)`: the Ahlswede–Khachatrian
family `akFirstFamily (finBlockArc 18 4 0) 2 4` is nonempty, `4`-sized, `2`-intersecting, and not a
`2`-star, meets the ambient threshold `(4 - 2) * (4 + 2 + 3) * ⌊((4 + 2 + 3) / (4 + 2 + 1)) ^ 1⌋₊
≤ 18`, and satisfies strict inequality `#(ℱ \\ ℱ) < ∑ ℓ ∈ range 3, 16.choose ℓ`. -/
theorem exists_nontrivial_isTIntersecting_witness_main_theorem :
    ∃ ℱ : Finset (Finset (Fin 18)),
      ℱ.Nonempty ∧
      (ℱ : Set (Finset (Fin 18))).Sized 4 ∧
      (ℱ : Set (Finset (Fin 18))).IsTIntersecting 2 ∧
      ¬ (ℱ : Set (Finset (Fin 18))).IsTriviallyTIntersecting 2 ∧
      (4 - 2) * (4 + 2 + 3) * ⌊((4 + 2 + 3 : ℝ) / (4 + 2 + 1 : ℝ)) ^ (2 - 1)⌋₊ ≤ 18 ∧
      #(ℱ \\ ℱ) < ∑ ℓ ∈ range (4 - 2 + 1), (18 - 2).choose ℓ := by
  let X : Finset (Fin 18) := finBlockArc 18 4 0
  have hX : #X = 4 := card_finBlockArc (by norm_num : (0 + 1) * 4 ≤ 18)
  let ℱ : Finset (Finset (Fin 18)) := akFirstFamily X 2 4
  have hne : ℱ.Nonempty := ⟨X, mem_akFirstFamily.mpr ⟨hX, by rw [inter_self, hX]; norm_num⟩⟩
  have hsz : (ℱ : Set (Finset (Fin 18))).Sized 4 := sized_akFirstFamily X 2 4
  have hint : (ℱ : Set (Finset (Fin 18))).IsTIntersecting 2 :=
    isTIntersecting_akFirstFamily hX.le 4
  have hnot : ¬ (ℱ : Set (Finset (Fin 18))).IsTriviallyTIntersecting 2 :=
    (isNontriviallyTIntersecting_akFirstFamily (by norm_num : 1 ≤ 2) (by norm_num : 2 < 4)
      (by simp : 4 < Fintype.card (Fin 18)) hX).not_isTriviallyTIntersecting
  have hthr : distinctDiffThreshold 4 2 ≤ 18 := by
    rw [distinctDiffThreshold_def]
    norm_num
  have hthr_floor :
      (4 - 2) * (4 + 2 + 3) * ⌊((4 + 2 + 3 : ℝ) / (4 + 2 + 1 : ℝ)) ^ (2 - 1)⌋₊ ≤ 18 := by
    have heq := distinctDiffThreshold_eq_mul_natFloor 4 2
    norm_num at heq ⊢
    omega
  have h0 : #((ℱ \\ ℱ) # 0) ≤ 1 := by
    simpa using card_diffs_slice_zero_le ℱ 0
  have h1 : #((ℱ \\ ℱ) # 1) = 18 := by
    simpa [ℱ] using card_diffs_slice_one_akFirstFamily (t := 2) hX
      (by simp : 2 + 4 ≤ Fintype.card (Fin 18))
  have h2_mul := mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting
    (by norm_num : 1 ≤ 2) (by norm_num : 2 < 4) hthr hsz hint hnot
  have hchoose2 : (18 - 2).choose (4 - 2) = 120 := by decide
  rw [hchoose2] at h2_mul
  have hsum : #(ℱ \\ ℱ) = #((ℱ \\ ℱ) # 0) + #((ℱ \\ ℱ) # 1) + #((ℱ \\ ℱ) # (4 - 2)) := by
    rw [card_diffs_eq_sum_slice_of_sized_isTIntersecting hsz hint]
    simp only [Nat.reduceSub, Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add]
  have hrhs : ∑ ℓ ∈ range (4 - 2 + 1), (18 - 2).choose ℓ = 137 := by decide
  refine ⟨ℱ, hne, hsz, hint, hnot, hthr_floor, ?_⟩
  rw [hsum, hrhs]
  omega

end TightnessAndWitnesses

end Papers.arxiv_2211_04081
