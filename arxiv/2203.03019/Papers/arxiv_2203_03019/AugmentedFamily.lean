module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "A counterexample
   to a conjecture on the chromatic number of r-stable Kneser hypergraphs", arXiv:2203.03019 (v1),
   https://arxiv.org/abs/2203.03019. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03019.Defs

/-!
# Augmented Counterexample Family: `r`-Stable Subhypergraph and Interval Clique Blocks

This module analyzes the `r`-stable subhypergraph and interval clique blocks of the second
counterexample hypergraph `daneshpajouhHypergraph r` on `Fin (r * (2 * r - 1))` from Hamid Reza
Daneshpajouh, *A counterexample to a conjecture on the chromatic number of $r$-stable Kneser
hypergraphs* (`arXiv:2203.03019v1`) under standard Lean axioms.

We establish:
1. **The `r`-stable subhypergraph and Kneser chromatic number**: for `2 ≤ r`,
   `E((daneshpajouhHypergraph r).sStableSub r) = strideStepPairs r ∪ strideWrapPair r`, which is
   nonempty, covers precisely the `2 * r - 1` multiples of `r` in `Fin (r * (2 * r - 1))`, and
   satisfies `(((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNumber = 1`.
2. **Interval clique blocks and unique hitting set**: each `(r + 1)`-element block
   `strideIntervalBlock r i` (`i + 2 < 2 * r`) forms a `2`-edge clique in
   `daneshpajouhHypergraph r`, adjacent interval blocks meet exclusively at `(i + 1) * r`, and any
   at-most-`(r - 1)`-element hitting set of the `2 * r - 2` interval blocks is uniquely forced to
   `{(2 * m + 1) * r | m < r - 1}`, which is disjoint from `strideWrapBlock r`.

## Main declarations

- **`r`-stable subhypergraph**: `isSStable_of_mem_strideStepPairs`,
  `isSStable_of_mem_strideWrapPair`, `sStableSub_daneshpajouhHypergraph_edgeSet`,
  `nonempty_sStableSub_daneshpajouhHypergraph`, `sUnion_sStableSub_daneshpajouhHypergraph`,
  `ncard_sUnion_sStableSub_daneshpajouhHypergraph`,
  `chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph`.
- **Interval clique blocks and unique hitting set**:
  `ncard_strideIntervalBlock`,
  `two_subset_mem_daneshpajouhHypergraph_of_subset_strideIntervalBlock`,
  `strideIntervalBlock_inter_nonempty_iff`, `strideIntervalBlock_inter_succ`,
  `eq_oddStrideSet_of_hitting_strideIntervalBlock`,
  `disjoint_strideWrapBlock_of_hitting_strideIntervalBlock`.

## Source correspondence

- `main.tex` (`arXiv:2203.03019v1`):
  - Computation of `\mathcal{F}_{r-\mathrm{stab}}`, its union, and `\chi = 1` (lines 157–162):
    `isSStable_of_mem_strideStepPairs`, `isSStable_of_mem_strideWrapPair`,
    `sStableSub_daneshpajouhHypergraph_edgeSet`, `nonempty_sStableSub_daneshpajouhHypergraph`,
    `sUnion_sStableSub_daneshpajouhHypergraph`, `ncard_sUnion_sStableSub_daneshpajouhHypergraph`,
    `chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph`.
  - Interval clique blocks `A_i` (`B_i` in proof) and unique hitting set `B` (lines 163–172):
    `ncard_strideIntervalBlock`,
    `two_subset_mem_daneshpajouhHypergraph_of_subset_strideIntervalBlock`,
    `strideIntervalBlock_inter_nonempty_iff`, `strideIntervalBlock_inter_succ`,
    `eq_oddStrideSet_of_hitting_strideIntervalBlock`,
    `disjoint_strideWrapBlock_of_hitting_strideIntervalBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03019

open Hypergraph
open scoped Finset Hypergraph

private lemma mul_lt_stride_bound {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 * r - 1) :
    j * r < r * (2 * r - 1) := by
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hj hr

/-! ### 1. The `r`-Stable Subhypergraph of `daneshpajouhHypergraph r` -/

section StableSubhypergraph

/-- For `2 ≤ r`, every pair in `strideStepPairs r` is `r`-stable. -/
theorem isSStable_of_mem_strideStepPairs {r : ℕ} (hr : 2 ≤ r)
    {e : Set (Fin (r * (2 * r - 1)))} (he : e ∈ strideStepPairs r) : e.IsSStable r := by
  obtain ⟨i, hi, rfl⟩ := mem_strideStepPairs_iff.mp he
  let u : Fin (r * (2 * r - 1)) := ⟨i * r, mul_lt_stride_bound (by omega) (by omega)⟩
  let v : Fin (r * (2 * r - 1)) := ⟨(i + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; rw [Nat.add_one_mul]; omega)
  refine (Set.isSStable_pair_iff huv).mpr ?_
  have hdiff : |(u.val : ℤ) - (v.val : ℤ)| = (r : ℤ) := by
    have hsub : (u.val : ℤ) - (v.val : ℤ) = -(r : ℤ) := by
      change (((i * r : ℕ) : ℤ) - (((i + 1) * r : ℕ) : ℤ)) = -(r : ℤ)
      push_cast; ring
    rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
  rw [hdiff]
  refine ⟨le_rfl, ?_⟩
  have h2r : r * 2 ≤ r * (2 * r - 1) := Nat.mul_le_mul_left r (by omega)
  omega

/-- Every pair in `strideWrapPair r` is `r`-stable. -/
theorem isSStable_of_mem_strideWrapPair {r : ℕ} {e : Set (Fin (r * (2 * r - 1)))}
    (he : e ∈ strideWrapPair r) : e.IsSStable r := by
  obtain ⟨hr, rfl⟩ := mem_strideWrapPair_iff.mp he
  let u : Fin (r * (2 * r - 1)) := ⟨(2 * r - 2) * r, mul_lt_stride_bound (by omega) (by omega)⟩
  let v : Fin (r * (2 * r - 1)) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (Nat.mul_pos (by omega) (by omega)).ne'
  refine (Set.isSStable_pair_iff huv).mpr ?_
  have hdiff : |(u.val : ℤ) - (v.val : ℤ)| = (((2 * r - 2) * r : ℕ) : ℤ) := by
    change |(((2 * r - 2) * r : ℕ) : ℤ) - ((0 : ℕ) : ℤ)| = (((2 * r - 2) * r : ℕ) : ℤ)
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiff]
  have hge : r ≤ (2 * r - 2) * r := Nat.le_mul_of_pos_left r (by omega)
  have hsum : (2 * r - 2) * r + r = r * (2 * r - 1) := by
    rw [← Nat.add_one_mul (2 * r - 2) r, mul_comm]
    congr 1
    omega
  omega

/-- For `2 ≤ r`, the hyperedges of `(daneshpajouhHypergraph r).sStableSub r` are precisely
`strideStepPairs r ∪ strideWrapPair r`. -/
theorem sStableSub_daneshpajouhHypergraph_edgeSet {r : ℕ} (hr : 2 ≤ r) :
    E((daneshpajouhHypergraph r).sStableSub r) = strideStepPairs r ∪ strideWrapPair r := by
  ext e
  simp only [mem_sStableSub_edgeSet_iff, mem_daneshpajouhHypergraph_edgeSet_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨hnon | hstep | hwrap, hstab⟩
    · exact absurd hstab (mem_nonStableTwoHypergraph_edgeSet_iff.mp hnon).2
    · exact Or.inl hstep
    · exact Or.inr hwrap
  · rintro (hstep | hwrap)
    · exact ⟨Or.inr (Or.inl hstep), isSStable_of_mem_strideStepPairs hr hstep⟩
    · exact ⟨Or.inr (Or.inr hwrap), isSStable_of_mem_strideWrapPair hwrap⟩

/-- For `2 ≤ r`, `E((daneshpajouhHypergraph r).sStableSub r)` is nonempty. -/
theorem nonempty_sStableSub_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    E((daneshpajouhHypergraph r).sStableSub r).Nonempty := by
  rw [sStableSub_daneshpajouhHypergraph_edgeSet hr]
  exact ⟨_, Or.inr (mem_strideWrapPair_iff.mpr ⟨hr, rfl⟩)⟩

/-- For `2 ≤ r`, the union `⋃₀ E((daneshpajouhHypergraph r).sStableSub r)` is the set of all
multiples of `r` in `Fin (r * (2 * r - 1))`. -/
theorem sUnion_sStableSub_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    ⋃₀ E((daneshpajouhHypergraph r).sStableSub r) =
      {x : Fin (r * (2 * r - 1)) | ∃ j < 2 * r - 1, x.val = j * r} := by
  rw [sStableSub_daneshpajouhHypergraph_edgeSet hr]
  ext x
  simp only [Set.mem_sUnion, Set.mem_union, mem_strideStepPairs_iff,
    mem_strideWrapPair_iff_of_two_le hr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hxe⟩
    rcases he with ⟨i, hi, rfl⟩ | hwrap
    · rcases hxe with rfl | hEq
      · exact ⟨i, by omega, rfl⟩
      · rw [Set.mem_singleton_iff.mp hEq]
        exact ⟨i + 1, by omega, rfl⟩
    · rw [hwrap] at hxe
      rcases hxe with rfl | hEq
      · exact ⟨2 * r - 2, by omega, rfl⟩
      · rw [Set.mem_singleton_iff.mp hEq]
        exact ⟨0, by omega, by simp⟩
  · rintro ⟨j, hj, hxj⟩
    rcases lt_or_eq_of_le (by omega : j ≤ 2 * r - 2) with hlt | rfl
    · refine ⟨{⟨j * r, mul_lt_stride_bound (by omega) (by omega)⟩,
          ⟨(j + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩},
        Or.inl ⟨j, by omega, rfl⟩, ?_⟩
      left; exact Fin.ext hxj
    · refine ⟨{⟨(2 * r - 2) * r, mul_lt_stride_bound (by omega) (by omega)⟩,
          ⟨0, Nat.mul_pos (by omega) (by omega)⟩},
        Or.inr rfl, ?_⟩
      left; exact Fin.ext hxj

/-- For `2 ≤ r`, `⋃₀ E((daneshpajouhHypergraph r).sStableSub r)` has cardinality `2 * r - 1`. -/
theorem ncard_sUnion_sStableSub_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    (⋃₀ E((daneshpajouhHypergraph r).sStableSub r)).ncard = 2 * r - 1 := by
  rw [sUnion_sStableSub_daneshpajouhHypergraph hr]
  let f : Fin (2 * r - 1) → Fin (r * (2 * r - 1)) :=
    fun j ↦ ⟨j.val * r, mul_lt_stride_bound (by omega) j.2⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ hEq ↦ by
    have hval : j₁.val * r = j₂.val * r := congrArg Fin.val hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval)
  have hrange : Set.range f = {x : Fin (r * (2 * r - 1)) | ∃ j < 2 * r - 1, x.val = j * r} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.2, by rw [← hj]⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, Fin.ext hx.symm⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- For `2 ≤ r`, the `r`-uniform Kneser hypergraph on `(daneshpajouhHypergraph r).sStableSub r`
has extended chromatic number `1`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_daneshpajouhHypergraph {r : ℕ} (hr : 2 ≤ r) :
    (((daneshpajouhHypergraph r).sStableSub r).kneserHypergraph r).chromaticNumber = 1 := by
  classical
  refine chromaticNumber_kneserHypergraph_eq_one_iff.mpr
    ⟨nonempty_sStableSub_daneshpajouhHypergraph hr, fun F hF hFfin hFcard hFdisj ↦ ?_⟩
  let _ : Fintype ↥F := hFfin.fintype
  let U : Finset (Fin (r * (2 * r - 1))) :=
    Finset.univ.biUnion fun b : ↥F ↦ (Set.toFinite b.1).toFinset
  have hpw : Pairwise fun b₁ b₂ : ↥F ↦
      Disjoint ((Set.toFinite b₁.1).toFinset) ((Set.toFinite b₂.1).toFinset) := by
    intro b₁ b₂ hbne
    exact Finset.disjoint_coe.mp (by
      simpa using hFdisj b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hbne))
  have hcard_each : ∀ b : ↥F, ((Set.toFinite b.1).toFinset).card = 2 := fun b ↦ by
    rw [← Set.ncard_eq_toFinset_card b.1 (Set.toFinite b.1)]
    exact (isUniform_daneshpajouhHypergraph hr).ncard_eq
      ((isSubhypergraph_sStableSub _ r).2 (hF b.2))
  have hF_fintype : Fintype.card ↥F = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard]
  have hU_card : U.card = r * 2 := by
    rw [Finset.card_biUnion fun b₁ _ b₂ _ hbne ↦ hpw hbne]
    simp_rw [hcard_each]
    rw [Finset.sum_const, Finset.card_univ, hF_fintype, smul_eq_mul]
  have hU_sub : (U : Set (Fin (r * (2 * r - 1)))) ⊆
      ⋃₀ E((daneshpajouhHypergraph r).sStableSub r) := by
    intro x hx
    simp only [U, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.Finite.coe_toFinset] at hx
    obtain ⟨b, hxb⟩ := hx
    exact ⟨b.1, hF b.2, hxb⟩
  have hle := Set.ncard_le_ncard hU_sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hU_card, ncard_sUnion_sStableSub_daneshpajouhHypergraph hr] at hle
  omega

end StableSubhypergraph

/-! ### 2. Interval Clique Blocks `A_i` and Unique Hitting Set -/

section IntervalBlocksAndHittingSet

/-- For `i + 2 < 2 * r`, `strideIntervalBlock r i` has cardinality `r + 1`. -/
theorem ncard_strideIntervalBlock {r i : ℕ} (hi : i + 2 < 2 * r) :
    (strideIntervalBlock r i).ncard = r + 1 := by
  let f : Fin (r + 1) → Fin (r * (2 * r - 1)) := fun k ↦
    ⟨i * r + k.val, by
      have hlt : (i + 1) * r < r * (2 * r - 1) := mul_lt_stride_bound (by omega) (by omega)
      have hadd : (i + 1) * r = i * r + r := Nat.add_one_mul i r
      have hk : k.val ≤ r := Nat.lt_succ_iff.mp k.2
      omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    have hval : i * r + k₁.val = i * r + k₂.val := congrArg Fin.val hEq
    exact Fin.ext (by omega)
  have hrange : Set.range f = strideIntervalBlock r i := by
    ext x
    simp only [Set.mem_range, mem_strideIntervalBlock_iff, f]
    have hadd : (i + 1) * r = i * r + r := Nat.add_one_mul i r
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k.val ≤ r := Nat.lt_succ_iff.mp k.2
      dsimp; omega
    · rintro ⟨hle1, hle2⟩
      exact ⟨⟨x.val - i * r, by omega⟩, Fin.ext (by dsimp; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

/-- Every `2`-element subset of `strideIntervalBlock r i` lies in `E(daneshpajouhHypergraph r)`. -/
theorem two_subset_mem_daneshpajouhHypergraph_of_subset_strideIntervalBlock {r i : ℕ}
    {e : Set (Fin (r * (2 * r - 1)))} (he_sub : e ⊆ strideIntervalBlock r i)
    (he_card : e.ncard = 2) : e ∈ E(daneshpajouhHypergraph r) := by
  obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp he_card
  have hmain : ∀ {a b : Fin (r * (2 * r - 1))}, a ≠ b → a < b →
      ({a, b} : Set (Fin (r * (2 * r - 1)))) ⊆ strideIntervalBlock r i →
      ({a, b} : Set (Fin (r * (2 * r - 1)))) ∈ E(daneshpajouhHypergraph r) := by
    intro a b hab hlt hsub
    have ha := mem_strideIntervalBlock_iff.mp (hsub (Set.mem_insert a {b}))
    have hb := mem_strideIntervalBlock_iff.mp
      (hsub (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    have hlt_val : a.val < b.val := hlt
    have hpos : 0 < r * (2 * r - 1) := lt_of_le_of_lt (Nat.zero_le b.val) b.2
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
    have hadd : (i + 1) * r = i * r + r := Nat.add_one_mul i r
    by_cases hdiff : b.val - a.val < r
    · refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr (Or.inl
        ((pair_mem_nonStableTwoHypergraph_edgeSet_iff hab).mpr (Or.inl ?_)))
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · have ha_eq : a.val = i * r := by omega
      have hb_eq : b.val = (i + 1) * r := by omega
      have hb_lt : (i + 1) * r < (2 * r - 1) * r := by
        rw [← hb_eq, mul_comm (2 * r - 1) r]; exact b.2
      have hi_lt : i + 1 < 2 * r - 1 := Nat.lt_of_mul_lt_mul_right hb_lt
      refine mem_daneshpajouhHypergraph_edgeSet_iff.mpr
        (Or.inr (Or.inl (mem_strideStepPairs_iff.mpr ⟨i, by omega, ?_⟩)))
      have ha' : a = ⟨i * r, mul_lt_stride_bound hr_pos (by omega)⟩ := Fin.ext ha_eq
      have hb' : b = ⟨(i + 1) * r, mul_lt_stride_bound hr_pos hi_lt⟩ := Fin.ext hb_eq
      rw [ha', hb']
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact hmain huv hlt he_sub
  · rw [Set.pair_comm] at he_sub ⊢
    exact hmain huv.symm hlt he_sub

/-- For `i < j` and `j + 2 < 2 * r`, `strideIntervalBlock r i` and `strideIntervalBlock r j`
intersect if and only if `j = i + 1`. -/
theorem strideIntervalBlock_inter_nonempty_iff {r i j : ℕ} (hij : i < j)
    (hj : j + 2 < 2 * r) :
    (strideIntervalBlock r i ∩ strideIntervalBlock r j).Nonempty ↔ j = i + 1 := by
  constructor
  · rintro ⟨x, hxi, hxj⟩
    rw [mem_strideIntervalBlock_iff] at hxi hxj
    have hj_le : j ≤ i + 1 := Nat.le_of_mul_le_mul_right (hxj.1.trans hxi.2) (by omega)
    omega
  · rintro rfl
    exact ⟨⟨(i + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩,
      ⟨Nat.mul_le_mul_right r (Nat.le_succ i), le_rfl⟩,
      ⟨le_rfl, Nat.mul_le_mul_right r (Nat.le_succ (i + 1))⟩⟩

/-- For `i + 2 < 2 * r`, `strideIntervalBlock r i ∩ strideIntervalBlock r (i + 1)` equals
`{⟨(i + 1) * r, _⟩}`. -/
theorem strideIntervalBlock_inter_succ {r i : ℕ} (hi : i + 2 < 2 * r) :
    strideIntervalBlock r i ∩ strideIntervalBlock r (i + 1) =
      {⟨(i + 1) * r, by rw [mul_comm]; gcongr <;> omega⟩} := by
  ext x
  simp only [Set.mem_inter_iff, mem_strideIntervalBlock_iff, Set.mem_singleton_iff, Fin.ext_iff]
  have h1 : (i + 1) * r = i * r + r := Nat.add_one_mul i r
  have h2 : (i + 1 + 1) * r = (i + 1) * r + r := Nat.add_one_mul (i + 1) r
  omega

/-- If `2 ≤ r` and `B` has cardinality at most `r - 1` and meets every `strideIntervalBlock r i`
(`i + 2 < 2 * r`), then `B = {x | ∃ m < r - 1, x.val = (2 * m + 1) * r}`. -/
theorem eq_oddStrideSet_of_hitting_strideIntervalBlock {r : ℕ} (hr : 2 ≤ r)
    {B : Set (Fin (r * (2 * r - 1)))} (hBcard : B.ncard ≤ r - 1)
    (hBhit : ∀ i, i + 2 < 2 * r → (strideIntervalBlock r i ∩ B).Nonempty) :
    B = {x : Fin (r * (2 * r - 1)) | ∃ m < r - 1, x.val = (2 * m + 1) * r} := by
  classical
  let f : Fin (r - 1) → Fin (r * (2 * r - 1)) :=
    fun k ↦ (hBhit (2 * k.val) (by omega)).choose
  have hf_block : ∀ k : Fin (r - 1), f k ∈ strideIntervalBlock r (2 * k.val) :=
    fun k ↦ (hBhit (2 * k.val) (by omega)).choose_spec.1
  have hf_mem : ∀ k : Fin (r - 1), f k ∈ B :=
    fun k ↦ (hBhit (2 * k.val) (by omega)).choose_spec.2
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_lt : 2 * k₁.val < 2 * k₂.val := by omega
      have hsucc := (strideIntervalBlock_inter_nonempty_iff hk_lt (by omega)).mp
        ⟨f k₁, hf_block k₁, hEq ▸ hf_block k₂⟩
      omega
    · have hk_lt : 2 * k₂.val < 2 * k₁.val := by omega
      have hsucc := (strideIntervalBlock_inter_nonempty_iff hk_lt (by omega)).mp
        ⟨f k₂, hf_block k₂, hEq.symm ▸ hf_block k₁⟩
      omega
  have hrange_sub : Set.range f ⊆ B := by rintro _ ⟨k, rfl⟩; exact hf_mem k
  have hrange_card : B.ncard ≤ (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    exact hBcard
  have hrange_eq : Set.range f = B :=
    Set.eq_of_subset_of_ncard_le hrange_sub hrange_card (Set.toFinite B)
  have hf_val : ∀ d : ℕ, (hd : d < r - 1) →
      f ⟨r - 2 - d, by omega⟩ =
        ⟨(2 * (r - 2 - d) + 1) * r, mul_lt_stride_bound (by omega) (by omega)⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      set m := r - 2 - 0
      obtain ⟨y, hy_block, hyB⟩ := hBhit (2 * m + 1) (by omega)
      rw [← hrange_eq] at hyB
      obtain ⟨k, hky⟩ := hyB
      have hkm : k.val = m := by
        rcases lt_trichotomy (2 * k.val) (2 * m + 1) with hlt | heq | hgt
        · have hsucc := (strideIntervalBlock_inter_nonempty_iff hlt (by omega)).mp
            ⟨y, hky ▸ hf_block k, hy_block⟩
          omega
        · omega
        · have hsucc := (strideIntervalBlock_inter_nonempty_iff hgt (by omega)).mp
            ⟨y, hy_block, hky ▸ hf_block k⟩
          have := k.2
          omega
      have hk_eq : k = ⟨m, by omega⟩ := Fin.ext hkm
      have hy_inter : y ∈ strideIntervalBlock r (2 * m) ∩ strideIntervalBlock r (2 * m + 1) :=
        ⟨hky ▸ (hk_eq ▸ hf_block ⟨m, by omega⟩), hy_block⟩
      rw [strideIntervalBlock_inter_succ (by omega), Set.mem_singleton_iff] at hy_inter
      exact (hk_eq ▸ hky).trans (Fin.ext (congrArg Fin.val hy_inter))
    | succ d ih =>
      intro hd
      set m := r - 2 - (d + 1)
      obtain ⟨y, hy_block, hyB⟩ := hBhit (2 * m + 1) (by omega)
      rw [← hrange_eq] at hyB
      obtain ⟨k, hky⟩ := hyB
      have hkm : k.val = m := by
        rcases lt_trichotomy (2 * k.val) (2 * m + 1) with hlt | heq | hgt
        · have hsucc := (strideIntervalBlock_inter_nonempty_iff hlt (by omega)).mp
            ⟨y, hky ▸ hf_block k, hy_block⟩
          omega
        · omega
        · have hsucc := (strideIntervalBlock_inter_nonempty_iff hgt (by omega)).mp
            ⟨y, hy_block, hky ▸ hf_block k⟩
          have hk_eq_succ : k = ⟨r - 2 - d, by omega⟩ := Fin.ext (by
            dsimp; dsimp only [m] at hsucc; omega)
          have hfk := ih (by omega)
          have hy_val : y.val = (2 * (r - 2 - d) + 1) * r := by rw [← hky, hk_eq_succ, hfk]
          have hy_le : y.val ≤ (2 * m + 2) * r := (mem_strideIntervalBlock_iff.mp hy_block).2
          have h2m : 2 * (r - 2 - d) + 1 = (2 * m + 2) + 1 := by omega
          rw [hy_val, h2m, Nat.add_one_mul (2 * m + 2) r] at hy_le
          omega
      have hk_eq : k = ⟨m, by omega⟩ := Fin.ext hkm
      have hy_inter : y ∈ strideIntervalBlock r (2 * m) ∩ strideIntervalBlock r (2 * m + 1) :=
        ⟨hky ▸ (hk_eq ▸ hf_block ⟨m, by omega⟩), hy_block⟩
      rw [strideIntervalBlock_inter_succ (by omega), Set.mem_singleton_iff] at hy_inter
      exact (hk_eq ▸ hky).trans (Fin.ext (congrArg Fin.val hy_inter))
  rw [← hrange_eq]
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    have hk_eq : (⟨r - 2 - (r - 2 - k.val), by omega⟩ : Fin (r - 1)) = k := Fin.ext (by
      dsimp; have := k.2; omega)
    have hfk := hf_val (r - 2 - k.val) (by have := k.2; omega)
    rw [hk_eq] at hfk
    refine ⟨k.val, k.2, ?_⟩
    rw [hfk]
    dsimp; congr 2; have := k.2; omega
  · rintro ⟨m, hm, hxm⟩
    have hfk := hf_val (r - 2 - m) (by omega)
    have hm_eq : r - 2 - (r - 2 - m) = m := by omega
    have hfin : (⟨r - 2 - (r - 2 - m), by omega⟩ : Fin (r - 1)) = ⟨m, hm⟩ := Fin.ext hm_eq
    rw [hfin] at hfk
    refine ⟨⟨m, hm⟩, Fin.ext ?_⟩
    have hval := congrArg Fin.val hfk
    dsimp at hval
    rw [hm_eq] at hval
    exact hval.trans hxm.symm

/-- For `2 ≤ r`, any set `B` of cardinality at most `r - 1` meeting every `strideIntervalBlock r i`
(`i + 2 < 2 * r`) is disjoint from `strideWrapBlock r`. -/
theorem disjoint_strideWrapBlock_of_hitting_strideIntervalBlock {r : ℕ} (hr : 2 ≤ r)
    {B : Set (Fin (r * (2 * r - 1)))} (hBcard : B.ncard ≤ r - 1)
    (hBhit : ∀ i, i + 2 < 2 * r → (strideIntervalBlock r i ∩ B).Nonempty) :
    Disjoint B (strideWrapBlock r) := by
  rw [eq_oddStrideSet_of_hitting_strideIntervalBlock hr hBcard hBhit, Set.disjoint_left]
  rintro x ⟨m, hm, hxm⟩ hxC
  rcases mem_strideWrapBlock_iff.mp hxC with hge | h0
  · rw [hxm] at hge
    have hle : 2 * r - 2 ≤ 2 * m + 1 := Nat.le_of_mul_le_mul_right hge (by omega)
    omega
  · rw [h0] at hxm
    have hpos := Nat.mul_pos (by omega : 0 < 2 * m + 1) (by omega : 0 < r)
    omega

end IntervalBlocksAndHittingSet

end Papers.arxiv_2203_03019
