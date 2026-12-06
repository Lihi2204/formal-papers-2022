module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02369.DistinctExtensions
public import Papers.arxiv_2212_02369.GaussCylinders
public import Papers.arxiv_2212_02369.OddExtensions

/-!
# Combined Partition Identities, Summary-Table Splits, and Parametric Triangle Examples

Unified counting and bijective identities combining Euler's odd-distinct theorem with the
slow-triangle decompositions of $\mathcal{D}(n)$ and $\mathcal{O}(n)$, compiling disproof witnesses
for the statement discrepancies in Sections 3.1, 4.2, 4.4, and 5, a joint intended-domain
non-vacuity witness at $n = 15$, explicit dimension-two and dimension-at-least-three membership
characterizations completing the summary table of Section 5, and parametric worked evaluations of
the slow triangle map $T$ from Section 3.1.

## Main declarations

- **Combined extended-odd union and bijection**: `extOddUnion`, `mem_extOddUnion`,
  `extOddUnion_zero`, `disjoint_odds_inter_dim_one_extOdd0` (`1`), `card_extOddUnion`,
  `oddsEquivExtOddUnion`, `coe_oddsEquivExtOddUnion_apply`,
  `coe_oddsEquivExtOddUnion_symm_apply`, `card_odds_eq_card_extOddUnion`,
  `card_odds_zero_ne_card_extOddUnion_zero`.
- **Four-way combined counting, errata disproofs, and joint witness**:
  `card_distincts_odds_extDistinct_extOdd`,
  `card_distincts_eq_one_add_extDistinct_of_not_dvd`,
  `combined_item3_singleton_erratum_three`,
  `combined_omitted_divThree_erratum_three`,
  `combined_identities_fifteen_witness`.
- **Section 5 summary-table dimension splits**:
  `mem_triangle0_of_eq_two` (`1`, `D`, and `of_three_le`),
  `mem_triangle00_of_eq_two` (`01`, `10`, `11`, and `of_three_le`),
  `mem_imageM0_of_eq_two` (`1`),
  `mem_firstImage00_of_eq_two` (`01`, `10`, `11`, and `of_three_le`),
  `mem_secondImage00_of_eq_two` (`01`, `10`, `11`, and `of_three_le`),
  `summary_table_omitted_mult_errata`.
- **Section 3.1 parametric worked examples and additional errata witnesses**:
  `triangleMap_six_five_four_two`, `triangleMap_nine_five_four_two`,
  `triangleMap_six_five_four_one`, `triangleMap_six_three`,
  `triangleD_mult_typo_and_inv1_domain_erratum`,
  `gaussCylinder_composite_exponent_erratum`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`:
- Section 4.4 (, lines 940–955): `extOddUnion`, `card_extOddUnion`,
  `oddsEquivExtOddUnion`, `card_odds_eq_card_extOddUnion`,
  `card_distincts_odds_extDistinct_extOdd`,
  `card_distincts_eq_one_add_extDistinct_of_not_dvd`,
  `combined_item3_singleton_erratum_three`, `combined_omitted_divThree_erratum_three`,
  `combined_identities_fifteen_witness`.
- Section 5 (, lines 965–1016): `mem_triangle0_of_eq_two`–`mem_triangleD_of_three_le`,
  `mem_triangle00_of_eq_two`–`mem_triangle11_of_three_le`,
  `mem_imageM0_of_eq_two`, `mem_imageM1_of_eq_two`,
  `mem_firstImage00_of_eq_two`–`mem_firstImage11_of_three_le`,
  `mem_secondImage00_of_eq_two`–`mem_secondImage11_of_three_le`,
  `summary_table_omitted_mult_errata`
  (complementing rows $\mathcal{D}, \mathcal{E}_*, \mathcal{O}, \mathcal{F}_*$ in
  `DistinctExtensions.lean` and `OddExtensions.lean`).
- Section 3.1 (`lines 207, 211–220, 267`) and Section 4.2 (`line 806`):
  `triangleMap_six_five_four_two`, `triangleMap_nine_five_four_two`,
  `triangleMap_six_five_four_one`, `triangleMap_six_three`,
  `triangleD_mult_typo_and_inv1_domain_erratum`,
  `gaussCylinder_composite_exponent_erratum`.

## Formalization Notes

1. **Combined theorem item (3) (`main.tex` line 946)**: writes $\{(n) \times [1]\} \cup
   \mathcal{F}_0(n) \cup \mathcal{F}_1(n)$ instead of $(\mathcal{O}(n) \cap \mathcal{P}_1(n)) \cup
   \mathcal{F}_0(n) \cup \mathcal{F}_1(n)$ (`extOddUnion`), failing at $n = 3$
   (`combined_item3_singleton_erratum_three`).
2. **Combined theorem display (`main.tex` line 951)**: omits the divisibility-by-$3$ indicator from
   Section 4.3, failing at $n = 3$ (`combined_omitted_divThree_erratum_three`; literal form when
   $3 \nmid n$ in `card_distincts_eq_one_add_extDistinct_of_not_dvd`).
3. **Summary-table multiplicity and parity misprints (`main.tex` lines 1007, 1009, 1013–1015)**:
   `summary_table_omitted_mult_errata`.
4. **Section 3.1 multiplicity index and inverse-domain misprints (`main.tex` lines 207, 267) and
   Section 4.2 Gauss composite exponent (`main.tex` line 806)**:
   `triangleD_mult_typo_and_inv1_domain_erratum`, `gaussCylinder_composite_exponent_erratum`.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Section 4.4 Combined Theorem, Explicit Odd-Extension Bijection, and Errata Witnesses -/

/-- Repaired item-(3) union $(\mathcal{O}(n) \cap \mathcal{P}_1(n)) \cup \mathcal{F}_0(n) \cup
\mathcal{F}_1(n)$ combining dimension-one odd partitions with `extOdd0 n` and `extOdd1 n`. -/
@[expose] def extOddUnion (n : ℕ) : Finset n.Partition :=
  (odds n ∩ distinctPartSizes n 1) ∪ extOdd0 n ∪ extOdd1 n

/-- Definitional unfolding of `extOddUnion`. -/
theorem extOddUnion_def (n : ℕ) :
    extOddUnion n = (odds n ∩ distinctPartSizes n 1) ∪ extOdd0 n ∪ extOdd1 n := rfl

/-- Membership characterization for `extOddUnion n`. -/
@[simp, grind =]
theorem mem_extOddUnion {n : ℕ} {p : n.Partition} :
    p ∈ extOddUnion n ↔
      p ∈ odds n ∩ distinctPartSizes n 1 ∨ p ∈ extOdd0 n ∨ p ∈ extOdd1 n := by
  rw [extOddUnion_def, Finset.mem_union, Finset.mem_union, or_assoc]

/-- At `n = 0`, `extOddUnion 0` is empty since the empty partition has `0` distinct part sizes. -/
@[simp]
theorem extOddUnion_zero : extOddUnion 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  rw [mem_extOddUnion, extOdd0_zero, extOdd1_zero] at hp
  rcases hp with hp1 | hp0 | hp1'
  · have h1 := mem_distinctPartSizes.mp (Finset.mem_inter.mp hp1).2
    have h0 := numDistinctParts_zero p
    omega
  · exact Finset.notMem_empty p hp0
  · exact Finset.notMem_empty p hp1'

/-- Disjointness of dimension-one odd partitions `odds n ∩ distinctPartSizes n 1` and
`extOdd0 n`. -/
theorem disjoint_odds_inter_dim_one_extOdd0 (n : ℕ) :
    Disjoint (odds n ∩ distinctPartSizes n 1) (extOdd0 n) :=
  Finset.disjoint_left.mpr fun _ hp1 hp0 ↦ by
    have := mem_distinctPartSizes.mp (Finset.mem_inter.mp hp1).2
    have := two_le_numDistinctParts_of_mem_extOdd0 hp0
    omega

/-- Disjointness of dimension-one odd partitions `odds n ∩ distinctPartSizes n 1` and
`extOdd1 n`. -/
theorem disjoint_odds_inter_dim_one_extOdd1 (n : ℕ) :
    Disjoint (odds n ∩ distinctPartSizes n 1) (extOdd1 n) :=
  Finset.disjoint_left.mpr fun _ hp1 hp1' ↦ by
    have := mem_distinctPartSizes.mp (Finset.mem_inter.mp hp1).2
    have := two_le_numDistinctParts_of_mem_extOdd1 hp1'
    omega

/-- For every positive integer `n`, `|(extOddUnion n)|` equals the number of odd divisors of `n`
plus `|(extOdd0 n)|` plus `|(extOdd1 n)|`. -/
theorem card_extOddUnion {n : ℕ} (hn : 0 < n) :
    (extOddUnion n).card =
      (n.divisors.filter Odd).card + (extOdd0 n).card + (extOdd1 n).card := by
  rw [extOddUnion_def,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_odds_inter_dim_one_extOdd1 n, disjoint_extOdd0_extOdd1 n⟩),
    Finset.card_union_of_disjoint (disjoint_odds_inter_dim_one_extOdd0 n),
    card_odds_inter_distinctPartSizes_one hn]

/-- Every odd partition with at least two distinct part sizes lies in `triangle0 n` or
`triangle1 n`. -/
theorem mem_triangle0_or_triangle1_of_mem_odds {n : ℕ} {p : n.Partition}
    (hp_odd : p ∈ odds n) (hp2 : 2 ≤ p.numDistinctParts) :
    p ∈ triangle0 n ∨ p ∈ triangle1 n := by
  have hmem : p ∈ triangle0 n ∪ triangle1 n ∪ triangleD n := by
    rw [triangle0_union_triangle1_union_triangleD]
    exact mem_distinctPartSizesGe.mpr hp2
  rcases Finset.mem_union.mp hmem with h01 | hD
  · exact Finset.mem_union.mp h01
  · exact False.elim <| Finset.notMem_empty p <|
      odds_inter_triangleD_eq_empty n ▸ Finset.mem_inter.mpr ⟨hp_odd, hD⟩

/-- Forward membership of the piecewise slow-triangle action sending `odds n` into
`extOddUnion n` for positive `n`. -/
theorem oddsToExtOddUnion_mem {n : ℕ} (hn : 0 < n) {p : n.Partition} (hp_odd : p ∈ odds n) :
    (if hp2 : 2 ≤ p.numDistinctParts then triangleMap p hp2 else p) ∈ extOddUnion n := by
  split_ifs with hp2
  · rw [mem_extOddUnion]
    rcases mem_triangle0_or_triangle1_of_mem_odds hp_odd hp2 with hp0 | hp1
    · exact Or.inr (Or.inl ((mem_odds_iff_triangleMap_mem_extOdd0 hp0).mp hp_odd))
    · exact Or.inr (Or.inr ((mem_odds_iff_triangleMap_mem_extOdd1 hp1).mp hp_odd))
  · have hpos := numDistinctParts_pos hn p
    exact mem_extOddUnion.mpr
      (Or.inl (Finset.mem_inter.mpr ⟨hp_odd, mem_distinctPartSizes.mpr (by omega)⟩))

/-- Inverse membership of the piecewise inverse action sending `extOddUnion n` back into
`odds n`. -/
theorem extOddUnionToOdds_mem {n : ℕ} {q : n.Partition} (hq : q ∈ extOddUnion n) :
    (if hq0 : q ∈ extOdd0 n then
      triangleInv0 q (extOdd0_subset_imageM0 n hq0)
    else if hq1 : q ∈ extOdd1 n then
      triangleInv1 q (extOdd1_subset_imageM1 n hq1)
    else q) ∈ odds n := by
  split_ifs with hq0 hq1
  · exact triangleInv0_mem_odds hq0
  · exact triangleInv1_mem_odds hq1
  · rcases mem_extOddUnion.mp hq with h1 | h0 | h1'
    · exact (Finset.mem_inter.mp h1).1
    · exact absurd h0 hq0
    · exact absurd h1' hq1

/-- Explicit fiberwise bijection $\mathcal{O}(n) \simeq \mathrm{extOddUnion}(n)$ for any positive
integer `n`, acting as `triangleMap` on odd partitions with at least two distinct part sizes and as
the identity on dimension-one odd partitions. -/
@[expose] def oddsEquivExtOddUnion {n : ℕ} (hn : 0 < n) :
    ↥(odds n) ≃ ↥(extOddUnion n) where
  toFun p := ⟨if hp2 : 2 ≤ p.1.numDistinctParts then triangleMap p.1 hp2 else p.1,
    oddsToExtOddUnion_mem hn p.2⟩
  invFun q := ⟨if hq0 : q.1 ∈ extOdd0 n then
      triangleInv0 q.1 (extOdd0_subset_imageM0 n hq0)
    else if hq1 : q.1 ∈ extOdd1 n then
      triangleInv1 q.1 (extOdd1_subset_imageM1 n hq1)
    else q.1, extOddUnionToOdds_mem q.2⟩
  left_inv p := by
    apply Subtype.ext
    by_cases hp2 : 2 ≤ p.1.numDistinctParts
    · simp only [hp2, ↓reduceDIte]
      rcases mem_triangle0_or_triangle1_of_mem_odds p.2 hp2 with hp0 | hp1
      · have hq0 : triangleMap p.1 hp2 ∈ extOdd0 n :=
          (mem_odds_iff_triangleMap_mem_extOdd0 hp0).mp p.2
        rw [dite_eq_left hq0]
        exact triangleInv0_triangleMap hp0 hp2
      · have hq1 : triangleMap p.1 hp2 ∈ extOdd1 n :=
          (mem_odds_iff_triangleMap_mem_extOdd1 hp1).mp p.2
        have hq0 : triangleMap p.1 hp2 ∉ extOdd0 n :=
          Finset.disjoint_right.mp (disjoint_extOdd0_extOdd1 n) hq1
        rw [dite_eq_right hq0, dite_eq_left hq1]
        exact triangleInv1_triangleMap hp1 hp2
    · simp only [hp2, ↓reduceDIte]
      have hq0 : p.1 ∉ extOdd0 n := fun h ↦ hp2 (two_le_numDistinctParts_of_mem_extOdd0 h)
      have hq1 : p.1 ∉ extOdd1 n := fun h ↦ hp2 (two_le_numDistinctParts_of_mem_extOdd1 h)
      rw [dite_eq_right hq0, dite_eq_right hq1]
  right_inv q := by
    apply Subtype.ext
    by_cases hq0 : q.1 ∈ extOdd0 n
    · simp only [hq0, ↓reduceDIte]
      have hqM0 := extOdd0_subset_imageM0 n hq0
      have hp2 := two_le_numDistinctParts_of_mem_triangle0 (triangleInv0_mem_triangle0 hqM0)
      rw [dite_eq_left hp2]
      exact triangleMap_triangleInv0 hqM0
    · by_cases hq1 : q.1 ∈ extOdd1 n
      · simp only [hq0, hq1, ↓reduceDIte]
        have hqM1 := extOdd1_subset_imageM1 n hq1
        have hp2 := two_le_numDistinctParts_of_mem_triangle1 (triangleInv1_mem_triangle1 hqM1)
        rw [dite_eq_left hp2]
        exact triangleMap_triangleInv1 hqM1
      · simp only [hq0, hq1, ↓reduceDIte]
        have h1 : q.1.numDistinctParts = 1 := by
          rcases mem_extOddUnion.mp q.2 with h | h | h
          · exact mem_distinctPartSizes.mp (Finset.mem_inter.mp h).2
          · exact absurd h hq0
          · exact absurd h hq1
        rw [dite_eq_right (by omega : ¬ 2 ≤ q.1.numDistinctParts)]

/-- Coerced forward action of `oddsEquivExtOddUnion`. -/
@[simp]
theorem coe_oddsEquivExtOddUnion_apply {n : ℕ} (hn : 0 < n) (p : ↥(odds n)) :
    (oddsEquivExtOddUnion hn p : n.Partition) =
      if hp2 : 2 ≤ p.1.numDistinctParts then triangleMap p.1 hp2 else p.1 := rfl

/-- Coerced inverse action of `oddsEquivExtOddUnion`. -/
@[simp]
theorem coe_oddsEquivExtOddUnion_symm_apply {n : ℕ} (hn : 0 < n) (q : ↥(extOddUnion n)) :
    ((oddsEquivExtOddUnion hn).symm q : n.Partition) =
      if hq0 : q.1 ∈ extOdd0 n then
        triangleInv0 q.1 (extOdd0_subset_imageM0 n hq0)
      else if hq1 : q.1 ∈ extOdd1 n then
        triangleInv1 q.1 (extOdd1_subset_imageM1 n hq1)
      else q.1 := rfl

/-- For every positive integer `n`, `|(odds n)| = |(extOddUnion n)|`. -/
theorem card_odds_eq_card_extOddUnion {n : ℕ} (hn : 0 < n) :
    (odds n).card = (extOddUnion n).card := by
  rw [← Fintype.card_coe (odds n), ← Fintype.card_coe (extOddUnion n)]
  exact Fintype.card_congr (oddsEquivExtOddUnion hn)

/-- Sharpness of the positivity guard `0 < n` in `card_odds_eq_card_extOddUnion`: at `n = 0`,
`|(odds 0)| = 1` whereas `|(extOddUnion 0)| = 0`. -/
theorem card_odds_zero_ne_card_extOddUnion_zero :
    (odds 0).card = 1 ∧ (extOddUnion 0).card = 0 ∧ (odds 0).card ≠ (extOddUnion 0).card := by
  have hodds : odds 0 = Finset.univ := by
    ext p
    simp only [Finset.mem_univ, iff_true, mem_odds_iff_forall_odd_partAt]
    intro i
    have := numDistinctParts_zero p
    exact absurd i.isLt (by omega)
  have hc1 : (odds 0).card = 1 := by rw [hodds, Finset.card_univ]; exact Fintype.card_unique
  have hc0 : (extOddUnion 0).card = 0 := by rw [extOddUnion_zero, Finset.card_empty]
  exact ⟨hc1, hc0, by omega⟩

/-- Four-way combined partition counting identity for any positive integer `n`:
`|(distincts n)|`, `|(odds n)|`, and `|(extOddUnion n)|` all coincide and equal both the
repaired distinct-extension sum `1 + |extDistinct0 n| + |extDistinct1 n| + |extDistinctD n| +
1_{3 ∣ n}` and the odd-extension sum `|oddDivisors n| + |extOdd0 n| + |extOdd1 n|`. -/
theorem card_distincts_odds_extDistinct_extOdd {n : ℕ} (hn : 0 < n) :
    (distincts n).card = (odds n).card ∧
    (odds n).card = (extOddUnion n).card ∧
    (distincts n).card = 1 + (extDistinct0 n).card + (extDistinct1 n).card +
      (extDistinctD n).card + (if 3 ∣ n then 1 else 0) ∧
    (distincts n).card =
      (n.divisors.filter Odd).card + (extOdd0 n).card + (extOdd1 n).card :=
  ⟨(euler_partition_identity n).symm,
   card_odds_eq_card_extOddUnion hn,
   card_distincts_eq_one_add_extDistinct hn,
   card_distincts_eq_oddDivisors_add_extOdd hn⟩

/-- When `3` does not divide the positive integer `n`, `|(distincts n)|` equals the literal sum
`1 + |extDistinct0 n| + |extDistinct1 n| + |extDistinctD n|`. -/
theorem card_distincts_eq_one_add_extDistinct_of_not_dvd {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    (distincts n).card =
      1 + (extDistinct0 n).card + (extDistinct1 n).card + (extDistinctD n).card := by
  rw [card_distincts_eq_one_add_extDistinct hn, ite_eq_right h3, add_zero]

private theorem card_odds_three_and_distincts_three :
    (odds 3).card = 2 ∧ (distincts 3).card = 2 := by
  have ho : (odds 3).card = 2 := by
    rw [card_odds_eq_oddDivisors_add_extOdd (by omega : 0 < 3), extOdd0_three, extOdd1_three]
    decide
  exact ⟨ho, (euler_partition_identity 3).symm.trans ho⟩

/-- Disproof at `n = 3` (`0 < 3`) of replacing `odds 3 ∩ distinctPartSizes 3 1` by the singleton
`{indiscrete 3}` (`{(3) × [1]}`) in item (3) of the combined theorem: the singleton union has
cardinality `1`, whereas `|(distincts 3)| = |(odds 3)| = 2`. -/
theorem combined_item3_singleton_erratum_three :
    (0 : ℕ) < 3 ∧
    (distincts 3).card = 2 ∧
    (odds 3).card = 2 ∧
    ({indiscrete 3} ∪ extOdd0 3 ∪ extOdd1 3).card = 1 ∧
    (distincts 3).card ≠ ({indiscrete 3} ∪ extOdd0 3 ∪ extOdd1 3).card ∧
    (odds 3).card ≠ ({indiscrete 3} ∪ extOdd0 3 ∪ extOdd1 3).card := by
  obtain ⟨ho, hd⟩ := card_odds_three_and_distincts_three
  have hsing : ({indiscrete 3} ∪ extOdd0 3 ∪ extOdd1 3).card = 1 := by
    rw [extOdd0_three, extOdd1_three, Finset.union_empty, Finset.union_empty,
      Finset.card_singleton]
  exact ⟨by omega, hd, ho, hsing, by omega, by omega⟩

/-- Disproof at `n = 3` (`0 < 3`, `3 ∣ 3`) of omitting the divisibility-by-`3` indicator in the
combined display: `1 + |extDistinct0 3| + |extDistinct1 3| + |extDistinctD 3| = 1`, whereas
`|(distincts 3)| = 2`. -/
theorem combined_omitted_divThree_erratum_three :
    (0 : ℕ) < 3 ∧ (3 : ℕ) ∣ 3 ∧
    (distincts 3).card = 2 ∧
    1 + (extDistinct0 3).card + (extDistinct1 3).card + (extDistinctD 3).card = 1 ∧
    (distincts 3).card ≠
      1 + (extDistinct0 3).card + (extDistinct1 3).card + (extDistinctD 3).card := by
  have hd := card_odds_three_and_distincts_three.2
  have hmain := card_distincts_eq_one_add_extDistinct (n := 3) (by omega)
  rw [hd, ite_eq_left (by omega : 3 ∣ 3)] at hmain
  exact ⟨by omega, by omega, hd, by omega, by omega⟩

/-- Joint intended-domain non-vacuity witness at `n = 15`: `0 < 15`, `3 ∣ 15`, all three
distinct-extension finsets `extDistinct0 15`, `extDistinct1 15`, `extDistinctD 15` and both
odd-extension finsets `extOdd0 15`, `extOdd1 15` are simultaneously nonempty, and `15` has `4` odd
divisors, so every summand in both decompositions of `card_distincts_odds_extDistinct_extOdd` is
strictly positive. -/
theorem combined_identities_fifteen_witness :
    (0 : ℕ) < 15 ∧ (3 : ℕ) ∣ 15 ∧
    (extDistinct0 15).Nonempty ∧ (extDistinct1 15).Nonempty ∧ (extDistinctD 15).Nonempty ∧
    (extOdd0 15).Nonempty ∧ (extOdd1 15).Nonempty ∧
    ((15 : ℕ).divisors.filter Odd).card = 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF0, hF1, hdiv⟩ :=
    odd_extensions_fifteen_witness
  have hA71 : StrictAnti (![7, 1] : Fin 2 → ℕ) := by decide
  have hA13_1 : StrictAnti (![13, 1] : Fin 2 → ℕ) := by decide
  have hA531 : StrictAnti (![5, 3, 1] : Fin 3 → ℕ) := by decide
  let q₀ : (15 : ℕ).Partition :=
    ofPartMult ![7, 1] ![2, 1] hA71 (by decide) (by decide) (by decide)
  let q₁ : (15 : ℕ).Partition :=
    ofPartMult ![13, 1] ![1, 2] hA13_1 (by decide) (by decide) (by decide)
  let qD : (15 : ℕ).Partition :=
    ofPartMult ![5, 3, 1] ![2, 1, 2] hA531 (by decide) (by decide) (by decide)
  have hq0 : q₀ ∈ extDistinct0 15 := by
    rw [mem_extDistinct0_of_numDistinctParts_eq_two
      (numDistinctParts_ofPartMult ![7, 1] ![2, 1] hA71 _ _ _)]
    exact ⟨largestMult_eq_of_parts_sum ![7, 1] ![2, 1] (by omega) hA71 (by decide) rfl,
      smallestMult_eq_of_parts_sum ![7, 1] ![2, 1] (by omega) hA71 (by decide) rfl⟩
  have hq1 : q₁ ∈ extDistinct1 15 := by
    rw [mem_extDistinct1_of_numDistinctParts_eq_two
      (numDistinctParts_ofPartMult ![13, 1] ![1, 2] hA13_1 _ _ _)]
    exact ⟨largestMult_eq_of_parts_sum ![13, 1] ![1, 2] (by omega) hA13_1 (by decide) rfl,
      smallestMult_eq_of_parts_sum ![13, 1] ![1, 2] (by omega) hA13_1 (by decide) rfl⟩
  have hqD : qD ∈ extDistinctD 15 := by
    have hd3 : qD.numDistinctParts = 3 :=
      numDistinctParts_ofPartMult ![5, 3, 1] ![2, 1, 2] hA531 _ _ _
    rw [mem_extDistinctD_of_three_le_numDistinctParts hd3.ge]
    refine ⟨largestMult_eq_of_parts_sum ![5, 3, 1] ![2, 1, 2] (by omega) hA531 (by decide) rfl,
      smallestMult_eq_of_parts_sum ![5, 3, 1] ![2, 1, 2] (by omega) hA531 (by decide) rfl,
      fun i hi0 hi2 ↦ ?_⟩
    rw [multAt_eq_of_parts_sum ![5, 3, 1] ![2, 1, 2] hA531 (by decide) rfl i]
    have hi1 : (Fin.cast hd3 i : Fin 3) = 1 := Fin.ext (by dsimp; omega)
    rw [hi1]; rfl
  exact ⟨by omega, by omega, ⟨q₀, hq0⟩, ⟨q₁, hq1⟩, ⟨qD, hqD⟩, hF0, hF1, hdiv⟩

/-! ### Section 5 Summary-Table Characterizations in Dimensions `2` and `≥ 3` -/

/-- Summary-table characterization of $\triangle_0(n)$ in dimension `2`: `λ₁ < 2 λ₂`. -/
theorem mem_triangle0_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle0 n ↔ p.largestPart < 2 * secondLargestPart p hp2.ge := by
  rw [mem_triangle0]
  have hsec := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hp2.ge, by omega⟩⟩

/-- Summary-table characterization of $\triangle_0(n)$ in dimension `3 ≤ m`: `λ₁ < λ₂ + λ_m`. -/
theorem mem_triangle0_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle0 n ↔ p.largestPart < secondLargestPart p (by omega) + p.smallestPart := by
  rw [mem_triangle0]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Summary-table characterization of $\triangle_1(n)$ in dimension `2`: `2 λ₂ < λ₁`. -/
theorem mem_triangle1_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle1 n ↔ 2 * secondLargestPart p hp2.ge < p.largestPart := by
  rw [mem_triangle1]
  have hsec := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hp2.ge, by omega⟩⟩

/-- Summary-table characterization of $\triangle_1(n)$ in dimension `3 ≤ m`: `λ₂ + λ_m < λ₁`. -/
theorem mem_triangle1_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle1 n ↔ secondLargestPart p (by omega) + p.smallestPart < p.largestPart := by
  rw [mem_triangle1]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Summary-table characterization of $\triangle_D(n)$ in dimension `2`: `λ₁ = 2 λ₂`. -/
theorem mem_triangleD_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangleD n ↔ p.largestPart = 2 * secondLargestPart p hp2.ge := by
  rw [mem_triangleD]
  have hsec := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hp2.ge, by omega⟩⟩

/-- Summary-table characterization of $\triangle_D(n)$ in dimension `3 ≤ m`: `λ₁ = λ₂ + λ_m`. -/
theorem mem_triangleD_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangleD n ↔ p.largestPart = secondLargestPart p (by omega) + p.smallestPart := by
  rw [mem_triangleD]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Summary-table characterization of $\triangle_{00}(n)$ in dimension `2`:
`λ₁ < 2 λ₂` and `3 λ₂ < 2 λ₁`. -/
theorem mem_triangle00_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle00 n ↔
      p.largestPart < 2 * secondLargestPart p hp2.ge ∧
        3 * secondLargestPart p hp2.ge < 2 * p.largestPart := by
  rw [mem_triangle00_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) (fun ⟨_, hm⟩ ↦ hm), fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Summary-table characterization of $\triangle_{00}(n)$ in dimension `3 ≤ m`:
`λ₁ < λ₂ + λ_m` and `2 λ₂ < λ₁ + λ₃`. -/
theorem mem_triangle00_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle00 n ↔
      p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
        2 * secondLargestPart p (by omega) < p.largestPart + partAt p ⟨2, hp3⟩ := by
  rw [mem_triangle00_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Summary-table characterization of $\triangle_{01}(n)$ in dimension `2`:
`λ₁ < 2 λ₂` and `2 λ₁ < 3 λ₂`. -/
theorem mem_triangle01_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle01 n ↔
      p.largestPart < 2 * secondLargestPart p hp2.ge ∧
        2 * p.largestPart < 3 * secondLargestPart p hp2.ge := by
  rw [mem_triangle01_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) (fun ⟨_, hm⟩ ↦ hm), fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Summary-table characterization of $\triangle_{01}(n)$ in dimension `3 ≤ m`:
`λ₁ < λ₂ + λ_m` and `λ₁ + λ₃ < 2 λ₂`. -/
theorem mem_triangle01_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle01 n ↔
      p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
        p.largestPart + partAt p ⟨2, hp3⟩ < 2 * secondLargestPart p (by omega) := by
  rw [mem_triangle01_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Summary-table characterization of $\triangle_{10}(n)$ in dimension `2`:
`2 λ₂ < λ₁` and `λ₁ < 3 λ₂`. -/
theorem mem_triangle10_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle10 n ↔
      2 * secondLargestPart p hp2.ge < p.largestPart ∧
        p.largestPart < 3 * secondLargestPart p hp2.ge := by
  rw [mem_triangle10_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) (fun ⟨_, hm⟩ ↦ hm), fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Summary-table characterization of $\triangle_{10}(n)$ in dimension `3 ≤ m`:
`λ₂ + λ_m < λ₁` and `λ₁ < λ₂ + 2 λ_m`. -/
theorem mem_triangle10_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle10 n ↔
      secondLargestPart p (by omega) + p.smallestPart < p.largestPart ∧
        p.largestPart < secondLargestPart p (by omega) + 2 * p.smallestPart := by
  rw [mem_triangle10_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Summary-table characterization of $\triangle_{11}(n)$ in dimension `2`: `3 λ₂ < λ₁`. -/
theorem mem_triangle11_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ triangle11 n ↔ 3 * secondLargestPart p hp2.ge < p.largestPart := by
  rw [mem_triangle11_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) (fun ⟨_, hm⟩ ↦ hm), fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Summary-table characterization of $\triangle_{11}(n)$ in dimension `3 ≤ m`:
`λ₂ + 2 λ_m < λ₁`. -/
theorem mem_triangle11_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ triangle11 n ↔ secondLargestPart p (by omega) + 2 * p.smallestPart < p.largestPart := by
  rw [mem_triangle11_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Summary-table characterization of $M_0(n)$ in dimension `2`: `k₂ < k₁`. -/
theorem mem_imageM0_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ imageM0 n ↔ secondLargestMult p hp2.ge < largestMult p := by
  rw [mem_imageM0, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]

/-- Summary-table characterization of $M_1(n)$ in dimension `2`: `k₁ < k₂`. -/
theorem mem_imageM1_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ imageM1 n ↔ largestMult p < secondLargestMult p hp2.ge := by
  rw [mem_imageM1, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]

/-- Characterization of $T_0(\triangle_{00}(n))$ in dimension `2`: `λ₁ < 2 λ₂` and `k₂ < k₁`. -/
theorem mem_firstImage00_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ firstImage00 n ↔
      p.largestPart < 2 * secondLargestPart p hp2.ge ∧
        secondLargestMult p hp2.ge < largestMult p := by
  rw [firstImage00_def, Finset.mem_inter, mem_triangle0_of_eq_two hp2, mem_imageM0_of_eq_two hp2]

/-- Characterization of $T_0(\triangle_{00}(n))$ in dimension `3 ≤ m`: `λ₁ < λ₂ + λ_m`,
`k_m < k₁`. -/
theorem mem_firstImage00_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ firstImage00 n ↔
      p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
        smallestMult p < largestMult p := by
  rw [firstImage00_def, Finset.mem_inter, mem_triangle0_of_three_le hp3, mem_imageM0]

/-- Characterization of $T_0(\triangle_{01}(n))$ in dimension `2`: `2 λ₂ < λ₁` and `k₂ < k₁`. -/
theorem mem_firstImage01_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ firstImage01 n ↔
      2 * secondLargestPart p hp2.ge < p.largestPart ∧
        secondLargestMult p hp2.ge < largestMult p := by
  rw [firstImage01_def, Finset.mem_inter, mem_triangle1_of_eq_two hp2, mem_imageM0_of_eq_two hp2]

/-- Characterization of $T_0(\triangle_{01}(n))$ in dimension `3 ≤ m`: `λ₂ + λ_m < λ₁`,
`k_m < k₁`. -/
theorem mem_firstImage01_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ firstImage01 n ↔
      secondLargestPart p (by omega) + p.smallestPart < p.largestPart ∧
        smallestMult p < largestMult p := by
  rw [firstImage01_def, Finset.mem_inter, mem_triangle1_of_three_le hp3, mem_imageM0]

/-- Characterization of $T_1(\triangle_{10}(n))$ in dimension `2`: `λ₁ < 2 λ₂` and `k₁ < k₂`. -/
theorem mem_firstImage10_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ firstImage10 n ↔
      p.largestPart < 2 * secondLargestPart p hp2.ge ∧
        largestMult p < secondLargestMult p hp2.ge := by
  rw [firstImage10_def, Finset.mem_inter, mem_triangle0_of_eq_two hp2, mem_imageM1_of_eq_two hp2]

/-- Characterization of $T_1(\triangle_{10}(n))$ in dimension `3 ≤ m`: `λ₁ < λ₂ + λ_m`,
`k₁ < k_m`. -/
theorem mem_firstImage10_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ firstImage10 n ↔
      p.largestPart < secondLargestPart p (by omega) + p.smallestPart ∧
        largestMult p < smallestMult p := by
  rw [firstImage10_def, Finset.mem_inter, mem_triangle0_of_three_le hp3, mem_imageM1]

/-- Characterization of $T_1(\triangle_{11}(n))$ in dimension `2`: `2 λ₂ < λ₁` and `k₁ < k₂`. -/
theorem mem_firstImage11_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ firstImage11 n ↔
      2 * secondLargestPart p hp2.ge < p.largestPart ∧
        largestMult p < secondLargestMult p hp2.ge := by
  rw [firstImage11_def, Finset.mem_inter, mem_triangle1_of_eq_two hp2, mem_imageM1_of_eq_two hp2]

/-- Characterization of $T_1(\triangle_{11}(n))$ in dimension `3 ≤ m`: `λ₂ + λ_m < λ₁`,
`k₁ < k_m`. -/
theorem mem_firstImage11_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ firstImage11 n ↔
      secondLargestPart p (by omega) + p.smallestPart < p.largestPart ∧
        largestMult p < smallestMult p := by
  rw [firstImage11_def, Finset.mem_inter, mem_triangle1_of_three_le hp3, mem_imageM1]

/-- Characterization of $T_0(T_0(\triangle_{00}(n)))$ in dimension `2`: `k₂ < k₁ < 2 k₂`. -/
theorem mem_secondImage00_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ secondImage00 n ↔
      secondLargestMult p hp2.ge < largestMult p ∧
        largestMult p < 2 * secondLargestMult p hp2.ge := by
  rw [mem_secondImage00, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) And.right, fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Characterization of $T_0(T_0(\triangle_{00}(n)))$ in dimension `3 ≤ m`: `k_{m-1} < k_m < k₁`. -/
theorem mem_secondImage00_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ secondImage00 n ↔
      penultimateMult p (by omega) < smallestMult p ∧ smallestMult p < largestMult p := by
  rw [mem_secondImage00]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Characterization of $T_1(T_0(\triangle_{01}(n)))$ in dimension `2`: `k₁ < k₂ < 2 k₁`. -/
theorem mem_secondImage01_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ secondImage01 n ↔
      largestMult p < secondLargestMult p hp2.ge ∧
        secondLargestMult p hp2.ge < 2 * largestMult p := by
  rw [mem_secondImage01, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]

/-- Summary-table characterization of $T_1(T_0(\triangle_{01}(n)))$ in dimension `3 ≤ m`
(specializing `mem_secondImage01` to the `dim ≥ 3` column): `k₁ < k_m < 2 k₁`. -/
theorem mem_secondImage01_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ secondImage01 n ↔
      largestMult p < smallestMult p ∧ smallestMult p < 2 * largestMult p := by
  rw [secondImage01_def, Finset.mem_filter, mem_distinctPartSizesGe,
    and_iff_right (Nat.le_of_succ_le hp3)]

/-- Characterization of $T_0(T_1(\triangle_{10}(n)))$ in dimension `2`: `2 k₂ < k₁`. -/
theorem mem_secondImage10_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ secondImage10 n ↔ 2 * secondLargestMult p hp2.ge < largestMult p := by
  rw [mem_secondImage10, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]
  exact ⟨fun h ↦ h.elim (fun ⟨h3, _⟩ ↦ by omega) And.right, fun h ↦ Or.inr ⟨hp2, h⟩⟩

/-- Characterization of $T_0(T_1(\triangle_{10}(n)))$ in dimension `3 ≤ m`: `k_m < k_{m-1}` and
`k_m < k₁`. -/
theorem mem_secondImage10_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ secondImage10 n ↔
      smallestMult p < penultimateMult p (by omega) ∧ smallestMult p < largestMult p := by
  rw [mem_secondImage10]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hm⟩ ↦ hm) (fun ⟨h2, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hp3, h⟩⟩

/-- Characterization of $T_1(T_1(\triangle_{11}(n)))$ in dimension `2`: `2 k₁ < k₂`. -/
theorem mem_secondImage11_of_eq_two {n : ℕ} {p : n.Partition} (hp2 : p.numDistinctParts = 2) :
    p ∈ secondImage11 n ↔ 2 * largestMult p < secondLargestMult p hp2.ge := by
  rw [mem_secondImage11, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two hp2]

/-- Summary-table characterization of $T_1(T_1(\triangle_{11}(n)))$ in dimension `3 ≤ m`
(specializing `mem_secondImage11` to the `dim ≥ 3` column): `2 k₁ < k_m`. -/
theorem mem_secondImage11_of_three_le {n : ℕ} {p : n.Partition} (hp3 : 3 ≤ p.numDistinctParts) :
    p ∈ secondImage11 n ↔ 2 * largestMult p < smallestMult p := by
  rw [secondImage11_def, Finset.mem_filter, mem_distinctPartSizesGe,
    and_iff_right (Nat.le_of_succ_le hp3)]

/-! ### Section 3.1 Parametric Worked Examples of the Slow Triangle Map -/

private theorem extremal_ofPartMult4 (n : ℕ) (pv mv : Fin 4 → ℕ)
    (hA : StrictAnti pv) (hpp : ∀ i, 0 < pv i) (hmp : ∀ i, 0 < mv i)
    (hS : ∑ i, mv i * pv i = n) :
    let p := ofPartMult pv mv hA hpp hmp hS
    ∃ hp2 : 2 ≤ p.numDistinctParts,
      p.largestPart = pv 0 ∧ secondLargestPart p hp2 = pv 1 ∧
      p.smallestPart = pv 3 ∧ largestMult p = mv 0 := by
  refine ⟨by rw [numDistinctParts_ofPartMult]; omega,
    largestPart_eq_of_parts_sum pv mv (by omega) hA hmp rfl,
    secondLargestPart_eq_of_parts_sum pv mv (by omega) hA hmp rfl,
    smallestPart_eq_of_parts_sum pv mv (by omega) hA hmp rfl,
    largestMult_eq_of_parts_sum pv mv (by omega) hA hmp rfl⟩

/-- Parametric worked example on $\triangle_0$: for all positive multiplicities
`k₁, k₂, k₃, k₄ > 0`, $(6, 5, 4, 2) \times [k_1, k_2, k_3, k_4]$ lies in $\triangle_0$ and maps
under `triangleMap` to $(5, 4, 2, 1) \times [k_1 + k_2, k_3, k_4, k_1]$. -/
theorem triangleMap_six_five_four_two {k₁ k₂ k₃ k₄ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    let p := ofPartMult (n := 6 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ![6, 5, 4, 2] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
    p ∈ triangle0 (6 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ∧
      ∀ hp : 2 ≤ p.numDistinctParts,
        triangleMap p hp =
          ofPartMult (n := 6 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄)
            ![5, 4, 2, 1] ![k₁ + k₂, k₃, k₄, k₁] (by decide) (by decide)
            (by simp [Fin.forall_fin_succ, hk₁, hk₃, hk₄])
            (by simp [Fin.sum_univ_four]; ring) := by
  dsimp only
  obtain ⟨hp2, hlp, hsec, hsm, hlm⟩ :=
    extremal_ofPartMult4 (6 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ![6, 5, 4, 2] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp hsec hsm hlm
  refine ⟨mem_triangle0.mpr ⟨hp2, by omega⟩, fun hp ↦ Nat.Partition.ext ?_⟩
  have hsec' : secondLargestPart _ hp = 5 := hsec
  rw [parts_triangleMap, triangleParts_of_le (by omega), hlp, hsec', hlm,
    parts_ofPartMult, parts_ofPartMult, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (6 : ℕ) - 5 = 1 from rfl]
  rw [add_assoc (Multiset.replicate k₁ 6), add_assoc (Multiset.replicate k₁ 6),
    add_tsub_cancel_left, Multiset.replicate_add k₁ k₂ 5]
  ac_rfl

/-- Parametric worked example on $\triangle_1$: for all positive multiplicities
`k₁, k₂, k₃, k₄ > 0`, $(9, 5, 4, 2) \times [k_1, k_2, k_3, k_4]$ lies in $\triangle_1$ and maps
under `triangleMap` to $(7, 5, 4, 2) \times [k_1, k_2, k_3, k_1 + k_4]$. -/
theorem triangleMap_nine_five_four_two {k₁ k₂ k₃ k₄ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    let p := ofPartMult (n := 9 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ![9, 5, 4, 2] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
    p ∈ triangle1 (9 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ∧
      ∀ hp : 2 ≤ p.numDistinctParts,
        triangleMap p hp =
          ofPartMult (n := 9 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄)
            ![7, 5, 4, 2] ![k₁, k₂, k₃, k₁ + k₄] (by decide) (by decide)
            (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃])
            (by simp [Fin.sum_univ_four]; ring) := by
  dsimp only
  obtain ⟨hp2, hlp, hsec, hsm, hlm⟩ :=
    extremal_ofPartMult4 (9 * k₁ + 5 * k₂ + 4 * k₃ + 2 * k₄) ![9, 5, 4, 2] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp hsec hsm hlm
  refine ⟨mem_triangle1.mpr ⟨hp2, by omega⟩, fun hp ↦ Nat.Partition.ext ?_⟩
  have hsec' : secondLargestPart _ hp = 5 := hsec
  rw [parts_triangleMap, triangleParts_of_gt (by omega), hlp, hsm, hlm,
    parts_ofPartMult, parts_ofPartMult, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (9 : ℕ) - 2 = 7 from rfl]
  rw [add_assoc (Multiset.replicate k₁ 9), add_assoc (Multiset.replicate k₁ 9),
    add_tsub_cancel_left, Multiset.replicate_add k₁ k₄ 2]
  ac_rfl

/-- Parametric worked example on $\triangle_D \cap \mathcal{P}_{\geq 3}$: for all positive
multiplicities `k₁, k₂, k₃, k₄ > 0`, $(6, 5, 4, 1) \times [k_1, k_2, k_3, k_4]$ lies in
$\triangle_D$ and maps under `triangleMap` to $(5, 4, 1) \times [k_1 + k_2, k_3, k_1 + k_4]$. -/
theorem triangleMap_six_five_four_one {k₁ k₂ k₃ k₄ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    let p := ofPartMult (n := 6 * k₁ + 5 * k₂ + 4 * k₃ + k₄) ![6, 5, 4, 1] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
    p ∈ triangleD (6 * k₁ + 5 * k₂ + 4 * k₃ + k₄) ∧
      ∀ hp : 2 ≤ p.numDistinctParts,
        triangleMap p hp =
          ofPartMult (n := 6 * k₁ + 5 * k₂ + 4 * k₃ + k₄)
            ![5, 4, 1] ![k₁ + k₂, k₃, k₁ + k₄] (by decide) (by decide)
            (by simp [Fin.forall_fin_succ, hk₁, hk₃])
            (by simp [Fin.sum_univ_three]; ring) := by
  dsimp only
  obtain ⟨hp2, hlp, hsec, hsm, hlm⟩ :=
    extremal_ofPartMult4 (6 * k₁ + 5 * k₂ + 4 * k₃ + k₄) ![6, 5, 4, 1] ![k₁, k₂, k₃, k₄]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂, hk₃, hk₄])
      (by simp [Fin.sum_univ_four]; ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlp hsec hsm hlm
  refine ⟨mem_triangleD.mpr ⟨hp2, by omega⟩, fun hp ↦ Nat.Partition.ext ?_⟩
  have hsec' : secondLargestPart _ hp = 5 := hsec
  rw [parts_triangleMap, triangleParts_of_le (by omega), hlp, hsec', hlm,
    parts_ofPartMult, parts_ofPartMult, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (6 : ℕ) - 5 = 1 from rfl]
  rw [add_assoc (Multiset.replicate k₁ 6), add_assoc (Multiset.replicate k₁ 6),
    add_tsub_cancel_left, Multiset.replicate_add k₁ k₂ 5, Multiset.replicate_add k₁ k₄ 1]
  ac_rfl

/-- Parametric worked example on $\triangle_D \cap \mathcal{P}_2$: for all positive multiplicities
`k₁, k₂ > 0`, $(6, 3) \times [k_1, k_2]$ lies in $\triangle_D$ and maps under `triangleMap` to
$(3) \times [2 k_1 + k_2]$. -/
theorem triangleMap_six_three {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let p := ofPartMult (n := 6 * k₁ + 3 * k₂) ![6, 3] ![k₁, k₂]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hk₁, hk₂])
      (by simp [Fin.sum_univ_two]; ring)
    p ∈ triangleD (6 * k₁ + 3 * k₂) ∧
      ∀ hp : 2 ≤ p.numDistinctParts,
        triangleMap p hp =
          ofPartMult (n := 6 * k₁ + 3 * k₂)
            ![3] ![2 * k₁ + k₂] (by decide) (by decide) (by simp [hk₂]) (by simp; ring) := by
  dsimp only
  have hA : StrictAnti (![6, 3] : Fin 2 → ℕ) := by decide
  have hmp : ∀ i, 0 < (![k₁, k₂] : Fin 2 → ℕ) i := by simp [Fin.forall_fin_succ, hk₁, hk₂]
  have hS : ∑ i, (![k₁, k₂] : Fin 2 → ℕ) i * (![6, 3] : Fin 2 → ℕ) i = 6 * k₁ + 3 * k₂ := by
    simp [Fin.sum_univ_two]; ring
  let p := ofPartMult (n := 6 * k₁ + 3 * k₂) ![6, 3] ![k₁, k₂] hA (by decide) hmp hS
  have hp2 : p.numDistinctParts = 2 := numDistinctParts_ofPartMult _ _ hA _ hmp hS
  have hlp : p.largestPart = 6 := largestPart_eq_of_parts_sum _ _ (by omega) hA hmp rfl
  have hsec : secondLargestPart p hp2.ge = 3 :=
    secondLargestPart_eq_of_parts_sum _ _ (by omega) hA hmp rfl
  have hsm : p.smallestPart = 3 := smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp rfl
  have hlm : largestMult p = k₁ := largestMult_eq_of_parts_sum _ _ (by omega) hA hmp rfl
  have hsecM : secondLargestMult p hp2.ge = k₂ :=
    secondLargestMult_eq_of_parts_sum _ _ (by omega) hA hmp rfl
  have hpD : p ∈ triangleD (6 * k₁ + 3 * k₂) := mem_triangleD.mpr ⟨hp2.ge, by omega⟩
  refine ⟨hpD, fun hp ↦ Nat.Partition.ext ?_⟩
  change (triangleMap p hp2.ge).parts = _
  rw [parts_triangleMap_of_mem_triangleD_eq_two hpD hp2, hlm, hsecM, hsec,
    parts_ofPartMult, Fin.sum_univ_one]
  rfl

/-- Disproofs for the Section 3.1 display misprints (`main.tex` lines 207 and 267):
1. On `p = (6, 5, 4, 1) × [1, 2, 1, 1] ∈ triangleD 21` (`m = 4`, `k₂ = 2`, `k₃ = 1`),
   `triangleMap p` equals `(5, 4, 1) × [3, 1, 2]` whose second multiplicity is `k₃ = 1 ≠ k₂ = 2`.
2. On `q = (4, 1) × [2, 1] ∈ triangle1 9`, `largestMult q = 2 > 1 = smallestMult q`, so
   `q ∉ imageM1 9` (the domain of `T₁⁻¹` is `M₁`, not `△₁`). -/
theorem triangleD_mult_typo_and_inv1_domain_erratum :
    (∃ (p : (21 : ℕ).Partition) (hp2 : 2 ≤ p.numDistinctParts)
        (hq2 : 2 ≤ (triangleMap p hp2).numDistinctParts),
      p ∈ triangleD 21 ∧ p.numDistinctParts = 4 ∧
      secondLargestMult p hp2 = 2 ∧
      secondLargestMult (triangleMap p hp2) hq2 = 1 ∧
      secondLargestMult (triangleMap p hp2) hq2 ≠ secondLargestMult p hp2) ∧
    (∃ q : (9 : ℕ).Partition, q ∈ triangle1 9 ∧ q ∉ imageM1 9) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hpD, hT⟩ := triangleMap_six_five_four_one (k₁ := 1) (k₂ := 2) (k₃ := 1) (k₄ := 1)
      (by omega) (by omega) (by omega) (by omega)
    let p := ofPartMult (n := 21) ![6, 5, 4, 1] ![1, 2, 1, 1]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : p.numDistinctParts = 4 :=
      numDistinctParts_ofPartMult ![6, 5, 4, 1] ![1, 2, 1, 1] (by decide) _ _ _
    have hp2 : 2 ≤ p.numDistinctParts := by omega
    have hTp : triangleMap p hp2 = ofPartMult (n := 21) ![5, 4, 1] ![3, 1, 2]
        (by decide) (by decide) (by decide) (by decide) := hT hp2
    have hq2 : 2 ≤ (triangleMap p hp2).numDistinctParts := by
      rw [hTp, numDistinctParts_ofPartMult]; omega
    have hm_p : secondLargestMult p hp2 = 2 :=
      secondLargestMult_eq_of_parts_sum ![6, 5, 4, 1] ![1, 2, 1, 1] (by omega) (by decide)
        (by decide) rfl
    have hm_q : secondLargestMult (triangleMap p hp2) hq2 = 1 := by
      have hparts : (triangleMap p hp2).parts =
          ∑ i : Fin 3, Multiset.replicate (![3, 1, 2] i) (![5, 4, 1] i) := by
        rw [hTp]; rfl
      exact secondLargestMult_eq_of_parts_sum ![5, 4, 1] ![3, 1, 2] (by omega) (by decide)
        (by decide) hparts
    exact ⟨p, hp2, hq2, hpD, hdim, hm_p, hm_q, by omega⟩
  · let q := ofPartMult (n := 9) ![4, 1] ![2, 1] (by decide) (by decide) (by decide) (by decide)
    have hq2 : q.numDistinctParts = 2 :=
      numDistinctParts_ofPartMult ![4, 1] ![2, 1] (by decide) _ _ _
    have hlp : q.largestPart = 4 :=
      largestPart_eq_of_parts_sum ![4, 1] ![2, 1] (by omega) (by decide) (by decide) rfl
    have hsec : secondLargestPart q hq2.ge = 1 :=
      secondLargestPart_eq_of_parts_sum ![4, 1] ![2, 1] (by omega) (by decide) (by decide) rfl
    have hlm : largestMult q = 2 :=
      largestMult_eq_of_parts_sum ![4, 1] ![2, 1] (by omega) (by decide) (by decide) rfl
    have hsm : smallestMult q = 1 :=
      smallestMult_eq_of_parts_sum ![4, 1] ![2, 1] (by omega) (by decide) (by decide) rfl
    refine ⟨q, (mem_triangle1_of_eq_two hq2).mpr (by omega), ?_⟩
    rw [mem_imageM1, hlm, hsm]; omega

/-- Disproof of writing $T_0 \circ T_1^p(\triangle_d^G)$ for $T_0 \circ T_1^d(\triangle_d^G)$
in the Gauss cylinder theorem (`main.tex` line 806): at `n = 11`, `d = 1`, `p = 0 ≤ d`,
`gaussCylinder 11 1` is nonempty whereas `triangle0Image (triangle1Image^[0] (gaussCylinder 11 1))`
is empty because `gaussCylinder 11 1 ⊆ triangle1 11` is disjoint from `triangle0 11`. -/
theorem gaussCylinder_composite_exponent_erratum :
    (0 : ℕ) ≤ 1 ∧
    1 ≤ (gaussCylinder 11 1).card ∧
    triangle0Image (triangle1Image^[0] (gaussCylinder 11 1)) = ∅ ∧
    (gaussCylinder 11 1).card ≠
      (triangle0Image (triangle1Image^[0] (gaussCylinder 11 1))).card := by
  obtain ⟨p, _, hpG, _⟩ := gaussCylinder_eleven_one_witness
  have hpos : 1 ≤ (gaussCylinder 11 1).card := Finset.card_pos.mpr ⟨p, hpG⟩
  have hemp : triangle0Image (triangle1Image^[0] (gaussCylinder 11 1)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
    obtain ⟨hqM0, hinv⟩ := mem_triangle0Image_iff_inv.mp hq
    exact Finset.disjoint_left.mp (disjoint_triangle0_triangle1 11)
      (triangleInv0_mem_triangle0 hqM0)
      (gaussCylinder_subset_triangle1 11 1 le_rfl hinv)
  exact ⟨by omega, hpos, hemp, by rw [hemp, Finset.card_empty]; omega⟩

/-- Disproof witnesses for the Section 5 summary-table misprints (`main.tex` lines 1007, 1009,
1013–1015):
1. `(3, 2, 1) × [2, 2, 2]` (`n = 12`, `dim = 3`) satisfies `k₁ = k₂` and `k₃ = 2` (and `k₁ = 2`),
   yet belongs to neither `extDistinct1 12` nor `extDistinctD 12` (which require interior
   multiplicities `= 1`).
2. `(7, 5, 2) × [2, 1, 1] ∈ extOdd0 21` (`dim = 3`) has `λ₂ = 5` odd rather than even.
3. `(3, 2) × [1, 1]` (`n = 5`, `dim = 2`) has `λ₁` odd and `λ₂` even yet `∉ extOdd0 5`, and
   `(4, 1) × [1, 1]` (`n = 5`, `dim = 2`) has `λ₁` even and `λ₂` odd yet `∉ extOdd1 5` (omitting
   `k₁ > k_m` and `k₁ < k_m`). -/
theorem summary_table_omitted_mult_errata :
    (∃ (p : (12 : ℕ).Partition) (hp2 : 2 ≤ p.numDistinctParts),
      p.numDistinctParts = 3 ∧ largestMult p = 2 ∧ secondLargestMult p hp2 = 2 ∧
      smallestMult p = 2 ∧ p ∉ extDistinct1 12 ∧ p ∉ extDistinctD 12) ∧
    (∃ (q : (21 : ℕ).Partition) (hq3 : 3 ≤ q.numDistinctParts),
      q ∈ extOdd0 21 ∧ ¬ Even (secondLargestPart q (by omega))) ∧
    (∃ r₀ : (5 : ℕ).Partition, r₀.numDistinctParts = 2 ∧
      Odd r₀.largestPart ∧ Even r₀.smallestPart ∧ r₀ ∉ extOdd0 5) ∧
    (∃ r₁ : (5 : ℕ).Partition, r₁.numDistinctParts = 2 ∧
      Even r₁.largestPart ∧ Odd r₁.smallestPart ∧ r₁ ∉ extOdd1 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let p := ofPartMult (n := 12) ![3, 2, 1] ![2, 2, 2]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : p.numDistinctParts = 3 :=
      numDistinctParts_ofPartMult ![3, 2, 1] ![2, 2, 2] (by decide) _ _ _
    have hp2 : 2 ≤ p.numDistinctParts := by omega
    have hlm : largestMult p = 2 :=
      largestMult_eq_of_parts_sum ![3, 2, 1] ![2, 2, 2] (by omega) (by decide) (by decide) rfl
    have hsecM : secondLargestMult p hp2 = 2 :=
      secondLargestMult_eq_of_parts_sum ![3, 2, 1] ![2, 2, 2] (by omega) (by decide) (by decide) rfl
    have hsm : smallestMult p = 2 :=
      smallestMult_eq_of_parts_sum ![3, 2, 1] ![2, 2, 2] (by omega) (by decide) (by decide) rfl
    refine ⟨p, hp2, hdim, hlm, hsecM, hsm, ?_, ?_⟩
    · intro h1
      have := (mem_extDistinct1.mp h1).2.2 ⟨0, by omega⟩ (by dsimp; omega)
      rw [multAt_zero_eq_largestMult p (by omega), hlm] at this; omega
    · intro hD
      have := (mem_extDistinctD.mp hD).2.2.2 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [← secondLargestMult_def p hp2, hsecM] at this; omega
  · let q := ofPartMult (n := 21) ![7, 5, 2] ![2, 1, 1]
      (by decide) (by decide) (by decide) (by decide)
    have hdim : q.numDistinctParts = 3 :=
      numDistinctParts_ofPartMult ![7, 5, 2] ![2, 1, 1] (by decide) _ _ _
    have hq3 : 3 ≤ q.numDistinctParts := hdim.ge
    have hsm_p : q.smallestPart = 2 :=
      smallestPart_eq_of_parts_sum ![7, 5, 2] ![2, 1, 1] (by omega) (by decide) (by decide) rfl
    have hlm : largestMult q = 2 :=
      largestMult_eq_of_parts_sum ![7, 5, 2] ![2, 1, 1] (by omega) (by decide) (by decide) rfl
    have hsm : smallestMult q = 1 :=
      smallestMult_eq_of_parts_sum ![7, 5, 2] ![2, 1, 1] (by omega) (by decide) (by decide) rfl
    have hq_mem : q ∈ extOdd0 21 := by
      rw [mem_extOdd0]
      refine ⟨by omega, by rw [hsm_p]; decide, fun i hi ↦ ?_, by omega⟩
      rw [partAt_eq_of_parts_sum ![7, 5, 2] ![2, 1, 1] (by decide) (by decide) rfl i]
      have hilt : i.1 < 2 := by have := i.isLt; omega
      rcases (show (Fin.cast hdim i : Fin 3) = 0 ∨ (Fin.cast hdim i : Fin 3) = 1 by
        rcases h01 : i.1 with _ | _ | k
        · exact Or.inl (Fin.ext (by dsimp; omega))
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · omega) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    exact ⟨q, hq3, hq_mem,
      Nat.not_even_iff_odd.mpr (odd_secondLargestPart_of_mem_extOdd0_of_three_le hq_mem hq3)⟩
  · let r₀ := ofPartMult (n := 5) ![3, 2] ![1, 1] (by decide) (by decide) (by decide) (by decide)
    have hd : r₀.numDistinctParts = 2 :=
      numDistinctParts_ofPartMult ![3, 2] ![1, 1] (by decide) _ _ _
    have hlp : r₀.largestPart = 3 :=
      largestPart_eq_of_parts_sum ![3, 2] ![1, 1] (by omega) (by decide) (by decide) rfl
    have hsp : r₀.smallestPart = 2 :=
      smallestPart_eq_of_parts_sum ![3, 2] ![1, 1] (by omega) (by decide) (by decide) rfl
    exact ⟨r₀, hd, by rw [hlp]; decide, by rw [hsp]; decide,
      fun h ↦ by have := eight_le_of_mem_extOdd0 h; omega⟩
  · let r₁ := ofPartMult (n := 5) ![4, 1] ![1, 1] (by decide) (by decide) (by decide) (by decide)
    have hd : r₁.numDistinctParts = 2 :=
      numDistinctParts_ofPartMult ![4, 1] ![1, 1] (by decide) _ _ _
    have hlp : r₁.largestPart = 4 :=
      largestPart_eq_of_parts_sum ![4, 1] ![1, 1] (by omega) (by decide) (by decide) rfl
    have hsp : r₁.smallestPart = 1 :=
      smallestPart_eq_of_parts_sum ![4, 1] ![1, 1] (by omega) (by decide) (by decide) rfl
    have hlm : largestMult r₁ = 1 :=
      largestMult_eq_of_parts_sum ![4, 1] ![1, 1] (by omega) (by decide) (by decide) rfl
    have hsm : smallestMult r₁ = 1 :=
      smallestMult_eq_of_parts_sum ![4, 1] ![1, 1] (by omega) (by decide) (by decide) rfl
    refine ⟨r₁, hd, by rw [hlp]; decide, by rw [hsp]; decide, fun h ↦ ?_⟩
    have := (mem_extOdd1.mp h).2.2.2; omega

end Papers.arxiv_2212_02369
