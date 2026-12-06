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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2212_02369.CylinderIdentities

/-!
# Extending Distinctness of Parts via the Slow Triangle Map

Action of the slow triangle map $T$ on $\mathcal{D}(n)$ (`Nat.Partition.distincts`), extended
distinctness finsets $\mathcal{E}_0(n), \mathcal{E}_1(n), \mathcal{E}_D(n) \subseteq
\mathcal{P}_{\geq 2}(n)$, dimension-two and dimension-`≥ 3` characterizations, branch bijections on
$\triangle_0$, $\triangle_1$, and $\triangle_D \cap \mathcal{P}_{\geq 3}$, divisibility-by-$3$
singleton analysis on $\triangle_D \cap \mathcal{P}_2$, the counting identity for
$p_{\mathcal{D}}(n)$ with repaired floor indicator and disproofs of the unrepaired source display,
and the worked example at $n = 11$.

## Main declarations

- `extDistinct0` (`1`, `D`), `mem_extDistinct0` (`1`, `D`),
  `extDistinct0_subset_imageM0` (`1`),
  `mem_distincts_of_numDistinctParts_eq_two` (`three_le`),
  `mem_extDistinct0_of_numDistinctParts_eq_two` (`1`, `D`, and `three_le`),
  `disjoint_extDistinct0_extDistinct1` (`0_D`, `1_D`).
- `distincts_inter_distinctPartSizes_one`,
  `card_distincts_inter_distinctPartSizes_one`,
  `distincts_eq_singleton_indiscrete_union`,
  `triangle0Image_distincts_inter_triangle0` (`1`),
  `distinctsInterTriangle0EquivExtDistinct0` (`1`),
  `card_distincts_inter_triangle0_eq_card_extDistinct0` (`1`),
  `extDistinctDInv`, `triangleMap_mem_extDistinctD`,
  `extDistinctDInv_mem`,
  `distinctsInterTriangleDGeThreeEquivExtDistinctD`,
  `card_distincts_inter_triangleD_ge_three_eq_card_extDistinctD`,
  `twoOneThirdPartition`, `parts_triangleMap_twoOneThirdPartition`,
  `distincts_inter_triangleD_eq_two_of_not_dvd` (`of_dvd`),
  `card_distincts_inter_triangleD_eq_two`.
- `card_distincts_eq_one_add_extDistinct`,
  `floor_three_div_mul_floor_div_three`,
  `intCast_card_distincts_eq_repaired_floor` (`card_distincts_eq_repaired_floor`),
  `distinct_unrepaired_floor_erratum_six` (`one`),
  `distincts_inter_triangle0_eleven`, `extDistinct0_eleven`,
  `triangleMap_seven_four_eleven` (`six_five`, `five_four_two`),
  `card_distincts_inter_triangle0_eleven`, `card_extDistinct0_eleven`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`: Section 4.3 (`lines 812–879`,  and the
$n = 11$ example) and Section 5 (, `lines 1003–1010` and `line 1021`).

## Formalization Notes

1. ** floor display (`main.tex` lines 831–832, 862)**: the prose statement
   (`lines 821–823`) holds for every $n > 0$ (`card_distincts_eq_one_add_extDistinct`), whereas
   `line 831` prints $\lfloor (3/n)\lfloor 3/n \rfloor \rfloor$ instead of
   $\lfloor (3/n)\lfloor n/3 \rfloor \rfloor$ (`floor_three_div_mul_floor_div_three`), failing at
   $n = 6$ ($4 \neq 3$, `distinct_unrepaired_floor_erratum_six`) and $n = 1$ ($1 \neq 10$,
   `distinct_unrepaired_floor_erratum_one`).
2. **$n = 11$ display (`main.tex` line 871)**: prints $(4, 3) \times [2, 1]$ twice in
   $\mathcal{E}_0(11)$ instead of $(5, 1) \times [2, 1]$ from `line 875` (`extDistinct0_eleven`);
   lines 869 and 876 have a stray `(`.
3. **Summary table (`main.tex` lines 1007, 1009)**: omits $= 1$ in the $\mathrm{dim} \ge 3$ column
   of rows $\mathcal{E}_1$ and $\mathcal{E}_D$.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Extended Distinctness Finsets and Summary-Table Characterizations -/

/-- Finset $\mathcal{E}_0(n) \subseteq \mathcal{P}_{\geq 2}(n)$ with `k₁ = 2` and `k_i = 1`
(`i > 0`). -/
@[expose] def extDistinct0 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    largestMult p = 2 ∧ ∀ i : Fin p.numDistinctParts, i.1 ≠ 0 → multAt p i = 1
theorem extDistinct0_def (n : ℕ) : extDistinct0 n = (distinctPartSizesGe n 2).filter fun p ↦
    largestMult p = 2 ∧ ∀ i : Fin p.numDistinctParts, i.1 ≠ 0 → multAt p i = 1 := rfl
@[simp, grind =] theorem mem_extDistinct0 {n : ℕ} {p : n.Partition} :
    p ∈ extDistinct0 n ↔ 2 ≤ p.numDistinctParts ∧ largestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, i.1 ≠ 0 → multAt p i = 1 := by
  rw [extDistinct0_def, Finset.mem_filter, mem_distinctPartSizesGe]
theorem two_le_numDistinctParts_of_mem_extDistinct0 {n : ℕ} {p : n.Partition}
    (hp : p ∈ extDistinct0 n) : 2 ≤ p.numDistinctParts := (mem_extDistinct0.mp hp).1

private theorem smallestMult_eq_one_of_mem_extDistinct0 {n : ℕ} {p : n.Partition}
    (hp : p ∈ extDistinct0 n) : smallestMult p = 1 := by
  obtain ⟨hp2, _, hrest⟩ := mem_extDistinct0.mp hp
  rw [← multAt_last_eq_smallestMult p (by omega)]
  exact hrest ⟨p.numDistinctParts - 1, by omega⟩ (by dsimp; omega)

/-- `extDistinct0 n` is contained in `imageM0 n`. -/
theorem extDistinct0_subset_imageM0 (n : ℕ) : extDistinct0 n ⊆ imageM0 n := fun p hp ↦ by
  rw [mem_imageM0, smallestMult_eq_one_of_mem_extDistinct0 hp, (mem_extDistinct0.mp hp).2.1]; omega

/-- Finset $\mathcal{E}_1(n) \subseteq \mathcal{P}_{\geq 2}(n)$ with `k_m = 2` and `k_i = 1`
(`i < m - 1`). -/
@[expose] def extDistinct1 (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    smallestMult p = 2 ∧ ∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → multAt p i = 1
theorem extDistinct1_def (n : ℕ) : extDistinct1 n = (distinctPartSizesGe n 2).filter fun p ↦
    smallestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → multAt p i = 1 := rfl
@[simp, grind =] theorem mem_extDistinct1 {n : ℕ} {p : n.Partition} :
    p ∈ extDistinct1 n ↔ 2 ≤ p.numDistinctParts ∧ smallestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [extDistinct1_def, Finset.mem_filter, mem_distinctPartSizesGe]
theorem two_le_numDistinctParts_of_mem_extDistinct1 {n : ℕ} {p : n.Partition}
    (hp : p ∈ extDistinct1 n) : 2 ≤ p.numDistinctParts := (mem_extDistinct1.mp hp).1

private theorem largestMult_eq_one_of_mem_extDistinct1 {n : ℕ} {p : n.Partition}
    (hp : p ∈ extDistinct1 n) : largestMult p = 1 := by
  obtain ⟨hp2, _, hrest⟩ := mem_extDistinct1.mp hp
  rw [← multAt_zero_eq_largestMult p (by omega)]
  exact hrest ⟨0, by omega⟩ (by dsimp; omega)

/-- `extDistinct1 n` is contained in `imageM1 n`. -/
theorem extDistinct1_subset_imageM1 (n : ℕ) : extDistinct1 n ⊆ imageM1 n := fun p hp ↦ by
  rw [mem_imageM1, largestMult_eq_one_of_mem_extDistinct1 hp, (mem_extDistinct1.mp hp).2.1]; omega

/-- Finset $\mathcal{E}_D(n) \subseteq \mathcal{P}_{\geq 2}(n)$ with `k₁ = k_m = 2` and interior
`k_i = 1`. -/
@[expose] def extDistinctD (n : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦ largestMult p = 2 ∧ smallestMult p = 2 ∧
    ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1
theorem extDistinctD_def (n : ℕ) : extDistinctD n = (distinctPartSizesGe n 2).filter fun p ↦
    largestMult p = 2 ∧ smallestMult p = 2 ∧ ∀ i : Fin p.numDistinctParts,
      0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := rfl
@[simp, grind =] theorem mem_extDistinctD {n : ℕ} {p : n.Partition} :
    p ∈ extDistinctD n ↔ 2 ≤ p.numDistinctParts ∧ largestMult p = 2 ∧ smallestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [extDistinctD_def, Finset.mem_filter, mem_distinctPartSizesGe]
theorem two_le_numDistinctParts_of_mem_extDistinctD {n : ℕ} {p : n.Partition}
    (hp : p ∈ extDistinctD n) : 2 ≤ p.numDistinctParts := (mem_extDistinctD.mp hp).1

private theorem forall_fin_split {m : ℕ} (hm : 2 ≤ m) (P : Fin m → Prop) :
    (∀ i : Fin m, P i) ↔ P ⟨0, by omega⟩ ∧ P ⟨m - 1, by omega⟩ ∧
      ∀ i : Fin m, 0 < i.1 → i.1 + 1 < m → P i :=
  ⟨fun h ↦ ⟨h _, h _, fun i _ _ ↦ h i⟩, fun ⟨h0, hl, hi⟩ ⟨k, hk⟩ ↦ by
    rcases (show k = 0 ∨ (0 < k ∧ k + 1 < m) ∨ k = m - 1 by omega) with rfl | ⟨hp, ht⟩ | rfl
    · exact h0
    · exact hi ⟨k, hk⟩ hp ht
    · exact hl⟩

theorem mem_distincts_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (hp2 : p.numDistinctParts = 2) : p ∈ distincts n ↔ largestMult p = 1 ∧ smallestMult p = 1 := by
  rw [mem_distincts_iff_forall_multAt_eq_one, forall_fin_split hp2.ge,
    multAt_zero_eq_largestMult p (by omega), multAt_last_eq_smallestMult p (by omega)]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun i hp ht ↦ by omega⟩⟩

theorem mem_distincts_of_three_le_numDistinctParts {n : ℕ} {p : n.Partition}
    (hp3 : 3 ≤ p.numDistinctParts) : p ∈ distincts n ↔ largestMult p = 1 ∧ smallestMult p = 1 ∧
      ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [mem_distincts_iff_forall_multAt_eq_one, forall_fin_split (by omega),
    multAt_zero_eq_largestMult p (by omega), multAt_last_eq_smallestMult p (by omega)]

theorem mem_extDistinct0_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (hp2 : p.numDistinctParts = 2) :
    p ∈ extDistinct0 n ↔ largestMult p = 2 ∧ smallestMult p = 1 := by
  rw [mem_extDistinct0, forall_fin_split hp2.ge]
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and,
    show p.numDistinctParts - 1 ≠ 0 by omega, not_false_eq_true, forall_const,
    multAt_last_eq_smallestMult p (by omega)]
  exact ⟨fun ⟨_, hl, hs, _⟩ ↦ ⟨hl, hs⟩, fun ⟨hl, hs⟩ ↦ ⟨hp2.ge, hl, hs, fun i hp ht ↦ by omega⟩⟩

theorem mem_extDistinct0_of_three_le_numDistinctParts {n : ℕ} {p : n.Partition}
    (hp3 : 3 ≤ p.numDistinctParts) : p ∈ extDistinct0 n ↔ largestMult p = 2 ∧ smallestMult p = 1 ∧
      ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [mem_extDistinct0, forall_fin_split (by omega)]
  simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and,
    show p.numDistinctParts - 1 ≠ 0 by omega, not_false_eq_true, forall_const,
    multAt_last_eq_smallestMult p (by omega)]
  exact ⟨fun ⟨_, hl, hs, hi⟩ ↦ ⟨hl, hs, fun i hp ht ↦ hi i hp ht (by omega)⟩,
    fun ⟨hl, hs, hi⟩ ↦ ⟨by omega, hl, hs, fun i hp ht _ ↦ hi i hp ht⟩⟩

theorem mem_extDistinct1_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (hp2 : p.numDistinctParts = 2) :
    p ∈ extDistinct1 n ↔ largestMult p = 1 ∧ smallestMult p = 2 := by
  rw [mem_extDistinct1, forall_fin_split hp2.ge]
  simp only [show 0 + 1 < p.numDistinctParts by omega, forall_const,
    show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega, IsEmpty.forall_iff,
    true_and, multAt_zero_eq_largestMult p (by omega)]
  exact ⟨fun ⟨_, hs, hl, _⟩ ↦ ⟨hl, hs⟩, fun ⟨hl, hs⟩ ↦ ⟨hp2.ge, hs, hl, fun i hp ht ↦ by omega⟩⟩

theorem mem_extDistinct1_of_three_le_numDistinctParts {n : ℕ} {p : n.Partition}
    (hp3 : 3 ≤ p.numDistinctParts) : p ∈ extDistinct1 n ↔ largestMult p = 1 ∧ smallestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [mem_extDistinct1, forall_fin_split (by omega)]
  simp only [show 0 + 1 < p.numDistinctParts by omega, forall_const,
    show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega, IsEmpty.forall_iff,
    true_and, multAt_zero_eq_largestMult p (by omega)]
  exact ⟨fun ⟨_, hs, hl, hi⟩ ↦ ⟨hl, hs, fun i hp ht ↦ hi i hp ht ht⟩,
    fun ⟨hl, hs, hi⟩ ↦ ⟨by omega, hs, hl, fun i hp ht _ ↦ hi i hp ht⟩⟩

theorem mem_extDistinctD_of_numDistinctParts_eq_two {n : ℕ} {p : n.Partition}
    (hp2 : p.numDistinctParts = 2) :
    p ∈ extDistinctD n ↔ largestMult p = 2 ∧ smallestMult p = 2 := by
  rw [mem_extDistinctD]
  exact ⟨fun ⟨_, hl, hs, _⟩ ↦ ⟨hl, hs⟩, fun ⟨hl, hs⟩ ↦ ⟨hp2.ge, hl, hs, fun i hp ht ↦ by omega⟩⟩

theorem mem_extDistinctD_of_three_le_numDistinctParts {n : ℕ} {p : n.Partition}
    (hp3 : 3 ≤ p.numDistinctParts) : p ∈ extDistinctD n ↔ largestMult p = 2 ∧ smallestMult p = 2 ∧
      ∀ i : Fin p.numDistinctParts, 0 < i.1 → i.1 + 1 < p.numDistinctParts → multAt p i = 1 := by
  rw [mem_extDistinctD]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Pairwise disjointness of `extDistinct0 n` and `extDistinct1 n`. -/
theorem disjoint_extDistinct0_extDistinct1 (n : ℕ) : Disjoint (extDistinct0 n) (extDistinct1 n) :=
  (disjoint_imageM0_imageM1 n).mono (extDistinct0_subset_imageM0 n) (extDistinct1_subset_imageM1 n)
/-- Pairwise disjointness of `extDistinct0 n` and `extDistinctD n`. -/
theorem disjoint_extDistinct0_extDistinctD (n : ℕ) : Disjoint (extDistinct0 n) (extDistinctD n) :=
  Finset.disjoint_left.mpr fun _ h0 hD ↦ by
    have := smallestMult_eq_one_of_mem_extDistinct0 h0
    have := (mem_extDistinctD.mp hD).2.2.1; omega
/-- Pairwise disjointness of `extDistinct1 n` and `extDistinctD n`. -/
theorem disjoint_extDistinct1_extDistinctD (n : ℕ) : Disjoint (extDistinct1 n) (extDistinctD n) :=
  Finset.disjoint_left.mpr fun _ h1 hD ↦ by
    have := largestMult_eq_one_of_mem_extDistinct1 h1
    have := (mem_extDistinctD.mp hD).2.1; omega

private theorem filter_distinctPartSizesGe_two_of_lt_three {n : ℕ} (hn : n < 3)
    (P : n.Partition → Prop) [DecidablePred P] : (distinctPartSizesGe n 2).filter P = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ (not_le_of_gt hn)
    (three_le_of_two_le_numDistinctParts (mem_distinctPartSizesGe.mp (Finset.mem_filter.mp hp).1))
@[simp] theorem extDistinct0_zero : extDistinct0 0 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _
@[simp] theorem extDistinct0_one : extDistinct0 1 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _
@[simp] theorem extDistinct1_zero : extDistinct1 0 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _
@[simp] theorem extDistinct1_one : extDistinct1 1 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _
@[simp] theorem extDistinctD_zero : extDistinctD 0 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _
@[simp] theorem extDistinctD_one : extDistinctD 1 = ∅ :=
  filter_distinctPartSizesGe_two_of_lt_three (by omega) _

/-! ### Dimension-One Slice and Branch Decomposition of `distincts n` -/

/-- For positive `n`, $\mathcal{D}(n) \cap \mathcal{P}_1(n) = \{\mathrm{indiscrete}(n)\}$. -/
theorem distincts_inter_distinctPartSizes_one {n : ℕ} (hn : 0 < n) :
    distincts n ∩ distinctPartSizes n 1 = {indiscrete n} := by
  ext p
  rw [Finset.mem_inter, mem_distincts_iff_forall_multAt_eq_one, mem_distinctPartSizes,
    Finset.mem_singleton]
  refine ⟨fun ⟨hd, h1⟩ ↦ ?_, ?_⟩
  · let i₀ : Fin p.numDistinctParts := ⟨0, by omega⟩
    have huniq : ∀ i : Fin p.numDistinctParts, i = i₀ := fun i ↦ Fin.ext (by dsimp [i₀]; omega)
    have hpart : partAt p i₀ = n := by
      have hs := sum_multAt_mul_partAt p
      rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj) (by simp),
        hd i₀, one_mul] at hs
    refine Nat.Partition.ext ?_
    rw [parts_eq_sum_partAt p, Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (huniq j) hj) (by simp), hd i₀, hpart, indiscrete_parts hn.ne']
    rfl
  · rintro rfl
    refine ⟨fun i ↦ ?_, numDistinctParts_indiscrete hn⟩
    have hi0 : i = ⟨0, by rw [numDistinctParts_indiscrete hn]; omega⟩ :=
      Fin.ext (by have := numDistinctParts_indiscrete hn; omega)
    rw [hi0, multAt_zero_eq_largestMult _ _, largestMult_def, largestPart_indiscrete,
      indiscrete_parts hn.ne', Multiset.count_singleton_self]

/-- For positive `n`, $|\mathcal{D}(n) \cap \mathcal{P}_1(n)| = 1$. -/
theorem card_distincts_inter_distinctPartSizes_one {n : ℕ} (hn : 0 < n) :
    (distincts n ∩ distinctPartSizes n 1).card = 1 := by
  rw [distincts_inter_distinctPartSizes_one hn, Finset.card_singleton]

private theorem distincts_eq_dim_one_union_ge_two {n : ℕ} (hn : 0 < n) :
    distincts n =
      (distincts n ∩ distinctPartSizes n 1) ∪ (distincts n ∩ distinctPartSizesGe n 2) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_inter, mem_distinctPartSizes, mem_distinctPartSizesGe]
  have := numDistinctParts_pos hn p
  exact ⟨fun hd ↦ (show p.numDistinctParts = 1 ∨ 2 ≤ p.numDistinctParts by omega).elim
    (fun h1 ↦ Or.inl ⟨hd, h1⟩) (fun h2 ↦ Or.inr ⟨hd, h2⟩), fun h ↦ h.elim And.left And.left⟩

/-- Decomposition of $\mathcal{D}(n)$ (`0 < n`) into `{indiscrete n}` and its intersections with
$\triangle_0(n)$, $\triangle_1(n)$, and $\triangle_D(n)$. -/
theorem distincts_eq_singleton_indiscrete_union {n : ℕ} (hn : 0 < n) :
    distincts n = {indiscrete n} ∪ (distincts n ∩ triangle0 n) ∪
      (distincts n ∩ triangle1 n) ∪ (distincts n ∩ triangleD n) := by
  conv_lhs => rw [distincts_eq_dim_one_union_ge_two hn]
  rw [distincts_inter_distinctPartSizes_one hn, ← triangle0_union_triangle1_union_triangleD,
    Finset.inter_union_distrib_left, Finset.inter_union_distrib_left, ← Finset.union_assoc,
    ← Finset.union_assoc]

private theorem card_distincts_eq_sum_branches {n : ℕ} (hn : 0 < n) :
    (distincts n).card = 1 + (distincts n ∩ triangle0 n).card + (distincts n ∩ triangle1 n).card +
      (distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3).card +
      (distincts n ∩ triangleD n ∩ distinctPartSizes n 2).card := by
  have hd12 : Disjoint (distincts n ∩ distinctPartSizes n 1)
      (distincts n ∩ distinctPartSizesGe n 2) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := mem_distinctPartSizes.mp (Finset.mem_inter.mp h1).2
    have := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp h2).2; omega
  have hd01D : Disjoint ((distincts n ∩ triangle0 n) ∪ (distincts n ∩ triangle1 n))
      (distincts n ∩ triangleD n) := Finset.disjoint_union_left.mpr
    ⟨(disjoint_triangle0_triangleD n).mono Finset.inter_subset_right Finset.inter_subset_right,
     (disjoint_triangle1_triangleD n).mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hsplitD : distincts n ∩ triangleD n =
      (distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3) ∪
        (distincts n ∩ triangleD n ∩ distinctPartSizes n 2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, mem_distinctPartSizesGe, mem_distinctPartSizes]
    refine ⟨fun ⟨hd, hD⟩ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have := two_le_numDistinctParts_of_mem_triangleD hD
    exact (show 3 ≤ p.numDistinctParts ∨ p.numDistinctParts = 2 by omega).elim
      (fun h3 ↦ Or.inl ⟨⟨hd, hD⟩, h3⟩) (fun h2 ↦ Or.inr ⟨⟨hd, hD⟩, h2⟩)
  have hdD23 : Disjoint (distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3)
      (distincts n ∩ triangleD n ∩ distinctPartSizes n 2) :=
    Finset.disjoint_left.mpr fun _ h3 h2 ↦ by
      have := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp h3).2
      have := mem_distinctPartSizes.mp (Finset.mem_inter.mp h2).2; omega
  have hc := congrArg Finset.card (distincts_eq_dim_one_union_ge_two hn)
  rw [Finset.card_union_of_disjoint hd12, card_distincts_inter_distinctPartSizes_one hn,
    ← triangle0_union_triangle1_union_triangleD, Finset.inter_union_distrib_left,
    Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd01D,
    Finset.card_union_of_disjoint
      ((disjoint_triangle0_triangle1 n).mono Finset.inter_subset_right Finset.inter_subset_right),
    hsplitD, Finset.card_union_of_disjoint hdD23] at hc; omega

/-! ### Bijections on the $\triangle_0$ and $\triangle_1$ Branches -/

theorem triangleMap_mem_extDistinct0 {n : ℕ} {p : n.Partition}
    (hd : p ∈ distincts n) (hp0 : p ∈ triangle0 n) :
    triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ extDistinct0 n := by
  let hp := two_le_numDistinctParts_of_mem_triangle0 hp0
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hlm : largestMult p = 1 := by rw [← multAt_zero_eq_largestMult p (by omega)]; exact h1 _
  have hsm2 : secondLargestMult p hp = 1 := by rw [secondLargestMult_def]; exact h1 _
  obtain ⟨_, hqlm, _, _⟩ := tri0_extremal hp0 hp
  rw [mem_extDistinct0]
  refine ⟨by rw [numDistinctParts_triangleMap_of_mem_triangle0 hp0 hp]; exact hp,
    by omega, fun i _ ↦ ?_⟩
  rw [multAt_triangleMap_of_mem_triangle0 hp0 hp i]; split_ifs
  · exact h1 _
  · exact hlm

theorem triangleInv0_mem_distincts_inter_triangle0 {n : ℕ} {q : n.Partition}
    (hq : q ∈ extDistinct0 n) :
    triangleInv0 q (extDistinct0_subset_imageM0 n hq) ∈ distincts n ∩ triangle0 n := by
  let hqM0 := extDistinct0_subset_imageM0 n hq
  obtain ⟨_, hqlm, hqrest⟩ := mem_extDistinct0.mp hq
  have hqsm := smallestMult_eq_one_of_mem_extDistinct0 hq
  refine Finset.mem_inter.mpr ⟨mem_distincts_iff_forall_multAt_eq_one.mpr fun i ↦ ?_,
    triangleInv0_mem_triangle0 hqM0⟩
  rw [multAt_triangleInv0 hqM0 i]; split_ifs
  · exact hqsm
  · omega
  · exact hqrest ⟨i.1 - 1, by have := numDistinctParts_triangleInv0 hqM0; omega⟩ (by dsimp; omega)

theorem mem_distincts_inter_triangle0_iff_triangleMap_mem_extDistinct0 {n : ℕ} {p : n.Partition}
    (hp0 : p ∈ triangle0 n) : p ∈ distincts n ∩ triangle0 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp0) ∈ extDistinct0 n :=
  ⟨fun h ↦ triangleMap_mem_extDistinct0 (Finset.mem_inter.mp h).1 hp0, fun hq ↦ by
    simpa [triangleInv0_triangleMap hp0 _] using triangleInv0_mem_distincts_inter_triangle0 hq⟩

/-- Exact image identity $T_0(\mathcal{D}(n) \cap \triangle_0(n)) = \mathcal{E}_0(n)$. -/
theorem triangle0Image_distincts_inter_triangle0 (n : ℕ) :
    triangle0Image (distincts n ∩ triangle0 n) = extDistinct0 n :=
  triangle0Image_eq_of_iff Finset.inter_subset_right (extDistinct0_subset_imageM0 n)
    fun _ hp0 ↦ mem_distincts_inter_triangle0_iff_triangleMap_mem_extDistinct0 hp0

/-- Fiberwise bijection $T_0 : \mathcal{D}(n) \cap \triangle_0(n) \simeq \mathcal{E}_0(n)$. -/
@[expose] def distinctsInterTriangle0EquivExtDistinct0 (n : ℕ) :
    ↥(distincts n ∩ triangle0 n) ≃ ↥(extDistinct0 n) :=
  equivOfSubsetTriangle0 Finset.inter_subset_right (extDistinct0_subset_imageM0 n)
    fun _ hp0 ↦ mem_distincts_inter_triangle0_iff_triangleMap_mem_extDistinct0 hp0
@[simp] theorem coe_distinctsInterTriangle0EquivExtDistinct0_apply (n : ℕ)
    (p : ↥(distincts n ∩ triangle0 n)) :
    (distinctsInterTriangle0EquivExtDistinct0 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle0 (Finset.mem_inter.mp p.2).2) := rfl
@[simp] theorem coe_distinctsInterTriangle0EquivExtDistinct0_symm_apply (n : ℕ)
    (q : ↥(extDistinct0 n)) :
    ((distinctsInterTriangle0EquivExtDistinct0 n).symm q : n.Partition) =
      triangleInv0 q.1 (extDistinct0_subset_imageM0 n q.2) := rfl

/-- Cardinality equality $|\mathcal{D}(n) \cap \triangle_0(n)| = |\mathcal{E}_0(n)|$. -/
theorem card_distincts_inter_triangle0_eq_card_extDistinct0 (n : ℕ) :
    (distincts n ∩ triangle0 n).card = (extDistinct0 n).card := by
  rw [← triangle0Image_distincts_inter_triangle0, card_triangle0Image Finset.inter_subset_right]

theorem triangleMap_mem_extDistinct1 {n : ℕ} {p : n.Partition}
    (hd : p ∈ distincts n) (hp1 : p ∈ triangle1 n) :
    triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ extDistinct1 n := by
  let hp := two_le_numDistinctParts_of_mem_triangle1 hp1
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hlm : largestMult p = 1 := by rw [← multAt_zero_eq_largestMult p (by omega)]; exact h1 _
  have hsm : smallestMult p = 1 := by rw [← multAt_last_eq_smallestMult p (by omega)]; exact h1 _
  have hdim := numDistinctParts_triangleMap_of_mem_triangle1 hp1 hp
  obtain ⟨_, _, _, hqsm⟩ := tri1_extremal hp1 hp
  rw [mem_extDistinct1]
  refine ⟨by rw [hdim]; exact hp, by omega, fun i hlt ↦ ?_⟩
  rw [multAt_triangleMap_of_mem_triangle1 hp1 hp i, ite_eq_left (by omega)]; exact h1 _

theorem triangleInv1_mem_distincts_inter_triangle1 {n : ℕ} {q : n.Partition}
    (hq : q ∈ extDistinct1 n) :
    triangleInv1 q (extDistinct1_subset_imageM1 n hq) ∈ distincts n ∩ triangle1 n := by
  let hqM1 := extDistinct1_subset_imageM1 n hq
  obtain ⟨_, hqsm, hqrest⟩ := mem_extDistinct1.mp hq
  have hqlm := largestMult_eq_one_of_mem_extDistinct1 hq
  have hdim := numDistinctParts_triangleInv1 hqM1
  refine Finset.mem_inter.mpr ⟨mem_distincts_iff_forall_multAt_eq_one.mpr fun i ↦ ?_,
    triangleInv1_mem_triangle1 hqM1⟩
  rw [multAt_triangleInv1 hqM1 i]; split_ifs with hlt
  · exact hqrest (Fin.cast hdim i) (by simpa using hlt)
  · omega

theorem mem_distincts_inter_triangle1_iff_triangleMap_mem_extDistinct1 {n : ℕ} {p : n.Partition}
    (hp1 : p ∈ triangle1 n) : p ∈ distincts n ∩ triangle1 n ↔
      triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp1) ∈ extDistinct1 n :=
  ⟨fun h ↦ triangleMap_mem_extDistinct1 (Finset.mem_inter.mp h).1 hp1, fun hq ↦ by
    simpa [triangleInv1_triangleMap hp1 _] using triangleInv1_mem_distincts_inter_triangle1 hq⟩

/-- Exact image identity $T_1(\mathcal{D}(n) \cap \triangle_1(n)) = \mathcal{E}_1(n)$. -/
theorem triangle1Image_distincts_inter_triangle1 (n : ℕ) :
    triangle1Image (distincts n ∩ triangle1 n) = extDistinct1 n :=
  triangle1Image_eq_of_iff Finset.inter_subset_right (extDistinct1_subset_imageM1 n)
    fun _ hp1 ↦ mem_distincts_inter_triangle1_iff_triangleMap_mem_extDistinct1 hp1

/-- Fiberwise bijection $T_1 : \mathcal{D}(n) \cap \triangle_1(n) \simeq \mathcal{E}_1(n)$. -/
@[expose] def distinctsInterTriangle1EquivExtDistinct1 (n : ℕ) :
    ↥(distincts n ∩ triangle1 n) ≃ ↥(extDistinct1 n) :=
  equivOfSubsetTriangle1 Finset.inter_subset_right (extDistinct1_subset_imageM1 n)
    fun _ hp1 ↦ mem_distincts_inter_triangle1_iff_triangleMap_mem_extDistinct1 hp1
@[simp] theorem coe_distinctsInterTriangle1EquivExtDistinct1_apply (n : ℕ)
    (p : ↥(distincts n ∩ triangle1 n)) :
    (distinctsInterTriangle1EquivExtDistinct1 n p : n.Partition) =
      triangleMap p.1 (two_le_numDistinctParts_of_mem_triangle1 (Finset.mem_inter.mp p.2).2) := rfl
@[simp] theorem coe_distinctsInterTriangle1EquivExtDistinct1_symm_apply (n : ℕ)
    (q : ↥(extDistinct1 n)) :
    ((distinctsInterTriangle1EquivExtDistinct1 n).symm q : n.Partition) =
      triangleInv1 q.1 (extDistinct1_subset_imageM1 n q.2) := rfl

/-- Cardinality equality $|\mathcal{D}(n) \cap \triangle_1(n)| = |\mathcal{E}_1(n)|$. -/
theorem card_distincts_inter_triangle1_eq_card_extDistinct1 (n : ℕ) :
    (distincts n ∩ triangle1 n).card = (extDistinct1 n).card := by
  rw [← triangle1Image_distincts_inter_triangle1, card_triangle1Image Finset.inter_subset_right]

/-! ### Diagonal Branch on $\triangle_D$ -/

/-- Injectivity of `triangleMap` on $\mathcal{D}(n) \cap \triangle_D(n)$ from diagonal parts
rigidity (`partAt_eq_of_mem_triangleD_of_triangleMap_eq`). -/
theorem triangleMap_inj_of_mem_distincts_of_mem_triangleD {n : ℕ} {p q : n.Partition}
    (hpd : p ∈ distincts n) (hqd : q ∈ distincts n) (hpD : p ∈ triangleD n)
    (hqD : q ∈ triangleD n) (hp : 2 ≤ p.numDistinctParts) (hq : 2 ≤ q.numDistinctParts)
    (hT : triangleMap p hp = triangleMap q hq) : p = q := by
  obtain ⟨hdim, hpart⟩ := partAt_eq_of_mem_triangleD_of_triangleMap_eq hpD hqD hp hq hT
  have hmp := mem_distincts_iff_forall_multAt_eq_one.mp hpd
  have hmq := mem_distincts_iff_forall_multAt_eq_one.mp hqd
  apply Nat.Partition.ext
  rw [parts_eq_sum_partAt p, parts_eq_sum_partAt q, ← Fin.sum_congr'
    (fun j : Fin q.numDistinctParts ↦ Multiset.replicate (multAt q j) (partAt q j)) hdim]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hmp i, hmq (Fin.cast hdim i), hpart i]

/-- Forward action $T_D(\mathcal{D}(n) \cap \triangle_D(n) \cap \mathcal{P}_{\geq 3}(n)) \subseteq
\mathcal{E}_D(n)$. -/
theorem triangleMap_mem_extDistinctD {n : ℕ} {p : n.Partition}
    (hd : p ∈ distincts n) (hpD : p ∈ triangleD n) (hp3 : 3 ≤ p.numDistinctParts) :
    triangleMap p (two_le_numDistinctParts_of_mem_triangleD hpD) ∈ extDistinctD n := by
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hlm : largestMult p = 1 := by rw [← multAt_zero_eq_largestMult p (by omega)]; exact h1 _
  have hsm2 : secondLargestMult p (by omega) = 1 := by rw [secondLargestMult_def]; exact h1 _
  have hsm : smallestMult p = 1 := by rw [← multAt_last_eq_smallestMult p (by omega)]; exact h1 _
  have hdim := numDistinctParts_eq_succ_triangleMap_of_mem_triangleD hpD (by omega)
  obtain ⟨hA, hmp, hparts⟩ := triD3_rep hpD hp3
  rw [mem_extDistinctD]
  refine ⟨by omega, ?_, ?_, fun i _ _ ↦ ?_⟩
  · rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp [hlm, hsm2]
  · rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; dsimp only
    rw [ite_eq_right (by omega : p.numDistinctParts - 1 - 1 ≠ 0),
      ite_eq_left (by omega : p.numDistinctParts - 1 - 1 + 2 = p.numDistinctParts)]; omega
  · rw [multAt_triangleMap_of_mem_triangleD_three_le hpD hp3 i,
      ite_eq_right (by omega : i.1 ≠ 0),
      ite_eq_right (by omega : i.1 + 2 ≠ p.numDistinctParts)]; exact h1 _

/-- Explicit inverse sending $q = (\mu_1, \dots, \mu_r) \times [2, 1, \dots, 1, 2] \in
\mathcal{E}_D(n)$ to $(\mu_1 + \mu_r, \mu_1, \dots, \mu_r) \times [1, \dots, 1]$. -/
@[expose]
def extDistinctDInv {n : ℕ} (q : n.Partition) (hq : q ∈ extDistinctD n) : n.Partition where
  parts := q.parts - Multiset.replicate 1 q.smallestPart -
    Multiset.replicate 1 q.largestPart + Multiset.replicate 1 (q.largestPart + q.smallestPart)
  parts_pos := swapExtremal_parts_pos q (two_le_numDistinctParts_of_mem_extDistinctD hq) 1
  parts_sum := swapExtremal_parts_sum q (two_le_numDistinctParts_of_mem_extDistinctD hq) 1
    (by rw [(mem_extDistinctD.mp hq).2.2.1]; omega) (by rw [(mem_extDistinctD.mp hq).2.1]; omega)
theorem extDistinctDInv_def {n : ℕ} (q : n.Partition) (hq : q ∈ extDistinctD n) :
    extDistinctDInv q hq =
      ⟨q.parts - Multiset.replicate 1 q.smallestPart - Multiset.replicate 1 q.largestPart +
        Multiset.replicate 1 (q.largestPart + q.smallestPart),
        (extDistinctDInv q hq).parts_pos, (extDistinctDInv q hq).parts_sum⟩ := rfl
@[simp] theorem parts_extDistinctDInv {n : ℕ} (q : n.Partition) (hq : q ∈ extDistinctD n) :
    (extDistinctDInv q hq).parts = q.parts - Multiset.replicate 1 q.smallestPart -
      Multiset.replicate 1 q.largestPart + Multiset.replicate 1 (q.largestPart + q.smallestPart) :=
  rfl

private theorem extDistinctDInv_rep {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n) :
    let pv : Fin (q.numDistinctParts + 1) → ℕ := fun i ↦
      if i.1 = 0 then q.largestPart + q.smallestPart
      else partAt q ⟨i.1 - 1, by have := two_le_numDistinctParts_of_mem_extDistinctD hq; omega⟩
    StrictAnti pv ∧ (extDistinctDInv q hq).parts = ∑ i, Multiset.replicate 1 (pv i) := by
  intro pv
  obtain ⟨hq2, hlm, hsm, hrest⟩ := mem_extDistinctD.mp hq
  have hn := pos_of_two_le_numDistinctParts hq2
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp [pv]; rw [ite_eq_right (by change i.1 < j.1 at hij; omega : j.1 ≠ 0)]; split_ifs
    · refine lt_of_le_of_lt ?_ (Nat.lt_add_of_pos_right (smallestPart_pos hn q))
      rw [← partAt_zero_eq_largestPart q (by omega)]
      exact (strictAnti_partAt q).antitone (by change 0 ≤ j.1 - 1; omega)
    · exact strictAnti_partAt q (by change i.1 - 1 < j.1 - 1; change i.1 < j.1 at hij; omega)
  · have hrep_sm := Multiset.replicate_add 1 1 q.smallestPart
    have hrep_lg := Multiset.replicate_add 1 1 q.largestPart
    rw [parts_extDistinctDInv, parts_split_zero_last hq2, hlm, hsm, hrep_sm, hrep_lg,
      ← add_assoc _ (Multiset.replicate 1 q.smallestPart), add_tsub_cancel_right,
      add_right_comm _ (Multiset.replicate 1 q.largestPart),
      add_right_comm _ (Multiset.replicate 1 q.largestPart), add_tsub_cancel_right,
      Fin.sum_univ_succ, sum_fin_split_zero_last hq2]
    have htail : (∑ j : Fin (q.numDistinctParts - 2),
        Multiset.replicate 1 (pv (Fin.succ ⟨j.1 + 1, by omega⟩))) =
        ∑ j : Fin (q.numDistinctParts - 2),
          Multiset.replicate (multAt q ⟨j.1 + 1, by omega⟩) (partAt q ⟨j.1 + 1, by omega⟩) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [pv, hrest ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    rw [show Multiset.replicate 1 (pv 0) = Multiset.replicate 1 (q.largestPart + q.smallestPart)
        from rfl,
      show Multiset.replicate 1 (pv (Fin.succ ⟨0, by omega⟩)) = Multiset.replicate 1 q.largestPart
        by simp [pv, partAt_zero_eq_largestPart q (by omega)],
      htail, show Multiset.replicate 1 (pv (Fin.succ ⟨q.numDistinctParts - 1, by omega⟩)) =
        Multiset.replicate 1 q.smallestPart by simp [pv, partAt_last_eq_smallestPart q (by omega)]]
    ac_rfl

@[simp] theorem numDistinctParts_extDistinctDInv {n : ℕ} {q : n.Partition}
    (hq : q ∈ extDistinctD n) : (extDistinctDInv q hq).numDistinctParts = q.numDistinctParts + 1 :=
  let ⟨hA, hparts⟩ := extDistinctDInv_rep hq
  numDistinctParts_eq_of_parts_sum _ (fun _ ↦ 1) hA (fun _ ↦ Nat.one_pos) hparts
theorem partAt_extDistinctDInv {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n)
    (i : Fin (extDistinctDInv q hq).numDistinctParts) :
    partAt (extDistinctDInv q hq) i = if i.1 = 0 then q.largestPart + q.smallestPart
      else partAt q ⟨i.1 - 1, by
        have := numDistinctParts_extDistinctDInv hq
        have := two_le_numDistinctParts_of_mem_extDistinctD hq; omega⟩ :=
  let ⟨hA, hparts⟩ := extDistinctDInv_rep hq
  partAt_eq_of_parts_sum _ (fun _ ↦ 1) hA (fun _ ↦ Nat.one_pos) hparts i
theorem multAt_extDistinctDInv {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n)
    (i : Fin (extDistinctDInv q hq).numDistinctParts) : multAt (extDistinctDInv q hq) i = 1 :=
  let ⟨hA, hparts⟩ := extDistinctDInv_rep hq
  multAt_eq_of_parts_sum _ (fun _ ↦ 1) hA (fun _ ↦ Nat.one_pos) hparts i

private theorem extDistinctDInv_extremal {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n)
    (hp2 : 2 ≤ (extDistinctDInv q hq).numDistinctParts) :
    (extDistinctDInv q hq).largestPart = q.largestPart + q.smallestPart ∧
    largestMult (extDistinctDInv q hq) = 1 ∧
    secondLargestPart (extDistinctDInv q hq) hp2 = q.largestPart ∧
    (extDistinctDInv q hq).smallestPart = q.smallestPart := by
  have hq2 := two_le_numDistinctParts_of_mem_extDistinctD hq
  obtain ⟨hA, hparts⟩ := extDistinctDInv_rep hq
  refine ⟨?_, largestMult_eq_of_parts_sum _ (fun _ ↦ 1) (by omega) hA (fun _ ↦ Nat.one_pos) hparts,
    ?_, ?_⟩
  · rw [largestPart_eq_of_parts_sum _ (fun _ ↦ 1) (by omega) hA (fun _ ↦ Nat.one_pos) hparts]; simp
  · rw [secondLargestPart_eq_of_parts_sum _ (fun _ ↦ 1) (by omega) hA (fun _ ↦ Nat.one_pos) hparts]
    simp [partAt_zero_eq_largestPart q (by omega)]
  · rw [smallestPart_eq_of_parts_sum _ (fun _ ↦ 1) (by omega) hA (fun _ ↦ Nat.one_pos) hparts]
    simp [show q.numDistinctParts ≠ 0 by omega, partAt_last_eq_smallestPart q (by omega)]

/-- `extDistinctDInv` maps `extDistinctD n` into `distincts n ∩ triangleD n ∩ P_{≥ 3}`. -/
theorem extDistinctDInv_mem {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n) :
    extDistinctDInv q hq ∈ distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3 := by
  have hq2 := two_le_numDistinctParts_of_mem_extDistinctD hq
  have hdim := numDistinctParts_extDistinctDInv hq
  obtain ⟨hlp, _, hsec, hsp⟩ := extDistinctDInv_extremal hq (by omega)
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
    ⟨mem_distincts_iff_forall_multAt_eq_one.mpr (multAt_extDistinctDInv hq),
      mem_triangleD.mpr ⟨by omega, by rw [hlp, hsec, hsp]⟩⟩, mem_distinctPartSizesGe.mpr (by omega)⟩

theorem triangleMap_extDistinctDInv {n : ℕ} {q : n.Partition} (hq : q ∈ extDistinctD n) :
    triangleMap (extDistinctDInv q hq) (two_le_numDistinctParts_of_mem_triangleD
      (Finset.mem_inter.mp (Finset.mem_inter.mp (extDistinctDInv_mem hq)).1).2) = q := by
  obtain ⟨hq2, hqlm, hqsm, _⟩ := mem_extDistinctD.mp hq
  have hpD := (Finset.mem_inter.mp (Finset.mem_inter.mp (extDistinctDInv_mem hq)).1).2
  have hle' := (mem_triangleD.mp hpD).2.le
  obtain ⟨hlp, hlm1, hsec, _⟩ :=
    extDistinctDInv_extremal hq (two_le_numDistinctParts_of_mem_triangleD hpD)
  have hle_sm : Multiset.replicate 1 q.smallestPart ≤ q.parts :=
    ((Multiset.replicate_le_replicate _).mpr (by omega)).trans (replicate_smallestMult_le_parts q)
  have hle_lg : Multiset.replicate 1 q.largestPart ≤
      q.parts - Multiset.replicate 1 q.smallestPart := by
    have hne := ((two_le_numDistinctParts_iff_smallestPart_lt_largestPart q).mp hq2).ne
    refine Multiset.le_iff_count.mpr fun a ↦ ?_
    rw [Multiset.count_sub, Multiset.count_replicate, Multiset.count_replicate]
    by_cases ha : q.largestPart = a
    · subst ha; rw [ite_eq_left rfl, ite_eq_right hne, ← largestMult_def]; omega
    · simp [ha]
  apply Nat.Partition.ext
  rw [parts_triangleMap, triangleParts_of_le hle', hsec, hlp, hlm1, parts_extDistinctDInv,
    Nat.add_sub_cancel_left, add_tsub_cancel_right, tsub_add_cancel_of_le hle_lg,
    tsub_add_cancel_of_le hle_sm]

theorem extDistinctDInv_triangleMap {n : ℕ} {p : n.Partition}
    (hd : p ∈ distincts n) (hpD : p ∈ triangleD n) (hp3 : 3 ≤ p.numDistinctParts) :
    extDistinctDInv (triangleMap p (two_le_numDistinctParts_of_mem_triangleD hpD))
      (triangleMap_mem_extDistinctD hd hpD hp3) = p := by
  have hmem := extDistinctDInv_mem (triangleMap_mem_extDistinctD hd hpD hp3)
  exact triangleMap_inj_of_mem_distincts_of_mem_triangleD
    (Finset.mem_inter.mp (Finset.mem_inter.mp hmem).1).1 hd
    (Finset.mem_inter.mp (Finset.mem_inter.mp hmem).1).2 hpD _ _ (triangleMap_extDistinctDInv _)

/-- Bijection $T_D$ on `distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3` onto `extDistinctD n`.
-/
@[expose] def distinctsInterTriangleDGeThreeEquivExtDistinctD (n : ℕ) :
    ↥(distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3) ≃ ↥(extDistinctD n) where
  toFun p := let h1 := Finset.mem_inter.mp p.2; let h2 := Finset.mem_inter.mp h1.1
    ⟨triangleMap p.1 (two_le_numDistinctParts_of_mem_triangleD h2.2),
      triangleMap_mem_extDistinctD h2.1 h2.2 (mem_distinctPartSizesGe.mp h1.2)⟩
  invFun q := ⟨extDistinctDInv q.1 q.2, extDistinctDInv_mem q.2⟩
  left_inv p := let h1 := Finset.mem_inter.mp p.2; let h2 := Finset.mem_inter.mp h1.1
    Subtype.ext (extDistinctDInv_triangleMap h2.1 h2.2 (mem_distinctPartSizesGe.mp h1.2))
  right_inv q := Subtype.ext (triangleMap_extDistinctDInv q.2)
@[simp] theorem coe_distinctsInterTriangleDGeThreeEquivExtDistinctD_apply (n : ℕ)
    (p : ↥(distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3)) :
    (distinctsInterTriangleDGeThreeEquivExtDistinctD n p : n.Partition) = triangleMap p.1
      (two_le_numDistinctParts_of_mem_triangleD
        (Finset.mem_inter.mp (Finset.mem_inter.mp p.2).1).2) := rfl
@[simp] theorem coe_distinctsInterTriangleDGeThreeEquivExtDistinctD_symm_apply (n : ℕ)
    (q : ↥(extDistinctD n)) :
    ((distinctsInterTriangleDGeThreeEquivExtDistinctD n).symm q : n.Partition) =
      extDistinctDInv q.1 q.2 := rfl

/-- $|\mathcal{D}(n) \cap \triangle_D(n) \cap \mathcal{P}_{\geq 3}(n)| = |\mathcal{E}_D(n)|$. -/
theorem card_distincts_inter_triangleD_ge_three_eq_card_extDistinctD (n : ℕ) :
    (distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3).card = (extDistinctD n).card := by
  rw [← Fintype.card_coe (distincts n ∩ triangleD n ∩ distinctPartSizesGe n 3),
    ← Fintype.card_coe (extDistinctD n)]
  exact Fintype.card_congr (distinctsInterTriangleDGeThreeEquivExtDistinctD n)

private theorem mem_distincts_and_list_of_parts_coe {n : ℕ} {p : n.Partition} {L : List ℕ}
    (hgt : L.Pairwise (· > ·)) (hp : p.parts = ↑L) :
    p ∈ distincts n ∧ distinctPartsList p = L := by
  have hnodup : L.Nodup := hgt.imp ne_of_gt
  refine ⟨mem_distincts_iff_forall_multAt_eq_one.mpr fun i ↦ ?_, ?_⟩
  · have := multAt_pos p i
    have : multAt p i ≤ 1 := by
      rw [multAt_def, hp, Multiset.coe_count]
      by_cases ha : partAt p i ∈ L
      · exact (List.count_eq_one_of_mem hnodup ha).le
      · simp [List.count_eq_zero.mpr ha]
    omega
  · rw [distinctPartsList_def, show p.parts.toFinset = L.toFinset from by ext a; simp [hp]]
    exact (List.toFinset_sort (· ≥ ·) hnodup).mpr (hgt.imp le_of_lt)

private theorem extremal_of_distinctPartsList_cons {n a b : ℕ} {rest : List ℕ} {p : n.Partition}
    (hL : distinctPartsList p = a :: b :: rest) :
    ∃ hp : 2 ≤ p.numDistinctParts, p.largestPart = a ∧ secondLargestPart p hp = b ∧
      p.smallestPart = (a :: b :: rest).getLast (by simp) := by
  have hlen : p.numDistinctParts = (a :: b :: rest).length := by
    rw [← length_distinctPartsList, hL]
  have hp : 2 ≤ p.numDistinctParts := by simp [hlen]
  have hidx : p.numDistinctParts - 1 = (a :: b :: rest).length - 1 := by omega
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [← partAt_zero_eq_largestPart p (by omega), partAt_def]
    exact List.getElem_of_eq hL (by simp [hlen])
  · rw [secondLargestPart_def, partAt_def]; exact List.getElem_of_eq hL (by simp [hlen])
  · rw [← partAt_last_eq_smallestPart p (by omega), partAt_def, List.getLast_eq_getElem]
    exact (List.getElem_of_eq hL (i := p.numDistinctParts - 1) (by simp [hlen])).trans
      (by simp only [hidx])

/-- Canonical dimension-two diagonal distinct partition `(2 * (n / 3), n / 3) × [1, 1]` for a
positive multiple `n` of `3`. -/
@[expose] def twoOneThirdPartition {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) : n.Partition where
  parts := Multiset.replicate 1 (2 * (n / 3)) + Multiset.replicate 1 (n / 3)
  parts_pos ha := by
    have := Nat.div_pos (Nat.le_of_dvd hn h3) (by omega)
    rcases Multiset.mem_add.mp ha with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> omega
  parts_sum := by
    have := Nat.mul_div_cancel' h3
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega
theorem twoOneThirdPartition_def {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    twoOneThirdPartition hn h3 =
      ⟨Multiset.replicate 1 (2 * (n / 3)) + Multiset.replicate 1 (n / 3),
        (twoOneThirdPartition hn h3).parts_pos, (twoOneThirdPartition hn h3).parts_sum⟩ := rfl
@[simp] theorem parts_twoOneThirdPartition {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    (twoOneThirdPartition hn h3).parts =
      Multiset.replicate 1 (2 * (n / 3)) + Multiset.replicate 1 (n / 3) := rfl

private theorem twoOneThirdPartition_list {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    twoOneThirdPartition hn h3 ∈ distincts n ∧
      distinctPartsList (twoOneThirdPartition hn h3) = [2 * (n / 3), n / 3] := by
  have := Nat.div_pos (Nat.le_of_dvd hn h3) (by omega)
  exact mem_distincts_and_list_of_parts_coe (by simp; omega)
    (by rw [parts_twoOneThirdPartition]; rfl)

/-- `twoOneThirdPartition hn h3` belongs to `distincts n ∩ triangleD n ∩ distinctPartSizes n 2`. -/
theorem twoOneThirdPartition_mem {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    twoOneThirdPartition hn h3 ∈ distincts n ∩ triangleD n ∩ distinctPartSizes n 2 := by
  obtain ⟨hd, hL⟩ := twoOneThirdPartition_list hn h3
  obtain ⟨hp, hlp, hsec, hsm⟩ := extremal_of_distinctPartsList_cons hL
  have h2 : (twoOneThirdPartition hn h3).numDistinctParts = 2 := by
    rw [← length_distinctPartsList, hL]; rfl
  simp only [List.getLast_cons_cons, List.getLast_singleton] at hsm
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hd, mem_triangleD.mpr ⟨hp, by omega⟩⟩,
    mem_distinctPartSizes.mpr h2⟩

/-- Under `triangleMap`, `twoOneThirdPartition hn h3` maps to `(n / 3) × [3]`. -/
theorem parts_triangleMap_twoOneThirdPartition {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hp : 2 ≤ (twoOneThirdPartition hn h3).numDistinctParts) :
    (triangleMap (twoOneThirdPartition hn h3) hp).parts = Multiset.replicate 3 (n / 3) := by
  obtain ⟨hd, hL⟩ := twoOneThirdPartition_list hn h3
  obtain ⟨_, _, hsec, _⟩ := extremal_of_distinctPartsList_cons hL
  have hmem := twoOneThirdPartition_mem hn h3
  have h2 := mem_distinctPartSizes.mp (Finset.mem_inter.mp hmem).2
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hlm : largestMult (twoOneThirdPartition hn h3) = 1 := by
    rw [← multAt_zero_eq_largestMult _ (by omega)]; exact h1 _
  have hsec' : secondLargestPart (twoOneThirdPartition hn h3) h2.ge = n / 3 := hsec
  change (triangleMap (twoOneThirdPartition hn h3) h2.ge).parts = Multiset.replicate 3 (n / 3)
  rw [parts_triangleMap_of_mem_triangleD_eq_two
    (Finset.mem_inter.mp (Finset.mem_inter.mp hmem).1).2 h2, hlm,
    show secondLargestMult (twoOneThirdPartition hn h3) h2.ge = 1 from h1 _, hsec']

private theorem parts_and_dvd_of_mem_distincts_inter_triangleD_eq_two {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n ∩ triangleD n ∩ distinctPartSizes n 2) :
    3 ∣ n ∧ p.parts = Multiset.replicate 1 (2 * (n / 3)) + Multiset.replicate 1 (n / 3) := by
  obtain ⟨hp0, hp2'⟩ := Finset.mem_inter.mp hp
  obtain ⟨hd, hpD⟩ := Finset.mem_inter.mp hp0
  have hp2 := mem_distinctPartSizes.mp hp2'
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hlm : largestMult p = 1 := by rw [← multAt_zero_eq_largestMult p (by omega)]; exact h1 _
  have hsm2 : secondLargestMult p hp2.ge = 1 := by rw [secondLargestMult_def]; exact h1 _
  have hsec := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two hp2
  have heqD : p.largestPart = 2 * p.smallestPart := by have := (mem_triangleD.mp hpD).2; omega
  have hzero : (∑ j : Fin (p.numDistinctParts - 2),
      Multiset.replicate (multAt p ⟨j.1 + 2, by omega⟩) (partAt p ⟨j.1 + 2, by omega⟩)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; omega
  have hparts := parts_split_zero_one hp2.ge
  rw [hzero, add_zero, hlm, hsm2, heqD, hsec] at hparts
  have hsum : 3 * p.smallestPart = n := by
    have hs := congrArg Multiset.sum hparts
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul] at hs; omega
  exact ⟨⟨p.smallestPart, hsum.symm⟩, by rw [hparts, show n / 3 = p.smallestPart by omega]⟩

theorem distincts_inter_triangleD_eq_two_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    distincts n ∩ triangleD n ∩ distinctPartSizes n 2 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦
    h3 (parts_and_dvd_of_mem_distincts_inter_triangleD_eq_two hp).1

theorem distincts_inter_triangleD_eq_two_of_dvd {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    distincts n ∩ triangleD n ∩ distinctPartSizes n 2 = {twoOneThirdPartition hn h3} := by
  ext p; rw [Finset.mem_singleton]
  exact ⟨fun hp ↦ Nat.Partition.ext <| by
      rw [(parts_and_dvd_of_mem_distincts_inter_triangleD_eq_two hp).2, parts_twoOneThirdPartition],
    fun h ↦ h ▸ twoOneThirdPartition_mem hn h3⟩

/-- For `0 < n`, `|distincts n ∩ triangleD n ∩ distinctPartSizes n 2|` equals `1` if `3 ∣ n` and
`0` otherwise. -/
theorem card_distincts_inter_triangleD_eq_two {n : ℕ} (hn : 0 < n) :
    (distincts n ∩ triangleD n ∩ distinctPartSizes n 2).card = if 3 ∣ n then 1 else 0 := by
  split_ifs with h3
  · rw [distincts_inter_triangleD_eq_two_of_dvd hn h3, Finset.card_singleton]
  · rw [distincts_inter_triangleD_eq_two_of_not_dvd h3, Finset.card_empty]

/-! ### Main Distinct-Partition Identity, Repaired Floor Formula, and Erratum Disproofs -/

/-- For every positive integer `n`, `|(distincts n)|` equals
`1 + |extDistinct0 n| + |extDistinct1 n| + |extDistinctD n|` plus `1` if `3 ∣ n`. -/
theorem card_distincts_eq_one_add_extDistinct {n : ℕ} (hn : 0 < n) :
    (distincts n).card = 1 + (extDistinct0 n).card + (extDistinct1 n).card +
      (extDistinctD n).card + if 3 ∣ n then 1 else 0 := by
  rw [card_distincts_eq_sum_branches hn, card_distincts_inter_triangle0_eq_card_extDistinct0,
    card_distincts_inter_triangle1_eq_card_extDistinct1,
    card_distincts_inter_triangleD_ge_three_eq_card_extDistinctD,
    card_distincts_inter_triangleD_eq_two hn]

/-- Repaired floor identity: for `0 < n`, $\lfloor (3/n) \lfloor n/3 \rfloor \rfloor =
\mathbf{1}_{3 \mid n}$. -/
theorem floor_three_div_mul_floor_div_three {n : ℕ} (hn : 0 < n) :
    ⌊(3 / (n : ℚ)) * (⌊(n : ℚ) / 3⌋ : ℚ)⌋ = if 3 ∣ n then 1 else 0 := by
  have hdiv : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    have hmod : 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_add_mod n 3
    have hlt : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast Nat.mod_lt n (by omega)
    have hnn : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := Nat.cast_nonneg _
    constructor <;> linarith
  rw [hdiv, Int.cast_natCast]
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  split_ifs with h3
  · have hmul : 3 * ((n / 3 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' h3
    rw [div_mul_eq_mul_div, hmul, div_self hn_pos.ne', Int.floor_one]
  · rw [Int.floor_eq_iff]
    have hlt_nat : 3 * (n / 3) < n := by
      have := Nat.dvd_iff_mod_eq_zero.not.mp h3; have := Nat.div_add_mod n 3; omega
    have hlt_rat : 3 * ((n / 3 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hlt_nat
    simp only [Int.cast_zero, zero_add]
    exact ⟨mul_nonneg (div_nonneg (by norm_num) hn_pos.le) (Nat.cast_nonneg _), by
      rwa [div_mul_eq_mul_div, div_lt_one hn_pos]⟩

/-- Integer-cast repaired-floor form of `card_distincts_eq_one_add_extDistinct` (`0 < n`). -/
theorem intCast_card_distincts_eq_repaired_floor {n : ℕ} (hn : 0 < n) :
    ((distincts n).card : ℤ) = 1 + ((extDistinct0 n).card : ℤ) + ((extDistinct1 n).card : ℤ) +
      ((extDistinctD n).card : ℤ) + ⌊(3 / (n : ℚ)) * (⌊(n : ℚ) / 3⌋ : ℚ)⌋ := by
  rw [card_distincts_eq_one_add_extDistinct hn, floor_three_div_mul_floor_div_three hn]
  push_cast; split_ifs <;> ring

/-- Natural-number repaired-floor form of `card_distincts_eq_one_add_extDistinct` (`0 < n`). -/
theorem card_distincts_eq_repaired_floor {n : ℕ} (hn : 0 < n) :
    (distincts n).card = 1 + (extDistinct0 n).card + (extDistinct1 n).card +
      (extDistinctD n).card + ⌊(3 / (n : ℚ)) * (⌊(n : ℚ) / 3⌋ : ℚ)⌋.toNat := by
  rw [card_distincts_eq_one_add_extDistinct hn, floor_three_div_mul_floor_div_three hn]
  split_ifs <;> rfl

private theorem parts_eq_coe_distinctPartsList_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hd : p ∈ distincts n) : p.parts = ↑(distinctPartsList p) ∧ (distinctPartsList p).sum = n := by
  have h1 := mem_distincts_iff_forall_multAt_eq_one.mp hd
  have hnodup : (distinctPartsList p).Nodup := (pairwise_gt_distinctPartsList p).imp ne_of_gt
  have hparts : p.parts = ↑(distinctPartsList p) := by
    ext a; rw [Multiset.coe_count]
    by_cases ha : a ∈ p.parts
    · obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
      rw [← multAt_def, h1 i, List.count_eq_one_of_mem hnodup (mem_distinctPartsList.mpr ha)]
    · rw [Multiset.count_eq_zero.mpr ha, List.count_eq_zero.mpr (mt mem_distinctPartsList.mp ha)]
  exact ⟨hparts, by simpa [p.parts_sum] using (congrArg Multiset.sum hparts).symm⟩

private theorem distinct_list_cases_le_three {n k : ℕ} {p : n.Partition} (hn : 0 < n)
    (hd : p ∈ distincts n) (hge : ∀ x ∈ distinctPartsList p, k ≤ x) (hbd : n < 4 * k + 6) :
    (distinctPartsList p = [n]) ∨
    (∃ a b, distinctPartsList p = [a, b] ∧ b < a ∧ k ≤ b ∧ a + b = n) ∨
    (∃ a b c, distinctPartsList p = [a, b, c] ∧ b < a ∧ c < b ∧ k ≤ c ∧ a + b + c = n) := by
  obtain ⟨_, hsum⟩ := parts_eq_coe_distinctPartsList_of_mem_distincts hd
  have hs := pairwise_gt_distinctPartsList p
  rcases hpL : distinctPartsList p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp [hpL] at hsum; omega
  · simp only [hpL, List.sum_cons, List.sum_nil, add_zero] at hsum; exact Or.inl (hsum ▸ rfl)
  · rw [hpL] at hs hge hsum
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, forall_eq_or_imp, List.sum_cons, List.sum_nil] at hs hge hsum
    exact Or.inr (Or.inl ⟨a, b, rfl, by omega, by omega, by omega⟩)
  · rw [hpL] at hs hge hsum
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, List.sum_cons, List.sum_nil] at hs hge hsum
    exact Or.inr (Or.inr ⟨a, b, c, rfl, by omega, by omega, by omega, by omega⟩)
  · rw [hpL] at hs hge hsum
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.sum_cons] at hs hge hsum
    omega

/-- There are `4` partitions of `6` into distinct parts. -/
theorem card_distincts_six : (distincts 6).card = 4 := by
  have hset : distincts 6 = ({ofSums 6 {6} (by simp), ofSums 6 {5, 1} (by simp),
      ofSums 6 {4, 2} (by simp), ofSums 6 {3, 2, 1} (by simp)} : Finset (6 : ℕ).Partition) := by
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hd ↦ ?_, fun h ↦ ?_⟩
    · have hp_parts := (parts_eq_coe_distinctPartsList_of_mem_distincts hd).1
      rcases distinct_list_cases_le_three (k := 1) (by omega) hd
          (fun _ hx ↦ p.parts_pos (mem_distinctPartsList.mp hx)) (by omega) with
        h1 | ⟨a, b, h2, _, _, _⟩ | ⟨a, b, c, h3, _, _, _, _⟩
      · exact Or.inl (Nat.Partition.ext (by rw [hp_parts, h1]; decide))
      · rcases (show (a = 5 ∧ b = 1) ∨ (a = 4 ∧ b = 2) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h2]; decide)))
        · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h2]; decide))))
      · obtain ⟨rfl, rfl, rfl⟩ : a = 3 ∧ b = 2 ∧ c = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by rw [hp_parts, h3]; decide))))
    · rcases h with rfl | rfl | rfl | rfl
      · exact (mem_distincts_and_list_of_parts_coe (L := [6]) (by decide) (by decide)).1
      · exact (mem_distincts_and_list_of_parts_coe (L := [5, 1]) (by decide) (by decide)).1
      · exact (mem_distincts_and_list_of_parts_coe (L := [4, 2]) (by decide) (by decide)).1
      · exact (mem_distincts_and_list_of_parts_coe (L := [3, 2, 1]) (by decide) (by decide)).1
  rw [hset]; decide

/-- Disproof at `n = 6` (`0 < 6`, `3 ∣ 6`) of $\lfloor (3/n)\lfloor 3/n \rfloor \rfloor$:
`|(distincts 6)| = 4` whereas the unrepaired right-hand side evaluates to `3`. -/
theorem distinct_unrepaired_floor_erratum_six :
    (0 : ℕ) < 6 ∧ (3 : ℕ) ∣ 6 ∧ ((distincts 6).card : ℤ) = 4 ∧
    1 + ((extDistinct0 6).card : ℤ) + ((extDistinct1 6).card : ℤ) +
      ((extDistinctD 6).card : ℤ) + ⌊(3 / (6 : ℚ)) * (⌊3 / (6 : ℚ)⌋ : ℚ)⌋ = 3 ∧
    ((distincts 6).card : ℤ) ≠ 1 + ((extDistinct0 6).card : ℤ) + ((extDistinct1 6).card : ℤ) +
      ((extDistinctD 6).card : ℤ) + ⌊(3 / (6 : ℚ)) * (⌊3 / (6 : ℚ)⌋ : ℚ)⌋ := by
  have hcard := card_distincts_six
  have hmain := card_distincts_eq_one_add_extDistinct (n := 6) (by omega)
  rw [hcard, ite_eq_left (by omega : 3 ∣ 6)] at hmain
  have hfl_in : ⌊3 / (6 : ℚ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have hfl_out : ⌊(3 / (6 : ℚ)) * (⌊3 / (6 : ℚ)⌋ : ℚ)⌋ = 0 := by
    rw [hfl_in, Int.cast_zero, mul_zero, Int.floor_zero]
  have hrhs : 1 + ((extDistinct0 6).card : ℤ) + ((extDistinct1 6).card : ℤ) +
      ((extDistinctD 6).card : ℤ) + ⌊(3 / (6 : ℚ)) * (⌊3 / (6 : ℚ)⌋ : ℚ)⌋ = 3 := by
    rw [hfl_out]; omega
  exact ⟨by omega, by omega, by exact_mod_cast hcard, hrhs, by rw [hcard, hrhs]; omega⟩

/-- Disproof at `n = 1` (`0 < 1`) of $\lfloor (3/n)\lfloor 3/n \rfloor \rfloor$:
`|(distincts 1)| = 1` whereas the unrepaired right-hand side evaluates to `10`. -/
theorem distinct_unrepaired_floor_erratum_one :
    (0 : ℕ) < 1 ∧ ((distincts 1).card : ℤ) = 1 ∧
    1 + ((extDistinct0 1).card : ℤ) + ((extDistinct1 1).card : ℤ) +
      ((extDistinctD 1).card : ℤ) + ⌊(3 / (1 : ℚ)) * (⌊3 / (1 : ℚ)⌋ : ℚ)⌋ = 10 ∧
    ((distincts 1).card : ℤ) ≠ 1 + ((extDistinct0 1).card : ℤ) + ((extDistinct1 1).card : ℤ) +
      ((extDistinctD 1).card : ℤ) + ⌊(3 / (1 : ℚ)) * (⌊3 / (1 : ℚ)⌋ : ℚ)⌋ := by
  have h1 : (distincts 1).card = 1 := by
    simpa using card_distincts_eq_one_add_extDistinct (n := 1) (by omega)
  have hfl_in : ⌊3 / (1 : ℚ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have hfl_out : ⌊(3 / (1 : ℚ)) * (⌊3 / (1 : ℚ)⌋ : ℚ)⌋ = 9 := by
    rw [hfl_in, Int.floor_eq_iff]; norm_num
  have hrhs : 1 + ((extDistinct0 1).card : ℤ) + ((extDistinct1 1).card : ℤ) +
      ((extDistinctD 1).card : ℤ) + ⌊(3 / (1 : ℚ)) * (⌊3 / (1 : ℚ)⌋ : ℚ)⌋ = 10 := by
    rw [extDistinct0_one, extDistinct1_one, extDistinctD_one, hfl_out]; norm_num
  exact ⟨by omega, by exact_mod_cast h1, hrhs, by rw [h1, hrhs]; omega⟩

/-! ### Worked Example at $n = 11$ -/

private theorem eval_triangle0_of_parts_coe {n : ℕ} (a b : ℕ) (rest : List ℕ) {p q : n.Partition}
    (hgt : (a :: b :: rest).Pairwise (· > ·)) (hp_coe : p.parts = ↑(a :: b :: rest))
    (hlt : a < b + (a :: b :: rest).getLast (by simp))
    (hT : p.parts - Multiset.replicate 1 a + Multiset.replicate 1 b +
      Multiset.replicate 1 (a - b) = q.parts) :
    p ∈ distincts n ∧ p ∈ triangle0 n ∧
      ∀ hp : 2 ≤ p.numDistinctParts, triangleMap p hp = q := by
  obtain ⟨hd, hL⟩ := mem_distincts_and_list_of_parts_coe hgt hp_coe
  obtain ⟨hp2, hlp, hsp, hsm⟩ := extremal_of_distinctPartsList_cons hL
  have hp0 : p ∈ triangle0 n := mem_triangle0.mpr ⟨hp2, by omega⟩
  have hlm : largestMult p = 1 := by
    rw [← multAt_zero_eq_largestMult p (by omega)]
    exact mem_distincts_iff_forall_multAt_eq_one.mp hd _
  refine ⟨hd, hp0, fun hp ↦ Nat.Partition.ext ?_⟩
  have hsp' : secondLargestPart p hp = b := hsp
  rw [parts_triangleMap, triangleParts_of_le (mem_triangle0.mp hp0).2.le, hsp', hlp, hlm, hT]

/-- Explicit characterization of $\mathcal{D}(11) \cap \triangle_0(11)$ as
`{(7, 4) × [1, 1], (6, 5) × [1, 1], (5, 4, 2) × [1, 1, 1]}`. -/
theorem distincts_inter_triangle0_eleven :
    distincts 11 ∩ triangle0 11 =
      {ofSums 11 {7, 4} (by simp), ofSums 11 {6, 5} (by simp), ofSums 11 {5, 4, 2} (by simp)} := by
  ext p; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hd, hp0⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp_parts := (parts_eq_coe_distinctPartsList_of_mem_distincts hd).1
    obtain ⟨hp2_le, hlt0⟩ := mem_triangle0.mp hp0
    have hge2 : ∀ x ∈ distinctPartsList p, 2 ≤ x := fun x hx ↦ by
      have := secondLargestPart_lt_largestPart hp2_le
      exact (show 2 ≤ p.smallestPart by omega).trans
        (smallestPart_le_of_mem (mem_distinctPartsList.mp hx))
    rcases distinct_list_cases_le_three (k := 2) (by omega) hd hge2 (by omega) with
      h1 | ⟨a, b, h2, _, _, _⟩ | ⟨a, b, c, h3, _, _, _, _⟩
    · have := length_distinctPartsList p; simp [h1] at this; omega
    · obtain ⟨_, hlp, hsp, hsm⟩ := extremal_of_distinctPartsList_cons h2
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hsm; rw [hlp, hsp, hsm] at hlt0
      rcases (show (a = 7 ∧ b = 4) ∨ (a = 6 ∧ b = 5) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Nat.Partition.ext (by rw [hp_parts, h2]; decide))
      · exact Or.inr (Or.inl (Nat.Partition.ext (by rw [hp_parts, h2]; decide)))
    · obtain ⟨_, hlp, hsp, hsm⟩ := extremal_of_distinctPartsList_cons h3
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hsm; rw [hlp, hsp, hsm] at hlt0
      obtain ⟨rfl, rfl, rfl⟩ : a = 5 ∧ b = 4 ∧ c = 2 := by omega
      exact Or.inr (Or.inr (Nat.Partition.ext (by rw [hp_parts, h3]; decide)))
  · rcases h with rfl | rfl | rfl
    · exact (eval_triangle0_of_parts_coe 7 4 [] (q := ofSums 11 {4, 4, 3} (by simp))
        (by decide) (by decide) (by decide) (by decide)).imp_right And.left
    · exact (eval_triangle0_of_parts_coe 6 5 [] (q := ofSums 11 {5, 5, 1} (by simp))
        (by decide) (by decide) (by decide) (by decide)).imp_right And.left
    · exact (eval_triangle0_of_parts_coe 5 4 [2] (q := ofSums 11 {4, 4, 2, 1} (by simp))
        (by decide) (by decide) (by decide) (by decide)).imp_right And.left

/-- $T_0((7, 4) \times [1, 1]) = (4, 3) \times [2, 1]$ at `n = 11`. -/
theorem triangleMap_seven_four_eleven (hp : 2 ≤ (ofSums 11 {7, 4} (by simp)).numDistinctParts) :
    triangleMap (ofSums 11 {7, 4} (by simp)) hp = ofSums 11 {4, 4, 3} (by simp) :=
  (eval_triangle0_of_parts_coe 7 4 [] (by decide) (by decide) (by decide) (by decide)).2.2 hp
/-- $T_0((6, 5) \times [1, 1]) = (5, 1) \times [2, 1]$ at `n = 11`. -/
theorem triangleMap_six_five_eleven (hp : 2 ≤ (ofSums 11 {6, 5} (by simp)).numDistinctParts) :
    triangleMap (ofSums 11 {6, 5} (by simp)) hp = ofSums 11 {5, 5, 1} (by simp) :=
  (eval_triangle0_of_parts_coe 6 5 [] (by decide) (by decide) (by decide) (by decide)).2.2 hp
/-- $T_0((5, 4, 2) \times [1, 1, 1]) = (4, 2, 1) \times [2, 1, 1]$ at `n = 11`. -/
theorem triangleMap_five_four_two_eleven
    (hp : 2 ≤ (ofSums 11 {5, 4, 2} (by simp)).numDistinctParts) :
    triangleMap (ofSums 11 {5, 4, 2} (by simp)) hp = ofSums 11 {4, 4, 2, 1} (by simp) :=
  (eval_triangle0_of_parts_coe 5 4 [2] (by decide) (by decide) (by decide) (by decide)).2.2 hp

/-- Explicit evaluation of $\mathcal{E}_0(11)$ as
`{(4, 3) × [2, 1], (5, 1) × [2, 1], (4, 2, 1) × [2, 1, 1]}`. -/
theorem extDistinct0_eleven :
    extDistinct0 11 = {ofSums 11 {4, 4, 3} (by simp), ofSums 11 {5, 5, 1} (by simp),
      ofSums 11 {4, 4, 2, 1} (by simp)} := by
  rw [← triangle0Image_distincts_inter_triangle0 11]
  have hm : ofSums 11 {7, 4} (by simp) ∈ distincts 11 ∩ triangle0 11 ∧
      ofSums 11 {6, 5} (by simp) ∈ distincts 11 ∩ triangle0 11 ∧
      ofSums 11 {5, 4, 2} (by simp) ∈ distincts 11 ∩ triangle0 11 := by
    rw [distincts_inter_triangle0_eleven]; simp
  ext q; rw [mem_triangle0Image, distincts_inter_triangle0_eleven]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, h, _, hT⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl
    · exact Or.inl (hT.symm.trans (triangleMap_seven_four_eleven _))
    · exact Or.inr (Or.inl (hT.symm.trans (triangleMap_six_five_eleven _)))
    · exact Or.inr (Or.inr (hT.symm.trans (triangleMap_five_four_two_eleven _)))
  · rcases h with rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, (Finset.mem_inter.mp hm.1).2, triangleMap_seven_four_eleven _⟩
    · exact ⟨_, Or.inr (Or.inl rfl), (Finset.mem_inter.mp hm.2.1).2, triangleMap_six_five_eleven _⟩
    · exact ⟨_, Or.inr (Or.inr rfl), (Finset.mem_inter.mp hm.2.2).2,
        triangleMap_five_four_two_eleven _⟩

/-- At `n = 11`, $\mathcal{D}(11) \cap \triangle_0(11)$ has `3` partitions. -/
theorem card_distincts_inter_triangle0_eleven : (distincts 11 ∩ triangle0 11).card = 3 := by
  rw [distincts_inter_triangle0_eleven]; decide

/-- At `n = 11`, $\mathcal{E}_0(11)$ has `3` partitions. -/
theorem card_extDistinct0_eleven : (extDistinct0 11).card = 3 := by
  rw [← card_distincts_inter_triangle0_eq_card_extDistinct0, card_distincts_inter_triangle0_eleven]

end Papers.arxiv_2212_02369
