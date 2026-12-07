module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Bounds
public import Papers.arxiv_2203_02283.CoveringsBase

import Papers.arxiv_2203_02283.CoveringsGroups
import Papers.arxiv_2203_02283.CoveringsPacking448
import Papers.arxiv_2203_02283.CoveringsPacking449
import Papers.arxiv_2203_02283.CoveringsUpperBounds

/-!
# Orbit-Generated Coverings and Exact Packing Numbers (`arXiv:2203.02283`)

This module re-exports `Papers.arxiv_2203_02283.CoveringsBase` and formalizes the Table 1
computations from Section 2.1 of Jeremy Tan, *An attack on Zarankiewicz's problem through SAT
solving* (`arXiv:2203.02283`), under standard Lean axioms:

1. All 14 explicit orbit-generated coverings for `T_{3,3}(m)` and `T_{4,4}(m)` from Table 1.
2. Exact optimality of all 14 coverings in Table 1: the 9 cases attaining the incidence-counting
   upper bound (`packingNumber_upper_bound`), together with `T_{4,4}(6) = 7`, `T_{3,3}(7) = 15`,
   `T_{3,3}(11) = 80`, `T_{4,4}(8) = 36`, and `T_{4,4}(9) = 69`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 5. Table 1 Lower Bounds for `T_{3,3}(m)` and `T_{4,4}(m)` -/

/-- Table 1 lower bound `T_{3,3}(5) ≥ 5`. -/
theorem packingNumber_3_3_5_ge : 5 ≤ packingNumber 3 3 5 :=
  packingNumber_three_ge_of_check (rotPrefixGroup 5 5 le_rfl)
    [mkMask [0, 1, 2, 3]] [0]
    (rotPrefixGroup_closed 5 5 le_rfl) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(6) ≥ 9`. -/
theorem packingNumber_3_3_6_ge : 9 ≤ packingNumber 3 3 6 :=
  packingNumber_three_ge_of_check (rotPrefixGroup 6 6 le_rfl)
    [mkMask [0, 1, 3, 4], mkMask [0, 1, 2, 3]] [0]
    (rotPrefixGroup_closed 6 6 le_rfl) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(7) ≥ 15`. -/
theorem packingNumber_3_3_7_ge : 15 ≤ packingNumber 3 3 7 :=
  packingNumber_three_ge_of_check (rotPrefixGroup 7 5 (by omega))
    [mkMask [0, 1, 3, 5], mkMask [0, 1, 3, 6], mkMask [0, 1, 5, 6]] [0, 5, 6]
    (rotPrefixGroup_closed 7 5 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(9) ≥ 40`. -/
theorem packingNumber_3_3_9_ge : 40 ≤ packingNumber 3 3 9 :=
  packingNumber_three_ge_of_check (rotPrefixGroup 9 8 (by omega))
    [mkMask [0, 1, 2, 4], mkMask [0, 1, 2, 5], mkMask [0, 1, 3, 5],
      mkMask [0, 2, 3, 8], mkMask [0, 2, 3, 8]] [0, 8]
    (rotPrefixGroup_closed 9 8 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(11) ≥ 80`. -/
theorem packingNumber_3_3_11_ge : 80 ≤ packingNumber 3 3 11 :=
  packingNumber_three_ge_of_check group11
    [mkMask [0, 1, 3, 8], mkMask [0, 1, 3, 10], mkMask [0, 1, 8, 10], mkMask [0, 2, 8, 9],
      mkMask [0, 5, 7, 8], mkMask [0, 5, 7, 8], mkMask [0, 1, 2, 5], mkMask [0, 1, 5, 9],
      mkMask [0, 2, 6, 8], mkMask [0, 5, 6, 10], mkMask [0, 6, 8, 10]] [0, 5, 10]
    group11_closed (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(12) ≥ 108`. -/
theorem packingNumber_3_3_12_ge : 108 ≤ packingNumber 3 3 12 :=
  packingNumber_three_ge_of_check (dihedralGroup 12 (by omega))
    [mkMask [0, 1, 6, 7], mkMask [0, 2, 6, 8], mkMask [0, 1, 2, 3], mkMask [0, 1, 4, 5],
      mkMask [0, 1, 4, 9], mkMask [0, 1, 5, 8], mkMask [0, 2, 4, 6], mkMask [0, 2, 5, 7],
      mkMask [0, 1, 3, 6]] [0]
    (dihedralGroup_closed 12 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(13) ≥ 143`. -/
theorem packingNumber_3_3_13_ge : 143 ≤ packingNumber 3 3 13 :=
  packingNumber_three_ge_of_check (dihedralGroup 13 (by omega))
    [mkMask [0, 1, 5, 9], mkMask [0, 1, 6, 7], mkMask [0, 2, 6, 9], mkMask [0, 1, 2, 4],
      mkMask [0, 1, 3, 9], mkMask [0, 1, 4, 6], mkMask [0, 2, 5, 8]] [0]
    (dihedralGroup_closed 13 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(15) ≥ 225`. -/
theorem packingNumber_3_3_15_ge : 225 ≤ packingNumber 3 3 15 :=
  packingNumber_three_ge_of_check (dihedralGroup 15 (by omega))
    [mkMask [0, 1, 2, 3], mkMask [0, 1, 4, 5], mkMask [0, 1, 4, 12], mkMask [0, 1, 6, 10],
      mkMask [0, 1, 7, 8], mkMask [0, 2, 5, 7], mkMask [0, 2, 6, 11], mkMask [0, 1, 3, 11],
      mkMask [0, 1, 6, 9], mkMask [0, 2, 4, 8], mkMask [0, 2, 5, 8]] [0]
    (dihedralGroup_closed 15 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(17) ≥ 340`. -/
theorem packingNumber_3_3_17_ge : 340 ≤ packingNumber 3 3 17 :=
  packingNumber_three_ge_of_check (dihedralGroup 17 (by omega))
    [mkMask [0, 1, 3, 15], mkMask [0, 1, 4, 14], mkMask [0, 1, 5, 6], mkMask [0, 1, 8, 10],
      mkMask [0, 2, 4, 6], mkMask [0, 2, 7, 9], mkMask [0, 2, 7, 12], mkMask [0, 3, 7, 13],
      mkMask [0, 1, 2, 8], mkMask [0, 1, 3, 12], mkMask [0, 1, 4, 11], mkMask [0, 1, 5, 9],
      mkMask [0, 2, 5, 13], mkMask [0, 3, 6, 11]] [0]
    (dihedralGroup_closed 17 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{3,3}(18) ≥ 405`. -/
theorem packingNumber_3_3_18_ge : 405 ≤ packingNumber 3 3 18 :=
  packingNumber_three_ge_of_check (dihedralGroup 18 (by omega))
    [mkMask [0, 2, 9, 11], mkMask [0, 3, 9, 12], mkMask [0, 4, 9, 13], mkMask [0, 1, 2, 3],
      mkMask [0, 1, 4, 15], mkMask [0, 1, 5, 6], mkMask [0, 1, 6, 7], mkMask [0, 1, 8, 9],
      mkMask [0, 2, 5, 15], mkMask [0, 2, 8, 10], mkMask [0, 1, 3, 8], mkMask [0, 1, 4, 10],
      mkMask [0, 1, 5, 12], mkMask [0, 2, 4, 8], mkMask [0, 2, 5, 13], mkMask [0, 2, 6, 11],
      mkMask [0, 3, 6, 10]] [0]
    (dihedralGroup_closed 18 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{4,4}(6) ≥ 7`. -/
theorem packingNumber_4_4_6_ge : 7 ≤ packingNumber 4 4 6 :=
  packingNumber_four_ge_of_check (rotPrefixGroup 6 5 (by omega))
    [mkMask [0, 1, 2, 3, 4], mkMask [0, 1, 2, 3, 4], mkMask [0, 1, 2, 3, 5]] [0, 5]
    (rotPrefixGroup_closed 6 5 (by omega)) (by decide) (by decide)

/-- Table 1 lower bound `T_{4,4}(7) ≥ 21`. -/
theorem packingNumber_4_4_7_ge : 21 ≤ packingNumber 4 4 7 :=
  packingNumber_four_ge_of_check groupAgl7
    [mkMask [0, 1, 2, 3, 4]] [0]
    groupAgl7_closed (by decide) (by decide)

/-- Table 1 lower bound `T_{4,4}(8) ≥ 36`. -/
theorem packingNumber_4_4_8_ge : 36 ≤ packingNumber 4 4 8 :=
  packingNumber_four_ge_of_check group8
    [mkMask [0, 1, 2, 3, 6], mkMask [0, 1, 3, 4, 5], mkMask [0, 1, 3, 4, 6],
      mkMask [0, 1, 3, 5, 6], mkMask [0, 1, 4, 5, 6], mkMask [0, 3, 4, 6, 7],
      mkMask [0, 3, 5, 6, 7], mkMask [0, 4, 5, 6, 7]] [0, 3, 6]
    group8_closed (by decide) (by decide)

/-- Table 1 lower bound `T_{4,4}(9) ≥ 69`. -/
theorem packingNumber_4_4_9_ge : 69 ≤ packingNumber 4 4 9 :=
  packingNumber_four_ge_of_check group9
    [mkMask [0, 1, 2, 4, 6], mkMask [0, 1, 2, 4, 8], mkMask [0, 1, 2, 6, 7],
      mkMask [0, 1, 2, 6, 8], mkMask [0, 1, 3, 4, 6], mkMask [0, 1, 3, 6, 7],
      mkMask [0, 1, 4, 6, 8], mkMask [0, 2, 6, 7, 8], mkMask [0, 3, 6, 7, 8]] [0, 6, 8]
    group9_closed (by decide) (by decide)

/-! ### 6. Exact Optimalities from the Incidence-Counting Bound and Complement Counting -/

/-- Exact value `T_{3,3}(5) = 5`. -/
theorem packingNumber_3_3_5_eq : packingNumber 3 3 5 = 5 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 5) (by omega)).trans (by decide))
    packingNumber_3_3_5_ge

/-- Exact value `T_{3,3}(6) = 9`. -/
theorem packingNumber_3_3_6_eq : packingNumber 3 3 6 = 9 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 6) (by omega)).trans (by decide))
    packingNumber_3_3_6_ge

/-- Exact value `T_{3,3}(9) = 40`. -/
theorem packingNumber_3_3_9_eq : packingNumber 3 3 9 = 40 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 9) (by omega)).trans (by decide))
    packingNumber_3_3_9_ge

/-- Exact value `T_{3,3}(12) = 108`. -/
theorem packingNumber_3_3_12_eq : packingNumber 3 3 12 = 108 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 12) (by omega)).trans (by decide))
    packingNumber_3_3_12_ge

/-- Exact value `T_{3,3}(13) = 143`. -/
theorem packingNumber_3_3_13_eq : packingNumber 3 3 13 = 143 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 13) (by omega)).trans (by decide))
    packingNumber_3_3_13_ge

/-- Exact value `T_{3,3}(15) = 225`. -/
theorem packingNumber_3_3_15_eq : packingNumber 3 3 15 = 225 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 15) (by omega)).trans (by decide))
    packingNumber_3_3_15_ge

/-- Exact value `T_{3,3}(17) = 340`. -/
theorem packingNumber_3_3_17_eq : packingNumber 3 3 17 = 340 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 17) (by omega)).trans (by decide))
    packingNumber_3_3_17_ge

/-- Exact value `T_{3,3}(18) = 405`. -/
theorem packingNumber_3_3_18_eq : packingNumber 3 3 18 = 405 :=
  le_antisymm ((packingNumber_upper_bound (a := 3) (b := 3) (m := 18) (by omega)).trans (by decide))
    packingNumber_3_3_18_ge

/-- Exact value `T_{4,4}(7) = 21`. -/
theorem packingNumber_4_4_7_eq : packingNumber 4 4 7 = 21 :=
  le_antisymm ((packingNumber_upper_bound (a := 4) (b := 4) (m := 7) (by omega)).trans (by decide))
    packingNumber_4_4_7_ge

private lemma exists_erase_of_card_five (E : Finset (Fin 6)) (hE : E.card = 5) :
    ∃ x : Fin 6, E = Finset.univ.erase x := by
  have hcomp : (Finset.univ \ E).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hE]
  rcases Finset.card_eq_one.mp hcomp with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  ext y
  have hy : y ∉ E ↔ y = x := by
    simpa [Finset.mem_sdiff, Finset.mem_singleton] using Finset.ext_iff.mp hx y
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

private lemma erase_univ_inj {x y : Fin 6}
    (h : (Finset.univ : Finset (Fin 6)).erase x = Finset.univ.erase y) : x = y := by
  by_contra hne
  have hy : y ∈ (Finset.univ : Finset (Fin 6)).erase x :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ y⟩
  rw [h] at hy
  exact (Finset.mem_erase.mp hy).1 rfl

private lemma card_eq_sum_count_erase {C : Multiset (Finset (Fin 6))}
    (hC : ∀ E ∈ C, E.card = 5) :
    C.card = ∑ x : Fin 6, C.count (Finset.univ.erase x) := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rcases exists_erase_of_card_five E (hC E (Multiset.mem_cons_self E M)) with ⟨x₀, rfl⟩
    rw [Multiset.card_cons, ih fun F hF ↦ hC F (Multiset.mem_cons_of_mem hF)]
    have hstep : ∀ x : Fin 6,
        (Finset.univ.erase x₀ ::ₘ M).count (Finset.univ.erase x) =
          (if x = x₀ then 1 else 0) + M.count (Finset.univ.erase x) := fun x ↦ by
      rw [Multiset.count_cons]
      by_cases hx : x = x₀
      · subst hx; simp [Nat.add_comm]
      · have hne : (Finset.univ : Finset (Fin 6)).erase x ≠ Finset.univ.erase x₀ :=
          fun h ↦ hx (erase_univ_inj h)
        simp [hx, hne]
    simp_rw [hstep, Finset.sum_add_distrib]
    simp [Nat.add_comm]

private lemma count_pair_le_coverCount (C : Multiset (Finset (Fin 6))) {x y : Fin 6} (hxy : x ≠ y) :
    C.count (Finset.univ.erase x) + C.count (Finset.univ.erase y) ≤
      coverCount C ((Finset.univ.erase x).erase y) := by
  rw [coverCount_def]
  set S := ((Finset.univ : Finset (Fin 6)).erase x).erase y
  have hSx : S ⊆ Finset.univ.erase x := Finset.erase_subset y _
  have hSy : S ⊆ Finset.univ.erase y := fun z hz ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩
  have hne : (Finset.univ : Finset (Fin 6)).erase x ≠ Finset.univ.erase y :=
    fun h ↦ hxy (erase_univ_inj h)
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rw [Multiset.count_cons, Multiset.count_cons, Multiset.filter_cons]
    by_cases hx : Finset.univ.erase x = E
    · subst hx
      have hy : Finset.univ.erase y ≠ Finset.univ.erase x := hne.symm
      simp only [↓reduceIte, hy, hSx, Multiset.card_add, Multiset.card_singleton]; omega
    · by_cases hy : Finset.univ.erase y = E
      · subst hy
        simp only [hx, ↓reduceIte, hSy, Multiset.card_add, Multiset.card_singleton]; omega
      · simp only [hx, hy, ↓reduceIte, Nat.add_zero]
        split_ifs
        · simp only [Multiset.card_add, Multiset.card_singleton]; omega
        · simpa using ih

/-- Exact value `T_{4,4}(6) = 7` via complement counting of 5-subsets of `Fin 6`. -/
theorem packingNumber_4_4_6_eq : packingNumber 4 4 6 = 7 := by
  refine le_antisymm ?_ packingNumber_4_4_6_ge
  rw [packingNumber_le_iff]
  intro C hC
  rw [isPacking_iff] at hC
  let n : Fin 6 → ℕ := fun x ↦ C.count (Finset.univ.erase x)
  have hsum : C.card = ∑ x : Fin 6, n x := card_eq_sum_count_erase hC.1
  have hpair : ∀ x y : Fin 6, x ≠ y → n x + n y ≤ 3 := fun x y hxy ↦ by
    have hS : (((Finset.univ : Finset (Fin 6)).erase x).erase y).card = 4 := by
      have hy : y ∈ (Finset.univ : Finset (Fin 6)).erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
    exact (count_pair_le_coverCount C hxy).trans (hC.2 _ hS)
  rw [hsum]
  by_cases hall : ∀ x : Fin 6, n x ≤ 1
  · calc
      ∑ x : Fin 6, n x ≤ ∑ _x : Fin 6, 1 := Finset.sum_le_sum fun x _ ↦ hall x
      _ = 6 := by simp
      _ ≤ 7 := by omega
  · push Not at hall
    rcases hall with ⟨x₀, hx₀⟩
    have hx₀_le : n x₀ ≤ 3 := by
      let y₀ : Fin 6 := ⟨(x₀.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
      have hne : x₀ ≠ y₀ := by intro h; have := congrArg Fin.val h; dsimp [y₀] at this; omega
      have := hpair x₀ y₀ hne; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    by_cases h3 : n x₀ = 3
    · have hzero : ∑ y ∈ Finset.univ.erase x₀, n y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have := hpair x₀ y (Ne.symm (Finset.mem_erase.mp hy).1); omega
      omega
    · have h2 : n x₀ = 2 := by omega
      have hle1 : ∑ y ∈ Finset.univ.erase x₀, n y ≤ 5 := by
        calc
          ∑ y ∈ Finset.univ.erase x₀, n y ≤ ∑ _y ∈ Finset.univ.erase x₀, 1 :=
            Finset.sum_le_sum fun y hy ↦ by
              have := hpair x₀ y (Ne.symm (Finset.mem_erase.mp hy).1); omega
          _ = 5 := by simp
      omega

/-- Exact value `T_{3,3}(7) = 15`. -/
theorem packingNumber_3_3_7_eq : packingNumber 3 3 7 = 15 :=
  le_antisymm packingNumber_3_3_7_le packingNumber_3_3_7_ge

/-- Exact value `T_{3,3}(11) = 80`. -/
theorem packingNumber_3_3_11_eq : packingNumber 3 3 11 = 80 :=
  le_antisymm packingNumber_3_3_11_le packingNumber_3_3_11_ge

/-- Exact value `T_{4,4}(8) = 36`. -/
theorem packingNumber_4_4_8_eq : packingNumber 4 4 8 = 36 :=
  le_antisymm packingNumber_4_4_8_le packingNumber_4_4_8_ge

/-- Exact value `T_{4,4}(9) = 69`. -/
theorem packingNumber_4_4_9_eq : packingNumber 4 4 9 = 69 :=
  le_antisymm packingNumber_4_4_9_le packingNumber_4_4_9_ge

/-- Combinatorial bounds `69 ≤ T_{4,4}(9) ≤ 72` (superseded by `packingNumber_4_4_9_eq`). -/
theorem packingNumber_4_4_9_bounds : 69 ≤ packingNumber 4 4 9 ∧ packingNumber 4 4 9 ≤ 72 :=
  ⟨packingNumber_4_4_9_ge, packingNumber_4_4_9_le.trans (by omega)⟩

end Papers.arxiv_2203_02283
