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
public import Papers.arxiv_2203_02283.MaximalMatricesA2
public import Papers.arxiv_2203_02283.MaximalMatricesA34

import Papers.arxiv_2203_02283.Coverings
import Papers.arxiv_2203_02283.CoveringsTablePackings

/-!
# Zarankiewicz Tables 2–4, Guy's Eight Corrections, and Section 5 Diagonal Bounds

This module formalizes the mathematical content of Sections 4 and 5 of Jeremy Tan, *An attack on
Zarankiewicz's problem through SAT solving* (`arXiv:2203.02283`), under standard Lean axioms:

1. **Non-bold empirical Roman upper bounds (`162` cells)**: all `79` non-bold cells of Table 2,
   `44` of Table 3, and `39` of Table 4 proved via `roman_upper_bound`.
2. **Bold Roman exact equalities (`414` cells)**: all `296` Roman-regime bold cells of Table 2,
   `74` of Table 3, and `44` of Table 4 proved via `roman_equality` / `roman_equality_imperfect`
   together with exact packing numbers from `Coverings` and `CoveringsTablePackings`.
3. **All 8 corrections to Guy's `z_2(m, n)` table (`main.tex:315, 338-339`)**: exact values
   `z_2(14, 24..28) = 78, 80, 82, 84, 86` and explicit witness lower bounds `z_2(15, 15) ≥ 61`,
   `z_2(15, 16) ≥ 64`, `z_2(15, 17) ≥ 67`.
4. **Section 5 diagonal lower bounds (`47` cells)** and exact projective-plane diagonal equalities
   `z_2(7, 7) = 21`, `z_2(13, 13) = 52`, `z_2(21, 21) = 105` via
   `isMaximal_of_balanced_argumentA_eq`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Fast Roman Checkers -/

/-- Pure integer-division form of `romanBound a a m n p`. -/
private def fastRomanBound (a m n p : ℕ) : ℕ :=
  ((a - 1) * m.choose a + (a - 1) * (p + 1).choose a * n) / p.choose (a - 1)

private lemma fastRomanBound_eq {a m n p : ℕ} (ha : 1 ≤ a) (hp : a - 1 ≤ p) :
    fastRomanBound a m n p = romanBound a a m n p :=
  (romanBound_eq_div ha ha hp).symm

/-- Decidable check that some `p ∈ [a - 1, m + a + 3]` witnesses `romanBound a a m n p = v`. -/
private def hasRomanUpper (a m n v : ℕ) : Bool :=
  (List.range' (a - 1) (m + 5)).any fun p ↦ fastRomanBound a m n p == v

private lemma zarankiewicz_le_of_hasRomanUpper {a m n v : ℕ} (ha : 1 ≤ a)
    (h : hasRomanUpper a m n v = true) : zarankiewiczMatrix a a m n ≤ v := by
  simp only [hasRomanUpper, List.any_eq_true, List.mem_range', beq_iff_eq] at h
  rcases h with ⟨p, ⟨i, _, rfl⟩, hval⟩
  rw [← hval, fastRomanBound_eq ha (Nat.le_add_right _ _)]
  exact roman_upper_bound ha ha (Nat.le_add_right _ _)

private lemma roman_eq_min {a m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m)
    (hn : (a - 1) * m.choose a - a * packingNumber a a m ≤ n) :
    zarankiewiczMatrix a a m n = min (fastRomanBound a m n a) (fastRomanBound a m n (a - 1)) := by
  have hub1 : zarankiewiczMatrix a a m n ≤ fastRomanBound a m n a := by
    rw [fastRomanBound_eq ha (Nat.sub_le a 1)]
    exact roman_upper_bound ha ha (Nat.sub_le a 1)
  have hub2 : zarankiewiczMatrix a a m n ≤ fastRomanBound a m n (a - 1) := by
    rw [fastRomanBound_eq ha (Nat.le_refl (a - 1))]
    exact roman_upper_bound ha ha (Nat.le_refl (a - 1))
  rcases roman_equality ha ham ha hn with h | h
  · rw [← fastRomanBound_eq ha (Nat.sub_le a 1)] at h
    omega
  · rw [← fastRomanBound_eq ha (Nat.le_refl (a - 1))] at h
    omega

private lemma roman_imperfect_eq_min {a m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m)
    (himp : (a + 1) * packingNumber a a m < (a - 1) * m.choose a)
    (hn : (a - 1) * m.choose a - a * packingNumber a a m - (a - 1) ≤ n) :
    zarankiewiczMatrix a a m n = min (fastRomanBound a m n a) (fastRomanBound a m n (a - 1)) := by
  have hub1 : zarankiewiczMatrix a a m n ≤ fastRomanBound a m n a := by
    rw [fastRomanBound_eq ha (Nat.sub_le a 1)]
    exact roman_upper_bound ha ha (Nat.sub_le a 1)
  have hub2 : zarankiewiczMatrix a a m n ≤ fastRomanBound a m n (a - 1) := by
    rw [fastRomanBound_eq ha (Nat.le_refl (a - 1))]
    exact roman_upper_bound ha ha (Nat.le_refl (a - 1))
  rcases roman_equality_imperfect ha ham ha himp hn with h | h
  · rw [← fastRomanBound_eq ha (Nat.sub_le a 1)] at h
    omega
  · rw [← fastRomanBound_eq ha (Nat.le_refl (a - 1))] at h
    omega

private def checkRomanBoldCell (a m n v t : ℕ) : Bool :=
  (a ≤ m) &&
  (min (fastRomanBound a m n a) (fastRomanBound a m n (a - 1)) == v) &&
  (((a - 1) * m.choose a - a * t ≤ n) ||
    (((a + 1) * t < (a - 1) * m.choose a) &&
     ((a - 1) * m.choose a - a * t - (a - 1) ≤ n)))

private lemma zarankiewicz_eq_of_checkRomanBoldCell {a m n v t : ℕ} (ha : 1 ≤ a)
    (hT : packingNumber a a m = t) (hchk : checkRomanBoldCell a m n v t = true) :
    zarankiewiczMatrix a a m n = v := by
  simp only [checkRomanBoldCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨ham, hmin⟩, hn | ⟨himp, hn⟩⟩
  · rw [roman_eq_min ha ham (hT ▸ hn), hmin]
  · rw [roman_imperfect_eq_min ha ham (hT ▸ himp) (hT ▸ hn), hmin]

private lemma all_roman_ub_of_check {a : ℕ} (ha : 1 ≤ a) (cells : List (ℕ × ℕ × ℕ))
    (hchk : cells.all (fun c ↦ hasRomanUpper a c.1 c.2.1 c.2.2) = true) :
    ∀ c ∈ cells, zarankiewiczMatrix a a c.1 c.2.1 ≤ c.2.2 := by
  intro c hc
  rw [List.all_eq_true] at hchk
  exact zarankiewicz_le_of_hasRomanUpper ha (hchk c hc)

private lemma all_roman_eq_of_check {a : ℕ} (ha : 1 ≤ a)
    (packings : List (ℕ × ℕ)) (hpack : ∀ p ∈ packings, packingNumber a a p.1 = p.2)
    (cells : List (ℕ × ℕ × ℕ))
    (hchk : cells.all (fun c ↦
      packings.any fun p ↦ (p.1 == c.1) && checkRomanBoldCell a c.1 c.2.1 c.2.2 p.2) = true) :
    ∀ c ∈ cells, zarankiewiczMatrix a a c.1 c.2.1 = c.2.2 := by
  intro c hc
  rw [List.all_eq_true] at hchk
  have hc' := hchk c hc
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc'
  rcases hc' with ⟨p, hp, hm, hcell⟩
  have hT : packingNumber a a c.1 = p.2 := hm ▸ hpack p hp
  exact zarankiewicz_eq_of_checkRomanBoldCell ha hT hcell

private lemma all_of_take_drop {α : Type*} (p : α → Bool) (xs : List α) (k : ℕ)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-! ### 2. Exact `T_{a,a}(m)` Lookup Tables -/


private def packingsT2 : List (ℕ × ℕ) :=
  [ (2, 0), (3, 1), (4, 1), (5, 2), (6, 4), (7, 7)
  , (8, 8), (9, 12), (10, 13), (11, 17), (12, 20), (13, 26)
  , (14, 28), (15, 35), (16, 37), (17, 44), (18, 48), (19, 57)
  , (20, 60), (21, 70), (22, 73), (23, 83), (24, 88) ]

private lemma packingNumber_T2_mem : ∀ p ∈ packingsT2, packingNumber 2 2 p.1 = p.2 := by
  rintro ⟨m, t⟩ hm
  simp only [packingsT2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact packingNumber_2_2_2_eq
  · exact packingNumber_2_2_3_eq
  · exact packingNumber_2_2_4_eq
  · exact packingNumber_2_2_5_eq
  · exact packingNumber_2_2_6_eq
  · exact packingNumber_2_2_7_eq
  · exact packingNumber_2_2_8_eq
  · exact packingNumber_2_2_9_eq
  · exact packingNumber_2_2_10_eq
  · exact packingNumber_2_2_11_eq
  · exact packingNumber_2_2_12_eq
  · exact packingNumber_2_2_13_eq
  · exact packingNumber_2_2_14_eq
  · exact packingNumber_2_2_15_eq
  · exact packingNumber_2_2_16_eq
  · exact packingNumber_2_2_17_eq
  · exact packingNumber_2_2_18_eq
  · exact packingNumber_2_2_19_eq
  · exact packingNumber_2_2_20_eq
  · exact packingNumber_2_2_21_eq
  · exact packingNumber_2_2_22_eq
  · exact packingNumber_2_2_23_eq
  · exact packingNumber_2_2_24_eq

private def packingsT3 : List (ℕ × ℕ) :=
  [ (3, 0), (4, 2), (5, 5), (6, 9), (7, 15), (8, 28)
  , (9, 40), (10, 60), (11, 80), (12, 108), (13, 143), (14, 182)
  , (15, 225), (16, 280) ]

private lemma packingNumber_T3_mem : ∀ p ∈ packingsT3, packingNumber 3 3 p.1 = p.2 := by
  rintro ⟨m, t⟩ hm
  simp only [packingsT3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact packingNumber_3_3_3_eq
  · exact packingNumber_3_3_4_eq
  · exact packingNumber_3_3_5_eq
  · exact packingNumber_3_3_6_eq
  · exact packingNumber_3_3_7_eq
  · exact packingNumber_3_3_8_eq
  · exact packingNumber_3_3_9_eq
  · exact packingNumber_3_3_10_eq
  · exact packingNumber_3_3_11_eq
  · exact packingNumber_3_3_12_eq
  · exact packingNumber_3_3_13_eq
  · exact packingNumber_3_3_14_eq
  · exact packingNumber_3_3_15_eq
  · exact packingNumber_3_3_16_eq

private def packingsT4 : List (ℕ × ℕ) :=
  [ (4, 0), (5, 3), (6, 7), (7, 21), (8, 36) ]

private lemma packingNumber_T4_mem : ∀ p ∈ packingsT4, packingNumber 4 4 p.1 = p.2 := by
  rintro ⟨m, t⟩ hm
  simp only [packingsT4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact packingNumber_4_4_4_eq
  · exact packingNumber_4_4_5_eq
  · exact packingNumber_4_4_6_eq
  · exact packingNumber_4_4_7_eq
  · exact packingNumber_4_4_8_eq


/-! ### 3. Tables 2–4 Roman Upper Bounds (`162` Non-Bold Cells) and Equalities (`414` Bold Cells) -/

/-- All 79 non-bold cells `(m, n, v)` of Table 2 (`z_2(m, n)`). -/
@[expose] def table2NonBoldCells : List (ℕ × ℕ × ℕ) :=
  [ (16, 33, 106), (16, 34, 108), (16, 35, 110), (17, 30, 105), (17, 31, 107), (17, 32, 109)
  , (17, 33, 111), (17, 34, 113), (17, 35, 115), (18, 28, 107), (18, 29, 109), (18, 30, 111)
  , (18, 31, 113), (18, 32, 115), (18, 33, 117), (18, 34, 119), (18, 35, 121), (19, 27, 110)
  , (19, 28, 112), (19, 29, 115), (19, 30, 117), (19, 31, 119), (19, 32, 121), (19, 33, 123)
  , (19, 34, 125), (19, 35, 127), (20, 27, 115), (20, 28, 117), (20, 29, 120), (20, 30, 122)
  , (20, 31, 125), (20, 32, 127), (20, 33, 129), (20, 34, 131), (20, 35, 133), (21, 25, 115)
  , (21, 26, 117), (21, 27, 120), (21, 28, 122), (21, 29, 125), (21, 30, 127), (21, 31, 130)
  , (21, 32, 132), (21, 33, 135), (21, 34, 137), (21, 35, 140), (22, 25, 120), (22, 26, 122)
  , (22, 27, 125), (22, 28, 127), (22, 29, 130), (22, 30, 132), (22, 31, 135), (22, 32, 137)
  , (22, 33, 140), (22, 34, 142), (22, 35, 145), (23, 25, 125), (23, 26, 128), (23, 27, 130)
  , (23, 28, 133), (23, 29, 135), (23, 30, 138), (23, 31, 140), (23, 32, 143), (23, 33, 145)
  , (23, 34, 148), (23, 35, 150), (24, 25, 130), (24, 26, 133), (24, 27, 136), (24, 28, 139)
  , (24, 29, 141), (24, 30, 144), (24, 31, 146), (24, 32, 149), (24, 33, 151), (24, 34, 154)
  , (24, 35, 156) ]

/-- All 79 non-bold cells in Table 2 satisfy `z_2(m, n) ≤ v` via `roman_upper_bound`. -/
theorem table2_nonbold_roman_upper_bounds :
    ∀ c ∈ table2NonBoldCells, zarankiewiczMatrix 2 2 c.1 c.2.1 ≤ c.2.2 :=
  all_roman_ub_of_check (by omega) table2NonBoldCells (by decide)

/-- All 44 non-bold cells `(m, n, v)` of Table 3 (`z_3(m, n)`). -/
@[expose] def table3NonBoldCells : List (ℕ × ℕ × ℕ) :=
  [ (9, 23, 104), (10, 21, 108), (10, 22, 112), (10, 23, 116), (11, 19, 109), (11, 20, 113)
  , (11, 21, 117), (11, 22, 121), (11, 23, 125), (12, 17, 108), (12, 18, 113), (12, 19, 118)
  , (12, 20, 122), (12, 21, 127), (12, 22, 132), (12, 23, 136), (13, 17, 117), (13, 18, 122)
  , (13, 19, 126), (13, 20, 131), (13, 21, 136), (13, 22, 140), (13, 23, 145), (14, 17, 125)
  , (14, 18, 130), (14, 19, 136), (14, 20, 141), (14, 21, 146), (14, 22, 151), (14, 23, 155)
  , (15, 17, 134), (15, 18, 139), (15, 19, 144), (15, 20, 150), (15, 21, 155), (15, 22, 160)
  , (15, 23, 166), (16, 17, 142), (16, 18, 148), (16, 19, 154), (16, 20, 160), (16, 21, 165)
  , (16, 22, 170), (16, 23, 176) ]

/-- All 44 non-bold cells in Table 3 satisfy `z_3(m, n) ≤ v` via `roman_upper_bound`. -/
theorem table3_nonbold_roman_upper_bounds :
    ∀ c ∈ table3NonBoldCells, zarankiewiczMatrix 3 3 c.1 c.2.1 ≤ c.2.2 :=
  all_roman_ub_of_check (by omega) table3NonBoldCells (by decide)

/-- All 39 non-bold cells `(m, n, v)` of Table 4 (`z_4(m, n)`). -/
@[expose] def table4NonBoldCells : List (ℕ × ℕ × ℕ) :=
  [ (8, 19, 106), (8, 20, 111), (8, 21, 115), (9, 17, 108), (9, 18, 113), (9, 19, 118)
  , (9, 20, 123), (9, 21, 129), (10, 15, 108), (10, 16, 114), (10, 17, 120), (10, 18, 126)
  , (10, 19, 131), (10, 20, 136), (10, 21, 141), (11, 14, 112), (11, 15, 118), (11, 16, 124)
  , (11, 17, 130), (11, 18, 136), (11, 19, 142), (11, 20, 148), (11, 21, 154), (12, 14, 121)
  , (12, 15, 127), (12, 16, 134), (12, 17, 141), (12, 18, 148), (12, 19, 154), (12, 20, 161)
  , (12, 21, 168), (13, 14, 130), (13, 15, 138), (13, 16, 145), (13, 17, 153), (13, 18, 159)
  , (13, 19, 166), (13, 20, 173), (13, 21, 180) ]

/-- All 39 non-bold cells in Table 4 satisfy `z_4(m, n) ≤ v` via `roman_upper_bound`. -/
theorem table4_nonbold_roman_upper_bounds :
    ∀ c ∈ table4NonBoldCells, zarankiewiczMatrix 4 4 c.1 c.2.1 ≤ c.2.2 :=
  all_roman_ub_of_check (by omega) table4NonBoldCells (by decide)

/-- All 296 Roman-regime bold exact cells `(m, n, v)` of Table 2. -/
@[expose] def table2BoldRomanCells : List (ℕ × ℕ × ℕ) :=
  [ (2, 2, 3), (2, 3, 4), (2, 4, 5), (2, 5, 6), (2, 6, 7), (2, 7, 8)
  , (2, 8, 9), (2, 9, 10), (2, 10, 11), (2, 11, 12), (2, 12, 13), (2, 13, 14)
  , (2, 14, 15), (2, 15, 16), (2, 16, 17), (2, 17, 18), (2, 18, 19), (2, 19, 20)
  , (2, 20, 21), (2, 21, 22), (2, 22, 23), (2, 23, 24), (2, 24, 25), (2, 25, 26)
  , (2, 26, 27), (2, 27, 28), (2, 28, 29), (2, 29, 30), (2, 30, 31), (2, 31, 32)
  , (2, 32, 33), (2, 33, 34), (2, 34, 35), (2, 35, 36), (3, 3, 6), (3, 4, 7)
  , (3, 5, 8), (3, 6, 9), (3, 7, 10), (3, 8, 11), (3, 9, 12), (3, 10, 13)
  , (3, 11, 14), (3, 12, 15), (3, 13, 16), (3, 14, 17), (3, 15, 18), (3, 16, 19)
  , (3, 17, 20), (3, 18, 21), (3, 19, 22), (3, 20, 23), (3, 21, 24), (3, 22, 25)
  , (3, 23, 26), (3, 24, 27), (3, 25, 28), (3, 26, 29), (3, 27, 30), (3, 28, 31)
  , (3, 29, 32), (3, 30, 33), (3, 31, 34), (3, 32, 35), (3, 33, 36), (3, 34, 37)
  , (3, 35, 38), (4, 4, 9), (4, 5, 10), (4, 6, 12), (4, 7, 13), (4, 8, 14)
  , (4, 9, 15), (4, 10, 16), (4, 11, 17), (4, 12, 18), (4, 13, 19), (4, 14, 20)
  , (4, 15, 21), (4, 16, 22), (4, 17, 23), (4, 18, 24), (4, 19, 25), (4, 20, 26)
  , (4, 21, 27), (4, 22, 28), (4, 23, 29), (4, 24, 30), (4, 25, 31), (4, 26, 32)
  , (4, 27, 33), (4, 28, 34), (4, 29, 35), (4, 30, 36), (4, 31, 37), (4, 32, 38)
  , (4, 33, 39), (4, 34, 40), (4, 35, 41), (5, 5, 12), (5, 6, 14), (5, 7, 15)
  , (5, 8, 17), (5, 9, 18), (5, 10, 20), (5, 11, 21), (5, 12, 22), (5, 13, 23)
  , (5, 14, 24), (5, 15, 25), (5, 16, 26), (5, 17, 27), (5, 18, 28), (5, 19, 29)
  , (5, 20, 30), (5, 21, 31), (5, 22, 32), (5, 23, 33), (5, 24, 34), (5, 25, 35)
  , (5, 26, 36), (5, 27, 37), (5, 28, 38), (5, 29, 39), (5, 30, 40), (5, 31, 41)
  , (5, 32, 42), (5, 33, 43), (5, 34, 44), (5, 35, 45), (6, 6, 16), (6, 7, 18)
  , (6, 8, 19), (6, 9, 21), (6, 10, 22), (6, 11, 24), (6, 12, 25), (6, 13, 27)
  , (6, 14, 28), (6, 15, 30), (6, 16, 31), (6, 17, 32), (6, 18, 33), (6, 19, 34)
  , (6, 20, 35), (6, 21, 36), (6, 22, 37), (6, 23, 38), (6, 24, 39), (6, 25, 40)
  , (6, 26, 41), (6, 27, 42), (6, 28, 43), (6, 29, 44), (6, 30, 45), (6, 31, 46)
  , (6, 32, 47), (6, 33, 48), (6, 34, 49), (6, 35, 50), (7, 7, 21), (7, 8, 22)
  , (7, 9, 24), (7, 10, 25), (7, 11, 27), (7, 12, 28), (7, 13, 30), (7, 14, 31)
  , (7, 15, 33), (7, 16, 34), (7, 17, 36), (7, 18, 37), (7, 19, 39), (7, 20, 40)
  , (7, 21, 42), (7, 22, 43), (7, 23, 44), (7, 24, 45), (7, 25, 46), (7, 26, 47)
  , (7, 27, 48), (7, 28, 49), (7, 29, 50), (7, 30, 51), (7, 31, 52), (7, 32, 53)
  , (7, 33, 54), (7, 34, 55), (7, 35, 56), (8, 11, 30), (8, 12, 32), (8, 13, 33)
  , (8, 14, 35), (8, 15, 36), (8, 16, 38), (8, 17, 39), (8, 18, 41), (8, 19, 42)
  , (8, 20, 44), (8, 21, 45), (8, 22, 47), (8, 23, 48), (8, 24, 50), (8, 25, 51)
  , (8, 26, 53), (8, 27, 54), (8, 28, 56), (8, 29, 57), (8, 30, 58), (8, 31, 59)
  , (8, 32, 60), (8, 33, 61), (8, 34, 62), (8, 35, 63), (9, 12, 36), (9, 13, 37)
  , (9, 14, 39), (9, 15, 40), (9, 16, 42), (9, 17, 43), (9, 18, 45), (9, 19, 46)
  , (9, 20, 48), (9, 21, 49), (9, 22, 51), (9, 23, 52), (9, 24, 54), (9, 25, 55)
  , (9, 26, 57), (9, 27, 58), (9, 28, 60), (9, 29, 61), (9, 30, 63), (9, 31, 64)
  , (9, 32, 66), (9, 33, 67), (9, 34, 69), (9, 35, 70), (10, 18, 49), (10, 19, 51)
  , (10, 20, 52), (10, 21, 54), (10, 22, 55), (10, 23, 57), (10, 24, 58), (10, 25, 60)
  , (10, 26, 61), (10, 27, 63), (10, 28, 64), (10, 29, 66), (10, 30, 67), (10, 31, 69)
  , (10, 32, 70), (10, 33, 72), (10, 34, 73), (10, 35, 75), (11, 20, 57), (11, 21, 59)
  , (11, 22, 60), (11, 23, 62), (11, 24, 63), (11, 25, 65), (11, 26, 66), (11, 27, 68)
  , (11, 28, 69), (11, 29, 71), (11, 30, 72), (11, 31, 74), (11, 32, 75), (11, 33, 77)
  , (11, 34, 78), (11, 35, 80), (12, 25, 70), (12, 26, 72), (12, 27, 73), (12, 28, 75)
  , (12, 29, 76), (12, 30, 78), (12, 31, 79), (12, 32, 81), (12, 33, 82), (12, 34, 84)
  , (12, 35, 85), (13, 26, 78), (13, 27, 79), (13, 28, 81), (13, 29, 82), (13, 30, 84)
  , (13, 31, 85), (13, 32, 87), (13, 33, 88), (13, 34, 90), (13, 35, 91), (14, 34, 96)
  , (14, 35, 98), (15, 35, 105) ]

/-- All 296 Roman-regime bold cells in Table 2 satisfy exact equality `z_2(m, n) = v`. -/
theorem table2_bold_roman_eq :
    ∀ c ∈ table2BoldRomanCells, zarankiewiczMatrix 2 2 c.1 c.2.1 = c.2.2 :=
  all_roman_eq_of_check (by omega) packingsT2 packingNumber_T2_mem table2BoldRomanCells
    (all_of_take_drop _ table2BoldRomanCells 100 (by decide)
      (all_of_take_drop _ (table2BoldRomanCells.drop 100) 100 (by decide) (by decide)))

/-- All 74 Roman-regime bold exact cells `(m, n, v)` of Table 3. -/
@[expose] def table3BoldRomanCells : List (ℕ × ℕ × ℕ) :=
  [ (3, 3, 8), (3, 4, 10), (3, 5, 12), (3, 6, 14), (3, 7, 16), (3, 8, 18)
  , (3, 9, 20), (3, 10, 22), (3, 11, 24), (3, 12, 26), (3, 13, 28), (3, 14, 30)
  , (3, 15, 32), (3, 16, 34), (3, 17, 36), (3, 18, 38), (3, 19, 40), (3, 20, 42)
  , (3, 21, 44), (3, 22, 46), (3, 23, 48), (4, 4, 13), (4, 5, 16), (4, 6, 18)
  , (4, 7, 21), (4, 8, 24), (4, 9, 26), (4, 10, 28), (4, 11, 30), (4, 12, 32)
  , (4, 13, 34), (4, 14, 36), (4, 15, 38), (4, 16, 40), (4, 17, 42), (4, 18, 44)
  , (4, 19, 46), (4, 20, 48), (4, 21, 50), (4, 22, 52), (4, 23, 54), (5, 5, 20)
  , (5, 6, 22), (5, 7, 25), (5, 8, 28), (5, 9, 30), (5, 10, 33), (5, 11, 36)
  , (5, 12, 38), (5, 13, 41), (5, 14, 44), (5, 15, 46), (5, 16, 49), (5, 17, 52)
  , (5, 18, 54), (5, 19, 57), (5, 20, 60), (5, 21, 62), (5, 22, 64), (5, 23, 66)
  , (6, 11, 42), (6, 12, 45), (6, 13, 48), (6, 14, 50), (6, 15, 53), (6, 16, 56)
  , (6, 17, 58), (6, 18, 61), (6, 19, 64), (6, 20, 66), (6, 21, 69), (6, 22, 72)
  , (6, 23, 74), (7, 23, 84) ]

/-- All 74 Roman-regime bold cells in Table 3 satisfy exact equality `z_3(m, n) = v`. -/
theorem table3_bold_roman_eq :
    ∀ c ∈ table3BoldRomanCells, zarankiewiczMatrix 3 3 c.1 c.2.1 = c.2.2 :=
  all_roman_eq_of_check (by omega) packingsT3 packingNumber_T3_mem table3BoldRomanCells (by decide)

/-- All 44 Roman-regime bold exact cells `(m, n, v)` of Table 4. -/
@[expose] def table4BoldRomanCells : List (ℕ × ℕ × ℕ) :=
  [ (4, 4, 15), (4, 5, 18), (4, 6, 21), (4, 7, 24), (4, 8, 27), (4, 9, 30)
  , (4, 10, 33), (4, 11, 36), (4, 12, 39), (4, 13, 42), (4, 14, 45), (4, 15, 48)
  , (4, 16, 51), (4, 17, 54), (4, 18, 57), (4, 19, 60), (4, 20, 63), (4, 21, 66)
  , (5, 5, 22), (5, 6, 26), (5, 7, 30), (5, 8, 33), (5, 9, 37), (5, 10, 41)
  , (5, 11, 45), (5, 12, 48), (5, 13, 52), (5, 14, 56), (5, 15, 60), (5, 16, 63)
  , (5, 17, 66), (5, 18, 69), (5, 19, 72), (5, 20, 75), (5, 21, 78), (6, 14, 63)
  , (6, 15, 67), (6, 16, 71), (6, 17, 75), (6, 18, 78), (6, 19, 82), (6, 20, 86)
  , (6, 21, 90), (7, 21, 105) ]

/-- All 44 Roman-regime bold cells in Table 4 satisfy exact equality `z_4(m, n) = v`. -/
theorem table4_bold_roman_eq :
    ∀ c ∈ table4BoldRomanCells, zarankiewiczMatrix 4 4 c.1 c.2.1 = c.2.2 :=
  all_roman_eq_of_check (by omega) packingsT4 packingNumber_T4_mem table4BoldRomanCells (by decide)


/-! ### 4. All Eight Corrections to Guy's Table (`main.tex:315, 338-339`) -/

/-- Base64 witness string for Guy correction `(2, 14, 24)` (`z = 78`). -/
@[expose] def guyB64M14N24 : String := "AXQQTQBAgQMJEwgghkCACISoKhABIEJiBAwHGAIU0JACNCAIYAmQAqFE"

/-- Explicit `(2, 2)`-admissible `14 × 24` matrix of weight `78`. -/
@[expose] def guyWitnessM14N24 : Matrix (Fin 14) (Fin 24) Bool :=
  decodeBase64Matrix 14 24 guyB64M14N24

/-- Exact Guy table correction: `z_2(14, 24) = 78` (Guy's table gave `77`). -/
theorem zarankiewicz_2_14_24_eq_78 : zarankiewiczMatrix 2 2 14 24 = 78 := by
  have hadm : IsAdmissible 2 2 guyWitnessM14N24 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 24)
      (s := guyB64M14N24) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 14) (n := 24) (w := 78)
    (rs := [6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5])
    (cs := [
      4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
      3]) (s := guyB64M14N24) (by decide)
  have hlb : 78 ≤ zarankiewiczMatrix 2 2 14 24 :=
    hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm
  have hub : zarankiewiczMatrix 2 2 14 24 ≤ 78 := by
    have hr := roman_upper_bound (a := 2) (b := 2) (m := 14)
      (n := 24) (p := 3) (by omega) (by omega) (by omega)
    rw [← fastRomanBound_eq (by omega) (by omega)] at hr
    exact le_trans hr (by decide)
  exact Nat.le_antisymm hub hlb

/-- Base64 witness string for Guy correction `(2, 14, 25)` (`z = 80`). -/
@[expose] def guyB64M14N25 : String :=
  "oEAkBwooCKIgEgMUQhEKkMgAVAJiiEgJAQBDSVgg" ++ "MAAATEYgEwAEUwCAAyg="

/-- Explicit `(2, 2)`-admissible `14 × 25` matrix of weight `80`. -/
@[expose] def guyWitnessM14N25 : Matrix (Fin 14) (Fin 25) Bool :=
  decodeBase64Matrix 14 25 guyB64M14N25

/-- Exact Guy table correction: `z_2(14, 25) = 80` (Guy's table gave `79`). -/
theorem zarankiewicz_2_14_25_eq_80 : zarankiewiczMatrix 2 2 14 25 = 80 := by
  have hadm : IsAdmissible 2 2 guyWitnessM14N25 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 25)
      (s := guyB64M14N25) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 14) (n := 25) (w := 80)
    (rs := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5])
    (cs := [
      4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
      2]) (s := guyB64M14N25) (by decide)
  have hlb : 80 ≤ zarankiewiczMatrix 2 2 14 25 :=
    hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm
  have hub : zarankiewiczMatrix 2 2 14 25 ≤ 80 := by
    have hr := roman_upper_bound (a := 2) (b := 2) (m := 14)
      (n := 25) (p := 3) (by omega) (by omega) (by omega)
    rw [← fastRomanBound_eq (by omega) (by omega)] at hr
    exact le_trans hr (by decide)
  exact Nat.le_antisymm hub hlb

/-- Base64 witness string for Guy correction `(2, 14, 26)` (`z = 82`). -/
@[expose] def guyB64M14N26 : String :=
  "AyCENQBCaAMgBDYAQmEDIBA2AAJhA6AQNgAIYQOA" ++ "EDYACGEDgBA2AAhhByAoAA=="

/-- Explicit `(2, 2)`-admissible `14 × 26` matrix of weight `82`. -/
@[expose] def guyWitnessM14N26 : Matrix (Fin 14) (Fin 26) Bool :=
  decodeBase64Matrix 14 26 guyB64M14N26

/-- Exact Guy table correction: `z_2(14, 26) = 82` (Guy's table gave `81`). -/
theorem zarankiewicz_2_14_26_eq_82 : zarankiewiczMatrix 2 2 14 26 = 82 := by
  have hadm : IsAdmissible 2 2 guyWitnessM14N26 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 26)
      (s := guyB64M14N26) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 14) (n := 26) (w := 82)
    (rs := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4])
    (cs := [
      4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
      3]) (s := guyB64M14N26) (by decide)
  have hlb : 82 ≤ zarankiewiczMatrix 2 2 14 26 :=
    hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm
  have hub : zarankiewiczMatrix 2 2 14 26 ≤ 82 := by
    have hr := roman_upper_bound (a := 2) (b := 2) (m := 14)
      (n := 26) (p := 3) (by omega) (by omega) (by omega)
    rw [← fastRomanBound_eq (by omega) (by omega)] at hr
    exact le_trans hr (by decide)
  exact Nat.le_antisymm hub hlb

/-- Base64 witness string for Guy correction `(2, 14, 27)` (`z = 84`). -/
@[expose] def guyB64M14N27 : String :=
  "gQQgjQigQgrCAALAESRgGAEFEEIKISBFAkoEBEGB" ++ "IRRwAAEGhOlIAAAKCQykARAB"

/-- Explicit `(2, 2)`-admissible `14 × 27` matrix of weight `84`. -/
@[expose] def guyWitnessM14N27 : Matrix (Fin 14) (Fin 27) Bool :=
  decodeBase64Matrix 14 27 guyB64M14N27

/-- Exact Guy table correction: `z_2(14, 27) = 84` (Guy's table gave `83`). -/
theorem zarankiewicz_2_14_27_eq_84 : zarankiewiczMatrix 2 2 14 27 = 84 := by
  have hadm : IsAdmissible 2 2 guyWitnessM14N27 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 27)
      (s := guyB64M14N27) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 14) (n := 27) (w := 84)
    (rs := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6])
    (cs := [
      4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
      3]) (s := guyB64M14N27) (by decide)
  have hlb : 84 ≤ zarankiewiczMatrix 2 2 14 27 :=
    hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm
  have hub : zarankiewiczMatrix 2 2 14 27 ≤ 84 := by
    have hr := roman_upper_bound (a := 2) (b := 2) (m := 14)
      (n := 27) (p := 3) (by omega) (by omega) (by omega)
    rw [← fastRomanBound_eq (by omega) (by omega)] at hr
    exact le_trans hr (by decide)
  exact Nat.le_antisymm hub hlb

/-- Base64 witness string for Guy correction `(2, 14, 28)` (`z = 86`). -/
@[expose] def guyB64M14N28 : String :=
  "MQcAEACCRcGAJBCAMBgSEMQgwAIiIoAKKCgEUEQK" ++ "QEgCUGAE4YBASCEBGEAxiBSBMA=="

/-- Explicit `(2, 2)`-admissible `14 × 28` matrix of weight `86`. -/
@[expose] def guyWitnessM14N28 : Matrix (Fin 14) (Fin 28) Bool :=
  decodeBase64Matrix 14 28 guyB64M14N28

/-- Exact Guy table correction: `z_2(14, 28) = 86` (Guy's table gave `85`). -/
theorem zarankiewicz_2_14_28_eq_86 : zarankiewiczMatrix 2 2 14 28 = 86 := by
  have hadm : IsAdmissible 2 2 guyWitnessM14N28 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 14) (n := 28)
      (s := guyB64M14N28) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 14) (n := 28) (w := 86)
    (rs := [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6])
    (cs := [
      4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
      2]) (s := guyB64M14N28) (by decide)
  have hlb : 86 ≤ zarankiewiczMatrix 2 2 14 28 :=
    hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm
  have hub : zarankiewiczMatrix 2 2 14 28 ≤ 86 := by
    have hr := roman_upper_bound (a := 2) (b := 2) (m := 14)
      (n := 28) (p := 3) (by omega) (by omega) (by omega)
    rw [← fastRomanBound_eq (by omega) (by omega)] at hr
    exact le_trans hr (by decide)
  exact Nat.le_antisymm hub hlb

/-- Base64 witness string for Guy correction `(2, 15, 16)` (`z ≥ 64`). -/
@[expose] def guyB64M15N16 : String := "PEDAQ0UEISIREYkIBgmiBFIgChKEsGAYEI4IJQPA"

/-- Explicit `(2, 2)`-admissible `15 × 16` matrix of weight `64`. -/
@[expose] def guyWitnessM15N16 : Matrix (Fin 15) (Fin 16) Bool :=
  decodeBase64Matrix 15 16 guyB64M15N16

/-- Base64 witness string for Guy correction `(2, 15, 17)` (`z ≥ 67`). -/
@[expose] def guyB64M15N17 : String := "PECAhxQRCBERESERgUECUQJSIBQkEMICwwjhCKHkAHA="

/-- Explicit `(2, 2)`-admissible `15 × 17` matrix of weight `67`. -/
@[expose] def guyWitnessM15N17 : Matrix (Fin 15) (Fin 17) Bool :=
  decodeBase64Matrix 15 17 guyB64M15N17

/-- Guy table correction `(2, 15, 15)`: `61 ≤ z_2(15, 15)` (strictly exceeding Guy's `60`). -/
theorem zarankiewicz_2_15_15_ge_61 : 61 ≤ zarankiewiczMatrix 2 2 15 15 :=
  mat_2_15_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_15_spec.1

/-- Guy table correction `(2, 15, 16)`: `64 ≤ z_2(15, 16)` (strictly exceeding Guy's `63`). -/
theorem zarankiewicz_2_15_16_ge_64 : 64 ≤ zarankiewiczMatrix 2 2 15 16 := by
  have hadm : IsAdmissible 2 2 guyWitnessM15N16 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 15) (n := 16)
      (s := guyB64M15N16) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 15) (n := 16) (w := 64)
    (rs := [5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3]) (s := guyB64M15N16) (by decide)
  exact hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm

/-- Guy table correction `(2, 15, 17)`: `67 ≤ z_2(15, 17)` (strictly exceeding Guy's `66`). -/
theorem zarankiewicz_2_15_17_ge_67 : 67 ≤ zarankiewiczMatrix 2 2 15 17 := by
  have hadm : IsAdmissible 2 2 guyWitnessM15N17 :=
    isAdmissible_decodeBase64_of_check (a := 2) (b := 2) (m := 15) (n := 17)
      (s := guyB64M15N17) (by decide)
  have hw := weight_and_sums_decodeBase64_of_check (m := 15) (n := 17) (w := 67)
    (rs := [5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4])
    (cs := [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]) (s := guyB64M15N17) (by decide)
  exact hw.1 ▸ onesCount_le_zarankiewiczMatrix hadm

/-! ### 5. Section 5 Diagonal Lower Bounds and Balanced Projective-Plane Equalities -/

/-- Section 5 diagonal lower bounds `(m, z_2(m))` (`2 ≤ m ≤ 24`). -/
@[expose] def section5A2DiagLowerBoundsList : List (ℕ × ℕ) :=
  [ (2, 3), (3, 6), (4, 9), (5, 12), (6, 16), (7, 21)
  , (8, 24), (9, 29), (10, 34), (11, 39), (12, 45), (13, 52)
  , (14, 56), (15, 61), (16, 67), (17, 74), (18, 81), (19, 88)
  , (20, 96), (21, 105), (22, 108), (23, 115), (24, 122) ]

/-- All Section 5 diagonal lower bounds for `z_2(m)` from Section 5 matrices. -/
theorem section5_a2_diag_lower_bounds :
    ∀ e ∈ section5A2DiagLowerBoundsList, e.2 ≤ zarankiewiczMatrix 2 2 e.1 e.1 := by
  rintro ⟨m, z⟩ hm
  simp only [section5A2DiagLowerBoundsList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mat_2_2_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_2_spec.1
  · exact mat_2_3_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_3_spec.1
  · exact mat_2_4_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_4_spec.1
  · exact mat_2_5_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_5_1_spec.1
  · exact mat_2_6_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_6_spec.1
  · exact mat_2_7_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_7_spec.1
  · exact mat_2_8_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_8_1_spec.1
  · exact mat_2_9_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_9_spec.1
  · exact mat_2_10_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_10_spec.1
  · exact mat_2_11_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_11_spec.1
  · exact mat_2_12_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_12_spec.1
  · exact mat_2_13_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_13_spec.1
  · exact mat_2_14_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_14_spec.1
  · exact mat_2_15_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_15_spec.1
  · exact mat_2_16_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_16_1_spec.1
  · exact mat_2_17_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_17_spec.1
  · exact mat_2_18_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_18_spec.1
  · exact mat_2_19_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_19_spec.1
  · exact mat_2_20_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_20_spec.1
  · exact mat_2_21_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_21_spec.1
  · exact mat_2_22_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_22_1_spec.1
  · exact mat_2_23_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_23_spec.1
  · exact mat_2_24_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_2_24_spec.1

/-- Section 5 diagonal lower bounds `(m, z_3(m))` (`3 ≤ m ≤ 16`). -/
@[expose] def section5A3DiagLowerBoundsList : List (ℕ × ℕ) :=
  [ (3, 8), (4, 13), (5, 20), (6, 26), (7, 33), (8, 42)
  , (9, 49), (10, 60), (11, 69), (12, 80), (13, 92), (14, 105)
  , (15, 120), (16, 128) ]

/-- All Section 5 diagonal lower bounds for `z_3(m)` from Section 5 matrices. -/
theorem section5_a3_diag_lower_bounds :
    ∀ e ∈ section5A3DiagLowerBoundsList, e.2 ≤ zarankiewiczMatrix 3 3 e.1 e.1 := by
  rintro ⟨m, z⟩ hm
  simp only [section5A3DiagLowerBoundsList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mat_3_3_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_3_spec.1
  · exact mat_3_4_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_4_spec.1
  · exact mat_3_5_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_5_spec.1
  · exact mat_3_6_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_6_spec.1
  · exact mat_3_7_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_7_spec.1
  · exact mat_3_8_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_8_spec.1
  · exact mat_3_9_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_9_1_spec.1
  · exact mat_3_10_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_10_spec.1
  · exact mat_3_11_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_11_spec.1
  · exact mat_3_12_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_12_1_spec.1
  · exact mat_3_13_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_13_spec.1
  · exact mat_3_14_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_14_spec.1
  · exact mat_3_15_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_15_spec.1
  · exact mat_3_16_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_3_16_spec.1

/-- Section 5 diagonal lower bounds `(m, z_4(m))` (`4 ≤ m ≤ 13`). -/
@[expose] def section5A4DiagLowerBoundsList : List (ℕ × ℕ) :=
  [ (4, 15), (5, 22), (6, 31), (7, 42), (8, 51), (9, 61)
  , (10, 74), (11, 86), (12, 100), (13, 117) ]

/-- All Section 5 diagonal lower bounds for `z_4(m)` from Section 5 matrices. -/
theorem section5_a4_diag_lower_bounds :
    ∀ e ∈ section5A4DiagLowerBoundsList, e.2 ≤ zarankiewiczMatrix 4 4 e.1 e.1 := by
  rintro ⟨m, z⟩ hm
  simp only [section5A4DiagLowerBoundsList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mat_4_4_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_4_spec.1
  · exact mat_4_5_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_5_spec.1
  · exact mat_4_6_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_6_spec.1
  · exact mat_4_7_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_7_spec.1
  · exact mat_4_8_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_8_spec.1
  · exact mat_4_9_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_9_1_spec.1
  · exact mat_4_10_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_10_spec.1
  · exact mat_4_11_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_11_1_spec.1
  · exact mat_4_12_1_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_12_1_spec.1
  · exact mat_4_13_spec.2.1 ▸ onesCount_le_zarankiewiczMatrix mat_4_13_spec.1

private lemma colSum_const_of_multiset_replicate {m d : ℕ}
    {A : Matrix (Fin m) (Fin m) Bool}
    (h : Multiset.ofList (List.ofFn (colSum A)) = Multiset.ofList (List.replicate m d)) :
    ∀ j : Fin m, colSum A j = d := by
  intro j
  have hj : colSum A j ∈ Multiset.ofList (List.ofFn (colSum A)) := by
    simp only [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨j, rfl⟩
  rw [h, Multiset.mem_coe] at hj
  exact List.eq_of_mem_replicate hj

private lemma isMaximal_of_regular_diag {m d : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) Bool} (hadm : IsAdmissible 2 2 A)
    (hcs : Multiset.ofList (List.ofFn (colSum A)) = Multiset.ofList (List.replicate m d))
    (heq : m * d.choose 2 = m.choose 2) : IsMaximal 2 2 A := by
  have hcol := colSum_const_of_multiset_replicate hcs
  refine isMaximal_of_balanced_argumentA_eq (by omega) hm (by omega) hadm
    (fun j₁ j₂ ↦ by rw [hcol j₁, hcol j₂]; omega) ?_
  simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simpa using heq

/-- Exact projective-plane maximality and Zarankiewicz value `z_2(7, 7) = 21` (`q = 2`). -/
theorem zarankiewicz_2_7_7_eq_21 : zarankiewiczMatrix 2 2 7 7 = 21 := by
  have hmax : IsMaximal 2 2 matA2M7 :=
    isMaximal_of_regular_diag (by omega) mat_2_7_spec.1 mat_2_7_spec.2.2.2.1 (by decide)
  rw [isMaximal_iff] at hmax
  exact hmax.2.symm.trans mat_2_7_spec.2.1

/-- Exact projective-plane maximality and Zarankiewicz value `z_2(13, 13) = 52` (`q = 3`). -/
theorem zarankiewicz_2_13_13_eq_52 : zarankiewiczMatrix 2 2 13 13 = 52 := by
  have hmax : IsMaximal 2 2 matA2M13 :=
    isMaximal_of_regular_diag (by omega) mat_2_13_spec.1 mat_2_13_spec.2.2.2.1 (by decide)
  rw [isMaximal_iff] at hmax
  exact hmax.2.symm.trans mat_2_13_spec.2.1

/-- Exact projective-plane maximality and Zarankiewicz value `z_2(21, 21) = 105` (`q = 4`). -/
theorem zarankiewicz_2_21_21_eq_105 : zarankiewiczMatrix 2 2 21 21 = 105 := by
  have hmax : IsMaximal 2 2 matA2M21 :=
    isMaximal_of_regular_diag (by omega) mat_2_21_spec.1 mat_2_21_spec.2.2.2.1 (by decide)
  rw [isMaximal_iff] at hmax
  exact hmax.2.symm.trans mat_2_21_spec.2.1

end Papers.arxiv_2203_02283
