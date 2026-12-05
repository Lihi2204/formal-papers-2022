module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Taherpour, Shaban Ghalandarzadeh,
   Parastoo Malakooti Rad, Parvin Safari, "On Radical of Intuitionistic Fuzzy Primary
   Submodule", arXiv:2207.09772 (v1), https://arxiv.org/abs/2207.09772, DOI:
   https://doi.org/10.1155/2022/1332239. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09772.LevelCutsAndMaps
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2207_09772.RadicalAndColon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Module Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes the three concrete module examples from `arXiv:2207.09772v1` (on `ZMod 4`,
`ℤ`, and `ZMod 12` as `ℤ`-modules), together with joint intended-domain non-vacuity witnesses for
the level-cut, support, and homomorphic image/preimage theorems.

## Main declarations

- `Papers.arxiv_2207_09772.exampleZMod4`,
  `Papers.arxiv_2207_09772.isIFSubmodule_exampleZMod4`,
  `Papers.arxiv_2207_09772.hasSupProperty_exampleZMod4`,
  `Papers.arxiv_2207_09772.ifRadical_exampleZMod4_mem`,
  `Papers.arxiv_2207_09772.ifRadical_exampleZMod4_nonMem`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_exampleZMod4`,
  `Papers.arxiv_2207_09772.exampleZMod4_proper_levelCut_isPrimary`.
- `Papers.arxiv_2207_09772.exampleInt6`,
  `Papers.arxiv_2207_09772.isIFSubmodule_exampleInt6`,
  `Papers.arxiv_2207_09772.ifSupportSubmodule_exampleInt6`,
  `Papers.arxiv_2207_09772.isPrimary_ifSupportSubmodule_exampleInt6`,
  `Papers.arxiv_2207_09772.ifRadical_exampleInt6_two`,
  `Papers.arxiv_2207_09772.not_isIFPrimarySubmodule_exampleInt6`.
- `Papers.arxiv_2207_09772.exampleZMod12`,
  `Papers.arxiv_2207_09772.isIFSubmodule_exampleZMod12`,
  `Papers.arxiv_2207_09772.ifColon_exampleZMod12_of_four_dvd`,
  `Papers.arxiv_2207_09772.ifColon_exampleZMod12_of_two_dvd_not_four_dvd`,
  `Papers.arxiv_2207_09772.ifColon_exampleZMod12_of_not_two_dvd`,
  `Papers.arxiv_2207_09772.ifRadical_exampleZMod12_mem`,
  `Papers.arxiv_2207_09772.ifRadical_exampleZMod12_nonMem`,
  `Papers.arxiv_2207_09772.isIFPrimarySubmodule_exampleZMod12`,
  `Papers.arxiv_2207_09772.zmod12ToZMod4`,
  `Papers.arxiv_2207_09772.zmod12ToZMod4_surjective`,
  `Papers.arxiv_2207_09772.isConstOnKer_zmod12ToZMod4_exampleZMod12`,
  `Papers.arxiv_2207_09772.ifImage_zmod12ToZMod4_exampleZMod12`.

## Source correspondence

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

- Example on `ℤ / 4ℤ` (L515-549): `exampleZMod4`, `isIFSubmodule_exampleZMod4`,
  `hasSupProperty_exampleZMod4`, `ifRadical_exampleZMod4_mem`, `ifRadical_exampleZMod4_nonMem`,
  `isIFPrimarySubmodule_exampleZMod4`, `exampleZMod4_proper_levelCut_isPrimary`.
- Remark and Example on `ℤ` (L636-657): `exampleInt6`, `isIFSubmodule_exampleInt6`,
  `ifSupportSubmodule_exampleInt6`, `isPrimary_ifSupportSubmodule_exampleInt6`,
  `ifRadical_exampleInt6_two`, `not_isIFPrimarySubmodule_exampleInt6`.
- Example on `ℤ / 12ℤ` (L734-814) and canonical surjection `ℤ / 12ℤ → ℤ / 4ℤ` (witnessing
  L419, L815, L828, L868): `exampleZMod12`, `isIFSubmodule_exampleZMod12`,
  `ifColon_exampleZMod12_of_four_dvd`, `ifColon_exampleZMod12_of_two_dvd_not_four_dvd`,
  `ifColon_exampleZMod12_of_not_two_dvd`, `ifRadical_exampleZMod12_mem`,
  `ifRadical_exampleZMod12_nonMem`, `isIFPrimarySubmodule_exampleZMod12`, `zmod12ToZMod4`,
  `zmod12ToZMod4_surjective`, `isConstOnKer_zmod12ToZMod4_exampleZMod12`,
  `ifImage_zmod12ToZMod4_exampleZMod12`.

## Formalization Notes

None (discrepancy counterexamples are collected in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### Auxiliary lemmas -/

private lemma hasSupProperty_of_finite_of_isFuzzy {X : Type*} [Finite X] {A : AIFS X}
    (hA : A.IsFuzzy) : HasSupProperty A := by
  rw [hasSupProperty_iff]
  intro Y hY
  classical
  have hfin : Y.Finite := Set.toFinite Y
  have hs : hfin.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := hY
    exact ⟨y, hfin.mem_toFinset.mpr hy⟩
  obtain ⟨y₀, hy₀s, hy₀max⟩ := Finset.exists_max_image hfin.toFinset A.mem hs
  have hy₀ : y₀ ∈ Y := hfin.mem_toFinset.mp hy₀s
  have hmax : ∀ y ∈ Y, A.mem y ≤ A.mem y₀ :=
    fun y hy ↦ hy₀max y (hfin.mem_toFinset.mpr hy)
  refine ⟨y₀, hy₀, ?_, ?_⟩
  · apply le_antisymm
    · refine csSup_le (hY.image A.mem) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hmax y hy
    · exact le_csSup ⟨1, by rintro _ ⟨y, -, rfl⟩; exact A.mem_le_one y⟩ ⟨y₀, hy₀, rfl⟩
  · apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact A.nonMem_nonneg y⟩ ⟨y₀, hy₀, rfl⟩
    · refine le_csInf (hY.image A.nonMem) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hA y
      have h2 := hA y₀
      linarith [hmax y hy]

private lemma zmod4_eq_zero_iff (z : ℤ) : (z : ZMod 4) = 0 ↔ (4 : ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z 4

private lemma two_dvd_iff_zmod4 (z : ℤ) :
    (2 : ℤ) ∣ z ↔ (z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Int.cast_mul, Int.cast_ofNat]
    have h : ∀ a : ZMod 4, (2 : ZMod 4) * a = 0 ∨ (2 : ZMod 4) * a = 2 := by decide
    exact h (k : ZMod 4)
  · rintro (h0 | h2)
    · exact dvd_trans (by decide : (2 : ℤ) ∣ 4) ((zmod4_eq_zero_iff z).mp h0)
    · have hsub : ((z - 2 : ℤ) : ZMod 4) = 0 := by
        rw [Int.cast_sub, Int.cast_ofNat, h2, sub_self]
      obtain ⟨k, hk⟩ := (zmod4_eq_zero_iff (z - 2)).mp hsub
      exact ⟨2 * k + 1, by omega⟩

private lemma not_two_dvd_iff_zmod4 (z : ℤ) :
    ¬ (2 : ℤ) ∣ z ↔ (z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3 := by
  rw [two_dvd_iff_zmod4]
  have h : ∀ a : ZMod 4, ¬ (a = 0 ∨ a = 2) ↔ a = 1 ∨ a = 3 := by decide
  exact h (z : ZMod 4)

private lemma zmod4_odd_pow {a : ZMod 4} (ha : a = 1 ∨ a = 3) (n : ℕ) :
    a ^ n = 1 ∨ a ^ n = 3 := by
  induction n with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rcases ha with rfl | rfl <;> rw [h] <;> decide

private lemma zmod4_odd_mul_self {a : ZMod 4} (ha : a = 1 ∨ a = 3) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

private def zmod4Score (x : ZMod 4) : ℕ :=
  if x = 0 then 2 else if x = 2 then 1 else 0

private lemma zmod4Score_add (x y : ZMod 4) :
    min (zmod4Score x) (zmod4Score y) ≤ zmod4Score (x + y) := by
  revert x y; decide

private lemma zmod4Score_mul (a x : ZMod 4) : zmod4Score x ≤ zmod4Score (a * x) := by
  revert a x; decide

private lemma zmod4Score_three_mul (x : ZMod 4) : zmod4Score (3 * x) = zmod4Score x := by
  revert x; decide

private lemma zmod4Score_two_mul_ge_one (x : ZMod 4) : 1 ≤ zmod4Score (2 * x) := by
  revert x; decide

/-! ### Example on `ZMod 4` -/

/-- The intuitionistic fuzzy subset of `ZMod 4` sending `0 ↦ (1, 0)`, `2 ↦ (1 / 2, 1 / 2)`,
and `1, 3 ↦ (0, 1)`. -/
noncomputable def exampleZMod4 : AIFS (ZMod 4) where
  mem x := if x = 0 then 1 else if x = 2 then (1 : ℝ) / 2 else 0
  nonMem x := if x = 0 then 0 else if x = 2 then (1 : ℝ) / 2 else 1
  mem_nonneg x := by split_ifs <;> norm_num
  nonMem_nonneg x := by split_ifs <;> norm_num
  mem_add_nonMem_le_one x := by split_ifs <;> norm_num

/-- Formula for the membership grade of `exampleZMod4`. -/
lemma exampleZMod4_mem (x : ZMod 4) :
    exampleZMod4.mem x = if x = 0 then 1 else if x = 2 then (1 : ℝ) / 2 else 0 := by
  rfl

/-- Formula for the non-membership grade of `exampleZMod4`. -/
lemma exampleZMod4_nonMem (x : ZMod 4) :
    exampleZMod4.nonMem x = if x = 0 then 0 else if x = 2 then (1 : ℝ) / 2 else 1 := by
  rfl

private lemma exampleZMod4_mem_eq_score (x : ZMod 4) :
    exampleZMod4.mem x = (zmod4Score x : ℝ) / 2 := by
  rw [exampleZMod4_mem, zmod4Score]
  split_ifs <;> norm_num

private lemma exampleZMod4_nonMem_eq_score (x : ZMod 4) :
    exampleZMod4.nonMem x = 1 - (zmod4Score x : ℝ) / 2 := by
  rw [exampleZMod4_nonMem, zmod4Score]
  split_ifs <;> norm_num

@[simp]
lemma exampleZMod4_mem_zero : exampleZMod4.mem 0 = 1 := by
  rw [exampleZMod4_mem_eq_score]; change ((2 : ℕ) : ℝ) / 2 = 1; norm_num

@[simp]
lemma exampleZMod4_mem_one : exampleZMod4.mem 1 = 0 := by
  rw [exampleZMod4_mem_eq_score]; change ((0 : ℕ) : ℝ) / 2 = 0; norm_num

@[simp]
lemma exampleZMod4_mem_two : exampleZMod4.mem 2 = 1 / 2 := by
  rw [exampleZMod4_mem_eq_score]; change ((1 : ℕ) : ℝ) / 2 = 1 / 2; norm_num

@[simp]
lemma exampleZMod4_mem_three : exampleZMod4.mem 3 = 0 := by
  rw [exampleZMod4_mem_eq_score]; change ((0 : ℕ) : ℝ) / 2 = 0; norm_num

@[simp]
lemma exampleZMod4_nonMem_zero : exampleZMod4.nonMem 0 = 0 := by
  rw [exampleZMod4_nonMem_eq_score]; change 1 - ((2 : ℕ) : ℝ) / 2 = 0; norm_num

@[simp]
lemma exampleZMod4_nonMem_one : exampleZMod4.nonMem 1 = 1 := by
  rw [exampleZMod4_nonMem_eq_score]; change 1 - ((0 : ℕ) : ℝ) / 2 = 1; norm_num

@[simp]
lemma exampleZMod4_nonMem_two : exampleZMod4.nonMem 2 = 1 / 2 := by
  rw [exampleZMod4_nonMem_eq_score]; change 1 - ((1 : ℕ) : ℝ) / 2 = 1 / 2; norm_num

@[simp]
lemma exampleZMod4_nonMem_three : exampleZMod4.nonMem 3 = 1 := by
  rw [exampleZMod4_nonMem_eq_score]; change 1 - ((0 : ℕ) : ℝ) / 2 = 1; norm_num

/-- `exampleZMod4` is an intuitionistic fuzzy `ℤ`-submodule of `ZMod 4`. -/
theorem isIFSubmodule_exampleZMod4 : IsIFSubmodule ℤ exampleZMod4 := by
  rw [isIFSubmodule_iff]
  refine ⟨exampleZMod4_mem_zero, exampleZMod4_nonMem_zero, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [exampleZMod4_mem_eq_score]
    have h := zmod4Score_add x y
    rcases le_total (zmod4Score x) (zmod4Score y) with hxy | hxy
    · rw [min_eq_left hxy] at h
      have h1 : (zmod4Score x : ℝ) ≤ (zmod4Score (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : (zmod4Score x : ℝ) / 2 ≤ (zmod4Score y : ℝ) / 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [inf_eq_left.mpr h2]; linarith
    · rw [min_eq_right hxy] at h
      have h1 : (zmod4Score y : ℝ) ≤ (zmod4Score (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : (zmod4Score y : ℝ) / 2 ≤ (zmod4Score x : ℝ) / 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [inf_eq_right.mpr h2]; linarith
  · intro x y
    simp only [exampleZMod4_nonMem_eq_score]
    have h := zmod4Score_add x y
    rcases le_total (zmod4Score x) (zmod4Score y) with hxy | hxy
    · rw [min_eq_left hxy] at h
      have h1 : (zmod4Score x : ℝ) ≤ (zmod4Score (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : 1 - (zmod4Score y : ℝ) / 2 ≤ 1 - (zmod4Score x : ℝ) / 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [sup_eq_left.mpr h2]; linarith
    · rw [min_eq_right hxy] at h
      have h1 : (zmod4Score y : ℝ) ≤ (zmod4Score (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : 1 - (zmod4Score x : ℝ) / 2 ≤ 1 - (zmod4Score y : ℝ) / 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [sup_eq_right.mpr h2]; linarith
  · intro r x
    rw [zsmul_eq_mul, exampleZMod4_mem_eq_score, exampleZMod4_mem_eq_score]
    have h : (zmod4Score x : ℝ) ≤ (zmod4Score ((r : ZMod 4) * x) : ℝ) :=
      Nat.cast_le.mpr (zmod4Score_mul (r : ZMod 4) x)
    linarith
  · intro r x
    rw [zsmul_eq_mul, exampleZMod4_nonMem_eq_score, exampleZMod4_nonMem_eq_score]
    have h : (zmod4Score x : ℝ) ≤ (zmod4Score ((r : ZMod 4) * x) : ℝ) :=
      Nat.cast_le.mpr (zmod4Score_mul (r : ZMod 4) x)
    linarith

/-- `exampleZMod4` satisfies the `sup` property. -/
theorem hasSupProperty_exampleZMod4 : HasSupProperty exampleZMod4 := by
  refine hasSupProperty_of_finite_of_isFuzzy ?_
  intro x
  rw [exampleZMod4_mem_eq_score, exampleZMod4_nonMem_eq_score]
  ring

/-- The membership grade of `ifRadical ℤ exampleZMod4` at `z : ℤ` is `1` if `2 ∣ z` and `0`
otherwise. -/
theorem ifRadical_exampleZMod4_mem (z : ℤ) :
    (ifRadical ℤ exampleZMod4).mem z = if (2 : ℤ) ∣ z then 1 else 0 := by
  split_ifs with h2
  · apply le_antisymm ((ifRadical ℤ exampleZMod4).mem_le_one z)
    rw [ifRadical_mem]
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ ⨅ m : ZMod 4, exampleZMod4.mem (z ^ n • m)) :=
      ⟨1, by
        rintro _ ⟨n, rfl⟩
        have hbdd_n : BddBelow (Set.range fun m : ZMod 4 ↦ exampleZMod4.mem (z ^ n • m)) :=
          ⟨0, by rintro _ ⟨m, rfl⟩; exact exampleZMod4.mem_nonneg _⟩
        exact (ciInf_le hbdd_n 0).trans (exampleZMod4.mem_le_one _)⟩
    refine (le_ciInf fun m ↦ ?_).trans (le_ciSup hbdd 2)
    obtain ⟨k, rfl⟩ := h2
    have h4 : (4 : ℤ) ∣ (2 * k) ^ 2 := ⟨k ^ 2, by ring⟩
    have hz0 : (((2 * k) ^ 2 : ℤ) : ZMod 4) = 0 := (zmod4_eq_zero_iff _).mpr h4
    rw [zsmul_eq_mul, hz0, zero_mul, exampleZMod4_mem_zero]
  · apply le_antisymm _ ((ifRadical ℤ exampleZMod4).mem_nonneg z)
    rw [ifRadical_mem]
    refine ciSup_le fun n ↦ ?_
    have hbdd : BddBelow (Set.range fun m : ZMod 4 ↦ exampleZMod4.mem (z ^ n • m)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact exampleZMod4.mem_nonneg _⟩
    refine (ciInf_le hbdd 1).trans ?_
    rw [zsmul_eq_mul, mul_one, Int.cast_pow]
    have hodd : (z : ZMod 4) ^ n = 1 ∨ (z : ZMod 4) ^ n = 3 :=
      zmod4_odd_pow ((not_two_dvd_iff_zmod4 z).mp h2) n
    rcases hodd with h | h <;> rw [h] <;> simp

/-- The non-membership grade of `ifRadical ℤ exampleZMod4` at `z : ℤ` is `0` if `2 ∣ z` and `1`
otherwise. -/
theorem ifRadical_exampleZMod4_nonMem (z : ℤ) :
    (ifRadical ℤ exampleZMod4).nonMem z = if (2 : ℤ) ∣ z then 0 else 1 := by
  split_ifs with h2
  · apply le_antisymm _ ((ifRadical ℤ exampleZMod4).nonMem_nonneg z)
    rw [ifRadical_nonMem]
    have hbdd :
        BddBelow (Set.range fun n : ℕ ↦ ⨆ m : ZMod 4, exampleZMod4.nonMem (z ^ n • m)) :=
      ⟨0, by
        rintro _ ⟨n, rfl⟩
        have hbdd_n : BddAbove (Set.range fun m : ZMod 4 ↦ exampleZMod4.nonMem (z ^ n • m)) :=
          ⟨1, by rintro _ ⟨m, rfl⟩; exact exampleZMod4.nonMem_le_one _⟩
        exact (exampleZMod4.nonMem_nonneg _).trans (le_ciSup hbdd_n 0)⟩
    refine (ciInf_le hbdd 2).trans (ciSup_le fun m ↦ ?_)
    obtain ⟨k, rfl⟩ := h2
    have h4 : (4 : ℤ) ∣ (2 * k) ^ 2 := ⟨k ^ 2, by ring⟩
    have hz0 : (((2 * k) ^ 2 : ℤ) : ZMod 4) = 0 := (zmod4_eq_zero_iff _).mpr h4
    rw [zsmul_eq_mul, hz0, zero_mul, exampleZMod4_nonMem_zero]
  · apply le_antisymm ((ifRadical ℤ exampleZMod4).nonMem_le_one z)
    rw [ifRadical_nonMem]
    refine le_ciInf fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun m : ZMod 4 ↦ exampleZMod4.nonMem (z ^ n • m)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact exampleZMod4.nonMem_le_one _⟩
    refine le_trans ?_ (le_ciSup hbdd 1)
    rw [zsmul_eq_mul, mul_one, Int.cast_pow]
    have hodd : (z : ZMod 4) ^ n = 1 ∨ (z : ZMod 4) ^ n = 3 :=
      zmod4_odd_pow ((not_two_dvd_iff_zmod4 z).mp h2) n
    rcases hodd with h | h <;> rw [h] <;> simp

/-- `exampleZMod4` is an intuitionistic fuzzy primary `ℤ`-submodule of `ZMod 4`. -/
theorem isIFPrimarySubmodule_exampleZMod4 : IsIFPrimarySubmodule ℤ exampleZMod4 := by
  rw [isIFPrimarySubmodule_iff]
  refine ⟨isIFSubmodule_exampleZMod4, fun z m ↦ ?_⟩
  by_cases h2 : (2 : ℤ) ∣ z
  · right
    rw [ifRadical_exampleZMod4_mem, ifRadical_exampleZMod4_nonMem,
      ite_eq_left h2, ite_eq_left h2]
    exact ⟨exampleZMod4.mem_le_one _, exampleZMod4.nonMem_nonneg _⟩
  · left
    rw [zsmul_eq_mul]
    rcases (not_two_dvd_iff_zmod4 z).mp h2 with h | h <;> rw [h]
    · simp
    · rw [exampleZMod4_mem_eq_score, exampleZMod4_mem_eq_score,
        exampleZMod4_nonMem_eq_score, exampleZMod4_nonMem_eq_score, zmod4Score_three_mul]
      exact ⟨rfl, rfl⟩

/-- Every proper `(α, β)`-level cut of `exampleZMod4` is a primary `ℤ`-submodule of `ZMod 4`. -/
theorem exampleZMod4_proper_levelCut_isPrimary {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hne : levelCutSubmodule ℤ exampleZMod4 isIFSubmodule_exampleZMod4 hα hβ ≠ ⊤) :
    (levelCutSubmodule ℤ exampleZMod4 isIFSubmodule_exampleZMod4 hα hβ).IsPrimary := by
  refine ⟨hne, fun {r x} hrx ↦ ?_⟩
  by_cases h2 : (2 : ℤ) ∣ r
  · right
    refine ⟨2, ?_⟩
    rw [← Submodule.mem_colon_iff_le, Submodule.mem_colon]
    intro p _
    obtain ⟨k, rfl⟩ := h2
    have h4 : (4 : ℤ) ∣ (2 * k) ^ 2 := ⟨k ^ 2, by ring⟩
    have hr0 : (((2 * k) ^ 2 : ℤ) : ZMod 4) = 0 := (zmod4_eq_zero_iff _).mpr h4
    have hp0 : (2 * k) ^ 2 • p = 0 := by rw [zsmul_eq_mul, hr0, zero_mul]
    rw [hp0]
    exact (levelCutSubmodule ℤ exampleZMod4 isIFSubmodule_exampleZMod4 hα hβ).zero_mem
  · left
    have hmul : r • (r • x) = x := by
      rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc,
        zmod4_odd_mul_self ((not_two_dvd_iff_zmod4 r).mp h2), one_mul]
    rw [← hmul]
    exact (levelCutSubmodule ℤ exampleZMod4 isIFSubmodule_exampleZMod4 hα hβ).smul_mem r hrx

/-! ### Example on `ℤ`: primary support without intuitionistic fuzzy primarity -/

/-- The intuitionistic fuzzy subset of `ℤ` assigning `(1, 0)` on `6ℤ`, `(3 / 10, 1 / 2)` on
`2ℤ \ 6ℤ`, and `(0, 1)` on `ℤ \ 2ℤ`. -/
noncomputable def exampleInt6 : AIFS ℤ where
  mem x := if (6 : ℤ) ∣ x then 1 else if (2 : ℤ) ∣ x then (3 : ℝ) / 10 else 0
  nonMem x := if (6 : ℤ) ∣ x then 0 else if (2 : ℤ) ∣ x then (1 : ℝ) / 2 else 1
  mem_nonneg x := by split_ifs <;> norm_num
  nonMem_nonneg x := by split_ifs <;> norm_num
  mem_add_nonMem_le_one x := by split_ifs <;> norm_num

/-- Formula for the membership grade of `exampleInt6`. -/
lemma exampleInt6_mem (x : ℤ) :
    exampleInt6.mem x = if (6 : ℤ) ∣ x then 1 else if (2 : ℤ) ∣ x then (3 : ℝ) / 10 else 0 := by
  rfl

/-- Formula for the non-membership grade of `exampleInt6`. -/
lemma exampleInt6_nonMem (x : ℤ) :
    exampleInt6.nonMem x = if (6 : ℤ) ∣ x then 0 else if (2 : ℤ) ∣ x then (1 : ℝ) / 2 else 1 := by
  rfl

/-- `exampleInt6` is an intuitionistic fuzzy `ℤ`-submodule of `ℤ`. -/
theorem isIFSubmodule_exampleInt6 : IsIFSubmodule ℤ exampleInt6 := by
  rw [isIFSubmodule_iff]
  have h26 : (2 : ℤ) ∣ 6 := by decide
  refine ⟨by simp [exampleInt6_mem], by simp [exampleInt6_nonMem], ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [exampleInt6_mem]
    by_cases hxy6 : (6 : ℤ) ∣ x + y
    · rw [ite_eq_left hxy6]
      split_ifs <;> norm_num
    · rw [ite_eq_right hxy6]
      by_cases hxy2 : (2 : ℤ) ∣ x + y
      · rw [ite_eq_left hxy2]
        by_cases hx6 : (6 : ℤ) ∣ x
        · by_cases hy6 : (6 : ℤ) ∣ y
          · exact absurd (dvd_add hx6 hy6) hxy6
          · rw [ite_eq_left hx6, ite_eq_right hy6]; split_ifs <;> norm_num
        · rw [ite_eq_right hx6]; split_ifs <;> norm_num
      · rw [ite_eq_right hxy2]
        by_cases hx2 : (2 : ℤ) ∣ x
        · by_cases hy2 : (2 : ℤ) ∣ y
          · exact absurd (dvd_add hx2 hy2) hxy2
          · have hy6 : ¬ (6 : ℤ) ∣ y := fun h ↦ hy2 (dvd_trans h26 h)
            rw [ite_eq_right hy6, ite_eq_right hy2]; split_ifs <;> norm_num
        · have hx6 : ¬ (6 : ℤ) ∣ x := fun h ↦ hx2 (dvd_trans h26 h)
          rw [ite_eq_right hx6, ite_eq_right hx2]; split_ifs <;> norm_num
  · intro x y
    simp only [exampleInt6_nonMem]
    by_cases hxy6 : (6 : ℤ) ∣ x + y
    · rw [ite_eq_left hxy6]; split_ifs <;> norm_num
    · rw [ite_eq_right hxy6]
      by_cases hxy2 : (2 : ℤ) ∣ x + y
      · rw [ite_eq_left hxy2]
        by_cases hx6 : (6 : ℤ) ∣ x
        · by_cases hy6 : (6 : ℤ) ∣ y
          · exact absurd (dvd_add hx6 hy6) hxy6
          · rw [ite_eq_left hx6, ite_eq_right hy6]; split_ifs <;> norm_num
        · rw [ite_eq_right hx6]; split_ifs <;> norm_num
      · rw [ite_eq_right hxy2]
        by_cases hx2 : (2 : ℤ) ∣ x
        · by_cases hy2 : (2 : ℤ) ∣ y
          · exact absurd (dvd_add hx2 hy2) hxy2
          · have hy6 : ¬ (6 : ℤ) ∣ y := fun h ↦ hy2 (dvd_trans h26 h)
            rw [ite_eq_right hy6, ite_eq_right hy2]; split_ifs <;> norm_num
        · have hx6 : ¬ (6 : ℤ) ∣ x := fun h ↦ hx2 (dvd_trans h26 h)
          rw [ite_eq_right hx6, ite_eq_right hx2]; split_ifs <;> norm_num
  · intro r x
    simp only [exampleInt6_mem, smul_eq_mul]
    by_cases hx6 : (6 : ℤ) ∣ x
    · rw [ite_eq_left hx6, ite_eq_left (dvd_mul_of_dvd_right hx6 r)]
    · rw [ite_eq_right hx6]
      by_cases hx2 : (2 : ℤ) ∣ x
      · rw [ite_eq_left hx2]
        by_cases hrx6 : (6 : ℤ) ∣ r * x
        · rw [ite_eq_left hrx6]; norm_num
        · rw [ite_eq_right hrx6, ite_eq_left (dvd_mul_of_dvd_right hx2 r)]
      · rw [ite_eq_right hx2]; split_ifs <;> norm_num
  · intro r x
    simp only [exampleInt6_nonMem, smul_eq_mul]
    by_cases hx6 : (6 : ℤ) ∣ x
    · rw [ite_eq_left hx6, ite_eq_left (dvd_mul_of_dvd_right hx6 r)]
    · rw [ite_eq_right hx6]
      by_cases hx2 : (2 : ℤ) ∣ x
      · rw [ite_eq_left hx2]
        by_cases hrx6 : (6 : ℤ) ∣ r * x
        · rw [ite_eq_left hrx6]; norm_num
        · rw [ite_eq_right hrx6, ite_eq_left (dvd_mul_of_dvd_right hx2 r)]
      · rw [ite_eq_right hx2]; split_ifs <;> norm_num

/-- The support submodule of `exampleInt6` is the principal ideal `2ℤ`. -/
theorem ifSupportSubmodule_exampleInt6 :
    ifSupportSubmodule ℤ exampleInt6 isIFSubmodule_exampleInt6 = Ideal.span {(2 : ℤ)} := by
  ext x
  rw [mem_ifSupportSubmodule, Ideal.mem_span_singleton, exampleInt6_mem, exampleInt6_nonMem]
  have h26 : (2 : ℤ) ∣ 6 := by decide
  split_ifs with hx6 hx2
  · exact ⟨fun _ ↦ dvd_trans h26 hx6, fun _ ↦ by norm_num⟩
  · exact ⟨fun _ ↦ hx2, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ absurd h.1 (by norm_num), fun h ↦ absurd h hx2⟩

private lemma two_dvd_mul_iff (r x : ℤ) : (2 : ℤ) ∣ r * x ↔ (2 : ℤ) ∣ r ∨ (2 : ℤ) ∣ x := by
  constructor
  · intro h
    simp only [Int.dvd_iff_emod_eq_zero] at h ⊢
    rw [Int.mul_emod] at h
    have hr := Int.emod_nonneg r (by norm_num : (2 : ℤ) ≠ 0)
    have hr' := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 2)
    have hx := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0)
    have hx' := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
    by_cases h1 : r % 2 = 0
    · left; exact h1
    · right
      have hr1 : r % 2 = 1 := by omega
      rw [hr1, one_mul, Int.emod_emod] at h
      exact h
  · rintro (hr | hx)
    · exact dvd_mul_of_dvd_left hr x
    · exact dvd_mul_of_dvd_right hx r

/-- The support submodule of `exampleInt6` is a primary `ℤ`-submodule of `ℤ`. -/
theorem isPrimary_ifSupportSubmodule_exampleInt6 :
    (ifSupportSubmodule ℤ exampleInt6 isIFSubmodule_exampleInt6).IsPrimary := by
  rw [ifSupportSubmodule_exampleInt6]
  refine ⟨?_, fun {r x} hrx ↦ ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at h1
    omega
  · rw [smul_eq_mul, Ideal.mem_span_singleton] at hrx
    rcases (two_dvd_mul_iff r x).mp hrx with hr | hx
    · right
      refine ⟨1, ?_⟩
      rw [← Submodule.mem_colon_iff_le, Submodule.mem_colon]
      intro p _
      rw [pow_one, smul_eq_mul, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left hr p
    · left
      rwa [Ideal.mem_span_singleton]

private lemma two_pow_mod_three_ne_zero (n : ℕ) : (2 : ℤ) ^ n % 3 ≠ 0 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod]
    have h0 := Int.emod_nonneg ((2 : ℤ) ^ k) (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos ((2 : ℤ) ^ k) (by norm_num : (0 : ℤ) < 3)
    omega

private lemma not_six_dvd_two_pow (n : ℕ) : ¬ (6 : ℤ) ∣ (2 : ℤ) ^ n := by
  intro h6
  have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ n := dvd_trans (by decide : (3 : ℤ) ∣ 6) h6
  exact two_pow_mod_three_ne_zero n (Int.emod_eq_zero_of_dvd h3)

/-- The radical of `exampleInt6` at `2 : ℤ` has membership grade `3 / 10` and non-membership grade
`1 / 2`. -/
theorem ifRadical_exampleInt6_two :
    (ifRadical ℤ exampleInt6).mem 2 = 3 / 10 ∧
    (ifRadical ℤ exampleInt6).nonMem 2 = 1 / 2 := by
  have hI : IsIFIdeal exampleInt6 := (isIFSubmodule_self_iff.mp isIFSubmodule_exampleInt6).2.2
  rw [ifRadical_self_mem_of_isIFIdeal hI 2, ifRadical_self_nonMem_of_isIFIdeal hI 2]
  constructor
  · apply le_antisymm
    · refine ciSup_le fun n ↦ ?_
      rw [exampleInt6_mem, ite_eq_right (not_six_dvd_two_pow n)]
      split_ifs <;> norm_num
    · have hbdd : BddAbove (Set.range fun n : ℕ ↦ exampleInt6.mem ((2 : ℤ) ^ n)) :=
        ⟨1, by rintro _ ⟨n, rfl⟩; exact exampleInt6.mem_le_one _⟩
      have h1 : exampleInt6.mem ((2 : ℤ) ^ 1) = 3 / 10 := by simp [exampleInt6_mem]
      rw [← h1]
      exact le_ciSup hbdd 1
  · apply le_antisymm
    · have hbdd : BddBelow (Set.range fun n : ℕ ↦ exampleInt6.nonMem ((2 : ℤ) ^ n)) :=
        ⟨0, by rintro _ ⟨n, rfl⟩; exact exampleInt6.nonMem_nonneg _⟩
      have h1 : exampleInt6.nonMem ((2 : ℤ) ^ 1) = 1 / 2 := by simp [exampleInt6_nonMem]
      rw [← h1]
      exact ciInf_le hbdd 1
    · refine le_ciInf fun n ↦ ?_
      rw [exampleInt6_nonMem, ite_eq_right (not_six_dvd_two_pow n)]
      split_ifs <;> norm_num

/-- `exampleInt6` is not an intuitionistic fuzzy primary submodule of `ℤ` (witnessed by `r = 2`,
`m = 3`). -/
theorem not_isIFPrimarySubmodule_exampleInt6 : ¬ IsIFPrimarySubmodule ℤ exampleInt6 := by
  intro hP
  have h23 := hP.primary_cond (2 : ℤ) (3 : ℤ)
  have hmul : (2 : ℤ) • (3 : ℤ) = 6 := by decide
  rw [hmul] at h23
  have hm6 : exampleInt6.mem 6 = 1 := by simp [exampleInt6_mem]
  have hm3 : exampleInt6.mem 3 = 0 := by simp [exampleInt6_mem]
  rcases h23 with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm6, hm3] at hm
    norm_num at hm
  · rw [hm6, ifRadical_exampleInt6_two.1] at hm
    norm_num at hm

/-! ### Example on `ZMod 12` and canonical surjection to `ZMod 4` -/

/-- The canonical `ℤ`-linear surjection `ZMod 12 →ₗ[ℤ] ZMod 4`. -/
def zmod12ToZMod4 : ZMod 12 →ₗ[ℤ] ZMod 4 :=
  (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)).toAddMonoidHom.toIntLinearMap

@[simp]
lemma zmod12ToZMod4_apply (x : ZMod 12) : zmod12ToZMod4 x = ZMod.cast x := by
  change (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)) x = ZMod.cast x
  exact ZMod.castHom_apply x

/-- `zmod12ToZMod4` is surjective. -/
theorem zmod12ToZMod4_surjective : Function.Surjective zmod12ToZMod4 := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (by decide : 4 ∣ 12) y
  exact ⟨x, by simpa [zmod12ToZMod4_apply, ZMod.castHom_apply] using hx⟩

private def zmod12Score (m : ZMod 12) : ℕ :=
  if m.val % 4 = 0 then 2 else if m.val % 2 = 0 then 1 else 0

private lemma zmod12Score_eq_zmod4Score_cast (m : ZMod 12) :
    zmod12Score m = zmod4Score (ZMod.cast m) := by
  revert m; decide

/-- The intuitionistic fuzzy subset of `ZMod 12` assigning `(1, 0)` on `{0, 4, 8}`,
`(1 / 2, 1 / 2)` on `{2, 6, 10}`, and `(0, 1)` on `{1, 3, 5, 7, 9, 11}`. -/
noncomputable def exampleZMod12 : AIFS (ZMod 12) where
  mem m := if m.val % 4 = 0 then 1 else if m.val % 2 = 0 then (1 : ℝ) / 2 else 0
  nonMem m := if m.val % 4 = 0 then 0 else if m.val % 2 = 0 then (1 : ℝ) / 2 else 1
  mem_nonneg m := by split_ifs <;> norm_num
  nonMem_nonneg m := by split_ifs <;> norm_num
  mem_add_nonMem_le_one m := by split_ifs <;> norm_num

/-- Formula for the membership grade of `exampleZMod12`. -/
lemma exampleZMod12_mem (m : ZMod 12) :
    exampleZMod12.mem m =
      if m.val % 4 = 0 then 1 else if m.val % 2 = 0 then (1 : ℝ) / 2 else 0 := by
  rfl

/-- Formula for the non-membership grade of `exampleZMod12`. -/
lemma exampleZMod12_nonMem (m : ZMod 12) :
    exampleZMod12.nonMem m =
      if m.val % 4 = 0 then 0 else if m.val % 2 = 0 then (1 : ℝ) / 2 else 1 := by
  rfl

private lemma exampleZMod12_mem_eq_score (m : ZMod 12) :
    exampleZMod12.mem m = (zmod12Score m : ℝ) / 2 := by
  rw [exampleZMod12_mem, zmod12Score]
  split_ifs <;> norm_num

private lemma exampleZMod12_nonMem_eq_score (m : ZMod 12) :
    exampleZMod12.nonMem m = 1 - (zmod12Score m : ℝ) / 2 := by
  rw [exampleZMod12_nonMem, zmod12Score]
  split_ifs <;> norm_num

/-- `exampleZMod12` equals the inverse image of `exampleZMod4` along `zmod12ToZMod4`. -/
theorem exampleZMod12_eq_ifPreimage :
    exampleZMod12 = ifPreimage zmod12ToZMod4 exampleZMod4 := by
  ext m
  · rw [exampleZMod12_mem_eq_score, ifPreimage_mem, zmod12ToZMod4_apply,
      exampleZMod4_mem_eq_score, zmod12Score_eq_zmod4Score_cast]
  · rw [exampleZMod12_nonMem_eq_score, ifPreimage_nonMem, zmod12ToZMod4_apply,
      exampleZMod4_nonMem_eq_score, zmod12Score_eq_zmod4Score_cast]

/-- `exampleZMod12` is an intuitionistic fuzzy `ℤ`-submodule of `ZMod 12`. -/
theorem isIFSubmodule_exampleZMod12 : IsIFSubmodule ℤ exampleZMod12 := by
  rw [exampleZMod12_eq_ifPreimage]
  exact isIFSubmodule_ifPreimage zmod12ToZMod4 isIFSubmodule_exampleZMod4

/-- For `4 ∣ z`, the residual colon ideal of `exampleZMod12` evaluates to `(1, 0)` at `z`. -/
theorem ifColon_exampleZMod12_of_four_dvd {z : ℤ} (h4 : (4 : ℤ) ∣ z) :
    (ifColon ℤ exampleZMod12).mem z = 1 ∧ (ifColon ℤ exampleZMod12).nonMem z = 0 := by
  have hz0 : (z : ZMod 4) = 0 := (zmod4_eq_zero_iff z).mpr h4
  have hval : ∀ m : ZMod 12,
      exampleZMod12.mem (z • m) = 1 ∧ exampleZMod12.nonMem (z • m) = 0 := by
    intro m
    rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem, ifPreimage_nonMem, map_smul,
      zsmul_eq_mul, hz0, zero_mul]
    exact ⟨exampleZMod4_mem_zero, exampleZMod4_nonMem_zero⟩
  constructor
  · apply le_antisymm ((ifColon ℤ exampleZMod12).mem_le_one z)
    rw [ifColon_mem]
    exact le_ciInf fun m ↦ (hval m).1.ge
  · apply le_antisymm _ ((ifColon ℤ exampleZMod12).nonMem_nonneg z)
    rw [ifColon_nonMem]
    exact ciSup_le fun m ↦ (hval m).2.le

/-- For `2 ∣ z` and `¬ 4 ∣ z`, the residual colon ideal of `exampleZMod12` evaluates to
`(1 / 2, 1 / 2)` at `z`. -/
theorem ifColon_exampleZMod12_of_two_dvd_not_four_dvd {z : ℤ} (h2 : (2 : ℤ) ∣ z)
    (h4 : ¬ (4 : ℤ) ∣ z) :
    (ifColon ℤ exampleZMod12).mem z = 1 / 2 ∧ (ifColon ℤ exampleZMod12).nonMem z = 1 / 2 := by
  have hz2 : (z : ZMod 4) = 2 := by
    rcases (two_dvd_iff_zmod4 z).mp h2 with h0 | h2'
    · exact absurd ((zmod4_eq_zero_iff z).mp h0) h4
    · exact h2'
  have hmap1 : zmod12ToZMod4 1 = 1 := by
    rw [zmod12ToZMod4_apply]
    decide
  have hat1 : exampleZMod12.mem (z • (1 : ZMod 12)) = 1 / 2 ∧
      exampleZMod12.nonMem (z • (1 : ZMod 12)) = 1 / 2 := by
    rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem, ifPreimage_nonMem, map_smul,
      hmap1, zsmul_eq_mul, hz2, mul_one]
    exact ⟨exampleZMod4_mem_two, exampleZMod4_nonMem_two⟩
  have hbound : ∀ m : ZMod 12,
      (1 : ℝ) / 2 ≤ exampleZMod12.mem (z • m) ∧ exampleZMod12.nonMem (z • m) ≤ 1 / 2 := by
    intro m
    rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem, ifPreimage_nonMem, map_smul,
      zsmul_eq_mul, hz2, exampleZMod4_mem_eq_score, exampleZMod4_nonMem_eq_score]
    have h1 : (1 : ℝ) ≤ (zmod4Score (2 * zmod12ToZMod4 m) : ℝ) := by
      exact_mod_cast zmod4Score_two_mul_ge_one (zmod12ToZMod4 m)
    constructor <;> linarith
  constructor
  · rw [ifColon_mem]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun m : ZMod 12 ↦ exampleZMod12.mem (z • m)) :=
        ⟨0, by rintro _ ⟨m, rfl⟩; exact exampleZMod12.mem_nonneg _⟩
      exact (ciInf_le hbdd 1).trans hat1.1.le
    · exact le_ciInf fun m ↦ (hbound m).1
  · rw [ifColon_nonMem]
    apply le_antisymm
    · exact ciSup_le fun m ↦ (hbound m).2
    · have hbdd : BddAbove (Set.range fun m : ZMod 12 ↦ exampleZMod12.nonMem (z • m)) :=
        ⟨1, by rintro _ ⟨m, rfl⟩; exact exampleZMod12.nonMem_le_one _⟩
      exact hat1.2.ge.trans (le_ciSup hbdd 1)

/-- For `¬ 2 ∣ z`, the residual colon ideal of `exampleZMod12` evaluates to `(0, 1)` at `z`. -/
theorem ifColon_exampleZMod12_of_not_two_dvd {z : ℤ} (h2 : ¬ (2 : ℤ) ∣ z) :
    (ifColon ℤ exampleZMod12).mem z = 0 ∧ (ifColon ℤ exampleZMod12).nonMem z = 1 := by
  have hmap1 : zmod12ToZMod4 1 = 1 := by
    rw [zmod12ToZMod4_apply]
    decide
  have hat1 : exampleZMod12.mem (z • (1 : ZMod 12)) = 0 ∧
      exampleZMod12.nonMem (z • (1 : ZMod 12)) = 1 := by
    rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem, ifPreimage_nonMem, map_smul,
      hmap1, zsmul_eq_mul, mul_one]
    rcases (not_two_dvd_iff_zmod4 z).mp h2 with h | h <;> rw [h] <;> simp
  constructor
  · apply le_antisymm _ ((ifColon ℤ exampleZMod12).mem_nonneg z)
    rw [ifColon_mem]
    have hbdd : BddBelow (Set.range fun m : ZMod 12 ↦ exampleZMod12.mem (z • m)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact exampleZMod12.mem_nonneg _⟩
    exact (ciInf_le hbdd 1).trans hat1.1.le
  · apply le_antisymm ((ifColon ℤ exampleZMod12).nonMem_le_one z)
    rw [ifColon_nonMem]
    have hbdd : BddAbove (Set.range fun m : ZMod 12 ↦ exampleZMod12.nonMem (z • m)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact exampleZMod12.nonMem_le_one _⟩
    exact hat1.2.ge.trans (le_ciSup hbdd 1)

private lemma ifRadical_exampleZMod12_eq :
    ifRadical ℤ exampleZMod12 = ifRadical ℤ exampleZMod4 := by
  rw [exampleZMod12_eq_ifPreimage]
  exact ifRadical_ifPreimage_of_surjective zmod12ToZMod4 zmod12ToZMod4_surjective
    isIFSubmodule_exampleZMod4

/-- The membership grade of `ifRadical ℤ exampleZMod12` at `z : ℤ` is `1` if `2 ∣ z` and `0`
otherwise. -/
theorem ifRadical_exampleZMod12_mem (z : ℤ) :
    (ifRadical ℤ exampleZMod12).mem z = if (2 : ℤ) ∣ z then 1 else 0 := by
  rw [ifRadical_exampleZMod12_eq, ifRadical_exampleZMod4_mem]

/-- The non-membership grade of `ifRadical ℤ exampleZMod12` at `z : ℤ` is `0` if `2 ∣ z` and `1`
otherwise. -/
theorem ifRadical_exampleZMod12_nonMem (z : ℤ) :
    (ifRadical ℤ exampleZMod12).nonMem z = if (2 : ℤ) ∣ z then 0 else 1 := by
  rw [ifRadical_exampleZMod12_eq, ifRadical_exampleZMod4_nonMem]

/-- `exampleZMod12` is an intuitionistic fuzzy primary `ℤ`-submodule of `ZMod 12`. -/
theorem isIFPrimarySubmodule_exampleZMod12 : IsIFPrimarySubmodule ℤ exampleZMod12 := by
  rw [isIFPrimarySubmodule_iff]
  refine ⟨isIFSubmodule_exampleZMod12, fun z m ↦ ?_⟩
  rw [ifRadical_exampleZMod12_eq, exampleZMod12_eq_ifPreimage]
  simp only [ifPreimage_mem, ifPreimage_nonMem, map_smul]
  exact isIFPrimarySubmodule_exampleZMod4.primary_cond z (zmod12ToZMod4 m)

/-- `exampleZMod12` is constant on the kernel of `zmod12ToZMod4`. -/
theorem isConstOnKer_zmod12ToZMod4_exampleZMod12 :
    IsConstOnKer zmod12ToZMod4 exampleZMod12 := by
  rw [isConstOnKer_iff_eq_one_zero isIFSubmodule_exampleZMod12]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem, ifPreimage_nonMem, hx]
  exact ⟨exampleZMod4_mem_zero, exampleZMod4_nonMem_zero⟩

/-- The homomorphic image of `exampleZMod12` under `zmod12ToZMod4` is `exampleZMod4`. -/
theorem ifImage_zmod12ToZMod4_exampleZMod12 :
    ifImage zmod12ToZMod4 exampleZMod12 = exampleZMod4 := by
  ext y
  · obtain ⟨x, rfl⟩ := zmod12ToZMod4_surjective y
    have h := (isConstOnKer_zmod12ToZMod4_exampleZMod12.ifImage_apply
      isIFSubmodule_exampleZMod12 x).1
    exact h.trans (by rw [exampleZMod12_eq_ifPreimage, ifPreimage_mem])
  · obtain ⟨x, rfl⟩ := zmod12ToZMod4_surjective y
    have h := (isConstOnKer_zmod12ToZMod4_exampleZMod12.ifImage_apply
      isIFSubmodule_exampleZMod12 x).2
    exact h.trans (by rw [exampleZMod12_eq_ifPreimage, ifPreimage_nonMem])

end Papers.arxiv_2207_09772

end
