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

public import Papers.arxiv_2207_09772.Examples
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Verified Source Discrepancies

This module provides compiling counterexamples on genuine canonical carriers (`ZMod 4`, `ℤ`, and
`ZMod 2 × (ℕ →₀ ℤ)` over `ℤ`) witnessing five statement discrepancies in `arXiv:2207.09772v1`.

## Main declarations

- `Papers.arxiv_2207_09772.counterexampleStrictCutAIFS`,
  `Papers.arxiv_2207_09772.isIFSubmodule_counterexampleStrictCutAIFS`,
  `Papers.arxiv_2207_09772.counterexample_strictLevelCut_radical`.
- `Papers.arxiv_2207_09772.counterexample_charAIFS_top_not_isPrimary`.
- `Papers.arxiv_2207_09772.counterexample_levelCut_zero_one_not_isPrimary`.
- `Papers.arxiv_2207_09772.exampleZMod4Pos`,
  `Papers.arxiv_2207_09772.isIFSubmodule_exampleZMod4Pos`,
  `Papers.arxiv_2207_09772.counterexample_support_top_not_isPrimary`.
- `Papers.arxiv_2207_09772.constHalfInt`,
  `Papers.arxiv_2207_09772.counterexample_ifi_half_not_ifSubmodule`.

## Source correspondence & Source discrepancies

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

1. **Remark after Proposition 2.11 (, L343)**: strict `(α, β)`-level cut equality
   without the `sup` property fails in the reverse inclusion on infinite modules
   (`counterexample_strictLevelCut_radical`).
2. **Proposition 3.10 (L551)**: `charAIFS ⊤` is intuitionistic fuzzy primary while `⊤` is not a
   proper primary submodule (`counterexample_charAIFS_top_not_isPrimary`).
3. **Proposition 3.11 (L591)**: the `(0, 1)`-level cut of a non-constant intuitionistic fuzzy
   primary submodule with the `sup` property equals `⊤`
   (`counterexample_levelCut_zero_one_not_isPrimary`).
4. **Proposition 3.14 (L628)**: the support submodule of a non-constant intuitionistic fuzzy
   primary submodule can equal `⊤` (`counterexample_support_top_not_isPrimary`).
5. **Theorem 3.18 (L703)**: an intuitionistic fuzzy weakly primary ideal with the `sup` property
   need not have grade `(1, 0)` at `0` (`counterexample_ifi_half_not_ifSubmodule`).
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### 1. Strict level cut radical counterexample on `ZMod 2 × (ℕ →₀ ℤ)` -/

private noncomputable def strictCutMemAux (p : ZMod 2 × (ℕ →₀ ℤ)) : ℝ :=
  if p.1 = 0 then
    if hb : p.2 = 0 then 1
    else 1 / 2 + 1 / (2 * ((p.2.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) + 2))
  else 1 / 2

private lemma half_le_strictCutMemAux (p : ZMod 2 × (ℕ →₀ ℤ)) :
    (1 : ℝ) / 2 ≤ strictCutMemAux p := by
  unfold strictCutMemAux
  split_ifs with ha hb
  · norm_num
  · have hpos : (0 : ℝ) <
        1 / (2 * ((p.2.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) + 2)) := by
      positivity
    linarith
  · exact le_refl _

private lemma strictCutMemAux_le_one (p : ZMod 2 × (ℕ →₀ ℤ)) :
    strictCutMemAux p ≤ 1 := by
  unfold strictCutMemAux
  split_ifs with ha hb
  · exact le_refl _
  · have hge : (4 : ℝ) ≤
        2 * ((p.2.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) + 2) := by
      have hk : (0 : ℝ) ≤ (p.2.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hdiv :
        1 / (2 * ((p.2.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) + 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hge
    linarith
  · norm_num

private lemma strictCutFormula_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (1 : ℝ) / 2 + 1 / (2 * ((k₂ : ℝ) + 2)) ≤ 1 / 2 + 1 / (2 * ((k₁ : ℝ) + 2)) := by
  have hpos : (0 : ℝ) < 2 * ((k₁ : ℝ) + 2) := by positivity
  have hle : 2 * ((k₁ : ℝ) + 2) ≤ 2 * ((k₂ : ℝ) + 2) := by
    have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h
    linarith
  have hdiv : 1 / (2 * ((k₂ : ℝ) + 2)) ≤ 1 / (2 * ((k₁ : ℝ) + 2)) :=
    one_div_le_one_div_of_le hpos hle
  linarith

/-- The intuitionistic fuzzy subset of `ZMod 2 × (ℕ →₀ ℤ)` sending `(0, 0)` to `(1, 0)`,
`(0, b)` with `b ≠ 0` to `(1 / 2 + 1 / (2 * (max(supp b) + 2)), 1 - μ)`, and `(a, b)` with
`a ≠ 0` to `(1 / 2, 1 / 2)`. -/
noncomputable def counterexampleStrictCutAIFS : AIFS (ZMod 2 × (ℕ →₀ ℤ)) where
  mem := strictCutMemAux
  nonMem p := 1 - strictCutMemAux p
  mem_nonneg p := by linarith [half_le_strictCutMemAux p]
  nonMem_nonneg p := by linarith [strictCutMemAux_le_one p]
  mem_add_nonMem_le_one p := by linarith

@[simp]
lemma counterexampleStrictCutAIFS_mem_zero :
    counterexampleStrictCutAIFS.mem 0 = 1 := by
  change strictCutMemAux (0, 0) = 1
  simp [strictCutMemAux]

@[simp]
lemma counterexampleStrictCutAIFS_nonMem (p : ZMod 2 × (ℕ →₀ ℤ)) :
    counterexampleStrictCutAIFS.nonMem p = 1 - counterexampleStrictCutAIFS.mem p := by
  rfl

/-- Membership grade of `counterexampleStrictCutAIFS` at `(0, b)` for `b ≠ 0`. -/
lemma counterexampleStrictCutAIFS_mem_zero_ne {b : ℕ →₀ ℤ} (hb : b ≠ 0) :
    counterexampleStrictCutAIFS.mem (0, b) =
      1 / 2 + 1 / (2 * ((b.support.max' (Finsupp.support_nonempty_iff.mpr hb) : ℝ) + 2)) := by
  change strictCutMemAux (0, b) = _
  simp [strictCutMemAux, hb]

/-- Membership grade of `counterexampleStrictCutAIFS` at `(a, b)` for `a ≠ 0`. -/
lemma counterexampleStrictCutAIFS_mem_fst_ne {a : ZMod 2} (ha : a ≠ 0) (b : ℕ →₀ ℤ) :
    counterexampleStrictCutAIFS.mem (a, b) = 1 / 2 := by
  change strictCutMemAux (a, b) = _
  simp [strictCutMemAux, ha]

private lemma strictCutMemAux_add (x y : ZMod 2 × (ℕ →₀ ℤ)) :
    strictCutMemAux x ⊓ strictCutMemAux y ≤ strictCutMemAux (x + y) := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    by_cases ha₂ : a₂ = 0
    · subst ha₂
      by_cases h12 : b₁ + b₂ = 0
      · have hxy : ((0 : ZMod 2), b₁) + ((0 : ZMod 2), b₂) = (0, 0) := by
          ext <;> simp [h12]
        rw [hxy]
        have h1 : strictCutMemAux (0, 0) = 1 := by simp [strictCutMemAux]
        rw [h1]
        exact inf_le_left.trans (strictCutMemAux_le_one _)
      · by_cases hb₁ : b₁ = 0
        · subst hb₁
          have hsum : ((0 : ZMod 2), (0 : ℕ →₀ ℤ)) + ((0 : ZMod 2), b₂) = (0, b₂) := by
            ext <;> simp
          rw [hsum]
          exact inf_le_right
        · by_cases hb₂ : b₂ = 0
          · subst hb₂
            have hsum : ((0 : ZMod 2), b₁) + ((0 : ZMod 2), (0 : ℕ →₀ ℤ)) = (0, b₁) := by
              ext <;> simp
            rw [hsum]
            exact inf_le_left
          · have hmem :
                (b₁ + b₂).support.max' (Finsupp.support_nonempty_iff.mpr h12) ∈
                  b₁.support ∪ b₂.support :=
              Finsupp.support_add (Finset.max'_mem _ _)
            rw [Finset.mem_union] at hmem
            have hsum_eq : ((0 : ZMod 2), b₁) + ((0 : ZMod 2), b₂) = (0, b₁ + b₂) := by
              ext <;> simp
            rw [hsum_eq]
            simp only [strictCutMemAux, ↓reduceIte, hb₁, hb₂, h12, ↓reduceDIte]
            rcases hmem with h | h
            · exact inf_le_left.trans (strictCutFormula_anti (Finset.le_max' b₁.support _ h))
            · exact inf_le_right.trans (strictCutFormula_anti (Finset.le_max' b₂.support _ h))
    · have hy : strictCutMemAux (a₂, b₂) = 1 / 2 := by simp [strictCutMemAux, ha₂]
      exact inf_le_right.trans (by rw [hy]; exact half_le_strictCutMemAux _)
  · have hx : strictCutMemAux (a₁, b₁) = 1 / 2 := by simp [strictCutMemAux, ha₁]
    exact inf_le_left.trans (by rw [hx]; exact half_le_strictCutMemAux _)

private lemma strictCutMemAux_smul (r : ℤ) (x : ZMod 2 × (ℕ →₀ ℤ)) :
    strictCutMemAux x ≤ strictCutMemAux (r • x) := by
  rcases x with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    have hsmul : r • ((0 : ZMod 2), b) = (0, r • b) := by
      rw [Prod.smul_mk, smul_zero]
    rw [hsmul]
    by_cases hrb : r • b = 0
    · rw [hrb]
      have h1 : strictCutMemAux (0, 0) = 1 := by simp [strictCutMemAux]
      rw [h1]
      exact strictCutMemAux_le_one _
    · have hb : b ≠ 0 := by
        intro h0
        exact hrb (by rw [h0, smul_zero])
      have hmem :
          (r • b).support.max' (Finsupp.support_nonempty_iff.mpr hrb) ∈ b.support :=
        Finsupp.support_smul (Finset.max'_mem _ _)
      simp only [strictCutMemAux, ↓reduceIte, hb, hrb, ↓reduceDIte]
      exact strictCutFormula_anti (Finset.le_max' b.support _ hmem)
  · have hx : strictCutMemAux (a, b) = 1 / 2 := by simp [strictCutMemAux, ha]
    rw [hx]
    exact half_le_strictCutMemAux _

/-- `counterexampleStrictCutAIFS` is an intuitionistic fuzzy `ℤ`-submodule of
`ZMod 2 × (ℕ →₀ ℤ)`. -/
theorem isIFSubmodule_counterexampleStrictCutAIFS :
    IsIFSubmodule ℤ counterexampleStrictCutAIFS := by
  rw [isIFSubmodule_iff]
  refine ⟨counterexampleStrictCutAIFS_mem_zero, by simp, strictCutMemAux_add, ?_,
    strictCutMemAux_smul, ?_⟩
  · intro x y
    simp only [counterexampleStrictCutAIFS_nonMem]
    have hadd : counterexampleStrictCutAIFS.mem x ⊓ counterexampleStrictCutAIFS.mem y ≤
        counterexampleStrictCutAIFS.mem (x + y) := strictCutMemAux_add x y
    rcases le_total (counterexampleStrictCutAIFS.mem x) (counterexampleStrictCutAIFS.mem y) with
      h | h
    · rw [inf_eq_left.mpr h] at hadd
      rw [sup_eq_left.mpr (by linarith)]
      linarith
    · rw [inf_eq_right.mpr h] at hadd
      rw [sup_eq_right.mpr (by linarith)]
      linarith
  · intro r x
    simp only [counterexampleStrictCutAIFS_nonMem]
    have hsmul : counterexampleStrictCutAIFS.mem x ≤
        counterexampleStrictCutAIFS.mem (r • x) := strictCutMemAux_smul r x
    linarith

/-- For `(α, β) = (1 / 2, 1 / 2)` (lying in the value ranges of `counterexampleStrictCutAIFS`),
`2 : ℤ` belongs to the radical of the strict `(1 / 2, 1 / 2)`-level cut submodule of
`counterexampleStrictCutAIFS`, yet `2` does not belong to the strict `(1 / 2, 1 / 2)`-level cut
of `ifRadical ℤ counterexampleStrictCutAIFS`. -/
theorem counterexample_strictLevelCut_radical :
    (1 / 2 : ℝ) ∈ Set.range counterexampleStrictCutAIFS.mem ∧
    (1 / 2 : ℝ) ∈ Set.range counterexampleStrictCutAIFS.nonMem ∧
    (2 : ℤ) ∈ ((strictLevelCutSubmodule ℤ counterexampleStrictCutAIFS
        isIFSubmodule_counterexampleStrictCutAIFS
        one_half_lt_one (half_pos zero_lt_one)).colon Set.univ).radical ∧
    (2 : ℤ) ∉ strictLevelCutSet (ifRadical ℤ counterexampleStrictCutAIFS) (1 / 2) (1 / 2) := by
  refine ⟨⟨((1 : ZMod 2), 0), ?_⟩, ⟨((1 : ZMod 2), 0), ?_⟩, ?_, ?_⟩
  · exact counterexampleStrictCutAIFS_mem_fst_ne (by decide) 0
  · rw [counterexampleStrictCutAIFS_nonMem, counterexampleStrictCutAIFS_mem_fst_ne (by decide) 0]
    norm_num
  · rw [Ideal.mem_radical_iff]
    refine ⟨1, ?_⟩
    rw [pow_one, Submodule.mem_colon]
    rintro ⟨a, b⟩ _
    rw [mem_strictLevelCutSubmodule]
    have h2a : (2 : ℤ) • a = 0 := by
      rw [zsmul_eq_mul]
      have h20 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    have hprod : (2 : ℤ) • (a, b) = (0, (2 : ℤ) • b) := by
      rw [Prod.smul_mk, h2a]
    rw [hprod, counterexampleStrictCutAIFS_nonMem]
    by_cases h2b : (2 : ℤ) • b = 0
    · rw [h2b]
      have h0 : counterexampleStrictCutAIFS.mem (0, 0) = 1 := counterexampleStrictCutAIFS_mem_zero
      rw [h0]
      norm_num
    · rw [counterexampleStrictCutAIFS_mem_zero_ne h2b]
      have hpos : (0 : ℝ) <
          1 / (2 * (((2 • b).support.max' (Finsupp.support_nonempty_iff.mpr h2b) : ℝ) + 2)) := by
        positivity
      constructor <;> linarith
  · rw [mem_strictLevelCutSet, not_and_or]
    left
    rw [not_lt, ifRadical_mem]
    refine ciSup_le fun n ↦ ?_
    by_contra hgt
    push Not at hgt
    set c := ⨅ m : ZMod 2 × (ℕ →₀ ℤ), counterexampleStrictCutAIFS.mem ((2 : ℤ) ^ n • m)
    have hε : 0 < c - 1 / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * (c - 1 / 2)))
    have hpow_ne : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    let b : ℕ →₀ ℤ := Finsupp.single k ((2 : ℤ) ^ n)
    have hb_ne : b ≠ 0 := by
      intro h0
      have hk0 : b k = 0 := by rw [h0]; rfl
      simp [b] at hk0
    have hsupp : b.support = {k} := by
      ext j
      simp [b, hpow_ne]
    have hmax : b.support.max' (Finsupp.support_nonempty_iff.mpr hb_ne) = k := by
      have hmem : b.support.max' (Finsupp.support_nonempty_iff.mpr hb_ne) ∈ b.support :=
        Finset.max'_mem _ _
      exact Finset.mem_singleton.mp (hsupp ▸ hmem)
    have hsmul :
        (2 : ℤ) ^ n • ((0 : ZMod 2), Finsupp.single k (1 : ℤ)) = (0, b) := by
      rw [Prod.smul_mk, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hbdd : BddBelow (Set.range fun m : ZMod 2 × (ℕ →₀ ℤ) ↦
        counterexampleStrictCutAIFS.mem ((2 : ℤ) ^ n • m)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact counterexampleStrictCutAIFS.mem_nonneg _⟩
    have hc_le : c ≤ 1 / 2 + 1 / (2 * ((k : ℝ) + 2)) := by
      have hle := ciInf_le hbdd ((0 : ZMod 2), Finsupp.single k (1 : ℤ))
      rw [hsmul, counterexampleStrictCutAIFS_mem_zero_ne hb_ne, hmax] at hle
      exact hle
    have hlt_eps : 1 / (2 * ((k : ℝ) + 2)) < c - 1 / 2 := by
      have h1 : 1 / (2 * (c - 1 / 2)) < (k : ℝ) + 2 := by linarith
      have h2 : 1 < ((k : ℝ) + 2) * (2 * (c - 1 / 2)) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (c - 1 / 2))).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))]
      linarith
    linarith

/-! ### 2. Characteristic AIFS of improper submodule `⊤` -/

/-- `charAIFS ⊤` on `ZMod 4` is an intuitionistic fuzzy primary submodule, whereas `⊤` is not a
primary submodule. -/
theorem counterexample_charAIFS_top_not_isPrimary :
    IsIFPrimarySubmodule ℤ (charAIFS (⊤ : Submodule ℤ (ZMod 4))) ∧
    ¬ (⊤ : Submodule ℤ (ZMod 4)).IsPrimary := by
  refine ⟨?_, fun h ↦ h.ne_top rfl⟩
  rw [isIFPrimarySubmodule_iff]
  refine ⟨isIFSubmodule_charAIFS ⊤, fun r m ↦ ?_⟩
  left
  simp

/-! ### 3. Level cut `(0, 1)` of a non-constant IF-primary submodule can equal `⊤` -/

/-- The `(0, 1)`-level cut of `exampleZMod4` equals `⊤` and is therefore not a primary submodule,
even though `exampleZMod4` is a non-constant intuitionistic fuzzy primary submodule with the `sup`
property and `(0, 1) ∈ range μ × range ν`. -/
theorem counterexample_levelCut_zero_one_not_isPrimary :
    IsIFPrimarySubmodule ℤ exampleZMod4 ∧
    HasSupProperty exampleZMod4 ∧
    (0 : ℝ) ∈ Set.range exampleZMod4.mem ∧
    (1 : ℝ) ∈ Set.range exampleZMod4.nonMem ∧
    ¬ (levelCutSubmodule ℤ exampleZMod4 isIFSubmodule_exampleZMod4
        (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)).IsPrimary := by
  refine ⟨isIFPrimarySubmodule_exampleZMod4, hasSupProperty_exampleZMod4,
    ⟨1, exampleZMod4_mem_one⟩, ⟨1, exampleZMod4_nonMem_one⟩, fun hP ↦ hP.ne_top ?_⟩
  ext x
  simp only [mem_levelCutSubmodule, Submodule.mem_top, iff_true]
  exact ⟨exampleZMod4.mem_nonneg x, exampleZMod4.nonMem_le_one x⟩

/-! ### 4. Support of a non-constant IF-primary submodule can equal `⊤` -/

/-- The intuitionistic fuzzy subset of `ZMod 4` sending `0 ↦ (1, 0)`, `2 ↦ (1 / 2, 1 / 2)`,
and `1, 3 ↦ (1 / 4, 3 / 4)`. -/
noncomputable def exampleZMod4Pos : AIFS (ZMod 4) where
  mem x := if x = 0 then 1 else if x = 2 then (1 : ℝ) / 2 else 1 / 4
  nonMem x := if x = 0 then 0 else if x = 2 then (1 : ℝ) / 2 else 3 / 4
  mem_nonneg x := by split_ifs <;> norm_num
  nonMem_nonneg x := by split_ifs <;> norm_num
  mem_add_nonMem_le_one x := by split_ifs <;> norm_num

/-- Formula for the membership grade of `exampleZMod4Pos`. -/
lemma exampleZMod4Pos_mem (x : ZMod 4) :
    exampleZMod4Pos.mem x = if x = 0 then 1 else if x = 2 then (1 : ℝ) / 2 else 1 / 4 := by
  rfl

/-- Formula for the non-membership grade of `exampleZMod4Pos`. -/
lemma exampleZMod4Pos_nonMem (x : ZMod 4) :
    exampleZMod4Pos.nonMem x = if x = 0 then 0 else if x = 2 then (1 : ℝ) / 2 else 3 / 4 := by
  rfl

private def zmod4PosScore (x : ZMod 4) : ℕ :=
  if x = 0 then 4 else if x = 2 then 2 else 1

private lemma zmod4PosScore_add (x y : ZMod 4) :
    min (zmod4PosScore x) (zmod4PosScore y) ≤ zmod4PosScore (x + y) := by
  revert x y; decide

private lemma zmod4PosScore_mul (a x : ZMod 4) :
    zmod4PosScore x ≤ zmod4PosScore (a * x) := by
  revert a x; decide

private lemma zmod4PosScore_three_mul (x : ZMod 4) :
    zmod4PosScore (3 * x) = zmod4PosScore x := by
  revert x; decide

private lemma zmod4PosScore_pos (x : ZMod 4) : 1 ≤ zmod4PosScore x := by
  revert x; decide

private lemma exampleZMod4Pos_mem_eq_score (x : ZMod 4) :
    exampleZMod4Pos.mem x = (zmod4PosScore x : ℝ) / 4 := by
  rw [exampleZMod4Pos_mem, zmod4PosScore]
  split_ifs <;> norm_num

private lemma exampleZMod4Pos_nonMem_eq_score (x : ZMod 4) :
    exampleZMod4Pos.nonMem x = 1 - (zmod4PosScore x : ℝ) / 4 := by
  rw [exampleZMod4Pos_nonMem, zmod4PosScore]
  split_ifs <;> norm_num

/-- `exampleZMod4Pos` is an intuitionistic fuzzy `ℤ`-submodule of `ZMod 4`. -/
theorem isIFSubmodule_exampleZMod4Pos : IsIFSubmodule ℤ exampleZMod4Pos := by
  rw [isIFSubmodule_iff]
  refine ⟨by simp [exampleZMod4Pos_mem], by simp [exampleZMod4Pos_nonMem], ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [exampleZMod4Pos_mem_eq_score]
    have h := zmod4PosScore_add x y
    rcases le_total (zmod4PosScore x) (zmod4PosScore y) with hxy | hxy
    · rw [min_eq_left hxy] at h
      have h1 : (zmod4PosScore x : ℝ) ≤ (zmod4PosScore (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : (zmod4PosScore x : ℝ) / 4 ≤ (zmod4PosScore y : ℝ) / 4 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [inf_eq_left.mpr h2]; linarith
    · rw [min_eq_right hxy] at h
      have h1 : (zmod4PosScore y : ℝ) ≤ (zmod4PosScore (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : (zmod4PosScore y : ℝ) / 4 ≤ (zmod4PosScore x : ℝ) / 4 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [inf_eq_right.mpr h2]; linarith
  · intro x y
    simp only [exampleZMod4Pos_nonMem_eq_score]
    have h := zmod4PosScore_add x y
    rcases le_total (zmod4PosScore x) (zmod4PosScore y) with hxy | hxy
    · rw [min_eq_left hxy] at h
      have h1 : (zmod4PosScore x : ℝ) ≤ (zmod4PosScore (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : 1 - (zmod4PosScore y : ℝ) / 4 ≤ 1 - (zmod4PosScore x : ℝ) / 4 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [sup_eq_left.mpr h2]; linarith
    · rw [min_eq_right hxy] at h
      have h1 : (zmod4PosScore y : ℝ) ≤ (zmod4PosScore (x + y) : ℝ) := Nat.cast_le.mpr h
      have h2 : 1 - (zmod4PosScore x : ℝ) / 4 ≤ 1 - (zmod4PosScore y : ℝ) / 4 := by
        have := (Nat.cast_le (α := ℝ)).mpr hxy; linarith
      rw [sup_eq_right.mpr h2]; linarith
  · intro r x
    rw [zsmul_eq_mul, exampleZMod4Pos_mem_eq_score, exampleZMod4Pos_mem_eq_score]
    have h : (zmod4PosScore x : ℝ) ≤ (zmod4PosScore ((r : ZMod 4) * x) : ℝ) :=
      Nat.cast_le.mpr (zmod4PosScore_mul (r : ZMod 4) x)
    linarith
  · intro r x
    rw [zsmul_eq_mul, exampleZMod4Pos_nonMem_eq_score, exampleZMod4Pos_nonMem_eq_score]
    have h : (zmod4PosScore x : ℝ) ≤ (zmod4PosScore ((r : ZMod 4) * x) : ℝ) :=
      Nat.cast_le.mpr (zmod4PosScore_mul (r : ZMod 4) x)
    linarith

private lemma not_two_dvd_zmod4_cases {z : ℤ} (h2 : ¬ (2 : ℤ) ∣ z) :
    (z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3 := by
  by_contra h
  have hz : (z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2 := by
    have ha : ∀ a : ZMod 4, ¬ (a = 1 ∨ a = 3) → a = 0 ∨ a = 2 := by decide
    exact ha (z : ZMod 4) h
  rcases hz with h0 | h2'
  · exact h2 (dvd_trans (by decide : (2 : ℤ) ∣ 4)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd z 4).mp h0))
  · have hsub : ((z - 2 : ℤ) : ZMod 4) = 0 := by
      rw [Int.cast_sub, Int.cast_ofNat, h2', sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 2) 4).mp hsub
    exact h2 ⟨2 * k + 1, by omega⟩

/-- `exampleZMod4Pos` is a non-constant intuitionistic fuzzy primary `ℤ`-submodule of `ZMod 4`
whose support submodule is `⊤` and hence not primary. -/
theorem counterexample_support_top_not_isPrimary :
    IsIFPrimarySubmodule ℤ exampleZMod4Pos ∧
    exampleZMod4Pos ≠ ⊤ ∧
    ¬ (ifSupportSubmodule ℤ exampleZMod4Pos isIFSubmodule_exampleZMod4Pos).IsPrimary := by
  refine ⟨?_, ?_, fun hP ↦ hP.ne_top ?_⟩
  · rw [isIFPrimarySubmodule_iff]
    refine ⟨isIFSubmodule_exampleZMod4Pos, fun z m ↦ ?_⟩
    by_cases h2 : (2 : ℤ) ∣ z
    · right
      obtain ⟨k, rfl⟩ := h2
      have h4 : (4 : ℤ) ∣ (2 * k) ^ 2 := ⟨k ^ 2, by ring⟩
      have hz0 : (((2 * k) ^ 2 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
      have hradM : (ifRadical ℤ exampleZMod4Pos).mem (2 * k) = 1 := by
        apply le_antisymm ((ifRadical ℤ exampleZMod4Pos).mem_le_one _)
        rw [ifRadical_mem]
        have hbdd : BddAbove (Set.range fun n : ℕ ↦
            ⨅ u : ZMod 4, exampleZMod4Pos.mem ((2 * k) ^ n • u)) :=
          ⟨1, by
            rintro _ ⟨n, rfl⟩
            have hbdd_n : BddBelow (Set.range fun u : ZMod 4 ↦
                exampleZMod4Pos.mem ((2 * k) ^ n • u)) :=
              ⟨0, by rintro _ ⟨u, rfl⟩; exact exampleZMod4Pos.mem_nonneg _⟩
            exact (ciInf_le hbdd_n 0).trans (exampleZMod4Pos.mem_le_one _)⟩
        refine (le_ciInf fun u ↦ ?_).trans (le_ciSup hbdd 2)
        rw [zsmul_eq_mul, hz0, zero_mul, exampleZMod4Pos_mem]
        simp
      have hradN : (ifRadical ℤ exampleZMod4Pos).nonMem (2 * k) = 0 := by
        apply le_antisymm _ ((ifRadical ℤ exampleZMod4Pos).nonMem_nonneg _)
        rw [ifRadical_nonMem]
        have hbdd : BddBelow (Set.range fun n : ℕ ↦
            ⨆ u : ZMod 4, exampleZMod4Pos.nonMem ((2 * k) ^ n • u)) :=
          ⟨0, by
            rintro _ ⟨n, rfl⟩
            have hbdd_n : BddAbove (Set.range fun u : ZMod 4 ↦
                exampleZMod4Pos.nonMem ((2 * k) ^ n • u)) :=
              ⟨1, by rintro _ ⟨u, rfl⟩; exact exampleZMod4Pos.nonMem_le_one _⟩
            exact (exampleZMod4Pos.nonMem_nonneg _).trans (le_ciSup hbdd_n 0)⟩
        refine (ciInf_le hbdd 2).trans (ciSup_le fun u ↦ ?_)
        rw [zsmul_eq_mul, hz0, zero_mul, exampleZMod4Pos_nonMem]
        simp
      rw [hradM, hradN]
      exact ⟨exampleZMod4Pos.mem_le_one _, exampleZMod4Pos.nonMem_nonneg _⟩
    · left
      rw [zsmul_eq_mul]
      rcases not_two_dvd_zmod4_cases h2 with h | h <;> rw [h]
      · simp
      · rw [exampleZMod4Pos_mem_eq_score, exampleZMod4Pos_mem_eq_score,
          exampleZMod4Pos_nonMem_eq_score, exampleZMod4Pos_nonMem_eq_score,
          zmod4PosScore_three_mul]
        exact ⟨rfl, rfl⟩
  · intro htop
    have h1 := congr_arg (fun A : AIFS (ZMod 4) ↦ A.mem 1) htop
    rw [exampleZMod4Pos_mem_eq_score, AIFS.top_mem] at h1
    change ((1 : ℕ) : ℝ) / 4 = 1 at h1
    norm_num at h1
  · ext x
    simp only [mem_ifSupportSubmodule, Submodule.mem_top, iff_true,
      exampleZMod4Pos_mem_eq_score, exampleZMod4Pos_nonMem_eq_score]
    have h1 : (1 : ℝ) ≤ (zmod4PosScore x : ℝ) := by exact_mod_cast zmod4PosScore_pos x
    constructor <;> linarith

/-! ### 5. Constant `(1 / 2, 1 / 2)` IF weakly primary ideal on `ℤ` -/

/-- The constant intuitionistic fuzzy subset of `ℤ` taking value `(1 / 2, 1 / 2)` everywhere. -/
noncomputable def constHalfInt : AIFS ℤ where
  mem _ := 1 / 2
  nonMem _ := 1 / 2
  mem_nonneg _ := by norm_num
  nonMem_nonneg _ := by norm_num
  mem_add_nonMem_le_one _ := by norm_num

@[simp]
lemma constHalfInt_mem (x : ℤ) : constHalfInt.mem x = 1 / 2 := by
  rfl

@[simp]
lemma constHalfInt_nonMem (x : ℤ) : constHalfInt.nonMem x = 1 / 2 := by
  rfl

/-- `constHalfInt` is an intuitionistic fuzzy weakly primary ideal of `ℤ` with the `sup` property,
but fails to be an intuitionistic fuzzy primary submodule of `ℤ` because its grade at `0` is
`(1 / 2, 1 / 2) ≠ (1, 0)`. -/
theorem counterexample_ifi_half_not_ifSubmodule :
    IsIFIdeal constHalfInt ∧
    HasSupProperty constHalfInt ∧
    IsIFWeaklyPrimaryIdeal constHalfInt ∧
    ¬ IsIFPrimarySubmodule ℤ constHalfInt := by
  have hI : IsIFIdeal constHalfInt := by
    rw [isIFIdeal_iff]
    refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  refine ⟨hI, ?_, ?_, ?_⟩
  · rw [hasSupProperty_iff]
    intro Y hY
    obtain ⟨y₀, hy₀⟩ := hY
    refine ⟨y₀, hy₀, ?_, ?_⟩
    · apply le_antisymm
      · refine csSup_le (Set.Nonempty.image constHalfInt.mem ⟨y₀, hy₀⟩) ?_
        rintro _ ⟨_, -, rfl⟩
        simp
      · exact le_csSup ⟨1, by rintro _ ⟨_, -, rfl⟩; norm_num⟩ ⟨y₀, hy₀, rfl⟩
    · apply le_antisymm
      · exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; norm_num⟩ ⟨y₀, hy₀, rfl⟩
      · refine le_csInf (Set.Nonempty.image constHalfInt.nonMem ⟨y₀, hy₀⟩) ?_
        rintro _ ⟨_, -, rfl⟩
        simp
  · rw [isIFWeaklyPrimaryIdeal_iff]
    exact ⟨hI, fun _ _ ↦ Or.inl ⟨rfl, rfl⟩⟩
  · intro hP
    have h0 := hP.isIFSubmodule.mem_zero
    rw [constHalfInt_mem] at h0
    norm_num at h0

end Papers.arxiv_2207_09772

end
