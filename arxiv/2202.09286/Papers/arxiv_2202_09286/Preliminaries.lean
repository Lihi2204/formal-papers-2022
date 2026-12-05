module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huidrom Malemnganbi and M. Kuber Singh,
"Leakage Inventory Model without shortages under fuzzy parameters", arXiv:2202.09286 (v1),
https://arxiv.org/abs/2202.09286. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.ManyValued.FuzzyNumber
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fuzzy Preliminaries, Interval-Cut Decomposition, and Yao–Wu Signed Distance

This module formalizes Section 3 ("Definitions and Preliminaries") of Huidrom Malemnganbi and
M. Kuber Singh, *Leakage Inventory Model without shortages under fuzzy parameters*
(`arXiv:2202.09286v1`, `main.tex`, lines 49–141), working directly
on real membership functions `ℝ → ℝ` and Minkowski pointwise operations on `Set ℝ`, building on
`PaperLib.Logic.ManyValued.FuzzySet` and `PaperLib.Logic.ManyValued.FuzzyNumber`:

1. **Fuzzy points, $\alpha$-level fuzzy intervals, triangular fuzzy numbers, and $\alpha$-cuts**:
   crisp-point indicators (`FuzzySet.fuzzyPoint`, `FuzzySet.fuzzyZero`), $\alpha$-level fuzzy
   points (`FuzzySet.levelFuzzyPoint`), piecewise characterization and global topological
   $\alpha$-cuts of `FuzzySet.triangularMembership`, $\alpha$-level fuzzy intervals
   (`FuzzySet.levelFuzzyInterval`), and weak superlevel $\alpha$-cuts (`FuzzySet.weakAlphaCut`).
2. **Decomposition principle and Minkowski interval arithmetic**: characteristic functions
   (`FuzzySet.crispCharFun`), scaled cut fuzzy sets (`FuzzySet.scaledCutFuzzySet`), supremum
   reconstruction from interval cuts (`FuzzySet.fuzzyOfIntervalCuts`), resolution identities, and
   Minkowski closed-interval arithmetic on `Set ℝ`.
3. **Yao–Wu family $\Omega$, signed distance, and Minkowski fuzzy arithmetic**: endpoint functions
   `FuzzySet.cutLower` and `FuzzySet.cutUpper`, the continuous-interval fuzzy-set class
   `FuzzySet.IsContinuousIntervalFuzzySet`, the Yao–Wu signed distance `FuzzySet.signedDist`,
   Minkowski-cut operations `FuzzySet.fuzzyAdd`, `FuzzySet.fuzzySub`, `FuzzySet.fuzzySMul`,
   `FuzzySet.fuzzyMul`, and `FuzzySet.fuzzyDiv`, closed-form signed distances of triangular fuzzy
   numbers, linearity of signed distance under addition, subtraction, and scalar multiplication,
   and a concrete counterexample witnessing the endpoint-order discrepancy in the printed formula
   for fuzzy subtraction.

## Main declarations

- **Subsections 3.1–3.5**: `FuzzySet.fuzzyPoint`, `FuzzySet.fuzzyZero`,
  `FuzzySet.isUnitIntervalValued_fuzzyPoint`, `FuzzySet.alphaCut_fuzzyPoint_eq_Icc`,
  `FuzzySet.levelFuzzyPoint`, `FuzzySet.isUnitIntervalValued_levelFuzzyPoint`,
  `FuzzySet.triangularMembership_of_lt_left`, `FuzzySet.triangularMembership_of_mem_Icc_left`,
  `FuzzySet.triangularMembership_of_mem_Icc_right`, `FuzzySet.triangularMembership_of_right_lt`,
  `FuzzySet.isUnitIntervalValued_triangularMembership_univ`,
  `FuzzySet.alphaCut_triangularMembership_univ_eq_Icc`, `FuzzySet.levelFuzzyInterval`,
  `FuzzySet.isUnitIntervalValued_levelFuzzyInterval`, `FuzzySet.weakAlphaCut`,
  `FuzzySet.weakAlphaCut_eq_alphaCut_of_pos`, `FuzzySet.weakAlphaCut_triangularMembership_eq_Icc`.
- **Subsection 3.6 & Minkowski interval identities**: `FuzzySet.crispCharFun`,
  `FuzzySet.scaledCutFuzzySet`, `FuzzySet.scaledCutFuzzySet_eq_mul_crispCharFun`,
  `FuzzySet.scaledCutFuzzySet_Icc_eq_levelFuzzyInterval`, `FuzzySet.fuzzyOfIntervalCuts`,
  `FuzzySet.eq_sSup_scaledCutFuzzySet_weakAlphaCut`,
  `FuzzySet.eq_sSup_mul_crispCharFun_weakAlphaCut`,
  `FuzzySet.isUnitIntervalValued_fuzzyOfIntervalCuts`,
  `FuzzySet.weakAlphaCut_fuzzyOfIntervalCuts_eq_Icc`,
  `FuzzySet.alphaCut_fuzzyOfIntervalCuts_eq_Icc`, `FuzzySet.Icc_add_Icc_eq`,
  `FuzzySet.Icc_sub_Icc_eq`, `FuzzySet.smul_Icc_of_pos`, `FuzzySet.smul_Icc_of_neg`,
  `FuzzySet.zero_smul_Icc`, `FuzzySet.Icc_mul_Icc_of_nonneg`, `FuzzySet.Icc_div_Icc_of_pos`.
- **Subsection 3.7, Results 1–3, and Erratum 1**: `FuzzySet.crispSignedDist`,
  `FuzzySet.intervalSignedDist`, `FuzzySet.levelIntervalSignedDist`,
  `FuzzySet.integral_levelIntervalSignedDist`, `FuzzySet.cutLower`, `FuzzySet.cutUpper`,
  `FuzzySet.IsContinuousIntervalFuzzySet`,
  `FuzzySet.IsContinuousIntervalFuzzySet.monotoneOn_cutLower`,
  `FuzzySet.IsContinuousIntervalFuzzySet.antitoneOn_cutUpper`,
  `FuzzySet.isContinuousIntervalFuzzySet_fuzzyOfIntervalCuts`,
  `FuzzySet.isContinuousIntervalFuzzySet_fuzzyPoint`,
  `FuzzySet.isContinuousIntervalFuzzySet_fuzzyZero`,
  `FuzzySet.isContinuousIntervalFuzzySet_triangularMembership`,
  `FuzzySet.exists_not_isContinuousIntervalFuzzySet`, `FuzzySet.signedDist`,
  `FuzzySet.signedDist_eq_integral_intervalSignedDist`, `FuzzySet.signedDist_fuzzyPoint`,
  `FuzzySet.signedDist_fuzzyZero`, `FuzzySet.signedDist_pos_of_cutLower_pos`,
  `FuzzySet.signedDist_triangularMembership`, `FuzzySet.fuzzyAdd`, `FuzzySet.fuzzySub`,
  `FuzzySet.fuzzySMul`, `FuzzySet.fuzzyMul`, `FuzzySet.fuzzyDiv`,
  `FuzzySet.fuzzyAdd_eq_fuzzyOfIntervalCuts`, `FuzzySet.fuzzySub_eq_fuzzyOfIntervalCuts`,
  `FuzzySet.fuzzySMul_of_pos`, `FuzzySet.fuzzySMul_of_neg`, `FuzzySet.fuzzySMul_zero`,
  `FuzzySet.fuzzyMul_eq_fuzzyOfIntervalCuts`, `FuzzySet.fuzzyDiv_eq_fuzzyOfIntervalCuts`,
  `FuzzySet.fuzzyAdd_triangularMembership`, `FuzzySet.erratum1_result2_sub_counterexample`,
  `FuzzySet.signedDist_fuzzyAdd`, `FuzzySet.signedDist_fuzzySub`,
  `FuzzySet.signedDist_fuzzySMul`.

## Source correspondence

All references are to `main.tex` (`arXiv:2202.09286v1`):

- **Subsection 3.1** (lines 51–55): `FuzzySet.fuzzyPoint`, `FuzzySet.fuzzyZero`,
  `FuzzySet.fuzzyPoint_self`, `FuzzySet.fuzzyPoint_of_ne`,
  `FuzzySet.isUnitIntervalValued_fuzzyPoint`, `FuzzySet.alphaCut_fuzzyPoint_eq_Icc`.
- **Subsection 3.2** (lines 56–60): `FuzzySet.levelFuzzyPoint`, `FuzzySet.levelFuzzyPoint_self`,
  `FuzzySet.levelFuzzyPoint_of_ne`, `FuzzySet.levelFuzzyPoint_one_eq_fuzzyPoint`,
  `FuzzySet.isUnitIntervalValued_levelFuzzyPoint`.
- **Subsection 3.3** (lines 61–65): `FuzzySet.triangularMembership` (reused from
  `PaperLib.Logic.ManyValued.FuzzyNumber`), `FuzzySet.triangularMembership_of_lt_left`,
  `FuzzySet.triangularMembership_of_mem_Icc_left`, `FuzzySet.triangularMembership_of_mem_Icc_right`,
  `FuzzySet.triangularMembership_of_right_lt`,
  `FuzzySet.isUnitIntervalValued_triangularMembership_univ`,
  `FuzzySet.alphaCut_triangularMembership_univ_eq_Icc`.
- **Subsection 3.4** (lines 66–70): `FuzzySet.levelFuzzyInterval`,
  `FuzzySet.levelFuzzyInterval_of_mem`, `FuzzySet.levelFuzzyInterval_of_notMem`,
  `FuzzySet.levelFuzzyInterval_same_eq_levelFuzzyPoint`,
  `FuzzySet.isUnitIntervalValued_levelFuzzyInterval`.
- **Subsection 3.5** (lines 71–72): `FuzzySet.weakAlphaCut`,
  `FuzzySet.weakAlphaCut_eq_alphaCut_of_pos`,
  `FuzzySet.weakAlphaCut_triangularMembership_eq_Icc`.
- **Subsection 3.6, Eqns. (2)–(3), and Property 1 (i)–(v)** (lines 73–96):
  `FuzzySet.crispCharFun`, `FuzzySet.scaledCutFuzzySet`,
  `FuzzySet.scaledCutFuzzySet_eq_mul_crispCharFun`,
  `FuzzySet.scaledCutFuzzySet_Icc_eq_levelFuzzyInterval`, `FuzzySet.fuzzyOfIntervalCuts`,
  `FuzzySet.eq_sSup_scaledCutFuzzySet_weakAlphaCut`,
  `FuzzySet.eq_sSup_mul_crispCharFun_weakAlphaCut`,
  `FuzzySet.weakAlphaCut_fuzzyOfIntervalCuts_eq_Icc`,
  `FuzzySet.alphaCut_fuzzyOfIntervalCuts_eq_Icc`, `FuzzySet.Icc_add_Icc_eq`,
  `FuzzySet.Icc_sub_Icc_eq`, `FuzzySet.smul_Icc_of_pos`, `FuzzySet.smul_Icc_of_neg`,
  `FuzzySet.zero_smul_Icc`, `FuzzySet.Icc_mul_Icc_of_nonneg`, `FuzzySet.Icc_div_Icc_of_pos`.
- **Subsection 3.7, Eqns. (4)–(7), and Results 1–3** (lines 97–141):
  `FuzzySet.crispSignedDist`, `FuzzySet.intervalSignedDist`, `FuzzySet.levelIntervalSignedDist`,
  `FuzzySet.levelFuzzyInterval_eq_iff_Icc_eq`, `FuzzySet.integral_levelIntervalSignedDist`,
  `FuzzySet.cutLower`, `FuzzySet.cutUpper`, `FuzzySet.IsContinuousIntervalFuzzySet`,
  `FuzzySet.signedDist`, `FuzzySet.signedDist_eq_integral_intervalSignedDist`,
  `FuzzySet.signedDist_triangularMembership` (Result 1),
  `FuzzySet.fuzzyAdd_eq_fuzzyOfIntervalCuts` (Result 2(1)),
  `FuzzySet.fuzzySub_eq_fuzzyOfIntervalCuts` (Result 2(2), repaired),
  `FuzzySet.fuzzySMul_of_pos`, `FuzzySet.fuzzySMul_of_neg`, `FuzzySet.fuzzySMul_zero`
  (Result 2(3)), `FuzzySet.signedDist_fuzzyAdd` (Result 3(1)), `FuzzySet.signedDist_fuzzySub`
  (Result 3(2)), `FuzzySet.signedDist_fuzzySMul` (Result 3(3)).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2202_09286.FuzzySet

open _root_.FuzzySet

/-! ### Subsections 3.1–3.5: Fuzzy Points, Triangular Fuzzy Numbers, and Alpha-Cuts -/

section BasicFuzzySets

/-- The fuzzy point on `ℝ` concentrated at `b`, taking value `1` at `b` and `0` elsewhere. -/
noncomputable def fuzzyPoint (b : ℝ) : ℝ → ℝ :=
  by classical exact fun y ↦ if y = b then 1 else 0

/-- At `b`, `fuzzyPoint b` evaluates to `1`. -/
@[simp, grind =] lemma fuzzyPoint_self (b : ℝ) : fuzzyPoint b b = 1 := by simp [fuzzyPoint]

/-- Away from `b`, `fuzzyPoint b` evaluates to `0`. -/
lemma fuzzyPoint_of_ne {b y : ℝ} (hy : y ≠ b) : fuzzyPoint b y = 0 := by simp [fuzzyPoint, hy]

/-- The fuzzy zero `fuzzyPoint 0` concentrated at the origin `0 : ℝ`. -/
noncomputable def fuzzyZero : ℝ → ℝ := fuzzyPoint 0

lemma fuzzyZero_def : fuzzyZero = fuzzyPoint 0 := by rfl

@[simp, grind =] lemma fuzzyZero_apply (y : ℝ) : fuzzyZero y = fuzzyPoint 0 y := by rfl

/-- Every fuzzy point `fuzzyPoint b` is unit-interval-valued on `ℝ`. -/
theorem isUnitIntervalValued_fuzzyPoint (b : ℝ) :
    IsUnitIntervalValued (fuzzyPoint b) Set.univ := by
  refine ⟨fun y _ ↦ ?_⟩
  by_cases hy : y = b
  · subst hy; simp
  · rw [fuzzyPoint_of_ne hy]; exact ⟨le_rfl, zero_le_one⟩

/-- For every threshold `α ∈ [0, 1]`, the topological `α`-cut of `fuzzyPoint b` on `ℝ` is the
degenerate closed interval `Set.Icc b b`. -/
theorem alphaCut_fuzzyPoint_eq_Icc (b : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (fuzzyPoint b) Set.univ α = Set.Icc b b := by
  rw [Set.Icc_self]
  by_cases hα : 0 < α
  · rw [alphaCut_of_pos hα]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun hle ↦ ?_, fun hy ↦ by subst hy; simpa using hα1⟩
    by_contra hne; rw [fuzzyPoint_of_ne hne] at hle; linarith
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hα) hα0
    have hsupp : fuzzySupport (fuzzyPoint b) Set.univ = {b} := by
      ext y
      simp only [mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨fun hpos ↦ ?_, fun hy ↦ by subst hy; simp⟩
      by_contra hne; rw [fuzzyPoint_of_ne hne] at hpos; exact lt_irrefl 0 hpos
    rw [alphaCut_zero, hsupp, isClosed_singleton.closure_eq]

/-- The `α`-level fuzzy point at `b : ℝ`, taking value `α` at `b` and `0` elsewhere. -/
noncomputable def levelFuzzyPoint (b α : ℝ) : ℝ → ℝ :=
  by classical exact fun y ↦ if y = b then α else 0

/-- At `b`, `levelFuzzyPoint b α` evaluates to `α`. -/
@[simp, grind =] lemma levelFuzzyPoint_self (b α : ℝ) : levelFuzzyPoint b α b = α := by
  simp [levelFuzzyPoint]

/-- Away from `b`, `levelFuzzyPoint b α` evaluates to `0`. -/
lemma levelFuzzyPoint_of_ne {b α y : ℝ} (hy : y ≠ b) : levelFuzzyPoint b α y = 0 := by
  simp [levelFuzzyPoint, hy]

/-- At level `1`, `levelFuzzyPoint b 1` coincides with `fuzzyPoint b`. -/
@[simp, grind =] theorem levelFuzzyPoint_one_eq_fuzzyPoint (b : ℝ) :
    levelFuzzyPoint b 1 = fuzzyPoint b := by
  ext y; simp [levelFuzzyPoint, fuzzyPoint]

/-- Whenever `0 ≤ α ≤ 1`, `levelFuzzyPoint b α` is unit-interval-valued on `ℝ`. -/
theorem isUnitIntervalValued_levelFuzzyPoint (b : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsUnitIntervalValued (levelFuzzyPoint b α) Set.univ := by
  refine ⟨fun y _ ↦ ?_⟩
  by_cases hy : y = b
  · subst hy; simpa using ⟨hα0, hα1⟩
  · rw [levelFuzzyPoint_of_ne hy]; exact ⟨le_rfl, zero_le_one⟩

/-- Left exterior piece of a triangular membership function: if `β₁ < β₂` and `y < β₁`, then
`triangularMembership β₁ β₂ β₃ y = 0`. -/
theorem triangularMembership_of_lt_left {β₁ β₂ β₃ y : ℝ} (h₁₂ : β₁ < β₂) (hy : y < β₁) :
    triangularMembership β₁ β₂ β₃ y = 0 := by
  rw [triangularMembership_apply]
  exact max_eq_left ((min_le_left _ _).trans
    (div_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr h₁₂)).le)

/-- Rising linear piece of a triangular membership function: if `β₁ < β₂ < β₃` and
`β₁ ≤ y ≤ β₂`, then `triangularMembership β₁ β₂ β₃ y = (y - β₁) / (β₂ - β₁)`. -/
theorem triangularMembership_of_mem_Icc_left {β₁ β₂ β₃ y : ℝ} (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃)
    (hy₁ : β₁ ≤ y) (hy₂ : y ≤ β₂) :
    triangularMembership β₁ β₂ β₃ y = (y - β₁) / (β₂ - β₁) := by
  rw [triangularMembership_apply]
  have h1 : 0 < β₂ - β₁ := sub_pos.mpr h₁₂
  have hle : (y - β₁) / (β₂ - β₁) ≤ (β₃ - y) / (β₃ - β₂) :=
    ((div_le_one h1).mpr (by linarith)).trans ((one_le_div (sub_pos.mpr h₂₃)).mpr (by linarith))
  rw [min_eq_left hle, max_eq_right (div_nonneg (sub_nonneg.mpr hy₁) h1.le)]

/-- Falling linear piece of a triangular membership function: if `β₁ < β₂ < β₃` and
`β₂ ≤ y ≤ β₃`, then `triangularMembership β₁ β₂ β₃ y = (β₃ - y) / (β₃ - β₂)`. -/
theorem triangularMembership_of_mem_Icc_right {β₁ β₂ β₃ y : ℝ} (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃)
    (hy₂ : β₂ ≤ y) (hy₃ : y ≤ β₃) :
    triangularMembership β₁ β₂ β₃ y = (β₃ - y) / (β₃ - β₂) := by
  rw [triangularMembership_apply]
  have h2 : 0 < β₃ - β₂ := sub_pos.mpr h₂₃
  have hle : (β₃ - y) / (β₃ - β₂) ≤ (y - β₁) / (β₂ - β₁) :=
    ((div_le_one h2).mpr (by linarith)).trans ((one_le_div (sub_pos.mpr h₁₂)).mpr (by linarith))
  rw [min_eq_right hle, max_eq_right (div_nonneg (sub_nonneg.mpr hy₃) h2.le)]

/-- Right exterior piece of a triangular membership function: if `β₂ < β₃` and `β₃ < y`, then
`triangularMembership β₁ β₂ β₃ y = 0`. -/
theorem triangularMembership_of_right_lt {β₁ β₂ β₃ y : ℝ} (h₂₃ : β₂ < β₃) (hy : β₃ < y) :
    triangularMembership β₁ β₂ β₃ y = 0 := by
  rw [triangularMembership_apply]
  exact max_eq_left ((min_le_right _ _).trans
    (div_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr h₂₃)).le)

/-- When `β₁ < β₂ < β₃`, `triangularMembership β₁ β₂ β₃` is unit-interval-valued on all of `ℝ`. -/
theorem isUnitIntervalValued_triangularMembership_univ {β₁ β₂ β₃ : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) :
    IsUnitIntervalValued (triangularMembership β₁ β₂ β₃) Set.univ := by
  refine ⟨fun y _ ↦ ?_⟩
  rw [triangularMembership_apply]
  refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
  by_cases hy : y ≤ β₂
  · exact (min_le_left _ _).trans ((div_le_one (sub_pos.mpr h₁₂)).mpr (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (sub_pos.mpr h₂₃)).mpr (by linarith))

/-- For `β₁ < β₂ < β₃` and `α ∈ [0, 1]`, the global topological `α`-cut of
`triangularMembership β₁ β₂ β₃` on `Set.univ` is
`Set.Icc (β₁ + (β₂ - β₁) * α) (β₃ - (β₃ - β₂) * α)`. -/
theorem alphaCut_triangularMembership_univ_eq_Icc {β₁ β₂ β₃ α : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (triangularMembership β₁ β₂ β₃) Set.univ α =
      Set.Icc (β₁ + (β₂ - β₁) * α) (β₃ - (β₃ - β₂) * α) := by
  have hmem_Icc : ∀ {y : ℝ}, 0 < triangularMembership β₁ β₂ β₃ y → y ∈ Set.Icc β₁ β₃ := by
    intro y hpos
    refine ⟨?_, ?_⟩ <;> by_contra h
    · rw [triangularMembership_of_lt_left h₁₂ (not_le.mp h)] at hpos; exact lt_irrefl 0 hpos
    · rw [triangularMembership_of_right_lt h₂₃ (not_le.mp h)] at hpos; exact lt_irrefl 0 hpos
  have hcut_eq :
      alphaCut (triangularMembership β₁ β₂ β₃) Set.univ α =
        alphaCut (triangularMembership β₁ β₂ β₃) (Set.Icc β₁ β₃) α := by
    by_cases hα : 0 < α
    · rw [alphaCut_of_pos hα, alphaCut_of_pos hα]
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      exact ⟨fun hle ↦ ⟨hmem_Icc (hα.trans_le hle), hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
    · rw [alphaCut_of_nonpos (not_lt.mp hα), alphaCut_of_nonpos (not_lt.mp hα)]
      congr 1; ext y; simp only [mem_fuzzySupport, Set.mem_univ, true_and]
      exact ⟨fun hpos ↦ ⟨hmem_Icc hpos, hpos⟩, fun ⟨_, hpos⟩ ↦ hpos⟩
  rw [hcut_eq, alphaCut_triangularMembership_eq_Icc h₁₂ h₂₃ hα0 hα1]
  ring_nf

/-- The `α`-level fuzzy interval on `[c, d]`, taking value `α` on `Set.Icc c d` and `0` outside. -/
noncomputable def levelFuzzyInterval (c d α : ℝ) : ℝ → ℝ :=
  by classical exact fun y ↦ if y ∈ Set.Icc c d then α else 0

/-- On `[c, d]`, `levelFuzzyInterval c d α` evaluates to `α`. -/
lemma levelFuzzyInterval_of_mem {c d α y : ℝ} (hy : y ∈ Set.Icc c d) :
    levelFuzzyInterval c d α y = α := by simp [levelFuzzyInterval, hy]

/-- Outside `[c, d]`, `levelFuzzyInterval c d α` evaluates to `0`. -/
lemma levelFuzzyInterval_of_notMem {c d α y : ℝ} (hy : y ∉ Set.Icc c d) :
    levelFuzzyInterval c d α y = 0 := by simp [levelFuzzyInterval, hy]

/-- When the endpoints coincide, `levelFuzzyInterval b b α` equals `levelFuzzyPoint b α`. -/
@[simp, grind =] theorem levelFuzzyInterval_same_eq_levelFuzzyPoint (b α : ℝ) :
    levelFuzzyInterval b b α = levelFuzzyPoint b α := by
  ext y; simp [levelFuzzyInterval, levelFuzzyPoint]

/-- Whenever `0 ≤ α ≤ 1`, `levelFuzzyInterval c d α` is unit-interval-valued on `ℝ`. -/
theorem isUnitIntervalValued_levelFuzzyInterval (c d : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsUnitIntervalValued (levelFuzzyInterval c d α) Set.univ := by
  refine ⟨fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Set.Icc c d
  · rw [levelFuzzyInterval_of_mem hy]; exact ⟨hα0, hα1⟩
  · rw [levelFuzzyInterval_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩

/-- For any nonzero level `α ≠ 0`, two `α`-level fuzzy intervals agree as functions on `ℝ` if and
only if their underlying crisp closed intervals agree. -/
theorem levelFuzzyInterval_eq_iff_Icc_eq {c d c' d' α : ℝ} (hα : α ≠ 0) :
    levelFuzzyInterval c d α = levelFuzzyInterval c' d' α ↔ Set.Icc c d = Set.Icc c' d' := by
  refine ⟨fun h ↦ Set.ext fun y ↦ ?_, fun h ↦ by ext y; simp [levelFuzzyInterval, h]⟩
  have hy := congr_fun h y
  by_cases h1 : y ∈ Set.Icc c d <;> by_cases h2 : y ∈ Set.Icc c' d'
  · simp [h1, h2]
  · rw [levelFuzzyInterval_of_mem h1, levelFuzzyInterval_of_notMem h2] at hy; exact (hα hy).elim
  · rw [levelFuzzyInterval_of_notMem h1, levelFuzzyInterval_of_mem h2] at hy
    exact (hα hy.symm).elim
  · simp [h1, h2]

/-- The weak superlevel `α`-cut `{y : ℝ | α ≤ μ y}` of a real membership function `μ : ℝ → ℝ`. -/
def weakAlphaCut (μ : ℝ → ℝ) (α : ℝ) : Set ℝ := {y : ℝ | α ≤ μ y}

lemma weakAlphaCut_def (μ : ℝ → ℝ) (α : ℝ) : weakAlphaCut μ α = {y : ℝ | α ≤ μ y} := by rfl

@[simp, grind =] lemma mem_weakAlphaCut_iff {μ : ℝ → ℝ} {α y : ℝ} :
    y ∈ weakAlphaCut μ α ↔ α ≤ μ y := by rfl

/-- At every strictly positive threshold `0 < α`, `weakAlphaCut μ α` coincides with the topological
`α`-cut `alphaCut μ Set.univ α`. -/
theorem weakAlphaCut_eq_alphaCut_of_pos (μ : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    weakAlphaCut μ α = alphaCut μ Set.univ α := by
  ext y; simp [mem_alphaCut_of_pos hα]

/-- For `β₁ < β₂ < β₃` and `α ∈ (0, 1]`, the weak `α`-cut of `triangularMembership β₁ β₂ β₃` is
`Set.Icc (β₁ + (β₂ - β₁) * α) (β₃ - (β₃ - β₂) * α)`. -/
theorem weakAlphaCut_triangularMembership_eq_Icc {β₁ β₂ β₃ α : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    weakAlphaCut (triangularMembership β₁ β₂ β₃) α =
      Set.Icc (β₁ + (β₂ - β₁) * α) (β₃ - (β₃ - β₂) * α) := by
  rw [weakAlphaCut_eq_alphaCut_of_pos _ hα0,
    alphaCut_triangularMembership_univ_eq_Icc h₁₂ h₂₃ hα0.le hα1]

end BasicFuzzySets

/-! ### Subsection 3.6: Decomposition Principle and Minkowski Interval Operations -/

section DecompositionAndIntervals

/-- The crisp characteristic function of a subset `S : Set ℝ`, taking value `1` on `S` and `0`
outside `S`. -/
noncomputable def crispCharFun (S : Set ℝ) : ℝ → ℝ :=
  by classical exact fun y ↦ if y ∈ S then 1 else 0

/-- On `S`, `crispCharFun S` evaluates to `1`. -/
lemma crispCharFun_of_mem {S : Set ℝ} {y : ℝ} (hy : y ∈ S) : crispCharFun S y = 1 := by
  simp [crispCharFun, hy]

/-- Outside `S`, `crispCharFun S` evaluates to `0`. -/
lemma crispCharFun_of_notMem {S : Set ℝ} {y : ℝ} (hy : y ∉ S) : crispCharFun S y = 0 := by
  simp [crispCharFun, hy]

/-- The `α`-scaled indicator fuzzy set of a subset `S : Set ℝ`, taking value `α` on `S` and `0`
outside `S`. -/
noncomputable def scaledCutFuzzySet (α : ℝ) (S : Set ℝ) : ℝ → ℝ :=
  by classical exact fun y ↦ if y ∈ S then α else 0

/-- On `S`, `scaledCutFuzzySet α S` evaluates to `α`. -/
lemma scaledCutFuzzySet_of_mem (α : ℝ) {S : Set ℝ} {y : ℝ} (hy : y ∈ S) :
    scaledCutFuzzySet α S y = α := by simp [scaledCutFuzzySet, hy]

/-- Outside `S`, `scaledCutFuzzySet α S` evaluates to `0`. -/
lemma scaledCutFuzzySet_of_notMem (α : ℝ) {S : Set ℝ} {y : ℝ} (hy : y ∉ S) :
    scaledCutFuzzySet α S y = 0 := by simp [scaledCutFuzzySet, hy]

@[simp, grind =] lemma scaledCutFuzzySet_zero (S : Set ℝ) (y : ℝ) :
    scaledCutFuzzySet 0 S y = 0 := by simp [scaledCutFuzzySet]

/-- Pointwise factorization of `scaledCutFuzzySet α S` as `α * crispCharFun S y`. -/
theorem scaledCutFuzzySet_eq_mul_crispCharFun (α : ℝ) (S : Set ℝ) (y : ℝ) :
    scaledCutFuzzySet α S y = α * crispCharFun S y := by
  by_cases hy : y ∈ S <;> simp [scaledCutFuzzySet, crispCharFun, hy]

/-- On a closed interval `Set.Icc c d`, `scaledCutFuzzySet α (Set.Icc c d)` coincides with
`levelFuzzyInterval c d α`. -/
@[simp, grind =] theorem scaledCutFuzzySet_Icc_eq_levelFuzzyInterval (c d α : ℝ) :
    scaledCutFuzzySet α (Set.Icc c d) = levelFuzzyInterval c d α := by
  ext y; simp [scaledCutFuzzySet, levelFuzzyInterval]

/-- Fuzzy membership function reconstructed as the supremum over `α ∈ [0, 1]` of the `α`-level
fuzzy intervals `levelFuzzyInterval (L α) (U α) α`. -/
noncomputable def fuzzyOfIntervalCuts (L U : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ levelFuzzyInterval (L α) (U α) α y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzyOfIntervalCuts_def (L U : ℝ → ℝ) :
    fuzzyOfIntervalCuts L U =
      fun y ↦ sSup ((fun α ↦ levelFuzzyInterval (L α) (U α) α y) '' Set.Icc (0 : ℝ) 1) := by rfl

lemma fuzzyOfIntervalCuts_apply (L U : ℝ → ℝ) (y : ℝ) :
    fuzzyOfIntervalCuts L U y =
      sSup ((fun α ↦ levelFuzzyInterval (L α) (U α) α y) '' Set.Icc (0 : ℝ) 1) := by rfl

private lemma bddAbove_scaledCutFuzzySet_image (F : ℝ → Set ℝ) (y : ℝ) :
    BddAbove ((fun α ↦ scaledCutFuzzySet α (F α) y) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨α, ⟨_, hα1⟩, rfl⟩
  dsimp only
  by_cases hy : y ∈ F α
  · rw [scaledCutFuzzySet_of_mem α hy]; exact hα1
  · rw [scaledCutFuzzySet_of_notMem α hy]; exact zero_le_one

private lemma bddAbove_levelFuzzyInterval_image (L U : ℝ → ℝ) (y : ℝ) :
    BddAbove ((fun α ↦ levelFuzzyInterval (L α) (U α) α y) '' Set.Icc (0 : ℝ) 1) := by
  simpa only [← scaledCutFuzzySet_Icc_eq_levelFuzzyInterval] using
    bddAbove_scaledCutFuzzySet_image (fun α ↦ Set.Icc (L α) (U α)) y

/-- Resolution identity via scaled weak `α`-cuts: every unit-interval-valued membership function
`μ : ℝ → ℝ` equals the pointwise supremum over `α ∈ [0, 1]` of
`scaledCutFuzzySet α (weakAlphaCut μ α)`. -/
theorem eq_sSup_scaledCutFuzzySet_weakAlphaCut {μ : ℝ → ℝ}
    (hμ : IsUnitIntervalValued μ Set.univ) (y : ℝ) :
    μ y = sSup ((fun α ↦ scaledCutFuzzySet α (weakAlphaCut μ α) y) '' Set.Icc (0 : ℝ) 1) := by
  have hy0 : 0 ≤ μ y := hμ.nonneg (Set.mem_univ y)
  have hy1 : μ y ≤ 1 := hμ.le_one (Set.mem_univ y)
  apply le_antisymm
  · have hmem : μ y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
    have hle := le_csSup (bddAbove_scaledCutFuzzySet_image (weakAlphaCut μ) y) ⟨μ y, hmem, rfl⟩
    dsimp only at hle
    rwa [scaledCutFuzzySet_of_mem (μ y) (mem_weakAlphaCut_iff.mpr le_rfl)] at hle
  · refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨α, _, rfl⟩
    dsimp only
    by_cases hy : y ∈ weakAlphaCut μ α
    · rw [scaledCutFuzzySet_of_mem α hy]; exact mem_weakAlphaCut_iff.mp hy
    · rw [scaledCutFuzzySet_of_notMem α hy]; exact hy0

/-- Resolution identity via crisp characteristic functions of weak `α`-cuts: every
unit-interval-valued membership function `μ : ℝ → ℝ` satisfies
`μ y = sSup ((fun α ↦ α * crispCharFun (weakAlphaCut μ α) y) '' Set.Icc 0 1)`. -/
theorem eq_sSup_mul_crispCharFun_weakAlphaCut {μ : ℝ → ℝ}
    (hμ : IsUnitIntervalValued μ Set.univ) (y : ℝ) :
    μ y = sSup ((fun α ↦ α * crispCharFun (weakAlphaCut μ α) y) '' Set.Icc (0 : ℝ) 1) := by
  simpa only [scaledCutFuzzySet_eq_mul_crispCharFun] using
    eq_sSup_scaledCutFuzzySet_weakAlphaCut hμ y

private lemma eq_fuzzyOfIntervalCuts_of_alphaCut_eq_Icc {μ L U : ℝ → ℝ}
    (hμ : IsUnitIntervalValued μ Set.univ)
    (hcut : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc (0 : ℝ) 1 → alphaCut μ Set.univ α = Set.Icc (L α) (U α)) :
    μ = fuzzyOfIntervalCuts L U := by
  ext y
  rw [eq_sSup_scaledCutFuzzySet_weakAlphaCut hμ y, fuzzyOfIntervalCuts_apply]
  congr 1
  refine Set.image_congr fun α hα ↦ ?_
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simp [levelFuzzyInterval]
  · rw [weakAlphaCut_eq_alphaCut_of_pos μ hα_pos, hcut hα,
      scaledCutFuzzySet_Icc_eq_levelFuzzyInterval]

/-- For any endpoint functions `L, U : ℝ → ℝ`, `fuzzyOfIntervalCuts L U` is unit-interval-valued on
`ℝ`. -/
theorem isUnitIntervalValued_fuzzyOfIntervalCuts (L U : ℝ → ℝ) :
    IsUnitIntervalValued (fuzzyOfIntervalCuts L U) Set.univ := by
  refine ⟨fun y _ ↦ ⟨?_, ?_⟩⟩
  · have hle := le_csSup (bddAbove_levelFuzzyInterval_image L U y)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    dsimp only at hle
    rw [levelFuzzyInterval] at hle
    simpa [fuzzyOfIntervalCuts_apply] using hle
  · refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨α, ⟨_, hα1⟩, rfl⟩
    dsimp only
    by_cases hy : y ∈ Set.Icc (L α) (U α)
    · rw [levelFuzzyInterval_of_mem hy]; exact hα1
    · rw [levelFuzzyInterval_of_notMem hy]; exact zero_le_one

private lemma le_L_of_le_fuzzyOfIntervalCuts {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hL_mono : MonotoneOn L (Set.Icc 0 1))
    {α y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hle : α ≤ fuzzyOfIntervalCuts L U y) :
    L α ≤ y := by
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1⟩
  by_contra hlt
  have h_mem : {β : ℝ | y < L β} ∈ nhdsWithin α (Set.Icc 0 1) :=
    (hL_cont α hα_mem) (isOpen_Ioi.mem_nhds (not_le.mp hlt))
  obtain ⟨u, hu_nhds, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h_mem
  obtain ⟨a, b, ⟨haα, hαb⟩, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu_nhds
  let c := (max 0 a + α) / 2
  have hc_def : c = (max 0 a + α) / 2 := rfl
  have hc0 : 0 ≤ c := by linarith [le_max_left (0 : ℝ) a]
  have hc_lt : c < α := by linarith [max_lt hα0 haα]
  have hsup_le : fuzzyOfIntervalCuts L U y ≤ c := by
    rw [fuzzyOfIntervalCuts_apply]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨β, hβ_mem, rfl⟩; dsimp only
    by_cases hβc : β ≤ c
    · by_cases hyβ : y ∈ Set.Icc (L β) (U β)
      · rw [levelFuzzyInterval_of_mem hyβ]; exact hβc
      · rw [levelFuzzyInterval_of_notMem hyβ]; exact hc0
    · have hy_not : y ∉ Set.Icc (L β) (U β) := fun hyβ ↦ by
        by_cases hβα : β ≤ α
        · have ha_lt : a < β := by linarith [le_max_right (0 : ℝ) a, not_le.mp hβc]
          exact not_lt_of_ge hyβ.1 (hu_sub ⟨hab_sub ⟨ha_lt, hβα.trans_lt hαb⟩, hβ_mem⟩)
        · linarith [hyβ.1, hL_mono hα_mem hβ_mem (not_le.mp hβα).le, not_le.mp hlt]
      rw [levelFuzzyInterval_of_notMem hy_not]; exact hc0
  linarith

/-- Interval-cut reconstruction for positive levels: if `L` is continuous and monotone on `[0, 1]`
and `U` is continuous and antitone on `[0, 1]`, then for every `α ∈ (0, 1]`,
`weakAlphaCut (fuzzyOfIntervalCuts L U) α = Set.Icc (L α) (U α)`. -/
theorem weakAlphaCut_fuzzyOfIntervalCuts_eq_Icc {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hL_mono : MonotoneOn L (Set.Icc 0 1)) (hU_anti : AntitoneOn U (Set.Icc 0 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    weakAlphaCut (fuzzyOfIntervalCuts L U) α = Set.Icc (L α) (U α) := by
  ext y
  rw [mem_weakAlphaCut_iff]
  refine ⟨fun hle ↦ ⟨le_L_of_le_fuzzyOfIntervalCuts hL_cont hL_mono hα0 hα1 hle, ?_⟩, fun hy ↦ ?_⟩
  · have hneg_eq : fuzzyOfIntervalCuts (fun β ↦ -U β) (fun β ↦ -L β) (-y) =
        fuzzyOfIntervalCuts L U y := by
      simp only [fuzzyOfIntervalCuts_apply]
      congr 1; refine Set.image_congr fun β _ ↦ ?_
      have hiff : -y ∈ Set.Icc (-U β) (-L β) ↔ y ∈ Set.Icc (L β) (U β) := by
        simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hyβ : y ∈ Set.Icc (L β) (U β)
      · rw [levelFuzzyInterval_of_mem (hiff.mpr hyβ), levelFuzzyInterval_of_mem hyβ]
      · rw [levelFuzzyInterval_of_notMem (mt hiff.mp hyβ), levelFuzzyInterval_of_notMem hyβ]
    have hneg_le := le_L_of_le_fuzzyOfIntervalCuts hU_cont.neg hU_anti.neg hα0 hα1
      (hneg_eq.symm ▸ hle)
    change -U α ≤ -y at hneg_le
    linarith
  · rw [fuzzyOfIntervalCuts_apply]
    have hle := le_csSup (bddAbove_levelFuzzyInterval_image L U y) ⟨α, ⟨hα0.le, hα1⟩, rfl⟩
    dsimp only at hle
    rwa [levelFuzzyInterval_of_mem hy] at hle

/-- Topological interval-cut reconstruction across all `α ∈ [0, 1]`: if `L` is continuous and
monotone on `[0, 1]`, `U` is continuous and antitone on `[0, 1]`, and `L α ≤ U α` for all
`α ∈ [0, 1]`, then `alphaCut (fuzzyOfIntervalCuts L U) Set.univ α = Set.Icc (L α) (U α)` for every
`α ∈ [0, 1]`. -/
theorem alphaCut_fuzzyOfIntervalCuts_eq_Icc {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hL_mono : MonotoneOn L (Set.Icc 0 1)) (hU_anti : AntitoneOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (fuzzyOfIntervalCuts L U) Set.univ α = Set.Icc (L α) (U α) := by
  by_cases hα : 0 < α
  · rw [← weakAlphaCut_eq_alphaCut_of_pos _ hα]
    exact weakAlphaCut_fuzzyOfIntervalCuts_eq_Icc hL_cont hU_cont hL_mono hU_anti hα hα1
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hα) hα0
    rw [alphaCut_zero]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine Set.Subset.antisymm ?_ ?_
    · refine isClosed_Icc.closure_subset_iff.mpr fun z hz ↦ ?_
      rw [mem_fuzzySupport, fuzzyOfIntervalCuts_apply] at hz
      obtain ⟨_, ⟨β, hβ_mem, rfl⟩, hpos⟩ :=
        exists_lt_of_lt_csSup ((Set.nonempty_Icc.mpr zero_le_one).image _) hz.2
      dsimp only at hpos
      have hzβ : z ∈ Set.Icc (L β) (U β) := by
        by_contra hnot; rw [levelFuzzyInterval_of_notMem hnot] at hpos; exact lt_irrefl 0 hpos
      exact ⟨(hL_mono h0_mem hβ_mem hβ_mem.1).trans hzβ.1,
        hzβ.2.trans (hU_anti h0_mem hβ_mem hβ_mem.1)⟩
    · intro y hy
      have ht_ex : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * L 0 + t * U 0 = y := by
        by_cases h_eq : L 0 = U 0
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm (hy.2.trans h_eq.symm.le) hy.1]⟩
        · have hlt0 : L 0 < U 0 := lt_of_le_of_ne (hLU 0 h0_mem) h_eq
          refine ⟨(y - L 0) / (U 0 - L 0),
            ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt0).le,
              (div_le_one (sub_pos.mpr hlt0)).mpr (by linarith [hy.2])⟩, ?_⟩
          have hne0 : U 0 - L 0 ≠ 0 := (sub_pos.mpr hlt0).ne'
          field_simp; ring
      obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := ht_ex
      let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hβ_pos : ∀ n, 0 < β n := fun n ↦ by positivity
      have hβ_mem : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
        ⟨(hβ_pos n).le, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)⟩
      let seq : ℕ → ℝ := fun n ↦ (1 - t) * L (β n) + t * U (β n)
      have hseq_mem : ∀ n, seq n ∈ fuzzySupport (fuzzyOfIntervalCuts L U) Set.univ := by
        intro n
        have hLU_n : L (β n) ≤ U (β n) := hLU (β n) (hβ_mem n)
        have hIcc_n : seq n ∈ Set.Icc (L (β n)) (U (β n)) := by
          have h1 := mul_le_mul_of_nonneg_left hLU_n ht0
          have h2 := mul_le_mul_of_nonneg_left hLU_n (sub_nonneg.mpr ht1)
          exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
        have hge : β n ≤ fuzzyOfIntervalCuts L U (seq n) := by
          rw [fuzzyOfIntervalCuts_apply]
          have hle := le_csSup (bddAbove_levelFuzzyInterval_image L U (seq n))
            ⟨β n, hβ_mem n, rfl⟩
          dsimp only at hle
          rwa [levelFuzzyInterval_of_mem hIcc_n] at hle
        exact ⟨Set.mem_univ _, (hβ_pos n).trans_le hge⟩
      have hβ_tend : Filter.Tendsto β Filter.atTop (nhdsWithin 0 (Set.Icc 0 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within β
          tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hβ_mem)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds y) := by
        rw [← hty]
        exact (((hL_cont 0 h0_mem).tendsto.comp hβ_tend).const_mul (1 - t)).add
          (((hU_cont 0 h0_mem).tendsto.comp hβ_tend).const_mul t)
      exact mem_closure_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)

/-- Minkowski sum of nonempty closed real intervals:
`Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d)`. -/
theorem Icc_add_Icc_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) :=
  Set.Icc_add_Icc hab hcd

/-- Minkowski difference of nonempty closed real intervals:
`Set.Icc a b - Set.Icc c d = Set.Icc (a - d) (b - c)`. -/
theorem Icc_sub_Icc_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b - Set.Icc c d = Set.Icc (a - d) (b - c) :=
  Set.Icc_sub_Icc hab hcd

/-- Positive scalar multiple of a closed real interval: for `0 < k`,
`k • Set.Icc a b = Set.Icc (k * a) (k * b)`. -/
theorem smul_Icc_of_pos {k a b : ℝ} (hk : 0 < k) :
    k • Set.Icc a b = Set.Icc (k * a) (k * b) :=
  LinearOrderedField.smul_Icc hk

/-- Negative scalar multiple of a closed real interval: for `k < 0`,
`k • Set.Icc a b = Set.Icc (k * b) (k * a)`. -/
theorem smul_Icc_of_neg {k a b : ℝ} (hk : k < 0) :
    k • Set.Icc a b = Set.Icc (k * b) (k * a) := by
  ext y
  simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_Icc]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxy⟩ ↦ hxy ▸ ⟨mul_le_mul_of_nonpos_left hxb hk.le,
    mul_le_mul_of_nonpos_left hax hk.le⟩, fun ⟨hkb, hka⟩ ↦ ⟨y / k, ⟨?_, ?_⟩,
      mul_div_cancel₀ y hk.ne⟩⟩
  · rw [le_div_iff_of_neg hk, mul_comm]; exact hka
  · rw [div_le_iff_of_neg hk, mul_comm]; exact hkb

/-- Zero scalar multiple of a nonempty closed real interval: for `a ≤ b`,
`(0 : ℝ) • Set.Icc a b = Set.Icc 0 0`. -/
theorem zero_smul_Icc {a b : ℝ} (hab : a ≤ b) :
    (0 : ℝ) • Set.Icc a b = Set.Icc 0 0 := by
  ext y
  simp only [Set.mem_smul_set, zero_smul, Set.Icc_self, Set.mem_singleton_iff, exists_and_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨⟨a, le_rfl, hab⟩, hy.symm⟩⟩

/-- Minkowski product of nonnegative nonempty closed real intervals: for `0 ≤ a ≤ b` and
`0 ≤ c ≤ d`, `Set.Icc a b * Set.Icc c d = Set.Icc (a * c) (b * d)`. -/
theorem Icc_mul_Icc_of_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) :
    Set.Icc a b * Set.Icc c d = Set.Icc (a * c) (b * d) := by
  ext z
  simp only [Set.mem_mul, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    exact ⟨mul_le_mul hax hcy hc (ha.trans hax), mul_le_mul hxb hyd (hc.trans hcy) (ha.trans hab)⟩
  · rintro ⟨hacz, hzbd⟩
    rcases le_total z (b * c) with hzbc | hbcz
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hz0 : z = 0 := le_antisymm (by simpa using hzbc) (by simpa using hacz)
        exact ⟨a, ⟨le_rfl, hab⟩, 0, ⟨le_rfl, hcd⟩, by simp [hz0]⟩
      · refine ⟨z / c, ⟨(le_div_iff₀ hc_pos).mpr hacz, (div_le_iff₀ hc_pos).mpr hzbc⟩,
          c, ⟨le_rfl, hcd⟩, div_mul_cancel₀ z hc_pos.ne'⟩
    · rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
      · have hz0 : z = 0 := le_antisymm (by simpa [← hb0] using hzbd) (by simpa [← hb0] using hbcz)
        exact ⟨b, ⟨hab, le_rfl⟩, d, ⟨hcd, le_rfl⟩, by simp [← hb0, hz0]⟩
      · refine ⟨b, ⟨hab, le_rfl⟩, z / b,
          ⟨(le_div_iff₀ hb_pos).mpr (by rwa [mul_comm]),
            (div_le_iff₀ hb_pos).mpr (by rwa [mul_comm])⟩,
          mul_div_cancel₀ z hb_pos.ne'⟩

/-- Minkowski quotient of a nonnegative nonempty closed interval by a strictly positive closed
interval: for `0 ≤ a ≤ b` and `0 < c ≤ d`, `Set.Icc a b / Set.Icc c d = Set.Icc (a / d) (b / c)`. -/
theorem Icc_div_Icc_of_pos {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Set.Icc a b / Set.Icc c d = Set.Icc (a / d) (b / c) := by
  have hd : 0 < d := hc.trans_le hcd
  have hinv : (Set.Icc c d)⁻¹ = Set.Icc d⁻¹ c⁻¹ := by
    ext y
    simp only [Set.mem_inv, Set.mem_Icc]
    constructor
    · rintro ⟨hcy, hyd⟩
      exact ⟨by simpa [inv_inv] using inv_anti₀ (hc.trans_le hcy) hyd,
        by simpa [inv_inv] using inv_anti₀ hc hcy⟩
    · rintro ⟨hdy, hyc⟩
      have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
      exact ⟨by simpa [inv_inv] using inv_anti₀ (hd_inv.trans_le hdy) hyc,
        by simpa [inv_inv] using inv_anti₀ hd_inv hdy⟩
  rw [div_eq_mul_inv, hinv, Icc_mul_Icc_of_nonneg ha hab (inv_nonneg.mpr hd.le) (inv_anti₀ hc hcd),
    ← div_eq_mul_inv, ← div_eq_mul_inv]

end DecompositionAndIntervals

/-! ### Subsection 3.7: Family Ω, Signed Distance, Minkowski Fuzzy Operations, and Erratum 1 -/

section SignedDistanceAndOperations

/-- The crisp signed distance `d₀(a, 0) = a` from a real number `a` to the origin `0`. -/
def crispSignedDist (a : ℝ) : ℝ := a

lemma crispSignedDist_def (a : ℝ) : crispSignedDist a = a := by rfl

@[simp, grind =] lemma crispSignedDist_apply (a : ℝ) : crispSignedDist a = a := by rfl

/-- The signed distance `(d₀(a, 0) + d₀(b, 0)) / 2` of a crisp interval `[a, b]` to `0`. -/
noncomputable def intervalSignedDist (a b : ℝ) : ℝ :=
  (crispSignedDist a + crispSignedDist b) / 2

lemma intervalSignedDist_def (a b : ℝ) :
    intervalSignedDist a b = (crispSignedDist a + crispSignedDist b) / 2 := by rfl

@[simp, grind =] lemma intervalSignedDist_apply (a b : ℝ) :
    intervalSignedDist a b = (a + b) / 2 := by rfl

/-- The signed distance `(c + d) / 2` of an `α`-level fuzzy interval `[c_α, d_α]` to `fuzzyZero`. -/
noncomputable def levelIntervalSignedDist (c d : ℝ) : ℝ → ℝ :=
  Function.const ℝ ((c + d) / 2)

lemma levelIntervalSignedDist_def (c d α : ℝ) :
    levelIntervalSignedDist c d α = (c + d) / 2 := by rfl

@[simp, grind =] lemma levelIntervalSignedDist_apply (c d α : ℝ) :
    levelIntervalSignedDist c d α = (c + d) / 2 := by rfl

/-- Mean value integral identity for `levelIntervalSignedDist` along endpoint curves `L, U : ℝ → ℝ`
over `[0, 1]`. -/
theorem integral_levelIntervalSignedDist (L U : ℝ → ℝ) :
    (∫ α in (0 : ℝ)..1, levelIntervalSignedDist (L α) (U α) α) =
      (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, (L α + U α) := by
  have hrew : (fun α ↦ levelIntervalSignedDist (L α) (U α) α) =
      fun α ↦ (1 / 2 : ℝ) * (L α + U α) := by ext α; simp [div_eq_inv_mul]
  rw [hrew, intervalIntegral.integral_const_mul]

/-- Canonical lower endpoint `sInf (alphaCut μ Set.univ α)` of the topological `α`-cut of `μ`. -/
noncomputable def cutLower (μ : ℝ → ℝ) (α : ℝ) : ℝ := sInf (alphaCut μ Set.univ α)

lemma cutLower_def (μ : ℝ → ℝ) (α : ℝ) : cutLower μ α = sInf (alphaCut μ Set.univ α) := by rfl

/-- Canonical upper endpoint `sSup (alphaCut μ Set.univ α)` of the topological `α`-cut of `μ`. -/
noncomputable def cutUpper (μ : ℝ → ℝ) (α : ℝ) : ℝ := sSup (alphaCut μ Set.univ α)

lemma cutUpper_def (μ : ℝ → ℝ) (α : ℝ) : cutUpper μ α = sSup (alphaCut μ Set.univ α) := by rfl

private lemma cutLower_of_alphaCut_eq_Icc {μ : ℝ → ℝ} {α a b : ℝ}
    (hcut : alphaCut μ Set.univ α = Set.Icc a b) (hab : a ≤ b) : cutLower μ α = a := by
  rw [cutLower_def, hcut, csInf_Icc hab]

private lemma cutUpper_of_alphaCut_eq_Icc {μ : ℝ → ℝ} {α a b : ℝ}
    (hcut : alphaCut μ Set.univ α = Set.Icc a b) (hab : a ≤ b) : cutUpper μ α = b := by
  rw [cutUpper_def, hcut, csSup_Icc hab]

/-- Yao and Wu's family `Ω` of unit-interval-valued fuzzy sets on `ℝ` whose topological `α`-cuts on
`[0, 1]` are nonempty closed intervals `[cutLower μ α, cutUpper μ α]` with continuous endpoint
functions on `[0, 1]` reconstructing `μ` via `fuzzyOfIntervalCuts`. -/
class IsContinuousIntervalFuzzySet (μ : ℝ → ℝ) : Prop
    extends IsUnitIntervalValued μ Set.univ where
  /-- Continuity of the lower `α`-cut endpoint `cutLower μ` on `[0, 1]`. -/
  continuousOn_cutLower : ContinuousOn (cutLower μ) (Set.Icc 0 1)
  /-- Continuity of the upper `α`-cut endpoint `cutUpper μ` on `[0, 1]`. -/
  continuousOn_cutUpper : ContinuousOn (cutUpper μ) (Set.Icc 0 1)
  /-- Nonemptiness inequality `cutLower μ α ≤ cutUpper μ α` for all `α ∈ [0, 1]`. -/
  cutLower_le_cutUpper : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc (0 : ℝ) 1 → cutLower μ α ≤ cutUpper μ α
  /-- Closed-interval characterization of `alphaCut μ Set.univ α` for all `α ∈ [0, 1]`. -/
  alphaCut_eq_Icc :
    ∀ ⦃α : ℝ⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      alphaCut μ Set.univ α = Set.Icc (cutLower μ α) (cutUpper μ α)
  /-- Exact supremum reconstruction of `μ` from its interval cuts on `[0, 1]`. -/
  eq_fuzzyOfIntervalCuts : μ = fuzzyOfIntervalCuts (cutLower μ) (cutUpper μ)

/-- For every `μ` satisfying `IsContinuousIntervalFuzzySet μ`, `cutLower μ` is monotone on
`[0, 1]`. -/
theorem IsContinuousIntervalFuzzySet.monotoneOn_cutLower {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) : MonotoneOn (cutLower μ) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  have hsub := alphaCut_antitone μ Set.univ h₁₂
  rw [hμ.alphaCut_eq_Icc hα₁, hμ.alphaCut_eq_Icc hα₂] at hsub
  exact (hsub ⟨le_rfl, hμ.cutLower_le_cutUpper hα₂⟩).1

/-- For every `μ` satisfying `IsContinuousIntervalFuzzySet μ`, `cutUpper μ` is antitone on
`[0, 1]`. -/
theorem IsContinuousIntervalFuzzySet.antitoneOn_cutUpper {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) : AntitoneOn (cutUpper μ) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  have hsub := alphaCut_antitone μ Set.univ h₁₂
  rw [hμ.alphaCut_eq_Icc hα₁, hμ.alphaCut_eq_Icc hα₂] at hsub
  exact (hsub ⟨hμ.cutLower_le_cutUpper hα₂, le_rfl⟩).2

/-- Two members of `IsContinuousIntervalFuzzySet` with identical `cutLower` and `cutUpper` on
`[0, 1]` are equal. -/
theorem IsContinuousIntervalFuzzySet.ext_cuts {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (hL : ∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower μ₁ α = cutLower μ₂ α)
    (hU : ∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper μ₁ α = cutUpper μ₂ α) : μ₁ = μ₂ := by
  rw [h₁.eq_fuzzyOfIntervalCuts, h₂.eq_fuzzyOfIntervalCuts]
  ext y; simp only [fuzzyOfIntervalCuts_apply]
  exact congr_arg sSup (Set.image_congr fun α hα ↦ by rw [hL α hα, hU α hα])

private lemma mk_isContinuousIntervalFuzzySet {μ L U : ℝ → ℝ}
    (hval : IsUnitIntervalValued μ Set.univ)
    (hLc : ContinuousOn L (Set.Icc 0 1)) (hUc : ContinuousOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α)
    (hcut : ∀ α ∈ Set.Icc (0 : ℝ) 1, alphaCut μ Set.univ α = Set.Icc (L α) (U α)) :
    IsContinuousIntervalFuzzySet μ := by
  have hL : ∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower μ α = L α :=
    fun α hα ↦ cutLower_of_alphaCut_eq_Icc (hcut α hα) (hLU α hα)
  have hU : ∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper μ α = U α :=
    fun α hα ↦ cutUpper_of_alphaCut_eq_Icc (hcut α hα) (hLU α hα)
  have hcut' : ∀ ⦃α : ℝ⦄, α ∈ Set.Icc (0 : ℝ) 1 →
      alphaCut μ Set.univ α = Set.Icc (cutLower μ α) (cutUpper μ α) :=
    fun α hα ↦ by rw [hL α hα, hU α hα, hcut α hα]
  exact
    { toIsUnitIntervalValued := hval
      continuousOn_cutLower := hLc.congr hL
      continuousOn_cutUpper := hUc.congr hU
      cutLower_le_cutUpper := fun α hα ↦ by rw [hL α hα, hU α hα]; exact hLU α hα
      alphaCut_eq_Icc := hcut'
      eq_fuzzyOfIntervalCuts := eq_fuzzyOfIntervalCuts_of_alphaCut_eq_Icc hval hcut' }

/-- Lower endpoint recovery for `fuzzyOfIntervalCuts L U` at `α ∈ [0, 1]`. -/
theorem cutLower_fuzzyOfIntervalCuts {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hL_mono : MonotoneOn L (Set.Icc 0 1)) (hU_anti : AntitoneOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzyOfIntervalCuts L U) α = L α :=
  cutLower_of_alphaCut_eq_Icc
    (alphaCut_fuzzyOfIntervalCuts_eq_Icc hL_cont hU_cont hL_mono hU_anti hLU hα.1 hα.2)
    (hLU α hα)

/-- Upper endpoint recovery for `fuzzyOfIntervalCuts L U` at `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzyOfIntervalCuts {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hL_mono : MonotoneOn L (Set.Icc 0 1)) (hU_anti : AntitoneOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzyOfIntervalCuts L U) α = U α :=
  cutUpper_of_alphaCut_eq_Icc
    (alphaCut_fuzzyOfIntervalCuts_eq_Icc hL_cont hU_cont hL_mono hU_anti hLU hα.1 hα.2)
    (hLU α hα)

/-- Any continuous monotone/antitone pair `(L, U)` on `[0, 1]` satisfying `L α ≤ U α` induces a
member `fuzzyOfIntervalCuts L U` of `IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyOfIntervalCuts {L U : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Set.Icc 0 1)) (hU_cont : ContinuousOn U (Set.Icc 0 1))
    (hL_mono : MonotoneOn L (Set.Icc 0 1)) (hU_anti : AntitoneOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α) :
    IsContinuousIntervalFuzzySet (fuzzyOfIntervalCuts L U) :=
  mk_isContinuousIntervalFuzzySet (isUnitIntervalValued_fuzzyOfIntervalCuts L U)
    hL_cont hU_cont hLU fun _ hα ↦
      alphaCut_fuzzyOfIntervalCuts_eq_Icc hL_cont hU_cont hL_mono hU_anti hLU hα.1 hα.2

/-- For `α ∈ [0, 1]`, the lower `α`-cut endpoint of `fuzzyPoint b` equals `b`. -/
theorem cutLower_fuzzyPoint (b : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzyPoint b) α = b :=
  cutLower_of_alphaCut_eq_Icc (alphaCut_fuzzyPoint_eq_Icc b hα.1 hα.2) le_rfl

/-- For `α ∈ [0, 1]`, the upper `α`-cut endpoint of `fuzzyPoint b` equals `b`. -/
theorem cutUpper_fuzzyPoint (b : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzyPoint b) α = b :=
  cutUpper_of_alphaCut_eq_Icc (alphaCut_fuzzyPoint_eq_Icc b hα.1 hα.2) le_rfl

/-- Every fuzzy point `fuzzyPoint b` belongs to `IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyPoint (b : ℝ) :
    IsContinuousIntervalFuzzySet (fuzzyPoint b) :=
  mk_isContinuousIntervalFuzzySet (isUnitIntervalValued_fuzzyPoint b)
    continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
    (fun _ hα ↦ alphaCut_fuzzyPoint_eq_Icc b hα.1 hα.2)

/-- The fuzzy origin `fuzzyZero` belongs to `IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyZero : IsContinuousIntervalFuzzySet fuzzyZero := by
  rw [fuzzyZero_def]; exact isContinuousIntervalFuzzySet_fuzzyPoint 0

/-- For `β₁ < β₂ < β₃` and `α ∈ [0, 1]`, the lower `α`-cut endpoint of
`triangularMembership β₁ β₂ β₃` is `β₁ + (β₂ - β₁) * α`. -/
theorem cutLower_triangularMembership {β₁ β₂ β₃ α : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (triangularMembership β₁ β₂ β₃) α = β₁ + (β₂ - β₁) * α :=
  cutLower_of_alphaCut_eq_Icc (alphaCut_triangularMembership_univ_eq_Icc h₁₂ h₂₃ hα.1 hα.2)
    (by nlinarith [hα.1, hα.2])

/-- For `β₁ < β₂ < β₃` and `α ∈ [0, 1]`, the upper `α`-cut endpoint of
`triangularMembership β₁ β₂ β₃` is `β₃ - (β₃ - β₂) * α`. -/
theorem cutUpper_triangularMembership {β₁ β₂ β₃ α : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (triangularMembership β₁ β₂ β₃) α = β₃ - (β₃ - β₂) * α :=
  cutUpper_of_alphaCut_eq_Icc (alphaCut_triangularMembership_univ_eq_Icc h₁₂ h₂₃ hα.1 hα.2)
    (by nlinarith [hα.1, hα.2])

/-- Every triangular fuzzy number `triangularMembership β₁ β₂ β₃` (`β₁ < β₂ < β₃`) belongs to
`IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_triangularMembership {β₁ β₂ β₃ : ℝ}
    (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) :
    IsContinuousIntervalFuzzySet (triangularMembership β₁ β₂ β₃) :=
  mk_isContinuousIntervalFuzzySet (L := fun α ↦ β₁ + (β₂ - β₁) * α)
    (U := fun α ↦ β₃ - (β₃ - β₂) * α)
    (isUnitIntervalValued_triangularMembership_univ h₁₂ h₂₃)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    (fun _ hα ↦ by nlinarith [hα.1, hα.2])
    (fun _ hα ↦ alphaCut_triangularMembership_univ_eq_Icc h₁₂ h₂₃ hα.1 hα.2)

/-- Non-tautology witness: the identically-zero membership function does not belong to
`IsContinuousIntervalFuzzySet`. -/
theorem exists_not_isContinuousIntervalFuzzySet :
    ∃ μ : ℝ → ℝ, ¬ IsContinuousIntervalFuzzySet μ := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hempty : alphaCut (fun _ : ℝ ↦ (0 : ℝ)) Set.univ 1 = ∅ := by
    rw [alphaCut_of_pos one_pos]; ext y; simp
  rw [h.alphaCut_eq_Icc h1_mem] at hempty
  exact (Set.nonempty_Icc.mpr (h.cutLower_le_cutUpper h1_mem)).ne_empty hempty

/-- The Yao–Wu signed distance `(1 / 2) * ∫ α in 0..1, (cutLower μ α + cutUpper μ α)` of a fuzzy
set `μ : ℝ → ℝ` to `fuzzyZero`. -/
noncomputable def signedDist (μ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, (cutLower μ α + cutUpper μ α)

lemma signedDist_def (μ : ℝ → ℝ) :
    signedDist μ = (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, (cutLower μ α + cutUpper μ α) := by rfl

/-- Integral representation of `signedDist μ` as the mean over `α ∈ [0, 1]` of
`intervalSignedDist (cutLower μ α) (cutUpper μ α)`. -/
theorem signedDist_eq_integral_intervalSignedDist (μ : ℝ → ℝ) :
    signedDist μ = ∫ α in (0 : ℝ)..1, intervalSignedDist (cutLower μ α) (cutUpper μ α) := by
  rw [signedDist_def]
  have hrew : (fun α ↦ intervalSignedDist (cutLower μ α) (cutUpper μ α)) =
      fun α ↦ (1 / 2 : ℝ) * (cutLower μ α + cutUpper μ α) := by ext α; simp [div_eq_inv_mul]
  rw [hrew, intervalIntegral.integral_const_mul]

/-- The signed distance of `fuzzyPoint b` to `fuzzyZero` equals `b`. -/
@[simp, grind =] theorem signedDist_fuzzyPoint (b : ℝ) : signedDist (fuzzyPoint b) = b := by
  rw [signedDist_def]
  have hcongr : Set.EqOn
      (fun α ↦ cutLower (fuzzyPoint b) α + cutUpper (fuzzyPoint b) α)
      (fun _ ↦ 2 * b) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα; dsimp only
    rw [cutLower_fuzzyPoint b hα, cutUpper_fuzzyPoint b hα]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; ring

/-- The signed distance of `fuzzyZero` to itself is `0`. -/
@[simp, grind =] theorem signedDist_fuzzyZero : signedDist fuzzyZero = 0 := by
  rw [fuzzyZero_def, signedDist_fuzzyPoint]

/-- If `μ` belongs to `IsContinuousIntervalFuzzySet` and `0 < cutLower μ α` for all `α ∈ [0, 1]`,
then `0 < signedDist μ`. -/
theorem signedDist_pos_of_cutLower_pos {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ)
    (hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ α) : 0 < signedDist μ := by
  rw [signedDist_def]
  have hint : IntervalIntegrable (fun α ↦ cutLower μ α + cutUpper μ α) MeasureTheory.volume 0 1 :=
    (hμ.continuousOn_cutLower.add hμ.continuousOn_cutUpper).intervalIntegrable_of_Icc zero_le_one
  have h_on : ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 < cutLower μ α + cutUpper μ α := fun α hα ↦ by
    have hα_mem := Set.Ioo_subset_Icc_self hα
    linarith [hpos α hα_mem, hμ.cutLower_le_cutUpper hα_mem]
  linarith [intervalIntegral.intervalIntegral_pos_of_pos_on hint h_on zero_lt_one]

/-- Closed-form Yao–Wu signed distance of a triangular fuzzy number: for `β₁ < β₂ < β₃`,
`signedDist (triangularMembership β₁ β₂ β₃) = (1 / 4) * (β₁ + 2 * β₂ + β₃)`. -/
theorem signedDist_triangularMembership {β₁ β₂ β₃ : ℝ} (h₁₂ : β₁ < β₂) (h₂₃ : β₂ < β₃) :
    signedDist (triangularMembership β₁ β₂ β₃) = (1 / 4 : ℝ) * (β₁ + 2 * β₂ + β₃) := by
  rw [signedDist_def]
  have hcongr : Set.EqOn
      (fun α ↦ cutLower (triangularMembership β₁ β₂ β₃) α +
        cutUpper (triangularMembership β₁ β₂ β₃) α)
      (fun α ↦ (β₁ + β₃) + (2 * β₂ - β₁ - β₃) * α) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα; dsimp only
    rw [cutLower_triangularMembership h₁₂ h₂₃ hα, cutUpper_triangularMembership h₁₂ h₂₃ hα]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Minkowski-cut fuzzy addition of two real membership functions `μ₁, μ₂ : ℝ → ℝ`. -/
noncomputable def fuzzyAdd (μ₁ μ₂ : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
    (alphaCut μ₁ Set.univ α + alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzyAdd_def (μ₁ μ₂ : ℝ → ℝ) :
    fuzzyAdd μ₁ μ₂ = fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
      (alphaCut μ₁ Set.univ α + alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Minkowski-cut fuzzy subtraction of two real membership functions `μ₁, μ₂ : ℝ → ℝ`. -/
noncomputable def fuzzySub (μ₁ μ₂ : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
    (alphaCut μ₁ Set.univ α - alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzySub_def (μ₁ μ₂ : ℝ → ℝ) :
    fuzzySub μ₁ μ₂ = fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
      (alphaCut μ₁ Set.univ α - alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Minkowski-cut scalar multiplication of a real membership function `μ : ℝ → ℝ` by `k : ℝ`. -/
noncomputable def fuzzySMul (k : ℝ) (μ : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α (k • alphaCut μ Set.univ α) y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzySMul_def (k : ℝ) (μ : ℝ → ℝ) :
    fuzzySMul k μ =
      fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α (k • alphaCut μ Set.univ α) y) ''
        Set.Icc (0 : ℝ) 1) := by rfl

/-- Minkowski-cut fuzzy multiplication of two real membership functions `μ₁, μ₂ : ℝ → ℝ`. -/
noncomputable def fuzzyMul (μ₁ μ₂ : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
    (alphaCut μ₁ Set.univ α * alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzyMul_def (μ₁ μ₂ : ℝ → ℝ) :
    fuzzyMul μ₁ μ₂ = fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
      (alphaCut μ₁ Set.univ α * alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Minkowski-cut fuzzy division of two real membership functions `μ₁, μ₂ : ℝ → ℝ`. -/
noncomputable def fuzzyDiv (μ₁ μ₂ : ℝ → ℝ) : ℝ → ℝ :=
  fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
    (alphaCut μ₁ Set.univ α / alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1)

lemma fuzzyDiv_def (μ₁ μ₂ : ℝ → ℝ) :
    fuzzyDiv μ₁ μ₂ = fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α
      (alphaCut μ₁ Set.univ α / alphaCut μ₂ Set.univ α) y) '' Set.Icc (0 : ℝ) 1) := by rfl

private lemma sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts {F : ℝ → Set ℝ} {L U : ℝ → ℝ}
    (hF : ∀ α ∈ Set.Icc (0 : ℝ) 1, F α = Set.Icc (L α) (U α)) :
    (fun y ↦ sSup ((fun α ↦ scaledCutFuzzySet α (F α) y) '' Set.Icc (0 : ℝ) 1)) =
      fuzzyOfIntervalCuts L U := by
  ext y; rw [fuzzyOfIntervalCuts_apply]
  exact congr_arg sSup (Set.image_congr fun α hα ↦ by
    rw [hF α hα, scaledCutFuzzySet_Icc_eq_levelFuzzyInterval])

private lemma intervalCuts_package {μ L U : ℝ → ℝ} (h_eq : μ = fuzzyOfIntervalCuts L U)
    (hLc : ContinuousOn L (Set.Icc 0 1)) (hUc : ContinuousOn U (Set.Icc 0 1))
    (hLm : MonotoneOn L (Set.Icc 0 1)) (hUa : AntitoneOn U (Set.Icc 0 1))
    (hLU : ∀ α ∈ Set.Icc (0 : ℝ) 1, L α ≤ U α) :
    IsContinuousIntervalFuzzySet μ ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower μ α = L α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper μ α = U α) := by
  subst h_eq
  exact ⟨isContinuousIntervalFuzzySet_fuzzyOfIntervalCuts hLc hUc hLm hUa hLU,
    fun _ hα ↦ cutLower_fuzzyOfIntervalCuts hLc hUc hLm hUa hLU hα,
    fun _ hα ↦ cutUpper_fuzzyOfIntervalCuts hLc hUc hLm hUa hLU hα⟩

/-- Interval-cut decomposition of `fuzzyAdd μ₁ μ₂` for `μ₁, μ₂` in
`IsContinuousIntervalFuzzySet`. -/
theorem fuzzyAdd_eq_fuzzyOfIntervalCuts {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    fuzzyAdd μ₁ μ₂ =
      fuzzyOfIntervalCuts (fun α ↦ cutLower μ₁ α + cutLower μ₂ α)
        (fun α ↦ cutUpper μ₁ α + cutUpper μ₂ α) := by
  rw [fuzzyAdd_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [h₁.alphaCut_eq_Icc hα, h₂.alphaCut_eq_Icc hα,
      Icc_add_Icc_eq (h₁.cutLower_le_cutUpper hα) (h₂.cutLower_le_cutUpper hα)]

private lemma fuzzyAdd_package {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    IsContinuousIntervalFuzzySet (fuzzyAdd μ₁ μ₂) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzyAdd μ₁ μ₂) α = cutLower μ₁ α + cutLower μ₂ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzyAdd μ₁ μ₂) α = cutUpper μ₁ α + cutUpper μ₂ α) :=
  intervalCuts_package (fuzzyAdd_eq_fuzzyOfIntervalCuts h₁ h₂)
    (h₁.continuousOn_cutLower.add h₂.continuousOn_cutLower)
    (h₁.continuousOn_cutUpper.add h₂.continuousOn_cutUpper)
    (h₁.monotoneOn_cutLower.add h₂.monotoneOn_cutLower)
    (h₁.antitoneOn_cutUpper.add h₂.antitoneOn_cutUpper)
    (fun _ hα ↦ add_le_add (h₁.cutLower_le_cutUpper hα) (h₂.cutLower_le_cutUpper hα))

/-- Closure of `IsContinuousIntervalFuzzySet` under `fuzzyAdd`. -/
theorem isContinuousIntervalFuzzySet_fuzzyAdd {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    IsContinuousIntervalFuzzySet (fuzzyAdd μ₁ μ₂) := (fuzzyAdd_package h₁ h₂).1

/-- Lower `α`-cut endpoint of `fuzzyAdd μ₁ μ₂` on `[0, 1]`. -/
theorem cutLower_fuzzyAdd {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzyAdd μ₁ μ₂) α = cutLower μ₁ α + cutLower μ₂ α :=
  (fuzzyAdd_package h₁ h₂).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzyAdd μ₁ μ₂` on `[0, 1]`. -/
theorem cutUpper_fuzzyAdd {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzyAdd μ₁ μ₂) α = cutUpper μ₁ α + cutUpper μ₂ α :=
  (fuzzyAdd_package h₁ h₂).2.2 α hα

/-- Interval-cut decomposition of `fuzzySub μ₁ μ₂` for `μ₁, μ₂` in
`IsContinuousIntervalFuzzySet`, with swapped subtrahend endpoints
`cutLower μ₁ α - cutUpper μ₂ α` and `cutUpper μ₁ α - cutLower μ₂ α`. -/
theorem fuzzySub_eq_fuzzyOfIntervalCuts {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    fuzzySub μ₁ μ₂ =
      fuzzyOfIntervalCuts (fun α ↦ cutLower μ₁ α - cutUpper μ₂ α)
        (fun α ↦ cutUpper μ₁ α - cutLower μ₂ α) := by
  rw [fuzzySub_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [h₁.alphaCut_eq_Icc hα, h₂.alphaCut_eq_Icc hα,
      Icc_sub_Icc_eq (h₁.cutLower_le_cutUpper hα) (h₂.cutLower_le_cutUpper hα)]

private lemma fuzzySub_package {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    IsContinuousIntervalFuzzySet (fuzzySub μ₁ μ₂) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzySub μ₁ μ₂) α = cutLower μ₁ α - cutUpper μ₂ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzySub μ₁ μ₂) α = cutUpper μ₁ α - cutLower μ₂ α) :=
  intervalCuts_package (fuzzySub_eq_fuzzyOfIntervalCuts h₁ h₂)
    (h₁.continuousOn_cutLower.sub h₂.continuousOn_cutUpper)
    (h₁.continuousOn_cutUpper.sub h₂.continuousOn_cutLower)
    (fun _ ha _ hb hab ↦ sub_le_sub (h₁.monotoneOn_cutLower ha hb hab)
      (h₂.antitoneOn_cutUpper ha hb hab))
    (fun _ ha _ hb hab ↦ sub_le_sub (h₁.antitoneOn_cutUpper ha hb hab)
      (h₂.monotoneOn_cutLower ha hb hab))
    (fun _ hα ↦ sub_le_sub (h₁.cutLower_le_cutUpper hα) (h₂.cutLower_le_cutUpper hα))

/-- Closure of `IsContinuousIntervalFuzzySet` under `fuzzySub`. -/
theorem isContinuousIntervalFuzzySet_fuzzySub {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    IsContinuousIntervalFuzzySet (fuzzySub μ₁ μ₂) := (fuzzySub_package h₁ h₂).1

/-- Lower `α`-cut endpoint of `fuzzySub μ₁ μ₂` on `[0, 1]`. -/
theorem cutLower_fuzzySub {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzySub μ₁ μ₂) α = cutLower μ₁ α - cutUpper μ₂ α :=
  (fuzzySub_package h₁ h₂).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzySub μ₁ μ₂` on `[0, 1]`. -/
theorem cutUpper_fuzzySub {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzySub μ₁ μ₂) α = cutUpper μ₁ α - cutLower μ₂ α :=
  (fuzzySub_package h₁ h₂).2.2 α hα

/-- Interval-cut decomposition of `fuzzySMul k μ` for `0 < k`. -/
theorem fuzzySMul_of_pos {k : ℝ} (hk : 0 < k) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) :
    fuzzySMul k μ =
      fuzzyOfIntervalCuts (fun α ↦ k * cutLower μ α) (fun α ↦ k * cutUpper μ α) := by
  rw [fuzzySMul_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [hμ.alphaCut_eq_Icc hα, smul_Icc_of_pos hk]

/-- Interval-cut decomposition of `fuzzySMul k μ` for `k < 0`. -/
theorem fuzzySMul_of_neg {k : ℝ} (hk : k < 0) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) :
    fuzzySMul k μ =
      fuzzyOfIntervalCuts (fun α ↦ k * cutUpper μ α) (fun α ↦ k * cutLower μ α) := by
  rw [fuzzySMul_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [hμ.alphaCut_eq_Icc hα, smul_Icc_of_neg hk]

/-- Zero scalar multiplication of any `μ` in `IsContinuousIntervalFuzzySet` yields `fuzzyZero`. -/
theorem fuzzySMul_zero {μ : ℝ → ℝ} (hμ : IsContinuousIntervalFuzzySet μ) :
    fuzzySMul 0 μ = fuzzyZero := by
  have h0 : fuzzySMul 0 μ = fuzzyOfIntervalCuts (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [fuzzySMul_def]
    exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
      rw [hμ.alphaCut_eq_Icc hα, zero_smul_Icc (hμ.cutLower_le_cutUpper hα)]
  rw [h0, isContinuousIntervalFuzzySet_fuzzyZero.eq_fuzzyOfIntervalCuts]
  ext y; simp only [fuzzyOfIntervalCuts_apply]
  exact congr_arg sSup (Set.image_congr fun α hα ↦ by
    rw [fuzzyZero_def, cutLower_fuzzyPoint 0 hα, cutUpper_fuzzyPoint 0 hα])

private lemma fuzzySMul_pos_package {k : ℝ} (hk : 0 < k) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) :
    IsContinuousIntervalFuzzySet (fuzzySMul k μ) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzySMul k μ) α = k * cutLower μ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzySMul k μ) α = k * cutUpper μ α) :=
  intervalCuts_package (fuzzySMul_of_pos hk hμ)
    (continuousOn_const.mul hμ.continuousOn_cutLower)
    (continuousOn_const.mul hμ.continuousOn_cutUpper)
    (fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hμ.monotoneOn_cutLower ha hb hab) hk.le)
    (fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hμ.antitoneOn_cutUpper ha hb hab) hk.le)
    (fun _ hβ ↦ mul_le_mul_of_nonneg_left (hμ.cutLower_le_cutUpper hβ) hk.le)

private lemma fuzzySMul_neg_package {k : ℝ} (hk : k < 0) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) :
    IsContinuousIntervalFuzzySet (fuzzySMul k μ) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzySMul k μ) α = k * cutUpper μ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzySMul k μ) α = k * cutLower μ α) :=
  intervalCuts_package (fuzzySMul_of_neg hk hμ)
    (continuousOn_const.mul hμ.continuousOn_cutUpper)
    (continuousOn_const.mul hμ.continuousOn_cutLower)
    (fun _ ha _ hb hab ↦ mul_le_mul_of_nonpos_left (hμ.antitoneOn_cutUpper ha hb hab) hk.le)
    (fun _ ha _ hb hab ↦ mul_le_mul_of_nonpos_left (hμ.monotoneOn_cutLower ha hb hab) hk.le)
    (fun _ hβ ↦ mul_le_mul_of_nonpos_left (hμ.cutLower_le_cutUpper hβ) hk.le)

/-- Lower `α`-cut endpoint of `fuzzySMul k μ` for `0 < k` and `α ∈ [0, 1]`. -/
theorem cutLower_fuzzySMul_of_pos {k : ℝ} (hk : 0 < k) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzySMul k μ) α = k * cutLower μ α := (fuzzySMul_pos_package hk hμ).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzySMul k μ` for `0 < k` and `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzySMul_of_pos {k : ℝ} (hk : 0 < k) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzySMul k μ) α = k * cutUpper μ α := (fuzzySMul_pos_package hk hμ).2.2 α hα

/-- Lower `α`-cut endpoint of `fuzzySMul k μ` for `k < 0` and `α ∈ [0, 1]`. -/
theorem cutLower_fuzzySMul_of_neg {k : ℝ} (hk : k < 0) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutLower (fuzzySMul k μ) α = k * cutUpper μ α := (fuzzySMul_neg_package hk hμ).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzySMul k μ` for `k < 0` and `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzySMul_of_neg {k : ℝ} (hk : k < 0) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cutUpper (fuzzySMul k μ) α = k * cutLower μ α := (fuzzySMul_neg_package hk hμ).2.2 α hα

/-- Closure of `IsContinuousIntervalFuzzySet` under `fuzzySMul k` for any `k : ℝ`. -/
theorem isContinuousIntervalFuzzySet_fuzzySMul (k : ℝ) {μ : ℝ → ℝ}
    (hμ : IsContinuousIntervalFuzzySet μ) : IsContinuousIntervalFuzzySet (fuzzySMul k μ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exact (fuzzySMul_neg_package hk hμ).1
  · rw [fuzzySMul_zero hμ]; exact isContinuousIntervalFuzzySet_fuzzyZero
  · exact (fuzzySMul_pos_package hk hμ).1

/-- Interval-cut decomposition of `fuzzyMul μ₁ μ₂` when `cutLower μ₁ ≥ 0` and `cutLower μ₂ ≥ 0` on
`[0, 1]`. -/
theorem fuzzyMul_eq_fuzzyOfIntervalCuts {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₂ α) :
    fuzzyMul μ₁ μ₂ = fuzzyOfIntervalCuts (fun α ↦ cutLower μ₁ α * cutLower μ₂ α)
      (fun α ↦ cutUpper μ₁ α * cutUpper μ₂ α) := by
  rw [fuzzyMul_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [h₁.alphaCut_eq_Icc hα, h₂.alphaCut_eq_Icc hα,
      Icc_mul_Icc_of_nonneg (h₁_nonneg α hα) (h₁.cutLower_le_cutUpper hα)
        (h₂_nonneg α hα) (h₂.cutLower_le_cutUpper hα)]

private lemma fuzzyMul_package {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₂ α) :
    IsContinuousIntervalFuzzySet (fuzzyMul μ₁ μ₂) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzyMul μ₁ μ₂) α = cutLower μ₁ α * cutLower μ₂ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzyMul μ₁ μ₂) α = cutUpper μ₁ α * cutUpper μ₂ α) :=
  intervalCuts_package (fuzzyMul_eq_fuzzyOfIntervalCuts h₁ h₂ h₁_nonneg h₂_nonneg)
    (h₁.continuousOn_cutLower.mul h₂.continuousOn_cutLower)
    (h₁.continuousOn_cutUpper.mul h₂.continuousOn_cutUpper)
    (fun _ ha _ hb hab ↦ mul_le_mul (h₁.monotoneOn_cutLower ha hb hab)
      (h₂.monotoneOn_cutLower ha hb hab) (h₂_nonneg _ ha) (h₁_nonneg _ hb))
    (fun _ ha _ hb hab ↦ mul_le_mul (h₁.antitoneOn_cutUpper ha hb hab)
      (h₂.antitoneOn_cutUpper ha hb hab) ((h₂_nonneg _ hb).trans (h₂.cutLower_le_cutUpper hb))
      ((h₁_nonneg _ ha).trans (h₁.cutLower_le_cutUpper ha)))
    (fun _ hα ↦ mul_le_mul (h₁.cutLower_le_cutUpper hα) (h₂.cutLower_le_cutUpper hα)
      (h₂_nonneg _ hα) ((h₁_nonneg _ hα).trans (h₁.cutLower_le_cutUpper hα)))

/-- Closure of `IsContinuousIntervalFuzzySet` under `fuzzyMul` on nonnegative fuzzy sets. -/
theorem isContinuousIntervalFuzzySet_fuzzyMul {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₂ α) :
    IsContinuousIntervalFuzzySet (fuzzyMul μ₁ μ₂) := (fuzzyMul_package h₁ h₂ h₁_nonneg h₂_nonneg).1

/-- Lower `α`-cut endpoint of `fuzzyMul μ₁ μ₂` on `[0, 1]` for nonnegative fuzzy sets. -/
theorem cutLower_fuzzyMul {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₂ α) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : cutLower (fuzzyMul μ₁ μ₂) α = cutLower μ₁ α * cutLower μ₂ α :=
  (fuzzyMul_package h₁ h₂ h₁_nonneg h₂_nonneg).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzyMul μ₁ μ₂` on `[0, 1]` for nonnegative fuzzy sets. -/
theorem cutUpper_fuzzyMul {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₂ α) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : cutUpper (fuzzyMul μ₁ μ₂) α = cutUpper μ₁ α * cutUpper μ₂ α :=
  (fuzzyMul_package h₁ h₂ h₁_nonneg h₂_nonneg).2.2 α hα

/-- Interval-cut decomposition of `fuzzyDiv μ₁ μ₂` when `cutLower μ₁ ≥ 0` and `cutLower μ₂ > 0` on
`[0, 1]`. -/
theorem fuzzyDiv_eq_fuzzyOfIntervalCuts {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ₂ α) :
    fuzzyDiv μ₁ μ₂ = fuzzyOfIntervalCuts (fun α ↦ cutLower μ₁ α / cutUpper μ₂ α)
      (fun α ↦ cutUpper μ₁ α / cutLower μ₂ α) := by
  rw [fuzzyDiv_def]
  exact sSup_scaledCutFuzzySet_eq_fuzzyOfIntervalCuts fun α hα ↦ by
    rw [h₁.alphaCut_eq_Icc hα, h₂.alphaCut_eq_Icc hα,
      Icc_div_Icc_of_pos (h₁_nonneg α hα) (h₁.cutLower_le_cutUpper hα)
        (h₂_pos α hα) (h₂.cutLower_le_cutUpper hα)]

private lemma fuzzyDiv_package {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ₂ α) :
    IsContinuousIntervalFuzzySet (fuzzyDiv μ₁ μ₂) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutLower (fuzzyDiv μ₁ μ₂) α = cutLower μ₁ α / cutUpper μ₂ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, cutUpper (fuzzyDiv μ₁ μ₂) α = cutUpper μ₁ α / cutLower μ₂ α) :=
  intervalCuts_package (fuzzyDiv_eq_fuzzyOfIntervalCuts h₁ h₂ h₁_nonneg h₂_pos)
    (h₁.continuousOn_cutLower.div h₂.continuousOn_cutUpper fun α hα ↦
      ((h₂_pos α hα).trans_le (h₂.cutLower_le_cutUpper hα)).ne')
    (h₁.continuousOn_cutUpper.div h₂.continuousOn_cutLower fun α hα ↦ (h₂_pos α hα).ne')
    (fun α hα β hβ hαβ ↦
      (div_le_div_of_nonneg_right (h₁.monotoneOn_cutLower hα hβ hαβ)
        ((h₂_pos α hα).trans_le (h₂.cutLower_le_cutUpper hα)).le).trans
        (div_le_div_of_nonneg_left (h₁_nonneg β hβ)
          ((h₂_pos β hβ).trans_le (h₂.cutLower_le_cutUpper hβ))
          (h₂.antitoneOn_cutUpper hα hβ hαβ)))
    (fun α hα β hβ hαβ ↦
      (div_le_div_of_nonneg_right (h₁.antitoneOn_cutUpper hα hβ hαβ) (h₂_pos β hβ).le).trans
        (div_le_div_of_nonneg_left ((h₁_nonneg α hα).trans (h₁.cutLower_le_cutUpper hα))
          (h₂_pos α hα) (h₂.monotoneOn_cutLower hα hβ hαβ)))
    (fun α hα ↦
      (div_le_div_of_nonneg_right (h₁.cutLower_le_cutUpper hα)
        ((h₂_pos α hα).trans_le (h₂.cutLower_le_cutUpper hα)).le).trans
        (div_le_div_of_nonneg_left ((h₁_nonneg α hα).trans (h₁.cutLower_le_cutUpper hα))
          (h₂_pos α hα) (h₂.cutLower_le_cutUpper hα)))

/-- Closure of `IsContinuousIntervalFuzzySet` under `fuzzyDiv` when `cutLower μ₁ ≥ 0` and
`cutLower μ₂ > 0` on `[0, 1]`. -/
theorem isContinuousIntervalFuzzySet_fuzzyDiv {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ₂ α) :
    IsContinuousIntervalFuzzySet (fuzzyDiv μ₁ μ₂) := (fuzzyDiv_package h₁ h₂ h₁_nonneg h₂_pos).1

/-- Lower `α`-cut endpoint of `fuzzyDiv μ₁ μ₂` on `[0, 1]` when `cutLower μ₁ ≥ 0` and
`cutLower μ₂ > 0`. -/
theorem cutLower_fuzzyDiv {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ₂ α) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : cutLower (fuzzyDiv μ₁ μ₂) α = cutLower μ₁ α / cutUpper μ₂ α :=
  (fuzzyDiv_package h₁ h₂ h₁_nonneg h₂_pos).2.1 α hα

/-- Upper `α`-cut endpoint of `fuzzyDiv μ₁ μ₂` on `[0, 1]` when `cutLower μ₁ ≥ 0` and
`cutLower μ₂ > 0`. -/
theorem cutUpper_fuzzyDiv {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂)
    (h₁_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cutLower μ₁ α)
    (h₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < cutLower μ₂ α) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : cutUpper (fuzzyDiv μ₁ μ₂) α = cutUpper μ₁ α / cutLower μ₂ α :=
  (fuzzyDiv_package h₁ h₂ h₁_nonneg h₂_pos).2.2 α hα

/-- Addition of two triangular fuzzy numbers `triangularMembership β₁ β₂ β₃` and
`triangularMembership γ₁ γ₂ γ₃` yields `triangularMembership (β₁ + γ₁) (β₂ + γ₂) (β₃ + γ₃)`. -/
theorem fuzzyAdd_triangularMembership {β₁ β₂ β₃ γ₁ γ₂ γ₃ : ℝ}
    (hβ₁₂ : β₁ < β₂) (hβ₂₃ : β₂ < β₃) (hγ₁₂ : γ₁ < γ₂) (hγ₂₃ : γ₂ < γ₃) :
    fuzzyAdd (triangularMembership β₁ β₂ β₃) (triangularMembership γ₁ γ₂ γ₃) =
      triangularMembership (β₁ + γ₁) (β₂ + γ₂) (β₃ + γ₃) := by
  have hβ := isContinuousIntervalFuzzySet_triangularMembership hβ₁₂ hβ₂₃
  have hγ := isContinuousIntervalFuzzySet_triangularMembership hγ₁₂ hγ₂₃
  have hsum := isContinuousIntervalFuzzySet_triangularMembership
    (add_lt_add hβ₁₂ hγ₁₂) (add_lt_add hβ₂₃ hγ₂₃)
  refine (isContinuousIntervalFuzzySet_fuzzyAdd hβ hγ).ext_cuts hsum (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [cutLower_fuzzyAdd hβ hγ hα, cutLower_triangularMembership hβ₁₂ hβ₂₃ hα,
      cutLower_triangularMembership hγ₁₂ hγ₂₃ hα,
      cutLower_triangularMembership (add_lt_add hβ₁₂ hγ₁₂) (add_lt_add hβ₂₃ hγ₂₃) hα]
    ring
  · rw [cutUpper_fuzzyAdd hβ hγ hα, cutUpper_triangularMembership hβ₁₂ hβ₂₃ hα,
      cutUpper_triangularMembership hγ₁₂ hγ₂₃ hα,
      cutUpper_triangularMembership (add_lt_add hβ₁₂ hγ₁₂) (add_lt_add hβ₂₃ hγ₂₃) hα]
    ring

private lemma fuzzyOfIntervalCuts_eq_fuzzyZero_of_Ico_empty {L U : ℝ → ℝ}
    (hempty : ∀ α ∈ Set.Ico (0 : ℝ) 1, Set.Icc (L α) (U α) = ∅)
    (hL1 : L 1 = 0) (hU1 : U 1 = 0) : fuzzyOfIntervalCuts L U = fuzzyZero := by
  ext y
  rw [fuzzyOfIntervalCuts_apply, fuzzyZero_apply]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hy : y = 0
  · subst hy; rw [fuzzyPoint_self]
    refine le_antisymm ((isUnitIntervalValued_fuzzyOfIntervalCuts L U).le_one (Set.mem_univ 0)) ?_
    have hle := le_csSup (bddAbove_levelFuzzyInterval_image L U 0) ⟨1, h1_mem, rfl⟩
    dsimp only at hle
    rwa [hL1, hU1, levelFuzzyInterval_of_mem ⟨le_rfl, le_rfl⟩] at hle
  · rw [fuzzyPoint_of_ne hy]
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_)
      ((isUnitIntervalValued_fuzzyOfIntervalCuts L U).nonneg (Set.mem_univ y))
    rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hα1 with rfl | hlt1
    · rw [hL1, hU1, levelFuzzyInterval_of_notMem (by simp [hy])]
    · have hnot : y ∉ Set.Icc (L α) (U α) := by rw [hempty α ⟨hα0, hlt1⟩]; exact Set.notMem_empty y
      rw [levelFuzzyInterval_of_notMem hnot]

/-- Counterexample showing that the unswapped subtraction endpoints
`cutLower μB α - cutLower μD α` and `cutUpper μB α - cutUpper μD α` on the genuine triangular fuzzy
numbers `μB = triangularMembership 2 3 4` and `μD = triangularMembership 1 3 6` produce empty
intervals on `[0, 1)`, disagree with the Minkowski `α`-cut difference, and violate additivity of
`signedDist` under subtraction. -/
theorem erratum1_result2_sub_counterexample :
    let μB := triangularMembership 2 3 4
    let μD := triangularMembership 1 3 6
    IsContinuousIntervalFuzzySet μB ∧
      IsContinuousIntervalFuzzySet μD ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1,
        Set.Icc (cutLower μB α - cutLower μD α) (cutUpper μB α - cutUpper μD α) = ∅ ∧
          Set.Icc (cutLower μB α - cutLower μD α) (cutUpper μB α - cutUpper μD α) ≠
            alphaCut μB Set.univ α - alphaCut μD Set.univ α) ∧
      signedDist
          (fuzzyOfIntervalCuts
            (fun α ↦ cutLower μB α - cutLower μD α)
            (fun α ↦ cutUpper μB α - cutUpper μD α)) ≠
        signedDist μB - signedDist μD := by
  dsimp only
  have hB12 : (2 : ℝ) < 3 := by norm_num
  have hB23 : (3 : ℝ) < 4 := by norm_num
  have hD12 : (1 : ℝ) < 3 := by norm_num
  have hD23 : (3 : ℝ) < 6 := by norm_num
  have hB := isContinuousIntervalFuzzySet_triangularMembership hB12 hB23
  have hD := isContinuousIntervalFuzzySet_triangularMembership hD12 hD23
  have hempty : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      Set.Icc (cutLower (triangularMembership 2 3 4) α - cutLower (triangularMembership 1 3 6) α)
        (cutUpper (triangularMembership 2 3 4) α -
          cutUpper (triangularMembership 1 3 6) α) = ∅ := by
    intro α ⟨hα0, hα1⟩
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1.le⟩
    rw [cutLower_triangularMembership hB12 hB23 hα_mem,
      cutLower_triangularMembership hD12 hD23 hα_mem,
      cutUpper_triangularMembership hB12 hB23 hα_mem,
      cutUpper_triangularMembership hD12 hD23 hα_mem]
    exact Set.Icc_eq_empty_of_lt (by linarith)
  refine ⟨hB, hD, fun α hα ↦ ⟨hempty α hα, ?_⟩, ?_⟩
  · have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
    rw [hempty α hα, hB.alphaCut_eq_Icc hα_mem, hD.alphaCut_eq_Icc hα_mem,
      Icc_sub_Icc_eq (hB.cutLower_le_cutUpper hα_mem) (hD.cutLower_le_cutUpper hα_mem)]
    exact (Set.nonempty_Icc.mpr
      (sub_le_sub (hB.cutLower_le_cutUpper hα_mem) (hD.cutLower_le_cutUpper hα_mem))).ne_empty.symm
  · have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hmis := fuzzyOfIntervalCuts_eq_fuzzyZero_of_Ico_empty hempty
      (by rw [cutLower_triangularMembership hB12 hB23 h1_mem,
            cutLower_triangularMembership hD12 hD23 h1_mem]; norm_num)
      (by rw [cutUpper_triangularMembership hB12 hB23 h1_mem,
            cutUpper_triangularMembership hD12 hD23 h1_mem]; norm_num)
    rw [hmis, signedDist_fuzzyZero, signedDist_triangularMembership hB12 hB23,
      signedDist_triangularMembership hD12 hD23]
    norm_num

/-- Additivity of `signedDist` under `fuzzyAdd` on `IsContinuousIntervalFuzzySet`. -/
theorem signedDist_fuzzyAdd {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    signedDist (fuzzyAdd μ₁ μ₂) = signedDist μ₁ + signedDist μ₂ := by
  rw [signedDist_def, signedDist_def, signedDist_def]
  have hint₁ : IntervalIntegrable (fun α ↦ cutLower μ₁ α + cutUpper μ₁ α)
      MeasureTheory.volume 0 1 :=
    (h₁.continuousOn_cutLower.add h₁.continuousOn_cutUpper).intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun α ↦ cutLower μ₂ α + cutUpper μ₂ α)
      MeasureTheory.volume 0 1 :=
    (h₂.continuousOn_cutLower.add h₂.continuousOn_cutUpper).intervalIntegrable_of_Icc zero_le_one
  have hcongr : Set.EqOn
      (fun α ↦ cutLower (fuzzyAdd μ₁ μ₂) α + cutUpper (fuzzyAdd μ₁ μ₂) α)
      (fun α ↦ (cutLower μ₁ α + cutUpper μ₁ α) + (cutLower μ₂ α + cutUpper μ₂ α))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα; dsimp only; rw [cutLower_fuzzyAdd h₁ h₂ hα, cutUpper_fuzzyAdd h₁ h₂ hα]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint₁ hint₂]; ring

/-- Linearity of `signedDist` under `fuzzySub` on `IsContinuousIntervalFuzzySet`. -/
theorem signedDist_fuzzySub {μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContinuousIntervalFuzzySet μ₁) (h₂ : IsContinuousIntervalFuzzySet μ₂) :
    signedDist (fuzzySub μ₁ μ₂) = signedDist μ₁ - signedDist μ₂ := by
  rw [signedDist_def, signedDist_def, signedDist_def]
  have hint₁ : IntervalIntegrable (fun α ↦ cutLower μ₁ α + cutUpper μ₁ α)
      MeasureTheory.volume 0 1 :=
    (h₁.continuousOn_cutLower.add h₁.continuousOn_cutUpper).intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun α ↦ cutLower μ₂ α + cutUpper μ₂ α)
      MeasureTheory.volume 0 1 :=
    (h₂.continuousOn_cutLower.add h₂.continuousOn_cutUpper).intervalIntegrable_of_Icc zero_le_one
  have hcongr : Set.EqOn
      (fun α ↦ cutLower (fuzzySub μ₁ μ₂) α + cutUpper (fuzzySub μ₁ μ₂) α)
      (fun α ↦ (cutLower μ₁ α + cutUpper μ₁ α) - (cutLower μ₂ α + cutUpper μ₂ α))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα; dsimp only; rw [cutLower_fuzzySub h₁ h₂ hα, cutUpper_fuzzySub h₁ h₂ hα]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint₁ hint₂]; ring

/-- Homogeneity of `signedDist` under `fuzzySMul k` for any `k : ℝ` on
`IsContinuousIntervalFuzzySet`. -/
theorem signedDist_fuzzySMul (k : ℝ) {μ : ℝ → ℝ} (hμ : IsContinuousIntervalFuzzySet μ) :
    signedDist (fuzzySMul k μ) = k * signedDist μ := by
  rw [signedDist_def, signedDist_def]
  have hcongr : Set.EqOn
      (fun α ↦ cutLower (fuzzySMul k μ) α + cutUpper (fuzzySMul k μ) α)
      (fun α ↦ k * (cutLower μ α + cutUpper μ α))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα; dsimp only
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [cutLower_fuzzySMul_of_neg hk hμ hα, cutUpper_fuzzySMul_of_neg hk hμ hα]; ring
    · rw [fuzzySMul_zero hμ, fuzzyZero_def, cutLower_fuzzyPoint 0 hα, cutUpper_fuzzyPoint 0 hα]
      ring
    · rw [cutLower_fuzzySMul_of_pos hk hμ hα, cutUpper_fuzzySMul_of_pos hk hμ hα]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]; ring

end SignedDistanceAndOperations

end Papers.arxiv_2202_09286.FuzzySet
