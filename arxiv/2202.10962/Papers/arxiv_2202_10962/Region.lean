module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Thorsten Koch, Felipe Serrano,
   Michael Winkler, "Adaptive Cut Selection in Mixed-Integer Linear Programming",
   arXiv:2202.10962v3, https://arxiv.org/abs/2202.10962. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10962.Defs

/-!
# Good-Cut Parameter Region, Closed-Form Interval Bounds, and Cut-Score Thresholds

Formalization of `goodCutRegion`, `maxA`, `lambdaLb`, `lambdaUb`, their continuity and endpoint
separation, perturbed intervals `lambdaInterval (shiftedMaxA d epsHat) d`, and strict cut-ranking
regimes outside `goodCutLambdaSet` for Mark Turner, Thorsten Koch, Felipe Serrano, and Michael
Winkler, *Adaptive Cut Selection in Mixed-Integer Linear Programming*
(`main.tex`, `arXiv:2202.10962v3`).

## Main declarations

- **Bounds and regularity**: `maxA_bounds`, `maxA_pos`, `maxA_lt_six`, `strictMono_maxA`,
  `continuous_maxA`, `lambdaLb_radicand_pos`, `lambdaUb_radicand_pos`, `lambdaLb_denom_neg`,
  `lambdaUb_denom_neg`, `lambdaLb_eq_obp_ratio`, `lambdaUb_eq_obp_ratio`, `lambdaLb_mem_Ioo`,
  `lambdaUb_mem_Ioo`, `continuousOn_lambdaLb_ext`, `continuousOn_lambdaLb`,
  `continuousOn_lambdaUb_ext`, `continuousOn_lambdaUb`.
- **Thresholds and region geometry**: `mem_goodCutLambdaSet_iff_scores`,
  `simpleCutScore_intSupCut_le_goodCut_iff`, `simpleCutScore_goodCut_lt_intSupCut_iff`,
  `simpleCutScore_intSupCut_lt_goodCut_iff`, `simpleCutScore_intSupCut_eq_goodCut_iff`,
  `simpleCutScore_objParalCut_le_goodCut_iff`, `simpleCutScore_goodCut_lt_objParalCut_iff`,
  `simpleCutScore_objParalCut_lt_goodCut_iff`, `simpleCutScore_objParalCut_eq_goodCut_iff`,
  `le_maxA_of_mem_goodCutRegion`, `goodCutLambdaSet_eq_empty_of_maxA_lt`,
  `lambdaUb_maxA_eq_lambdaLb_maxA`, `simpleCutScore_eq_at_maxA`, `lambdaUb_sub_lambdaLb_pos`,
  `lambdaUb_eq_lambdaLb_iff`, `lambdaLb_le_lambdaUb`, `goodCutLambdaSet_eq_Icc`,
  `exists_mem_goodCutRegion_maxA`, `isGreatest_maxA`, `goodCutRegion_eq`,
  `continuousOn_lambdaUb_maxA`, `continuousOn_lambdaLb_maxA`, `lambdaUb_maxA_zero_lt_one`,
  `lambdaUb_maxA_zero_ne_one`, `lambdaInterval_shiftedMaxA_eq`, `lambdaInterval_shiftedMaxA_subset`,
  `lambdaUb_sub_lambdaLb_shiftedMaxA_pos`.
- **Crossover ranking**: `crossoverLambda`, `crossoverLambda_mem_Ioo`,
  `simpleCutScore_objParalCut_le_intSupCut_iff`, `simpleCutScore_objParalCut_lt_intSupCut_iff`,
  `simpleCutScore_intSupCut_lt_objParalCut_iff`, `lambdaLb_le_crossoverLambda_and_le_lambdaUb`,
  `intSupCut_strict_best_of_lambdaUb_lt`, `objParalCut_strict_best_of_lt_lambdaLb`,
  `lambdaUb_lt_crossoverLambda_and_lt_lambdaLb`, `goodCut_lt_intSupCut_of_crossoverLambda_le`,
  `goodCut_lt_objParalCut_of_le_crossoverLambda`, `goodCut_strictly_outscored_of_maxA_lt`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`): `\label{lem:goodcut_lambdas}`
  (`lines 312–326`), `\label{lem:maxa}` (`lines 340–349`), `\label{lem:interval_bounds}`
  (`lines 351–357`), `\label{lem:maxa_single_point_region}` (`lines 359–365`),
  `\label{lem:continuous}` (`lines 374–383`), `\label{lem:unique_maxa}` (`lines 387–393`),
  `\label{lem:interval_construction}` (`lines 395–415`), `\label{sec:appendix_mathematica}`
  (`lines 928–954`).
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

section MaxABasics

private lemma sqrt2_bounds : 14142 / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma sqrt101_bounds : 100498 / 10000 < Real.sqrt 101 ∧ Real.sqrt 101 < 100499 / 10000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma sqrt201_bounds : 141774 / 10000 < Real.sqrt 201 ∧ Real.sqrt 201 < 141775 / 10000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma sqrt_402_eq : Real.sqrt 402 = Real.sqrt 2 * Real.sqrt 201 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma sqrt_20301_eq : Real.sqrt 20301 = Real.sqrt 101 * Real.sqrt 201 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma maxA_denom_pos : 0 < 6767 * Real.sqrt 2 - 202 * Real.sqrt 201 := by
  linarith [sqrt2_bounds.1, sqrt201_bounds.2]
private lemma maxA_affine_upper {d : ℝ} (hd : 0 ≤ d) : maxA d < 499 / 100 + 26 / 100 * d := by
  rw [maxA_def, div_lt_iff₀ maxA_denom_pos]
  nlinarith [sqrt2_bounds.1, sqrt2_bounds.2, sqrt101_bounds.1, sqrt101_bounds.2,
    sqrt201_bounds.1, sqrt201_bounds.2, hd]

/-- Rational enclosure `497 / 100 < maxA d < 526 / 100` for `d ∈ [0, 1]`. -/
theorem maxA_bounds {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    497 / 100 < maxA d ∧ maxA d < 526 / 100 := by
  refine ⟨?_, by linarith [maxA_affine_upper hd.1, hd.2]⟩
  rw [maxA_def, lt_div_iff₀ maxA_denom_pos]
  nlinarith [sqrt2_bounds.1, sqrt2_bounds.2, sqrt101_bounds.1, sqrt101_bounds.2,
    sqrt201_bounds.1, sqrt201_bounds.2, hd.1]

/-- For every `d ∈ [0, 1]`, `maxA d` is strictly positive. -/
theorem maxA_pos {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : 0 < maxA d :=
  lt_trans (by norm_num) (maxA_bounds hd).1

/-- For every `d ∈ [0, 1]`, `maxA d < 6`. -/
theorem maxA_lt_six {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : maxA d < 6 :=
  lt_trans (maxA_bounds hd).2 (by norm_num)

private lemma le_six_of_le_maxA_add {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ≤ maxA d + 1 / 10) : a ≤ 6 := by linarith [(maxA_bounds hd).2]

/-- `maxA` is strictly increasing on all of `ℝ`. -/
theorem strictMono_maxA : StrictMono maxA := fun _ _ hlt ↦ by
  rw [maxA_def, maxA_def, div_lt_div_iff_of_pos_right maxA_denom_pos]
  have hslope : 0 < -2680 * Real.sqrt 101 + 2020 * Real.sqrt 201 := by
    linarith [sqrt101_bounds.2, sqrt201_bounds.1]
  nlinarith

/-- `maxA` is globally continuous on `ℝ`. -/
theorem continuous_maxA : Continuous maxA := by
  have heq : maxA = fun d ↦ (-2680 * Real.sqrt 101 * d + 2020 * Real.sqrt 201 * d -
      6767 * Real.sqrt 2 - 27068 * Real.sqrt 101 + 22220 * Real.sqrt 201) /
      (6767 * Real.sqrt 2 - 202 * Real.sqrt 201) := funext maxA_def
  rw [heq]; fun_prop

end MaxABasics

section ClosedFormIdentities

private def radSq (a d : ℝ) : ℝ := a ^ 2 + d * (d + 20) + 101
private lemma radSq_eq_norm_sq (a d : ℝ) : radSq a d = 1 + a ^ 2 + (10 + d) ^ 2 := by
  dsimp [radSq]; ring
private lemma radSq_pos (a d : ℝ) : 0 < radSq a d := by rw [radSq_eq_norm_sq]; positivity
private noncomputable def nlb (a d : ℝ) : ℝ :=
  (101 + 10 * d) * Real.sqrt 201 - (110 + a + 10 * d) * Real.sqrt 101
private noncomputable def nub (a d : ℝ) : ℝ :=
  (110 + a + 10 * d) * Real.sqrt 2 - (1 + a) * Real.sqrt 201
private lemma lambdaLb2_add_lambdaLb3_eq (a d : ℝ) :
    lambdaLb2 a d + lambdaLb3 d = (nlb a d) ^ 2 := by
  have h101 : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  have h201 : Real.sqrt 201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  rw [lambdaLb2_def, lambdaLb3_def, sqrt_20301_eq]; dsimp [nlb]
  linear_combination -(110 + a + 10 * d) ^ 2 * h101 - (101 + 10 * d) ^ 2 * h201
private lemma lambdaLb4_add_lambdaLb5_eq (a d : ℝ) :
    lambdaLb4 a d + lambdaLb5 d = -6 * (nlb a d) ^ 2 := by
  rw [← lambdaLb2_add_lambdaLb3_eq, lambdaLb2_def, lambdaLb3_def, lambdaLb4_def, lambdaLb5_def]
  ring
private lemma three_mul_lambdaLb_denom_eq (a d : ℝ) :
    3 * (lambdaLb6 a d + lambdaLb7 d) = 20301 * radSq a d - 36 * (nlb a d) ^ 2 := by
  rw [← lambdaLb2_add_lambdaLb3_eq, lambdaLb2_def, lambdaLb3_def, lambdaLb6_def, lambdaLb7_def]
  dsimp [radSq]; ring
private lemma lambdaUb2_eq (a d : ℝ) : lambdaUb2 a d = -(nub a d) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h201 : Real.sqrt 201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  rw [lambdaUb2_def, sqrt_402_eq]; dsimp [nub]
  linear_combination (110 + a + 10 * d) ^ 2 * h2 + (1 + a) ^ 2 * h201
private lemma lambdaUb1_mul_lambdaUb2_eq (a d : ℝ) :
    lambdaUb1 a d * lambdaUb2 a d = radSq a d * (nub a d) ^ 2 := by
  rw [lambdaUb1_def, lambdaUb2_eq]; dsimp [radSq]; ring
private lemma lambdaUb3_eq (a d : ℝ) : lambdaUb3 a d = -3 * (nub a d) ^ 2 := by
  have h := lambdaUb2_eq a d; rw [lambdaUb2_def] at h; rw [lambdaUb3_def]; linear_combination 3 * h
private lemma three_mul_lambdaUb4_eq (a d : ℝ) :
    3 * lambdaUb4 a d = 402 * radSq a d - 9 * (nub a d) ^ 2 := by
  have h := lambdaUb2_eq a d; rw [lambdaUb2_def] at h
  rw [lambdaUb4_def]; dsimp [radSq]; linear_combination 9 * h
private lemma nlb_pos_of_le_six {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ 6) :
    0 < nlb a d := by
  dsimp [nlb]; nlinarith [sqrt101_bounds.1, sqrt101_bounds.2, sqrt201_bounds.1, hd.1, ha]
private lemma nub_pos_of_le_six {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha : a ≤ 6) :
    0 < nub a d := by
  dsimp [nub]; nlinarith [sqrt2_bounds.1, sqrt201_bounds.2, hd.1, ha₀, ha]

/-- For `d ∈ [0, 1]` and `a ≤ maxA d + 1 / 10`, `0 < lambdaLb2 a d + lambdaLb3 d`. -/
theorem lambdaLb_radicand_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₁ : a ≤ maxA d + 1 / 10) :
    0 < lambdaLb2 a d + lambdaLb3 d := by
  rw [lambdaLb2_add_lambdaLb3_eq]
  exact sq_pos_of_pos (nlb_pos_of_le_six hd (le_six_of_le_maxA_add hd ha₁))

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d + 1 / 10`, `0 < lambdaUb1 a d * lambdaUb2 a d`. -/
theorem lambdaUb_radicand_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : 0 < lambdaUb1 a d * lambdaUb2 a d := by
  rw [lambdaUb1_mul_lambdaUb2_eq]
  exact mul_pos (radSq_pos a d)
    (sq_pos_of_pos (nub_pos_of_le_six hd ha₀ (le_six_of_le_maxA_add hd ha₁)))

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d + 1 / 10`, `lambdaLb6 a d + lambdaLb7 d < 0`. -/
theorem lambdaLb_denom_neg {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaLb6 a d + lambdaLb7 d < 0 := by
  have ha' : a < 509 / 100 + 26 / 100 * d := by linarith [maxA_affine_upper hd.1]
  have hN : 275 + 38 * d < nlb a d := by
    dsimp [nlb]; nlinarith [sqrt101_bounds.1, sqrt101_bounds.2, sqrt201_bounds.1, hd.1, ha']
  have hR : radSq a d ≤ (509 / 100 + 26 / 100 * d) ^ 2 + d * (d + 20) + 101 := by
    dsimp [radSq]; nlinarith [ha₀, ha', hd.1]
  nlinarith [three_mul_lambdaLb_denom_eq a d, sq_nonneg d, hd.1]

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d + 1 / 10`, `lambdaUb4 a d < 0`. -/
theorem lambdaUb_denom_neg {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaUb4 a d < 0 := by
  have ha' : a < 509 / 100 + 26 / 100 * d := by linarith [maxA_affine_upper hd.1]
  have hN : 76 + 10 * d < nub a d := by
    dsimp [nub]; nlinarith [sqrt2_bounds.1, sqrt201_bounds.2, hd.1, ha₀, ha']
  have hR : radSq a d ≤ (509 / 100 + 26 / 100 * d) ^ 2 + d * (d + 20) + 101 := by
    dsimp [radSq]; nlinarith [ha₀, ha', hd.1]
  nlinarith [three_mul_lambdaUb4_eq a d, sq_nonneg d, hd.1]

private lemma ratio_cancel {A B num den : ℝ} (hnum : num = B * (A - B) / 3)
    (hden : den = (A - B) * (A + B) / 3) (hden_ne : den ≠ 0) : num / den = B / (A + B) := by
  have h1 : A - B ≠ 0 := fun h ↦ hden_ne (by rw [hden, h]; ring)
  have h2 : A + B ≠ 0 := fun h ↦ hden_ne (by rw [hden, h]; ring)
  rw [hnum, hden]; field_simp
private lemma lambdaLb_eq_nlb_ratio {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) :
    lambdaLb a d = 6 * nlb a d / (Real.sqrt 20301 * Real.sqrt (radSq a d) + 6 * nlb a d) := by
  have hN : 0 ≤ nlb a d := (nlb_pos_of_le_six hd (le_six_of_le_maxA_add hd ha₁)).le
  have hsqA : (Real.sqrt 20301 * Real.sqrt (radSq a d)) ^ 2 = 20301 * radSq a d := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (radSq_pos a d).le]
  rw [lambdaLb_def]; refine ratio_cancel ?_ ?_ (lambdaLb_denom_neg hd ha₀ ha₁).ne
  · rw [lambdaLb1_def, lambdaLb2_add_lambdaLb3_eq, Real.sqrt_sq hN, add_assoc,
      lambdaLb4_add_lambdaLb5_eq]; dsimp [radSq]; ring
  · linarith [three_mul_lambdaLb_denom_eq a d, hsqA]
private lemma lambdaUb_eq_nub_ratio {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) :
    lambdaUb a d = 3 * nub a d / (Real.sqrt 402 * Real.sqrt (radSq a d) + 3 * nub a d) := by
  have hN : 0 ≤ nub a d := (nub_pos_of_le_six hd ha₀ (le_six_of_le_maxA_add hd ha₁)).le
  have hsqA : (Real.sqrt 402 * Real.sqrt (radSq a d)) ^ 2 = 402 * radSq a d := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (radSq_pos a d).le]
  rw [lambdaUb_def]; refine ratio_cancel ?_ ?_ (lambdaUb_denom_neg hd ha₀ ha₁).ne
  · rw [lambdaUb1_mul_lambdaUb2_eq, Real.sqrt_mul (radSq_pos a d).le, Real.sqrt_sq hN, lambdaUb3_eq]
    ring
  · linarith [three_mul_lambdaUb4_eq a d, hsqA]
private lemma obp_opc_sub_gc_eq {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) :
    objectiveParallelism (objParalCut 0) (mipObj a d) -
      objectiveParallelism goodCut (mipObj a d) =
        nlb a d / (Real.sqrt 20301 * Real.sqrt (radSq a d)) := by
  have hS : (Real.sqrt (radSq a d) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (radSq_pos a d)).ne'
  have h101 : (Real.sqrt 101 : ℝ) ≠ 0 := by positivity
  have h201 : (Real.sqrt 201 : ℝ) ≠ 0 := by positivity
  rw [objectiveParallelism_objParalCut hd 0, objectiveParallelism_goodCut ha₀ hd,
    ← radSq_eq_norm_sq, sqrt_20301_eq]; dsimp [nlb]; field_simp
private lemma obp_gc_sub_isc_eq {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) :
    objectiveParallelism goodCut (mipObj a d) -
      objectiveParallelism (intSupCut 0) (mipObj a d) =
        nub a d / (Real.sqrt 402 * Real.sqrt (radSq a d)) := by
  have hS : (Real.sqrt (radSq a d) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (radSq_pos a d)).ne'
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have h201 : (Real.sqrt 201 : ℝ) ≠ 0 := by positivity
  rw [objectiveParallelism_goodCut ha₀ hd, objectiveParallelism_intSupCut ha₀ 0,
    ← radSq_eq_norm_sq, sqrt_402_eq]; dsimp [nub]; field_simp

/-- Objective-parallelism ratio formula for `lambdaLb a d` on `d ∈ [0, 1]`,
`0 ≤ a ≤ maxA d + 1 / 10`. -/
theorem lambdaLb_eq_obp_ratio {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) :
    lambdaLb a d = (objectiveParallelism (objParalCut 0) (mipObj a d) -
        objectiveParallelism goodCut (mipObj a d)) /
      (1 / 6 + (objectiveParallelism (objParalCut 0) (mipObj a d) -
        objectiveParallelism goodCut (mipObj a d))) := by
  have hS : (Real.sqrt (radSq a d) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (radSq_pos a d)).ne'
  have h20301 : (Real.sqrt 20301 : ℝ) ≠ 0 := by positivity
  have hN : 0 < nlb a d := nlb_pos_of_le_six hd (le_six_of_le_maxA_add hd ha₁)
  have hsum : (Real.sqrt 20301 * Real.sqrt (radSq a d) + 6 * nlb a d : ℝ) ≠ 0 := by
    positivity [Real.sqrt_pos.mpr (radSq_pos a d)]
  rw [lambdaLb_eq_nlb_ratio hd ha₀ ha₁, obp_opc_sub_gc_eq hd ha₀]; field_simp

/-- Objective-parallelism ratio formula for `lambdaUb a d` on `d ∈ [0, 1]`,
`0 ≤ a ≤ maxA d + 1 / 10`. -/
theorem lambdaUb_eq_obp_ratio {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) :
    lambdaUb a d = (objectiveParallelism goodCut (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d)) /
      (1 / 3 + (objectiveParallelism goodCut (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d))) := by
  have hS : (Real.sqrt (radSq a d) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (radSq_pos a d)).ne'
  have h402 : (Real.sqrt 402 : ℝ) ≠ 0 := by positivity
  have hN : 0 < nub a d := nub_pos_of_le_six hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  have hsum : (Real.sqrt 402 * Real.sqrt (radSq a d) + 3 * nub a d : ℝ) ≠ 0 := by
    positivity [Real.sqrt_pos.mpr (radSq_pos a d)]
  rw [lambdaUb_eq_nub_ratio hd ha₀ ha₁, obp_gc_sub_isc_eq hd ha₀]; field_simp

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d + 1 / 10`, `lambdaLb a d ∈ (0, 1)`. -/
theorem lambdaLb_mem_Ioo {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaLb a d ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lambdaLb_eq_nlb_ratio hd ha₀ ha₁]
  have hA : 0 < Real.sqrt 20301 * Real.sqrt (radSq a d) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (radSq_pos a d))
  have hB : 0 < 6 * nlb a d := by linarith [nlb_pos_of_le_six hd (le_six_of_le_maxA_add hd ha₁)]
  exact ⟨div_pos hB (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d + 1 / 10`, `lambdaUb a d ∈ (0, 1)`. -/
theorem lambdaUb_mem_Ioo {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaUb a d ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lambdaUb_eq_nub_ratio hd ha₀ ha₁]
  have hA : 0 < Real.sqrt 402 * Real.sqrt (radSq a d) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (radSq_pos a d))
  have hB : 0 < 3 * nub a d :=
    by linarith [nub_pos_of_le_six hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  exact ⟨div_pos hB (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `lambdaLb` is continuous on `{p | p.2 ∈ [0, 1] ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2 + 1 / 10}`. -/
theorem continuousOn_lambdaLb_ext :
    ContinuousOn (fun p : ℝ × ℝ ↦ lambdaLb p.1 p.2)
      {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2 + 1 / 10} := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
      6 * nlb p.1 p.2 / (Real.sqrt 20301 * Real.sqrt (radSq p.1 p.2) + 6 * nlb p.1 p.2)) ?_
    fun p ⟨hd, ha₀, ha₁⟩ ↦ lambdaLb_eq_nlb_ratio hd ha₀ ha₁
  refine (by dsimp [nlb]; fun_prop : Continuous fun p : ℝ × ℝ ↦ 6 * nlb p.1 p.2).continuousOn.div
    (by dsimp [radSq, nlb]; fun_prop : Continuous _).continuousOn fun p ⟨hd, _, ha₁⟩ ↦ ?_
  have hN := nlb_pos_of_le_six hd (le_six_of_le_maxA_add hd ha₁)
  positivity [Real.sqrt_pos.mpr (radSq_pos p.1 p.2)]

/-- `lambdaLb` is continuous on `{p | p.2 ∈ [0, 1] ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2}`. -/
theorem continuousOn_lambdaLb :
    ContinuousOn (fun p : ℝ × ℝ ↦ lambdaLb p.1 p.2)
      {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2} :=
  continuousOn_lambdaLb_ext.mono fun _ ⟨hd, ha₀, ha₁⟩ ↦ ⟨hd, ha₀, by linarith⟩

/-- `lambdaUb` is continuous on `{p | p.2 ∈ [0, 1] ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2 + 1 / 10}`. -/
theorem continuousOn_lambdaUb_ext :
    ContinuousOn (fun p : ℝ × ℝ ↦ lambdaUb p.1 p.2)
      {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2 + 1 / 10} := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
      3 * nub p.1 p.2 / (Real.sqrt 402 * Real.sqrt (radSq p.1 p.2) + 3 * nub p.1 p.2)) ?_
    fun p ⟨hd, ha₀, ha₁⟩ ↦ lambdaUb_eq_nub_ratio hd ha₀ ha₁
  refine (by dsimp [nub]; fun_prop : Continuous fun p : ℝ × ℝ ↦ 3 * nub p.1 p.2).continuousOn.div
    (by dsimp [radSq, nub]; fun_prop : Continuous _).continuousOn fun p ⟨hd, ha₀, ha₁⟩ ↦ ?_
  have hN := nub_pos_of_le_six hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  positivity [Real.sqrt_pos.mpr (radSq_pos p.1 p.2)]

/-- `lambdaUb` is continuous on `{p | p.2 ∈ [0, 1] ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2}`. -/
theorem continuousOn_lambdaUb :
    ContinuousOn (fun p : ℝ × ℝ ↦ lambdaUb p.1 p.2)
      {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ maxA p.2} :=
  continuousOn_lambdaUb_ext.mono fun _ ⟨hd, ha₀, ha₁⟩ ↦ ⟨hd, ha₀, by linarith⟩

end ClosedFormIdentities

section ScoreThresholds

private noncomputable def uVal (a d : ℝ) : ℝ :=
  3 * (objectiveParallelism goodCut (mipObj a d) - objectiveParallelism (intSupCut 0) (mipObj a d))
private noncomputable def vVal (a d : ℝ) : ℝ :=
  6 * (objectiveParallelism (objParalCut 0) (mipObj a d) -
    objectiveParallelism goodCut (mipObj a d))
private lemma uVal_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) :
    0 < uVal a d := by
  rw [uVal, obp_gc_sub_isc_eq hd ha₀]
  exact mul_pos (by norm_num) (div_pos (nub_pos_of_le_six hd ha₀ ha₁)
    (mul_pos (by positivity) (Real.sqrt_pos.mpr (radSq_pos a d))))
private lemma vVal_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) :
    0 < vVal a d := by
  rw [vVal, obp_opc_sub_gc_eq hd ha₀]
  exact mul_pos (by norm_num) (div_pos (nlb_pos_of_le_six hd ha₁)
    (mul_pos (by positivity) (Real.sqrt_pos.mpr (radSq_pos a d))))
private lemma lambdaUb_eq_uVal {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaUb a d = uVal a d / (1 + uVal a d) := by
  have hu := uVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  have hu3 : objectiveParallelism goodCut (mipObj a d) -
      objectiveParallelism (intSupCut 0) (mipObj a d) = uVal a d / 3 := by dsimp [uVal]; ring
  have h1 : (1 / 3 + uVal a d / 3 : ℝ) ≠ 0 := by linarith
  have h2 : (1 + uVal a d : ℝ) ≠ 0 := by linarith
  rw [lambdaUb_eq_obp_ratio hd ha₀ ha₁, hu3]; field_simp
private lemma lambdaLb_eq_vVal {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : lambdaLb a d = vVal a d / (1 + vVal a d) := by
  have hv := vVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  have hv6 : objectiveParallelism (objParalCut 0) (mipObj a d) -
      objectiveParallelism goodCut (mipObj a d) = vVal a d / 6 := by dsimp [vVal]; ring
  have h1 : (1 / 6 + vVal a d / 6 : ℝ) ≠ 0 := by linarith
  have h2 : (1 + vVal a d : ℝ) ≠ 0 := by linarith
  rw [lambdaLb_eq_obp_ratio hd ha₀ ha₁, hv6]; field_simp
private lemma mul_unit_ratio_sub {u c lam : ℝ} (hu : 0 < 1 + u) :
    (1 + u) / c * (u / (1 + u) - lam) = u / c - (1 + u) / c * lam := by
  rw [mul_sub, div_mul_div_comm, mul_comm (1 + u), mul_div_mul_right _ _ hu.ne']
private lemma mul_sub_unit_ratio {u c lam : ℝ} (hu : 0 < 1 + u) :
    (1 + u) / c * (lam - u / (1 + u)) = (1 + u) / c * lam - u / c := by
  linarith [mul_unit_ratio_sub (c := c) (lam := lam) hu]
private lemma score_gc_sub_isc_eq {a d : ℝ} (hu : 0 < 1 + uVal a d) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) -
      simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) =
        (1 + uVal a d) / 3 * (uVal a d / (1 + uVal a d) - lam) := by
  rw [mul_unit_ratio_sub hu, simpleCutScore_intSupCut_eq, simpleCutScore_def, simpleCutScore_def,
    integerSupport_intSupCut, integerSupport_goodCut]; dsimp [uVal]; ring
private lemma score_gc_sub_opc_eq {a d : ℝ} (hv : 0 < 1 + vVal a d) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) -
      simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) =
        (1 + vVal a d) / 6 * (lam - vVal a d / (1 + vVal a d)) := by
  rw [mul_sub_unit_ratio hv, simpleCutScore_objParalCut_eq, simpleCutScore_def, simpleCutScore_def,
    integerSupport_objParalCut, integerSupport_goodCut]; dsimp [vVal]; ring

/-- Membership in `goodCutLambdaSet a d` is independent of the shifts `ε₁, ε₂`. -/
theorem mem_goodCutLambdaSet_iff_scores (a d lam ε₁ ε₂ : ℝ) :
    lam ∈ goodCutLambdaSet a d ↔ lam ∈ Set.Icc (0 : ℝ) 1 ∧
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) ∧
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) := by
  simp only [mem_goodCutLambdaSet_iff, simpleCutScore_intSupCut_eq, simpleCutScore_objParalCut_eq]

/-- `goodCut` scores at least `intSupCut ε` iff `lam ≤ lambdaUb a d`. -/
theorem simpleCutScore_intSupCut_le_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) ≤
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lam ≤ lambdaUb a d := by
  have hu : 0 < 1 + uVal a d := by linarith [uVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [← sub_nonneg, score_gc_sub_isc_eq hu, lambdaUb_eq_uVal hd ha₀ ha₁,
    mul_nonneg_iff_of_pos_left (by linarith), sub_nonneg]

/-- Strict reverse counterpart of `simpleCutScore_intSupCut_le_goodCut_iff`. -/
theorem simpleCutScore_goodCut_lt_intSupCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) ↔ lambdaUb a d < lam :=
  lt_iff_lt_of_le_iff_le (simpleCutScore_intSupCut_le_goodCut_iff hd ha₀ ha₁ lam ε)

/-- `goodCut` strictly outscores `intSupCut ε` iff `lam < lambdaUb a d`. -/
theorem simpleCutScore_intSupCut_lt_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) <
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lam < lambdaUb a d := by
  have hu : 0 < 1 + uVal a d := by linarith [uVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [← sub_pos, score_gc_sub_isc_eq hu, lambdaUb_eq_uVal hd ha₀ ha₁,
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- Equality counterpart of `simpleCutScore_intSupCut_le_goodCut_iff`. -/
theorem simpleCutScore_intSupCut_eq_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) =
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lam = lambdaUb a d := by
  have hu : 0 < 1 + uVal a d := by linarith [uVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [eq_comm, ← sub_eq_zero, score_gc_sub_isc_eq hu, lambdaUb_eq_uVal hd ha₀ ha₁,
    mul_eq_zero_iff_left (by linarith), sub_eq_zero, eq_comm]

/-- `goodCut` scores at least `objParalCut ε` iff `lambdaLb a d ≤ lam`. -/
theorem simpleCutScore_objParalCut_le_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) ≤
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lambdaLb a d ≤ lam := by
  have hv : 0 < 1 + vVal a d := by linarith [vVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [← sub_nonneg, score_gc_sub_opc_eq hv, lambdaLb_eq_vVal hd ha₀ ha₁,
    mul_nonneg_iff_of_pos_left (by linarith), sub_nonneg]

/-- Strict reverse counterpart of `simpleCutScore_objParalCut_le_goodCut_iff`. -/
theorem simpleCutScore_goodCut_lt_objParalCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) ↔ lam < lambdaLb a d :=
  lt_iff_lt_of_le_iff_le (simpleCutScore_objParalCut_le_goodCut_iff hd ha₀ ha₁ lam ε)

/-- `goodCut` strictly outscores `objParalCut ε` iff `lambdaLb a d < lam`. -/
theorem simpleCutScore_objParalCut_lt_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) <
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lambdaLb a d < lam := by
  have hv : 0 < 1 + vVal a d := by linarith [vVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [← sub_pos, score_gc_sub_opc_eq hv, lambdaLb_eq_vVal hd ha₀ ha₁,
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- Equality counterpart of `simpleCutScore_objParalCut_le_goodCut_iff`. -/
theorem simpleCutScore_objParalCut_eq_goodCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d + 1 / 10) (lam ε : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) =
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ↔ lam = lambdaLb a d := by
  have hv : 0 < 1 + vVal a d := by linarith [vVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)]
  rw [eq_comm, ← sub_eq_zero, score_gc_sub_opc_eq hv, lambdaLb_eq_vVal hd ha₀ ha₁,
    mul_eq_zero_iff_left (by linarith), sub_eq_zero]

end ScoreThresholds

section RegionGeometry

private lemma div_sqrt_mul_eq (x n s : ℝ) (hn : 0 < n) :
    x / (Real.sqrt n * s) = x * Real.sqrt n / n / s := by
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [← div_div]; congr 1
  rw [div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne']; linear_combination -x * hsq

private lemma obp_linear_comb_eq_maxA_sub {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) :
    13534 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2) *
      (3 * objectiveParallelism goodCut (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d) -
        2 * objectiveParallelism (objParalCut 0) (mipObj a d)) =
      (6767 * Real.sqrt 2 - 202 * Real.sqrt 201) * (maxA d - a) := by
  set S := Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2)
  have hS : S ≠ 0 := by dsimp [S]; positivity
  rw [objectiveParallelism_goodCut ha₀ hd, objectiveParallelism_intSupCut ha₀ 0,
    objectiveParallelism_objParalCut hd 0, div_sqrt_mul_eq _ 201 S (by norm_num),
    div_sqrt_mul_eq _ 2 S (by norm_num), div_sqrt_mul_eq _ 101 S (by norm_num)]
  have hlhs : 13534 * S * (3 * ((110 + a + 10 * d) * Real.sqrt 201 / 201 / S) -
      (1 + a) * Real.sqrt 2 / 2 / S - 2 * ((101 + 10 * d) * Real.sqrt 101 / 101 / S)) =
      202 * (110 + a + 10 * d) * Real.sqrt 201 - 6767 * (1 + a) * Real.sqrt 2 -
        268 * (101 + 10 * d) * Real.sqrt 101 := by field_simp; ring
  rw [hlhs, mul_sub, maxA_def, mul_div_cancel₀ _ maxA_denom_pos.ne']; ring

/-- Every tuple `(a, d, lam) ∈ goodCutRegion` satisfies `a ≤ maxA d`. -/
theorem le_maxA_of_mem_goodCutRegion {a d lam : ℝ} (h : (a, d, lam) ∈ goodCutRegion) :
    a ≤ maxA d := by
  rw [mem_goodCutRegion_iff] at h; rcases h with ⟨ha₀, hd, hlam, h1, h2⟩
  rw [simpleCutScore_def, simpleCutScore_def, integerSupport_intSupCut,
    integerSupport_goodCut] at h1
  rw [simpleCutScore_def, simpleCutScore_def, integerSupport_objParalCut,
    integerSupport_goodCut] at h2
  rcases eq_or_lt_of_le hlam.2 with rfl | hlt
  · norm_num at h1
  · have hcomb : 0 ≤ (1 - lam) * (3 * objectiveParallelism goodCut (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d) -
        2 * objectiveParallelism (objParalCut 0) (mipObj a d)) := by linarith
    have hobp := nonneg_of_mul_nonneg_right hcomb (by linarith)
    have hmul : 0 ≤ (6767 * Real.sqrt 2 - 202 * Real.sqrt 201) * (maxA d - a) := by
      rw [← obp_linear_comb_eq_maxA_sub hd ha₀]; positivity
    linarith [nonneg_of_mul_nonneg_right hmul maxA_denom_pos]

/-- Whenever `d ∈ [0, 1]` and `maxA d < a`, `goodCutLambdaSet a d` is empty. -/
theorem goodCutLambdaSet_eq_empty_of_maxA_lt {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha : maxA d < a) : goodCutLambdaSet a d = ∅ := by
  ext lam; simp only [Set.mem_empty_iff_false, iff_false]; intro hlam
  exact not_le_of_gt ha (le_maxA_of_mem_goodCutRegion
    ((mem_goodCutRegion_iff_mem_goodCutLambdaSet a d lam).mpr
      ⟨le_trans (maxA_pos hd).le ha.le, hd, hlam⟩))

private noncomputable def maxACoeff (a d : ℝ) : ℝ :=
  3 * (6767 * Real.sqrt 2 - 202 * Real.sqrt 201) / (13534 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2))
private lemma maxACoeff_pos (a d : ℝ) : 0 < maxACoeff a d :=
  div_pos (mul_pos (by norm_num) maxA_denom_pos) (by positivity)
private lemma unit_ratio_sub_eq {u v : ℝ} (hu : 0 < 1 + u) (hv : 0 < 1 + v) :
    u / (1 + u) - v / (1 + v) = (u - v) / ((1 + u) * (1 + v)) := by
  have h1 : 1 + u ≠ 0 := hu.ne'; have h2 : 1 + v ≠ 0 := hv.ne'; field_simp; ring
private lemma uVal_sub_vVal_eq {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) :
    uVal a d - vVal a d = maxACoeff a d * (maxA d - a) := by
  have hS : (13534 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2) : ℝ) ≠ 0 := by positivity
  have h := obp_linear_comb_eq_maxA_sub hd ha₀
  dsimp [uVal, vVal, maxACoeff]; rw [div_mul_eq_mul_div, eq_div_iff hS]; linear_combination 3 * h
private lemma lambdaUb_sub_lambdaLb_sign {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d + 1 / 10) : ∃ K > 0, lambdaUb a d - lambdaLb a d = K * (maxA d - a) := by
  have hu := uVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  have hv := vVal_pos hd ha₀ (le_six_of_le_maxA_add hd ha₁)
  refine ⟨maxACoeff a d / ((1 + uVal a d) * (1 + vVal a d)),
    div_pos (maxACoeff_pos a d) (mul_pos (by linarith) (by linarith)), ?_⟩
  rw [lambdaUb_eq_uVal hd ha₀ ha₁, lambdaLb_eq_vVal hd ha₀ ha₁,
    unit_ratio_sub_eq (by linarith) (by linarith), uVal_sub_vVal_eq hd ha₀, mul_div_right_comm]

/-- At `a = maxA d` for `d ∈ [0, 1]`, the upper and lower `λ`-bounds coincide. -/
theorem lambdaUb_maxA_eq_lambdaLb_maxA {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    lambdaUb (maxA d) d = lambdaLb (maxA d) d := by
  obtain ⟨K, _, hK⟩ := lambdaUb_sub_lambdaLb_sign hd (maxA_pos hd).le (by linarith)
  linarith [show K * (maxA d - maxA d) = 0 by ring]

/-- At `a = maxA d` and `lam = lambdaUb (maxA d) d`, all three candidate cuts have equal score. -/
theorem simpleCutScore_eq_at_maxA {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars (lambdaUb (maxA d) d) goodCut (mipObj (maxA d) d) =
      simpleCutScore mipIntVars (lambdaUb (maxA d) d) (intSupCut ε₁) (mipObj (maxA d) d) ∧
    simpleCutScore mipIntVars (lambdaUb (maxA d) d) goodCut (mipObj (maxA d) d) =
      simpleCutScore mipIntVars (lambdaUb (maxA d) d) (objParalCut ε₂) (mipObj (maxA d) d) := by
  have ha₀ : 0 ≤ maxA d := (maxA_pos hd).le; have ha₁ : maxA d ≤ maxA d + 1 / 10 := by linarith
  exact ⟨((simpleCutScore_intSupCut_eq_goodCut_iff hd ha₀ ha₁ _ ε₁).mpr rfl).symm,
    ((simpleCutScore_objParalCut_eq_goodCut_iff hd ha₀ ha₁ _ ε₂).mpr
      (lambdaUb_maxA_eq_lambdaLb_maxA hd)).symm⟩

/-- For `d ∈ [0, 1]` and `0 ≤ a < maxA d`, `0 < lambdaUb a d - lambdaLb a d`. -/
theorem lambdaUb_sub_lambdaLb_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a < maxA d) : 0 < lambdaUb a d - lambdaLb a d := by
  obtain ⟨K, hKpos, hK⟩ := lambdaUb_sub_lambdaLb_sign hd ha₀ (by linarith)
  rw [hK]; exact mul_pos hKpos (sub_pos.mpr ha₁)

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lambdaUb a d = lambdaLb a d ↔ a = maxA d`. -/
theorem lambdaUb_eq_lambdaLb_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d) : lambdaUb a d = lambdaLb a d ↔ a = maxA d := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ lambdaUb_maxA_eq_lambdaLb_maxA hd⟩
  rcases lt_or_eq_of_le ha₁ with hlt | rfl
  · linarith [lambdaUb_sub_lambdaLb_pos hd ha₀ hlt]
  · rfl

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lambdaLb a d ≤ lambdaUb a d`. -/
theorem lambdaLb_le_lambdaUb {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d) : lambdaLb a d ≤ lambdaUb a d := by
  rcases lt_or_eq_of_le ha₁ with hlt | rfl
  · linarith [lambdaUb_sub_lambdaLb_pos hd ha₀ hlt]
  · exact (lambdaUb_maxA_eq_lambdaLb_maxA hd).symm.le

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `goodCutLambdaSet a d = [lambdaLb a d, lambdaUb a d]`. -/
theorem goodCutLambdaSet_eq_Icc {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ maxA d) : goodCutLambdaSet a d = Set.Icc (lambdaLb a d) (lambdaUb a d) := by
  have ha' : a ≤ maxA d + 1 / 10 := by linarith
  have hlb := lambdaLb_mem_Ioo hd ha₀ ha'; have hub := lambdaUb_mem_Ioo hd ha₀ ha'
  ext lam
  rw [mem_goodCutLambdaSet_iff, simpleCutScore_intSupCut_le_goodCut_iff hd ha₀ ha',
    simpleCutScore_objParalCut_le_goodCut_iff hd ha₀ ha', Set.mem_Icc, Set.mem_Icc]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2, h1⟩,
    fun ⟨h2, h1⟩ ↦ ⟨⟨by linarith [hlb.1], by linarith [hub.2]⟩, h1, h2⟩⟩

/-- For every `d ∈ [0, 1]`, there exists `lam` such that `(maxA d, d, lam) ∈ goodCutRegion`. -/
theorem exists_mem_goodCutRegion_maxA {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ∃ lam, (maxA d, d, lam) ∈ goodCutRegion := by
  refine ⟨lambdaUb (maxA d) d, ?_⟩
  rw [mem_goodCutRegion_iff_mem_goodCutLambdaSet,
    goodCutLambdaSet_eq_Icc hd (maxA_pos hd).le le_rfl]
  exact ⟨(maxA_pos hd).le, hd, (lambdaUb_maxA_eq_lambdaLb_maxA hd).symm.le, le_rfl⟩

/-- For `d ∈ [0, 1]`, `maxA d` is the greatest `a` with `∃ lam, (a, d, lam) ∈ goodCutRegion`. -/
theorem isGreatest_maxA {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {a : ℝ | ∃ lam, (a, d, lam) ∈ goodCutRegion} (maxA d) :=
  ⟨exists_mem_goodCutRegion_maxA hd, fun _ ⟨_, h⟩ ↦ le_maxA_of_mem_goodCutRegion h⟩

/-- Explicit characterization of `goodCutRegion` via `maxA`, `lambdaLb`, and `lambdaUb`. -/
theorem goodCutRegion_eq :
    goodCutRegion = {p : ℝ × ℝ × ℝ | p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p.1 ∧
      p.1 ≤ maxA p.2.1 ∧ p.2.2 ∈ Set.Icc (lambdaLb p.1 p.2.1) (lambdaUb p.1 p.2.1)} := by
  ext ⟨a, d, lam⟩; rw [mem_goodCutRegion_iff_mem_goodCutLambdaSet, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hd, ha₀, ha₁, hlam⟩ ↦ ?_⟩
  · have hmax := le_maxA_of_mem_goodCutRegion
      ((mem_goodCutRegion_iff_mem_goodCutLambdaSet a d lam).mpr h)
    rcases h with ⟨ha₀, hd, hlam⟩
    rw [goodCutLambdaSet_eq_Icc hd ha₀ hmax] at hlam; exact ⟨hd, ha₀, hmax, hlam⟩
  · rw [goodCutLambdaSet_eq_Icc hd ha₀ ha₁]; exact ⟨ha₀, hd, hlam⟩

end RegionGeometry

section EqualScoreCurve

/-- `d ↦ lambdaUb (maxA d) d` is continuous on `[0, 1]`. -/
theorem continuousOn_lambdaUb_maxA :
    ContinuousOn (fun d ↦ lambdaUb (maxA d) d) (Set.Icc (0 : ℝ) 1) :=
  show ContinuousOn ((fun p : ℝ × ℝ ↦ lambdaUb p.1 p.2) ∘ fun d ↦ (maxA d, d)) (Set.Icc 0 1) from
    continuousOn_lambdaUb.comp (continuous_maxA.prodMk continuous_id).continuousOn
      fun _ hd ↦ ⟨hd, (maxA_pos hd).le, le_rfl⟩

/-- `d ↦ lambdaLb (maxA d) d` is continuous on `[0, 1]`. -/
theorem continuousOn_lambdaLb_maxA :
    ContinuousOn (fun d ↦ lambdaLb (maxA d) d) (Set.Icc (0 : ℝ) 1) :=
  show ContinuousOn ((fun p : ℝ × ℝ ↦ lambdaLb p.1 p.2) ∘ fun d ↦ (maxA d, d)) (Set.Icc 0 1) from
    continuousOn_lambdaLb.comp (continuous_maxA.prodMk continuous_id).continuousOn
      fun _ hd ↦ ⟨hd, (maxA_pos hd).le, le_rfl⟩

/-- Strict endpoint inequality `lambdaUb (maxA 0) 0 < lambdaUb (maxA 1) 1`. -/
theorem lambdaUb_maxA_zero_lt_one : lambdaUb (maxA 0) 0 < lambdaUb (maxA 1) 1 := by
  have hd0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt0 : lambdaUb (maxA 0) 0 < 103 / 200 := by
    rw [lambdaUb_eq_nub_ratio hd0 (maxA_pos hd0).le (by linarith)]
    have ha0 := (maxA_bounds hd0).1
    have hnub0 : nub (maxA 0) 0 < 78 := by
      dsimp [nub]; nlinarith [sqrt2_bounds.2, sqrt201_bounds.1, ha0]
    have hR0 : 224 < Real.sqrt 402 * Real.sqrt (radSq (maxA 0) 0) := by
      rw [← Real.sqrt_mul (by norm_num), Real.lt_sqrt (by norm_num)]; dsimp [radSq]; nlinarith [ha0]
    have hden0 : 0 < Real.sqrt 402 * Real.sqrt (radSq (maxA 0) 0) + 3 * nub (maxA 0) 0 := by
      linarith [nub_pos_of_le_six hd0 (maxA_pos hd0).le (maxA_lt_six hd0).le]
    rw [div_lt_iff₀ hden0]; linarith
  have hgt1 : 103 / 200 < lambdaUb (maxA 1) 1 := by
    rw [lambdaUb_eq_nub_ratio hd1 (maxA_pos hd1).le (by linarith)]
    have ha1_lo := (maxA_bounds hd1).1; have ha1_hi := (maxA_bounds hd1).2
    have hdiff : Real.sqrt 201 - Real.sqrt 2 < 12764 / 1000 := by
      linarith [sqrt2_bounds.1, sqrt201_bounds.2]
    have hnub1 : 883 / 10 < nub (maxA 1) 1 := by
      dsimp [nub]; nlinarith [sqrt2_bounds.1, sqrt201_bounds.2, ha1_lo, ha1_hi, hdiff]
    have hR1 : Real.sqrt 402 * Real.sqrt (radSq (maxA 1) 1) < 246 := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by norm_num)]
      dsimp [radSq]; nlinarith [ha1_lo, ha1_hi]
    have hden1 : 0 < Real.sqrt 402 * Real.sqrt (radSq (maxA 1) 1) + 3 * nub (maxA 1) 1 := by
      positivity [Real.sqrt_pos.mpr (radSq_pos (maxA 1) 1)]
    rw [lt_div_iff₀ hden1]; linarith
  exact lt_trans hlt0 hgt1

/-- The endpoints `lambdaUb (maxA 0) 0` and `lambdaUb (maxA 1) 1` are distinct. -/
theorem lambdaUb_maxA_zero_ne_one : lambdaUb (maxA 0) 0 ≠ lambdaUb (maxA 1) 1 :=
  lambdaUb_maxA_zero_lt_one.ne

end EqualScoreCurve

section PerturbedIntervals

/-- `lambdaInterval` equals `goodCutLambdaSet` at `shiftedMaxA d epsHat`. -/
theorem lambdaInterval_shiftedMaxA_eq {d epsHat : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (he₀ : 0 < epsHat) (he₁ : epsHat ≤ maxA d) :
    lambdaInterval (shiftedMaxA d epsHat) d = goodCutLambdaSet (shiftedMaxA d epsHat) d := by
  rw [lambdaInterval_def, goodCutLambdaSet_eq_Icc hd (by rw [shiftedMaxA_def]; linarith)
    (by rw [shiftedMaxA_def]; linarith)]

/-- Inclusion corollary `lambdaInterval (shiftedMaxA d epsHat) d ⊆ goodCutLambdaSet ...`. -/
theorem lambdaInterval_shiftedMaxA_subset {d epsHat : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (he₀ : 0 < epsHat) (he₁ : epsHat ≤ maxA d) :
    lambdaInterval (shiftedMaxA d epsHat) d ⊆ goodCutLambdaSet (shiftedMaxA d epsHat) d :=
  (lambdaInterval_shiftedMaxA_eq hd he₀ he₁).le

/-- `lambdaInterval (shiftedMaxA d epsHat) d` has strictly positive length. -/
theorem lambdaUb_sub_lambdaLb_shiftedMaxA_pos {d epsHat : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (he₀ : 0 < epsHat) (he₁ : epsHat ≤ maxA d) :
    0 < lambdaUb (shiftedMaxA d epsHat) d - lambdaLb (shiftedMaxA d epsHat) d :=
  lambdaUb_sub_lambdaLb_pos hd (by rw [shiftedMaxA_def]; linarith)
    (by rw [shiftedMaxA_def]; linarith)

end PerturbedIntervals

section CrossoverRanking

/-- Weight threshold `λ` at which `intSupCut` and `objParalCut` achieve equal `simpleCutScore`. -/
noncomputable def crossoverLambda (a d : ℝ) : ℝ :=
  (objectiveParallelism (objParalCut 0) (mipObj a d) -
    objectiveParallelism (intSupCut 0) (mipObj a d)) /
  (1 / 2 + (objectiveParallelism (objParalCut 0) (mipObj a d) -
    objectiveParallelism (intSupCut 0) (mipObj a d)))

lemma crossoverLambda_def (a d : ℝ) :
    crossoverLambda a d = (objectiveParallelism (objParalCut 0) (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d)) /
      (1 / 2 + (objectiveParallelism (objParalCut 0) (mipObj a d) -
        objectiveParallelism (intSupCut 0) (mipObj a d))) := by rfl

private noncomputable def wVal (a d : ℝ) : ℝ :=
  2 * (objectiveParallelism (objParalCut 0) (mipObj a d) -
    objectiveParallelism (intSupCut 0) (mipObj a d))
private lemma wVal_eq (a d : ℝ) : wVal a d = 2 / 3 * uVal a d + 1 / 3 * vVal a d := by
  dsimp [uVal, vVal, wVal]; ring
private lemma wVal_pos {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) :
    0 < wVal a d := by rw [wVal_eq]; linarith [uVal_pos hd ha₀ ha₁, vVal_pos hd ha₀ ha₁]
private lemma crossoverLambda_eq_wVal {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 6) : crossoverLambda a d = wVal a d / (1 + wVal a d) := by
  have hw := wVal_pos hd ha₀ ha₁
  have hw2 : objectiveParallelism (objParalCut 0) (mipObj a d) -
      objectiveParallelism (intSupCut 0) (mipObj a d) = wVal a d / 2 := by dsimp [wVal]; ring
  have h1 : (1 / 2 + wVal a d / 2 : ℝ) ≠ 0 := by linarith
  have h2 : (1 + wVal a d : ℝ) ≠ 0 := by linarith
  rw [crossoverLambda_def, hw2]; field_simp
private lemma score_isc_sub_opc_eq {a d : ℝ} (hw : 0 < 1 + wVal a d) (lam ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) -
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) =
        (1 + wVal a d) / 2 * (lam - wVal a d / (1 + wVal a d)) := by
  rw [mul_sub_unit_ratio hw, simpleCutScore_intSupCut_eq, simpleCutScore_objParalCut_eq,
    simpleCutScore_def, simpleCutScore_def, integerSupport_intSupCut, integerSupport_objParalCut]
  dsimp [wVal]; ring

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ 6`, `crossoverLambda a d ∈ (0, 1)`. -/
theorem crossoverLambda_mem_Ioo {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 6) : crossoverLambda a d ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [crossoverLambda_eq_wVal hd ha₀ ha₁]; have hw := wVal_pos hd ha₀ ha₁
  exact ⟨div_pos hw (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `intSupCut ε₁` scores at least `objParalCut ε₂` iff `crossoverLambda a d ≤ lam`. -/
theorem simpleCutScore_objParalCut_le_intSupCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) (lam ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ≤
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ↔ crossoverLambda a d ≤ lam := by
  have hw : 0 < 1 + wVal a d := by linarith [wVal_pos hd ha₀ ha₁]
  rw [← sub_nonneg, score_isc_sub_opc_eq hw, crossoverLambda_eq_wVal hd ha₀ ha₁,
    mul_nonneg_iff_of_pos_left (by linarith), sub_nonneg]

/-- Strict reverse counterpart of `simpleCutScore_objParalCut_le_intSupCut_iff`. -/
theorem simpleCutScore_intSupCut_lt_objParalCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) (lam ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) <
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ↔ lam < crossoverLambda a d :=
  lt_iff_lt_of_le_iff_le (simpleCutScore_objParalCut_le_intSupCut_iff hd ha₀ ha₁ lam ε₁ ε₂)

/-- `intSupCut ε₁` strictly outscores `objParalCut ε₂` iff `crossoverLambda a d < lam`. -/
theorem simpleCutScore_objParalCut_lt_intSupCut_iff {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 6) (lam ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) <
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ↔ crossoverLambda a d < lam := by
  have hw : 0 < 1 + wVal a d := by linarith [wVal_pos hd ha₀ ha₁]
  rw [← sub_pos, score_isc_sub_opc_eq hw, crossoverLambda_eq_wVal hd ha₀ ha₁,
    mul_pos_iff_of_pos_left (by linarith), sub_pos]

private lemma unit_ratio_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  have hsub := unit_ratio_sub_eq (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + x)
  linarith [div_nonneg (by linarith : 0 ≤ y - x)
    (mul_nonneg (by linarith : 0 ≤ 1 + y) (by linarith : 0 ≤ 1 + x))]
private lemma unit_ratio_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  have hsub := unit_ratio_sub_eq (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + x)
  linarith [div_pos (by linarith : 0 < y - x)
    (mul_pos (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + x))]

/-- For `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `crossoverLambda a d ∈ [lambdaLb a d, lambdaUb a d]`. -/
theorem lambdaLb_le_crossoverLambda_and_le_lambdaUb {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) :
    lambdaLb a d ≤ crossoverLambda a d ∧ crossoverLambda a d ≤ lambdaUb a d := by
  have ha6 : a ≤ 6 := le_trans ha₁ (maxA_lt_six hd).le
  have ha' : a ≤ maxA d + 1 / 10 := by linarith
  have huv : vVal a d ≤ uVal a d := by
    linarith [uVal_sub_vVal_eq hd ha₀, mul_nonneg (maxACoeff_pos a d).le (sub_nonneg.mpr ha₁)]
  rw [lambdaLb_eq_vVal hd ha₀ ha', lambdaUb_eq_uVal hd ha₀ ha', crossoverLambda_eq_wVal hd ha₀ ha6]
  exact ⟨unit_ratio_le (vVal_pos hd ha₀ ha6) (by linarith [wVal_eq a d]),
    unit_ratio_le (wVal_pos hd ha₀ ha6) (by linarith [wVal_eq a d])⟩

/-- For `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and `lambdaUb a d < lam`, `intSupCut ε₁` strictly outscores
both `goodCut` and `objParalCut ε₂`. -/
theorem intSupCut_strict_best_of_lambdaUb_lt {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) (hlam : lambdaUb a d < lam) (ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ∧
    simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) <
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) :=
  ⟨(simpleCutScore_goodCut_lt_intSupCut_iff hd ha₀ (by linarith) lam ε₁).mpr hlam,
    (simpleCutScore_objParalCut_lt_intSupCut_iff hd ha₀ (le_trans ha₁ (maxA_lt_six hd).le)
      lam ε₁ ε₂).mpr (lt_of_le_of_lt (lambdaLb_le_crossoverLambda_and_le_lambdaUb hd ha₀ ha₁).2
        hlam)⟩

/-- For `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and `lam < lambdaLb a d`, `objParalCut ε₂` strictly
outscores both `goodCut` and `intSupCut ε₁`. -/
theorem objParalCut_strict_best_of_lt_lambdaLb {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) (hlam : lam < lambdaLb a d) (ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ∧
    simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) <
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) :=
  ⟨(simpleCutScore_goodCut_lt_objParalCut_iff hd ha₀ (by linarith) lam ε₂).mpr hlam,
    (simpleCutScore_intSupCut_lt_objParalCut_iff hd ha₀ (le_trans ha₁ (maxA_lt_six hd).le)
      lam ε₁ ε₂).mpr (lt_of_lt_of_le hlam
        (lambdaLb_le_crossoverLambda_and_le_lambdaUb hd ha₀ ha₁).1)⟩

private lemma uVal_vVal_crossover_lt_of_maxA_lt {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : maxA d < a) (ha₁ : a ≤ 6) :
    uVal a d / (1 + uVal a d) < crossoverLambda a d ∧
      crossoverLambda a d < vVal a d / (1 + vVal a d) := by
  have ha_nn : 0 ≤ a := le_trans (maxA_pos hd).le ha₀.le
  have huv : uVal a d < vVal a d := by
    linarith [uVal_sub_vVal_eq hd ha_nn,
      mul_neg_of_pos_of_neg (maxACoeff_pos a d) (sub_neg.mpr ha₀)]
  rw [crossoverLambda_eq_wVal hd ha_nn ha₁]
  exact ⟨unit_ratio_lt (uVal_pos hd ha_nn ha₁) (by linarith [wVal_eq a d]),
    unit_ratio_lt (wVal_pos hd ha_nn ha₁) (by linarith [wVal_eq a d])⟩

/-- For `d ∈ [0, 1]` and `maxA d < a ≤ maxA d + 1 / 10`,
`lambdaUb a d < crossoverLambda a d < lambdaLb a d`. -/
theorem lambdaUb_lt_crossoverLambda_and_lt_lambdaLb {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : maxA d < a) (ha₁ : a ≤ maxA d + 1 / 10) :
    lambdaUb a d < crossoverLambda a d ∧ crossoverLambda a d < lambdaLb a d := by
  have ha_nn : 0 ≤ a := le_trans (maxA_pos hd).le ha₀.le
  rw [lambdaUb_eq_uVal hd ha_nn ha₁, lambdaLb_eq_vVal hd ha_nn ha₁]
  exact uVal_vVal_crossover_lt_of_maxA_lt hd ha₀ (le_six_of_le_maxA_add hd ha₁)

/-- For `d ∈ [0, 1]`, `maxA d < a ≤ 6`, and `crossoverLambda a d ≤ lam`, `intSupCut ε₁` strictly
outscores `goodCut` and scores at least `objParalCut ε₂`. -/
theorem goodCut_lt_intSupCut_of_crossoverLambda_le {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : maxA d < a) (ha₁ : a ≤ 6) (hlam : crossoverLambda a d ≤ lam) (ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ∧
    simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ≤
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) := by
  have ha_nn : 0 ≤ a := le_trans (maxA_pos hd).le ha₀.le
  have hu : 0 < 1 + uVal a d := by linarith [uVal_pos hd ha_nn ha₁]
  have hlt := lt_of_lt_of_le (uVal_vVal_crossover_lt_of_maxA_lt hd ha₀ ha₁).1 hlam
  refine ⟨?_, (simpleCutScore_objParalCut_le_intSupCut_iff hd ha_nn ha₁ lam ε₁ ε₂).mpr hlam⟩
  rw [← sub_neg, score_gc_sub_isc_eq hu]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- For `d ∈ [0, 1]`, `maxA d < a ≤ 6`, and `lam ≤ crossoverLambda a d`, `objParalCut ε₂` strictly
outscores `goodCut` and scores at least `intSupCut ε₁`. -/
theorem goodCut_lt_objParalCut_of_le_crossoverLambda {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : maxA d < a) (ha₁ : a ≤ 6) (hlam : lam ≤ crossoverLambda a d) (ε₁ ε₂ : ℝ) :
    simpleCutScore mipIntVars lam goodCut (mipObj a d) <
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ∧
    simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ≤
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) := by
  have ha_nn : 0 ≤ a := le_trans (maxA_pos hd).le ha₀.le
  have hv : 0 < 1 + vVal a d := by linarith [vVal_pos hd ha_nn ha₁]
  have hw : 0 < 1 + wVal a d := by linarith [wVal_pos hd ha_nn ha₁]
  have hlt := lt_of_le_of_lt hlam (uVal_vVal_crossover_lt_of_maxA_lt hd ha₀ ha₁).2
  refine ⟨?_, ?_⟩
  · rw [← sub_neg, score_gc_sub_opc_eq hv]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [← sub_nonpos, score_isc_sub_opc_eq hw, ← crossoverLambda_eq_wVal hd ha_nn ha₁]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- For `d ∈ [0, 1]`, `maxA d < a ≤ 6`, and every `lam : ℝ`, `goodCut` is strictly outscored by a
highest-scoring cut among `intSupCut ε₁` and `objParalCut ε₂`. -/
theorem goodCut_strictly_outscored_of_maxA_lt {a d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : maxA d < a) (ha₁ : a ≤ 6) (lam ε₁ ε₂ : ℝ) :
    (simpleCutScore mipIntVars lam goodCut (mipObj a d) <
        simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ∧
      simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ≤
        simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d)) ∨
    (simpleCutScore mipIntVars lam goodCut (mipObj a d) <
        simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d) ∧
      simpleCutScore mipIntVars lam (intSupCut ε₁) (mipObj a d) ≤
        simpleCutScore mipIntVars lam (objParalCut ε₂) (mipObj a d)) := by
  rcases le_total (crossoverLambda a d) lam with h | h
  · exact Or.inl (goodCut_lt_intSupCut_of_crossoverLambda_le hd ha₀ ha₁ h ε₁ ε₂)
  · exact Or.inr (goodCut_lt_objParalCut_of_le_crossoverLambda hd ha₀ ha₁ h ε₁ ε₂)

end CrossoverRanking

end Papers.arxiv_2202_10962
