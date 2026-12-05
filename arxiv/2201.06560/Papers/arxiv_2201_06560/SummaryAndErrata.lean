module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rosenthal, Jeffrey S. Rosenthal,
   "Optimal Strategies and Rules for the Game of Horse", arXiv:2201.06560,
   https://arxiv.org/abs/2201.06560. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06560.EqualPlayers
public import Papers.arxiv_2201_06560.LinearDifference
public import Papers.arxiv_2201_06560.RatioCase

/-!
# Summary Table and Source Discrepancy Counterexamples

This module consolidates the six regimes summarized in the paper's concluding table (`horse.tex`,
lines 400–429) and records concrete counterexamples for two minor domain/boundary discrepancies
in `horse.tex`.

## Main declarations

- `Papers.arxiv_2201_06560.summary_row1_equal`: Summary Table Row 1 (`p₂ = p₁`).
- `Papers.arxiv_2201_06560.summary_row2_linearDiff_nonneg`: Summary Table Row 2
  (`p₂ = p₁ - d`, `0 ≤ d < 1`).
- `Papers.arxiv_2201_06560.summary_row3_linearDiff_neg`: Summary Table Row 3
  (`p₂ = p₁ - d`, `-1 < d < 0`).
- `Papers.arxiv_2201_06560.summary_row4_ratio_ge_two`: Summary Table Row 4
  (`p₂ = p₁ / r`, `r ≥ 2`).
- `Papers.arxiv_2201_06560.summary_row5_ratio_one_to_two`: Summary Table Row 5
  (`p₂ = p₁ / r`, `1 ≤ r < 2`).
- `Papers.arxiv_2201_06560.summary_row6_ratio_lt_one`: Summary Table Row 6
  (`p₂ = p₁ / r`, `0 < r < 1`).
- `Papers.arxiv_2201_06560.linearDiff_upper_only_counterexample`: counterexample showing that
  when `0 < d < 1`, the interval `(0, min(1, 1 + d))` stated in `horse.tex` line 286 contains
  points `p₁` with `p₂ = p₁ - d ≤ 0 ∉ (0, 1)`.
- `Papers.arxiv_2201_06560.ratio_ge_two_both_unbounded_opt`: counterexample at `r = 2` showing
  that for `r ≥ 2`, neither PR nor TR has an interior maximizer on `(0, 1)` (both satisfy
  `p₁ ↗ 1`), qualifying the prose claim in `horse.tex` lines 383–384 and 435–437.

## Source correspondence

- `horse.tex` (`arXiv:2201.06560`), Summary Table (lines 400–429),
  linear difference domain remark (line 286), and ratio comparison remarks (lines 382–384,
  432–438).

## Formalization Notes

See `README.md#formalization-notes` for details of the two domain/boundary discrepancies
formalized by `linearDiff_upper_only_counterexample` and `ratio_ge_two_both_unbounded_opt`.
-/

namespace Papers.arxiv_2201_06560

open Filter Topology

public section

/-- Summary Table Row 1 (`horse.tex`, lines 406–407): equal players `p₂ = p₁`, where
`A(p₁, p₁) = p₁ / (1 + p₁)` increases to `1 / 2` as `p₁ ↗ 1`, and `B(p₁, p₁) = p₁(1 - p₁)` is
maximized at `p₁ = 1 / 2`. -/
theorem summary_row1_equal :
    (∀ p₁ : ℝ, p₁ ≠ 1 → trScoreProb p₁ p₁ = p₁ / (1 + p₁)) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ p₁) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) ∧
      (∀ p₁ : ℝ, prScoreProb p₁ p₁ = p₁ * (1 - p₁)) ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ p₁) (Set.Ioo (0 : ℝ) 1) (1 / 2) := by
  simp_rw [← trScoreProbEqual_def, ← prScoreProbEqual_def]
  exact ⟨fun _ hp ↦ trScoreProbEqual_eq hp, tendsto_trScoreProbEqual_nhdsWithin_one,
    prScoreProbEqual_eq, isMaxOn_prScoreProbEqual⟩

/-- Summary Table Row 2 (`horse.tex`, lines 409–411): linear difference `p₂ = p₁ - d` with
`0 ≤ d < 1`, where `A(p₁, p₁ - d)` increases to `1 / 2` (`d = 0`) or `1` (`d > 0`) as `p₁ ↗ 1`,
and `B(p₁, p₁ - d)` is maximized at `p₁ = (1 + d) / 2`. -/
theorem summary_row2_linearDiff_nonneg {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    (∀ p₁ : ℝ, trScoreProb p₁ (p₁ - d) =
        (p₁ - p₁ ^ 2 + p₁ * d) / (1 - p₁ ^ 2 + p₁ * d)) ∧
      StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (linearDiffDomain d) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (if d = 0 then 1 / 2 else 1)) ∧
      (∀ p₁ : ℝ, prScoreProb p₁ (p₁ - d) = (1 + d) * p₁ - p₁ ^ 2) ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ - d)) (linearDiffDomain d) ((1 + d) / 2) :=
  ⟨trScoreProb_linearDiff d, strictMonoOn_trScoreProb_linearDiff_nonneg hd₀ hd₁,
    tendsto_trScoreProb_linearDiff_nhdsWithin_one hd₀ hd₁, prScoreProb_linearDiff d,
    isMaxOn_prScoreProb_linearDiff ⟨by linarith, hd₁⟩⟩

/-- Summary Table Row 3 (`horse.tex`, lines 413–415): linear difference `p₂ = p₁ - d` with
`-1 < d < 0`, where `A(p₁, p₁ - d)` is maximized at `p₁ = 1 - \sqrt{-d}`, `B(p₁, p₁ - d)` is
maximized at `p₁ = (1 + d) / 2`, and `(1 + d) / 2 < 1 - \sqrt{-d}`. -/
theorem summary_row3_linearDiff_neg {d : ℝ} (hd₀ : -1 < d) (hd₁ : d < 0) :
    IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ - d)) (linearDiffDomain d) (1 - Real.sqrt (-d)) ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ - d)) (linearDiffDomain d) ((1 + d) / 2) ∧
      (1 + d) / 2 < 1 - Real.sqrt (-d) :=
  ⟨isMaxOn_trScoreProb_linearDiff_neg hd₀ hd₁,
    isMaxOn_prScoreProb_linearDiff ⟨hd₀, by linarith⟩,
    pr_opt_lt_tr_opt_linearDiff_neg hd₀ hd₁⟩

/-- Summary Table Row 4 (`horse.tex`, lines 417–419): ratio case `p₂ = p₁ / r` with `r ≥ 2`,
where both `A(p₁, p₁ / r)` and `B(p₁, p₁ / r)` are strictly increasing on `(0, 1)` and are
maximized as `p₁ ↗ 1`. -/
theorem summary_row4_ratio_ge_two {r : ℝ} (hr : 2 ≤ r) :
    StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (ratioDomain r) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (if r = 1 then 1 / 2 else 1)) ∧
      StrictMonoOn (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (ratioDomain r) ∧
      Tendsto (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (1 - 1 / r)) :=
  ⟨strictMonoOn_trScoreProb_ratio_ge_one (by linarith),
    tendsto_trScoreProb_ratio_nhdsWithin_one (by linarith),
    strictMonoOn_prScoreProb_ratio_ge_two hr,
    tendsto_prScoreProb_ratio_nhdsWithin_one r⟩

/-- Summary Table Row 5 (`horse.tex`, lines 421–423): ratio case `p₂ = p₁ / r` with `1 ≤ r < 2`,
where `A(p₁, p₁ / r)` is strictly increasing on `(0, 1)` (`p₁ ↗ 1`), while `B(p₁, p₁ / r)` is
maximized at `p₁ = r / 2 < 1`. -/
theorem summary_row5_ratio_one_to_two {r : ℝ} (hr₁ : 1 ≤ r) (hr₂ : r < 2) :
    StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (ratioDomain r) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (if r = 1 then 1 / 2 else 1)) ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (ratioDomain r) (r / 2) ∧
      r / 2 < 1 :=
  ⟨strictMonoOn_trScoreProb_ratio_ge_one hr₁,
    tendsto_trScoreProb_ratio_nhdsWithin_one hr₁,
    isMaxOn_prScoreProb_ratio_lt_two (by linarith),
    pr_opt_lt_one_ratio hr₂⟩

/-- Summary Table Row 6 (`horse.tex`, lines 425–427): ratio case `p₂ = p₁ / r` with `0 < r < 1`,
where `A(p₁, p₁ / r)` is maximized at `p₁ = 1 - \sqrt{1 - r}`, `B(p₁, p₁ / r)` is maximized at
`p₁ = r / 2`, and `r / 2 < 1 - \sqrt{1 - r}`. -/
theorem summary_row6_ratio_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (ratioDomain r) (1 - Real.sqrt (1 - r)) ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (ratioDomain r) (r / 2) ∧
      r / 2 < 1 - Real.sqrt (1 - r) :=
  ⟨isMaxOn_trScoreProb_ratio_lt_one hr₀ hr₁,
    isMaxOn_prScoreProb_ratio_lt_two hr₀,
    pr_opt_lt_tr_opt_ratio_lt_one hr₀ hr₁⟩

/-- Counterexample for `horse.tex`, line 286: at `d = 1 / 2 ∈ (-1, 1)`, the interval
`(0, min(1, 1 + d)) = (0, 1)` contains `p₁ = 1 / 4`, for which `p₂ = p₁ - d = -1 / 4 ∉ (0, 1)`.
The exact domain ensuring `p₁, p₂ ∈ (0, 1)` is `linearDiffDomain d = (max(0, d), min(1, 1 + d))`. -/
theorem linearDiff_upper_only_counterexample :
    ∃ d p₁ : ℝ, d ∈ Set.Ioo (-1 : ℝ) 1 ∧ p₁ ∈ Set.Ioo 0 (min 1 (1 + d)) ∧
      p₁ - d ∉ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨1 / 2, 1 / 4, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [Set.mem_Ioo, lt_min_iff]
    exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩⟩
  · simp only [Set.mem_Ioo, not_and_or, not_lt]
    left
    norm_num

/-- Boundary witness at `r = 2` (`horse.tex`, lines 382–384, 417–419, 435–438): when `r ≥ 2`,
neither PR nor TR has an interior maximizer on `ratioDomain r = (0, 1)`; both scoring
probabilities are strictly increasing on `(0, 1)` and favor `p₁ ↗ 1`. -/
theorem ratio_ge_two_both_unbounded_opt :
    ¬ (∃ p₁ ∈ ratioDomain 2, IsMaxOn (fun x ↦ prScoreProb x (x / 2)) (ratioDomain 2) p₁) ∧
      ¬ (∃ p₁ ∈ ratioDomain 2, IsMaxOn (fun x ↦ trScoreProb x (x / 2)) (ratioDomain 2) p₁) :=
  ⟨no_maxOn_prScoreProb_ratio_ge_two le_rfl,
    no_maxOn_trScoreProb_ratio_ge_one (by norm_num)⟩

end

end Papers.arxiv_2201_06560
