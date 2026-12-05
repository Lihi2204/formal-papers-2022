module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09681.ThresholdMapRegularity

/-!
# Section 6 Numerical Parameter Regimes and Non-Vacuity Witnesses

Formalizes the Section 6 numerical parameter instances of Kriouile and Assaad, *"Minimizing the
Age of Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`):

- Critical transition threshold bounds for `N = 5, ρ = 1 / 2, λ = 8`:
  `0.2212 < rLimit 5 (1 / 2) 8 < 0.2213`.
- Infinite-threshold regime (`r^* = 1 / 4 > r_l`, volatile source, `optThresh = ⊤`,
  `optimalAvgCost = 16 / 5`).
- Finite-threshold regime (`r^* = 1 / 10 < r_l`, `p = 3 / 5`, optimal threshold `n^* = 6`).
- Genuinely volatile finite-threshold joint witness (`r^* = 1 / 5 < r_l`, `p = 1 / 5`,
  `IsVolatileSource 5 (1 / 5) (1 / 5)`, `1 ≤ optThreshFin 5 (1 / 5) (1 / 2) 8`).

## Main declarations

- `section6_rLimit_bounds`: `0.2212 < rLimit 5 (1 / 2) 8 ∧ rLimit 5 (1 / 2) 8 < 0.2213`.
- `section6_case_gt_rLimit`: `N = 5, ρ = 1 / 2, lam = 8, r^* = 1 / 4 > r_l`.
- `section6_case_lt_rLimit`: `N = 5, ρ = 1 / 2, lam = 8, r^* = 1 / 10 < r_l, n^* = 6`.
- `section6_volatile_witness`: `N = 5, ρ = 1 / 2, lam = 8, r^* = 1 / 5 < r_l`, volatile source.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Section 6 Numerical Parameter Witnesses -/

section NumericalInstances

/-- Section 6 critical parameter bounds: for `N = 5, ρ = 1 / 2, λ = 8`,
`rLimit 5 (1 / 2) 8` lies strictly between `0.2212` and `0.2213`. -/
theorem section6_rLimit_bounds :
    (0.2212 : ℝ) < rLimit 5 (1 / 2) 8 ∧ rLimit 5 (1 / 2) 8 < (0.2213 : ℝ) := by
  have h1 : (8 : ℝ) < lambdaLimit 5 (0.2212 : ℝ) (1 / 2) := by
    rw [lambdaLimit_def]; norm_num
  have h2 : lambdaLimit 5 (0.2213 : ℝ) (1 / 2) < (8 : ℝ) := by
    rw [lambdaLimit_def]; norm_num
  exact ⟨(lt_rLimit_iff_lt_lambdaLimit (by omega) (by norm_num) (by norm_num)
      (by norm_num)).mpr h1,
    (rLimit_lt_iff_lambdaLimit_lt (by omega) (by norm_num) (by norm_num) (by norm_num)).mpr h2⟩

/-- Section 6 first numerical instance: `N = 5, p = 0, r^* = 1 / 4, ρ = 1 / 2, λ = 8` satisfies
`rLimit < r^* ≤ 1 / (N - 1)` (`optThresh = ⊤`, volatile source, optimal average cost
`(N - 1) / (N * r^*) = 16 / 5`). -/
theorem section6_case_gt_rLimit :
    IsVolatileSource 5 (0 : ℝ) (1 / 4) ∧ (0 : ℝ) + (5 - 1 : ℝ) * (1 / 4) = 1 ∧
    rLimit 5 (1 / 2) 8 < (1 / 4 : ℝ) ∧ optThresh 5 (1 / 4) (1 / 2) 8 = ⊤ ∧
    optimalAvgCost 5 (1 / 4) (1 / 2) 8 = 16 / 5 := by
  have hrl : rLimit 5 (1 / 2) 8 < (1 / 4 : ℝ) :=
    section6_rLimit_bounds.2.trans (by norm_num)
  refine ⟨by rw [isVolatileSource_iff]; norm_num, by norm_num, hrl, optThresh_of_le hrl.le, ?_⟩
  rw [optimalAvgCost_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hrl)]
  norm_num

/-- Closed-form helper for `lambdaThreshCase1 5 (1 - 4r) r (1 / 2) n`. -/
private lemma lambdaThresh_N5_half_eq {r : ℝ} (hp : 0 ≤ 1 - ((5 : ℕ) - 1 : ℝ) * r) (hr : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    lambdaThreshCase1 5 (1 - ((5 : ℕ) - 1 : ℝ) * r) r (1 / 2) n =
      lambdaLimit 5 r (1 / 2) +
      (1 - 5 * r) ^ (n + 2) * ((n : ℝ) * (1 / 2) + 1 + (1 / 2) / (5 * r)) *
        ((1 / 2) / (5 * r * (1 - (1 - 1 / 2) * (1 - 5 * r)))) -
      (1 - r) ^ (n + 2) * ((n : ℝ) * (1 / 2) + 1 + (1 / 2) / r) *
        ((1 / 2) / (r * (1 - (1 - 1 / 2) * (1 - r)))) := by
  have hpr : (1 - ((5 : ℕ) - 1 : ℝ) * r) + ((5 : ℕ) - 1 : ℝ) * r = 1 := by ring
  simpa using lambdaThreshCase1_closed 5 (by omega) hp hr hr1 hpr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) n

/-- Section 6 second numerical instance: `N = 5, p = 3 / 5, r^* = 1 / 10, ρ = 1 / 2, λ = 8`
satisfies `r^* < r_l < 1 / (N - 1)` and has finite optimal threshold `n^* = 6`
(`lambdaThreshCase1 ... 5 < 8 ≤ lambdaThreshCase1 ... 6`). -/
theorem section6_case_lt_rLimit :
    (3 / 5 : ℝ) + (5 - 1 : ℝ) * (1 / 10) = 1 ∧
    (1 / 10 : ℝ) < rLimit 5 (1 / 2) 8 ∧ rLimit 5 (1 / 2) 8 < 1 / (5 - 1 : ℝ) ∧
    lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 5 < 8 ∧
    (8 : ℝ) ≤ lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 6 ∧
    optThreshFin 5 (1 / 10) (1 / 2) 8 = 6 ∧
    optThresh 5 (1 / 10) (1 / 2) 8 = (6 : WithTop ℕ) := by
  have hrl_gt : (1 / 10 : ℝ) < rLimit 5 (1 / 2) 8 :=
    (by norm_num : (1 / 10 : ℝ) < 0.2212).trans section6_rLimit_bounds.1
  have hrl_lt : rLimit 5 (1 / 2) 8 < 1 / (5 - 1 : ℝ) :=
    section6_rLimit_bounds.2.trans (by norm_num)
  have h35 : (3 / 5 : ℝ) = 1 - ((5 : ℕ) - 1 : ℝ) * (1 / 10) := by norm_num
  have h5 : lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 5 < 8 := by
    rw [h35, lambdaThresh_N5_half_eq (by norm_num) (by norm_num) (by norm_num) 5, lambdaLimit_def]
    norm_num
  have h6 : (8 : ℝ) ≤ lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 6 := by
    rw [h35, lambdaThresh_N5_half_eq (by norm_num) (by norm_num) (by norm_num) 6, lambdaLimit_def]
    norm_num
  have hspec := (optThreshFin_spec (N := 5) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hrl_gt).2.1 5
  have hopt : optThreshFin 5 (1 / 10) (1 / 2) 8 = 6 :=
    hspec.mpr ⟨by rwa [← h35], by rwa [← h35]⟩
  exact ⟨by norm_num, hrl_gt, hrl_lt, h5, h6, hopt, by
    rw [optThresh_of_lt (by norm_num) hrl_gt, hopt]; rfl⟩

/-- Genuinely volatile finite-threshold joint witness (`IsVolatileSource` +
`r^* < r_l < 1 / (N - 1)` + `0 < ρ < 1` + `0 < lam`): `N = 5, p = 1 / 5, r^* = 1 / 5,
ρ = 1 / 2, λ = 8`. -/
theorem section6_volatile_witness :
    IsVolatileSource 5 (1 / 5 : ℝ) (1 / 5) ∧ (1 / 5 : ℝ) + (5 - 1 : ℝ) * (1 / 5) = 1 ∧
    (1 / 5 : ℝ) < rLimit 5 (1 / 2) 8 ∧ rLimit 5 (1 / 2) 8 < 1 / (5 - 1 : ℝ) ∧
    (1 : ℝ) ≤ optThreshFin 5 (1 / 5) (1 / 2) 8 := by
  have hrl_gt : (1 / 5 : ℝ) < rLimit 5 (1 / 2) 8 :=
    (by norm_num : (1 / 5 : ℝ) < 0.2212).trans section6_rLimit_bounds.1
  have hrl_lt : rLimit 5 (1 / 2) 8 < 1 / (5 - 1 : ℝ) :=
    section6_rLimit_bounds.2.trans (by norm_num)
  have h0 : lambdaThreshCase1 5 (1 - ((5 : ℕ) - 1 : ℝ) * (1 / 5)) (1 / 5) (1 / 2) 0 < 8 := by
    rw [lambdaThresh_N5_half_eq (by norm_num) (by norm_num) (by norm_num) 0, lambdaLimit_def]
    norm_num
  have hne0 : optThreshFin 5 (1 / 5) (1 / 2) 8 ≠ 0 := by
    intro hz
    have hle := ((optThreshFin_spec (N := 5) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hrl_gt).1).mp hz
    linarith
  exact ⟨by rw [isVolatileSource_iff]; norm_num, by norm_num, hrl_gt, hrl_lt,
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne0)⟩

end NumericalInstances

end Papers.arxiv_2210_09681
