module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v1), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03974.BoundaryGraph
public import Papers.arxiv_2202_03974.LineThreeColor

/-!
# Rainbow Differential Privacy: Worked Examples, Figure 1, and Joint Non-Vacuity

This module formalizes Section 5 (`Three Color Rainbow DP Examples`, Examples 1 and 2), the
18-vertex rainbow graph of Figure 1, cross-consistency between the
general greedy `lineMechanism` (Theorem 2) and the closed-form `lineThreeColorMech`
(Theorems 4–5), and a joint intended-domain non-vacuity witness on Figure 1.

## Main declarations

- `Papers.arxiv_2202_03974.lineThreeColorMech_eq_lineMechanism`: equivalence of the general
  sequential greedy mechanism and the three-color closed form on `SimpleGraph.pathGraph n`.
- `Papers.arxiv_2202_03974.ex1Exact_tauR`, `Papers.arxiv_2202_03974.ex1Exact_tauB`,
  `Papers.arxiv_2202_03974.ex1Exact_orders`,
  `Papers.arxiv_2202_03974.ex1Decimal_tauR`, `Papers.arxiv_2202_03974.ex1Decimal_tauB`:
  Section 5 Example 1 thresholds and all four operating order regimes.
- `Papers.arxiv_2202_03974.ex2Exact_tauR`, `Papers.arxiv_2202_03974.ex2Exact_tauB`,
  `Papers.arxiv_2202_03974.ex2Decimal_tauR`, `Papers.arxiv_2202_03974.ex2Decimal_tauB`,
  `Papers.arxiv_2202_03974.ex2Exact_orders`: Section 5 Example 2 thresholds and orderings.
- `Papers.arxiv_2202_03974.fig1Graph`, `Papers.arxiv_2202_03974.fig1Pref`,
  `Papers.arxiv_2202_03974.fig1Graph_connected`,
  `Papers.arxiv_2202_03974.fig1_boundaryDist_eq`,
  `Papers.arxiv_2202_03974.fig1_joint_nonvacuity`: Figure 1 18-vertex rainbow graph, exact
  boundary distances, and joint non-vacuity witness for Theorems 2–5.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v1`)
and `rainbow1.tex` / `rainbow2.tex`:

- Figure 1: `fig1Graph`, `fig1Pref`, `fig1Graph_connected`,
  `fig1_boundaryDist_eq`, `fig1_boundaryGraph_not_adj_grb_gbr`.
- Section 5, : `ex1Exact_tauR`, `ex1Exact_tauB`, `ex1Exact_orders`,
  `ex1Decimal_tauR`, `ex1Decimal_tauB`, `ex1Decimal_rounded_not_probDist`.
- Section 5, : `ex2Exact_tauR`, `ex2Exact_tauB`, `ex2Decimal_tauR`,
  `ex2Decimal_tauB`, `ex2Exact_red_decreases_at_six`, `ex2Exact_orders`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section CrossConsistency

/-- The closed-form three-color optimal mechanism `lineThreeColorMech` (Theorems 4–5 and
Corollary 1) coincides vertex-by-vertex with the general greedy `lineMechanism` (Theorem 2). -/
theorem lineThreeColorMech_eq_lineMechanism (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) (hm₀ : IsProbDist (boundaryDist3 B₀ R₀ G₀)) (i : Fin n) :
    lineThreeColorMech n ε B₀ R₀ i = lineMechanism rainbowBRG (boundaryDist3 B₀ R₀ G₀) ε i.1 :=
  congrFun ((isOptimalMechanism_lineThreeColorMech n hε hB hm₀).eq_of_isGreatestMechanism
    (isGreatestMechanism_lineMechanism n rainbowBRG hε.le hm₀)) i

end CrossConsistency

section SectionFiveExamples

private lemma log_six_fifths_pos : (0 : ℝ) < Real.log (6 / 5) :=
  Real.log_pos (by norm_num)

private lemma exp_k_log_six_fifths (k : ℕ) :
    Real.exp ((k : ℝ) * Real.log (6 / 5)) = (6 / 5 : ℝ) ^ k := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private lemma exp_neg_k_log_six_fifths (k : ℕ) :
    Real.exp (-((k : ℝ)) * Real.log (6 / 5)) = (5 / 6 : ℝ) ^ k := by
  rw [neg_mul, Real.exp_neg, exp_k_log_six_fifths, ← inv_pow]; norm_num

private lemma thresholdT_log_six_fifths : thresholdT (Real.log (6 / 5)) = 5 / 11 := by
  rw [thresholdT_def, Real.exp_log (by norm_num)]; norm_num

private lemma tauR_eq_of_bounds {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀)
    {k : ℕ} (hk : 1 ≤ k) (hle : Real.exp (((k - 1 : ℕ) : ℝ) * ε) * (B₀ + R₀) ≤ thresholdT ε)
    (hgt : thresholdT ε < Real.exp ((k : ℝ) * ε) * (B₀ + R₀)) :
    tauR ε B₀ R₀ = k := by
  have hk1 : k ≤ tauR ε B₀ R₀ := by
    have hk0 : k ≠ 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact (succ_le_tauR_iff hε hB hR m).mpr (by simpa using hle)
  have hk2 : ¬ (k + 1 ≤ tauR ε B₀ R₀) := by
    rw [succ_le_tauR_iff hε hB hR k, not_le]; exact hgt
  omega

private lemma tauB_eq_of_bounds {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) {k : ℕ} (hk : 1 ≤ k)
    (hle : Real.exp (((k - 1 : ℕ) : ℝ) * ε) * B₀ ≤ thresholdT ε)
    (hgt : thresholdT ε < Real.exp ((k : ℝ) * ε) * B₀) :
    tauB ε B₀ = k := by
  have hk1 : k ≤ tauB ε B₀ := by
    have hk0 : k ≠ 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact (succ_le_tauB_iff hε hB m).mpr (by simpa using hle)
  have hk2 : ¬ (k + 1 ≤ tauB ε B₀) := by
    rw [succ_le_tauB_iff hε hB k, not_le]; exact hgt
  omega

/-- Numerical bounds $1.199 < e^{0.1823} < 1.2$ proved via the degree-4 Taylor expansion of
`Real.exp`. -/
lemma exp_1823_bounds :
    (1199 / 1000 : ℝ) < Real.exp (1823 / 10000) ∧ Real.exp (1823 / 10000) < 6 / 5 := by
  have hx0 : (0 : ℝ) ≤ 1823 / 10000 := by norm_num
  have hx1 : (1823 / 10000 : ℝ) ≤ 1 := by norm_num
  have hlo := Real.sum_le_exp_of_nonneg hx0 5
  have hhi := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hlo hhi
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- In Example 1, the exact rational boundary `(3/55, 9/55, 43/55)` is a
valid probability distribution on `Color3` (approximated to 4 decimal digits in the source as
`(0.0545, 0.1636, 0.7818)`). -/
lemma isProbDist_ex1Exact : IsProbDist (boundaryDist3 (3 / 55) (9 / 55) (43 / 55)) := by
  rw [isProbDist_boundaryDist3_iff]; norm_num

/-- In Example 1, the rounded 4-digit triple `(0.0545, 0.1636, 0.7818)` sums to `0.9999 ≠ 1`
and therefore is not an exact `IsProbDist` without adjusting one entry by $10^{-4}$. -/
lemma ex1Decimal_rounded_not_probDist :
    ¬ IsProbDist (boundaryDist3 (545 / 10000) (1636 / 10000) (7818 / 10000)) := by
  rw [isProbDist_boundaryDist3_iff]; norm_num

/-- Example 1 threshold $\tau_R = 5$ for `(3/55, 9/55, 43/55)` and $\varepsilon = \ln(6/5)$. -/
theorem ex1Exact_tauR : tauR (Real.log (6 / 5)) (3 / 55) (9 / 55) = 5 := by
  refine tauR_eq_of_bounds log_six_fifths_pos (by norm_num) (by norm_num) (by omega) ?_ ?_
  · simp only [show (5 - 1 : ℕ) = 4 by omega, exp_k_log_six_fifths, thresholdT_log_six_fifths]
    norm_num
  · rw [exp_k_log_six_fifths, thresholdT_log_six_fifths]; norm_num

/-- Example 1 threshold $\tau_B = 12$ for `(3/55, 9/55, 43/55)` and $\varepsilon = \ln(6/5)$. -/
theorem ex1Exact_tauB : tauB (Real.log (6 / 5)) (3 / 55) = 12 := by
  refine tauB_eq_of_bounds log_six_fifths_pos (by norm_num) (by omega) ?_ ?_
  · simp only [show (12 - 1 : ℕ) = 11 by omega, exp_k_log_six_fifths, thresholdT_log_six_fifths]
    norm_num
  · rw [exp_k_log_six_fifths, thresholdT_log_six_fifths]; norm_num

/-- Example 1 threshold $\tau_R = 5$ under the decimal parameters $\varepsilon = 0.1823$,
$B_0 = 0.0545$, $R_0 = 0.1636$. -/
theorem ex1Decimal_tauR : tauR (1823 / 10000) (545 / 10000) (1636 / 10000) = 5 := by
  obtain ⟨hlo, hhi⟩ := exp_1823_bounds
  refine tauR_eq_of_bounds (by norm_num) (by norm_num) (by norm_num) (by omega) ?_ ?_
  · simp only [show (5 - 1 : ℕ) = 4 by omega, Real.exp_nat_mul, thresholdT_def]
    have hpow : Real.exp (1823 / 10000) ^ 4 ≤ (6 / 5 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhi.le 4
    have hT : (5 / 11 : ℝ) ≤ (Real.exp (1823 / 10000) + 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  · rw [Real.exp_nat_mul, thresholdT_def]
    have hpow : (1199 / 1000 : ℝ) ^ 5 ≤ Real.exp (1823 / 10000) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hlo.le 5
    have hT : (Real.exp (1823 / 10000) + 1)⁻¹ ≤ (1000 / 2199 : ℝ) := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith
    nlinarith

/-- Example 1 threshold $\tau_B = 12$ under the decimal parameters $\varepsilon = 0.1823$,
$B_0 = 0.0545$. -/
theorem ex1Decimal_tauB : tauB (1823 / 10000) (545 / 10000) = 12 := by
  obtain ⟨hlo, hhi⟩ := exp_1823_bounds
  refine tauB_eq_of_bounds (by norm_num) (by norm_num) (by omega) ?_ ?_
  · simp only [show (12 - 1 : ℕ) = 11 by omega, Real.exp_nat_mul, thresholdT_def]
    have hpow : Real.exp (1823 / 10000) ^ 11 ≤ (6 / 5 : ℝ) ^ 11 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhi.le 11
    have hT : (5 / 11 : ℝ) ≤ (Real.exp (1823 / 10000) + 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  · rw [Real.exp_nat_mul, thresholdT_def]
    have hpow : (1199 / 1000 : ℝ) ^ 12 ≤ Real.exp (1823 / 10000) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) hlo.le 12
    have hT : (Real.exp (1823 / 10000) + 1)⁻¹ ≤ (1000 / 2199 : ℝ) := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith
    nlinarith

private lemma ex1_bStar_eval {i : ℕ} (hi : i ≤ 12) :
    bStar (Real.log (6 / 5)) (3 / 55) i = (6 / 5 : ℝ) ^ i * (3 / 55) := by
  rw [bStar_of_le (by rw [ex1Exact_tauB]; exact hi), exp_k_log_six_fifths]

private lemma ex1_rStar_eval_le5 {i : ℕ} (hi : i ≤ 5) :
    rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i = (6 / 5 : ℝ) ^ i * (9 / 55) := by
  rw [rStar_of_le_tauR (by rw [ex1Exact_tauR]; exact hi), exp_k_log_six_fifths]

private lemma ex1_rStar_eval_mid5 {i : ℕ} (hi1 : 5 < i) (hi2 : i ≤ 10) :
    rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i =
      1 - (5 / 6 : ℝ) ^ (i - 5) - (6 / 5 : ℝ) ^ i * (3 / 55) +
        (6 / 5 : ℝ) ^ (10 - i) * (12 / 55) := by
  rw [rStar_of_tauR_lt_le_tauB (by rw [ex1Exact_tauR]; exact hi1)
    (by rw [ex1Exact_tauB]; omega), rMid_def, ex1Exact_tauR]
  have ha : (-((i : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      -((i - 5 : ℕ) : ℝ) * Real.log (6 / 5) := by
    rw [Nat.cast_sub (by omega)]
  have hb : (-((i : ℝ) - 2 * ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      ((10 - i : ℕ) : ℝ) * Real.log (6 / 5) := by
    rw [Nat.cast_sub hi2]; push_cast; ring
  rw [ha, hb, exp_neg_k_log_six_fifths, exp_k_log_six_fifths, exp_k_log_six_fifths]
  norm_num

private lemma ex1_rStar_eval_mid10 {i : ℕ} (hi1 : 10 ≤ i) (hi2 : i ≤ 12) :
    rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i =
      1 - (5 / 6 : ℝ) ^ (i - 5) - (6 / 5 : ℝ) ^ i * (3 / 55) +
        (5 / 6 : ℝ) ^ (i - 10) * (12 / 55) := by
  rw [rStar_of_tauR_lt_le_tauB (by rw [ex1Exact_tauR]; omega)
    (by rw [ex1Exact_tauB]; exact hi2), rMid_def, ex1Exact_tauR]
  have ha : (-((i : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      -((i - 5 : ℕ) : ℝ) * Real.log (6 / 5) := by
    rw [Nat.cast_sub (by omega)]
  have hb : (-((i : ℝ) - 2 * ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      -((i - 10 : ℕ) : ℝ) * Real.log (6 / 5) := by
    rw [Nat.cast_sub hi1]; push_cast; ring
  rw [ha, hb, exp_neg_k_log_six_fifths, exp_neg_k_log_six_fifths, exp_k_log_six_fifths]
  norm_num

private lemma ex1_gStar_eval_le5 {i : ℕ} (hi : i ≤ 5) :
    gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i = 1 - (6 / 5 : ℝ) ^ i * (12 / 55) := by
  rw [gStar_of_le (by rw [ex1Exact_tauR]; exact hi), exp_k_log_six_fifths]; norm_num

private lemma ex1_gStar_eval_gt5 {i : ℕ} (hi : 5 < i) :
    gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i =
      (5 / 6 : ℝ) ^ (i - 5) * (1 - (6 / 5 : ℝ) ^ 5 * (12 / 55)) := by
  rw [gStar_of_gt (by rw [ex1Exact_tauR]; exact hi), ex1Exact_tauR]
  have ha : (-((i : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      -((i - 5 : ℕ) : ℝ) * Real.log (6 / 5) := by
    rw [Nat.cast_sub (by omega)]
  rw [ha, exp_neg_k_log_six_fifths, exp_k_log_six_fifths]; norm_num

/-- Example 1 color priority orderings across all four operating regimes:
`B < R < G` on `0 ≤ i ≤ 5`, `B < G < R` on `5 < i ≤ 8`, `G < B < R` on `8 < i ≤ 11`, and
`G < R < B` for all `i ≥ 12`. -/
theorem ex1Exact_orders :
    let ε := Real.log (6 / 5); let B₀ : ℝ := 3 / 55; let R₀ : ℝ := 9 / 55
    (∀ i ≤ 5, bStar ε B₀ i < rStar ε B₀ R₀ i ∧ rStar ε B₀ R₀ i < gStar ε B₀ R₀ i) ∧
    (∀ i, 5 < i → i ≤ 8 →
      bStar ε B₀ i < gStar ε B₀ R₀ i ∧ gStar ε B₀ R₀ i < rStar ε B₀ R₀ i) ∧
    (∀ i, 8 < i → i ≤ 11 →
      gStar ε B₀ R₀ i < bStar ε B₀ i ∧ bStar ε B₀ i < rStar ε B₀ R₀ i) ∧
    (∀ i, 12 ≤ i → gStar ε B₀ R₀ i < rStar ε B₀ R₀ i ∧ rStar ε B₀ R₀ i < bStar ε B₀ i) := by
  dsimp only
  have h05 : ∀ i ≤ 5, bStar (Real.log (6 / 5)) (3 / 55) i <
      rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i ∧
      rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i <
        gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i := by
    intro i hi
    rw [ex1_bStar_eval (by omega), ex1_rStar_eval_le5 hi, ex1_gStar_eval_le5 hi]
    interval_cases i <;> norm_num
  have h68 : ∀ i, 5 < i → i ≤ 8 →
      bStar (Real.log (6 / 5)) (3 / 55) i < gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i ∧
      gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i <
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i := by
    intro i h1 h2
    rw [ex1_bStar_eval (by omega), ex1_gStar_eval_gt5 h1, ex1_rStar_eval_mid5 h1 (by omega)]
    interval_cases i <;> norm_num
  have h911 : ∀ i, 8 < i → i ≤ 11 →
      gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i < bStar (Real.log (6 / 5)) (3 / 55) i ∧
      bStar (Real.log (6 / 5)) (3 / 55) i <
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i := by
    intro i h1 h2
    have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · rw [ex1_bStar_eval (by omega), ex1_gStar_eval_gt5 (by omega),
        ex1_rStar_eval_mid5 (by omega) (by omega)]
      norm_num
    · rw [ex1_bStar_eval (by omega), ex1_gStar_eval_gt5 (by omega),
        ex1_rStar_eval_mid10 (by omega) (by omega)]
      norm_num
    · rw [ex1_bStar_eval (by omega), ex1_gStar_eval_gt5 (by omega),
        ex1_rStar_eval_mid10 (by omega) (by omega)]
      norm_num
  have h12 : ∀ i, 12 ≤ i →
      gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i <
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i ∧
      rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) i < bStar (Real.log (6 / 5)) (3 / 55) i := by
    have h12_base : gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) 12 <
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) 12 ∧
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) 12 < bStar (Real.log (6 / 5)) (3 / 55) 12 := by
      rw [ex1_bStar_eval le_rfl, ex1_gStar_eval_gt5 (by omega),
        ex1_rStar_eval_mid10 (by omega) le_rfl]
      norm_num
    have h_step : ∀ k, 12 ≤ k →
        gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) k <
          rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) k ∧
        rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) k < bStar (Real.log (6 / 5)) (3 / 55) k := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction m with
      | zero => simpa using h12_base
      | succ m ih =>
        obtain ⟨ih_gr, ih_rb⟩ := ih (by omega)
        have hτB : tauB (Real.log (6 / 5)) (3 / 55) ≤ m + 12 := by rw [ex1Exact_tauB]; omega
        have hτR : tauR (Real.log (6 / 5)) (3 / 55) (9 / 55) ≤ m + 12 := by
          rw [ex1Exact_tauR]; omega
        have hRB := tauR_le_tauB log_six_fifths_pos (by norm_num : (0 : ℝ) < 3 / 55)
          (by norm_num : (0 : ℝ) ≤ 9 / 55)
        have hg_succ : gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 1 + 12) =
            (5 / 6 : ℝ) * gStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 12) := by
          rw [show m + 1 + 12 = (m + 12) + 1 by omega, ex1_gStar_eval_gt5 (by omega),
            ex1_gStar_eval_gt5 (by omega)]
          rw [show m + 12 + 1 - 5 = (m + 12 - 5) + 1 by omega, pow_succ']; ring
        have hr_succ : rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 1 + 12) =
            (5 / 6 : ℝ) * rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 12) := by
          rw [show m + 1 + 12 = (m + 12) + 1 by omega, rStar_succ_of_tauB_le hRB hτB,
            Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        have hr_le : rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 1 + 12) ≤
            rStar (Real.log (6 / 5)) (3 / 55) (9 / 55) (m + 12) := by
          have hrnn := rStar_nonneg log_six_fifths_pos (by norm_num : (0 : ℝ) < 3 / 55)
            (by norm_num : (0 : ℝ) ≤ 9 / 55) (m + 12)
          rw [hr_succ]; linarith
        have hb_le : bStar (Real.log (6 / 5)) (3 / 55) (m + 12) ≤
            bStar (Real.log (6 / 5)) (3 / 55) (m + 1 + 12) := by
          rw [show m + 1 + 12 = (m + 12) + 1 by omega]
          exact bStar_le_succ log_six_fifths_pos (by norm_num) (by norm_num) (m + 12)
        exact ⟨by rw [hg_succ, hr_succ]; linarith,
          lt_of_le_of_lt hr_le (lt_of_lt_of_le ih_rb hb_le)⟩
    exact h_step
  exact ⟨h05, h68, h911, h12⟩

/-- In Example 2, the exact rational boundary `(9/55, 3/55, 43/55)` is a
valid probability distribution on `Color3`. -/
lemma isProbDist_ex2Exact : IsProbDist (boundaryDist3 (9 / 55) (3 / 55) (43 / 55)) := by
  rw [isProbDist_boundaryDist3_iff]; norm_num

/-- Example 2 threshold $\tau_R = 5$ for `(9/55, 3/55, 43/55)` and $\varepsilon = \ln(6/5)$. -/
theorem ex2Exact_tauR : tauR (Real.log (6 / 5)) (9 / 55) (3 / 55) = 5 := by
  refine tauR_eq_of_bounds log_six_fifths_pos (by norm_num) (by norm_num) (by omega) ?_ ?_
  · simp only [show (5 - 1 : ℕ) = 4 by omega, exp_k_log_six_fifths, thresholdT_log_six_fifths]
    norm_num
  · rw [exp_k_log_six_fifths, thresholdT_log_six_fifths]; norm_num

/-- Example 2 threshold $\tau_B = 6$ for `(9/55, 3/55, 43/55)` and $\varepsilon = \ln(6/5)$. -/
theorem ex2Exact_tauB : tauB (Real.log (6 / 5)) (9 / 55) = 6 := by
  refine tauB_eq_of_bounds log_six_fifths_pos (by norm_num) (by omega) ?_ ?_
  · simp only [show (6 - 1 : ℕ) = 5 by omega, exp_k_log_six_fifths, thresholdT_log_six_fifths]
    norm_num
  · rw [exp_k_log_six_fifths, thresholdT_log_six_fifths]; norm_num

/-- Example 2 threshold $\tau_R = 5$ under the decimal parameters $\varepsilon = 0.1823$,
$B_0 = 0.1636$, $R_0 = 0.0545$. -/
theorem ex2Decimal_tauR : tauR (1823 / 10000) (1636 / 10000) (545 / 10000) = 5 := by
  have hsum : (1636 / 10000 : ℝ) + 545 / 10000 = 545 / 10000 + 1636 / 10000 := by ring
  simpa [tauR_def, hsum] using ex1Decimal_tauR

/-- Example 2 threshold $\tau_B = 6$ under the decimal parameters $\varepsilon = 0.1823$,
$B_0 = 0.1636$. -/
theorem ex2Decimal_tauB : tauB (1823 / 10000) (1636 / 10000) = 6 := by
  obtain ⟨hlo, hhi⟩ := exp_1823_bounds
  refine tauB_eq_of_bounds (by norm_num) (by norm_num) (by omega) ?_ ?_
  · simp only [show (6 - 1 : ℕ) = 5 by omega, Real.exp_nat_mul, thresholdT_def]
    have hpow : Real.exp (1823 / 10000) ^ 5 ≤ (6 / 5 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhi.le 5
    have hT : (5 / 11 : ℝ) ≤ (Real.exp (1823 / 10000) + 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  · rw [Real.exp_nat_mul, thresholdT_def]
    have hpow : (1199 / 1000 : ℝ) ^ 6 ≤ Real.exp (1823 / 10000) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hlo.le 6
    have hT : (Real.exp (1823 / 10000) + 1)⁻¹ ≤ (1000 / 2199 : ℝ) := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith
    nlinarith

private lemma ex2_rMid6 :
    rMid (Real.log (6 / 5)) (9 / 55) (3 / 55) 6 =
      1 - (5 / 6 : ℝ) - (6 / 5 : ℝ) ^ 6 * (9 / 55) + (6 / 5 : ℝ) ^ 4 * (12 / 55) := by
  rw [rMid_def, ex2Exact_tauR]
  have ha : (-(((6 : ℕ) : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      -((1 : ℕ) : ℝ) * Real.log (6 / 5) := by push_cast; ring
  have hb : (-(((6 : ℕ) : ℝ) - 2 * ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
      ((4 : ℕ) : ℝ) * Real.log (6 / 5) := by push_cast; ring
  rw [ha, hb, exp_neg_k_log_six_fifths, exp_k_log_six_fifths, exp_k_log_six_fifths]
  norm_num

/-- In Example 2, `red` already decreases in the middle regime at $i = 6$ ($\tau_R < 6 \le \tau_B$).
-/
theorem ex2Exact_red_decreases_at_six :
    rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) 6 <
      rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) 5 := by
  rw [rStar_of_tauR_lt_le_tauB (by rw [ex2Exact_tauR]; omega) (by rw [ex2Exact_tauB]),
    rStar_of_le_tauR (by rw [ex2Exact_tauR]), ex2_rMid6, exp_k_log_six_fifths]
  norm_num

/-- Example 2 color priority orderings: `R < B < G` on `0 ≤ i ≤ 5` and `R < G < B` for all
`i ≥ 6`. -/
theorem ex2Exact_orders :
    let ε := Real.log (6 / 5); let B₀ : ℝ := 9 / 55; let R₀ : ℝ := 3 / 55
    (∀ i ≤ 5, rStar ε B₀ R₀ i < bStar ε B₀ i ∧ bStar ε B₀ i < gStar ε B₀ R₀ i) ∧
    (∀ i, 6 ≤ i → rStar ε B₀ R₀ i < gStar ε B₀ R₀ i ∧ gStar ε B₀ R₀ i < bStar ε B₀ i) := by
  dsimp only
  have h05 : ∀ i ≤ 5, rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) i <
      bStar (Real.log (6 / 5)) (9 / 55) i ∧
      bStar (Real.log (6 / 5)) (9 / 55) i <
        gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) i := by
    intro i hi
    rw [bStar_of_le (by rw [ex2Exact_tauB]; omega),
      rStar_of_le_tauR (by rw [ex2Exact_tauR]; omega),
      gStar_of_le (by rw [ex2Exact_tauR]; omega), exp_k_log_six_fifths]
    interval_cases i <;> norm_num
  have h6_base : rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) 6 <
      gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) 6 ∧
      gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) 6 < bStar (Real.log (6 / 5)) (9 / 55) 6 := by
    rw [bStar_of_le (by rw [ex2Exact_tauB]),
      rStar_of_tauR_lt_le_tauB (by rw [ex2Exact_tauR]; omega) (by rw [ex2Exact_tauB]),
      gStar_of_gt (by rw [ex2Exact_tauR]; omega), ex2Exact_tauR, ex2_rMid6]
    have ha : (-(((6 : ℕ) : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
        -((1 : ℕ) : ℝ) * Real.log (6 / 5) := by push_cast; ring
    rw [ha, exp_neg_k_log_six_fifths, exp_k_log_six_fifths, exp_k_log_six_fifths]
    norm_num
  have h6 : ∀ i, 6 ≤ i → rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) i <
      gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) i ∧
      gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) i < bStar (Real.log (6 / 5)) (9 / 55) i := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using h6_base
    | succ m ih =>
      obtain ⟨ih_rg, ih_gb⟩ := ih (by omega)
      have hτB : tauB (Real.log (6 / 5)) (9 / 55) ≤ m + 6 := by rw [ex2Exact_tauB]; omega
      have hτR : tauR (Real.log (6 / 5)) (9 / 55) (3 / 55) ≤ m + 6 := by rw [ex2Exact_tauR]; omega
      have hRB := tauR_le_tauB log_six_fifths_pos (by norm_num : (0 : ℝ) < 9 / 55)
        (by norm_num : (0 : ℝ) ≤ 3 / 55)
      have hr_succ : rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 1 + 6) =
          (5 / 6 : ℝ) * rStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 6) := by
        rw [show m + 1 + 6 = (m + 6) + 1 by omega, rStar_succ_of_tauB_le hRB hτB, Real.exp_neg,
          Real.exp_log (by norm_num)]; norm_num
      have hg_succ : gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 1 + 6) =
          (5 / 6 : ℝ) * gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 6) := by
        rw [show m + 1 + 6 = (m + 6) + 1 by omega, gStar_of_gt (by rw [ex2Exact_tauR]; omega),
          gStar_of_gt (by rw [ex2Exact_tauR]; omega), ex2Exact_tauR]
        have h1 : (-(((m + 6 + 1 : ℕ) : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
            -((m + 2 : ℕ) : ℝ) * Real.log (6 / 5) := by push_cast; ring
        have h2 : (-(((m + 6 : ℕ) : ℝ) - ((5 : ℕ) : ℝ))) * Real.log (6 / 5) =
            -((m + 1 : ℕ) : ℝ) * Real.log (6 / 5) := by push_cast; ring
        rw [h1, h2, exp_neg_k_log_six_fifths, exp_neg_k_log_six_fifths, pow_succ']; ring
      have hg_le : gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 1 + 6) ≤
          gStar (Real.log (6 / 5)) (9 / 55) (3 / 55) (m + 6) := by
        have hgnn := gStar_nonneg log_six_fifths_pos (by norm_num : (0 : ℝ) < 9 / 55)
          (by norm_num : (0 : ℝ) ≤ 3 / 55) (by norm_num) (m + 6)
        rw [hg_succ]; linarith
      have hb_le : bStar (Real.log (6 / 5)) (9 / 55) (m + 6) ≤
          bStar (Real.log (6 / 5)) (9 / 55) (m + 1 + 6) := by
        rw [show m + 1 + 6 = (m + 6) + 1 by omega]
        exact bStar_le_succ log_six_fifths_pos (by norm_num) (by norm_num) (m + 6)
      exact ⟨by rw [hr_succ, hg_succ]; linarith,
        lt_of_le_of_lt hg_le (lt_of_lt_of_le ih_gb hb_le)⟩
  exact ⟨h05, h6⟩

end SectionFiveExamples

section FigureOneAndNonVacuity

/-- Boolean adjacency indicator for the 18-vertex dataset graph of Figure 1 (`rainbow1.tex`). -/
def fig1AdjBool (u v : Fin 18) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3
  | 0, 5 | 5, 0 | 1, 5 | 5, 1 | 2, 6 | 6, 2 | 2, 10 | 10, 2 | 2, 16 | 16, 2
  | 3, 7 | 7, 3 | 3, 8 | 8, 3 | 4, 8 | 8, 4
  | 5, 6 | 6, 5 | 6, 7 | 7, 6
  | 6, 9 | 9, 6 | 6, 15 | 15, 6 | 6, 10 | 10, 6 | 6, 11 | 11, 6
  | 7, 10 | 10, 7 | 7, 11 | 11, 7 | 8, 15 | 15, 8 | 8, 12 | 12, 8
  | 10, 11 | 11, 10 | 11, 12 | 12, 11 | 12, 13 | 13, 12
  | 9, 14 | 14, 9 | 9, 15 | 15, 9 | 11, 15 | 15, 11 | 10, 16 | 16, 10
  | 11, 17 | 17, 11 | 12, 17 | 17, 12 | 16, 17 | 17, 16 => true
  | _, _ => false

/-- The 18-vertex dataset adjacency graph of Figure 1 (, `rainbow1.tex`),
with vertices $0,\dots,17$ corresponding to labels $a,\dots,r$. -/
def fig1Graph : SimpleGraph (Fin 18) where
  Adj u v := fig1AdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

/-- Rainbow preference assignment for Figure 1 (`a..r` indexed by `0..17`). -/
def fig1Pref (u : Fin 18) : Rainbow Color3 :=
  match u.1 with
  | 0 | 1 | 2 | 5 | 6 => rainbowBRG
  | 3 | 4 | 8 => rainbowRGB
  | 7 | 10 => rainbowBGR
  | 9 | 14 | 15 => rainbowGRB
  | 11 | 12 | 13 => rainbowRBG
  | _ => rainbowGBR

private lemma fig1Pref_ne {u v : Fin 18} (h0 : fig1Pref u ⟨0, by simp⟩ ≠ fig1Pref v ⟨0, by simp⟩) :
    fig1Pref u ≠ fig1Pref v :=
  fun h ↦ h0 (congrFun (congrArg DFunLike.coe h) ⟨0, by simp⟩)

private lemma fig1Pref_ne_of_one {u v : Fin 18}
    (h1 : fig1Pref u ⟨1, by simp⟩ ≠ fig1Pref v ⟨1, by simp⟩) :
    fig1Pref u ≠ fig1Pref v :=
  fun h ↦ h1 (congrFun (congrArg DFunLike.coe h) ⟨1, by simp⟩)

private lemma fig1_adj_0_1 : fig1Graph.Adj 0 1 := by rfl
private lemma fig1_adj_1_2 : fig1Graph.Adj 1 2 := by rfl
private lemma fig1_adj_2_6 : fig1Graph.Adj 2 6 := by rfl
private lemma fig1_adj_6_7 : fig1Graph.Adj 6 7 := by rfl
private lemma fig1_adj_7_3 : fig1Graph.Adj 7 3 := by rfl
private lemma fig1_adj_3_4 : fig1Graph.Adj 3 4 := by rfl
private lemma fig1_adj_0_5 : fig1Graph.Adj 0 5 := by rfl
private lemma fig1_adj_3_8 : fig1Graph.Adj 3 8 := by rfl
private lemma fig1_adj_2_10 : fig1Graph.Adj 2 10 := by rfl
private lemma fig1_adj_10_11 : fig1Graph.Adj 10 11 := by rfl
private lemma fig1_adj_11_12 : fig1Graph.Adj 11 12 := by rfl
private lemma fig1_adj_12_13 : fig1Graph.Adj 12 13 := by rfl
private lemma fig1_adj_9_14 : fig1Graph.Adj 9 14 := by rfl
private lemma fig1_adj_9_15 : fig1Graph.Adj 9 15 := by rfl
private lemma fig1_adj_2_16 : fig1Graph.Adj 2 16 := by rfl
private lemma fig1_adj_16_17 : fig1Graph.Adj 16 17 := by rfl

/-- The 18-vertex rainbow graph of Figure 1 is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have r1 : fig1Graph.Reachable 0 1 := fig1_adj_0_1.reachable
  have r2 : fig1Graph.Reachable 0 2 := r1.trans fig1_adj_1_2.reachable
  have r6 : fig1Graph.Reachable 0 6 := r2.trans fig1_adj_2_6.reachable
  have r7 : fig1Graph.Reachable 0 7 := r6.trans fig1_adj_6_7.reachable
  have r3 : fig1Graph.Reachable 0 3 := r7.trans fig1_adj_7_3.reachable
  have r9 : fig1Graph.Reachable 0 9 := r6.trans (show fig1Graph.Adj 6 9 by rfl).reachable
  have r10 : fig1Graph.Reachable 0 10 := r2.trans fig1_adj_2_10.reachable
  have r11 : fig1Graph.Reachable 0 11 := r10.trans fig1_adj_10_11.reachable
  have r12 : fig1Graph.Reachable 0 12 := r11.trans fig1_adj_11_12.reachable
  have r16 : fig1Graph.Reachable 0 16 := r2.trans fig1_adj_2_16.reachable
  fin_cases w
  · exact SimpleGraph.Reachable.rfl
  · exact r1
  · exact r2
  · exact r3
  · exact r3.trans fig1_adj_3_4.reachable
  · exact fig1_adj_0_5.reachable
  · exact r6
  · exact r7
  · exact r3.trans fig1_adj_3_8.reachable
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r12.trans fig1_adj_12_13.reachable
  · exact r9.trans fig1_adj_9_14.reachable
  · exact r9.trans fig1_adj_9_15.reachable
  · exact r16
  · exact r16.trans fig1_adj_16_17.reachable

/-- The Figure 1 rainbow graph has reachable boundaries. -/
theorem fig1_hasReachableBoundary : HasReachableBoundary fig1Graph fig1Pref :=
  HasReachableBoundary.of_connected fig1Graph_connected
    ⟨0, 3, fig1Pref_ne (by simp [fig1Pref])⟩

private lemma fig1_bnd_of_adj {u v : Fin 18} (hadj : fig1Graph.Adj u v)
    (hne : fig1Pref u ≠ fig1Pref v) : u ∈ regionBoundary fig1Graph fig1Pref (fig1Pref u) :=
  (mem_regionBoundary_of_adj_ne hadj hne).1

private lemma fig1_not_bnd_of_neighbors {u : Fin 18}
    (hall : ∀ v : Fin 18, fig1Graph.Adj u v → fig1Pref v = fig1Pref u) :
    u ∉ regionBoundary fig1Graph fig1Pref (fig1Pref u) := by
  rw [mem_regionBoundary_iff]; rintro ⟨_, v, hadj, hne⟩; exact hne (hall v hadj)

/-- Exact boundary distance values `boundaryDist fig1Graph fig1Pref` for all 18 vertices of Figure
1, matching the distance labels $i \in \{0, 1, 2\}$ in `rainbow2.tex`: vertex `a` (`0`) has
distance `2`, interior neighbors `{b, e, f, n, o}` (`{1, 4, 5, 13, 14}`) have distance `1`, and all
12 boundary vertices have distance `0`. -/
theorem fig1_boundaryDist_eq :
    (∀ u ∈ ({2, 3, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17} : Finset (Fin 18)),
      boundaryDist fig1Graph fig1Pref u = 0) ∧
    (∀ u ∈ ({1, 4, 5, 13, 14} : Finset (Fin 18)),
      boundaryDist fig1Graph fig1Pref u = 1) ∧
    boundaryDist fig1Graph fig1Pref 0 = 2 := by
  have hzero : ∀ u ∈ ({2, 3, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17} : Finset (Fin 18)),
      u ∈ regionBoundary fig1Graph fig1Pref (fig1Pref u) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fig1_bnd_of_adj fig1_adj_2_10 (fig1Pref_ne_of_one (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_7_3.symm (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_6_7 (fig1Pref_ne_of_one (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_6_7.symm (fig1Pref_ne_of_one (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj (show fig1Graph.Adj 8 15 by rfl) (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj (show fig1Graph.Adj 9 6 by rfl) (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_2_10.symm (fig1Pref_ne_of_one (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_10_11.symm (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj (show fig1Graph.Adj 12 8 by rfl)
        (fig1Pref_ne_of_one (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj (show fig1Graph.Adj 15 6 by rfl) (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj fig1_adj_2_16.symm (fig1Pref_ne (by simp [fig1Pref]))
    · exact fig1_bnd_of_adj (show fig1Graph.Adj 17 11 by rfl) (fig1Pref_ne (by simp [fig1Pref]))
  have hdist1 : ∀ u ∈ ({1, 4, 5, 13, 14} : Finset (Fin 18)),
      boundaryDist fig1Graph fig1Pref u = 1 := by
    intro u hu
    have hu' : u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 13 ∨ u = 14 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
    have hnot : u ∉ regionBoundary fig1Graph fig1Pref (fig1Pref u) :=
      fig1_not_bnd_of_neighbors fun v hv ↦ by
        rcases hu' with rfl | rfl | rfl | rfl | rfl
        · fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv)
        · fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv)
        · fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv)
        · fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv)
        · fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv)
    have hne0 : boundaryDist fig1Graph fig1Pref u ≠ 0 := by
      rw [ne_eq, boundaryDist_eq_zero_iff (fig1_hasReachableBoundary u)]; exact hnot
    have hle1 : boundaryDist fig1Graph fig1Pref u ≤ 1 := by
      rcases hu' with rfl | rfl | rfl | rfl | rfl
      · exact Nat.sInf_le ⟨2, hzero 2 (by decide), .cons fig1_adj_1_2 .nil, rfl⟩
      · exact Nat.sInf_le ⟨3, hzero 3 (by decide), .cons fig1_adj_3_4.symm .nil, rfl⟩
      · exact Nat.sInf_le ⟨6, hzero 6 (by decide),
          .cons (show fig1Graph.Adj 5 6 by rfl) .nil, rfl⟩
      · exact Nat.sInf_le ⟨12, hzero 12 (by decide), .cons fig1_adj_12_13.symm .nil, rfl⟩
      · exact Nat.sInf_le ⟨9, hzero 9 (by decide), .cons fig1_adj_9_14.symm .nil, rfl⟩
    omega
  refine ⟨fun u hu ↦ (boundaryDist_eq_zero_iff (fig1_hasReachableBoundary u)).mpr (hzero u hu),
    hdist1, ?_⟩
  have hle2 : boundaryDist fig1Graph fig1Pref 0 ≤ 2 :=
    Nat.sInf_le ⟨2, hzero 2 (by decide), .cons fig1_adj_0_1 (.cons fig1_adj_1_2 .nil), rfl⟩
  have hge2 : 2 ≤ boundaryDist fig1Graph fig1Pref 0 := by
    obtain ⟨d₀, hd₀, w, hwlen, _⟩ := exists_shortest_walk_to_boundary (fig1_hasReachableBoundary 0)
    rw [← hwlen]
    by_contra! hlt
    cases w with
    | nil =>
      rw [SimpleGraph.Walk.length_nil] at hwlen
      exact absurd ((boundaryDist_eq_zero_iff (fig1_hasReachableBoundary 0)).mp hwlen.symm)
        (fig1_not_bnd_of_neighbors fun v hv ↦ by
          fin_cases v
          all_goals first | exact rfl | exact False.elim (Bool.false_ne_true hv))
    | @cons _ b _ hadj rest =>
      rw [SimpleGraph.Walk.length_cons] at hlt
      have hrest : rest.length = 0 := by omega
      obtain rfl : b = d₀ := SimpleGraph.Walk.eq_of_length_eq_zero hrest
      have hb_int : b = 1 ∨ b = 5 := by
        fin_cases b
        all_goals first
          | exact Or.inl (Fin.ext rfl)
          | exact Or.inr (Fin.ext rfl)
          | exact False.elim (Bool.false_ne_true hadj)
      rcases hb_int with rfl | rfl
      · have h1 := hdist1 1 (by decide)
        rw [(boundaryDist_eq_zero_iff (fig1_hasReachableBoundary 1)).mpr hd₀] at h1; omega
      · have h5 := hdist1 5 (by decide)
        rw [(boundaryDist_eq_zero_iff (fig1_hasReachableBoundary 5)).mpr hd₀] at h5; omega
  omega

/-- Concrete verification on Figure 1's boundary graph: `(rainbowGRB, 0)` and `(rainbowGBR, 0)`
have no underlying edge between `{j, p}` and `{q, r}` in `fig1Graph` (`rainbow1.tex`), so they are
not adjacent in `boundaryGraph fig1Graph fig1Pref`. -/
theorem fig1_boundaryGraph_not_adj_grb_gbr :
    ¬ (boundaryGraph fig1Graph fig1Pref).Adj
      ⟨(rainbowGRB, 0), ⟨9, by
        rw [boundaryMorphismFun_apply, fig1_boundaryDist_eq.1 9 (by decide)]; rfl⟩⟩
      ⟨(rainbowGBR, 0), ⟨16, by
        rw [boundaryMorphismFun_apply, fig1_boundaryDist_eq.1 16 (by decide)]; rfl⟩⟩ := by
  rintro ⟨_, d₁, d₂, hadj, hd₁, hd₂⟩
  have hf1 : fig1Pref d₁ = rainbowGRB := congrArg Prod.fst hd₁
  have hf2 : fig1Pref d₂ = rainbowGBR := congrArg Prod.fst hd₂
  have h1 : d₁ = 9 ∨ d₁ = 14 ∨ d₁ = 15 := by
    fin_cases d₁
    all_goals first
      | exact Or.inl (Fin.ext rfl)
      | exact Or.inr (Or.inl (Fin.ext rfl))
      | exact Or.inr (Or.inr (Fin.ext rfl))
      | exact False.elim (by
          have h0 := congrFun (congrArg DFunLike.coe hf1) ⟨0, by simp⟩
          have h1' := congrFun (congrArg DFunLike.coe hf1) ⟨1, by simp⟩
          simp [fig1Pref] at h0 h1')
  have h2 : d₂ = 16 ∨ d₂ = 17 := by
    fin_cases d₂
    all_goals first
      | exact Or.inl (Fin.ext rfl)
      | exact Or.inr (Fin.ext rfl)
      | exact False.elim (by
          have h0 := congrFun (congrArg DFunLike.coe hf2) ⟨0, by simp⟩
          have h1' := congrFun (congrArg DFunLike.coe hf2) ⟨1, by simp⟩
          simp [fig1Pref] at h0 h1')
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;> exact Bool.false_ne_true hadj

/-- Non-uniform, rainbow-dependent boundary distribution family `(5/12, 1/3, 1/4)` in rainbow
order for the joint non-vacuity check on Figure 1. -/
noncomputable def mFig1 (c : Rainbow Color3) (v : Color3) : ℝ :=
  if (c.symm v).1 = 0 then 5 / 12 else if (c.symm v).1 = 1 then 1 / 3 else 1 / 4

private lemma mFig1_apply_zero (c : Rainbow Color3) :
    mFig1 c (c ⟨0, by simp⟩) = 5 / 12 := by
  simp [mFig1]

private lemma mFig1_apply_one (c : Rainbow Color3) :
    mFig1 c (c ⟨1, by simp⟩) = 1 / 3 := by
  simp [mFig1]

private lemma mFig1_bounds (c : Rainbow Color3) (v : Color3) :
    (1 / 4 : ℝ) ≤ mFig1 c v ∧ mFig1 c v ≤ 5 / 12 := by
  dsimp only [mFig1]; split_ifs <;> norm_num

private lemma isProbDist_mFig1 (c : Rainbow Color3) : IsProbDist (mFig1 c) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ by linarith [(mFig1_bounds c v).1], ?_⟩
  rw [← Equiv.sum_comp c (mFig1 c)]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card Color3))) =
      {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    have hk : k.1 < 3 := by simpa [card_color3] using k.2
    omega
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mFig1, Equiv.symm_apply_apply]
  norm_num

/-- Joint non-vacuity witness for Theorems 2, 3, 4, 5, and Corollary 1 on the 18-vertex Figure 1
graph with $\varepsilon = \ln 2$ and rainbow-dependent boundary family `mFig1`:
1. Both `fig1Graph` and `boundaryGraph fig1Graph fig1Pref` admit feasible `IsDiscreteMarkovKernel`
   mechanisms satisfying `IsPureDP` and `HasBoundaryDist`.
2. Theorem 2 and Theorem 3 produce a unique optimal boundary homogeneous $\varepsilon$-DP
   mechanism `M_G` on `fig1Graph` obtained by pulling back the optimal mechanism `M_bnd` on
   `boundaryGraph fig1Graph fig1Pref`.
3. On the `rainbowBRG` region `{a, b, c, f, g}` (`{0, 1, 2, 5, 6}`), `M_G` strictly agrees with
   the closed-form `(bStar, rStar, gStar)` formulas at `boundaryDist`, evaluating at vertex `a`
   (`0`) to `bStar (Real.log 2) (5 / 12) 2`. -/
theorem fig1_joint_nonvacuity :
    ∃ (M_bnd : BoundaryVertex fig1Graph fig1Pref → Color3 → ℝ)
      (M_G : Fin 18 → Color3 → ℝ),
      IsOptimalMechanism (boundaryGraph fig1Graph fig1Pref) (boundaryPref fig1Graph fig1Pref)
        (Real.log 2)
        (fun M ↦ HasBoundaryDist (boundaryGraph fig1Graph fig1Pref)
          (boundaryPref fig1Graph fig1Pref) M mFig1) M_bnd ∧
      IsOptimalMechanism fig1Graph fig1Pref (Real.log 2)
        (fun M ↦ IsBoundaryHomogeneous fig1Graph fig1Pref M ∧
          HasBoundaryDist fig1Graph fig1Pref M mFig1) M_G ∧
      (∀ d : Fin 18, M_G d = M_bnd (boundaryMorphism fig1Graph fig1Pref d)) ∧
      M_G 0 .blue = bStar (Real.log 2) (5 / 12) 2 ∧
      M_G 0 .red = rStar (Real.log 2) (5 / 12) (1 / 3) 2 ∧
      M_G 0 .green = gStar (Real.log 2) (5 / 12) (1 / 3) 2 := by
  have hε : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let M₀_bnd : BoundaryVertex fig1Graph fig1Pref → Color3 → ℝ :=
    fun u ↦ mFig1 (boundaryPref fig1Graph fig1Pref u)
  have hM₀k : IsDiscreteMarkovKernel M₀_bnd := fun u ↦ isProbDist_mFig1 _
  have hM₀dp : IsPureDP (boundaryGraph fig1Graph fig1Pref).Adj M₀_bnd (Real.log 2) := by
    rw [isPureDP_iff_singleton]; intro u v _ c
    rw [Real.exp_log (by norm_num)]
    linarith [(mFig1_bounds (boundaryPref fig1Graph fig1Pref u) c).2,
      (mFig1_bounds (boundaryPref fig1Graph fig1Pref v) c).1]
  have hM₀bnd : HasBoundaryDist (boundaryGraph fig1Graph fig1Pref)
      (boundaryPref fig1Graph fig1Pref) M₀_bnd mFig1 := by
    rw [hasBoundaryDist_iff]; intro c u hu
    dsimp only [M₀_bnd]
    rw [((mem_regionBoundary_iff _ _ _ _).mp hu).1]
  obtain ⟨M_bnd, hmax_bnd⟩ := exists_isGreatestMechanism_of_hasBoundaryDist
    (boundaryGraph fig1Graph fig1Pref) (boundaryPref fig1Graph fig1Pref) hε.le mFig1
    isProbDist_mFig1 ⟨M₀_bnd, hM₀k, hM₀dp, hM₀bnd⟩
  have hopt_bnd := hmax_bnd.isOptimalMechanism
  let M_G : Fin 18 → Color3 → ℝ := fun d ↦ M_bnd (boundaryMorphism fig1Graph fig1Pref d)
  have hG := pullback_optimal_isBoundaryHomogeneous_of_boundaryGraph
    fig1_hasReachableBoundary hε.le hopt_bnd
  have hfin : (region (boundaryPref fig1Graph fig1Pref) rainbowBRG).Finite := Set.toFinite _
  have hne : (region (boundaryPref fig1Graph fig1Pref) rainbowBRG).Nonempty :=
    ⟨boundaryMorphism fig1Graph fig1Pref 0, (mem_region_iff _ _ _).mpr rfl⟩
  obtain ⟨n, hnz, e, M_line, hmax_line, _, hline_d⟩ :=
    exists_pathGraph_iso_and_optimal_eq_of_finite fig1_hasReachableBoundary rainbowBRG
      hfin hne hε.le hopt_bnd
  obtain ⟨i, hi_dist, hi_eq⟩ := hline_d 0 rfl
  have hm0 : mFig1 rainbowBRG .blue = 5 / 12 := by
    rw [← rainbowBRG_zero]; exact mFig1_apply_zero rainbowBRG
  have hm1 : mFig1 rainbowBRG .red = 1 / 3 := by
    rw [← rainbowBRG_one]; exact mFig1_apply_one rainbowBRG
  have htrans := optimal_line_threeColor_transfer n card_color3 rainbowBRG hε
    (by simp only [rainbowBRG_zero, hm0]; norm_num) hmax_line.isOptimalMechanism
  have hid2 : i.1 = 2 := hi_dist.trans fig1_boundaryDist_eq.2.2
  refine ⟨M_bnd, M_G, hopt_bnd, hG.1, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · change M_bnd (boundaryMorphism fig1Graph fig1Pref 0) .blue = _
    rw [hi_eq]; simpa [rainbowBRG_zero, hm0, hid2] using htrans.1 i
  · change M_bnd (boundaryMorphism fig1Graph fig1Pref 0) .red = _
    rw [hi_eq]; simpa [rainbowBRG_one, hm0, hm1, hid2] using htrans.2.1 i
  · change M_bnd (boundaryMorphism fig1Graph fig1Pref 0) .green = _
    rw [hi_eq]; simpa [rainbowBRG_two, hm0, hm1, hid2] using htrans.2.2 i

end FigureOneAndNonVacuity

end Papers.arxiv_2202_03974
