module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v2), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_07227.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_07227.GeneralSequence
import Papers.arxiv_2203_07227.UpperBounds

/-!
# Exact Exception Characterization for the General Upper Bound

This module resolves the conjecture in Section 4.3 of Luca Onnis, *On the general Smarandache's
sigma product of digits* (`arXiv:2203.07227v2`), proving unconditionally that
`generalSigmaProd n ≤ generalUpperBound n` holds for every positive integer `n ≥ 1` not of the form
$10^k - 1$ ($k \ge 1$), and establishing the strict reversal
`generalUpperBound (10 ^ k - 1) < generalSigmaProd (10 ^ k - 1)` for every $k \ge 1$, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_07227.shiftedGeneralBound`,
  `Papers.arxiv_2203_07227.generalSigmaProd_le_shiftedBound`,
  `Papers.arxiv_2203_07227.shiftedGeneralBound_sub_generalSigmaProd_ge`: sharp shifted upper
  bound $\frac{45}{44}((n+1)^{\log_{10}(45)} - 1)$ and quantitative gap lower bound
  $\frac{1}{4}(9/2)^{m+1}$ away from $10^{m+1} - 1$.
- `Papers.arxiv_2203_07227.generalSigmaProd_le_upperBound_of_not_pow_ten_sub_one`: unconditional
  proof that $c(n) \le h(n)$ for all $n \ge 1$ not of the form $10^k - 1$ ($k \ge 1$).
- `Papers.arxiv_2203_07227.generalUpperBound_lt_generalSigmaProd_pow_ten_sub_one`: strict
  reversal $h(10^k - 1) < c(10^k - 1)$ at every all-nines integer ($k \ge 1$).
- `Papers.arxiv_2203_07227.generalSigmaProd_le_upperBound_iff`: exact iff characterization
  $c(n) \le h(n) \iff \neg \exists k \ge 1, n = 10^k - 1$ for all $n \ge 1$.

## Source correspondence

Formalizes the Section 4.3 Conjecture and Table 3 exception comparison (`main.tex`, lines 588–633)
of Luca Onnis, *On the general Smarandache's sigma product of digits*, `arXiv:2203.07227v2`,
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_07227

/-! ### Part 1: Sharp shifted upper bound and quantitative gap away from `10 ^ k - 1` -/

/-- The shifted analytic upper bound `H(n) = (45 / 44) * ((n + 1) ^ log10FortyFive - 1)`, which
dominates `generalSigmaProd n` globally with equality exclusively at `n = 10 ^ k - 1`. -/
noncomputable def shiftedGeneralBound (n : ℕ) : ℝ :=
  (45 / 44 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ log10FortyFive - 1)

theorem shiftedGeneralBound_def (n : ℕ) :
    shiftedGeneralBound n = (45 / 44 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ log10FortyFive - 1) := by rfl

/-- Exact equality `c(10 ^ k - 1) = shiftedGeneralBound (10 ^ k - 1)` for all `k : ℕ`. -/
theorem generalSigmaProd_pow_ten_sub_one_eq_shiftedBound (k : ℕ) :
    (generalSigmaProd (10 ^ k - 1) : ℝ) = shiftedGeneralBound (10 ^ k - 1) := by
  rw [generalSigmaProd_pow_ten_sub_one_real, shiftedGeneralBound_def]
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  rw [Nat.sub_add_cancel h10k]
  push_cast
  rw [ten_pow_rpow_log10FortyFive]

private lemma exists_pow_ten_bounds_general {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 10 ^ m ≤ n ∧ n < 10 ^ (m + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 10
    · exact ⟨0, by simpa using hn, by simpa using hlt⟩
    · obtain ⟨m, hm1, hm2⟩ := ih (n / 10) (by omega) (by omega)
      refine ⟨m + 1, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · rw [pow_succ' 10 (m + 1)]
        omega

private lemma concaveGap_ge_twentieth {d : ℕ} {y : ℝ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (hy1 : 1 / 10 ≤ y) (hy2 : y ≤ 1) : (1 / 20 : ℝ) ≤ concaveGap d y := by
  have htenth : (1 / 20 : ℝ) < concaveGap d (1 / 10) := by
    rw [concaveGap_def, one_div_ten_rpow_log10FortyFive]
    have hmain :
        1 + (22 / 45 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + 11 / 100 <
          ((d : ℝ) + 1 / 10) ^ log10FortyFive := by
      refine lt_rpow_log10FortyFive_of_pow_lt (by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith) ?_
      interval_cases d <;> norm_num
    linarith
  have hone : (1 / 20 : ℝ) < concaveGap d 1 := by
    rw [concaveGap_def, Real.one_rpow]
    have hmain :
        1 + (22 / 45 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) + 11 / 100 <
          ((d : ℝ) + 1) ^ log10FortyFive := by
      refine lt_rpow_log10FortyFive_of_pow_lt (by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith) ?_
      interval_cases d <;> norm_num
    linarith
  rcases eq_or_lt_of_le hy1 with rfl | hy1_lt
  · exact htenth.le
  · rcases eq_or_lt_of_le hy2 with rfl | hy2_lt
    · exact hone.le
    · have hsc := strictConcaveOn_concaveGap hd1
      set a : ℝ := (10 / 9 : ℝ) * (1 - y)
      set b : ℝ := (10 / 9 : ℝ) * (y - 1 / 10)
      have ha : 0 < a := by simp only [a]; linarith
      have hb : 0 < b := by simp only [b]; linarith
      have hab : a + b = 1 := by simp only [a, b]; ring
      have hcomb : a • (1 / 10 : ℝ) + b • (1 : ℝ) = y := by
        simp only [smul_eq_mul, a, b]
        ring
      have hstrict := hsc.2 (Set.left_mem_Icc.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1))
        (Set.right_mem_Icc.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1))
        (by norm_num : (1 / 10 : ℝ) ≠ 1) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hstrict
      have h1 : a * (1 / 20 : ℝ) < a * concaveGap d (1 / 10) := mul_lt_mul_of_pos_left htenth ha
      have h2 : b * (1 / 20 : ℝ) < b * concaveGap d 1 := mul_lt_mul_of_pos_left hone hb
      have hsum : (1 / 20 : ℝ) = a * (1 / 20 : ℝ) + b * (1 / 20 : ℝ) := by
        rw [← add_mul, hab, one_mul]
      linarith

private lemma rpow_sub_rpow_bounds {x : ℝ} (hx : 1 ≤ x) :
    log10FortyFive * x ^ (log10FortyFive - 1) ≤
        (x + 1) ^ log10FortyFive - x ^ log10FortyFive ∧
      (x + 1) ^ log10FortyFive - x ^ log10FortyFive ≤
        log10FortyFive * (x + 1) ^ (log10FortyFive - 1) := by
  have hx_pos : 0 < x := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ log10FortyFive) (Set.Icc x (x + 1)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t log10FortyFive
      (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ log10FortyFive)
        (log10FortyFive * t ^ (log10FortyFive - 1)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have h := (hasDerivAt_id t).rpow_const (p := log10FortyFive) (Or.inl ht_ne)
    simpa using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ log10FortyFive)
    (fun t : ℝ ↦ log10FortyFive * t ^ (log10FortyFive - 1)) (by linarith : x < x + 1) hcont hdiff
  have hsub : x + 1 - x = 1 := by ring
  rw [hsub, div_one] at hslope
  rw [← hslope]
  have hα_pos : 0 < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have hexp_pos : 0 < log10FortyFive - 1 := by linarith [one_lt_log10FortyFive]
  have hle1 : x ^ (log10FortyFive - 1) ≤ c ^ (log10FortyFive - 1) :=
    Real.rpow_le_rpow hx_pos.le hc.1.le hexp_pos.le
  have hle2 : c ^ (log10FortyFive - 1) ≤ (x + 1) ^ (log10FortyFive - 1) :=
    Real.rpow_le_rpow (by linarith [hc.1]) hc.2.le hexp_pos.le
  exact ⟨mul_le_mul_of_nonneg_left hle1 hα_pos.le, mul_le_mul_of_nonneg_left hle2 hα_pos.le⟩

private lemma one_add_rpow_ge_linear {y : ℝ} (hy : 0 < y) :
    1 + log10FortyFive * y ≤ (1 + y) ^ log10FortyFive := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ log10FortyFive) (Set.Icc 1 (1 + y)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t log10FortyFive
      (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 1 (1 + y),
      HasDerivAt (fun u : ℝ ↦ u ^ log10FortyFive)
        (log10FortyFive * t ^ (log10FortyFive - 1)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have h := (hasDerivAt_id t).rpow_const (p := log10FortyFive) (Or.inl ht_ne)
    simpa using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ log10FortyFive)
    (fun t : ℝ ↦ log10FortyFive * t ^ (log10FortyFive - 1)) (by linarith : (1 : ℝ) < 1 + y)
    hcont hdiff
  have hsub : 1 + y - 1 = y := by ring
  rw [hsub, Real.one_rpow] at hslope
  have hdiff_eq : log10FortyFive * c ^ (log10FortyFive - 1) * y = (1 + y) ^ log10FortyFive - 1 :=
    (eq_div_iff hy.ne').mp hslope
  have hexp_pos : 0 < log10FortyFive - 1 := by linarith [one_lt_log10FortyFive]
  have hc1 : (1 : ℝ) ≤ c ^ (log10FortyFive - 1) := by
    simpa using Real.rpow_le_rpow zero_le_one hc.1.le hexp_pos.le
  have hα_pos : 0 < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have hmul : log10FortyFive * y ≤ log10FortyFive * c ^ (log10FortyFive - 1) * y := by
    calc
      log10FortyFive * y = log10FortyFive * 1 * y := by ring
      _ ≤ log10FortyFive * c ^ (log10FortyFive - 1) * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hα_pos.le) hy.le
  linarith

private lemma shiftedGeneralBound_base {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 10) :
    (generalSigmaProd n : ℝ) ≤ shiftedGeneralBound n ∧
      (n ≠ 9 → (1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (1 : ℕ) ≤
        shiftedGeneralBound n - (generalSigmaProd n : ℝ)) := by
  have hc_val : (generalSigmaProd n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hnat := two_mul_generalSigmaProd_of_lt_ten h2
    have hcast : (2 : ℝ) * (generalSigmaProd n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  rcases eq_or_ne n 9 with rfl | hne9
  · have heq := generalSigmaProd_pow_ten_sub_one_eq_shiftedBound 1
    norm_num at heq
    exact ⟨heq.le, fun h ↦ absurd rfl h⟩
  · have hn8 : n ≤ 8 := by omega
    have hgap : (1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (1 : ℕ) ≤
        shiftedGeneralBound n - (generalSigmaProd n : ℝ) := by
      rw [shiftedGeneralBound_def, hc_val]
      have hpow :
          1 + (44 / 45 : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2 + 9 / 8) <
            ((n + 1 : ℕ) : ℝ) ^ log10FortyFive := by
        refine lt_rpow_log10FortyFive_of_pow_lt (by exact_mod_cast (show 1 ≤ n + 1 by omega)) ?_
        interval_cases n <;> norm_num
      linarith
    exact ⟨by linarith, fun _ ↦ hgap⟩

/-- Quantitative digit-length bound for `generalSigmaProd`: for every `(m + 1)`-digit integer
`n ∈ [10 ^ m, 10 ^ (m + 1) - 1]`, `c(n) ≤ shiftedGeneralBound n`, and whenever
`n ≠ 10 ^ (m + 1) - 1` the gap is at least `(1 / 4) * (9 / 2) ^ (m + 1)`. -/
theorem shiftedGeneralBound_sub_generalSigmaProd_ge (m : ℕ) :
    ∀ n : ℕ, 10 ^ m ≤ n → n < 10 ^ (m + 1) →
      (generalSigmaProd n : ℝ) ≤ shiftedGeneralBound n ∧
        (n ≠ 10 ^ (m + 1) - 1 →
          (1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (m + 1) ≤
            shiftedGeneralBound n - (generalSigmaProd n : ℝ)) := by
  induction m with
  | zero =>
    intro n h1 h2
    simpa using shiftedGeneralBound_base (by simpa using h1) (by simpa using h2)
  | succ m ih =>
    intro n h1 h2
    set P : ℕ := 10 ^ (m + 1)
    set d : ℕ := n / P
    set r : ℕ := n % P
    have hP_pos : 0 < P := by positivity
    have hdiv : n = d * P + r := by
      rw [mul_comm d P]
      exact (Nat.div_add_mod n P).symm
    have hr_lt : r < P := Nat.mod_lt n hP_pos
    have hd1 : 1 ≤ d := Nat.div_pos h1 hP_pos
    have hd9 : d ≤ 9 := by
      have hP10 : 10 ^ (m + 2) = 10 * P := by simp only [P, pow_succ']
      have : d * P < 10 * P := by omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hP_pos).mp this)
    set y : ℝ := ((r + 1 : ℕ) : ℝ) / (P : ℝ)
    have hP_real : (P : ℝ) = (10 : ℝ) ^ (m + 1) := by simp [P]
    have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hP_pos.ne'
    have hy_pos : (0 : ℝ) < y := by positivity
    have hdy_pos : (0 : ℝ) < (d : ℝ) + y := by positivity
    have hH_n : shiftedGeneralBound n =
        (45 / 44 : ℝ) * (((d : ℝ) + y) ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
      rw [shiftedGeneralBound_def]
      have hn1 : ((n + 1 : ℕ) : ℝ) = ((d : ℝ) + y) * (10 : ℝ) ^ (m + 1) := by
        have hnat : n + 1 = d * P + (r + 1) := by omega
        rw [hnat, ← hP_real, add_mul]
        simp only [y, div_mul_cancel₀ _ hP_ne]
        push_cast
        ring
      rw [hn1, Real.mul_rpow hdy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
    have hc_n := generalSigmaProd_mul_pow_ten_add (m := m + 1) (d := d) (r := r)
      (Nat.succ_pos m) hd1 (by omega) hr_lt
    simp only [Nat.add_sub_cancel] at hc_n
    rw [← hdiv] at hc_n
    by_cases hrm : r < 10 ^ m
    · simp only [hrm, ↓reduceIte, mul_zero, add_zero] at hc_n
      have hdiff : shiftedGeneralBound n - (generalSigmaProd n : ℝ) =
          (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
            ((5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
              ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) := by
        rw [hH_n, hc_n]
        ring
      have hgap_ge : (1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) ≤
          shiftedGeneralBound n - (generalSigmaProd n : ℝ) := by
        rcases eq_or_lt_of_le hd1 with hd_eq1 | hd2
        · rw [hdiff, ← hd_eq1]
          simp only [Nat.cast_one, sub_self, mul_zero, add_zero]
          have hlin := one_add_rpow_ge_linear hy_pos
          have hy_lb : (1 : ℝ) / (10 : ℝ) ^ (m + 1) ≤ y := by
            rw [← hP_real]
            exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_pos r)) (by positivity)
          have hα_lb : (33 / 20 : ℝ) < log10FortyFive := log10FortyFive_gt_thirtyThree_div_twenty
          have hprod : (33 / 20 : ℝ) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1)) ≤ log10FortyFive * y :=
            mul_le_mul hα_lb.le hy_lb (by positivity) (by linarith)
          have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
          have hstep1 :
              (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
                  ((5 / 11 : ℝ) * ((33 / 20 : ℝ) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1)))) ≤
                (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
                  ((5 / 11 : ℝ) * ((1 + y) ^ log10FortyFive - 1)) := by
            nlinarith
          have hpow_id : (45 : ℝ) ^ (m + 1) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1)) =
              (9 / 2 : ℝ) ^ (m + 1) := by
            rw [one_div, ← div_eq_mul_inv, ← div_pow, show (45 / 10 : ℝ) = 9 / 2 by norm_num]
          have halg :
              (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
                ((5 / 11 : ℝ) * ((33 / 20 : ℝ) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1)))) =
              (3 / 8 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) := by
            calc
              (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
                  ((5 / 11 : ℝ) * ((33 / 20 : ℝ) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1))))
                  = (27 / 16 : ℝ) * ((45 : ℝ) ^ (m + 1) * ((1 : ℝ) / (10 : ℝ) ^ (m + 1))) := by
                    ring
              _ = (27 / 16 : ℝ) * (9 / 2 : ℝ) ^ (m + 1) := by rw [hpow_id]
              _ = (3 / 8 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
          have h92_pos : (0 : ℝ) < (9 / 2 : ℝ) ^ (m + 2) := by positivity
          linarith
        · have hrpow_lt : (d : ℝ) ^ log10FortyFive < ((d : ℝ) + y) ^ log10FortyFive :=
            Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith [one_lt_log10FortyFive])
          have hinner : (1 / 20 : ℝ) ≤
              (5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
                ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
            have hd_pred_1 : 1 ≤ d - 1 := by omega
            have hd_pred_8 : d - 1 ≤ 8 := by omega
            have h1 := concaveGap_ge_twentieth hd_pred_1 hd_pred_8
              (by norm_num : (1 / 10 : ℝ) ≤ 1) le_rfl
            rw [concaveGap_def, Real.one_rpow] at h1
            have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub hd1]
              norm_num
            rw [hdcast, show ((d : ℝ) - 1) + 1 = (d : ℝ) by ring] at h1
            linarith
          have h45_sharp : (20 / 9 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) ≤ (45 : ℝ) ^ (m + 1) := by
            have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
              exact_mod_cast (show 10 ^ 1 ≤ 10 ^ (m + 1) from
                Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m))
            have hsplit : (45 : ℝ) ^ (m + 1) = (10 : ℝ) ^ (m + 1) * (9 / 2 : ℝ) ^ (m + 1) := by
              rw [← mul_pow, show (10 : ℝ) * (9 / 2) = 45 by norm_num]
            have h92_pos : (0 : ℝ) < (9 / 2 : ℝ) ^ (m + 1) := by positivity
            rw [pow_succ, hsplit]
            nlinarith
          rw [hdiff]
          have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
          nlinarith
      exact ⟨by linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) by positivity],
        fun _ ↦ hgap_ge⟩
    · simp only [hrm, ↓reduceIte] at hc_n
      have hr_ge : 10 ^ m ≤ r := by omega
      have hih := ih r hr_ge hr_lt
      have hH_r : shiftedGeneralBound r =
          (45 / 44 : ℝ) * (y ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
        rw [shiftedGeneralBound_def]
        have hr1 : ((r + 1 : ℕ) : ℝ) = y * (10 : ℝ) ^ (m + 1) := by
          rw [← hP_real]
          simp only [y, div_mul_cancel₀ _ hP_ne]
        rw [hr1, Real.mul_rpow hy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
      have h45_step : (45 : ℝ) ^ (m + 1) = (45 : ℝ) ^ m * 45 := pow_succ (45 : ℝ) m
      have hdiff : shiftedGeneralBound n - (generalSigmaProd n : ℝ) =
          (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) * concaveGap d y +
            (d : ℝ) * (shiftedGeneralBound r - (generalSigmaProd r : ℝ)) := by
        rw [hH_n, hc_n, concaveGap_def, hH_r, h45_step]
        ring
      have hy1 : 1 / 10 ≤ y := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by exact_mod_cast hP_pos)]
        have hnat : P ≤ 10 * (r + 1) := by
          have : P = 10 * 10 ^ m := by simp only [P, pow_succ']
          omega
        have hcast : (P : ℝ) ≤ 10 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hy2 : y ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hP_pos)]
        exact_mod_cast (show r + 1 ≤ P by omega)
      have hgap0 : 0 ≤ concaveGap d y := concaveGap_nonneg hd1 hd9 hy1 hy2
      have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hih1 := hih.1
      have hle : (generalSigmaProd n : ℝ) ≤ shiftedGeneralBound n := by nlinarith
      refine ⟨hle, fun hne_max ↦ ?_⟩
      rcases eq_or_lt_of_le hd9 with hd_eq9 | hd_lt9
      · have hr_ne : r ≠ P - 1 := by
          intro hr_eq
          apply hne_max
          have hP10 : 10 ^ (m + 2) = 10 * P := by simp only [P, pow_succ']
          rw [hdiv, hd_eq9, hr_eq, hP10]
          omega
        have hih_gap := hih.2 hr_ne
        have hstep : (9 : ℝ) * ((1 / 4 : ℝ) * (9 / 2 : ℝ) ^ (m + 1)) =
            (1 / 2 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) := by
          rw [pow_succ]
          ring
        have h92_pos : (0 : ℝ) < (9 / 2 : ℝ) ^ (m + 2) := by positivity
        have hnonneg_term1 : 0 ≤ (9 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) * concaveGap 9 y :=
          mul_nonneg (by positivity) (by simpa [hd_eq9] using hgap0)
        rw [hdiff, hd_eq9]
        simp only [Nat.cast_ofNat]
        linarith
      · have hd8 : d ≤ 8 := by omega
        have hgap20 : (1 / 20 : ℝ) ≤ concaveGap d y := concaveGap_ge_twentieth hd1 hd8 hy1 hy2
        have h45_sharp : (20 / 9 : ℝ) * (9 / 2 : ℝ) ^ (m + 2) ≤ (45 : ℝ) ^ (m + 1) := by
          have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
            exact_mod_cast (show 10 ^ 1 ≤ 10 ^ (m + 1) from
              Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m))
          have hsplit : (45 : ℝ) ^ (m + 1) = (10 : ℝ) ^ (m + 1) * (9 / 2 : ℝ) ^ (m + 1) := by
            rw [← mul_pow, show (10 : ℝ) * (9 / 2) = 45 by norm_num]
          have h92_pos : (0 : ℝ) < (9 / 2 : ℝ) ^ (m + 1) := by positivity
          rw [pow_succ, hsplit]
          nlinarith
        rw [hdiff]
        nlinarith

/-- Global upper bound `c(n) ≤ shiftedGeneralBound n` for every `n : ℕ`. -/
theorem generalSigmaProd_le_shiftedBound (n : ℕ) :
    (generalSigmaProd n : ℝ) ≤ shiftedGeneralBound n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [shiftedGeneralBound_def]
  · obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds_general (Nat.pos_of_ne_zero hn0)
    exact (shiftedGeneralBound_sub_generalSigmaProd_ge m n hm1 hm2).1

/-! ### Part 2: Unconditional proof of `c(n) ≤ h(n)` away from `10 ^ k - 1` and exact iff -/

private lemma shiftedGeneralBound_sub_generalUpperBound_le {m n : ℕ}
    (hn1 : 1 ≤ n) (hn_lt : n < 10 ^ (m + 1)) :
    shiftedGeneralBound n - generalUpperBound n ≤ (25 / 132 : ℝ) * (9 / 2 : ℝ) ^ (m + 1) := by
  rw [shiftedGeneralBound_def, generalUpperBound_eq_rpow hn1]
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ log10FortyFive) :=
    convexOn_rpow one_lt_log10FortyFive.le
  have hmem1 : (n : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hmem2 : (n : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hmid := hconv.2 hmem1 hmem2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have havg : (1 / 2 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) * ((n : ℝ) + 2) = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [havg] at hmid
  have hdiff_id :
      (45 / 44 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ log10FortyFive - 1) -
        ((25 / 44 : ℝ) * ((n : ℝ) ^ log10FortyFive - 1) +
          (5 / 11 : ℝ) * (((n : ℝ) + 2) ^ log10FortyFive - 1)) =
      (20 / 44 : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) ^ log10FortyFive -
        (n : ℝ) ^ log10FortyFive - ((n : ℝ) + 2) ^ log10FortyFive) +
      (5 / 44 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ log10FortyFive - (n : ℝ) ^ log10FortyFive) := by
    ring
  rw [hdiff_id]
  have hterm1 : 2 * ((n + 1 : ℕ) : ℝ) ^ log10FortyFive -
      (n : ℝ) ^ log10FortyFive - ((n : ℝ) + 2) ^ log10FortyFive ≤ 0 := by
    linarith
  have hmvt := (rpow_sub_rpow_bounds hx1).2
  have hn1_cast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hn1_cast] at hmvt
  have hn1_le_pow : ((n + 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (m + 1) := by
    exact_mod_cast (show n + 1 ≤ 10 ^ (m + 1) by omega)
  have hexp_pos : 0 < log10FortyFive - 1 := by linarith [one_lt_log10FortyFive]
  have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ (log10FortyFive - 1) ≤
      ((10 : ℝ) ^ (m + 1)) ^ (log10FortyFive - 1) :=
    Real.rpow_le_rpow (by positivity) hn1_le_pow hexp_pos.le
  have hten_exp : ((10 : ℝ) ^ (m + 1)) ^ (log10FortyFive - 1) = (9 / 2 : ℝ) ^ (m + 1) := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < (10 : ℝ) ^ (m + 1)),
      ten_pow_rpow_log10FortyFive, Real.rpow_one, ← div_pow,
      show (45 / 10 : ℝ) = 9 / 2 by norm_num]
  rw [hten_exp] at hrpow_le
  have hα_lt : log10FortyFive < 5 / 3 := log10FortyFive_lt_five_div_three
  have hα_pos : 0 < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have h92_pos : 0 < (9 / 2 : ℝ) ^ (m + 1) := by positivity
  have hprod : log10FortyFive * ((n + 1 : ℕ) : ℝ) ^ (log10FortyFive - 1) ≤
      (5 / 3 : ℝ) * (9 / 2 : ℝ) ^ (m + 1) := by
    calc
      log10FortyFive * ((n + 1 : ℕ) : ℝ) ^ (log10FortyFive - 1)
          ≤ log10FortyFive * (9 / 2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hrpow_le hα_pos.le
      _ ≤ (5 / 3 : ℝ) * (9 / 2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hα_lt.le h92_pos.le
  linarith

/-- Unconditional upper bound `generalSigmaProd n ≤ generalUpperBound n` for every positive integer
`n ≥ 1` not of the form `10 ^ k - 1` (`k ≥ 1`). -/
theorem generalSigmaProd_le_upperBound_of_not_pow_ten_sub_one {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = 10 ^ k - 1) :
    (generalSigmaProd n : ℝ) ≤ generalUpperBound n := by
  obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds_general hn
  have hne : n ≠ 10 ^ (m + 1) - 1 := fun heq ↦ hnot ⟨m + 1, Nat.succ_pos m, heq⟩
  have hgap := (shiftedGeneralBound_sub_generalSigmaProd_ge m n hm1 hm2).2 hne
  have hloss := shiftedGeneralBound_sub_generalUpperBound_le hn hm2
  have h92_pos : (0 : ℝ) < (9 / 2 : ℝ) ^ (m + 1) := by positivity
  linarith

private lemma hasDerivAt_shift_diff {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (u + 1) ^ log10FortyFive - u ^ log10FortyFive)
      (log10FortyFive * ((t + 1) ^ (log10FortyFive - 1) - t ^ (log10FortyFive - 1))) t := by
  have ht1_ne : t + 1 ≠ 0 := by linarith
  have ht0_ne : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ log10FortyFive)
      (1 * log10FortyFive * (t + 1) ^ (log10FortyFive - 1)) t :=
    ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (Or.inl ht1_ne)
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ log10FortyFive)
      (1 * log10FortyFive * t ^ (log10FortyFive - 1)) t :=
    (hasDerivAt_id t).rpow_const (Or.inl ht0_ne)
  have hsub := h1.fun_sub h2
  convert hsub using 1
  ring

private lemma second_diff_rpow_le {x : ℝ} (hx : 1 ≤ x) :
    (x + 2) ^ log10FortyFive - 2 * (x + 1) ^ log10FortyFive + x ^ log10FortyFive ≤
      log10FortyFive * (log10FortyFive - 1) * x ^ (log10FortyFive - 2) := by
  have hcont_g : ContinuousOn (fun t : ℝ ↦ (t + 1) ^ log10FortyFive - t ^ log10FortyFive)
      (Set.Icc x (x + 1)) := by
    intro t ht
    exact (hasDerivAt_shift_diff (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff_g : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ (u + 1) ^ log10FortyFive - u ^ log10FortyFive)
        (log10FortyFive * ((t + 1) ^ (log10FortyFive - 1) - t ^ (log10FortyFive - 1))) t :=
    fun t ht ↦ hasDerivAt_shift_diff (by linarith [ht.1])
  obtain ⟨c, hc, hslope_g⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ (t + 1) ^ log10FortyFive - t ^ log10FortyFive)
    (fun t ↦ log10FortyFive * ((t + 1) ^ (log10FortyFive - 1) - t ^ (log10FortyFive - 1)))
    (by linarith : x < x + 1) hcont_g hdiff_g
  have hsub1 : x + 1 - x = 1 := by ring
  rw [hsub1, div_one] at hslope_g
  have hg_diff : ((x + 1 + 1) ^ log10FortyFive - (x + 1) ^ log10FortyFive) -
      ((x + 1) ^ log10FortyFive - x ^ log10FortyFive) =
      (x + 2) ^ log10FortyFive - 2 * (x + 1) ^ log10FortyFive + x ^ log10FortyFive := by
    have h2 : x + 1 + 1 = x + 2 := by ring
    rw [h2]
    ring
  rw [hg_diff] at hslope_g
  have hcont_d : ContinuousOn (fun u : ℝ ↦ u ^ (log10FortyFive - 1)) (Set.Icc c (c + 1)) := by
    intro u hu
    exact (Real.continuousAt_rpow_const u (log10FortyFive - 1)
      (Or.inl (by linarith [hu.1, hc.1]))).continuousWithinAt
  have hdiff_d : ∀ u ∈ Set.Ioo c (c + 1),
      HasDerivAt (fun v : ℝ ↦ v ^ (log10FortyFive - 1))
        ((log10FortyFive - 1) * u ^ (log10FortyFive - 2)) u := by
    intro u hu
    have hu_ne : u ≠ 0 := by linarith [hu.1, hc.1]
    have h := (hasDerivAt_id u).rpow_const (p := log10FortyFive - 1) (Or.inl hu_ne)
    have hexp : log10FortyFive - 1 - 1 = log10FortyFive - 2 := by ring
    rw [hexp] at h
    simpa using h
  obtain ⟨ξ, hξ, hslope_d⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (log10FortyFive - 1))
    (fun u ↦ (log10FortyFive - 1) * u ^ (log10FortyFive - 2))
    (by linarith : c < c + 1) hcont_d hdiff_d
  have hsub2 : c + 1 - c = 1 := by ring
  rw [hsub2, div_one] at hslope_d
  have hx_lt_ξ : x < ξ := lt_trans hc.1 hξ.1
  have hξ_le : ξ ^ (log10FortyFive - 2) ≤ x ^ (log10FortyFive - 2) := by
    have hneg : log10FortyFive - 2 = -(2 - log10FortyFive) := by ring
    rw [hneg, Real.rpow_neg (by linarith : 0 ≤ ξ), Real.rpow_neg (by linarith : 0 ≤ x)]
    have hx_pos : 0 < x ^ (2 - log10FortyFive) := Real.rpow_pos_of_pos (by linarith) _
    have hpow_lt : x ^ (2 - log10FortyFive) < ξ ^ (2 - log10FortyFive) :=
      Real.rpow_lt_rpow (by linarith) hx_lt_ξ (by linarith [log10FortyFive_lt_two])
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (by linarith) _) hx_pos).mpr hpow_lt |>.le
  rw [← hslope_g, ← hslope_d]
  have hα_pos : 0 < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have hα1_pos : 0 < log10FortyFive - 1 := by linarith [one_lt_log10FortyFive]
  calc
    log10FortyFive * ((log10FortyFive - 1) * ξ ^ (log10FortyFive - 2))
        = log10FortyFive * (log10FortyFive - 1) * ξ ^ (log10FortyFive - 2) := by ring
    _ ≤ log10FortyFive * (log10FortyFive - 1) * x ^ (log10FortyFive - 2) :=
        mul_le_mul_of_nonneg_left hξ_le (by positivity)

/-- Converse strict reversal at every all-nines integer: for every `k ≥ 1`,
`generalUpperBound (10 ^ k - 1) < generalSigmaProd (10 ^ k - 1)`. -/
theorem generalUpperBound_lt_generalSigmaProd_pow_ten_sub_one {k : ℕ} (hk : 1 ≤ k) :
    generalUpperBound (10 ^ k - 1) < (generalSigmaProd (10 ^ k - 1) : ℝ) := by
  set n : ℕ := 10 ^ k - 1
  have h10k : 10 ≤ 10 ^ k := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hk
  have hn9 : 9 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [generalSigmaProd_pow_ten_sub_one_eq_shiftedBound k, shiftedGeneralBound_def,
    generalUpperBound_eq_rpow hn1]
  have hx9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
  set x : ℝ := (n : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hn1_cast : ((n + 1 : ℕ) : ℝ) = x + 1 := by simp [x]
  rw [hn1_cast]
  have hmvt1 := (rpow_sub_rpow_bounds hx1).1
  have hmvt2 := second_diff_rpow_le hx1
  have hdecomp :
      (45 / 44 : ℝ) * ((x + 1) ^ log10FortyFive - 1) -
        ((25 / 44 : ℝ) * (x ^ log10FortyFive - 1) +
          (5 / 11 : ℝ) * ((x + 2) ^ log10FortyFive - 1)) =
      (5 / 44 : ℝ) * ((x + 1) ^ log10FortyFive - x ^ log10FortyFive) -
        (20 / 44 : ℝ) * ((x + 2) ^ log10FortyFive - 2 * (x + 1) ^ log10FortyFive +
          x ^ log10FortyFive) := by
    ring
  have hx_exp : x ^ (log10FortyFive - 1) = x * x ^ (log10FortyFive - 2) := by
    conv_lhs => rw [show log10FortyFive - 1 = 1 + (log10FortyFive - 2) by ring]
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  have hα_pos : 0 < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have hα_lt : log10FortyFive < 5 / 3 := log10FortyFive_lt_five_div_three
  have hpow_pos : 0 < x ^ (log10FortyFive - 2) := Real.rpow_pos_of_pos hx_pos _
  have hlin_pos :
      0 < (5 / 44 : ℝ) * (log10FortyFive * x ^ (log10FortyFive - 1)) -
        (20 / 44 : ℝ) * (log10FortyFive * (log10FortyFive - 1) * x ^ (log10FortyFive - 2)) := by
    rw [hx_exp]
    have hfac :
        (5 / 44 : ℝ) * (log10FortyFive * (x * x ^ (log10FortyFive - 2))) -
          (20 / 44 : ℝ) * (log10FortyFive * (log10FortyFive - 1) * x ^ (log10FortyFive - 2)) =
        (log10FortyFive / 44) * x ^ (log10FortyFive - 2) *
          (5 * x - 20 * (log10FortyFive - 1)) := by
      ring
    rw [hfac]
    have h1 : 0 < (log10FortyFive / 44) * x ^ (log10FortyFive - 2) := by positivity
    have h2 : 0 < 5 * x - 20 * (log10FortyFive - 1) := by linarith
    exact mul_pos h1 h2
  linarith

/-- Complete characterization of `c(n) ≤ h(n)` across all positive integers `n ≥ 1`:
`c(n) ≤ h(n)` holds if and only if `n` is not of the form `10 ^ k - 1` with `k ≥ 1`. -/
theorem generalSigmaProd_le_upperBound_iff {n : ℕ} (hn : 1 ≤ n) :
    (generalSigmaProd n : ℝ) ≤ generalUpperBound n ↔ ¬ ∃ k : ℕ, 1 ≤ k ∧ n = 10 ^ k - 1 := by
  constructor
  · rintro hle ⟨k, hk, rfl⟩
    linarith [generalUpperBound_lt_generalSigmaProd_pow_ten_sub_one hk]
  · exact generalSigmaProd_le_upperBound_of_not_pow_ten_sub_one hn

end Papers.arxiv_2203_07227

end
