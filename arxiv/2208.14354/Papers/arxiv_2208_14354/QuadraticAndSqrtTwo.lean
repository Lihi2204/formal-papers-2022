module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14354.ContinuedFractionIdentities

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic Irrationals and the `√2` Third Quality

Formalization of the quadratic irrational case and the `√2` third-quality analysis from Section 3
of `arXiv:2208.14354v1` (`main.tex:281-328`), proved under standard Lean axioms.

## Main declarations

* `quadratic_sqrtThree_irrational`, `quadratic_sqrtThree_n0`,
  `quadratic_discriminantTerm_pm_one_false`: counterexample `k = 3, n = 0` (`d₀ = 2`) refuting
  the claim that `dₙ ∈ {1, -1}` for all quadratic irrationals `√k`.
* `abs_discriminantTerm_quadratic_lt`, `tendsto_secondQuality_quadratic_one`,
  `wneabcForRoot_quadratic`: sharp repair showing `|dₙ| < 2√k + 1`, `secondQuality 2 k n → 1`,
  and `WNEABCForRoot 2 k` for all irrational `√k` (`main.tex:281-308`).
* `sqrtTwo_irrational`, `sqrtTwo_partQuot_succ`, `sqrtTwo_convDen_zero`,
  `sqrtTwo_convDen_one`, `sqrtTwo_convNum_zero`, `sqrtTwo_convNum_one`,
  `sqrtTwo_convDen_add_two`, `sqrtTwo_convDen_add_two_alt`, `sqrtTwo_convNum_add_two`,
  `sqrtTwo_convDen_even_of_odd`, `sqrtTwo_convNum_odd_all`, `sqrtTwo_discriminantTerm_eq`,
  `sqrtTwo_resultingTriple_coprime_of_odd`: continued-fraction recurrences, parity, and
  coprime ABC triples for `√2` (`main.tex:310-327`).
* `sqrtTwo_secondQuality_lt_thirdQuality_of_odd`, `sqrtTwo_thirdQuality_eq_paper_form`,
  `sqrtTwo_thirdQuality_strictAnti_odd`, `sqrtTwo_thirdQuality_tendsto_one`,
  `sqrtTwo_thirdQuality_le_max`, `sqrtTwo_thirdQuality_one_bounds`: strict monotonicity,
  limit `1`, and maximum `ln 9 / ln 6 ∈ (1.226, 1.227)` for the `√2` third quality.

## Source correspondence

* `main.tex:281-308`: quadratic WNEABC proof and `|dₙ| = 1` counterexample and repair.
* `main.tex:310-328`: `√2` recurrences, parity, coprimality, and 3rd quality.

## Formalization notes

* `main.tex:281` claims `dₙ ∈ {1, -1}` for all quadratic irrationals `√k`; refuted at `k = 3`,
  `n = 0` (`d₀ = 2`) in `quadratic_discriminantTerm_pm_one_false` and repaired via
  `|dₙ| < 2√k + 1` in `abs_discriminantTerm_quadratic_lt`.
-/

public section

namespace Papers.arxiv_2208_14354

open Filter GenContFract

/-! ### Quadratic Irrationals: `k = 3` Counterexample and Boundedness Repair -/

/-- `√3` is irrational. -/
theorem quadratic_sqrtThree_irrational : Irrational (rootVal 2 3) := by
  rw [rootVal_irrational_iff (by omega)]
  rintro ⟨m, hm⟩
  have hm1 : m ≤ 1 := by nlinarith
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num at hm

/-- For `k = 3` and `n = 0`, the initial convergent is `1 / 1` and `d₀ = 2`. -/
theorem quadratic_sqrtThree_n0 :
    convNum (rootVal 2 3) 0 = 1 ∧ convDen (rootVal 2 3) 0 = 1 ∧
      discriminantTerm 2 3 0 = 2 := by
  have h1 : 1 < rootVal 2 3 := one_lt_rootVal (by omega) (by omega)
  have hsq : rootVal 2 3 ^ 2 = (3 : ℝ) := by
    exact_mod_cast rootVal_pow_self (s := 2) (k := 3) (by omega)
  have h2 : rootVal 2 3 < 2 := by nlinarith [rootVal_pos (s := 2) (k := 3) (by omega)]
  have hfl : ⌊rootVal 2 3⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hconv : (rootVal 2 3).convergent 0 = 1 := by
    rw [Real.convergent_zero, hfl, Int.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [convNum_def, hconv]; norm_num
  · rw [convDen_def, hconv]; norm_num
  · rw [discriminantTerm_def, convNum_def, convDen_def, hconv]; norm_num

/-- Refutation of the claim that `dₙ ∈ {1, -1}` for all irrational square roots `√k` (`k ≥ 2`),
witnessed by `k = 3, n = 0` (`d₀ = 2`). -/
theorem quadratic_discriminantTerm_pm_one_false :
    ¬ (∀ k : ℕ, 2 ≤ k → Irrational (rootVal 2 k) →
      ∀ n : ℕ, discriminantTerm 2 k n = 1 ∨ discriminantTerm 2 k n = -1) := by
  intro h
  have h0 := h 3 (by omega) quadratic_sqrtThree_irrational 0
  have hd := quadratic_sqrtThree_n0.2.2
  omega

/-- Uniform bound `|dₙ| < 2 √k + 1` on the discrepancy `dₙ = k qₙ² - pₙ²` for every irrational
quadratic root `√k` (`k ≥ 2`). -/
theorem abs_discriminantTerm_quadratic_lt {k : ℕ} (hk : 2 ≤ k)
    (hirr : Irrational (rootVal 2 k)) (n : ℕ) :
    |(discriminantTerm 2 k n : ℝ)| < 2 * rootVal 2 k + 1 := by
  have hprod := discriminantTerm_eq_prod (s := 2) (k := k) (by omega) n
  have hsum_eq :
      ∑ j ∈ Finset.range 2,
          (rootVal 2 k) ^ (2 - 1 - j) * ((rootVal 2 k).convergent n : ℝ) ^ j =
        rootVal 2 k + ((rootVal 2 k).convergent n : ℝ) := by
    simp [Finset.sum_range_succ]
  have hq_pos : (0 : ℝ) < convDen (rootVal 2 k) n := by
    exact_mod_cast convDen_pos (rootVal 2 k) n
  have hq'_pos : (0 : ℝ) < convDen (rootVal 2 k) (n + 1) := by
    exact_mod_cast convDen_pos (rootVal 2 k) (n + 1)
  have hq_le : (convDen (rootVal 2 k) n : ℝ) ≤ convDen (rootVal 2 k) (n + 1) := by
    rw [convDen_def, convDen_def]
    exact_mod_cast Real.monotone_den_convergent (rootVal 2 k) n.le_succ
  have herr : |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)| <
      1 / ((convDen (rootVal 2 k) n : ℝ) * (convDen (rootVal 2 k) (n + 1) : ℝ)) :=
    (abs_sub_convergent_lt_abs_convergent_succ_sub hirr n).trans_eq
      (abs_convergent_succ_sub_convergent hirr n)
  have hq2_err :
      (convDen (rootVal 2 k) n : ℝ) ^ 2 *
        |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)| < 1 := by
    calc (convDen (rootVal 2 k) n : ℝ) ^ 2 *
          |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)|
        < (convDen (rootVal 2 k) n : ℝ) ^ 2 *
            (1 / ((convDen (rootVal 2 k) n : ℝ) * (convDen (rootVal 2 k) (n + 1) : ℝ))) :=
          mul_lt_mul_of_pos_left herr (by positivity)
      _ ≤ ((convDen (rootVal 2 k) n : ℝ) * (convDen (rootVal 2 k) (n + 1) : ℝ)) *
            (1 / ((convDen (rootVal 2 k) n : ℝ) * (convDen (rootVal 2 k) (n + 1) : ℝ))) := by
          gcongr; nlinarith
      _ = 1 := by field_simp
  have hα_pos : 0 < rootVal 2 k := rootVal_pos hk
  have hr_ge : 1 ≤ ((rootVal 2 k).convergent n : ℝ) :=
    rootVal_convergent_ge_one (by omega) hk hirr n
  have herr1 : |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)| ≤ 1 :=
    abs_sub_convergent_le_one (rootVal 2 k) n
  have hsum_pos : 0 < rootVal 2 k + ((rootVal 2 k).convergent n : ℝ) := by linarith
  have hsum_le : |rootVal 2 k + ((rootVal 2 k).convergent n : ℝ)| ≤ 2 * rootVal 2 k + 1 := by
    rw [abs_of_pos hsum_pos]
    linarith [(abs_sub_le_iff.mp herr1).2]
  rw [hprod, hsum_eq, abs_mul, abs_mul, abs_pow, abs_of_pos hq_pos]
  calc (convDen (rootVal 2 k) n : ℝ) ^ 2 *
        |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)| *
        |rootVal 2 k + ((rootVal 2 k).convergent n : ℝ)|
      < 1 * |rootVal 2 k + ((rootVal 2 k).convergent n : ℝ)| :=
        mul_lt_mul_of_pos_right hq2_err (abs_pos.mpr hsum_pos.ne')
    _ ≤ 2 * rootVal 2 k + 1 := by linarith

private theorem quadratic_convNum_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    0 ≤ convNum (rootVal 2 k) n ∧
      ((convNum (rootVal 2 k) n).natAbs : ℝ) = (convNum (rootVal 2 k) n : ℝ) ∧
      (convNum (rootVal 2 k) n : ℝ) ≤ (rootVal 2 k + 1) * (convDen (rootVal 2 k) n : ℝ) := by
  have hp_nonneg_Z : 0 ≤ convNum (rootVal 2 k) n := by
    have := one_le_convNum_of_one_le (one_le_rootVal (s := 2) (k := k) (by omega)) n
    omega
  have hp_abs : ((convNum (rootVal 2 k) n).natAbs : ℝ) = (convNum (rootVal 2 k) n : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp_nonneg_Z]
  have hq_pos : (0 : ℝ) < convDen (rootVal 2 k) n := by
    exact_mod_cast convDen_pos (rootVal 2 k) n
  have hp_le : (convNum (rootVal 2 k) n : ℝ) ≤
      (rootVal 2 k + 1) * (convDen (rootVal 2 k) n : ℝ) := by
    have herr : |rootVal 2 k - ((rootVal 2 k).convergent n : ℝ)| ≤ 1 :=
      abs_sub_convergent_le_one (rootVal 2 k) n
    have hconv_le : ((rootVal 2 k).convergent n : ℝ) ≤ rootVal 2 k + 1 := by
      linarith [(abs_sub_le_iff.mp herr).2]
    rwa [convergent_cast, div_le_iff₀ hq_pos] at hconv_le
  exact ⟨hp_nonneg_Z, hp_abs, hp_le⟩

private theorem quadratic_resultingSum_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (k : ℝ) * (convDen (rootVal 2 k) n : ℝ) ^ 2 ≤ (resultingSum 2 k n : ℝ) ∧
      (resultingSum 2 k n : ℝ) ≤ (rootVal 2 k + 1) ^ 2 * (convDen (rootVal 2 k) n : ℝ) ^ 2 := by
  obtain ⟨hp_nonneg_Z, hp_abs, hp_le⟩ := quadratic_convNum_bounds hk n
  have hp_nonneg : (0 : ℝ) ≤ convNum (rootVal 2 k) n := by exact_mod_cast hp_nonneg_Z
  have hk_eq : (k : ℝ) = rootVal 2 k ^ 2 := by
    simpa using (rootVal_pow_self (s := 2) (k := k) (by omega)).symm
  have hα_pos : 0 < rootVal 2 k := rootVal_pos hk
  have hk_le : (k : ℝ) ≤ (rootVal 2 k + 1) ^ 2 := by rw [hk_eq]; nlinarith
  rw [resultingSum_def]
  split_ifs with hpos
  · push_cast
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hk_le (by positivity)⟩
  · have hd_le : discriminantTerm 2 k n ≤ 0 := not_lt.mp hpos
    rw [discriminantTerm_def, sub_nonpos] at hd_le
    have hkq_le_p : (k : ℝ) * (convDen (rootVal 2 k) n : ℝ) ^ 2 ≤
        (convNum (rootVal 2 k) n : ℝ) ^ 2 := by exact_mod_cast hd_le
    push_cast
    rw [hp_abs]
    refine ⟨hkq_le_p, ?_⟩
    calc (convNum (rootVal 2 k) n : ℝ) ^ 2
        ≤ ((rootVal 2 k + 1) * (convDen (rootVal 2 k) n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hp_nonneg hp_le 2
      _ = (rootVal 2 k + 1) ^ 2 * (convDen (rootVal 2 k) n : ℝ) ^ 2 := by ring

private theorem quadratic_resultingBaseProd_bounds {k : ℕ} (hk : 2 ≤ k)
    (hirr : Irrational (rootVal 2 k)) (n : ℕ) :
    2 * (convDen (rootVal 2 k) n : ℝ) ^ 2 ≤ (resultingBaseProd 2 k n : ℝ) ∧
      (resultingBaseProd 2 k n : ℝ) ≤
        (2 * rootVal 2 k + 1) * (k : ℝ) * (rootVal 2 k + 1) *
          (convDen (rootVal 2 k) n : ℝ) ^ 2 := by
  obtain ⟨_, hp_abs, hp_le⟩ := quadratic_convNum_bounds hk n
  have hα_pos : 0 < rootVal 2 k := rootVal_pos hk
  have hq_pos : (0 : ℝ) < convDen (rootVal 2 k) n := by
    exact_mod_cast convDen_pos (rootVal 2 k) n
  have hq_le_p : (convDen (rootVal 2 k) n : ℝ) ≤ convNum (rootVal 2 k) n := by
    exact_mod_cast convDen_le_convNum_of_one_le hirr (one_lt_rootVal (by omega) hk).le n
  have hd_abs : ((discriminantTerm 2 k n).natAbs : ℝ) = |(discriminantTerm 2 k n : ℝ)| := by
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq (discriminantTerm 2 k n) with h | h
    · have hR : (discriminantTerm 2 k n : ℝ) = ((discriminantTerm 2 k n).natAbs : ℤ) :=
        congrArg (Int.cast : ℤ → ℝ) h
      rw [← hR, abs_of_nonneg (by rw [hR]; positivity)]
    · have hR : (discriminantTerm 2 k n : ℝ) = -(((discriminantTerm 2 k n).natAbs : ℤ) : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hR, abs_neg, abs_of_nonneg (by positivity)]
  have hd_ge : 1 ≤ |(discriminantTerm 2 k n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discriminantTerm_ne_zero (by omega) hirr n)
  have hd_lt : |(discriminantTerm 2 k n : ℝ)| < 2 * rootVal 2 k + 1 :=
    abs_discriminantTerm_quadratic_lt hk hirr n
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [resultingBaseProd_def]
  push_cast
  rw [hp_abs, hd_abs]
  refine ⟨?_, ?_⟩
  · calc 2 * (convDen (rootVal 2 k) n : ℝ) ^ 2
        = 1 * (convDen (rootVal 2 k) n : ℝ) * 2 * (convDen (rootVal 2 k) n : ℝ) := by ring
      _ ≤ |(discriminantTerm 2 k n : ℝ)| * (convDen (rootVal 2 k) n : ℝ) * k *
            (convNum (rootVal 2 k) n : ℝ) := by gcongr
  · calc |(discriminantTerm 2 k n : ℝ)| * (convDen (rootVal 2 k) n : ℝ) * k *
          (convNum (rootVal 2 k) n : ℝ)
        ≤ (2 * rootVal 2 k + 1) * (convDen (rootVal 2 k) n : ℝ) * k *
            ((rootVal 2 k + 1) * (convDen (rootVal 2 k) n : ℝ)) := by gcongr
      _ = (2 * rootVal 2 k + 1) * k * (rootVal 2 k + 1) *
            (convDen (rootVal 2 k) n : ℝ) ^ 2 := by ring

private theorem tendsto_log_ratio_of_sq_bounds {f : ℕ → ℝ} {q : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : Tendsto q atTop atTop)
    (hbd : ∀ n, c₁ * (q n) ^ 2 ≤ f n ∧ f n ≤ c₂ * (q n) ^ 2) :
    Tendsto (fun n ↦ Real.log (f n) / Real.log (q n)) atTop (nhds 2) := by
  have hlog_top : Tendsto (fun n ↦ Real.log (q n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hq
  have hlim : ∀ c : ℝ, Tendsto (fun n ↦ 2 + Real.log c / Real.log (q n)) atTop (nhds 2) :=
    fun c ↦ by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c₁) (hlim c₂) ?_ ?_
  · filter_upwards [hq.eventually_gt_atTop (1 : ℝ)] with n hn
    have hq_pos : 0 < q n := lt_trans zero_lt_one hn
    have hlog_pos : 0 < Real.log (q n) := Real.log_pos hn
    have hlog_eq : Real.log (c₁ * (q n) ^ 2) = 2 * Real.log (q n) + Real.log c₁ := by
      rw [Real.log_mul hc₁.ne' (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]; push_cast; ring
    have hle := Real.log_le_log (mul_pos hc₁ (pow_pos hq_pos 2)) (hbd n).1
    calc 2 + Real.log c₁ / Real.log (q n)
        = (2 * Real.log (q n) + Real.log c₁) / Real.log (q n) := by field_simp
      _ ≤ Real.log (f n) / Real.log (q n) := by
          rw [← hlog_eq]; exact div_le_div_of_nonneg_right hle hlog_pos.le
  · filter_upwards [hq.eventually_gt_atTop (1 : ℝ)] with n hn
    have hq_pos : 0 < q n := lt_trans zero_lt_one hn
    have hlog_pos : 0 < Real.log (q n) := Real.log_pos hn
    have hf_pos : 0 < f n := lt_of_lt_of_le (mul_pos hc₁ (pow_pos hq_pos 2)) (hbd n).1
    have hlog_eq : Real.log (c₂ * (q n) ^ 2) = 2 * Real.log (q n) + Real.log c₂ := by
      rw [Real.log_mul hc₂.ne' (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]; push_cast; ring
    have hle := Real.log_le_log hf_pos (hbd n).2
    calc Real.log (f n) / Real.log (q n)
        ≤ Real.log (c₂ * (q n) ^ 2) / Real.log (q n) := div_le_div_of_nonneg_right hle hlog_pos.le
      _ = 2 + Real.log c₂ / Real.log (q n) := by rw [hlog_eq]; field_simp

/-- For every irrational quadratic root `√k` (`k ≥ 2`), the second quality converges to `1`. -/
theorem tendsto_secondQuality_quadratic_one {k : ℕ} (hk : 2 ≤ k)
    (hirr : Irrational (rootVal 2 k)) :
    Tendsto (fun n ↦ secondQuality 2 k n) atTop (nhds 1) := by
  let q : ℕ → ℝ := fun n ↦ (convDen (rootVal 2 k) n : ℝ)
  have hq : Tendsto q atTop atTop := by
    have hden : Tendsto (fun n ↦ convDen (rootVal 2 k) n) atTop atTop := by
      simpa only [convDen_def] using Real.tendsto_den_convergent hirr
    simpa only [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp hden
  have hα_pos : 0 < rootVal 2 k := rootVal_pos hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hnum : Tendsto (fun n ↦ Real.log (resultingSum 2 k n : ℝ) / Real.log (q n))
      atTop (nhds 2) :=
    tendsto_log_ratio_of_sq_bounds hk_pos (by positivity) hq (quadratic_resultingSum_bounds hk)
  have hden : Tendsto (fun n ↦ Real.log (resultingBaseProd 2 k n : ℝ) / Real.log (q n))
      atTop (nhds 2) :=
    tendsto_log_ratio_of_sq_bounds (by norm_num) (by positivity) hq
      (quadratic_resultingBaseProd_bounds hk hirr)
  have hdiv :
      Tendsto (fun n ↦
          (Real.log (resultingSum 2 k n : ℝ) / Real.log (q n)) /
            (Real.log (resultingBaseProd 2 k n : ℝ) / Real.log (q n)))
        atTop (nhds ((2 : ℝ) / 2)) := hnum.div hden (by norm_num)
  rw [div_self (by norm_num)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hq.eventually_gt_atTop (1 : ℝ)] with n hn
  rw [secondQuality_def, div_div_div_cancel_right₀ (Real.log_pos hn).ne']

/-- Every irrational quadratic root `√k` (`k ≥ 2`) satisfies `WNEABCForRoot 2 k`. -/
theorem wneabcForRoot_quadratic {k : ℕ} (hk : 2 ≤ k) (hirr : Irrational (rootVal 2 k)) :
    WNEABCForRoot 2 k := by
  rw [wneabcForRoot_iff_limsup_secondQuality_le_one (by omega) hk hirr]
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_secondQuality_quadratic_one hk hirr)
  rw [ENNReal.ofReal_one] at ht
  exact ht.limsup_eq.le

/-! ### `√2` Continued Fraction and Third Quality -/

/-- `√2` is irrational. -/
theorem sqrtTwo_irrational : Irrational (rootVal 2 2) := by
  rw [rootVal_irrational_iff (by omega)]
  rintro ⟨m, hm⟩
  have hm1 : m ≤ 1 := by nlinarith
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num at hm

private theorem sqrtTwo_floor_fract :
    1 < rootVal 2 2 ∧ rootVal 2 2 < 2 ∧ ⌊rootVal 2 2⌋ = 1 ∧
      Int.fract (rootVal 2 2) = rootVal 2 2 - 1 ∧
      ⌊rootVal 2 2 + 1⌋ = 2 ∧ (rootVal 2 2 - 1)⁻¹ = rootVal 2 2 + 1 := by
  have h1 : 1 < rootVal 2 2 := one_lt_rootVal (by omega) (by omega)
  have hsq : rootVal 2 2 ^ 2 = (2 : ℝ) := by
    exact_mod_cast rootVal_pow_self (s := 2) (k := 2) (by omega)
  have h2 : rootVal 2 2 < 2 := by nlinarith [rootVal_pos (s := 2) (k := 2) (by omega)]
  have hfl1 : ⌊rootVal 2 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfr1 : Int.fract (rootVal 2 2) = rootVal 2 2 - 1 := by rw [Int.fract, hfl1]; norm_num
  have hfl2 : ⌊rootVal 2 2 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hinv : (rootVal 2 2 - 1)⁻¹ = rootVal 2 2 + 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc (rootVal 2 2 - 1) * (rootVal 2 2 + 1) = rootVal 2 2 ^ 2 - 1 := by ring
      _ = 1 := by linarith
  exact ⟨h1, h2, hfl1, hfr1, hfl2, hinv⟩

private theorem sqrtTwo_stream_succ (n : ℕ) :
    IntFractPair.stream (rootVal 2 2) (n + 1) = some ⟨2, rootVal 2 2 - 1⟩ := by
  obtain ⟨h1, _, hfl1, hfr1, hfl2, hinv⟩ := sqrtTwo_floor_fract
  have hfr2 : Int.fract (rootVal 2 2 + 1) = rootVal 2 2 - 1 := by
    rw [Int.fract, hfl2]; norm_num; ring
  have hof : IntFractPair.of (rootVal 2 2 - 1)⁻¹ = ⟨2, rootVal 2 2 - 1⟩ := by
    rw [hinv]
    change IntFractPair.mk ⌊rootVal 2 2 + 1⌋ (Int.fract (rootVal 2 2 + 1)) =
      ⟨2, rootVal 2 2 - 1⟩
    rw [hfl2, hfr2]
  have hne : rootVal 2 2 - 1 ≠ 0 := by linarith
  induction n with
  | zero =>
    have h0 : IntFractPair.stream (rootVal 2 2) 0 = some ⟨1, rootVal 2 2 - 1⟩ := by
      have hof0 : IntFractPair.of (rootVal 2 2) = ⟨1, rootVal 2 2 - 1⟩ := by
        change IntFractPair.mk ⌊rootVal 2 2⌋ (Int.fract (rootVal 2 2)) = ⟨1, rootVal 2 2 - 1⟩
        rw [hfl1, hfr1]
      simpa [IntFractPair.stream] using congrArg some hof0
    simpa [hof] using IntFractPair.stream_succ_of_some h0 hne
  | succ k ih =>
    simpa [hof] using IntFractPair.stream_succ_of_some ih hne

/-- Every partial quotient `bₙ₊₁` (`n ≥ 0`) of `√2` equals `2`. -/
theorem sqrtTwo_partQuot_succ (n : ℕ) : partQuot (rootVal 2 2) (n + 1) = 2 := by
  rw [partQuot_def, sqrtTwo_stream_succ n]
  simp

private theorem sqrtTwo_convergent_zero : (rootVal 2 2).convergent 0 = 1 := by
  obtain ⟨_, _, hfl1, _, _, _⟩ := sqrtTwo_floor_fract
  rw [Real.convergent_zero, hfl1, Int.cast_one]

private theorem sqrtTwo_convergent_one : (rootVal 2 2).convergent 1 = 3 / 2 := by
  obtain ⟨_, _, hfl1, hfr1, hfl2, hinv⟩ := sqrtTwo_floor_fract
  rw [Real.convergent_succ, hfl1, hfr1, hinv, Real.convergent_zero, hfl2]
  norm_num

/-- Initial convergent denominator `q₀ = 1` for `√2`. -/
theorem sqrtTwo_convDen_zero : convDen (rootVal 2 2) 0 = 1 := by
  rw [convDen_def, sqrtTwo_convergent_zero]; norm_num

/-- First convergent denominator `q₁ = 2` for `√2`. -/
theorem sqrtTwo_convDen_one : convDen (rootVal 2 2) 1 = 2 := by
  rw [convDen_def, sqrtTwo_convergent_one]; norm_num

/-- Initial convergent numerator `p₀ = 1` for `√2`. -/
theorem sqrtTwo_convNum_zero : convNum (rootVal 2 2) 0 = 1 := by
  rw [convNum_def, sqrtTwo_convergent_zero]; norm_num

/-- First convergent numerator `p₁ = 3` for `√2`. -/
theorem sqrtTwo_convNum_one : convNum (rootVal 2 2) 1 = 3 := by
  rw [convNum_def, sqrtTwo_convergent_one]; norm_num

/-- Pell recurrence `qₙ₊₂ = 2 qₙ₊₁ + qₙ` for the convergent denominators of `√2`. -/
theorem sqrtTwo_convDen_add_two (n : ℕ) :
    convDen (rootVal 2 2) (n + 2) =
      2 * convDen (rootVal 2 2) (n + 1) + convDen (rootVal 2 2) n := by
  have hrec := convDen_succ_eq_partQuot_mul_add sqrtTwo_irrational (n + 1)
  rwa [sqrtTwo_partQuot_succ (n + 1), prevConvDen_succ] at hrec

/-- Two-step denominator recurrence `qₙ₊₂ = 5 qₙ + 2 qₙ₋₁` for `n ≥ 1` of `√2`. -/
theorem sqrtTwo_convDen_add_two_alt {n : ℕ} (hn : 1 ≤ n) :
    convDen (rootVal 2 2) (n + 2) =
      5 * convDen (rootVal 2 2) n + 2 * convDen (rootVal 2 2) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sqrtTwo_convDen_add_two (m + 1), sqrtTwo_convDen_add_two m]
  simp only [Nat.add_sub_cancel]
  ring

/-- Pell recurrence `pₙ₊₂ = 2 pₙ₊₁ + pₙ` for the convergent numerators of `√2`. -/
theorem sqrtTwo_convNum_add_two (n : ℕ) :
    convNum (rootVal 2 2) (n + 2) =
      2 * convNum (rootVal 2 2) (n + 1) + convNum (rootVal 2 2) n := by
  have hifp : IntFractPair.stream (rootVal 2 2) (n + 2) = some ⟨2, rootVal 2 2 - 1⟩ :=
    sqrtTwo_stream_succ (n + 1)
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hifp
  have hr := nums_recurrence (g := GenContFract.of (rootVal 2 2)) hs rfl rfl
  dsimp only at hr
  rw [← Real.num_convergent, ← Real.num_convergent, ← Real.num_convergent,
    ← convNum_def, ← convNum_def, ← convNum_def, one_mul] at hr
  exact_mod_cast hr

/-- For every odd `n`, the convergent denominator `qₙ` of `√2` is even. -/
theorem sqrtTwo_convDen_even_of_odd {n : ℕ} (hn : Odd n) :
    Even (convDen (rootVal 2 2) n) := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => rw [mul_zero, zero_add, sqrtTwo_convDen_one]; exact even_two
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, sqrtTwo_convDen_add_two]
    exact Even.add (even_two_mul _) ih

/-- Every convergent numerator `pₙ` of `√2` is odd. -/
theorem sqrtTwo_convNum_odd_all (n : ℕ) : Odd (convNum (rootVal 2 2) n).natAbs := by
  have hpair : ∀ k : ℕ,
      Odd (convNum (rootVal 2 2) k).natAbs ∧
        Odd (convNum (rootVal 2 2) (k + 1)).natAbs := by
    intro k
    induction k with
    | zero => rw [sqrtTwo_convNum_zero, sqrtTwo_convNum_one]; decide
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hpos : ∀ j, 0 ≤ convNum (rootVal 2 2) j := fun j ↦ by
        have := one_le_convNum_of_one_le (one_le_rootVal (s := 2) (k := 2) (by omega)) j
        omega
      have hrec : (convNum (rootVal 2 2) (m + 2)).natAbs =
          2 * (convNum (rootVal 2 2) (m + 1)).natAbs + (convNum (rootVal 2 2) m).natAbs := by
        rw [← Int.ofNat_inj]; push_cast
        rw [abs_of_nonneg (hpos m), abs_of_nonneg (hpos (m + 1)), abs_of_nonneg (hpos (m + 2))]
        exact sqrtTwo_convNum_add_two m
      rw [hrec]
      exact Even.add_odd (even_two_mul _) ih.1
  exact (hpair n).1

private theorem sqrtTwo_conv_step (n : ℕ) :
    (convDen (rootVal 2 2) (n + 1) : ℤ) =
        convNum (rootVal 2 2) n + (convDen (rootVal 2 2) n : ℤ) ∧
      convNum (rootVal 2 2) (n + 1) =
        2 * (convDen (rootVal 2 2) n : ℤ) + convNum (rootVal 2 2) n := by
  induction n with
  | zero =>
    rw [sqrtTwo_convDen_one, sqrtTwo_convDen_zero, sqrtTwo_convNum_one, sqrtTwo_convNum_zero]
    norm_num
  | succ k ih =>
    have hq : (convDen (rootVal 2 2) (k + 2) : ℤ) =
        2 * (convDen (rootVal 2 2) (k + 1) : ℤ) + (convDen (rootVal 2 2) k : ℤ) := by
      exact_mod_cast sqrtTwo_convDen_add_two k
    have hp := sqrtTwo_convNum_add_two k
    rw [show k + 1 + 1 = k + 2 from rfl]
    omega

/-- Alternating Pell discrepancy `2 qₙ² - pₙ² = (-1)ⁿ` for all convergents of `√2`. -/
theorem sqrtTwo_discriminantTerm_eq (n : ℕ) :
    discriminantTerm 2 2 n = (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    rw [discriminantTerm_def, sqrtTwo_convDen_zero, sqrtTwo_convNum_zero]
    norm_num
  | succ k ih =>
    obtain ⟨hq, hp⟩ := sqrtTwo_conv_step k
    rw [discriminantTerm_def, hq, hp]
    rw [discriminantTerm_def] at ih
    change (2 : ℤ) * (convDen (rootVal 2 2) k : ℤ) ^ 2 - convNum (rootVal 2 2) k ^ 2 =
      (-1 : ℤ) ^ k at ih
    calc ((2 : ℕ) : ℤ) * (convNum (rootVal 2 2) k + (convDen (rootVal 2 2) k : ℤ)) ^ 2 -
          (2 * (convDen (rootVal 2 2) k : ℤ) + convNum (rootVal 2 2) k) ^ 2
        = -((2 : ℤ) * (convDen (rootVal 2 2) k : ℤ) ^ 2 -
            convNum (rootVal 2 2) k ^ 2) := by ring
      _ = -((-1 : ℤ) ^ k) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring

/-- For every odd `n`, the resulting equation of `√2` is `(1, 2 qₙ², pₙ²)` and its terms are
pairwise coprime. -/
theorem sqrtTwo_resultingTriple_coprime_of_odd {n : ℕ} (hn : Odd n) :
    resultingTriple 2 2 n =
        (1, 2 * (convDen (rootVal 2 2) n : ℤ) ^ 2, (convNum (rootVal 2 2) n) ^ 2) ∧
      ({1, 2 * convDen (rootVal 2 2) n ^ 2,
          (convNum (rootVal 2 2) n).natAbs ^ 2} : Set ℕ).Pairwise Nat.Coprime := by
  have hd : discriminantTerm 2 2 n = -1 := by
    rw [sqrtTwo_discriminantTerm_eq n, hn.neg_one_pow]
  refine ⟨?_, ?_⟩
  · rw [resultingTriple_def, ite_eq_right_iff.mpr (fun h ↦ by rw [hd] at h; omega), hd]
    norm_num
  · have h2p : Nat.Coprime 2 (convNum (rootVal 2 2) n).natAbs :=
      Nat.coprime_two_left.mpr (sqrtTwo_convNum_odd_all n)
    have hqp : Nat.Coprime (convDen (rootVal 2 2) n) (convNum (rootVal 2 2) n).natAbs :=
      (convNum_coprime_convDen (rootVal 2 2) n).symm
    have hcop : Nat.Coprime (2 * convDen (rootVal 2 2) n ^ 2)
        ((convNum (rootVal 2 2) n).natAbs ^ 2) :=
      (h2p.mul_left (hqp.pow_left 2)).pow_right 2
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_right _
    · exact (hab rfl).elim
    · exact hcop
    · exact Nat.coprime_one_right _
    · exact hcop.symm
    · exact (hab rfl).elim

private theorem sqrtTwo_odd_real_bounds {n : ℕ} (hn : Odd n) :
    discriminantTerm 2 2 n = -1 ∧ (2 : ℝ) ≤ convDen (rootVal 2 2) n ∧
      (convDen (rootVal 2 2) n : ℝ) < convNum (rootVal 2 2) n ∧
      (convNum (rootVal 2 2) n : ℝ) ^ 2 = 2 * (convDen (rootVal 2 2) n : ℝ) ^ 2 + 1 ∧
      ((convNum (rootVal 2 2) n).natAbs : ℝ) = convNum (rootVal 2 2) n := by
  have h1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hq2 : 2 ≤ convDen (rootVal 2 2) n :=
    calc 2 = convDen (rootVal 2 2) 1 := sqrtTwo_convDen_one.symm
      _ ≤ convDen (rootVal 2 2) n := by
          rw [convDen_def, convDen_def]; exact Real.monotone_den_convergent (rootVal 2 2) h1
  have hd : discriminantTerm 2 2 n = -1 := by
    rw [sqrtTwo_discriminantTerm_eq n, hn.neg_one_pow]
  have hd' := hd
  rw [discriminantTerm_def] at hd'
  have hsqZ : convNum (rootVal 2 2) n ^ 2 = 2 * (convDen (rootVal 2 2) n : ℤ) ^ 2 + 1 := by omega
  have hp_pos : 0 ≤ convNum (rootVal 2 2) n := by
    have := one_le_convNum_of_one_le (one_le_rootVal (s := 2) (k := 2) (by omega)) n
    omega
  have hp_abs : ((convNum (rootVal 2 2) n).natAbs : ℝ) = convNum (rootVal 2 2) n := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp_pos]
  have hq_pos_Z : (0 : ℤ) < convDen (rootVal 2 2) n := by
    exact_mod_cast convDen_pos (rootVal 2 2) n
  have hZ : (convDen (rootVal 2 2) n : ℤ) < convNum (rootVal 2 2) n := by nlinarith
  exact ⟨hd, by exact_mod_cast hq2, by exact_mod_cast hZ, by exact_mod_cast hsqZ, hp_abs⟩

/-- For every odd `n`, the third quality of `√2` strictly exceeds the second quality. -/
theorem sqrtTwo_secondQuality_lt_thirdQuality_of_odd {n : ℕ} (hn : Odd n) :
    secondQuality 2 2 n < thirdQualitySqrtTwo n := by
  obtain ⟨hd, hqR, hqp, _, hp_abs⟩ := sqrtTwo_odd_real_bounds hn
  have hsum : (resultingSum 2 2 n : ℝ) = (convNum (rootVal 2 2) n : ℝ) ^ 2 := by
    rw [resultingSum_def, ite_eq_right_iff.mpr (fun h ↦ by rw [hd] at h; omega)]
    push_cast
    rw [hp_abs]
  have hprod : (resultingBaseProd 2 2 n : ℝ) =
      2 * ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ)) := by
    rw [resultingBaseProd_def, hd]; push_cast; rw [hp_abs]; norm_num; ring
  have hlog_num_pos : 0 < Real.log ((convNum (rootVal 2 2) n : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hlog_pq_pos :
      0 < Real.log ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog_lt :
      Real.log ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ)) <
        Real.log (2 * ((convNum (rootVal 2 2) n : ℝ) * (convDen (rootVal 2 2) n : ℝ))) :=
    Real.log_lt_log (by nlinarith) (by nlinarith)
  rw [secondQuality_def, thirdQualitySqrtTwo_def, hsum, hprod]
  exact div_lt_div_of_pos_left hlog_num_pos hlog_pq_pos hlog_lt

/-- Paper representation `2 / (2 + ln(qₙ / pₙ) / ln(pₙ))` of the third quality for odd `n`. -/
theorem sqrtTwo_thirdQuality_eq_paper_form {n : ℕ} (hn : Odd n) :
    thirdQualitySqrtTwo n =
      2 / (2 + Real.log ((convDen (rootVal 2 2) n : ℝ) / (convNum (rootVal 2 2) n : ℝ)) /
        Real.log (convNum (rootVal 2 2) n : ℝ)) := by
  obtain ⟨_, hqR, hqp, _, _⟩ := sqrtTwo_odd_real_bounds hn
  have hq_pos : (0 : ℝ) < convDen (rootVal 2 2) n := by linarith
  have hp_pos : (0 : ℝ) < convNum (rootVal 2 2) n := by linarith
  have hlogp_pos : 0 < Real.log (convNum (rootVal 2 2) n : ℝ) := Real.log_pos (by linarith)
  have hlogq_pos : 0 < Real.log (convDen (rootVal 2 2) n : ℝ) := Real.log_pos (by linarith)
  rw [thirdQualitySqrtTwo_def, Real.log_pow, Real.log_mul hp_pos.ne' hq_pos.ne',
    Real.log_div hq_pos.ne' hp_pos.ne']
  push_cast
  calc 2 * Real.log (convNum (rootVal 2 2) n : ℝ) /
        (Real.log (convNum (rootVal 2 2) n : ℝ) + Real.log (convDen (rootVal 2 2) n : ℝ))
      = 2 / ((Real.log (convNum (rootVal 2 2) n : ℝ) + Real.log (convDen (rootVal 2 2) n : ℝ)) /
          Real.log (convNum (rootVal 2 2) n : ℝ)) := by
          rw [div_div_eq_mul_div, mul_comm 2 (Real.log (convNum (rootVal 2 2) n : ℝ))]
    _ = 2 / (2 + (Real.log (convDen (rootVal 2 2) n : ℝ) -
          Real.log (convNum (rootVal 2 2) n : ℝ)) / Real.log (convNum (rootVal 2 2) n : ℝ)) := by
          congr 1; field_simp [hlogp_pos.ne']; ring

private theorem sqrtTwo_thirdQuality_eq_sub_form {n : ℕ} (hn : Odd n) :
    thirdQualitySqrtTwo n =
      2 / (2 - Real.log ((convNum (rootVal 2 2) n : ℝ) / (convDen (rootVal 2 2) n : ℝ)) /
        Real.log (convNum (rootVal 2 2) n : ℝ)) := by
  rw [sqrtTwo_thirdQuality_eq_paper_form hn,
    show (convDen (rootVal 2 2) n : ℝ) / (convNum (rootVal 2 2) n : ℝ) =
      ((convNum (rootVal 2 2) n : ℝ) / (convDen (rootVal 2 2) n : ℝ))⁻¹ from (inv_div _ _).symm,
    Real.log_inv]
  ring

/-- The third quality of `√2` is strictly decreasing along odd indices `2m + 1`. -/
theorem sqrtTwo_thirdQuality_strictAnti_odd :
    StrictAnti (fun m : ℕ ↦ thirdQualitySqrtTwo (2 * m + 1)) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  let n : ℕ := 2 * m + 1
  let n' : ℕ := 2 * (m + 1) + 1
  have hn : Odd n := ⟨m, rfl⟩
  have hn' : Odd n' := ⟨m + 1, rfl⟩
  have hn'_eq : n' = n + 2 := by omega
  obtain ⟨_, hqR2, hqpR, hsq, _⟩ := sqrtTwo_odd_real_bounds hn
  obtain ⟨_, hq'R2, hq'p'R, hsq', _⟩ := sqrtTwo_odd_real_bounds hn'
  have hqq' : (convDen (rootVal 2 2) n : ℝ) < convDen (rootVal 2 2) n' := by
    have hq_rec : (convDen (rootVal 2 2) (n + 2) : ℝ) =
        2 * (convDen (rootVal 2 2) (n + 1) : ℝ) + (convDen (rootVal 2 2) n : ℝ) := by
      exact_mod_cast sqrtTwo_convDen_add_two n
    have hq1_pos : (0 : ℝ) < convDen (rootVal 2 2) (n + 1) := by
      exact_mod_cast convDen_pos (rootVal 2 2) (n + 1)
    rw [hn'_eq, hq_rec]; linarith
  have hpp' : (convNum (rootVal 2 2) n : ℝ) < convNum (rootVal 2 2) n' := by
    have hp_rec : (convNum (rootVal 2 2) (n + 2) : ℝ) =
        2 * (convNum (rootVal 2 2) (n + 1) : ℝ) + (convNum (rootVal 2 2) n : ℝ) := by
      exact_mod_cast sqrtTwo_convNum_add_two n
    have hp1_pos : (0 : ℝ) < convNum (rootVal 2 2) (n + 1) := by
      exact_mod_cast convNum_pos_of_one_le (one_le_rootVal (s := 2) (k := 2) (by omega)) (n + 1)
    rw [hn'_eq, hp_rec]; linarith
  let q : ℝ := (convDen (rootVal 2 2) n : ℝ)
  let p : ℝ := (convNum (rootVal 2 2) n : ℝ)
  let q' : ℝ := (convDen (rootVal 2 2) n' : ℝ)
  let p' : ℝ := (convNum (rootVal 2 2) n' : ℝ)
  have hq_pos : 0 < q := by linarith
  have hq'_pos : 0 < q' := by linarith
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by linarith
  have hcross_sq : (p' * q) ^ 2 < (p * q') ^ 2 := by
    have hq_sq : q ^ 2 < q' ^ 2 := by nlinarith
    calc (p' * q) ^ 2 = (2 * q' ^ 2 + 1) * q ^ 2 := by rw [mul_pow, hsq']
      _ < (2 * q ^ 2 + 1) * q' ^ 2 := by linarith
      _ = (p * q') ^ 2 := by rw [mul_pow, hsq]
  have hcross : p' * q < p * q' := by
    nlinarith [mul_pos hp'_pos hq_pos, mul_pos hp_pos hq'_pos]
  have hratio_lt : p' / q' < p / q := (div_lt_div_iff₀ hq'_pos hq_pos).mpr hcross
  have hlog_ratio_pos : 0 < Real.log (p / q) := Real.log_pos ((one_lt_div hq_pos).mpr hqpR)
  have hlog_ratio_lt : Real.log (p' / q') < Real.log (p / q) :=
    Real.log_lt_log (div_pos hp'_pos hq'_pos) hratio_lt
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogp'_pos : 0 < Real.log p' := Real.log_pos (by linarith)
  have hlogp_lt : Real.log p < Real.log p' := Real.log_lt_log hp_pos hpp'
  have hquot_lt : Real.log (p' / q') / Real.log p' < Real.log (p / q) / Real.log p :=
    (div_lt_div_of_pos_right hlog_ratio_lt hlogp'_pos).trans
      (div_lt_div_of_pos_left hlog_ratio_pos hlogp_pos hlogp_lt)
  have hlog_quot_lt_one : Real.log (p / q) / Real.log p < 1 :=
    (div_lt_one hlogp_pos).mpr
      (Real.log_lt_log (div_pos hp_pos hq_pos) (div_lt_self hp_pos (by linarith)))
  rw [sqrtTwo_thirdQuality_eq_sub_form hn', sqrtTwo_thirdQuality_eq_sub_form hn]
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

/-- The third quality of `√2` along odd convergents converges to `1`. -/
theorem sqrtTwo_thirdQuality_tendsto_one :
    Tendsto (fun m : ℕ ↦ thirdQualitySqrtTwo (2 * m + 1)) atTop (nhds 1) := by
  let p : ℕ → ℝ := fun m ↦ (convNum (rootVal 2 2) (2 * m + 1) : ℝ)
  let q : ℕ → ℝ := fun m ↦ (convDen (rootVal 2 2) (2 * m + 1) : ℝ)
  have hq_top : Tendsto q atTop atTop := by
    have hidx : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 1 by omega) tendsto_id
    have hden : Tendsto (fun m ↦ convDen (rootVal 2 2) (2 * m + 1)) atTop atTop := by
      simpa only [Function.comp_def, convDen_def] using
        (Real.tendsto_den_convergent sqrtTwo_irrational).comp hidx
    simpa only [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp hden
  have hp_top : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) hq_top
    change (convDen (rootVal 2 2) (2 * m + 1) : ℝ) ≤ convNum (rootVal 2 2) (2 * m + 1)
    exact_mod_cast convDen_le_convNum_of_one_le sqrtTwo_irrational
      (one_lt_rootVal (by omega) (by omega)).le (2 * m + 1)
  have hlogp_top : Tendsto (fun m ↦ Real.log (p m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_top
  have hratio_zero :
      Tendsto (fun m ↦ Real.log (q m / p m) / Real.log (p m)) atTop (nhds 0) := by
    have hneg : Tendsto (fun m ↦ -Real.log 2 / Real.log (p m)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogp_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds ?_ ?_
    · filter_upwards [hp_top.eventually_gt_atTop (1 : ℝ)] with m hm1
      obtain ⟨_, hqR2, _, hsq, _⟩ := sqrtTwo_odd_real_bounds ⟨m, rfl⟩
      have hp_pos : 0 < p m := lt_trans zero_lt_one hm1
      have h12 : 1 / 2 ≤ q m / p m := by
        rw [div_le_div_iff₀ (by norm_num) hp_pos]
        change (2 : ℝ) ≤ q m at hqR2
        change p m ^ 2 = 2 * q m ^ 2 + 1 at hsq
        nlinarith
      have hlog_ge : -Real.log 2 ≤ Real.log (q m / p m) := by
        rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        exact Real.log_le_log (by norm_num) h12
      exact div_le_div_of_nonneg_right hlog_ge (Real.log_pos hm1).le
    · filter_upwards [hp_top.eventually_gt_atTop (1 : ℝ)] with m hm1
      obtain ⟨_, hqR2, hqpR, _, _⟩ := sqrtTwo_odd_real_bounds ⟨m, rfl⟩
      change (2 : ℝ) ≤ q m at hqR2
      change q m < p m at hqpR
      have hp_pos : 0 < p m := lt_trans zero_lt_one hm1
      have hlog_le : Real.log (q m / p m) ≤ 0 :=
        Real.log_nonpos (div_pos (by linarith) hp_pos).le ((div_le_one hp_pos).mpr hqpR.le)
      exact div_nonpos_of_nonpos_of_nonneg hlog_le (Real.log_pos hm1).le
  have hden : Tendsto (fun m ↦ 2 + Real.log (q m / p m) / Real.log (p m)) atTop (nhds 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hratio_zero
  have hdiv : Tendsto (fun m ↦ (2 : ℝ) / (2 + Real.log (q m / p m) / Real.log (p m)))
      atTop (nhds ((2 : ℝ) / 2)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num)
  rw [div_self (by norm_num)] at hdiv
  exact hdiv.congr fun m ↦ (sqrtTwo_thirdQuality_eq_paper_form ⟨m, rfl⟩).symm

/-- Every odd-index third quality of `√2` is at most the `n = 1` maximum. -/
theorem sqrtTwo_thirdQuality_le_max (m : ℕ) :
    thirdQualitySqrtTwo (2 * m + 1) ≤ thirdQualitySqrtTwo 1 := by
  simpa using sqrtTwo_thirdQuality_strictAnti_odd.antitone (Nat.zero_le m)

/-- The maximum third quality at `n = 1` (`1 + 8 = 9`) equals `ln 9 / ln 6` and lies strictly
between `1.226` and `1.227`. -/
theorem sqrtTwo_thirdQuality_one_bounds :
    thirdQualitySqrtTwo 1 = Real.log 9 / Real.log 6 ∧
      (1.226 : ℝ) < thirdQualitySqrtTwo 1 ∧ thirdQualitySqrtTwo 1 < 1.227 := by
  have hval : thirdQualitySqrtTwo 1 = Real.log 9 / Real.log 6 := by
    rw [thirdQualitySqrtTwo_def, sqrtTwo_convNum_one, sqrtTwo_convDen_one]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hpow1 : 84 * Real.log 2 < 53 * Real.log 3 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 84 < 3 ^ 53)
  have hpow2 : 29 * Real.log 3 < 46 * Real.log 2 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 29 < 2 ^ 46)
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, lt_div_iff₀ hlog6_pos, hlog6, hlog9]; linarith
  · rw [hval, div_lt_iff₀ hlog6_pos, hlog6, hlog9]; linarith

end Papers.arxiv_2208_14354

end
