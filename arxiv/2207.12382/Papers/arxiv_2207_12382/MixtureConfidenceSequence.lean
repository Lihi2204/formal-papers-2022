module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2207_12382.LogLowerBound
public import Papers.arxiv_2207_12382.MixturePortfolio
public import Papers.arxiv_2207_12382.TwoHorseBlueprint

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Log-Convex Mixture-Portfolio Confidence Sequences and Sample-Mean Bounds

This module formalizes the deterministic sample-mean wealth cap and the log-convex `π`-mixture
confidence sequences for bounded `[0, 1]`-valued random processes under standard Lean axioms:

- **Deterministic sample-mean wealth cap**: critical-point evaluation
  `constBettorWealth_self_sampleMean` and vanishing derivative
  `hasDerivAt_constBettorWealth_sampleMean_eq_zero` using `ProbabilityTheory.sampleMean`, and
  uniform interior cap `constBettorWealth_sampleMean_le`.
- **Log-convex `π`-mixture confidence sequences**: normalized wealth `upNormalizedWealth`,
  log-convexity `isLogConvexOn_upNormalizedWealth`, running-intersection confidence set
  `upConfidenceSet` with endpoints `upLower` and `upUpper`, open-interval characterization
  `upConfidenceSet_eq_Ioo`, sample-mean cap `upNormalizedWealth_sampleMean_le_one`,
  single-round inclusion `sampleMean_mem_upSingleStepSet` and
  `ae_sampleMean_mem_upSingleStepSet`, and time-uniform maximal and coverage bounds
  `upNormalizedWealth_iSup_ge_le`, `upNormalizedWealth_exists_ge_le`, and `up_interval_coverage`.
- **Boundary and running-intersection counterexamples**: `not_exists_Ioo_closed_upConfidenceSet`,
  `bernoulli_sampleMean_mem_upConfidenceSet_prob_ne_one`, and
  `not_upNormalizedWealth_sampleMean_lt_one_at_delta_one`.

## Main declarations

- `Papers.arxiv_2207_12382.sampleMean_mem_Icc`,
  `Papers.arxiv_2207_12382.constBettorWealth_self_sampleMean`,
  `Papers.arxiv_2207_12382.hasDerivAt_constBettorWealth_sampleMean_eq_zero`,
  `Papers.arxiv_2207_12382.constBettorWealth_sampleMean_le`
- `Papers.arxiv_2207_12382.upNormalizedWealth`,
  `Papers.arxiv_2207_12382.isLogConvexOn_upNormalizedWealth`,
  `Papers.arxiv_2207_12382.upConfidenceSet`, `Papers.arxiv_2207_12382.upLower`,
  `Papers.arxiv_2207_12382.upUpper`, `Papers.arxiv_2207_12382.upConfidenceSet_eq_Ioo`,
  `Papers.arxiv_2207_12382.upNormalizedWealth_sampleMean_le_one`,
  `Papers.arxiv_2207_12382.sampleMean_mem_upSingleStepSet`,
  `Papers.arxiv_2207_12382.upNormalizedWealth_iSup_ge_le`,
  `Papers.arxiv_2207_12382.upNormalizedWealth_exists_ge_le`,
  `Papers.arxiv_2207_12382.up_interval_coverage`,
  `Papers.arxiv_2207_12382.ae_sampleMean_mem_upSingleStepSet`
- `Papers.arxiv_2207_12382.not_exists_Ioo_closed_upConfidenceSet`,
  `Papers.arxiv_2207_12382.bernoulli_sampleMean_mem_upConfidenceSet_prob_ne_one`,
  `Papers.arxiv_2207_12382.not_upNormalizedWealth_sampleMean_lt_one_at_delta_one`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex` and `appendix.tex`):

- `\label{lem:small_wealth}` (`main_text.tex:727–735`, `appendix.tex:166–185`):
  `constBettorWealth_self_sampleMean`, `hasDerivAt_constBettorWealth_sampleMean_eq_zero`,
  `constBettorWealth_sampleMean_le`.
- `\label{thm:up_interval}` (`main_text.tex:687–721`):
  `upNormalizedWealth`, `isLogConvexOn_upNormalizedWealth`, `upConfidenceSet`, `upLower`,
  `upUpper`, `upConfidenceSet_eq_Ioo`, `upNormalizedWealth_sampleMean_le_one`,
  `sampleMean_mem_upSingleStepSet`, `upNormalizedWealth_iSup_ge_le`,
  `upNormalizedWealth_exists_ge_le`, `up_interval_coverage`,
  `ae_sampleMean_mem_upSingleStepSet`.

## Formalization Notes

- In `arXiv:2207.12382` (`main_text.tex:727–735`), inverse-mean odds
  `1 / μ̂_t` and `1 / (1 - μ̂_t)` require `μ̂_t ∈ (0, 1)`; `constBettorWealth_sampleMean_le`
  explicitly guards `ProbabilityTheory.sampleMean c ∈ Set.Ioo 0 1`.
- In `arXiv:2207.12382` (`main_text.tex:706–707`, `\label{thm:up_interval}`(b)), defining the
  confidence set over `m ∈ [0, 1]` instead of `(0, 1)` includes boundary points via continuous
  extension (`1 / (2 * (1 - m))` at `t = 1, y = ![0]` under `Beta(1, 1)` has limit `1 / 2 < 2`
  at `m = 0`), preventing equality with an open interval `(l, u)`; refuted via right-hand limit
  extension in `Papers.arxiv_2207_12382.not_exists_Ioo_closed_upConfidenceSet` and stated over
  `Set.Ioo 0 1` in `Papers.arxiv_2207_12382.upConfidenceSet_eq_Ioo`.
- In `arXiv:2207.12382` (`main_text.tex:713, 719`, `\label{thm:up_interval}`(c)), claiming almost
  sure membership of the current empirical mean `μ̂_t` in the running intersection `C̃_t^π` (which
  imposes constraints at earlier horizons `1 ≤ i < t`) and allowing `δ = 1` fails: refuted on
  i.i.d. `Bernoulli(1 / 2)` trials at `t = 10, δ = 1 / 2` in
  `Papers.arxiv_2207_12382.bernoulli_sampleMean_mem_upConfidenceSet_prob_ne_one` and at
  `δ = 1` in `Papers.arxiv_2207_12382.not_upNormalizedWealth_sampleMean_lt_one_at_delta_one`,
  and proved for the single-round sublevel set at `δ ∈ (0, 1)` in
  `Papers.arxiv_2207_12382.ae_sampleMean_mem_upSingleStepSet`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function MeasureTheory ProbabilityTheory Set Convexity
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-! ### Deterministic sample-mean wealth cap -/

/-- For `1 ≤ t` and `y i ∈ [0, 1]`, `ProbabilityTheory.sampleMean y ∈ Set.Icc 0 1`. -/
theorem sampleMean_mem_Icc {t : ℕ} (ht : 1 ≤ t) {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) : sampleMean y ∈ Set.Icc 0 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sampleMean_apply, Fintype.card_fin]
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hy i).1) ht_pos.le,
    (div_le_one ht_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (hy i).2).trans_eq (by simp))⟩

/-- At `b = sampleMean c ∈ (0, 1)` under inverse-mean odds
`(1 / sampleMean c, 1 / (1 - sampleMean c))`, `constBettorWealth` equals `w₀`. -/
theorem constBettorWealth_self_sampleMean (w₀ : ℝ) {t : ℕ} {c : Fin t → ℝ}
    (hμ : sampleMean c ∈ Set.Ioo 0 1) :
    constBettorWealth w₀ (sampleMean c) (1 / sampleMean c) (1 / (1 - sampleMean c)) c = w₀ := by
  rw [constBettorWealth_def]
  have h1 : ∏ i : Fin t, ((1 / sampleMean c) * c i * sampleMean c +
      (1 / (1 - sampleMean c)) * (1 - c i) * (1 - sampleMean c)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [mul_assoc, mul_comm (c i), ← mul_assoc, one_div_mul_cancel hμ.1.ne',
        mul_assoc, mul_comm (1 - c i), ← mul_assoc, one_div_mul_cancel (sub_pos.mpr hμ.2).ne',
        one_mul, one_mul]
      ring
  rw [h1, mul_one]

private lemma hasDerivAt_finset_prod_eq_one {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {g' : ι → ℝ} {x : ℝ} (hg1 : ∀ i ∈ s, g i x = 1) (hgd : ∀ i ∈ s, HasDerivAt (g i) (g' i) x) :
    HasDerivAt (fun b ↦ ∏ i ∈ s, g i b) (∑ i ∈ s, g' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert i s his ih =>
    have hprod1 := Finset.prod_eq_one fun j hj ↦ hg1 j (Finset.mem_insert_of_mem hj)
    have hmul := (hgd i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj ↦ hg1 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hgd j (Finset.mem_insert_of_mem hj)))
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      by simp only [Pi.mul_apply, Finset.prod_insert his])).congr_deriv ?_
    rw [hprod1, hg1 i (Finset.mem_insert_self i s), Finset.sum_insert his]; ring

/-- Vanishing derivative of `constBettorWealth` with respect to `b` at
`b = sampleMean c ∈ (0, 1)`. -/
theorem hasDerivAt_constBettorWealth_sampleMean_eq_zero (w₀ : ℝ) {t : ℕ} {c : Fin t → ℝ}
    (hμ : sampleMean c ∈ Set.Ioo 0 1) :
    HasDerivAt (fun b ↦ constBettorWealth w₀ b (1 / sampleMean c)
      (1 / (1 - sampleMean c)) c) 0 (sampleMean c) := by
  set μ := sampleMean c
  have hμ0 : μ ≠ 0 := hμ.1.ne'; have hμ1 : 1 - μ ≠ 0 := (sub_pos.mpr hμ.2).ne'
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    by_contra hle
    obtain rfl : t = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg t)
    exact hμ0 (sampleMean_of_isEmpty c)
  simp_rw [constBettorWealth_def]
  refine ((hasDerivAt_finset_prod_eq_one (Finset.univ : Finset (Fin t))
    (g := fun i b ↦ (1 / μ) * c i * b + (1 / (1 - μ)) * (1 - c i) * (1 - b))
    (g' := fun i ↦ (1 / μ) * c i - (1 / (1 - μ)) * (1 - c i))
    (fun i _ ↦ by field_simp [hμ0, hμ1]; ring)
    (fun i _ ↦ (((hasDerivAt_id μ).const_mul ((1 / μ) * c i)).add
      (((hasDerivAt_const μ (1 : ℝ)).fun_sub (hasDerivAt_id μ)).const_mul
        ((1 / (1 - μ)) * (1 - c i)))).congr_deriv (by ring))).const_mul w₀).congr_deriv ?_
  have hsum_c : ∑ i : Fin t, c i = (t : ℝ) * μ := by
    dsimp only [μ]; rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ ht_pos.ne']
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsum_c]; field_simp [hμ0, hμ1]; ring

/-- **Deterministic sample-mean wealth cap**: for `c : Fin t → ℝ` in `[0, 1]^t` with
`sampleMean c ∈ Set.Ioo 0 1`, `b ∈ [0, 1]`, and `0 ≤ w₀`, constant-bettor wealth at
inverse-sample-mean odds never exceeds `w₀`. -/
theorem constBettorWealth_sampleMean_le {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hμ : sampleMean c ∈ Set.Ioo 0 1)
    {b w₀ : ℝ} (hb : b ∈ Set.Icc 0 1) (hw₀ : 0 ≤ w₀) :
    constBettorWealth w₀ b (1 / sampleMean c) (1 / (1 - sampleMean c)) c ≤ w₀ := by
  set μ := sampleMean c
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    by_contra hle
    obtain rfl : t = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg t)
    exact hμ.1.ne' (sampleMean_of_isEmpty c)
  rw [constBettorWealth_def]; refine mul_le_of_le_one_right hw₀ ?_
  have hgain (i : Fin t) : (1 / μ) * c i * b + (1 / (1 - μ)) * (1 - c i) * (1 - b) =
      1 + scaledBet b μ * (c i - μ) := by
    linear_combination twoHorse_gain_eq_one_add_scaledBet_mul hμ (c i) b
  have ha_nn (i : Fin t) : 0 ≤ 1 + scaledBet b μ * (c i - μ) := hgain i ▸
    add_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.1.le) (hc i).1) hb.1)
      (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hμ.2).le)
        (sub_nonneg.mpr (hc i).2)) (sub_nonneg.mpr hb.2))
  simp_rw [hgain]
  refine (Finset.prod_le_prod₀ (g := fun i ↦ Real.exp (scaledBet b μ * (c i - μ)))
      (fun i _ ↦ ha_nn i)
      fun i _ ↦ by linarith [Real.add_one_le_exp (scaledBet b μ * (c i - μ))]).trans ?_
  have hsum_c : ∑ i : Fin t, c i = (t : ℝ) * μ := by
    dsimp only [μ]; rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ ht_pos.ne']
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_c, sub_self, mul_zero, Real.exp_zero]

/-! ### Log-convex `π`-mixture confidence sequences and counterexamples -/

/-- Normalized `π`-mixture wealth
`∑_{k=0}^t priorBetaMoment π t k * seqKStat y k / (m^k * (1 - m)^{t - k})` at candidate mean `m`. -/
noncomputable def upNormalizedWealth (π : Measure ℝ) (m : ℝ) {t : ℕ} (y : Fin t → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), priorBetaMoment π t k * seqKStat y k / (m ^ k * (1 - m) ^ (t - k))
theorem upNormalizedWealth_def (π : Measure ℝ) (m : ℝ) {t : ℕ} (y : Fin t → ℝ) :
    upNormalizedWealth π m y = ∑ k ∈ Finset.range (t + 1),
      priorBetaMoment π t k * seqKStat y k / (m ^ k * (1 - m) ^ (t - k)) := by rfl
@[simp, grind =]
theorem upNormalizedWealth_zero (π : Measure ℝ) [IsProbabilityMeasure π] (m : ℝ)
    (y : Fin 0 → ℝ) : upNormalizedWealth π m y = 1 := by simp [upNormalizedWealth_def]

/-- Bridge between `upNormalizedWealth` and `mixturePortfolioWealth` at `(1 / m, 1 / (1 - m))`. -/
theorem upNormalizedWealth_eq_mixturePortfolioWealth_div (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) {w₀ : ℝ} (hw₀ : w₀ ≠ 0)
    (m : ℝ) {t : ℕ} (y : Fin t → ℝ) :
    upNormalizedWealth π m y = mixturePortfolioWealth π w₀ (1 / m) (1 / (1 - m)) y / w₀ := by
  rw [mixturePortfolioWealth_eq_sum π hπ, mul_div_cancel_left₀ _ hw₀, upNormalizedWealth_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow, one_div_pow]; ring

/-- Integral representation of `upNormalizedWealth` via `constBettorWealth 1`. -/
theorem upNormalizedWealth_eq_integral_constBettorWealth (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) {t : ℕ} (y : Fin t → ℝ) :
    upNormalizedWealth π m y = ∫ b, constBettorWealth 1 b (1 / m) (1 / (1 - m)) y ∂π := by
  rw [upNormalizedWealth_eq_mixturePortfolioWealth_div π hπ one_ne_zero m,
    mixturePortfolioWealth_def, div_one]

/-- Pathwise identity linking `twoHorseWealthProcess (upCausalStrategy π)` and
`upNormalizedWealth`. -/
theorem twoHorseWealthProcess_upCausalStrategy_eq {Ω : Type*} (π : Measure ℝ)
    [IsProbabilityMeasure π] (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (w₀ : ℝ) {Y : ℕ → Ω → ℝ}
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (t : ℕ) (ω : Ω) :
    twoHorseWealthProcess (upCausalStrategy π) w₀ Y m t ω =
      w₀ * upNormalizedWealth π m (fun i : Fin t ↦ Y i.val ω) := by
  rw [twoHorseWealthProcess_def, gamblingWealthProcess_def]
  have hvec : (fun i : Fin t ↦ twoHorseOddsVec (Y i.val ω) m) =
      fun i : Fin t ↦ ![(1 / m) * Y i.val ω, (1 / (1 - m)) * (1 - Y i.val ω)] := by
    ext i j; fin_cases j <;> simp [div_eq_inv_mul]
  rw [hvec, gamblingWealth_upCausalStrategy_constBettor π hπ w₀
      (one_div_nonneg.mpr hm.1.le) (one_div_nonneg.mpr (sub_pos.mpr hm.2).le)
      (fun i ↦ hY_mem i.val ω), mixturePortfolioWealth_eq_sum π hπ, upNormalizedWealth_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow, one_div_pow]; ring

/-- **Log-convexity of `m ↦ upNormalizedWealth π m y`** on `Set.Ioo 0 1` for any probability
measure `π` concentrated on `(0, 1)` and `y : Fin t → ℝ` in `[0, 1]^t`. -/
theorem isLogConvexOn_upNormalizedWealth (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    IsLogConvexOn (Set.Ioo (0 : ℝ) 1) (fun m ↦ upNormalizedWealth π m y) := by
  let w : ℕ → ℝ := fun k ↦ priorBetaMoment π t k * seqKStat y k
  let f : ℕ → ℝ → ℝ := fun k m ↦ m ^ (-(k : ℝ)) * (1 - m) ^ (-((t - k : ℕ) : ℝ))
  have hw : ∀ k ∈ Finset.range (t + 1), 0 ≤ w k := fun k _ ↦
    mul_nonneg (priorBetaMoment_pos π hπ t k).le (seqKStat_nonneg hy k)
  have hw_pos : ∃ k ∈ Finset.range (t + 1), 0 < w k := by
    by_contra hnone; push Not at hnone
    have hall0 : ∀ k ∈ Finset.range (t + 1), seqKStat y k = 0 := fun k hk ↦
      (mul_eq_zero.mp (le_antisymm (hnone k hk) (hw k hk))).resolve_left
        (priorBetaMoment_pos π hπ t k).ne'
    linarith [Finset.sum_eq_zero hall0, sum_seqKStat_eq_one y]
  have hf : ∀ k ∈ Finset.range (t + 1), IsLogConvexOn (Set.Ioo (0 : ℝ) 1) (f k) := fun k _ ↦
    isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg' (Nat.cast_nonneg k) (Nat.cast_nonneg (t - k))
  refine (IsLogConvexOn.sum hw hw_pos hf).congr fun m hm ↦ ?_
  dsimp only [w, f]; rw [upNormalizedWealth_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_neg hm.1.le, Real.rpow_neg (sub_pos.mpr hm.2).le, Real.rpow_natCast,
    Real.rpow_natCast, div_eq_mul_inv, mul_inv]

/-- Running-intersection `π`-mixture confidence set
`{m ∈ (0, 1) | ∀ i ∈ [1, t], upNormalizedWealth π m (y_{1..i}) < 1 / δ}`. -/
noncomputable def upConfidenceSet (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : Set ℝ :=
  {m ∈ Set.Ioo 0 1 | ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
    upNormalizedWealth π m (fun j : Fin i ↦ y ⟨j.val, j.isLt.trans_le hit⟩) < 1 / δ}
theorem upConfidenceSet_def (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    upConfidenceSet π t y δ = {m ∈ Set.Ioo 0 1 | ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
      upNormalizedWealth π m (fun j : Fin i ↦ y ⟨j.val, j.isLt.trans_le hit⟩) < 1 / δ} := by rfl
@[simp, grind =]
theorem mem_upConfidenceSet_iff {π : Measure ℝ} {t : ℕ} {y : Fin t → ℝ} {δ m : ℝ} :
    m ∈ upConfidenceSet π t y δ ↔ m ∈ Set.Ioo 0 1 ∧ ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
      upNormalizedWealth π m (fun j : Fin i ↦ y ⟨j.val, j.isLt.trans_le hit⟩) < 1 / δ := Iff.rfl
@[simp, grind =]
theorem upConfidenceSet_zero (π : Measure ℝ) (y : Fin 0 → ℝ) (δ : ℝ) :
    upConfidenceSet π 0 y δ = Set.Ioo 0 1 := by ext m; simp [mem_upConfidenceSet_iff]; omega

/-- Lower endpoint `sInf (upConfidenceSet π t y δ)` of the `π`-mixture confidence interval. -/
noncomputable def upLower (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : ℝ :=
  sInf (upConfidenceSet π t y δ)
theorem upLower_def (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    upLower π t y δ = sInf (upConfidenceSet π t y δ) := by rfl
/-- Upper endpoint `sSup (upConfidenceSet π t y δ)` of the `π`-mixture confidence interval. -/
noncomputable def upUpper (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : ℝ :=
  sSup (upConfidenceSet π t y δ)
theorem upUpper_def (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    upUpper π t y δ = sSup (upConfidenceSet π t y δ) := by rfl

private lemma continuousAt_upNormalizedWealth (π : Measure ℝ) {i : ℕ} (z : Fin i → ℝ)
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) : ContinuousAt (fun x ↦ upNormalizedWealth π x z) m := by
  rw [show (fun x ↦ upNormalizedWealth π x z) = fun x ↦ ∑ k ∈ Finset.range (i + 1),
      priorBetaMoment π i k * seqKStat z k / (x ^ k * (1 - x) ^ (i - k)) from
    funext fun x ↦ upNormalizedWealth_def π x z]
  have hsum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ k ∈ s, ContinuousAt (f k) m) :
      ContinuousAt (fun x ↦ ∑ k ∈ s, f k x) m := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert k s hks ih =>
      exact ((hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, Finset.sum_insert hks])
  exact hsum fun k _ ↦ ContinuousAt.div continuousAt_const
    ((continuousAt_id.pow k).mul ((continuousAt_const.fun_sub continuousAt_id).pow (i - k)))
    (mul_ne_zero (pow_ne_zero k hm.1.ne') (pow_ne_zero (i - k) (sub_pos.mpr hm.2).ne'))

private lemma isOpen_upConfidenceSet (π : Measure ℝ) (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    IsOpen (upConfidenceSet π t y δ) := by
  rw [isOpen_iff_mem_nhds]; intro m hm; rw [mem_upConfidenceSet_iff] at hm
  have hall (s : Fin (t + 1)) : {x : ℝ | 1 ≤ s.val → upNormalizedWealth π x
      (fun j : Fin s.val ↦ y ⟨j.val, j.isLt.trans_le (Nat.lt_succ_iff.mp s.isLt)⟩) < 1 / δ} ∈
      𝓝 m := by
    by_cases hs : 1 ≤ s.val
    · filter_upwards [(continuousAt_upNormalizedWealth π _ hm.1).eventually
        (gt_mem_nhds (hm.2 s.val hs (Nat.lt_succ_iff.mp s.isLt)))] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hs
  filter_upwards [Ioo_mem_nhds hm.1.1 hm.1.2, eventually_all.mpr hall] with x hxI hxall
  exact ⟨hxI, fun i hi hit ↦ hxall ⟨i, Nat.lt_succ_of_le hit⟩ hi⟩

private lemma convex_upConfidenceSet (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) (δ : ℝ) : Convex ℝ (upConfidenceSet π t y δ) := by
  intro x hx z hz a b ha hb hab; rw [mem_upConfidenceSet_iff] at hx hz ⊢
  exact ⟨(convex_Ioo 0 1) hx.1 hz.1 ha hb hab, fun i hi hit ↦
    ((isLogConvexOn_upNormalizedWealth π hπ
      (fun j : Fin i ↦ hy ⟨j.val, j.isLt.trans_le hit⟩)).convex_lt (1 / δ)
      ⟨hx.1, hx.2 i hi hit⟩ ⟨hz.1, hz.2 i hi hit⟩ ha hb hab).2⟩

/-- **Open-interval representation of `upConfidenceSet`**:
`upConfidenceSet π t y δ = Set.Ioo (upLower π t y δ) (upUpper π t y δ) ⊆ Set.Icc 0 1`. -/
theorem upConfidenceSet_eq_Ioo (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) (δ : ℝ) :
    upConfidenceSet π t y δ = Set.Ioo (upLower π t y δ) (upUpper π t y δ) ∧
      Set.Ioo (upLower π t y δ) (upUpper π t y δ) ⊆ Set.Icc 0 1 := by
  let S := upConfidenceSet π t y δ
  have hsub : S ⊆ Set.Ioo 0 1 := fun _ hm ↦ hm.1
  rw [upLower_def, upUpper_def]
  change S = Set.Ioo (sInf S) (sSup S) ∧ Set.Ioo (sInf S) (sSup S) ⊆ Set.Icc 0 1
  by_cases hne : S.Nonempty
  · have hlo : BddBelow S := ⟨0, fun x hx ↦ (hsub hx).1.le⟩
    have hhi : BddAbove S := ⟨1, fun x hx ↦ (hsub hx).2.le⟩
    refine ⟨?_, fun x hx ↦ ⟨(le_csInf hne fun z hz ↦ (hsub hz).1.le).trans hx.1.le,
      hx.2.le.trans (csSup_le hne fun z hz ↦ (hsub hz).2.le)⟩⟩
    ext x; constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_upConfidenceSet π t y δ) x hx
      have hmem (d : ℝ) (hd : |d| < ε) : x + d ∈ S :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hd)
      have hd : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
      exact ⟨(csInf_le hlo (by simpa [sub_eq_add_neg] using hmem (-(ε / 2)) (by simpa))).trans_lt
        (by linarith), (by linarith : x < x + ε / 2).trans_le (le_csSup hhi (hmem (ε / 2) hd))⟩
    · rintro ⟨hgt, hlt⟩
      obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hne hgt
      obtain ⟨b, hbS, hxb⟩ := (lt_csSup_iff hhi hne).mp hlt
      exact (convex_upConfidenceSet π hπ hy δ).ordConnected.out haS hbS ⟨hax.le, hxb.le⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Sample-mean normalized wealth bound**: `upNormalizedWealth π (sampleMean y) y ≤ 1`
whenever `y i ∈ [0, 1]` and `sampleMean y ∈ (0, 1)`. -/
theorem upNormalizedWealth_sampleMean_le_one (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) (hmean : sampleMean y ∈ Set.Ioo 0 1) :
    upNormalizedWealth π (sampleMean y) y ≤ 1 := by
  have hπ_Icc : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1 := hπ.mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩
  rw [upNormalizedWealth_eq_integral_constBettorWealth π hπ_Icc (sampleMean y)]
  have hint : Integrable (fun b : ℝ ↦
      constBettorWealth 1 b (1 / sampleMean y) (1 / (1 - sampleMean y)) y) π :=
    Integrable.of_bound
      (Continuous.aestronglyMeasurable (by simp_rw [constBettorWealth_def]; fun_prop)) 1
      (hπ_Icc.mono fun b hb ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (constBettorWealth_nonneg zero_le_one hb
          (one_div_nonneg.mpr hmean.1.le) (one_div_nonneg.mpr (sub_pos.mpr hmean.2).le) hy)]
        exact constBettorWealth_sampleMean_le hy hmean hb zero_le_one)
  exact (integral_mono_ae hint (integrable_const 1)
    (hπ_Icc.mono fun _ hb ↦ constBettorWealth_sampleMean_le hy hmean hb zero_le_one)).trans_eq
    (by simp)

/-- Deterministic single-round sublevel membership of `sampleMean y` for `δ ∈ (0, 1)` when
`sampleMean y ∈ (0, 1)`. -/
theorem sampleMean_mem_upSingleStepSet (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hmean : sampleMean y ∈ Set.Ioo 0 1) :
    sampleMean y ∈ {m ∈ Set.Ioo 0 1 | upNormalizedWealth π m y < 1 / δ} :=
  ⟨hmean, (upNormalizedWealth_sampleMean_le_one π hπ hy hmean).trans_lt
    (one_lt_one_div hδ.1 hδ.2)⟩

section StochasticUP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Time-uniform maximal inequality for `upNormalizedWealth` (`iSup` form)**: for `[0, 1]`-valued
processes with conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`, the supremum over `t ≥ 1` reaches
`1 / δ` with probability at most `δ`. -/
theorem upNormalizedWealth_iSup_ge_le [IsProbabilityMeasure P] (π : Measure ℝ)
    [IsProbabilityMeasure π] (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t : {t : ℕ // 1 ≤ t},
      ENNReal.ofReal (upNormalizedWealth π μ (fun i : Fin t ↦ Y i.val ω))} ≤ δ := by
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean
    (measurable_upCausalStrategy π) 1
  convert ville_iSup_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg (upCausalStrategy π) zero_le_one hY_mem hμ)
    (fun _ ↦ by simp) hδ.1 using 2
  ext ω; simp only [Set.mem_ofPred_eq, twoHorseWealthProcess_zero, div_one]
  simp only [twoHorseWealthProcess_upCausalStrategy_eq π (hπ.mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩) 1
    hY_mem hμ, one_mul]

/-- **Time-uniform maximal inequality for `upNormalizedWealth` (existential form)**:
`P.real {ω | ∃ t ≥ 1, 1 / δ ≤ upNormalizedWealth π μ (Y_{1..t} ω)} ≤ δ`. -/
theorem upNormalizedWealth_exists_ge_le [IsProbabilityMeasure P] (π : Measure ℝ)
    [IsProbabilityMeasure π] (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1, 1 / δ ≤ upNormalizedWealth π μ (fun i : Fin t ↦ Y i.val ω)} ≤ δ := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (upNormalizedWealth_iSup_ge_le π hπ hY_meas hY_mem hμ hY_mean hδ)
  rintro ω ⟨t, ht, hle⟩; exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup
    (fun s : {s : ℕ // 1 ≤ s} ↦
      ENNReal.ofReal (upNormalizedWealth π μ (fun i : Fin s ↦ Y i.val ω)))
    ⟨t, ht⟩)

/-- **Time-uniform confidence interval coverage**: for `[0, 1]`-valued processes with conditional
mean `μ ∈ (0, 1)` and `δ ∈ (0, 1)`, `μ` fails to lie in `(upLower, upUpper)` at some horizon
`t ≥ 1` with probability at most `δ`. -/
theorem up_interval_coverage [IsProbabilityMeasure P] (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (upLower π t (fun i : Fin t ↦ Y i.val ω) δ)
      (upUpper π t (fun i : Fin t ↦ Y i.val ω) δ)} ≤ δ := by
  refine (show {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (upLower π t (fun i : Fin t ↦ Y i.val ω) δ)
        (upUpper π t (fun i : Fin t ↦ Y i.val ω) δ)} =
      {ω | ∃ i ≥ 1, 1 / δ ≤ upNormalizedWealth π μ (fun j : Fin i ↦ Y j.val ω)} from ?_) ▸
    upNormalizedWealth_exists_ge_le π hπ hY_meas hY_mem hμ hY_mean ⟨hδ.1, hδ.2.le⟩
  ext ω; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨t, _, hnot⟩
    rw [← (upConfidenceSet_eq_Ioo π hπ (fun i ↦ hY_mem i.val ω) δ).1,
      mem_upConfidenceSet_iff] at hnot
    push Not at hnot; obtain ⟨i, hi, _, hge⟩ := hnot hμ; exact ⟨i, hi, hge⟩
  · rintro ⟨i, hi, hge⟩; refine ⟨i, hi, ?_⟩
    rw [← (upConfidenceSet_eq_Ioo π hπ (fun j ↦ hY_mem j.val ω) δ).1, mem_upConfidenceSet_iff]
    rintro ⟨_, hall⟩; linarith [hall i hi le_rfl]

/-- **Single-round almost-sure sample-mean inclusion** in
`{m ∈ (0, 1) | upNormalizedWealth π m (Y_{1..t} ω) < 1 / δ}` for `δ ∈ (0, 1)` when the sample
mean lies in `(0, 1)` almost surely. -/
theorem ae_sampleMean_mem_upSingleStepSet (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {Y : ℕ → Ω → ℝ}
    (hY_mem : ∀ s ω, Y s ω ∈ Set.Icc 0 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hmean : ∀ᵐ ω ∂P, sampleMean (fun i : Fin t ↦ Y i.val ω) ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P, sampleMean (fun i : Fin t ↦ Y i.val ω) ∈
      {m ∈ Set.Ioo 0 1 | upNormalizedWealth π m (fun i : Fin t ↦ Y i.val ω) < 1 / δ} :=
  hmean.mono fun ω hω ↦ sampleMean_mem_upSingleStepSet π hπ (fun i ↦ hY_mem i.val ω) hδ hω

end StochasticUP

private lemma upNormalizedWealth_betaMeasure_one_one_singleton (m a : ℝ) :
    upNormalizedWealth (betaMeasure 1 1) m (![a] : Fin 1 → ℝ) =
      (1 / 2) * (1 - a) / (1 - m) + (1 / 2) * a / m := by
  have hprob : IsProbabilityMeasure (betaMeasure 1 1) :=
    isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have hm0 : priorBetaMoment (betaMeasure 1 1) 1 0 = 1 / 2 := by
    rw [priorBetaMoment_def]
    simp only [Nat.sub_zero, show (fun b : ℝ ↦ b ^ 0 * (1 - b) ^ 1) = fun b ↦ 1 - b by ext; ring]
    rw [integral_sub (integrable_const 1) ((TauCeti.Probability.integrable_pow_betaMeasure
        zero_lt_one zero_lt_one 1).congr (Filter.Eventually.of_forall fun b ↦ pow_one b)),
      integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_betaMeasure zero_lt_one zero_lt_one]; norm_num
  have hm1 : priorBetaMoment (betaMeasure 1 1) 1 1 = 1 / 2 := by
    rw [priorBetaMoment_def]; simp only [Nat.sub_self, pow_zero, mul_one, pow_one,
      TauCeti.Probability.integral_id_betaMeasure zero_lt_one zero_lt_one]; norm_num
  rw [upNormalizedWealth_def, Finset.sum_range_succ, Finset.sum_range_one,
    show (![a] : Fin 1 → ℝ) = Fin.snoc Fin.elim0 a by ext j; fin_cases j; rfl,
    seqKStat_snoc_zero, seqKStat_snoc_last, seqKStat_zero_zero, hm0, hm1]; simp

/-- **Continuous-limit boundary counterexample (`main_text.tex:706–707`)**: on `Set.Ioo 0 1`,
`m ↦ upNormalizedWealth (betaMeasure 1 1) m ![0]` equals `1 / (2 * (1 - m))` with right-hand limit
`1 / 2` as `m → 0⁺`. Extending this function continuously to `Set.Icc 0 1` at `m = 0` gives a
sublevel set at `t = 1, y = ![0], δ = 1 / 2` containing `0` (`[0, 3 / 4)`), which equals no open
interval `Set.Ioo l u`. -/
theorem not_exists_Ioo_closed_upConfidenceSet :
    let h_ext : ℝ → ℝ := fun m ↦
      if m = 0 then 1 / 2 else upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ)
    (∀ m ∈ Set.Ioo (0 : ℝ) 1,
        h_ext m = upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ) ∧
          h_ext m = 1 / (2 * (1 - m))) ∧
      Tendsto (fun m : ℝ ↦ upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ))
        (𝓝[>] 0) (𝓝 (h_ext 0)) ∧
      (0 : ℝ) ∈ {m ∈ Set.Icc (0 : ℝ) 1 | h_ext m < 1 / (1 / 2 : ℝ)} ∧
      ¬ ∃ l u : ℝ, {m ∈ Set.Icc (0 : ℝ) 1 | h_ext m < 1 / (1 / 2 : ℝ)} = Set.Ioo l u := by
  intro h_ext
  have h_eq : ∀ m ∈ Set.Ioo (0 : ℝ) 1,
      upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ) = 1 / (2 * (1 - m)) := by
    intro m hm
    rw [upNormalizedWealth_betaMeasure_one_one_singleton]
    field_simp [(sub_pos.mpr hm.2).ne']
    ring
  have hlim_aux : Tendsto (fun m : ℝ ↦ 1 / (2 * (1 - m))) (𝓝[>] 0)
      (𝓝 (1 / (2 * (1 - (0 : ℝ))))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id))
      (by norm_num)).mono_left nhdsWithin_le_nhds
  have h_ev : (fun m : ℝ ↦ upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ)) =ᶠ[𝓝[>] 0]
      fun m : ℝ ↦ 1 / (2 * (1 - m)) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with m hm using h_eq m hm
  have hlim : Tendsto (fun m : ℝ ↦ upNormalizedWealth (betaMeasure 1 1) m (![0] : Fin 1 → ℝ))
      (𝓝[>] 0) (𝓝 (h_ext 0)) := by
    rw [show h_ext 0 = 1 / (2 * (1 - (0 : ℝ))) by simp [h_ext]]
    exact hlim_aux.congr' h_ev.symm
  have h0 : (0 : ℝ) ∈ {m ∈ Set.Icc (0 : ℝ) 1 | h_ext m < 1 / (1 / 2 : ℝ)} := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [h_ext]; norm_num
  refine ⟨fun m hm ↦ ⟨by simp [h_ext, hm.1.ne'], by simp [h_ext, hm.1.ne', h_eq m hm]⟩,
    hlim, h0, ?_⟩
  rintro ⟨l, u, heq⟩
  have h0' : (0 : ℝ) ∈ Set.Ioo l u := heq ▸ h0
  have hmid : l / 2 ∈ Set.Ioo l u := ⟨by linarith [h0'.1], by linarith [h0'.1, h0'.2]⟩
  linarith [h0'.1, ((heq.symm ▸ hmid).1).1]

/-- Joint stochastic witness and counterexample on i.i.d. `Bernoulli(1 / 2)` trials under
`Beta(1, 1)` prior at `t = 10, δ = 1 / 2`: all conditional-mean hypotheses hold simultaneously
while the sample mean lies in `upConfidenceSet` with probability strictly less than `1`. -/
theorem bernoulli_sampleMean_mem_upConfidenceSet_prob_ne_one :
    let p₀ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let ν : Measure Bool := bernoulliMeasure true false p₀
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ν
    let Y : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦ if ω t then 1 else 0
    let hY_meas : ∀ t, Measurable (Y t) := fun t ↦
      (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply t)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure (betaMeasure 1 1) ∧
      (∀ᵐ b ∂betaMeasure 1 1, b ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      (∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) ∧
      P {ω | sampleMean (fun i : Fin 10 ↦ Y i.val ω) ∈
        upConfidenceSet (betaMeasure 1 1) 10 (fun i : Fin 10 ↦ Y i.val ω) (1 / 2)} ≠ 1 := by
  intro p₀ ν P Y hY_meas
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hprobπ : IsProbabilityMeasure (betaMeasure 1 1) :=
    isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have hindep : iIndepFun Y P := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  have hY_mean (t : ℕ) : P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    have hce := condExp_comp_of_indep (P := P)
      (fun k ↦ (measurable_prefixFiltration_succ Y hY_meas k).stronglyMeasurable)
      (hindep.indep_prefixFiltration hY_meas) id measurable_id t
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hmap := integral_map (μ := P) (φ := fun ω : ℕ → Bool ↦ ω t)
      (measurable_pi_apply t).aemeasurable (f := g)
      (measurable_of_countable g).aestronglyMeasurable
    rw [show P.map (fun ω : ℕ → Bool ↦ ω t) = ν from Measure.infinitePi_map_eval _ t] at hmap
    have hint_eq : ∫ ω, Y t ω ∂P = 1 / 2 :=
      hmap.symm.trans (by simp [ν, p₀, g, integral_bernoulliMeasure])
    simpa [hint_eq] using hce
  refine ⟨hprobP, hprobπ, TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1,
    fun t ω ↦ by dsimp only [Y]; cases ω t <;> simp, by norm_num, hY_mean, ?_⟩
  let C : Set (ℕ → Bool) :=
    Set.pi (Finset.range 10) (fun i ↦ if i = 0 then ({true} : Set Bool) else {false})
  have hPC_ne : P C ≠ 0 := by
    dsimp only [P, C]
    rw [Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; simp [ν, p₀, ← NNReal.coe_eq_zero]
    · simp [hi0, ν, p₀, ← NNReal.coe_eq_zero, unitInterval.coe_symm_eq]; norm_num
  have hdisj : {ω | sampleMean (fun i : Fin 10 ↦ Y i.val ω) ∈
      upConfidenceSet (betaMeasure 1 1) 10 (fun i : Fin 10 ↦ Y i.val ω) (1 / 2)} ⊆ Cᶜ :=
    fun ω hωE hωC ↦ by
      have h0 : ω 0 = true := by simpa using hωC 0 (Finset.mem_range.mpr (by omega))
      have hsum : ∑ i : Fin 10, Y i.val ω = 1 := (Finset.sum_eq_single (0 : Fin 10)
        (fun i _ hi0 ↦ by
          have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hf : ω i.val = false := by
            simpa [hi0'] using hωC i.val (Finset.mem_range.mpr i.isLt)
          simp [Y, hf]) (fun hnot ↦ absurd (Finset.mem_univ 0) hnot)).trans (by simp [Y, h0])
      rw [Set.mem_ofPred_eq, show sampleMean (fun i : Fin 10 ↦ Y i.val ω) = 1 / 10 by
        rw [sampleMean_apply, Fintype.card_fin, hsum]; norm_num, mem_upConfidenceSet_iff] at hωE
      have h1 := hωE.2 1 le_rfl (by omega)
      rw [show (fun j : Fin 1 ↦ Y j.val ω) = ![1] by ext j; fin_cases j; simp [Y, h0],
        upNormalizedWealth_betaMeasure_one_one_singleton] at h1; norm_num at h1
  intro hPE1
  have hle : (1 : ℝ≥0∞) ≤ P Cᶜ := hPE1 ▸ measure_mono hdisj
  rw [prob_compl_eq_one_sub
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete)] at hle
  exact (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hPC_ne).not_ge hle

/-- Boundary counterexample at `δ = 1, t = 1, y = ![1 / 2]` under `Beta(1, 1)`:
`sampleMean y = 1 / 2 ∈ (0, 1)` has `upNormalizedWealth = 1`, so strict inequality `< 1 / δ`
fails at `δ = 1`. -/
theorem not_upNormalizedWealth_sampleMean_lt_one_at_delta_one :
    sampleMean (![1 / 2] : Fin 1 → ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      upNormalizedWealth (betaMeasure 1 1)
        (sampleMean (![1 / 2] : Fin 1 → ℝ)) (![1 / 2] : Fin 1 → ℝ) = 1 ∧
      sampleMean (![1 / 2] : Fin 1 → ℝ) ∉
        upConfidenceSet (betaMeasure 1 1) 1 (![1 / 2] : Fin 1 → ℝ) 1 := by
  have hmean : sampleMean (![1 / 2] : Fin 1 → ℝ) = 1 / 2 := by simp [sampleMean_apply]
  have hval : upNormalizedWealth (betaMeasure 1 1) (1 / 2) (![1 / 2] : Fin 1 → ℝ) = 1 := by
    rw [upNormalizedWealth_betaMeasure_one_one_singleton]; norm_num
  refine ⟨by rw [hmean]; constructor <;> norm_num, by rwa [hmean], fun h ↦ ?_⟩
  have h1 := (mem_upConfidenceSet_iff.mp (hmean ▸ h)).2 1 le_rfl le_rfl
  rw [show (fun j : Fin 1 ↦ (![1 / 2] : Fin 1 → ℝ) ⟨j.val, j.isLt.trans_le le_rfl⟩) = ![1 / 2] by
    ext j; fin_cases j; rfl, hval] at h1; norm_num at h1

end Papers.arxiv_2207_12382
