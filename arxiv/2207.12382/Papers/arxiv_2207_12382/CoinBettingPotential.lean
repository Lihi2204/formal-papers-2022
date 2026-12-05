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

public import Papers.arxiv_2207_12382.KTPotential

import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Continuous Coin-Betting Potential Strategy, Jensen Tightness, and KT Realization

This module proves the continuous-to-discrete Jensen lower bound for the `Beta(1 / 2, 1 / 2)`
mixture wealth and its `{0, 1}`-tightness characterization, develops the general potential-based
sequential betting strategy for continuous two-horse races, and specializes it to the odds-free
continuous Krichevsky–Trofimov (KT) betting fraction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_12382.twoHorseGain_ge_rpow_mul_rpow`,
  `Papers.arxiv_2207_12382.asymmetricKTPotential_le_integral_constBettorWealth`,
  `Papers.arxiv_2207_12382.integral_constBettorWealth_eq_asymmetricKTPotential_iff`: single-round
  weighted geometric-arithmetic lower bound, `Beta(1 / 2, 1 / 2)` mixture Jensen lower bound, and
  tightness if and only if all outcomes lie in `{0, 1}`.
* `Papers.arxiv_2207_12382.potentialBettingFrac`,
  `Papers.arxiv_2207_12382.potentialBettingFrac_def`,
  `Papers.arxiv_2207_12382.potentialBettingFrac_mem_Icc`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth_def`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth_zero`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth_snoc`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth_nonneg`,
  `Papers.arxiv_2207_12382.coin_betting_potential_wealth_ge`,
  `Papers.arxiv_2207_12382.not_coin_betting_potential_without_init_le_one`: general continuous
  two-horse potential strategy, cumulative sequential wealth, potential wealth lower bound, and
  necessity of the initial normalization `ψ 0 0 ≤ 1`.
* `Papers.arxiv_2207_12382.ktContBetFrac`, `Papers.arxiv_2207_12382.ktContBetFrac_def`,
  `Papers.arxiv_2207_12382.ktContBetFrac_zero`,
  `Papers.arxiv_2207_12382.ktContBetFrac_mem_Icc`,
  `Papers.arxiv_2207_12382.potentialBettingFrac_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.kt_continuous_two_horse_wealth_ge`,
  `Papers.arxiv_2207_12382.twoHorseSequentialWealth_ktContBetFrac_eq_of_eq_zero_or_one`,
  `Papers.arxiv_2207_12382.not_kt_continuous_two_horse_wealth_ge_prev_sum`,
  `Papers.arxiv_2207_12382.strict_jensen_gap_and_kt_wealth_benchmark`: continuous KT betting
  fraction, odds-independence, wealth guarantee, discrete `{0, 1}` exact realization, lagged-sum
  counterexample, and joint multi-round benchmark.

## Source correspondence

* `arXiv:2207.12382` (`main_text.tex`):
  * Lines 581–603 (`\eqref{eq:jensen}` and `Beta(1 / 2, 1 / 2)` mixture tightness):
    `Papers.arxiv_2207_12382.twoHorseGain_ge_rpow_mul_rpow`,
    `Papers.arxiv_2207_12382.asymmetricKTPotential_le_integral_constBettorWealth`,
    `Papers.arxiv_2207_12382.integral_constBettorWealth_eq_asymmetricKTPotential_iff`.
* `arXiv:2207.12382` (`appendix.tex`):
  * Lines 253–288 (`\label{thm:coin_betting_potential}`, `\eqref{eq:generalized_betting}`):
    `Papers.arxiv_2207_12382.potentialBettingFrac`,
    `Papers.arxiv_2207_12382.twoHorseSequentialWealth`,
    `Papers.arxiv_2207_12382.coin_betting_potential_wealth_ge`.
  * Lines 290–313 (unlabelled KT continuous two-horse corollary):
    `Papers.arxiv_2207_12382.ktContBetFrac`,
    `Papers.arxiv_2207_12382.potentialBettingFrac_asymmetricKTPotential`,
    `Papers.arxiv_2207_12382.kt_continuous_two_horse_wealth_ge`.

## Formalization Notes

* **Erratum 1b (`arXiv:2207.12382`, `appendix.tex`, lines 253–269)**: The induction base `W_0 ≥
  W_0 ψ_0(0)` requires the
  omitted normalization `ψ 0 0 ≤ 1` (in addition to evaluating `ψ_t` on `[0, t]`). Without
  `ψ 0 0 ≤ 1`, scaling `ψ` to the constant positive potential `ψ ≡ 2` with `o₁ = o₀ = 2`,
  `w₀ = 1`, `t = 1`, `c = ![1]` satisfies positivity, `(A1')`, and `(A2')` while giving wealth
  `1 < 2`, as proved in `Papers.arxiv_2207_12382.not_coin_betting_potential_without_init_le_one`;
  `Papers.arxiv_2207_12382.coin_betting_potential_wealth_ge` adds `ψ 0 0 ≤ 1`.
* **Erratum 6 (`arXiv:2207.12382`, `appendix.tex`, line 300,
  unlabelled corollary)**: Line 300 writes the cumulative wealth lower bound with the lagged sum
  `∑_{i=1}^{t-1} \tilde{c}_i` instead of the full sum `∑_{i=1}^t \tilde{c}_i` proved on line 305
  (`ψ_t(x_t)`). At `t = 1`, `w₀ = 1`, `o₁ = 1 / 2`, `o₂ = 4`, `c = ![1]`, the actual wealth is
  `1 / 4` while `1 * asymmetricKTPotential 1 0 (1 / 2) 4 = 2`, refuted in
  `Papers.arxiv_2207_12382.not_kt_continuous_two_horse_wealth_ge_prev_sum`;
  `Papers.arxiv_2207_12382.kt_continuous_two_horse_wealth_ge` proves the sharp bound at
  `∑ i, c i`.
-/

public section

namespace Papers.arxiv_2207_12382

open MeasureTheory ProbabilityTheory InformationTheory Real Set

/-! ### Continuous-to-discrete Jensen bound and tightness characterization -/

private lemma rpow_add_of_nonneg {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hx.eq_or_lt with rfl | hx
    · simp
    · have hxy : x + y ≠ 0 := by linarith
      rw [Real.zero_rpow hxy, Real.zero_rpow hx.ne', zero_mul]
  · exact Real.rpow_add ha x y

private lemma rpow_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his,
      rpow_add_of_nonneg ha (hf i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma mem_Icc_of_eq_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> simp

private lemma sum_mem_Icc_natCast {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin t, c i) ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hc i).1, ?_⟩
  calc
    ∑ i : Fin t, c i ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hc i).2
    _ = (t : ℝ) := by simp

private lemma ae_ne_betaMeasure (α β c : ℝ) :
    ∀ᵐ b ∂ProbabilityTheory.betaMeasure α β, b ≠ c := by
  rw [ae_iff]
  simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
  exact (withDensity_absolutelyContinuous volume (betaPDF α β)) Real.volume_singleton

private lemma integrable_mul_rpow_betaMeasure_half {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ))
    {o₁ o₂ : ℝ} (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) :
    Integrable (fun b : ℝ ↦ (o₁ * b) ^ x * (o₂ * (1 - b)) ^ ((t : ℝ) - x))
      (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) := by
  have hint := ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (α := 1 / 2) (β := 1 / 2) (q := x) (s := (t : ℝ) - x) (by norm_num) (by norm_num)).mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).const_mul (o₁ ^ x * o₂ ^ ((t : ℝ) - x))
  refine hint.congr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
  rw [Real.mul_rpow ho₁ hb.1, Real.mul_rpow ho₂ (sub_nonneg.mpr hb.2)]
  ring

/-- Single-round continuous-to-discrete lower bound: for `0 < o₁`, `0 < o₂`, `b ∈ Set.Icc 0 1`,
and `c ∈ Set.Icc 0 1`,
`(o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c) ≤ o₁ * c * b + o₂ * (1 - c) * (1 - b)`. -/
theorem twoHorseGain_ge_rpow_mul_rpow {o₁ o₂ b c : ℝ} (ho₁ : 0 < o₁) (ho₂ : 0 < o₂)
    (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    (o₁ * b) ^ c * (o₂ * (1 - b)) ^ (1 - c) ≤ o₁ * c * b + o₂ * (1 - c) * (1 - b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hc.1 (sub_nonneg.mpr hc.2)
    (mul_nonneg ho₁.le hb.1) (mul_nonneg ho₂.le (sub_nonneg.mpr hb.2)) (add_sub_cancel c 1)
  linarith

private lemma integrable_constBettorWealth_betaMeasure (w₀ o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    Integrable (fun b : ℝ ↦ constBettorWealth w₀ b o₁ o₂ c)
      (ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) := by
  set μ : Measure ℝ := ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  refine (integrable_const (μ := μ) (|w₀| * (∏ i : Fin t, (|o₁ * c i| + |o₂ * (1 - c i)|)))).mono'
    (Continuous.aestronglyMeasurable (by simp_rw [constBettorWealth_def]; fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
  rw [constBettorWealth_def, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w₀)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have hb1 : |b| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have hb2 : |1 - b| ≤ 1 := abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
  calc
    |o₁ * c i * b + o₂ * (1 - c i) * (1 - b)|
        ≤ |o₁ * c i * b| + |o₂ * (1 - c i) * (1 - b)| := abs_add_le _ _
    _ = |o₁ * c i| * |b| + |o₂ * (1 - c i)| * |1 - b| := by
        rw [abs_mul (o₁ * c i) b, abs_mul (o₂ * (1 - c i)) (1 - b)]
    _ ≤ |o₁ * c i| * 1 + |o₂ * (1 - c i)| * 1 := by gcongr
    _ = |o₁ * c i| + |o₂ * (1 - c i)| := by ring

private lemma rpow_mul_rpow_sum_le_constBettorWealth {w₀ b o₁ o₂ : ℝ} (hw₀ : 0 ≤ w₀)
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) (hb : b ∈ Set.Icc 0 1) {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    w₀ * ((o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ ((t : ℝ) - ∑ i, c i)) ≤
      constBettorWealth w₀ b o₁ o₂ c := by
  have hsum_compl : (t : ℝ) - ∑ i : Fin t, c i = ∑ i : Fin t, (1 - c i) := by
    simp [Finset.sum_sub_distrib]
  rw [hsum_compl, rpow_sum_of_nonneg Finset.univ (mul_nonneg ho₁.le hb.1) (fun i _ ↦ (hc i).1),
    rpow_sum_of_nonneg Finset.univ (mul_nonneg ho₂.le (sub_nonneg.mpr hb.2))
      (fun i _ ↦ sub_nonneg.mpr (hc i).2),
    ← Finset.prod_mul_distrib, constBettorWealth_def]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) hw₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg ho₁.le hb.1) _)
      (Real.rpow_nonneg (mul_nonneg ho₂.le (sub_nonneg.mpr hb.2)) _)
  · intro i _
    exact twoHorseGain_ge_rpow_mul_rpow ho₁ ho₂ hb (hc i)

/-- **Jensen lower bound for the `Beta(1 / 2, 1 / 2)` mixture wealth**: for `0 < w₀`, `0 < o₁`,
`0 < o₂`, and `∀ i, c i ∈ Set.Icc 0 1`,
`w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ ≤
  ∫ b, constBettorWealth w₀ b o₁ o₂ c ∂betaMeasure (1 / 2) (1 / 2)`. -/
theorem asymmetricKTPotential_le_integral_constBettorWealth {w₀ o₁ o₂ : ℝ} (hw₀ : 0 < w₀)
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) {t : ℕ} (c : Fin t → ℝ) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ ≤
      ∫ b, constBettorWealth w₀ b o₁ o₂ c ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) := by
  have hS : ∑ i, c i ∈ Set.Icc (0 : ℝ) (t : ℝ) := sum_mem_Icc_natCast hc
  rw [← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential hS ho₁.le ho₂.le,
    ← integral_const_mul]
  refine integral_mono_ae
    ((integrable_mul_rpow_betaMeasure_half hS ho₁.le ho₂.le).const_mul w₀)
    (integrable_constBettorWealth_betaMeasure w₀ o₁ o₂ c) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
  exact rpow_mul_rpow_sum_le_constBettorWealth hw₀.le ho₁ ho₂ hb hc

/-- **Tightness characterization of the Jensen bound**: under `0 < w₀`, `0 < o₁`, `0 < o₂`, and
`∀ i, c i ∈ Set.Icc 0 1`, the `Beta(1 / 2, 1 / 2)` mixture wealth equals
`w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂` if and only if `∀ i, c i = 0 ∨ c i = 1`. -/
theorem integral_constBettorWealth_eq_asymmetricKTPotential_iff {w₀ o₁ o₂ : ℝ} (hw₀ : 0 < w₀)
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    ∫ b, constBettorWealth w₀ b o₁ o₂ c ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) =
        w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ ↔
      ∀ i, c i = 0 ∨ c i = 1 := by
  set μ : Measure ℝ := ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hS : ∑ i, c i ∈ Set.Icc (0 : ℝ) (t : ℝ) := sum_mem_Icc_natCast hc
  refine ⟨fun heq ↦ ?_, fun hbin ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀_0, hi₀_1⟩ := hnot
    have hint_low := (integrable_mul_rpow_betaMeasure_half hS ho₁.le ho₂.le).const_mul w₀
    have hint_high := integrable_constBettorWealth_betaMeasure w₀ o₁ o₂ c
    have hdiff_nn : ∀ᵐ b ∂μ,
        0 ≤ constBettorWealth w₀ b o₁ o₂ c -
          w₀ * ((o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ ((t : ℝ) - ∑ i, c i)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
      exact sub_nonneg.mpr (rpow_mul_rpow_sum_le_constBettorWealth hw₀.le ho₁ ho₂ hb hc)
    have hint_zero : ∫ b, (constBettorWealth w₀ b o₁ o₂ c -
        w₀ * ((o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ ((t : ℝ) - ∑ i, c i))) ∂μ = 0 := by
      rw [integral_sub hint_high hint_low, integral_const_mul,
        integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential hS ho₁.le ho₂.le, heq,
        sub_self]
    have hae_eq := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_high.sub hint_low)).mp
      hint_zero
    have hae_lt : ∀ᵐ b ∂μ,
        w₀ * ((o₁ * b) ^ (∑ i, c i) * (o₂ * (1 - b)) ^ ((t : ℝ) - ∑ i, c i)) <
          constBettorWealth w₀ b o₁ o₂ c := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2),
        ae_ne_betaMeasure (1 / 2) (1 / 2) (o₂ / (o₁ + o₂))] with b hb hb_ne
      have hob1 : 0 < o₁ * b := mul_pos ho₁ hb.1
      have hob2 : 0 < o₂ * (1 - b) := mul_pos ho₂ (sub_pos.mpr hb.2)
      have hob_ne : o₁ * b ≠ o₂ * (1 - b) := fun h ↦ hb_ne <| by
        have hsum_pos : 0 < o₁ + o₂ := add_pos ho₁ ho₂
        rw [eq_div_iff hsum_pos.ne']
        linarith
      have hsum_compl : (t : ℝ) - ∑ i : Fin t, c i = ∑ i : Fin t, (1 - c i) := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_compl, rpow_sum_of_nonneg Finset.univ hob1.le (fun i _ ↦ (hc i).1),
        rpow_sum_of_nonneg Finset.univ hob2.le (fun i _ ↦ sub_nonneg.mpr (hc i).2),
        ← Finset.prod_mul_distrib, constBettorWealth_def]
      refine mul_lt_mul_of_pos_left ?_ hw₀
      let g : Fin t → ℝ := fun i ↦ (o₁ * b) ^ c i * (o₂ * (1 - b)) ^ (1 - c i)
      let a : Fin t → ℝ := fun i ↦ o₁ * c i * b + o₂ * (1 - c i) * (1 - b)
      change (∏ i : Fin t, g i) < ∏ i : Fin t, a i
      have hg_pos : ∀ i, 0 < g i := fun i ↦
        mul_pos (Real.rpow_pos_of_pos hob1 _) (Real.rpow_pos_of_pos hob2 _)
      have hga_le : ∀ i, g i ≤ a i := fun i ↦
        twoHorseGain_ge_rpow_mul_rpow ho₁ ho₂ ⟨hb.1.le, hb.2.le⟩ (hc i)
      have hi₀_lt : g i₀ < a i₀ := by
        have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_nonneg (hc i₀).1
          (sub_nonneg.mpr (hc i₀).2) hob1.le hob2.le (add_sub_cancel (c i₀) 1)).mpr
          ⟨hi₀_0, sub_ne_zero.mpr (Ne.symm hi₀_1), hob_ne⟩
        dsimp only [g, a]
        linarith
      classical
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀)]
      have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, g i :=
        Finset.prod_pos fun i _ ↦ hg_pos i
      have hrest_le : ∏ i ∈ Finset.univ.erase i₀, g i ≤ ∏ i ∈ Finset.univ.erase i₀, a i :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hg_pos i).le) fun i _ ↦ hga_le i
      calc
        g i₀ * ∏ i ∈ Finset.univ.erase i₀, g i
            < a i₀ * ∏ i ∈ Finset.univ.erase i₀, g i :=
              mul_lt_mul_of_pos_right hi₀_lt hrest_pos
        _ ≤ a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i :=
              mul_le_mul_of_nonneg_left hrest_le (lt_trans (hg_pos i₀) hi₀_lt).le
    have hae_false : ∀ᵐ _b ∂μ, False := by
      filter_upwards [hae_eq, hae_lt] with b he hlt
      simp only [Pi.zero_apply] at he
      linarith
    have hμ0 : μ univ = 0 := by simpa using ae_iff.mp hae_false
    exact zero_ne_one (hμ0.symm.trans measure_univ)
  · rw [← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential hS ho₁.le ho₂.le,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with b hb
    rw [constBettorWealth_eq_rpow ho₁.le ho₂.le hb hbin, mul_assoc]

/-! ### Continuous two-horse potential strategy and Krichevsky–Trofimov realization -/

/-- Potential-induced causal betting fraction at 0-indexed round `t` and cumulative previous
outcome sum `x`:
`((1 / o₁) * ψ (t + 1) (x + 1)) / ((1 / o₁) * ψ (t + 1) (x + 1) + (1 / o₀) * ψ (t + 1) x)`. -/
noncomputable def potentialBettingFrac (o₁ o₀ : ℝ) (ψ : ℕ → ℝ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  ((1 / o₁) * ψ (t + 1) (x + 1)) /
    ((1 / o₁) * ψ (t + 1) (x + 1) + (1 / o₀) * ψ (t + 1) x)

/-- Definitional formula for `potentialBettingFrac`. -/
theorem potentialBettingFrac_def (o₁ o₀ : ℝ) (ψ : ℕ → ℝ → ℝ) (t : ℕ) (x : ℝ) :
    potentialBettingFrac o₁ o₀ ψ t x =
      ((1 / o₁) * ψ (t + 1) (x + 1)) /
        ((1 / o₁) * ψ (t + 1) (x + 1) + (1 / o₀) * ψ (t + 1) x) := by rfl

/-- For `0 < o₁`, `0 < o₀`, `0 ≤ ψ (t + 1) (x + 1)`, and `0 ≤ ψ (t + 1) x`, the betting fraction
`potentialBettingFrac o₁ o₀ ψ t x` lies in `Set.Icc 0 1`. -/
theorem potentialBettingFrac_mem_Icc {o₁ o₀ : ℝ} (ho₁ : 0 < o₁) (ho₀ : 0 < o₀)
    {ψ : ℕ → ℝ → ℝ} {t : ℕ} {x : ℝ} (hψ1 : 0 ≤ ψ (t + 1) (x + 1)) (hψ0 : 0 ≤ ψ (t + 1) x) :
    potentialBettingFrac o₁ o₀ ψ t x ∈ Set.Icc 0 1 := by
  rw [potentialBettingFrac_def]
  have hA : 0 ≤ (1 / o₁) * ψ (t + 1) (x + 1) := mul_nonneg (one_div_nonneg.mpr ho₁.le) hψ1
  have hB : 0 ≤ (1 / o₀) * ψ (t + 1) x := mul_nonneg (one_div_nonneg.mpr ho₀.le) hψ0
  refine ⟨div_nonneg hA (add_nonneg hA hB), ?_⟩
  rcases (add_nonneg hA hB).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hB)

/-- Cumulative wealth after `t` rounds of a sequential continuous two-horse betting strategy
`b : ℕ → ℝ → ℝ` (mapping 0-indexed round `i` and cumulative past outcome sum `∑_{j < i} c_j` to
the fraction staked on horse `1`) under initial wealth `w₀` and odds `o₁, o₀`. -/
noncomputable def twoHorseSequentialWealth (w₀ o₁ o₀ : ℝ) (b : ℕ → ℝ → ℝ) (t : ℕ)
    (c : Fin t → ℝ) : ℝ :=
  w₀ * ∏ i : Fin t,
    (o₁ * c i * b i.val (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩) +
      o₀ * (1 - c i) * (1 - b i.val (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩)))

/-- Definitional product formula for `twoHorseSequentialWealth`. -/
theorem twoHorseSequentialWealth_def (w₀ o₁ o₀ : ℝ) (b : ℕ → ℝ → ℝ) (t : ℕ)
    (c : Fin t → ℝ) :
    twoHorseSequentialWealth w₀ o₁ o₀ b t c =
      w₀ * ∏ i : Fin t,
        (o₁ * c i * b i.val (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩) +
          o₀ * (1 - c i) * (1 - b i.val (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩))) := by
  rfl

@[simp, grind =]
theorem twoHorseSequentialWealth_zero (w₀ o₁ o₀ : ℝ) (b : ℕ → ℝ → ℝ) (c : Fin 0 → ℝ) :
    twoHorseSequentialWealth w₀ o₁ o₀ b 0 c = w₀ := by
  simp [twoHorseSequentialWealth_def]

@[simp, grind =]
theorem twoHorseSequentialWealth_snoc (w₀ o₁ o₀ : ℝ) (b : ℕ → ℝ → ℝ) (t : ℕ)
    (c : Fin t → ℝ) (ct : ℝ) :
    twoHorseSequentialWealth w₀ o₁ o₀ b (t + 1) (Fin.snoc c ct) =
      twoHorseSequentialWealth w₀ o₁ o₀ b t c *
        (o₁ * ct * b t (∑ j : Fin t, c j) + o₀ * (1 - ct) * (1 - b t (∑ j : Fin t, c j))) := by
  rw [twoHorseSequentialWealth_def, Fin.prod_univ_castSucc, Fin.snoc_last]
  have hprefix : ∀ (i : Fin t) (j : Fin i.val),
      @Fin.snoc t (fun _ ↦ ℝ) c ct ⟨j.val, j.isLt.trans (Fin.castSucc i).isLt⟩ =
        c ⟨j.val, j.isLt.trans i.isLt⟩ := fun i j ↦ by
    have heq : (⟨j.val, j.isLt.trans (Fin.castSucc i).isLt⟩ : Fin (t + 1)) =
        Fin.castSucc ⟨j.val, j.isLt.trans i.isLt⟩ := rfl
    rw [heq, Fin.snoc_castSucc]
  have hlast : ∀ j : Fin t,
      @Fin.snoc t (fun _ ↦ ℝ) c ct ⟨j.val, j.isLt.trans (Fin.last t).isLt⟩ = c j := fun j ↦ by
    have heq : (⟨j.val, j.isLt.trans (Fin.last t).isLt⟩ : Fin (t + 1)) = Fin.castSucc j := rfl
    rw [heq, Fin.snoc_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, hprefix, Fin.val_last, hlast,
    twoHorseSequentialWealth_def, mul_assoc]

/-- Nonnegativity of `twoHorseSequentialWealth` when `0 ≤ w₀`, `0 ≤ o₁`, `0 ≤ o₀`,
`∀ i, c i ∈ Set.Icc 0 1`, and `b` maps `[0, s]` into `Set.Icc 0 1`. -/
theorem twoHorseSequentialWealth_nonneg {w₀ o₁ o₀ : ℝ} (hw₀ : 0 ≤ w₀) (ho₁ : 0 ≤ o₁)
    (ho₀ : 0 ≤ o₀) {b : ℕ → ℝ → ℝ}
    (hb : ∀ (s : ℕ) (x : ℝ), x ∈ Set.Icc 0 (s : ℝ) → b s x ∈ Set.Icc 0 1)
    {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    0 ≤ twoHorseSequentialWealth w₀ o₁ o₀ b t c := by
  rw [twoHorseSequentialWealth_def]
  refine mul_nonneg hw₀ (Finset.prod_nonneg fun i _ ↦ ?_)
  have hx : (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩) ∈ Set.Icc (0 : ℝ) (i.val : ℝ) :=
    sum_mem_Icc_natCast fun j ↦ hc ⟨j.val, j.isLt.trans i.isLt⟩
  have hbi := hb i.val _ hx
  have hci := hc i
  exact add_nonneg (mul_nonneg (mul_nonneg ho₁ hci.1) hbi.1)
    (mul_nonneg (mul_nonneg ho₀ (sub_nonneg.mpr hci.2)) (sub_nonneg.mpr hbi.2))

/-- **Potential-based betting wealth lower bound**: if `0 < o₁`, `0 < o₀`, `0 ≤ w₀`, and
`ψ : ℕ → ℝ → ℝ` is nonnegative on `x ∈ Set.Icc 0 t`, satisfies `ψ 0 0 ≤ 1`, satisfies one-step
consistency `(1 / o₁) * ψ (t + 1) (x + 1) + (1 / o₀) * ψ (t + 1) x ≤ ψ t x`, and has convex
one-step slices `ct ↦ ψ (t + 1) (x + ct)` on `Set.Icc 0 1`, then for every outcome sequence
`c : Fin t → ℝ` with `∀ i, c i ∈ Set.Icc 0 1`, `w₀ * ψ t (∑ i, c i)` is at most
`twoHorseSequentialWealth w₀ o₁ o₀ (potentialBettingFrac o₁ o₀ ψ) t c`. -/
theorem coin_betting_potential_wealth_ge {o₁ o₀ w₀ : ℝ} (ho₁ : 0 < o₁) (ho₀ : 0 < o₀)
    (hw₀ : 0 ≤ w₀) {ψ : ℕ → ℝ → ℝ}
    (hψ_nonneg : ∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) → 0 ≤ ψ t x)
    (hψ_init : ψ 0 0 ≤ 1)
    (hψ_cons : ∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) →
      (1 / o₁) * ψ (t + 1) (x + 1) + (1 / o₀) * ψ (t + 1) x ≤ ψ t x)
    (hψ_conv : ∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun ct ↦ ψ (t + 1) (x + ct)))
    {t : ℕ} (c : Fin t → ℝ) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    w₀ * ψ t (∑ i, c i) ≤
      twoHorseSequentialWealth w₀ o₁ o₀ (potentialBettingFrac o₁ o₀ ψ) t c := by
  induction t with
  | zero =>
    rw [twoHorseSequentialWealth_zero, Finset.univ_eq_empty, Finset.sum_empty]
    linarith [mul_le_mul_of_nonneg_left hψ_init hw₀]
  | succ t ih =>
    let c₀ : Fin t → ℝ := Fin.init c
    let ct : ℝ := c (Fin.last t)
    have hc_eq : c = Fin.snoc c₀ ct := (Fin.snoc_init_self c).symm
    have hc₀ : ∀ i, c₀ i ∈ Set.Icc 0 1 := fun i ↦ hc i.castSucc
    have hct : ct ∈ Set.Icc 0 1 := hc (Fin.last t)
    set x : ℝ := ∑ i : Fin t, c₀ i
    have hx : x ∈ Set.Icc (0 : ℝ) (t : ℝ) := sum_mem_Icc_natCast hc₀
    have hx1_mem : x + 1 ∈ Set.Icc (0 : ℝ) ((t + 1 : ℕ) : ℝ) :=
      ⟨by linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hx0_mem : x ∈ Set.Icc (0 : ℝ) ((t + 1 : ℕ) : ℝ) :=
      ⟨hx.1, by push_cast; linarith [hx.2]⟩
    have hψ1_nn : 0 ≤ ψ (t + 1) (x + 1) := hψ_nonneg (t + 1) (x + 1) hx1_mem
    have hψ0_nn : 0 ≤ ψ (t + 1) x := hψ_nonneg (t + 1) x hx0_mem
    set bt : ℝ := potentialBettingFrac o₁ o₀ ψ t x
    have hbt : bt ∈ Set.Icc 0 1 := potentialBettingFrac_mem_Icc ho₁ ho₀ hψ1_nn hψ0_nn
    set gain : ℝ := o₁ * ct * bt + o₀ * (1 - ct) * (1 - bt)
    have hgain_nn : 0 ≤ gain :=
      add_nonneg (mul_nonneg (mul_nonneg ho₁.le hct.1) hbt.1)
        (mul_nonneg (mul_nonneg ho₀.le (sub_nonneg.mpr hct.2)) (sub_nonneg.mpr hbt.2))
    set A : ℝ := (1 / o₁) * ψ (t + 1) (x + 1)
    set B : ℝ := (1 / o₀) * ψ (t + 1) x
    set D : ℝ := A + B
    have hD_nn : 0 ≤ D :=
      add_nonneg (mul_nonneg (one_div_nonneg.mpr ho₁.le) hψ1_nn)
        (mul_nonneg (one_div_nonneg.mpr ho₀.le) hψ0_nn)
    have hstep_eq : gain * D = ct * ψ (t + 1) (x + 1) + (1 - ct) * ψ (t + 1) x := by
      rcases hD_nn.eq_or_lt with hD0 | hD_pos
      · have hA0 : A = 0 :=
          le_antisymm (by linarith [mul_nonneg (one_div_nonneg.mpr ho₀.le) hψ0_nn])
            (mul_nonneg (one_div_nonneg.mpr ho₁.le) hψ1_nn)
        have hB0 : B = 0 := by linarith
        have h1 : ψ (t + 1) (x + 1) = 0 :=
          (mul_eq_zero.mp hA0).resolve_left (one_div_ne_zero ho₁.ne')
        have h2 : ψ (t + 1) x = 0 :=
          (mul_eq_zero.mp hB0).resolve_left (one_div_ne_zero ho₀.ne')
        rw [← hD0, h1, h2]
        ring
      · have hbt_eq : bt = A / D := by
          dsimp only [bt, A, B, D]
          rw [potentialBettingFrac_def]
        have h1mbt : 1 - bt = B / D := by
          rw [hbt_eq, eq_div_iff hD_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']
          dsimp only [D]
          ring
        have hmulD : gain * D = o₁ * ct * A + o₀ * (1 - ct) * B := by
          dsimp only [gain]
          rw [h1mbt, hbt_eq, add_mul, mul_assoc (o₁ * ct), mul_assoc (o₀ * (1 - ct)),
            div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne']
        have ho1A : o₁ * A = ψ (t + 1) (x + 1) := by
          dsimp only [A]
          rw [← mul_assoc, mul_one_div_cancel ho₁.ne', one_mul]
        have ho0B : o₀ * B = ψ (t + 1) x := by
          dsimp only [B]
          rw [← mul_assoc, mul_one_div_cancel ho₀.ne', one_mul]
        calc
          gain * D = ct * (o₁ * A) + (1 - ct) * (o₀ * B) := by rw [hmulD]; ring
          _ = ct * ψ (t + 1) (x + 1) + (1 - ct) * ψ (t + 1) x := by rw [ho1A, ho0B]
    have hconv : ψ (t + 1) (x + ct) ≤ ct * ψ (t + 1) (x + 1) + (1 - ct) * ψ (t + 1) x := by
      have hc_comb := (hψ_conv t x hx).2 (right_mem_Icc.mpr zero_le_one)
        (left_mem_Icc.mpr zero_le_one) hct.1 (sub_nonneg.mpr hct.2) (add_sub_cancel ct 1)
      simpa only [smul_eq_mul, mul_one, mul_zero, add_zero] using hc_comb
    have hsum_c : ∑ i : Fin (t + 1), c i = x + ct := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum_c, hc_eq, twoHorseSequentialWealth_snoc]
    calc
      w₀ * ψ (t + 1) (x + ct)
          ≤ w₀ * (ct * ψ (t + 1) (x + 1) + (1 - ct) * ψ (t + 1) x) :=
            mul_le_mul_of_nonneg_left hconv hw₀
      _ = w₀ * (D * gain) := by rw [mul_comm D gain, hstep_eq]
      _ ≤ w₀ * (ψ t x * gain) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hψ_cons t x hx) hgain_nn) hw₀
      _ = (w₀ * ψ t x) * gain := (mul_assoc _ _ _).symm
      _ ≤ twoHorseSequentialWealth w₀ o₁ o₀ (potentialBettingFrac o₁ o₀ ψ) t c₀ * gain :=
            mul_le_mul_of_nonneg_right (ih c₀ hc₀) hgain_nn

/-- Necessity of the initial normalization `ψ 0 0 ≤ 1` in `coin_betting_potential_wealth_ge`:
the constant positive potential `ψ := fun _ _ ↦ 2` at `o₁ = 2`, `o₀ = 2`, `w₀ = 1`, `t = 1`,
and `c = ![1]` satisfies nonnegativity, one-step consistency, one-step slice convexity, and
`c i ∈ Set.Icc 0 1`, yet `twoHorseSequentialWealth 1 2 2 (potentialBettingFrac 2 2 ψ) 1 ![1]`
is strictly less than `1 * ψ 1 (∑ i, ![1] i)`. -/
theorem not_coin_betting_potential_without_init_le_one :
    let ψ : ℕ → ℝ → ℝ := fun _ _ ↦ 2
    (∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) → 0 ≤ ψ t x) ∧
      (∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) →
        (1 / (2 : ℝ)) * ψ (t + 1) (x + 1) + (1 / (2 : ℝ)) * ψ (t + 1) x ≤ ψ t x) ∧
      (∀ (t : ℕ) (x : ℝ), x ∈ Set.Icc 0 (t : ℝ) →
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun ct ↦ ψ (t + 1) (x + ct))) ∧
      (∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ∈ Set.Icc 0 1) ∧
      twoHorseSequentialWealth 1 2 2 (potentialBettingFrac 2 2 ψ) 1 (![1] : Fin 1 → ℝ) <
        1 * ψ 1 (∑ i, (![1] : Fin 1 → ℝ) i) := by
  refine ⟨fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ _ _ ↦ convexOn_const 2 (convex_Icc 0 1), fun i ↦ ?_, ?_⟩
  · fin_cases i
    simp
  · simp [twoHorseSequentialWealth_def, potentialBettingFrac_def]
    norm_num

/-- Continuous two-horse Krichevsky–Trofimov betting fraction `(x + 1 / 2) / (t + 1)` at 0-indexed
round `t` and cumulative previous outcome sum `x` (corresponding to `(1 / t) * (x + 1 / 2)` in
1-indexed round notation). -/
noncomputable def ktContBetFrac (t : ℕ) (x : ℝ) : ℝ :=
  (x + 1 / 2) / (t + 1 : ℝ)

/-- Definitional formula for `ktContBetFrac`. -/
theorem ktContBetFrac_def (t : ℕ) (x : ℝ) :
    ktContBetFrac t x = (x + 1 / 2) / (t + 1 : ℝ) := by rfl

@[simp, grind =]
theorem ktContBetFrac_zero : ktContBetFrac 0 0 = 1 / 2 := by
  norm_num [ktContBetFrac_def]

/-- For `x ∈ Set.Icc 0 (t : ℝ)`, `ktContBetFrac t x ∈ Set.Icc 0 1`. -/
theorem ktContBetFrac_mem_Icc {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    ktContBetFrac t x ∈ Set.Icc 0 1 := by
  rw [ktContBetFrac_def]
  have ht1 : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  exact ⟨div_nonneg (by linarith [hx.1]) ht1.le, (div_le_one ht1).mpr (by linarith [hx.2])⟩

/-- Odds-independence of the KT potential betting strategy: for any `0 < o₁`, `0 < o₂`, `t : ℕ`,
and `x ∈ Set.Icc 0 (t : ℝ)`, the potential strategy induced by `asymmetricKTPotential · · o₁ o₂`
simplifies to `ktContBetFrac t x = (x + 1 / 2) / (t + 1)`. -/
theorem potentialBettingFrac_asymmetricKTPotential {o₁ o₂ : ℝ} (ho₁ : 0 < o₁) (ho₂ : 0 < o₂)
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    potentialBettingFrac o₁ o₂ (fun s y ↦ asymmetricKTPotential s y o₁ o₂) t x =
      ktContBetFrac t x := by
  rw [potentialBettingFrac_def, asymmetricKTPotential_consistency hx ho₁ ho₂]
  have hexp1 : ((t + 1 : ℕ) : ℝ) - (x + 1) = (t : ℝ) - x := by push_cast; ring
  have hnum : (1 / o₁) * asymmetricKTPotential (t + 1) (x + 1) o₁ o₂ =
      ktContBetFrac t x * asymmetricKTPotential t x o₁ o₂ := by
    rw [asymmetricKTPotential_def, asymmetricKTPotential_def, ktBetaRatio_succ_succ hx,
      hexp1, Real.rpow_add_one ho₁.ne' x, ktContBetFrac_def]
    field_simp [ho₁.ne']
  rw [hnum, mul_div_cancel_right₀ _ (asymmetricKTPotential_pos hx ho₁ ho₂).ne']

/-- **Continuous two-horse KT wealth lower bound**: for any `0 < o₁`, `0 < o₂`, `0 ≤ w₀`, and
`c : Fin t → ℝ` with `∀ i, c i ∈ Set.Icc 0 1`, the odds-free KT strategy `ktContBetFrac`
guarantees cumulative wealth at least `w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂`. -/
theorem kt_continuous_two_horse_wealth_ge {o₁ o₂ w₀ : ℝ} (ho₁ : 0 < o₁) (ho₂ : 0 < o₂)
    (hw₀ : 0 ≤ w₀) {t : ℕ} (c : Fin t → ℝ) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ ≤
      twoHorseSequentialWealth w₀ o₁ o₂ ktContBetFrac t c := by
  have hpot := coin_betting_potential_wealth_ge ho₁ ho₂ hw₀
    (ψ := fun s y ↦ asymmetricKTPotential s y o₁ o₂)
    (fun s y hy ↦ (asymmetricKTPotential_pos hy ho₁ ho₂).le)
    (asymmetricKTPotential_zero o₁ o₂).le
    (fun s y hy ↦ (asymmetricKTPotential_consistency hy ho₁ ho₂).le)
    (fun s y hy ↦ convexOn_asymmetricKTPotential_add hy ho₁ ho₂)
    c hc
  refine hpot.trans_eq ?_
  rw [twoHorseSequentialWealth_def, twoHorseSequentialWealth_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx_i : (∑ j : Fin i.val, c ⟨j.val, j.isLt.trans i.isLt⟩) ∈ Set.Icc (0 : ℝ) (i.val : ℝ) :=
    sum_mem_Icc_natCast fun j ↦ hc ⟨j.val, j.isLt.trans i.isLt⟩
  rw [potentialBettingFrac_asymmetricKTPotential ho₁ ho₂ i.val hx_i]

/-- Exact discrete realization of `asymmetricKTPotential` by `ktContBetFrac`: for `0 < o₁`,
`0 < o₂`, any initial wealth `w₀`, and any binary outcome sequence `∀ i, c i = 0 ∨ c i = 1`,
`twoHorseSequentialWealth w₀ o₁ o₂ ktContBetFrac t c =
  w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂`. -/
theorem twoHorseSequentialWealth_ktContBetFrac_eq_of_eq_zero_or_one {o₁ o₂ : ℝ}
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) (w₀ : ℝ) {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i = 0 ∨ c i = 1) :
    twoHorseSequentialWealth w₀ o₁ o₂ ktContBetFrac t c =
      w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ := by
  induction t with
  | zero => simp
  | succ t ih =>
    let c₀ : Fin t → ℝ := Fin.init c
    let ct : ℝ := c (Fin.last t)
    have hc_eq : c = Fin.snoc c₀ ct := (Fin.snoc_init_self c).symm
    have hc₀ : ∀ i, c₀ i = 0 ∨ c₀ i = 1 := fun i ↦ hc i.castSucc
    have hct : ct = 0 ∨ ct = 1 := hc (Fin.last t)
    set x : ℝ := ∑ i : Fin t, c₀ i
    have hx : x ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
      sum_mem_Icc_natCast fun i ↦ mem_Icc_of_eq_zero_or_one (hc₀ i)
    have hsum_c : ∑ i : Fin (t + 1), c i = x + ct := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum_c, hc_eq, twoHorseSequentialWealth_snoc, ih hc₀]
    rcases hct with hct0 | hct1
    · rw [hct0]
      have h1mb : 1 - ktContBetFrac t x = ((t : ℝ) - x + 1 / 2) / (t + 1 : ℝ) := by
        rw [ktContBetFrac_def]
        have ht1 : (t + 1 : ℝ) ≠ 0 := by positivity
        field_simp [ht1]
        ring
      have hexp2 : ((t + 1 : ℕ) : ℝ) - x = ((t : ℝ) - x) + 1 := by push_cast; ring
      simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add, add_zero]
      rw [h1mb, asymmetricKTPotential_def, asymmetricKTPotential_def, ktBetaRatio_succ hx,
        hexp2, Real.rpow_add_one ho₂.ne' ((t : ℝ) - x)]
      ring
    · rw [hct1]
      have hexp1 : ((t + 1 : ℕ) : ℝ) - (x + 1) = (t : ℝ) - x := by push_cast; ring
      simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero]
      rw [ktContBetFrac_def, asymmetricKTPotential_def, asymmetricKTPotential_def,
        ktBetaRatio_succ_succ hx, hexp1, Real.rpow_add_one ho₁.ne' x]
      ring

/-- Refutation of the lagged-sum lower bound for `ktContBetFrac`: at `t = 1`, `w₀ = 1`,
`o₁ = 1 / 2`, `o₂ = 4`, and `c = ![1]`, the cumulative wealth
`twoHorseSequentialWealth 1 (1 / 2) 4 ktContBetFrac 1 ![1]` equals `1 / 4`, which is strictly
smaller than `1 * asymmetricKTPotential 1 0 (1 / 2) 4` (`= 2`). -/
theorem not_kt_continuous_two_horse_wealth_ge_prev_sum :
    twoHorseSequentialWealth 1 (1 / 2) 4 ktContBetFrac 1 (![1] : Fin 1 → ℝ) <
      1 * asymmetricKTPotential 1 0 (1 / 2) 4 := by
  have hlhs : twoHorseSequentialWealth 1 (1 / 2) 4 ktContBetFrac 1 (![1] : Fin 1 → ℝ) = 1 / 4 := by
    simp [twoHorseSequentialWealth_def, ktContBetFrac_def]
    norm_num
  have hrhs : 1 * asymmetricKTPotential 1 0 (1 / 2) 4 = 2 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (0 : ℕ) := by simp
    rw [one_mul, asymmetricKTPotential_def, ktBetaRatio_succ h0, ktBetaRatio_zero]
    norm_num
  linarith

/-- Non-degenerate multi-round benchmark on asymmetric odds `(o₁, o₂) = (3, 3 / 2)` at `t = 2`:
for continuous outcomes `c = ![1 / 4, 3 / 4]`, the KT wealth lower bound is strictly positive,
realized by `ktContBetFrac`, and strictly below the exact `Beta(1 / 2, 1 / 2)` mixture wealth
(strict Jensen gap); for binary outcomes `c_bin = ![1, 0]`, `ktContBetFrac` achieves exact equality
with the `Beta(1 / 2, 1 / 2)` mixture wealth while remaining strictly below the best constant
bettor in hindsight. -/
theorem strict_jensen_gap_and_kt_wealth_benchmark :
    let c : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let cBin : Fin 2 → ℝ := ![1, 0]
    0 < asymmetricKTPotential 2 (∑ i, c i) 3 (3 / 2) ∧
      asymmetricKTPotential 2 (∑ i, c i) 3 (3 / 2) ≤
        twoHorseSequentialWealth 1 3 (3 / 2) ktContBetFrac 2 c ∧
      asymmetricKTPotential 2 (∑ i, c i) 3 (3 / 2) <
        ∫ b, constBettorWealth 1 b 3 (3 / 2) c ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) ∧
      twoHorseSequentialWealth 1 3 (3 / 2) ktContBetFrac 2 cBin =
        ∫ b, constBettorWealth 1 b 3 (3 / 2) cBin ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) ∧
      twoHorseSequentialWealth 1 3 (3 / 2) ktContBetFrac 2 cBin <
        (3 : ℝ) ^ (∑ i, cBin i) * (3 / 2 : ℝ) ^ ((2 : ℝ) - ∑ i, cBin i) *
          Real.exp (-(2 : ℝ) * Real.binEntropy ((∑ i, cBin i) / 2)) := by
  intro c cBin
  have ho₁ : (0 : ℝ) < 3 := by norm_num
  have ho₂ : (0 : ℝ) < 3 / 2 := by norm_num
  have hw₀ : (0 : ℝ) < 1 := by norm_num
  have hc : ∀ i : Fin 2, c i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [c] <;> norm_num
  have hc_not_bin : ¬ ∀ i : Fin 2, c i = 0 ∨ c i = 1 := by
    intro h
    rcases h 0 with h0 | h1
    · simp [c] at h0
    · simp [c] at h1
  have hcBin : ∀ i : Fin 2, cBin i = 0 ∨ cBin i = 1 := by
    intro i
    fin_cases i <;> simp [cBin]
  have hcBin_mem : ∀ i : Fin 2, cBin i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [cBin]
  have hsum_c : ∑ i, c i = 1 := by
    simp [Fin.sum_univ_two, c]
    norm_num
  have hsum_cBin : ∑ i, cBin i = 1 := by
    simp [Fin.sum_univ_two, cBin]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (2 : ℕ) := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum_c]
    exact asymmetricKTPotential_pos h1_mem ho₁ ho₂
  · simpa only [one_mul] using kt_continuous_two_horse_wealth_ge ho₁ ho₂ hw₀.le c hc
  · have hle := asymmetricKTPotential_le_integral_constBettorWealth hw₀ ho₁ ho₂ c hc
    rw [one_mul] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hc_not_bin ?_
    exact (integral_constBettorWealth_eq_asymmetricKTPotential_iff hw₀ ho₁ ho₂ hc).mp
      (by linarith)
  · rw [twoHorseSequentialWealth_ktContBetFrac_eq_of_eq_zero_or_one ho₁ ho₂ 1 hcBin,
      (integral_constBettorWealth_eq_asymmetricKTPotential_iff hw₀ ho₁ ho₂ hcBin_mem).mpr hcBin]
  · rw [twoHorseSequentialWealth_ktContBetFrac_eq_of_eq_zero_or_one ho₁ ho₂ 1 hcBin,
      one_mul, hsum_cBin, asymmetricKTPotential_def]
    exact mul_lt_mul_of_pos_left
      (ktBetaRatio_lt_exp_neg_mul_binEntropy (by omega) h1_mem)
      (mul_pos (Real.rpow_pos_of_pos ho₁ _) (Real.rpow_pos_of_pos ho₂ _))

end Papers.arxiv_2207_12382
