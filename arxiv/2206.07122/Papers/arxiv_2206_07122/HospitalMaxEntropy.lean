module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07122.HospitalExample

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exact Structured Entropy Maximizer for the Three-Outcome Hospital Example

Formalization of the Shannon grouping identity, unique global structured-entropy maximizer
`p₁ = p₂ = 1 / (2 * (1 + 2 ^ (-q₁)))`, and limiting regimes `q₁ = 1`, `q₁ → 0`, and `q₁ = 0` for
the running 3-outcome hospital classification example from Section 3.1 of
Brian Lucena, *"Loss Functions for Classification using Structured Entropy"* (`arXiv:2206.07122v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Grouping identities: `hospitalPMF_shannonEntropy_eq_binEntropy_of_pos`,
  `hospitalPMF_shannonEntropy_eq_zero_of_add_eq_zero`,
  `hospitalStructuredEntropy_eq_binEntropy_add`.
- Exact global maximizer and uniqueness: `hospitalMaxParam`, `hospitalMaxParam_pos`,
  `hospitalMaxParam_nonneg`, `two_mul_hospitalMaxParam_eq`, `two_mul_hospitalMaxParam_lt_one`,
  `hospitalMaxParam_add_self_le_one`, `hospitalStructuredEntropy_at_hospitalMaxParam`,
  `hospitalStructuredEntropy_le_log`, `hospitalStructuredEntropy_le_hospitalMaxParam`,
  `hospitalStructuredEntropy_eq_log_iff`, `hospitalStructuredEntropy_eq_hospitalMaxParam_iff`.
- Limiting regimes (`q₁ = 1`, `q₁ → 0`, `q₁ = 0`): `hospitalMaxParam_one`,
  `one_sub_two_mul_hospitalMaxParam_one`, `hospitalMaxParam_zero`,
  `tendsto_hospitalMaxParam_zero`, `tendsto_one_sub_two_mul_hospitalMaxParam_zero`,
  `hospitalStructuredEntropy_zero`, `hospitalStructuredEntropy_zero_le_log_two`,
  `hospitalStructuredEntropy_zero_eq_log_two_iff`, `hospitalStructuredEntropy_zero_quarter`.

## Source correspondence

Corresponds to the entropy maximization analysis of the hospital running example in Section 3.1
of `arXiv:2206.07122v1`:
- Optimal maximizer $p_1 = p_2 = \frac{1}{2(1 + 2^{-q_1})}$ and limiting regimes $q_1 = 1$,
  $q_1 \to 0$: `hospitalMaxParam`, `hospitalStructuredEntropy_le_hospitalMaxParam`,
  `hospitalStructuredEntropy_eq_hospitalMaxParam_iff`, `hospitalMaxParam_one`,
  `tendsto_hospitalMaxParam_zero`, `tendsto_one_sub_two_mul_hospitalMaxParam_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2206_07122

section HospitalMaxEntropy

private lemma negMulLog_add_sub_negMulLog_of_pos {p₁ p₂ : ℝ} (hu_pos : 0 < p₁ + p₂) :
    Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂) =
      (p₁ + p₂) * Real.binEntropy (p₁ / (p₁ + p₂)) := by
  set u : ℝ := p₁ + p₂
  set t : ℝ := p₁ / u
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have h1 : p₁ = u * t := by dsimp only [t]; exact (mul_div_cancel₀ p₁ hu_ne).symm
  have h2 : p₂ = u * (1 - t) := by
    dsimp only [t]
    rw [mul_sub, mul_one, mul_div_cancel₀ p₁ hu_ne]
    dsimp only [u]
    ring
  calc Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog u
      = Real.negMulLog (u * t) + Real.negMulLog (u * (1 - t)) - Real.negMulLog u := by
        rw [← h1, ← h2]
    _ = (t * Real.negMulLog u + u * Real.negMulLog t) +
          ((1 - t) * Real.negMulLog u + u * Real.negMulLog (1 - t)) - Real.negMulLog u := by
        rw [Real.negMulLog_mul, Real.negMulLog_mul]
    _ = u * (Real.negMulLog t + Real.negMulLog (1 - t)) := by ring
    _ = u * Real.binEntropy t := by rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Shannon's grouping identity for the three-state hospital distribution when `0 < p₁ + p₂`. -/
theorem hospitalPMF_shannonEntropy_eq_binEntropy_of_pos (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hu : 0 < p₁ + p₂) :
    pmfShannonEntropyReal (hospitalPMF p₁ p₂ hp₁ hp₂ hp) =
      Real.binEntropy (p₁ + p₂) + (p₁ + p₂) * Real.binEntropy (p₁ / (p₁ + p₂)) := by
  have hid := negMulLog_add_sub_negMulLog_of_pos hu
  rw [hospitalPMF_shannonEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (p₁ + p₂)]
  have hsub : 1 - p₁ - p₂ = 1 - (p₁ + p₂) := by ring
  rw [hsub]
  linarith

/-- When `p₁ + p₂ = 0`, the hospital distribution concentrates on outcome `2` and has zero
Shannon entropy. -/
theorem hospitalPMF_shannonEntropy_eq_zero_of_add_eq_zero {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) (hu : p₁ + p₂ = 0) :
    pmfShannonEntropyReal (hospitalPMF p₁ p₂ hp₁ hp₂ hp) = 0 := by
  have hp10 : p₁ = 0 := by linarith
  have hp20 : p₂ = 0 := by linarith
  rw [hospitalPMF_shannonEntropy, hp10, hp20]
  simp

/-- Unconditional grouped form of the hospital structured entropy:
`H(Y_Z) = binEntropy (p₁ + p₂) + q₁ * (negMulLog p₁ + negMulLog p₂ - negMulLog (p₁ + p₂))`. -/
theorem hospitalStructuredEntropy_eq_binEntropy_add (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀ hq₁) =
      Real.binEntropy (p₁ + p₂) +
        q₁ * (Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂)) := by
  rw [hospitalStructuredEntropy_eq, hospitalPMF_shannonEntropy,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsub : 1 - p₁ - p₂ = 1 - (p₁ + p₂) := by ring
  rw [hsub]
  ring

private lemma negMulLog_add_sub_negMulLog_le {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂) ≤
      (p₁ + p₂) * Real.log 2 := by
  rcases eq_or_lt_of_le (add_nonneg hp₁ hp₂) with hu0 | hu_pos
  · have hp10 : p₁ = 0 := by linarith
    have hp20 : p₂ = 0 := by linarith
    simp [hp10, hp20]
  · rw [negMulLog_add_sub_negMulLog_of_pos hu_pos]
    exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two hu_pos.le

private lemma negMulLog_add_sub_negMulLog_eq_iff {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂) = (p₁ + p₂) * Real.log 2 ↔
      p₁ = p₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (add_nonneg hp₁ hp₂) with hu0 | hu_pos
    · linarith
    · rw [negMulLog_add_sub_negMulLog_of_pos hu_pos] at heq
      have hbin : Real.binEntropy (p₁ / (p₁ + p₂)) = Real.log 2 :=
        mul_left_cancel₀ hu_pos.ne' heq
      have ht : p₁ / (p₁ + p₂) = 2⁻¹ := Real.binEntropy_eq_log_two.1 hbin
      rw [div_eq_iff hu_pos.ne'] at ht
      linarith
  · subst h
    rcases eq_or_lt_of_le hp₁ with rfl | hp_pos
    · simp
    · have hu_pos : 0 < p₁ + p₁ := add_pos hp_pos hp_pos
      rw [negMulLog_add_sub_negMulLog_of_pos hu_pos]
      have hdiv : p₁ / (p₁ + p₁) = 2⁻¹ := by
        rw [div_eq_iff hu_pos.ne']
        ring
      rw [hdiv, Real.binEntropy_two_inv]

/-- Optimal coordinate probability `p₁ = p₂ = 1 / (2 * (1 + 2 ^ (-q₁)))` maximizing the
hospital structured entropy for weight `q₁`. -/
def hospitalMaxParam (q₁ : ℝ) : ℝ :=
  1 / (2 * (1 + (2 : ℝ) ^ (-q₁)))

/-- Definitional unfolding of `hospitalMaxParam`. -/
lemma hospitalMaxParam_def (q₁ : ℝ) :
    hospitalMaxParam q₁ = 1 / (2 * (1 + (2 : ℝ) ^ (-q₁))) := by rfl

/-- `hospitalMaxParam q₁` is strictly positive for all `q₁ : ℝ`. -/
theorem hospitalMaxParam_pos (q₁ : ℝ) : 0 < hospitalMaxParam q₁ := by
  rw [hospitalMaxParam_def]
  have h2 : 0 < (2 : ℝ) ^ (-q₁) := Real.rpow_pos_of_pos zero_lt_two (-q₁)
  positivity

/-- `hospitalMaxParam q₁` is nonnegative for all `q₁ : ℝ`. -/
theorem hospitalMaxParam_nonneg (q₁ : ℝ) : 0 ≤ hospitalMaxParam q₁ :=
  (hospitalMaxParam_pos q₁).le

/-- Twice `hospitalMaxParam q₁` equals `1 / (1 + 2 ^ (-q₁))`, and hence `2 ^ q₁ / (1 + 2 ^ q₁)`.
-/
theorem two_mul_hospitalMaxParam_eq (q₁ : ℝ) :
    2 * hospitalMaxParam q₁ = (2 : ℝ) ^ q₁ / (1 + (2 : ℝ) ^ q₁) := by
  rw [hospitalMaxParam_def, Real.rpow_neg zero_le_two]
  have hpos : 0 < (2 : ℝ) ^ q₁ := Real.rpow_pos_of_pos zero_lt_two q₁
  field_simp
  ring

/-- Twice `hospitalMaxParam q₁` is strictly less than `1`. -/
theorem two_mul_hospitalMaxParam_lt_one (q₁ : ℝ) : 2 * hospitalMaxParam q₁ < 1 := by
  rw [two_mul_hospitalMaxParam_eq]
  have hpos : 0 < (2 : ℝ) ^ q₁ := Real.rpow_pos_of_pos zero_lt_two q₁
  rw [div_lt_one (by linarith)]
  linarith

/-- `hospitalMaxParam q₁ + hospitalMaxParam q₁ ≤ 1` for all `q₁ : ℝ`. -/
theorem hospitalMaxParam_add_self_le_one (q₁ : ℝ) :
    hospitalMaxParam q₁ + hospitalMaxParam q₁ ≤ 1 := by
  linarith [two_mul_hospitalMaxParam_lt_one q₁]

private lemma binEntropy_add_mul_log_two_gap (u q₁ : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let r := 2 * hospitalMaxParam q₁
    Real.log (1 + (2 : ℝ) ^ q₁) - (Real.binEntropy u + q₁ * u * Real.log 2) =
      u * Real.log (u / r) + (1 - u) * Real.log ((1 - u) / (1 - r)) := by
  intro r
  have hr_eq : r = (2 : ℝ) ^ q₁ / (1 + (2 : ℝ) ^ q₁) := two_mul_hospitalMaxParam_eq q₁
  have hpow : 0 < (2 : ℝ) ^ q₁ := Real.rpow_pos_of_pos zero_lt_two q₁
  have hden : 0 < 1 + (2 : ℝ) ^ q₁ := by linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_lt : r < 1 := two_mul_hospitalMaxParam_lt_one q₁
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt
  have h1r_eq : 1 - r = 1 / (1 + (2 : ℝ) ^ q₁) := by
    rw [hr_eq]
    field_simp
    ring
  have hlog_1p : Real.log (1 + (2 : ℝ) ^ q₁) = -Real.log (1 - r) := by
    rw [h1r_eq, one_div, Real.log_inv, neg_neg]
  have hq_log2 : q₁ * Real.log 2 = Real.log r - Real.log (1 - r) := by
    have hdiv : r / (1 - r) = (2 : ℝ) ^ q₁ := by
      nth_rewrite 1 [hr_eq]
      rw [h1r_eq]
      field_simp
    rw [← Real.log_div hr_pos.ne' h1r_pos.ne', hdiv, Real.log_rpow zero_lt_two q₁, mul_comm]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp [hlog_1p]
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp [hlog_1p, hq_log2]
    ring
  · have h1u_pos : 0 < 1 - u := sub_pos.2 hu_lt
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog,
      Real.log_div hu_pos.ne' hr_pos.ne', Real.log_div h1u_pos.ne' h1r_pos.ne',
      hlog_1p, show q₁ * u * Real.log 2 = u * (q₁ * Real.log 2) by ring, hq_log2]
    ring

private lemma binEntropy_add_mul_log_two_le (u q₁ : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.binEntropy u + q₁ * u * Real.log 2 ≤ Real.log (1 + (2 : ℝ) ^ q₁) := by
  set r := 2 * hospitalMaxParam q₁
  have hr_pos : 0 < r := mul_pos two_pos (hospitalMaxParam_pos q₁)
  have h1r_pos : 0 < 1 - r := sub_pos.2 (two_mul_hospitalMaxParam_lt_one q₁)
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu1
  have hga := Real.self_sub_one_le_mul_log (div_nonneg hu0 hr_pos.le)
  have hgb := Real.self_sub_one_le_mul_log (div_nonneg h1u h1r_pos.le)
  have ha := mul_le_mul_of_nonneg_left hga hr_pos.le
  have hb := mul_le_mul_of_nonneg_left hgb h1r_pos.le
  have ha1 : r * (u / r - 1) = u - r := by field_simp
  have ha2 : r * (u / r * Real.log (u / r)) = u * Real.log (u / r) := by field_simp
  have hb1 : (1 - r) * ((1 - u) / (1 - r) - 1) = (1 - u) - (1 - r) := by field_simp
  have hb2 : (1 - r) * ((1 - u) / (1 - r) * Real.log ((1 - u) / (1 - r))) =
      (1 - u) * Real.log ((1 - u) / (1 - r)) := by field_simp
  rw [ha1, ha2] at ha
  rw [hb1, hb2] at hb
  have hgap := binEntropy_add_mul_log_two_gap u q₁ hu0 hu1
  dsimp only at hgap
  linarith

private lemma binEntropy_add_mul_log_two_eq_iff (u q₁ : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.binEntropy u + q₁ * u * Real.log 2 = Real.log (1 + (2 : ℝ) ^ q₁) ↔
      u = 2 * hospitalMaxParam q₁ := by
  set r := 2 * hospitalMaxParam q₁
  have hr_pos : 0 < r := mul_pos two_pos (hospitalMaxParam_pos q₁)
  have h1r_pos : 0 < 1 - r := sub_pos.2 (two_mul_hospitalMaxParam_lt_one q₁)
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu1
  have hgap := binEntropy_add_mul_log_two_gap u q₁ hu0 hu1
  dsimp only at hgap
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hdiv_ne : u / r ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hr_pos.ne').1 h1)
    have hga := Real.self_sub_one_lt_mul_log (div_nonneg hu0 hr_pos.le) hdiv_ne
    have hgb := Real.self_sub_one_le_mul_log (div_nonneg h1u h1r_pos.le)
    have ha := mul_lt_mul_of_pos_left hga hr_pos
    have hb := mul_le_mul_of_nonneg_left hgb h1r_pos.le
    have ha1 : r * (u / r - 1) = u - r := by field_simp
    have ha2 : r * (u / r * Real.log (u / r)) = u * Real.log (u / r) := by field_simp
    have hb1 : (1 - r) * ((1 - u) / (1 - r) - 1) = (1 - u) - (1 - r) := by field_simp
    have hb2 : (1 - r) * ((1 - u) / (1 - r) * Real.log ((1 - u) / (1 - r))) =
        (1 - u) * Real.log ((1 - u) / (1 - r)) := by field_simp
    rw [ha1, ha2] at ha
    rw [hb1, hb2] at hb
    linarith
  · have hr_ne : 2 * hospitalMaxParam q₁ ≠ 0 := hr_pos.ne'
    have h1r_ne : 1 - 2 * hospitalMaxParam q₁ ≠ 0 := h1r_pos.ne'
    rw [h, div_self hr_ne, div_self h1r_ne, Real.log_one, mul_zero, mul_zero, add_zero] at hgap
    rw [h]
    linarith

/-- Exact value of the hospital structured entropy at the symmetric parameter
`p₁ = p₂ = hospitalMaxParam q₁`, equal to `Real.log (1 + 2 ^ q₁)`. -/
theorem hospitalStructuredEntropy_at_hospitalMaxParam (q₁ : ℝ) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy
      (hospitalPMF (hospitalMaxParam q₁) (hospitalMaxParam q₁)
        (hospitalMaxParam_nonneg q₁) (hospitalMaxParam_nonneg q₁)
        (hospitalMaxParam_add_self_le_one q₁))
      (hospitalPartitionPMF q₁ hq₀ hq₁) = Real.log (1 + (2 : ℝ) ^ q₁) := by
  rw [hospitalStructuredEntropy_eq_binEntropy_add,
    (negMulLog_add_sub_negMulLog_eq_iff (hospitalMaxParam_nonneg q₁)
      (hospitalMaxParam_nonneg q₁)).2 rfl]
  have h2 : hospitalMaxParam q₁ + hospitalMaxParam q₁ = 2 * hospitalMaxParam q₁ := by ring
  rw [h2]
  have h := (binEntropy_add_mul_log_two_eq_iff (2 * hospitalMaxParam q₁) q₁
    (mul_nonneg zero_le_two (hospitalMaxParam_nonneg q₁))
    (two_mul_hospitalMaxParam_lt_one q₁).le).2 rfl
  linarith

/-- Global upper bound on the hospital structured entropy for every probability vector `(p₁, p₂)`
and weight `q₁ ∈ [0, 1]`. -/
theorem hospitalStructuredEntropy_le_log (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀ hq₁) ≤
      Real.log (1 + (2 : ℝ) ^ q₁) := by
  rw [hospitalStructuredEntropy_eq_binEntropy_add]
  have h1 := mul_le_mul_of_nonneg_left (negMulLog_add_sub_negMulLog_le hp₁ hp₂) hq₀
  have h2 := binEntropy_add_mul_log_two_le (p₁ + p₂) q₁ (add_nonneg hp₁ hp₂) hp
  linarith

/-- Global optimality of `(hospitalMaxParam q₁, hospitalMaxParam q₁)` for maximizing hospital
structured entropy at weight `q₁ ∈ [0, 1]`. -/
theorem hospitalStructuredEntropy_le_hospitalMaxParam (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀ hq₁) ≤
      pmfStructuredEntropy
        (hospitalPMF (hospitalMaxParam q₁) (hospitalMaxParam q₁)
          (hospitalMaxParam_nonneg q₁) (hospitalMaxParam_nonneg q₁)
          (hospitalMaxParam_add_self_le_one q₁))
        (hospitalPartitionPMF q₁ hq₀ hq₁) := by
  rw [hospitalStructuredEntropy_at_hospitalMaxParam]
  exact hospitalStructuredEntropy_le_log p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁

/-- Strict uniqueness of the global maximizer when `0 < q₁ ≤ 1`: the maximum
`Real.log (1 + 2 ^ q₁)` is attained if and only if `p₁ = p₂ = hospitalMaxParam q₁`. -/
theorem hospitalStructuredEntropy_eq_log_iff (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 < q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀.le hq₁) =
        Real.log (1 + (2 : ℝ) ^ q₁) ↔
      p₁ = hospitalMaxParam q₁ ∧ p₂ = hospitalMaxParam q₁ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [hospitalStructuredEntropy_eq_binEntropy_add] at heq
    have hle1 := mul_le_mul_of_nonneg_left (negMulLog_add_sub_negMulLog_le hp₁ hp₂) hq₀.le
    have hle2 := binEntropy_add_mul_log_two_le (p₁ + p₂) q₁ (add_nonneg hp₁ hp₂) hp
    have heq1 : q₁ * (Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂)) =
        q₁ * ((p₁ + p₂) * Real.log 2) := by linarith
    have heq2 : Real.binEntropy (p₁ + p₂) + q₁ * (p₁ + p₂) * Real.log 2 =
        Real.log (1 + (2 : ℝ) ^ q₁) := by linarith
    have hp12 : p₁ = p₂ :=
      (negMulLog_add_sub_negMulLog_eq_iff hp₁ hp₂).1 (mul_left_cancel₀ hq₀.ne' heq1)
    have hsum : p₁ + p₂ = 2 * hospitalMaxParam q₁ :=
      (binEntropy_add_mul_log_two_eq_iff (p₁ + p₂) q₁ (add_nonneg hp₁ hp₂) hp).1 heq2
    constructor <;> linarith
  · subst h1 h2
    exact hospitalStructuredEntropy_at_hospitalMaxParam q₁ hq₀.le hq₁

/-- Uniqueness of the global maximizer for `0 < q₁ ≤ 1` in comparison form. -/
theorem hospitalStructuredEntropy_eq_hospitalMaxParam_iff (p₁ p₂ q₁ : ℝ) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ ≤ 1) (hq₀ : 0 < q₁) (hq₁ : q₁ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp) (hospitalPartitionPMF q₁ hq₀.le hq₁) =
        pmfStructuredEntropy
          (hospitalPMF (hospitalMaxParam q₁) (hospitalMaxParam q₁)
            (hospitalMaxParam_nonneg q₁) (hospitalMaxParam_nonneg q₁)
            (hospitalMaxParam_add_self_le_one q₁))
          (hospitalPartitionPMF q₁ hq₀.le hq₁) ↔
      p₁ = hospitalMaxParam q₁ ∧ p₂ = hospitalMaxParam q₁ := by
  rw [hospitalStructuredEntropy_at_hospitalMaxParam]
  exact hospitalStructuredEntropy_eq_log_iff p₁ p₂ q₁ hp₁ hp₂ hp hq₀ hq₁

/-- At `q₁ = 1`, the optimal parameter evaluates to `1 / 3` (uniform `(1/3, 1/3, 1/3)`). -/
@[simp]
theorem hospitalMaxParam_one : hospitalMaxParam 1 = 1 / 3 := by
  rw [hospitalMaxParam_def, Real.rpow_neg zero_le_two, Real.rpow_one]
  norm_num

/-- At `q₁ = 1`, the remaining probability `1 - 2 * hospitalMaxParam 1` equals `1 / 3`. -/
theorem one_sub_two_mul_hospitalMaxParam_one : 1 - 2 * hospitalMaxParam 1 = 1 / 3 := by
  rw [hospitalMaxParam_one]
  norm_num

/-- At `q₁ = 0`, `hospitalMaxParam 0` evaluates to `1 / 4`. -/
@[simp]
theorem hospitalMaxParam_zero : hospitalMaxParam 0 = 1 / 4 := by
  rw [hospitalMaxParam_def, neg_zero, Real.rpow_zero]
  norm_num

/-- As `q₁ → 0`, `hospitalMaxParam q₁ → 1 / 4`. -/
theorem tendsto_hospitalMaxParam_zero :
    Filter.Tendsto hospitalMaxParam (nhds 0) (nhds (1 / 4)) := by
  have hcont : ContinuousAt hospitalMaxParam 0 := by
    have hrpow : ContinuousAt (fun q : ℝ ↦ (2 : ℝ) ^ (-q)) 0 :=
      (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := -(0 : ℝ)) two_ne_zero).comp
        continuous_neg.continuousAt
    have hden : ContinuousAt (fun q : ℝ ↦ 2 * (1 + (2 : ℝ) ^ (-q))) 0 :=
      continuousAt_const.mul (continuousAt_const.add hrpow)
    have hne : 2 * (1 + (2 : ℝ) ^ (-(0 : ℝ))) ≠ 0 := by
      rw [neg_zero, Real.rpow_zero]
      norm_num
    have hfn : hospitalMaxParam = fun q₁ : ℝ ↦ 1 / (2 * (1 + (2 : ℝ) ^ (-q₁))) := rfl
    rw [hfn]
    exact continuousAt_const.div hden hne
  simpa [hospitalMaxParam_zero] using hcont.tendsto

/-- As `q₁ → 0`, the probability `1 - 2 * hospitalMaxParam q₁` of outcome `2` converges to `1 / 2`.
-/
theorem tendsto_one_sub_two_mul_hospitalMaxParam_zero :
    Filter.Tendsto (fun q₁ ↦ 1 - 2 * hospitalMaxParam q₁) (nhds 0) (nhds (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_hospitalMaxParam_zero)
  convert h using 2
  norm_num

/-- At `q₁ = 0`, the hospital structured entropy equals `Real.binEntropy (p₁ + p₂)`. -/
theorem hospitalStructuredEntropy_zero (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp)
        (hospitalPartitionPMF 0 le_rfl zero_le_one) = Real.binEntropy (p₁ + p₂) := by
  rw [hospitalStructuredEntropy_eq]
  ring

/-- At `q₁ = 0`, the hospital structured entropy is bounded above by `Real.log 2`. -/
theorem hospitalStructuredEntropy_zero_le_log_two (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp)
        (hospitalPartitionPMF 0 le_rfl zero_le_one) ≤ Real.log 2 := by
  rw [hospitalStructuredEntropy_zero]
  exact Real.binEntropy_le_log_two

/-- At `q₁ = 0`, the hospital structured entropy attains `Real.log 2` if and only if
`p₁ + p₂ = 1 / 2`. -/
theorem hospitalStructuredEntropy_zero_eq_log_two_iff (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp : p₁ + p₂ ≤ 1) :
    pmfStructuredEntropy (hospitalPMF p₁ p₂ hp₁ hp₂ hp)
        (hospitalPartitionPMF 0 le_rfl zero_le_one) = Real.log 2 ↔ p₁ + p₂ = 1 / 2 := by
  rw [hospitalStructuredEntropy_zero, Real.binEntropy_eq_log_two, one_div]

/-- At `q₁ = 0`, the distribution `(1/4, 1/4, 1/2)` attains the maximum `Real.log 2`. -/
theorem hospitalStructuredEntropy_zero_quarter :
    pmfStructuredEntropy
        (hospitalPMF (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num))
        (hospitalPartitionPMF 0 le_rfl zero_le_one) = Real.log 2 :=
  (hospitalStructuredEntropy_zero_eq_log_two_iff (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

end HospitalMaxEntropy

end Papers.arxiv_2206_07122

end
