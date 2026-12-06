module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tamás Erdélyi, "On the oscillation of the modulus of the Rudin-Shapiro polynomials around the
   middle of their ranges", arXiv:2210.04385v3, https://arxiv.org/abs/2210.04385. Original paper
   copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2210_04385.RudinShapiro
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Set.Card

/-!
# Compiled-Source Counterexamples (`arXiv:2210.04385v3`)

Formal disproofs on genuine Rudin–Shapiro carriers verifying the two domain repairs in
Tamás Erdélyi's `RS25.tex` (`arXiv:2210.04385v3`, dated September 29, 2025):

1. **Zero-count upper bound at `k = 0` (Lemma 3.3)**: without `k ≥ 1`, at `k = 0` (`n = 1`) both
   `R_0^P(t) - 1 ≡ 0` and `R_0^Q(t) - 1 ≡ 0` vanish identically on `[0, 4] ⊂ [0, 2π)` and
   `[0, 2π]` (infinite zero set, and four explicit zeros `{0, 1, 2, 3} ⊆ [0, 4] ⊂ [0, 2π)` exceed
   both `4 / π` and `2`). Repaired in `Lemmas.lean` with `1 ≤ k`.
2. **Quarter-shifted zero-count bound at `k = 2` (Lemma 3.4)**: without `k ≥ 3`, at `k = 2`
   (`n = 4`, `k - 2 = 0`) both `R_0^P(t) - 1 ≡ 0` and `R_0^Q(t) - 1 ≡ 0` vanish identically on
   `[0, 2π]` (infinite zero set, and ten explicit zeros `{m / 2 | m < 10} ⊆ [0, 2π]` exceed the
   stated upper bound `2 + (4 / π) √(8 log 4)`). Repaired in `Lemmas.lean` with `3 ≤ k`.

The module also retains `not_rudinShapiroQ_eval_neg_without_sign` (with `k = 2`, `z = 1`) as a
sanity check that the `(-1) ^ (k + 1)` sign factor already present in `RS25.tex` Section 1
cannot be omitted.

## Main declarations

- `Papers.«arxiv-2210.04385».rudinShapiroQ_two_eval_neg_one`,
  `Papers.«arxiv-2210.04385».rudinShapiroP_two_eval_one`,
  `Papers.«arxiv-2210.04385».not_rudinShapiroQ_eval_neg_without_sign`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_zero_sub_eq_zero`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_zero_sub_eq_zero`,
  `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqP_zero_sub`,
  `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqQ_zero_sub`,
  `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqP_zero_sub_lt_two_pi`,
  `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqQ_zero_sub_lt_two_pi`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound_lt_two_pi`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound_lt_two_pi`
- `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqP_two_sub_quarter`,
  `Papers.«arxiv-2210.04385».infinite_zeroSet_rudinShapiroModSqQ_two_sub_quarter`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqP_two_quarter_gt_bound`,
  `Papers.«arxiv-2210.04385».exists_finset_zeroSet_rudinShapiroModSqQ_two_quarter_gt_bound`

## Source correspondence

- `RS25.tex`:
  - Section 3 (Lemma 3.3): `infinite_zeroSet_rudinShapiroModSqP_zero_sub`,
    `infinite_zeroSet_rudinShapiroModSqQ_zero_sub`,
    `infinite_zeroSet_rudinShapiroModSqP_zero_sub_lt_two_pi`,
    `infinite_zeroSet_rudinShapiroModSqQ_zero_sub_lt_two_pi`,
    `exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound`,
    `exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound`,
    `exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound_lt_two_pi`,
    `exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound_lt_two_pi`.
  - Section 3 (Lemma 3.4): `infinite_zeroSet_rudinShapiroModSqP_two_sub_quarter`,
    `infinite_zeroSet_rudinShapiroModSqQ_two_sub_quarter`,
    `exists_finset_zeroSet_rudinShapiroModSqP_two_quarter_gt_bound`,
    `exists_finset_zeroSet_rudinShapiroModSqQ_two_quarter_gt_bound`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_2210_04385

/-- Explicit value `Q_2(-1) = -2`. -/
theorem rudinShapiroQ_two_eval_neg_one : (rudinShapiroQ 2).eval (-1) = -2 := by
  simp only [rudinShapiroQ_succ, rudinShapiroP_succ, rudinShapiroP_zero, rudinShapiroQ_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-- Explicit value `P_2(1) = 2`. -/
theorem rudinShapiroP_two_eval_one : (rudinShapiroP 2).eval 1 = 2 := by
  simp only [rudinShapiroP_succ, rudinShapiroQ_succ, rudinShapiroP_zero, rudinShapiroQ_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-- Counterexample refuting the un-signed reciprocal identity: at `k = 2` and `z = 1 ∈ ∂D`,
`Q_2(-1) = -2 ≠ 2 = 1 ^ (2 ^ 2 - 1) * P_2(1⁻¹)`. -/
theorem not_rudinShapiroQ_eval_neg_without_sign :
    ¬ (∀ k : ℕ, ∀ z : ℂ, ‖z‖ = 1 →
        (rudinShapiroQ k).eval (-z) = z ^ (2 ^ k - 1) * (rudinShapiroP k).eval z⁻¹) := by
  intro h
  have h2 := h 2 1 norm_one
  rw [rudinShapiroQ_two_eval_neg_one, inv_one, rudinShapiroP_two_eval_one] at h2
  norm_num at h2

/-- At `k = 0`, `R_0^P(t) - 2 ^ 0 = 0` identically for all `t : ℝ`. -/
theorem rudinShapiroModSqP_zero_sub_eq_zero (t : ℝ) :
    rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0 := by
  simp [rudinShapiroModSqP_def]

/-- At `k = 0`, `R_0^Q(t) - 2 ^ 0 = 0` identically for all `t : ℝ`. -/
theorem rudinShapiroModSqQ_zero_sub_eq_zero (t : ℝ) :
    rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0 := by
  simp [rudinShapiroModSqQ_def]

/-- At `k = 0`, `R_0^P(t) - 1` has infinitely many zeros on `[0, 2π]`. -/
theorem infinite_zeroSet_rudinShapiroModSqP_zero_sub :
    {t ∈ Set.Icc 0 (2 * Real.pi) | rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0}.Infinite := by
  have heq : {t ∈ Set.Icc 0 (2 * Real.pi) | rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0} =
      Set.Icc 0 (2 * Real.pi) := by
    ext t
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro _
    exact rudinShapiroModSqP_zero_sub_eq_zero t
  rw [heq]
  exact Set.Icc_infinite Real.two_pi_pos

/-- At `k = 0`, `R_0^Q(t) - 1` has infinitely many zeros on `[0, 2π]`. -/
theorem infinite_zeroSet_rudinShapiroModSqQ_zero_sub :
    {t ∈ Set.Icc 0 (2 * Real.pi) | rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0}.Infinite := by
  have heq : {t ∈ Set.Icc 0 (2 * Real.pi) | rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0} =
      Set.Icc 0 (2 * Real.pi) := by
    ext t
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro _
    exact rudinShapiroModSqQ_zero_sub_eq_zero t
  rw [heq]
  exact Set.Icc_infinite Real.two_pi_pos

/-- Explicit 4-point zero subset in `[0, 2π]` exceeding the stated `k = 0` upper bound for
`R_0^P(t) - 1`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Icc 0 (2 * Real.pi) ∧ rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0) ∧
      (2 ^ 0 : ℝ) * (2 * Real.pi - 0) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ 0 : ℝ) * Real.log (2 ^ 0 : ℝ)) <
        (S.card : ℝ) := by
  let S : Finset ℝ := (Finset.range 4).image (fun m : ℕ ↦ (m : ℝ))
  refine ⟨S, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    have hm_lt : m < 4 := Finset.mem_range.mp hm
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
    exact ⟨⟨Nat.cast_nonneg m, by linarith [Real.pi_gt_three]⟩,
      rudinShapiroModSqP_zero_sub_eq_zero m⟩
  · have hcard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    rw [hcard]
    simp only [pow_zero, one_mul, sub_zero, Real.log_one, mul_zero, Real.sqrt_zero]
    rw [show 2 * Real.pi / Real.pi = 2 from by field_simp [Real.pi_ne_zero]]
    norm_num

/-- Explicit 4-point zero subset in `[0, 2π]` exceeding the stated `k = 0` upper bound for
`R_0^Q(t) - 1`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Icc 0 (2 * Real.pi) ∧ rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0) ∧
      (2 ^ 0 : ℝ) * (2 * Real.pi - 0) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ 0 : ℝ) * Real.log (2 ^ 0 : ℝ)) <
        (S.card : ℝ) := by
  obtain ⟨S, hmem, hlt⟩ := exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound
  refine ⟨S, fun t ht ↦ ?_, hlt⟩
  exact ⟨(hmem t ht).1, rudinShapiroModSqQ_zero_sub_eq_zero t⟩

/-- At `k = 0`, `R_0^P(t) - 1` has infinitely many zeros on `[0, 4] ⊂ [0, 2π)`. -/
theorem infinite_zeroSet_rudinShapiroModSqP_zero_sub_lt_two_pi :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β < 2 * Real.pi ∧
      {t ∈ Set.Icc α β | rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0}.Infinite := by
  refine ⟨0, 4, le_rfl, by norm_num, by linarith [Real.pi_gt_three], ?_⟩
  have heq : {t ∈ Set.Icc (0 : ℝ) 4 | rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0} =
      Set.Icc (0 : ℝ) 4 := by
    ext t
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro _
    exact rudinShapiroModSqP_zero_sub_eq_zero t
  rw [heq]
  exact Set.Icc_infinite (by norm_num)

/-- At `k = 0`, `R_0^Q(t) - 1` has infinitely many zeros on `[0, 4] ⊂ [0, 2π)`. -/
theorem infinite_zeroSet_rudinShapiroModSqQ_zero_sub_lt_two_pi :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β < 2 * Real.pi ∧
      {t ∈ Set.Icc α β | rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0}.Infinite := by
  refine ⟨0, 4, le_rfl, by norm_num, by linarith [Real.pi_gt_three], ?_⟩
  have heq : {t ∈ Set.Icc (0 : ℝ) 4 | rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0} =
      Set.Icc (0 : ℝ) 4 := by
    ext t
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro _
    exact rudinShapiroModSqQ_zero_sub_eq_zero t
  rw [heq]
  exact Set.Icc_infinite (by norm_num)

/-- Explicit 4-point zero subset in `[0, 4] ⊂ [0, 2π)` exceeding the stated `k = 0` upper bound
for `R_0^P(t) - 1`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound_lt_two_pi :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β < 2 * Real.pi ∧
      ∃ S : Finset ℝ,
        (∀ t ∈ S, t ∈ Set.Icc α β ∧ rudinShapiroModSqP 0 t - (2 ^ 0 : ℝ) = 0) ∧
        (2 ^ 0 : ℝ) * (β - α) / Real.pi +
            (8 / Real.pi) * Real.sqrt (2 * (2 ^ 0 : ℝ) * Real.log (2 ^ 0 : ℝ)) <
          (S.card : ℝ) := by
  let S : Finset ℝ := (Finset.range 4).image (fun m : ℕ ↦ (m : ℝ))
  refine ⟨0, 4, le_rfl, by norm_num, by linarith [Real.pi_gt_three], S, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    have hm_lt : m < 4 := Finset.mem_range.mp hm
    have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
    exact ⟨⟨Nat.cast_nonneg m, hm_le⟩, rudinShapiroModSqP_zero_sub_eq_zero m⟩
  · have hcard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    rw [hcard]
    simp only [pow_zero, one_mul, sub_zero, Real.log_one, mul_zero, Real.sqrt_zero, add_zero]
    rw [div_lt_iff₀ Real.pi_pos]
    norm_num
    linarith [Real.pi_gt_three]

/-- Explicit 4-point zero subset in `[0, 4] ⊂ [0, 2π)` exceeding the stated `k = 0` upper bound
for `R_0^Q(t) - 1`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound_lt_two_pi :
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β < 2 * Real.pi ∧
      ∃ S : Finset ℝ,
        (∀ t ∈ S, t ∈ Set.Icc α β ∧ rudinShapiroModSqQ 0 t - (2 ^ 0 : ℝ) = 0) ∧
        (2 ^ 0 : ℝ) * (β - α) / Real.pi +
            (8 / Real.pi) * Real.sqrt (2 * (2 ^ 0 : ℝ) * Real.log (2 ^ 0 : ℝ)) <
          (S.card : ℝ) := by
  obtain ⟨α, β, hα, hαβ, hβ, S, hmem, hlt⟩ :=
    exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound_lt_two_pi
  refine ⟨α, β, hα, hαβ, hβ, S, fun t ht ↦ ?_, hlt⟩
  exact ⟨(hmem t ht).1, rudinShapiroModSqQ_zero_sub_eq_zero t⟩

/-- At `k = 2`, `R_{2-2}^P(t) - 4 / 4` has infinitely many zeros on `[0, 2π]`. -/
theorem infinite_zeroSet_rudinShapiroModSqP_two_sub_quarter :
    {t ∈ Set.Icc 0 (2 * Real.pi) |
      rudinShapiroModSqP (2 - 2) t - (2 ^ 2 : ℝ) / 4 = 0}.Infinite := by
  simpa [Nat.sub_self, show (2 ^ 2 : ℝ) / 4 = (2 ^ 0 : ℝ) by norm_num] using
    infinite_zeroSet_rudinShapiroModSqP_zero_sub

/-- At `k = 2`, `R_{2-2}^Q(t) - 4 / 4` has infinitely many zeros on `[0, 2π]`. -/
theorem infinite_zeroSet_rudinShapiroModSqQ_two_sub_quarter :
    {t ∈ Set.Icc 0 (2 * Real.pi) |
      rudinShapiroModSqQ (2 - 2) t - (2 ^ 2 : ℝ) / 4 = 0}.Infinite := by
  simpa [Nat.sub_self, show (2 ^ 2 : ℝ) / 4 = (2 ^ 0 : ℝ) by norm_num] using
    infinite_zeroSet_rudinShapiroModSqQ_zero_sub

private lemma two_add_four_div_pi_sqrt_eight_log_four_lt_ten :
    (2 ^ 2 : ℝ) * (2 * Real.pi - 0) / (4 * Real.pi) +
        (4 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) <
      (10 : ℝ) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv : (2 ^ 2 : ℝ) * (2 * Real.pi - 0) / (4 * Real.pi) = 2 := by
    rw [sub_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hlog4 : Real.log (2 ^ 2 : ℝ) < 1.4 := by
    have h4 : (2 ^ 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := rfl
    rw [h4, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hsqrt : Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) < 4 := by
    have h16 : 2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ) < 4 ^ 2 := by
      norm_num at hlog4 ⊢
      linarith
    exact (Real.sqrt_lt' (by norm_num)).mpr h16
  have hpi_inv : 4 / Real.pi < 4 / 3 := by gcongr
  have hterm : (4 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) <
      (4 / 3 : ℝ) * 4 :=
    mul_lt_mul' hpi_inv.le hsqrt (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- Explicit 10-point zero subset in `[0, 2π]` exceeding the stated `k = 2` quarter-shifted upper
bound for `R_{2-2}^P(t) - 4 / 4`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqP_two_quarter_gt_bound :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Icc 0 (2 * Real.pi) ∧
          rudinShapiroModSqP (2 - 2) t - (2 ^ 2 : ℝ) / 4 = 0) ∧
      (2 ^ 2 : ℝ) * (2 * Real.pi - 0) / (4 * Real.pi) +
          (4 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) <
        (S.card : ℝ) := by
  let S : Finset ℝ := (Finset.range 10).image (fun m : ℕ ↦ (m : ℝ) / 2)
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℝ) / 2) := fun a b hab ↦ by
    dsimp only at hab
    exact Nat.cast_injective (show (a : ℝ) = b by linarith)
  refine ⟨S, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨m, hm, rfl⟩ := ht
    have hm_lt : m < 10 := Finset.mem_range.mp hm
    have hm_le : (m : ℝ) / 2 ≤ 9 / 2 := by
      have : (m : ℝ) ≤ 9 := by exact_mod_cast (by omega : m ≤ 9)
      linarith
    refine ⟨⟨by positivity, by linarith [Real.pi_gt_three]⟩, ?_⟩
    simpa [Nat.sub_self, show (2 ^ 2 : ℝ) / 4 = (2 ^ 0 : ℝ) by norm_num] using
      rudinShapiroModSqP_zero_sub_eq_zero ((m : ℝ) / 2)
  · have hcard : S.card = 10 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [hcard]
    simpa using two_add_four_div_pi_sqrt_eight_log_four_lt_ten

/-- Explicit 10-point zero subset in `[0, 2π]` exceeding the stated `k = 2` quarter-shifted upper
bound for `R_{2-2}^Q(t) - 4 / 4`. -/
theorem exists_finset_zeroSet_rudinShapiroModSqQ_two_quarter_gt_bound :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Icc 0 (2 * Real.pi) ∧
          rudinShapiroModSqQ (2 - 2) t - (2 ^ 2 : ℝ) / 4 = 0) ∧
      (2 ^ 2 : ℝ) * (2 * Real.pi - 0) / (4 * Real.pi) +
          (4 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) <
        (S.card : ℝ) := by
  obtain ⟨S, hmem, hlt⟩ := exists_finset_zeroSet_rudinShapiroModSqP_two_quarter_gt_bound
  refine ⟨S, fun t ht ↦ ?_, hlt⟩
  refine ⟨(hmem t ht).1, ?_⟩
  simpa [Nat.sub_self, show (2 ^ 2 : ℝ) / 4 = (2 ^ 0 : ℝ) by norm_num] using
    rudinShapiroModSqQ_zero_sub_eq_zero t

end Papers.arxiv_2210_04385

end
