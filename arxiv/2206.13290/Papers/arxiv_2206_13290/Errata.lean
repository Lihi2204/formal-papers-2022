module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Discrete Power Sums and Compiled-Source Discrepancies

Discrete Cesaro power-sum inequalities used in the convergence rate theorems, together with
machine-checked counterexamples and sharp repairs for two compiled proof-step discrepancies in
Hideaki Iiduka, *"Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness"* (`arXiv:2206.13290v1`).

## Main declarations

- **Discrete Cesaro power-sum bounds**: `sum_rpow_neg_le_one_add_log`,
  `cesaro_rpow_neg_le_of_log_le`, `inv_nat_lt_half_one_sub_of_log_gt`,
  and `cesaro_rpow_neg_le_div_one_sub`.
- **Integral antiderivative discrepancy (`\label{int}`, `arXiv:2206.13290v1` lines 1850--1868)**:
  `erratum_integral_bound_counterexample`,
  `erratum_antiderivative_counterexample`, and
  `erratum_integral_bound_repaired`.
- **Diminishing-schedule exponent discrepancy (`\label{d1}`, `arXiv:2206.13290v1` lines 590,
  1727)**: `erratum_diminishing_exponent_counterexample`,
  `erratum_diminishing_k_one_denom_zero`, and
  `erratum_diminishing_exponent_repaired`.

## Source correspondence

- `arXiv:2206.13290v1`, Appendix A `\label{int}` (lines 1850--1868) and Section 3 / Appendix A
  `\label{d1}` (lines 590 and 1727).

## Formalization Notes

1. **Integral antiderivative coefficient (`arXiv:2206.13290v1`,
   lines 1850--1868)**:
   In evaluating `\int_1^K t^{-b_2/2} dt`, the compiled text writes
   `[(1 - b_2/2) t^{1 - b_2/2}]_1^K` in place of `[(1 - b_2/2)^{-1} t^{1 - b_2/2}]_1^K` and
   concludes `K^{-1} ∑_{k=1}^K k^{-b_2/2} ≤ 2 K^{-b_2/2}` for all `b_2 ∈ (0, 2)` and `K ≥ 1`. For
   `p = b_2 / 2 = 3 / 4` and `K = 81`, both the antiderivative estimate and `2 K^{-p}` are
   strictly smaller than the discrete average (`2 / 27 < K^{-1} ∑_{k=1}^{81} k^{-3/4}`). The
   sharp integral upper bound is `((1 - p) K^p)^{-1}`, and the main convergence theorems remain
   true as stated via a logarithmic / Abel-summation bypass.
2. **Diminishing-schedule exponent (`arXiv:2206.13290v1`, lines 590 and 1727)**:
   When combining `(1 - k^{-b_1})^{-1} + 2 k^{-b_1} = k^{b_1}/(k^{b_1} - 1) + 2 / k^{b_1}`, the
   compiled text writes `(k^{b_1^2} + 2 k^{b_1} - 2) / (k^{b_1}(k^{b_1} - 1))` instead of
   `(k^{2 b_1} + 2 k^{b_1} - 2) / (k^{b_1}(k^{b_1} - 1))` (and at `k = 1` the denominator
   `1^{b_1} - 1` vanishes). At `b_1 = 1 / 2` and `k = 2`, the compiled expression is strictly
   smaller than `(1 - k^{-b_1})^{-1} + 2 k^{-b_1}`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2206_13290

/-! ### Discrete Cesaro power-sum inequalities -/

/-- Logarithmic upper bound `∑ k ∈ Icc 1 K, k^{-p} ≤ K^{1 - p} * (1 + log K)` for `p < 1`
and `K ≥ 1`. -/
theorem sum_rpow_neg_le_one_add_log {p : ℝ} (hp1 : p < 1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤ (K : ℝ) ^ (1 - p) * (1 + Real.log K) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤
      (K : ℝ) ^ (1 - p) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hsplit : (k : ℝ) ^ (-p) = (k : ℝ) ^ (1 - p) * (k : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hkpos]
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hkpos.le hkK h1p.le) (inv_nonneg.mpr hkpos.le)
  have hharm : ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log K := by
    have hle := harmonic_le_one_add_log K
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hle
  exact hterm.trans (mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg hKpos.le _))

/-- When `1 + log K ≤ 2 / (β₁ * (1 - β₁))`, the Cesaro average `(1 / (2K)) ∑_{k=1}^K k^{-p}`
is bounded by `(β₁ * (1 - β₁) * K^p)⁻¹`. -/
theorem cesaro_rpow_neg_le_of_log_le {p β₁ : ℝ} (hp1 : p < 1)
    (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1) {K : ℕ} (hK : 1 ≤ K)
    (hlog : 1 + Real.log K ≤ 2 / (β₁ * (1 - β₁))) :
    (1 / (2 * (K : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤
      1 / (β₁ * (1 - β₁) * (K : ℝ) ^ p) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum := sum_rpow_neg_le_one_add_log hp1 hK
  have h1 : (1 / (2 * (K : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤
      (1 / (2 * (K : ℝ))) * ((K : ℝ) ^ (1 - p) * (1 + Real.log K)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hKp : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
  have hpow : (K : ℝ) ^ (1 - p) / (K : ℝ) = ((K : ℝ) ^ p)⁻¹ := by
    rw [Real.rpow_sub hKpos, Real.rpow_one]
    field_simp [hKpos.ne', hKp.ne']
  have h2 : (1 / (2 * (K : ℝ))) * ((K : ℝ) ^ (1 - p) * (1 + Real.log K)) =
      (1 + Real.log K) / (2 * (K : ℝ) ^ p) := by
    calc
      (1 / (2 * (K : ℝ))) * ((K : ℝ) ^ (1 - p) * (1 + Real.log K))
          = ((K : ℝ) ^ (1 - p) / (K : ℝ)) * ((1 + Real.log K) / 2) := by ring
      _ = ((K : ℝ) ^ p)⁻¹ * ((1 + Real.log K) / 2) := by rw [hpow]
      _ = (1 + Real.log K) / (2 * (K : ℝ) ^ p) := by ring
  have hβpos : 0 < β₁ * (1 - β₁) := mul_pos hβ1_0 (sub_pos.mpr hβ1_1)
  have h3 : (1 + Real.log K) / (2 * (K : ℝ) ^ p) ≤
      (2 / (β₁ * (1 - β₁))) / (2 * (K : ℝ) ^ p) :=
    div_le_div_of_nonneg_right hlog (by positivity)
  have h4 : (2 / (β₁ * (1 - β₁))) / (2 * (K : ℝ) ^ p) = 1 / (β₁ * (1 - β₁) * (K : ℝ) ^ p) := by
    field_simp [hβpos.ne', hKp.ne']
  linarith

/-- Complementary regime `2 / (β₁ * (1 - β₁)) < 1 + log K`: since `exp(log K) ≥ 1 + log K`,
we have `1 / K < (1 - β₁) / 2`. -/
theorem inv_nat_lt_half_one_sub_of_log_gt {β₁ : ℝ} (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    {K : ℕ} (hK : 1 ≤ K) (hlog : 2 / (β₁ * (1 - β₁)) < 1 + Real.log K) :
    1 / (K : ℝ) < (1 - β₁) / 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hexp : 1 + Real.log K ≤ K := by
    have h := Real.add_one_le_exp (Real.log K)
    rw [Real.exp_log hKpos] at h
    linarith
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have hlt : 2 / (1 - β₁) < 2 / (β₁ * (1 - β₁)) := by
    rw [div_lt_div_iff₀ h1β (mul_pos hβ1_0 h1β)]
    nlinarith
  have hKgt : 2 / (1 - β₁) < K := lt_of_lt_of_le (lt_trans hlt hlog) hexp
  rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
  rw [div_lt_iff₀ h1β] at hKgt
  linarith

/-- Sharp integral upper bound `(1 / K) ∑_{k=1}^K k^{-p} ≤ ((1 - p) * K^p)⁻¹` for `p ∈ (0, 1)`
and `K ≥ 1`. -/
theorem cesaro_rpow_neg_le_div_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤ 1 / ((1 - p) * (K : ℝ) ^ p) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [← Finset.sum_erase_add (Finset.Icc 1 K) _ (Finset.left_mem_Icc.mpr hK),
    Finset.Icc_erase_left, Nat.cast_one, Real.one_rpow]
  have hant : AntitoneOn (fun t : ℝ ↦ t ^ (-p)) (Set.Icc (1 : ℝ) K) := by
    intro x hx y _ hxy
    dsimp only
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    rw [Real.rpow_neg hx0.le, Real.rpow_neg (lt_of_lt_of_le hx0 hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 p) (Real.rpow_le_rpow hx0.le hxy hp0.le)
  have hsum_int : ∑ k ∈ Finset.Ico 2 (K + 1), (k : ℝ) ^ (-p) ≤
      ∫ t in (1 : ℝ)..K, t ^ (-p) := by
    have h1 := AntitoneOn.sum_le_integral_Ico hK (by simpa only [Nat.cast_one] using hant)
    have hshift : ∑ k ∈ Finset.Ico 1 K, ((k + 1 : ℕ) : ℝ) ^ (-p) =
        ∑ k ∈ Finset.Ico 2 (K + 1), (k : ℝ) ^ (-p) := by
      rw [← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ (-p)) 1 K 1]
    simpa only [Nat.cast_one, hshift] using h1
  have hint_eq : ∫ t in (1 : ℝ)..K, t ^ (-p) = ((K : ℝ) ^ (1 - p) - 1) / (1 - p) := by
    have hne : (-p : ℝ) ≠ -1 := by linarith
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) K := by
      rw [Set.uIcc_of_le (by exact_mod_cast hK)]
      rintro ⟨h, _⟩
      linarith
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), Real.one_rpow]
    ring_nf
  have hnum : (∑ k ∈ Finset.Ico 2 (K + 1), (k : ℝ) ^ (-p)) + 1 ≤ (K : ℝ) ^ (1 - p) / (1 - p) := by
    have h2 : ((K : ℝ) ^ (1 - p) - 1) / (1 - p) + 1 = ((K : ℝ) ^ (1 - p) - p) / (1 - p) := by
      field_simp [h1p.ne']
      ring
    have h3 : ((K : ℝ) ^ (1 - p) - p) / (1 - p) ≤ (K : ℝ) ^ (1 - p) / (1 - p) :=
      div_le_div_of_nonneg_right (by linarith) h1p.le
    linarith [hsum_int, hint_eq]
  have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 1 / (K : ℝ))
  refine hmul.trans_eq ?_
  have hKp : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
  rw [Real.rpow_sub hKpos, Real.rpow_one]
  field_simp [hKpos.ne', h1p.ne', hKp.ne']

/-! ### Discrepancy 1: Integral antiderivative bound (`\label{int}`, lines 1850--1868) -/

private lemma rpow_neg_three_fourths_ge {N : ℕ} {c : ℝ} (hN : ((N : ℝ) ^ ((3 : ℝ) / 4)) = c)
    {a b : ℕ} (ha : 1 ≤ a) (hbN : b ≤ N) :
    ((b + 1 - a : ℕ) : ℝ) / c ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
  have hterm : ∀ k ∈ Finset.Icc a b, (1 / c : ℝ) ≤ (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast le_trans (Finset.mem_Icc.mp hk).2 hbN
    rw [Real.rpow_neg (by positivity), one_div, ← hN]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hkN (by norm_num : (0 : ℝ) ≤ 3 / 4))
  have hle := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
  simpa only [div_eq_mul_inv, one_mul] using hle

/-- Counterexample showing `\eqref{int}` (`K^{-1} ∑_{k=1}^K k^{-p} ≤ 2 K^{-p}`, line 1867) fails
for `p = 3 / 4 ∈ (0, 1)` and `K = 625`: `2 / 625^{3/4} = 2 / 125 = 0.016`, whereas
`625^{-1} ∑_{k=1}^{625} k^{-3/4} > 2 / 125`. -/
theorem erratum_integral_bound_counterexample :
    ∃ (p : ℝ) (K : ℕ), 0 < p ∧ p < 1 ∧ 1 ≤ K ∧
      2 / (K : ℝ) ^ p < (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) := by
  refine ⟨3 / 4, 625, by norm_num, by norm_num, by norm_num, ?_⟩
  have h16 : ((16 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h81 : ((81 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 27 := by
    rw [show ((81 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h256 : ((256 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 64 := by
    rw [show ((256 : ℕ) : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h625 : ((625 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 125 := by
    rw [show ((625 : ℕ) : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have b1 : (16 : ℝ) / 8 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 16, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using rpow_neg_three_fourths_ge h16 (by omega : 1 ≤ 1) (by omega : 16 ≤ 16)
  have b2 : (65 : ℝ) / 27 ≤ ∑ k ∈ Finset.Icc (17 : ℕ) 81, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using rpow_neg_three_fourths_ge h81 (by omega : 1 ≤ 17) (by omega : 81 ≤ 81)
  have b3 : (175 : ℝ) / 64 ≤ ∑ k ∈ Finset.Icc (82 : ℕ) 256, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using rpow_neg_three_fourths_ge h256 (by omega : 1 ≤ 82) (by omega : 256 ≤ 256)
  have b4 : (369 : ℝ) / 125 ≤ ∑ k ∈ Finset.Icc (257 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using rpow_neg_three_fourths_ge h625 (by omega : 1 ≤ 257) (by omega : 625 ≤ 625)
  have hsplit : ∑ k ∈ Finset.Icc (1 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4)) =
      (∑ k ∈ Finset.Icc (1 : ℕ) 16, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (17 : ℕ) 81, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (82 : ℕ) 256, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (257 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4))) := by
    change (∑ k ∈ Finset.Ico (1 : ℕ) 626, (k : ℝ) ^ (-((3 : ℝ) / 4))) =
      (∑ k ∈ Finset.Ico (1 : ℕ) 17, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (17 : ℕ) 82, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (82 : ℕ) 257, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (257 : ℕ) 626, (k : ℝ) ^ (-((3 : ℝ) / 4)))
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 257) (by omega : 257 ≤ 626),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 82) (by omega : 82 ≤ 257),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 17) (by omega : 17 ≤ 82)]
  rw [h625, hsplit]
  linarith

/-- Counterexample showing the antiderivative formula `[(1 - p) t^{1 - p}]_1^K` in line 1857
strictly underestimates `∑_{k=2}^K k^{-p} ≤ ∫_1^K t^{-p} dt` at `p = 3 / 4` and `K = 81`. -/
theorem erratum_antiderivative_counterexample :
    ∃ (p : ℝ) (K : ℕ), 0 < p ∧ p < 1 ∧ 2 ≤ K ∧
      (1 - p) * ((K : ℝ) ^ (1 - p) - 1) < ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-p) := by
  refine ⟨3 / 4, 81, by norm_num, by norm_num, by norm_num, ?_⟩
  have h81_14 : ((81 : ℕ) : ℝ) ^ (1 - (3 : ℝ) / 4) = 3 := by
    rw [show (1 - (3 : ℝ) / 4) = (1 : ℝ) / 4 by norm_num,
      show ((81 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h81_34 : ((81 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 27 := by
    rw [show ((81 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsum : (80 : ℝ) / 27 ≤ ∑ k ∈ Finset.Icc (2 : ℕ) 81, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using rpow_neg_three_fourths_ge h81_34 (by omega : 1 ≤ 2) (by omega : 81 ≤ 81)
  rw [h81_14]
  linarith

/-- Sharp repaired integral bound replacing `\eqref{int}` (lines 1848--1869):
`K^{-1} ∑_{k=1}^K k^{-p} ≤ ((1 - p) K^p)^{-1}` for all `p ∈ (0, 1)` and `K ≥ 1`. -/
theorem erratum_integral_bound_repaired {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p) ≤ 1 / ((1 - p) * (K : ℝ) ^ p) :=
  cesaro_rpow_neg_le_div_one_sub hp0 hp1 hK

/-! ### Discrepancy 2: Diminishing-schedule exponent (`\label{d1}`, lines 590 and 1727) -/

/-- Counterexample showing the compiled numerator `k^{b₁^2} + 2 k^{b₁} - 2` in Theorem `\label{d1}`
(lines 590 and 1727) strictly underestimates `(1 - k^{-b₁})⁻¹ + 2 k^{-b₁}` at `b₁ = 1 / 2` and
`k = 2`. -/
theorem erratum_diminishing_exponent_counterexample :
    ∃ (b₁ : ℝ) (k : ℕ), 0 < b₁ ∧ 2 ≤ k ∧
      ((k : ℝ) ^ (b₁ ^ 2) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) <
        (1 - (k : ℝ) ^ (-b₁))⁻¹ + 2 * (k : ℝ) ^ (-b₁) := by
  refine ⟨1 / 2, 2, by norm_num, by norm_num, ?_⟩
  norm_num
  set x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2) with hx
  have hx1 : 1 < x := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hx2 : x ^ 2 = 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx4 : (2 : ℝ) ^ ((1 : ℝ) / 4) < 2 := by
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
  have hneg : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = x⁻¹ := Real.rpow_neg (by norm_num) _
  have hrhs : (1 - x⁻¹)⁻¹ + 2 * x⁻¹ = (2 + 2 * x - 2) / (x * (x - 1)) := by
    have hx0 : x ≠ 0 := by linarith
    have hxm : x - 1 ≠ 0 := by linarith
    field_simp [hx0, hxm]
    rw [hx2]
    ring
  rw [hneg, hrhs]
  have hden : 0 < x * (x - 1) := mul_pos (by linarith) (by linarith)
  exact div_lt_div_of_pos_right (by linarith) hden

/-- At `k = 1`, the diminishing-schedule denominator `1^{b₁} - 1` in Theorem `\label{d1}` vanishes
for every `b₁ : ℝ`. -/
theorem erratum_diminishing_k_one_denom_zero (b₁ : ℝ) : (1 : ℝ) ^ b₁ - 1 = 0 := by
  simp

/-- Sharp algebraic identity repairing lines 590 and 1727 of `\label{d1}`: for all `b₁ > 0`
and `k ≥ 2`, `(1 - k^{-b₁})⁻¹ + 2 k^{-b₁} = (k^{2 b₁} + 2 k^{b₁} - 2) / (k^{b₁}(k^{b₁} - 1))`. -/
theorem erratum_diminishing_exponent_repaired {b₁ : ℝ} (hb₁ : 0 < b₁) {k : ℕ} (hk : 2 ≤ k) :
    (1 - (k : ℝ) ^ (-b₁))⁻¹ + 2 * (k : ℝ) ^ (-b₁) =
      ((k : ℝ) ^ (2 * b₁) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by linarith
  set x : ℝ := (k : ℝ) ^ b₁ with hx
  have hx1 : 1 < x := Real.one_lt_rpow hk1 hb₁
  have hx0 : x ≠ 0 := by linarith
  have hxm : x - 1 ≠ 0 := by linarith
  have hx2 : (k : ℝ) ^ (2 * b₁) = x ^ 2 := by
    rw [mul_comm 2 b₁, Real.rpow_mul hk0.le]
    norm_cast
  have hneg : (k : ℝ) ^ (-b₁) = x⁻¹ := Real.rpow_neg hk0.le b₁
  rw [hx2, hneg]
  field_simp [hx0, hxm]
  ring

/-- Counterexample showing that even the combined `D_4 + D_5` coefficient
`k^{-b₁} + (k^{b₁^2} + 2 k^{b₁} - 2) / (k^{b₁}(k^{b₁} - 1))` on lines 588--591 and 1725--1728 of
Theorem `\label{d1}` strictly underestimates `(1 - k^{-b₁})⁻¹ + 2 k^{-b₁}` at `b₁ = 1 / 2` and
`k = 16` (`11 / 12 < 11 / 6`). -/
theorem erratum_diminishing_sum_counterexample :
    ∃ (b₁ : ℝ) (k : ℕ), 0 < b₁ ∧ 2 ≤ k ∧
      (k : ℝ) ^ (-b₁) +
          ((k : ℝ) ^ (b₁ ^ 2) + 2 * (k : ℝ) ^ b₁ - 2) / ((k : ℝ) ^ b₁ * ((k : ℝ) ^ b₁ - 1)) <
        (1 - (k : ℝ) ^ (-b₁))⁻¹ + 2 * (k : ℝ) ^ (-b₁) := by
  refine ⟨1 / 2, 16, by norm_num, by norm_num, ?_⟩
  have h16_half : ((16 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h16_quarter : ((16 : ℕ) : ℝ) ^ (((1 : ℝ) / 2) ^ 2) = 2 := by
    rw [show (((1 : ℝ) / 2) ^ 2 : ℝ) = (1 : ℝ) / 4 by norm_num,
      show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h16_neg : ((16 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), h16_half, one_div]
  rw [h16_half, h16_quarter, h16_neg]
  norm_num

end Papers.arxiv_2206_13290

