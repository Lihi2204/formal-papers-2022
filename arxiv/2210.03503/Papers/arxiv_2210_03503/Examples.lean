module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulius Norvidas, "A note on n-divisible
   positive definite functions", arXiv:2210.03503, https://arxiv.org/abs/2210.03503. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_03503.Example3

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# N-Divisible Positive-Definite Functions: Example 4 and Source Discrepancies

This module formalizes Example 4 from Saulius Norvidas, *A note on n-divisible positive definite
functions* (`arXiv:2210.03503v1`), including the weighted infinite tail series, the literal and
bracketed readings of Equation (14) witnessing the two source discrepancies, and the repaired
$n$-divisible
function matching the proof parameter choice $u_0 = 2\Lambda_1$ with $7$-component unbounded
essential support and sharp root count $n^3 \ne n^7$.

## Main declarations

* `Papers.arxiv_2210_03503.exampleTail`, `Papers.arxiv_2210_03503.exampleF2Literal`,
  `Papers.arxiv_2210_03503.not_isPositiveDefiniteSub_exampleF2Literal`,
  `Papers.arxiv_2210_03503.not_isNDivisiblePosDef_exampleF2Literal`:
  literal Equation (14) missing the factor $2^{-2n}$ on its last term, failing Hermitian symmetry
  and positive definiteness.
* `Papers.arxiv_2210_03503.exampleF2Bracketed`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_le`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_ne`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_ne_eight`:
  the bracketed reading of Equation (14) with central term $\Lambda_n$, where the all-negative
  sign choice has negative integral $-1/2$ and therefore fails positive definiteness, leaving
  at most $7$ quadratic roots.
* `Papers.arxiv_2210_03503.exampleF2Repaired`,
  `Papers.arxiv_2210_03503.essentialSupport_exampleF2Repaired`,
  `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF2Repaired`,
  `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF2Repaired`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired_ne`,
  `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired`:
  the repaired Example 4 matching the proof parameter choice $\omega_0 = 1$, $u_0 = 2\Lambda_1$,
  with $7$-component unbounded support, $n$-divisibility, and exact root count
  $\mathrm{card}(D_n(f_2)) = n^3 \ne n^7$.

## Source correspondence

* Section 1, Example 4 (Equations (14)–(16)) and Section 2, Proof of Example 4:
  `Papers.arxiv_2210_03503.exampleTail`, `Papers.arxiv_2210_03503.exampleF2Literal`,
  `Papers.arxiv_2210_03503.exampleF2Bracketed`, `Papers.arxiv_2210_03503.exampleF2Repaired`
  and their support, divisibility, and root-count theorems.

## Formalization Notes

* Example 4, Equation (14): `arXiv:2210.03503v1` omits the outer parentheses around the two tail
  series so $2^{-2n}$ does not multiply the negative tail
  (`Papers.arxiv_2210_03503.exampleF2Literal`), uses central term $\Lambda_n = \Lambda_1^n$
  instead of $2^n \Lambda_n = (2\Lambda_1)^n$ corresponding to $\omega_0 = 1$ in the proof
  (`Papers.arxiv_2210_03503.exampleF2Bracketed`), and states $\mathrm{card}(D_n(f_2)) = n^7$ in
  Equation (16) instead of $n^3$ for $\mathrm{comp}(S_{f_2}) = 7 = 2 \cdot 4 - 1$
  (`Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired`).
-/

public section

namespace Papers.arxiv_2210_03503

open ComplexConjugate Filter MeasureTheory TauCeti
open scoped ComplexOrder FourierTransform Topology

/-! ### Example 4: 7-component unbounded essential support, errata, and sharp root count $n^3$ -/

section Example4

/-- The weighted infinite tail series $\sum_{r=1}^{\infty} 2^{-r} \Lambda_1(x - c - r)$
(with 0-indexed `r : ℕ`, so the summand is `2 ^ (-(r + 1)) * Λ₁(x - c - (r + 1))`). -/
noncomputable def exampleTail (c x : ℝ) : ℝ :=
  ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ))

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleTail`. -/
theorem exampleTail_def (c : ℝ) :
    exampleTail c = fun x ↦
      ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleTail`. -/
@[grind =]
theorem exampleTail_apply (c x : ℝ) :
    exampleTail c x =
      ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) := by
  rfl

private lemma summable_exampleTail (c x : ℝ) :
    Summable fun r : ℕ ↦
      (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) := by
  refine Summable.of_norm_bounded (summable_geometric_two.mul_left (1 / 2 : ℝ)) fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (truncatedPower_nonneg 1 _)]
  have hle : truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [truncatedPower_apply, Real.rpow_one]
    exact max_le (by linarith [abs_nonneg (x - c - ((r + 1 : ℕ) : ℝ))]) zero_le_one
  rw [pow_succ']
  exact mul_le_of_le_one_right (by positivity) hle

private lemma exampleTail_nonneg (c x : ℝ) : 0 ≤ exampleTail c x := by
  rw [exampleTail_apply]
  exact tsum_nonneg fun r ↦ mul_nonneg (by positivity) (truncatedPower_nonneg 1 _)

private lemma exampleTail_pos_iff {c x : ℝ} : 0 < exampleTail c x ↔ c < x := by
  rw [exampleTail_apply]
  constructor
  · intro hpos
    by_contra hx
    have hzero : ∀ r : ℕ,
        (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) = 0 := by
      intro r
      have hnot : x - c - ((r + 1 : ℕ) : ℝ) ∉ Set.Ioo (-1) 1 := by
        intro hmem
        have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith [hmem.1]
      rw [truncatedPower_one_eq_zero_iff.mpr hnot, mul_zero]
    have htsum0 :
        (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ))) = 0 := by
      simp_rw [hzero, tsum_zero]
    linarith
  · intro hcx
    let k : ℕ := ⌈x - c⌉₊ - 1
    have hx_pos : 0 < x - c := sub_pos.mpr hcx
    have hceil_pos : 1 ≤ ⌈x - c⌉₊ := Nat.ceil_pos.mpr hx_pos
    have hk_lt : (k : ℝ) < x - c := by
      have hlt := Nat.ceil_lt_add_one hx_pos.le
      dsimp [k]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith
    have hkx_le : x - c ≤ (k : ℝ) + 1 := by
      have hle := Nat.le_ceil (x - c)
      dsimp [k]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith
    have hterm_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) *
        truncatedPower 1 (x - c - ((k + 1 : ℕ) : ℝ)) := by
      refine mul_pos (by positivity) (truncatedPower_one_pos_iff.mpr ?_)
      rw [Set.mem_Ioo, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    have hle := (summable_exampleTail c x).le_tsum k
      fun r _ ↦ mul_nonneg (by positivity) (truncatedPower_nonneg 1 _)
    exact hterm_pos.trans_le hle

private lemma exampleTail_eq_zero_of_le {c x : ℝ} (hx : x ≤ c) : exampleTail c x = 0 := by
  by_contra hne
  have hpos := exampleTail_pos_iff.mp (lt_of_le_of_ne (exampleTail_nonneg c x) (Ne.symm hne))
  linarith

private lemma exampleTail_at_add_one (c : ℝ) : exampleTail c (c + 1) = 1 / 2 := by
  rw [exampleTail_apply]
  have hterm0 :
      (1 / 2 : ℝ) ^ (0 + 1) * truncatedPower 1 (c + 1 - c - ((0 + 1 : ℕ) : ℝ)) = 1 / 2 := by
    simp
  have hother : ∀ r : ℕ, r ≠ 0 →
      (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (c + 1 - c - ((r + 1 : ℕ) : ℝ)) = 0 := by
    intro r hr
    have hr1 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero hr)
    have hnot : c + 1 - c - ((r + 1 : ℕ) : ℝ) ∉ Set.Ioo (-1) 1 := by
      intro hmem
      linarith [hmem.1]
    rw [truncatedPower_one_eq_zero_iff.mpr hnot, mul_zero]
  rw [tsum_eq_single 0 hother, hterm0]

private lemma continuous_exampleTail (c : ℝ) : Continuous (exampleTail c) := by
  rw [exampleTail_def]
  refine continuous_tsum (fun r ↦ ?_) (summable_geometric_two.mul_left (1 / 2 : ℝ)) fun r x ↦ ?_
  · have h1 := continuous_truncatedPower zero_lt_one
    exact continuous_const.mul (h1.comp (by fun_prop))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (truncatedPower_nonneg 1 _), pow_succ']
    have hle : truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [truncatedPower_apply, Real.rpow_one]
      exact max_le (by linarith [abs_nonneg (x - c - ((r + 1 : ℕ) : ℝ))]) zero_le_one
    exact mul_le_of_le_one_right (by positivity) hle

private lemma integrable_truncatedPower_one_shift (τ : ℝ) :
    Integrable (fun x : ℝ ↦ truncatedPower 1 (x - τ)) ∧
      ∫ x : ℝ, truncatedPower 1 (x - τ) = 1 := by
  have hcomp : HasCompactSupport (fun x : ℝ ↦ truncatedPower 1 (x - τ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := τ - 1) (b := τ + 1))
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hxI := (support_truncatedPower zero_lt_one).subset hx
    rw [Set.mem_Ioo] at hxI
    exact ⟨by linarith, by linarith⟩
  have hcont : Continuous (fun x : ℝ ↦ truncatedPower 1 (x - τ)) :=
    (continuous_truncatedPower zero_lt_one).comp (by fun_prop)
  have hint := hcont.integrable_of_hasCompactSupport (μ := volume) hcomp
  refine ⟨hint, ?_⟩
  have hsupp :
      Function.support (fun x : ℝ ↦ truncatedPower 1 (x - τ)) ⊆ Set.Ioc (τ - 1) (τ + 1) := by
    intro x hx
    have hxI := (support_truncatedPower zero_lt_one).subset hx
    rw [Set.mem_Ioo] at hxI
    exact ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    intervalIntegral.integral_comp_sub_right (fun x ↦ truncatedPower 1 x) τ,
    show τ - 1 - τ = -1 by ring, show τ + 1 - τ = 1 by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_truncatedPower zero_lt_one |>.intervalIntegrable (-1) 0 (μ := volume))
    (continuous_truncatedPower zero_lt_one |>.intervalIntegrable 0 1 (μ := volume))
  have hleft : ∫ x in (-1 : ℝ)..0, truncatedPower 1 x = 1 / 2 := by
    have hcongr : ∫ x in (-1 : ℝ)..0, truncatedPower 1 x =
        ∫ x in (-1 : ℝ)..0, (1 + x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [truncatedPower_apply, Real.rpow_one, abs_of_nonpos hx.2, max_eq_left (by linarith [hx.1])]
      ring
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume (-1) 0 :=
      continuous_id.intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hright : ∫ x in (0 : ℝ)..1, truncatedPower 1 x = 1 / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..1, truncatedPower 1 x =
        ∫ x in (0 : ℝ)..1, (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [truncatedPower_apply, Real.rpow_one, abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2])]
    have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    norm_num
  linarith

private lemma integrable_exampleTail (c : ℝ) :
    Integrable (exampleTail c) ∧ ∫ x : ℝ, exampleTail c x = 1 := by
  let f : ℕ → ℝ → ℝ := fun r x ↦
    (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ))
  have hf_shift : ∀ r : ℕ, (fun x ↦ truncatedPower 1 (x - c - ((r + 1 : ℕ) : ℝ))) =
      fun x ↦ truncatedPower 1 (x - (c + ((r + 1 : ℕ) : ℝ))) := fun r ↦ by
    ext x
    rw [sub_sub]
  have hf_int : ∀ r : ℕ, Integrable (f r) := fun r ↦ by
    have heq : f r = fun x ↦ (1 / 2 : ℝ) ^ (r + 1) *
        truncatedPower 1 (x - (c + ((r + 1 : ℕ) : ℝ))) := by
      ext x; dsimp [f]; rw [sub_sub]
    rw [heq]
    exact (integrable_truncatedPower_one_shift (c + ((r + 1 : ℕ) : ℝ))).1.const_mul _
  have hf_val : ∀ r : ℕ, ∫ x : ℝ, f r x = (1 / 2 : ℝ) ^ (r + 1) := fun r ↦ by
    have heq : f r = fun x ↦ (1 / 2 : ℝ) ^ (r + 1) *
        truncatedPower 1 (x - (c + ((r + 1 : ℕ) : ℝ))) := by
      ext x; dsimp [f]; rw [sub_sub]
    rw [heq, integral_const_mul,
      (integrable_truncatedPower_one_shift (c + ((r + 1 : ℕ) : ℝ))).2, mul_one]
  have hsum_half : Summable fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) := by
    simpa [pow_succ', mul_comm] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have htsum_eq : exampleTail c = fun x ↦ ∑' r : ℕ, f r x := by
    ext x
    rw [exampleTail_apply]
  have hf_enorm : ∑' r : ℕ, ∫⁻ x : ℝ, ‖f r x‖ₑ ≠ ⊤ := by
    have heq : (fun r : ℕ ↦ ∫⁻ x : ℝ, ‖f r x‖ₑ) =
        fun r : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 1)) := by
      ext r
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int r)]
      have hnn : ∀ x, 0 ≤ f r x := fun x ↦
        mul_nonneg (by positivity) (truncatedPower_nonneg 1 _)
      simp_rw [Real.norm_of_nonneg (hnn _), hf_val r]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hsum_half]
    exact ENNReal.ofReal_ne_top
  have hfin_int : HasFiniteIntegral (exampleTail c) volume := by
    rw [hasFiniteIntegral_def]
    have hnorm_le : (fun x : ℝ ↦ ‖exampleTail c x‖ₑ) ≤ fun x : ℝ ↦ ∑' r : ℕ, ‖f r x‖ₑ := by
      intro x
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (exampleTail_nonneg c x), htsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg (by positivity)
          (truncatedPower_nonneg 1 _)) (summable_exampleTail c x)]
      refine tsum_le_tsum (fun r ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (truncatedPower_nonneg 1 _))]
    refine lt_of_le_of_lt (lintegral_mono hnorm_le) ?_
    rw [lintegral_tsum fun r ↦ (hf_int r).aestronglyMeasurable.eNorm]
    exact lt_top_iff_ne_top.mpr hf_enorm
  have hint : Integrable (exampleTail c) :=
    ⟨(continuous_exampleTail c).aestronglyMeasurable, hfin_int⟩
  refine ⟨hint, ?_⟩
  rw [htsum_eq, integral_tsum (fun r ↦ (hf_int r).aestronglyMeasurable) hf_enorm]
  simp_rw [hf_val, pow_succ', tsum_mul_left, tsum_geometric_two]
  norm_num

/-- Unbracketed reading of the $7$-component unbounded-tail formula, where the factor `2 ^ (-2 * n)`
multiplies only the positive-ray series and omits the negative-ray series. -/
noncomputable def exampleF2Literal (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  exampleF1 n x +
    (1 / (2 : ℂ) ^ (2 * n)) * ((exampleTail a x : ℝ) : ℂ) ^ n +
    ((exampleTail a (-x) : ℝ) : ℂ) ^ n

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF2Literal`. -/
theorem exampleF2Literal_def (a : ℝ) (n : ℕ) :
    exampleF2Literal a n = fun x ↦
      exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) * ((exampleTail a x : ℝ) : ℂ) ^ n +
        ((exampleTail a (-x) : ℝ) : ℂ) ^ n := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF2Literal`. -/
@[grind =]
theorem exampleF2Literal_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    exampleF2Literal a n x =
      exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) * ((exampleTail a x : ℝ) : ℂ) ^ n +
        ((exampleTail a (-x) : ℝ) : ℂ) ^ n := by
  rfl

private lemma exampleF1_eq_zero_of_abs_gt_fifteen {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 15 ≤ |x|) : exampleF1 n x = 0 := by
  by_contra hne
  have hmem : x ∈ essentialSupport (exampleF1 n) := mem_essentialSupport_iff.mpr hne
  rw [essentialSupport_exampleF1 hn] at hmem
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  simp only [Set.mem_union, Set.mem_Ioo] at hmem
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    rcases hmem with ((((h | h) | h) | h) | h) <;> linarith
  · rw [abs_of_neg hx0] at hx
    rcases hmem with ((((h | h) | h) | h) | h) <;> linarith

/-- For `15 < a` and `2 ≤ n`, `exampleF2Literal a n` fails `IsPositiveDefiniteSub` because it
violates Hermitian symmetry at `x = a + 1`. -/
theorem not_isPositiveDefiniteSub_exampleF2Literal {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPositiveDefiniteSub (exampleF2Literal a n) := by
  intro hPD
  have hsym := congrArg Complex.re (hPD.map_neg (a + 1))
  have hn0 : n ≠ 0 := by omega
  have hf1_pos : exampleF1 n (a + 1) = 0 :=
    exampleF1_eq_zero_of_abs_gt_fifteen hn (by rw [abs_of_pos (by linarith)]; linarith)
  have hf1_neg : exampleF1 n (-(a + 1)) = 0 :=
    exampleF1_eq_zero_of_abs_gt_fifteen hn (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have htail_neg : exampleTail a (-(a + 1)) = 0 :=
    exampleTail_eq_zero_of_le (by linarith)
  have hval_pos : exampleF2Literal a n (a + 1) = (1 / 2 : ℂ) ^ (3 * n) := by
    rw [exampleF2Literal_apply, hf1_pos, htail_neg, exampleTail_at_add_one]
    simp only [zero_add, Complex.ofReal_zero, zero_pow hn0, add_zero, one_div]
    rw [show ((2 : ℂ) ^ (2 * n))⁻¹ = (2⁻¹ : ℂ) ^ (2 * n) by rw [inv_pow],
      show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num, ← pow_add,
      show 2 * n + n = 3 * n by ring]
  have hval_neg : exampleF2Literal a n (-(a + 1)) = (1 / 2 : ℂ) ^ n := by
    rw [exampleF2Literal_apply, hf1_neg, neg_neg, htail_neg, exampleTail_at_add_one]
    simp [hn0]
  rw [hval_pos, hval_neg] at hsym
  have hre_pos : (conj ((1 / 2 : ℂ) ^ (3 * n))).re = (1 / 2 : ℝ) ^ (3 * n) := by
    rw [Complex.conj_re]
    have hEq : ((1 / 2 : ℂ) ^ (3 * n)) = (((1 / 2 : ℝ) ^ (3 * n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hEq, Complex.ofReal_re]
  have hre_neg : ((1 / 2 : ℂ) ^ n).re = (1 / 2 : ℝ) ^ n := by
    have hEq : ((1 / 2 : ℂ) ^ n) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hEq, Complex.ofReal_re]
  rw [hre_neg, hre_pos] at hsym
  have hlt : (1 / 2 : ℝ) ^ (3 * n) < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- For `15 < a` and `2 ≤ n`, `exampleF2Literal a n` is not `n`-divisible in $PD(\mathbb{R})$. -/
theorem not_isNDivisiblePosDef_exampleF2Literal {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsNDivisiblePosDef n (exampleF2Literal a n) := fun h ↦
  not_isPositiveDefiniteSub_exampleF2Literal ha hn h.isNontrivialContPosDef.isPositiveDefiniteSub

/-- Symmetrically bracketed $7$-component unbounded-tail sum factoring `2 ^ (-2 * n)` across both
infinite tail powers while keeping the unscaled central term `Λₙ` from `exampleF1`. -/
noncomputable def exampleF2Bracketed (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  exampleF1 n x +
    (1 / (2 : ℂ) ^ (2 * n)) *
      (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n)

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF2Bracketed`. -/
theorem exampleF2Bracketed_def (a : ℝ) (n : ℕ) :
    exampleF2Bracketed a n = fun x ↦
      exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) *
          (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF2Bracketed`. -/
@[grind =]
theorem exampleF2Bracketed_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    exampleF2Bracketed a n x =
      exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) *
          (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n) := by
  rfl

private lemma comp_sign_on_interval {f : ℝ → ℂ} {v : ℝ → ℝ} {g : ℝ → ℂ}
    (hg : g ∈ posDefRoots 2 f) (hv : ∀ x, (v x : ℂ) ^ 2 = f x)
    {I : Set ℝ} (hI : IsPreconnected I) (hne : ∀ x ∈ I, v x ≠ 0) (hv_cont : Continuous v) :
    (∀ x ∈ I, g x = (v x : ℂ)) ∨ (∀ x ∈ I, g x = -(v x : ℂ)) := by
  rw [mem_posDefRoots_iff] at hg
  have hcont : ContinuousOn (fun x ↦ g x / (v x : ℂ)) I :=
    hg.1.continuous.continuousOn.div (Complex.continuous_ofReal.comp hv_cont).continuousOn
      (fun x hx ↦ Complex.ofReal_ne_zero.mpr (hne x hx))
  have hpm : ∀ x ∈ I, g x / (v x : ℂ) = 1 ∨ g x / (v x : ℂ) = -1 := fun x hx ↦
    sq_eq_one_iff.mp <| by
      have hp : g x ^ 2 = f x := congr_fun hg.2 x
      rw [div_pow, hp, ← hv x, div_self]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne x hx))
  have hfin : ((fun x ↦ g x / (v x : ℂ)) '' I).Finite :=
    ((Set.finite_singleton (1 : ℂ)).insert (-1 : ℂ)).subset fun z ⟨x, hx, hzx⟩ ↦ by
      rcases hpm x hx with h1 | hm1
      · right; exact hzx.symm.trans h1
      · left; exact hzx.symm.trans hm1
  have hconn := hI.image _ hcont
  have hss : ((fun x ↦ g x / (v x : ℂ)) '' I).Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    by_contra hne_z
    have hU : IsOpen (({z₁} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
    have hV : IsOpen (((fun x ↦ g x / (v x : ℂ)) '' I \ {z₁})ᶜ) :=
      hfin.sdiff.isClosed.isOpen_compl
    have hcov : (fun x ↦ g x / (v x : ℂ)) '' I ⊆
        ({z₁} : Set ℂ)ᶜ ∪ ((fun x ↦ g x / (v x : ℂ)) '' I \ {z₁})ᶜ := fun z _ ↦ by
      by_cases hz : z = z₁
      · exact Or.inr fun h ↦ h.2 hz
      · exact Or.inl hz
    obtain ⟨z, hzI, hzne, hznot⟩ := hconn _ _ hU hV hcov
      ⟨z₂, hz₂, Ne.symm hne_z⟩ ⟨z₁, hz₁, fun h ↦ h.2 rfl⟩
    exact hznot ⟨hzI, hzne⟩
  rcases Set.eq_empty_or_nonempty I with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl fun x hx ↦ absurd hx (Set.notMem_empty x)
  · rcases hpm x₀ hx₀ with h1 | hm1
    · refine Or.inl fun x hx ↦ ?_
      have hq := (hss ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩).trans h1
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hne x hx))).mp hq
    · refine Or.inr fun x hx ↦ ?_
      have hq := (hss ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩).trans hm1
      have hmul := congrArg (· * (v x : ℂ)) hq
      simpa [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hne x hx))] using hmul

private lemma exampleF2_support_partition {a x : ℝ}
    (hx0 : x ∉ Set.Ioo (-1 : ℝ) 1) (hx1 : x ∉ Set.Ioo Real.pi (2 * Real.pi))
    (hx1n : -x ∉ Set.Ioo Real.pi (2 * Real.pi)) (hx2 : x ∉ Set.Ioo (10 : ℝ) 15)
    (hx2n : -x ∉ Set.Ioo (10 : ℝ) 15) (hx3 : ¬ a < x) (hx3n : ¬ a < -x) :
    truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧ exV2 (-x) = 0 ∧
      exampleTail a x = 0 ∧ exampleTail a (-x) = 0 :=
  ⟨truncatedPower_one_eq_zero_iff.mpr hx0, exV1_eq_zero_of_notMem hx1,
    exV1_eq_zero_of_notMem hx1n, exV2_eq_zero_of_notMem hx2, exV2_eq_zero_of_notMem hx2n,
    exampleTail_eq_zero_of_le (not_lt.mp hx3), exampleTail_eq_zero_of_le (not_lt.mp hx3n)⟩

private lemma exampleF2_disjoint_cases {a : ℝ} (ha : 15 < a) (x : ℝ) :
    (x ∈ Set.Ioo (-1 : ℝ) 1 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧ exV2 (-x) = 0 ∧
        exampleTail a x = 0 ∧ exampleTail a (-x) = 0) ∨
    (x ∈ Set.Ioo Real.pi (2 * Real.pi) ∧ truncatedPower 1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧
        exV2 (-x) = 0 ∧ exampleTail a x = 0 ∧ exampleTail a (-x) = 0) ∨
    (-x ∈ Set.Ioo Real.pi (2 * Real.pi) ∧ truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV2 x = 0 ∧
        exV2 (-x) = 0 ∧ exampleTail a x = 0 ∧ exampleTail a (-x) = 0) ∨
    (x ∈ Set.Ioo (10 : ℝ) 15 ∧ truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧
        exV2 (-x) = 0 ∧ exampleTail a x = 0 ∧ exampleTail a (-x) = 0) ∨
    (-x ∈ Set.Ioo (10 : ℝ) 15 ∧ truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧
        exV2 x = 0 ∧ exampleTail a x = 0 ∧ exampleTail a (-x) = 0) ∨
    (a < x ∧ truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧
        exV2 (-x) = 0 ∧ exampleTail a (-x) = 0) ∨
    (a < -x ∧ truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧
        exV2 (-x) = 0 ∧ exampleTail a x = 0) ∨
    (truncatedPower 1 x = 0 ∧ exV1 x = 0 ∧ exV1 (-x) = 0 ∧ exV2 x = 0 ∧ exV2 (-x) = 0 ∧
        exampleTail a x = 0 ∧ exampleTail a (-x) = 0) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  by_cases hx0 : x ∈ Set.Ioo (-1 : ℝ) 1
  · exact Or.inl ⟨hx0, exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx0.2, h.1]),
      exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx0.1, h.1]),
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx0.2, h.1]),
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx0.1, h.1]),
      exampleTail_eq_zero_of_le (by linarith [hx0.2]),
      exampleTail_eq_zero_of_le (by linarith [hx0.1])⟩
  have ht0 := truncatedPower_one_eq_zero_iff.mpr hx0
  by_cases hx1 : x ∈ Set.Ioo Real.pi (2 * Real.pi)
  · exact Or.inr (Or.inl ⟨hx1, ht0, exV1_eq_zero_of_notMem (fun h ↦ by linarith [hx1.1, h.1]),
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1.2, h.1]),
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1.1, h.1]),
      exampleTail_eq_zero_of_le (by linarith [hx1.2]),
      exampleTail_eq_zero_of_le (by linarith [hx1.1])⟩)
  have hv1p := exV1_eq_zero_of_notMem hx1
  by_cases hx1n : -x ∈ Set.Ioo Real.pi (2 * Real.pi)
  · exact Or.inr (Or.inr (Or.inl ⟨hx1n, ht0, hv1p,
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1n.1, h.1]),
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx1n.2, h.1]),
      exampleTail_eq_zero_of_le (by linarith [hx1n.1]),
      exampleTail_eq_zero_of_le (by linarith [hx1n.2])⟩))
  have hv1n := exV1_eq_zero_of_notMem hx1n
  by_cases hx2 : x ∈ Set.Ioo (10 : ℝ) 15
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2, ht0, hv1p, hv1n,
      exV2_eq_zero_of_notMem (fun h ↦ by linarith [hx2.1, h.1]),
      exampleTail_eq_zero_of_le (by linarith [hx2.2]),
      exampleTail_eq_zero_of_le (by linarith [hx2.1])⟩)))
  have hv2p := exV2_eq_zero_of_notMem hx2
  by_cases hx2n : -x ∈ Set.Ioo (10 : ℝ) 15
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2n, ht0, hv1p, hv1n, hv2p,
      exampleTail_eq_zero_of_le (by linarith [hx2n.1]),
      exampleTail_eq_zero_of_le (by linarith [hx2n.2])⟩))))
  have hv2n := exV2_eq_zero_of_notMem hx2n
  by_cases hx3 : a < x
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx3, ht0, hv1p, hv1n, hv2p, hv2n,
      exampleTail_eq_zero_of_le (by linarith)⟩)))))
  have htp := exampleTail_eq_zero_of_le (not_lt.mp hx3)
  by_cases hx3n : a < -x
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hx3n, ht0, hv1p, hv1n, hv2p, hv2n, htp⟩))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (exampleF2_support_partition hx0 hx1 hx1n hx2 hx2n hx3 hx3n)))))))

private noncomputable def exampleF2NegCand (a x : ℝ) : ℂ :=
  (truncatedPower 1 x : ℂ) -
    (1 / 8 : ℂ) * ((exV1 x : ℂ) + (exV1 (-x) : ℂ)) -
    (1 / 16 : ℂ) * ((exV2 x : ℂ) + (exV2 (-x) : ℂ)) -
    (1 / 4 : ℂ) * ((exampleTail a x : ℂ) + (exampleTail a (-x) : ℂ))

private noncomputable def exampleF2PosMod (a x : ℝ) : ℝ :=
  truncatedPower 1 x +
    (1 / 8 : ℝ) * (exV1 x + exV1 (-x)) +
    (1 / 16 : ℝ) * (exV2 x + exV2 (-x)) +
    (1 / 4 : ℝ) * (exampleTail a x + exampleTail a (-x))

private lemma continuous_exampleF2PosMod (a : ℝ) : Continuous (exampleF2PosMod a) := by
  have h1 := continuous_truncatedPower zero_lt_one
  have hv1 : Continuous exV1 := by
    rw [exV1_def]
    exact (h1.comp (continuous_id.sub continuous_const |>.sub continuous_const)).add
      (h1.comp (continuous_id.sub continuous_const |>.add continuous_const))
  have hv2 : Continuous exV2 := by
    rw [exV2_def]
    exact (((h1.comp (continuous_id.sub continuous_const)).add
      (h1.comp (continuous_id.sub continuous_const))).add
      (h1.comp (continuous_id.sub continuous_const))).add
      (h1.comp (continuous_id.sub continuous_const))
  exact ((h1.add (continuous_const.mul (hv1.add (hv1.comp continuous_neg)))).add
    (continuous_const.mul (hv2.add (hv2.comp continuous_neg)))).add
    (continuous_const.mul ((continuous_exampleTail a).add
      ((continuous_exampleTail a).comp continuous_neg)))

private lemma exampleF2PosMod_sq {a : ℝ} (ha : 15 < a) (x : ℝ) :
    (exampleF2PosMod a x : ℂ) ^ 2 = exampleF2Bracketed a 2 x := by
  rw [exampleF2Bracketed_apply, exampleF1_eq_sum 2 x,
    show (1 / (2 : ℂ) ^ (2 * 2)) = (1 / 4 : ℂ) ^ 2 by norm_num]
  rcases exampleF2_disjoint_cases ha x with
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6]; norm_num; ring
  · simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6, h7]

private lemma integral_re_exampleF2NegCand (a : ℝ) :
    (∫ x : ℝ, exampleF2NegCand a x).re = -1 / 2 := by
  have hint_neg : ∀ {h : ℝ → ℝ}, Integrable h →
      Integrable (fun x ↦ h (-x)) ∧ ∫ x, h (-x) = ∫ x, h x := fun {h} hh ↦
    ⟨hh.comp_neg, integral_neg_eq_self h volume⟩
  have hi0 := integrable_truncatedPower_one_shift 0
  have hi_pi1 := integrable_truncatedPower_one_shift (Real.pi + 1)
  have hi_pi2 := integrable_truncatedPower_one_shift (2 * Real.pi - 1)
  have hi11 := integrable_truncatedPower_one_shift 11
  have hi12 := integrable_truncatedPower_one_shift 12
  have hi13 := integrable_truncatedPower_one_shift 13
  have hi14 := integrable_truncatedPower_one_shift 14
  have hit := integrable_exampleTail a
  have hv1_int : Integrable exV1 ∧ ∫ x, exV1 x = 2 := by
    have heq : exV1 = fun x ↦ truncatedPower 1 (x - (Real.pi + 1)) +
        truncatedPower 1 (x - (2 * Real.pi - 1)) := by
      ext x
      rw [exV1_apply, show x - Real.pi - 1 = x - (Real.pi + 1) by ring,
        show x - 2 * Real.pi + 1 = x - (2 * Real.pi - 1) by ring]
    rw [heq]
    refine ⟨hi_pi1.1.add hi_pi2.1, ?_⟩
    rw [integral_add hi_pi1.1 hi_pi2.1, hi_pi1.2, hi_pi2.2]
    norm_num
  have hv2_int : Integrable exV2 ∧ ∫ x, exV2 x = 4 := by
    let g₁ : ℝ → ℝ := fun x ↦ truncatedPower 1 (x - 11)
    let g₂ : ℝ → ℝ := fun x ↦ truncatedPower 1 (x - 12)
    let g₃ : ℝ → ℝ := fun x ↦ truncatedPower 1 (x - 13)
    let g₄ : ℝ → ℝ := fun x ↦ truncatedPower 1 (x - 14)
    have heq_exV2 : exV2 = fun x ↦ (g₁ x + g₂ x + g₃ x) + g₄ x := by
      ext x
      exact exV2_apply x
    have hint2 : Integrable exV2 := by
      rw [heq_exV2]
      exact ((hi11.1.add hi12.1).add hi13.1).add hi14.1
    refine ⟨hint2, ?_⟩
    have h12 : Integrable (fun x ↦ g₁ x + g₂ x) := hi11.1.add hi12.1
    have h123 : Integrable (fun x ↦ g₁ x + g₂ x + g₃ x) := h12.add hi13.1
    rw [heq_exV2, integral_add h123 hi14.1, integral_add h12 hi13.1,
      integral_add hi11.1 hi12.1]
    change (∫ x, g₁ x) + (∫ x, g₂ x) + (∫ x, g₃ x) + ∫ x, g₄ x = 4
    rw [hi11.2, hi12.2, hi13.2, hi14.2]
    norm_num
  have ht_int : Integrable (fun x : ℝ ↦ truncatedPower 1 x) ∧
      ∫ x : ℝ, truncatedPower 1 x = 1 := by
    simpa using hi0
  have hv1_neg := hint_neg hv1_int.1
  have hv2_neg := hint_neg hv2_int.1
  have hit_neg := hint_neg hit.1
  have hg_real_eq : exampleF2NegCand a = fun x ↦ ((truncatedPower 1 x -
      (1 / 8 : ℝ) * (exV1 x + exV1 (-x)) -
      (1 / 16 : ℝ) * (exV2 x + exV2 (-x)) -
      (1 / 4 : ℝ) * (exampleTail a x + exampleTail a (-x)) : ℝ) : ℂ) := by
    ext x
    dsimp [exampleF2NegCand]
    push_cast
    ring
  have hsub_val :
      ∫ x : ℝ, (truncatedPower 1 x - (1 / 8 : ℝ) * (exV1 x + exV1 (-x)) -
        (1 / 16 : ℝ) * (exV2 x + exV2 (-x)) -
        (1 / 4 : ℝ) * (exampleTail a x + exampleTail a (-x))) = -1 / 2 := by
    let f₀ : ℝ → ℝ := fun x ↦ truncatedPower 1 x
    let f₁ : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * (exV1 x + exV1 (-x))
    let f₂ : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * (exV2 x + exV2 (-x))
    let f₃ : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (exampleTail a x + exampleTail a (-x))
    have hf₀ : Integrable f₀ := ht_int.1
    have hf₁ : Integrable f₁ := (hv1_int.1.add hv1_neg.1).const_mul _
    have hf₂ : Integrable f₂ := (hv2_int.1.add hv2_neg.1).const_mul _
    have hf₃ : Integrable f₃ := (hit.1.add hit_neg.1).const_mul _
    have h12 : Integrable (fun x ↦ f₀ x - f₁ x) := hf₀.sub hf₁
    have h123 : Integrable (fun x ↦ f₀ x - f₁ x - f₂ x) := h12.sub hf₂
    have hf1_int : ∫ x, f₁ x = 1 / 2 := by
      dsimp [f₁]; rw [integral_const_mul, integral_add hv1_int.1 hv1_neg.1, hv1_int.2,
        hv1_neg.2, hv1_int.2]; norm_num
    have hf2_int : ∫ x, f₂ x = 1 / 2 := by
      dsimp [f₂]; rw [integral_const_mul, integral_add hv2_int.1 hv2_neg.1, hv2_int.2,
        hv2_neg.2, hv2_int.2]; norm_num
    have hf3_int : ∫ x, f₃ x = 1 / 2 := by
      dsimp [f₃]; rw [integral_const_mul, integral_add hit.1 hit_neg.1, hit.2,
        hit_neg.2, hit.2]; norm_num
    change ∫ x : ℝ, (f₀ x - f₁ x - f₂ x) - f₃ x = -1 / 2
    rw [integral_sub h123 hf₃, integral_sub h12 hf₂, integral_sub hf₀ hf₁,
      ht_int.2, hf1_int, hf2_int, hf3_int]
    norm_num
  rw [hg_real_eq, integral_complex_ofReal, Complex.ofReal_re, hsub_val]

private lemma exampleF2PosMod_ne_zero_Ioo_zero (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    exampleF2PosMod a x ≠ 0 := by
  have ht := truncatedPower_one_pos_iff.mpr hx
  dsimp [exampleF2PosMod]
  linarith [exV1_nonneg x, exV1_nonneg (-x), exV2_nonneg x, exV2_nonneg (-x),
    exampleTail_nonneg a x, exampleTail_nonneg a (-x)]

private lemma exampleF2PosMod_ne_zero_Ioo_pi (a : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo Real.pi (2 * Real.pi)) : exampleF2PosMod a x ≠ 0 := by
  have hv1 := exV1_pos_iff.mpr hx
  dsimp [exampleF2PosMod]
  linarith [truncatedPower_nonneg 1 x, exV1_nonneg (-x), exV2_nonneg x, exV2_nonneg (-x),
    exampleTail_nonneg a x, exampleTail_nonneg a (-x)]

private lemma exampleF2PosMod_ne_zero_Ioo_ten (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (10 : ℝ) 15) :
    exampleF2PosMod a x ≠ 0 := by
  have hv2 := exV2_pos_iff.mpr hx
  dsimp [exampleF2PosMod]
  linarith [truncatedPower_nonneg 1 x, exV1_nonneg x, exV1_nonneg (-x), exV2_nonneg (-x),
    exampleTail_nonneg a x, exampleTail_nonneg a (-x)]

private lemma exampleF2PosMod_ne_zero_Ioi (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioi a) :
    exampleF2PosMod a x ≠ 0 := by
  have htp := exampleTail_pos_iff.mpr hx
  dsimp [exampleF2PosMod]
  linarith [truncatedPower_nonneg 1 x, exV1_nonneg x, exV1_nonneg (-x), exV2_nonneg x,
    exV2_nonneg (-x), exampleTail_nonneg a (-x)]

private lemma exampleF2Bracketed_root_eq_on_central {a : ℝ} (ha : 15 < a) {g : ℝ → ℂ}
    (hg : g ∈ posDefRoots 2 (exampleF2Bracketed a 2)) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    g x = (exampleF2PosMod a x : ℂ) := by
  rcases comp_sign_on_interval hg (exampleF2PosMod_sq ha)
      (isConnected_Ioo (by norm_num)).isPreconnected
      (fun _ hy ↦ exampleF2PosMod_ne_zero_Ioo_zero a hy)
      (continuous_exampleF2PosMod a) with hp | hn
  · exact hp x hx
  · exfalso
    have hre := congrArg Complex.re (hn 0 ⟨by norm_num, by norm_num⟩)
    have hv0 : 1 ≤ exampleF2PosMod a 0 := by
      have ht0 : truncatedPower 1 0 = 1 := truncatedPower_zero_right 1
      dsimp [exampleF2PosMod]
      linarith [exV1_nonneg 0, exV1_nonneg (-0), exV2_nonneg 0, exV2_nonneg (-0),
        exampleTail_nonneg a 0, exampleTail_nonneg a (-0)]
    have hg0 := (mem_posDefRoots_iff.mp hg).1.map_zero_re_pos
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith

private noncomputable def exampleF2SignMap (a : ℝ)
    (g : posDefRoots 2 (exampleF2Bracketed a 2)) : Bool × Bool × Bool := by
  classical
  exact (decide (g.1 (Real.pi + 1) = (exampleF2PosMod a (Real.pi + 1) : ℂ)),
    decide (g.1 11 = (exampleF2PosMod a 11 : ℂ)),
    decide (g.1 (a + 1) = (exampleF2PosMod a (a + 1) : ℂ)))

private lemma exampleF2SignMap_injective {a : ℝ} (ha : 15 < a) :
    Function.Injective (exampleF2SignMap a) := by
  classical
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcomp_eq : ∀ {g₁ g₂ : posDefRoots 2 (exampleF2Bracketed a 2)}
      (I : Set ℝ) (x₀ : ℝ), IsPreconnected I → x₀ ∈ I → (∀ x ∈ I, exampleF2PosMod a x ≠ 0) →
      decide (g₁.1 x₀ = (exampleF2PosMod a x₀ : ℂ)) =
        decide (g₂.1 x₀ = (exampleF2PosMod a x₀ : ℂ)) →
      ∀ x ∈ I, g₁.1 x = g₂.1 x := by
    intro g₁ g₂ I x₀ hI hx₀ hne hdec
    rcases comp_sign_on_interval g₁.2 (exampleF2PosMod_sq ha) hI hne
        (continuous_exampleF2PosMod a) with h1p | h1n <;>
      rcases comp_sign_on_interval g₂.2 (exampleF2PosMod_sq ha) hI hne
        (continuous_exampleF2PosMod a) with h2p | h2n
    · exact fun x hx ↦ (h1p x hx).trans (h2p x hx).symm
    · exfalso
      have hneq : -(exampleF2PosMod a x₀ : ℂ) ≠ (exampleF2PosMod a x₀ : ℂ) :=
        fun heq ↦ hne x₀ hx₀ <| by
          have hre := congrArg Complex.re heq
          simp only [Complex.neg_re, Complex.ofReal_re] at hre
          linarith
      simp [h1p x₀ hx₀, h2n x₀ hx₀, hneq] at hdec
    · exfalso
      have hneq : -(exampleF2PosMod a x₀ : ℂ) ≠ (exampleF2PosMod a x₀ : ℂ) :=
        fun heq ↦ hne x₀ hx₀ <| by
          have hre := congrArg Complex.re heq
          simp only [Complex.neg_re, Complex.ofReal_re] at hre
          linarith
      simp [h1n x₀ hx₀, h2p x₀ hx₀, hneq] at hdec
    · exact fun x hx ↦ (h1n x hx).trans (h2n x hx).symm
  intro g₁ g₂ hsg
  have hg₁ := mem_posDefRoots_iff.mp g₁.2
  have hg₂ := mem_posDefRoots_iff.mp g₂.2
  have h1_eq := hcomp_eq (Set.Ioo Real.pi (2 * Real.pi)) (Real.pi + 1)
    (isConnected_Ioo (by linarith)).isPreconnected ⟨by linarith, by linarith⟩
    (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioo_pi a hx)
    (by simpa [exampleF2SignMap] using congrArg Prod.fst hsg)
  have h2_eq := hcomp_eq (Set.Ioo 10 15) 11
    (isConnected_Ioo (by norm_num)).isPreconnected ⟨by norm_num, by norm_num⟩
    (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioo_ten a hx)
    (by simpa [exampleF2SignMap] using congrArg (fun p ↦ p.2.1) hsg)
  have h3_eq := hcomp_eq (Set.Ioi a) (a + 1)
    isConnected_Ioi.isPreconnected (Set.mem_Ioi.mpr (by linarith))
    (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioi a hx)
    (by simpa [exampleF2SignMap] using congrArg (fun p ↦ p.2.2) hsg)
  ext x
  rcases exampleF2_disjoint_cases ha x with
      ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rw [exampleF2Bracketed_root_eq_on_central ha g₁.2 hx,
      exampleF2Bracketed_root_eq_on_central ha g₂.2 hx]
  · exact h1_eq x hx
  · rw [← neg_neg x, hg₁.1.map_neg, hg₂.1.map_neg, h1_eq (-x) hx]
  · exact h2_eq x hx
  · rw [← neg_neg x, hg₁.1.map_neg, hg₂.1.map_neg, h2_eq (-x) hx]
  · exact h3_eq x hx
  · rw [← neg_neg x, hg₁.1.map_neg, hg₂.1.map_neg, h3_eq (-x) hx]
  · have hv0 : exampleF2PosMod a x = 0 := by simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6, h7]
    have hsq1 : g₁.1 x ^ 2 = 0 := by
      have hp : (g₁.1 ^ 2) x = exampleF2Bracketed a 2 x := congr_fun hg₁.2 x
      change (g₁.1 x) ^ 2 = exampleF2Bracketed a 2 x at hp
      rw [hp, ← exampleF2PosMod_sq ha x, hv0, Complex.ofReal_zero, zero_pow (by omega)]
    have hsq2 : g₂.1 x ^ 2 = 0 := by
      have hp : (g₂.1 ^ 2) x = exampleF2Bracketed a 2 x := congr_fun hg₂.2 x
      change (g₂.1 x) ^ 2 = exampleF2Bracketed a 2 x at hp
      rw [hp, ← exampleF2PosMod_sq ha x, hv0, Complex.ofReal_zero, zero_pow (by omega)]
    rw [sq_eq_zero_iff.mp hsq1, sq_eq_zero_iff.mp hsq2]

/-- For `15 < a` and `n = 2`, `exampleF2Bracketed a 2` admits at most `7` quadratic
positive-definite roots (so the count cannot reach `2 ^ 3 = 8` or `2 ^ 7 = 128`). -/
theorem card_posDefRoots_exampleF2Bracketed_le {a : ℝ} (ha : 15 < a) :
    (posDefRoots 2 (exampleF2Bracketed a 2)).encard ≤ 7 := by
  classical
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hnot_mem_fff : ∀ g : posDefRoots 2 (exampleF2Bracketed a 2),
      exampleF2SignMap a g ≠ (false, false, false) := by
    intro g hfff
    have hg := mem_posDefRoots_iff.mp g.2
    have hcomp_neg : ∀ (I : Set ℝ) (x₀ : ℝ), IsPreconnected I → x₀ ∈ I →
        (∀ x ∈ I, exampleF2PosMod a x ≠ 0) → g.1 x₀ ≠ (exampleF2PosMod a x₀ : ℂ) →
        ∀ x ∈ I, g.1 x = -(exampleF2PosMod a x : ℂ) := by
      intro I x₀ hI hx₀ hne hnot
      rcases comp_sign_on_interval g.2 (exampleF2PosMod_sq ha) hI hne
          (continuous_exampleF2PosMod a) with hp | hn
      · exact absurd (hp x₀ hx₀) hnot
      · exact hn
    have h1_neg := hcomp_neg (Set.Ioo Real.pi (2 * Real.pi)) (Real.pi + 1)
      (isConnected_Ioo (by linarith)).isPreconnected ⟨by linarith, by linarith⟩
      (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioo_pi a hx)
      (by simpa [exampleF2SignMap] using congrArg Prod.fst hfff)
    have h2_neg := hcomp_neg (Set.Ioo 10 15) 11
      (isConnected_Ioo (by norm_num)).isPreconnected ⟨by norm_num, by norm_num⟩
      (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioo_ten a hx)
      (by simpa [exampleF2SignMap] using congrArg (fun p ↦ p.2.1) hfff)
    have h3_neg := hcomp_neg (Set.Ioi a) (a + 1)
      isConnected_Ioi.isPreconnected (Set.mem_Ioi.mpr (by linarith))
      (fun _ hx ↦ exampleF2PosMod_ne_zero_Ioi a hx)
      (by simpa [exampleF2SignMap] using congrArg (fun p ↦ p.2.2) hfff)
    have hsym_v : ∀ y : ℝ, exampleF2PosMod a (-y) = exampleF2PosMod a y := fun y ↦ by
      simp only [exampleF2PosMod, truncatedPower_neg, neg_neg]
      ring
    have hg_eq : g.1 = exampleF2NegCand a := by
      ext x
      rcases exampleF2_disjoint_cases ha x with
          ⟨hx, h1, h2, h3, h4, h5, h6⟩ | ⟨hx, h1, h2, h3, h4, h5, h6⟩ |
          ⟨hx, h1, h2, h3, h4, h5, h6⟩ | ⟨hx, h1, h2, h3, h4, h5, h6⟩ |
          ⟨hx, h1, h2, h3, h4, h5, h6⟩ | ⟨hx, h1, h2, h3, h4, h5, h6⟩ |
          ⟨hx, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
      · rw [exampleF2Bracketed_root_eq_on_central ha g.2 hx]
        simp [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6]
      · rw [h1_neg x hx]
        simp [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6]
      · rw [← neg_neg x, hg.1.map_neg, h1_neg (-x) hx, neg_neg, hsym_v x]
        rw [show -(exampleF2PosMod a x : ℂ) = (((-exampleF2PosMod a x : ℝ) : ℂ)) by push_cast; rfl,
          Complex.conj_ofReal]
        simp only [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6, Complex.ofReal_zero,
          mul_zero, zero_add, add_zero, sub_zero, zero_sub]
        push_cast; rfl
      · rw [h2_neg x hx]
        simp [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6]
      · rw [← neg_neg x, hg.1.map_neg, h2_neg (-x) hx, neg_neg, hsym_v x]
        rw [show -(exampleF2PosMod a x : ℂ) = (((-exampleF2PosMod a x : ℝ) : ℂ)) by push_cast; rfl,
          Complex.conj_ofReal]
        simp only [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6, Complex.ofReal_zero,
          mul_zero, zero_add, add_zero, sub_zero, zero_sub]
        push_cast; rfl
      · rw [h3_neg x hx]
        simp [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6]
      · rw [← neg_neg x, hg.1.map_neg, h3_neg (-x) hx, neg_neg, hsym_v x]
        rw [show -(exampleF2PosMod a x : ℂ) = (((-exampleF2PosMod a x : ℝ) : ℂ)) by push_cast; rfl,
          Complex.conj_ofReal]
        simp only [exampleF2PosMod, exampleF2NegCand, h1, h2, h3, h4, h5, h6, Complex.ofReal_zero,
          mul_zero, zero_add, add_zero, sub_zero, zero_sub]
        push_cast; rfl
      · have hv0 : exampleF2PosMod a x = 0 := by simp [exampleF2PosMod, h1, h2, h3, h4, h5, h6, h7]
        have hsq : g.1 x ^ 2 = 0 := by
          have hp : (g.1 ^ 2) x = exampleF2Bracketed a 2 x := congr_fun hg.2 x
          change (g.1 x) ^ 2 = exampleF2Bracketed a 2 x at hp
          rw [hp, ← exampleF2PosMod_sq ha x, hv0, Complex.ofReal_zero, zero_pow (by norm_num)]
        rw [sq_eq_zero_iff.mp hsq]
        simp [exampleF2NegCand, h1, h2, h3, h4, h5, h6, h7]
    have hg_int_re := integral_re_exampleF2NegCand a
    have hnonneg : 0 ≤ (∫ x : ℝ, exampleF2NegCand a x).re := by
      have hfourier0 : ∫ x : ℝ, exampleF2NegCand a x = 𝓕 (exampleF2NegCand a) 0 := by
        rw [Real.fourier_real_eq]
        simp
      rw [hfourier0, ← hg_eq]
      exact fourier_re_nonneg_of_posSemidef g.1 hg.1.isPositiveDefiniteSub.posSemidef
        hg.1.continuous 0
    linarith
  let T : Type := {p : Bool × Bool × Bool // p ≠ (false, false, false)}
  have hinj_sub : Function.Injective (fun g : posDefRoots 2 (exampleF2Bracketed a 2) ↦
      (⟨exampleF2SignMap a g, hnot_mem_fff g⟩ : T)) := fun g₁ g₂ h ↦
    exampleF2SignMap_injective ha (congrArg Subtype.val h)
  have hcard := ENat.card_le_card_of_injective hinj_sub
  have hT_card : Fintype.card T = 7 := by decide
  rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, hT_card] at hcard
  exact hcard

/-- For `15 < a`, `exampleF2Bracketed a 2` does not have `2^7` quadratic roots. -/
theorem card_posDefRoots_exampleF2Bracketed_ne {a : ℝ} (ha : 15 < a) :
    (posDefRoots 2 (exampleF2Bracketed a 2)).encard ≠ (2 : ℕ∞) ^ 7 := by
  intro h
  have hle := card_posDefRoots_exampleF2Bracketed_le ha
  rw [h] at hle
  norm_num at hle

/-- For `15 < a`, `exampleF2Bracketed a 2` does not have `2 ^ 3 = 8` quadratic roots (showing that
retaining the unscaled central term `Λ₂` prevents reaching the `2 ^ 3` root bound). -/
theorem card_posDefRoots_exampleF2Bracketed_ne_eight {a : ℝ} (ha : 15 < a) :
    (posDefRoots 2 (exampleF2Bracketed a 2)).encard ≠ (2 : ℕ∞) ^ 3 := by
  intro h
  have hle := card_posDefRoots_exampleF2Bracketed_le ha
  rw [h] at hle
  norm_num at hle

/-- Repaired $7$-component unbounded-support sum with central term `(2 Λ₁)^n = 2^n Λₙ` and
symmetrically bracketed dyadic tent-series tails on `(-∞, -a)` and `(a, ∞)`. -/
noncomputable def exampleF2Repaired (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((2 : ℂ) ^ n - 1) * (truncatedPower n x : ℂ) + exampleF1 n x +
    (1 / (2 : ℂ) ^ (2 * n)) *
      (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n)

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF2Repaired`. -/
theorem exampleF2Repaired_def (a : ℝ) (n : ℕ) :
    exampleF2Repaired a n = fun x ↦
      ((2 : ℂ) ^ n - 1) * (truncatedPower n x : ℂ) + exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) *
          (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF2Repaired`. -/
@[grind =]
theorem exampleF2Repaired_apply (a : ℝ) (n : ℕ) (x : ℝ) :
    exampleF2Repaired a n x =
      ((2 : ℂ) ^ n - 1) * (truncatedPower n x : ℂ) + exampleF1 n x +
        (1 / (2 : ℂ) ^ (2 * n)) *
          (((exampleTail a x : ℝ) : ℂ) ^ n + ((exampleTail a (-x) : ℝ) : ℂ) ^ n) := by
  rfl

private lemma exampleF2Repaired_eq_sum (a : ℝ) (n : ℕ) (x : ℝ) :
    exampleF2Repaired a n x =
      (2 * truncatedPower 1 x : ℂ) ^ n +
        (1 / 8 : ℂ) ^ n * ((exV1 x : ℂ) ^ n + (exV1 (-x) : ℂ) ^ n) +
        (1 / 16 : ℂ) ^ n * ((exV2 x : ℂ) ^ n + (exV2 (-x) : ℂ) ^ n) +
        (1 / 4 : ℂ) ^ n * ((exampleTail a x : ℂ) ^ n + (exampleTail a (-x) : ℂ) ^ n) := by
  rw [exampleF2Repaired_apply, exampleF1_eq_sum n x, truncatedPower_natCast n x,
    Complex.ofReal_pow]
  have hpow2 : (1 / (2 : ℂ) ^ (2 * n)) = (1 / 4 : ℂ) ^ n := by
    rw [one_div, one_div, inv_pow, pow_mul]
    norm_num
  rw [hpow2, mul_pow]
  ring

private lemma exampleF2Repaired_real_sum_ne_zero_iff {a : ℝ} {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    (2 * truncatedPower 1 x) ^ n +
      (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
      (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) +
      (1 / 4 : ℝ) ^ n * (exampleTail a x ^ n + exampleTail a (-x) ^ n) ≠ 0 ↔
    0 < truncatedPower 1 x ∨ 0 < exV1 x ∨ 0 < exV1 (-x) ∨
      0 < exV2 x ∨ 0 < exV2 (-x) ∨ 0 < exampleTail a x ∨ 0 < exampleTail a (-x) := by
  have ht0 : 0 ≤ (2 * truncatedPower 1 x) ^ n :=
    pow_nonneg (mul_nonneg zero_le_two (truncatedPower_nonneg 1 x)) n
  have hv1p : 0 ≤ (1 / 8 : ℝ) ^ n * exV1 x ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exV1_nonneg x) n)
  have hv1n : 0 ≤ (1 / 8 : ℝ) ^ n * exV1 (-x) ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exV1_nonneg (-x)) n)
  have hv2p : 0 ≤ (1 / 16 : ℝ) ^ n * exV2 x ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exV2_nonneg x) n)
  have hv2n : 0 ≤ (1 / 16 : ℝ) ^ n * exV2 (-x) ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exV2_nonneg (-x)) n)
  have htp : 0 ≤ (1 / 4 : ℝ) ^ n * exampleTail a x ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exampleTail_nonneg a x) n)
  have htn : 0 ≤ (1 / 4 : ℝ) ^ n * exampleTail a (-x) ^ n :=
    mul_nonneg (by positivity) (pow_nonneg (exampleTail_nonneg a (-x)) n)
  have hnonneg : 0 ≤ (2 * truncatedPower 1 x) ^ n +
      (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
      (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) +
      (1 / 4 : ℝ) ^ n * (exampleTail a x ^ n + exampleTail a (-x) ^ n) := by
    linarith
  constructor
  · intro hne
    have hpos := lt_of_le_of_ne hnonneg hne.symm
    by_contra hnone
    simp only [not_or, not_lt] at hnone
    have e0 : truncatedPower 1 x = 0 := le_antisymm hnone.1 (truncatedPower_nonneg 1 x)
    have e1 : exV1 x = 0 := le_antisymm hnone.2.1 (exV1_nonneg x)
    have e2 : exV1 (-x) = 0 := le_antisymm hnone.2.2.1 (exV1_nonneg (-x))
    have e3 : exV2 x = 0 := le_antisymm hnone.2.2.2.1 (exV2_nonneg x)
    have e4 : exV2 (-x) = 0 := le_antisymm hnone.2.2.2.2.1 (exV2_nonneg (-x))
    have e5 : exampleTail a x = 0 := le_antisymm hnone.2.2.2.2.2.1 (exampleTail_nonneg a x)
    have e6 : exampleTail a (-x) = 0 :=
      le_antisymm hnone.2.2.2.2.2.2 (exampleTail_nonneg a (-x))
    simp [e0, e1, e2, e3, e4, e5, e6, hn] at hpos
  · rintro (h | h | h | h | h | h | h)
    · have hpos : 0 < (2 * truncatedPower 1 x) ^ n := pow_pos (by linarith) n
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 8 : ℝ) ^ n * exV1 x ^ n := mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 8 : ℝ) ^ n * exV1 (-x) ^ n := mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 16 : ℝ) ^ n * exV2 x ^ n := mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 16 : ℝ) ^ n * exV2 (-x) ^ n := mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 4 : ℝ) ^ n * exampleTail a x ^ n :=
        mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)
    · have hpos : 0 < (1 / 4 : ℝ) ^ n * exampleTail a (-x) ^ n :=
        mul_pos (by positivity) (pow_pos h n)
      exact ne_of_gt (by linarith)

/-- For `2 ≤ n` and any `a : ℝ`, the essential support of `exampleF2Repaired a n` equals
`(-∞, -a) ∪ (-15, -10) ∪ (-2π, -π) ∪ (-1, 1) ∪ (π, 2π) ∪ (10, 15) ∪ (a, ∞)` (whose seven open
intervals are pairwise disjoint when `15 < a`). -/
theorem essentialSupport_exampleF2Repaired {a : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    essentialSupport (exampleF2Repaired a n) =
      Set.Iio (-a) ∪ Set.Ioo (-15) (-10) ∪ Set.Ioo (-2 * Real.pi) (-Real.pi) ∪
        Set.Ioo (-1) 1 ∪ Set.Ioo Real.pi (2 * Real.pi) ∪ Set.Ioo 10 15 ∪ Set.Ioi a := by
  have hn0 : n ≠ 0 := by omega
  ext x
  rw [mem_essentialSupport_iff, exampleF2Repaired_eq_sum a n x]
  have hre :
      (2 * (truncatedPower 1 x : ℂ)) ^ n +
        (1 / 8 : ℂ) ^ n * ((exV1 x : ℂ) ^ n + (exV1 (-x) : ℂ) ^ n) +
        (1 / 16 : ℂ) ^ n * ((exV2 x : ℂ) ^ n + (exV2 (-x) : ℂ) ^ n) +
        (1 / 4 : ℂ) ^ n * ((exampleTail a x : ℂ) ^ n + (exampleTail a (-x) : ℂ) ^ n) =
      (((2 * truncatedPower 1 x) ^ n +
        (1 / 8 : ℝ) ^ n * (exV1 x ^ n + exV1 (-x) ^ n) +
        (1 / 16 : ℝ) ^ n * (exV2 x ^ n + exV2 (-x) ^ n) +
        (1 / 4 : ℝ) ^ n * (exampleTail a x ^ n + exampleTail a (-x) ^ n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, Complex.ofReal_ne_zero, exampleF2Repaired_real_sum_ne_zero_iff hn0 x]
  have hneg_tail_iff : 0 < exampleTail a (-x) ↔ x ∈ Set.Iio (-a) := by
    rw [exampleTail_pos_iff, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [truncatedPower_one_pos_iff, exV1_pos_iff, exV1_neg_pos_iff,
    exV2_pos_iff, exV2_neg_pos_iff, exampleTail_pos_iff, hneg_tail_iff]
  simp only [Set.mem_union, Set.mem_Ioi]
  tauto

/-- Component count of the essential support of `exampleF2Repaired a n` for `15 < a` and
`2 ≤ n` is `7`. -/
theorem compCount_essentialSupport_exampleF2Repaired {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    compCount (essentialSupport (exampleF2Repaired a n)) = 7 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let I : Fin 7 → Set ℝ := ![
    Set.Iio (-a),
    Set.Ioo (-15) (-10),
    Set.Ioo (-2 * Real.pi) (-Real.pi),
    Set.Ioo (-1) 1,
    Set.Ioo Real.pi (2 * Real.pi),
    Set.Ioo 10 15,
    Set.Ioi a
  ]
  have hS_eq : essentialSupport (exampleF2Repaired a n) = ⋃ i, I i := by
    rw [essentialSupport_exampleF2Repaired hn]
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, I, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_union]
    tauto
  have hconn : ∀ i : Fin 7, IsConnected (I i) := by
    intro i
    fin_cases i
    · exact isConnected_Iio
    · exact isConnected_Ioo (by norm_num)
    · exact isConnected_Ioo (by linarith)
    · exact isConnected_Ioo (by norm_num)
    · exact isConnected_Ioo (by linarith)
    · exact isConnected_Ioo (by norm_num)
    · exact isConnected_Ioi
  have hopen : ∀ i : Fin 7, IsOpen (I i) := by
    intro i
    fin_cases i
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  have hfront_Iio : frontier (Set.Iio (-a)) = {-a} := by
    rw [frontier_eq_closure_inter_closure, closure_Iio, Set.compl_Iio, closure_Ici]
    ext x
    simp [le_antisymm_iff]
  have hfront_pt : ∀ (i : Fin 7) {z : ℝ}, z ∈ frontier (I i) →
      ∀ j : Fin 7, z ∉ I j := by
    have hlt1 : (-2 : ℝ) * Real.pi < -Real.pi := by linarith
    have hlt2 : Real.pi < 2 * Real.pi := by linarith
    intro i z hz j hj
    have hsub : z = -a ∨ z = -15 ∨ z = -10 ∨ z = -2 * Real.pi ∨ z = -Real.pi ∨
        z = -1 ∨ z = 1 ∨ z = Real.pi ∨ z = 2 * Real.pi ∨ z = 10 ∨ z = 15 ∨ z = a := by
      fin_cases i <;> dsimp [I] at hz
      · rw [hfront_Iio] at hz; simp_all
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo hlt1] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo hlt2] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioo (by norm_num)] at hz; rcases hz with rfl | rfl <;> simp
      · rw [frontier_Ioi] at hz; simp_all
    fin_cases j <;> dsimp [I] at hj <;> simp only [Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi] at hj <;>
      rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith
  have hdisj : Pairwise fun i j : Fin 7 ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> dsimp [I] at hxi hxj <;>
      simp only [Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi] at hxi hxj
    all_goals first | exact hij rfl | linarith
  have hfront : ∀ i : Fin 7, Disjoint (frontier (I i)) (⋃ j, I j) := by
    intro i
    rw [Set.disjoint_left]
    intro z hz hU
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    exact hfront_pt i hz j hj
  rw [hS_eq, compCount_iUnion_of_disjoint_frontier hconn hopen hdisj hfront,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num

/-- Phase-indexed `n`-th root family `(p₁, p₂, p₃) : ZMod n × ZMod n × ZMod n` for
`Papers.arxiv_2210_03503.exampleF2Repaired`. -/
noncomputable def exampleF2Root (a : ℝ) (n : ℕ) (p : ZMod n × ZMod n × ZMod n) (x : ℝ) : ℂ :=
  2 * (truncatedPower 1 x : ℂ) +
    (1 / 8 : ℂ) * (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
    (1 / 16 : ℂ) * (unitPhase n p.2.1 * (exV2 x : ℂ) + conj (unitPhase n p.2.1) * (exV2 (-x) : ℂ)) +
    (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
      conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ))

/-- Definitional expansion of `Papers.arxiv_2210_03503.exampleF2Root`. -/
theorem exampleF2Root_def (a : ℝ) (n : ℕ) (p : ZMod n × ZMod n × ZMod n) :
    exampleF2Root a n p = fun x ↦
      2 * (truncatedPower 1 x : ℂ) +
        (1 / 8 : ℂ) *
          (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
        (1 / 16 : ℂ) *
          (unitPhase n p.2.1 * (exV2 x : ℂ) + conj (unitPhase n p.2.1) * (exV2 (-x) : ℂ)) +
        (1 / 4 : ℂ) *
          (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
            conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2210_03503.exampleF2Root`. -/
@[grind =]
theorem exampleF2Root_apply (a : ℝ) (n : ℕ) (p : ZMod n × ZMod n × ZMod n) (x : ℝ) :
    exampleF2Root a n p x =
      2 * (truncatedPower 1 x : ℂ) +
        (1 / 8 : ℂ) *
          (unitPhase n p.1 * (exV1 x : ℂ) + conj (unitPhase n p.1) * (exV1 (-x) : ℂ)) +
        (1 / 16 : ℂ) *
          (unitPhase n p.2.1 * (exV2 x : ℂ) + conj (unitPhase n p.2.1) * (exV2 (-x) : ℂ)) +
        (1 / 4 : ℂ) *
          (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
            conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)) := by
  rfl

private lemma exampleF2Root_continuous (a : ℝ) (n : ℕ) (p : ZMod n × ZMod n × ZMod n) :
    Continuous (exampleF2Root a n p) := by
  have h1 : Continuous (fun x : ℝ ↦ (truncatedPower 1 x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_truncatedPower zero_lt_one)
  have h2 : Continuous (fun x : ℝ ↦ (exV1 x : ℂ)) := by
    simp_rw [exV1_apply, Complex.ofReal_add]
    exact (h1.comp (by fun_prop)).add (h1.comp (by fun_prop))
  have h3 : Continuous (fun x : ℝ ↦ (exV2 x : ℂ)) := by
    simp_rw [exV2_apply, Complex.ofReal_add]
    exact (((h1.comp (by fun_prop)).add (h1.comp (by fun_prop))).add
      (h1.comp (by fun_prop))).add (h1.comp (by fun_prop))
  have ht : Continuous (fun x : ℝ ↦ (exampleTail a x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_exampleTail a)
  exact (((continuous_const.mul h1).add (continuous_const.mul ((continuous_const.mul h2).add
    (continuous_const.mul (h2.comp continuous_neg))))).add
    (continuous_const.mul ((continuous_const.mul h3).add
      (continuous_const.mul (h3.comp continuous_neg))))).add
    (continuous_const.mul ((continuous_const.mul ht).add
      (continuous_const.mul (ht.comp continuous_neg))))

/-- Subtraction-form positive definiteness of each `exampleF2Root a n p`. -/
theorem exampleF2Root_isPositiveDefiniteSub (a : ℝ) (n : ℕ)
    (p : ZMod n × ZMod n × ZMod n) : IsPositiveDefiniteSub (exampleF2Root a n p) := by
  have hΛ : IsPositiveDefiniteSub (fun x : ℝ ↦ (truncatedPower 1 x : ℂ)) :=
    (isPositiveDefiniteSub_truncatedPower_iff zero_lt_one).mpr le_rfl
  have hterm : ∀ (τ : ℝ) (z : ℂ), ‖z‖ = 1 →
      IsPositiveDefiniteSub (fun x : ℝ ↦
        2 * (truncatedPower 1 x : ℂ) + z * (truncatedPower 1 (x - τ) : ℂ) +
          conj z * (truncatedPower 1 (x + τ) : ℂ)) := by
    intro τ z hz
    simpa [truncatedPower_neg, sub_eq_add_neg] using
      isPositiveDefiniteSub_two_mul_add_unit_shift hΛ τ hz
  have htail_pd : IsPositiveDefiniteSub (fun x : ℝ ↦
      (1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
        (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
          conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ))) := by
    let T : ℕ → ℝ → ℂ := fun r x ↦
      (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
        (2 * (truncatedPower 1 x : ℂ) +
          unitPhase n p.2.2 * (truncatedPower 1 (x - (a + ((r + 1 : ℕ) : ℝ))) : ℂ) +
          conj (unitPhase n p.2.2) * (truncatedPower 1 (x + (a + ((r + 1 : ℕ) : ℝ))) : ℂ))
    let S : ℕ → ℝ → ℂ := fun N x ↦ ∑ r ∈ Finset.range N, T r x
    have hT_pd : ∀ r : ℕ, IsPositiveDefiniteSub (T r) := fun r ↦ by
      have hc : (0 : ℂ) ≤ (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) := by
        rw [show (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) =
            (((1 / 4 * (1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ)) by push_cast; rfl]
        exact Complex.zero_le_real.mpr (by positivity)
      exact (hterm _ _ (norm_unitPhase n p.2.2)).const_mul hc
    have hS_pd : ∀ N : ℕ, IsPositiveDefiniteSub (S N) := fun N ↦
      IsPositiveDefiniteSub.sum fun r _ ↦ hT_pd r
    have hlim : ∀ x : ℝ, Tendsto (fun N ↦ S N x) atTop
        (𝓝 ((1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
          (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
            conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)))) := by
      intro x
      have hgeo : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) 1 := by
        have h1 : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) 2 := hasSum_geometric_two
        simpa [pow_succ', mul_comm] using (h1.mul_left (1 / 2 : ℝ))
      have hgeoC : HasSum (fun r : ℕ ↦ (1 / 2 : ℂ) ^ (r + 1)) (1 : ℂ) := by
        simpa using Complex.ofRealCLM.hasSum hgeo
      have hsum1 : HasSum (fun r : ℕ ↦ (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
          (2 * (truncatedPower 1 x : ℂ))) ((1 / 2 : ℂ) * (truncatedPower 1 x : ℂ)) := by
        have h := (hgeoC.mul_left (1 / 4 : ℂ)).mul_right (2 * (truncatedPower 1 x : ℂ))
        convert h using 1
        ring
      have hsum_pos_real : HasSum (fun r : ℕ ↦
          (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - (a + ((r + 1 : ℕ) : ℝ))))
          (exampleTail a x) := by
        have hs := (summable_exampleTail a x).hasSum
        simpa [exampleTail_apply, sub_sub] using hs
      have hsum_pos : HasSum (fun r : ℕ ↦ (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
          (unitPhase n p.2.2 * (truncatedPower 1 (x - (a + ((r + 1 : ℕ) : ℝ))) : ℂ)))
          ((1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ))) := by
        have hC : HasSum (fun r : ℕ ↦
            (((1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x - (a + ((r + 1 : ℕ) : ℝ))) : ℝ) : ℂ))
            (exampleTail a x : ℂ) :=
          Complex.ofRealCLM.hasSum hsum_pos_real
        have hm := hC.mul_left ((1 / 4 : ℂ) * unitPhase n p.2.2)
        convert hm using 1
        · ext r; push_cast; ring
        · ring
      have hsum_neg_real : HasSum (fun r : ℕ ↦
          (1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x + (a + ((r + 1 : ℕ) : ℝ))))
          (exampleTail a (-x)) := by
        have hs := (summable_exampleTail a (-x)).hasSum
        refine hs.congr_fun fun r ↦ ?_
        rw [← truncatedPower_neg]
        congr 2
        ring
      have hsum_neg : HasSum (fun r : ℕ ↦ (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
          (conj (unitPhase n p.2.2) * (truncatedPower 1 (x + (a + ((r + 1 : ℕ) : ℝ))) : ℂ)))
          ((1 / 4 : ℂ) * (conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ))) := by
        have hC : HasSum (fun r : ℕ ↦
            (((1 / 2 : ℝ) ^ (r + 1) * truncatedPower 1 (x + (a + ((r + 1 : ℕ) : ℝ))) : ℝ) : ℂ))
            (exampleTail a (-x) : ℂ) :=
          Complex.ofRealCLM.hasSum hsum_neg_real
        have hm := hC.mul_left ((1 / 4 : ℂ) * conj (unitPhase n p.2.2))
        convert hm using 1
        · ext r; push_cast; ring
        · ring
      have htot := ((hsum1.add hsum_pos).add hsum_neg).tendsto_sum_nat
      have hsum_eq : (fun N ↦ ∑ r ∈ Finset.range N, ((1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
          (2 * (truncatedPower 1 x : ℂ)) +
          (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
            (unitPhase n p.2.2 * (truncatedPower 1 (x - (a + ((r + 1 : ℕ) : ℝ))) : ℂ)) +
          (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (r + 1) *
            (conj (unitPhase n p.2.2) *
              (truncatedPower 1 (x + (a + ((r + 1 : ℕ) : ℝ))) : ℂ)))) =
          fun N ↦ S N x := by
        ext N
        simp only [S, T]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      have hlim_eq :
          (1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
            (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ)) +
            (1 / 4 : ℂ) * (conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)) =
          (1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
            (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
              conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)) := by
        ring
      simpa only [hsum_eq, hlim_eq] using htot
    exact IsPositiveDefiniteSub.of_tendsto (Eventually.of_forall hS_pd) hlim
  have hmain_pd : IsPositiveDefiniteSub (fun x : ℝ ↦
      exampleF1Root n (p.1, p.2.1) x +
        (1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
        ((1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
        (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
          conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)))) := by
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num]
      exact Complex.zero_le_real.mpr (by norm_num)
    exact ((exampleF1Root_isPositiveDefiniteSub n (p.1, p.2.1)).add
      (hΛ.const_mul hhalf)).add htail_pd
  have heq_root : (fun x : ℝ ↦
      exampleF1Root n (p.1, p.2.1) x +
        (1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
        ((1 / 2 : ℂ) * (truncatedPower 1 x : ℂ) +
        (1 / 4 : ℂ) * (unitPhase n p.2.2 * (exampleTail a x : ℂ) +
          conj (unitPhase n p.2.2) * (exampleTail a (-x) : ℂ)))) = exampleF2Root a n p := by
    ext x
    simp only [exampleF2Root, exampleF1Root_apply]
    ring
  exact heq_root ▸ hmain_pd

private lemma exampleF2Root_pow {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : n ≠ 0)
    (p : ZMod n × ZMod n × ZMod n) :
    exampleF2Root a n p ^ n = exampleF2Repaired a n := by
  ext x
  change (exampleF2Root a n p x) ^ n = exampleF2Repaired a n x
  rw [exampleF2Root, exampleF2Repaired_eq_sum a n x]
  rcases exampleF2_disjoint_cases ha x with
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨_, h1, h2, h3, h4, h5, h6⟩ |
      ⟨_, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · simp [h1, h2, h3, h4, h5, h6, hn]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
      zero_pow hn]
    rw [mul_pow, mul_pow, unitPhase_pow hn p.1, one_mul]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
      zero_pow hn]
    rw [mul_pow, mul_pow, ← map_pow, unitPhase_pow hn p.1, map_one, one_mul]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
      zero_pow hn]
    rw [mul_pow, mul_pow, unitPhase_pow hn p.2.1, one_mul]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
      zero_pow hn]
    rw [mul_pow, mul_pow, ← map_pow, unitPhase_pow hn p.2.1, map_one, one_mul]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
      zero_pow hn]
    rw [mul_pow, mul_pow, unitPhase_pow hn p.2.2, one_mul]
  · simp only [h1, h2, h3, h4, h5, h6, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
      zero_pow hn]
    rw [mul_pow, mul_pow, ← map_pow, unitPhase_pow hn p.2.2, map_one, one_mul]
  · simp [h1, h2, h3, h4, h5, h6, h7, hn]

/-- For `15 < a`, `n ≠ 0`, and any phase triple `p : ZMod n × ZMod n × ZMod n`,
`exampleF2Root a n p` is an `n`-th positive-definite root of `exampleF2Repaired a n`. -/
theorem exampleF2Root_mem_posDefRoots {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : n ≠ 0)
    (p : ZMod n × ZMod n × ZMod n) :
    exampleF2Root a n p ∈ posDefRoots n (exampleF2Repaired a n) := by
  rw [mem_posDefRoots_iff, isNontrivialContPosDef_iff]
  refine ⟨⟨exampleF2Root_continuous a n p, fun h0 ↦ ?_, exampleF2Root_isPositiveDefiniteSub a n p⟩,
    exampleF2Root_pow ha hn p⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hz := congr_fun h0 0
  have hv1 : exV1 0 = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2 : exV2 0 = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have ht : exampleTail a 0 = 0 := exampleTail_eq_zero_of_le (by linarith)
  simp [exampleF2Root, hv1, hv2, ht] at hz

/-- For `15 < a` and `n ≠ 0`, `exampleF2Root a n` is injective on `ZMod n × ZMod n × ZMod n`. -/
theorem exampleF2Root_injective {a : ℝ} (ha : 15 < a) {n : ℕ} [NeZero n] :
    Function.Injective (exampleF2Root a n) := by
  intro p q hpq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hval₁ := congr_fun hpq (Real.pi + 1)
  have ht₁ : truncatedPower 1 (Real.pi + 1) = 0 :=
    truncatedPower_one_eq_zero_iff.mpr fun h ↦ by linarith [h.2]
  have hv1p₁ : exV1 (Real.pi + 1) ≠ 0 :=
    (exV1_pos_iff.mpr ⟨by linarith, by linarith⟩).ne'
  have hv1n₁ : exV1 (-(Real.pi + 1)) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2p₁ : exV2 (Real.pi + 1) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2n₁ : exV2 (-(Real.pi + 1)) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have htp₁ : exampleTail a (Real.pi + 1) = 0 := exampleTail_eq_zero_of_le (by linarith)
  have htn₁ : exampleTail a (-(Real.pi + 1)) = 0 := exampleTail_eq_zero_of_le (by linarith)
  simp only [exampleF2Root, ht₁, hv1n₁, hv2p₁, hv2n₁, htp₁, htn₁, Complex.ofReal_zero,
    mul_zero, add_zero, zero_add] at hval₁
  have hp1 : unitPhase n p.1 = unitPhase n q.1 :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv1p₁)
      (mul_left_cancel₀ (show (1 / 8 : ℂ) ≠ 0 by norm_num) hval₁)
  have hval₂ := congr_fun hpq 11
  have ht₂ : truncatedPower 1 11 = 0 :=
    truncatedPower_one_eq_zero_iff.mpr fun h ↦ by linarith [h.2]
  have hv1p₂ : exV1 11 = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.2])
  have hv1n₂ : exV1 (-11) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2p₂ : exV2 11 ≠ 0 := (exV2_pos_iff.mpr ⟨by norm_num, by norm_num⟩).ne'
  have hv2n₂ : exV2 (-11) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have htp₂ : exampleTail a 11 = 0 := exampleTail_eq_zero_of_le (by linarith)
  have htn₂ : exampleTail a (-11) = 0 := exampleTail_eq_zero_of_le (by linarith)
  simp only [exampleF2Root, ht₂, hv1p₂, hv1n₂, hv2n₂, htp₂, htn₂, Complex.ofReal_zero,
    mul_zero, add_zero, zero_add] at hval₂
  have hp21 : unitPhase n p.2.1 = unitPhase n q.2.1 :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv2p₂)
      (mul_left_cancel₀ (show (1 / 16 : ℂ) ≠ 0 by norm_num) hval₂)
  have hval₃ := congr_fun hpq (a + 1)
  have ht₃ : truncatedPower 1 (a + 1) = 0 :=
    truncatedPower_one_eq_zero_iff.mpr fun h ↦ by linarith [h.2]
  have hv1p₃ : exV1 (a + 1) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.2])
  have hv1n₃ : exV1 (-(a + 1)) = 0 := exV1_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have hv2p₃ : exV2 (a + 1) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.2])
  have hv2n₃ : exV2 (-(a + 1)) = 0 := exV2_eq_zero_of_notMem (fun h ↦ by linarith [h.1])
  have htn₃ : exampleTail a (-(a + 1)) = 0 := exampleTail_eq_zero_of_le (by linarith)
  simp only [exampleF2Root, ht₃, hv1p₃, hv1n₃, hv2p₃, hv2n₃, htn₃, exampleTail_at_add_one,
    Complex.ofReal_zero, mul_zero, add_zero, zero_add] at hval₃
  have hp22 : unitPhase n p.2.2 = unitPhase n q.2.2 :=
    mul_right_cancel₀ (show ((1 / 2 : ℝ) : ℂ) ≠ 0 by norm_num)
      (mul_left_cancel₀ (show (1 / 4 : ℂ) ≠ 0 by norm_num) hval₃)
  exact Prod.ext (unitPhase_injective hp1)
    (Prod.ext (unitPhase_injective hp21) (unitPhase_injective hp22))

/-- For `15 < a` and `2 ≤ n`, `exampleF2Repaired a n` is `n`-divisible in $PD(\mathbb{R})$. -/
theorem isNDivisiblePosDef_exampleF2Repaired {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    IsNDivisiblePosDef n (exampleF2Repaired a n) := by
  have hn0 : n ≠ 0 := by omega
  have hmem := mem_posDefRoots_iff.mp (exampleF2Root_mem_posDefRoots ha hn0 (0, 0, 0))
  exact isNDivisiblePosDef_iff_exists.mpr ⟨exampleF2Root a n (0, 0, 0), hmem.1, hmem.2⟩

/-- For `15 < a` and `2 ≤ n`, the family of `n`-th positive-definite roots of
`exampleF2Repaired a n` has cardinality `n ^ 3`. -/
theorem card_posDefRoots_exampleF2Repaired {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    (posDefRoots n (exampleF2Repaired a n)).encard = (n : ℕ∞) ^ 3 := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have hle : (posDefRoots n (exampleF2Repaired a n)).encard ≤ (n : ℕ∞) ^ 3 := by
    have hcomp : compCount (essentialSupport (exampleF2Repaired a n)) = ((2 * 4 - 1 : ℕ) : ℕ∞) := by
      rw [compCount_essentialSupport_exampleF2Repaired ha hn]
      norm_num
    simpa using card_posDefRoots_le hn (show 1 ≤ 4 by norm_num)
      (isNDivisiblePosDef_exampleF2Repaired ha hn) hcomp
  have hge : (n : ℕ∞) ^ 3 ≤ (posDefRoots n (exampleF2Repaired a n)).encard := by
    have hinj : Function.Injective
        (fun p : ZMod n × ZMod n × ZMod n ↦
          (⟨exampleF2Root a n p, exampleF2Root_mem_posDefRoots ha hn0 p⟩ :
            posDefRoots n (exampleF2Repaired a n))) := by
      intro p q h
      exact exampleF2Root_injective ha (congrArg Subtype.val h)
    have hcard := ENat.card_le_card_of_injective hinj
    rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul] at hcard
    simpa [pow_succ, mul_assoc] using hcard
  exact le_antisymm hle hge

/-- For `15 < a` and `2 ≤ n`, the root count of `exampleF2Repaired a n` is not `n ^ 7`. -/
theorem card_posDefRoots_exampleF2Repaired_ne {a : ℝ} (ha : 15 < a) {n : ℕ} (hn : 2 ≤ n) :
    (posDefRoots n (exampleF2Repaired a n)).encard ≠ (n : ℕ∞) ^ 7 := by
  rw [card_posDefRoots_exampleF2Repaired ha hn]
  intro h
  have hnat : n ^ 3 = n ^ 7 := by exact_mod_cast h
  have hlt : n ^ 3 < n ^ 7 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end Example4

end Papers.arxiv_2210_03503
