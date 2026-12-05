module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ferrera, "An elementary example of
   Sard's Theorem sharpness", arXiv:2202.08000, https://arxiv.org/abs/2202.08000. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2202_08000.RescaledCantor
public import Papers.arxiv_2202_08000.TernaryCantor
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Holder.One

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hölder Bridge Function Between the Rescaled and Ternary Cantor Sets

For `0 < α < log (3 / 2) / log 2` (in particular `α = 1 / 2`), let
`ρ_α = (3 ^ (1 / (1 + α)))⁻¹ ∈ (0, 1 / 2)`, total span `M_α = ρ_α / (1 - 2 * ρ_α)`, removed
open intervals `J_n^k(ρ_α)` of length `(3 ^ (1 / (1 + α)))⁻¹ ^ (n + 1)`, and rescaled Cantor set
`A_α = [0, M_α] \ ⋃_{n,k} J_n^k(ρ_α)`.

This file constructs the piecewise-linear tent derivative `bridgeDeriv α : ℝ → ℝ` supported on
the removed gaps `J_n^k(ρ_α)`,

`g_α(x) = (4 / ℒ(J_n^k) ^ (1 - α)) * dist(x, ∂J_n^k)` for `x ∈ J_n^k(ρ_α)`, `0` otherwise,

and its antiderivative `bridgeAntideriv α x = ∫ t in (0 : ℝ)..x, bridgeDeriv α t`, proving:

* **Lemma 3**:
  1. `bridgeDeriv_midpoint_eq`: maximum value `2 * ℒ(J_n^k) ^ α` on `J_n^k`,
  2. `bridgeDeriv_nonneg` and `bridgeDeriv_eq_zero_iff`: `g_α(x) ≥ 0`, and for `x ∈ [0, M_α]`,
     `g_α(x) = 0 ↔ x ∈ A_α`,
  3. `intervalIntegral_bridgeDeriv_rescaledGap`, `setIntegral_bridgeDeriv_rescaledGap`, and
     `integral_bridgeDeriv_span`:
     `∫_{J_n^k} g_α = ℒ(J_n^k) ^ (1 + α) = 1 / 3 ^ (n + 1)` (1-indexed: `1 / 3 ^ n`) and
     `∫_0^{M_α} g_α = 1`,
  4. `holderWith_bridgeDeriv`: `HolderWith 4 ⟨α, hα0⟩ (bridgeDeriv α)`.
* **Lemma 4 & Remark**:
  1. `hasDerivAt_bridgeAntideriv`, `contDiff_one_bridgeAntideriv`, `holderWith_bridgeAntideriv`,
     `bridgeAntiderivC1Holder`: `f_α` is `C^1`, globally `α`-Hölder, and `C^{1, α}`,
  2. `deriv_bridgeAntideriv_eq_zero_iff`: for `x ∈ [0, M_α]`, `f_α'(x) = 0 ↔ x ∈ A_α`,
  3. `bridgeAntideriv_image_rescaledGap`, `bridgeAntideriv_image_rescaledCantorSet`:
     `f_α '' J_n^k = I_n^k` and `f_α '' A_α = cantorSet`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter Function Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2202_08000

/-! ### Contraction ratio for the `C^{1, α}` construction -/

/-- Contraction ratio `ρ_α = (3 ^ (1 / (1 + α)))⁻¹` for the `C^{1, α}` Sard example
(`remarkRatio (1 / 2) = (3 ^ (2 / 3))⁻¹`). -/
@[expose] public noncomputable def remarkRatio (α : ℝ) : ℝ :=
  ((3 : ℝ) ^ (1 / (1 + α)))⁻¹

/-- Unfolding lemma for `remarkRatio`. -/
public theorem remarkRatio_def (α : ℝ) : remarkRatio α = ((3 : ℝ) ^ (1 / (1 + α)))⁻¹ :=
  rfl

/-- At `α = 1 / 2`, `remarkRatio (1 / 2) = (3 ^ (2 / 3))⁻¹`. -/
@[grind =]
public theorem remarkRatio_one_half : remarkRatio (1 / 2) = ((3 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
  rw [remarkRatio_def]
  norm_num

/-- `remarkRatio α` is strictly positive for all `α : ℝ`. -/
public theorem remarkRatio_pos (α : ℝ) : 0 < remarkRatio α := by
  rw [remarkRatio_def]
  positivity

/-- For `-1 < α < log (3 / 2) / log 2`, `remarkRatio α < 1 / 2`. -/
public theorem remarkRatio_lt_half {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : remarkRatio α < 1 / 2 :=
  inv_three_rpow_one_add_lt_half hα0 hα1

/-- The upper exponent bound `log (3 / 2) / log 2` is strictly less than `1`. -/
public theorem log_three_halves_div_log_two_lt_one :
    Real.log (3 / 2) / Real.log 2 < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_lt_one hlog2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- For `α < log (3 / 2) / log 2`, we have `α < 1`. -/
public theorem lt_one_of_lt_log_three_halves {α : ℝ}
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : α < 1 :=
  hα1.trans log_three_halves_div_log_two_lt_one

/-- For `α < log (3 / 2) / log 2`, the exponent `1 - α` is strictly positive. -/
public theorem sub_pos_of_lt_log_three_halves {α : ℝ}
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : 0 < 1 - α :=
  sub_pos.mpr (lt_one_of_lt_log_three_halves hα1)

/-- Total span formula `cantorSpan (remarkRatio α) = 1 / (3 ^ (1 / (1 + α)) - 2)`. -/
public theorem cantorSpan_remarkRatio {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    cantorSpan (remarkRatio α) = 1 / ((3 : ℝ) ^ (1 / (1 + α)) - 2) :=
  cantorSpan_inv_three_rpow_one_add hα0 hα1

/-- For `α = 1 / 2`, `cantorSpan (remarkRatio (1 / 2)) = 1 / (3 ^ (2 / 3) - 2)`. -/
public theorem cantorSpan_remarkRatio_one_half :
    cantorSpan (remarkRatio (1 / 2)) = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) - 2) := by
  rw [remarkRatio_one_half, cantorSpan_three_rpow_neg_two_thirds]

/-- The `(1 + α)`-th power of the `n`-th gap length `(remarkRatio α) ^ (n + 1)` equals
`1 / 3 ^ (n + 1)`. -/
public theorem remarkRatio_pow_rpow_one_add {α : ℝ} (hα0 : -1 < α) (n : ℕ) :
    ((remarkRatio α) ^ (n + 1)) ^ (1 + α) = 1 / (3 : ℝ) ^ (n + 1) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [remarkRatio_def, inv_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / (1 + α))) (n + 1),
    ← Real.rpow_mul (by norm_num), Real.inv_rpow (by positivity),
    ← Real.rpow_mul (by positivity)]
  have hexp : (1 / (1 + α) * ↑(n + 1)) * (1 + α) = ↑(n + 1) := by
    field_simp [h1α]
  rw [hexp, Real.rpow_natCast, one_div]

/-- At `α = 1 / 2`, `((remarkRatio (1 / 2)) ^ (n + 1)) ^ (3 / 2 : ℝ) = 1 / 3 ^ (n + 1)`. -/
public theorem remarkRatio_one_half_pow_rpow_three_halves (n : ℕ) :
    ((remarkRatio (1 / 2)) ^ (n + 1)) ^ (3 / 2 : ℝ) = 1 / (3 : ℝ) ^ (n + 1) := by
  have h := remarkRatio_pow_rpow_one_add (α := 1 / 2) (by norm_num) n
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  exact h

/-! ### 1-indexed rescaled gap intervals -/

/-- `1`-indexed `k`-th removed open interval `J_n^k(ρ)` at level `n` (`1 ≤ n`, `1 ≤ k ≤ 2^(n-1)`),
matching the indexing in `arXiv:2202.08000`. -/
@[expose] public noncomputable def rescaledMiddleInterval (ρ : ℝ) (n k : ℕ) : Set ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ 2 ^ (n - 1) then
    rescaledGap ρ (n - 1) ⟨k - 1, Nat.sub_lt h.2.1 Nat.zero_lt_one |>.trans_le h.2.2⟩
  else
    ∅

/-- Unfolding lemma for `rescaledMiddleInterval` in the valid index range. -/
public theorem rescaledMiddleInterval_def {ρ : ℝ} {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    rescaledMiddleInterval ρ n k =
      rescaledGap ρ (n - 1) ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one |>.trans_le hk2⟩ :=
  dite_eq_left ⟨hn, hk1, hk2⟩

/-- Lebesgue measure of `rescaledMiddleInterval ρ n k` equals `ENNReal.ofReal (ρ ^ n)` in the valid
index range (`1 ≤ n`, `1 ≤ k ≤ 2 ^ (n - 1)`). -/
public theorem volume_rescaledMiddleInterval (ρ : ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    volume (rescaledMiddleInterval ρ n k) = ENNReal.ofReal (ρ ^ n) := by
  rw [rescaledMiddleInterval_def hn hk1 hk2, volume_rescaledGap, Nat.sub_add_cancel hn]

/-! ### Order comparison between `J_n^k(ρ)` and `I_n^k` -/

private lemma rescaledGapLeft_one_third_eq (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapLeft (1 / 3) n k = ternaryGapLeft n k := by
  rw [rescaledGapLeft_one_third, ternaryGapLeft_def, ternaryWordVal_def]

private lemma rescaledGapRight_one_third_eq (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight (1 / 3) n k = ternaryGapRight n k := by
  rw [rescaledGapRight_one_third, ternaryGapRight_def, ternaryGapLeft_def, ternaryWordVal_def]
  ring

/-- For every `ρ ∈ (0, 1 / 2)`, `J_m^j(ρ)` lies to the left of `J_n^k(ρ)` if and only if
`I_m^j` lies to the left of `I_n^k`. -/
public theorem rescaledGapRight_le_rescaledGapLeft_iff_ternary {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (m : ℕ) (j : Fin (2 ^ m)) (n : ℕ) (k : Fin (2 ^ n)) :
    rescaledGapRight ρ m j ≤ rescaledGapLeft ρ n k ↔
      ternaryGapRight m j ≤ ternaryGapLeft n k := by
  rw [rescaledGapRight_le_rescaledGapLeft_iff_of_lt_half hρ0 hρ2
    (ρ₂ := 1 / 3) (by norm_num) (by norm_num) m j n k,
    rescaledGapRight_one_third_eq, rescaledGapLeft_one_third_eq]

/-! ### Elementary tent function on an open interval -/

private lemma div_rpow_one_sub {r α : ℝ} (hr : 0 < r) : r / r ^ (1 - α) = r ^ α := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]
  nth_rw 1 [← Real.rpow_one r]
  rw [← Real.rpow_add hr]
  ring_nf

private lemma dist_le_of_mem_Icc {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) : dist a b ≤ M := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma infDist_pair_eq (x a b : ℝ) :
    Metric.infDist x ({a, b} : Set ℝ) = min |x - a| |x - b| := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact (Metric.infDist_le_dist_of_mem (Set.mem_insert a _)).trans_eq (Real.dist_eq x a)
    · exact (Metric.infDist_le_dist_of_mem
        (Set.mem_insert_of_mem a (Set.mem_singleton b))).trans_eq (Real.dist_eq x b)
  · rw [Metric.le_infDist (Set.insert_nonempty a _)]
    intro y hy
    rcases hy with rfl | rfl
    · rw [Real.dist_eq]
      exact min_le_left _ _
    · rw [Real.dist_eq]
      exact min_le_right _ _

/-- Tent function `(4 / (b - a) ^ (1 - α)) * min (x - a) (b - x)` for `x ∈ ℝ`. -/
private noncomputable def gapTent (α a b x : ℝ) : ℝ :=
  (4 / (b - a) ^ (1 - α)) * min (x - a) (b - x)

private lemma abs_min_sub_min_le (u₁ v₁ u₂ v₂ : ℝ) :
    |min u₁ v₁ - min u₂ v₂| ≤ max |u₁ - u₂| |v₁ - v₂| := by
  have h : ∀ a b c d : ℝ, min a c - min b d ≤ max |a - b| |c - d| := by
    intro a b c d
    rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
    · rw [min_eq_left hac, min_eq_left hbd]
      exact (le_abs_self _).trans (le_max_left _ _)
    · rw [min_eq_left hac, min_eq_right hdb]
      exact (sub_le_sub_right hac d).trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [min_eq_right hca, min_eq_left hbd]
      exact (sub_le_sub_right hca b).trans ((le_abs_self _).trans (le_max_left _ _))
    · rw [min_eq_right hca, min_eq_right hdb]
      exact (le_abs_self _).trans (le_max_right _ _)
  rw [abs_sub_le_iff]
  exact ⟨h u₁ u₂ v₁ v₂, by rw [abs_sub_comm u₁ u₂, abs_sub_comm v₁ v₂]; exact h u₂ u₁ v₂ v₁⟩

private lemma abs_gapTent_sub_gapTent_le {α a b : ℝ} (hab : a < b) (x y : ℝ) :
    |gapTent α a b x - gapTent α a b y| ≤ (4 / (b - a) ^ (1 - α)) * |x - y| := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hc : 0 ≤ 4 / (b - a) ^ (1 - α) := by positivity
  rw [gapTent, gapTent, ← mul_sub, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hmax : max |(x - a) - (y - a)| |(b - x) - (b - y)| = |x - y| := by
    have h1 : (x - a) - (y - a) = x - y := by ring
    have h2 : (b - x) - (b - y) = -(x - y) := by ring
    rw [h1, h2, abs_neg, max_self]
  exact (abs_min_sub_min_le (x - a) (b - x) (y - a) (b - y)).trans_eq hmax

private lemma gapTent_nonneg_of_mem_Icc {α a b x : ℝ} (hab : a < b) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    0 ≤ gapTent α a b x := by
  have hL : 0 < b - a := sub_pos.mpr hab
  exact mul_nonneg (by positivity) (le_min (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2))

private lemma gapTent_pos_of_mem_Ioo {α a b x : ℝ} (hab : a < b) (hx1 : a < x) (hx2 : x < b) :
    0 < gapTent α a b x := by
  have hL : 0 < b - a := sub_pos.mpr hab
  exact mul_pos (by positivity) (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2))

private lemma gapTent_le_of_mem_Icc {α a b x : ℝ} (hab : a < b) :
    gapTent α a b x ≤ 2 * (b - a) ^ α := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hmin : min (x - a) (b - x) ≤ (b - a) / 2 := by
    rcases le_total (x - a) (b - x) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hc : 0 ≤ 4 / (b - a) ^ (1 - α) := by positivity
  calc
    gapTent α a b x ≤ (4 / (b - a) ^ (1 - α)) * ((b - a) / 2) :=
      mul_le_mul_of_nonneg_left hmin hc
    _ = 2 * ((b - a) / (b - a) ^ (1 - α)) := by ring
    _ = 2 * (b - a) ^ α := by rw [div_rpow_one_sub hL]

private lemma gapTent_midpoint {α a b : ℝ} (hab : a < b) :
    gapTent α a b ((a + b) / 2) = 2 * (b - a) ^ α := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hmid : min ((a + b) / 2 - a) (b - (a + b) / 2) = (b - a) / 2 := by
    have h1 : (a + b) / 2 - a = (b - a) / 2 := by ring
    have h2 : b - (a + b) / 2 = (b - a) / 2 := by ring
    rw [h1, h2, min_self]
  rw [gapTent, hmid]
  calc
    4 / (b - a) ^ (1 - α) * ((b - a) / 2) = 2 * ((b - a) / (b - a) ^ (1 - α)) := by ring
    _ = 2 * (b - a) ^ α := by rw [div_rpow_one_sub hL]

private lemma continuous_gapTent (α a b : ℝ) : Continuous (gapTent α a b) :=
  continuous_const.mul ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Set.Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_gapTent {α a b : ℝ} (hab : a < b) :
    ∫ x in a..b, gapTent α a b x = (b - a) ^ (1 + α) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hm_left : a ≤ (a + b) / 2 := by linarith
  have hm_right : (a + b) / 2 ≤ b := by linarith
  have hint : Continuous (gapTent α a b) := continuous_gapTent α a b
  have hsplit : (∫ x in a..b, gapTent α a b x) =
      (∫ x in a..(a + b) / 2, gapTent α a b x) +
      (∫ x in (a + b) / 2..b, gapTent α a b x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable a ((a + b) / 2))
      (hint.intervalIntegrable ((a + b) / 2) b)).symm
  have hL_int : (∫ x in a..(a + b) / 2, gapTent α a b x) =
      (4 / (b - a) ^ (1 - α)) * ((b - a) ^ 2 / 8) := by
    have hcongr : EqOn (gapTent α a b) (fun x ↦ (4 / (b - a) ^ (1 - α)) * (x - a))
        (Set.uIcc a ((a + b) / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le hm_left] at hx
      rw [gapTent, min_eq_left (by linarith [hx.2])]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsub : (∫ x in a..(a + b) / 2, (x - a)) = (b - a) ^ 2 / 8 := by
      have hderiv : ∀ x ∈ Set.uIcc a ((a + b) / 2),
          HasDerivAt (fun t ↦ (t - a) ^ 2 / 2) (x - a) x := by
        intro x _
        have hd1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
        convert ((hd1.mul hd1).div_const 2) using 1
        · ext t
          simp only [Pi.mul_apply]
          ring
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable a ((a + b) / 2))]
      ring
    rw [hsub]
  have hR_int : (∫ x in (a + b) / 2..b, gapTent α a b x) =
      (4 / (b - a) ^ (1 - α)) * ((b - a) ^ 2 / 8) := by
    have hcongr : EqOn (gapTent α a b) (fun x ↦ (4 / (b - a) ^ (1 - α)) * (b - x))
        (Set.uIcc ((a + b) / 2) b) := by
      intro x hx
      rw [Set.uIcc_of_le hm_right] at hx
      rw [gapTent, min_eq_right (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsub : (∫ x in (a + b) / 2..b, (b - x)) = (b - a) ^ 2 / 8 := by
      have hderiv : ∀ x ∈ Set.uIcc ((a + b) / 2) b,
          HasDerivAt (fun t ↦ -(b - t) ^ 2 / 2) (b - x) x := by
        intro x _
        have hd1 : HasDerivAt (fun t ↦ b - t) (-1) x := (hasDerivAt_id x).const_sub b
        convert ((hd1.mul hd1).neg.div_const 2) using 1
        · ext t
          simp only [Pi.neg_apply, Pi.mul_apply]
          ring
        · ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable ((a + b) / 2) b)]
      ring
    rw [hsub]
  rw [hsplit, hL_int, hR_int]
  calc
    (4 / (b - a) ^ (1 - α)) * ((b - a) ^ 2 / 8) +
        (4 / (b - a) ^ (1 - α)) * ((b - a) ^ 2 / 8) =
        (b - a) ^ 2 / (b - a) ^ (1 - α) := by ring
    _ = (b - a) ^ (2 : ℝ) / (b - a) ^ (1 - α) := by norm_cast
    _ = (b - a) ^ (1 + α) := by
      rw [← Real.rpow_sub hL]
      ring_nf

/-! ### Definition and Lemma 3 properties of `bridgeDeriv` -/

/-- Derivative `g_α : ℝ → ℝ` for the `C^{1, α}` Sard sharpness example: supported on the removed
gaps `J_n^k(ρ_α)` where `g_α(x) = (4 / ℒ(J_n^k) ^ (1 - α)) * dist(x, ∂J_n^k)`, and `0`
elsewhere. -/
public noncomputable def bridgeDeriv (α : ℝ) (x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ rescaledGap (remarkRatio α) p.1 p.2 then
      gapTent α (rescaledGapLeft (remarkRatio α) (Classical.choose h).1 (Classical.choose h).2)
        (rescaledGapRight (remarkRatio α) (Classical.choose h).1 (Classical.choose h).2) x
    else 0

/-- Outside the removed gap union `J(ρ_α)`, `bridgeDeriv α x = 0`. -/
public theorem bridgeDeriv_eq_zero_of_notMem_rescaledGapUnion {α : ℝ} (x : ℝ)
    (hx : x ∉ rescaledGapUnion (remarkRatio α)) : bridgeDeriv α x = 0 := by
  classical
  have hnot : ¬ ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ rescaledGap (remarkRatio α) p.1 p.2 := by
    rintro ⟨⟨n, k⟩, hmem⟩
    exact hx (mem_rescaledGapUnion_iff.mpr ⟨n, k, hmem⟩)
  exact dite_eq_right fun h ↦ absurd h hnot

/-- On every point `x ∈ A_α`, `bridgeDeriv α x = 0`. -/
public theorem bridgeDeriv_eq_zero_of_mem_rescaledCantorSet {α : ℝ} (x : ℝ)
    (hx : x ∈ rescaledCantorSet (remarkRatio α)) : bridgeDeriv α x = 0 := by
  rw [mem_rescaledCantorSet_iff] at hx
  exact bridgeDeriv_eq_zero_of_notMem_rescaledGapUnion x hx.2.2

/-- Outside `[0, M_α]`, `bridgeDeriv α x = 0`. -/
public theorem bridgeDeriv_eq_zero_of_notMem_Icc {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) {x : ℝ}
    (hx : x ∉ Set.Icc 0 (cantorSpan (remarkRatio α))) : bridgeDeriv α x = 0 :=
  bridgeDeriv_eq_zero_of_notMem_rescaledGapUnion x fun hmem ↦
    hx (rescaledGapUnion_subset_Icc (remarkRatio_pos α).le (remarkRatio_lt_half hα0 hα1) hmem)

private lemma bridgeDeriv_eq_gapTent_of_mem {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x : ℝ} (hx : x ∈ rescaledGap (remarkRatio α) n k) :
    bridgeDeriv α x =
      gapTent α (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k) x := by
  classical
  have hex : ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ rescaledGap (remarkRatio α) p.1 p.2 :=
    ⟨⟨n, k⟩, hx⟩
  rw [bridgeDeriv, dite_eq_left hex]
  have huniq : Classical.choose hex = ⟨n, k⟩ := by
    by_contra hne
    exact (disjoint_rescaledGap_of_ne (remarkRatio_pos α) (remarkRatio_lt_half hα0 hα1)
      hne).notMem_of_mem_left (Classical.choose_spec hex) hx
  rw [huniq]

/-- Explicit frontier-distance formula on `J_n^k(ρ_α)` (`Lemma 3` / `Remark` of
`arXiv:2202.08000`):
`g_α(x) = (4 / ℒ(J_n^k) ^ (1 - α)) * dist(x, ∂J_n^k)`. -/
public theorem bridgeDeriv_eq_of_mem_rescaledGap {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x : ℝ} (hx : x ∈ rescaledGap (remarkRatio α) n k) :
    bridgeDeriv α x =
      (4 / (ENNReal.toReal (volume (rescaledGap (remarkRatio α) n k))) ^ (1 - α)) *
        Metric.infDist x (frontier (rescaledGap (remarkRatio α) n k)) := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  rw [bridgeDeriv_eq_gapTent_of_mem hα0 hα1 n k hx, gapTent,
    volume_rescaledGap,
    ENNReal.toReal_ofReal (pow_nonneg hρ0.le (n + 1)),
    rescaledGapRight_sub_rescaledGapLeft]
  have hfr : Metric.infDist x (frontier (rescaledGap (remarkRatio α) n k)) =
      min (x - rescaledGapLeft (remarkRatio α) n k)
        (rescaledGapRight (remarkRatio α) n k - x) := by
    rw [frontier_rescaledGap hρ0, infDist_pair_eq,
      abs_of_nonneg (sub_nonneg.mpr hx.1.le), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hx.2.le)]
  rw [hfr]

/-- **Lemma 3 (1) (upper bound)**: on `J_n^k(ρ_α)`, `bridgeDeriv α x ≤ 2 * ℒ(J_n^k) ^ α`. -/
public theorem bridgeDeriv_le_of_mem_rescaledGap {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x : ℝ} (hx : x ∈ rescaledGap (remarkRatio α) n k) :
    bridgeDeriv α x ≤
      2 * (ENNReal.toReal (volume (rescaledGap (remarkRatio α) n k))) ^ α := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  rw [bridgeDeriv_eq_gapTent_of_mem hα0 hα1 n k hx]
  refine (gapTent_le_of_mem_Icc (rescaledGapLeft_lt_rescaledGapRight hρ0 n k)).trans_eq ?_
  rw [rescaledGapRight_sub_rescaledGapLeft, volume_rescaledGap,
    ENNReal.toReal_ofReal (pow_nonneg hρ0.le (n + 1))]

/-- **Lemma 3 (1) (attained maximum)**: at the midpoint of `J_n^k(ρ_α)`, `bridgeDeriv α` attains
`2 * ℒ(J_n^k) ^ α`. -/
public theorem bridgeDeriv_midpoint_eq {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) :
    let m := (rescaledGapLeft (remarkRatio α) n k + rescaledGapRight (remarkRatio α) n k) / 2
    m ∈ rescaledGap (remarkRatio α) n k ∧
      bridgeDeriv α m =
        2 * (ENNReal.toReal (volume (rescaledGap (remarkRatio α) n k))) ^ α := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hlt := rescaledGapLeft_lt_rescaledGapRight hρ0 n k
  have hm : (rescaledGapLeft (remarkRatio α) n k + rescaledGapRight (remarkRatio α) n k) / 2 ∈
      rescaledGap (remarkRatio α) n k :=
    mem_rescaledGap_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨hm, ?_⟩
  rw [bridgeDeriv_eq_gapTent_of_mem hα0 hα1 n k hm, gapTent_midpoint hlt,
    volume_rescaledGap,
    ENNReal.toReal_ofReal (pow_nonneg hρ0.le (n + 1)),
    rescaledGapRight_sub_rescaledGapLeft]

/-- **Lemma 3 (2a)**: `bridgeDeriv α x ≥ 0` everywhere on `ℝ`. -/
public theorem bridgeDeriv_nonneg (α x : ℝ) : 0 ≤ bridgeDeriv α x := by
  classical
  by_cases h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ rescaledGap (remarkRatio α) p.1 p.2
  · rw [bridgeDeriv, dite_eq_left h]
    have hmem := mem_rescaledGap_iff.mp (Classical.choose_spec h)
    exact gapTent_nonneg_of_mem_Icc
      (rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) _ _) hmem.1.le hmem.2.le
  · rw [bridgeDeriv, dite_eq_right h]

/-- On `J_n^k(ρ_α)`, `bridgeDeriv α x > 0`. -/
public theorem bridgeDeriv_pos_of_mem_rescaledGap {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x : ℝ} (hx : x ∈ rescaledGap (remarkRatio α) n k) :
    0 < bridgeDeriv α x := by
  rw [bridgeDeriv_eq_gapTent_of_mem hα0 hα1 n k hx]
  exact gapTent_pos_of_mem_Ioo (rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k)
    hx.1 hx.2

/-- **Lemma 3 (2b)**: for `x ∈ [0, M_α]`, `bridgeDeriv α x = 0 ↔ x ∈ A_α`. -/
public theorem bridgeDeriv_eq_zero_iff {α : ℝ} (hα0 : -1 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (cantorSpan (remarkRatio α))) :
    bridgeDeriv α x = 0 ↔ x ∈ rescaledCantorSet (remarkRatio α) := by
  constructor
  · intro hg0
    rw [mem_rescaledCantorSet_iff, mem_rescaledGapUnion_iff]
    refine ⟨hx.1, hx.2, ?_⟩
    rintro ⟨n, k, hmem⟩
    exact (bridgeDeriv_pos_of_mem_rescaledGap hα0 hα1 n k hmem).ne' hg0
  · exact bridgeDeriv_eq_zero_of_mem_rescaledCantorSet x

/-- Global bound `bridgeDeriv α x ≤ 2` for all `0 ≤ α` and `x ∈ ℝ`. -/
public theorem bridgeDeriv_le_two {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    bridgeDeriv α x ≤ 2 := by
  classical
  by_cases h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ rescaledGap (remarkRatio α) p.1 p.2
  · obtain ⟨⟨n, k⟩, hmem⟩ := h
    have hle := bridgeDeriv_le_of_mem_rescaledGap (by linarith) hα1 n k hmem
    have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
    have hρ1 : remarkRatio α ≤ 1 := (remarkRatio_lt_half (by linarith) hα1).le.trans (by norm_num)
    have hvol_le : ENNReal.toReal (volume (rescaledGap (remarkRatio α) n k)) ≤ 1 := by
      rw [volume_rescaledGap, ENNReal.toReal_ofReal (by positivity)]
      exact pow_le_one₀ hρ0.le hρ1
    have hrpow : (ENNReal.toReal (volume (rescaledGap (remarkRatio α) n k))) ^ α ≤ 1 :=
      Real.rpow_le_one ENNReal.toReal_nonneg hvol_le hα0
    linarith
  · rw [bridgeDeriv, dite_eq_right h]
    norm_num

/-- Global norm bound `‖bridgeDeriv α x‖ ≤ 2` for all `0 ≤ α` and `x ∈ ℝ`. -/
public theorem norm_bridgeDeriv_le_two {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    ‖bridgeDeriv α x‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (bridgeDeriv_nonneg α x)]
  exact bridgeDeriv_le_two hα0 hα1 x

/-! ### Global `α`-Hölder continuity (`Lemma 3 (4)`) -/

private lemma holder_same_gap {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x y : ℝ}
    (hx : x ∈ rescaledGap (remarkRatio α) n k)
    (hy : y ∈ rescaledGap (remarkRatio α) n k) :
    ‖bridgeDeriv α x - bridgeDeriv α y‖ ≤ 4 * dist x y ^ α := by
  have hα_neg1 : -1 < α := by linarith
  have hα_lt1 : α < 1 := lt_one_of_lt_log_three_halves hα1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  rw [Real.norm_eq_abs, Real.dist_eq,
    bridgeDeriv_eq_gapTent_of_mem hα_neg1 hα1 n k hx,
    bridgeDeriv_eq_gapTent_of_mem hα_neg1 hα1 n k hy]
  set a := rescaledGapLeft (remarkRatio α) n k
  set b := rescaledGapRight (remarkRatio α) n k
  have hab : a < b := rescaledGapLeft_lt_rescaledGapRight hρ0 n k
  have hstep1 := abs_gapTent_sub_gapTent_le (α := α) hab x y
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, abs_zero, sub_self, abs_zero]
    positivity
  have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hxy_le_L : |x - y| ≤ b - a := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have hrpow_le : |x - y| ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
    Real.rpow_le_rpow hxy_pos.le hxy_le_L h1α_pos.le
  calc
    |gapTent α a b x - gapTent α a b y| ≤ (4 / (b - a) ^ (1 - α)) * |x - y| := hstep1
    _ ≤ (4 / |x - y| ^ (1 - α)) * |x - y| := by gcongr
    _ = 4 * (|x - y| / |x - y| ^ (1 - α)) := by ring
    _ = 4 * |x - y| ^ α := by rw [div_rpow_one_sub hxy_pos]

private lemma holder_gap_and_other {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    (n : ℕ) (k : Fin (2 ^ n)) {x y : ℝ}
    (hx : x ∈ rescaledGap (remarkRatio α) n k)
    (hy : y ∉ rescaledGap (remarkRatio α) n k) :
    bridgeDeriv α x ≤ 4 * dist x y ^ α := by
  have hα_neg1 : -1 < α := by linarith
  have hα_lt1 : α < 1 := lt_one_of_lt_log_three_halves hα1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  rw [bridgeDeriv_eq_gapTent_of_mem hα_neg1 hα1 n k hx, Real.dist_eq]
  set a := rescaledGapLeft (remarkRatio α) n k
  set b := rescaledGapRight (remarkRatio α) n k
  have hab : a < b := rescaledGapLeft_lt_rescaledGapRight hρ0 n k
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  rw [mem_rescaledGap_iff, not_and_or, not_lt, not_lt] at hy
  obtain ⟨z, hz_le_L, hz_le_xy, hxz_pos, hx_le_z⟩ :
      ∃ z : ℝ, |x - z| ≤ b - a ∧ |x - z| ≤ |x - y| ∧ 0 < |x - z| ∧
        min (x - a) (b - x) ≤ |x - z| := by
    rcases hy with hya | hby
    · refine ⟨a, ?_, ?_, abs_pos.mpr (by linarith [hx.1]), ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        linarith [hx.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le),
          abs_of_nonneg (sub_nonneg.mpr (by linarith [hx.1]))]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        exact min_le_left _ _
    · refine ⟨b, ?_, ?_, abs_pos.mpr (by linarith [hx.2]), ?_⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2.le)]
        linarith [hx.1]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2.le), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (by linarith [hx.2]))]
        linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2.le)]
        exact min_le_right _ _
  have hxy_pos : 0 < |x - y| := hxz_pos.trans_le hz_le_xy
  have hc : 0 ≤ 4 / (b - a) ^ (1 - α) := by positivity
  calc
    gapTent α a b x = (4 / (b - a) ^ (1 - α)) * min (x - a) (b - x) := rfl
    _ ≤ (4 / (b - a) ^ (1 - α)) * |x - z| := mul_le_mul_of_nonneg_left hx_le_z hc
    _ ≤ (4 / |x - z| ^ (1 - α)) * |x - z| := by
      have hr : |x - z| ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
        Real.rpow_le_rpow hxz_pos.le hz_le_L h1α_pos.le
      gcongr
    _ = 4 * (|x - z| / |x - z| ^ (1 - α)) := by ring
    _ = 4 * |x - z| ^ α := by rw [div_rpow_one_sub hxz_pos]
    _ ≤ 4 * |x - y| ^ α := by gcongr

/-- **Lemma 3 (4) & Remark**: for every `0 ≤ α < log (3 / 2) / log 2`, `bridgeDeriv α` is globally
`α`-Hölder continuous with constant `4` on `ℝ` (`HolderWith 4 ⟨α, hα0⟩ (bridgeDeriv α)`). -/
public theorem holderWith_bridgeDeriv {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    HolderWith 4 ⟨α, hα0⟩ (bridgeDeriv α) := by
  intro x y
  classical
  have hle : dist (bridgeDeriv α x) (bridgeDeriv α y) ≤ 4 * dist x y ^ α := by
    change ‖bridgeDeriv α x - bridgeDeriv α y‖ ≤ 4 * dist x y ^ α
    have hrhs_nn : 0 ≤ 4 * dist x y ^ α := by positivity
    by_cases hx : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ rescaledGap (remarkRatio α) p.1 p.2
    · obtain ⟨⟨n, k⟩, hxk⟩ := hx
      by_cases hy : y ∈ rescaledGap (remarkRatio α) n k
      · exact holder_same_gap hα0 hα1 n k hxk hy
      · have h1 := holder_gap_and_other hα0 hα1 n k hxk hy
        have hgx : 0 ≤ bridgeDeriv α x := bridgeDeriv_nonneg α x
        have hgy : 0 ≤ bridgeDeriv α y := bridgeDeriv_nonneg α y
        rcases le_total (bridgeDeriv α y) (bridgeDeriv α x) with hle' | hle'
        · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle')]
          linarith
        · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle')]
          by_cases hy_ex : ∃ q : Σ m : ℕ, Fin (2 ^ m), y ∈ rescaledGap (remarkRatio α) q.1 q.2
          · obtain ⟨⟨m, j⟩, hyj⟩ := hy_ex
            have hne : (⟨n, k⟩ : Σ l : ℕ, Fin (2 ^ l)) ≠ ⟨m, j⟩ := fun heq ↦
              hy (by rcases heq; exact hyj)
            have hxnot : x ∉ rescaledGap (remarkRatio α) m j :=
              (disjoint_rescaledGap_of_ne (remarkRatio_pos α)
                (remarkRatio_lt_half (by linarith) hα1) hne).notMem_of_mem_left hxk
            have h2 := holder_gap_and_other hα0 hα1 m j hyj hxnot
            rw [dist_comm] at h2
            linarith
          · have hgy0 : bridgeDeriv α y = 0 := dite_eq_right hy_ex
            rw [hgy0, zero_sub]
            linarith
    · have hgx0 : bridgeDeriv α x = 0 := dite_eq_right hx
      by_cases hy : ∃ q : Σ m : ℕ, Fin (2 ^ m), y ∈ rescaledGap (remarkRatio α) q.1 q.2
      · obtain ⟨⟨m, j⟩, hyj⟩ := hy
        have hxnot : x ∉ rescaledGap (remarkRatio α) m j := fun hmem ↦
          hx ⟨⟨m, j⟩, hmem⟩
        have h2 := holder_gap_and_other hα0 hα1 m j hyj hxnot
        rw [hgx0, zero_sub, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (bridgeDeriv_nonneg α y), dist_comm]
        exact h2
      · have hgy0 : bridgeDeriv α y = 0 := dite_eq_right hy
        rw [hgx0, hgy0, sub_zero, norm_zero]
        positivity
  have h1 : ENNReal.ofReal (dist (bridgeDeriv α x) (bridgeDeriv α y)) ≤
      ENNReal.ofReal (4 * dist x y ^ α) := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0,
    ← edist_dist, ← edist_dist] at h1
  have hcoe : ((4 : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((⟨α, hα0⟩ : ℝ≥0) : ℝ) =
      ENNReal.ofReal 4 * edist x y ^ α := by
    simp
  exact h1.trans_eq hcoe.symm

/-- Global `MemHolder` membership for `bridgeDeriv α`. -/
public theorem memHolder_bridgeDeriv {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    MemHolder ⟨α, hα0⟩ (bridgeDeriv α) :=
  ⟨4, holderWith_bridgeDeriv hα0 hα1⟩

/-- Continuity of `bridgeDeriv α` on `ℝ` for `0 < α < log (3 / 2) / log 2`. -/
public theorem continuous_bridgeDeriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    Continuous (bridgeDeriv α) :=
  (holderWith_bridgeDeriv hα0.le hα1).continuous hα0

private noncomputable def bridgeDerivBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨bridgeDeriv α, continuous_bridgeDeriv hα0 hα1⟩ 2
    fun x y ↦ dist_le_of_mem_Icc (bridgeDeriv_nonneg α x)
      (bridgeDeriv_le_two hα0.le hα1 x) (bridgeDeriv_nonneg α y)
      (bridgeDeriv_le_two hα0.le hα1 y)

/-- `bridgeDeriv α` as an element of `TauCeti.HolderSpace`. -/
public noncomputable def bridgeDerivHolderSpace {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    TauCeti.HolderSpace ⟨α, hα0.le⟩ ℝ ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (bridgeDerivBCF hα0 hα1) (memHolder_bridgeDeriv hα0.le hα1)

/-- `bridgeDerivHolderSpace` agrees pointwise with `bridgeDeriv α`. -/
@[simp]
public theorem bridgeDerivHolderSpace_apply {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    (bridgeDerivHolderSpace hα0 hα1).toBoundedContinuousFunction x = bridgeDeriv α x :=
  DFunLike.congr_fun
    (TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction
      (bridgeDerivBCF hα0 hα1) (memHolder_bridgeDeriv hα0.le hα1)) x

/-! ### Integral calculations (`Lemma 3 (3)`) -/

private noncomputable def bridgeGapTerm (α : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (x : ℝ) : ℝ :=
  if rescaledGapLeft (remarkRatio α) n k < x ∧ x < rescaledGapRight (remarkRatio α) n k then
    gapTent α (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k) x
  else 0

private lemma bridgeGapTerm_eq_indicator {α : ℝ} (n : ℕ) (k : Fin (2 ^ n)) :
    bridgeGapTerm α n k =
      Set.indicator (Set.Ioo (rescaledGapLeft (remarkRatio α) n k)
        (rescaledGapRight (remarkRatio α) n k))
        (gapTent α (rescaledGapLeft (remarkRatio α) n k)
          (rescaledGapRight (remarkRatio α) n k)) := by
  ext x
  simp [bridgeGapTerm, Set.indicator_apply, Set.mem_Ioo]

private lemma bridgeGapTerm_nonneg {α : ℝ} (n : ℕ) (k : Fin (2 ^ n)) (x : ℝ) :
    0 ≤ bridgeGapTerm α n k x := by
  rw [bridgeGapTerm]
  split_ifs with h
  · exact gapTent_nonneg_of_mem_Icc
      (rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k) h.1.le h.2.le
  · exact le_rfl

private lemma intervalIntegral_bridgeGapTerm {α : ℝ} (n : ℕ) (k : Fin (2 ^ n)) :
    ∫ x in rescaledGapLeft (remarkRatio α) n k..rescaledGapRight (remarkRatio α) n k,
      bridgeGapTerm α n k x =
      (rescaledGapRight (remarkRatio α) n k - rescaledGapLeft (remarkRatio α) n k) ^ (1 + α) := by
  have hlt := rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k
  have hcongr : EqOn (bridgeGapTerm α n k)
      (gapTent α (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k))
      (Set.Ioo (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k)) :=
    fun x hx ↦ ite_eq_left hx
  rw [intervalIntegral_congr_Ioo hlt.le hcongr]
  exact intervalIntegral_gapTent hlt

private lemma setIntegral_bridgeGapTerm_Ioo {α : ℝ} (n : ℕ) (k : Fin (2 ^ n)) :
    ∫ x in rescaledGap (remarkRatio α) n k, bridgeGapTerm α n k x =
      (rescaledGapRight (remarkRatio α) n k - rescaledGapLeft (remarkRatio α) n k) ^ (1 + α) := by
  have hlt := rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k
  rw [rescaledGap_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le]
  exact intervalIntegral_bridgeGapTerm n k

/-- **Lemma 3 (3a) (interval integral on `J_n^k(ρ_α)`)**:
`∫ x in left..right, bridgeDeriv α x = ℒ(J_n^k) ^ (1 + α) = 1 / 3 ^ (n + 1)`. -/
public theorem intervalIntegral_bridgeDeriv_rescaledGap {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (n : ℕ) (k : Fin (2 ^ n)) :
    ∫ x in rescaledGapLeft (remarkRatio α) n k..rescaledGapRight (remarkRatio α) n k,
      bridgeDeriv α x = 1 / (3 : ℝ) ^ (n + 1) := by
  have hlt := rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k
  have hcongr : EqOn (bridgeDeriv α)
      (gapTent α (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k))
      (Set.Ioo (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k)) :=
    fun x hx ↦ bridgeDeriv_eq_gapTent_of_mem (by linarith) hα1 n k hx
  rw [intervalIntegral_congr_Ioo hlt.le hcongr,
    intervalIntegral_gapTent hlt, rescaledGapRight_sub_rescaledGapLeft]
  exact remarkRatio_pow_rpow_one_add (by linarith) n

/-- **Lemma 3 (3a) (Bochner integral over `J_n^k(ρ_α)`)**:
`∫ x in J_n^k(ρ_α), bridgeDeriv α x = 1 / 3 ^ (n + 1)`. -/
public theorem setIntegral_bridgeDeriv_rescaledGap {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (n : ℕ) (k : Fin (2 ^ n)) :
    ∫ x in rescaledGap (remarkRatio α) n k, bridgeDeriv α x = 1 / (3 : ℝ) ^ (n + 1) := by
  have hlt := rescaledGapLeft_lt_rescaledGapRight (remarkRatio_pos α) n k
  rw [rescaledGap_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le]
  exact intervalIntegral_bridgeDeriv_rescaledGap hα0 hα1 n k

/-- **Lemma 3 (3a) (1-indexed form)**: on `J_n^k = rescaledMiddleInterval (remarkRatio α) n k`,
`∫ x in J_n^k, bridgeDeriv α x = 1 / 3 ^ n`. -/
public theorem setIntegral_bridgeDeriv_rescaledMiddleInterval {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    ∫ x in rescaledMiddleInterval (remarkRatio α) n k, bridgeDeriv α x = 1 / (3 : ℝ) ^ n := by
  rw [rescaledMiddleInterval_def hn hk1 hk2,
    setIntegral_bridgeDeriv_rescaledGap hα0 hα1, Nat.sub_add_cancel hn]

private lemma bridgeGapTerm_aestronglyMeasurable (α : ℝ) (n : ℕ) (k : Fin (2 ^ n))
    (s : Set ℝ) :
    AEStronglyMeasurable (bridgeGapTerm α n k) (volume.restrict s) := by
  rw [bridgeGapTerm_eq_indicator]
  exact ((continuous_gapTent α _ _).measurable.indicator measurableSet_Ioo).aestronglyMeasurable

private lemma lintegral_bridgeGapTerm_le {α : ℝ} (hα0 : -1 < α)
    (n : ℕ) (k : Fin (2 ^ n)) (s : Set ℝ) :
    (∫⁻ x in s, ‖bridgeGapTerm α n k x‖₊ ∂volume) ≤
      ENNReal.ofReal ((1 : ℝ) / (3 : ℝ) ^ (n + 1)) := by
  have hmono : (∫⁻ x in s, ‖bridgeGapTerm α n k x‖₊ ∂volume) ≤
      ∫⁻ x, ‖bridgeGapTerm α n k x‖₊ ∂volume := by
    have h := lintegral_mono_set (μ := volume) (f := fun x ↦ (‖bridgeGapTerm α n k x‖₊ : ℝ≥0∞))
      (Set.subset_univ s)
    simpa [Measure.restrict_univ] using h
  have hsupp : ∫⁻ x, ‖bridgeGapTerm α n k x‖₊ ∂volume =
      ∫⁻ x in rescaledGap (remarkRatio α) n k, ‖bridgeGapTerm α n k x‖₊ ∂volume := by
    rw [← lintegral_indicator (measurableSet_rescaledGap (remarkRatio α) n k)]
    congr 1
    ext x
    by_cases hx : x ∈ rescaledGap (remarkRatio α) n k
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, bridgeGapTerm,
        ite_eq_right (mem_rescaledGap_iff.not.mp hx)]
      simp
  have hint : IntegrableOn (bridgeGapTerm α n k) (rescaledGap (remarkRatio α) n k) volume := by
    have hcongr : Set.EqOn (gapTent α (rescaledGapLeft (remarkRatio α) n k)
        (rescaledGapRight (remarkRatio α) n k)) (bridgeGapTerm α n k)
        (rescaledGap (remarkRatio α) n k) := fun x hx ↦ by
      rw [bridgeGapTerm, ite_eq_left (mem_rescaledGap_iff.mp hx)]
    have hint_tent : IntegrableOn (gapTent α (rescaledGapLeft (remarkRatio α) n k)
        (rescaledGapRight (remarkRatio α) n k)) (rescaledGap (remarkRatio α) n k) volume := by
      rw [rescaledGap_def]
      exact (continuous_gapTent α _ _).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
    exact hint_tent.congr_fun hcongr (measurableSet_rescaledGap (remarkRatio α) n k)
  have hnorm_eq : ∀ x, ((‖bridgeGapTerm α n k x‖₊ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (bridgeGapTerm α n k x) := fun x ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (bridgeGapTerm_nonneg n k x))
  have hofReal : (∫⁻ x in rescaledGap (remarkRatio α) n k, ‖bridgeGapTerm α n k x‖₊ ∂volume) =
      ENNReal.ofReal (∫ x in rescaledGap (remarkRatio α) n k, bridgeGapTerm α n k x) := by
    simp_rw [hnorm_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ bridgeGapTerm_nonneg n k x)).symm
  rw [hofReal, setIntegral_bridgeGapTerm_Ioo n k, rescaledGapRight_sub_rescaledGapLeft,
    remarkRatio_pow_rpow_one_add hα0 n] at hsupp
  exact hmono.trans_eq hsupp

private lemma hasSum_all_one_third :
    HasSum (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1 + 1)) 1 := by
  have hM := cantorSpan_mem_rescaledCantorSet (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1 / 2)
  have hhas := hasSum_rescaledGap_length_of_mem_rescaledCantorSet
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1 / 2) hM
  rw [cantorSpan_one_third] at hhas
  let e : (Σ n : ℕ, Fin (2 ^ n)) ≃
      {p : Σ n : ℕ, Fin (2 ^ n) // rescaledGapRight (1 / 3) p.1 p.2 ≤ 1} :=
    { toFun := fun p ↦ ⟨p, (rescaledGapRight_le_cantorSpan (by norm_num)
        (by norm_num : (1 / 3 : ℝ) < 1 / 2) p.1 p.2).trans_eq cantorSpan_one_third⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h2 := (e.hasSum_iff).mpr hhas
  change HasSum (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ (1 / 3 : ℝ) ^ (p.1 + 1)) 1 at h2
  simpa [one_div, inv_pow] using h2

private lemma summable_all_one_third :
    Summable (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1 + 1)) :=
  hasSum_all_one_third.summable

private lemma lintegral_tsum_bridgeGapTerm_ne_top {α : ℝ} (hα0 : -1 < α) (s : Set ℝ)
    (P : (Σ n : ℕ, Fin (2 ^ n)) → Prop) :
    (∑' p : {p : Σ n : ℕ, Fin (2 ^ n) // P p},
      ∫⁻ x in s, ‖bridgeGapTerm α p.1.1 p.1.2 x‖₊ ∂volume) ≠ ⊤ := by
  let S := {p : Σ n : ℕ, Fin (2 ^ n) // P p}
  have hsumm_sub : Summable (fun p : S ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) :=
    summable_all_one_third.comp_injective Subtype.coe_injective
  have hpt : ∀ p : S, (∫⁻ x in s, ‖bridgeGapTerm α p.1.1 p.1.2 x‖₊ ∂volume) ≤
      ENNReal.ofReal ((1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) :=
    fun p ↦ lintegral_bridgeGapTerm_le hα0 p.1.1 p.1.2 s
  have hle1 : (∑' p : S, ∫⁻ x in s, ‖bridgeGapTerm α p.1.1 p.1.2 x‖₊ ∂volume) ≤
      ∑' p : S, ENNReal.ofReal ((1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) :=
    tsum_le_tsum hpt
  have hle2 : (∑' p : S, ENNReal.ofReal ((1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1))) =
      ENNReal.ofReal (∑' p : S, (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_sub).symm
  exact ne_top_of_le_ne_top (hle2 ▸ ENNReal.ofReal_ne_top) hle1

/-- For every `x ∈ A_α`, `∫ t in 0..x, bridgeDeriv α t` equals the sum of `1 / 3 ^ (n + 1)` over
all removed gaps `J_n^k(ρ_α)` lying to the left of `x`. -/
public theorem hasSum_one_third_of_mem_rescaledCantorSet {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) {x : ℝ}
    (hx : x ∈ rescaledCantorSet (remarkRatio α)) :
    HasSum
      (fun p : {p : Σ n : ℕ, Fin (2 ^ n) //
          rescaledGapRight (remarkRatio α) p.1 p.2 ≤ x} ↦
        (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1))
      (∫ t in (0 : ℝ)..x, bridgeDeriv α t) := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  obtain ⟨hx0, hxM, hxnotU⟩ := mem_rescaledCantorSet_iff.mp hx
  rw [intervalIntegral.integral_of_le hx0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let P : (Σ n : ℕ, Fin (2 ^ n)) → Prop :=
    fun p ↦ rescaledGapRight (remarkRatio α) p.1 p.2 ≤ x
  let S := {p : Σ n : ℕ, Fin (2 ^ n) // P p}
  let F : S → ℝ → ℝ := fun p ↦ bridgeGapTerm α p.1.1 p.1.2
  have hmeas : ∀ p : S, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioo 0 x)) := fun p ↦
    bridgeGapTerm_aestronglyMeasurable α p.1.1 p.1.2 (Set.Ioo 0 x)
  have hsumm_sub : Summable (fun p : S ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) :=
    summable_all_one_third.comp_injective Subtype.coe_injective
  have hne_top : (∑' p : S, ∫⁻ t in Set.Ioo 0 x, ‖F p t‖₊ ∂volume) ≠ ⊤ :=
    lintegral_tsum_bridgeGapTerm_ne_top (by linarith) (Set.Ioo 0 x) P
  have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 x),
      bridgeDeriv α t = ∑' p : S, F p t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    by_cases hgap : ∃ q : Σ n : ℕ, Fin (2 ^ n), t ∈ rescaledGap (remarkRatio α) q.1 q.2
    · obtain ⟨q, htq⟩ := hgap
      have hq_le : rescaledGapRight (remarkRatio α) q.1 q.2 ≤ x := by
        by_contra hlt
        rw [not_le] at hlt
        exact hxnotU (mem_rescaledGapUnion_iff.mpr ⟨q.1, q.2, htq.1.trans ht.2, hlt⟩)
      let p₀ : S := ⟨q, hq_le⟩
      have htsum : ∑' p : S, F p t = F p₀ t := by
        refine tsum_eq_single p₀ fun p hp ↦ ?_
        have hne : p.1 ≠ p₀.1 := fun heq ↦ hp (Subtype.ext heq)
        have hnotmem : t ∉ rescaledGap (remarkRatio α) p.1.1 p.1.2 :=
          (disjoint_rescaledGap_of_ne hρ0 hρ2 hne.symm).notMem_of_mem_left htq
        change bridgeGapTerm α p.1.1 p.1.2 t = 0
        rw [bridgeGapTerm, ite_eq_right (mem_rescaledGap_iff.not.mp hnotmem)]
      rw [htsum]
      change bridgeDeriv α t = bridgeGapTerm α q.1 q.2 t
      rw [bridgeGapTerm, ite_eq_left (mem_rescaledGap_iff.mp htq),
        bridgeDeriv_eq_gapTent_of_mem (by linarith) hα1 q.1 q.2 htq]
    · have hg0 : bridgeDeriv α t = 0 :=
        bridgeDeriv_eq_zero_of_notMem_rescaledGapUnion t fun hU ↦
          let ⟨n, k, hnk⟩ := mem_rescaledGapUnion_iff.mp hU
          hgap ⟨⟨n, k⟩, hnk⟩
      have hF0 : ∀ p : S, F p t = 0 := fun p ↦ by
        change bridgeGapTerm α p.1.1 p.1.2 t = 0
        rw [bridgeGapTerm, ite_eq_right (mem_rescaledGap_iff.not.mp fun hmem ↦ hgap ⟨p.1, hmem⟩)]
      simp [hg0, hF0]
  have hint_tsum := MeasureTheory.integral_tsum hmeas hne_top
  rw [MeasureTheory.integral_congr_ae h_ae, hint_tsum]
  have hterm : ∀ p : S, (∫ t in Set.Ioo 0 x, F p t) = (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1) := by
    intro p
    have hsub : rescaledGap (remarkRatio α) p.1.1 p.1.2 ⊆ Set.Ioo 0 x := by
      intro y hy
      exact ⟨(rescaledGapLeft_pos hρ0 hρ2 p.1.1 p.1.2).trans hy.1, hy.2.trans_le p.2⟩
    have hind : (∫ t in Set.Ioo 0 x, F p t) =
        ∫ t in rescaledGap (remarkRatio α) p.1.1 p.1.2,
          gapTent α (rescaledGapLeft (remarkRatio α) p.1.1 p.1.2)
            (rescaledGapRight (remarkRatio α) p.1.1 p.1.2) t := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator (measurableSet_rescaledGap (remarkRatio α) p.1.1 p.1.2)]
      congr 1
      ext y
      change Set.indicator (Set.Ioo 0 x) (bridgeGapTerm α p.1.1 p.1.2) y = _
      by_cases hy : y ∈ rescaledGap (remarkRatio α) p.1.1 p.1.2
      · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy, bridgeGapTerm,
          ite_eq_left (mem_rescaledGap_iff.mp hy)]
      · rw [Set.indicator_apply, Set.indicator_of_notMem hy, bridgeGapTerm,
          ite_eq_right (mem_rescaledGap_iff.not.mp hy), ite_self]
    rw [hind]
    have hlt := rescaledGapLeft_lt_rescaledGapRight hρ0 p.1.1 p.1.2
    rw [rescaledGap_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral_gapTent hlt,
      rescaledGapRight_sub_rescaledGapLeft, remarkRatio_pow_rpow_one_add (by linarith) p.1.1]
  simp_rw [hterm]
  exact hsumm_sub.hasSum

/-- **Lemma 3 (3b)**: `∫ t in 0..M_α, bridgeDeriv α t = 1`. -/
public theorem integral_bridgeDeriv_span {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ∫ t in (0 : ℝ)..cantorSpan (remarkRatio α), bridgeDeriv α t = 1 := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  have hM := cantorSpan_mem_rescaledCantorSet hρ0 hρ2
  have hhas := hasSum_one_third_of_mem_rescaledCantorSet hα0 hα1 hM
  let e : (Σ n : ℕ, Fin (2 ^ n)) ≃
      {p : Σ n : ℕ, Fin (2 ^ n) //
        rescaledGapRight (remarkRatio α) p.1 p.2 ≤ cantorSpan (remarkRatio α)} :=
    { toFun := fun p ↦ ⟨p, rescaledGapRight_le_cantorSpan hρ0.le hρ2 p.1 p.2⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 : HasSum (fun p : Σ n : ℕ, Fin (2 ^ n) ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1 + 1))
      (∫ t in (0 : ℝ)..cantorSpan (remarkRatio α), bridgeDeriv α t) :=
    (e.hasSum_iff).mpr hhas
  exact h1.unique hasSum_all_one_third

/-! ### Antiderivative `bridgeAntideriv` and Lemma 4 -/

/-- Antiderivative `f_α(x) = ∫ t in 0..x, bridgeDeriv α t` mapping `[0, M_α]` onto `[0, 1]` and
sending `A_α` onto `cantorSet`. -/
@[expose] public noncomputable def bridgeAntideriv (α : ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, bridgeDeriv α t

/-- Unfolding lemma for `bridgeAntideriv`. -/
public theorem bridgeAntideriv_def (α : ℝ) (x : ℝ) :
    bridgeAntideriv α x = ∫ t in (0 : ℝ)..x, bridgeDeriv α t :=
  rfl

/-- `bridgeAntideriv α 0 = 0`. -/
@[simp, grind =]
public theorem bridgeAntideriv_zero (α : ℝ) : bridgeAntideriv α 0 = 0 := by
  rw [bridgeAntideriv_def, intervalIntegral.integral_same]

/-- `bridgeAntideriv α M_α = 1`. -/
public theorem bridgeAntideriv_span {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    bridgeAntideriv α (cantorSpan (remarkRatio α)) = 1 :=
  integral_bridgeDeriv_span hα0 hα1

/-- **Lemma 4 (1)**: `bridgeAntideriv α` has derivative `bridgeDeriv α x` at every `x ∈ ℝ`. -/
public theorem hasDerivAt_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    HasDerivAt (bridgeAntideriv α) (bridgeDeriv α x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_bridgeDeriv hα0 hα1).intervalIntegrable 0 x)
    ((continuous_bridgeDeriv hα0 hα1).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_bridgeDeriv hα0 hα1).continuousAt

/-- `deriv (bridgeAntideriv α) x = bridgeDeriv α x` for all `x ∈ ℝ`. -/
@[simp]
public theorem deriv_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    deriv (bridgeAntideriv α) x = bridgeDeriv α x :=
  (hasDerivAt_bridgeAntideriv hα0 hα1 x).deriv

private lemma norm_toSpanSingleton_sub_le (a b : ℝ) :
    ‖ContinuousLinearMap.toSpanSingleton ℝ a - ContinuousLinearMap.toSpanSingleton ℝ b‖ ≤
      dist a b := by
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun v ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Real.norm_eq_abs, Real.dist_eq, ← mul_sub, abs_mul, mul_comm |v|]
  exact le_rfl

/-- **Lemma 4 (1)**: `bridgeAntideriv α` is continuously differentiable (`ContDiff ℝ 1`) on `ℝ`. -/
public theorem contDiff_one_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ContDiff ℝ 1 (bridgeAntideriv α) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasDerivAt_bridgeAntideriv hα0 hα1 x).differentiableAt, ?_⟩
  have hEq : fderiv ℝ (bridgeAntideriv α) =
      fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (bridgeDeriv α x) := by
    funext x
    exact (hasDerivAt_bridgeAntideriv hα0 hα1 x).hasFDerivAt.fderiv
  rw [hEq]
  exact continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ, hcont⟩ :=
        Metric.continuousAt_iff.mp (continuous_bridgeDeriv hα0 hα1).continuousAt ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      rw [dist_eq_norm]
      exact (norm_toSpanSingleton_sub_le _ _).trans_lt (hcont hy)

/-- **Lemma 4 (1)** on `[0, M_α]`: `ContDiffOn ℝ 1 (bridgeAntideriv α) (Set.Icc 0 M_α)`. -/
public theorem contDiffOn_one_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ContDiffOn ℝ 1 (bridgeAntideriv α) (Set.Icc 0 (cantorSpan (remarkRatio α))) :=
  (contDiff_one_bridgeAntideriv hα0 hα1).contDiffOn

/-- `bridgeAntideriv α` is monotone on `ℝ`. -/
public theorem monotone_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    Monotone (bridgeAntideriv α) := by
  intro x y hxy
  have hint := continuous_bridgeDeriv hα0 hα1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (μ := volume) 0 x) (hint.intervalIntegrable (μ := volume) x y)
  have hnn : 0 ≤ ∫ t in x..y, bridgeDeriv α t :=
    intervalIntegral.integral_nonneg hxy fun t _ ↦ bridgeDeriv_nonneg α t
  rw [bridgeAntideriv_def, bridgeAntideriv_def, ← hsplit]
  linarith

/-- For `x ≤ 0`, `bridgeAntideriv α x = 0`. -/
public theorem bridgeAntideriv_eq_zero_of_le_zero {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) {x : ℝ} (hx : x ≤ 0) :
    bridgeAntideriv α x = 0 := by
  have hcongr : Set.EqOn (bridgeDeriv α) 0 (Set.Ioo x 0) := fun t ht ↦
    bridgeDeriv_eq_zero_of_notMem_Icc (by linarith) hα1 fun h ↦ ht.2.not_ge h.1
  have hzero : ∫ t in x..0, bridgeDeriv α t = ∫ _ in x..0, (0 : ℝ) :=
    intervalIntegral_congr_Ioo hx hcongr
  rw [bridgeAntideriv_def, intervalIntegral.integral_symm, hzero]
  simp

/-- For `M_α ≤ x`, `bridgeAntideriv α x = 1`. -/
public theorem bridgeAntideriv_eq_one_of_span_le {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {x : ℝ} (hx : cantorSpan (remarkRatio α) ≤ x) :
    bridgeAntideriv α x = 1 := by
  have hint := continuous_bridgeDeriv hα0 hα1
  have hcongr : Set.EqOn (bridgeDeriv α) 0 (Set.Ioo (cantorSpan (remarkRatio α)) x) :=
    fun t ht ↦ bridgeDeriv_eq_zero_of_notMem_Icc (by linarith) hα1 fun h ↦ ht.1.not_ge h.2
  have hzero : ∫ t in cantorSpan (remarkRatio α)..x, bridgeDeriv α t =
      ∫ _ in cantorSpan (remarkRatio α)..x, (0 : ℝ) :=
    intervalIntegral_congr_Ioo hx hcongr
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (μ := volume) 0 (cantorSpan (remarkRatio α)))
    (hint.intervalIntegrable (μ := volume) (cantorSpan (remarkRatio α)) x)
  rw [bridgeAntideriv_def, ← hsplit, integral_bridgeDeriv_span hα0 hα1, hzero]
  simp

/-- For every `x ∈ ℝ`, `0 ≤ bridgeAntideriv α x ≤ 1`. -/
public theorem bridgeAntideriv_mem_Icc {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    bridgeAntideriv α x ∈ Set.Icc 0 1 := by
  have hmono := monotone_bridgeAntideriv hα0 hα1
  rcases le_total x 0 with hx0 | hx0
  · rw [bridgeAntideriv_eq_zero_of_le_zero hα0 hα1 hx0]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total x (cantorSpan (remarkRatio α)) with hxM | hxM
    · exact ⟨bridgeAntideriv_zero α ▸ hmono hx0,
        bridgeAntideriv_span hα0 hα1 ▸ hmono hxM⟩
    · rw [bridgeAntideriv_eq_one_of_span_le hα0 hα1 hxM]
      exact ⟨zero_le_one, le_rfl⟩

/-- `bridgeAntideriv α` is globally `α`-Hölder continuous with constant `2` (`Remark` of
`arXiv:2202.08000`). -/
public theorem holderWith_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    HolderWith 2 ⟨α, hα0.le⟩ (bridgeAntideriv α) := by
  have hα_lt1 : α < 1 := lt_one_of_lt_log_three_halves hα1
  intro x y
  have hle : dist (bridgeAntideriv α x) (bridgeAntideriv α y) ≤ 2 * dist x y ^ α := by
    change |bridgeAntideriv α x - bridgeAntideriv α y| ≤ 2 * dist x y ^ α
    by_cases hdist : dist x y ≤ 1
    · have hderiv : ∀ t ∈ Set.uIcc x y, ‖deriv (bridgeAntideriv α) t‖ ≤ 2 := fun t _ ↦ by
        rw [deriv_bridgeAntideriv hα0 hα1 t]
        exact norm_bridgeDeriv_le_two hα0.le hα1 t
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hasDerivAt_bridgeAntideriv hα0 hα1 t).differentiableAt)
        hderiv (convex_uIcc x y) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
      have hrpow : dist x y ≤ dist x y ^ α := by
        have hr : dist x y ^ (1 : ℝ) = dist x y := Real.rpow_one (dist x y)
        calc
          dist x y = dist x y ^ (1 : ℝ) := hr.symm
          _ ≤ dist x y ^ α := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hdist hα0.le hα_lt1.le
      rw [Real.norm_eq_abs, abs_sub_comm] at hlip
      calc
        |bridgeAntideriv α x - bridgeAntideriv α y| ≤ 2 * |y - x| := hlip
        _ = 2 * dist x y := by rw [Real.dist_eq, abs_sub_comm]
        _ ≤ 2 * dist x y ^ α := mul_le_mul_of_nonneg_left hrpow (by positivity)
    · push Not at hdist
      have hx := bridgeAntideriv_mem_Icc hα0 hα1 x
      have hy := bridgeAntideriv_mem_Icc hα0 hα1 y
      have habs : |bridgeAntideriv α x - bridgeAntideriv α y| ≤ 1 := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have hrpow : (1 : ℝ) ≤ dist x y ^ α :=
        Real.one_le_rpow hdist.le hα0.le
      linarith
  have h1 : ENNReal.ofReal (dist (bridgeAntideriv α x) (bridgeAntideriv α y)) ≤
      ENNReal.ofReal (2 * dist x y ^ α) := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
    ← edist_dist, ← edist_dist] at h1
  have hcoe : ((2 : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((⟨α, hα0.le⟩ : ℝ≥0) : ℝ) =
      ENNReal.ofReal 2 * edist x y ^ α := by
    simp
  exact h1.trans_eq hcoe.symm

/-- Global `MemHolder` membership for `bridgeAntideriv α`. -/
public theorem memHolder_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    MemHolder ⟨α, hα0.le⟩ (bridgeAntideriv α) :=
  ⟨2, holderWith_bridgeAntideriv hα0 hα1⟩

private lemma holderWith_toSpanSingleton_bridgeDeriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    HolderWith 4 ⟨α, hα0.le⟩
      (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (bridgeDeriv α x)) := by
  have hg := holderWith_bridgeDeriv hα0.le hα1
  intro x y
  have hgx := hg x y
  rw [edist_dist, edist_dist] at hgx ⊢
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal (norm_toSpanSingleton_sub_le _ _)).trans hgx

private noncomputable def bridgeAntiderivBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨bridgeAntideriv α, (contDiff_one_bridgeAntideriv hα0 hα1).continuous⟩ 1
    fun x y ↦ dist_le_of_mem_Icc (bridgeAntideriv_mem_Icc hα0 hα1 x).1
      (bridgeAntideriv_mem_Icc hα0 hα1 x).2 (bridgeAntideriv_mem_Icc hα0 hα1 y).1
      (bridgeAntideriv_mem_Icc hα0 hα1 y).2

private noncomputable def bridgeDerivSpanBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : ℝ →ᵇ (ℝ →L[ℝ] ℝ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (bridgeDeriv α x),
      continuous_iff_continuousAt.mpr fun x ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ by
          obtain ⟨δ, hδ, hcont⟩ :=
            Metric.continuousAt_iff.mp (continuous_bridgeDeriv hα0 hα1).continuousAt ε hε
          refine ⟨δ, hδ, fun y hy ↦ ?_⟩
          rw [dist_eq_norm]
          exact (norm_toSpanSingleton_sub_le _ _).trans_lt (hcont hy)⟩
    4
    fun x y ↦ by
      change dist (ContinuousLinearMap.toSpanSingleton ℝ (bridgeDeriv α x))
        (ContinuousLinearMap.toSpanSingleton ℝ (bridgeDeriv α y)) ≤ 4
      rw [dist_eq_norm]
      refine (norm_toSpanSingleton_sub_le _ _).trans ?_
      have h1 := norm_bridgeDeriv_le_two hα0.le hα1 x
      have h2 := norm_bridgeDeriv_le_two hα0.le hα1 y
      rw [Real.norm_eq_abs] at h1 h2
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith)

/-- `bridgeAntideriv α` as an explicit element of `TauCeti.C1HolderSpace`. -/
public noncomputable def bridgeAntiderivC1Holder {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    TauCeti.C1HolderSpace ⟨α, hα0.le⟩ ℝ ℝ :=
  TauCeti.C1HolderSpace.mk (bridgeAntiderivBCF hα0 hα1)
    (TauCeti.HolderSpace.ofBoundedContinuousFunction (bridgeDerivSpanBCF hα0 hα1)
      ⟨4, holderWith_toSpanSingleton_bridgeDeriv hα0 hα1⟩)
    fun x ↦ by
      have hd := (hasDerivAt_bridgeAntideriv hα0 hα1 x).hasFDerivAt
      have hf1 : (bridgeAntiderivBCF hα0 hα1 : ℝ → ℝ) = bridgeAntideriv α := rfl
      have hf2 := TauCeti.HolderSpace.ofBoundedContinuousFunction_apply
        (bridgeDerivSpanBCF hα0 hα1)
        ⟨4, holderWith_toSpanSingleton_bridgeDeriv hα0 hα1⟩ x
      rw [hf1, hf2]
      exact hd

/-- `bridgeAntiderivC1Holder` agrees pointwise with `bridgeAntideriv α`. -/
@[simp]
public theorem bridgeAntiderivC1Holder_apply {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (x : ℝ) :
    (bridgeAntiderivC1Holder hα0 hα1).toBoundedContinuousFunction x = bridgeAntideriv α x :=
  DFunLike.congr_fun
    (TauCeti.C1HolderSpace.toBoundedContinuousFunction_mk (bridgeAntiderivBCF hα0 hα1) _ _) x

/-- **Lemma 4 (2)**: for `x ∈ [0, M_α]`, `deriv (bridgeAntideriv α) x = 0 ↔ x ∈ A_α`. -/
public theorem deriv_bridgeAntideriv_eq_zero_iff {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (cantorSpan (remarkRatio α))) :
    deriv (bridgeAntideriv α) x = 0 ↔ x ∈ rescaledCantorSet (remarkRatio α) := by
  rw [deriv_bridgeAntideriv hα0 hα1 x]
  exact bridgeDeriv_eq_zero_iff (by linarith) hα1 hx

/-- **Lemma 4** strict monotonicity on `[0, M_α]`: `StrictMonoOn (bridgeAntideriv α) [0, M_α]`. -/
public theorem strictMonoOn_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    StrictMonoOn (bridgeAntideriv α) (Set.Icc 0 (cantorSpan (remarkRatio α))) := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  have hmono := monotone_bridgeAntideriv hα0 hα1
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hxy.le) fun heq ↦ ?_
  have hnot : ¬ Set.Ioo x y ⊆ rescaledCantorSet (remarkRatio α) := by
    intro hsub
    have hvol : volume (Set.Ioo x y) = 0 :=
      measure_mono_null hsub (volume_rescaledCantorSet hρ0 hρ2)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
    linarith
  rw [Set.not_subset] at hnot
  obtain ⟨z, hz, hznotA⟩ := hnot
  have hconst : bridgeAntideriv α =ᶠ[𝓝 z] fun _ ↦ bridgeAntideriv α z := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    have hle1 : bridgeAntideriv α x ≤ bridgeAntideriv α t := hmono ht.1.le
    have hle2 : bridgeAntideriv α t ≤ bridgeAntideriv α y := hmono ht.2.le
    have hle3 : bridgeAntideriv α x ≤ bridgeAntideriv α z := hmono hz.1.le
    have hle4 : bridgeAntideriv α z ≤ bridgeAntideriv α y := hmono hz.2.le
    linarith
  have hd0 : deriv (bridgeAntideriv α) z = 0 := by
    simpa using (Filter.EventuallyEq.deriv hconst).eq_of_nhds
  rw [deriv_bridgeAntideriv hα0 hα1 z] at hd0
  exact hznotA ((bridgeDeriv_eq_zero_iff (by linarith) hα1
    ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).mp hd0)

/-- `bridgeAntideriv α` maps `[0, M_α]` bijectively onto `[0, 1]`. -/
public theorem bijOn_bridgeAntideriv {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    BijOn (bridgeAntideriv α) (Set.Icc 0 (cantorSpan (remarkRatio α))) (Set.Icc 0 1) := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  have hM : 0 ≤ cantorSpan (remarkRatio α) := cantorSpan_nonneg hρ0.le hρ2
  refine ⟨fun x _ ↦ bridgeAntideriv_mem_Icc hα0 hα1 x,
    (strictMonoOn_bridgeAntideriv hα0 hα1).injOn, ?_⟩
  have himg := intermediate_value_Icc hM
    (contDiff_one_bridgeAntideriv hα0 hα1).continuous.continuousOn
  rw [bridgeAntideriv_zero, bridgeAntideriv_span hα0 hα1] at himg
  exact himg

/-- Left-endpoint identity: `bridgeAntideriv α (rescaledGapLeft ρ_α n k) = ternaryGapLeft n k`. -/
public theorem bridgeAntideriv_rescaledGapLeft {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (n : ℕ) (k : Fin (2 ^ n)) :
    bridgeAntideriv α (rescaledGapLeft (remarkRatio α) n k) = ternaryGapLeft n k := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  have hhas_res := hasSum_one_third_of_mem_rescaledCantorSet hα0 hα1
    (rescaledGapLeft_mem_rescaledCantorSet hρ0 hρ2 n k)
  have hhas_ter := hasSum_ternaryGap_length_of_mem_cantorSet
    (ternaryGapLeft_mem_cantorSet n k)
  let e :
      {p : Σ m : ℕ, Fin (2 ^ m) //
        rescaledGapRight (remarkRatio α) p.1 p.2 ≤ rescaledGapLeft (remarkRatio α) n k} ≃
      {p : Σ m : ℕ, Fin (2 ^ m) // ternaryGapRight p.1 p.2 ≤ ternaryGapLeft n k} :=
    Equiv.subtypeEquivRight fun p ↦
      rescaledGapRight_le_rescaledGapLeft_iff_ternary hρ0 hρ2 p.1 p.2 n k
  have hhas_res' :
      HasSum
        (fun p : {p : Σ m : ℕ, Fin (2 ^ m) // ternaryGapRight p.1 p.2 ≤ ternaryGapLeft n k} ↦
          (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1))
        (bridgeAntideriv α (rescaledGapLeft (remarkRatio α) n k)) :=
    (e.symm.hasSum_iff).mpr hhas_res
  exact hhas_res'.unique hhas_ter

/-- Right-endpoint identity:
`bridgeAntideriv α (rescaledGapRight ρ_α n k) = ternaryGapRight n k`. -/
public theorem bridgeAntideriv_rescaledGapRight {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (n : ℕ) (k : Fin (2 ^ n)) :
    bridgeAntideriv α (rescaledGapRight (remarkRatio α) n k) = ternaryGapRight n k := by
  rw [bridgeAntideriv_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_bridgeDeriv hα0 hα1).intervalIntegrable (μ := volume) 0
      (rescaledGapLeft (remarkRatio α) n k))
    ((continuous_bridgeDeriv hα0 hα1).intervalIntegrable (μ := volume)
      (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k))
  rw [← hsplit, ← bridgeAntideriv_def, bridgeAntideriv_rescaledGapLeft hα0 hα1 n k,
    intervalIntegral_bridgeDeriv_rescaledGap hα0 hα1 n k,
    ternaryGapRight_def]

private lemma strictMonoOn_image_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b)) :
    f '' Set.Ioo a b = Set.Ioo (f a) (f b) := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨hmono ⟨le_rfl, hab⟩ ⟨hax.le, hxb.le⟩ hax,
      hmono ⟨hax.le, hxb.le⟩ ⟨hab, le_rfl⟩ hxb⟩
  · rintro ⟨hay, hyb⟩
    obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hab hcont ⟨hay.le, hyb.le⟩
    have hax : a < x := lt_of_le_of_ne hxIcc.1 fun heq ↦ by subst heq; linarith [hay, hfx]
    have hxb : x < b := lt_of_le_of_ne hxIcc.2 fun heq ↦ by subst heq; linarith [hyb, hfx]
    exact ⟨x, ⟨hax, hxb⟩, hfx⟩

/-- **Lemma 4 (3a)**: `bridgeAntideriv α` maps each open gap `J_n^k(ρ_α)` bijectively onto
`I_n^k`. -/
public theorem bridgeAntideriv_image_rescaledGap {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (n : ℕ) (k : Fin (2 ^ n)) :
    bridgeAntideriv α '' rescaledGap (remarkRatio α) n k = ternaryGap n k := by
  have hρ0 : 0 < remarkRatio α := remarkRatio_pos α
  have hρ2 : remarkRatio α < 1 / 2 := remarkRatio_lt_half (by linarith) hα1
  have hlt := rescaledGapLeft_lt_rescaledGapRight hρ0 n k
  have hsub : Set.Icc (rescaledGapLeft (remarkRatio α) n k)
      (rescaledGapRight (remarkRatio α) n k) ⊆ Set.Icc 0 (cantorSpan (remarkRatio α)) :=
    Set.Icc_subset_Icc (rescaledGapLeft_nonneg hρ0.le hρ2 n k)
      (rescaledGapRight_le_cantorSpan hρ0.le hρ2 n k)
  have hcont : ContinuousOn (bridgeAntideriv α)
      (Set.Icc (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k)) :=
    (contDiff_one_bridgeAntideriv hα0 hα1).continuous.continuousOn
  have hmono : StrictMonoOn (bridgeAntideriv α)
      (Set.Icc (rescaledGapLeft (remarkRatio α) n k) (rescaledGapRight (remarkRatio α) n k)) :=
    (strictMonoOn_bridgeAntideriv hα0 hα1).mono hsub
  rw [rescaledGap_def, ternaryGap_def,
    ← bridgeAntideriv_rescaledGapLeft (α := α) hα0 hα1 n k,
    ← bridgeAntideriv_rescaledGapRight (α := α) hα0 hα1 n k]
  exact strictMonoOn_image_Ioo hlt.le hcont hmono

/-- **Lemma 4 (3b)**: `bridgeAntideriv α` maps the rescaled Cantor set `A_α` onto `cantorSet`. -/
public theorem bridgeAntideriv_image_rescaledCantorSet {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    bridgeAntideriv α '' rescaledCantorSet (remarkRatio α) = cantorSet := by
  have hbij := bijOn_bridgeAntideriv hα0 hα1
  have hsub : rescaledGapUnion (remarkRatio α) ⊆ Set.Icc 0 (cantorSpan (remarkRatio α)) :=
    rescaledGapUnion_subset_Icc (remarkRatio_pos α).le (remarkRatio_lt_half (by linarith) hα1)
  have himg_U : bridgeAntideriv α '' rescaledGapUnion (remarkRatio α) = ternaryGapUnion := by
    rw [rescaledGapUnion_def, ternaryGapUnion_def]
    simp_rw [rescaledGapLevel_def, ternaryGapLevel_def, Set.image_iUnion,
      bridgeAntideriv_image_rescaledGap hα0 hα1]
  rw [rescaledCantorSet_def, cantorSet_eq_Icc_diff_ternaryGapUnion,
    hbij.injOn.image_sdiff, Set.inter_eq_right.mpr hsub, hbij.image_eq, himg_U]

end Papers.arxiv_2202_08000
