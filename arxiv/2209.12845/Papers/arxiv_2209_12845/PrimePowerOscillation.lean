module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_12845.ExplicitFormulaAsymptotics
import Papers.arxiv_2209_12845.LandauOscillation
import Papers.arxiv_2209_12845.LittlewoodOscillation
import Papers.arxiv_2209_12845.NonRHNegCase
import Papers.arxiv_2209_12845.PrimePowerDecomposition
import Papers.arxiv_2209_12845.RiemannHypothesisReduction
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Full Statement and RH Half of Theorem 1 (`arXiv:2209.12845`)

This module deduces the conditional Riemann Hypothesis oscillation bounds for
$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+)$ in both regimes $k > 0$ (combining
`littlewood_psiPow_sub` with `Lemma \ref{Lemma5}`) and $-1 < k < 0$ (combining
`littlewood_psiPow_sub` at $k = 0$ with Abel summation `piPow_sub_pi_rpow_eq_abel` and
`schoenfeld_primeCounting_sub_logIntegral`), assembles the conditional RH and non-RH halves of
Theorem 1 (`main.tex:39–51`), and proves the unconditional first part of Theorem 1
(`main.tex:39–45, 58–59`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_12845.theorem1_rh_pos`: conditional RH half of Theorem 1 for $k > 0$.
- `Papers.arxiv_2209_12845.theorem1_rh_neg`: conditional RH half of Theorem 1 for $-1 < k < 0$.
- `Papers.arxiv_2209_12845.theorem1_non_rh`: non-RH half of Theorem 1 (`main.tex:39–45`).
- `Papers.arxiv_2209_12845.theorem1_rh`: conditional RH half of Theorem 1 (`main.tex:47–51`).
- `Papers.arxiv_2209_12845.theorem1_pos_of_rh`, `Papers.arxiv_2209_12845.theorem1_neg_of_rh`,
  `Papers.arxiv_2209_12845.theorem1_of_rh`: `_of_rh` companion aliases for the conditional RH
  statements.
- `Papers.arxiv_2209_12845.theorem1_part1_pos`: unconditional first part of Theorem 1 for
  $k > 0$ (`main.tex:39–42, 58–59`).
- `Papers.arxiv_2209_12845.theorem1_part1_neg`: unconditional first part of Theorem 1 for
  $-1 < k < 0$ and $\theta_0 < 1$ (`main.tex:39–45, 58–59`).
- `Papers.arxiv_2209_12845.theorem1_part1`: unconditional first part of Theorem 1
  (`main.tex:39–45, 58–59`).

## Source correspondence

- `main.tex` (lines 267–273, `Theorem 1` proof):
  `theorem1_rh_pos`, `theorem1_pos_of_rh`.
- `main.tex` (lines 89–96, `Theorem 1` proof for $-1 < k < 0$):
  `theorem1_rh_neg`, `theorem1_neg_of_rh`.
- `main.tex` (lines 39–51, `Theorem 1`):
  `theorem1_non_rh`, `theorem1_rh`, `theorem1_of_rh`.
- `main.tex` (lines 39–45 and 58–59, `Theorem 1` Part 1):
  `theorem1_part1_pos`, `theorem1_part1_neg`, `theorem1_part1`.

## Formalization Notes

See `Papers/arxiv_2209_12845/Errata.lean` for the $k < 0$ vs $-1 < k < 0$ domain restriction in
the second display of Theorem 1 (`main.tex:50`).
-/

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Triple-Logarithm Positivity and Asymptotic Helpers -/

private lemma one_lt_log_log_log_of_gt_exp3 {x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp 1)) < x) :
    0 < x ∧ 0 < Real.log x ∧ 1 < Real.log (Real.log (Real.log x)) := by
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp2 : 1 < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp3 : 2 < Real.exp (Real.exp (Real.exp 1)) := by
    have := Real.add_one_le_exp (Real.exp (Real.exp 1)); linarith
  have hx_pos : 0 < x := by linarith
  have hlog1 : Real.exp (Real.exp 1) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  have hlog1_pos : 0 < Real.log x := by linarith
  have hlog2 : Real.exp 1 < Real.log (Real.log x) := (Real.lt_log_iff_exp_lt hlog1_pos).mpr hlog1
  have hlog2_pos : 0 < Real.log (Real.log x) := by linarith
  have hlog3 : 1 < Real.log (Real.log (Real.log x)) :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hlog2)
  exact ⟨hx_pos, hlog1_pos, hlog3⟩

private lemma eventually_pos_rpow_mul_log3_div_log {α : ℝ} (_hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop,
      0 < x ^ α * Real.log (Real.log (Real.log x)) / Real.log x := by
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
  obtain ⟨hx_pos, hlog1_pos, hlog3⟩ := one_lt_log_log_log_of_gt_exp3 hx
  positivity

private lemma eventually_nonneg_rpow_mul_log3 (α : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ α * Real.log (Real.log (Real.log x)) := by
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
  obtain ⟨hx_pos, _, hlog3⟩ := one_lt_log_log_log_of_gt_exp3 hx
  exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith)

private lemma isLittleO_rpow_log_of_lt {α β : ℝ} (hαβ : α < β) (r : ℝ) :
    (fun x : ℝ ↦ x ^ α * Real.log x ^ r) =o[atTop]
      fun x : ℝ ↦ x ^ β * Real.log (Real.log (Real.log x)) / Real.log x := by
  have hdiff : 0 < (β - α) / 2 := by linarith
  have hlog_o : (fun x : ℝ ↦ Real.log x ^ (r + 1)) =o[atTop] fun x : ℝ ↦ x ^ ((β - α) / 2) :=
    isLittleO_log_rpow_rpow_atTop (r + 1) hdiff
  rw [isLittleO_iff] at hlog_o ⊢
  intro c hc
  filter_upwards [hlog_o hc, eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx hx3
  obtain ⟨hx_pos, hlog1_pos, hlog3⟩ := one_lt_log_log_log_of_gt_exp3 hx3
  have hx1 : 1 ≤ x := by
    have := Real.one_le_exp (Real.exp_nonneg (Real.exp 1)); linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx ⊢
  have hpow_split : x ^ α * x ^ ((β - α) / 2) ≤ x ^ β := by
    rw [← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hlog_split : Real.log x ^ (r + 1) = Real.log x ^ r * Real.log x := by
    rw [Real.rpow_add hlog1_pos, Real.rpow_one]
  rw [hlog_split] at hx
  rw [← mul_div_assoc, le_div_iff₀ hlog1_pos]
  calc x ^ α * Real.log x ^ r * Real.log x
      = x ^ α * (Real.log x ^ r * Real.log x) := by ring
    _ ≤ x ^ α * (c * x ^ ((β - α) / 2)) := by gcongr
    _ = c * (x ^ α * x ^ ((β - α) / 2)) := by ring
    _ ≤ c * x ^ β := by gcongr
    _ ≤ c * (x ^ β * Real.log (Real.log (Real.log x))) := by
        gcongr; exact le_mul_of_one_le_right (by positivity) hlog3.le

/-! ### 2. Conditional RH Half of Theorem 1 (`main.tex:47–51, 89–96, 273`) -/

/-- **Conditional RH half of Theorem 1 for $k > 0$** (`main.tex:47–49, 273`): assuming the
Riemann Hypothesis and $k > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) =
  \Omega_{\pm}\!\left(\frac{x^{k + 1/2} \log\log\log x}{\log x}\right)$$
as $x \to \infty$. -/
theorem theorem1_rh_pos (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x) := by
  have hk_ge : -(1 / 2 : ℝ) ≤ k := by linarith
  have hk_half_pos : 0 < k + 1 / 2 := by linarith
  obtain ⟨c, hc, hp, hn⟩ :=
    (isOmegaPlusMinus_iff_of_nonneg (eventually_nonneg_rpow_mul_log3 (k + 1 / 2))).mp
      (littlewood_psiPow_sub hRH hk_ge)
  have hom_div : IsOmegaPlusMinus
      (fun x : ℝ ↦ (psiPow k x - x ^ (k + 1) / (k + 1)) / Real.log x)
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x) := by
    rw [isOmegaPlusMinus_iff_of_nonneg
      ((eventually_pos_rpow_mul_log3_div_log hk_half_pos).mono fun _ h ↦ h.le)]
    refine ⟨c, hc, ?_, ?_⟩
    · refine (hp.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun x ⟨hx, hx1⟩ ↦ ?_
      have hlogx : 0 < Real.log x := Real.log_pos hx1
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlogx]
      exact hx
    · refine (hn.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun x ⟨hx, hx1⟩ ↦ ?_
      have hlogx : 0 < Real.log x := Real.log_pos hx1
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlogx]
      exact hx
  have herr_o : (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (psiPow k x - x ^ (k + 1) / (k + 1)) / Real.log x) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x := by
    have hdiv_log_o : (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x := by
      have hlog3_atTop : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hlog3_atTop.eventually_ge_atTop (1 / ε),
        eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx hx3
      obtain ⟨hx_pos, hlog1_pos, hlog3⟩ := one_lt_log_log_log_of_gt_exp3 hx3
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        mul_div_assoc', div_le_div_iff_of_pos_right hlog1_pos]
      have h1_le : 1 ≤ ε * Real.log (Real.log (Real.log x)) := by
        rwa [div_le_iff₀ hε, mul_comm] at hx
      calc x ^ (k + 1 / 2 : ℝ) = 1 * x ^ (k + 1 / 2 : ℝ) := (one_mul _).symm
        _ ≤ (ε * Real.log (Real.log (Real.log x))) * x ^ (k + 1 / 2 : ℝ) := by gcongr
        _ = ε * (x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x))) := by ring
    have h1 : (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x ^ 2) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x := by
      refine IsBigO.trans_isLittleO ?_ hdiv_log_o
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlogy1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log x) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x := by
      refine (isLittleO_rpow_log_of_lt (by linarith : (k + 1) / 2 < k + 1 / 2) 1).congr' ?_
        EventuallyEq.rfl
      filter_upwards with x
      rw [Real.rpow_one]
    exact (lemma5_piPow_sub_pi_rpow hRH (by linarith : (-1 : ℝ) < k)).trans_isLittleO
      (h2.add hdiv_log_o)
  exact hom_div.congr_of_isLittleO (eventually_pos_rpow_mul_log3_div_log hk_half_pos) herr_o

private lemma omegaPlusMinus_primeCounting_sub_logIntegral_rh (hRH : RiemannHypothesis) :
    IsOmegaPlusMinus
      (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y)
      (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y) := by
  have hk0 : -(1 / 2 : ℝ) ≤ 0 := by norm_num
  have hk_ne : (0 : ℝ) ≠ -1 := by norm_num
  obtain ⟨c, hc, hp, hn⟩ :=
    (isOmegaPlusMinus_iff_of_nonneg (eventually_nonneg_rpow_mul_log3 (0 + 1 / 2))).mp
      (littlewood_psiPow_sub hRH hk0)
  have hom_div : IsOmegaPlusMinus
      (fun y : ℝ ↦ (psiPow 0 y - y) / Real.log y)
      (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y) := by
    rw [isOmegaPlusMinus_iff_of_nonneg
      ((eventually_pos_rpow_mul_log3_div_log (by norm_num : (0 : ℝ) < 1 / 2)).mono
        fun _ h ↦ h.le)]
    refine ⟨c, hc, ?_, ?_⟩
    · refine (hp.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun y ⟨hy, hy1⟩ ↦ ?_
      have hlogy : 0 < Real.log y := Real.log_pos hy1
      simp only [zero_add, Real.rpow_one, div_one] at hy
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlogy]
      simpa using hy
    · refine (hn.and_eventually (eventually_gt_atTop (1 : ℝ))).mono fun y ⟨hy, hy1⟩ ↦ ?_
      have hlogy : 0 < Real.log y := Real.log_pos hy1
      simp only [zero_add, Real.rpow_one, div_one] at hy
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlogy]
      simpa using hy
  have herr_o : (fun y : ℝ ↦
      ((Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y) -
        (psiPow 0 y - y) / Real.log y) =o[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y := by
    have hpi_pi : (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - primePowerCountingPow 0 y) =O[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.log y + Real.log y := by
      have h1 := (lemma1_part2 (k := 0) (by norm_num)).neg_left
      refine h1.congr' ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
        rw [piPow_zero_eq_primeCounting hy]; ring
      · filter_upwards with y; simp only [zero_add]
    have hli_int : ∀ y : ℝ, 2 ≤ y →
        (∫ t in (2 : ℝ)..y, (1 : ℝ) / Real.log t ^ 2) =
          -y / Real.log y + TauCeti.Real.logIntegral y +
            (2 / Real.log 2 - TauCeti.Real.logIntegral 2) := by
      intro y hy
      have hd1 : ∀ t ∈ Set.uIcc (2 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ -s / Real.log s)
            ((1 : ℝ) / Real.log t ^ 2 - (Real.log t)⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le hy] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        refine ((hasDerivAt_id' t).neg.div (Real.hasDerivAt_log ht0) hlogt).congr_deriv ?_
        dsimp only [Pi.neg_apply]; field_simp [ht0, hlogt]; ring
      have hc1 : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / Real.log t ^ 2 - (Real.log t)⁻¹)
          (Set.uIcc (2 : ℝ) y) := fun t ht ↦ by
        rw [Set.uIcc_of_le hy] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
        exact ((continuousAt_const.div ((Real.continuousAt_log ht0).pow 2)
          (pow_ne_zero 2 hlogt)).sub ((Real.continuousAt_log ht0).inv₀ hlogt)).continuousWithinAt
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / Real.log t ^ 2) volume 2 y := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
        exact (ContinuousOn.div continuousOn_const
          (fun t ht ↦ ((Real.continuousAt_log (by linarith [ht.1])).pow 2).continuousWithinAt)
          fun t ht ↦ pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne').integrableOn_Icc
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 y := by
        simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
      have hli2 : TauCeti.Real.logIntegral 2 = 0 := by
        rw [TauCeti.Real.logIntegral_def]; exact intervalIntegral.integral_same
      rw [intervalIntegral.integral_sub hi1 hi2, ← TauCeti.Real.logIntegral_def] at hftc1
      linarith [show -(-2 / Real.log 2) = 2 / Real.log 2 by ring]
    have hI1_bigO :
        (fun y : ℝ ↦ ∫ t in (2 : ℝ)..y, (psiPow 0 t - t) / (t * Real.log t ^ 2)) =O[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.log y ^ 2 := by
      obtain ⟨C₄, h4⟩ := (lemma4_asymptotic hRH (k := 0) (by norm_num)).bound
      obtain ⟨X₄, hX₄⟩ := Filter.eventually_atTop.mp h4
      let T₄ : ℝ := max 2 X₄
      let I₀ : ℝ → ℝ := fun t ↦ ∫ u in (2 : ℝ)..t, (psiPow 0 u - u)
      have hT₄_ge2 : 2 ≤ T₄ := le_max_left 2 X₄
      have hT₄_nn : 0 ≤ psiPow 0 T₄ + T₄ :=
        add_nonneg (psiPow_nonneg 0 T₄) (by linarith)
      have hid_int : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ ↦ u) volume a b :=
        fun a b ↦ continuous_id.intervalIntegrable a b
      have hI₀_bd : ∃ M₄ : ℝ, 0 < M₄ ∧ ∀ t : ℝ, 2 ≤ t → |I₀ t| ≤ M₄ * t ^ (3 / 2 : ℝ) := by
        let M_small : ℝ := (psiPow 0 T₄ + T₄) * T₄
        refine ⟨max (2 * |C₄| + 2) (max M_small 0 / (2 : ℝ) ^ (3 / 2 : ℝ)),
          by positivity, fun t ht ↦ ?_⟩
        rcases le_or_gt t T₄ with ht_le | ht_gt
        · have hpt : ∀ u ∈ Set.uIoc (2 : ℝ) t, ‖psiPow 0 u - u‖ ≤ psiPow 0 T₄ + T₄ := by
            intro u hu
            rw [Set.uIoc_of_le ht, Set.mem_Ioc] at hu
            rw [Real.norm_eq_abs]
            calc |psiPow 0 u - u| ≤ |psiPow 0 u| + |u| := abs_sub _ _
              _ = psiPow 0 u + u := by
                  rw [abs_of_nonneg (psiPow_nonneg 0 u), abs_of_pos (by linarith)]
              _ ≤ psiPow 0 T₄ + T₄ := add_le_add (psiPow_mono_right 0 (hu.2.trans ht_le))
                  (hu.2.trans ht_le)
          have h1 : |I₀ t| ≤ M_small := by
            dsimp only [I₀, M_small]
            calc |∫ u in (2 : ℝ)..t, (psiPow 0 u - u)|
                ≤ (psiPow 0 T₄ + T₄) * |t - 2| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const hpt
              _ ≤ (psiPow 0 T₄ + T₄) * T₄ := by
                  rw [abs_of_nonneg (by linarith)]
                  exact mul_le_mul_of_nonneg_left (by linarith) hT₄_nn
          have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow two_pos.le ht (by norm_num)
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          calc |I₀ t| ≤ max M_small 0 := h1.trans (le_max_left _ _)
            _ = (max M_small 0 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
                field_simp [h2pos.ne']
            _ ≤ max (2 * |C₄| + 2) (max M_small 0 / (2 : ℝ) ^ (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
                gcongr; exact le_max_right _ _
        · have ht_pos : 0 < t := by linarith
          have hb := hX₄ t ((le_max_right 2 X₄).trans ht_gt.le)
          simp only [zero_add, Real.norm_eq_abs] at hb
          have hb' := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C₄) (by positivity))
          have hint_eq : I₀ t = ((∫ u in (2 : ℝ)..t, psiPow 0 u) - t ^ 2 / 2) + 2 := by
            dsimp only [I₀]
            rw [intervalIntegral.integral_sub (psiPow_mono_right 0).intervalIntegrable
              (hid_int 2 t), integral_id]
            norm_num; ring
          rw [hint_eq]
          have ht_le_32 : t ≤ t ^ (3 / 2 : ℝ) := by
            calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
              _ ≤ t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h1_le_32 : (1 : ℝ) ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          have h1 : |((∫ u in (2 : ℝ)..t, psiPow 0 u) - t ^ 2 / 2) + 2| ≤
              (2 * |C₄| + 2) * t ^ (3 / 2 : ℝ) := by
            calc |((∫ u in (2 : ℝ)..t, psiPow 0 u) - t ^ 2 / 2) + 2|
                ≤ |(∫ u in (2 : ℝ)..t, psiPow 0 u) - t ^ 2 / 2| + |(2 : ℝ)| := abs_add_le _ _
              _ ≤ |C₄| * (t ^ (3 / 2 : ℝ) + t) + 2 := by
                  rw [abs_of_pos (two_pos : (0 : ℝ) < 2)]
                  rw [abs_of_pos (by positivity : 0 < t ^ (3 / 2 : ℝ) + t), one_mul,
                    Real.rpow_two] at hb'
                  have hb'' : |(∫ u in (2 : ℝ)..t, psiPow 0 u) - t ^ 2 / 2| ≤
                      |C₄| * (t ^ (3 / 2 : ℝ) + t) := hb'
                  linarith
              _ ≤ |C₄| * (t ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) + 2 * t ^ (3 / 2 : ℝ) := by
                  gcongr; linarith
              _ = (2 * |C₄| + 2) * t ^ (3 / 2 : ℝ) := by ring
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      obtain ⟨M₄, hM₄_pos, hM₄⟩ := hI₀_bd
      have hcont_I₀ : Continuous I₀ :=
        intervalIntegral.continuous_primitive (fun a b ↦
          (psiPow_mono_right 0).intervalIntegrable.sub (hid_int a b)) 2
      have hderiv_I₀ : ∀ t : ℝ, 2 < t →
          HasDerivWithinAt I₀ (psiPow 0 t - t) (Set.Ioi t) t := by
        intro t ht2
        have hfloor_eq : ∀ᶠ s in 𝓝[>] t, ⌊s⌋₊ = ⌊t⌋₊ := by
          filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one t)] with s hs
          exact Nat.floor_eq_iff (by linarith [hs.1]) |>.mpr
            ⟨(Nat.floor_le (by linarith)).trans hs.1.le, hs.2⟩
        have hconst_fn : (fun u : ℝ ↦ psiPow 0 u - u) =ᶠ[𝓝[>] t] fun u : ℝ ↦ psiPow 0 t - u := by
          filter_upwards [hfloor_eq] with u hu; simp only [psiPow_def, hu]
        have hcont_lim : ContinuousWithinAt (fun u : ℝ ↦ psiPow 0 t - u) (Set.Ioi t) t :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa [I₀] using intervalIntegral.integral_hasDerivWithinAt_right
          ((psiPow_mono_right 0).intervalIntegrable.sub (hid_int 2 t))
          (((psiPow_mono_right 0).measurable.sub
            measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter)
          (hcont_lim.congr_of_eventuallyEq hconst_fn (by simp))
      have hibp : ∀ y : ℝ, 2 ≤ y →
          (∫ t in (2 : ℝ)..y, (psiPow 0 t - t) / (t * Real.log t ^ 2)) =
            I₀ y / (y * Real.log y ^ 2) +
              ∫ t in (2 : ℝ)..y, I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2) := by
        intro y hy
        let F : ℝ → ℝ := fun t ↦ I₀ t / (t * Real.log t ^ 2)
        let f : ℝ → ℝ := fun t ↦ (psiPow 0 t - t) / (t * Real.log t ^ 2) -
          I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
        have hF_cont : ContinuousOn F (Set.uIcc 2 y) := by
          rw [Set.uIcc_of_le hy]; intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlogt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
          exact (hcont_I₀.continuousWithinAt).div
            ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt)
            (mul_ne_zero ht0 hlogt)
        have hF_deriv : ∀ t ∈ Set.Ioo (min (2 : ℝ) y) (max (2 : ℝ) y),
            HasDerivWithinAt F (f t) (Set.Ioi t) t := by
          intro t ht_ioo
          rw [min_eq_left hy, max_eq_right hy] at ht_ioo
          have ht0 : t ≠ 0 := by linarith [ht_ioo.1]
          have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht_ioo.1])).ne'
          have hd_den : HasDerivWithinAt (fun s : ℝ ↦ s * Real.log s ^ 2)
              (Real.log t ^ 2 + 2 * Real.log t) (Set.Ioi t) t := by
            have h1 := ((hasDerivAt_id' t).mul (((Real.hasDerivAt_log ht0).pow 2))).hasDerivWithinAt
              (s := Set.Ioi t)
            refine h1.congr_deriv ?_; dsimp only [Pi.pow_apply]; field_simp [ht0]; ring
          refine ((hderiv_I₀ t ht_ioo.1).div hd_den
            (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).congr_deriv ?_
          dsimp only [f]; field_simp [ht0, hlogt]
        have hi_a : IntervalIntegrable (fun t : ℝ ↦ (psiPow 0 t - t) / (t * Real.log t ^ 2))
            volume 2 y := by
          have hc : ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 y) := by
            rw [Set.uIcc_of_le hy]; intro t ht
            have ht0 : t ≠ 0 := by linarith [ht.1]
            have hlogt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
            exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
              (mul_ne_zero ht0 hlogt)).continuousWithinAt
          exact (((psiPow_mono_right 0).intervalIntegrable.sub
            (hid_int 2 y)).mul_continuousOn hc).congr fun t _ ↦ by rw [div_eq_mul_inv]
        have hi_b : IntervalIntegrable
            (fun t : ℝ ↦ I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)) volume 2 y := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
          refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
          exact ((hcont_I₀.continuousWithinAt).mul
            ((continuousAt_const.add (continuousAt_const.div
              (Real.continuousAt_log ht0) hlogt)).continuousWithinAt)).div
            (((continuousAt_id.pow 2).mul
              ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt)
            (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlogt))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
          hF_cont hF_deriv (hi_a.sub hi_b)
        rw [intervalIntegral.integral_sub hi_a hi_b] at hftc
        have hI₀2 : I₀ 2 = 0 := intervalIntegral.integral_same
        dsimp only [F] at hftc; rw [hI₀2, zero_div] at hftc; linarith
      obtain ⟨C_int, h_int⟩ :=
        (isBigO_integral_rpow_mul_log_rpow_sub (-2) (by norm_num : (-1 : ℝ) < -1 / 2)).bound
      obtain ⟨X_int, hX_int⟩ := Filter.eventually_atTop.mp h_int
      refine IsBigO.of_bound (M₄ + 5 * M₄ * (2 + |C_int|)) ?_
      filter_upwards [eventually_ge_atTop (max 4 X_int)] with y hy
      have hy4 : 4 ≤ y := (le_max_left 4 X_int).trans hy
      have hy2 : 2 ≤ y := by linarith
      have hy_pos : 0 < y := by linarith
      have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
      rw [hibp y hy2, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have hterm1 : |I₀ y / (y * Real.log y ^ 2)| ≤ M₄ * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by
        rw [abs_div, abs_of_pos (mul_pos hy_pos (sq_pos_of_pos hlogy_pos))]
        have hpow : y ^ (3 / 2 : ℝ) / y = y ^ (1 / 2 : ℝ) := by
          have : y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) := by
            have : (3 / 2 : ℝ) = 1 + 1 / 2 := by ring
            rw [this, Real.rpow_add hy_pos, Real.rpow_one]
          rw [this]; field_simp [hy_pos.ne']
        calc |I₀ y| / (y * Real.log y ^ 2) ≤ (M₄ * y ^ (3 / 2 : ℝ)) / (y * Real.log y ^ 2) := by
              gcongr; exact hM₄ y hy2
          _ = M₄ * (y ^ (3 / 2 : ℝ) / y / Real.log y ^ 2) := by ring
          _ = M₄ * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by rw [hpow]
      have hterm2 : |∫ t in (2 : ℝ)..y, I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)| ≤
          5 * M₄ * (2 + |C_int|) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by
        have hdom := (intervalIntegrable_rpow_mul_log_rpow (-1 / 2 : ℝ) (-2)
          (by norm_num) hy2).const_mul (5 * M₄)
        have hpt : ∀ t ∈ Set.uIoc (2 : ℝ) y,
            ‖I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)‖ ≤
              (5 * M₄) * (t ^ (-1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) := by
          intro t ht
          rw [Set.uIoc_of_le hy2, Set.mem_Ioc] at ht
          have ht2 : 2 ≤ t := ht.1.le
          have ht_pos : 0 < t := by linarith
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
          have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t := by
            have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
            have h1_le_log4 : 1 ≤ Real.log 4 :=
              (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
            have hlog4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
            have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
            linarith
          have h12 : 1 + 2 / Real.log t ≤ 5 := by
            have : 2 / Real.log t ≤ 4 := by rw [div_le_iff₀ hlogt_pos]; linarith
            linarith
          have hpow : t ^ (3 / 2 : ℝ) / t ^ 2 = t ^ (-1 / 2 : ℝ) := by
            have h1 : t ^ (3 / 2 : ℝ) = t ^ (2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            rw [h1, Real.rpow_two]; field_simp [ht_pos.ne']
          rw [Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_pos (by positivity : 0 < 1 + 2 / Real.log t),
            abs_of_pos (by positivity : 0 < t ^ 2 * Real.log t ^ 2),
            show Real.log t ^ (-2 : ℝ) = (Real.log t ^ 2)⁻¹ by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hlogt_pos.le, Real.rpow_natCast]]
          calc |I₀ t| * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
              ≤ (M₄ * t ^ (3 / 2 : ℝ)) * 5 / (t ^ 2 * Real.log t ^ 2) := by
                gcongr; exact hM₄ t ht2
            _ = (5 * M₄) * ((t ^ (3 / 2 : ℝ) / t ^ 2) * (Real.log t ^ 2)⁻¹) := by ring
            _ = (5 * M₄) * (t ^ (-1 / 2 : ℝ) * (Real.log t ^ 2)⁻¹) := by rw [hpow]
        have hle := intervalIntegral.norm_integral_le_of_norm_le hy2
          (Filter.Eventually.of_forall fun t ht ↦ hpt t (Set.uIoc_of_le hy2 ▸ ht)) hdom
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
        have hX := hX_int y ((le_max_right 4 X_int).trans hy)
        have hsub_eq : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
        have hr_eq : (-2 : ℝ) - 1 = -3 := by ring
        rw [hsub_eq, hr_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hX
        have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..y, t ^ (-1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) :=
          intervalIntegral.integral_nonneg hy2 fun t ht ↦ by
            have ht_pos : 0 < t := by linarith [ht.1]
            have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
            positivity
        have hlog_neg2 : Real.log y ^ (-2 : ℝ) = (Real.log y ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogy_pos.le,
            Real.rpow_natCast]
        have hlog_neg3 : Real.log y ^ (-3 : ℝ) ≤ (Real.log y ^ 2)⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogy_pos.le,
            Real.rpow_natCast]
          have he1 : Real.exp 1 ≤ y := by linarith [Real.exp_one_lt_d9]
          have hlogy1 : 1 ≤ Real.log y :=
            (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
          exact inv_anti₀ (sq_pos_of_pos hlogy_pos) (by nlinarith)
        have h1 := (abs_le.mp hX).2.trans
          (mul_le_mul_of_nonneg_right (le_abs_self C_int) (by positivity))
        rw [hlog_neg2] at h1
        have hint_ub : (∫ t in (2 : ℝ)..y, t ^ (-1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) ≤
            (2 + |C_int|) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by
          calc (∫ t in (2 : ℝ)..y, t ^ (-1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ))
              ≤ y ^ (1 / 2 : ℝ) * (Real.log y ^ 2)⁻¹ / (1 / 2) +
                  |C_int| * (y ^ (1 / 2 : ℝ) * Real.log y ^ (-3 : ℝ)) := by linarith
            _ ≤ 2 * (y ^ (1 / 2 : ℝ) * (Real.log y ^ 2)⁻¹) +
                  |C_int| * (y ^ (1 / 2 : ℝ) * (Real.log y ^ 2)⁻¹) := by
                have := hlog_neg3
                gcongr; linarith
            _ = (2 + |C_int|) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by rw [div_eq_mul_inv]; ring
        calc |∫ t in (2 : ℝ)..y, I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)|
            ≤ (5 * M₄) * ∫ t in (2 : ℝ)..y, t ^ (-1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) := hle
          _ ≤ (5 * M₄) * ((2 + |C_int|) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2)) :=
              mul_le_mul_of_nonneg_left hint_ub (by positivity)
          _ = 5 * M₄ * (2 + |C_int|) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by ring
      calc |I₀ y / (y * Real.log y ^ 2) +
              ∫ t in (2 : ℝ)..y, I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)|
          ≤ |I₀ y / (y * Real.log y ^ 2)| +
              |∫ t in (2 : ℝ)..y, I₀ t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)| :=
            abs_add_le _ _
        _ ≤ (M₄ + 5 * M₄ * (2 + |C_int|)) * (y ^ (1 / 2 : ℝ) / Real.log y ^ 2) := by linarith
    let C₀ : ℝ := 2 / Real.log 2 - TauCeti.Real.logIntegral 2
    have hconst_o : (fun _ : ℝ ↦ C₀) =o[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y := by
      have h1 : (fun _ : ℝ ↦ C₀) =O[atTop] fun y : ℝ ↦ y ^ (1 / 4 : ℝ) * Real.log y ^ (0 : ℝ) := by
        refine IsBigO.of_bound |C₀| ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        rw [Real.rpow_zero, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hy (by norm_num))
      exact h1.trans_isLittleO (isLittleO_rpow_log_of_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2) 0)
    have hdiv_log_o : (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.log y) =o[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y := by
      have hlog3_atTop : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
      rw [isLittleO_iff]; intro ε hε
      filter_upwards [hlog3_atTop.eventually_ge_atTop (1 / ε),
        eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with y hy hy3
      obtain ⟨hy_pos, hlogy_pos, hlog3⟩ := one_lt_log_log_log_of_gt_exp3 hy3
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        mul_div_assoc', div_le_div_iff_of_pos_right hlogy_pos]
      have h1_le : 1 ≤ ε * Real.log (Real.log (Real.log y)) := by
        rwa [div_le_iff₀ hε, mul_comm] at hy
      calc y ^ (1 / 2 : ℝ) = 1 * y ^ (1 / 2 : ℝ) := (one_mul _).symm
        _ ≤ (ε * Real.log (Real.log (Real.log y))) * y ^ (1 / 2 : ℝ) := by gcongr
        _ = ε * (y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y))) := by ring
    have hlog_o : (fun y : ℝ ↦ Real.log y) =o[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y := by
      simpa [Real.rpow_zero, Real.rpow_one] using
        isLittleO_rpow_log_of_lt (by norm_num : (0 : ℝ) < 1 / 2) 1
    have hdiv_log2_o : (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.log y ^ 2) =o[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log y)) / Real.log y := by
      refine IsBigO.trans_isLittleO ?_ hdiv_log_o
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
      have hlogy1 : 1 ≤ Real.log y :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hy)
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have htot_o := (hpi_pi.trans_isLittleO (hdiv_log_o.add hlog_o)).add
      ((hI1_bigO.trans_isLittleO hdiv_log2_o).add hconst_o)
    refine htot_o.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    rw [primePowerCountingPow_eq_abel_psiPow hk_ne hy]
    simp only [Real.rpow_zero, zero_add, Real.rpow_one, div_one]
    rw [hli_int y hy]
    dsimp only [C₀]; ring
  exact hom_div.congr_of_isLittleO (eventually_pos_rpow_mul_log3_div_log (by norm_num)) herr_o

/-- **Conditional RH half of Theorem 1 for $-1 < k < 0$** (`main.tex:47–51, 89–96`): assuming the
Riemann Hypothesis and $-1 < k < 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) =
  \Omega_{\pm}\!\left(\frac{x^{(k+1)/2} \log\log\log x}{\log x}\right)$$
as $x \to \infty$. -/
theorem theorem1_rh_neg (hRH : RiemannHypothesis) {k : ℝ} (hk0 : -1 < k) (hk1 : k < 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk_half_pos : 0 < (k + 1) / 2 := by linarith
  let E : ℝ → ℝ := fun y ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y
  obtain ⟨C_E, hE_bd⟩ := (schoenfeld_primeCounting_sub_logIntegral hRH).bound
  obtain ⟨X_E, hX_E⟩ := Filter.eventually_atTop.mp hE_bd
  let X₁ : ℝ := max 2 X_E
  have hE_all : ∀ t : ℝ, X₁ ≤ t → |E t| ≤ |C_E| * t ^ (1 / 2 : ℝ) * Real.log t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [le_max_left 2 X_E]
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [le_max_left 2 X_E])
    have h := hX_E t ((le_max_right 2 X_E).trans ht)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h
    have h1 := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C_E) (by positivity))
    have hmul_eq : |C_E| * (t ^ (1 / 2 : ℝ) * Real.log t) =
        |C_E| * t ^ (1 / 2 : ℝ) * Real.log t := by ring
    linarith [hmul_eq]
  let M_E : ℝ := (Nat.primeCounting ⌊X₁⌋₊ : ℝ) + TauCeti.Real.logIntegral X₁
  have hM_nn : 0 ≤ M_E := add_nonneg (Nat.cast_nonneg _)
    (TauCeti.Real.logIntegral_nonneg (le_max_left 2 X_E))
  have hE_from2 : ∀ t : ℝ, 2 ≤ t →
      |E t| ≤ (|C_E| + M_E / Real.log 2) * t ^ (1 / 2 : ℝ) * Real.log t := by
    intro t ht2
    have ht_pos : 0 < t := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
    rcases le_or_gt t X₁ with ht_le | ht_gt
    · have hpi_le : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊X₁⌋₊ : ℝ) := by
        exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono ht_le)
      have hli_le : TauCeti.Real.logIntegral t ≤ TauCeti.Real.logIntegral X₁ := by
        simp only [TauCeti.Real.logIntegral_def]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 2) (b := t) (c := X₁)
          (TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith))
          (TauCeti.Real.intervalIntegrable_inv_log_pow 1 (by linarith) (by linarith))
        have htail_nn : 0 ≤ ∫ u in t..X₁, (Real.log u ^ 1)⁻¹ :=
          intervalIntegral.integral_nonneg ht_le fun u hu ↦
            inv_nonneg.mpr (pow_nonneg (Real.log_nonneg (by linarith [hu.1])) 1)
        simp only [pow_one] at hsplit htail_nn
        linarith
      have hli_nn : 0 ≤ TauCeti.Real.logIntegral t := TauCeti.Real.logIntegral_nonneg ht2
      have habs_le : |E t| ≤ M_E := by
        rw [abs_le]; dsimp only [E, M_E]; constructor <;> linarith
      have ht_half : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlogt_nn : 0 ≤ Real.log t := hlog2.le.trans hlogt
      have hME_eq : M_E = (M_E / Real.log 2) * 1 * Real.log 2 := by field_simp [hlog2.ne']
      have hstep1 : (M_E / Real.log 2) * 1 * Real.log 2 ≤
          (M_E / Real.log 2) * t ^ (1 / 2 : ℝ) * Real.log t :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_half (by positivity))
          hlogt hlog2.le (by positivity)
      have hstep2 : (M_E / Real.log 2) * t ^ (1 / 2 : ℝ) * Real.log t ≤
          (|C_E| + M_E / Real.log 2) * t ^ (1 / 2 : ℝ) * Real.log t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg C_E))
            (Real.rpow_nonneg ht_pos.le _)) hlogt_nn
      linarith
    · have h1 := hE_all t ht_gt.le
      have hlogt_nn : 0 ≤ Real.log t := hlog2.le.trans hlogt
      have hstep : |C_E| * t ^ (1 / 2 : ℝ) * Real.log t ≤
          (|C_E| + M_E / Real.log 2) * t ^ (1 / 2 : ℝ) * Real.log t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (Real.rpow_nonneg ht_pos.le _)) hlogt_nn
      linarith
  let C_E' : ℝ := |C_E| + M_E / Real.log 2
  have hC_E'_nn : 0 ≤ C_E' := add_nonneg (abs_nonneg _) (by positivity)
  have habel := piPow_sub_pi_rpow_eq_abel hk0
  dsimp only at habel
  have hrem_o : (fun x : ℝ ↦
      (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) - (-E (x ^ (k + 1)))) =o[atTop]
      fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x := by
    have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop]
        fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x := by
      have hk4_nn : 0 ≤ (k + 1) / 4 := by linarith
      have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop]
          fun x : ℝ ↦ x ^ ((k + 1) / 4) * Real.log x ^ (0 : ℝ) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.rpow_zero, mul_one, one_mul, norm_one,
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.one_le_rpow hx hk4_nn
      exact h1.trans_isLittleO
        (isLittleO_rpow_log_of_lt (by linarith : (k + 1) / 4 < (k + 1) / 2) 0)
    have hxkE : (fun x : ℝ ↦ x ^ k * E x) =o[atTop]
        fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x := by
      have hbig : (fun x : ℝ ↦ x ^ k * E x) =O[atTop]
          fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log x ^ (1 : ℝ) := by
        refine IsBigO.of_bound C_E' ?_
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
        have hx_pos : 0 < x := by linarith
        have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        rw [Real.rpow_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx_nn)]
        calc x ^ k * |E x| ≤ x ^ k * (C_E' * x ^ (1 / 2 : ℝ) * Real.log x) :=
              mul_le_mul_of_nonneg_left (hE_from2 x hx2) (Real.rpow_nonneg hx_pos.le _)
          _ = C_E' * ((x ^ k * x ^ (1 / 2 : ℝ)) * Real.log x) := by ring
          _ = C_E' * (x ^ (k + 1 / 2 : ℝ) * Real.log x) := by rw [← Real.rpow_add hx_pos]
      exact hbig.trans_isLittleO
        (isLittleO_rpow_log_of_lt (by linarith : k + 1 / 2 < (k + 1) / 2) 1)
    let γ : ℝ := max (k + 1 / 2) ((k + 1) / 4)
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hγ_ge : k + 1 / 2 ≤ γ := le_max_left _ _
    have hγ_lt : γ < (k + 1) / 2 := max_lt (by linarith) (by linarith)
    have hintE : (fun x : ℝ ↦ k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =o[atTop]
        fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x := by
      have hbig : (fun x : ℝ ↦ k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t) =O[atTop]
          fun x : ℝ ↦ x ^ γ * Real.log x ^ (1 : ℝ) := by
        refine IsBigO.of_bound (|k| * (C_E' / γ)) ?_
        filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
        have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
        have hx_pos : 0 < x := by linarith
        have hlogx1 : 1 ≤ Real.log x :=
          (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
        rw [Real.rpow_one, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
        have hdom : IntervalIntegrable (fun t : ℝ ↦ (C_E' * Real.log x) * t ^ (γ - 1)) volume 2 x :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).const_mul _
        have hpt : ∀ t ∈ uIoc (2 : ℝ) x,
            ‖t ^ (k - 1) * E t‖ ≤ (C_E' * Real.log x) * t ^ (γ - 1) := by
          intro t ht
          rw [uIoc_of_le hx2, mem_Ioc] at ht
          have ht2 : 2 ≤ t := ht.1.le
          have ht_pos : 0 < t := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
          calc t ^ (k - 1) * |E t| ≤ t ^ (k - 1) * (C_E' * t ^ (1 / 2 : ℝ) * Real.log t) :=
                mul_le_mul_of_nonneg_left (hE_from2 t ht2) (Real.rpow_nonneg ht_pos.le _)
            _ ≤ t ^ (k - 1) * (C_E' * t ^ (1 / 2 : ℝ) * Real.log x) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos ht.2)
                    (mul_nonneg hC_E'_nn (Real.rpow_nonneg ht_pos.le _)))
                  (Real.rpow_nonneg ht_pos.le _)
            _ = (C_E' * Real.log x) * (t ^ (k - 1) * t ^ (1 / 2 : ℝ)) := by ring
            _ = (C_E' * Real.log x) * t ^ (k + 1 / 2 - 1) := by
                rw [← Real.rpow_add ht_pos]; ring_nf
            _ ≤ (C_E' * Real.log x) * t ^ (γ - 1) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
        have hle1 := intervalIntegral.norm_integral_le_of_norm_le hx2
          (Filter.Eventually.of_forall fun t ht ↦ hpt t (uIoc_of_le hx2 ▸ ht)) hdom
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < γ - 1)), sub_add_cancel] at hle1
        have h2nn : 0 ≤ (2 : ℝ) ^ γ := by positivity
        have hint_le : |∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t| ≤
            (C_E' / γ) * (x ^ γ * Real.log x) := by
          calc |∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t|
              ≤ (C_E' * Real.log x) * ((x ^ γ - (2 : ℝ) ^ γ) / γ) := hle1
            _ ≤ (C_E' * Real.log x) * (x ^ γ / γ) := by gcongr; linarith
            _ = (C_E' / γ) * (x ^ γ * Real.log x) := by ring
        calc |k| * |∫ t in (2 : ℝ)..x, t ^ (k - 1) * E t|
            ≤ |k| * ((C_E' / γ) * (x ^ γ * Real.log x)) := by gcongr
          _ = |k| * (C_E' / γ) * (x ^ γ * Real.log x) := by ring
      exact hbig.trans_isLittleO (isLittleO_rpow_log_of_lt hγ_lt 1)
    have hsum_o := (habel.trans_isLittleO h1_o).add (hxkE.sub hintE)
    refine hsum_o.congr' ?_ EventuallyEq.rfl
    filter_upwards with x; ring
  have hom_E := (omegaPlusMinus_primeCounting_sub_logIntegral_rh hRH).neg
  rcases (isOmegaPlusMinus_iff_of_nonneg
    ((eventually_pos_rpow_mul_log3_div_log (by norm_num : (0 : ℝ) < 1 / 2)).mono
      fun _ h ↦ h.le)).mp hom_E with ⟨c, hc, hp, hn⟩
  have hcomp_side : ∀ P : ℝ → Prop, (∃ᶠ y : ℝ in atTop, P y) →
      ∃ᶠ x : ℝ in atTop, P (x ^ (k + 1)) := by
    intro P hP
    rw [Filter.frequently_atTop] at hP ⊢
    intro B
    let B₁ : ℝ := max B 1
    obtain ⟨y, hy_ge, hyP⟩ := hP (B₁ ^ (k + 1) + 1)
    have hy1 : 1 ≤ y := le_trans (Real.one_le_rpow (le_max_right B 1) hk1_pos.le) (by linarith)
    have hy_pos : 0 < y := by linarith
    refine ⟨y ^ (1 / (k + 1)), ?_, ?_⟩
    · calc B ≤ B₁ := le_max_left B 1
        _ = (B₁ ^ (k + 1)) ^ (1 / (k + 1)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
        _ ≤ y ^ (1 / (k + 1)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hk1_pos.le)
    · have hpow : (y ^ (1 / (k + 1))) ^ (k + 1) = y := by
        rw [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
      rwa [hpow]
  have hcomp_p := hcomp_side _ hp
  have hcomp_n := hcomp_side _ hn
  have hscale : ∀ᶠ x : ℝ in atTop,
      (x ^ (k + 1)) ^ (1 / 2 : ℝ) * Real.log (Real.log (Real.log (x ^ (k + 1)))) /
        Real.log (x ^ (k + 1)) ≥
      (1 / (2 * (k + 1))) *
        (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) := by
    let B_log : ℝ := Real.exp (Real.exp (Real.exp (2 * |Real.log (k + 1)| + 4)))
    filter_upwards [eventually_gt_atTop (max B_log 4)] with x hx
    have hx_B : B_log < x := (le_max_left _ _).trans_lt hx
    have hx4 : 4 < x := (le_max_right _ _).trans_lt hx
    have hx_pos : 0 < x := by linarith
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hL1 : Real.exp (Real.exp (2 * |Real.log (k + 1)| + 4)) < Real.log x :=
      (Real.lt_log_iff_exp_lt hx_pos).mpr hx_B
    have hL1_pos : 0 < Real.log x := lt_trans (Real.exp_pos _) hL1
    have hL2 : Real.exp (2 * |Real.log (k + 1)| + 4) < Real.log (Real.log x) :=
      (Real.lt_log_iff_exp_lt hL1_pos).mpr hL1
    have hL2_pos : 0 < Real.log (Real.log x) := lt_trans (Real.exp_pos _) hL2
    have hL3 : 2 * |Real.log (k + 1)| + 4 < Real.log (Real.log (Real.log x)) :=
      (Real.lt_log_iff_exp_lt hL2_pos).mpr hL2
    have hpow_eq : (x ^ (k + 1)) ^ (1 / 2 : ℝ) = x ^ ((k + 1) / 2) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hlog_eq : Real.log (x ^ (k + 1)) = (k + 1) * Real.log x := Real.log_rpow hx_pos _
    have hlog2_eq : Real.log (Real.log (x ^ (k + 1))) =
        Real.log (k + 1) + Real.log (Real.log x) := by
      rw [hlog_eq, Real.log_mul hk1_pos.ne' hL1_pos.ne']
    have hlog2_ge : (1 / 2) * Real.log (Real.log x) ≤ Real.log (Real.log (x ^ (k + 1))) := by
      have habs := abs_le.mp (le_refl |Real.log (k + 1)|)
      have h2_le : 2 * |Real.log (k + 1)| ≤ Real.log (Real.log x) := by
        have h1 := Real.add_one_le_exp (2 * |Real.log (k + 1)| + 4)
        linarith
      linarith
    have hlog3_ge : Real.log (Real.log (Real.log x)) - Real.log 2 ≤
        Real.log (Real.log (Real.log (x ^ (k + 1)))) := by
      have h1 : Real.log ((1 / 2) * Real.log (Real.log x)) ≤
          Real.log (Real.log (Real.log (x ^ (k + 1)))) :=
        Real.log_le_log (by positivity) hlog2_ge
      rw [Real.log_mul (by norm_num) hL2_pos.ne', Real.log_div one_ne_zero two_ne_zero,
        Real.log_one, zero_sub] at h1
      linarith
    have hlog3_half : (1 / 2) * Real.log (Real.log (Real.log x)) ≤
        Real.log (Real.log (Real.log (x ^ (k + 1)))) := by
      have hlog2_le2 : Real.log 2 ≤ 2 := (Real.log_le_self zero_le_two).trans le_rfl
      linarith [abs_nonneg (Real.log (k + 1))]
    rw [hpow_eq, hlog_eq, ge_iff_le]
    rw [hlog_eq] at hlog3_half
    calc (1 / (2 * (k + 1))) * (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)
        = (x ^ ((k + 1) / 2) * ((1 / 2) * Real.log (Real.log (Real.log x)))) /
            ((k + 1) * Real.log x) := by field_simp [hk1_pos.ne', hL1_pos.ne']
      _ ≤ (x ^ ((k + 1) / 2) * Real.log (Real.log ((k + 1) * Real.log x))) /
            ((k + 1) * Real.log x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3_half (by positivity))
            (by positivity)
  have hom_negE : IsOmegaPlusMinus (fun x : ℝ ↦ -E (x ^ (k + 1)))
      (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) := by
    rw [isOmegaPlusMinus_iff_of_nonneg
      ((eventually_pos_rpow_mul_log3_div_log hk_half_pos).mono fun _ h ↦ h.le)]
    refine ⟨c / (2 * (k + 1)), by positivity, ?_, ?_⟩
    · refine (hcomp_p.and_eventually hscale).mono fun x ⟨hx, hsc⟩ ↦ ?_
      dsimp only [Function.comp_def, E] at hx ⊢
      have hmul : (c / (2 * (k + 1))) *
          (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) ≤
          c * ((x ^ (k + 1)) ^ (1 / 2 : ℝ) *
            Real.log (Real.log (Real.log (x ^ (k + 1)))) / Real.log (x ^ (k + 1))) := by
        calc (c / (2 * (k + 1))) *
              (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)
            = c * ((1 / (2 * (k + 1))) *
                (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)) := by ring
          _ ≤ c * ((x ^ (k + 1)) ^ (1 / 2 : ℝ) *
                Real.log (Real.log (Real.log (x ^ (k + 1)))) / Real.log (x ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left hsc hc.le
      linarith
    · refine (hcomp_n.and_eventually hscale).mono fun x ⟨hx, hsc⟩ ↦ ?_
      dsimp only [Function.comp_def, E] at hx ⊢
      have hmul : (c / (2 * (k + 1))) *
          (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) ≤
          c * ((x ^ (k + 1)) ^ (1 / 2 : ℝ) *
            Real.log (Real.log (Real.log (x ^ (k + 1)))) / Real.log (x ^ (k + 1))) := by
        calc (c / (2 * (k + 1))) *
              (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)
            = c * ((1 / (2 * (k + 1))) *
                (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)) := by ring
          _ ≤ c * ((x ^ (k + 1)) ^ (1 / 2 : ℝ) *
                Real.log (Real.log (Real.log (x ^ (k + 1)))) / Real.log (x ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left hsc hc.le
      linarith [show -(c / (2 * (k + 1))) *
          (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) =
        -((c / (2 * (k + 1))) *
          (x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x)) by ring]
  exact hom_negE.congr_of_isLittleO (eventually_pos_rpow_mul_log3_div_log hk_half_pos) hrem_o

/-! ### 3. Full Statement of Theorem 1 (`main.tex:39–51`) -/

/-- **Full Theorem 1 (unconditional non-RH half, `main.tex:39–45`)**: assuming
$\neg \mathrm{RiemannHypothesis}$, for $k > -1$ ($k \ne 0$) and $\epsilon > 0$ (with
$\theta_0 < 1$ when $-1 < k < 0$),
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \begin{cases}
  \Omega_{\pm}(x^{\theta_0 + k - \epsilon}) & \text{if } k > 0, \\
  \Omega_{\pm}(x^{(k+1)(\theta_0 - \epsilon)}) & \text{if } -1 < k < 0 \text{ and } \theta_0 < 1.
\end{cases}$$ -/
theorem theorem1_non_rh (hNRH : ¬ RiemannHypothesis) {k ε : ℝ} (hk0 : -1 < k) (hk_ne : k ≠ 0)
    (hε : 0 < ε) (hθ : 0 < k ∨ zetaZeroSupRe < 1) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ if 0 < k then x ^ (zetaZeroSupRe + k - ε)
        else x ^ ((k + 1) * (zetaZeroSupRe - ε))) := by
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    exact theorem1_non_rh_pos hNRH hk hε
  · simp only [hk, ↓reduceIte]
    have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk) hk_ne
    exact theorem1_non_rh_neg hNRH hk0 hk_neg (hθ.resolve_left hk) hε

/-- **Full Theorem 1 (conditional RH half, `main.tex:47–51`)**: assuming the Riemann Hypothesis,
for $k > -1$ ($k \ne 0$),
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \begin{cases}
  \Omega_{\pm}\!\left(\dfrac{x^{k + 1/2} \log\log\log x}{\log x}\right) & \text{if } k > 0, \\
  \Omega_{\pm}\!\left(\dfrac{x^{(k+1)/2} \log\log\log x}{\log x}\right) & \text{if } -1 < k < 0.
\end{cases}$$ -/
theorem theorem1_rh (hRH : RiemannHypothesis) {k : ℝ} (hk0 : -1 < k) (hk_ne : k ≠ 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ if 0 < k then x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x
        else x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) := by
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    exact theorem1_rh_pos hRH hk
  · simp only [hk, ↓reduceIte]
    have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk) hk_ne
    exact theorem1_rh_neg hRH hk0 hk_neg

/-- Zero-axiom `_of_rh` companion alias of `theorem1_rh_pos` (`0`-axiom under an explicit
`RiemannHypothesis` binder). -/
theorem theorem1_pos_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_rh_pos hRH hk

/-- Zero-axiom `_of_rh` companion alias of `theorem1_rh_neg` (`0`-axiom under an explicit
`RiemannHypothesis` binder). -/
theorem theorem1_neg_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk0 : -1 < k) (hk1 : k < 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_rh_neg hRH hk0 hk1

/-- Zero-axiom `_of_rh` companion alias of `theorem1_rh` (`0`-axiom under an explicit
`RiemannHypothesis` binder). -/
theorem theorem1_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk0 : -1 < k) (hk_ne : k ≠ 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦
        if 0 < k then x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x
        else x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_rh hRH hk0 hk_ne

/-- **Unconditional first part of Theorem 1 for $k > 0$** (`main.tex:39–42, 58–59`): for every
$k > 0$ and $\epsilon > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{\theta_0 + k - \epsilon})$$
as $x \to \infty$, where $\theta_0 = \mathrm{zetaZeroSupRe}$. -/
theorem theorem1_part1_pos {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ (zetaZeroSupRe + k - ε)) := by
  by_cases hRH : RiemannHypothesis
  · rw [zetaZeroSupRe_eq_half_iff.mpr hRH]
    have hO : (fun x : ℝ ↦ x ^ (1 / 2 + k - ε)) =O[atTop]
        fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x := by
      refine (isLittleO_rpow_log_of_lt (by linarith : 1 / 2 + k - ε < k + 1 / 2) 0).isBigO.congr'
        ?_ EventuallyEq.rfl
      filter_upwards with x
      rw [Real.rpow_zero, mul_one]
    exact (theorem1_rh_pos hRH hk).of_isBigO hO
  · exact theorem1_non_rh_pos hRH hk hε

/-- **Unconditional first part of Theorem 1 for $-1 < k < 0$** (`main.tex:39–45, 58–59`): for
every $-1 < k < 0$ with $\theta_0 = \mathrm{zetaZeroSupRe} < 1$ and $\epsilon > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{(k+1)(\theta_0 - \epsilon)})$$
as $x \to \infty$. -/
theorem theorem1_part1_neg {k ε : ℝ} (hk0 : -1 < k) (hk1 : k < 0) (hθ : zetaZeroSupRe < 1)
    (hε : 0 < ε) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) * (zetaZeroSupRe - ε))) := by
  by_cases hRH : RiemannHypothesis
  · rw [zetaZeroSupRe_eq_half_iff.mpr hRH]
    have hO : (fun x : ℝ ↦ x ^ ((k + 1) * (1 / 2 - ε))) =O[atTop]
        fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x := by
      refine (isLittleO_rpow_log_of_lt
        (by nlinarith : (k + 1) * (1 / 2 - ε) < (k + 1) / 2) 0).isBigO.congr'
        ?_ EventuallyEq.rfl
      filter_upwards with x
      rw [Real.rpow_zero, mul_one]
    exact (theorem1_rh_neg hRH hk0 hk1).of_isBigO hO
  · exact theorem1_non_rh_neg hRH hk0 hk1 hθ hε

/-- **Unconditional first part of Theorem 1** (`main.tex:39–45, 58–59`): for $k > -1$ ($k \ne 0$)
and $\epsilon > 0$ (with $\theta_0 < 1$ when $-1 < k < 0$),
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \begin{cases}
  \Omega_{\pm}(x^{\theta_0 + k - \epsilon}) & \text{if } k > 0, \\
  \Omega_{\pm}(x^{(k+1)(\theta_0 - \epsilon)}) & \text{if } -1 < k < 0 \text{ and } \theta_0 < 1.
\end{cases}$$ -/
theorem theorem1_part1 {k ε : ℝ} (hk0 : -1 < k) (hk_ne : k ≠ 0) (hε : 0 < ε)
    (hθ : 0 < k ∨ zetaZeroSupRe < 1) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ if 0 < k then x ^ (zetaZeroSupRe + k - ε)
        else x ^ ((k + 1) * (zetaZeroSupRe - ε))) := by
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    exact theorem1_part1_pos hk hε
  · simp only [hk, ↓reduceIte]
    have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hk) hk_ne
    exact theorem1_part1_neg hk0 hk_neg (hθ.resolve_left hk) hε

end

end Papers.arxiv_2209_12845
