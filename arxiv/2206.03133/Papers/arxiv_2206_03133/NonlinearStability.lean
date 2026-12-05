module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots
public import Papers.arxiv_2206_03133.DecayEstimates
public import Papers.arxiv_2206_03133.KernelConvolution
public import Papers.arxiv_2206_03133.LaplaceInversion
public import Papers.arxiv_2206_03133.Linearization
public import Papers.arxiv_2206_03133.ModelReduction
public import Papers.arxiv_2206_03133.PositivityAndBounds

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Nonlinear Stability and Delay Kernel Decay

Formalization of Section 9 of Niko Sauer,
*"Epidemics: towards understanding undulation and decay"*, `arXiv:2206.03133v1`, under standard
Lean axioms. (Section 10 and the Section 9 modal bound counterexample live in
`Papers.arxiv_2206_03133.EpidemicExample`.)

## Main declarations

* `delayKernel_principal_and_remainder_bound`, `delayKernel_exp_decay`: modal decay estimate and
  exponential kernel bound `\eqref{est_k}`, `|\mathfrak{K}(t)| \le C \exp(-\mu t)` for `t \ge 0`.
* `shiftedLogisticRecoverySol`, `shiftedHistory`,
  `isNonHomLinearDelaySol_shiftedLogisticRecoverySol`, `shiftedLogisticRecoverySol_eq_add_conv`,
  `shiftedLogisticRecovery_abs_le`, `shiftedLogisticRecovery_forcing_bound`: variation-of-constants
  integral representation `\eqref{f0_plus-fv}` and uniform nonlinear forcing bound `\eqref{bound_F}`
  for the equilibrium-shifted dimensionless logistic-recovery solution `w(t) = f(t) - 1`.
* `nonlinear_stability_diff_eq`, `nonlinear_asymptotic_stability`: Cauchy-difference decomposition
  `\eqref{Diff}` and Theorem `\label{stability}` proving `f(t) - f_{[0]}(t) \to 0` (and hence
  `f(t) \to 0` in shifted coordinates, or `1 + f(t) \to 1`) whenever `\lim_{t \to \infty} v(t)`
  exists, `x_0 < 0`, and `c < \pi`.

## Source correspondence

* Section 9 (`\label{nonlinear}`, `\eqref{est_k}`, `\eqref{f0_plus-fv}`, `\eqref{bound_F}`,
  `\eqref{Diff}`, Theorem `\label{stability}`): `delayKernel_exp_decay`,
  `shiftedLogisticRecoverySol_eq_add_conv`, `shiftedLogisticRecovery_forcing_bound`,
  `nonlinear_stability_diff_eq`, `nonlinear_asymptotic_stability`.

## Formalization Notes

* In Section 9 (`undulation.tex`, lines 1220–1225), the unnumbered display bound
  `|\mathfrak{K}(t)| < 2(c|x_0|)^{-1}\exp\{-|x_0|(t+1)\} +`
  `2(Ec)^{-1}\zeta(t+1)\exp\{-\lambda(t+1)\}` (`t > 1`) omits the factor `m + 1`
  (`principalCutoff b c + 1`) and `E^{-1}` on the principal-part sum and can fail even when
  `m = 0` (`|x_0| > E^{-1}`); see `erratum_delayKernel_bound_counterexample` in
  `EpidemicExample.lean`. `delayKernel_principal_and_remainder_bound` proves the valid bound with
  prefactor `2 (m + 1) (E c)^{-1}`, from which `\eqref{est_k}` (`delayKernel_exp_decay`) follows
  unconditionally.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Exponential Decay of the Fundamental Delay Kernel (`\eqref{est_k}`) -/

private lemma auxParamE_lt_one {b c : ℝ} (hB : 1 < c * Real.exp b) : auxParamE b c < 1 := by
  have hB_pos : 0 < c * Real.exp b := lt_trans zero_lt_one hB
  have hprod_pos : 0 < (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1) := by positivity
  have hsq := auxParamE_sq hB
  have hpos := auxParamE_pos hB
  rw [auxParamE_apply] at hsq hpos ⊢
  calc Real.sqrt (1 - (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    _ = 1 := Real.sqrt_one

private lemma abs_delayKernelModeTerm_le_of_le_cutoff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0)
    {n : ℕ} {t : ℝ} (ht1 : 0 ≤ t + 1) :
    |delayKernelModeTerm b c n t| ≤
      2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c 0| * (t + 1)) := by
  have hx_neg : charRootRe b c n < 0 :=
    lt_of_le_of_lt ((charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)) hx₀
  have h_abs_n : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx_neg
  have h_abs_ge : |charRootRe b c 0| ≤ |charRootRe b c n| := by
    rw [abs_of_neg hx₀, h_abs_n]
    linarith [(charRootRe_strictAnti hb hc hB).antitone (Nat.zero_le n)]
  have hE_pos := auxParamE_pos hB
  have hE_lt : auxParamE b c ≤ 1 := (auxParamE_lt_one hB).le
  have hdenom_ge : c * auxParamE b c * Real.exp |charRootRe b c n| ≤
      ‖1 + (b : ℂ) + charRoot b c n‖ := by
    rcases le_or_gt 0 (charRootRe b c n + b) with hxb | hxb
    · have hd := norm_one_add_b_add_charRoot_gt_of_nonneg hb hc hB hx_neg.le hxb
      have hmul : c * auxParamE b c ≤ c * 1 := mul_le_mul_of_nonneg_left hE_lt hc.le
      calc c * auxParamE b c * Real.exp |charRootRe b c n|
          ≤ c * Real.exp |charRootRe b c n| := by
            nlinarith [Real.exp_pos |charRootRe b c n|]
        _ ≤ ‖1 + (b : ℂ) + charRoot b c n‖ := hd.le
    · exact (norm_one_add_b_add_charRoot_gt_of_neg hb hc hB hxb).le
  have hdiv_le : 2 / ‖1 + (b : ℂ) + charRoot b c n‖ ≤
      2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|) := by
    have h1 : 2 / ‖1 + (b : ℂ) + charRoot b c n‖ ≤
        2 / (c * auxParamE b c * Real.exp |charRootRe b c n|) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom_ge
    calc 2 / ‖1 + (b : ℂ) + charRoot b c n‖
        ≤ 2 / (c * auxParamE b c * Real.exp |charRootRe b c n|) := h1
      _ = 2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|) := by
          rw [Real.exp_neg]; field_simp [hc.ne', hE_pos.ne', (Real.exp_pos _).ne']
  have hexp_mul :
      Real.exp (-|charRootRe b c n|) * Real.exp (charRootRe b c n * t) =
        Real.exp (-|charRootRe b c n| * (t + 1)) := by
    rw [h_abs_n, neg_neg, ← Real.exp_add]; congr 1; ring
  rw [delayKernelModeTerm_eq_polar, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (by norm_num) (norm_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  calc (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) *
        |Real.cos (charRootIm b c n * t + Complex.arg (delayKernelModeCoeff b c n))|
      ≤ (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) := mul_one _
    _ ≤ (2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|)) *
          Real.exp (charRootRe b c n * t) := by gcongr
    _ = 2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n| * (t + 1)) := by
        rw [mul_assoc, hexp_mul]
    _ ≤ 2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c 0| * (t + 1)) := by gcongr

private lemma abs_delayKernelModeTerm_le_of_gt_cutoff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {n : ℕ} (hn : principalCutoff b c < n) {t : ℝ} (ht : 0 < t) :
    |delayKernelModeTerm b c n t| ≤
      2 * (auxParamE b c * c)⁻¹ * (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) := by
  have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hxb : charRootRe b c n + b < 0 := (charRootRe_add_lt_zero_iff hb hc hB n).mpr hn.le
  have hx_neg : charRootRe b c n < 0 := by linarith
  have h_abs_n : |charRootRe b c n| = -charRootRe b c n := abs_of_neg hx_neg
  have hE_pos := auxParamE_pos hB
  have hdenom := norm_one_add_b_add_charRoot_gt_of_neg hb hc hB hxb
  have hdiv_le : 2 / ‖1 + (b : ℂ) + charRoot b c n‖ ≤
      2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|) := by
    have h1 : 2 / ‖1 + (b : ℂ) + charRoot b c n‖ ≤
        2 / (c * auxParamE b c * Real.exp |charRootRe b c n|) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom.le
    calc 2 / ‖1 + (b : ℂ) + charRoot b c n‖
        ≤ 2 / (c * auxParamE b c * Real.exp |charRootRe b c n|) := h1
      _ = 2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|) := by
          rw [Real.exp_neg]; field_simp [hc.ne', hE_pos.ne', (Real.exp_pos _).ne']
  have hexp_mul :
      Real.exp (-|charRootRe b c n|) * Real.exp (charRootRe b c n * t) =
        Real.exp (-|charRootRe b c n| * (t + 1)) := by
    rw [h_abs_n, neg_neg, ← Real.exp_add]; congr 1; ring
  have hexp_pow :
      Real.exp (-|charRootRe b c n| * (t + 1)) <
        (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) := by
    have hlog := charRootRe_lt_log_of_pos hb hc hB hn1
    have hpi : (0 : ℝ) < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn1) Real.pi_pos
    have hexp1 : Real.exp (charRootRe b c n) < c / ((n : ℝ) * Real.pi) := by
      calc Real.exp (charRootRe b c n)
          < Real.exp (Real.log (c / ((n : ℝ) * Real.pi))) := Real.exp_strictMono hlog
        _ = c / ((n : ℝ) * Real.pi) := Real.exp_log (div_pos hc hpi)
    have hexp_p : (Real.exp (charRootRe b c n)) ^ (t + 1) <
        (c / ((n : ℝ) * Real.pi)) ^ (t + 1) :=
      Real.rpow_lt_rpow (Real.exp_pos _).le hexp1 (by linarith)
    have hlhs : Real.exp (-|charRootRe b c n| * (t + 1)) =
        (Real.exp (charRootRe b c n)) ^ (t + 1) := by
      rw [h_abs_n, neg_neg, ← Real.exp_mul]
    have hrhs : (c / ((n : ℝ) * Real.pi)) ^ (t + 1) =
        (c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1) := by
      rw [show c / ((n : ℝ) * Real.pi) = (c / Real.pi) * (1 / (n : ℝ)) by ring]
      exact Real.mul_rpow (div_pos hc Real.pi_pos).le (one_div_nonneg.mpr (Nat.cast_nonneg n))
    linarith
  rw [delayKernelModeTerm_eq_polar, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (by norm_num) (norm_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  calc (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) *
        |Real.cos (charRootIm b c n * t + Complex.arg (delayKernelModeCoeff b c n))|
      ≤ (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) := mul_one _
    _ ≤ (2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n|)) *
          Real.exp (charRootRe b c n * t) := by gcongr
    _ = 2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c n| * (t + 1)) := by
        rw [mul_assoc, hexp_mul]
    _ ≤ 2 * (auxParamE b c * c)⁻¹ * ((c / Real.pi) ^ (t + 1) * (1 / (n : ℝ)) ^ (t + 1)) := by
        gcongr
    _ = _ := by ring

private lemma riemannZeta_ofReal_re_eq_tsum {p : ℝ} (hp : 1 < p) :
    (riemannZeta (p : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hp)]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (p : ℂ)) = ((1 / (n : ℝ) ^ p : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | _
    · simp [(by linarith : p ≠ 0)]
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr (Real.summable_one_div_nat_rpow.mpr hp))]
  exact tsum_congr fun n ↦ Complex.ofReal_re _

private lemma tsum_tail_delayKernelModeTerm_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (m : ℕ) (hm : principalCutoff b c ≤ m) {t : ℝ} (ht : 1 < t) :
    |∑' k : ℕ, delayKernelModeTerm b c (m + 1 + k) t| ≤
      2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
        (c / Real.pi) ^ (t + 1) := by
  have hE_pos := auxParamE_pos hB
  have hcp_pos : 0 < c / Real.pi := div_pos hc Real.pi_pos
  have ht_pos : 0 < t := by linarith
  set A := 2 * (auxParamE b c * c)⁻¹ * (c / Real.pi) ^ (t + 1)
  have hA_pos : 0 < A := by positivity
  have hinj : Function.Injective (fun k : ℕ ↦ m + 1 + k) := fun _ _ h ↦ Nat.add_left_cancel h
  have hsum_shift : Summable (fun k : ℕ ↦ delayKernelModeTerm b c (m + 1 + k) t) :=
    (summable_delayKernelModeTerm hb hc hB ht_pos).comp_injective hinj
  have hzeta_eq :
      (riemannZeta ((t + 1 : ℝ) : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ (t + 1) :=
    riemannZeta_ofReal_re_eq_tsum (by linarith)
  have hpow_sum : Summable (fun k : ℕ ↦ (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1)) := by
    refine ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < t + 1)).comp_injective
      hinj).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [one_div, ← Real.inv_rpow (Nat.cast_nonneg _), ← one_div]
  have hdom_shift :
      Summable (fun k : ℕ ↦ A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1)) :=
    hpow_sum.mul_left A
  have hterm_le : ∀ k : ℕ,
      ‖delayKernelModeTerm b c (m + 1 + k) t‖ ≤
        A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1) := by
    intro k
    rw [Real.norm_eq_abs]
    have hlt : principalCutoff b c < m + 1 + k :=
      hm.trans_lt ((Nat.lt_succ_self m).trans_le (Nat.le_add_right _ k))
    exact (abs_delayKernelModeTerm_le_of_gt_cutoff hb hc hB hlt ht_pos).trans_eq (by ring)
  have htsum_tail_le :
      (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1)) ≤
        (riemannZeta ((t + 1 : ℝ) : ℂ)).re := by
    rw [hzeta_eq]
    have hs1 := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < t + 1)
    have hsplit := hs1.sum_add_tsum_nat_add (m + 1)
    have hnonneg :
        0 ≤ ∑ n ∈ Finset.range (m + 1), 1 / (n : ℝ) ^ (t + 1) :=
      Finset.sum_nonneg fun n _ ↦ by positivity
    have hshift_eq :
        (∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1)) =
          ∑' k : ℕ, 1 / ((k + (m + 1) : ℕ) : ℝ) ^ (t + 1) :=
      tsum_congr fun k ↦ by
        rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), ← one_div, Nat.add_comm k (m + 1)]
    rw [hshift_eq]
    linarith
  calc |∑' k : ℕ, delayKernelModeTerm b c (m + 1 + k) t|
      = ‖∑' k : ℕ, delayKernelModeTerm b c (m + 1 + k) t‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖delayKernelModeTerm b c (m + 1 + k) t‖ :=
          norm_tsum_le_tsum_norm hsum_shift.norm
    _ ≤ ∑' k : ℕ, A * (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1) :=
          hsum_shift.norm.tsum_le_tsum hterm_le hdom_shift
    _ = A * ∑' k : ℕ, (1 / ((m + 1 + k : ℕ) : ℝ)) ^ (t + 1) := tsum_mul_left
    _ ≤ A * (riemannZeta ((t + 1 : ℝ) : ℂ)).re :=
          mul_le_mul_of_nonneg_left htsum_tail_le hA_pos.le
    _ = 2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
          (c / Real.pi) ^ (t + 1) := by dsimp only [A]; ring

private lemma delayKernel_tail_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {t : ℝ} (ht : 1 < t) :
    |∑' k : ℕ, delayKernelModeTerm b c (principalCutoff b c + 1 + k) t| ≤
      2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
        (c / Real.pi) ^ (t + 1) :=
  tsum_tail_delayKernelModeTerm_le hb hc hB (principalCutoff b c) le_rfl ht

/-- **Modal principal-plus-remainder bound for the fundamental delay kernel (`§9`):**
For `b > 0`, `c > 0`, `c * exp b > 1`, `x_0 < 0`, and `t > 1`, letting `m = principalCutoff b c`
and `\lambda = \ln(\pi / c)`:
`|\mathfrak{K}(t)| \le 2 (m + 1) (E c)^{-1} \exp(-|x_0|(t + 1)) +`
`2 (E c)^{-1} \zeta(t + 1) \exp(-\lambda(t + 1))`. -/
theorem delayKernel_principal_and_remainder_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0) {t : ℝ} (ht : 1 < t) :
    |delayKernel b c t| ≤
      2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
          Real.exp (-|charRootRe b c 0| * (t + 1)) +
        2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
          Real.exp (-Real.log (Real.pi / c) * (t + 1)) := by
  have ht_pos : 0 < t := by linarith
  have hcp_pos : 0 < c / Real.pi := div_pos hc Real.pi_pos
  have hpow_eq : (c / Real.pi) ^ (t + 1) = Real.exp (-Real.log (Real.pi / c) * (t + 1)) := by
    rw [Real.rpow_def_of_pos hcp_pos, show c / Real.pi = (Real.pi / c)⁻¹ by rw [inv_div],
      Real.log_inv, neg_mul]
  have hsplit :=
    (summable_delayKernelModeTerm hb hc hB ht_pos).sum_add_tsum_nat_add (principalCutoff b c + 1)
  simp_rw [Nat.add_comm _ (principalCutoff b c + 1)] at hsplit
  rw [tsum_delayKernelModeTerm hb hc hB ht_pos, ← hsplit]
  have hpr_le :
      |∑ n ∈ Finset.range (principalCutoff b c + 1), delayKernelModeTerm b c n t| ≤
        2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
          Real.exp (-|charRootRe b c 0| * (t + 1)) := by
    calc |∑ n ∈ Finset.range (principalCutoff b c + 1), delayKernelModeTerm b c n t|
        ≤ ∑ n ∈ Finset.range (principalCutoff b c + 1), |delayKernelModeTerm b c n t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range (principalCutoff b c + 1),
            2 * (auxParamE b c * c)⁻¹ * Real.exp (-|charRootRe b c 0| * (t + 1)) :=
            Finset.sum_le_sum fun n _ ↦
              abs_delayKernelModeTerm_le_of_le_cutoff hb hc hB hx₀ (by linarith)
      _ = 2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
            Real.exp (-|charRootRe b c 0| * (t + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrm_le :
      |∑' k : ℕ, delayKernelModeTerm b c (principalCutoff b c + 1 + k) t| ≤
        2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
          Real.exp (-Real.log (Real.pi / c) * (t + 1)) := by
    rw [← hpow_eq]
    exact delayKernel_tail_le hb hc hB ht
  calc |(∑ n ∈ Finset.range (principalCutoff b c + 1), delayKernelModeTerm b c n t) +
          ∑' k : ℕ, delayKernelModeTerm b c (principalCutoff b c + 1 + k) t|
      ≤ |∑ n ∈ Finset.range (principalCutoff b c + 1), delayKernelModeTerm b c n t| +
          |∑' k : ℕ, delayKernelModeTerm b c (principalCutoff b c + 1 + k) t| := abs_add_le _ _
    _ ≤ _ := add_le_add hpr_le hrm_le

private lemma zeta_ofReal_re_antitone {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (riemannZeta (q : ℂ)).re ≤ (riemannZeta (p : ℂ)).re := by
  rw [riemannZeta_ofReal_re_eq_tsum hp, riemannZeta_ofReal_re_eq_tsum (lt_of_lt_of_le hp hpq)]
  refine (Real.summable_one_div_nat_rpow.mpr (lt_of_lt_of_le hp hpq)).tsum_le_tsum
    (fun n ↦ ?_) (Real.summable_one_div_nat_rpow.mpr hp)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(by linarith : p ≠ 0), (by linarith : q ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hn1 hpq)

/-- **Exponential kernel decay bound (`\eqref{est_k}`):**
When `b > 0`, `c > 0`, `c * exp b > 1`, `x_0 < 0`, and `c < \pi`, there exist positive constants
`C > 0` and `\mu > 0` such that `|\mathfrak{K}(t)| \le C \exp(-\mu t)` for all `t \ge 0`. -/
theorem delayKernel_exp_decay {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hx₀ : charRootRe b c 0 < 0) (hcpi : c < Real.pi) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ t ≥ 0, |delayKernel b c t| ≤ C * Real.exp (-μ * t) := by
  set x₀ := charRootRe b c 0
  set μ := min |x₀| (Real.log (Real.pi / c))
  have hμ_pos : 0 < μ := lt_min (abs_pos.mpr hx₀.ne) (Real.log_pos ((one_lt_div hc).mpr hcpi))
  have hE_pos := auxParamE_pos hB
  set Z2 := (riemannZeta ((2 : ℝ) : ℂ)).re
  have hZ2_nn : 0 ≤ Z2 := by
    dsimp only [Z2]
    rw [riemannZeta_ofReal_re_eq_tsum (by norm_num : (1 : ℝ) < 2)]
    exact tsum_nonneg fun n ↦ by positivity
  set C_tail := 2 * (auxParamE b c * c)⁻¹ *
    (((principalCutoff b c + 1 : ℕ) : ℝ) + Z2)
  set C := max (Real.exp μ) C_tail + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (le_trans (Real.exp_pos μ).le (le_max_left _ _)) zero_lt_one
  refine ⟨C, μ, hC_pos, hμ_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [delayKernel_of_mem_Icc b c ⟨ht, ht1⟩, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : 1 ≤ Real.exp μ * Real.exp (-μ * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc Real.exp (-b * t) ≤ Real.exp μ * Real.exp (-μ * t) := hexp1.trans hexp2
      _ ≤ C * Real.exp (-μ * t) := by
          gcongr; exact (le_max_left _ _).trans (by linarith)
  · have hbd := delayKernel_principal_and_remainder_bound hb hc hB hx₀ ht1
    have hμ_x₀ : μ ≤ |x₀| := min_le_left _ _
    have hμ_lam : μ ≤ Real.log (Real.pi / c) := min_le_right _ _
    have hexp_x₀ : Real.exp (-|x₀| * (t + 1)) ≤ Real.exp (-μ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x₀])
    have hexp_lam : Real.exp (-Real.log (Real.pi / c) * (t + 1)) ≤ Real.exp (-μ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hZ_le : (riemannZeta ((t + 1 : ℝ) : ℂ)).re ≤ Z2 :=
      zeta_ofReal_re_antitone (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hZ_nn : 0 ≤ (riemannZeta ((t + 1 : ℝ) : ℂ)).re := by
      rw [riemannZeta_ofReal_re_eq_tsum (by linarith)]
      exact tsum_nonneg fun n ↦ by positivity
    have h1 :
        2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
            Real.exp (-|x₀| * (t + 1)) ≤
          2 * (auxParamE b c * c)⁻¹ * ((principalCutoff b c + 1 : ℕ) : ℝ) *
            Real.exp (-μ * t) := by
      calc 2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
              Real.exp (-|x₀| * (t + 1))
          ≤ 2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
              Real.exp (-μ * t) := by gcongr
        _ = _ := by ring
    have h2 :
        2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
            Real.exp (-Real.log (Real.pi / c) * (t + 1)) ≤
          2 * (auxParamE b c * c)⁻¹ * Z2 * Real.exp (-μ * t) := by
      gcongr
    have hsum_le :
        2 * ((principalCutoff b c + 1 : ℕ) : ℝ) * (auxParamE b c * c)⁻¹ *
            Real.exp (-|x₀| * (t + 1)) +
          2 * (auxParamE b c * c)⁻¹ * (riemannZeta ((t + 1 : ℝ) : ℂ)).re *
            Real.exp (-Real.log (Real.pi / c) * (t + 1)) ≤
          C_tail * Real.exp (-μ * t) := by
      calc _ ≤ 2 * (auxParamE b c * c)⁻¹ * ((principalCutoff b c + 1 : ℕ) : ℝ) *
              Real.exp (-μ * t) +
            2 * (auxParamE b c * c)⁻¹ * Z2 * Real.exp (-μ * t) := add_le_add h1 h2
        _ = C_tail * Real.exp (-μ * t) := by dsimp only [C_tail]; ring
    calc |delayKernel b c t|
        ≤ _ := hbd
      _ ≤ C_tail * Real.exp (-μ * t) := hsum_le
      _ ≤ C * Real.exp (-μ * t) := by
          gcongr; exact (le_max_right _ _).trans (by linarith)

/-! ### Equilibrium-Shifted Nonlinear Representation (`\eqref{f0_plus-fv}`, `\eqref{bound_F}`) -/

/-- Equilibrium-shifted dimensionless solution `w(t) = f(t) - 1` of `\eqref{expr1}` with shifted
initial history `φ` (so the unshifted initial history is `t ↦ 1 + φ t`). -/
@[expose] def shiftedLogisticRecoverySol
    (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  logisticRecoverySol βtilde βstar γstar (fun s ↦ 1 + φ s) t - 1

/-- Definitional unfolding of `shiftedLogisticRecoverySol`. -/
theorem shiftedLogisticRecoverySol_def
    (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) :
    shiftedLogisticRecoverySol βtilde βstar γstar φ =
      fun t ↦ logisticRecoverySol βtilde βstar γstar (fun s ↦ 1 + φ s) t - 1 := rfl

/-- Pointwise evaluation of `shiftedLogisticRecoverySol`. -/
@[simp, grind =] theorem shiftedLogisticRecoverySol_apply
    (βtilde βstar γstar : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    shiftedLogisticRecoverySol βtilde βstar γstar φ t =
      logisticRecoverySol βtilde βstar γstar (fun s ↦ 1 + φ s) t - 1 := rfl

/-- The equilibrium-shifted solution `w(t) = f(t) - 1` solves the split non-homogeneous delay
equation `\eqref{split}` with quadratic forcing `v(t) = F(w(t), w(t - 1))`. -/
theorem isNonHomLinearDelaySol_shiftedLogisticRecoverySol
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hsum : βstar + γstar = 1)
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t) :
    let b := βtilde * βstar
    let c := βtilde * γstar
    let w := shiftedLogisticRecoverySol βtilde βstar γstar φ
    let v : ℝ → ℝ := fun t ↦ nonlinearForcing b c (w t) (w (t - 1))
    IsNonHomLinearDelaySol b c φ v w := by
  intro b c w v
  let Φ₀ : ℝ → ℝ := fun s ↦ 1 + φ s
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc (-1 : ℝ) 0) := continuousOn_const.add hφ_cont
  have hΦ₀_pos : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < Φ₀ t := fun t ht ↦ by
    dsimp only [Φ₀]; linarith [hφ_gt t ht]
  have hf_cont : ContinuousOn (logisticRecoverySol βtilde βstar γstar Φ₀) (Ici (-1 : ℝ)) :=
    logisticRecoverySol_continuousOn hβt hβs hΦ₀_cont hΦ₀_pos
  refine ⟨hf_cont.sub continuousOn_const, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [w]
    rw [shiftedLogisticRecoverySol_apply, logisticRecoverySol_eqOn_Icc ht]
    ring
  · have hfd := logisticRecoverySol_hasDerivAt (γstar := γstar) hβt hβs hΦ₀_cont hΦ₀_pos ht
    have hshift := shifted_logisticRecovery_hasDerivAt hsum hfd
    refine hshift.congr_deriv ?_
    dsimp only [v, w, b, c]
    rw [nonlinearForcing_apply, shiftedLogisticRecoverySol_apply,
      shiftedLogisticRecoverySol_apply]
    ring

/-- **Variation-of-constants representation for shifted solutions (`\eqref{f0_plus-fv}`):**
For `t ≥ 0`, `w(t) = f_{[0]}(t) + \int_0^t \mathfrak{K}(t') v(t - t')\,dt'` where
`w(t) = f(t) - 1`, `f_{[0]}` solves the linearized homogeneous problem with initial history `φ`,
and `v(t) = F(w(t), w(t - 1))`. -/
theorem shiftedLogisticRecoverySol_eq_add_conv
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hsum : βstar + γstar = 1)
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t)
    {t : ℝ} (ht : 0 ≤ t) :
    let b := βtilde * βstar
    let c := βtilde * γstar
    let w := shiftedLogisticRecoverySol βtilde βstar γstar φ
    let v : ℝ → ℝ := fun s ↦ nonlinearForcing b c (w s) (w (s - 1))
    w t = linearDelaySol b c φ (fun _ ↦ 0) t +
      ∫ t' in (0 : ℝ)..t, delayKernel b c t' * v (t - t') := by
  intro b c w v
  have hsol := isNonHomLinearDelaySol_shiftedLogisticRecoverySol hβt hβs hsum hφ_cont hφ_gt
  have hv_cont : ContinuousOn v (Ici 0) := by
    have hw_cont : ContinuousOn w (Ici (-1 : ℝ)) := hsol.1
    have hw_shift : ContinuousOn (fun s ↦ w (s - 1)) (Ici 0) :=
      hw_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ by change -1 ≤ s - 1; linarith [show (0 : ℝ) ≤ s from hs]
    dsimp only [v]
    simp only [nonlinearForcing_def]
    exact hw_cont.mono (Ici_subset_Ici.mpr (by norm_num)) |>.neg.mul
      ((continuousOn_const.mul (hw_cont.mono (Ici_subset_Ici.mpr (by norm_num)))).add
        (continuousOn_const.mul hw_shift))
  exact nonHomLinearDelay_eq_add_conv hφ_cont hv_cont hsol ht

/-- Global uniform bound on the shifted solution `|w(t)| ≤ M_w` for all `t ≥ -1`, combining
initial-history continuity with Theorem `\label{Upper-bd}`(a). -/
theorem shiftedLogisticRecovery_abs_le
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar)
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t) :
    let M_w := max (initSupNorm φ) (max (max (1 + φ 0) βstar⁻¹ - 1) 1)
    0 < M_w ∧ ∀ t ≥ -1, |shiftedLogisticRecoverySol βtilde βstar γstar φ t| ≤ M_w := by
  intro M_w
  let Φ₀ : ℝ → ℝ := fun s ↦ 1 + φ s
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc (-1 : ℝ) 0) := continuousOn_const.add hφ_cont
  have hΦ₀_pos : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < Φ₀ t := fun t ht ↦ by
    dsimp only [Φ₀]; linarith [hφ_gt t ht]
  have hf_cont : ContinuousOn (logisticRecoverySol βtilde βstar γstar Φ₀) (Ici (-1 : ℝ)) :=
    logisticRecoverySol_continuousOn hβt hβs hΦ₀_cont hΦ₀_pos
  have hf_pos : ∀ t ≥ -1, 0 < logisticRecoverySol βtilde βstar γstar Φ₀ t :=
    fun t ht ↦ logisticRecoverySol_pos hβt hβs hΦ₀_cont hΦ₀_pos ht
  have hMw_ge : 1 ≤ M_w := by
    dsimp only [M_w]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨lt_of_lt_of_le zero_lt_one hMw_ge, fun t ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [shiftedLogisticRecoverySol_apply, logisticRecoverySol_eqOn_Icc ⟨ht, ht0⟩]
    have heq : Φ₀ t - 1 = φ t := by dsimp only [Φ₀]; ring
    rw [heq]
    exact (abs_le_initSupNorm hφ_cont ⟨ht, ht0⟩).trans (le_max_left _ _)
  · have hlt := logisticRecovery_lt_max hβt hβs hγs hΦ₀_pos hf_cont
      (fun s hs ↦ logisticRecoverySol_eqOn_Icc hs)
      (fun s hs ↦ logisticRecoverySol_hasDerivAt hβt hβs hΦ₀_cont hΦ₀_pos hs) ht0
    have hpos := hf_pos t (by linarith)
    rw [shiftedLogisticRecoverySol_apply, abs_le]
    refine ⟨?_, ?_⟩
    · linarith
    · have h1 : Φ₀ 0 = 1 + φ 0 := rfl
      rw [h1] at hlt
      have h2 : max (1 + φ 0) βstar⁻¹ - 1 ≤ M_w := by
        dsimp only [M_w]
        exact (le_max_left _ _).trans (le_max_right _ _)
      linarith

/-- **Uniform quadratic bound on the nonlinear forcing (`\eqref{bound_F}`):**
For all `t ≥ 0`, `|v(t)| ≤ \tilde{\beta} M_w |w(t)| ≤ \tilde{\beta} M_w ^ 2`. -/
theorem shiftedLogisticRecovery_forcing_bound
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar) (hsum : βstar + γstar = 1)
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t) :
    let b := βtilde * βstar
    let c := βtilde * γstar
    let w := shiftedLogisticRecoverySol βtilde βstar γstar φ
    let v : ℝ → ℝ := fun t ↦ nonlinearForcing b c (w t) (w (t - 1))
    let M_w := max (initSupNorm φ) (max (max (1 + φ 0) βstar⁻¹ - 1) 1)
    ∀ t ≥ 0, |v t| ≤ βtilde * M_w * |w t| ∧ |v t| ≤ βtilde * M_w ^ 2 := by
  intro b c w v M_w t ht
  obtain ⟨_, hw_bd⟩ := shiftedLogisticRecovery_abs_le hβt hβs hγs hφ_cont hφ_gt
  have hbc : b + c = βtilde := by
    dsimp only [b, c]; linear_combination βtilde * hsum
  exact nonlinearForcing_bound (by positivity) (by positivity) hbc
    (hw_bd t (by linarith)) (hw_bd (t - 1) (by linarith))

/-! ### Cauchy Difference Identity and Theorem `\label{stability}` -/

/-- **Cauchy-difference integral decomposition (`\eqref{Diff}`):**
For any continuous forcing `v` on `[0, ∞)` and `r, t ≥ 0`,
`f_{[v]}(r + t) - f_{[v]}(r) = \int_r^{r+t} \mathfrak{K}(t') v(r + t - t')\,dt' +`
`\int_0^r \mathfrak{K}(t')[v(r + t - t') - v(r - t')]\,dt'`. -/
theorem nonlinear_stability_diff_eq
    (b c : ℝ) {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0)) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    delayConvSol b c v (r + t) - delayConvSol b c v r =
      (∫ t' in r..(r + t), delayKernel b c t' * v (r + t - t')) +
        ∫ t' in (0 : ℝ)..r, delayKernel b c t' * (v (r + t - t') - v (r - t')) := by
  have hk_cont : ContinuousOn (delayKernel b c) (Ici 0) := delayKernel_continuousOn b c
  rw [delayConvSol_eq_delayConv b c v (by linarith), delayConvSol_eq_delayConv b c v hr,
    delayConv_eq_rev, delayConv_eq_rev]
  have hint1 :
      IntervalIntegrable (fun t' ↦ delayKernel b c t' * v (r + t - t')) volume 0 r := by
    refine ((hk_cont.mono Icc_subset_Ici_self).mul
      (hv.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
        change 0 ≤ r + t - u; linarith [hu.2])).intervalIntegrable_of_Icc hr
  have hint2 :
      IntervalIntegrable (fun t' ↦ delayKernel b c t' * v (r + t - t')) volume r (r + t) := by
    refine ((hk_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))).mul
      (hv.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
        change 0 ≤ r + t - u; linarith [hu.2])).intervalIntegrable_of_Icc (by linarith)
  have hint3 :
      IntervalIntegrable (fun t' ↦ delayKernel b c t' * v (r - t')) volume 0 r := by
    refine ((hk_cont.mono Icc_subset_Ici_self).mul
      (hv.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
        change 0 ≤ r - u; linarith [hu.2])).intervalIntegrable_of_Icc hr
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [← hadj, add_sub_right_comm, add_comm]
  congr 1
  rw [← intervalIntegral.integral_sub hint1 hint3]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

private lemma integral_exp_neg_mul_le {C μ a b : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (_hab : a ≤ b) :
    (∫ u in a..b, C * Real.exp (-μ * u)) ≤ (C / μ) * Real.exp (-μ * a) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(C / μ) * Real.exp (-μ * s)) (C * Real.exp (-μ * u)) u := by
    intro u _
    have hd := ((hasDerivAt_id u).const_mul (-μ)).exp.const_mul (-(C / μ))
    refine hd.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp [hμ.ne']
  have hcont : Continuous (fun s : ℝ ↦ C * Real.exp (-μ * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  have hexp_pos : 0 < Real.exp (-μ * b) := Real.exp_pos _
  have hnonneg : 0 ≤ (C / μ) * Real.exp (-μ * b) := by positivity
  linarith

/-- **Theorem `\label{stability}` (asymptotic stability of the nonlinear delay equation):**
Assume `\tilde{\beta} > 0`, `\beta^* > 0`, `\gamma^* > 0` with `\beta^* + \gamma^* = 1`,
`B = c \exp(b) > 1`, `x_0 < 0`, `c < \pi`, and initial history `\phi` continuous on `[-1, 0]` with
`1 + \phi(t) > 0` on `[-1, 0]`. If `\lim_{t \to \infty} v(t)` exists for the nonlinear forcing
`v(t) = F(w(t), w(t - 1))` of `w(t) = f(t) - 1`, then:
1. `w(t) - f_{[0]}(t) \to 0` as `t \to \infty`,
2. `w(t) \to 0` as `t \to \infty`, and
3. the unshifted solution `f(t) = 1 + w(t)` converges to `1` as `t \to \infty`. -/
theorem nonlinear_asymptotic_stability
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar) (hγs : 0 < γstar) (hsum : βstar + γstar = 1)
    (hB : 1 < (βtilde * γstar) * Real.exp (βtilde * βstar))
    (hx₀ : charRootRe (βtilde * βstar) (βtilde * γstar) 0 < 0)
    (hcpi : βtilde * γstar < Real.pi)
    (hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0))
    (hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t)
    (hv_lim : ∃ L : ℝ, Tendsto
      (fun t ↦ nonlinearForcing (βtilde * βstar) (βtilde * γstar)
        (shiftedLogisticRecoverySol βtilde βstar γstar φ t)
        (shiftedLogisticRecoverySol βtilde βstar γstar φ (t - 1))) atTop (𝓝 L)) :
    Tendsto
      (fun t ↦ shiftedLogisticRecoverySol βtilde βstar γstar φ t -
        linearDelaySol (βtilde * βstar) (βtilde * γstar) φ (fun _ ↦ 0) t) atTop (𝓝 0) ∧
      Tendsto (shiftedLogisticRecoverySol βtilde βstar γstar φ) atTop (𝓝 0) ∧
      Tendsto (logisticRecoverySol βtilde βstar γstar (fun t ↦ 1 + φ t)) atTop (𝓝 1) := by
  set b := βtilde * βstar
  set c := βtilde * γstar
  have hb_pos : 0 < b := mul_pos hβt hβs
  have hc_pos : 0 < c := mul_pos hβt hγs
  set w := shiftedLogisticRecoverySol βtilde βstar γstar φ
  set v : ℝ → ℝ := fun t ↦ nonlinearForcing b c (w t) (w (t - 1))
  set w₀ : ℝ → ℝ := linearDelaySol b c φ (fun _ ↦ 0)
  have hsol := isNonHomLinearDelaySol_shiftedLogisticRecoverySol hβt hβs hsum hφ_cont hφ_gt
  have hv_cont : ContinuousOn v (Ici 0) := by
    have hw_cont : ContinuousOn w (Ici (-1 : ℝ)) := hsol.1
    have hw_shift : ContinuousOn (fun s ↦ w (s - 1)) (Ici 0) :=
      hw_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ by change -1 ≤ s - 1; linarith [show (0 : ℝ) ≤ s from hs]
    dsimp only [v]
    simp only [nonlinearForcing_def]
    exact hw_cont.mono (Ici_subset_Ici.mpr (by norm_num)) |>.neg.mul
      ((continuousOn_const.mul (hw_cont.mono (Ici_subset_Ici.mpr (by norm_num)))).add
        (continuousOn_const.mul hw_shift))
  obtain ⟨C_K, μ, hCK_pos, hμ_pos, hK_bd⟩ := delayKernel_exp_decay hb_pos hc_pos hB hx₀ hcpi
  set M_w := max (initSupNorm φ) (max (max (1 + φ 0) βstar⁻¹ - 1) 1)
  have hMw_pos : 0 < M_w :=
    (shiftedLogisticRecovery_abs_le hβt hβs hγs hφ_cont hφ_gt).1
  set V_max := βtilde * M_w ^ 2
  have hV_pos : 0 < V_max := by positivity
  have hv_bd : ∀ t ≥ 0, |v t| ≤ V_max :=
    fun t ht ↦ (shiftedLogisticRecovery_forcing_bound hβt hβs hγs hsum hφ_cont hφ_gt t ht).2
  obtain ⟨L_v, hLv⟩ := hv_lim
  let fv : ℝ → ℝ := delayConvSol b c v
  have hk_cont : ContinuousOn (delayKernel b c) (Ici 0) := delayKernel_continuousOn b c
  have hfv_cauchy : Cauchy (map fv atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    set ε₁ := ε / 8
    have hε₁_pos : 0 < ε₁ := by positivity
    set δ := ε₁ / (C_K / μ + 1)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨T_v1, hTv1⟩ := eventually_atTop.mp
      ((tendsto_order.1 hLv).1 (L_v - δ / 2) (by linarith))
    obtain ⟨T_v2, hTv2⟩ := eventually_atTop.mp
      ((tendsto_order.1 hLv).2 (L_v + δ / 2) (by linarith))
    set T_v := max T_v1 T_v2
    have hTv : ∀ s ≥ T_v, |v s - L_v| < δ / 2 := fun s hs ↦
      abs_lt.mpr ⟨by linarith [hTv1 s (le_trans (le_max_left _ _) hs)],
        by linarith [hTv2 s (le_trans (le_max_right _ _) hs)]⟩
    have hlim_exp : Tendsto (fun s : ℝ ↦ (V_max * C_K / μ) * Real.exp (-μ * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos))).const_mul (V_max * C_K / μ)
    obtain ⟨T_e1, hTe1⟩ := eventually_atTop.mp ((tendsto_order.1 hlim_exp).2 ε₁ hε₁_pos)
    have hlim_half :
        Tendsto (fun s : ℝ ↦ (V_max * C_K / μ) * Real.exp (-μ * (1 / 2 * s))) atTop (𝓝 0) :=
      hlim_exp.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨T_e2, hTe2⟩ := eventually_atTop.mp
      ((tendsto_order.1 hlim_half).2 (ε₁ / 2) (by positivity))
    set R := max (max (2 * max T_v 0 + 1) (max T_e1 0)) (max T_e2 0)
    have hR_nn : 0 ≤ R := le_trans (le_max_right T_e2 0) (le_max_right _ _)
    refine ⟨fv '' Ici R, image_mem_map (mem_atTop R), ?_⟩
    rintro _ ⟨x, hxR, rfl⟩ _ ⟨y, hyR, rfl⟩
    have hstep : ∀ {r t : ℝ}, R ≤ r → 0 ≤ t → |fv (r + t) - fv r| < ε / 2 := by
      intro r t hr ht
      have hr_nn : 0 ≤ r := le_trans hR_nn hr
      have hdiff := nonlinear_stability_diff_eq b c hv_cont hr_nn ht
      have h1_int :
          |∫ t' in r..(r + t), delayKernel b c t' * v (r + t - t')| ≤
            (V_max * C_K / μ) * Real.exp (-μ * r) := by
        have hint_a :
            IntervalIntegrable (fun t' ↦ delayKernel b c t' * v (r + t - t')) volume r (r + t) := by
          refine ((hk_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_nn))).mul
            (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r + t - u; linarith [hu.2])).intervalIntegrable_of_Icc (by linarith)
        have hint_b :
            IntervalIntegrable (fun t' ↦ (V_max * C_K) * Real.exp (-μ * t')) volume r (r + t) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hmono :
            (∫ t' in r..(r + t), |delayKernel b c t' * v (r + t - t')|) ≤
              ∫ t' in r..(r + t), (V_max * C_K) * Real.exp (-μ * t') := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_a.abs hint_b fun u hu ↦ ?_
          rw [abs_mul]
          calc |delayKernel b c u| * |v (r + t - u)|
              ≤ (C_K * Real.exp (-μ * u)) * V_max :=
                mul_le_mul (hK_bd u (le_trans hr_nn hu.1)) (hv_bd _ (by linarith [hu.2]))
                  (abs_nonneg _) (by positivity)
            _ = (V_max * C_K) * Real.exp (-μ * u) := by ring
        calc |∫ t' in r..(r + t), delayKernel b c t' * v (r + t - t')|
            ≤ ∫ t' in r..(r + t), |delayKernel b c t' * v (r + t - t')| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ ≤ ∫ t' in r..(r + t), (V_max * C_K) * Real.exp (-μ * t') := hmono
          _ ≤ (V_max * C_K / μ) * Real.exp (-μ * r) :=
              integral_exp_neg_mul_le (by positivity) hμ_pos (by linarith)
      have h1_lt : |∫ t' in r..(r + t), delayKernel b c t' * v (r + t - t')| < ε₁ := by
        refine lt_of_le_of_lt h1_int ?_
        have hTe1_le : T_e1 ≤ r :=
          le_trans ((le_max_left T_e1 0).trans (le_max_right _ _)) (le_trans (le_max_left _ _) hr)
        exact hTe1 r hTe1_le
      have hsplit2 :
          (∫ t' in (0 : ℝ)..r, delayKernel b c t' * (v (r + t - t') - v (r - t'))) =
            (∫ t' in (0 : ℝ)..(r / 2), delayKernel b c t' * (v (r + t - t') - v (r - t'))) +
              ∫ t' in (r / 2)..r, delayKernel b c t' * (v (r + t - t') - v (r - t')) := by
        have hcont_all :
            ContinuousOn
              (fun t' ↦ delayKernel b c t' * (v (r + t - t') - v (r - t'))) (Icc 0 r) := by
          refine (hk_cont.mono Icc_subset_Ici_self).mul ?_
          exact (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r + t - u; linarith [hu.2]).sub
            (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r - u; linarith [hu.2])
        have hi1 :
            IntervalIntegrable
              (fun t' ↦ delayKernel b c t' * (v (r + t - t') - v (r - t'))) volume 0 (r / 2) :=
          (hcont_all.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
            (by linarith)
        have hi2 :
            IntervalIntegrable
              (fun t' ↦ delayKernel b c t' * (v (r + t - t') - v (r - t'))) volume (r / 2) r :=
          (hcont_all.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
            (by linarith)
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have h2a_lt :
          |∫ t' in (0 : ℝ)..(r / 2), delayKernel b c t' * (v (r + t - t') - v (r - t'))| < ε₁ := by
        have hr_half_Tv : T_v ≤ r / 2 := by
          have h1 : 2 * max T_v 0 + 1 ≤ R :=
            (le_max_left _ _).trans (le_max_left _ _)
          linarith [le_max_left T_v 0]
        have hint_a :
            IntervalIntegrable (fun t' ↦ delayKernel b c t' * (v (r + t - t') - v (r - t')))
              volume 0 (r / 2) := by
          refine ((hk_cont.mono Icc_subset_Ici_self).mul ?_).intervalIntegrable_of_Icc (by linarith)
          exact (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r + t - u; linarith [hu.2]).sub
            (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r - u; linarith [hu.2])
        have hint_b :
            IntervalIntegrable (fun t' ↦ (δ * C_K) * Real.exp (-μ * t')) volume 0 (r / 2) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hmono :
            (∫ t' in (0 : ℝ)..(r / 2), |delayKernel b c t' * (v (r + t - t') - v (r - t'))|) ≤
              ∫ t' in (0 : ℝ)..(r / 2), (δ * C_K) * Real.exp (-μ * t') := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_a.abs hint_b fun u hu ↦ ?_
          have hd1 : |v (r + t - u) - L_v| < δ / 2 := hTv _ (by linarith [hu.2])
          have hd2 : |v (r - u) - L_v| < δ / 2 := hTv _ (by linarith [hu.2])
          have hdiff_v : |v (r + t - u) - v (r - u)| ≤ δ := by
            have htri : |v (r + t - u) - v (r - u)| ≤ |v (r + t - u) - L_v| + |L_v - v (r - u)| :=
              abs_sub_le _ _ _
            rw [abs_sub_comm L_v (v (r - u))] at htri
            linarith
          rw [abs_mul]
          calc |delayKernel b c u| * |v (r + t - u) - v (r - u)|
              ≤ (C_K * Real.exp (-μ * u)) * δ :=
                mul_le_mul (hK_bd u hu.1) hdiff_v (abs_nonneg _) (by positivity)
            _ = (δ * C_K) * Real.exp (-μ * u) := by ring
        have hint_le := integral_exp_neg_mul_le (by positivity : 0 ≤ δ * C_K) hμ_pos
          (by linarith : (0 : ℝ) ≤ r / 2)
        simp only [mul_zero, Real.exp_zero, mul_one] at hint_le
        have hlt_eps : δ * C_K / μ < ε₁ := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
          have h2 : C_K < (C_K / μ + 1) * μ := by
            have : (C_K / μ + 1) * μ = C_K + μ := by field_simp [hμ_pos.ne']
            linarith
          exact mul_lt_mul_of_pos_left h2 hε₁_pos
        calc |∫ t' in (0 : ℝ)..(r / 2), delayKernel b c t' * (v (r + t - t') - v (r - t'))|
            ≤ ∫ t' in (0 : ℝ)..(r / 2), |delayKernel b c t' * (v (r + t - t') - v (r - t'))| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ ≤ ∫ t' in (0 : ℝ)..(r / 2), (δ * C_K) * Real.exp (-μ * t') := hmono
          _ ≤ δ * C_K / μ := hint_le
          _ < ε₁ := hlt_eps
      have h2b_lt :
          |∫ t' in (r / 2)..r, delayKernel b c t' * (v (r + t - t') - v (r - t'))| < ε₁ := by
        have hint_a :
            IntervalIntegrable (fun t' ↦ delayKernel b c t' * (v (r + t - t') - v (r - t')))
              volume (r / 2) r := by
          refine ((hk_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith)))).mul
            ?_).intervalIntegrable_of_Icc (by linarith)
          exact (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r + t - u; linarith [hu.2]).sub
            (hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
              change 0 ≤ r - u; linarith [hu.2])
        have hint_b :
            IntervalIntegrable (fun t' ↦ (2 * V_max * C_K) * Real.exp (-μ * t')) volume (r / 2) r :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hmono :
            (∫ t' in (r / 2)..r, |delayKernel b c t' * (v (r + t - t') - v (r - t'))|) ≤
              ∫ t' in (r / 2)..r, (2 * V_max * C_K) * Real.exp (-μ * t') := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_a.abs hint_b fun u hu ↦ ?_
          have hv1 : |v (r + t - u)| ≤ V_max := hv_bd _ (by linarith [hu.2])
          have hv2 : |v (r - u)| ≤ V_max := hv_bd _ (by linarith [hu.2])
          have htri : |v (r + t - u) - v (r - u)| ≤ |v (r + t - u) - 0| + |0 - v (r - u)| :=
            abs_sub_le _ 0 _
          simp only [sub_zero, zero_sub, abs_neg] at htri
          have hsub : |v (r + t - u) - v (r - u)| ≤ 2 * V_max := by linarith
          rw [abs_mul]
          calc |delayKernel b c u| * |v (r + t - u) - v (r - u)|
              ≤ (C_K * Real.exp (-μ * u)) * (2 * V_max) :=
                mul_le_mul (hK_bd u (by linarith [hu.1])) hsub (abs_nonneg _) (by positivity)
            _ = (2 * V_max * C_K) * Real.exp (-μ * u) := by ring
        have hint_le := integral_exp_neg_mul_le (by positivity : 0 ≤ 2 * V_max * C_K) hμ_pos
          (by linarith : r / 2 ≤ r)
        have hTe := hTe2 r (le_trans ((le_max_left T_e2 0).trans (le_max_right _ _)) hr)
        have hr_half_eq : 1 / 2 * r = r / 2 := by ring
        rw [hr_half_eq] at hTe
        calc |∫ t' in (r / 2)..r, delayKernel b c t' * (v (r + t - t') - v (r - t'))|
            ≤ ∫ t' in (r / 2)..r, |delayKernel b c t' * (v (r + t - t') - v (r - t'))| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ ≤ ∫ t' in (r / 2)..r, (2 * V_max * C_K) * Real.exp (-μ * t') := hmono
          _ ≤ (2 * V_max * C_K / μ) * Real.exp (-μ * (r / 2)) := hint_le
          _ = 2 * ((V_max * C_K / μ) * Real.exp (-μ * (r / 2))) := by ring
          _ < 2 * (ε₁ / 2) := by linarith
          _ = ε₁ := by ring
      have htri_all :
          |delayConvSol b c v (r + t) - delayConvSol b c v r| ≤
            |∫ t' in r..(r + t), delayKernel b c t' * v (r + t - t')| +
              (|∫ t' in (0 : ℝ)..(r / 2), delayKernel b c t' * (v (r + t - t') - v (r - t'))| +
                |∫ t' in (r / 2)..r, delayKernel b c t' * (v (r + t - t') - v (r - t'))|) := by
        rw [hdiff, hsplit2]
        exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      change |delayConvSol b c v (r + t) - delayConvSol b c v r| < ε / 2
      dsimp only [ε₁] at h1_lt h2a_lt h2b_lt
      linarith
    rcases le_total x y with hxy | hyx
    · have h1 := hstep hxR (sub_nonneg.mpr hxy)
      rw [add_sub_cancel] at h1
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_trans h1 (by linarith)
    · have h1 := hstep hyR (sub_nonneg.mpr hyx)
      rw [add_sub_cancel] at h1
      rw [Real.dist_eq]
      exact lt_trans h1 (by linarith)
  obtain ⟨L_fv, hL_fv⟩ := cauchy_iff_exists_le_nhds.mp hfv_cauchy
  have hL_fv' : Tendsto fv atTop (𝓝 L_fv) := hL_fv
  have hw0_lim : Tendsto w₀ atTop (𝓝 0) :=
    linearDelaySol_tendsto_zero hb_pos hc_pos hB hx₀ hcpi hφ_cont
  have hev_eq : ∀ᶠ t in atTop, w t = w₀ t + fv t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hrep := shiftedLogisticRecoverySol_eq_add_conv hβt hβs hsum hφ_cont hφ_gt ht
    dsimp only [w, w₀, fv]
    rw [hrep, delayConvSol_eq_delayConv b c v ht, delayConv_eq_rev]
  have hw_lim : Tendsto w atTop (𝓝 (0 + L_fv)) :=
    (hw0_lim.add hL_fv').congr' (hev_eq.mono fun _ h ↦ h.symm)
  rw [zero_add] at hw_lim
  have hf_lim : Tendsto (logisticRecoverySol βtilde βstar γstar (fun t ↦ 1 + φ t))
      atTop (𝓝 (1 + L_fv)) := by
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hw_lim
    refine hadd.congr fun t ↦ ?_
    dsimp only [w]
    rw [shiftedLogisticRecoverySol_apply]
    ring
  let Φ₀ : ℝ → ℝ := fun t ↦ 1 + φ t
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc (-1 : ℝ) 0) := continuousOn_const.add hφ_cont
  have hΦ₀_pos : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < Φ₀ t := fun t ht ↦ by
    dsimp only [Φ₀]; linarith [hφ_gt t ht]
  have hf_one : 1 + L_fv = 1 :=
    logisticRecovery_tendsto_one hβt hβs hγs hsum hΦ₀_pos
      (logisticRecoverySol_continuousOn hβt hβs hΦ₀_cont hΦ₀_pos)
      (fun s hs ↦ logisticRecoverySol_eqOn_Icc hs)
      (fun s hs ↦ logisticRecoverySol_hasDerivAt hβt hβs hΦ₀_cont hΦ₀_pos hs)
      hf_lim
  have hL_zero : L_fv = 0 := by linarith
  rw [hL_zero] at hw_lim hL_fv'
  rw [hL_zero, add_zero] at hf_lim
  have hdiff_lim : Tendsto (fun t ↦ w t - w₀ t) atTop (𝓝 0) := by
    refine hL_fv'.congr' ?_
    filter_upwards [hev_eq] with t ht
    linarith
  exact ⟨hdiff_lim, hw_lim, hf_lim⟩

end Papers.arxiv_2206_03133

end
