module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Dan-Stefan Marinescu, "An inequality for completely monotone functions", arXiv:2204.06602,
   https://arxiv.org/abs/2204.06602. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2204_06602.MainTheorem

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Quotient Example and Multivariate Exponential Inequality

This module formalizes Section 4 (lines 207–215, eq. ) and Section 1 (lines
135–142, eq. ) of Bitsouni, Gialelis, and Marinescu (`arXiv:2204.06602v1`),
deriving:
1. The constant-function divided-difference identity `altDividedDiffSum x (fun _ ↦ 1) = 0` for
   `2 ≤ n` from Proposition 1 applied to `f(x) = 1`.
2. Integral representations, strict complete decreasingness on `(0, ∞)`, endpoint derivative
   limits at `0^+` and `∞`, and the strict divided-difference bounds
   `0 < altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t) < 1 / n` for `f(x) = log(1 + x) / x`.
3. The multivariate analogue of the basic inequality: for `1 ≤ n` and pairwise
   distinct nonnegative real numbers `x₁, …, xₙ`,
   `∏ i, (1 + xᵢ)^{aᵢ} ≤ exp((1 / n) ∏ i, xᵢ)` with equality if and only if some `xᵢ = 0`.

## Main declarations

* `Papers.arxiv_2204_06602.isCompletelyIncreasingOnIoi_one`,
  `Papers.arxiv_2204_06602.isCompletelyDecreasingOnIoi_one`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_one_eq_zero`: complete monotonicity and divided
  difference vanishing for the constant function `1`.
* `Papers.arxiv_2204_06602.log_one_add_div_eq_integral`,
  `Papers.arxiv_2204_06602.iteratedDeriv_log_one_add_div_eq_integral`: integral representation
  of `log(1 + x) / x` and all its derivatives on `(0, ∞)`.
* `Papers.arxiv_2204_06602.isStrictlyCompletelyDecreasingOnIoi_log_one_add_div`: strict
  complete decreasingness of `x ↦ log(1 + x) / x` on `(0, ∞)`.
* `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_log_one_add_div_atTop`,
  `zero_lt_altDividedDiffSum_log_one_add_div_lt`: endpoint limits and strict two-sided bounds on
  `altDividedDiffSum x (fun t ↦ log(1 + t) / t)`.
* `Papers.arxiv_2204_06602.lagrangeZeroWeight`,
  `Papers.arxiv_2204_06602.prod_one_add_rpow_lt_exp_of_pos`,
  `Papers.arxiv_2204_06602.prod_one_add_rpow_eq_exp_of_exists_zero`,
  `Papers.arxiv_2204_06602.prod_one_add_rpow_le_exp`,
  `Papers.arxiv_2204_06602.prod_one_add_rpow_eq_exp_iff`: multivariate inequality
  and its equality characterization.

## Source correspondence

* `BG2022_arXiv.tex`:
  - Section 4, line 207: `isCompletelyIncreasingOnIoi_one`, `isCompletelyDecreasingOnIoi_one`,
    `tendsto_iteratedDeriv_one_nhdsGT_zero`, `tendsto_iteratedDeriv_one_atTop`,
    `altDividedDiffSum_one_eq_zero`.
  - Section 4, lines 209–215: `log_one_add_div_eq_integral`,
    `iteratedDeriv_log_one_add_div_eq_integral`,
    `isStrictlyCompletelyDecreasingOnIoi_log_one_add_div`,
    `tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero`,
    `tendsto_iteratedDeriv_log_one_add_div_atTop`,
    `zero_lt_altDividedDiffSum_log_one_add_div_lt`.
  - Section 1, lines 135–142: `lagrangeZeroWeight`,
    `prod_one_add_rpow_lt_exp_of_pos`, `prod_one_add_rpow_eq_exp_of_exists_zero`,
    `prod_one_add_rpow_le_exp`, `prod_one_add_rpow_eq_exp_iff`.

## Formalization Notes

* In equation (`BG2022_arXiv.tex`, line 212), the paper writes
  `(-1)^n (n - 1)! / n` for `\lim_{x \to 0^+} f^{(n-1)}(x)` instead of
  `(-1)^{n - 1} (n - 1)! / n`. At `n = 1` we have `f^{(0)}(0^+) = 1 > 0`, and substituting the
  corrected sign `(-1)^{n - 1}` into Proposition 1(2) gives the paper's own
  upper bound `1 / n` on line 214.
* Equation (`BG2022_arXiv.tex`, line 138) requires `1 ≤ n` (following the paper's
  convention `\mathbb{N} = \{1, 2, 3, \dots\}`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_06602

/-! ### Constant function identity (`BG2022_arXiv.tex`, line 207) -/

private lemma iteratedDeriv_one_eq_zero {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext y
    exact deriv_const y (1 : ℝ)
  rw [iteratedDeriv_succ', hd]
  simp [iteratedDeriv]

/-- The constant function `1` is completely increasing on `(0, ∞)`. -/
theorem isCompletelyIncreasingOnIoi_one :
    IsCompletelyIncreasingOnIoi (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨contDiffOn_const, fun _ _ ↦ zero_le_one, fun n hn x _ ↦ ?_⟩
  rw [iteratedDeriv_one_eq_zero hn, mul_zero]

/-- The constant function `1` is completely decreasing on `(0, ∞)`. -/
theorem isCompletelyDecreasingOnIoi_one :
    IsCompletelyDecreasingOnIoi (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨contDiffOn_const, fun _ _ ↦ zero_le_one, fun n hn x _ ↦ ?_⟩
  rw [iteratedDeriv_one_eq_zero hn, mul_zero]

/-- For `1 ≤ k`, the `k`-th derivative of the constant function `1` tends to `0` as `x → 0^+`. -/
theorem tendsto_iteratedDeriv_one_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hzero : iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext x
    exact iteratedDeriv_one_eq_zero hk x
  rw [hzero]
  exact tendsto_const_nhds

/-- For `1 ≤ k`, the `k`-th derivative of the constant function `1` tends to `0` as `x → ∞`. -/
theorem tendsto_iteratedDeriv_one_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ))) atTop (𝓝 0) := by
  have hzero : iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext x
    exact iteratedDeriv_one_eq_zero hk x
  rw [hzero]
  exact tendsto_const_nhds

/-- **Section 4, line 207:** for `2 ≤ n` and pairwise distinct `x : Fin n → ℝ` in `(0, ∞)`,
`∑ i, 1 / ∏ j ≠ i, (x j - x i) = 0`, deduced from Proposition 1 applied to `f(x) = 1`. -/
theorem altDividedDiffSum_one_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    altDividedDiffSum x (fun _ ↦ 1) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnk : 1 ≤ n - 1 := by omega
  have ha : (0 : EReal) ∈ Icc (0 : EReal)
      (Real.toEReal (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩) x)) :=
    ⟨le_rfl, EReal.coe_le_coe_iff.mpr (Finset.le_inf' _ _ fun i _ ↦ (hx_pos i).le)⟩
  have hb : (⊤ : EReal) ∈ Icc
      (Real.toEReal (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩) x)) (⊤ : EReal) :=
    ⟨le_top, le_rfl⟩
  have hlow := (altDividedDiffSum_bounds_of_completelyIncreasing hn1
    isCompletelyIncreasingOnIoi_one hx hx_pos ha hb).1
  have hhigh := (altDividedDiffSum_bounds_of_completelyDecreasing hn1
    isCompletelyDecreasingOnIoi_one hx hx_pos ha hb).2
  rw [derivExtVal_zero, derivZeroLim_eq_of_tendsto (tendsto_iteratedDeriv_one_nhdsGT_zero hnk),
    ← EReal.coe_mul, mul_zero, EReal.coe_le_coe_iff] at hlow
  rw [derivExtVal_zero, derivZeroLim_eq_of_tendsto (tendsto_iteratedDeriv_one_nhdsGT_zero hnk),
    ← EReal.coe_mul, mul_zero, EReal.coe_le_coe_iff] at hhigh
  exact le_antisymm hhigh hlow

/-! ### Integral representation and derivatives of `log(1 + x) / x` -/

private lemma one_add_mul_pos_of_pos_of_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    0 < 1 + x * t := by
  linarith [mul_nonneg hx.le ht]

private lemma one_add_mul_ne_zero_of_pos_of_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    1 + x * t ≠ 0 :=
  (one_add_mul_pos_of_pos_of_nonneg hx ht).ne'

/-- Integral identity `Real.log (1 + x) / x = ∫ t in (0 : ℝ)..1, (1 + x * t)⁻¹` for `x > 0`. -/
theorem log_one_add_div_eq_integral {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) / x = ∫ t in (0 : ℝ)..1, (1 + x * t)⁻¹ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.log (1 + x * s) / x) (1 + x * t)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1
    have hlin : HasDerivAt (fun s ↦ 1 + x * s) x t := by
      simpa using ((hasDerivAt_id t).const_mul x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + x * s)) (x / (1 + x * t)) t :=
      hlin.log hne
    have hdiv := hlog.div_const x
    convert hdiv using 1
    field_simp [hx.ne', hne]
  have hint : IntervalIntegrable (fun t ↦ (1 + x * t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      (one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private noncomputable def logQuotKernel (m : ℕ) (x t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ m / (1 + x * t) ^ (m + 1)

private lemma logQuotKernel_measurable (m : ℕ) (x : ℝ) : Measurable (logQuotKernel m x) := by
  unfold logQuotKernel
  fun_prop

private lemma hasDerivAt_logQuotKernel (m : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ logQuotKernel m y t) (logQuotKernel (m + 1) x t) x := by
  have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht
  have hpow_ne : (1 + x * t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne
  have hlin : HasDerivAt (fun y ↦ 1 + y * t) t x := by
    simpa using ((hasDerivAt_id x).mul_const t).const_add (1 : ℝ)
  have hpow : HasDerivAt (fun y ↦ (1 + y * t) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 + x * t) ^ m * t) x := by
    convert hlin.pow (m + 1) using 1
    simp
  have hquot := (hpow.inv hpow_ne).const_mul ((-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ m)
  have hfun : (fun y ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ m *
      (fun y ↦ (1 + y * t) ^ (m + 1))⁻¹ y) = fun y ↦ logQuotKernel m y t := by
    ext y
    simp only [Pi.inv_apply, logQuotKernel, div_eq_mul_inv]
  rw [hfun] at hquot
  convert hquot using 1
  simp only [logQuotKernel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hne, hpow_ne]

private lemma hasDerivAt_integral_logQuotKernel (m : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, logQuotKernel m x t)
      (∫ t in (0 : ℝ)..1, logQuotKernel (m + 1) x₀ t) x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hs : Ioi (x₀ / 2) ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds (half_lt_self hx₀)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (logQuotKernel m x) μ :=
    Eventually.of_forall fun x ↦ (logQuotKernel_measurable m x).aestronglyMeasurable
  have hF_int : Integrable (logQuotKernel m x₀) μ := by
    have hcont : ContinuousOn (logQuotKernel m x₀) (Icc 0 1) := by
      intro t ht
      have hne : 1 + x₀ * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx₀ ht.1
      have hpow_ne : (1 + x₀ * t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne
      unfold logQuotKernel
      fun_prop (disch := assumption)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (logQuotKernel (m + 1) x₀) μ :=
    (logQuotKernel_measurable (m + 1) x₀).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (x₀ / 2),
      ‖logQuotKernel (m + 1) x t‖ ≤ ((m + 1).factorial : ℝ) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans (half_pos hx₀) hx
    have hbase_ge : 1 ≤ 1 + x * t := by linarith [mul_nonneg hx_pos.le ht.1.le]
    have hden_ge : (1 : ℝ) ≤ (1 + x * t) ^ (m + 2) := one_le_pow₀ hbase_ge
    have hden_pos : 0 < (1 + x * t) ^ (m + 2) := zero_lt_one.trans_le hden_ge
    have hnum_nonneg : 0 ≤ ((m + 1).factorial : ℝ) * t ^ (m + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)
    have ht_pow_le : t ^ (m + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    rw [Real.norm_eq_abs, logQuotKernel, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg ht.1.le _),
      abs_of_pos hden_pos]
    calc ((m + 1).factorial : ℝ) * t ^ (m + 1) / (1 + x * t) ^ (m + 2)
        ≤ ((m + 1).factorial : ℝ) * t ^ (m + 1) :=
          div_le_self hnum_nonneg hden_ge
      _ ≤ ((m + 1).factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ht_pow_le (Nat.cast_nonneg _)
      _ = ((m + 1).factorial : ℝ) := mul_one _
  have hbound_int : Integrable (fun _ : ℝ ↦ ((m + 1).factorial : ℝ)) μ :=
    integrableOn_const (hs := by simp)
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (x₀ / 2),
      HasDerivAt (fun y ↦ logQuotKernel m y t) (logQuotKernel (m + 1) x t) x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx ↦
      hasDerivAt_logQuotKernel m (lt_trans (half_pos hx₀) hx) ht.1.le
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hmain

/-- For every `m : ℕ` and `x > 0`, the `m`-th derivative of `y ↦ Real.log (1 + y) / y` at `x`
equals `∫ t in (0 : ℝ)..1, (-1)^m * m! * t^m / (1 + x * t)^(m + 1)`. -/
theorem iteratedDeriv_log_one_add_div_eq_integral (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun y ↦ Real.log (1 + y) / y) x =
      ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ m / (1 + x * t) ^ (m + 1) := by
  induction m generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, log_one_add_div_eq_integral hx]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun y ↦ Real.log (1 + y) / y) =ᶠ[𝓝 x]
        fun y ↦ ∫ t in (0 : ℝ)..1, logQuotKernel m y t :=
      eventually_nhds_iff.mpr ⟨Ioi 0, fun y hy ↦ ih hy, isOpen_Ioi, hx⟩
    rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_integral_logQuotKernel m hx).deriv]
    rfl

/-- The function `f(x) = Real.log (1 + x) / x` is strictly completely decreasing on `(0, ∞)`
(`BG2022_arXiv.tex`, Section 4, line 209). -/
theorem isStrictlyCompletelyDecreasingOnIoi_log_one_add_div :
    IsStrictlyCompletelyDecreasingOnIoi (fun x ↦ Real.log (1 + x) / x) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlog : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.log (1 + x)) (Ioi 0) :=
      Real.contDiffOn_log.comp (contDiffOn_const.add contDiffOn_id) fun x hx ↦ by
        simp only [Set.mem_Ioi] at hx
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith
    exact hlog.div contDiffOn_id fun x hx ↦ ne_of_gt hx
  · intro x hx
    exact div_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])) (le_of_lt hx)
  · intro n _ x hx
    rw [iteratedDeriv_log_one_add_div_eq_integral n hx, ← intervalIntegral.integral_const_mul]
    have hsimp : (fun t : ℝ ↦ (-1 : ℝ) ^ n *
        ((-1 : ℝ) ^ n * (n.factorial : ℝ) * t ^ n / (1 + x * t) ^ (n + 1))) =
        fun t : ℝ ↦ (n.factorial : ℝ) * t ^ n / (1 + x * t) ^ (n + 1) := by
      ext t
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n.factorial : ℝ) * t ^ n / (1 + x * t) ^ (n + 1))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              ((n.factorial : ℝ) * t ^ n / (1 + x * t) ^ (n + 1)) := by ring
        _ = (n.factorial : ℝ) * t ^ n / (1 + x * t) ^ (n + 1) := by rw [hsq, one_mul]
    rw [hsimp]
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
    · intro t ht
      have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1
      have hpow_ne : (1 + x * t) ^ (n + 1) ≠ 0 := pow_ne_zero _ hne
      fun_prop (disch := assumption)
    · intro t ht
      have hpos : 0 < 1 + x * t := one_add_mul_pos_of_pos_of_nonneg hx ht.1.le
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))
        (pow_nonneg hpos.le _)
    · refine ⟨1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
      have hpos : 0 < 1 + x * 1 := one_add_mul_pos_of_pos_of_nonneg hx zero_le_one
      exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos zero_lt_one _))
        (pow_pos hpos _)

/-! ### Endpoint limits and strict divided-difference bounds -/

private lemma integral_pow_unit {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, t ^ (n - 1) = 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ n / (n : ℝ)) (t ^ (n - 1)) t := by
    intro t _
    have hd := (hasDerivAt_pow n t).div_const (n : ℝ)
    convert hd using 1
    field_simp [hn_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1)) volume 0 1 :=
    (continuous_pow (n - 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, one_pow,
    zero_pow (by omega : n ≠ 0), zero_div, sub_zero]

private lemma tendsto_integral_pow_div_nhdsGT_zero (m : ℕ) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ m / (1 + x * t) ^ (m + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, t ^ m)) := by
  have hint_top : IntervalIntegrable (fun t : ℝ ↦ t ^ m) volume 0 1 :=
    (continuous_pow m).intervalIntegrable 0 1
  have hlow_lim : Tendsto (fun x : ℝ ↦ (1 + x)⁻¹ ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ m)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, t ^ m)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 + x)⁻¹ ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ m) 0 := by
      have hne : (1 : ℝ) + 0 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1_pos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hint_top.const_mul _) ?_ fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1
      have hpow_ne : (1 + x * t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne
      fun_prop (disch := assumption)
    · have h1 : 0 < 1 + x * t := one_add_mul_pos_of_pos_of_nonneg hx ht.1
      have h2 : 1 + x * t ≤ 1 + x := by nlinarith [Set.mem_Ioi.mp hx, ht.2]
      have hpow : (1 + x * t) ^ (m + 1) ≤ (1 + x) ^ (m + 1) := pow_le_pow_left₀ h1.le h2 _
      rw [inv_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (pow_pos h1 _) hpow
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine intervalIntegral.integral_mono_on zero_le_one ?_ hint_top fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1
      have hpow_ne : (1 + x * t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne
      fun_prop (disch := assumption)
    · have hbase : 1 ≤ 1 + x * t := by linarith [mul_nonneg (le_of_lt hx) ht.1]
      exact div_le_self (pow_nonneg ht.1 _) (one_le_pow₀ hbase)

/-- **Equation, limit at `0^+`:** for `1 ≤ n`,
`lim_{x → 0^+} (d^{n-1}/dx^{n-1})(log(1 + x) / x) = (-1)^{n - 1} (n - 1)! / n`. -/
theorem tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ Real.log (1 + x) / x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) / (n : ℝ))) := by
  have hev : iteratedDeriv (n - 1) (fun x ↦ Real.log (1 + x) / x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..1, t ^ (n - 1) / (1 + x * t) ^ ((n - 1) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [iteratedDeriv_log_one_add_div_eq_integral (n - 1) hx, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [tendsto_congr' hev]
  have hlim := (tendsto_integral_pow_div_nhdsGT_zero (n - 1)).const_mul
    ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ))
  rwa [integral_pow_unit hn, mul_one_div] at hlim

/-- **Equation, limit at `∞`:** for `1 ≤ n`,
`lim_{x → ∞} (d^{n-1}/dx^{n-1})(log(1 + x) / x) = 0`. -/
theorem tendsto_iteratedDeriv_log_one_add_div_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ Real.log (1 + x) / x)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, iteratedDeriv_zero]
    have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hlog.congr fun x ↦ ?_
    simp only [Function.comp_apply, id_eq, pow_one, one_mul]
    ring_nf
  · have hm : 1 ≤ n - 1 := by omega
    have hev : iteratedDeriv (n - 1) (fun x ↦ Real.log (1 + x) / x) =ᶠ[atTop]
        fun x ↦ ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (n - 1) / (1 + x * t) ^ ((n - 1) + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [iteratedDeriv_log_one_add_div_eq_integral (n - 1) hx,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [tendsto_congr' hev]
    have hupp : Tendsto (fun x : ℝ ↦ x⁻¹ ^ (n - 1)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (Nat.ne_of_gt hm)
      rw [← h0]
      exact tendsto_inv_atTop_zero.pow (n - 1)
    have hint_tendsto : Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ (n - 1) / (1 + x * t) ^ ((n - 1) + 1))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
        have hpos : 0 < 1 + x * t := one_add_mul_pos_of_pos_of_nonneg hx ht.1
        exact div_nonneg (pow_nonneg ht.1 _) (pow_nonneg hpos.le _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        calc ∫ t in (0 : ℝ)..1, t ^ (n - 1) / (1 + x * t) ^ ((n - 1) + 1)
            ≤ ∫ _ in (0 : ℝ)..1, x⁻¹ ^ (n - 1) := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_
                intervalIntegrable_const fun t ht ↦ ?_
              · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                rw [Set.uIcc_of_le zero_le_one] at ht
                have hne : 1 + x * t ≠ 0 := one_add_mul_ne_zero_of_pos_of_nonneg hx ht.1
                have hpow_ne : (1 + x * t) ^ ((n - 1) + 1) ≠ 0 := pow_ne_zero _ hne
                fun_prop (disch := assumption)
              · have h1 : 0 < 1 + x * t := one_add_mul_pos_of_pos_of_nonneg hx ht.1
                have h2 : 1 ≤ 1 + x * t := by linarith [mul_nonneg hx.le ht.1]
                have hratio : t / (1 + x * t) ≤ x⁻¹ := by
                  rw [div_le_iff₀ h1]
                  have hmul : x⁻¹ * (1 + x * t) = x⁻¹ + t := by field_simp [hx.ne']
                  linarith [inv_pos.mpr hx]
                calc t ^ (n - 1) / (1 + x * t) ^ ((n - 1) + 1)
                    = (t / (1 + x * t)) ^ (n - 1) * (1 + x * t)⁻¹ := by
                      rw [div_pow, pow_succ, ← div_div, div_eq_mul_inv]
                  _ ≤ x⁻¹ ^ (n - 1) * 1 :=
                      mul_le_mul (pow_le_pow_left₀ (div_nonneg ht.1 h1.le) hratio _)
                        (inv_le_one_of_one_le₀ h2) (inv_nonneg.mpr h1.le)
                        (pow_nonneg (inv_nonneg.mpr hx.le) _)
                  _ = x⁻¹ ^ (n - 1) := mul_one _
          _ = x⁻¹ ^ (n - 1) := by simp
    simpa using hint_tendsto.const_mul ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ))

/-- **Section 4, line 214:** for `1 ≤ n` and pairwise distinct `x : Fin n → ℝ` in `(0, ∞)`,
`0 < ∑ i, (log(1 + x i) / x i) / ∏ j ≠ i, (x j - x i) < 1 / n`. -/
theorem zero_lt_altDividedDiffSum_log_one_add_div_lt {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    0 < altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t) ∧
      altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t) < 1 / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsum : altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t) =
        Real.log (1 + x 0) / x 0 := by
      simp [altDividedDiffSum_apply]
    rw [hsum]
    have hx0 : 0 < x 0 := hx_pos 0
    refine ⟨div_pos (Real.log_pos (by linarith)) hx0, ?_⟩
    rw [Nat.cast_one, div_one, div_lt_one hx0]
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x 0) (by linarith)
    linarith
  · obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_real_bounds_of_strictlyCompletelyDecreasing hn2
      isStrictlyCompletelyDecreasingOnIoi_log_one_add_div
      (tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero hn)
      (tendsto_iteratedDeriv_log_one_add_div_atTop hn) hx hx_pos
    rw [mul_zero] at hlow
    have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
    have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have h_upper : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      calc ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) / (n : ℝ))
          = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
              (((n - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * (1 / (n : ℝ)) := by ring
        _ = 1 * 1 * (1 / (n : ℝ)) := by rw [hsq, div_self hfac_ne]
        _ = 1 / (n : ℝ) := by ring
    rw [h_upper] at hhigh
    exact ⟨hlow, hhigh⟩

/-! ### Multivariate analogue of the basic inequality -/

/-- The Lagrange exponent `aᵢ := (∏ j ≠ i, x j) / (∏ j ≠ i, (x j - x i))` in eq.. -/
@[expose] noncomputable def lagrangeZeroWeight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, x j) / (∏ j ∈ Finset.univ.erase i, (x j - x i))

/-- Unapplied definitional unfolding of `lagrangeZeroWeight`. -/
theorem lagrangeZeroWeight_def {n : ℕ} :
    lagrangeZeroWeight (n := n) = fun x i ↦
      (∏ j ∈ Finset.univ.erase i, x j) / (∏ j ∈ Finset.univ.erase i, (x j - x i)) :=
  rfl

/-- Pointwise evaluation of `lagrangeZeroWeight`. -/
@[simp, grind =]
theorem lagrangeZeroWeight_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    lagrangeZeroWeight x i =
      (∏ j ∈ Finset.univ.erase i, x j) / (∏ j ∈ Finset.univ.erase i, (x j - x i)) :=
  rfl

/-- **Strict inequality in eq.:** for `1 ≤ n` and pairwise distinct strictly
positive real numbers `x₁, …, xₙ > 0`,
`∏ i, (1 + xᵢ)^{aᵢ} < exp((1 / n) ∏ i, xᵢ)`. -/
theorem prod_one_add_rpow_lt_exp_of_pos {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) <
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  let P : ℝ := ∏ j : Fin n, x j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hx_pos j
  have h_log_prod : Real.log (∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i)) =
      P * altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t) := by
    rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (by linarith [hx_pos i]) _).ne']
    rw [altDividedDiffSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (by linarith [hx_pos i]), lagrangeZeroWeight_apply]
    have hP_split : P = x i * ∏ j ∈ Finset.univ.erase i, x j :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)).symm
    have hxi_ne : x i ≠ 0 := (hx_pos i).ne'
    have h_erase : ∏ j ∈ Finset.univ.erase i, x j = P / x i := by
      rw [hP_split, mul_div_cancel_left₀ _ hxi_ne]
    rw [h_erase]
    ring
  have h_upper := (zero_lt_altDividedDiffSum_log_one_add_div_lt hn hx hx_pos).2
  have h_log_lt : Real.log (∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i)) <
      (1 / (n : ℝ)) * P := by
    rw [h_log_prod]
    calc P * altDividedDiffSum x (fun t ↦ Real.log (1 + t) / t)
        < P * (1 / (n : ℝ)) := mul_lt_mul_of_pos_left h_upper hP_pos
      _ = (1 / (n : ℝ)) * P := mul_comm _ _
  have h_prod_pos : 0 < ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by linarith [hx_pos i]) _
  rw [← Real.exp_log h_prod_pos]
  exact Real.exp_lt_exp.mpr h_log_lt

/-- **Equality case in eq.:** for `1 ≤ n` and pairwise distinct nonnegative real
numbers `x₁, …, xₙ ≥ 0`, if some `xᵢ₀ = 0`, then both sides of equal `1`. -/
theorem prod_one_add_rpow_eq_exp_of_exists_zero {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i)
    (hzero : ∃ i₀, x i₀ = 0) :
    ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) =
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  obtain ⟨i₀, hi₀⟩ := hzero
  have hcard : 0 < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hn
  have h_rhs : Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) = 1 := by
    have hprod0 : ∏ i : Fin n, x i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hprod0, mul_zero, Real.exp_zero]
  have h_lhs : ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hne
    · simp [hi₀]
    · have hi₀_mem : i₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩
      have hnum0 : ∏ j ∈ Finset.univ.erase i, x j = 0 :=
        Finset.prod_eq_zero hi₀_mem hi₀
      have hdiff_ne : x i ≠ x i₀ := hx.ne hne
      have hw0 : lagrangeZeroWeight x i = 0 := by
        rw [lagrangeZeroWeight_apply, hnum0, zero_div]
      have hbase_pos : 0 < 1 + x i := add_pos_of_pos_of_nonneg zero_lt_one (hx_nonneg i)
      rw [hw0, Real.rpow_def_of_pos hbase_pos, mul_zero, Real.exp_zero]
  rw [h_lhs, h_rhs]

/-- **Multivariate analogue of the basic inequality (`BG2022_arXiv.tex`, Section 1, eq.
):** for `1 ≤ n` and pairwise distinct nonnegative real numbers `x₁, …, xₙ ≥ 0`,
`∏ i, (1 + xᵢ)^{aᵢ} ≤ exp((1 / n) ∏ i, xᵢ)`. -/
theorem prod_one_add_rpow_le_exp {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) ≤
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  by_cases hzero : ∃ i, x i = 0
  · exact (prod_one_add_rpow_eq_exp_of_exists_zero hn hx hx_nonneg hzero).le
  · push Not at hzero
    have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_le_of_ne (hx_nonneg i) (Ne.symm (hzero i))
    exact (prod_one_add_rpow_lt_exp_of_pos hn hx hx_pos).le

/-- **Equality characterization in eq.:** for `1 ≤ n` and pairwise distinct
nonnegative real numbers `x₁, …, xₙ ≥ 0`, equality holds in `prod_one_add_rpow_le_exp` if and
only if at least one `xᵢ` equals `0`. -/
theorem prod_one_add_rpow_eq_exp_iff {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    ∏ i : Fin n, (1 + x i) ^ (lagrangeZeroWeight x i) =
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) ↔ ∃ i, x i = 0 := by
  constructor
  · intro heq
    by_contra hzero
    push Not at hzero
    have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_le_of_ne (hx_nonneg i) (Ne.symm (hzero i))
    exact (prod_one_add_rpow_lt_exp_of_pos hn hx hx_pos).ne heq
  · exact prod_one_add_rpow_eq_exp_of_exists_zero hn hx hx_nonneg

end Papers.arxiv_2204_06602
