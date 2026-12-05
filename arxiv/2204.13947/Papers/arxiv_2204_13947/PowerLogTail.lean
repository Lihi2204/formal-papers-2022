module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2204_13947.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Power-Log Tail Functions, Smooth Extensions, and Geometric Constants

Analytic regularity, inverse asymptotics, smooth monotone tail cutoffs, and sphere-vs-cube
integral constants for the power-log tail family $f_{p, k}(x) = x^p (\log x)^{-k}$ in random
Schrödinger operators (`arXiv:2204.13947`, Sections 1 and 4).

## Main declarations

* `fPowerLog`: power-log function `x ↦ x ^ p / (Real.log x) ^ k`, with
  `contDiffOn_fPowerLog`, `deriv_fPowerLog`, `strictMonoOn_fPowerLog`, `tendsto_fPowerLog_atTop`,
  `isLittleO_deriv_fPowerLog`, `shift_bound_fPowerLog`, `assumption1_of_eventuallyEq_fPowerLog`,
  `not_exists_continuousOn_Ioi_eqOn_fPowerLog`, and `not_exists_prob_hasTailInv_fPowerLog_zero`.
* `fPowerLogThreshold` and `fPowerLogTail`: explicit smooth
  monotone extension agreeing with `1` below `fPowerLogThreshold p k` and with `fPowerLog p k`
  above `fPowerLogThreshold p k + 1`, satisfying `Assumption1` and `exists_iid_of_tailInv`.
* `tendsto_log_fPowerLogInv_div_log` and
  `tendsto_log_fPowerLogInv_sub_asymptotic`: inverse asymptotics for
  `fPowerLog p k`.
* `hLogPow` and `hLogPowInv`: auxiliary map
  `x ↦ x * (Real.log x) ^ k` and its right inverse on `[exp 1, ∞)` with critical scaling limit
  `tendsto_log_hLogPowInv_div_log_atTop`.
* `unitSphereArea` and `cubeRpowIntegral`: unit sphere surface
  area `|S^{d-1}|` and cube integral `∫_{[-1, 1]^d} |y|^{-s} dy`, with
  `cubeRpowIntegral_one` and strict corner inequality `unitSphereArea_div_lt_cubeRpowIntegral`
  for `d ≥ 2`.

## Source correspondence

* Section 1 (`main.tex` lines 588–687): `f_{p, k}` and `h_k^{-1}` definitions and `C_{d-1}`.
* Section 4 (`main.tex` lines 2495–3155, `\label{asymptotic}`): `fPowerLog` asymptotics and
  geometric integral constants.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter MeasureTheory Metric Real Set Topology Asymptotics
open scoped Pointwise

/-! ### 1. Power-log tail inverse `fPowerLog` -/

/-- The power-log tail inverse function `x ↦ x ^ p / (Real.log x) ^ k`. -/
def fPowerLog (p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ p / (Real.log x) ^ k

/-- Unfolding identity for `fPowerLog`. -/
theorem fPowerLog_def (p : ℝ) (k : ℕ) (x : ℝ) :
    fPowerLog p k x = x ^ p / (Real.log x) ^ k := by
  rw [fPowerLog]

/-- For `x > 1`, `fPowerLog p k x` is strictly positive. -/
theorem fPowerLog_pos {p : ℝ} {k : ℕ} {x : ℝ} (hx : 1 < x) :
    0 < fPowerLog p k x := by
  rw [fPowerLog_def]
  exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) p)
    (pow_pos (Real.log_pos hx) k)

/-- `fPowerLog p k` is smooth on `(1, ∞)`. -/
theorem contDiffOn_fPowerLog (p : ℝ) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fPowerLog p k) (Set.Ioi 1) := by
  have hnum : ContDiffOn ℝ n (fun x : ℝ ↦ x ^ p) (Set.Ioi 1) :=
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ (zero_lt_one.trans hx).ne'
  have hlog : ContDiffOn ℝ n Real.log (Set.Ioi 1) :=
    contDiffOn_log.mono fun x hx ↦ (zero_lt_one.trans hx).ne'
  exact hnum.div (hlog.pow k) fun x hx ↦ pow_ne_zero k (Real.log_pos hx).ne'

/-- Explicit derivative of `fPowerLog p k` at any `x > 1`. -/
theorem hasDerivAt_fPowerLog {p : ℝ} {k : ℕ} {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fPowerLog p k)
      (x ^ (p - 1) / (Real.log x) ^ (k + 1) * (p * Real.log x - k)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ k)
      ((k : ℝ) * (Real.log x) ^ (k - 1) * x⁻¹) x := by
    exact HasDerivAt.pow (Real.hasDerivAt_log hx0.ne') k
  have hdiv : HasDerivAt (fPowerLog p k) _ x := hd1.div hd2 (pow_ne_zero k hlog.ne')
  refine hdiv.congr_deriv ?_
  rcases k with _ | k
  · simp only [Nat.cast_zero, pow_zero, zero_add, pow_one, mul_zero, zero_mul, sub_zero, one_pow,
      div_one]
    field_simp [hlog.ne']
  · simp only [Nat.add_sub_cancel]
    have hx_rpow : x ^ p * x⁻¹ = x ^ (p - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0, sub_eq_add_neg]
    have hpow1 : (Real.log x) ^ (k + 1) = (Real.log x) ^ k * Real.log x := pow_succ _ _
    have hpow2 : ((Real.log x) ^ (k + 1)) ^ 2 =
        (Real.log x) ^ k * (Real.log x) ^ (k + 2) := by
      ring
    calc
      (p * x ^ (p - 1) * Real.log x ^ (k + 1) -
            x ^ p * (↑(k + 1) * Real.log x ^ k * x⁻¹)) /
          (Real.log x ^ (k + 1)) ^ 2
        = (p * x ^ (p - 1) * (Real.log x ^ k * Real.log x) -
            ↑(k + 1) * (x ^ p * x⁻¹) * Real.log x ^ k) /
          (Real.log x ^ k * Real.log x ^ (k + 2)) := by
        rw [hpow2, hpow1]
        ring
      _ = (Real.log x ^ k * (x ^ (p - 1) * (p * Real.log x - ↑(k + 1)))) /
          (Real.log x ^ k * Real.log x ^ (k + 2)) := by
        rw [hx_rpow]
        ring
      _ = x ^ (p - 1) / Real.log x ^ (k + 2) * (p * Real.log x - ↑(k + 1)) := by
        rw [mul_div_mul_left _ _ (pow_ne_zero k hlog.ne'), div_mul_eq_mul_div, mul_div_assoc]

/-- Derivative formula for `fPowerLog p k` on `Set.Ioi 1`. -/
theorem deriv_fPowerLog {p : ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ioi (1 : ℝ)) :
    deriv (fPowerLog p k) x =
      x ^ (p - 1) / (Real.log x) ^ (k + 1) * (p * Real.log x - k) :=
  (hasDerivAt_fPowerLog hx).deriv

/-- For `p > 0`, `fPowerLog p k` is strictly increasing on `[exp (k / p + 1), ∞)`. -/
theorem strictMonoOn_fPowerLog {p : ℝ} (hp : 0 < p) (k : ℕ) :
    StrictMonoOn (fPowerLog p k) (Set.Ici (Real.exp ((k : ℝ) / p + 1))) := by
  have hexp : 1 < Real.exp ((k : ℝ) / p + 1) := Real.one_lt_exp_iff.mpr (by positivity)
  have hsub : Set.Ici (Real.exp ((k : ℝ) / p + 1)) ⊆ Set.Ioi 1 := fun x hx ↦ hexp.trans_le hx
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((contDiffOn_fPowerLog p k (n := 1)).continuousOn.mono hsub) fun x hx ↦ ?_
  have hx_mem : Real.exp ((k : ℝ) / p + 1) ≤ x := interior_subset hx
  have hx1 : 1 < x := hsub hx_mem
  rw [deriv_fPowerLog hx1]
  have hlog : (k : ℝ) / p + 1 ≤ Real.log x := by
    rw [← Real.log_exp ((k : ℝ) / p + 1)]; exact Real.log_le_log (Real.exp_pos _) hx_mem
  have hfac : 0 < p * Real.log x - k := by
    have h1 := mul_le_mul_of_nonneg_left hlog hp.le
    have h2 : p * ((k : ℝ) / p + 1) = (k : ℝ) + p := by field_simp [hp.ne']
    linarith
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _)
    (pow_pos (Real.log_pos hx1) _)) hfac

/-- For `p > 0`, `fPowerLog p k x → ∞` as `x → ∞`. -/
theorem tendsto_fPowerLog_atTop {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Tendsto (fPowerLog p k) atTop atTop := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ k) =o[atTop] (fun x : ℝ ↦ x ^ (p / 2)) := by
    simpa [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (k : ℝ) (half_pos hp)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ k / x ^ (p / 2) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
  have hinv : Tendsto (fun x : ℝ ↦ x ^ (p / 2) / (Real.log x) ^ k) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_iff.mpr ⟨ho.tendsto_div_nhds_zero, hpos⟩)).congr (fun _ ↦ by simp)
  refine ((tendsto_rpow_atTop (half_pos hp)).atTop_mul_atTop₀ hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [fPowerLog_def, ← mul_div_assoc, ← Real.rpow_add hx, add_halves]

/-- `deriv (fPowerLog p k) =o[atTop] fPowerLog p k`. -/
theorem isLittleO_deriv_fPowerLog (p : ℝ) (k : ℕ) :
    deriv (fPowerLog p k) =o[atTop] fPowerLog p k := by
  rw [isLittleO_iff_tendsto']
  · have h1 : Tendsto (fun x : ℝ ↦ p - (k : ℝ) / Real.log x) atTop (𝓝 (p - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    refine (by simpa using h1.div_atTop tendsto_id :
      Tendsto (fun x : ℝ ↦ (p - (k : ℝ) / Real.log x) / x) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    rw [deriv_fPowerLog hx, fPowerLog_def, Real.rpow_sub hx0, Real.rpow_one, pow_succ]
    field_simp [hx0.ne', hlog.ne', (Real.rpow_pos_of_pos hx0 p).ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
    exact absurd hzero (fPowerLog_pos hx).ne'

/-- Uniform boundedness of `fPowerLog p k` under bounded additive shifts `|x - y| ≤ M`. -/
theorem shift_bound_fPowerLog (p : ℝ) (k : ℕ) :
    ∀ M ≥ 0, ∃ C > 0, ∀ᶠ x in atTop, ∀ y, |x - y| ≤ M →
      |fPowerLog p k y| ≤ C * |fPowerLog p k x| := by
  intro M hM
  refine ⟨2 ^ (|p| + (k : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M + 4)] with x hx y hxy
  have habs := abs_le.mp hxy
  have hy_ge_half : x / 2 ≤ y := by linarith
  have hy_le_two : y ≤ 2 * x := by linarith
  have hy_gt_one : 1 < y := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt_one
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  have hlog_x_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt_one
  have hrpow : y ^ p ≤ 2 ^ |p| * x ^ p := by
    rcases le_or_gt 0 p with hp | hp
    · rw [abs_of_nonneg hp, ← Real.mul_rpow zero_le_two hx_pos.le]
      exact Real.rpow_le_rpow hy_pos.le hy_le_two hp
    · rw [abs_of_neg hp, Real.rpow_neg zero_le_two, ← div_eq_inv_mul, ← Real.div_rpow hx_pos.le
        zero_le_two, ← neg_neg p, Real.rpow_neg hy_pos.le, Real.rpow_neg (half_pos hx_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx_pos) _)
        (Real.rpow_le_rpow (half_pos hx_pos).le hy_ge_half (by linarith))
  have hlog_half : Real.log x / 2 ≤ Real.log y := by
    have hlog4 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (2 : ℕ) ≤ x by linarith)
    rw [Real.log_pow] at hlog4; push_cast at hlog4
    have hlog_y_ge := Real.log_le_log (half_pos hx_pos) hy_ge_half
    rw [Real.log_div hx_pos.ne' two_ne_zero] at hlog_y_ge
    linarith
  have hlog_pow : ((Real.log y) ^ k)⁻¹ ≤ (2 : ℝ) ^ (k : ℝ) * ((Real.log x) ^ k)⁻¹ := by
    rw [Real.rpow_natCast]
    refine (inv_anti₀ (pow_pos (half_pos hlog_x_pos) k)
      (pow_le_pow_left₀ (half_pos hlog_x_pos).le hlog_half k)).trans_eq ?_
    rw [div_pow, inv_div, div_eq_mul_inv]
  rw [abs_of_pos (fPowerLog_pos hy_gt_one), abs_of_pos (fPowerLog_pos hx_gt_one),
    fPowerLog_def, fPowerLog_def, div_eq_mul_inv, div_eq_mul_inv, Real.rpow_add two_pos]
  calc
    y ^ p * ((Real.log y) ^ k)⁻¹
      ≤ (2 ^ |p| * x ^ p) * ((2 : ℝ) ^ (k : ℝ) * ((Real.log x) ^ k)⁻¹) :=
      mul_le_mul hrpow hlog_pow (inv_nonneg.mpr (pow_nonneg hlog_y_pos.le k)) (by positivity)
    _ = 2 ^ |p| * (2 : ℝ) ^ (k : ℝ) * (x ^ p * ((Real.log x) ^ k)⁻¹) := by ring

/-! ### 2. Smooth monotone tail extension `fPowerLogTail` and `Assumption1` -/

/-- Explicit threshold above `exp (k / p + 1)` where `fPowerLog p k` exceeds `1`. -/
def fPowerLogThreshold (p : ℝ) (k : ℕ) : ℝ :=
  Real.exp (max (max ((k : ℝ) / p + 1) (((((k + 1).factorial : ℝ) / p ^ (k + 1)) + 1))) 1)

/-- Definitional expansion of `fPowerLogThreshold`. -/
theorem fPowerLogThreshold_def (p : ℝ) (k : ℕ) :
    fPowerLogThreshold p k =
      Real.exp (max (max ((k : ℝ) / p + 1) (((((k + 1).factorial : ℝ) / p ^ (k + 1)) + 1))) 1) := by
  rw [fPowerLogThreshold]

/-- `exp 1 ≤ fPowerLogThreshold p k` for every `p` and `k`. -/
theorem exp_one_le_fPowerLogThreshold (p : ℝ) (k : ℕ) :
    Real.exp 1 ≤ fPowerLogThreshold p k := by
  rw [fPowerLogThreshold_def]
  exact Real.exp_le_exp.mpr (le_max_right _ _)

/-- `1 < fPowerLogThreshold p k` for every `p` and `k`. -/
theorem one_lt_fPowerLogThreshold (p : ℝ) (k : ℕ) :
    1 < fPowerLogThreshold p k :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (exp_one_le_fPowerLogThreshold p k)

/-- For `p > 0`, `exp (k / p + 1) ≤ fPowerLogThreshold p k`. -/
theorem exp_div_add_one_le_fPowerLogThreshold {p : ℝ} (k : ℕ) :
    Real.exp ((k : ℝ) / p + 1) ≤ fPowerLogThreshold p k := by
  rw [fPowerLogThreshold_def]
  exact Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))

/-- At `x = fPowerLogThreshold p k` (`p > 0`), `1 < fPowerLog p k x`. -/
theorem one_lt_fPowerLog_fPowerLogThreshold {p : ℝ} (hp : 0 < p) (k : ℕ) :
    1 < fPowerLog p k (fPowerLogThreshold p k) := by
  let t : ℝ := max (max ((k : ℝ) / p + 1) (((((k + 1).factorial : ℝ) / p ^ (k + 1)) + 1))) 1
  have ht_ge1 : 1 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have ht_fac : ((k + 1).factorial : ℝ) / p ^ (k + 1) + 1 ≤ t :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp_pow_pos : 0 < p ^ (k + 1) := pow_pos hp (k + 1)
  have hcoeff : 1 < (p ^ (k + 1) / ((k + 1).factorial : ℝ)) * t := by
    have hmul : (p ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (((k + 1).factorial : ℝ) / p ^ (k + 1) + 1) ≤
        (p ^ (k + 1) / ((k + 1).factorial : ℝ)) * t :=
      mul_le_mul_of_nonneg_left ht_fac (by positivity)
    have hid : (p ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (((k + 1).factorial : ℝ) / p ^ (k + 1) + 1) =
        1 + p ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      field_simp [hfac_pos.ne', hp_pow_pos.ne']
    rw [hid] at hmul
    linarith [div_pos hp_pow_pos hfac_pos]
  have htk_pos : 0 < t ^ k := pow_pos ht_pos k
  have hpow_lt : t ^ k < (p * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    calc
      t ^ k = 1 * t ^ k := (one_mul _).symm
      _ < ((p ^ (k + 1) / ((k + 1).factorial : ℝ)) * t) * t ^ k :=
        mul_lt_mul_of_pos_right hcoeff htk_pos
      _ = (p * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [mul_pow, pow_succ]
        ring
  have hexp_ge : (p * t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (p * t) :=
    Real.pow_div_factorial_le_exp (p * t) (mul_nonneg hp.le ht_pos.le) (k + 1)
  have h_gt : t ^ k < Real.exp (p * t) := hpow_lt.trans_le hexp_ge
  rw [fPowerLogThreshold_def]
  change 1 < fPowerLog p k (Real.exp t)
  rw [fPowerLog_def, Real.log_exp, ← Real.exp_mul, mul_comm t p]
  exact (one_lt_div htk_pos).mpr h_gt

/-- Smooth, globally monotone extension of `fPowerLog p k`: constant `1` up to
`fPowerLogThreshold p k` and identically `fPowerLog p k` from `fPowerLogThreshold p k + 1` onward.
-/
def fPowerLogTail (p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 then 1
  else 1 + Real.smoothTransition (x - fPowerLogThreshold p k) * (fPowerLog p k x - 1)

/-- Definitional expansion of `fPowerLogTail`. -/
theorem fPowerLogTail_def (p : ℝ) (k : ℕ) (x : ℝ) :
    fPowerLogTail p k x =
      if x ≤ 1 then 1
      else 1 + Real.smoothTransition (x - fPowerLogThreshold p k) * (fPowerLog p k x - 1) := by
  rw [fPowerLogTail]

/-- `fPowerLogTail p k` equals `1` on `(-∞, fPowerLogThreshold p k]`. -/
theorem fPowerLogTail_eq_one_of_le (p : ℝ) (k : ℕ) {x : ℝ} (hx : x ≤ fPowerLogThreshold p k) :
    fPowerLogTail p k x = 1 := by
  rw [fPowerLogTail_def]
  split_ifs with hx1
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), zero_mul, add_zero]

/-- `fPowerLogTail p k 0 = 1`. -/
@[simp]
theorem fPowerLogTail_zero (p : ℝ) (k : ℕ) : fPowerLogTail p k 0 = 1 :=
  fPowerLogTail_eq_one_of_le p k (zero_le_one.trans (one_lt_fPowerLogThreshold p k).le)

/-- `fPowerLogTail p k` agrees identically with `fPowerLog p k` on
`[fPowerLogThreshold p k + 1, ∞)`. -/
theorem fPowerLogTail_eq_fPowerLog_of_le (p : ℝ) (k : ℕ) {x : ℝ}
    (hx : fPowerLogThreshold p k + 1 ≤ x) :
    fPowerLogTail p k x = fPowerLog p k x := by
  have hx1 : ¬ x ≤ 1 := by linarith [one_lt_fPowerLogThreshold p k]
  rw [fPowerLogTail_def, ite_eq_right hx1,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

/-- For `p > 0`, `1 ≤ fPowerLogTail p k x` everywhere on `ℝ`. -/
theorem one_le_fPowerLogTail {p : ℝ} (hp : 0 < p) (k : ℕ) (x : ℝ) :
    1 ≤ fPowerLogTail p k x := by
  rcases le_or_gt x (fPowerLogThreshold p k) with hle | hgt
  · rw [fPowerLogTail_eq_one_of_le p k hle]
  · have hx1 : ¬ x ≤ 1 := by linarith [one_lt_fPowerLogThreshold p k]
    rw [fPowerLogTail_def, ite_eq_right hx1]
    have hsm : 0 ≤ Real.smoothTransition (x - fPowerLogThreshold p k) :=
      Real.smoothTransition.nonneg _
    have hmono := (strictMonoOn_fPowerLog hp k).monotoneOn
      (exp_div_add_one_le_fPowerLogThreshold k)
      ((exp_div_add_one_le_fPowerLogThreshold k).trans hgt.le) hgt.le
    have hf1 : 0 ≤ fPowerLog p k x - 1 :=
      sub_nonneg.mpr ((one_lt_fPowerLog_fPowerLogThreshold hp k).le.trans hmono)
    linarith [mul_nonneg hsm hf1]

/-- For `p > 0`, `fPowerLogTail p k x > 0` everywhere on `ℝ`. -/
theorem fPowerLogTail_pos {p : ℝ} (hp : 0 < p) (k : ℕ) (x : ℝ) :
    0 < fPowerLogTail p k x :=
  zero_lt_one.trans_le (one_le_fPowerLogTail hp k x)

/-- `fPowerLogTail p k` is infinitely smooth on all of `ℝ`. -/
theorem contDiff_fPowerLogTail (p : ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (fPowerLogTail p k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (fPowerLogThreshold p k) with hlt | hge
  · have hev : fPowerLogTail p k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      exact fPowerLogTail_eq_one_of_le p k hy.le
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev
  · have hx1 : 1 < x := (one_lt_fPowerLogThreshold p k).trans_le hge
    let g : ℝ → ℝ :=
      fun y ↦ 1 + Real.smoothTransition (y - fPowerLogThreshold p k) * (fPowerLog p k y - 1)
    have hg : ContDiffOn ℝ n g (Set.Ioi 1) := by
      have htr : ContDiffOn ℝ n (fun y ↦ Real.smoothTransition (y - fPowerLogThreshold p k))
          (Set.Ioi 1) :=
        (Real.smoothTransition.contDiff (n := n)).comp_contDiffOn
          (contDiffOn_id.sub contDiffOn_const)
      exact contDiffOn_const.add (htr.mul ((contDiffOn_fPowerLog p k).sub contDiffOn_const))
    have hgt_at : ContDiffAt ℝ n g x := hg.contDiffAt (isOpen_Ioi.mem_nhds hx1)
    have hev : fPowerLogTail p k =ᶠ[𝓝 x] g := by
      filter_upwards [eventually_gt_nhds hx1] with y hy
      rw [fPowerLogTail_def, ite_eq_right (not_le.mpr hy)]
    exact hgt_at.congr_of_eventuallyEq hev

/-- For `p > 0`, `fPowerLogTail p k` is globally monotone on `ℝ`. -/
theorem monotone_fPowerLogTail {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Monotone (fPowerLogTail p k) := by
  intro x y hxy
  rcases le_or_gt y (fPowerLogThreshold p k) with hy | hy
  · have hx : x ≤ fPowerLogThreshold p k := hxy.trans hy
    rw [fPowerLogTail_eq_one_of_le p k hx, fPowerLogTail_eq_one_of_le p k hy]
  · rcases le_or_gt x (fPowerLogThreshold p k) with hx | hx
    · rw [fPowerLogTail_eq_one_of_le p k hx]
      exact one_le_fPowerLogTail hp k y
    · have hx1 : ¬ x ≤ 1 := by linarith [one_lt_fPowerLogThreshold p k]
      have hy1 : ¬ y ≤ 1 := by linarith [one_lt_fPowerLogThreshold p k]
      rw [fPowerLogTail_def, fPowerLogTail_def, ite_eq_right hx1, ite_eq_right hy1]
      have hx_mem : fPowerLogThreshold p k ≤ x := hx.le
      have hy_mem : fPowerLogThreshold p k ≤ y := hy.le
      have hsm_le : Real.smoothTransition (x - fPowerLogThreshold p k) ≤
          Real.smoothTransition (y - fPowerLogThreshold p k) :=
        Real.smoothTransition.monotone (sub_le_sub_right hxy _)
      have hsm_nonneg : 0 ≤ Real.smoothTransition (x - fPowerLogThreshold p k) :=
        Real.smoothTransition.nonneg _
      have hf_mono : fPowerLog p k x ≤ fPowerLog p k y :=
        (strictMonoOn_fPowerLog hp k).monotoneOn
          ((exp_div_add_one_le_fPowerLogThreshold k).trans hx_mem)
          ((exp_div_add_one_le_fPowerLogThreshold k).trans hy_mem) hxy
      have hf_x_nonneg : 0 ≤ fPowerLog p k x - 1 := by
        have hx_lo := (strictMonoOn_fPowerLog hp k).monotoneOn
          (exp_div_add_one_le_fPowerLogThreshold k)
          ((exp_div_add_one_le_fPowerLogThreshold k).trans hx_mem) hx_mem
        linarith [one_lt_fPowerLog_fPowerLogThreshold hp k]
      have hf_y_nonneg : 0 ≤ fPowerLog p k y - 1 := by linarith
      nlinarith

/-- For `p > 0`, `fPowerLogTail p k` is strictly increasing on `[fPowerLogThreshold p k + 1, ∞)`. -/
theorem strictMonoOn_fPowerLogTail {p : ℝ} (hp : 0 < p) (k : ℕ) :
    StrictMonoOn (fPowerLogTail p k) (Set.Ici (fPowerLogThreshold p k + 1)) := by
  intro x hx y hy hxy
  rw [fPowerLogTail_eq_fPowerLog_of_le p k hx, fPowerLogTail_eq_fPowerLog_of_le p k hy]
  have hsub : fPowerLogThreshold p k ≤ x := by linarith [Set.mem_Ici.mp hx]
  have hsub' : fPowerLogThreshold p k ≤ y := by linarith [Set.mem_Ici.mp hy]
  exact strictMonoOn_fPowerLog hp k
    ((exp_div_add_one_le_fPowerLogThreshold k).trans hsub)
    ((exp_div_add_one_le_fPowerLogThreshold k).trans hsub') hxy

/-- For `p > 0`, `fPowerLogTail p k x → ∞` as `x → ∞`. -/
theorem tendsto_fPowerLogTail_atTop {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Tendsto (fPowerLogTail p k) atTop atTop := by
  refine (tendsto_fPowerLog_atTop hp k).congr' ?_
  filter_upwards [eventually_ge_atTop (fPowerLogThreshold p k + 1)] with x hx
  exact (fPowerLogTail_eq_fPowerLog_of_le p k hx).symm

/-- Any positive, `C^1((0, ∞))`, eventually strictly monotone function `f` that agrees with
`fPowerLog p k` (`p > 0`) for all sufficiently large `x` satisfies `Assumption1 d f Γ` whenever
`Γ L → ∞`. -/
theorem assumption1_of_eventually_eq_fPowerLog {d : ℕ} {p : ℝ} (hp : 0 < p) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_mono : ∃ R > 0, StrictMonoOn f (Set.Ici R))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop atTop) :
    Assumption1 d f Γ := by
  rw [assumption1_def]
  refine ⟨hf_pos, hf_mono, (tendsto_fPowerLog_atTop hp k).congr' hf_eq.symm, hf_c1, hΓ, ?_, ?_⟩
  · have hf_deriv_eq : deriv f =ᶠ[atTop] deriv (fPowerLog p k) := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp hf_eq
      filter_upwards [eventually_gt_atTop M] with x hx
      have hev_nhds : f =ᶠ[𝓝 x] fPowerLog p k := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        exact hM y hy.le
      exact hev_nhds.deriv_eq
    exact (isLittleO_deriv_fPowerLog p k).congr' hf_deriv_eq.symm hf_eq.symm
  · obtain ⟨C, hC, hshift⟩ := shift_bound_fPowerLog p k (2 * (d : ℝ)) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hf_eq
    refine ⟨C, hC, ?_⟩
    filter_upwards [hshift, eventually_ge_atTop (M + 2 * (d : ℝ))] with x hx_shift hxM y hxy
    have hxm : M ≤ x := by linarith [show 0 ≤ 2 * (d : ℝ) by positivity]
    have hym : M ≤ y := by linarith [(abs_le.mp hxy).2]
    rw [hM y hym, hM x hxm]
    exact hx_shift y hxy

/-- The smooth tail extension `fPowerLogTail p k` (`p > 0`) satisfies `Assumption1 d _ Γ` whenever
`Γ L → ∞`. -/
theorem assumption1_fPowerLogTail {d : ℕ} {p : ℝ} (hp : 0 < p) (k : ℕ)
    {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop atTop) :
    Assumption1 d (fPowerLogTail p k) Γ := by
  refine assumption1_of_eventually_eq_fPowerLog hp k (fun x _ ↦ fPowerLogTail_pos hp k x)
    ⟨fPowerLogThreshold p k + 1, by linarith [one_lt_fPowerLogThreshold p k],
      strictMonoOn_fPowerLogTail hp k⟩
    (contDiff_fPowerLogTail p k (n := 1)).contDiffOn ?_ hΓ
  filter_upwards [eventually_ge_atTop (fPowerLogThreshold p k + 1)] with x hx
  exact fPowerLogTail_eq_fPowerLog_of_le p k hx

/-- Any positive `C^1((0, ∞))` function `f` with `f =ᶠ[atTop] fPowerLog p k` (`p > 0`) satisfies
`Assumption1 d f Γ` whenever `Γ L → ∞` (eventual strict monotonicity follows automatically from
`strictMonoOn_fPowerLog`). -/
theorem assumption1_of_eventuallyEq_fPowerLog {d : ℕ} {p : ℝ} (hp : 0 < p) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop atTop) :
    Assumption1 d f Γ := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hf_eq
  let R : ℝ := max M (Real.exp ((k : ℝ) / p + 1)) + 1
  have hR_pos : 0 < R := by
    have := Real.exp_pos ((k : ℝ) / p + 1)
    linarith [le_max_right M (Real.exp ((k : ℝ) / p + 1))]
  have hR_mono : StrictMonoOn f (Set.Ici R) := by
    intro x hx y hy hxy
    have hxM : M ≤ x := by linarith [le_max_left M (Real.exp ((k : ℝ) / p + 1)), Set.mem_Ici.mp hx]
    have hyM : M ≤ y := hxM.trans hxy.le
    have hxe : Real.exp ((k : ℝ) / p + 1) ≤ x := by
      linarith [le_max_right M (Real.exp ((k : ℝ) / p + 1)), Set.mem_Ici.mp hx]
    rw [hM x hxM, hM y hyM]
    exact strictMonoOn_fPowerLog hp k hxe (hxe.trans hxy.le) hxy
  exact assumption1_of_eventually_eq_fPowerLog hp k hf_pos ⟨R, hR_pos, hR_mono⟩ hf_c1 hf_eq hΓ

/-- For `p > 0` and `k ≥ 1`, `fPowerLog p k` blows up as `x → 1⁺`, so no continuous (in particular
no `C^1`) function on `(0, ∞)` agrees with `fPowerLog p k` on `(1, ∞)` (`main.tex` lines 423,
589–594). -/
theorem not_exists_continuousOn_Ioi_eqOn_fPowerLog {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioi 0) ∧ Set.EqOn g (fPowerLog p k) (Set.Ioi 1) := by
  rintro ⟨g, hg_cont, hg_eq⟩
  let u : ℕ → ℝ := fun n ↦ Real.exp (1 / ((n : ℝ) + 1))
  have hu_gt1 (n : ℕ) : 1 < u n := Real.one_lt_exp_iff.mpr (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Real.exp_zero, Function.comp_def, u] using (Real.continuous_exp.tendsto 0).comp hinv
  have hg_at1 : ContinuousAt g 1 := hg_cont.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hg_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g 1)) := hg_at1.tendsto.comp hu_lim
  have hf_lim : Tendsto (fun n ↦ fPowerLog p k (u n)) atTop (𝓝 (g 1)) :=
    hg_lim.congr fun n ↦ hg_eq (hu_gt1 n)
  have hf_top : Tendsto (fun n ↦ fPowerLog p k (u n)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    dsimp only [u]
    rw [fPowerLog_def, Real.log_exp, one_div, inv_pow, div_inv_eq_mul]
    have hexp_ge1 : 1 ≤ (Real.exp ((n : ℝ) + 1)⁻¹) ^ p :=
      Real.one_le_rpow (Real.one_lt_exp_iff.mpr (by positivity)).le hp.le
    have hpow_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ k :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) k]
  exact not_tendsto_atTop_of_tendsto_nhds hf_lim hf_top

/-- For `p > 0`, `1 / fPowerLog p 0 (1 / 2) = 2 ^ p > 1`, so no probability measure `μ` on `ℝ`
satisfies `HasTailInv μ (fPowerLog p 0)` on all of `(0, ∞)` (`main.tex` lines 354, 589–594). -/
theorem not_exists_prob_hasTailInv_fPowerLog_zero {p : ℝ} (hp : 0 < p) :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasTailInv μ (fPowerLog p 0) := by
  rintro ⟨μ, hprob, htail⟩
  have h12 : (1 / 2 : ℝ) > 0 := by norm_num
  have hmeas : μ.real (Set.Ici (1 / 2 : ℝ)) = 1 / fPowerLog p 0 (1 / 2) :=
    (hasTailInv_def μ (fPowerLog p 0)).mp htail (1 / 2) h12
  have hle1 : μ.real (Set.Ici (1 / 2 : ℝ)) ≤ 1 := measureReal_le_one
  have hf_lt1 : fPowerLog p 0 (1 / 2) < 1 := by
    rw [fPowerLog_def, pow_zero, div_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hf_pos : 0 < fPowerLog p 0 (1 / 2) := by
    rw [fPowerLog_def, pow_zero, div_one]
    exact Real.rpow_pos_of_pos h12 p
  have hgt1 : 1 < 1 / fPowerLog p 0 (1 / 2) := one_lt_one_div hf_pos hf_lt1
  linarith

/-! ### 3. Inverse asymptotics and `hLogPow` -/

/-- Any eventual right inverse `g` of `fPowerLog p k` bounded away from `1` (`R ≤ g z` for some
`R > 1`) diverges to `∞`. -/
theorem tendsto_fPowerLogInv_atTop {p : ℝ} {k : ℕ} {g : ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ᶠ z in Filter.atTop, R ≤ g z ∧ fPowerLog p k (g z) = z) :
    Tendsto g atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B := max b R
  have hB_ge_b : b ≤ B := le_max_left _ _
  have hcont : ContinuousOn (fPowerLog p k) (Set.Icc R B) :=
    (contDiffOn_fPowerLog p k (n := 1)).continuousOn.mono fun x hx ↦ hR.trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.mp hg
  refine ⟨max z₀ (M + 1), fun z hz ↦ ?_⟩
  have hz_ge_z₀ : z₀ ≤ z := le_trans (le_max_left _ _) hz
  have hz_gt_M : M < z := by linarith [le_trans (le_max_right z₀ (M + 1)) hz]
  obtain ⟨hgR, hgf⟩ := hz₀ z hz_ge_z₀
  by_contra hlt
  push Not at hlt
  have hmem : g z ∈ Set.Icc R B := ⟨hgR, hlt.le.trans hB_ge_b⟩
  have hbound := hM (g z) hmem
  rw [Real.norm_eq_abs, abs_of_pos (fPowerLog_pos (hR.trans_le hgR)), hgf] at hbound
  linarith

/-- First-order logarithmic asymptotic `Real.log (g z) / Real.log z → 1 / p` for any eventual
right inverse `g` of `fPowerLog p k` with `R ≤ g z` (`R > 1`). -/
theorem tendsto_log_fPowerLogInv_div_log {p : ℝ} (hp : 0 < p) {k : ℕ} {g : ℝ → ℝ}
    {R : ℝ} (hR : 1 < R) (hg : ∀ᶠ z in Filter.atTop, R ≤ g z ∧ fPowerLog p k (g z) = z) :
    Tendsto (fun z ↦ Real.log (g z) / Real.log z) atTop (𝓝 (1 / p)) := by
  have hg_top := tendsto_fPowerLogInv_atTop hR hg
  have hlog_g_top : Tendsto (fun z ↦ Real.log (g z)) atTop atTop :=
    Real.tendsto_log_atTop.comp hg_top
  have hdiv_zero : Tendsto (fun y : ℝ ↦ (k : ℝ) * Real.log y / y) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (k : ℝ))
  have hcomp : Tendsto (fun z ↦ p - (k : ℝ) * Real.log (Real.log (g z)) / Real.log (g z))
      atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.sub (hdiv_zero.comp hlog_g_top)
  have hinv : Tendsto (fun z ↦ (p - (k : ℝ) * Real.log (Real.log (g z)) / Real.log (g z))⁻¹)
      atTop (𝓝 (1 / p)) := by
    simpa [one_div] using hcomp.inv₀ hp.ne'
  refine hinv.congr' ?_
  filter_upwards [hg, eventually_gt_atTop (1 : ℝ), hg_top.eventually_gt_atTop (Real.exp 1)]
    with z ⟨hgR, hgf⟩ hz1 hgz_e
  have hgz1 : 1 < g z := hR.trans_le hgR
  have hgz0 : 0 < g z := zero_lt_one.trans hgz1
  have hlog_z : 0 < Real.log z := Real.log_pos hz1
  have hlog_gz_gt1 : 1 < Real.log (g z) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hgz_e
  have hlog_gz0 : 0 < Real.log (g z) := zero_lt_one.trans hlog_gz_gt1
  have hid : Real.log z = p * Real.log (g z) - (k : ℝ) * Real.log (Real.log (g z)) := by
    calc
      Real.log z = Real.log (fPowerLog p k (g z)) := congrArg Real.log hgf.symm
      _ = p * Real.log (g z) - (k : ℝ) * Real.log (Real.log (g z)) := by
        rw [fPowerLog_def, Real.log_div (Real.rpow_pos_of_pos hgz0 p).ne'
          (pow_pos hlog_gz0 k).ne', Real.log_rpow hgz0, Real.log_pow]
  have hdenom : p * Real.log (g z) - (k : ℝ) * Real.log (Real.log (g z)) ≠ 0 := by
    rw [← hid]
    exact hlog_z.ne'
  rw [hid]
  field_simp [hlog_gz0.ne', hdenom]

/-- Exact second-order logarithmic asymptotic (`\label{asymptotic}`) for any eventual right inverse
`g` of `fPowerLog p k` with `R ≤ g z` (`R > 1`) when `k ≥ 1`:
`(Real.log (g z) - (1 / p) * Real.log z) / ((k / p) * Real.log (Real.log z)) → 1`. -/
theorem tendsto_log_fPowerLogInv_sub_asymptotic {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ᶠ z in Filter.atTop, R ≤ g z ∧ fPowerLog p k (g z) = z) :
    Tendsto (fun z ↦ (Real.log (g z) - (1 / p) * Real.log z) /
      (((k : ℝ) / p) * Real.log (Real.log z))) atTop (𝓝 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hratio := tendsto_log_fPowerLogInv_div_log hp hR hg
  have hlog_ratio : Tendsto (fun z ↦ Real.log (Real.log (g z) / Real.log z))
      atTop (𝓝 (Real.log (1 / p))) :=
    (Real.continuousAt_log (one_div_pos.mpr hp).ne').tendsto.comp hratio
  have hlog_log_top : Tendsto (fun z ↦ Real.log (Real.log z)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hterm : Tendsto (fun z ↦ 1 + Real.log (Real.log (g z) / Real.log z) /
      Real.log (Real.log z)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog_ratio.div_atTop hlog_log_top)
  refine hterm.congr' ?_
  filter_upwards [hg, eventually_gt_atTop (Real.exp 1)] with z ⟨hgR, hgf⟩ hz_e
  have hgz1 : 1 < g z := hR.trans_le hgR
  have hgz0 : 0 < g z := zero_lt_one.trans hgz1
  have hlog_gz0 : 0 < Real.log (g z) := Real.log_pos hgz1
  have hlog_z_gt1 : 1 < Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hz_e
  have hlog_z0 : 0 < Real.log z := zero_lt_one.trans hlog_z_gt1
  have hlog_log_z0 : 0 < Real.log (Real.log z) := Real.log_pos hlog_z_gt1
  have hid : Real.log z = p * Real.log (g z) - (k : ℝ) * Real.log (Real.log (g z)) := by
    calc
      Real.log z = Real.log (fPowerLog p k (g z)) := congrArg Real.log hgf.symm
      _ = p * Real.log (g z) - (k : ℝ) * Real.log (Real.log (g z)) := by
        rw [fPowerLog_def, Real.log_div (Real.rpow_pos_of_pos hgz0 p).ne'
          (pow_pos hlog_gz0 k).ne', Real.log_rpow hgz0, Real.log_pow]
  have hnum : Real.log (g z) - 1 / p * Real.log z =
      (k : ℝ) / p * Real.log (Real.log (g z)) := by
    rw [hid]
    field_simp [hp.ne']
    ring
  have hlog_split : Real.log (Real.log (g z)) =
      Real.log (Real.log z) + Real.log (Real.log (g z) / Real.log z) := by
    rw [Real.log_div hlog_gz0.ne' hlog_z0.ne']
    ring
  rw [hnum, hlog_split]
  have hkp : (k : ℝ) / p ≠ 0 := div_ne_zero hk_pos.ne' hp.ne'
  rw [mul_div_mul_left _ _ hkp, add_div, div_self hlog_log_z0.ne']

/-- The logarithmic-power auxiliary map `x ↦ x * (Real.log x) ^ k` from Theorem 3(2). -/
def hLogPow (k : ℕ) (x : ℝ) : ℝ :=
  x * (Real.log x) ^ k

/-- Unfolding identity for `hLogPow`. -/
theorem hLogPow_def (k : ℕ) (x : ℝ) :
    hLogPow k x = x * (Real.log x) ^ k := by
  rw [hLogPow]

@[simp]
theorem hLogPow_exp_one (k : ℕ) : hLogPow k (Real.exp 1) = Real.exp 1 := by
  simp [hLogPow_def]

/-- `hLogPow k` is strictly increasing on `[exp 1, ∞)`. -/
theorem strictMonoOn_hLogPow (k : ℕ) :
    StrictMonoOn (hLogPow k) (Set.Ici (Real.exp 1)) := by
  intro x hx y hy hxy
  rw [hLogPow_def, hLogPow_def]
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog_x_ge1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx_pos hxy
  have hpow_le : (Real.log x) ^ k ≤ (Real.log y) ^ k :=
    pow_le_pow_left₀ (by linarith) hlog_lt.le k
  have hpow_pos : 0 < (Real.log y) ^ k := pow_pos (by linarith) k
  calc
    x * (Real.log x) ^ k ≤ x * (Real.log y) ^ k :=
      mul_le_mul_of_nonneg_left hpow_le hx_pos.le
    _ < y * (Real.log y) ^ k := mul_lt_mul_of_pos_right hxy hpow_pos

/-- `hLogPow k x → ∞` as `x → ∞`. -/
theorem tendsto_hLogPow_atTop (k : ℕ) :
    Tendsto (hLogPow k) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_ Filter.tendsto_id
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  rw [hLogPow_def]
  have hx_pos : 0 ≤ x := (Real.exp_pos 1).le.trans hx
  have hlog_ge1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hpow_ge1 : 1 ≤ (Real.log x) ^ k := one_le_pow₀ hlog_ge1
  exact le_mul_of_one_le_right hx_pos hpow_ge1

/-- `hLogPow k` maps `[exp 1, ∞)` onto `[exp 1, ∞)`. -/
theorem surjOn_hLogPow (k : ℕ) :
    Set.SurjOn (hLogPow k) (Set.Ici (Real.exp 1)) (Set.Ici (Real.exp 1)) := by
  have hcont : ContinuousOn (hLogPow k) (Set.Ici (Real.exp 1)) := by
    have hlog : ContinuousOn Real.log (Set.Ici (Real.exp 1)) :=
      Real.continuousOn_log.mono fun x hx ↦ ((Real.exp_pos 1).trans_le hx).ne'
    exact continuousOn_id.mul (hlog.pow k)
  intro y hy
  have hsub := intermediate_value_Ici hcont (tendsto_hLogPow_atTop k)
  rw [hLogPow_exp_one] at hsub
  exact hsub hy

/-- The right inverse of `hLogPow k` on `[exp 1, ∞)`. -/
def hLogPowInv (k : ℕ) (y : ℝ) : ℝ :=
  Function.invFunOn (hLogPow k) (Set.Ici (Real.exp 1)) y

/-- Unfolding identity for `hLogPowInv`. -/
theorem hLogPowInv_def (k : ℕ) (y : ℝ) :
    hLogPowInv k y = Function.invFunOn (hLogPow k) (Set.Ici (Real.exp 1)) y := by
  rw [hLogPowInv]

/-- For `y ≥ exp 1`, `hLogPow k (hLogPowInv k y) = y`. -/
theorem hLogPow_hLogPowInv {k : ℕ} {y : ℝ} (hy : Real.exp 1 ≤ y) :
    hLogPow k (hLogPowInv k y) = y := by
  rw [hLogPowInv_def]
  exact Function.invFunOn_eq (surjOn_hLogPow k hy)

/-- For `y ≥ exp 1`, `exp 1 ≤ hLogPowInv k y`. -/
theorem exp_one_le_hLogPowInv {k : ℕ} {y : ℝ} (hy : Real.exp 1 ≤ y) :
    Real.exp 1 ≤ hLogPowInv k y := by
  rw [hLogPowInv_def]
  exact Function.invFunOn_mem (surjOn_hLogPow k hy)

/-- `hLogPowInv k` is the left inverse of `hLogPow k` on `[exp 1, ∞)`. -/
theorem hLogPowInv_hLogPow {k : ℕ} {x : ℝ} (hx : Real.exp 1 ≤ x) :
    hLogPowInv k (hLogPow k x) = x := by
  rw [hLogPowInv_def]
  exact (strictMonoOn_hLogPow k).injOn.leftInvOn_invFunOn hx

/-- `hLogPowInv k` is strictly increasing on `[exp 1, ∞)`. -/
theorem strictMonoOn_hLogPowInv (k : ℕ) :
    StrictMonoOn (hLogPowInv k) (Set.Ici (Real.exp 1)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_hLogPow k).monotoneOn
    (exp_one_le_hLogPowInv hy₂) (exp_one_le_hLogPowInv hy₁) hle
  rw [hLogPow_hLogPowInv hy₂, hLogPow_hLogPowInv hy₁] at hmono
  linarith

/-- `hLogPowInv k y → ∞` as `y → ∞`. -/
theorem tendsto_hLogPowInv_atTop (k : ℕ) :
    Tendsto (hLogPowInv k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B := max b (Real.exp 1)
  have hB_e : Real.exp 1 ≤ B := le_max_right _ _
  have hb_B : b ≤ B := le_max_left _ _
  refine ⟨hLogPow k B, fun y hy ↦ ?_⟩
  have he_hB : Real.exp 1 ≤ hLogPow k B := by
    rw [← hLogPow_exp_one k]
    exact (strictMonoOn_hLogPow k).monotoneOn (le_refl _) hB_e hB_e
  have hy_e : Real.exp 1 ≤ y := he_hB.trans hy
  have hle := (strictMonoOn_hLogPowInv k).monotoneOn he_hB hy_e hy
  rw [hLogPowInv_hLogPow hB_e] at hle
  exact hb_B.trans hle

/-- Critical scaling limit for Theorem 3(2): for `γ > 0`,
`Real.log (hLogPowInv k (γ * (Real.log L) ^ (k + 1))) / Real.log L → 0` as `L → ∞`. -/
theorem tendsto_log_hLogPowInv_div_log_atTop (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun L : ℕ ↦
      Real.log (hLogPowInv k (γ * (Real.log (L : ℝ)) ^ (k + 1))) / Real.log (L : ℝ))
      atTop (𝓝 0) := by
  have hlog_nat : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy_top : Tendsto (fun L : ℕ ↦ γ * (Real.log (L : ℝ)) ^ (k + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hγ ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hlog_nat)
  have hupper : Tendsto (fun L : ℕ ↦
      (Real.log γ + ((k : ℝ) + 1) * Real.log (Real.log (L : ℝ))) / Real.log (L : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log γ / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ ((k : ℝ) + 1) * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((k : ℝ) + 1)
    have hsum : Tendsto (fun x : ℝ ↦ (Real.log γ + ((k : ℝ) + 1) * Real.log x) / x)
        atTop (𝓝 0) := by
      simpa [add_div, mul_div_assoc] using h1.add h2
    exact hsum.comp hlog_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hy_top.eventually_ge_atTop (Real.exp 1),
      hlog_nat.eventually_gt_atTop 0] with L hL_y hL_log
    have hx_e : Real.exp 1 ≤ hLogPowInv k (γ * (Real.log (L : ℝ)) ^ (k + 1)) :=
      exp_one_le_hLogPowInv hL_y
    have hlog_x : 1 ≤ Real.log (hLogPowInv k (γ * (Real.log (L : ℝ)) ^ (k + 1))) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx_e
    exact div_nonneg (by linarith) hL_log.le
  · filter_upwards [hy_top.eventually_ge_atTop (Real.exp 1),
      hlog_nat.eventually_gt_atTop 0] with L hL_y hL_log
    set y := γ * (Real.log (L : ℝ)) ^ (k + 1)
    set x := hLogPowInv k y
    have hx_e : Real.exp 1 ≤ x := exp_one_le_hLogPowInv hL_y
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_e
    have hlog_x_ge1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx_e
    have hx_le_y : x ≤ y := by
      calc
        x ≤ x * (Real.log x) ^ k := le_mul_of_one_le_right hx_pos.le (one_le_pow₀ hlog_x_ge1)
        _ = hLogPow k x := (hLogPow_def k x).symm
        _ = y := hLogPow_hLogPowInv hL_y
    have hlog_le : Real.log x ≤ Real.log γ + ((k : ℝ) + 1) * Real.log (Real.log (L : ℝ)) := by
      calc
        Real.log x ≤ Real.log y := Real.log_le_log hx_pos hx_le_y
        _ = Real.log γ + Real.log ((Real.log (L : ℝ)) ^ (k + 1)) :=
          Real.log_mul hγ.ne' (pow_pos hL_log (k + 1)).ne'
        _ = Real.log γ + ((k : ℝ) + 1) * Real.log (Real.log (L : ℝ)) := by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right hlog_le hL_log.le

/-! ### 4. Geometric constants: `unitSphereArea` and `cubeRpowIntegral` -/

/-- Surface area `|S^{d-1}|` of the unit sphere in `ℝ^d`. -/
def unitSphereArea (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ

/-- Unfolding identity for `unitSphereArea`. -/
theorem unitSphereArea_def (d : ℕ) :
    unitSphereArea d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by
  rw [unitSphereArea]

/-- Relation between `unitSphereArea d` and the volume of the unit ball in `ℝ^d`. -/
theorem unitSphereArea_eq_mul_volume_ball (d : ℕ) :
    unitSphereArea d =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  rw [unitSphereArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

/-- For `d ≥ 1`, `unitSphereArea d > 0`. -/
theorem unitSphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereArea d := by
  rw [unitSphereArea_eq_mul_volume_ball]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      measure_ball_ne_top
  exact mul_pos hd_pos hball_pos

@[simp]
theorem unitSphereArea_one : unitSphereArea 1 = 2 := by
  rw [unitSphereArea_eq_mul_volume_ball, Nat.cast_one, one_mul, measureReal_def]
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  norm_num [finrank_euclideanSpace_fin]

@[simp]
theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  rw [unitSphereArea_eq_mul_volume_ball, Nat.cast_ofNat, measureReal_def,
    EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_nonneg]

/-- Integral of `(√(∑ i, y_i^2)) ^ (-s)` over the unit cube `[-1, 1]^d`. -/
def cubeRpowIntegral (d : ℕ) (s : ℝ) : ℝ :=
  ∫ y in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1),
    (Real.sqrt (∑ i : Fin d, (y i) ^ 2)) ^ (-s)

/-- Unfolding identity for `cubeRpowIntegral`. -/
theorem cubeRpowIntegral_def (d : ℕ) (s : ℝ) :
    cubeRpowIntegral d s =
      ∫ y in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1),
        (Real.sqrt (∑ i : Fin d, (y i) ^ 2)) ^ (-s) := by
  rw [cubeRpowIntegral]

private lemma norm_toLp_two_eq_sqrt {d : ℕ} (y : Fin d → ℝ) :
    ‖WithLp.toLp 2 y‖ = Real.sqrt (∑ i : Fin d, (y i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private def euclidCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-R) R}

private lemma measurableSet_euclidCube (d : ℕ) (R : ℝ) :
    MeasurableSet (euclidCube d R) := by
  have heq : euclidCube d R =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-R) R := by
    ext x
    simp [euclidCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Icc

private lemma preimage_toLp_euclidCube (d : ℕ) (R : ℝ) :
    (WithLp.toLp 2) ⁻¹' euclidCube d R =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-R) R) := by
  ext y
  simp only [Set.mem_preimage, euclidCube, Set.mem_ofPred_eq, Set.mem_univ_pi]

private lemma cubeRpowIntegral_eq_euclid (d : ℕ) (s : ℝ) :
    cubeRpowIntegral d s = ∫ x in euclidCube d 1, ‖x‖ ^ (-s) := by
  rw [cubeRpowIntegral_def, ← preimage_toLp_euclidCube d 1]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  symm
  rw [← hmp.setIntegral_preimage_emb hemb]
  have hmeas : MeasurableSet ((WithLp.toLp 2) ⁻¹' euclidCube d 1) := by
    rw [preimage_toLp_euclidCube]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine setIntegral_congr_fun hmeas fun y _ ↦ ?_
  rw [norm_toLp_two_eq_sqrt]

private lemma euclidCube_subset_ball (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    euclidCube d R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * R + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    calc
      ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := hx i
        rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact abs_le.mpr hxi)
      _ = (d : ℝ) * R ^ 2 := by simp
  have hle : Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) ≤ Real.sqrt d * R := by
    calc
      Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Real.sqrt (R ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt d * R := by rw [Real.sqrt_sq hR]
  linarith

private lemma ball_subset_euclidCube (d : ℕ) (R : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ euclidCube d R := by
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.mp (hcoord.trans hx.le)

private lemma integrableOn_norm_rpow_euclidCube {d : ℕ} {s : ℝ} (hs : s < d)
    {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-s)) (euclidCube d R) volume := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -s := by
    rw [finrank_euclideanSpace_fin]
    linarith
  exact (TauCeti.integrableOn_norm_rpow_ball hs' (R := Real.sqrt d * R + 1)).mono_set
    (euclidCube_subset_ball d hR)

@[simp]
theorem cubeRpowIntegral_zero (d : ℕ) : cubeRpowIntegral d 0 = (2 : ℝ) ^ d := by
  rw [cubeRpowIntegral_def]
  simp only [neg_zero, Real.rpow_zero, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [measureReal_def, volume_pi_pi]
  simp [Real.volume_Icc]
  norm_num

/-- One-dimensional evaluation `cubeRpowIntegral 1 s = 2 / (1 - s)` for `s < 1`. -/
theorem cubeRpowIntegral_one {s : ℝ} (hs : s < 1) :
    cubeRpowIntegral 1 s = 2 / (1 - s) := by
  have hsub : euclidCube 1 1 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext x
    simp only [euclidCube, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Fin.forall_fin_one, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Set.mem_Icc]
    rw [Real.sqrt_sq_eq_abs, abs_le]
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) < -s := by
    rw [finrank_euclideanSpace_fin, Nat.cast_one]
    linarith
  have hae : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 : Set _) =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := Metric.closedBall_sdiff_ball
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [hdiff]
      exact Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero
    · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  rw [cubeRpowIntegral_eq_euclid, hsub, MeasureTheory.setIntegral_congr_set hae,
    TauCeti.integral_norm_rpow_ball hs' zero_le_one, finrank_euclideanSpace_fin,
    ← unitSphereArea_eq_mul_volume_ball 1, unitSphereArea_one, Nat.cast_one, Real.one_rpow]
  ring

/-- For `s < d`, the unit ball integral is at most `cubeRpowIntegral d s`. -/
theorem unitSphereArea_div_le_cubeRpowIntegral {d : ℕ} {s : ℝ} (hs : s < d) :
    unitSphereArea d / ((d : ℝ) - s) ≤ cubeRpowIntegral d s := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -s := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hball : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ (-s) =
      unitSphereArea d / ((d : ℝ) - s) := by
    rw [TauCeti.integral_norm_rpow_ball hs' zero_le_one, finrank_euclideanSpace_fin,
      ← unitSphereArea_eq_mul_volume_ball d, Real.one_rpow]
    ring
  rw [cubeRpowIntegral_eq_euclid, ← hball]
  exact setIntegral_mono_set (integrableOn_norm_rpow_euclidCube hs zero_le_one)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)
    (Eventually.of_forall (ball_subset_euclidCube d 1))

/-- For `d ≥ 1` and `s < d`, `cubeRpowIntegral d s > 0`. -/
theorem cubeRpowIntegral_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s < d) :
    0 < cubeRpowIntegral d s := by
  have hpos : 0 < unitSphereArea d / ((d : ℝ) - s) :=
    div_pos (unitSphereArea_pos hd) (sub_pos.mpr hs)
  exact hpos.trans_le (unitSphereArea_div_le_cubeRpowIntegral hs)

/-- Strict inequality `unitSphereArea d / (d - s) < cubeRpowIntegral d s` in dimensions `d ≥ 2`
for `s < d` (since the corners of `[-1, 1]^d` lie strictly outside the unit ball). -/
theorem unitSphereArea_div_lt_cubeRpowIntegral {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s < d) :
    unitSphereArea d / ((d : ℝ) - s) < cubeRpowIntegral d s := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -s := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hBQ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ euclidCube d 1 :=
    ball_subset_euclidCube d 1
  have hintQ :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-s)) (euclidCube d 1) volume :=
    integrableOn_norm_rpow_euclidCube hs zero_le_one
  have hsplit :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ (-s) ∂volume +
        ∫ x in euclidCube d 1 \ Metric.ball 0 1, ‖x‖ ^ (-s) ∂volume =
      ∫ x in euclidCube d 1, ‖x‖ ^ (-s) ∂volume := by
    have h := integral_inter_add_sdiff
      (t := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) measurableSet_ball hintQ
    rwa [Set.inter_eq_self_of_subset_right hBQ] at h
  have hpos_diff : 0 < ∫ x in euclidCube d 1 \ Metric.ball 0 1, ‖x‖ ^ (-s) ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) _) (hintQ.mono_set Set.sdiff_subset)]
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∀ i : Fin d, x i ∈ Set.Ioo (3 / 4 : ℝ) 1}
    have hU_open : IsOpen U := by
      have heq :
          U = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioo (3 / 4) 1 := by
        ext x
        simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (7 / 8 : ℝ))
    have hx₀ : x₀ ∈ U := fun _ ↦ ⟨by norm_num, by norm_num⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀⟩
    refine hU_pos.trans_le (measure_mono fun x hx ↦ ?_)
    have hx_norm_sq : 1 < ∑ i : Fin d, ‖x i‖ ^ 2 := by
      have hsum : (d : ℝ) * (3 / 4 : ℝ) ^ 2 ≤ ∑ i : Fin d, ‖x i‖ ^ 2 := by
        calc
          (d : ℝ) * (3 / 4 : ℝ) ^ 2 = ∑ _i : Fin d, (3 / 4 : ℝ) ^ 2 := by simp
          _ ≤ ∑ i : Fin d, ‖x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi := (hx i).1
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (by linarith) hxi.le
      have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hx_norm_gt1 : 1 < ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.lt_sqrt zero_le_one).mpr (by simpa using hx_norm_sq)
    refine ⟨?_, ⟨fun i ↦ ⟨by linarith [(hx i).1], (hx i).2.le⟩, ?_⟩⟩
    · rw [Function.mem_support]
      exact (Real.rpow_pos_of_pos (zero_lt_one.trans hx_norm_gt1) (-s)).ne'
    · rw [Metric.mem_ball, dist_zero_right]
      linarith
  have hball : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ (-s) ∂volume =
      unitSphereArea d / ((d : ℝ) - s) := by
    rw [TauCeti.integral_norm_rpow_ball hs' zero_le_one, finrank_euclideanSpace_fin,
      ← unitSphereArea_eq_mul_volume_ball d, Real.one_rpow]
    ring
  have hcube := cubeRpowIntegral_eq_euclid d s
  linarith [hsplit, hpos_diff, hball, hcube]

end Papers.arxiv_2204_13947
