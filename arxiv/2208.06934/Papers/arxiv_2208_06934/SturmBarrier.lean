module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Papers.arxiv_2208_06934.ODEComparison

/-!
# Section 3 Sturm/Wronskian Lower Barrier Comparison (Lemma 3.5)

This module formalizes the explicit hyperbolic-coordinate lower barrier and Sturm/Wronskian
positivity and nonvanishing comparison from Lemma 3.5 of *Families of Homomorphic Mappings in
the Polydisk* (Martin Chuaqui and Rodrigo Hernández, `arXiv:2208.06934`), proved in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.lowerBarrierHyperbolic`,
  `Papers.arxiv_2208_06934.lowerBarrierSol`,
  `Papers.arxiv_2208_06934.lowerBarrierRadius`: explicit hyperbolic-coordinate barrier solving
  `y'' + ε / (1 - t^2)^2 * y = -δ / (1 - t^2)^2 * ((1 + t) / (1 - t))^γ` and positive
  nonvanishing radius `r₀ ∈ (0, 1)`.
* `Papers.arxiv_2208_06934.sturm_lower_barrier_integral`,
  `Papers.arxiv_2208_06934.sturm_lower_barrier_hasDerivWithinAt`,
  `Papers.arxiv_2208_06934.complex_radial_lower_barrier`: Sturm/Wronskian lower comparison
  and complex radial nonvanishing theorem on `[0, r₀]`.

## Formalization Notes

* Line 624 of `main.tex` omits the square in `-δ / (1 - t^2)` in the display for `y`, whereas
  lines 616, 620, and 632 use the true `(1 - t^2)^2` denominator.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06934

open Filter MeasureTheory Metric Set
open scoped NNReal Topology intervalIntegral

/-- Elementary derivative of `Real.artanh` on `Ioo (-1) 1`. -/
private lemma hasDerivAt_artanh' {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith [ht.1]
  have h1m : 0 < 1 - t := by linarith [ht.2]
  have h1sq : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun s ↦ 1 / 2 * (Real.log (1 + s) - Real.log (1 - s)))
      (1 / (1 - t ^ 2)) t := by
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact (hsub.log h1m.ne').congr_deriv (by ring)
    refine ((hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1sq]
    ring
  have hev : (fun s ↦ 1 / 2 * (Real.log (1 + s) - Real.log (1 - s))) =ᶠ[𝓝 t] Real.artanh := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs1p : 0 < 1 + s := by linarith [hs.1]
    have hs1m : 0 < 1 - s := by linarith [hs.2]
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hs), Real.log_div hs1p.ne' hs1m.ne']
  exact hlog.congr_of_eventuallyEq hev.symm

/-- Hyperbolic-coordinate lower barrier `H(s)` solving `H'' + (ε + 1) H = -2 δ exp (2 γ s)`
with `H 0 = 1` and `H' 0 = 0` for `0 < ε + 1`. -/
@[expose, nolint defsWithUnderscore]
def lowerBarrierHyperbolic (ε δ γ s : ℝ) : ℝ :=
  let k := Real.sqrt (ε + 1)
  Real.cos (k * s) -
    (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
      (Real.exp (2 * γ * s) - Real.cos (k * s) - (2 * γ / k) * Real.sin (k * s))

/-- Explicit defining formula for `lowerBarrierHyperbolic`. -/
theorem lowerBarrierHyperbolic_def (ε δ γ s : ℝ) :
    lowerBarrierHyperbolic ε δ γ s =
      let k := Real.sqrt (ε + 1)
      Real.cos (k * s) -
        (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
          (Real.exp (2 * γ * s) - Real.cos (k * s) - (2 * γ / k) * Real.sin (k * s)) := rfl

/-- Explicit `t`-coordinate lower barrier `y(t) = √(1 - t ^ 2) * H (artanh t)` satisfying
`y'' + (ε + 2) / (1 - t ^ 2) ^ 2 * y =`
`-2 δ √(1 - t ^ 2) / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ` on `(-1, 1)`. -/
@[expose, nolint defsWithUnderscore]
def lowerBarrierSol (ε δ γ t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) * lowerBarrierHyperbolic ε δ γ (Real.artanh t)

/-- Explicit defining formula for `lowerBarrierSol`. -/
theorem lowerBarrierSol_def (ε δ γ t : ℝ) :
    lowerBarrierSol ε δ γ t =
      Real.sqrt (1 - t ^ 2) * lowerBarrierHyperbolic ε δ γ (Real.artanh t) := rfl

/-- Explicit positive radius `r₀ ∈ (0, 1 / 2]` on which `lowerBarrierSol ε δ γ > 0`
whenever `0 < ε + 1`, `0 ≤ δ`, and `0 ≤ γ`. -/
@[expose, nolint defsWithUnderscore]
def lowerBarrierRadius (ε δ γ : ℝ) : ℝ :=
  let k := Real.sqrt (ε + 1)
  let M := (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) + 1
  let s₀ := min (Real.log 3 / 2)
    (min (1 / (2 * k))
      (min (1 / (2 * k * Real.sqrt (M + 1)))
        (Real.log (1 + 1 / (4 * M)) / (2 * |γ| + 1))))
  Real.tanh s₀

/-- Explicit formula for `lowerBarrierRadius`. -/
theorem lowerBarrierRadius_def (ε δ γ : ℝ) :
    lowerBarrierRadius ε δ γ =
      let k := Real.sqrt (ε + 1)
      let M := (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) + 1
      let s₀ := min (Real.log 3 / 2)
        (min (1 / (2 * k))
          (min (1 / (2 * k * Real.sqrt (M + 1)))
            (Real.log (1 + 1 / (4 * M)) / (2 * |γ| + 1))))
      Real.tanh s₀ := rfl

private lemma lowerBarrierHyperbolic_zero_and_deriv {ε : ℝ} (hε : 0 < ε + 1) (δ γ : ℝ) :
    lowerBarrierHyperbolic ε δ γ 0 = 1 ∧
      HasDerivAt (lowerBarrierHyperbolic ε δ γ) 0 0 := by
  set k := Real.sqrt (ε + 1)
  have hk_ne : k ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  set D := (2 * γ) ^ 2 + k ^ 2
  have hD_pos : 0 < D := by positivity
  refine ⟨by simp [lowerBarrierHyperbolic], ?_⟩
  have hd_cos : HasDerivAt (fun s ↦ Real.cos (k * s)) 0 0 := by
    have h := (Real.hasDerivAt_cos (k * 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_mul k)
    refine h.congr_deriv ?_
    simp
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (2 * γ * s)) (2 * γ) 0 := by
    have h := (Real.hasDerivAt_exp (2 * γ * 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_mul (2 * γ))
    refine h.congr_deriv ?_
    simp
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (k * s)) k 0 := by
    have h := (Real.hasDerivAt_sin (k * 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_mul k)
    refine h.congr_deriv ?_
    simp
  have hd_sub := (hd_exp.fun_sub hd_cos).fun_sub (hd_sin.const_mul (2 * γ / k))
  have hd_all := hd_cos.fun_sub (hd_sub.const_mul ((2 * δ) / D))
  refine hd_all.congr_deriv ?_
  field_simp [hD_pos.ne', hk_ne]
  ring

private lemma lowerBarrierHyperbolic_hasDerivAt {ε : ℝ} (hε : 0 < ε + 1) (δ γ s : ℝ) :
    let k := Real.sqrt (ε + 1)
    let H := lowerBarrierHyperbolic ε δ γ
    let H' := fun τ ↦
      -k * Real.sin (k * τ) -
        (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
          (2 * γ * Real.exp (2 * γ * τ) + k * Real.sin (k * τ) - 2 * γ * Real.cos (k * τ))
    HasDerivAt H (H' s) s ∧
      HasDerivAt H' (-(k ^ 2 * H s + 2 * δ * Real.exp (2 * γ * s))) s := by
  set k := Real.sqrt (ε + 1)
  have hk_ne : k ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  set D := (2 * γ) ^ 2 + k ^ 2
  have hD_pos : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hcos : ∀ τ : ℝ, HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * τ) * k) τ :=
    fun τ ↦ ((Real.hasDerivAt_cos (k * τ)).comp τ ((hasDerivAt_id τ).const_mul k)).congr_deriv
      (by simp)
  have hexp : ∀ τ : ℝ, HasDerivAt (fun x ↦ Real.exp (2 * γ * x))
      (Real.exp (2 * γ * τ) * (2 * γ)) τ := fun τ ↦
    ((Real.hasDerivAt_exp (2 * γ * τ)).comp τ ((hasDerivAt_id τ).const_mul (2 * γ))).congr_deriv
      (by simp)
  have hsin : ∀ τ : ℝ, HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * τ) * k) τ :=
    fun τ ↦ ((Real.hasDerivAt_sin (k * τ)).comp τ ((hasDerivAt_id τ).const_mul k)).congr_deriv
      (by simp)
  have hd1 : HasDerivAt (lowerBarrierHyperbolic ε δ γ)
      (-k * Real.sin (k * s) -
        (2 * δ) / D * (2 * γ * Real.exp (2 * γ * s) + k * Real.sin (k * s) -
          2 * γ * Real.cos (k * s))) s := by
    have hcomb := (hcos s).fun_sub
      ((((hexp s).fun_sub (hcos s)).fun_sub ((hsin s).const_mul (2 * γ / k))).const_mul
        ((2 * δ) / D))
    refine hcomb.congr_deriv ?_
    field_simp [hD_ne, hk_ne]
    ring
  refine ⟨hd1, ?_⟩
  have hd2 := (((hsin s).const_mul (-k)).fun_sub
    (((((hexp s).const_mul (2 * γ)).fun_add ((hsin s).const_mul k)).fun_sub
      ((hcos s).const_mul (2 * γ))).const_mul ((2 * δ) / D)))
  refine hd2.congr_deriv ?_
  dsimp only [lowerBarrierHyperbolic]
  have hD_eq : D = (2 * γ) ^ 2 + k ^ 2 := rfl
  change -k * (Real.cos (k * s) * k) -
      2 * δ / D * (2 * γ * (Real.exp (2 * γ * s) * (2 * γ)) + k * (Real.cos (k * s) * k) -
        2 * γ * (-Real.sin (k * s) * k)) =
    -(k ^ 2 * (Real.cos (k * s) - 2 * δ / ((2 * γ) ^ 2 + k ^ 2) *
        (Real.exp (2 * γ * s) - Real.cos (k * s) - 2 * γ / k * Real.sin (k * s))) +
      2 * δ * Real.exp (2 * γ * s))
  rw [hD_eq]
  have hD_ne' : (2 * γ) ^ 2 + k ^ 2 ≠ 0 := hD_ne
  field_simp [hD_ne', hk_ne]
  ring

/-- `lowerBarrierRadius ε δ γ` lies in `(0, 1 / 2]` when `0 < ε + 1`, `0 ≤ δ`, and `0 ≤ γ`,
and `lowerBarrierSol ε δ γ t` is strictly positive on `[0, lowerBarrierRadius ε δ γ]`. -/
theorem lowerBarrierRadius_mem_Ioo_and_pos {ε δ γ : ℝ} (hε : 0 < ε + 1) (hδ : 0 ≤ δ)
    (hγ : 0 ≤ γ) :
    lowerBarrierRadius ε δ γ ∈ Ioc (0 : ℝ) (1 / 2) ∧
      ∀ t ∈ Icc (0 : ℝ) (lowerBarrierRadius ε δ γ), 0 < lowerBarrierSol ε δ γ t := by
  set k := Real.sqrt (ε + 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hε
  set M := (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) + 1
  have hM_ge : 1 ≤ M :=
    le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two hδ) (by positivity))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  set s₀ := min (Real.log 3 / 2)
    (min (1 / (2 * k))
      (min (1 / (2 * k * Real.sqrt (M + 1)))
        (Real.log (1 + 1 / (4 * M)) / (2 * |γ| + 1))))
  have hs₀_pos : 0 < s₀ := by
    have h0 : 0 < Real.log 3 / 2 := div_pos (Real.log_pos (by norm_num)) zero_lt_two
    have h1 : 0 < 1 / (2 * k) := by positivity
    have h2 : 0 < 1 / (2 * k * Real.sqrt (M + 1)) := by positivity
    have hlog_pos : 0 < Real.log (1 + 1 / (4 * M)) :=
      Real.log_pos (by linarith [show 0 < 1 / (4 * M) by positivity])
    have h3 : 0 < Real.log (1 + 1 / (4 * M)) / (2 * |γ| + 1) := div_pos hlog_pos (by positivity)
    exact lt_min h0 (lt_min h1 (lt_min h2 h3))
  have hr₀_pos : 0 < Real.tanh s₀ := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono hs₀_pos
  have hr₀_le_half : Real.tanh s₀ ≤ 1 / 2 := by
    have h_le : s₀ ≤ Real.log 3 / 2 := min_le_left _ _
    have h_mono : Real.tanh s₀ ≤ Real.tanh (Real.log 3 / 2) :=
      Real.tanh_strictMono.monotone h_le
    have htanh_log3 : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
      have hexp : Real.exp (Real.log 3 / 2) = Real.sqrt 3 := by
        rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log (by norm_num),
          Real.sqrt_eq_rpow]
        norm_num
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hexp]
      field_simp [hne]
      rw [hsq]
      norm_num
    exact h_mono.trans_eq htanh_log3
  have hr₀_lt : Real.tanh s₀ < 1 := hr₀_le_half.trans_lt (by norm_num)
  refine ⟨⟨hr₀_pos, hr₀_le_half⟩, fun t ht ↦ ?_⟩
  have ht_r0 : t ≤ Real.tanh s₀ := ht.2
  have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht_r0.trans_lt hr₀_lt⟩
  have h1_sub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_ioo.1, ht_ioo.2]
  set s := Real.artanh t
  have hs_nn : 0 ≤ s := Real.artanh_nonneg ht.1
  have hs_le : s ≤ s₀ := by
    rw [← Real.artanh_tanh s₀]
    exact (Real.artanh_le_artanh_iff ht_ioo
      ⟨Real.neg_one_lt_tanh s₀, Real.tanh_lt_one s₀⟩).mpr ht_r0
  have hks_le1 : k * s ≤ 1 / 2 := by
    calc k * s ≤ k * s₀ := mul_le_mul_of_nonneg_left hs_le hk_pos.le
      _ ≤ k * (1 / (2 * k)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hk_pos.le
      _ = 1 / 2 := by field_simp [hk_pos.ne']
  have hks_le2 : k * s ≤ 1 / (2 * Real.sqrt (M + 1)) := by
    calc k * s ≤ k * s₀ := mul_le_mul_of_nonneg_left hs_le hk_pos.le
      _ ≤ k * (1 / (2 * k * Real.sqrt (M + 1))) :=
          mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hk_pos.le
      _ = 1 / (2 * Real.sqrt (M + 1)) := by field_simp [hk_pos.ne']
  have hks_nn : 0 ≤ k * s := mul_nonneg hk_pos.le hs_nn
  have hcos_lower : 1 - (k * s) ^ 2 / 2 ≤ Real.cos (k * s) := by
    have hsin_le : ∀ v ∈ Icc (0 : ℝ) (k * s), Real.sin v ≤ v := fun v hv ↦ Real.sin_le hv.1
    have hftc : Real.cos (k * s) - 1 = ∫ v in (0 : ℝ)..(k * s), (-Real.sin v) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ ↦ Real.hasDerivAt_cos v) (Real.continuous_sin.neg.intervalIntegrable 0 (k * s))
      simpa using this.symm
    have hint_id : ∫ v in (0 : ℝ)..(k * s), v = (k * s) ^ 2 / 2 := by
      have hdv : ∀ v ∈ uIcc (0 : ℝ) (k * s),
          HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (id v) v := fun v _ ↦ by
        simpa using (((hasDerivAt_id v).pow 2).div_const 2).congr_deriv (by simp [id_eq])
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
        (continuous_id.intervalIntegrable 0 (k * s))
      simpa using this
    have hint_le : ∫ v in (0 : ℝ)..(k * s), Real.sin v ≤ (k * s) ^ 2 / 2 := by
      calc ∫ v in (0 : ℝ)..(k * s), Real.sin v
          ≤ ∫ v in (0 : ℝ)..(k * s), v :=
            intervalIntegral.integral_mono_on hks_nn
              (Real.continuous_sin.intervalIntegrable 0 (k * s))
              (continuous_id.intervalIntegrable 0 (k * s)) hsin_le
        _ = (k * s) ^ 2 / 2 := hint_id
    linarith [show ∫ v in (0 : ℝ)..(k * s), (-Real.sin v) = -∫ v in (0 : ℝ)..(k * s), Real.sin v by
      rw [intervalIntegral.integral_neg]]
  have hks_sq1 : (k * s) ^ 2 ≤ 1 / 4 := by nlinarith
  have hcos_ge78 : 7 / 8 ≤ Real.cos (k * s) := by linarith
  have hks_sq2 : (k * s) ^ 2 ≤ 1 / (4 * (M + 1)) := by
    have hsqrt_pos : 0 < Real.sqrt (M + 1) := by positivity
    have hsq : Real.sqrt (M + 1) ^ 2 = M + 1 := Real.sq_sqrt (by linarith)
    have h2 : (1 / (2 * Real.sqrt (M + 1))) ^ 2 = 1 / (4 * (M + 1)) := by
      rw [div_pow, one_pow, mul_pow, hsq]; ring
    have h1 : (k * s) ^ 2 ≤ (1 / (2 * Real.sqrt (M + 1))) ^ 2 :=
      sq_le_sq' (by linarith) hks_le2
    linarith
  have h_one_sub_cos : 1 - Real.cos (k * s) ≤ 1 / (8 * (M + 1)) := by
    calc 1 - Real.cos (k * s) ≤ (k * s) ^ 2 / 2 := by linarith
      _ ≤ (1 / (4 * (M + 1))) / 2 := div_le_div_of_nonneg_right hks_sq2 (by norm_num)
      _ = 1 / (8 * (M + 1)) := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
  have hsin_nn : 0 ≤ Real.sin (k * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hks_nn (by linarith [Real.two_le_pi])
  have h_exp_bound : Real.exp (2 * γ * s) - 1 ≤ 1 / (4 * M) := by
    have h2γs_le : 2 * γ * s ≤ Real.log (1 + 1 / (4 * M)) := by
      have h1 : 2 * γ * s ≤ 2 * |γ| * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self γ) zero_le_two) hs_nn
      have h2 : 2 * |γ| * s ≤ (2 * |γ| + 1) * s₀ := by
        nlinarith [abs_nonneg γ, hs_nn, hs_le]
      have h3 : (2 * |γ| + 1) * s₀ ≤ Real.log (1 + 1 / (4 * M)) := by
        calc (2 * |γ| + 1) * s₀
            ≤ (2 * |γ| + 1) * (Real.log (1 + 1 / (4 * M)) / (2 * |γ| + 1)) :=
              mul_le_mul_of_nonneg_left
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
                (by positivity)
          _ = Real.log (1 + 1 / (4 * M)) := by
              have hden : (2 * |γ| + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hden]
      linarith
    have h_exp := Real.exp_le_exp.mpr h2γs_le
    rw [Real.exp_log (by positivity)] at h_exp
    linarith
  have hcoeff_nn : 0 ≤ (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) := div_nonneg (by positivity) (by positivity)
  have hcoeff_le : (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) ≤ M := by dsimp [M]; linarith
  have h_sin_term_nn : 0 ≤ (2 * γ / k) * Real.sin (k * s) := by positivity
  have h_bracket_le :
      Real.exp (2 * γ * s) - Real.cos (k * s) - (2 * γ / k) * Real.sin (k * s) ≤
        1 / (4 * M) + 1 / (8 * (M + 1)) := by
    linarith
  have h_prod_le :
      (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
          (Real.exp (2 * γ * s) - Real.cos (k * s) - (2 * γ / k) * Real.sin (k * s)) ≤
        M * (1 / (4 * M) + 1 / (8 * (M + 1))) := by
    have hmax_pos : 0 ≤ 1 / (4 * M) + 1 / (8 * (M + 1)) := by positivity
    calc (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
          (Real.exp (2 * γ * s) - Real.cos (k * s) - (2 * γ / k) * Real.sin (k * s))
        ≤ (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) * (1 / (4 * M) + 1 / (8 * (M + 1))) :=
            mul_le_mul_of_nonneg_left h_bracket_le hcoeff_nn
      _ ≤ M * (1 / (4 * M) + 1 / (8 * (M + 1))) :=
            mul_le_mul_of_nonneg_right hcoeff_le hmax_pos
  have hM_bound : M * (1 / (4 * M) + 1 / (8 * (M + 1))) ≤ 3 / 8 := by
    have h1 : M * (1 / (4 * M)) = 1 / 4 := by field_simp [hM_pos.ne']
    have h2 : M * (1 / (8 * (M + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hH_ge : 1 / 2 ≤ lowerBarrierHyperbolic ε δ γ s := by
    dsimp only [lowerBarrierHyperbolic]
    linarith
  exact mul_pos (Real.sqrt_pos.mpr h1_sub_pos) (by linarith)

/-- Exact ODE verification for `lowerBarrierSol ε δ γ` on `Ioo (-1) 1`:
`y 0 = 1`, `y' 0 = 0`, and
`y'' t = -((ε + 2) / (1 - t ^ 2) ^ 2 * y t) -`
`2 * δ * √(1 - t ^ 2) / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ`. -/
theorem lowerBarrierSol_hasDerivAt {ε : ℝ} (hε : 0 < ε + 1) (δ γ : ℝ) :
    let y := lowerBarrierSol ε δ γ
    let k := Real.sqrt (ε + 1)
    let H := lowerBarrierHyperbolic ε δ γ
    let H' := fun τ ↦
      -k * Real.sin (k * τ) -
        (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
          (2 * γ * Real.exp (2 * γ * τ) + k * Real.sin (k * τ) - 2 * γ * Real.cos (k * τ))
    let y' := fun t : ℝ ↦
      (-t * H (Real.artanh t) + H' (Real.artanh t)) / Real.sqrt (1 - t ^ 2)
    y 0 = 1 ∧ y' 0 = 0 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt y (y' t) t ∧
        HasDerivAt y'
          (-((ε + 2) / (1 - t ^ 2) ^ 2 * y t) -
            (2 * δ * Real.sqrt (1 - t ^ 2)) / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ) t := by
  intro y k H H' y'
  have hH0 := lowerBarrierHyperbolic_zero_and_deriv hε δ γ
  have hk_ne : k ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hH'0 : H' 0 = 0 := by
    dsimp only [H']
    simp only [mul_zero, Real.sin_zero, Real.exp_zero, Real.cos_zero]
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [y]; rw [lowerBarrierSol_def]; simp [hH0.1]
  · dsimp only [y']; simp [hH'0]
  intro t ht
  have h1_sub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1_sub_pos
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1_sub_pos.le
  have h_sqrt_d : HasDerivAt (fun x ↦ Real.sqrt (1 - x ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)
    exact (hinner.sqrt h1_sub_pos.ne').congr_deriv (by ring)
  have h_art_d : HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := hasDerivAt_artanh' ht
  have hH_d := lowerBarrierHyperbolic_hasDerivAt hε δ γ (Real.artanh t)
  have hcomp_H : HasDerivAt (fun x ↦ H (Real.artanh x)) (H' (Real.artanh t) / (1 - t ^ 2)) t := by
    have h1 := hH_d.1.comp t h_art_d
    refine h1.congr_deriv ?_
    ring
  have hy1 : HasDerivAt y (y' t) t := by
    refine (h_sqrt_d.fun_mul hcomp_H).congr_deriv ?_
    dsimp only [y']
    field_simp [hs_pos.ne']
    rw [hsq]
    ring
  refine ⟨hy1, ?_⟩
  have hcomp_H' : HasDerivAt (fun x ↦ H' (Real.artanh x))
      ((-(k ^ 2 * H (Real.artanh t) + 2 * δ * Real.exp (2 * γ * Real.artanh t))) /
        (1 - t ^ 2)) t := by
    have h1 := hH_d.2.comp t h_art_d
    refine h1.congr_deriv ?_
    ring
  have hnum_d : HasDerivAt (fun x ↦ -x * H (Real.artanh x) + H' (Real.artanh x))
      (-H (Real.artanh t) + (-t) * (H' (Real.artanh t) / (1 - t ^ 2)) +
        (-(k ^ 2 * H (Real.artanh t) + 2 * δ * Real.exp (2 * γ * Real.artanh t))) /
          (1 - t ^ 2)) t := by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have h1 : HasDerivAt (fun x ↦ -x * H (Real.artanh x))
        (-1 * H (Real.artanh t) + -t * (H' (Real.artanh t) / (1 - t ^ 2))) t :=
      hneg.fun_mul hcomp_H
    exact (h1.fun_add hcomp_H').congr_deriv (by ring)
  have hy2_raw := hnum_d.fun_div h_sqrt_d hs_pos.ne'
  refine hy2_raw.congr_deriv ?_
  have h_exp_art : Real.exp (2 * γ * Real.artanh t) = ((1 + t) / (1 - t)) ^ γ := by
    have hp : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
    have hea : Real.exp (Real.artanh t) = Real.sqrt ((1 + t) / (1 - t)) := Real.exp_artanh ht
    rw [Real.sqrt_eq_rpow] at hea
    calc Real.exp (2 * γ * Real.artanh t)
        = (Real.exp (Real.artanh t)) ^ (2 * γ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      _ = (((1 + t) / (1 - t)) ^ (1 / 2 : ℝ)) ^ (2 * γ) := by rw [hea]
      _ = ((1 + t) / (1 - t)) ^ γ := by
          rw [← Real.rpow_mul hp.le]; congr 1; ring
  have hk_sq : k ^ 2 = ε + 1 := Real.sq_sqrt hε.le
  dsimp only [y, lowerBarrierSol]
  rw [← h_exp_art]
  set sqr : ℝ := Real.sqrt (1 - t ^ 2)
  set Hval : ℝ := H (Real.artanh t)
  set H'val : ℝ := H' (Real.artanh t)
  set Eval : ℝ := Real.exp (2 * γ * Real.artanh t)
  have hs_ne : sqr ≠ 0 := hs_pos.ne'
  have h1_ne : 1 - t ^ 2 ≠ 0 := h1_sub_pos.ne'
  have hsq' : sqr ^ 2 = 1 - t ^ 2 := hsq
  calc ((-Hval + -t * (H'val / (1 - t ^ 2)) + -(k ^ 2 * Hval + 2 * δ * Eval) / (1 - t ^ 2)) * sqr -
          (-t * Hval + H'val) * (-t / sqr)) / sqr ^ 2
      = (((-Hval * (1 - t ^ 2) - t * H'val - (k ^ 2 * Hval + 2 * δ * Eval)) * sqr ^ 2 -
            (-t * Hval + H'val) * (-t) * (1 - t ^ 2)) / ((1 - t ^ 2) * sqr)) / sqr ^ 2 := by
          field_simp [hs_ne, h1_ne]
          ring
    _ = (((-Hval * (1 - t ^ 2) - t * H'val - (k ^ 2 * Hval + 2 * δ * Eval)) * (1 - t ^ 2) -
            (-t * Hval + H'val) * (-t) * (1 - t ^ 2)) / ((1 - t ^ 2) * sqr)) / (1 - t ^ 2) := by
          rw [hsq']
    _ = ((-(k ^ 2 + 1) * Hval * (1 - t ^ 2) - 2 * δ * Eval * (1 - t ^ 2)) /
            ((1 - t ^ 2) * sqr)) / (1 - t ^ 2) := by
          congr 2; ring
    _ = (-(k ^ 2 + 1) * Hval - 2 * δ * Eval) / ((1 - t ^ 2) * sqr) := by
          field_simp [hs_ne, h1_ne]
    _ = ((-(k ^ 2 + 1) * Hval - 2 * δ * Eval) * sqr ^ 2) / ((1 - t ^ 2) ^ 2 * sqr) := by
          rw [hsq']
          field_simp [hs_ne, h1_ne]
    _ = -((ε + 2) / (1 - t ^ 2) ^ 2 * (sqr * Hval)) -
          (2 * δ * sqr) / (1 - t ^ 2) ^ 2 * Eval := by
          rw [hk_sq]
          field_simp [hs_ne, h1_ne]
          ring

/-- **Sturm/Wronskian positivity lower barrier on `[0, T]`** (underlying Lemma 3.5):
if `v, v'` are continuous on `[0, T]` (`T ∈ [0, 1 / 2]`) with `v 0 ≥ 1`, `v' 0 ≥ 0`,
`lowerBarrierSol ε δ γ > 0` on `[0, T]`, and `v'` satisfies the integral differential inequality
for `(ε, δ, γ)`, then `v t ≥ lowerBarrierSol ε δ γ t > 0` for all `t ∈ [0, T]`. -/
theorem sturm_lower_barrier_integral {ε δ γ T : ℝ} (hε : 0 < ε + 1) (hδ : 0 ≤ δ) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1 / 2) {v v' : ℝ → ℝ}
    (hv' : ContinuousOn v' (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (v' t) (Icc 0 T) t)
    (hv0 : 1 ≤ v 0) (hv'0 : 0 ≤ v' 0)
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < lowerBarrierSol ε δ γ t)
    (hineq : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      -∫ τ in t₁..t₂,
          (ε / (1 - τ ^ 2) ^ 2 * v τ +
            δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) ≤
        v' t₂ - v' t₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lowerBarrierSol ε δ γ t ≤ v t ∧ 0 < v t := by
  set y := lowerBarrierSol ε δ γ
  set k := Real.sqrt (ε + 1)
  set H := lowerBarrierHyperbolic ε δ γ
  set H' := fun τ ↦
    -k * Real.sin (k * τ) -
      (2 * δ) / ((2 * γ) ^ 2 + k ^ 2) *
        (2 * γ * Real.exp (2 * γ * τ) + k * Real.sin (k * τ) - 2 * γ * Real.cos (k * τ))
  set y' : ℝ → ℝ := fun τ ↦
    (-τ * H (Real.artanh τ) + H' (Real.artanh τ)) / Real.sqrt (1 - τ ^ 2)
  have hy_all := lowerBarrierSol_hasDerivAt hε δ γ
  have hy0 : y 0 = 1 := hy_all.1
  have hy'0 : y' 0 = 0 := hy_all.2.1
  have hy_d : ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (y' τ) τ ∧
      HasDerivAt y'
        (-((ε + 2) / (1 - τ ^ 2) ^ 2 * y τ) -
          (2 * δ * Real.sqrt (1 - τ ^ 2)) / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) τ :=
    hy_all.2.2
  have hT_lt1 : T < 1 := hT1.trans_lt (by norm_num)
  have hIcc_ioo : Icc 0 T ⊆ Ioo (-1 : ℝ) 1 := fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2.trans_lt hT_lt1⟩
  have hsqrt_half : ∀ τ ∈ Icc 0 T, 1 / 2 ≤ Real.sqrt (1 - τ ^ 2) := fun τ hτ ↦ by
    have hτ_le : τ ≤ 1 / 2 := hτ.2.trans hT1
    have h1_ge : (1 / 2 : ℝ) ^ 2 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - τ ^ 2) := Real.sqrt_le_sqrt h1_ge
  have hv_cont : ContinuousOn v (Icc 0 T) := fun τ hτ ↦ (hd τ hτ).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun τ hτ ↦
    (hy_d τ (hIcc_ioo hτ)).1.continuousAt.continuousWithinAt
  have hy'_cont : ContinuousOn y' (Icc 0 T) := fun τ hτ ↦
    (hy_d τ (hIcc_ioo hτ)).2.continuousAt.continuousWithinAt
  have h1_sub_pos : ∀ τ ∈ Icc 0 T, 0 < 1 - τ ^ 2 := fun τ hτ ↦ by
    have hm := hIcc_ioo hτ; nlinarith [hm.1, hm.2]
  have hy_le_v : y t ≤ v t := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h1T : 0 < 1 - T ^ 2 := h1_sub_pos T (right_mem_Icc.mpr hT0)
    set M : ℝ := 1 + Real.sqrt |ε| / (1 - T ^ 2)
    have hM_pos : 0 < M := by positivity
    let z : ℝ → ℝ := fun s ↦ Real.cosh (M * s)
    let z' : ℝ → ℝ := fun s ↦ M * Real.sinh (M * s)
    have hz0 : z 0 = 1 := by simp [z]
    have hz'0 : z' 0 = 0 := by simp [z']
    have hz_d1 : ∀ s : ℝ, HasDerivAt z (z' s) s := fun s ↦ by
      have h := (Real.hasDerivAt_cosh (M * s)).comp s ((hasDerivAt_id s).const_mul M)
      refine h.congr_deriv ?_
      simp [z']
      ring
    have hz_d2 : ∀ s : ℝ, HasDerivAt z' (M ^ 2 * z s) s := fun s ↦ by
      have h := ((Real.hasDerivAt_sinh (M * s)).comp s ((hasDerivAt_id s).const_mul M)).const_mul M
      refine h.congr_deriv ?_
      simp [z]
      ring
    have hz_pos : ∀ s : ℝ, 0 < z s := fun s ↦ Real.cosh_pos (M * s)
    have hz_ineq : ∀ s ∈ Icc 0 T, 0 < M ^ 2 * z s + ε / (1 - s ^ 2) ^ 2 * z s := by
      intro s hs
      have h1s : 1 - T ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hM_sq : |ε| / (1 - T ^ 2) ^ 2 < M ^ 2 := by
        have h1 : Real.sqrt |ε| / (1 - T ^ 2) < M := by dsimp [M]; linarith
        have h2 : (Real.sqrt |ε| / (1 - T ^ 2)) ^ 2 < M ^ 2 :=
          sq_lt_sq' (by linarith [show 0 ≤ Real.sqrt |ε| / (1 - T ^ 2) by positivity]) h1
        rwa [div_pow, Real.sq_sqrt (abs_nonneg ε)] at h2
      have hε_bound : -(ε / (1 - s ^ 2) ^ 2) ≤ |ε| / (1 - T ^ 2) ^ 2 := by
        calc -(ε / (1 - s ^ 2) ^ 2) = (-ε) / (1 - s ^ 2) ^ 2 := by ring
          _ ≤ |ε| / (1 - s ^ 2) ^ 2 := div_le_div_of_nonneg_right (neg_le_abs ε) (sq_nonneg _)
          _ ≤ |ε| / (1 - T ^ 2) ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg ε) (sq_pos_of_pos h1T)
                (sq_le_sq' (by linarith) h1s)
      have hcoeff_pos : 0 < M ^ 2 + ε / (1 - s ^ 2) ^ 2 := by linarith
      calc 0 < (M ^ 2 + ε / (1 - s ^ 2) ^ 2) * z s := mul_pos hcoeff_pos (hz_pos s)
        _ = M ^ 2 * z s + ε / (1 - s ^ 2) ^ 2 * z s := by ring
    set η' : ℝ := η / z T
    have hη'_pos : 0 < η' := div_pos hη (hz_pos T)
    let w : ℝ → ℝ := fun s ↦ v s + η' * z s
    let w' : ℝ → ℝ := fun s ↦ v' s + η' * z' s
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      hv_cont.add (continuousOn_const.mul (fun s _ ↦ (hz_d1 s).continuousAt.continuousWithinAt))
    have hw0 : 1 + η' ≤ w 0 := by dsimp [w]; rw [hz0]; linarith
    have hw'0 : 0 ≤ w' 0 := by dsimp [w']; rw [hz'0]; linarith
    by_contra! hlt
    have hz_t_le_T : z t ≤ z T := by
      dsimp only [z]
      have h1 : 0 ≤ M * t := mul_nonneg hM_pos.le ht.1
      have h2 : M * t ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM_pos.le
      rw [Real.cosh_le_cosh]
      calc |M * t| = M * t := abs_of_nonneg h1
        _ ≤ M * T := h2
        _ = |M * T| := (abs_of_nonneg (h1.trans h2)).symm
    have hη'_z_le : η' * z t ≤ η := by
      dsimp only [η']
      rw [div_mul_eq_mul_div, div_le_iff₀ (hz_pos T)]
      exact mul_le_mul_of_nonneg_left hz_t_le_T hη.le
    have hw_lt : w t < y t := by dsimp [w]; linarith
    let S : Set ℝ := Icc 0 T ∩ {s : ℝ | w s ≤ y s}
    have hS_ne : S.Nonempty := ⟨t, ht, hw_lt.le⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Icc 0 T ∩ (fun s ↦ w s - y s) ⁻¹' Iic 0) :=
        (hw_cont.sub hy_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      convert h1 using 1
      ext s
      simp [S]
    let tStar := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htStar_pos : 0 < tStar := by
      rcases lt_or_eq_of_le htStar_mem.1.1 with h | h0
      · exact h
      · have hle : w 0 ≤ y 0 := h0 ▸ htStar_mem.2
        linarith
    have hwy_le : ∀ s ∈ Icc 0 tStar, y s ≤ w s := by
      have htStar_ge : y tStar ≤ w tStar := by
        have hlt_sub : ∀ u ∈ Ico 0 tStar, y u ≤ w u := fun u hu ↦ by
          by_contra! hlt_u
          have hu_S : u ∈ S := ⟨⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩, hlt_u.le⟩
          exact (not_le_of_gt hu.2) (csInf_le hS_bdd hu_S)
        have hsub_icc : Ico 0 tStar ⊆ Icc 0 T := fun u hu ↦ ⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩
        have hne : (𝓝[Ico 0 tStar] tStar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico htStar_pos.ne]; exact right_mem_Icc.mpr htStar_pos.le)
        have h_cont_w : ContinuousWithinAt w (Ico 0 tStar) tStar :=
          (hw_cont tStar htStar_mem.1).mono hsub_icc
        have h_cont_y : ContinuousWithinAt y (Ico 0 tStar) tStar :=
          (hy_cont tStar htStar_mem.1).mono hsub_icc
        exact le_of_tendsto_of_tendsto h_cont_y h_cont_w (eventually_nhdsWithin_of_forall hlt_sub)
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact htStar_ge
      · by_contra! hslt
        have hs_S : s ∈ S := ⟨⟨hs.1, hs_lt.le.trans htStar_mem.1.2⟩, hslt.le⟩
        exact (not_le_of_gt hs_lt) (csInf_le hS_bdd hs_S)
    have htStar_eq : w tStar = y tStar :=
      le_antisymm htStar_mem.2 (hwy_le tStar ⟨htStar_pos.le, le_rfl⟩)
    have hsub_T : Icc 0 tStar ⊆ Icc 0 T := Icc_subset_Icc_right htStar_mem.1.2
    let Rw : ℝ → ℝ := fun τ ↦
      -(ε / (1 - τ ^ 2) ^ 2 * v τ + δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) +
        η' * (M ^ 2 * z τ)
    have hRw_cont : ContinuousOn Rw (Icc 0 tStar) := by
      have hpow_cont : ContinuousOn (fun τ : ℝ ↦ ((1 + τ) / (1 - τ)) ^ γ) (Icc 0 tStar) := by
        intro τ hτ
        have hm := hIcc_ioo (hsub_T hτ)
        have h1m_ne : 1 - τ ≠ 0 := (by linarith [hm.2] : 1 - τ ≠ 0)
        have hpos : (1 + τ) / (1 - τ) ≠ 0 :=
          (div_pos (by linarith [hm.1]) (by linarith [hm.2])).ne'
        exact (((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1m_ne).rpow_const
          (Or.inl hpos)).continuousWithinAt
      have h1_cont : ContinuousOn (fun τ : ℝ ↦ ε / (1 - τ ^ 2) ^ 2 * v τ) (Icc 0 tStar) :=
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun τ hτ ↦ pow_ne_zero 2 (h1_sub_pos τ (hsub_T hτ)).ne').mul (hv_cont.mono hsub_T)
      have h2_cont : ContinuousOn (fun τ : ℝ ↦
          δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) (Icc 0 tStar) :=
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun τ hτ ↦ pow_ne_zero 2 (h1_sub_pos τ (hsub_T hτ)).ne').mul hpow_cont
      have hz_cont : ContinuousOn z (Icc 0 tStar) :=
        fun τ _ ↦ (hz_d1 τ).continuousAt.continuousWithinAt
      exact (h1_cont.add h2_cont).neg.add (continuousOn_const.mul (continuousOn_const.mul hz_cont))
    let IRw : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Rw s
    have hIRw_deriv : ∀ τ ∈ Icc 0 tStar, HasDerivWithinAt IRw (Rw τ) (Icc 0 tStar) τ := by
      intro τ hτ
      have hint : IntervalIntegrable Rw volume 0 τ :=
        (hRw_cont.mono (by
          rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
      have hfact : Fact (τ ∈ Icc 0 tStar) := ⟨hτ⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint
        (hRw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hRw_cont τ hτ)
    let Fw : ℝ → ℝ := fun τ ↦ w' τ - IRw τ
    have hFw_mono : MonotoneOn Fw (Icc 0 tStar) := by
      intro t₁ ht₁ t₂ ht₂ h12
      have hz_ftc : z' t₂ - z' t₁ = ∫ τ in t₁..t₂, M ^ 2 * z τ := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hz_d2 τ)
          ((continuousOn_const.mul (fun τ _ ↦ (hz_d1 τ).continuousAt.continuousWithinAt)).mono
            (subset_univ _)).intervalIntegrable
      have h12_int : IRw t₂ - IRw t₁ = ∫ τ in t₁..t₂, Rw τ := by
        have hi1 : IntervalIntegrable Rw volume 0 t₁ :=
          (hRw_cont.mono (by
            rw [uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right ht₁.2)).intervalIntegrable
        have hi12 : IntervalIntegrable Rw volume t₁ t₂ :=
          (hRw_cont.mono (by
            rw [uIcc_of_le h12]; exact Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
      have hsplit : ∫ τ in t₁..t₂, Rw τ =
          (-∫ τ in t₁..t₂, (ε / (1 - τ ^ 2) ^ 2 * v τ +
              δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ)) +
            η' * ∫ τ in t₁..t₂, M ^ 2 * z τ := by
        have hsub12 : uIcc t₁ t₂ ⊆ Icc 0 tStar := by
          rw [uIcc_of_le h12]; exact Icc_subset_Icc ht₁.1 ht₂.2
        have hz_cont : ContinuousOn (fun τ ↦ η' * (M ^ 2 * z τ)) (Icc 0 tStar) :=
          continuousOn_const.mul (continuousOn_const.mul
            (fun τ _ ↦ (hz_d1 τ).continuousAt.continuousWithinAt))
        have hneg_part : ContinuousOn (fun τ ↦
            -(ε / (1 - τ ^ 2) ^ 2 * v τ + δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ))
            (Icc 0 tStar) :=
          (hRw_cont.sub hz_cont).congr fun τ _ ↦ by dsimp [Rw]; ring
        have hi_a : IntervalIntegrable (fun τ ↦
            -(ε / (1 - τ ^ 2) ^ 2 * v τ + δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ))
            volume t₁ t₂ :=
          (hneg_part.mono hsub12).intervalIntegrable
        have hi_b : IntervalIntegrable (fun τ ↦ η' * (M ^ 2 * z τ)) volume t₁ t₂ :=
          (hz_cont.mono hsub12).intervalIntegrable
        calc ∫ τ in t₁..t₂, Rw τ
            = (∫ τ in t₁..t₂, -(ε / (1 - τ ^ 2) ^ 2 * v τ +
                δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ)) +
                ∫ τ in t₁..t₂, η' * (M ^ 2 * z τ) := intervalIntegral.integral_add hi_a hi_b
          _ = (-∫ τ in t₁..t₂, (ε / (1 - τ ^ 2) ^ 2 * v τ +
                δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ)) +
                η' * ∫ τ in t₁..t₂, M ^ 2 * z τ := by
              rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      have hineq' := hineq ht₁.1 h12 (ht₂.2.trans htStar_mem.1.2)
      dsimp only [Fw, w']
      rw [← hz_ftc] at hsplit
      linarith
    have hW_nonneg : ∀ τ ∈ Icc 0 tStar, 0 ≤ y τ * w' τ - y' τ * w τ := by
      intro τ hτ
      have hsub_τ : Icc 0 τ ⊆ Icc 0 tStar := Icc_subset_Icc_right hτ.2
      have hIBP := antitoneOn_mul_hasDerivWithinAt_le hτ.1
        (((hv'.mono (hsub_τ.trans hsub_T)).add
          (continuousOn_const.mul fun s _ ↦ (hz_d2 s).continuousAt.continuousWithinAt)).sub
            (fun s hs ↦ ((hIRw_deriv s (hsub_τ hs)).continuousWithinAt).mono hsub_τ)).neg
        (fun a ha b hb hab ↦ neg_le_neg (hFw_mono (hsub_τ ha) (hsub_τ hb) hab))
        (hy_cont.mono (hsub_τ.trans hsub_T))
        (fun s hs ↦ (hy_pos s (hsub_T (hsub_τ hs))).le)
        (fun s hs ↦ (hy_d s (hIcc_ioo (hsub_T (hsub_τ hs)))).1.hasDerivWithinAt)
        (hy'_cont.mono (hsub_τ.trans hsub_T))
      let G : ℝ → ℝ := fun s ↦ -(y s * IRw s) + y' s * w s
      let G' : ℝ → ℝ := fun s ↦ -(y' s * IRw s + y s * Rw s) +
        ((-((ε + 2) / (1 - s ^ 2) ^ 2 * y s) -
          (2 * δ * Real.sqrt (1 - s ^ 2)) / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ) * w s +
            y' s * w' s)
      have hG_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt G (G' s) (Icc 0 τ) s := by
        intro s hs
        have hs_T : s ∈ Icc 0 T := hsub_T (hsub_τ hs)
        have h1 : HasDerivWithinAt (fun u ↦ y u * IRw u) (y' s * IRw s + y s * Rw s) (Icc 0 τ) s :=
          (hy_d s (hIcc_ioo hs_T)).1.hasDerivWithinAt.fun_mul
            ((hIRw_deriv s (hsub_τ hs)).mono hsub_τ)
        have hw_d : HasDerivWithinAt w (w' s) (Icc 0 τ) s :=
          ((hd s hs_T).mono (hsub_τ.trans hsub_T)).fun_add
            ((hz_d1 s).hasDerivWithinAt.const_mul η')
        have h2 : HasDerivWithinAt (fun u ↦ y' u * w u)
            ((-((ε + 2) / (1 - s ^ 2) ^ 2 * y s) -
              (2 * δ * Real.sqrt (1 - s ^ 2)) / (1 - s ^ 2) ^ 2 *
                ((1 + s) / (1 - s)) ^ γ) * w s + y' s * w' s) (Icc 0 τ) s :=
          (hy_d s (hIcc_ioo hs_T)).2.hasDerivWithinAt.fun_mul hw_d
        exact (h1.fun_neg.fun_add h2).congr_deriv rfl
      have hG_cont : ContinuousOn G (Icc 0 τ) := fun s hs ↦ (hG_deriv s hs).continuousWithinAt
      have hG'_cont : ContinuousOn G' (Icc 0 τ) := by
        have hIRw_c : ContinuousOn IRw (Icc 0 τ) := fun s hs ↦
          ((hIRw_deriv s (hsub_τ hs)).continuousWithinAt).mono hsub_τ
        have hw'_c : ContinuousOn w' (Icc 0 τ) :=
          (hv'.mono (hsub_τ.trans hsub_T)).add
            (continuousOn_const.mul fun s _ ↦ (hz_d2 s).continuousAt.continuousWithinAt)
        have hw_c : ContinuousOn w (Icc 0 τ) := hw_cont.mono (hsub_τ.trans hsub_T)
        have hpow_c : ContinuousOn (fun s : ℝ ↦ ((1 + s) / (1 - s)) ^ γ) (Icc 0 τ) := by
          intro s hs
          have hm := hIcc_ioo (hsub_T (hsub_τ hs))
          have h1m_ne : 1 - s ≠ 0 := (by linarith [hm.2] : 1 - s ≠ 0)
          have hpos : (1 + s) / (1 - s) ≠ 0 :=
            (div_pos (by linarith [hm.1]) (by linarith [hm.2])).ne'
          exact (((continuousAt_const.add continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) h1m_ne).rpow_const
            (Or.inl hpos)).continuousWithinAt
        have hsqrt_c : ContinuousOn (fun s : ℝ ↦ 2 * δ * Real.sqrt (1 - s ^ 2)) (Icc 0 τ) :=
          continuousOn_const.mul
            ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
        have hy''_c : ContinuousOn (fun s ↦
            -((ε + 2) / (1 - s ^ 2) ^ 2 * y s) -
              (2 * δ * Real.sqrt (1 - s ^ 2)) / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ)
            (Icc 0 τ) :=
          (((continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun s hs ↦ pow_ne_zero 2 (h1_sub_pos s (hsub_T (hsub_τ hs))).ne').mul
              (hy_cont.mono (hsub_τ.trans hsub_T))).neg).sub
            ((hsqrt_c.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
              fun s hs ↦ pow_ne_zero 2 (h1_sub_pos s (hsub_T (hsub_τ hs))).ne').mul hpow_c)
        exact (((hy'_cont.mono (hsub_τ.trans hsub_T)).mul hIRw_c).add
          ((hy_cont.mono (hsub_τ.trans hsub_T)).mul (hRw_cont.mono hsub_τ))).neg.add
          ((hy''_c.mul hw_c).add ((hy'_cont.mono (hsub_τ.trans hsub_T)).mul hw'_c))
      have hG_ftc : G τ - G 0 = ∫ s in (0 : ℝ)..τ, G' s := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1 hG_cont
          (fun s hs ↦ ?_) ((hG'_cont.mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable)
        exact (hG_deriv s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
      have hsum_int : (∫ s in (0 : ℝ)..τ, y' s * (-Fw s)) + (∫ s in (0 : ℝ)..τ, G' s) =
          ∫ s in (0 : ℝ)..τ, (y' s * (-Fw s) + G' s) := by
        have hFw_c : ContinuousOn (fun s ↦ y' s * (-Fw s)) (Icc 0 τ) :=
          (hy'_cont.mono (hsub_τ.trans hsub_T)).mul
            (((hv'.mono (hsub_τ.trans hsub_T)).add
              (continuousOn_const.mul fun s _ ↦ (hz_d2 s).continuousAt.continuousWithinAt)).sub
                (fun s hs ↦ ((hIRw_deriv s (hsub_τ hs)).continuousWithinAt).mono hsub_τ)).neg
        have hi1 : IntervalIntegrable (fun s ↦ y' s * (-Fw s)) volume 0 τ :=
          (hFw_c.mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable
        have hi2 : IntervalIntegrable G' volume 0 τ :=
          (hG'_cont.mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable
        exact (intervalIntegral.integral_add hi1 hi2).symm
      have hint_nonpos : ∫ s in (0 : ℝ)..τ, (y' s * (-Fw s) + G' s) ≤ 0 := by
        have hFw_c : ContinuousOn (fun s ↦ y' s * (-Fw s)) (Icc 0 τ) :=
          (hy'_cont.mono (hsub_τ.trans hsub_T)).mul
            (((hv'.mono (hsub_τ.trans hsub_T)).add
              (continuousOn_const.mul fun s _ ↦ (hz_d2 s).continuousAt.continuousWithinAt)).sub
                (fun s hs ↦ ((hIRw_deriv s (hsub_τ hs)).continuousWithinAt).mono hsub_τ)).neg
        have hi_sum : IntervalIntegrable (fun s ↦ y' s * (-Fw s) + G' s) volume 0 τ :=
          ((hFw_c.add hG'_cont).mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable
        calc ∫ s in (0 : ℝ)..τ, (y' s * (-Fw s) + G' s)
            ≤ ∫ _ in (0 : ℝ)..τ, (0 : ℝ) := by
              refine intervalIntegral.integral_mono_on hτ.1 hi_sum intervalIntegrable_const ?_
              intro s hs
              have hs_tS : s ∈ Icc 0 tStar := hsub_τ hs
              have hs_T : s ∈ Icc 0 T := hsub_T hs_tS
              have hm := hIcc_ioo hs_T
              have hrpow_nn : 0 ≤ ((1 + s) / (1 - s)) ^ γ :=
                Real.rpow_nonneg (div_nonneg (by linarith [hm.1]) (by linarith [hm.2])) _
              have hy_nn : 0 ≤ y s := (hy_pos s hs_T).le
              have hwy : 0 ≤ w s - y s := sub_nonneg.mpr (hwy_le s hs_tS)
              have hw_nn : 0 ≤ w s := hy_nn.trans (hwy_le s hs_tS)
              have h_sub_ineq :
                  -((ε + 2) / (1 - s ^ 2) ^ 2 * y s) -
                      (2 * δ * Real.sqrt (1 - s ^ 2)) / (1 - s ^ 2) ^ 2 *
                        ((1 + s) / (1 - s)) ^ γ ≤
                    -(ε / (1 - s ^ 2) ^ 2 * y s) -
                      δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ := by
                have h_t1 : ε / (1 - s ^ 2) ^ 2 * y s ≤ (ε + 2) / (1 - s ^ 2) ^ 2 * y s := by
                  refine mul_le_mul_of_nonneg_right ?_ hy_nn
                  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
                have h_t2 : δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ ≤
                    (2 * δ * Real.sqrt (1 - s ^ 2)) / (1 - s ^ 2) ^ 2 *
                      ((1 + s) / (1 - s)) ^ γ := by
                  refine mul_le_mul_of_nonneg_right ?_ hrpow_nn
                  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                  have hhalf := hsqrt_half s hs_T
                  nlinarith
                linarith
              have hid :
                  (-((ε / (1 - s ^ 2) ^ 2 * y s) +
                      δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ)) * w s -
                    y s * Rw s +
                      y' s * (-Fw s) + -(y' s * IRw s) + y' s * w' s =
                    -(η' * y s * (M ^ 2 * z s + ε / (1 - s ^ 2) ^ 2 * z s) +
                      δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ * (w s - y s)) := by
                dsimp only [Fw, Rw, w]
                ring
              have h_step : y' s * (-Fw s) + G' s ≤
                  -(η' * y s * (M ^ 2 * z s + ε / (1 - s ^ 2) ^ 2 * z s) +
                    δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ * (w s - y s)) := by
                have h_mul := mul_le_mul_of_nonneg_right h_sub_ineq hw_nn
                dsimp only [G']
                linarith [hid]
              have h1 : 0 ≤ η' * y s * (M ^ 2 * z s + ε / (1 - s ^ 2) ^ 2 * z s) :=
                mul_nonneg (mul_nonneg hη'_pos.le hy_nn) (hz_ineq s hs_T).le
              have h2 : 0 ≤ δ / (1 - s ^ 2) ^ 2 * ((1 + s) / (1 - s)) ^ γ * (w s - y s) :=
                mul_nonneg (mul_nonneg (div_nonneg hδ (sq_nonneg _)) hrpow_nn) hwy
              linarith
          _ = 0 := by simp
      have hIBP' : y τ * (-Fw τ) - y 0 * (-Fw 0) ≤ ∫ s in (0 : ℝ)..τ, y' s * (-Fw s) := by
        simpa [w', Fw, η'] using hIBP
      have h0_eq : y 0 * (-Fw 0) + G 0 = -(y 0 * w' 0 - y' 0 * w 0) := by
        dsimp only [Fw, G, IRw]
        simp only [intervalIntegral.integral_same]
        ring
      have hτ_eq : y τ * (-Fw τ) + G τ = -(y τ * w' τ - y' τ * w τ) := by
        dsimp only [Fw, G]
        ring
      have hW0_nn : 0 ≤ y 0 * w' 0 - y' 0 * w 0 := by
        rw [hy0, hy'0]; linarith
      linarith [hIBP', hG_ftc, hsum_int, hint_nonpos]
    have hq_mono : MonotoneOn (fun s ↦ w s / y s) (Icc 0 tStar) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tStar)
        ((hw_cont.mono hsub_T).div (hy_cont.mono hsub_T) fun s hs ↦ (hy_pos s (hsub_T hs)).ne')
      · intro s hs
        have hs_sub := interior_subset hs
        have hs_T := hsub_T hs_sub
        have hw_d : HasDerivWithinAt w (w' s) (Icc 0 tStar) s :=
          ((hd s hs_T).mono hsub_T).fun_add ((hz_d1 s).hasDerivWithinAt.const_mul η')
        exact (hw_d.fun_div (hy_d s (hIcc_ioo hs_T)).1.hasDerivWithinAt
          (hy_pos s hs_T).ne').mono interior_subset
      · intro s hs
        have hs_sub := interior_subset hs
        have hs_T := hsub_T hs_sub
        have h_num : 0 ≤ w' s * y s - w s * y' s := by linarith [hW_nonneg s hs_sub]
        exact div_nonneg h_num (sq_nonneg (y s))
    have hq_le := hq_mono (left_mem_Icc.mpr htStar_pos.le) (right_mem_Icc.mpr htStar_pos.le)
      htStar_pos.le
    have hq0 : 1 + η' ≤ w 0 / y 0 := by rw [hy0, div_one]; exact hw0
    have hqtStar : w tStar / y tStar = 1 := by
      rw [htStar_eq, div_self (hy_pos tStar htStar_mem.1).ne']
    linarith
  exact ⟨hy_le_v, (hy_pos t ht).trans_le hy_le_v⟩

/-- **Classical twice-differentiable Sturm/Wronskian positivity lower barrier on `[0, T]`**:
if `v` is twice differentiable within `[0, T]` (`0 ≤ T ≤ lowerBarrierRadius ε δ γ`) with
`1 ≤ v 0`, `0 ≤ v' 0`, and
`v'' t + ε / (1 - t ^ 2) ^ 2 * v t ≥ -δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ` on `[0, T]`,
then `v t ≥ lowerBarrierSol ε δ γ t > 0` on `[0, T]`. -/
theorem sturm_lower_barrier_hasDerivWithinAt {ε δ γ T : ℝ} (hε : 0 < ε + 1) (hδ : 0 ≤ δ)
    (hγ : 0 ≤ γ) (hT0 : 0 ≤ T) (hT1 : T ≤ lowerBarrierRadius ε δ γ)
    {v v' v'' : ℝ → ℝ}
    (hd1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (v' t) (Icc 0 T) t)
    (hd2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt v' (v'' t) (Icc 0 T) t)
    (hv0 : 1 ≤ v 0) (hv'0 : 0 ≤ v' 0)
    (hineq : ∀ t ∈ Icc 0 T,
      -(ε / (1 - t ^ 2) ^ 2 * v t) - δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ ≤ v'' t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lowerBarrierSol ε δ γ t ≤ v t ∧ 0 < v t := by
  have hr := lowerBarrierRadius_mem_Ioo_and_pos hε hδ hγ
  have hT_half : T ≤ 1 / 2 := hT1.trans hr.1.2
  have hT_lt : T < 1 := hT_half.trans_lt (by norm_num)
  have hy_pos : ∀ s ∈ Icc 0 T, 0 < lowerBarrierSol ε δ γ s := fun s hs ↦
    hr.2 s ⟨hs.1, hs.2.trans hT1⟩
  have hv_cont : ContinuousOn v (Icc 0 T) := fun s hs ↦ (hd1 s hs).continuousWithinAt
  have hv'_cont : ContinuousOn v' (Icc 0 T) := fun s hs ↦ (hd2 s hs).continuousWithinAt
  have h1_sub_pos : ∀ s ∈ Icc 0 T, 0 < 1 - s ^ 2 := fun s hs ↦ by
    nlinarith [hs.1, hs.2.trans_lt hT_lt]
  let R : ℝ → ℝ := fun τ ↦
    -(ε / (1 - τ ^ 2) ^ 2 * v τ + δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ)
  have hR_cont : ContinuousOn R (Icc 0 T) := by
    have hpow_cont : ContinuousOn (fun τ : ℝ ↦ ((1 + τ) / (1 - τ)) ^ γ) (Icc 0 T) := by
      intro τ hτ
      have h1m_ne : 1 - τ ≠ 0 := (by linarith [hτ.2.trans_lt hT_lt] : 1 - τ ≠ 0)
      have hpos : (1 + τ) / (1 - τ) ≠ 0 :=
        (div_pos (by linarith [hτ.1]) (by linarith [hτ.2.trans_lt hT_lt])).ne'
      exact (((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) h1m_ne).rpow_const
        (Or.inl hpos)).continuousWithinAt
    have h1_cont : ContinuousOn (fun τ : ℝ ↦ ε / (1 - τ ^ 2) ^ 2 * v τ) (Icc 0 T) :=
      (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
        fun τ hτ ↦ pow_ne_zero 2 (h1_sub_pos τ hτ).ne').mul hv_cont
    have h2_cont : ContinuousOn (fun τ : ℝ ↦
        δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) (Icc 0 T) :=
      (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
        fun τ hτ ↦ pow_ne_zero 2 (h1_sub_pos τ hτ).ne').mul hpow_cont
    exact (h1_cont.add h2_cont).neg
  refine sturm_lower_barrier_integral hε hδ hT0 hT_half hv'_cont hd1 hv0 hv'0 hy_pos ?_ ht
  intro t₁ t₂ ht₁ h12 ht₂
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩
  have hR_sub : ContinuousOn R (Icc t₁ t₂) := hR_cont.mono hsub
  let IR : ℝ → ℝ := fun s ↦ ∫ τ in t₁..s, R τ
  have hIR_deriv : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt IR (R s) (Icc t₁ t₂) s := by
    intro s hs
    have hint : IntervalIntegrable R volume t₁ s :=
      (hR_sub.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hfact : Fact (s ∈ Icc t₁ t₂) := ⟨hs⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hR_sub.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hR_sub s hs)
  have hdiff_mono : MonotoneOn (fun s ↦ v' s - IR s) (Icc t₁ t₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
      ((hv'_cont.mono hsub).sub fun s hs ↦ (hIR_deriv s hs).continuousWithinAt)
    · intro s hs
      exact (((hd2 s (hsub (interior_subset hs))).mono hsub).mono interior_subset).fun_sub
        ((hIR_deriv s (interior_subset hs)).mono interior_subset)
    · intro s hs
      have hs_T := hsub (interior_subset hs)
      have h1 := hineq s hs_T
      dsimp only [R]
      linarith
  have hstep := hdiff_mono (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12
  dsimp only [IR] at hstep
  rw [intervalIntegral.integral_same] at hstep
  have hneg : -∫ τ in t₁..t₂,
      (ε / (1 - τ ^ 2) ^ 2 * v τ + δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ) =
      ∫ τ in t₁..t₂, R τ := (intervalIntegral.integral_neg).symm
  linarith

private lemma norm_hasDerivWithinAt_of_ne_zero {T : ℝ} {φ φ' : ℝ → ℂ}
    (hd1 : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (φ' τ) (Icc 0 T) τ)
    (hnz : ∀ τ ∈ Icc 0 T, φ τ ≠ 0) :
    ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun x ↦ ‖φ x‖) ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) (Icc 0 T) τ := by
  intro τ hτ
  have hnzτ : φ τ ≠ 0 := hnz τ hτ
  have hnorm_sq : HasDerivWithinAt (fun x ↦ Complex.normSq (φ x))
      (2 * (starRingEnd ℂ (φ τ) * φ' τ).re) (Icc 0 T) τ := by
    have h1 := hd1 τ hτ
    have heq : (fun x ↦ Complex.normSq (φ x)) = fun x ↦ (φ x).re ^ 2 + (φ x).im ^ 2 := by
      ext x; simp [Complex.normSq_apply, sq]
    rw [heq]
    have hre : HasDerivWithinAt (fun x ↦ (φ x).re) (φ' τ).re (Icc 0 T) τ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ h1
    have him : HasDerivWithinAt (fun x ↦ (φ x).im) (φ' τ).im (Icc 0 T) τ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ h1
    refine ((hre.pow 2).fun_add (him.pow 2)).congr_deriv ?_
    simp [Complex.conj_re, Complex.conj_im, Complex.mul_re]
    ring
  have hsqrt := hnorm_sq.sqrt (Complex.normSq_pos.mpr hnzτ).ne'
  refine (hsqrt.congr (fun x _ ↦ by simp [Complex.norm_def])
    (by simp [Complex.norm_def])).congr_deriv ?_
  simp only [Complex.norm_def]
  have hsq_pos : 0 < Real.sqrt (Complex.normSq (φ τ)) :=
    Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hnzτ)
  field_simp [hsq_pos.ne']

private lemma norm_deriv_hasDerivWithinAt_of_ne_zero {T : ℝ} {φ φ' φ'' : ℝ → ℂ}
    (hd1 : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (φ' τ) (Icc 0 T) τ)
    (hd2 : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ' (φ'' τ) (Icc 0 T) τ)
    (hnz : ∀ τ ∈ Icc 0 T, φ τ ≠ 0) :
    ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun x ↦ (starRingEnd ℂ (φ x) * φ' x).re / ‖φ x‖)
        ((‖φ' τ‖ ^ 2 + (starRingEnd ℂ (φ τ) * φ'' τ).re -
          ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2) / ‖φ τ‖)
        (Icc 0 T) τ := by
  have hd_norm := norm_hasDerivWithinAt_of_ne_zero hd1 hnz
  intro τ hτ
  have hnzτ : φ τ ≠ 0 := hnz τ hτ
  have h1 := hd1 τ hτ
  have h2 := hd2 τ hτ
  have hnum : HasDerivWithinAt (fun x ↦ (starRingEnd ℂ (φ x) * φ' x).re)
      (‖φ' τ‖ ^ 2 + (starRingEnd ℂ (φ τ) * φ'' τ).re) (Icc 0 T) τ := by
    have heq : (fun x ↦ (starRingEnd ℂ (φ x) * φ' x).re) =
        fun x ↦ (φ x).re * (φ' x).re + (φ x).im * (φ' x).im := by
      ext x; simp [Complex.conj_re, Complex.conj_im, Complex.mul_re]
    rw [heq]
    have hre1 : HasDerivWithinAt (fun x ↦ (φ x).re) (φ' τ).re (Icc 0 T) τ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ h1
    have him1 : HasDerivWithinAt (fun x ↦ (φ x).im) (φ' τ).im (Icc 0 T) τ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ h1
    have hre2 : HasDerivWithinAt (fun x ↦ (φ' x).re) (φ'' τ).re (Icc 0 T) τ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ h2
    have him2 : HasDerivWithinAt (fun x ↦ (φ' x).im) (φ'' τ).im (Icc 0 T) τ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ h2
    refine ((hre1.fun_mul hre2).fun_add (him1.fun_mul him2)).congr_deriv ?_
    simp [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  refine (hnum.fun_div (hd_norm τ hτ) (norm_ne_zero_iff.mpr hnzτ)).congr_deriv ?_
  have hnt : ‖φ τ‖ ≠ 0 := norm_ne_zero_iff.mpr hnzτ
  field_simp [hnt]

/-- **Complex radial barrier bridge for Lemma 3.5**:
for a `C²` complex-valued function `φ : ℝ → ℂ` on `[0, T]` (`0 ≤ T ≤ lowerBarrierRadius ε δ γ`)
satisfying `‖φ 0‖ = 1`, `φ' 0 = 0`, and the radial inequality at points where `φ t ≠ 0`,
we have `lowerBarrierSol ε δ γ t ≤ ‖φ t‖` and `φ t ≠ 0` on all of `[0, T]`. -/
theorem complex_radial_lower_barrier {ε δ γ T : ℝ} (hε : 0 < ε + 1) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ lowerBarrierRadius ε δ γ)
    {φ φ' φ'' : ℝ → ℂ}
    (hd1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hd2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t)
    (hφ0 : ‖φ 0‖ = 1) (hφ'0 : φ' 0 = 0)
    (hineq : ∀ t ∈ Icc 0 T, φ t ≠ 0 →
      -(ε / (1 - t ^ 2) ^ 2 * ‖φ t‖) -
          δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ γ ≤
        (starRingEnd ℂ (φ t) * φ'' t).re / ‖φ t‖) :
    ∀ t ∈ Icc 0 T, lowerBarrierSol ε δ γ t ≤ ‖φ t‖ ∧ φ t ≠ 0 := by
  have hr := lowerBarrierRadius_mem_Ioo_and_pos hε hδ hγ
  have hy_pos : ∀ s ∈ Icc 0 T, 0 < lowerBarrierSol ε δ γ s := fun s hs ↦
    hr.2 s ⟨hs.1, hs.2.trans hT1⟩
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun s hs ↦ (hd1 s hs).continuousWithinAt
  have h_cs_ineq : ∀ {u : ℝ}, u ≤ T →
      (∀ τ ∈ Icc 0 u, φ τ ≠ 0) →
      ∀ τ ∈ Icc 0 u,
        -(ε / (1 - τ ^ 2) ^ 2 * ‖φ τ‖) - δ / (1 - τ ^ 2) ^ 2 * ((1 + τ) / (1 - τ)) ^ γ ≤
          (‖φ' τ‖ ^ 2 + (starRingEnd ℂ (φ τ) * φ'' τ).re -
            ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2) / ‖φ τ‖ := by
    intro u hu hnz τ hτ
    have hnzτ : φ τ ≠ 0 := hnz τ hτ
    have hnt_pos : 0 < ‖φ τ‖ := norm_pos_iff.mpr hnzτ
    have hre_le : |(starRingEnd ℂ (φ τ) * φ' τ).re| ≤ ‖φ τ‖ * ‖φ' τ‖ := by
      calc |(starRingEnd ℂ (φ τ) * φ' τ).re|
          ≤ ‖starRingEnd ℂ (φ τ) * φ' τ‖ := Complex.abs_re_le_norm _
        _ = ‖φ τ‖ * ‖φ' τ‖ := by rw [norm_mul, Complex.norm_conj]
    have hdiv_le : |(starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖| ≤ ‖φ' τ‖ := by
      rw [abs_div, abs_of_pos hnt_pos, div_le_iff₀ hnt_pos]
      linarith [mul_comm ‖φ τ‖ ‖φ' τ‖]
    have hcs : ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2 ≤ ‖φ' τ‖ ^ 2 := by
      nlinarith [sq_abs ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖),
        abs_nonneg ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖), norm_nonneg (φ' τ)]
    have hdiff_nn : 0 ≤
        (‖φ' τ‖ ^ 2 - ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2) / ‖φ τ‖ :=
      div_nonneg (sub_nonneg.mpr hcs) hnt_pos.le
    have h_split :
        (‖φ' τ‖ ^ 2 + (starRingEnd ℂ (φ τ) * φ'' τ).re -
            ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2) / ‖φ τ‖ =
          (starRingEnd ℂ (φ τ) * φ'' τ).re / ‖φ τ‖ +
            (‖φ' τ‖ ^ 2 - ((starRingEnd ℂ (φ τ) * φ' τ).re / ‖φ τ‖) ^ 2) / ‖φ τ‖ := by
      ring
    linarith [hineq τ ⟨hτ.1, hτ.2.trans hu⟩ hnzτ]
  have hne_zero_everywhere : ∀ s ∈ Icc 0 T, φ s ≠ 0 := by
    intro s hs hzero
    have hS_ne : (Icc 0 T ∩ {u : ℝ | φ u = 0}).Nonempty := ⟨s, hs, hzero⟩
    have hS_closed : IsClosed (Icc 0 T ∩ φ ⁻¹' {0}) :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let s₁ := sInf (Icc 0 T ∩ {u : ℝ | φ u = 0})
    have hS_bdd : BddBelow (Icc 0 T ∩ {u : ℝ | φ u = 0}) := ⟨0, fun u hu ↦ hu.1.1⟩
    have hs₁_mem : s₁ ∈ Icc 0 T ∩ {u : ℝ | φ u = 0} := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₁_pos : 0 < s₁ := by
      rcases lt_or_eq_of_le hs₁_mem.1.1 with h | h0
      · exact h
      · have h0' : φ 0 = 0 := h0 ▸ hs₁_mem.2
        rw [h0', norm_zero] at hφ0
        linarith
    have hnz : ∀ u ∈ Ico 0 s₁, φ u ≠ 0 := fun u hu hzu ↦ by
      have hu_mem : u ∈ Icc 0 T ∩ {r : ℝ | φ r = 0} :=
        ⟨⟨hu.1, hu.2.le.trans hs₁_mem.1.2⟩, hzu⟩
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd hu_mem)
    have h_on_ico : ∀ u ∈ Ico 0 s₁, lowerBarrierSol ε δ γ u ≤ ‖φ u‖ := by
      intro u hu
      have hu_T : u ≤ T := hu.2.le.trans hs₁_mem.1.2
      have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu_T
      have hnz_u : ∀ τ ∈ Icc 0 u, φ τ ≠ 0 := fun τ hτ ↦ hnz τ ⟨hτ.1, hτ.2.trans_lt hu.2⟩
      have hv_d1 := norm_hasDerivWithinAt_of_ne_zero (fun τ hτ ↦ (hd1 τ (hsub hτ)).mono hsub) hnz_u
      have hv_d2 := norm_deriv_hasDerivWithinAt_of_ne_zero
        (fun τ hτ ↦ (hd1 τ (hsub hτ)).mono hsub)
        (fun τ hτ ↦ (hd2 τ (hsub hτ)).mono hsub) hnz_u
      have hφ'0_re : 0 ≤ (starRingEnd ℂ (φ 0) * φ' 0).re / ‖φ 0‖ := by simp [hφ'0]
      exact (sturm_lower_barrier_hasDerivWithinAt hε hδ hγ hu.1 (hu_T.trans hT1)
        hv_d1 hv_d2 (by simp [hφ0]) hφ'0_re (h_cs_ineq hu_T hnz_u)
        (right_mem_Icc.mpr hu.1)).1
    have hsub_ico : Ico 0 s₁ ⊆ Icc 0 T := fun u hu ↦ ⟨hu.1, hu.2.le.trans hs₁_mem.1.2⟩
    have hne : (𝓝[Ico 0 s₁] s₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico hs₁_pos.ne]; exact right_mem_Icc.mpr hs₁_pos.le)
    have hT_lt1 : T < 1 := hT1.trans_lt (hr.1.2.trans_lt (by norm_num))
    have hy_cont_s1 : ContinuousWithinAt (lowerBarrierSol ε δ γ) (Ico 0 s₁) s₁ := by
      have hm : s₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs₁_pos], hs₁_mem.1.2.trans_lt hT_lt1⟩
      exact ((lowerBarrierSol_hasDerivAt hε δ γ).2.2 s₁ hm).1.continuousAt.continuousWithinAt
    have hφ_norm_cont : ContinuousWithinAt (fun u ↦ ‖φ u‖) (Ico 0 s₁) s₁ :=
      continuous_norm.continuousAt.comp_continuousWithinAt ((hφ_cont s₁ hs₁_mem.1).mono hsub_ico)
    have hle_s1 : lowerBarrierSol ε δ γ s₁ ≤ ‖φ s₁‖ :=
      le_of_tendsto_of_tendsto hy_cont_s1 hφ_norm_cont (eventually_nhdsWithin_of_forall h_on_ico)
    have hpos_s1 : 0 < lowerBarrierSol ε δ γ s₁ := hy_pos s₁ hs₁_mem.1
    have hs1_eq0 : φ s₁ = 0 := hs₁_mem.2
    rw [hs1_eq0, norm_zero] at hle_s1
    linarith
  have hv_d1 := norm_hasDerivWithinAt_of_ne_zero hd1 hne_zero_everywhere
  have hv_d2 := norm_deriv_hasDerivWithinAt_of_ne_zero hd1 hd2 hne_zero_everywhere
  have hφ'0_re : 0 ≤ (starRingEnd ℂ (φ 0) * φ' 0).re / ‖φ 0‖ := by simp [hφ'0]
  have h1_norm : 1 ≤ ‖φ 0‖ := by simp [hφ0]
  intro s hs
  exact ⟨(sturm_lower_barrier_hasDerivWithinAt hε hδ hγ hT0 hT1
    hv_d1 hv_d2 h1_norm hφ'0_re (fun t ht ↦ h_cs_ineq le_rfl hne_zero_everywhere t ht) hs).1,
    hne_zero_everywhere s hs⟩

end Papers.arxiv_2208_06934

end
