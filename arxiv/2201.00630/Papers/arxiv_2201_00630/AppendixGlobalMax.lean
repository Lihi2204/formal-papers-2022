module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Michael Warnock, David A.
   Hague, "A Generalized Lerche-Newberger Formula", arXiv:2201.00630v1,
   https://arxiv.org/abs/2201.00630v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import PaperLib.NumericalAnalysis.Quadrature.MidpointEulerMaclaurin
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Maximum Location for the Alternating Cosine Partial Sum Remainder (Appendix A)

Formalization of Appendix A (Eqs. (34)–(47)) and Section 2 (Eqs. (8)–(10)) of Parker Kuklinski,
Michael Warnock, and David A. Hague, "A Generalized Lerche-Newberger Formula", `arXiv:2201.00630`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `diffFn`, `diffFn_neg`, `hasDerivAt_diffFn`, `extremumPt`,
  `hasDerivAt_diffFn_extremumPt_eq_zero`, `secondDeriv_diffFn_extremumPt_even_neg`:
  difference `f(θ)` (Eq. (34)), derivative (Eq. (35)), extrema, and second derivative test.
* `omegaFn`, `omegaFn_zero`, `omegaFn_pi`, `hasDerivAt_omegaFn`, `omegaFn_deriv_pos`,
  `diffFn_maxima_diff_lt`, `erratum_eq37_counterexample`, `erratum_eq39_counterexample`:
  comparison function `ω(t)` (Eq. (36)), repaired Eqs. (37)–(39), and counterexamples.
* `diffFn_two_sub_zero`, `log_cos_asymptotic`, `riemannIntegrand`, `split_even_odd_sum`,
  `even_sum_eq_riemann`, `ciIntegralConst`, `even_sum_asymptotic`, `odd_sum_asymptotic`,
  `diffFn_two_sub_zero_asymptotic`: asymptotics of `f(θ_2) - f(θ_0)` (Eqs. (40)–(47)).
* `exists_globalMax_at_last_extremum`, `diffFn_last_extremum_eq`, `diffFn_last_extremum_isBigO`,
  `exists_const_diffFn_le`: global maximum at `θ_{2n}` and uniform upper bound (Eqs. (8)–(10)).
-/

public section

namespace Papers.arxiv_2201_00630

open Filter MeasureTheory Set Topology
open scoped Asymptotics BigOperators ContDiff

/-! ### 1. Difference Function `diffFn`, First Derivative, and Local Extrema -/

/-- Difference `f(θ)` between the `2n`-th partial sum of `∑ ((-1)^k / k) cos(k θ)` and its
pointwise limit `-log(2 cos(θ / 2))` on `(-π, π)` (Eq. (34)). -/
noncomputable def diffFn (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) +
    Real.log (2 * Real.cos (θ / 2))

/-- Definitional expansion of `diffFn`. -/
theorem diffFn_def (n : ℕ) :
    diffFn n = fun θ ↦
      ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) +
        Real.log (2 * Real.cos (θ / 2)) := by rfl

/-- Applied definitional expansion of `diffFn`. -/
@[simp]
theorem diffFn_apply (n : ℕ) (θ : ℝ) :
    diffFn n θ =
      ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) +
        Real.log (2 * Real.cos (θ / 2)) := by rfl

/-- Evenness of `diffFn`: `f(-θ) = f(θ)`. -/
theorem diffFn_neg (n : ℕ) (θ : ℝ) : diffFn n (-θ) = diffFn n θ := by
  simp only [diffFn_apply, mul_neg, neg_div, Real.cos_neg]

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.cos (θ / 2) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [hθ.1, hθ.2]

private lemma sum_neg_one_pow_sin_mul_two_cos_gen (m : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * Real.sin ((k : ℝ) * θ)) *
        (2 * Real.cos (θ / 2)) + Real.sin (θ / 2) =
      (-1 : ℝ) ^ m * Real.sin (((m : ℝ) + 1 / 2) * θ) := by
  induction m with
  | zero => simp [div_eq_inv_mul]
  | succ m ih =>
    have htrig := Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * θ) (θ / 2)
    rw [show ((m + 1 : ℕ) : ℝ) * θ + θ / 2 = (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ by ring,
      show ((m + 1 : ℕ) : ℝ) * θ - θ / 2 = ((m : ℝ) + 1 / 2) * θ by push_cast; ring] at htrig
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), add_mul, add_right_comm, ih,
      show (-1 : ℝ) ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) * (2 * Real.cos (θ / 2)) =
        (-1 : ℝ) ^ (m + 1) * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (θ / 2)) by ring,
      htrig, pow_succ]
    ring

private lemma sum_neg_one_pow_sin_mul_two_cos (n : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k * Real.sin ((k : ℝ) * θ)) *
        (2 * Real.cos (θ / 2)) + Real.sin (θ / 2) =
      Real.sin (((4 * (n : ℝ) + 1) / 2) * θ) := by
  have h := sum_neg_one_pow_sin_mul_two_cos_gen (2 * n) θ
  rw [(even_two_mul n).neg_one_pow, one_mul] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (2 * (n : ℝ) + 1 / 2) * θ =
    ((4 * (n : ℝ) + 1) / 2) * θ by ring] using h

/-- First derivative of `diffFn` on `(-π, π)` (Eq. (35)). -/
theorem hasDerivAt_diffFn (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (diffFn n)
      (-Real.sin (((4 * (n : ℝ) + 1) / 2) * θ) / (2 * Real.cos (θ / 2))) θ := by
  have hcos : 0 < Real.cos (θ / 2) := cos_half_pos_of_mem_Ioo hθ
  have hcos_ne : 2 * Real.cos (θ / 2) ≠ 0 := by linarith
  have hsum_d : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * t))
      (∑ k ∈ Finset.Icc 1 (2 * n), -((-1 : ℝ) ^ k * Real.sin ((k : ℝ) * θ))) θ := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
    refine (((Real.hasDerivAt_cos _).comp θ
      ((hasDerivAt_id' θ).const_mul (k : ℝ))).const_mul ((-1 : ℝ) ^ k / (k : ℝ))).congr_deriv
      (by field_simp [hk_ne])
  have hlog_in : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos (t / 2)) (-Real.sin (θ / 2)) θ :=
    (((Real.hasDerivAt_cos _).comp θ ((hasDerivAt_id' θ).div_const 2)).const_mul 2).congr_deriv
      (by ring)
  refine ((hsum_d.fun_add (hlog_in.log hcos_ne)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (diffFn_apply n t).symm)).congr_deriv ?_
  have hdiv (S : ℝ) : -S + -Real.sin (θ / 2) / (2 * Real.cos (θ / 2)) =
      -(S * (2 * Real.cos (θ / 2)) + Real.sin (θ / 2)) / (2 * Real.cos (θ / 2)) := by
    field_simp [hcos_ne]; ring
  rw [Finset.sum_neg_distrib, ← sum_neg_one_pow_sin_mul_two_cos n θ]; exact hdiv _

/-- Critical point `θ_j = 2πj / (4n + 1)` of `diffFn n`. -/
noncomputable def extremumPt (n j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (4 * (n : ℝ) + 1)

/-- Definitional expansion of `extremumPt`. -/
theorem extremumPt_def (n : ℕ) :
    extremumPt n = fun j : ℕ ↦ 2 * Real.pi * (j : ℝ) / (4 * (n : ℝ) + 1) := by rfl

/-- Applied definitional expansion of `extremumPt`. -/
@[simp]
theorem extremumPt_apply (n j : ℕ) :
    extremumPt n j = 2 * Real.pi * (j : ℝ) / (4 * (n : ℝ) + 1) := by rfl

private lemma extremumPt_mem_Ico {n j : ℕ} (hj : j ≤ 2 * n) :
    extremumPt n j ∈ Set.Ico 0 Real.pi := by
  have hden : 0 < 4 * (n : ℝ) + 1 := by positivity
  have hj_le : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj
  rw [extremumPt_apply]
  exact ⟨by positivity, (div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩

private lemma extremumPt_mem_Ioo {n j : ℕ} (hj : j ≤ 2 * n) :
    extremumPt n j ∈ Set.Ioo (-Real.pi) Real.pi :=
  have h := extremumPt_mem_Ico hj
  ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) h.1, h.2⟩

/-- At each `θ_j = extremumPt n j` with `j ≤ 2n`, the derivative of `diffFn n` vanishes. -/
theorem hasDerivAt_diffFn_extremumPt_eq_zero {n j : ℕ} (hj : j ≤ 2 * n) :
    HasDerivAt (diffFn n) 0 (extremumPt n j) := by
  refine (hasDerivAt_diffFn n (extremumPt_mem_Ioo hj)).congr_deriv ?_
  have hden : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((4 * (n : ℝ) + 1) / 2) * extremumPt n j = (j : ℝ) * Real.pi by
    rw [extremumPt_apply]; field_simp [hden], Real.sin_nat_mul_pi, neg_zero, zero_div]

private lemma hasDerivAt_deriv_diffFn_extremumPt_even {n k : ℕ} (hk : 2 * k ≤ 2 * n) :
    HasDerivAt (deriv (diffFn n))
      (-((4 * (n : ℝ) + 1) / 4) / Real.cos (extremumPt n (2 * k) / 2))
      (extremumPt n (2 * k)) := by
  set θ₀ := extremumPt n (2 * k)
  have hmem : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi := extremumPt_mem_Ioo hk
  have hev : deriv (diffFn n) =ᶠ[𝓝 θ₀]
      fun θ ↦ -Real.sin (((4 * (n : ℝ) + 1) / 2) * θ) / (2 * Real.cos (θ / 2)) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun _ hθ ↦ (hasDerivAt_diffFn n hθ).deriv
  have hden_pos : 0 < 4 * (n : ℝ) + 1 := by positivity
  have hcos_pos : 0 < Real.cos (θ₀ / 2) := cos_half_pos_of_mem_Ioo hmem
  have hnum : HasDerivAt (fun θ ↦ -Real.sin (((4 * (n : ℝ) + 1) / 2) * θ))
      (-((4 * (n : ℝ) + 1) / 2) * Real.cos (((4 * (n : ℝ) + 1) / 2) * θ₀)) θ₀ :=
    ((Real.hasDerivAt_sin _).comp θ₀
      ((hasDerivAt_id' θ₀).const_mul ((4 * (n : ℝ) + 1) / 2))).neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun θ ↦ 2 * Real.cos (θ / 2)) (-Real.sin (θ₀ / 2)) θ₀ :=
    (((Real.hasDerivAt_cos _).comp θ₀ ((hasDerivAt_id' θ₀).div_const 2)).const_mul 2).congr_deriv
      (by ring)
  refine ((hnum.div hden (by linarith)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show ((4 * (n : ℝ) + 1) / 2) * θ₀ = ((2 * k : ℕ) : ℝ) * Real.pi by
    dsimp [θ₀]; rw [extremumPt_apply]; push_cast; field_simp [hden_pos.ne'],
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, (even_two_mul k).neg_one_pow]
  field_simp [hcos_pos.ne']; ring

/-- Second derivative test at even critical points `θ_{2k}` (`2k ≤ 2n`): `f''(θ_{2k}) < 0`, so
even critical points are strict local maxima. -/
theorem secondDeriv_diffFn_extremumPt_even_neg {n k : ℕ} (hk : 2 * k ≤ 2 * n) :
    iteratedDeriv 2 (diffFn n) (extremumPt n (2 * k)) < 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_diffFn_extremumPt_even hk).deriv]
  have hcos := cos_half_pos_of_mem_Ioo (extremumPt_mem_Ioo hk)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hcos

/-! ### 2. Auxiliary Function `omegaFn`, Errata on Eqs. (37) & (39), and Repaired Derivative -/

/-- Monotonicity comparison function `ω(t)` of Eq. (36) for `1 ≤ k ≤ n - 1` and `t ∈ [0, π]`. -/
noncomputable def omegaFn (n k : ℕ) (t : ℝ) : ℝ :=
  (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1)) -
    diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1))) -
  (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1)) -
    diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1)))

/-- Definitional expansion of `omegaFn`. -/
theorem omegaFn_def (n k : ℕ) :
    omegaFn n k = fun t ↦
      (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1)) -
        diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1))) -
      (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1)) -
        diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1))) := by rfl

/-- Applied definitional expansion of `omegaFn`. -/
@[simp]
theorem omegaFn_apply (n k : ℕ) (t : ℝ) :
    omegaFn n k t =
      (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1)) -
        diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1))) -
      (diffFn n ((4 * Real.pi * ((k : ℝ) + 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1)) -
        diffFn n ((4 * Real.pi * ((k : ℝ) - 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1))) := by rfl

/-- `ω(0) = 0`. -/
theorem omegaFn_zero (n k : ℕ) : omegaFn n k 0 = 0 := by
  simp only [omegaFn_apply, mul_zero, add_zero, sub_zero, sub_self]

/-- For `1 ≤ k`, `ω(π) = (f(θ_{2k+2}) - f(θ_{2k})) - (f(θ_{2k}) - f(θ_{2k-2}))`. -/
theorem omegaFn_pi {n k : ℕ} (hk : 1 ≤ k) :
    omegaFn n k Real.pi =
      (diffFn n (extremumPt n (2 * k + 2)) - diffFn n (extremumPt n (2 * k))) -
        (diffFn n (extremumPt n (2 * k)) - diffFn n (extremumPt n (2 * k - 2))) := by
  simp only [omegaFn_apply, extremumPt_apply, Nat.cast_sub (by omega : 2 ≤ 2 * k),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) ?_ ?_) <;>
    exact congrArg (diffFn n) (by ring)

private lemma omega_args_mem_Ioo {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) :
    (4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1) ∈ Set.Ioo (-Real.pi) Real.pi ∧
      (4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * t) / (4 * (n : ℝ) + 1) ∈ Set.Ioo (-Real.pi) Real.pi ∧
      (4 * Real.pi * ((k : ℝ) + 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1) ∈ Set.Ioo (-Real.pi) Real.pi ∧
      (4 * Real.pi * ((k : ℝ) - 1 / 2) - 2 * t) / (4 * (n : ℝ) + 1) ∈
        Set.Ioo (-Real.pi) Real.pi := by
  have hden : 0 < 4 * (n : ℝ) + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hmem (z : ℝ) (hz0 : 0 ≤ z) (hzn : z ≤ 4 * Real.pi * (n : ℝ)) :
      z / (4 * (n : ℝ) + 1) ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) (div_nonneg hz0 hden.le),
      (div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩
  refine ⟨hmem _ (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2]),
    hmem _ (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2]),
    hmem _ (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1]),
    hmem _ (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1])⟩

private lemma cos_ne_zero_of_eq_half {a z : ℝ}
    (hz : z ∈ Set.Ioo (-Real.pi) Real.pi) (ha : a = z / 2) : Real.cos a ≠ 0 :=
  ha ▸ (cos_half_pos_of_mem_Ioo hz).ne'

private lemma hasDerivAt_omegaFn_eq37 {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) :
    HasDerivAt (omegaFn n k)
      ((Real.sin t / (4 * (n : ℝ) + 1)) *
        ((1 / Real.cos ((2 * Real.pi * ((k : ℝ) + 1 / 2) + t) / (4 * (n : ℝ) + 1)) -
          1 / Real.cos ((2 * Real.pi * ((k : ℝ) - 1 / 2) + t) / (4 * (n : ℝ) + 1))) -
         (1 / Real.cos ((2 * Real.pi * ((k : ℝ) + 1 / 2) - t) / (4 * (n : ℝ) + 1)) -
          1 / Real.cos ((2 * Real.pi * ((k : ℝ) - 1 / 2) - t) / (4 * (n : ℝ) + 1))))) t := by
  obtain ⟨h1, h2, h3, h4⟩ := omega_args_mem_Ioo hk hkn ht
  set D : ℝ := 4 * (n : ℝ) + 1
  have hden : D ≠ 0 := by dsimp [D]; positivity
  have hd_add (c : ℝ) : HasDerivAt (fun u : ℝ ↦ (c + 2 * u) / D) (2 / D) t :=
    (((hasDerivAt_const t c).add ((hasDerivAt_id' t).const_mul 2)).div_const D).congr_deriv
      (by ring)
  have hd_sub (c : ℝ) : HasDerivAt (fun u : ℝ ↦ (c - 2 * u) / D) (-2 / D) t :=
    (((hasDerivAt_const t c).sub ((hasDerivAt_id' t).const_mul 2)).div_const D).congr_deriv
      (by ring)
  have hsub := (((hasDerivAt_diffFn n h1).comp t (hd_add _)).fun_sub
      ((hasDerivAt_diffFn n h2).comp t (hd_add _))).fun_sub
    (((hasDerivAt_diffFn n h3).comp t (hd_sub _)).fun_sub
      ((hasDerivAt_diffFn n h4).comp t (hd_sub _)))
  refine (hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (omegaFn_apply n k u).symm)).congr_deriv ?_
  have hs_arg (z u : ℝ) (hzu : (D / 2) * z = ((2 * k : ℕ) : ℝ) * Real.pi + u) :
      Real.sin ((D / 2) * z) = Real.sin u := by
    rw [hzu, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      (even_two_mul k).neg_one_pow]; ring
  have hs1 : Real.sin ((D / 2) * ((4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * t) / D)) =
      -Real.sin t := by
    rw [hs_arg _ (Real.pi + t) (by push_cast; field_simp [hden]; ring), Real.sin_add]; simp
  have hs2 : Real.sin ((D / 2) * ((4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * t) / D)) =
      -Real.sin t := by
    rw [hs_arg _ (t - Real.pi) (by push_cast; field_simp [hden]; ring), Real.sin_sub]; simp
  have hs3 : Real.sin ((D / 2) * ((4 * Real.pi * ((k : ℝ) + 1 / 2) - 2 * t) / D)) =
      Real.sin t := by
    rw [hs_arg _ (Real.pi - t) (by push_cast; field_simp [hden]; ring), Real.sin_pi_sub]
  have hs4 : Real.sin ((D / 2) * ((4 * Real.pi * ((k : ℝ) - 1 / 2) - 2 * t) / D)) =
      Real.sin t := by
    rw [hs_arg _ (-(Real.pi + t)) (by push_cast; field_simp [hden]; ring),
      Real.sin_neg, Real.sin_add]; simp
  have hc1 := cos_ne_zero_of_eq_half h1 (a := (2 * Real.pi * ((k : ℝ) + 1 / 2) + t) / D) (by ring)
  have hc2 := cos_ne_zero_of_eq_half h2 (a := (2 * Real.pi * ((k : ℝ) - 1 / 2) + t) / D) (by ring)
  have hc3 := cos_ne_zero_of_eq_half h3 (a := (2 * Real.pi * ((k : ℝ) + 1 / 2) - t) / D) (by ring)
  have hc4 := cos_ne_zero_of_eq_half h4 (a := (2 * Real.pi * ((k : ℝ) - 1 / 2) - t) / D) (by ring)
  have hha (a s : ℝ) : ((4 * Real.pi * a + 2 * s) / D) / 2 = (2 * Real.pi * a + s) / D := by ring
  have hhs (a s : ℝ) : ((4 * Real.pi * a - 2 * s) / D) / 2 = (2 * Real.pi * a - s) / D := by ring
  rw [hs1, hs2, hs3, hs4, hha, hha, hhs, hhs]; field_simp [hden, hc1, hc2, hc3, hc4]

private lemma cos_two_add_cos_two (u δ : ℝ) :
    Real.cos (2 * u) + Real.cos (2 * δ) = 2 * Real.cos (u + δ) * Real.cos (u - δ) := by
  simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul']; ring_nf
  simp only [Real.cos_sq']; ring

private lemma inv_cos_sub_inv_cos_eq (u δ : ℝ)
    (hc₁ : Real.cos (u + δ) ≠ 0) (hc₂ : Real.cos (u - δ) ≠ 0) :
    Real.cos (2 * u) + Real.cos (2 * δ) ≠ 0 ∧
      1 / Real.cos (u + δ) - 1 / Real.cos (u - δ) =
        4 * Real.sin u * Real.sin δ / (Real.cos (2 * u) + Real.cos (2 * δ)) := by
  have hprod := cos_two_add_cos_two u δ
  have hden : Real.cos (2 * u) + Real.cos (2 * δ) ≠ 0 := by
    rw [hprod]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc₁) hc₂
  refine ⟨hden, ?_⟩
  rw [div_sub_div _ _ hc₁ hc₂, one_mul, mul_one, hprod]
  have hnum : Real.cos (u - δ) - Real.cos (u + δ) = 2 * Real.sin u * Real.sin δ := by
    simp only [Real.cos_add, Real.cos_sub]; ring
  rw [hnum]; field_simp [hc₁, hc₂]; ring

private lemma omega_trig_simpl (x y δ : ℝ)
    (hc1 : Real.cos (x + y + δ) ≠ 0) (hc2 : Real.cos (x + y - δ) ≠ 0)
    (hc3 : Real.cos (x - y + δ) ≠ 0) (hc4 : Real.cos (x - y - δ) ≠ 0) :
    Real.cos (2 * x + 2 * y) + Real.cos (2 * δ) ≠ 0 ∧
      Real.cos (2 * x - 2 * y) + Real.cos (2 * δ) ≠ 0 ∧
      (1 / Real.cos (x + y + δ) - 1 / Real.cos (x + y - δ)) -
          (1 / Real.cos (x - y + δ) - 1 / Real.cos (x - y - δ)) =
        8 * Real.sin δ * Real.sin y * Real.cos x *
          (1 + Real.cos (2 * δ) + Real.cos (2 * y) - Real.cos (2 * x)) /
          ((Real.cos (2 * x + 2 * y) + Real.cos (2 * δ)) *
            (Real.cos (2 * x - 2 * y) + Real.cos (2 * δ))) := by
  obtain ⟨hd1, he1⟩ := inv_cos_sub_inv_cos_eq (x + y) δ hc1 hc2
  obtain ⟨hd2, he2⟩ := inv_cos_sub_inv_cos_eq (x - y) δ hc3 hc4
  rw [show 2 * (x + y) = 2 * x + 2 * y by ring] at hd1 he1
  rw [show 2 * (x - y) = 2 * x - 2 * y by ring] at hd2 he2
  refine ⟨hd1, hd2, ?_⟩
  have hnum : Real.sin (x + y) * (Real.cos (2 * x - 2 * y) + Real.cos (2 * δ)) -
      Real.sin (x - y) * (Real.cos (2 * x + 2 * y) + Real.cos (2 * δ)) =
      2 * Real.sin y * Real.cos x *
        (1 + Real.cos (2 * δ) + Real.cos (2 * y) - Real.cos (2 * x)) := by
    rw [Real.sin_add, Real.sin_sub, Real.cos_sub (2 * x), Real.cos_add (2 * x),
      Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul' x, Real.cos_two_mul' y,
      Real.cos_sq' x, Real.cos_sq' y]
    linear_combination 8 * Real.sin x ^ 2 * Real.cos x * Real.sin y * Real.cos_sq' y
  rw [he1, he2, div_sub_div _ _ hd1 hd2,
    show 4 * Real.sin (x + y) * Real.sin δ * (Real.cos (2 * x - 2 * y) + Real.cos (2 * δ)) -
        (Real.cos (2 * x + 2 * y) + Real.cos (2 * δ)) * (4 * Real.sin (x - y) * Real.sin δ) =
      4 * Real.sin δ * (Real.sin (x + y) * (Real.cos (2 * x - 2 * y) + Real.cos (2 * δ)) -
        Real.sin (x - y) * (Real.cos (2 * x + 2 * y) + Real.cos (2 * δ))) by ring, hnum]
  ring

/-- Exact repaired derivative formula for `omegaFn` on `[0, π]` (correcting Eqs. (37)–(39)). -/
theorem hasDerivAt_omegaFn {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) :
    HasDerivAt (omegaFn n k)
      (8 * Real.sin t * Real.sin (Real.pi / (4 * (n : ℝ) + 1)) *
        Real.sin (t / (4 * (n : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) *
        (1 + Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1)) +
          Real.cos (2 * t / (4 * (n : ℝ) + 1)) -
          Real.cos (4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1))) /
        ((4 * (n : ℝ) + 1) *
          (Real.cos ((4 * Real.pi * (k : ℝ) + 2 * t) / (4 * (n : ℝ) + 1)) +
            Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1))) *
          (Real.cos ((4 * Real.pi * (k : ℝ) - 2 * t) / (4 * (n : ℝ) + 1)) +
            Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1))))) t := by
  obtain ⟨h1, h2, h3, h4⟩ := omega_args_mem_Ioo hk hkn ht
  set D : ℝ := 4 * (n : ℝ) + 1
  set x : ℝ := 2 * Real.pi * (k : ℝ) / D; set y : ℝ := t / D; set δ : ℝ := Real.pi / D
  obtain ⟨_, _, htrig⟩ := omega_trig_simpl x y δ
    (cos_ne_zero_of_eq_half h1 (by dsimp [x, y, δ]; ring))
    (cos_ne_zero_of_eq_half h2 (by dsimp [x, y, δ]; ring))
    (cos_ne_zero_of_eq_half h3 (by dsimp [x, y, δ]; ring))
    (cos_ne_zero_of_eq_half h4 (by dsimp [x, y, δ]; ring))
  refine (hasDerivAt_omegaFn_eq37 hk hkn ht).congr_deriv ?_
  rw [show (2 * Real.pi * ((k : ℝ) + 1 / 2) + t) / D = x + y + δ by dsimp [x, y, δ]; ring,
    show (2 * Real.pi * ((k : ℝ) - 1 / 2) + t) / D = x + y - δ by dsimp [x, y, δ]; ring,
    show (2 * Real.pi * ((k : ℝ) + 1 / 2) - t) / D = x - y + δ by dsimp [x, y, δ]; ring,
    show (2 * Real.pi * ((k : ℝ) - 1 / 2) - t) / D = x - y - δ by dsimp [x, y, δ]; ring, htrig,
    div_mul_div_comm, ← mul_assoc D,
    show 2 * x + 2 * y = (4 * Real.pi * (k : ℝ) + 2 * t) / D by dsimp [x, y]; ring,
    show 2 * x - 2 * y = (4 * Real.pi * (k : ℝ) - 2 * t) / D by dsimp [x, y]; ring,
    show 2 * x = 4 * Real.pi * (k : ℝ) / D by dsimp [x]; ring,
    show 2 * y = 2 * t / D by dsimp [y]; ring, show 2 * δ = 2 * Real.pi / D by dsimp [δ]; ring]
  ring

/-- On `(0, π)`, the derivative of `omegaFn n k` is strictly positive for `1 ≤ k`, `k + 1 ≤ n`. -/
theorem omegaFn_deriv_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) : 0 < deriv (omegaFn n k) t := by
  rw [(hasDerivAt_omegaFn hk hkn ⟨ht.1.le, ht.2.le⟩).deriv]
  obtain ⟨h1, h2, h3, h4⟩ := omega_args_mem_Ioo hk hkn ⟨ht.1.le, ht.2.le⟩
  set D : ℝ := 4 * (n : ℝ) + 1
  have hden_pos : 0 < D := by dsimp [D]; positivity
  have hkn_r : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_d : 0 < Real.sin (Real.pi / D) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity [Real.pi_pos]) (div_lt_self Real.pi_pos (by dsimp [D]; linarith))
  have hsin_y : 0 < Real.sin (t / D) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos ht.1 hden_pos) ((div_lt_self ht.1 (by dsimp [D]; linarith)).trans ht.2)
  have hcp (z : ℝ) (hz0 : 0 ≤ z) (hz : z < Real.pi / 2 * D) : 0 < Real.cos (z / D) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos)
      (div_nonneg hz0 hden_pos.le), (div_lt_iff₀ hden_pos).mpr hz⟩
  have hcos_x := hcp (2 * Real.pi * (k : ℝ)) (by positivity)
    (by dsimp [D]; nlinarith [Real.pi_pos])
  have hcos_2d := hcp (2 * Real.pi) (by positivity) (by dsimp [D]; nlinarith [Real.pi_pos])
  have hcos_2y := hcp (2 * t) (by positivity [ht.1])
    (by dsimp [D]; nlinarith [Real.pi_pos, ht.2])
  have hcos_2x : Real.cos (4 * Real.pi * (k : ℝ) / D) < 1 := by
    have hpos : 0 < 4 * Real.pi * (k : ℝ) / D := by positivity [Real.pi_pos]
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpos.le, ((div_lt_iff₀ hden_pos).mpr (by dsimp [D]; nlinarith [Real.pi_pos])).le⟩ hpos
  have hfac : 0 < 1 + Real.cos (2 * Real.pi / D) + Real.cos (2 * t / D) -
      Real.cos (4 * Real.pi * (k : ℝ) / D) := by linarith
  have hden_pos_of (s : ℝ)
      (hs1 : (4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * s) / D ∈ Set.Ioo (-Real.pi) Real.pi)
      (hs2 : (4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * s) / D ∈ Set.Ioo (-Real.pi) Real.pi) :
      0 < Real.cos ((4 * Real.pi * (k : ℝ) + 2 * s) / D) + Real.cos (2 * Real.pi / D) := by
    rw [show (4 * Real.pi * (k : ℝ) + 2 * s) / D = 2 * ((2 * Real.pi * (k : ℝ) + s) / D) by ring,
      show 2 * Real.pi / D = 2 * (Real.pi / D) by ring, cos_two_add_cos_two]
    have hc1 := cos_half_pos_of_mem_Ioo hs1; have hc2 := cos_half_pos_of_mem_Ioo hs2
    rw [show ((4 * Real.pi * ((k : ℝ) + 1 / 2) + 2 * s) / D) / 2 =
      (2 * Real.pi * (k : ℝ) + s) / D + Real.pi / D by ring] at hc1
    rw [show ((4 * Real.pi * ((k : ℝ) - 1 / 2) + 2 * s) / D) / 2 =
      (2 * Real.pi * (k : ℝ) + s) / D - Real.pi / D by ring] at hc2; positivity
  have hden1 := hden_pos_of t h1 h2
  have hden2 := hden_pos_of (-t) (by simpa [sub_eq_add_neg] using h3)
    (by simpa [sub_eq_add_neg] using h4)
  simp only [mul_neg, ← sub_eq_add_neg] at hden2; positivity

/-- Differences between adjacent local maxima of `diffFn n` strictly increase to the right for
`1 ≤ k` and `k + 1 ≤ n`. -/
theorem diffFn_maxima_diff_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    diffFn n (extremumPt n (2 * k)) - diffFn n (extremumPt n (2 * k - 2)) <
      diffFn n (extremumPt n (2 * k + 2)) - diffFn n (extremumPt n (2 * k)) := by
  have hmono : StrictMonoOn (omegaFn n k) (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun t ht ↦ (hasDerivAt_omegaFn hk hkn ht).continuousAt.continuousWithinAt)
      fun t ht ↦ omegaFn_deriv_pos hk hkn (by rwa [interior_Icc] at ht)
  have hlt := hmono (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le)
    Real.pi_pos
  rw [omegaFn_zero, omegaFn_pi hk] at hlt; linarith

/-- Erratum on Eq. (37): the literal preprint formula has an extraneous factor of `2`, disproved
under standard axioms at `n = 2, k = 1, t = π / 2`. -/
theorem erratum_eq37_counterexample :
    deriv (omegaFn 2 1) (Real.pi / 2) ≠
      (2 * Real.sin (Real.pi / 2) / (4 * (2 : ℝ) + 1)) *
        ((1 / Real.cos ((2 * Real.pi * ((1 : ℝ) + 1 / 2) + Real.pi / 2) / (4 * (2 : ℝ) + 1)) -
          1 / Real.cos ((2 * Real.pi * ((1 : ℝ) - 1 / 2) + Real.pi / 2) / (4 * (2 : ℝ) + 1))) -
         (1 / Real.cos ((2 * Real.pi * ((1 : ℝ) + 1 / 2) - Real.pi / 2) / (4 * (2 : ℝ) + 1)) -
          1 / Real.cos ((2 * Real.pi * ((1 : ℝ) - 1 / 2) - Real.pi / 2) /
            (4 * (2 : ℝ) + 1)))) := by
  have ht : (Real.pi / 2 : ℝ) ∈ Set.Ioo 0 Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hpos : 0 < deriv (omegaFn 2 1) (Real.pi / 2) :=
    omegaFn_deriv_pos (n := 2) (k := 1) le_rfl (by decide) ht
  have heq :=
    (hasDerivAt_omegaFn_eq37 (n := 2) (k := 1) le_rfl (by decide) ⟨ht.1.le, ht.2.le⟩).deriv
  push_cast at heq; intro hbad
  have h2 : deriv (omegaFn 2 1) (Real.pi / 2) = 2 * deriv (omegaFn 2 1) (Real.pi / 2) :=
    hbad.trans (by rw [heq]; ring)
  linarith

private lemma nonneg_of_hasDerivAt_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hd t).deriv]; exact hf' t (interior_subset ht))
  simpa [hf0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu

private lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_Ici (by simp)
      (fun s ↦ (hasDerivAt_id' s).fun_sub (Real.hasDerivAt_sin s))
      (fun s _ ↦ by linarith [Real.cos_le_one s]) ht
  have h2 := nonneg_of_hasDerivAt_Ici (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun s ↦ s - Real.sin s) (by simp)
    (fun s ↦ ((Real.hasDerivAt_cos s).fun_sub
      (((hasDerivAt_pow 2 s).div_const 2).const_sub 1)).congr_deriv (by ring)) h1 hu
  linarith

/-- Erratum on Eq. (39): the literal preprint formula omits numerator and denominator factors and
doubles the leading constant, disproved under standard axioms at `n = 2, k = 1, t = π / 4`. -/
theorem erratum_eq39_counterexample :
    deriv (omegaFn 2 1) (Real.pi / 4) ≠
      16 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / (4 * (2 : ℝ) + 1)) *
        Real.sin ((Real.pi / 4) / (4 * (2 : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (1 : ℝ) / (4 * (2 : ℝ) + 1)) /
        ((4 * (2 : ℝ) + 1) *
          (Real.cos ((4 * Real.pi * (1 : ℝ) + 2 * (Real.pi / 4)) / (4 * (2 : ℝ) + 1)) +
            Real.cos (2 * Real.pi / (4 * (2 : ℝ) + 1)))) := by
  have ht : (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq := (hasDerivAt_omegaFn (n := 2) (k := 1) le_rfl (by decide) ⟨ht.1.le, ht.2.le⟩).deriv
  push_cast at heq; rw [heq]
  set A : ℝ := 8 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 9) *
    Real.sin (Real.pi / 36) * Real.cos (2 * Real.pi / 9)
  have hc2pi9 : 0 < Real.cos (2 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc7pi18 : 0 < Real.cos (7 * Real.pi / 18) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hA : 0 < A := by
    have hs (c : ℝ) (hc : 1 < c) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos hc)
    have := hs 4 (by norm_num); have := hs 9 (by norm_num); have := hs 36 (by norm_num)
    positivity
  have hgap : 2 * (Real.cos (7 * Real.pi / 18) + Real.cos (2 * Real.pi / 9)) <
      1 + Real.cos (2 * Real.pi / 9) + Real.cos (Real.pi / 18) - Real.cos (4 * Real.pi / 9) := by
    have h7 : Real.cos (7 * Real.pi / 18) ≤ Real.pi / 9 := by
      rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
      exact Real.sin_le (by positivity [Real.pi_pos])
    have h4 : Real.cos (4 * Real.pi / 9) ≤ Real.pi / 18 := by
      rw [show 4 * Real.pi / 9 = Real.pi / 2 - Real.pi / 18 by ring, Real.cos_pi_div_two_sub]
      exact Real.sin_le (by positivity [Real.pi_pos])
    have h18 := one_sub_sq_div_two_le_cos (u := Real.pi / 18) (by positivity [Real.pi_pos])
    have h29 : Real.cos (2 * Real.pi / 9) < Real.sqrt 3 / 2 :=
      Real.cos_pi_div_six ▸ Real.strictAntiOn_cos ⟨by positivity [Real.pi_pos],
        by linarith [Real.pi_pos]⟩ ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have : Real.sqrt 3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have : (Real.pi / 18) ^ 2 < 0.031 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    linarith [Real.pi_lt_d2]
  rw [show (4 * (2 : ℝ) + 1) = 9 by ring, show (Real.pi / 4) / 9 = Real.pi / 36 by ring,
    show 2 * Real.pi * 1 / 9 = 2 * Real.pi / 9 by ring,
    show 2 * (Real.pi / 4) / 9 = Real.pi / 18 by ring,
    show 4 * Real.pi * 1 / 9 = 4 * Real.pi / 9 by ring,
    show (4 * Real.pi * 1 + 2 * (Real.pi / 4)) / 9 = Real.pi / 2 by ring,
    show (4 * Real.pi * 1 - 2 * (Real.pi / 4)) / 9 = 7 * Real.pi / 18 by ring,
    show 8 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 9) * Real.sin (Real.pi / 36) *
      Real.cos (2 * Real.pi / 9) = A by rfl,
    show 16 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 9) * Real.sin (Real.pi / 36) *
      Real.cos (2 * Real.pi / 9) = 2 * A by dsimp [A]; ring]
  intro heq_bad
  have hD1_ne : 9 * (Real.cos (Real.pi / 2) + Real.cos (2 * Real.pi / 9)) ≠ 0 := by
    rw [Real.cos_pi_div_two, zero_add]; positivity
  rw [div_eq_div_iff (mul_ne_zero hD1_ne (add_pos hc7pi18 hc2pi9).ne') hD1_ne] at heq_bad
  have hmul : A * (1 + Real.cos (2 * Real.pi / 9) + Real.cos (Real.pi / 18) -
      Real.cos (4 * Real.pi / 9)) =
      2 * A * (Real.cos (7 * Real.pi / 18) + Real.cos (2 * Real.pi / 9)) :=
    mul_right_cancel₀ hD1_ne (by linear_combination heq_bad)
  exact lt_irrefl _ ((mul_lt_mul_of_pos_left hgap hA).trans_eq (by rw [hmul]; ring))

/-! ### 3. Difference `f(θ_2) - f(θ_0)`, `riemannIntegrand`, and Euler–Maclaurin Asymptotics -/

private lemma cos_two_pi_div_four_mul_add_one_pos (n : ℕ) :
    0 < Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.cos_two_pi]
  · refine Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) (by positivity [Real.pi_pos]), ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]

/-- Exact formula for `f(θ_2) - f(θ_0)` (Eq. (40)). -/
theorem diffFn_two_sub_zero (n : ℕ) :
    diffFn n (extremumPt n 2) - diffFn n (extremumPt n 0) =
      -2 * ∑ k ∈ Finset.Icc 1 (2 * n),
          (-1 : ℝ) ^ k / (k : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 +
        Real.log (Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1))) := by
  have hcos := cos_two_pi_div_four_mul_add_one_pos n
  simp only [diffFn_apply, extremumPt_apply, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, mul_one]
  rw [show 2 * Real.pi * 2 / (4 * (n : ℝ) + 1) / 2 = 2 * Real.pi / (4 * (n : ℝ) + 1) by ring,
    Real.log_mul two_ne_zero hcos.ne']
  have hsum : (∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) *
        Real.cos ((k : ℝ) * (2 * Real.pi * 2 / (4 * (n : ℝ) + 1)))) -
      ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) =
      -2 * ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) *
        Real.sin (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℝ) * (2 * Real.pi * 2 / (4 * (n : ℝ) + 1)) =
      2 * (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) by ring, Real.cos_two_mul', Real.cos_sq']
    ring
  linarith

private lemma abs_cos_sub_one_add_sq_div_two_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
  have hlo : 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := by linarith [one_sub_sq_div_two_le_cos hu]
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 3 / 6 + Real.sin t - t := fun t ht ↦
    nonneg_of_hasDerivAt_Ici (f' := fun s ↦ s ^ 2 / 2 + Real.cos s - 1) (by simp)
      (fun s ↦ (((hasDerivAt_pow 3 s).div_const 6).fun_add
        (Real.hasDerivAt_sin s)).fun_sub (hasDerivAt_id' s) |>.congr_deriv (by ring))
      (fun s hs ↦ by linarith [one_sub_sq_div_two_le_cos hs]) ht
  have h2 := nonneg_of_hasDerivAt_Ici
    (f := fun t ↦ t ^ 4 / 24 - (Real.cos t - (1 - t ^ 2 / 2)))
    (f' := fun t ↦ t ^ 3 / 6 + Real.sin t - t) (by simp)
    (fun s ↦ (((hasDerivAt_pow 4 s).div_const 24).fun_sub
      ((Real.hasDerivAt_cos s).fun_sub
        (((hasDerivAt_pow 2 s).div_const 2).const_sub 1))).congr_deriv (by ring)) h1 hu
  rw [abs_of_nonneg hlo]; linarith

private lemma abs_log_one_add_sub_le {y : ℝ} (hy : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t
  have hsub : uIcc (0 : ℝ) y ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hy
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) y,
      HasDerivWithinAt φ (-t / (1 + t)) (uIcc (0 : ℝ) y) t := fun t ht ↦ by
    have hpos : 1 + t ≠ 0 := by linarith [(hsub ht).1]
    have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log hpos
    exact (((hl.fun_sub (hasDerivAt_id' t)).congr_deriv
      (by field_simp [hpos]; ring))).hasDerivWithinAt
  have hbound : ∀ t ∈ uIcc (0 : ℝ) y, ‖-t / (1 + t)‖ ≤ 2 * |y| := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith [(hsub ht).1]
    have hty : |t| ≤ |y| := by
      rcases le_total 0 y with hy0 | hy0
      · rw [uIcc_of_le hy0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hy0]; exact ht.2
      · rw [uIcc_of_ge hy0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]; linarith [ht.1]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [(hsub ht).1])).trans (by linarith)
  have hmvt := (convex_uIcc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound left_mem_uIcc right_mem_uIcc
  simp only [φ, add_zero, Real.log_one, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

private lemma isBigO_zpow_neg_four {f : ℕ → ℝ} (C : ℝ) (N₀ : ℕ)
    (h : ∀ n ≥ N₀, |f n| ≤ C / (n : ℝ) ^ 4) :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hn)
  have hnorm : ‖(n : ℝ) ^ (-4 : ℤ)‖ = 1 / (n : ℝ) ^ 4 := by
    rw [Real.norm_eq_abs, abs_zpow, abs_of_pos hn_pos, zpow_neg, one_div]; norm_cast
  rw [Real.norm_eq_abs, hnorm, mul_one_div]
  exact (h n ((le_max_left N₀ 1).trans hn)).trans
    (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))

private lemma eps_sq_approx_bound {n : ℕ} (hn : 1 ≤ n) :
    |(1 / (4 * (n : ℝ) + 1)) ^ 2 - (1 / (16 * (n : ℝ) ^ 2) - 1 / (32 * (n : ℝ) ^ 3))| ≤
      7 / (512 * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 4 * (n : ℝ) + 1 := by positivity
  rw [show (1 / (4 * (n : ℝ) + 1)) ^ 2 - (1 / (16 * (n : ℝ) ^ 2) - 1 / (32 * (n : ℝ) ^ 3)) =
      (6 * (n : ℝ) + 1) / (32 * (n : ℝ) ^ 3 * (4 * (n : ℝ) + 1) ^ 2) by
    field_simp [hn_pos.ne', hden_pos.ne']; ring, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg,
    show 7 * (32 * (n : ℝ) ^ 3 * (4 * (n : ℝ) + 1) ^ 2) -
        (6 * (n : ℝ) + 1) * (512 * (n : ℝ) ^ 4) =
      32 * (n : ℝ) ^ 3 * (16 * (n : ℝ) ^ 2 + 40 * (n : ℝ) + 7) by ring]
  positivity

/-- Asymptotic expansion of `log(cos(2π/(4n+1)))` to `O(n⁻⁴)` (Eq. (41)). -/
theorem log_cos_asymptotic :
    (fun n : ℕ ↦ Real.log (Real.cos (2 * Real.pi / (4 * (n : ℝ) + 1))) -
        (-(Real.pi ^ 2 / 8) / (n : ℝ) ^ 2 + (Real.pi ^ 2 / 16) / (n : ℝ) ^ 3)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  refine isBigO_zpow_neg_four (Real.pi ^ 4 / 12 + 7 * Real.pi ^ 2 / 256) 2 fun n hn ↦ ?_
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < 4 * (n : ℝ) + 1 := by linarith
  set u : ℝ := 2 * Real.pi / (4 * (n : ℝ) + 1)
  have hu0 : 0 ≤ u := by positivity [Real.pi_pos]
  have hu_le : u ≤ Real.pi / (2 * (n : ℝ)) := by
    dsimp [u]; rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith [Real.pi_pos]
  have hu_lt1 : u ≤ 1 :=
    hu_le.trans ((div_le_one (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hlog_bnd := abs_log_one_add_sub_le (y := Real.cos u - 1)
    ⟨by linarith [one_sub_sq_div_two_le_cos hu0, show u ^ 2 ≤ 1 by nlinarith],
      by linarith [Real.cos_le_one u]⟩
  rw [add_sub_cancel] at hlog_bnd
  have hcos_sq : (Real.cos u - 1) ^ 2 ≤ u ^ 4 / 4 := by
    nlinarith [one_sub_sq_div_two_le_cos hu0, Real.cos_le_one u]
  have hu4_le : u ^ 4 ≤ Real.pi ^ 4 / (16 * (n : ℝ) ^ 4) :=
    (pow_le_pow_left₀ hu0 hu_le 4).trans_eq (by ring)
  have hpart1 : |Real.log (Real.cos u) - (-u ^ 2 / 2)| ≤ Real.pi ^ 4 / 12 / (n : ℝ) ^ 4 := by
    have h1 := (abs_add_le (Real.log (Real.cos u) - (Real.cos u - 1))
      (Real.cos u - (1 - u ^ 2 / 2))).trans
      (add_le_add hlog_bnd (abs_cos_sub_one_add_sq_div_two_le hu0))
    rw [show (Real.log (Real.cos u) - (Real.cos u - 1)) + (Real.cos u - (1 - u ^ 2 / 2)) =
      Real.log (Real.cos u) - (-u ^ 2 / 2) by ring] at h1
    have hmul := mul_le_mul_of_nonneg_left hu4_le (by norm_num : (0 : ℝ) ≤ 13 / 24)
    have hnn : 0 ≤ Real.pi ^ 4 / (n : ℝ) ^ 4 := by positivity
    linarith [show 13 / 24 * (Real.pi ^ 4 / (16 * (n : ℝ) ^ 4)) =
        13 / 384 * (Real.pi ^ 4 / (n : ℝ) ^ 4) by ring,
      show Real.pi ^ 4 / 12 / (n : ℝ) ^ 4 = 1 / 12 * (Real.pi ^ 4 / (n : ℝ) ^ 4) by ring]
  let L : ℝ := -(Real.pi ^ 2 / 8) / (n : ℝ) ^ 2 + (Real.pi ^ 2 / 16) / (n : ℝ) ^ 3
  have hpart2 : |-u ^ 2 / 2 - L| ≤ (7 * Real.pi ^ 2 / 256) / (n : ℝ) ^ 4 := by
    rw [show -u ^ 2 / 2 - L = -(2 * Real.pi ^ 2) *
          ((1 / (4 * (n : ℝ) + 1)) ^ 2 - (1 / (16 * (n : ℝ) ^ 2) - 1 / (32 * (n : ℝ) ^ 3))) by
        dsimp [u, L]; field_simp [hn_pos.ne', hden_pos.ne']; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
    exact (mul_le_mul_of_nonneg_left (eps_sq_approx_bound (by omega : 1 ≤ n))
      (by positivity [Real.pi_pos])).trans_eq (by ring)
  exact (abs_sub_le (Real.log (Real.cos u)) (-u ^ 2 / 2) L).trans
    ((add_le_add hpart1 hpart2).trans_eq (by ring))

/-- Smooth Riemann integrand `f(x) = π ∫₀¹ sin(2π x t) dt`, equal to `sin(πx)² / x` away from `0`
and `0` at `0`. -/
noncomputable def riemannIntegrand (x : ℝ) : ℝ :=
  Real.pi * ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * x * t)

/-- Definitional expansion of `riemannIntegrand`. -/
theorem riemannIntegrand_def :
    riemannIntegrand =
      fun x ↦ Real.pi * ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * x * t) := by rfl

/-- Applied definitional expansion of `riemannIntegrand`. -/
@[simp]
theorem riemannIntegrand_apply (x : ℝ) :
    riemannIntegrand x = Real.pi * ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * x * t) := by rfl

/-- `riemannIntegrand 0 = 0`. -/
theorem riemannIntegrand_zero : riemannIntegrand 0 = 0 := by simp

/-- For `x ≠ 0`, `riemannIntegrand x = sin(πx)² / x`. -/
theorem riemannIntegrand_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    riemannIntegrand x = Real.sin (Real.pi * x) ^ 2 / x := by
  rw [riemannIntegrand_apply]
  have h2px : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -Real.cos (2 * Real.pi * x * t) / (2 * Real.pi * x))
    (f' := fun t : ℝ ↦ Real.sin (2 * Real.pi * x * t))
    (fun t _ ↦ (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul
      (2 * Real.pi * x))).neg.div_const _).congr_deriv (by field_simp [h2px]))
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  simp only [mul_one, mul_zero, Real.cos_zero] at hint
  rw [hint, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul', Real.cos_sq']
  field_simp [Real.pi_ne_zero, hx]; ring

private lemma two_mul_mul_riemannIntegrand (x : ℝ) :
    2 * x * riemannIntegrand x = 1 - Real.cos (2 * Real.pi * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [riemannIntegrand_of_ne_zero hx, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring,
      Real.cos_two_mul', Real.cos_sq']
    field_simp [hx]; ring

/-- `riemannIntegrand` is `C^∞` on all of `ℝ`. -/
theorem contDiff_riemannIntegrand : ContDiff ℝ ∞ riemannIntegrand := by
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun p : ℝ × ℝ ↦ Real.sin (2 * Real.pi * p.1 * p.2)) := by fun_prop
  simpa only [riemannIntegrand_def] using
    contDiff_const.mul (hsmooth.parametric_intervalIntegral (n := (⊤ : ℕ∞)))

/-- Cosine-integral constant `x = (-Ci(2π) + γ + log(2π)) / (2π)`. -/
noncomputable def ciIntegralConst : ℝ :=
  (-Real.cosineIntegral (2 * Real.pi) + Real.eulerMascheroniConstant +
    Real.log (2 * Real.pi)) / (2 * Real.pi)

/-- Definitional expansion of `ciIntegralConst`. -/
theorem ciIntegralConst_def :
    ciIntegralConst = (-Real.cosineIntegral (2 * Real.pi) + Real.eulerMascheroniConstant +
      Real.log (2 * Real.pi)) / (2 * Real.pi) := by rfl

private lemma integral_riemannIntegrand_unit :
    ∫ x in (0 : ℝ)..1, riemannIntegrand x = Real.pi * ciIntegralConst := by
  have hci : 2 * Real.pi * ciIntegralConst = Real.modifiedCosineIntegral (2 * Real.pi) := by
    rw [ciIntegralConst_def, Real.cosineIntegral_of_pos Real.two_pi_pos]
    field_simp [Real.two_pi_pos.ne']; ring
  have hc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun v : ℝ ↦ Real.sin v ^ 2 / v) Real.pi_ne_zero
  simp only [mul_zero, mul_one, smul_eq_mul] at hc
  have hmul := congrArg (Real.pi * ·) hc
  rw [← intervalIntegral.integral_const_mul, mul_inv_cancel_left₀ Real.pi_ne_zero] at hmul
  have hcongr : ∫ x in (0 : ℝ)..1, riemannIntegrand x =
      ∫ x in (0 : ℝ)..1, Real.pi * (Real.sin (Real.pi * x) ^ 2 / (Real.pi * x)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx _
    have hx0 : x ≠ 0 := by simpa using hx
    rw [riemannIntegrand_of_ne_zero hx0]; field_simp [Real.pi_ne_zero, hx0]
  rw [hcongr, hmul, Real.integral_sin_sq_div Real.pi, ← hci]; ring

private lemma riemannIntegrand_one : riemannIntegrand 1 = 0 := by
  rw [riemannIntegrand_of_ne_zero one_ne_zero]; simp

private lemma deriv_and_iteratedDeriv_two_mul_id_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (fun t ↦ 2 * t * f t) x = 2 * f x + 2 * x * deriv f x ∧
      iteratedDeriv 2 (fun t ↦ 2 * t * f t) x = 4 * deriv f x + 2 * x * iteratedDeriv 2 f x := by
  have hf1 := hf.differentiable (by norm_num)
  have hf'' : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have h2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have hd1 (t : ℝ) : HasDerivAt (fun s ↦ 2 * s * f s) (2 * f t + 2 * t * deriv f t) t :=
    (h2 t).mul (hf1 t).hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ 2 * f t + 2 * t * deriv f t)
      (4 * deriv f x + 2 * x * deriv (deriv f) x) x :=
    (((hf1 x).hasDerivAt.const_mul 2).add ((h2 x).mul (hf'' x).hasDerivAt)).congr_deriv (by ring)
  refine ⟨(hd1 x).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t ↦ 2 * t * f t) =
    fun t ↦ 2 * f t + 2 * t * deriv f t from funext fun t ↦ (hd1 t).deriv, hd2.deriv,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma riemannIntegrand_deriv_values :
    deriv riemannIntegrand 0 = Real.pi ^ 2 ∧ deriv riemannIntegrand 1 = 0 ∧
      iteratedDeriv 2 riemannIntegrand 1 = 2 * Real.pi ^ 2 := by
  have hf2 : ContDiff ℝ 2 riemannIntegrand := contDiff_riemannIntegrand.of_le (by simp)
  have hfun : (fun x : ℝ ↦ 2 * x * riemannIntegrand x) =
      fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x) := funext two_mul_mul_riemannIntegrand
  have hg1 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos (2 * Real.pi * t))
      (2 * Real.pi * Real.sin (2 * Real.pi * x)) x :=
    (((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id' x).const_mul (2 * Real.pi))).const_sub
      (1 : ℝ)).congr_deriv (by ring)
  have hg2 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Real.sin (2 * Real.pi * t))
      (4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)) x :=
    (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id' x).const_mul (2 * Real.pi))).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  have hd2_eq (x : ℝ) : iteratedDeriv 2 (fun t ↦ 2 * t * riemannIntegrand t) x =
      4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) := by
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ 1 - Real.cos (2 * Real.pi * t)) =
        fun t ↦ 2 * Real.pi * Real.sin (2 * Real.pi * t) from funext fun t ↦ (hg1 t).deriv,
      (hg2 x).deriv]
  obtain ⟨_, hH2_0⟩ := deriv_and_iteratedDeriv_two_mul_id_mul hf2 0
  obtain ⟨hH1_1, hH2_1⟩ := deriv_and_iteratedDeriv_two_mul_id_mul hf2 1
  have h0_eq := hd2_eq 0; have h1_d2 := hd2_eq 1
  simp only [mul_zero, mul_one, Real.cos_zero, Real.cos_two_pi] at h0_eq h1_d2
  have h1_d1 : deriv (fun t ↦ 2 * t * riemannIntegrand t) 1 = 0 := by
    rw [hfun, (hg1 1).deriv]; simp
  rw [riemannIntegrand_one] at hH1_1; exact ⟨by linarith, by linarith, by linarith⟩

/-- Splitting the alternating sine-squared sum into even and odd sub-sums (Eq. (43)). -/
theorem split_even_odd_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) *
        Real.sin (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ)) *
          Real.sin (4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 -
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) *
          Real.sin (2 * Real.pi * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1)) ^ 2 := by
  have hgen (m : ℕ) (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ k * f k =
      ∑ k ∈ Finset.Icc 1 m, f (2 * k) - ∑ k ∈ Finset.Icc 1 m, f (2 * k - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 2),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1), ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
        pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        (even_two_mul m).neg_one_pow, (even_two_mul (m + 1)).neg_one_pow]
      ring
  have hrew : ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k / (k : ℝ) *
        Real.sin (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ k * ((1 : ℝ) / (k : ℝ) *
        Real.sin (2 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, hgen n]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by push_cast; ring)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hk).1; omega)]; push_cast; rfl

/-- Rewriting the even sum in terms of `riemannIntegrand` (Eq. (44)). -/
theorem even_sum_eq_riemann (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ)) *
        Real.sin (4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 =
      2 / (4 * (n : ℝ) + 1) *
        ∑ k ∈ Finset.Icc 1 n, riemannIntegrand (4 * (k : ℝ) / (4 * (n : ℝ) + 1)) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
  have hden : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [riemannIntegrand_of_ne_zero (by positivity),
    show Real.pi * (4 * (k : ℝ) / (4 * (n : ℝ) + 1)) =
      4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1) by ring]
  field_simp [hk0, hden]; ring

private lemma even_sum_eq_compositeTrapezoidal {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ)) *
        Real.sin (4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 =
      (1 / 2) * intervalIntegral.compositeTrapezoidal riemannIntegrand
          0 (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) n +
        1 / (4 * (n : ℝ) + 1) * riemannIntegrand (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  set b : ℝ := 4 * (n : ℝ) / (4 * (n : ℝ) + 1)
  have hstep : intervalIntegral.trapezoidalStep 0 b n = 4 / (4 * (n : ℝ) + 1) := by
    rw [intervalIntegral.trapezoidalStep_def]; dsimp [b]; field_simp [hn0, hden]; ring
  have htrap :=
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico riemannIntegrand 0 b hn.ne'
  rw [hstep, riemannIntegrand_zero, zero_add] at htrap
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, riemannIntegrand (4 * (k : ℝ) / (4 * (n : ℝ) + 1)) =
      riemannIntegrand b + ∑ k ∈ Finset.Ico 1 n,
        riemannIntegrand (intervalIntegral.trapezoidalNode 0 b n k) := by
    rw [show Finset.Icc 1 n = insert n (Finset.Ico 1 n) by ext k; simp; omega,
      Finset.sum_insert (by simp)]
    exact congrArg (riemannIntegrand b + ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.trapezoidalNode_def, hstep]; ring_nf)
  rw [even_sum_eq_riemann n, hsum_eq, htrap]; ring

private lemma odd_sum_eq_compositeMidpointSum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) *
        Real.sin (2 * Real.pi * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1)) ^ 2 =
      (1 / 2) * PaperLib.Quadrature.compositeMidpointSum riemannIntegrand
        0 (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hden : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [PaperLib.Quadrature.compositeMidpointSum_def, sub_zero,
      show (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) / (n : ℝ) = 4 / (4 * (n : ℝ) + 1) by
        field_simp [hn0, hden]]
    have hshift : ∑ j ∈ Finset.range n, riemannIntegrand
        (0 + ((j : ℝ) + 1 / 2) * (4 / (4 * (n : ℝ) + 1))) =
        ∑ k ∈ Finset.Icc 1 n, riemannIntegrand (2 * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1)) :=
      Finset.sum_bij (fun j _ ↦ j + 1) (fun _ hj ↦ Finset.mem_Icc.mpr
        ⟨Nat.succ_pos _, Finset.mem_range.mp hj⟩) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩) (fun j _ ↦ by congr 1; push_cast; ring)
    rw [hshift, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [riemannIntegrand_of_ne_zero (div_ne_zero (by linarith) hden),
      show Real.pi * (2 * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1)) =
        2 * Real.pi * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1) by ring]
    field_simp [show 2 * (k : ℝ) - 1 ≠ 0 by linarith, hden]; ring

private lemma riemannIntegrand_compact_deriv_bounds :
    ∃ B₃ B₄ : ℝ, 0 ≤ B₃ ∧ 0 ≤ B₄ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 riemannIntegrand x| ≤ B₃) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 riemannIntegrand x| ≤ B₄) := by
  have h4 : ContDiff ℝ 4 riemannIntegrand := contDiff_riemannIntegrand.of_le (by simp)
  obtain ⟨x₃, _, hx₃⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((h4.continuous_iteratedDeriv 3 (by norm_num)).abs.continuousOn)
  obtain ⟨x₄, _, hx₄⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((h4.continuous_iteratedDeriv 4 (by norm_num)).abs.continuousOn)
  exact ⟨|iteratedDeriv 3 riemannIntegrand x₃|, |iteratedDeriv 4 riemannIntegrand x₄|,
    abs_nonneg _, abs_nonneg _, fun x hx ↦ hx₃ hx, fun x hx ↦ hx₄ hx⟩

private lemma abs_le_mul_pow_succ_of_deriv {g h : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (k : ℕ)
    (hg0 : g 0 = 0) (hd : ∀ s : ℝ, HasDerivAt g (-h s) s)
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ B * s ^ k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |g t| ≤ B * t ^ (k + 1) := by
  have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact (hh s ⟨hs.1, hs.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 k) hB))
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa [hg0, Real.norm_eq_abs, abs_of_nonneg ht.1, pow_succ, mul_assoc] using hmvt

private lemma riemannIntegrand_near_one_bounds {B₃ : ℝ} (hB₀ : 0 ≤ B₃)
    (hB₃ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 riemannIntegrand x| ≤ B₃)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |deriv riemannIntegrand (1 - ε) - (-2 * Real.pi ^ 2 * ε)| ≤ B₃ * ε ^ 2 ∧
      |riemannIntegrand (1 - ε) - Real.pi ^ 2 * ε ^ 2| ≤ B₃ * ε ^ 3 ∧
      |(∫ x in (1 - ε)..1, riemannIntegrand x) - Real.pi ^ 2 * ε ^ 3 / 3| ≤ B₃ * ε ^ 4 := by
  have h3 : ContDiff ℝ 3 riemannIntegrand := contDiff_riemannIntegrand.of_le (by simp)
  have hd0 := h3.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv riemannIntegrand) := by
    simpa only [iteratedDeriv_one] using h3.differentiable_iteratedDeriv 1 (by norm_num)
  have hd2 := h3.differentiable_iteratedDeriv 2 (by norm_num)
  obtain ⟨_, hfd1, hfdd1⟩ := riemannIntegrand_deriv_values
  let g₂ : ℝ → ℝ := fun s ↦ iteratedDeriv 2 riemannIntegrand (1 - s) - 2 * Real.pi ^ 2
  let g₁ : ℝ → ℝ := fun s ↦ deriv riemannIntegrand (1 - s) + 2 * Real.pi ^ 2 * s
  let g₀ : ℝ → ℝ := fun s ↦ riemannIntegrand (1 - s) - Real.pi ^ 2 * s ^ 2
  have hg₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₂ t| ≤ B₃ * t ^ 1 := fun t ht ↦
    abs_le_mul_pow_succ_of_deriv (h := fun s ↦ iteratedDeriv 3 riemannIntegrand (1 - s))
      hB₀ 0 (by dsimp [g₂]; simp [hfdd1])
      (fun s ↦ (((hd2 (1 - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)).sub_const _
        ).congr_deriv (by rw [← iteratedDeriv_succ]; ring))
      (fun s hs ↦ by simpa using hB₃ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) ht
  have hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₁ t| ≤ B₃ * t ^ 2 := fun t ht ↦
    abs_le_mul_pow_succ_of_deriv (h := g₂) hB₀ 1 (by dsimp [g₁]; simp [hfd1])
      (fun s ↦ (((hd1 (1 - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)).fun_add
        (by simpa using (hasDerivAt_id' s).const_mul (2 * Real.pi ^ 2))).congr_deriv
        (by dsimp [g₂]; rw [iteratedDeriv_succ, iteratedDeriv_one]; ring)) hg₂ ht
  have hg₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₀ t| ≤ B₃ * t ^ 3 := fun t ht ↦
    abs_le_mul_pow_succ_of_deriv (h := g₁) hB₀ 2
      (by dsimp [g₀]; rw [sub_zero, riemannIntegrand_one]; ring)
      (fun s ↦ (((hd0 (1 - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)).fun_sub
        ((hasDerivAt_pow 2 s).const_mul (Real.pi ^ 2))).congr_deriv (by dsimp [g₁]; ring)) hg₁ ht
  refine ⟨by simpa [g₁, sub_neg_eq_add] using hg₁ ε ⟨hε0, hε1⟩, hg₀ ε ⟨hε0, hε1⟩, ?_⟩
  have hi1 : IntervalIntegrable (fun s ↦ riemannIntegrand (1 - s)) volume 0 ε :=
    (h3.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 ε
  have hi2 : IntervalIntegrable (fun s ↦ Real.pi ^ 2 * s ^ 2) volume 0 ε :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 ε
  rw [show ∫ x in (1 - ε)..1, riemannIntegrand x = ∫ s in (0 : ℝ)..ε, riemannIntegrand (1 - s) by
      simpa [sub_zero] using
        (intervalIntegral.integral_comp_sub_left riemannIntegrand 1 (a := 0) (b := ε)).symm,
    show Real.pi ^ 2 * ε ^ 3 / 3 = ∫ s in (0 : ℝ)..ε, Real.pi ^ 2 * s ^ 2 by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring,
    ← intervalIntegral.integral_sub hi1 hi2]
  exact ((intervalIntegral.abs_integral_le_integral_abs hε0).trans
    (intervalIntegral.integral_mono_on hε0 (hi1.sub hi2).abs intervalIntegrable_const
      fun s hs ↦ (hg₀ s ⟨hs.1, hs.2.trans hε1⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 3) hB₀))).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)

private lemma eps_cube_approx_bound {n : ℕ} (hn : 1 ≤ n) :
    |(1 / (4 * (n : ℝ) + 1)) ^ 3 - 1 / (64 * (n : ℝ) ^ 3)| ≤ 61 / (4096 * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 4 * (n : ℝ) + 1 := by positivity
  rw [show (1 / (4 * (n : ℝ) + 1)) ^ 3 - 1 / (64 * (n : ℝ) ^ 3) =
      -(48 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 1) / (64 * (n : ℝ) ^ 3 * (4 * (n : ℝ) + 1) ^ 3) by
    field_simp [hn_pos.ne', hden_pos.ne']; ring,
    abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg,
    show 61 * (64 * (n : ℝ) ^ 3 * (4 * (n : ℝ) + 1) ^ 3) -
        (48 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 1) * (4096 * (n : ℝ) ^ 4) =
      64 * (n : ℝ) ^ 3 * (832 * (n : ℝ) ^ 3 + 2160 * (n : ℝ) ^ 2 + 668 * (n : ℝ) + 61) by ring]
  positivity

private lemma riemannIntegrand_asymptotic_pieces :
    let ε : ℕ → ℝ := fun n ↦ 1 / (4 * (n : ℝ) + 1)
    let b : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) / (4 * (n : ℝ) + 1)
    ((fun n ↦ (ε n) ^ 2 - (1 / (16 * (n : ℝ) ^ 2) - 1 / (32 * (n : ℝ) ^ 3))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) ∧
      ((fun n ↦ (ε n) ^ 3 - 1 / (64 * (n : ℝ) ^ 3)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) ∧
      ((fun n ↦ (∫ x in (0 : ℝ)..(b n), riemannIntegrand x) -
          (Real.pi * ciIntegralConst - Real.pi ^ 2 * (ε n) ^ 3 / 3)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) ∧
      ((fun n ↦ ε n * riemannIntegrand (b n) - Real.pi ^ 2 * (ε n) ^ 3) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) ∧
      ((fun n ↦ (ε n) ^ 2 * (deriv riemannIntegrand (b n) - (-2 * Real.pi ^ 2 * ε n))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) ∧
      ((fun n ↦ (ε n) ^ 4 *
          (iteratedDeriv 3 riemannIntegrand (b n) - iteratedDeriv 3 riemannIntegrand 0)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ)) := by
  intro ε b
  obtain ⟨B₃, _, hB₃0, _, hB₃, _⟩ := riemannIntegrand_compact_deriv_bounds
  have hsetup (n : ℕ) (hn : 1 ≤ n) :
      0 ≤ ε n ∧ B₃ * (ε n) ^ 4 ≤ (B₃ / 256) / (n : ℝ) ^ 4 ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
        |deriv riemannIntegrand (b n) - (-2 * Real.pi ^ 2 * ε n)| ≤ B₃ * (ε n) ^ 2 ∧
        |riemannIntegrand (b n) - Real.pi ^ 2 * (ε n) ^ 2| ≤ B₃ * (ε n) ^ 3 ∧
        |(∫ x in (b n)..1, riemannIntegrand x) - Real.pi ^ 2 * (ε n) ^ 3 / 3| ≤
          B₃ * (ε n) ^ 4 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε0 : 0 ≤ ε n := by dsimp [ε]; positivity
    have hεi : ε n ≤ 1 / (4 * (n : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 4 * n) (by linarith)
    have hε4 : (ε n) ^ 4 ≤ 1 / (256 * (n : ℝ) ^ 4) :=
      (pow_le_pow_left₀ hε0 hεi 4).trans_eq (by ring)
    have hb_eq : b n = 1 - ε n := by
      dsimp [b, ε]; field_simp [show 4 * (n : ℝ) + 1 ≠ 0 by positivity]; ring
    have hnb := riemannIntegrand_near_one_bounds hB₃0 hB₃ hε0
      (div_le_one_of_le₀ (by linarith) (by positivity))
    rw [← hb_eq] at hnb
    exact ⟨hε0, (mul_le_mul_of_nonneg_left hε4 hB₃0).trans_eq (by ring),
      by dsimp [b]; positivity, by rw [hb_eq]; linarith, hnb.1, hnb.2.1, hnb.2.2⟩
  refine ⟨isBigO_zpow_neg_four (7 / 512) 1 fun n hn ↦ by
        dsimp only [ε]; simpa [div_div] using eps_sq_approx_bound hn,
    isBigO_zpow_neg_four (61 / 4096) 1 fun n hn ↦ by
        dsimp only [ε]; simpa [div_div] using eps_cube_approx_bound hn,
    isBigO_zpow_neg_four (B₃ / 256) 1 fun n hn ↦ ?_,
    isBigO_zpow_neg_four (B₃ / 256) 1 fun n hn ↦ ?_,
    isBigO_zpow_neg_four (B₃ / 256) 1 fun n hn ↦ ?_,
    isBigO_zpow_neg_four (B₃ / 128) 1 fun n hn ↦ ?_⟩
  · obtain ⟨_, hB4, _, _, _, _, hnb⟩ := hsetup n hn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (contDiff_riemannIntegrand.continuous.intervalIntegrable (μ := volume) 0 (b n))
      (contDiff_riemannIntegrand.continuous.intervalIntegrable (μ := volume) (b n) 1)
    rw [integral_riemannIntegrand_unit] at hsplit
    rw [show (∫ x in (0 : ℝ)..(b n), riemannIntegrand x) -
        (Real.pi * ciIntegralConst - Real.pi ^ 2 * (ε n) ^ 3 / 3) =
      -((∫ x in (b n)..1, riemannIntegrand x) - Real.pi ^ 2 * (ε n) ^ 3 / 3) by linarith, abs_neg]
    exact hnb.trans hB4
  · obtain ⟨hε0, hB4, _, _, _, hnb, _⟩ := hsetup n hn
    rw [show ε n * riemannIntegrand (b n) - Real.pi ^ 2 * (ε n) ^ 3 =
        ε n * (riemannIntegrand (b n) - Real.pi ^ 2 * (ε n) ^ 2) by ring,
      abs_mul, abs_of_nonneg hε0]
    exact (mul_le_mul_of_nonneg_left hnb hε0).trans
      ((show ε n * (B₃ * (ε n) ^ 3) = B₃ * (ε n) ^ 4 by ring).trans_le hB4)
  · obtain ⟨hε0, hB4, _, _, hnb, _, _⟩ := hsetup n hn
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε0 2)]
    exact (mul_le_mul_of_nonneg_left hnb (pow_nonneg hε0 2)).trans
      ((show (ε n) ^ 2 * (B₃ * (ε n) ^ 2) = B₃ * (ε n) ^ 4 by ring).trans_le hB4)
  · obtain ⟨hε0, hB4, hb0, hb1, _⟩ := hsetup n hn
    have hdiff3 : |iteratedDeriv 3 riemannIntegrand (b n) - iteratedDeriv 3 riemannIntegrand 0| ≤
        2 * B₃ := (abs_sub _ _).trans ((add_le_add (hB₃ _ ⟨hb0, hb1⟩)
      (hB₃ 0 (left_mem_Icc.mpr zero_le_one))).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε0 4)]
    exact (mul_le_mul_of_nonneg_left hdiff3 (pow_nonneg hε0 4)).trans
      ((show (ε n) ^ 4 * (2 * B₃) = 2 * (B₃ * (ε n) ^ 4) by ring).trans_le
        (by linarith [show 2 * ((B₃ / 256) / (n : ℝ) ^ 4) = (B₃ / 128) / (n : ℝ) ^ 4 by ring]))

private lemma riemannIntegrand_contDiff_four :
    ContDiff ℝ ((2 * 2 : ℕ) : ℕ∞ω) riemannIntegrand := by
  rw [show ((2 * 2 : ℕ) : ℕ∞ω) = 4 by norm_cast]; exact contDiff_riemannIntegrand.of_le (by simp)

private lemma em_main_isBigO (Q : ℝ → ℕ → ℝ) (c : ℕ → ℝ) (c₁ K : ℝ) (hc₁ : c 1 = c₁)
    (hK : 0 ≤ K)
    (hQ : ∀ n : ℕ, 1 ≤ n → ∀ B₄ : ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) (4 * (n : ℝ) / (4 * (n : ℝ) + 1)),
        |iteratedDeriv 4 riemannIntegrand x| ≤ B₄) →
      |Q (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) n -
          (∫ x in (0 : ℝ)..(4 * (n : ℝ) / (4 * (n : ℝ) + 1)), riemannIntegrand x) -
          ∑ k ∈ Finset.Icc 1 2, c k *
              ((4 * (n : ℝ) / (4 * (n : ℝ) + 1) - 0) / (n : ℝ)) ^ (2 * k) *
            (iteratedDeriv (2 * k - 1) riemannIntegrand (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) -
              iteratedDeriv (2 * k - 1) riemannIntegrand 0)| ≤
        K * B₄ * (4 * (n : ℝ) / (4 * (n : ℝ) + 1) - 0) ^ 5 / (n : ℝ) ^ 4) :
    (fun n : ℕ ↦ Q (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) n -
        (∫ x in (0 : ℝ)..(4 * (n : ℝ) / (4 * (n : ℝ) + 1)), riemannIntegrand x) -
        c₁ * (16 * (1 / (4 * (n : ℝ) + 1)) ^ 2) *
          (deriv riemannIntegrand (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) - Real.pi ^ 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  obtain ⟨_, B₄, _, hB₄0, _, hB₄⟩ := riemannIntegrand_compact_deriv_bounds
  obtain ⟨_, _, _, _, _, h_k2⟩ := riemannIntegrand_asymptotic_pieces
  have hrem : (fun n : ℕ ↦ Q (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) n -
      (∫ x in (0 : ℝ)..(4 * (n : ℝ) / (4 * (n : ℝ) + 1)), riemannIntegrand x) -
      (c₁ * (16 * (1 / (4 * (n : ℝ) + 1)) ^ 2) *
          (deriv riemannIntegrand (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) - Real.pi ^ 2) +
        c 2 * (256 * (1 / (4 * (n : ℝ) + 1)) ^ 4) *
          (iteratedDeriv 3 riemannIntegrand (4 * (n : ℝ) / (4 * (n : ℝ) + 1)) -
            iteratedDeriv 3 riemannIntegrand 0))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
    refine isBigO_zpow_neg_four (K * B₄) 1 fun n hn ↦ ?_
    have hb0 : 0 ≤ 4 * (n : ℝ) / (4 * (n : ℝ) + 1) := by positivity
    have hb1 : 4 * (n : ℝ) / (4 * (n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity]) (by positivity)
    have hbn : (4 * (n : ℝ) / (4 * (n : ℝ) + 1) - 0) / (n : ℝ) = 4 * (1 / (4 * (n : ℝ) + 1)) := by
      field_simp [show (n : ℝ) ≠ 0 by positivity, show 4 * (n : ℝ) + 1 ≠ 0 by positivity]; ring
    have hb5 : (4 * (n : ℝ) / (4 * (n : ℝ) + 1) - 0) ^ 5 ≤ 1 := by
      rw [sub_zero]; exact pow_le_one₀ hb0 hb1
    obtain ⟨hd0, _, _⟩ := riemannIntegrand_deriv_values
    have hem := hQ n hn B₄ fun x hx ↦ hB₄ x (Set.Icc_subset_Icc_right hb1 hx)
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hbn, hc₁,
      show 2 * 1 = 2 by rfl, show 2 * 1 - 1 = 1 by rfl,
      show 2 * 2 = 4 by rfl, show 2 * 2 - 1 = 3 by rfl, iteratedDeriv_one, hd0,
      show (4 * (1 / (4 * (n : ℝ) + 1))) ^ 2 = 16 * (1 / (4 * (n : ℝ) + 1)) ^ 2 by ring,
      show (4 * (1 / (4 * (n : ℝ) + 1))) ^ 4 = 256 * (1 / (4 * (n : ℝ) + 1)) ^ 4 by ring] at hem
    exact hem.trans ((div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hb5)
      (by positivity)).trans_eq (by ring))
  exact (hrem.add (h_k2.const_mul_left (c 2 * 256))).congr'
    (Eventually.of_forall fun n ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Asymptotic expansion of the even sum to `O(n⁻⁴)` (Eq. (45)). -/
theorem even_sum_asymptotic :
    (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ)) *
            Real.sin (4 * Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1)) ^ 2 -
          (Real.pi * ciIntegralConst / 2 - (Real.pi ^ 2 / 24) / (n : ℝ) ^ 2 +
            (5 * Real.pi ^ 2 / 384) / (n : ℝ) ^ 3)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  obtain ⟨h_eps_sq, h_eps_cube, h_int_b, h_fb, h_d1b, _⟩ := riemannIntegrand_asymptotic_pieces
  have h_trap := em_main_isBigO
    (fun b n ↦ intervalIntegral.compositeTrapezoidal riemannIntegrand 0 b n)
    (fun k ↦ (_root_.bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ)) (1 / 12)
    (1 / (12 * (2 * Real.pi) ^ 2)) (by simp [bernoulli_two, Nat.factorial]; norm_num)
    (by positivity) fun n hn B₄ hB ↦
      (Quadrature.abs_compositeTrapezoidal_eulerMaclaurin_sub_le (f := riemannIntegrand)
        (a := 0) (b := 4 * (n : ℝ) / (4 * (n : ℝ) + 1)) (B := B₄) (N := n) (R := 2)
        (by positivity) hn (by decide) riemannIntegrand_contDiff_four hB).trans_eq
        (by rw [show 2 * 2 - 2 = 2 by rfl, show 2 * 2 + 1 = 5 by rfl, show 2 * 2 = 4 by rfl])
  refine (((h_trap.const_mul_left (1 / 2)).add (h_int_b.const_mul_left (1 / 2))).add
    (h_fb.add ((h_d1b.const_mul_left (2 / 3)).sub
      ((h_eps_sq.const_mul_left (2 / 3 * Real.pi ^ 2)).add
        (h_eps_cube.const_mul_left (1 / 2 * Real.pi ^ 2)))))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [even_sum_eq_compositeTrapezoidal hn]; ring

/-- Asymptotic expansion of the odd sum to `O(n⁻⁴)` (Eq. (46)). -/
theorem odd_sum_asymptotic :
    (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) *
            Real.sin (2 * Real.pi * (2 * (k : ℝ) - 1) / (4 * (n : ℝ) + 1)) ^ 2 -
          (Real.pi * ciIntegralConst / 2 + (Real.pi ^ 2 / 48) / (n : ℝ) ^ 2 -
            (Real.pi ^ 2 / 384) / (n : ℝ) ^ 3)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  obtain ⟨h_eps_sq, h_eps_cube, h_int_b, _, h_d1b, _⟩ := riemannIntegrand_asymptotic_pieces
  have h_mid := em_main_isBigO
    (fun b n ↦ PaperLib.Quadrature.compositeMidpointSum riemannIntegrand 0 b n)
    Quadrature.midpointBernoulliCoeff (-1 / 24)
    ((1 + 2 / (2 : ℝ) ^ 4) * (1 / (12 * (2 * Real.pi) ^ 2)))
    Quadrature.midpointBernoulliCoeff_one (by positivity) fun n hn B₄ hB ↦
      (Quadrature.abs_compositeMidpointSum_eulerMaclaurin_sub_le (f := riemannIntegrand)
        (a := 0) (b := 4 * (n : ℝ) / (4 * (n : ℝ) + 1)) (B := B₄) (L := n) (R := 2)
        (by positivity) hn (by decide) riemannIntegrand_contDiff_four hB).trans_eq
        (by rw [show 2 * 2 - 2 = 2 by rfl, show 2 * 2 + 1 = 5 by rfl, show 2 * 2 = 4 by rfl])
  refine (((h_mid.const_mul_left (1 / 2)).add (h_int_b.const_mul_left (1 / 2))).add
    (((h_eps_sq.const_mul_left (1 / 3 * Real.pi ^ 2)).add
      (h_eps_cube.const_mul_left (1 / 2 * Real.pi ^ 2))).sub
      (h_d1b.const_mul_left (1 / 3)))).congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [odd_sum_eq_compositeMidpointSum n]; ring)
    EventuallyEq.rfl

/-- Asymptotic expansion of `f(θ_2) - f(θ_0)` to `O(n⁻⁴)` (Eq. (47)). -/
theorem diffFn_two_sub_zero_asymptotic :
    (fun n : ℕ ↦ diffFn n (extremumPt n 2) - diffFn n (extremumPt n 0) -
        (Real.pi ^ 2 / 32) / (n : ℝ) ^ 3) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℤ) := by
  have h_comb := ((even_sum_asymptotic.sub odd_sum_asymptotic).const_mul_left (-2)).add
    log_cos_asymptotic
  refine h_comb.congr' (Eventually.of_forall fun n ↦ ?_) (EventuallyEq.rfl)
  dsimp only; rw [diffFn_two_sub_zero n, split_even_odd_sum n]; ring

/-! ### 4. Global Maximum Location and Uniform Upper Bound -/

private lemma sin_mul_pi_add_nonneg {m : ℕ} {y : ℝ} (hy0 : (m : ℝ) * Real.pi ≤ y)
    (hy1 : y ≤ ((m : ℝ) + 1) * Real.pi) : 0 ≤ (-1 : ℝ) ^ m * Real.sin y := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hy0) (by linarith)
  have heq : Real.sin y = (-1 : ℝ) ^ m * Real.sin (y - (m : ℝ) * Real.pi) := by
    conv_lhs => rw [show y = (m : ℝ) * Real.pi + (y - (m : ℝ) * Real.pi) by ring]
    rw [Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  rwa [heq, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]

private lemma extremumPt_arg_le {n m : ℕ} {x : ℝ}
    (hx1 : extremumPt n m ≤ x) (hx2 : x ≤ extremumPt n (m + 1)) :
    (m : ℝ) * Real.pi ≤ ((4 * (n : ℝ) + 1) / 2) * x ∧
      ((4 * (n : ℝ) + 1) / 2) * x ≤ ((m : ℝ) + 1) * Real.pi := by
  have hden : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
  rw [extremumPt_apply] at hx1 hx2
  have h1 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ (4 * (n : ℝ) + 1) / 2)
  have h2 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ (4 * (n : ℝ) + 1) / 2)
  rw [show ((4 * (n : ℝ) + 1) / 2) * (2 * Real.pi * (m : ℝ) / (4 * (n : ℝ) + 1)) =
    (m : ℝ) * Real.pi by field_simp [hden.ne']] at h1
  rw [show ((4 * (n : ℝ) + 1) / 2) * (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (4 * (n : ℝ) + 1)) =
    ((m : ℝ) + 1) * Real.pi by push_cast; field_simp [hden.ne']] at h2
  exact ⟨h1, h2⟩

private lemma diffFn_le_even_of_mem_Ico {n k : ℕ} {φ : ℝ}
    (hlo : extremumPt n (2 * k) ≤ φ) (hhi : φ < extremumPt n (2 * k + 1)) (hpi : φ < Real.pi) :
    diffFn n φ ≤ diffFn n (extremumPt n (2 * k)) := by
  set D := Set.Ico (extremumPt n (2 * k)) (min (extremumPt n (2 * k + 1)) Real.pi)
  have hsub : D ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le
      (le_trans (by rw [extremumPt_apply]; positivity [Real.pi_pos]) hx.1),
      hx.2.trans_le (min_le_right _ _)⟩
  have hanti : AntitoneOn (diffFn n) D := antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    (fun _ hφ ↦ (hasDerivAt_diffFn n (hsub hφ)).continuousAt.continuousWithinAt)
    (fun _ hφ ↦ (hasDerivAt_diffFn n
      (hsub (interior_subset hφ))).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hcos := cos_half_pos_of_mem_Ioo (hsub (interior_subset hx))
      rw [(hasDerivAt_diffFn n (hsub (interior_subset hx))).deriv]; rw [interior_Ico] at hx
      obtain ⟨h1, h2⟩ := extremumPt_arg_le hx.1.le (hx.2.le.trans (min_le_left _ _))
      have hsin := sin_mul_pi_add_nonneg (m := 2 * k) h1 (by push_cast at h2 ⊢; exact h2)
      rw [(even_two_mul k).neg_one_pow, one_mul] at hsin
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin) (by positivity)
  exact hanti (left_mem_Ico.mpr (lt_min (hlo.trans_lt hhi) (hlo.trans_lt hpi)))
    ⟨hlo, lt_min hhi hpi⟩ hlo

private lemma diffFn_le_even_succ_of_mem_Icc {n k : ℕ} (hk : k + 1 ≤ n) {φ : ℝ}
    (hlo : extremumPt n (2 * k + 1) ≤ φ) (hhi : φ ≤ extremumPt n (2 * (k + 1))) :
    diffFn n φ ≤ diffFn n (extremumPt n (2 * (k + 1))) := by
  have hhi' : φ ≤ extremumPt n (2 * k + 1 + 1) := by
    rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  set D := Set.Icc (extremumPt n (2 * k + 1)) (extremumPt n (2 * k + 1 + 1))
  have hsub : D ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le
      (le_trans (by rw [extremumPt_apply]; positivity [Real.pi_pos]) hx.1),
      hx.2.trans_lt (extremumPt_mem_Ico (by omega)).2⟩
  have hmono : MonotoneOn (diffFn n) D := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ hφ ↦ (hasDerivAt_diffFn n (hsub hφ)).continuousAt.continuousWithinAt)
    (fun _ hφ ↦ (hasDerivAt_diffFn n
      (hsub (interior_subset hφ))).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hcos := cos_half_pos_of_mem_Ioo (hsub (interior_subset hx))
      rw [(hasDerivAt_diffFn n (hsub (interior_subset hx))).deriv]; rw [interior_Icc] at hx
      obtain ⟨h1, h2⟩ := extremumPt_arg_le hx.1.le hx.2.le
      have hs := sin_mul_pi_add_nonneg (m := 2 * k + 1) h1 (by push_cast at h2 ⊢; exact h2)
      rw [pow_succ, (even_two_mul k).neg_one_pow] at hs
      exact div_nonneg (by linarith) (by positivity)
  have hle := hmono ⟨hlo, hhi'⟩ (right_mem_Icc.mpr (hlo.trans hhi')) hhi'
  rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hle

/-- For all sufficiently large `n`, `diffFn n` attains its global maximum on `(-π, π)` at the last
positive extremum `θ_{2n} = 4πn / (4n + 1)`. -/
theorem exists_globalMax_at_last_extremum :
    ∃ M : ℕ, ∀ n > M, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      diffFn n θ ≤ diffFn n (extremumPt n (2 * n)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp diffFn_two_sub_zero_asymptotic
  rw [eventually_atTop] at hC; obtain ⟨N₁, hN₁⟩ := hC
  refine ⟨max N₁ (Nat.ceil (max C 0 * 32 / Real.pi ^ 2) + 1), fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_lt : max C 0 < (Real.pi ^ 2 / 32) * (n : ℝ) := by
    have h1 : (Nat.ceil (max C 0 * 32 / Real.pi ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hn.le
    have h2 : max C 0 * 32 / Real.pi ^ 2 < (n : ℝ) := (Nat.le_ceil _).trans_lt (by linarith)
    linarith [mul_lt_mul_of_pos_right h2 (by positivity [Real.pi_pos] : 0 < Real.pi ^ 2 / 32),
      show max C 0 * 32 / Real.pi ^ 2 * (Real.pi ^ 2 / 32) = max C 0 by
        field_simp [Real.pi_ne_zero]]
  have hbase : diffFn n (extremumPt n 0) < diffFn n (extremumPt n 2) := by
    have hbd := hN₁ n ((le_max_left _ _).trans hn.le)
    rw [Real.norm_eq_abs, show ‖(n : ℝ) ^ (-4 : ℤ)‖ = 1 / (n : ℝ) ^ 4 by
      rw [Real.norm_eq_abs, abs_zpow, abs_of_pos hn_pos, zpow_neg, one_div]; norm_cast] at hbd
    have hlt : C * (1 / (n : ℝ) ^ 4) < (Real.pi ^ 2 / 32) / (n : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans_lt
        (((div_lt_div_of_pos_right hC_lt (by positivity : 0 < (n : ℝ) ^ 4)).trans_eq
          (by field_simp [hn_pos.ne'])).trans_eq' (by ring))
    linarith [(abs_le.mp hbd).1]
  have hstep (k : ℕ) (hkn : k + 1 ≤ n) :
      diffFn n (extremumPt n (2 * k)) < diffFn n (extremumPt n (2 * k + 2)) := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have hlt := diffFn_maxima_diff_lt (n := n) (k := k + 1) (by omega) hkn
      have ih' := ih (by omega)
      rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hlt
      rw [show 2 * k + 2 = 2 * (k + 1) by omega] at ih'; linarith
  have hmax_even (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
      diffFn n (extremumPt n (2 * a)) ≤ diffFn n (extremumPt n (2 * b)) := by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact (ih (by omega)).trans (hstep _ hbn).le
  have hnonneg (φ : ℝ) (hφ : φ ∈ Set.Ico 0 Real.pi) :
      diffFn n φ ≤ diffFn n (extremumPt n (2 * n)) := by
    have hden_pos : 0 < 4 * (n : ℝ) + 1 := by positivity
    set c : ℝ := (4 * (n : ℝ) + 1) / (2 * Real.pi)
    have hc_pos : 0 < c := by dsimp [c]; positivity [Real.pi_pos]
    set j : ℕ := Nat.floor (c * φ)
    have hj_le_c : (j : ℝ) ≤ c * φ := Nat.floor_le (mul_nonneg hc_pos.le hφ.1)
    have hc_lt_j : c * φ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : 2 * Real.pi * (c * φ) = (4 * (n : ℝ) + 1) * φ := by
      dsimp [c]; field_simp [Real.pi_ne_zero]
    have hcpi : c * Real.pi = 2 * (n : ℝ) + 1 / 2 := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    have hc_ub : c * φ < ((2 * n + 1 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hφ.2 hc_pos; push_cast; linarith
    have hj_le : j ≤ 2 * n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hj_le_c.trans_lt hc_ub))
    have hlo : extremumPt n j ≤ φ := by
      rw [extremumPt_apply, div_le_iff₀ hden_pos]
      linarith [mul_le_mul_of_nonneg_left hj_le_c (by positivity [Real.pi_pos] : 0 ≤ 2 * Real.pi)]
    have hhi : φ < extremumPt n (j + 1) := by
      rw [extremumPt_apply, lt_div_iff₀ hden_pos]; push_cast
      linarith [mul_lt_mul_of_pos_left hc_lt_j (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)]
    rcases Nat.even_or_odd' j with ⟨k, hj_eq | hj_eq⟩ <;> rw [hj_eq] at hlo hhi
    · exact (diffFn_le_even_of_mem_Ico hlo hhi hφ.2).trans (hmax_even k n (by omega) le_rfl)
    · exact (diffFn_le_even_succ_of_mem_Icc (by omega) hlo (by
        simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using hhi.le)).trans
        (hmax_even (k + 1) n (by omega) le_rfl)
  rcases le_or_gt 0 θ with h0 | h0
  · exact hnonneg θ ⟨h0, hθ.2⟩
  · rw [← diffFn_neg]; exact hnonneg (-θ) ⟨by linarith, by linarith [hθ.1]⟩

/-- Explicit formula for `diffFn n` at the last extremum `θ_{2n}` (Eqs. (8)–(9)). -/
theorem diffFn_last_extremum_eq (n : ℕ) :
    diffFn n (extremumPt n (2 * n)) =
      (∑ k ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / (k : ℝ)) -
        (∑ k ∈ Finset.Icc 1 (2 * n),
          (2 : ℝ) / (k : ℝ) * Real.sin (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2) +
        Real.log (Real.sin (Real.pi / (8 * (n : ℝ) + 2))) + Real.log 2 := by
  have hden : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hcos_half : Real.cos (extremumPt n (2 * n) / 2) =
      Real.sin (Real.pi / (8 * (n : ℝ) + 2)) := by
    rw [extremumPt_apply, show 2 * Real.pi * ((2 * n : ℕ) : ℝ) / (4 * (n : ℝ) + 1) / 2 =
        Real.pi / 2 - Real.pi / (8 * (n : ℝ) + 2) by push_cast; field_simp [hden]; ring,
      Real.cos_pi_div_two_sub]
  have hsin_pos : 0 < Real.sin (Real.pi / (8 * (n : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos])
      (div_lt_self Real.pi_pos (by linarith [show (0 : ℝ) ≤ n by positivity]))
  have hsum : ∑ k ∈ Finset.Icc 1 (2 * n),
        (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * extremumPt n (2 * n)) =
      (∑ k ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / (k : ℝ)) - ∑ k ∈ Finset.Icc 1 (2 * n),
        (2 : ℝ) / (k : ℝ) * Real.sin (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℝ) * extremumPt n (2 * n) = (k : ℝ) * Real.pi - Real.pi * (k : ℝ) /
          (4 * (n : ℝ) + 1) by rw [extremumPt_apply]; push_cast; field_simp [hden]; ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero,
      show Real.pi * (k : ℝ) / (4 * (n : ℝ) + 1) =
        2 * (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) by
        rw [← mul_div_assoc, div_eq_div_iff hden (by positivity)]; ring,
      Real.cos_two_mul', Real.cos_sq', div_mul_eq_mul_div, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]; ring
  rw [diffFn_apply, hsum, hcos_half, Real.log_mul two_ne_zero hsin_pos.ne']; ring

private lemma sum_Icc_inv_eq_harmonic (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) = (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, harmonic_succ]; push_cast; simp

/-- Cancellation of logarithmic growth at `θ_{2n}`: `diffFn n (extremumPt n (2 * n)) = O(1)`
(Eqs. (9)–(10)). -/
theorem diffFn_last_extremum_isBigO :
    (fun n : ℕ ↦ diffFn n (extremumPt n (2 * n))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hharm : (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / (k : ℝ)) -
      Real.log (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    refine (((Real.tendsto_harmonic_sub_log.comp h2n).add
        (tendsto_const_nhds (x := Real.log 2))).isBigO_one (F := ℝ)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]
    rw [sum_Icc_inv_eq_harmonic, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))]; ring
  have hsin_sum : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (2 * n),
      (2 : ℝ) / (k : ℝ) * Real.sin (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨Real.pi ^ 2 / 8, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine (Finset.sum_le_sum (g := fun _ ↦
        4 * Real.pi ^ 2 * (n : ℝ) / (8 * (n : ℝ) + 2) ^ 2) fun k hk ↦ ?_).trans ?_
    · rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
      have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk.2
      have hsq : Real.sin (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2 ≤
          (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2 :=
        (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2).trans_eq
          (sq_abs _))
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by
        rw [show (2 : ℝ) / (k : ℝ) * (Real.pi * (k : ℝ) / (8 * (n : ℝ) + 2)) ^ 2 =
          2 * Real.pi ^ 2 / (8 * (n : ℝ) + 2) ^ 2 * (k : ℝ) by field_simp [hk_pos.ne']]
        exact (mul_le_mul_of_nonneg_left hk_le (by positivity)).trans_eq (by ring))
    · rw [Finset.sum_const, Nat.card_Icc, show 2 * n + 1 - 1 = 2 * n by omega, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by norm_num), ← sub_nonneg,
        show Real.pi ^ 2 * (8 * (n : ℝ) + 2) ^ 2 -
            2 * (n : ℝ) * (4 * Real.pi ^ 2 * (n : ℝ)) * 8 =
          Real.pi ^ 2 * (32 * (n : ℝ) + 4) by ring]
      positivity
  have hlog_sin : (fun n : ℕ ↦ Real.log (Real.sin (Real.pi / (8 * (n : ℝ) + 2))) +
      Real.log (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨Real.log 5, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_pos : 0 < 8 * (n : ℝ) + 2 := by positivity
    have hs_lo : 2 / (8 * (n : ℝ) + 2) ≤ Real.sin (Real.pi / (8 * (n : ℝ) + 2)) := by
      have hm := Real.mul_le_sin (by positivity [Real.pi_pos])
        (div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith) :
          Real.pi / (8 * (n : ℝ) + 2) ≤ Real.pi / 2)
      rwa [show 2 / Real.pi * (Real.pi / (8 * (n : ℝ) + 2)) = 2 / (8 * (n : ℝ) + 2) by
        field_simp [Real.pi_ne_zero]] at hm
    have hns_lo : (1 / 5 : ℝ) ≤ (n : ℝ) * Real.sin (Real.pi / (8 * (n : ℝ) + 2)) :=
      ((div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden_pos).mpr (by linarith)).trans
        ((by ring : 2 * (n : ℝ) / (8 * (n : ℝ) + 2) =
          (n : ℝ) * (2 / (8 * (n : ℝ) + 2))).le.trans (by gcongr))
    have hns_hi : (n : ℝ) * Real.sin (Real.pi / (8 * (n : ℝ) + 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity [Real.pi_pos]))
        (by positivity)).trans
        (by rw [mul_div_assoc', div_le_one hden_pos]; nlinarith [Real.pi_lt_four])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      show Real.log (Real.sin (Real.pi / (8 * (n : ℝ) + 2))) + Real.log (n : ℝ) =
        Real.log ((n : ℝ) * Real.sin (Real.pi / (8 * (n : ℝ) + 2))) by
        rw [Real.log_mul (by positivity) (lt_of_lt_of_le (by positivity) hs_lo).ne', add_comm],
      abs_of_nonpos (Real.log_nonpos (by linarith) hns_hi), neg_le]
    exact (show -Real.log 5 = Real.log (1 / 5) by rw [← Real.log_inv]; norm_num).symm ▸
      Real.log_le_log (by norm_num) hns_lo
  refine (((hharm.sub hsin_sum).add hlog_sin).add
    ((tendsto_const_nhds (x := Real.log 2)).isBigO_one (F := ℝ))).congr'
    (Eventually.of_forall fun n ↦ by dsimp only; rw [diffFn_last_extremum_eq]; ring)
    EventuallyEq.rfl

/-- Uniform upper bound on `diffFn n θ` across all `n : ℕ` and `θ ∈ (-π, π)` (Eq. (10)). -/
theorem exists_const_diffFn_le :
    ∃ C : ℝ, ∀ n : ℕ, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, diffFn n θ ≤ C := by
  obtain ⟨M₀, hM₀⟩ := exists_globalMax_at_last_extremum
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_one_nat_atTop_iff.mp diffFn_last_extremum_isBigO
  refine ⟨max C₀ (2 * (M₀ : ℝ) + Real.log 2), fun n θ hθ ↦ ?_⟩
  by_cases hn : M₀ < n
  · have hCn := hC₀ n; rw [Real.norm_eq_abs] at hCn
    exact (hM₀ n hn θ hθ).trans ((le_abs_self _).trans (hCn.trans (le_max_left _ _)))
  · have hnm : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast Nat.le_of_not_lt hn
    have hcos_pos := cos_half_pos_of_mem_Ioo hθ
    have hlog : Real.log (2 * Real.cos (θ / 2)) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith [Real.cos_le_one (θ / 2)])
    have hsum : ∑ k ∈ Finset.Icc 1 (2 * n),
        (-1 : ℝ) ^ k / (k : ℝ) * Real.cos ((k : ℝ) * θ) ≤ 2 * (n : ℝ) := by
      refine (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans ?_).trans (by
        rw [Finset.sum_const, Nat.card_Icc, show 2 * n + 1 - 1 = 2 * n by omega, nsmul_eq_mul,
          mul_one, Nat.cast_mul, Nat.cast_ofNat])
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith),
        one_div]
      exact (mul_le_mul (inv_le_one_of_one_le₀ hk1) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [diffFn_apply]
    exact (add_le_add hsum hlog).trans ((by linarith : 2 * (n : ℝ) + Real.log 2 ≤
      2 * (M₀ : ℝ) + Real.log 2).trans (le_max_right _ _))

end Papers.arxiv_2201_00630
