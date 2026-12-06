module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10573.FourierDuality
public import Papers.arxiv_2205_10573.SuperResolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalized Random Harmonic Ensemble, Elementary Operators, and Parametric ODE Benchmarks

Formalization of the normalized random harmonic ensemble `R(k_min, k_max, σ)`, the elementary
linear and nonlinear benchmark operators on `[-1, 1]`, and the parametric ODE high-frequency
super-resolution triviality theorem from V. Fanaskov and I. Oseledets, *Spectral Neural Operators*
(`arXiv:2205.10573v2`):

1. **Normalized random harmonic ensemble**: band-limited real harmonic polynomials
   `realHarmonicBand` (`x ↦ Re(∑_{k = kmin}^{kmax} d_k exp(i π k x))`), global `C^n` smoothness,
   `L^2`-normalized samples `normalizedHarmonicSample`, positive scaling invariance, Parseval's
   identity `integral_realHarmonicBand_sq`, and exact unit `L^2([-1, 1])` norm
   `integral_normalizedHarmonicSample_sq` for `1 ≤ kmin`.
2. **Elementary benchmark operators**: anchored indefinite integration `indefiniteIntegralOp`,
   nonlinear spatial-shift product `shiftProductOp`, and differentiation `derivOp`, together with
   exact closed-form harmonic formulas on `realHarmonicBand`.
3. **Parametric ODE & high-frequency super-resolution triviality**: spectral antiderivative
   `parametricODEAntideriv`, exact classical IVP solution `parametricODESol` of `y'(t) = y(t) f(t)`,
   global classical uniqueness on `ℝ`, uniform `O((1 + Δk)^{-1})` phase and `O((1 + Δk)^{-2})`
   quadratic linearization bounds on `[1 + Δk, 30 + Δk]`, and `O((1 + Δk)^{-1})` convergence to `0`
   of the constant-`1` predictor's continuous relative `L^2([-1, 1])` error as `Δk → ∞`.

## Main declarations

* `realHarmonicBand`, `realHarmonicBand_def`, `realHarmonicBand_apply`,
  `contDiff_realHarmonicBand`, `continuous_realHarmonicBand`, `normalizedHarmonicSample`,
  `normalizedHarmonicSample_def`, `normalizedHarmonicSample_apply`,
  `normalizedHarmonicSample_scale_pos`, `integral_realHarmonicBand_sq`,
  `integral_normalizedHarmonicSample_sq`.
* `indefiniteIntegralOp`, `indefiniteIntegralOp_def`, `indefiniteIntegralOp_apply`,
  `shiftProductOp`, `shiftProductOp_def`, `shiftProductOp_apply`, `derivOp`, `derivOp_def`,
  `derivOp_apply`, `realHarmonicBand_add_one`, `hasDerivAt_realHarmonicBand`,
  `derivOp_realHarmonicBand`, `indefiniteIntegralOp_realHarmonicBand`,
  `shiftProductOp_realHarmonicBand`.
* `parametricODEAntideriv`, `parametricODEAntideriv_def`, `parametricODEAntideriv_apply`,
  `parametricODESol`, `parametricODESol_def`, `parametricODESol_apply`, `parametricODESol_zero`,
  `parametricODESol_pos`, `hasDerivAt_parametricODEAntideriv`, `hasDerivAt_parametricODESol`,
  `parametricODESol_unique`, `abs_parametricODEAntideriv_shifted_le`,
  `abs_parametricODESol_sub_linearization_le`, `highFreqODEConst`, `highFreqODEConst_def`,
  `highFreqODEConst_pos`, `relativeL2RealIntervalError_const_one_parametricODESol_le`,
  `tendsto_relativeL2RealIntervalError_const_one_parametricODESol`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 5.1 and
  Appendix B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open Filter Set Topology MeasureTheory intervalIntegral

/-! ### Section 1: Normalized Random Harmonic Ensemble & Elementary Operators -/

/-- Real-part harmonic band `x ↦ Re(∑_{k = kmin}^{kmax} d_k exp(i π k x))`. -/
@[nolint defsWithUnderscore]
noncomputable def realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc kmin kmax, d k * trigHarmonic (k : ℤ) x).re

/-- Unfolding equation for `realHarmonicBand`. -/
theorem realHarmonicBand_def (kmin kmax : ℕ) (d : ℕ → ℂ) :
    realHarmonicBand kmin kmax d =
      fun x ↦ (∑ k ∈ Finset.Icc kmin kmax, d k * trigHarmonic (k : ℤ) x).re := by rfl

/-- Pointwise evaluation of `realHarmonicBand`. -/
@[simp, grind =] theorem realHarmonicBand_apply (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    realHarmonicBand kmin kmax d x =
      (∑ k ∈ Finset.Icc kmin kmax, d k * trigHarmonic (k : ℤ) x).re := by rfl

/-- Global `C^n` smoothness of `realHarmonicBand kmin kmax d`. -/
@[fun_prop] theorem contDiff_realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (realHarmonicBand kmin kmax d) :=
  Complex.reCLM.contDiff.comp
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trigHarmonic (k : ℤ) n))

/-- Continuity of `realHarmonicBand kmin kmax d`. -/
@[fun_prop] theorem continuous_realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) :
    Continuous (realHarmonicBand kmin kmax d) :=
  (contDiff_realHarmonicBand kmin kmax d 0).continuous

/-- Normalized random harmonic sample `Re(∑_{k=kmin}^{kmax} d_k e^{i π k x}) / √(∑ ‖d_k‖^2)` from
`R(k_min, k_max, σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedHarmonicSample (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) : ℝ :=
  realHarmonicBand kmin kmax d x / Real.sqrt (∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2)

/-- Unfolding equation for `normalizedHarmonicSample`. -/
theorem normalizedHarmonicSample_def (kmin kmax : ℕ) (d : ℕ → ℂ) :
    normalizedHarmonicSample kmin kmax d = fun x ↦
      realHarmonicBand kmin kmax d x / Real.sqrt (∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2) := by rfl

/-- Pointwise evaluation of `normalizedHarmonicSample`. -/
@[simp, grind =] theorem normalizedHarmonicSample_apply (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    normalizedHarmonicSample kmin kmax d x =
      realHarmonicBand kmin kmax d x / Real.sqrt (∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2) := by rfl

/-- Positive scalar invariance of `normalizedHarmonicSample` (`α > 0`). -/
theorem normalizedHarmonicSample_scale_pos {kmin kmax : ℕ} {α : ℝ} (hα : 0 < α)
    (d : ℕ → ℂ) (x : ℝ) :
    normalizedHarmonicSample kmin kmax (fun k ↦ (α : ℂ) * d k) x =
      normalizedHarmonicSample kmin kmax d x := by
  rw [normalizedHarmonicSample_apply, normalizedHarmonicSample_apply, realHarmonicBand_apply,
    realHarmonicBand_apply]
  have hnum : (∑ k ∈ Finset.Icc kmin kmax, (α : ℂ) * d k * trigHarmonic (k : ℤ) x).re =
      α * (∑ k ∈ Finset.Icc kmin kmax, d k * trigHarmonic (k : ℤ) x).re := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, Complex.re_ofReal_mul]
  have hden : Real.sqrt (∑ k ∈ Finset.Icc kmin kmax, ‖(α : ℂ) * d k‖ ^ 2) =
      α * Real.sqrt (∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2) := by
    rw [show (∑ k ∈ Finset.Icc kmin kmax, ‖(α : ℂ) * d k‖ ^ 2) =
      α ^ 2 * ∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, mul_pow],
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  rw [hnum, hden, mul_div_mul_left _ _ hα.ne']

/-- Exact Parseval identity on `[-1, 1]` for `realHarmonicBand kmin kmax d` when `1 ≤ kmin`:
`∫_{-1}^1 (realHarmonicBand kmin kmax d x)^2 dx = ∑_{k = kmin}^{kmax} ‖d_k‖^2`. -/
theorem integral_realHarmonicBand_sq {kmin kmax : ℕ} (hk : 1 ≤ kmin) (d : ℕ → ℂ) :
    ∫ x in (-1 : ℝ)..1, (realHarmonicBand kmin kmax d x) ^ 2 =
      ∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2 := by
  let S := Finset.Icc kmin kmax
  let z : ℝ → ℂ := fun x ↦ ∑ k ∈ S, d k * trigHarmonic (k : ℤ) x
  have hsq : ∀ x : ℝ, (realHarmonicBand kmin kmax d x) ^ 2 =
      (1 / 2 : ℝ) * ((z x * z x).re + (z x * star (z x)).re) := fun x ↦ by
    change (z x).re ^ 2 = _
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hint_z : Continuous z := by dsimp [z]; fun_prop
  have hre_int : ∀ {F : ℝ → ℂ}, Continuous F →
      (∫ x in (-1 : ℝ)..1, (F x).re) = (∫ x in (-1 : ℝ)..1, F x).re := fun hF ↦
    Complex.reCLM.intervalIntegral_comp_comm (hF.intervalIntegrable (-1) 1)
  have hzz : ∫ x in (-1 : ℝ)..1, z x * z x = 0 := by
    have hexp : (fun x : ℝ ↦ z x * z x) = fun x : ℝ ↦
        ∑ j ∈ S, ∑ k ∈ S, (d j * d k) * trigHarmonic ((j + k : ℕ) : ℤ) x := funext fun x ↦ by
      change (∑ j ∈ S, d j * trigHarmonic (j : ℤ) x) * (∑ k ∈ S, d k * trigHarmonic (k : ℤ) x) = _
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_add, trigHarmonic_add_freq]; ring
    rw [hexp, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hpos : ((j + k : ℕ) : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [intervalIntegral.integral_const_mul, integral_trigHarmonic, ite_eq_right hpos, mul_zero]
      · intro k _; exact ((continuous_trigHarmonic _).const_mul _).intervalIntegrable (-1) 1
    · intro j _
      exact (ContDiff.sum (n := 0) fun k _ ↦
        contDiff_const.mul (contDiff_trigHarmonic _ 0)).continuous.intervalIntegrable (-1) 1
  have hzz_norm : ∫ x in (-1 : ℝ)..1, z x * star (z x) =
      2 * ∑ k ∈ S, ((‖d k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : (fun x : ℝ ↦ z x * star (z x)) = fun x : ℝ ↦ ∑ j ∈ S, ∑ k ∈ S,
        (d j * star (d k)) * (trigHarmonic (j : ℤ) x * star (trigHarmonic (k : ℤ) x)) :=
      funext fun x ↦ by
        change (∑ j ∈ S, d j * trigHarmonic (j : ℤ) x) *
          star (∑ k ∈ S, d k * trigHarmonic (k : ℤ) x) = _
        rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul]; ring
    rw [hexp, intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_trigHarmonic_mul_conj]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]; ring
        · intro k _ hkj; rw [ite_eq_right (Nat.cast_injective.ne hkj.symm), mul_zero]
        · intro hnot; exact absurd hj hnot
      · intro k _
        exact (((continuous_trigHarmonic _).mul
          (continuous_trigHarmonic _).star).const_mul _).intervalIntegrable (-1) 1
    · intro j _
      exact (IntervalIntegrable.sum S (μ := volume) (a := -1) (b := 1) fun k _ ↦
        (((continuous_trigHarmonic (j : ℤ)).mul
          (continuous_trigHarmonic (k : ℤ)).star).const_mul
          (d j * star (d k))).intervalIntegrable (-1) 1).congr
          (fun x _ ↦ Finset.sum_apply x S _)
  simp_rw [hsq]
  have hint_re1 : IntervalIntegrable (fun x : ℝ ↦ (z x * z x).re) volume (-1) 1 :=
    (Complex.continuous_re.comp (hint_z.mul hint_z)).intervalIntegrable (-1) 1
  have hint_re2 : IntervalIntegrable (fun x : ℝ ↦ (z x * star (z x)).re) volume (-1) 1 :=
    (Complex.continuous_re.comp (hint_z.mul hint_z.star)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_re1 hint_re2,
    hre_int (F := fun x ↦ z x * z x) (hint_z.mul hint_z),
    hre_int (F := fun x ↦ z x * star (z x)) (hint_z.mul hint_z.star), hzz, hzz_norm,
    Complex.zero_re, zero_add, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.ofReal_re]; ring

/-- **Exact Unit `L^2([-1, 1])` Norm Theorem** for `normalizedHarmonicSample`: whenever `1 ≤ kmin`
and `∑_{k = kmin}^{kmax} ‖d_k‖^2 ≠ 0`,
`∫_{-1}^1 (normalizedHarmonicSample kmin kmax d x)^2 dx = 1`. -/
theorem integral_normalizedHarmonicSample_sq {kmin kmax : ℕ} (hk : 1 ≤ kmin) {d : ℕ → ℂ}
    (hd : ∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2 ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (normalizedHarmonicSample kmin kmax d x) ^ 2 = 1 := by
  have hpos : 0 < ∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hd.symm
  rw [show (fun x : ℝ ↦ (normalizedHarmonicSample kmin kmax d x) ^ 2) =
    fun x : ℝ ↦ (1 / ∑ k ∈ Finset.Icc kmin kmax, ‖d k‖ ^ 2) *
      (realHarmonicBand kmin kmax d x) ^ 2 from funext fun x ↦ by
        rw [normalizedHarmonicSample_apply, div_pow, Real.sq_sqrt hpos.le, one_div_mul_eq_div],
    intervalIntegral.integral_const_mul, integral_realHarmonicBand_sq hk, one_div_mul_cancel hd]

/-- Section 5.1.1 indefinite integration operator `f ↦ (x ↦ ∫_{-1}^x f(y) dy)` anchored at `-1`. -/
@[nolint defsWithUnderscore]
noncomputable def indefiniteIntegralOp (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (-1 : ℝ)..x, f y

/-- Unfolding equation for `indefiniteIntegralOp`. -/
theorem indefiniteIntegralOp_def (f : ℝ → ℝ) :
    indefiniteIntegralOp f = fun x ↦ ∫ y in (-1 : ℝ)..x, f y := by rfl

/-- Pointwise evaluation of `indefiniteIntegralOp`. -/
@[simp, grind =] theorem indefiniteIntegralOp_apply (f : ℝ → ℝ) (x : ℝ) :
    indefiniteIntegralOp f x = ∫ y in (-1 : ℝ)..x, f y := by rfl

/-- Section 5.1.1 nonlinear shift-product operator `f ↦ (x ↦ f(x) * f(x + 1))`. -/
@[nolint defsWithUnderscore]
def shiftProductOp (f : ℝ → ℝ) (x : ℝ) : ℝ := f x * f (x + 1)

/-- Unfolding equation for `shiftProductOp`. -/
theorem shiftProductOp_def (f : ℝ → ℝ) : shiftProductOp f = fun x ↦ f x * f (x + 1) := by rfl

/-- Pointwise evaluation of `shiftProductOp`. -/
@[simp, grind =] theorem shiftProductOp_apply (f : ℝ → ℝ) (x : ℝ) :
    shiftProductOp f x = f x * f (x + 1) := by rfl

/-- Section 5.1.1 differentiation operator `f ↦ deriv f`. -/
@[nolint defsWithUnderscore]
noncomputable def derivOp (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x

/-- Unfolding equation for `derivOp`. -/
theorem derivOp_def (f : ℝ → ℝ) : derivOp f = deriv f := by rfl

/-- Pointwise evaluation of `derivOp`. -/
@[simp, grind =] theorem derivOp_apply (f : ℝ → ℝ) (x : ℝ) : derivOp f x = deriv f x := by rfl

/-- Half-period spatial shift `+ 1` on `realHarmonicBand` flips odd harmonics by `(-1)^k`. -/
theorem realHarmonicBand_add_one (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    realHarmonicBand kmin kmax d (x + 1) =
      realHarmonicBand kmin kmax (fun k ↦ (-1 : ℂ) ^ k * d k) x := by
  rw [realHarmonicBand_apply, realHarmonicBand_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [trigHarmonic_add_one, zpow_natCast]; ring

/-- Pointwise `HasDerivAt` of `realHarmonicBand kmin kmax d`. -/
theorem hasDerivAt_realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (realHarmonicBand kmin kmax d)
      (realHarmonicBand kmin kmax (fun k ↦ Complex.I * Real.pi * (k : ℂ) * d k) x) x := by
  have hc : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.Icc kmin kmax, d k * trigHarmonic (k : ℤ) y)
      (∑ k ∈ Finset.Icc kmin kmax,
        (Complex.I * (Real.pi : ℂ) * (k : ℂ) * d k) * trigHarmonic (k : ℤ) x) x :=
    (HasDerivAt.fun_sum fun (k : ℕ) _ ↦
      (hasDerivAt_trigHarmonic (k : ℤ) x).const_mul (d k)).congr_deriv
        (Finset.sum_congr rfl fun (k : ℕ) _ ↦ by push_cast; ring)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc

/-- Exact harmonic formula for `deriv` (`derivOp`) on `realHarmonicBand`. -/
theorem derivOp_realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    derivOp (realHarmonicBand kmin kmax d) x =
      realHarmonicBand kmin kmax (fun k ↦ Complex.I * Real.pi * (k : ℂ) * d k) x :=
  (hasDerivAt_realHarmonicBand kmin kmax d x).deriv

/-- Exact closed-form harmonic expansion for `indefiniteIntegralOp` on `realHarmonicBand`
(`1 ≤ kmin`). -/
theorem indefiniteIntegralOp_realHarmonicBand {kmin kmax : ℕ} (hk : 1 ≤ kmin)
    (d : ℕ → ℂ) (x : ℝ) :
    indefiniteIntegralOp (realHarmonicBand kmin kmax d) x =
      realHarmonicBand kmin kmax (fun k ↦ d k / (Complex.I * Real.pi * (k : ℂ))) x -
        realHarmonicBand kmin kmax (fun k ↦ d k / (Complex.I * Real.pi * (k : ℂ))) (-1) := by
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) x, HasDerivAt
      (realHarmonicBand kmin kmax (fun k ↦ d k / (Complex.I * Real.pi * (k : ℂ))))
      (realHarmonicBand kmin kmax d y) y := fun y _ ↦ by
    refine (hasDerivAt_realHarmonicBand kmin kmax _ y).congr_deriv ?_
    rw [realHarmonicBand_apply, realHarmonicBand_apply]; congr 1
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk_ne : Complex.I * (Real.pi : ℂ) * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk_mem).1; omega))
    rw [mul_div_cancel₀ _ hk_ne]
  rw [indefiniteIntegralOp_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_realHarmonicBand kmin kmax d).intervalIntegrable (-1) x)

/-- Exact closed-form harmonic expansion for `shiftProductOp` on `realHarmonicBand`:
`f(x) * f(x + 1)` expands into sum-and-difference harmonics up to frequency `2 * kmax`. -/
theorem shiftProductOp_realHarmonicBand (kmin kmax : ℕ) (d : ℕ → ℂ) (x : ℝ) :
    shiftProductOp (realHarmonicBand kmin kmax d) x =
      (1 / 2) * ∑ j ∈ Finset.Icc kmin kmax, ∑ k ∈ Finset.Icc kmin kmax,
        ((-1 : ℝ) ^ k * ((d j * d k * trigHarmonic ((j + k : ℕ) : ℤ) x).re +
          (d j * star (d k) * trigHarmonic ((j : ℤ) - (k : ℤ)) x).re)) := by
  rw [shiftProductOp_apply, realHarmonicBand_add_one, realHarmonicBand_apply,
    realHarmonicBand_apply]
  have hre_mul : ∀ z w : ℂ, z.re * w.re = (1 / 2) * ((z * w).re + (z * star w).re) := fun z w ↦ by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hre_mul, star_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Complex.re_sum, Complex.re_sum]
  simp_rw [Complex.re_sum, ← Finset.sum_add_distrib]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have hstar_pow : star ((-1 : ℂ) ^ k) = ((-1 : ℂ) ^ k) := by
    rw [hpow, Complex.star_def, Complex.conj_ofReal]
  rw [show d j * trigHarmonic (j : ℤ) x * (((-1 : ℂ) ^ k * d k) * trigHarmonic (k : ℤ) x) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * (d j * d k * trigHarmonic ((j + k : ℕ) : ℤ) x) by
        rw [Nat.cast_add, trigHarmonic_add_freq, hpow]; ring,
    show d j * trigHarmonic (j : ℤ) x * star (((-1 : ℂ) ^ k * d k) * trigHarmonic (k : ℤ) x) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * (d j * star (d k) * trigHarmonic ((j : ℤ) - (k : ℤ)) x) by
        rw [star_mul, star_mul, hstar_pow, ← trigHarmonic_mul_conj, hpow]; ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring

/-! ### Section 2: Parametric ODE & High-Frequency Super-Resolution Triviality -/

/-- Spectral antiderivative `Re(∑_{j = kmin}^{kmax} (c_j / (i j π)) exp(i j π t))` for the
parametric ODE `y'(t) = y(t) f(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def parametricODEAntideriv (kmin kmax : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc kmin kmax,
    (c j / (Complex.I * (j : ℂ) * Real.pi)) * trigHarmonic (j : ℤ) t).re

/-- Unfolding equation for `parametricODEAntideriv`. -/
theorem parametricODEAntideriv_def (kmin kmax : ℕ) (c : ℕ → ℂ) :
    parametricODEAntideriv kmin kmax c = fun t ↦ (∑ j ∈ Finset.Icc kmin kmax,
      (c j / (Complex.I * (j : ℂ) * Real.pi)) * trigHarmonic (j : ℤ) t).re := by rfl

/-- Pointwise evaluation of `parametricODEAntideriv`. -/
@[simp, grind =] theorem parametricODEAntideriv_apply (kmin kmax : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    parametricODEAntideriv kmin kmax c t = (∑ j ∈ Finset.Icc kmin kmax,
      (c j / (Complex.I * (j : ℂ) * Real.pi)) * trigHarmonic (j : ℤ) t).re := by rfl

/-- Exact closed-form classical solution `y(t) = exp(parametricODEAntideriv kmin kmax c t)` of the
parametric ODE `y'(t) = y(t) f(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def parametricODESol (kmin kmax : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (parametricODEAntideriv kmin kmax c t)

/-- Unfolding equation for `parametricODESol`. -/
theorem parametricODESol_def (kmin kmax : ℕ) (c : ℕ → ℂ) :
    parametricODESol kmin kmax c = fun t ↦ Real.exp (parametricODEAntideriv kmin kmax c t) := by rfl

/-- Pointwise evaluation of `parametricODESol`. -/
@[simp, grind =] theorem parametricODESol_apply (kmin kmax : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    parametricODESol kmin kmax c t = Real.exp (parametricODEAntideriv kmin kmax c t) := by rfl

/-- Initial value identity `parametricODESol kmin kmax c 0 = exp(parametricODEAntideriv ... 0)`. -/
theorem parametricODESol_zero (kmin kmax : ℕ) (c : ℕ → ℂ) :
    parametricODESol kmin kmax c 0 = Real.exp (parametricODEAntideriv kmin kmax c 0) := by rfl

/-- Strict positivity of `parametricODESol kmin kmax c t`. -/
theorem parametricODESol_pos (kmin kmax : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    0 < parametricODESol kmin kmax c t := Real.exp_pos _

/-- Exact derivative of `parametricODEAntideriv kmin kmax c` when `1 ≤ kmin`:
`d/dt (parametricODEAntideriv kmin kmax c t) = realHarmonicBand kmin kmax c t`. -/
theorem hasDerivAt_parametricODEAntideriv {kmin kmax : ℕ} (hk : 1 ≤ kmin) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (parametricODEAntideriv kmin kmax c) (realHarmonicBand kmin kmax c t) t := by
  refine (hasDerivAt_realHarmonicBand kmin kmax
    (fun j ↦ c j / (Complex.I * (j : ℂ) * Real.pi)) t).congr_deriv ?_
  rw [realHarmonicBand_apply, realHarmonicBand_apply]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ne : Complex.I * (j : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero
      (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * (c j / (Complex.I * (j : ℂ) * (Real.pi : ℂ))) =
    (Complex.I * (j : ℂ) * (Real.pi : ℂ)) * (c j / (Complex.I * (j : ℂ) * (Real.pi : ℂ))) by ring,
    mul_div_cancel₀ _ hj_ne]

/-- Exact classical IVP satisfaction for `parametricODESol` (`1 ≤ kmin`). -/
theorem hasDerivAt_parametricODESol {kmin kmax : ℕ} (hk : 1 ≤ kmin) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (parametricODESol kmin kmax c)
      (parametricODESol kmin kmax c t * realHarmonicBand kmin kmax c t) t :=
  (hasDerivAt_parametricODEAntideriv hk c t).exp

/-- Global classical IVP uniqueness for the parametric ODE `y'(t) = y(t) f(t)` (`1 ≤ kmin`). -/
theorem parametricODESol_unique {kmin kmax : ℕ} (hk : 1 ≤ kmin) (c : ℕ → ℂ) {y : ℝ → ℝ}
    (hy_deriv : ∀ t : ℝ, HasDerivAt y (y t * realHarmonicBand kmin kmax c t) t)
    (hy0 : y 0 = parametricODESol kmin kmax c 0) :
    y = parametricODESol kmin kmax c := by
  let Φ : ℝ → ℝ := parametricODEAntideriv kmin kmax c
  let q : ℝ → ℝ := fun t ↦ y t * Real.exp (-Φ t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q 0 t := fun t ↦
    ((hy_deriv t).mul ((hasDerivAt_parametricODEAntideriv hk c t).neg.exp)).congr_deriv (by ring)
  ext t
  have ht : q t = q 0 := is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
    (fun s ↦ (hq_deriv s).deriv) t 0
  dsimp [q] at ht
  rw [hy0, parametricODESol_apply, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
  calc y t = (y t * Real.exp (-Φ t)) * Real.exp (Φ t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = parametricODESol kmin kmax c t := by rw [ht, one_mul]; rfl

private lemma abs_exp_sub_one_le_mul_exp {ξ M : ℝ} (hξ : |ξ| ≤ M) :
    |Real.exp ξ - 1| ≤ M * Real.exp M := by
  have hM : 0 ≤ M := (abs_nonneg ξ).trans hξ
  rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
  · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope Real.exp hneg
      Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
    rw [Real.deriv_exp, Real.exp_zero, zero_sub, eq_div_iff (neg_ne_zero.mpr hneg.ne)] at hslope
    rw [show Real.exp ξ - 1 = Real.exp η * ξ by linarith, abs_mul, abs_of_pos (Real.exp_pos η),
      mul_comm]
    exact mul_le_mul hξ (Real.exp_le_exp.mpr (hη.2.le.trans hM)) (Real.exp_pos η).le hM
  · rw [Real.exp_zero, sub_self, abs_zero]; positivity
  · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope Real.exp hpos
      Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
    rw [Real.deriv_exp, Real.exp_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
    rw [hslope.symm, abs_mul, abs_of_pos (Real.exp_pos η), mul_comm]
    exact mul_le_mul hξ (Real.exp_le_exp.mpr (hη.2.le.trans ((le_abs_self ξ).trans hξ)))
      (Real.exp_pos η).le hM

private lemma abs_exp_sub_one_sub_le {u : ℝ} : |Real.exp u - (1 + u)| ≤ u ^ 2 * Real.exp |u| := by
  let g : ℝ → ℝ := fun s ↦ Real.exp s - 1 - s
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp s - 1) s := fun s ↦
    ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
  have hdiff_g : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hneg
      hdiff_g.continuous.continuousOn hdiff_g.differentiableOn
    rw [(hg_deriv ξ).deriv, hg0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hneg.ne)] at hslope
    have hξ_abs : |ξ| ≤ |u| := by rw [abs_of_neg hξ.2, abs_of_neg hneg]; linarith [hξ.1]
    calc |Real.exp u - (1 + u)| = |u| * |Real.exp ξ - 1| := by
          rw [← abs_mul, show Real.exp u - (1 + u) = u * (Real.exp ξ - 1) by
            dsimp [g] at hslope; linarith]
      _ ≤ |u| * (|u| * Real.exp |u|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul_exp hξ_abs) (abs_nonneg u)
      _ = u ^ 2 * Real.exp |u| := by rw [← mul_assoc, ← sq, sq_abs]
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hpos
      hdiff_g.continuous.continuousOn hdiff_g.differentiableOn
    rw [(hg_deriv ξ).deriv, hg0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
    have hξ_abs : |ξ| ≤ |u| := by rw [abs_of_pos hξ.1, abs_of_pos hpos]; exact hξ.2.le
    calc |Real.exp u - (1 + u)| = |u| * |Real.exp ξ - 1| := by
          rw [← abs_mul, show Real.exp u - (1 + u) = u * (Real.exp ξ - 1) by
            dsimp [g] at hslope; linarith]
      _ ≤ |u| * (|u| * Real.exp |u|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_mul_exp hξ_abs) (abs_nonneg u)
      _ = u ^ 2 * Real.exp |u| := by rw [← mul_assoc, ← sq, sq_abs]

/-- **Appendix B Uniform High-Frequency Phase Bound**: for any `c : ℕ → ℂ` on `[1 + Δk, 30 + Δk]`
with `∑ ‖c_j‖^2 ≤ 1`, `|parametricODEAntideriv (1 + Δk) (30 + Δk) c t| ≤ √30 / ((1 + Δk) * π)`. -/
theorem abs_parametricODEAntideriv_shifted_le (Δk : ℕ) {c : ℕ → ℂ}
    (hc : ∑ j ∈ Finset.Icc (1 + Δk) (30 + Δk), ‖c j‖ ^ 2 ≤ 1) (t : ℝ) :
    |parametricODEAntideriv (1 + Δk) (30 + Δk) c t| ≤
      Real.sqrt 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi) := by
  let S := Finset.Icc (1 + Δk) (30 + Δk)
  have hden_pos : (0 : ℝ) < ((1 + Δk : ℕ) : ℝ) * Real.pi := by positivity
  have hcard : (S.card : ℝ) = 30 := by dsimp [S]; rw [Nat.card_Icc]; norm_cast; omega
  have h1 : |parametricODEAntideriv (1 + Δk) (30 + Δk) c t| ≤
      ∑ j ∈ S, ‖c j‖ * (1 / (((1 + Δk : ℕ) : ℝ) * Real.pi)) := by
    rw [parametricODEAntideriv_apply]
    refine (Complex.abs_re_le_norm _).trans
      ((norm_sum_le S _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
    rw [norm_mul, norm_trigHarmonic, mul_one, norm_div, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1) Real.pi_pos.le)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun j ↦ ‖c j‖)
    (fun _ ↦ 1 / (((1 + Δk : ℕ) : ℝ) * Real.pi))
  have hconst_sq : √(∑ _ ∈ S, (1 / (((1 + Δk : ℕ) : ℝ) * Real.pi)) ^ 2) =
      Real.sqrt 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity), mul_one_div]
  have hnorm_le : √(∑ j ∈ S, ‖c j‖ ^ 2) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc
  exact h1.trans (hcs.trans (hconst_sq ▸
    (mul_le_mul_of_nonneg_right hnorm_le (by positivity)).trans (one_mul _).le))

/-- **Appendix B Quadratic Linearization Bound (Eq. (18))**: for `∑_{j=1+Δk}^{30+Δk} ‖c_j‖^2 ≤ 1`,
`|y(t) - (1 + Φ(t))| ≤ (30 * exp(√30 / π)) / ((1 + Δk) * π)^2`. -/
theorem abs_parametricODESol_sub_linearization_le (Δk : ℕ) {c : ℕ → ℂ}
    (hc : ∑ j ∈ Finset.Icc (1 + Δk) (30 + Δk), ‖c j‖ ^ 2 ≤ 1) (t : ℝ) :
    |parametricODESol (1 + Δk) (30 + Δk) c t -
        (1 + parametricODEAntideriv (1 + Δk) (30 + Δk) c t)| ≤
      (30 * Real.exp (Real.sqrt 30 / Real.pi)) / (((1 + Δk : ℕ) : ℝ) * Real.pi) ^ 2 := by
  set u := parametricODEAntideriv (1 + Δk) (30 + Δk) c t
  have hu := abs_parametricODEAntideriv_shifted_le Δk hc t
  have h1le : (1 : ℝ) ≤ ((1 + Δk : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + Δk)
  have hu0 : |u| ≤ Real.sqrt 30 / Real.pi := hu.trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg 30) Real.pi_pos (by nlinarith [Real.pi_pos]))
  have hu_sq : u ^ 2 ≤ 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi) ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans
      (by rw [div_pow, Real.sq_sqrt (by norm_num)])
  rw [parametricODESol_apply]
  exact abs_exp_sub_one_sub_le.trans
    ((mul_le_mul hu_sq (Real.exp_le_exp.mpr hu0) (Real.exp_pos _).le (by positivity)).trans
      (div_mul_eq_mul_div _ _ _).le)

/-- Explicit positive constant governing the `O((1 + Δk)^{-1})` relative `L^2([-1, 1])` error of the
constant-`1` predictor on `parametricODESol (1 + Δk) (30 + Δk) c`. -/
@[nolint defsWithUnderscore]
noncomputable def highFreqODEConst : ℝ :=
  Real.sqrt 30 * Real.exp (2 * Real.sqrt 30 / Real.pi) / Real.pi

/-- Unfolding equation for `highFreqODEConst`. -/
theorem highFreqODEConst_def :
    highFreqODEConst = Real.sqrt 30 * Real.exp (2 * Real.sqrt 30 / Real.pi) / Real.pi := by rfl

/-- Strict positivity of `highFreqODEConst`. -/
theorem highFreqODEConst_pos : 0 < highFreqODEConst := by rw [highFreqODEConst_def]; positivity

/-- **Appendix B Constant-`1` Predictor Theorem**: for every `c : ℕ → ℂ` on `[1 + Δk, 30 + Δk]`
with `∑ ‖c_j‖^2 ≤ 1` (hence every normalized sample in `R(1 + Δk, 30 + Δk, σ)`), the constant-`1`
predictor achieves `relativeL2RealIntervalError (fun _ ↦ 1) y ≤ highFreqODEConst / (1 + Δk)`. -/
theorem relativeL2RealIntervalError_const_one_parametricODESol_le (Δk : ℕ) {c : ℕ → ℂ}
    (hc : ∑ j ∈ Finset.Icc (1 + Δk) (30 + Δk), ‖c j‖ ^ 2 ≤ 1) :
    relativeL2RealIntervalError (fun _ ↦ 1) (parametricODESol (1 + Δk) (30 + Δk) c) ≤
      highFreqODEConst / ((1 + Δk : ℕ) : ℝ) := by
  let y := parametricODESol (1 + Δk) (30 + Δk) c
  let Φ := parametricODEAntideriv (1 + Δk) (30 + Δk) c
  let B : ℝ := Real.sqrt 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi)
  let B₀ : ℝ := Real.sqrt 30 / Real.pi
  have h1le : (1 : ℝ) ≤ ((1 + Δk : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + Δk)
  have hBB₀ : B ≤ B₀ := div_le_div_of_nonneg_left (Real.sqrt_nonneg 30) Real.pi_pos
    (by nlinarith [Real.pi_pos])
  have hcont_y : Continuous y :=
    Real.continuous_exp.comp (continuous_realHarmonicBand _ _ _)
  have hpt_num : ∀ t : ℝ, (1 - y t) ^ 2 ≤ (B * Real.exp B₀) ^ 2 := fun t ↦ by
    have hexp_diff : |1 - y t| ≤ B * Real.exp B₀ := by
      rw [abs_sub_comm]; change |Real.exp (Φ t) - 1| ≤ B * Real.exp B₀
      exact (abs_exp_sub_one_le_mul_exp (abs_parametricODEAntideriv_shifted_le Δk hc t)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBB₀) (by positivity))
    rw [← sq_abs (1 - y t)]; exact pow_le_pow_left₀ (abs_nonneg _) hexp_diff 2
  have hpt_den : ∀ t : ℝ, (Real.exp (-B₀)) ^ 2 ≤ (y t) ^ 2 := fun t ↦
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (abs_le.mp ((abs_parametricODEAntideriv_shifted_le Δk hc t).trans hBB₀)).1) 2
  have hint_num : ∫ t in (-1 : ℝ)..1, (1 - y t) ^ 2 ≤ 2 * (B * Real.exp B₀) ^ 2 :=
    (intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_const.sub hcont_y).pow 2).intervalIntegrable (-1) 1)
      intervalIntegrable_const fun t _ ↦ hpt_num t).trans
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; rfl)
  have hint_den : 2 * (Real.exp (-B₀)) ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (y t) ^ 2 :=
    (show 2 * (Real.exp (-B₀)) ^ 2 = ∫ _ in (-1 : ℝ)..1, (Real.exp (-B₀)) ^ 2 by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring).le.trans
        (intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          ((hcont_y.pow 2).intervalIntegrable (-1) 1) fun t _ ↦ hpt_den t)
  rw [relativeL2RealIntervalError_def]
  have hsqrt_num : Real.sqrt (∫ t in (-1 : ℝ)..1, (1 - y t) ^ 2) ≤
      Real.sqrt 2 * (B * Real.exp B₀) := (Real.sqrt_le_sqrt hint_num).trans
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)])
  have hsqrt_den : Real.sqrt 2 * Real.exp (-B₀) ≤ Real.sqrt (∫ t in (-1 : ℝ)..1, (y t) ^ 2) :=
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le] :
      Real.sqrt 2 * Real.exp (-B₀) = Real.sqrt (2 * (Real.exp (-B₀)) ^ 2)).le.trans
        (Real.sqrt_le_sqrt hint_den)
  refine (div_le_div₀ (by positivity) hsqrt_num (by positivity) hsqrt_den).trans_eq ?_
  rw [highFreqODEConst_def]; dsimp [B, B₀]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hexp_div : Real.exp (Real.sqrt 30 / Real.pi) / Real.exp (-(Real.sqrt 30 / Real.pi)) =
      Real.exp (2 * Real.sqrt 30 / Real.pi) := by rw [← Real.exp_sub]; congr 1; ring
  calc (Real.sqrt 2 * ((Real.sqrt 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi)) *
          Real.exp (Real.sqrt 30 / Real.pi))) /
        (Real.sqrt 2 * Real.exp (-(Real.sqrt 30 / Real.pi)))
      = (Real.sqrt 30 / (((1 + Δk : ℕ) : ℝ) * Real.pi)) *
          (Real.exp (Real.sqrt 30 / Real.pi) / Real.exp (-(Real.sqrt 30 / Real.pi))) := by
        field_simp [hsqrt2]
    _ = (Real.sqrt 30 * Real.exp (2 * Real.sqrt 30 / Real.pi) / Real.pi) /
          ((1 + Δk : ℕ) : ℝ) := by rw [hexp_div]; field_simp [Real.pi_ne_zero]

/-- Uniform `Δk → ∞` convergence to `0` of the constant-`1` predictor's relative `L^2([-1, 1])`
error across any sequence of harmonic coefficient profiles `c : ℕ → ℕ → ℂ` with unit spectral
norm bound. -/
theorem tendsto_relativeL2RealIntervalError_const_one_parametricODESol {c : ℕ → ℕ → ℂ}
    (hc : ∀ Δk : ℕ, ∑ j ∈ Finset.Icc (1 + Δk) (30 + Δk), ‖c Δk j‖ ^ 2 ≤ 1) :
    Tendsto (fun Δk : ℕ ↦ relativeL2RealIntervalError (fun _ ↦ 1)
      (parametricODESol (1 + Δk) (30 + Δk) (c Δk))) atTop (𝓝 0) := by
  refine squeeze_zero (fun Δk ↦ relativeL2RealIntervalError_nonneg _ _)
    (fun Δk ↦ relativeL2RealIntervalError_const_one_parametricODESol_le Δk (hc Δk)) ?_
  rw [show (fun Δk : ℕ ↦ highFreqODEConst / ((1 + Δk : ℕ) : ℝ)) =
    fun Δk : ℕ ↦ highFreqODEConst / ((Δk : ℝ) + 1) from funext fun Δk ↦ by push_cast; ring]
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Papers.arxiv_2205_10573
