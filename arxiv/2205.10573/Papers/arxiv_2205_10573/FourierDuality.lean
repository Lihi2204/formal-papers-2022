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

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier Duality, Nyquist Aliasing, Smoothness Compression, and Lossless Calculus

Continuous and discrete Fourier foundations of Spectral Neural Operators on `[-1, 1]` from
V. Fanaskov and I. Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **Trigonometric harmonics & continuous `L^2([-1, 1])` orthogonality**: `2`-periodic modes
   `trigHarmonic` (`\phi(x; k) = \exp(i \pi k x)`), derivatives, complex and real `L^2([-1, 1])`
   orthogonality, `intervalFourierCoeff`, and `trigSeries`.
2. **Uniform grids, Nyquist aliasing, DFT duality & finer-grid redundancy**: `uniformGrid`,
   `centeredUniformGrid`, Nyquist aliasing, discrete orthogonality, `M`-point recovery and
   redundancy for `M ≥ 2 N + 1`, and `(2 N + 1)`-dimensional DFT duality `trigSamplingEquiv`.
3. **Smoothness compression `O(|k|^{-m})` & lossless Fourier calculus**: integration-by-parts
   decay bounds, lossless differentiation, shift, definite integration (`trigSeriesAntideriv`,
   `integral_trigSeries`), and series multiplication (`fourierConv`, `trigSeries_mul`), plus an
   `N = 2` recovery and aliasing sharpness witness.

## Main declarations

* `trigHarmonic`, `star_trigHarmonic`, `trigHarmonic_add_freq`, `trigHarmonic_add`,
  `trigHarmonic_mul_conj`, `norm_trigHarmonic`, `trigHarmonic_periodic`, `trigHarmonic_add_one`,
  `hasDerivAt_trigHarmonic`, `deriv_trigHarmonic`, `integral_trigHarmonic`,
  `integral_trigHarmonic_mul_conj`, `integral_cos_pi_mul_sq`, `integral_sin_pi_mul_sq`,
  `integral_cos_pi_mul_sin_pi_mul_eq_zero`, `intervalFourierCoeff`, `trigSeries`,
  `intervalFourierCoeff_trigSeries`.
* `uniformGrid`, `uniformGrid_mem_Icc`, `strictMono_uniformGrid`, `centeredUniformGrid`,
  `centeredUniformGrid_mem_Icc`, `trigHarmonic_alias_centeredUniformGrid`,
  `trigHarmonic_alias_uniformGrid`, `sum_trigHarmonic_mul_conj_uniformGrid`,
  `discreteFourierCoeff`, `discreteFourierCoeff_trigSeries`,
  `discreteFourierCoeff_trigSeries_eq_nyquist`, `trigSeries_discreteFourierCoeff_eq`,
  `discreteFourierCoeff_sum_trigHarmonic`, `trigSamplingEquiv`.
* `intervalFourierCoeff_deriv`, `intervalFourierCoeff_iteratedDeriv`,
  `intervalFourierCoeff_eq_div_pow_mul_iteratedDeriv`,
  `norm_intervalFourierCoeff_le_of_contDiff`, `trigSeries_shift`, `deriv_trigSeries`,
  `trigSeriesAntideriv`, `hasDerivAt_trigSeriesAntideriv`, `integral_trigSeries`, `fourierConv`,
  `trigSeries_mul`, `uniformGrid_five_recovery_and_aliasing_witness`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 1 (Introduction), Section 2
  (Chebyshev and trigonometric polynomials, including lossless integration and series multiplication
  on `main.tex` line 129), and Section 3 (Consequences of spectral representation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open MeasureTheory intervalIntegral

/-! ### Section 1: Trigonometric Harmonics and Continuous `L^2([-1, 1])` Orthogonality -/

/-- The `k`-th complex trigonometric harmonic `\phi(x; k) = \exp(i \pi k x)` on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def trigHarmonic (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ))

theorem trigHarmonic_def (k : ℤ) :
    trigHarmonic k = fun x : ℝ ↦ Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =] theorem trigHarmonic_apply (k : ℤ) (x : ℝ) :
    trigHarmonic k x = Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) := by rfl

/-- The zero-frequency harmonic `trigHarmonic 0` is identically `1`. -/
@[simp] theorem trigHarmonic_zero : trigHarmonic 0 = 1 := by ext x; simp

/-- Complex conjugation negates the harmonic frequency. -/
theorem star_trigHarmonic (k : ℤ) (x : ℝ) : star (trigHarmonic k x) = trigHarmonic (-k) x := by
  rw [trigHarmonic_apply, trigHarmonic_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [mul_assoc]

/-- Multiplicativity of `trigHarmonic` in the frequency index. -/
theorem trigHarmonic_add_freq (k m : ℤ) (x : ℝ) :
    trigHarmonic (k + m) x = trigHarmonic k x * trigHarmonic m x := by
  simp only [trigHarmonic_apply, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Additive-character law in the spatial variable. -/
theorem trigHarmonic_add (k : ℤ) (x y : ℝ) :
    trigHarmonic k (x + y) = trigHarmonic k x * trigHarmonic k y := by
  simp only [trigHarmonic_apply, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Product of `trigHarmonic k x` with the conjugate of `trigHarmonic m x`. -/
theorem trigHarmonic_mul_conj (k m : ℤ) (x : ℝ) :
    trigHarmonic k x * star (trigHarmonic m x) = trigHarmonic (k - m) x := by
  rw [star_trigHarmonic, ← trigHarmonic_add_freq, sub_eq_add_neg]

/-- Every trigonometric harmonic has unit complex norm everywhere on `ℝ`. -/
theorem norm_trigHarmonic (k : ℤ) (x : ℝ) : ‖trigHarmonic k x‖ = 1 := by
  rw [trigHarmonic_apply, show Complex.I * (Real.pi : ℂ) * (k : ℂ) * (x : ℂ) =
    ((Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every trigonometric harmonic `trigHarmonic k` is `2`-periodic on `ℝ`. -/
theorem trigHarmonic_periodic (k : ℤ) : Function.Periodic (trigHarmonic k) 2 := fun x ↦ by
  rw [trigHarmonic_apply, trigHarmonic_apply, show Complex.I * (Real.pi : ℂ) * (k : ℂ) *
    ((x + 2 : ℝ) : ℂ) = Complex.I * (Real.pi : ℂ) * (k : ℂ) * (x : ℂ) +
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Half-period sign shift: `trigHarmonic k (x + 1) = (-1 : ℂ) ^ k * trigHarmonic k x`. -/
theorem trigHarmonic_add_one (k : ℤ) (x : ℝ) :
    trigHarmonic k (x + 1) = (-1 : ℂ) ^ k * trigHarmonic k x := by
  rw [trigHarmonic_apply, trigHarmonic_apply, show Complex.I * (Real.pi : ℂ) * (k : ℂ) *
    ((x + 1 : ℝ) : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) +
      Complex.I * (Real.pi : ℂ) * (k : ℂ) * (x : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Smoothness (`C^n` for all `n`) of `trigHarmonic k`. -/
@[fun_prop] theorem contDiff_trigHarmonic (k : ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (trigHarmonic k) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Continuity of `trigHarmonic k`. -/
@[fun_prop] theorem continuous_trigHarmonic (k : ℤ) : Continuous (trigHarmonic k) :=
  (contDiff_trigHarmonic k 0).continuous

/-- Pointwise derivative `HasDerivAt` for `trigHarmonic k`. -/
theorem hasDerivAt_trigHarmonic (k : ℤ) (x : ℝ) :
    HasDerivAt (trigHarmonic k) (Complex.I * Real.pi * (k : ℂ) * trigHarmonic k x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ))
      (Complex.I * (Real.pi : ℂ) * (k : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
      (Complex.I * (Real.pi : ℂ) * (k : ℂ))
  simpa only [trigHarmonic_def, mul_comm (Complex.exp _) _] using hlin.cexp

/-- Real derivative of `trigHarmonic k`: `deriv (trigHarmonic k) x = i \pi k \cdot \phi_k(x)`. -/
theorem deriv_trigHarmonic (k : ℤ) (x : ℝ) :
    deriv (trigHarmonic k) x = Complex.I * Real.pi * (k : ℂ) * trigHarmonic k x :=
  (hasDerivAt_trigHarmonic k x).deriv

/-- Mean value of `trigHarmonic k` over `[-1, 1]`: `2` when `k = 0` and `0` otherwise. -/
theorem integral_trigHarmonic (k : ℤ) :
    ∫ x in (-1 : ℝ)..1, trigHarmonic k x = if k = 0 then 2 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp; norm_num
  · rw [ite_eq_right hk]
    let c : ℂ := Complex.I * (Real.pi : ℂ) * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ trigHarmonic k y / c) (trigHarmonic k x) x := fun x _ ↦ by
      have hd := (hasDerivAt_trigHarmonic k x).div_const c; rwa [mul_div_cancel_left₀ _ hc] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_trigHarmonic k).intervalIntegrable (-1) 1)]
    have hp := trigHarmonic_periodic k (-1)
    rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hp; rw [hp, sub_self]

/-- Continuous `L^2([-1, 1])` orthogonality of complex trigonometric harmonics. -/
theorem integral_trigHarmonic_mul_conj (k m : ℤ) :
    ∫ x in (-1 : ℝ)..1, trigHarmonic k x * star (trigHarmonic m x) =
      if k = m then 2 else 0 := by
  simp_rw [trigHarmonic_mul_conj]; simp only [integral_trigHarmonic, sub_eq_zero]

/-- Squared `L^2([-1, 1])` norm of `\cos(\pi n x)`: `2` for `n = 0` and `1` for `n ≥ 1`. -/
theorem integral_cos_pi_mul_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Real.cos (Real.pi * (n : ℝ) * x)) ^ 2 = if n = 0 then 2 else 1 := by
  by_cases hn : n = 0
  · subst hn; simp; norm_num
  · rw [ite_eq_right hn, show (fun x : ℝ ↦ (Real.cos (Real.pi * (n : ℝ) * x)) ^ 2) =
      fun x : ℝ ↦ 1 / 2 + Real.cos (2 * Real.pi * (n : ℝ) * x) / 2 by
        ext x; rw [Real.cos_sq]; ring_nf,
      intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun x ↦
        Real.cos (2 * Real.pi * (n : ℝ) * x) / 2).intervalIntegrable (-1) 1)]
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * y) / (4 * Real.pi * (n : ℝ)))
          (Real.cos (2 * Real.pi * (n : ℝ) * x) / 2) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y ↦ 2 * Real.pi * (n : ℝ) * y) (2 * Real.pi * (n : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (n : ℝ))
      convert hlin.sin.div_const (4 * Real.pi * (n : ℝ)) using 1
      field_simp [Real.pi_ne_zero, (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable (-1) 1),
      show 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
      show 2 * Real.pi * (n : ℝ) * (-1) = -(((2 * n : ℕ) : ℝ) * Real.pi) by push_cast; ring,
      Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div, sub_self, add_zero,
      intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Squared `L^2([-1, 1])` norm of `\sin(\pi n x)`: `0` for `n = 0` and `1` for `n ≥ 1`. -/
theorem integral_sin_pi_mul_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 = if n = 0 then 0 else 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn, show (fun x : ℝ ↦ (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2) =
      fun x : ℝ ↦ 1 - (Real.cos (Real.pi * (n : ℝ) * x)) ^ 2 from funext fun _ ↦ Real.sin_sq _,
      intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous fun x ↦
        (Real.cos (Real.pi * (n : ℝ) * x)) ^ 2).intervalIntegrable (-1) 1),
      integral_cos_pi_mul_sq, ite_eq_right hn, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-- Orthogonality of `\cos(\pi m x)` and `\sin(\pi n x)` on `[-1, 1]` by odd parity. -/
theorem integral_cos_pi_mul_sin_pi_mul_eq_zero (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
      Real.cos (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * x) = 0 := by
  set g : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * x)
  have hneg : ∫ x in (-1 : ℝ)..1, g (-x) = ∫ x in (-1 : ℝ)..1, g x := by
    simp [intervalIntegral.integral_comp_neg]
  rw [show (fun x : ℝ ↦ g (-x)) = fun x : ℝ ↦ -g x by
    ext x; simp only [g, mul_neg, Real.cos_neg, Real.sin_neg],
    intervalIntegral.integral_neg] at hneg; linarith

/-- Continuous `k`-th Fourier coefficient of `f : ℝ → ℂ` on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def intervalFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, f x * star (trigHarmonic k x)

theorem intervalFourierCoeff_def (f : ℝ → ℂ) (k : ℤ) : intervalFourierCoeff f k =
    (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, f x * star (trigHarmonic k x) := by rfl

@[simp] theorem intervalFourierCoeff_zero (k : ℤ) : intervalFourierCoeff 0 k = 0 := by
  simp [intervalFourierCoeff_def]

@[simp] theorem intervalFourierCoeff_trigHarmonic (m k : ℤ) :
    intervalFourierCoeff (trigHarmonic m) k = if m = k then 1 else 0 := by
  rw [intervalFourierCoeff_def, integral_trigHarmonic_mul_conj]; split_ifs <;> norm_num

/-- Finite symmetric trigonometric series of bandwidth `N` on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def trigSeries (N : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * trigHarmonic k x

theorem trigSeries_def (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSeries N c x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * trigHarmonic k x := by rfl

@[simp] theorem trigSeries_zero_coeff (N : ℕ) (x : ℝ) : trigSeries N 0 x = 0 := by
  simp [trigSeries_def]

@[simp] theorem trigSeries_add (N : ℕ) (c d : ℤ → ℂ) (x : ℝ) :
    trigSeries N (c + d) x = trigSeries N c x + trigSeries N d x := by
  simp [trigSeries_def, add_mul, Finset.sum_add_distrib]

@[simp] theorem trigSeries_sub (N : ℕ) (c d : ℤ → ℂ) (x : ℝ) :
    trigSeries N (c - d) x = trigSeries N c x - trigSeries N d x := by
  simp [trigSeries_def, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem trigSeries_smul (N : ℕ) (α : ℂ) (c : ℤ → ℂ) (x : ℝ) :
    trigSeries N (α • c) x = α * trigSeries N c x := by
  simp [trigSeries_def, Finset.mul_sum, mul_assoc]

/-- Congruence of `trigSeries N` under coefficient agreement on `[-N, N]`. -/
theorem trigSeries_congr {N : ℕ} {c d : ℤ → ℂ}
    (h : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k = d k) (x : ℝ) :
    trigSeries N c x = trigSeries N d x := Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Every finite trigonometric series `trigSeries N c` is `2`-periodic on `ℝ`. -/
theorem trigSeries_periodic (N : ℕ) (c : ℤ → ℂ) : Function.Periodic (trigSeries N c) 2 :=
  fun x ↦ Finset.sum_congr rfl fun k _ ↦ by rw [trigHarmonic_periodic k x]

/-- Smoothness (`C^n` for all `n`) of `trigSeries N c`. -/
@[fun_prop] theorem contDiff_trigSeries (N : ℕ) (c : ℤ → ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (trigSeries N c) := by
  change ContDiff ℝ n fun x ↦ trigSeries N c x; simp_rw [trigSeries_def]; fun_prop

/-- Exact continuous Fourier coefficient extraction on `trigSeries N c`. -/
theorem intervalFourierCoeff_trigSeries (N : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    intervalFourierCoeff (trigSeries N c) k = if |k| ≤ (N : ℤ) then c k else 0 := by
  rw [intervalFourierCoeff_def, show (fun x : ℝ ↦ trigSeries N c x * star (trigHarmonic k x)) =
    fun x : ℝ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      c m * (trigHarmonic m x * star (trigHarmonic k x)) by
        ext x; rw [trigSeries_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _,
    intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_trigHarmonic_mul_conj]
    have hmem : ∀ m : ℤ, m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ |m| ≤ (N : ℤ) := fun m ↦ by
      rw [Finset.mem_Icc, abs_le]
    by_cases hk : |k| ≤ (N : ℤ)
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · rw [ite_eq_left rfl]; ring
      · intro m _ hmk; simp [hmk]
      · intro hk_not; exact absurd ((hmem k).mpr hk) hk_not
    · rw [ite_eq_right hk, Finset.sum_eq_zero]
      · simp
      · intro m hm; simp [show m ≠ k from fun h ↦ hk (h ▸ (hmem m).mp hm)]
  · intro m _
    exact ((continuous_trigHarmonic m).mul (continuous_trigHarmonic k).star).const_mul _
      |>.intervalIntegrable (-1) 1

/-- In-band continuous Fourier coefficient recovery (`|k| ≤ N`). -/
@[simp] theorem intervalFourierCoeff_trigSeries_of_abs_le {N : ℕ} {k : ℤ}
    (hk : |k| ≤ (N : ℤ)) (c : ℤ → ℂ) : intervalFourierCoeff (trigSeries N c) k = c k := by
  rw [intervalFourierCoeff_trigSeries, ite_eq_left hk]

/-- Out-of-band continuous Fourier coefficient vanishing (`N < |k|`). -/
@[simp] theorem intervalFourierCoeff_trigSeries_of_lt_abs {N : ℕ} {k : ℤ}
    (hk : (N : ℤ) < |k|) (c : ℤ → ℂ) : intervalFourierCoeff (trigSeries N c) k = 0 := by
  rw [intervalFourierCoeff_trigSeries, ite_eq_right (not_le.mpr hk)]

/-! ### Section 2: Uniform Grid Sampling, Nyquist Aliasing, DFT Duality & Redundancy -/

/-- Left-endpoint `M`-point uniform grid `x_j = -1 + 2 j / M` on `[-1, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformGrid (M : ℕ) (j : Fin M) : ℝ := -1 + 2 * (j : ℝ) / (M : ℝ)

theorem uniformGrid_def (M : ℕ) :
    uniformGrid M = fun j : Fin M ↦ -1 + 2 * (j : ℝ) / (M : ℝ) := by rfl

@[simp, grind =] theorem uniformGrid_apply (M : ℕ) (j : Fin M) :
    uniformGrid M j = -1 + 2 * (j : ℝ) / (M : ℝ) := by rfl

/-- Every node of `uniformGrid M` lies in `[-1, 1]`. -/
theorem uniformGrid_mem_Icc (M : ℕ) (j : Fin M) : uniformGrid M j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hj_lt : (j : ℝ) < (M : ℝ) := Nat.cast_lt.mpr j.isLt
  rw [uniformGrid_apply]
  exact ⟨by linarith [div_nonneg (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity) hM.le],
    by linarith [(div_le_iff₀ hM).mpr (by linarith : 2 * (j : ℝ) ≤ 2 * (M : ℝ))]⟩

/-- Strict monotonicity of `uniformGrid M` on `Fin M`. -/
theorem strictMono_uniformGrid (M : ℕ) : StrictMono (uniformGrid M) := fun i j hij ↦ by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [uniformGrid_apply, uniformGrid_apply]
  linarith [div_lt_div_of_pos_right (by linarith : 2 * (i : ℝ) < 2 * (j : ℝ)) hM]

/-- Centered `(2 N + 1)`-point uniform grid `x_j = 2 (j - N) / (2 N + 1)` on `[-1, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def centeredUniformGrid (N : ℕ) (j : Fin (2 * N + 1)) : ℝ :=
  2 * ((j : ℝ) - (N : ℝ)) / (2 * (N : ℝ) + 1)

theorem centeredUniformGrid_def (N : ℕ) : centeredUniformGrid N =
    fun j : Fin (2 * N + 1) ↦ 2 * ((j : ℝ) - (N : ℝ)) / (2 * (N : ℝ) + 1) := by rfl

@[simp, grind =] theorem centeredUniformGrid_apply (N : ℕ) (j : Fin (2 * N + 1)) :
    centeredUniformGrid N j = 2 * ((j : ℝ) - (N : ℝ)) / (2 * (N : ℝ) + 1) := by rfl

/-- Every node of `centeredUniformGrid N` lies in `[-1, 1]`. -/
theorem centeredUniformGrid_mem_Icc (N : ℕ) (j : Fin (2 * N + 1)) :
    centeredUniformGrid N j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hj_le : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [centeredUniformGrid_apply, Set.mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity], by linarith⟩

/-- Exact Nyquist aliasing on `centeredUniformGrid N`. -/
theorem trigHarmonic_alias_centeredUniformGrid (N : ℕ) (k q : ℤ) (j : Fin (2 * N + 1)) :
    trigHarmonic (k + q * (2 * (N : ℤ) + 1)) (centeredUniformGrid N j) =
      trigHarmonic k (centeredUniformGrid N j) := by
  rw [trigHarmonic_add_freq, trigHarmonic_apply (q * (2 * (N : ℤ) + 1)), centeredUniformGrid_apply]
  have hdenC : (2 * (N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (N : ℝ) + 1) ≠ 0)
  rw [show Complex.I * (Real.pi : ℂ) * ((q * (2 * (N : ℤ) + 1) : ℤ) : ℂ) *
    ((2 * ((j : ℝ) - (N : ℝ)) / (2 * (N : ℝ) + 1) : ℝ) : ℂ) =
    (((q * ((j : ℤ) - (N : ℤ)) : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; field_simp [hdenC], Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact Nyquist aliasing on `uniformGrid (2 * N + 1)`. -/
theorem trigHarmonic_alias_uniformGrid (N : ℕ) (k q : ℤ) (j : Fin (2 * N + 1)) :
    trigHarmonic (k + q * (2 * (N : ℤ) + 1)) (uniformGrid (2 * N + 1) j) =
      (-1 : ℂ) ^ q * trigHarmonic k (uniformGrid (2 * N + 1) j) := by
  rw [trigHarmonic_add_freq, mul_comm (trigHarmonic k _),
    trigHarmonic_apply (q * (2 * (N : ℤ) + 1)), uniformGrid_apply]
  have hdenC : (2 * (N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (N : ℝ) + 1) ≠ 0)
  rw [show Complex.I * (Real.pi : ℂ) * ((q * (2 * (N : ℤ) + 1) : ℤ) : ℂ) *
    ((-1 + 2 * (j : ℝ) / ((2 * N + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
    (((q * ((j : ℤ) - (N : ℤ) - 1) : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) +
      (q : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hdenC]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma sum_trigHarmonic_uniformGrid_eq_zero {M : ℕ} {r : ℤ}
    (hr0 : r ≠ 0) (hrM : |r| < (M : ℤ)) : ∑ j : Fin M, trigHarmonic r (uniformGrid M j) = 0 := by
  have hM_pos : 0 < M := by have := abs_nonneg r; omega
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (M : ℂ))
  have hterm : ∀ j : Fin M,
      trigHarmonic r (uniformGrid M j) = trigHarmonic r (-1) * ω ^ (j : ℕ) := fun j ↦ by
    rw [uniformGrid_apply, trigHarmonic_apply, trigHarmonic_apply, ← Complex.exp_nat_mul,
      ← Complex.exp_add]; congr 1; push_cast; field_simp [hMC]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hωM : ω ^ M = 1 := by
    rw [← Complex.exp_nat_mul,
      show (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (M : ℂ)) =
        (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hMC],
      Complex.exp_int_mul_two_pi_mul_I]
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : (r : ℂ) / (M : ℂ) = (q : ℂ) := mul_right_cancel₀ h2pi (by linear_combination hq)
    have hrqC : (r : ℂ) = ((q * (M : ℤ) : ℤ) : ℂ) := by
      rw [Int.cast_mul, Int.cast_natCast, ← hdiv, div_mul_cancel₀ _ hMC]
    have hrq : r = q * (M : ℤ) := Int.cast_injective hrqC
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs fun hqz ↦ hr0 (by simp [hrq, hqz])
    have habsM : |(M : ℤ)| = (M : ℤ) := abs_of_nonneg (Int.natCast_nonneg M)
    have hge : (M : ℤ) ≤ |r| := by rw [hrq, abs_mul, habsM]; nlinarith
    omega
  have hgeom : (∑ j ∈ Finset.range M, ω ^ j) * (ω - 1) = 0 := by rw [geom_sum_mul, hωM, sub_self]
  rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1), mul_zero]

/-- Discrete exponential orthogonality on `uniformGrid M` whenever `|k - m| < M`. -/
theorem sum_trigHarmonic_mul_conj_uniformGrid {M : ℕ} {k m : ℤ} (hkm : |k - m| < (M : ℤ)) :
    ∑ j : Fin M, trigHarmonic k (uniformGrid M j) * star (trigHarmonic m (uniformGrid M j)) =
      if k = m then (M : ℂ) else 0 := by
  by_cases h : k = m
  · subst h; simp_rw [trigHarmonic_mul_conj, sub_self]; simp
  · rw [ite_eq_right h]; simp_rw [trigHarmonic_mul_conj]
    exact sum_trigHarmonic_uniformGrid_eq_zero (sub_ne_zero.mpr h) hkm

/-- Discrete `k`-th Fourier coefficient extracted from `M`-point uniform-grid samples. -/
@[nolint defsWithUnderscore]
noncomputable def discreteFourierCoeff (M : ℕ) (u : Fin M → ℂ) (k : ℤ) : ℂ :=
  (1 / (M : ℂ)) * ∑ j : Fin M, u j * star (trigHarmonic k (uniformGrid M j))

theorem discreteFourierCoeff_def (M : ℕ) (u : Fin M → ℂ) (k : ℤ) :
    discreteFourierCoeff M u k =
      (1 / (M : ℂ)) * ∑ j : Fin M, u j * star (trigHarmonic k (uniformGrid M j)) := by rfl

@[simp] theorem discreteFourierCoeff_zero (M : ℕ) (k : ℤ) : discreteFourierCoeff M 0 k = 0 := by
  simp [discreteFourierCoeff_def]

@[simp] theorem discreteFourierCoeff_add (M : ℕ) (u v : Fin M → ℂ) (k : ℤ) :
    discreteFourierCoeff M (u + v) k =
      discreteFourierCoeff M u k + discreteFourierCoeff M v k := by
  simp [discreteFourierCoeff_def, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem discreteFourierCoeff_smul (M : ℕ) (α : ℂ) (u : Fin M → ℂ) (k : ℤ) :
    discreteFourierCoeff M (α • u) k = α * discreteFourierCoeff M u k := by
  simp [discreteFourierCoeff_def, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Exact DFT coefficient recovery on `uniformGrid M` for `M ≥ 2 N + 1` and `|k| ≤ N`. -/
theorem discreteFourierCoeff_trigSeries {N M : ℕ} (hM : 2 * N + 1 ≤ M)
    (c : ℤ → ℂ) {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    discreteFourierCoeff M (fun j ↦ trigSeries N c (uniformGrid M j)) k = c k := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteFourierCoeff_def, show (∑ j : Fin M, trigSeries N c (uniformGrid M j) *
      star (trigHarmonic k (uniformGrid M j))) =
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m * ∑ j : Fin M,
      trigHarmonic m (uniformGrid M j) * star (trigHarmonic k (uniformGrid M j)) by
      simp_rw [trigSeries_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    Finset.sum_eq_single k]
  · rw [sum_trigHarmonic_mul_conj_uniformGrid (by rw [sub_self, abs_zero]; omega), ite_eq_left rfl]
    field_simp [hMC]
  · intro m hm hmk
    have hm_abs : |m| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    have htri := abs_sub_le m 0 k; rw [sub_zero, zero_sub, abs_neg] at htri
    rw [sum_trigHarmonic_mul_conj_uniformGrid (by omega), ite_eq_right hmk, mul_zero]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hk)) hnot

/-- Finer-grid redundancy: for `M ≥ 2 N + 1` and `|k| ≤ N`, `M`-point recovery matches
`(2 N + 1)`-point Nyquist recovery. -/
theorem discreteFourierCoeff_trigSeries_eq_nyquist {N M : ℕ} (hM : 2 * N + 1 ≤ M)
    (c : ℤ → ℂ) {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    discreteFourierCoeff M (fun j ↦ trigSeries N c (uniformGrid M j)) k =
      discreteFourierCoeff (2 * N + 1)
        (fun j ↦ trigSeries N c (uniformGrid (2 * N + 1) j)) k := by
  rw [discreteFourierCoeff_trigSeries hM c hk, discreteFourierCoeff_trigSeries le_rfl c hk]

/-- Global function-level finer-grid redundancy on `ℝ` for `M ≥ 2 N + 1`. -/
theorem trigSeries_discreteFourierCoeff_eq {N M : ℕ} (hM : 2 * N + 1 ≤ M) (c : ℤ → ℂ) (x : ℝ) :
    trigSeries N (discreteFourierCoeff M (fun j ↦ trigSeries N c (uniformGrid M j))) x =
      trigSeries N c x :=
  trigSeries_congr (fun _ hk ↦
    discreteFourierCoeff_trigSeries hM c (abs_le.mpr (Finset.mem_Icc.mp hk))) x

/-- Pointwise DFT inversion identity on the `(2 N + 1)`-point uniform Nyquist grid. -/
theorem discreteFourierCoeff_sum_trigHarmonic (N : ℕ)
    (d : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ)
    (k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)}) :
    discreteFourierCoeff (2 * N + 1)
      (fun j ↦ ∑ m : {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
        d m * trigHarmonic m.1 (uniformGrid (2 * N + 1) j)) k.1 = d k := by
  let c : ℤ → ℂ := fun m ↦ if hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then d ⟨m, hm⟩ else 0
  have hc_mem : ∀ m : {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)}, c m.1 = d m := fun m ↦ by
    dsimp [c]
    split_ifs with hm
    · rfl
    · exact absurd m.2 hm
  rw [show (fun j ↦ ∑ m : {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
      d m * trigHarmonic m.1 (uniformGrid (2 * N + 1) j)) =
      fun j ↦ trigSeries N c (uniformGrid (2 * N + 1) j) by
        ext j; rw [trigSeries_def, ← Finset.sum_attach (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [hc_mem m],
    discreteFourierCoeff_trigSeries le_rfl c (abs_le.mpr (Finset.mem_Icc.mp k.2)), hc_mem k]

/-- Bundled `(2 N + 1)`-dimensional `ℂ`-linear isomorphism between bandlimited trigonometric
coefficients on `[-N, N]` and `(2 N + 1)`-point uniform-grid evaluations. -/
@[nolint defsWithUnderscore]
noncomputable def trigSamplingEquiv (N : ℕ) :
    ({k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ) ≃ₗ[ℂ] (Fin (2 * N + 1) → ℂ) where
  toFun d j := ∑ k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
    d k * trigHarmonic k.1 (uniformGrid (2 * N + 1) j)
  map_add' _ _ := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext j; simp [Finset.mul_sum, mul_assoc]
  invFun u k := discreteFourierCoeff (2 * N + 1) u k.1
  left_inv d := funext (discreteFourierCoeff_sum_trigHarmonic N d)
  right_inv u := by
    let L : ({k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ) →ₗ[ℂ] (Fin (2 * N + 1) → ℂ) :=
      { toFun := fun d j ↦ ∑ k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
          d k * trigHarmonic k.1 (uniformGrid (2 * N + 1) j)
        map_add' := fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
    let R : (Fin (2 * N + 1) → ℂ) → ({k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ) :=
      fun v k ↦ discreteFourierCoeff (2 * N + 1) v k.1
    have hRL : Function.LeftInverse R L := fun d ↦
      funext (discreteFourierCoeff_sum_trigHarmonic N d)
    have hcard : Fintype.card {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} =
        Fintype.card (Fin (2 * N + 1)) := by
      rw [Fintype.card_coe, Int.card_Icc, Fintype.card_fin]; omega
    let eDom : (Fin (2 * N + 1) → ℂ) ≃ₗ[ℂ]
        ({k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivOfCardEq hcard)
    have hsurj : Function.Surjective (L.comp eDom.toLinearMap) :=
      LinearMap.injective_iff_surjective.mp (hRL.injective.comp eDom.injective)
    obtain ⟨v, hv⟩ := hsurj u; change L (R u) = u; rw [← hv]; exact congrArg L (hRL (eDom v))

@[simp, grind =] theorem trigSamplingEquiv_apply (N : ℕ)
    (d : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} → ℂ) (j : Fin (2 * N + 1)) :
    trigSamplingEquiv N d j = ∑ k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)},
      d k * trigHarmonic k.1 (uniformGrid (2 * N + 1) j) := by rfl

@[simp, grind =] theorem trigSamplingEquiv_symm_apply (N : ℕ) (u : Fin (2 * N + 1) → ℂ)
    (k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)}) :
    (trigSamplingEquiv N).symm u k = discreteFourierCoeff (2 * N + 1) u k.1 := by rfl

/-! ### Section 3: Smoothness Spectral Compression `O(|k|^{-m})` & Lossless Fourier Calculus -/

private lemma periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T) (m : ℕ) :
    Function.Periodic (iteratedDeriv m f) T := by
  induction m with
  | zero => simpa using hper
  | succ m ih =>
    intro x; rw [iteratedDeriv_succ, ← deriv_comp_add_const _ T x, show
      (fun y : ℝ ↦ iteratedDeriv m f (y + T)) = iteratedDeriv m f from funext ih]

private lemma intervalFourierCoeff_deriv_of_differentiable {f : ℝ → ℂ}
    (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hper : Function.Periodic f 2) (k : ℤ) :
    intervalFourierCoeff (deriv f) k =
      Complex.I * Real.pi * (k : ℂ) * intervalFourierCoeff f k := by
  rw [intervalFourierCoeff_def, intervalFourierCoeff_def]; simp_rw [star_trigHarmonic]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_trigHarmonic (-k) x) (fun x _ ↦ (hf_diff x).hasDerivAt)
    (((continuous_trigHarmonic (-k)).const_mul _).intervalIntegrable (-1) 1)
    (hf'_cont.intervalIntegrable (-1) 1)
  have hp1 := trigHarmonic_periodic (-k) (-1); have hp2 := hper (-1)
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hp1 hp2; rw [hp1, hp2, sub_self, zero_sub] at hibp
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm (deriv f _) _, hibp,
    show (fun x : ℝ ↦ Complex.I * (Real.pi : ℂ) * ((-k : ℤ) : ℂ) * trigHarmonic (-k) x * f x) =
      fun x : ℝ ↦ -(Complex.I * (Real.pi : ℂ) * (k : ℂ)) * (trigHarmonic (-k) x * f x) by
        ext x; push_cast; ring,
    intervalIntegral.integral_const_mul, neg_mul, neg_neg,
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm (f _) _]; ring

/-- Lossless Fourier differentiation identity for `2`-periodic `C^1` functions on `[-1, 1]`. -/
theorem intervalFourierCoeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f 2) (k : ℤ) :
    intervalFourierCoeff (deriv f) k =
      Complex.I * Real.pi * (k : ℂ) * intervalFourierCoeff f k :=
  intervalFourierCoeff_deriv_of_differentiable (hf.differentiable one_ne_zero)
    (hf.continuous_deriv le_rfl) hper k

/-- `m`-fold Fourier differentiation identity for `2`-periodic `C^m` functions. -/
theorem intervalFourierCoeff_iteratedDeriv {f : ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ m f) (hper : Function.Periodic f 2) (k : ℤ) :
    intervalFourierCoeff (iteratedDeriv m f) k =
      (Complex.I * Real.pi * (k : ℂ)) ^ m * intervalFourierCoeff f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcont : Continuous (deriv (iteratedDeriv m f)) := by
      rw [← iteratedDeriv_succ]; exact hf.continuous_iteratedDeriv (m + 1) le_rfl
    rw [iteratedDeriv_succ, intervalFourierCoeff_deriv_of_differentiable
      (hf.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)) hcont
      (periodic_iteratedDeriv hper m), ih (hf.of_le (by exact_mod_cast Nat.le_succ m)), pow_succ']
    ring

/-- Exact `m`-fold integration-by-parts identity for nonzero Fourier modes (`k ≠ 0`). -/
theorem intervalFourierCoeff_eq_div_pow_mul_iteratedDeriv {f : ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ m f) (hper : Function.Periodic f 2) {k : ℤ} (hk : k ≠ 0) :
    intervalFourierCoeff f k =
      (1 / (Complex.I * Real.pi * (k : ℂ)) ^ m) *
        intervalFourierCoeff (iteratedDeriv m f) k := by
  have hc : Complex.I * (Real.pi : ℂ) * (k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hk)
  rw [intervalFourierCoeff_iteratedDeriv hf hper k]; field_simp [pow_ne_zero m hc]

/-- `O(|k|^{-m})` spectral compression bound for `2`-periodic `C^m` functions on `[-1, 1]`. -/
theorem norm_intervalFourierCoeff_le_of_contDiff {f : ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ m f) (hper : Function.Periodic f 2) {k : ℤ} (hk : k ≠ 0) :
    ‖intervalFourierCoeff f k‖ ≤
      (1 / (Real.pi * |(k : ℝ)|) ^ m) * ((1 / 2) * ∫ x in (-1 : ℝ)..1, ‖iteratedDeriv m f x‖) := by
  rw [intervalFourierCoeff_eq_div_pow_mul_iteratedDeriv hf hper hk, norm_mul,
    show ‖(1 : ℂ) / (Complex.I * (Real.pi : ℂ) * (k : ℂ)) ^ m‖ = 1 / (Real.pi * |(k : ℝ)|) ^ m by
      rw [norm_div, norm_one, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalFourierCoeff_def, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun x : ℝ ↦ iteratedDeriv m f x * star (trigHarmonic k x)) (by norm_num : (-1 : ℝ) ≤ 1)
  have hnorm_int : (∫ x in (-1 : ℝ)..1, ‖iteratedDeriv m f x * star (trigHarmonic k x)‖) =
      ∫ x in (-1 : ℝ)..1, ‖iteratedDeriv m f x‖ :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [norm_mul, norm_star, norm_trigHarmonic, mul_one]
  rwa [hnorm_int] at hle

/-- Lossless spatial shift identity for finite trigonometric series. -/
theorem trigSeries_shift (N : ℕ) (c : ℤ → ℂ) (δ x : ℝ) :
    trigSeries N (fun k ↦ Complex.exp (Complex.I * Real.pi * (k : ℂ) * (δ : ℂ)) * c k) x =
      trigSeries N c (x + δ) :=
  Finset.sum_congr rfl fun k _ ↦ by
    dsimp only; rw [← trigHarmonic_apply k δ, trigHarmonic_add]; ring

/-- Lossless termwise differentiation of a finite trigonometric series `trigSeries N c`. -/
theorem deriv_trigSeries (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    deriv (trigSeries N c) x = trigSeries N (fun k ↦ Complex.I * Real.pi * (k : ℂ) * c k) x := by
  have hd : HasDerivAt (trigSeries N c) (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      c k * (Complex.I * (Real.pi : ℂ) * (k : ℂ) * trigHarmonic k x)) x :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_trigHarmonic k x).const_mul (c k)
  rw [hd.deriv, trigSeries_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact antiderivative of a finite trigonometric series `trigSeries N c`. -/
@[nolint defsWithUnderscore]
noncomputable def trigSeriesAntideriv (N : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  c 0 * (x : ℂ) +
    trigSeries N (fun k ↦ if k = 0 then 0 else c k / (Complex.I * Real.pi * (k : ℂ))) x

theorem trigSeriesAntideriv_def (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    trigSeriesAntideriv N c x = c 0 * (x : ℂ) +
      trigSeries N (fun k ↦ if k = 0 then 0 else c k / (Complex.I * Real.pi * (k : ℂ))) x := by rfl

/-- Exact pointwise derivative `HasDerivAt` of `trigSeriesAntideriv N c` is `trigSeries N c`. -/
theorem hasDerivAt_trigSeriesAntideriv (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (trigSeriesAntideriv N c) (trigSeries N c x) x := by
  let d : ℤ → ℂ := fun k ↦ if k = 0 then 0 else c k / (Complex.I * Real.pi * (k : ℂ))
  have hlin : HasDerivAt (fun y : ℝ ↦ c 0 * (y : ℂ)) (c 0) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (c 0)
  have hsum : HasDerivAt (trigSeries N d) (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      d k * (Complex.I * Real.pi * (k : ℂ) * trigHarmonic k x)) x :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_trigHarmonic k x).const_mul (d k)
  have hterm : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      d k * (Complex.I * Real.pi * (k : ℂ) * trigHarmonic k x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if k = 0 then 0 else c k * trigHarmonic k x :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [d]; split_ifs with hk
      · simp
      · have hck : Complex.I * (Real.pi : ℂ) * (k : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            (Int.cast_ne_zero.mpr hk)
        rw [← mul_assoc, div_mul_cancel₀ _ hck]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcomb : c 0 + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (if k = 0 then 0 else c k * trigHarmonic k x) = trigSeries N c x := by
    rw [trigSeries_def, ← Finset.sum_erase_add _ _ h0mem, ← Finset.sum_erase_add _ _ h0mem,
      ite_eq_left rfl, add_zero,
      Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)]
    simp [add_comm]
  rw [← hcomb, ← hterm]; exact hlin.add hsum

/-- Lossless definite integration of `trigSeries N c` over `[a, b]`. -/
theorem integral_trigSeries (N : ℕ) (c : ℤ → ℂ) (a b : ℝ) :
    ∫ x in a..b, trigSeries N c x = trigSeriesAntideriv N c b - trigSeriesAntideriv N c a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_trigSeriesAntideriv N c x)
    ((contDiff_trigSeries N c 0).continuous.intervalIntegrable a b)

/-- Discrete Cauchy convolution of Fourier coefficient sequences with bandwidths `M₁` and `M₂`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierConv (M₁ M₂ : ℕ) (c d : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ), if |k - m| ≤ (M₂ : ℤ) then c m * d (k - m) else 0

theorem fourierConv_def (M₁ M₂ : ℕ) (c d : ℤ → ℂ) (k : ℤ) :
    fourierConv M₁ M₂ c d k =
      ∑ m ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ),
        if |k - m| ≤ (M₂ : ℤ) then c m * d (k - m) else 0 := by rfl

/-- Lossless Cauchy product of two finite trigonometric series `trigSeries M₁ c` and
`trigSeries M₂ d`. -/
theorem trigSeries_mul (M₁ M₂ : ℕ) (c d : ℤ → ℂ) (x : ℝ) :
    trigSeries M₁ c x * trigSeries M₂ d x = trigSeries (M₁ + M₂) (fourierConv M₁ M₂ c d) x := by
  rw [trigSeries_def, trigSeries_def, trigSeries_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, fourierConv_def, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_abs := Finset.mem_Icc.mp hm
  have hlhs : ∑ n ∈ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ),
      c m * trigHarmonic m x * (d n * trigHarmonic n x) =
      ∑ n ∈ Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ), c m * d n * trigHarmonic (m + n) x :=
    Finset.sum_congr rfl fun n _ ↦ by rw [trigHarmonic_add_freq]; ring
  have hrhs : ∑ k ∈ Finset.Icc (-((M₁ + M₂ : ℕ) : ℤ)) ((M₁ + M₂ : ℕ) : ℤ),
      (if |k - m| ≤ (M₂ : ℤ) then c m * d (k - m) else 0) * trigHarmonic k x =
      ∑ k ∈ (Finset.Icc (-((M₁ + M₂ : ℕ) : ℤ)) ((M₁ + M₂ : ℕ) : ℤ)).filter
        (fun k ↦ |k - m| ≤ (M₂ : ℤ)), c m * d (k - m) * trigHarmonic k x := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun n _ ↦ m + n) ?_ ?_ ?_ ?_
  · intro n hn; have hn_abs := Finset.mem_Icc.mp hn
    rw [Finset.mem_filter, Finset.mem_Icc, abs_le]; omega
  · intro n₁ _ n₂ _ h; omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc, abs_le] at hk
    exact ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _; simp [add_sub_cancel_left]

/-! ### Section 4: Non-Vacuity and Aliasing Sharpness Witness -/

/-- Concrete `N = 2` (`5`-point uniform grid) non-vacuity and Nyquist-aliasing sharpness witness. -/
theorem uniformGrid_five_recovery_and_aliasing_witness :
    let c : ℤ → ℂ := fun k ↦
      if k = -2 then 3 else if k = 0 then 1 else if k = 1 then Complex.I else
        if k = 2 then -2 else 0
    uniformGrid 5 = ![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5] ∧
      discreteFourierCoeff 5 (fun j ↦ trigSeries 2 c (uniformGrid 5 j)) (-2) = 3 ∧
      discreteFourierCoeff 5 (fun j ↦ trigSeries 2 c (uniformGrid 5 j)) 1 = Complex.I ∧
      discreteFourierCoeff 7 (fun j ↦ trigSeries 2 c (uniformGrid 7 j)) 2 = -2 ∧
      discreteFourierCoeff 5 (fun j ↦ trigHarmonic 3 (uniformGrid 5 j)) (-2) = -1 := by
  intro c
  refine ⟨by funext j; fin_cases j <;> simp [uniformGrid_apply] <;> norm_num,
    by rw [discreteFourierCoeff_trigSeries (N := 2) (M := 5) (by omega) c (by norm_num)]; simp [c],
    by rw [discreteFourierCoeff_trigSeries (N := 2) (M := 5) (by omega) c (by norm_num)]; simp [c],
    by rw [discreteFourierCoeff_trigSeries (N := 2) (M := 7) (by omega) c (by norm_num)]; simp [c],
    ?_⟩
  rw [show (fun j : Fin 5 ↦ trigHarmonic 3 (uniformGrid 5 j)) =
      fun j : Fin 5 ↦ -trigHarmonic (-2) (uniformGrid 5 j) from
    funext fun j ↦ by simpa using trigHarmonic_alias_uniformGrid 2 (-2) 1 j,
    discreteFourierCoeff_def]
  simp_rw [neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [sum_trigHarmonic_mul_conj_uniformGrid (by norm_num : |(-2 : ℤ) - (-2 : ℤ)| < (5 : ℤ)),
    ite_eq_left rfl]; norm_num

end Papers.arxiv_2205_10573
