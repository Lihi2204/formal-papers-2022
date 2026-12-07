module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Gross, Tyler L. Kelly, Ran J. Tessler,
   "Mirror Symmetry for open r-spin invariants", arXiv:2203.02423,
   https://arxiv.org/abs/2203.02423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Steepest-Descent Rays, Dual Basis Cycles, and Integration by Parts

This module formalizes the 1-dimensional steepest-descent oscillatory integrals, dual basis cycles,
and twisted de Rham integration by parts from Section 2 (`Example 2.3`, `Eq. (2.6)–(2.8)`,
`Lemma 2.4`) of Gross, Kelly, and Tessler, *Mirror Symmetry for open $r$-spin invariants*
(`arXiv:2203.02423v1`), under standard Lean axioms:

1. **Branch choice and ray oscillatory integrals (`Example 2.3`)**:
   - `IsArgBranch` and `rpowBranch` fixing a branch of `arg ℏ` and `ℏ ^ ((k + 1) / r)`.
   - The steepest-descent rays `rayParam`, `rayDeriv`, and Bochner integrals `rayOscIntegral`
     evaluated in closed form via Euler's Gamma function (`rayOscIntegral_eq_gamma`).
2. **Dual basis cycles `Ξ_j^r` and duality pairing (`Eq. (2.6)–(2.8)`)**:
   - Wedge differences `diffRayOscIntegral`, primitive `r`-th root of unity `fermatZeta`, inverse
     Vandermonde/Fourier coefficients `fermatCycleCoeff`, and `dualCycleOscIntegral`.
   - Exact Kronecker delta duality `dualCycleOscIntegral_monomial` on `0 ≤ j, k ≤ r - 2`.
3. **Twisted de Rham integration by parts (`Lemma 2.4`)**:
   - Vanishing on twisted de Rham coboundaries `dualCycleOscIntegral_twistedDiff_eq_zero`,
     the shift formulas `dualCycleOscIntegral_pow_mul_add`,
     `dualCycleOscIntegral_pow_mul_add_gamma`, and the integer-shift extension
     `dualCycleOscIntegral_pow_mul_add_gamma_int` in the convergent regime `0 ≤ n * r + k`,
     together with `rayOscIntegral_not_integrable_of_neg_exp`.
-/

public section

namespace Papers.arxiv_2203_02423

open Complex MeasureTheory Set

/-! ### 1. Branch of `arg ℏ` and Ray Oscillatory Integrals -/

/-- A choice of branch `theta : ℝ` for `arg ℏ` with `ℏ ≠ 0`. -/
@[expose] def IsArgBranch (ℏ : ℂ) (theta : ℝ) : Prop :=
  ℏ ≠ 0 ∧ ℏ = (‖ℏ‖ : ℂ) * Complex.exp (Complex.I * theta)

/-- Concrete branch witness: `ℏ = -1` with `arg (-1) = π`. -/
theorem isArgBranch_neg_one : IsArgBranch (-1 : ℂ) Real.pi := by
  refine ⟨by norm_num, ?_⟩
  rw [norm_neg, norm_one, Complex.ofReal_one, one_mul, mul_comm Complex.I _,
    Complex.exp_pi_mul_I]

/-- The fractional power `ℏ ^ ((k + 1) / r)` determined by the argument branch `theta`. -/
@[expose] noncomputable def rpowBranch (ℏ : ℂ) (theta : ℝ) (r k : ℕ) : ℂ :=
  (‖ℏ‖ : ℂ) ^ (((k + 1 : ℂ)) / r) * Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r)

theorem rpowBranch_ne_zero {ℏ : ℂ} {theta : ℝ} {r : ℕ}
    (hℏ : IsArgBranch ℏ theta) (k : ℕ) : rpowBranch ℏ theta r k ≠ 0 := by
  have hnorm : (‖ℏ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hℏ.1)
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff, not_and]
  intro h0
  exact absurd h0 hnorm

theorem rpowBranch_pow {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (k : ℕ) : (rpowBranch ℏ theta r k) ^ r = ℏ ^ (k + 1) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((k + 1 : ℂ)) / r) = ((((k + 1 : ℝ)) / r : ℝ) : ℂ) := by push_cast; rfl
  unfold rpowBranch
  rw [mul_pow, hcast, ← Complex.ofReal_cpow (norm_nonneg ℏ), ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ℏ), div_mul_cancel₀ _ hr0,
    ← Complex.exp_nat_mul]
  norm_cast
  have hexp :
      (r : ℂ) * (Complex.I * theta * ((k + 1 : ℕ) : ℂ) / r) =
        ((k + 1 : ℕ) : ℂ) * (Complex.I * theta) := by
    field_simp [hrc0]
  rw [hexp, Complex.exp_nat_mul, Complex.ofReal_pow, ← mul_pow, ← hℏ.2]

/-- Parametrization `t ↦ t * exp(i (π + theta + 2π j) / r)` of the steepest-descent ray `Ψ_j`. -/
@[expose] noncomputable def rayParam (theta : ℝ) (r : ℕ) (j : ℤ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp (Complex.I * (Real.pi + theta + 2 * Real.pi * j) / r)

/-- Constant tangent direction `exp(i (π + theta + 2π j) / r)` along the ray `Ψ_j`. -/
@[expose] noncomputable def rayDeriv (theta : ℝ) (r : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi + theta + 2 * Real.pi * j) / r)

/-- Oscillatory monomial integral `∫_{Ψ_j} x^k e^{x^r / ℏ} dx` along the ray `Ψ_j`. -/
@[expose] noncomputable def rayOscIntegral (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (rayParam theta r j t) ^ k * Complex.exp ((rayParam theta r j t) ^ r / ℏ) * rayDeriv theta r j

lemma rayOscIntegral_def (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) :
    rayOscIntegral ℏ theta r j k =
      ∫ t in Ioi (0 : ℝ),
        (rayParam theta r j t) ^ k * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
          rayDeriv theta r j :=
  rfl

private lemma rayDeriv_pow_r {theta : ℝ} {r : ℕ} (hr : 1 ≤ r) (j : ℤ) :
    (rayDeriv theta r j) ^ r = -Complex.exp (Complex.I * theta) := by
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rayDeriv
  rw [← Complex.exp_nat_mul]
  have harg :
      (r : ℂ) * (Complex.I * (Real.pi + theta + 2 * Real.pi * j) / r) =
        (Real.pi : ℂ) * Complex.I + Complex.I * theta + (j : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hrc0]
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I]
  ring

private lemma rayParam_pow_r_div {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (j : ℤ) (t : ℝ) :
    (rayParam theta r j t) ^ r / ℏ = ((-‖ℏ‖⁻¹ * t ^ r : ℝ) : ℂ) := by
  have hnorm0 : (‖ℏ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hℏ.1)
  have hexp0 : Complex.exp (Complex.I * theta) ≠ 0 := Complex.exp_ne_zero _
  have hray : rayParam theta r j t = (t : ℂ) * rayDeriv theta r j := rfl
  rw [hray, mul_pow, rayDeriv_pow_r hr j]
  conv_lhs => rhs; rw [hℏ.2]
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow,
    div_eq_iff (mul_ne_zero hnorm0 hexp0)]
  calc
    (t : ℂ) ^ r * -Complex.exp (Complex.I * theta) =
      -((t : ℂ) ^ r * Complex.exp (Complex.I * theta) * ((‖ℏ‖ : ℂ) * (‖ℏ‖ : ℂ)⁻¹)) := by
      rw [mul_inv_cancel₀ hnorm0, mul_one]
      ring
    _ = -(‖ℏ‖ : ℂ)⁻¹ * (t : ℂ) ^ r * ((‖ℏ‖ : ℂ) * Complex.exp (Complex.I * theta)) := by ring

private lemma rayDeriv_pow_succ (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) :
    (rayDeriv theta r j) ^ (k + 1) =
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * j) * ((k + 1 : ℝ)) / r) *
        Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r) := by
  unfold rayDeriv
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Evaluation of the ray oscillatory integral `∫_{Ψ_j} x^k e^{x^r / ℏ} dx` in terms of the Gamma
function (`Example 2.3`). -/
theorem rayOscIntegral_eq_gamma {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (j : ℤ) (k : ℕ) :
    rayOscIntegral ℏ theta r j k =
      (1 / (r : ℂ)) * Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * j) * ((k + 1 : ℝ)) / r) *
        rpowBranch ℏ theta r k * Complex.Gamma (((k + 1 : ℝ)) / r) := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hnorm_pos : 0 < ‖ℏ‖ := norm_pos_iff.mpr hℏ.1
  let C₀ : ℂ :=
    Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * j) * ((k + 1 : ℝ)) / r) *
      Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r)
  have h_integrand :
      (fun t : ℝ =>
        (rayParam theta r j t) ^ k * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
          rayDeriv theta r j) =
      (fun t : ℝ => C₀ * Complex.ofRealCLM (t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r))) := by
    ext t
    have hray : rayParam theta r j t = (t : ℂ) * rayDeriv theta r j := rfl
    rw [rayParam_pow_r_div hr1 hℏ j t, ← Complex.ofReal_exp, hray, mul_pow]
    have hmul :
        ((t : ℂ) ^ k * (rayDeriv theta r j) ^ k) *
            ((Real.exp (-‖ℏ‖⁻¹ * t ^ r) : ℝ) : ℂ) * rayDeriv theta r j =
          (rayDeriv theta r j) ^ (k + 1) *
            Complex.ofRealCLM (t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r)) := by
      change ((t : ℂ) ^ k * (rayDeriv theta r j) ^ k) *
          ((Real.exp (-‖ℏ‖⁻¹ * t ^ r) : ℝ) : ℂ) * rayDeriv theta r j =
        (rayDeriv theta r j) ^ (k + 1) * (((t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r) : ℝ) : ℂ))
      rw [pow_succ]
      push_cast
      ring
    rw [hmul, rayDeriv_pow_succ]
  have h_eqOn :
      EqOn (fun t : ℝ => t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r))
        (fun t : ℝ => t ^ (k : ℝ) * Real.exp (-‖ℏ‖⁻¹ * t ^ (r : ℝ))) (Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_natCast]
  have h_int_real :
      (∫ t : ℝ in Ioi (0 : ℝ), t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r)) =
        ‖ℏ‖ ^ (((k + 1 : ℝ)) / (r : ℝ)) * (1 / (r : ℝ)) *
          Real.Gamma (((k + 1 : ℝ)) / (r : ℝ)) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eqOn,
      _root_.integral_rpow_mul_exp_neg_mul_rpow hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (inv_pos.mpr hnorm_pos)]
    have hpow :
        (‖ℏ‖⁻¹) ^ (-((k : ℝ) + 1) / (r : ℝ)) = ‖ℏ‖ ^ (((k + 1 : ℝ)) / (r : ℝ)) := by
      have hneg : -((k : ℝ) + 1) / (r : ℝ) = -(((k + 1 : ℝ)) / (r : ℝ)) := by ring
      rw [hneg, Real.inv_rpow hnorm_pos.le, Real.rpow_neg hnorm_pos.le, inv_inv]
    rw [hpow]
  have h_intble :
      Integrable (fun t : ℝ => t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r))
        (volume.restrict (Ioi (0 : ℝ))) := by
    by_contra hni
    rw [MeasureTheory.integral_undef hni] at h_int_real
    have hgamma_pos : 0 < Real.Gamma (((k + 1 : ℝ)) / (r : ℝ)) :=
      Real.Gamma_pos_of_pos (div_pos (Nat.cast_add_one_pos k) hr_pos)
    have hrhs_ne :
        ‖ℏ‖ ^ (((k + 1 : ℝ)) / (r : ℝ)) * (1 / (r : ℝ)) *
          Real.Gamma (((k + 1 : ℝ)) / (r : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hnorm_pos _).ne'
        (one_div_pos.mpr hr_pos).ne') hgamma_pos.ne'
    exact hrhs_ne h_int_real.symm
  unfold rayOscIntegral
  rw [h_integrand, MeasureTheory.integral_const_mul, Complex.ofRealCLM.integral_comp_comm h_intble]
  change C₀ * ((∫ t : ℝ in Ioi (0 : ℝ), t ^ k * Real.exp (-‖ℏ‖⁻¹ * t ^ r) : ℝ) : ℂ) = _
  rw [h_int_real]
  push_cast
  rw [Complex.ofReal_cpow hnorm_pos.le, ← Complex.Gamma_ofReal]
  push_cast
  dsimp only [C₀, rpowBranch]
  push_cast
  ring

/-! ### 2. Dual Basis Cycles `Ξ_j^r` and Duality Pairing -/

/-- Difference of ray oscillatory integrals `∫_{Ψ_{j+1} - Ψ_j} x^k e^{x^r / ℏ} dx`. -/
@[expose] noncomputable def diffRayOscIntegral (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) : ℂ :=
  rayOscIntegral ℏ theta r (j + 1) k - rayOscIntegral ℏ theta r j k

lemma diffRayOscIntegral_def (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) :
    diffRayOscIntegral ℏ theta r j k =
      rayOscIntegral ℏ theta r (j + 1) k - rayOscIntegral ℏ theta r j k :=
  rfl

/-- Primitive `r`-th root of unity `ζ = exp(2π i / r)`. -/
@[expose] noncomputable def fermatZeta (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / r)

/-- Inverse-matrix coefficient `(A⁻¹)_{jm}` defining `Ξ_j^r` as a linear combination of
`Ψ_{m+1} - Ψ_m` (`Eq. (2.8)`). -/
@[expose] noncomputable def fermatCycleCoeff (ℏ : ℂ) (theta : ℝ) (r j m : ℕ) : ℂ :=
  ((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) /
    (Complex.exp (Complex.I * Real.pi * ((j + 1 : ℝ)) / r) * rpowBranch ℏ theta r j *
      Complex.Gamma (((j + 1 : ℝ)) / r) * ((fermatZeta r) ^ (j + 1) - 1))

/-- Oscillatory integral `∫_{Ξ_j^r} x^k e^{x^r / ℏ} dx` along the `j`-th dual cycle `Ξ_j^r`. -/
@[expose] noncomputable def dualCycleOscIntegral (ℏ : ℂ) (theta : ℝ) (r j k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (r - 1), fermatCycleCoeff ℏ theta r j m * diffRayOscIntegral ℏ theta r m k

lemma dualCycleOscIntegral_def (ℏ : ℂ) (theta : ℝ) (r j k : ℕ) :
    dualCycleOscIntegral ℏ theta r j k =
      ∑ m ∈ Finset.range (r - 1),
        fermatCycleCoeff ℏ theta r j m * diffRayOscIntegral ℏ theta r m k :=
  rfl

private lemma fermatZeta_isPrimitiveRoot {r : ℕ} (hr : 2 ≤ r) :
    IsPrimitiveRoot (fermatZeta r) r := by
  simpa [fermatZeta] using Complex.isPrimitiveRoot_exp r (by omega)

private lemma fermatZeta_ne_zero (r : ℕ) : fermatZeta r ≠ 0 :=
  Complex.exp_ne_zero _

private lemma fermatZeta_pow_nat (r : ℕ) (n : ℕ) :
    (fermatZeta r) ^ n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / r) := by
  unfold fermatZeta
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma fermatZeta_pow_int (r : ℕ) (z : ℤ) :
    (fermatZeta r) ^ z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / r) := by
  unfold fermatZeta
  rw [← Complex.exp_int_mul]
  congr 1
  ring

private noncomputable def fermatDiagFactor (ℏ : ℂ) (theta : ℝ) (r k : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((k + 1 : ℝ)) / r) * rpowBranch ℏ theta r k *
    Complex.Gamma (((k + 1 : ℝ)) / r) * ((fermatZeta r) ^ (k + 1) - 1)

private lemma fermatDiagFactor_ne_zero {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) {j : ℕ} (hj : j < r - 1) :
    fermatDiagFactor ℏ theta r j ≠ 0 := by
  unfold fermatDiagFactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (rpowBranch_ne_zero hℏ j)) ?_) ?_
  · have hpos : (0 : ℝ) < ((j + 1 : ℝ)) / r := by positivity
    have hcast : (((j + 1 : ℝ)) / r : ℂ) = ((((j + 1 : ℝ)) / r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos hpos).ne'
  · have hprim := fermatZeta_isPrimitiveRoot hr
    exact sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega))

private lemma diffRayOscIntegral_eq {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (m : ℤ) (k : ℕ) :
    diffRayOscIntegral ℏ theta r m k =
      (1 / (r : ℂ)) * fermatDiagFactor ℏ theta r k * (fermatZeta r) ^ (m * (k + 1 : ℤ)) := by
  unfold diffRayOscIntegral
  rw [rayOscIntegral_eq_gamma hr hℏ (m + 1) k, rayOscIntegral_eq_gamma hr hℏ m k]
  have h1 :
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * (m + 1 : ℤ)) * ((k + 1 : ℝ)) / r) =
        Complex.exp (Complex.I * Real.pi * ((k + 1 : ℝ)) / r) *
          ((fermatZeta r) ^ (m * (k + 1 : ℤ)) * (fermatZeta r) ^ (k + 1)) := by
    rw [fermatZeta_pow_int, fermatZeta_pow_nat, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 :
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * m) * ((k + 1 : ℝ)) / r) =
        Complex.exp (Complex.I * Real.pi * ((k + 1 : ℝ)) / r) *
          (fermatZeta r) ^ (m * (k + 1 : ℤ)) := by
    rw [fermatZeta_pow_int, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  dsimp only [fermatDiagFactor]
  push_cast
  ring

private lemma fermatRoot_sum_range_sub_one {r : ℕ} (hr : 2 ≤ r) {j k : ℕ}
    (hj : j < r - 1) (hk : k < r - 1) :
    (∑ m ∈ Finset.range (r - 1),
      ((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) *
        (fermatZeta r) ^ (m * (k + 1))) =
      if j = k then (r : ℂ) else 0 := by
  have hprim := fermatZeta_isPrimitiveRoot hr
  have hζ0 : fermatZeta r ≠ 0 := fermatZeta_ne_zero r
  have hζr_int : (fermatZeta r) ^ (r : ℤ) = 1 := by
    rw [zpow_natCast]
    exact hprim.pow_eq_one
  have hlast :
      ((fermatZeta r) ^ (-(((r - 1 : ℕ) : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) *
        (fermatZeta r) ^ ((r - 1) * (k + 1)) = 0 := by
    have hexp :
        -(((r - 1 : ℕ) : ℤ) * (j + 1 : ℤ)) =
          (r : ℤ) * (-(j + 1 : ℤ)) + (j + 1 : ℤ) := by
      have hr_sub : (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1 := Int.ofNat_sub (by omega)
      rw [hr_sub]
      ring
    rw [hexp, zpow_add₀ hζ0, zpow_mul, hζr_int, one_zpow, one_mul]
    norm_cast
    simp
  have hsum_eq :
      (∑ m ∈ Finset.range (r - 1),
        ((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) *
          (fermatZeta r) ^ (m * (k + 1))) =
      ∑ m ∈ Finset.range r,
        ((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) *
          (fermatZeta r) ^ (m * (k + 1)) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_rhs => arg 1; rw [hr_eq]
    rw [Finset.sum_range_succ, hlast, add_zero]
  rw [hsum_eq]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hsecond :
      (∑ m ∈ Finset.range r, (fermatZeta r) ^ (j + 1) * (fermatZeta r) ^ (m * (k + 1))) = 0 := by
    have hfactor :
        ∀ m : ℕ, (fermatZeta r) ^ (j + 1) * (fermatZeta r) ^ (m * (k + 1)) =
          (fermatZeta r) ^ (j + 1) * ((fermatZeta r) ^ (k + 1)) ^ m := by
      intro m
      rw [← pow_mul, mul_comm (k + 1) m]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hne1 : (fermatZeta r) ^ (k + 1) ≠ 1 :=
      hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hne1 r, ← pow_mul, mul_comm (k + 1) r, pow_mul, hprim.pow_eq_one,
      one_pow, sub_self, zero_div, mul_zero]
  rw [hsecond, sub_zero]
  let w : ℂ := (fermatZeta r) ^ ((k + 1 : ℤ) - (j + 1 : ℤ))
  have hfirst :
      ∀ m : ℕ,
        (fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) * (fermatZeta r) ^ (m * (k + 1)) =
          w ^ m := by
    intro m
    dsimp only [w]
    rw [← zpow_natCast (fermatZeta r) (m * (k + 1)), ← zpow_add₀ hζ0, ← zpow_natCast,
      ← zpow_mul]
    congr 1
    push_cast
    ring
  simp_rw [hfirst]
  split_ifs with hjk
  · subst hjk
    have hw1 : w = 1 := by simp [w]
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      have hdiff_ne : j ≠ k := hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hne0 : k - j ≠ 0 := by omega
        have hlt_r : k - j < r := by omega
        have hpow_one : (fermatZeta r) ^ (k - j) = 1 := by
          rw [← zpow_natCast]
          have hcast : ((k - j : ℕ) : ℤ) = (k + 1 : ℤ) - (j + 1 : ℤ) := by omega
          rw [hcast]
          exact hw1
        exact hprim.pow_ne_one_of_pos_of_lt hne0 hlt_r hpow_one
      · exact hdiff_ne rfl
      · have hne0 : j - k ≠ 0 := by omega
        have hlt_r : j - k < r := by omega
        have hpow_one : (fermatZeta r) ^ (j - k) = 1 := by
          rw [← zpow_natCast]
          have hcast : ((j - k : ℕ) : ℤ) = -((k + 1 : ℤ) - (j + 1 : ℤ)) := by omega
          rw [hcast, zpow_neg]
          change w⁻¹ = 1
          rw [hw1, inv_one]
        exact hprim.pow_ne_one_of_pos_of_lt hne0 hlt_r hpow_one
    rw [geom_sum_eq hw_ne r]
    have hwr : w ^ r = 1 := by
      dsimp only [w]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζr_int, one_zpow]
    rw [hwr, sub_self, zero_div]

/-- Duality pairing `∫_{Ξ_j^r} x^k e^{x^r / ℏ} dx = δ_{jk}` for `0 ≤ j, k ≤ r - 2`
(`Example 2.3`, `Eq. (2.6)`). -/
theorem dualCycleOscIntegral_monomial {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) {j k : ℕ} (hj : j < r - 1) (hk : k < r - 1) :
    dualCycleOscIntegral ℏ theta r j k = if j = k then 1 else 0 := by
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCj0 : fermatDiagFactor ℏ theta r j ≠ 0 := fermatDiagFactor_ne_zero hr hℏ hj
  unfold dualCycleOscIntegral
  have hterm :
      ∀ m : ℕ,
        fermatCycleCoeff ℏ theta r j m * diffRayOscIntegral ℏ theta r m k =
          ((1 / (r : ℂ)) * (fermatDiagFactor ℏ theta r k / fermatDiagFactor ℏ theta r j)) *
            (((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) *
              (fermatZeta r) ^ (m * (k + 1))) := by
    intro m
    rw [diffRayOscIntegral_eq hr hℏ m k]
    have hpow : (fermatZeta r) ^ ((m : ℤ) * (k + 1 : ℤ)) = (fermatZeta r) ^ (m * (k + 1)) := by
      rw [← zpow_natCast]
      congr 1
    rw [hpow]
    dsimp only [fermatCycleCoeff, fermatDiagFactor]
    ring
  simp_rw [hterm, ← Finset.mul_sum, fermatRoot_sum_range_sub_one hr hj hk]
  split_ifs with hjk
  · subst hjk
    field_simp [hrc0, hCj0]
  · simp

/-! ### 3. Twisted de Rham Integration by Parts (`Lemma 2.4`) -/

/-- Evaluation of the oscillatory integral `∫_{Ξ_d^r} p(x) e^{x^r / ℏ} dx` on a polynomial
`p : Polynomial ℂ`. -/
@[expose] noncomputable def dualCycleOscIntegralPoly (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (p : Polynomial ℂ) : ℂ :=
  p.sum fun k c => c * dualCycleOscIntegral ℏ theta r d k

private lemma dualCycleOscIntegralPoly_add (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (p q : Polynomial ℂ) :
    dualCycleOscIntegralPoly ℏ theta r d (p + q) =
      dualCycleOscIntegralPoly ℏ theta r d p + dualCycleOscIntegralPoly ℏ theta r d q :=
  Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma dualCycleOscIntegralPoly_monomial (ℏ : ℂ) (theta : ℝ) (r d k : ℕ) (c : ℂ) :
    dualCycleOscIntegralPoly ℏ theta r d (Polynomial.monomial k c) =
      c * dualCycleOscIntegral ℏ theta r d k := by
  exact Polynomial.sum_monomial_index
    (f := fun k c => c * dualCycleOscIntegral ℏ theta r d k) c (zero_mul _)

private lemma rayOscIntegral_add_r {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (j : ℤ) (k : ℕ) :
    rayOscIntegral ℏ theta r j (r + k) =
      -ℏ * (((k + 1 : ℂ)) / r) * rayOscIntegral ℏ theta r j k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_nonneg : 0 ≤ ‖ℏ‖ := norm_nonneg ℏ
  rw [rayOscIntegral_eq_gamma hr hℏ j (r + k), rayOscIntegral_eq_gamma hr hℏ j k]
  have hfrac : (((r + k : ℕ) + 1 : ℝ)) / r = (((k + 1 : ℝ)) / r) + 1 := by
    push_cast
    field_simp [hr_ne]
    ring
  have hfracC :
      (((r + k : ℕ) + 1 : ℝ) : ℂ) / (r : ℂ) = (((k + 1 : ℝ) : ℂ) / (r : ℂ)) + 1 := by
    push_cast
    field_simp [hrc0]
    ring
  have hexp1 :
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * j) * (((r + k : ℕ) + 1 : ℝ)) / r) =
        -Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * j) * ((k + 1 : ℝ)) / r) := by
    have harg :
        Complex.I * (Real.pi + 2 * Real.pi * j) * (((r + k : ℕ) + 1 : ℝ)) / r =
          (Real.pi : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) +
            Complex.I * (Real.pi + 2 * Real.pi * j) * ((k + 1 : ℝ)) / r := by
      push_cast
      field_simp [hrc0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I]
    ring
  have hrpow : rpowBranch ℏ theta r (r + k) = ℏ * rpowBranch ℏ theta r k := by
    have hcast1 :
        ((((r + k : ℕ) + 1 : ℂ)) / r) = (((((r + k : ℕ) + 1 : ℝ)) / r : ℝ) : ℂ) := by
      push_cast; rfl
    have hcast2 : (((k + 1 : ℂ)) / r) = ((((k + 1 : ℝ)) / r : ℝ) : ℂ) := by
      push_cast; rfl
    unfold rpowBranch
    rw [hcast1, hcast2, ← Complex.ofReal_cpow hnorm_nonneg, hfrac,
      Real.rpow_add_one (norm_ne_zero_iff.mpr hℏ.1), Complex.ofReal_mul,
      Complex.ofReal_cpow hnorm_nonneg]
    have hexp2 :
        Complex.exp (Complex.I * theta * (((r + k : ℕ) + 1 : ℝ)) / r) =
          Complex.exp (Complex.I * theta) *
            Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hrc0]
      ring
    rw [hexp2]
    calc
      ((‖ℏ‖ : ℂ) ^ ((((k + 1 : ℝ)) / r : ℝ) : ℂ) * (‖ℏ‖ : ℂ)) *
          (Complex.exp (Complex.I * theta) *
            Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r)) =
        ((‖ℏ‖ : ℂ) * Complex.exp (Complex.I * theta)) *
          ((‖ℏ‖ : ℂ) ^ ((((k + 1 : ℝ)) / r : ℝ) : ℂ) *
            Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r)) := by ring
      _ = ℏ *
          ((‖ℏ‖ : ℂ) ^ ((((k + 1 : ℝ)) / r : ℝ) : ℂ) *
            Complex.exp (Complex.I * theta * ((k + 1 : ℝ)) / r)) := by rw [← hℏ.2]
  have hgamma :
      Complex.Gamma ((((r + k : ℕ) + 1 : ℝ)) / r) =
        (((k + 1 : ℂ)) / r) * Complex.Gamma (((k + 1 : ℝ)) / r) := by
    have hz0 : (((k + 1 : ℝ) : ℂ) / (r : ℂ)) ≠ 0 := by
      push_cast
      exact div_ne_zero (Nat.cast_add_one_ne_zero k) hrc0
    rw [hfracC, Complex.Gamma_add_one _ hz0]
    push_cast
    rfl
  rw [hexp1, hrpow, hgamma]
  ring

private lemma diffRayOscIntegral_pred_r {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (m : ℤ) :
    diffRayOscIntegral ℏ theta r m (r - 1) = 0 := by
  have hr1 : 1 ≤ r := by omega
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_subC : (((r - 1 : ℕ) : ℂ)) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub hr1]
    norm_num
  unfold diffRayOscIntegral
  rw [rayOscIntegral_eq_gamma hr hℏ (m + 1) (r - 1), rayOscIntegral_eq_gamma hr hℏ m (r - 1)]
  have hexp :
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * (m + 1 : ℤ)) *
        (((r - 1 : ℕ) + 1 : ℝ)) / r) =
      Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * m) *
        (((r - 1 : ℕ) + 1 : ℝ)) / r) := by
    have ha :
        Complex.I * (Real.pi + 2 * Real.pi * (m + 1 : ℤ)) *
            (((r - 1 : ℕ) + 1 : ℝ)) / r =
          (Real.pi : ℂ) * Complex.I + ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hr_subC]
      field_simp [hrc0]
      ring
    have hb :
        Complex.I * (Real.pi + 2 * Real.pi * m) *
            (((r - 1 : ℕ) + 1 : ℝ)) / r =
          (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hr_subC]
      field_simp [hrc0]
      ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, sub_self]

private lemma dualCycleOscIntegral_add_r {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d k : ℕ) :
    dualCycleOscIntegral ℏ theta r d (r + k) =
      -ℏ * (((k + 1 : ℂ)) / r) * dualCycleOscIntegral ℏ theta r d k := by
  unfold dualCycleOscIntegral diffRayOscIntegral
  have hterm :
      ∀ m : ℕ,
        fermatCycleCoeff ℏ theta r d m *
            (rayOscIntegral ℏ theta r ((m : ℤ) + 1) (r + k) -
              rayOscIntegral ℏ theta r (m : ℤ) (r + k)) =
          (-ℏ * (((k + 1 : ℂ)) / r)) *
            (fermatCycleCoeff ℏ theta r d m *
              (rayOscIntegral ℏ theta r ((m : ℤ) + 1) k -
                rayOscIntegral ℏ theta r (m : ℤ) k)) := by
    intro m
    rw [rayOscIntegral_add_r hr hℏ ((m : ℤ) + 1) k, rayOscIntegral_add_r hr hℏ (m : ℤ) k]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Vanishing of `∫_{Ξ_d^r} (p'(x) + ℏ⁻¹ r x^{r-1} p(x)) e^{x^r / ℏ} dx` on twisted de Rham
coboundaries (`Lemma 2.4`). -/
theorem dualCycleOscIntegral_twistedDiff_eq_zero {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d : ℕ) (p : Polynomial ℂ) :
    dualCycleOscIntegralPoly ℏ theta r d
      (Polynomial.derivative p +
        Polynomial.C (ℏ⁻¹ * (r : ℂ)) * Polynomial.X ^ (r - 1) * p) = 0 := by
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hlin :
        Polynomial.derivative (p + q) +
            Polynomial.C (ℏ⁻¹ * (r : ℂ)) * Polynomial.X ^ (r - 1) * (p + q) =
          (Polynomial.derivative p + Polynomial.C (ℏ⁻¹ * (r : ℂ)) * Polynomial.X ^ (r - 1) * p) +
            (Polynomial.derivative q +
              Polynomial.C (ℏ⁻¹ * (r : ℂ)) * Polynomial.X ^ (r - 1) * q) := by
      rw [Polynomial.derivative_add]
      ring
    rw [hlin, dualCycleOscIntegralPoly_add, ihp, ihq, add_zero]
  | monomial m c =>
    rw [Polynomial.derivative_monomial]
    have hmul :
        Polynomial.C (ℏ⁻¹ * (r : ℂ)) * Polynomial.X ^ (r - 1) * Polynomial.monomial m c =
          Polynomial.monomial ((r - 1) + m) (c * (ℏ⁻¹ * (r : ℂ))) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.C_mul, pow_add]
      ring
    rw [hmul, dualCycleOscIntegralPoly_add, dualCycleOscIntegralPoly_monomial,
      dualCycleOscIntegralPoly_monomial]
    rcases m with _ | k
    · have h0 : dualCycleOscIntegral ℏ theta r d (r - 1) = 0 := by
        unfold dualCycleOscIntegral
        simp [diffRayOscIntegral_pred_r hr hℏ]
      simp [h0]
    · have hexp : (r - 1) + (k + 1) = r + k := by omega
      rw [Nat.add_sub_cancel, hexp, dualCycleOscIntegral_add_r hr hℏ d k]
      push_cast
      field_simp [hℏ.1, hrc0]
      ring

/-- Integration-by-parts reduction formula for `∫_{Ξ_d^r} x^{n r + k} e^{x^r / ℏ} dx`
(`Lemma 2.4`, first equality). -/
theorem dualCycleOscIntegral_pow_mul_add {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d n k : ℕ) :
    dualCycleOscIntegral ℏ theta r d (n * r + k) =
      (-1 : ℂ) ^ n * ℏ ^ n *
        (∏ i ∈ Finset.range n, ((i : ℂ) + ((k + 1 : ℂ) / r))) *
        dualCycleOscIntegral ℏ theta r d k := by
  have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (n + 1) * r + k = r + (n * r + k) := by ring
    rw [hsplit, dualCycleOscIntegral_add_r hr hℏ d (n * r + k), ih, Finset.prod_range_succ,
      pow_succ, pow_succ]
    have hfac :
        (((n * r + k : ℕ) + 1 : ℂ) / r) = (n : ℂ) + ((k + 1 : ℂ) / r) := by
      push_cast
      field_simp [hrc0]
      ring
    rw [hfac]
    ring

private lemma gamma_add_nat_div {z : ℂ} (hgz0 : Complex.Gamma z ≠ 0)
    (hz : ∀ n : ℕ, (n : ℂ) + z ≠ 0) (n : ℕ) :
    Complex.Gamma ((n : ℂ) + z) / Complex.Gamma z = ∏ i ∈ Finset.range n, ((i : ℂ) + z) := by
  induction n with
  | zero => simp [div_self hgz0]
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : ℂ) + z = ((n : ℂ) + z) + 1 := by
      push_cast
      ring
    rw [hsucc, Complex.Gamma_add_one _ (hz n), mul_div_assoc, ih, Finset.prod_range_succ]
    ring

/-- Gamma-function form of integration by parts along `Ξ_d^r` (`Lemma 2.4`, second equality). -/
theorem dualCycleOscIntegral_pow_mul_add_gamma {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d n k : ℕ) :
    dualCycleOscIntegral ℏ theta r d (n * r + k) =
      (-1 : ℂ) ^ n * ℏ ^ n *
        (Complex.Gamma ((n : ℂ) + ((k + 1 : ℂ) / r)) / Complex.Gamma (((k + 1 : ℂ) / r))) *
        dualCycleOscIntegral ℏ theta r d k := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hgz0 : Complex.Gamma (((k + 1 : ℂ) / r)) ≠ 0 := by
    have hpos : (0 : ℝ) < ((k + 1 : ℝ)) / r := by positivity
    have hcast : (((k + 1 : ℂ) / r)) = ((((k + 1 : ℝ)) / r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos hpos).ne'
  have hz : ∀ m : ℕ, (m : ℂ) + ((k + 1 : ℂ) / r) ≠ 0 := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) + ((k + 1 : ℝ)) / r := by positivity
    have hcast : (m : ℂ) + ((k + 1 : ℂ) / r) = (((m : ℝ) + ((k + 1 : ℝ)) / r : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_ne_zero]
    exact hpos.ne'
  rw [dualCycleOscIntegral_pow_mul_add hr hℏ d n k, gamma_add_nat_div hgz0 hz n]

/-- Integer-exponent Gamma-function form of integration by parts along `Ξ_d^r` (`Lemma 2.4`) in
the convergent polynomial regime `0 ≤ n * r + k`. -/
theorem dualCycleOscIntegral_pow_mul_add_gamma_int {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (d : ℕ) (n : ℤ) (k : ℕ) (hnk : 0 ≤ n * (r : ℤ) + (k : ℤ)) :
    dualCycleOscIntegral ℏ theta r d (n * (r : ℤ) + (k : ℤ)).toNat =
      (-1 : ℂ) ^ n * ℏ ^ n *
        (Complex.Gamma ((n : ℂ) + ((k + 1 : ℂ) / r)) / Complex.Gamma (((k + 1 : ℂ) / r))) *
        dualCycleOscIntegral ℏ theta r d k := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have htoNat : ((n : ℤ) * (r : ℤ) + (k : ℤ)).toNat = n * r + k := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
    rw [htoNat, zpow_natCast, zpow_natCast, Int.cast_natCast]
    exact dualCycleOscIntegral_pow_mul_add_gamma hr hℏ d n k
  · have hn_neg : n < 0 := Int.not_le.mp hn
    let m : ℕ := (-n).toNat
    have hm_pos : 0 < m := by omega
    have hn_eq : n = -(m : ℤ) := by omega
    let k' : ℕ := (n * (r : ℤ) + (k : ℤ)).toNat
    have hnr : n * (r : ℤ) = -((m * r : ℕ) : ℤ) := by
      push_cast
      rw [hn_eq]
      ring
    have hk'_int : (k' : ℤ) = -((m * r : ℕ) : ℤ) + (k : ℤ) := by
      rw [← hnr]
      exact Int.toNat_of_nonneg hnk
    have hk_eq : k = m * r + k' := by omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hgamma_k'_ne : Complex.Gamma (((k' + 1 : ℂ) / r)) ≠ 0 := by
      have hpos : (0 : ℝ) < ((k' + 1 : ℝ)) / r := by positivity
      have hcast : (((k' + 1 : ℂ) / r)) = ((((k' + 1 : ℝ)) / r : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
      exact (Real.Gamma_pos_of_pos hpos).ne'
    have hgamma_k_ne : Complex.Gamma (((k + 1 : ℂ) / r)) ≠ 0 := by
      have hpos : (0 : ℝ) < ((k + 1 : ℝ)) / r := by positivity
      have hcast : (((k + 1 : ℂ) / r)) = ((((k + 1 : ℝ)) / r : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
      exact (Real.Gamma_pos_of_pos hpos).ne'
    have harg_eq : (n : ℂ) + ((k + 1 : ℂ) / r) = ((k' + 1 : ℂ) / r) := by
      have hk_cast : (k : ℂ) = (m : ℂ) * (r : ℂ) + (k' : ℂ) := by exact_mod_cast hk_eq
      have hn_cast : (n : ℂ) = -(m : ℂ) := by exact_mod_cast hn_eq
      have hrc0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hk_cast, hn_cast]
      field_simp [hrc0]
      ring
    have hm_arg_eq : (m : ℂ) + ((k' + 1 : ℂ) / r) = ((k + 1 : ℂ) / r) := by
      rw [← harg_eq, show (n : ℂ) = -(m : ℂ) by exact_mod_cast hn_eq]
      ring
    have hfwd := dualCycleOscIntegral_pow_mul_add_gamma hr hℏ d m k'
    rw [← hk_eq, hm_arg_eq] at hfwd
    change dualCycleOscIntegral ℏ theta r d k' = _
    rw [hfwd, harg_eq]
    have hneg1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ m = 1 := by
      rw [hn_eq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by norm_num)]
    have hhbar : ℏ ^ n * ℏ ^ m = 1 := by
      rw [hn_eq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hℏ.1)]
    calc
      dualCycleOscIntegral ℏ theta r d k'
          = (1 : ℂ) * dualCycleOscIntegral ℏ theta r d k' := (one_mul _).symm
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ m) * (ℏ ^ n * ℏ ^ m) *
            ((Complex.Gamma (((k' + 1 : ℂ) / r)) / Complex.Gamma (((k + 1 : ℂ) / r))) *
              (Complex.Gamma (((k + 1 : ℂ) / r)) / Complex.Gamma (((k' + 1 : ℂ) / r)))) *
            dualCycleOscIntegral ℏ theta r d k' := by
          simp only [hneg1, hhbar, div_mul_div_cancel₀ hgamma_k_ne, div_self hgamma_k'_ne, one_mul]
      _ = (-1 : ℂ) ^ n * ℏ ^ n *
            (Complex.Gamma (((k' + 1 : ℂ) / r)) / Complex.Gamma (((k + 1 : ℂ) / r))) *
            ((-1 : ℂ) ^ m * ℏ ^ m *
              (Complex.Gamma (((k + 1 : ℂ) / r)) / Complex.Gamma (((k' + 1 : ℂ) / r))) *
              dualCycleOscIntegral ℏ theta r d k') := by ring

/-- When the exponent `p = n * r + k < 0`, the ray integrand along `Ψ_j` fails to be Bochner
integrable on `(0, ∞)` (showing why `Lemma 2.4` requires `0 ≤ n * r + k` for the ray integrals). -/
theorem rayOscIntegral_not_integrable_of_neg_exp {ℏ : ℂ} {theta : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hℏ : IsArgBranch ℏ theta) (j : ℤ) {p : ℤ} (hp : p < 0) :
    ¬ IntegrableOn (fun t : ℝ =>
        (rayParam theta r j t) ^ p * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
          rayDeriv theta r j)
      (Ioi (0 : ℝ)) := by
  intro hint
  have hint_Ioc :
      IntegrableOn (fun t : ℝ =>
          (rayParam theta r j t) ^ p * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
            rayDeriv theta r j)
        (Ioc (0 : ℝ) 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hnorm_int :
      IntegrableOn (fun t : ℝ =>
          ‖(rayParam theta r j t) ^ p * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
            rayDeriv theta r j‖)
        (Ioc (0 : ℝ) 1) :=
    hint_Ioc.norm
  have hnorm_pos : 0 < ‖ℏ‖ := norm_pos_iff.mpr hℏ.1
  let c : ℝ := Real.exp (-‖ℏ‖⁻¹)
  have hc_pos : 0 < c := Real.exp_pos _
  have hinv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc (0 : ℝ) 1) := by
    refine Integrable.mono' (g := fun t : ℝ =>
        c⁻¹ * ‖(rayParam theta r j t) ^ p * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
          rayDeriv theta r j‖)
      (hnorm_int.const_mul c⁻¹) ?_ ?_
    · exact (measurable_id'.inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have hderiv_norm : ‖rayDeriv theta r j‖ = 1 := by
        unfold rayDeriv
        have harg : Complex.I * ((Real.pi : ℂ) + theta + 2 * Real.pi * j) / r =
            (((Real.pi + theta + 2 * Real.pi * j) / r : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hray_norm : ‖rayParam theta r j t‖ = t := by
        have hray : rayParam theta r j t = (t : ℂ) * rayDeriv theta r j := rfl
        rw [hray, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hderiv_norm, mul_one]
      have hexp_norm : ‖Complex.exp ((rayParam theta r j t) ^ r / ℏ)‖ =
          Real.exp (-‖ℏ‖⁻¹ * t ^ r) := by
        rw [rayParam_pow_r_div hr hℏ j t, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnorm_eq :
          ‖(rayParam theta r j t) ^ p * Complex.exp ((rayParam theta r j t) ^ r / ℏ) *
            rayDeriv theta r j‖ = t ^ p * Real.exp (-‖ℏ‖⁻¹ * t ^ r) := by
        rw [norm_mul, norm_mul, norm_zpow, hray_norm, hexp_norm, hderiv_norm, mul_one]
      have hexp_ge : c ≤ Real.exp (-‖ℏ‖⁻¹ * t ^ r) := by
        apply Real.exp_le_exp.mpr
        have htr : t ^ r ≤ 1 := pow_le_one₀ ht0.le ht1
        have hinv_nn : 0 ≤ ‖ℏ‖⁻¹ := (inv_pos.mpr hnorm_pos).le
        nlinarith
      have hpow_ge : t⁻¹ ≤ t ^ p := by
        have hp_le : 1 ≤ (-p).toNat := by omega
        have h1 : t ^ (-p).toNat ≤ t ^ (1 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 hp_le
        have h2 : t ^ (-p) ≤ t ^ (1 : ℤ) := by
          rw [← show ((-p).toNat : ℤ) = -p by omega, zpow_natCast, zpow_one]
          simpa using h1
        rw [show p = -(-p) by ring, zpow_neg]
        simpa using inv_anti₀ (zpow_pos ht0 (-p)) h2
      rw [Real.norm_of_nonneg (inv_pos.mpr ht0).le, hnorm_eq]
      have hmul_ge : c * t⁻¹ ≤ t ^ p * Real.exp (-‖ℏ‖⁻¹ * t ^ r) := by
        rw [mul_comm c t⁻¹]
        exact mul_le_mul hpow_ge hexp_ge hc_pos.le (zpow_nonneg ht0.le p)
      calc
        t⁻¹ = c⁻¹ * (c * t⁻¹) := by field_simp [hc_pos.ne']
        _ ≤ c⁻¹ * (t ^ p * Real.exp (-‖ℏ‖⁻¹ * t ^ r)) :=
          mul_le_mul_of_nonneg_left hmul_ge (inv_pos.mpr hc_pos).le
  have hnot : ¬ IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_inv_iff]
    simp
  exact hnot ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int)

end Papers.arxiv_2203_02423
