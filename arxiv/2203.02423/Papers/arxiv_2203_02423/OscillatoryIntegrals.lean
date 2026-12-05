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
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Oscillatory Integrals, Dual Cycles, and Flat Coordinates for Fermat Potentials

This module formalizes the second half of Section 2 and Section 3 of Gross, Kelly, and Tessler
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
   - Vanishing on twisted de Rham coboundaries `dualCycleOscIntegral_twistedDiff_eq_zero` and
     the shift formulas `dualCycleOscIntegral_pow_mul_add` and
     `dualCycleOscIntegral_pow_mul_add_gamma`.
4. **Product cycles, primitive forms, flat coordinates, and the quartic unfolding
   (`Eq. (2.11)–(2.12)`, `Definition 3.1`, `Example 3.3`)**:
   - Product-cycle duality `prodDualCycleOscIntegral_monomial`.
   - Formal power-series oscillatory integral expansion `oscIntegral1DCoeff`, `IsPrimitiveForm1D`,
     and `flatCoord1D`.
   - Verification for the quartic Landau–Ginzburg unfolding `W = x^4 + y_2 x^2 + y_1 x + y_0`
     (`flatCoord1D_quarticPerturbY_*`) and its flat-coordinate form
     `W_t = x^4 + t_2 x^2 + t_1 x + t_0 + t_2^2 / 8` (`flatCoord1D_quarticPerturbT`).
-/

@[expose] public section

namespace Papers.arxiv_2203_02423

open Complex MeasureTheory Set

/-! ### 1. Branch of `arg ℏ` and Ray Oscillatory Integrals -/

/-- A choice of branch `theta : ℝ` for `arg ℏ` with `ℏ ≠ 0`. -/
def IsArgBranch (ℏ : ℂ) (theta : ℝ) : Prop :=
  ℏ ≠ 0 ∧ ℏ = (‖ℏ‖ : ℂ) * Complex.exp (Complex.I * theta)

/-- The fractional power `ℏ ^ ((k + 1) / r)` determined by the argument branch `theta`. -/
noncomputable def rpowBranch (ℏ : ℂ) (theta : ℝ) (r k : ℕ) : ℂ :=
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
noncomputable def rayParam (theta : ℝ) (r : ℕ) (j : ℤ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp (Complex.I * (Real.pi + theta + 2 * Real.pi * j) / r)

/-- Constant tangent direction `exp(i (π + theta + 2π j) / r)` along the ray `Ψ_j`. -/
noncomputable def rayDeriv (theta : ℝ) (r : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi + theta + 2 * Real.pi * j) / r)

/-- Oscillatory monomial integral `∫_{Ψ_j} x^k e^{x^r / ℏ} dx` along the ray `Ψ_j`. -/
noncomputable def rayOscIntegral (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (rayParam theta r j t) ^ k * Complex.exp ((rayParam theta r j t) ^ r / ℏ) * rayDeriv theta r j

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
noncomputable def diffRayOscIntegral (ℏ : ℂ) (theta : ℝ) (r : ℕ) (j : ℤ) (k : ℕ) : ℂ :=
  rayOscIntegral ℏ theta r (j + 1) k - rayOscIntegral ℏ theta r j k

/-- Primitive `r`-th root of unity `ζ = exp(2π i / r)`. -/
noncomputable def fermatZeta (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / r)

/-- Inverse-matrix coefficient `(A⁻¹)_{jm}` defining `Ξ_j^r` as a linear combination of
`Ψ_{m+1} - Ψ_m` (`Eq. (2.8)`). -/
noncomputable def fermatCycleCoeff (ℏ : ℂ) (theta : ℝ) (r j m : ℕ) : ℂ :=
  ((fermatZeta r) ^ (-((m : ℤ) * (j + 1 : ℤ))) - (fermatZeta r) ^ (j + 1)) /
    (Complex.exp (Complex.I * Real.pi * ((j + 1 : ℝ)) / r) * rpowBranch ℏ theta r j *
      Complex.Gamma (((j + 1 : ℝ)) / r) * ((fermatZeta r) ^ (j + 1) - 1))

/-- Oscillatory integral `∫_{Ξ_j^r} x^k e^{x^r / ℏ} dx` along the `j`-th dual cycle `Ξ_j^r`. -/
noncomputable def dualCycleOscIntegral (ℏ : ℂ) (theta : ℝ) (r j k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (r - 1), fermatCycleCoeff ℏ theta r j m * diffRayOscIntegral ℏ theta r m k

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
noncomputable def dualCycleOscIntegralPoly (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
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

/-! ### 4. Product Cycles, Primitive Forms, Flat Coordinates, and the Quartic Example -/

/-- Oscillatory integral along the product cycle `Ξ_μ = Ξ_{μ_0}^{r_0} × ⋯ × Ξ_{μ_{n-1}}^{r_{n-1}}`
(`Eq. (2.11)`). -/
noncomputable def prodDualCycleOscIntegral (n : ℕ) (r : Fin n → ℕ) (ℏ : ℂ) (theta : ℝ)
    (μ μ' : Fin n → ℕ) : ℂ :=
  ∏ i : Fin n, dualCycleOscIntegral ℏ theta (r i) (μ i) (μ' i)

/-- Product-cycle duality pairing `∫_{Ξ_μ} x^{μ'} e^{W_0 / ℏ} Ω = δ_{μ, μ'}` (`Eq. (2.12)`). -/
theorem prodDualCycleOscIntegral_monomial {n : ℕ} {r : Fin n → ℕ}
    (hr : ∀ i, 2 ≤ r i) {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta)
    {μ μ' : Fin n → ℕ} (hμ : ∀ i, μ i < r i - 1) (hμ' : ∀ i, μ' i < r i - 1) :
    prodDualCycleOscIntegral n r ℏ theta μ μ' = if μ = μ' then 1 else 0 := by
  unfold prodDualCycleOscIntegral
  split_ifs with h_eq
  · subst h_eq
    refine Finset.prod_eq_one fun i _ => ?_
    rw [dualCycleOscIntegral_monomial (hr i) hℏ (hμ i) (hμ' i),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h_eq
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [dualCycleOscIntegral_monomial (hr i) hℏ (hμ i) (hμ' i),
      ite_eq_right_iff.mpr (fun h => absurd h hi)]

/-- The formal power series coefficient `φ_{d, j}(y) ∈ ℂ[[y]]` of `ℏ^{-j}` in the oscillatory
integral `∫_{Ξ_d} e^{(x^r + P(x, y)) / ℏ} f(x, y) dx`. -/
noncomputable def oscIntegral1DCoeff {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) : MvPowerSeries D ℂ :=
  fun α =>
    ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
      ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
        if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
          (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
        else 0

lemma oscIntegral1DCoeff_def {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) :
    oscIntegral1DCoeff ℏ theta r d P f j =
      fun α =>
        ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
          ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
            if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
              (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
            else 0 :=
  rfl

lemma oscIntegral1DCoeff_apply {D : Type*} (ℏ : ℂ) (theta : ℝ) (r d : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (j : ℤ) (α : D →₀ ℕ) :
    oscIntegral1DCoeff ℏ theta r d P f j α =
      ∑ m ∈ Finset.range (α.sum (fun _ n => n) + 1),
        ∑ k ∈ Finset.range ((P ^ m * f).natDegree + 1),
          if k % r = d % r ∧ (m : ℤ) - (k / r : ℕ) = j then
            (MvPowerSeries.coeff α ((P ^ m * f).coeff k) / (m.factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta r d k / ℏ ^ (k / r))
          else 0 :=
  rfl

/-- Criterion for `f(x, y) dx` to be a primitive form for the 1-dimensional deformation `x^r + P`
(`Definition 3.1`). -/
def IsPrimitiveForm1D {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) : Prop :=
  (∀ d < r - 1, ∀ j : ℤ, j < 0 → oscIntegral1DCoeff ℏ theta r d P f j = 0) ∧
    (∀ d < r - 1, oscIntegral1DCoeff ℏ theta r d P f 0 = if d = 0 then 1 else 0)

/-- The `d`-th flat coordinate `t_d = φ_{d, 1}(y)` (`Definition 3.1`). -/
noncomputable def flatCoord1D {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (d : ℕ) : MvPowerSeries D ℂ :=
  oscIntegral1DCoeff ℏ theta r d P f 1

lemma flatCoord1D_def {D : Type*} (ℏ : ℂ) (theta : ℝ) (r : ℕ)
    (P f : Polynomial (MvPowerSeries D ℂ)) (d : ℕ) :
    flatCoord1D ℏ theta r P f d = oscIntegral1DCoeff ℏ theta r d P f 1 :=
  rfl

private lemma finsupp_sum_eq_zero_imp_zero {D : Type*} {α : D →₀ ℕ}
    (h : α.sum (fun _ n => n) = 0) : α = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hx
  have hmem : x ∈ α.support := Finsupp.mem_support_iff.mpr hx
  have hle : α x ≤ ∑ y ∈ α.support, α y :=
    Finset.single_le_sum (fun y _ => Nat.zero_le (α y)) hmem
  change ∑ y ∈ α.support, α y = 0 at h
  omega

private lemma quadraticPerturb_coeff_eq_zero_of_gt {D : Type*}
    {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2) (m k : ℕ) (hk : 2 * m < k) :
    (P ^ m * 1).coeff k = 0 := by
  rw [mul_one]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hpow : (P ^ m).natDegree ≤ m * P.natDegree := Polynomial.natDegree_pow_le
  have hmul : m * P.natDegree ≤ m * 2 := Nat.mul_le_mul_left m hdeg
  linarith

private lemma quadraticPerturb_isPrimitiveForm {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2) :
    IsPrimitiveForm1D ℏ theta 4 P 1 := by
  refine ⟨?_, ?_⟩
  · intro d _ j hj
    ext α
    rw [MvPowerSeries.coeff_apply]
    unfold oscIntegral1DCoeff
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hcond
    · rcases hcond with ⟨_, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hdiv : k / 4 ≤ m := Nat.div_le_of_le_mul (by omega)
        have hnonneg : (0 : ℤ) ≤ (m : ℤ) - (k / 4 : ℕ) :=
          Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdiv)
        linarith
    · rfl
  · intro d hd
    ext α
    rw [MvPowerSeries.coeff_apply]
    unfold oscIntegral1DCoeff
    have hterm_zero :
        ∀ m k : ℕ, (m, k) ≠ (0, 0) →
          (if k % 4 = d % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 0 then
            (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta 4 d k / ℏ ^ (k / 4))
          else 0) = 0 := by
      intro m k hne
      split_ifs with hcond
      · rcases hcond with ⟨_, hmj⟩
        by_cases hk : 2 * m < k
        · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
        · exfalso
          apply hne
          have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
          have hmeq : m = k / 4 := by
            have hm_cast : (m : ℤ) = (k / 4 : ℕ) := sub_eq_zero.mp hmj
            exact Int.ofNat.inj hm_cast
          have h4m : 4 * m ≤ k := by
            rw [hmeq]
            exact Nat.mul_div_le k 4
          have hm0 : m = 0 := by linarith
          have hk0 : k = 0 := by linarith
          exact Prod.ext hm0 hk0
      · rfl
    rw [Finset.sum_eq_single 0 (fun m _ hm0 => Finset.sum_eq_zero fun k _ =>
        hterm_zero m k (fun h => hm0 (congrArg Prod.fst h)))
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    rw [Finset.sum_eq_single 0 (fun k _ hk0 =>
        hterm_zero 0 k (fun h => hk0 (congrArg Prod.snd h)))
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    by_cases hd0 : d = 0
    · subst hd0
      have hcond : 0 % 4 = 0 % 4 ∧ ((0 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 0 := ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h),
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp
    · have hcond : ¬ (0 % 4 = d % 4 ∧ ((0 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hd0),
        ite_eq_right_iff.mpr (fun h => absurd h hcond), map_zero]

private lemma quadraticPerturb_sq_coeff_four {D : Type*}
    {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2) :
    (P ^ 2 * 1).coeff 4 = (P.coeff 2) ^ 2 := by
  rw [mul_one, sq, Polynomial.coeff_mul]
  have hmem : (2, 2) ∈ Finset.antidiagonal 4 := Finset.mem_antidiagonal.mpr (by omega)
  rw [Finset.sum_eq_single (2, 2) _ (fun h => absurd hmem h)]
  · ring
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hgt : 2 < a ∨ 2 < b := by
      by_cases ha : 2 < a
      · exact Or.inl ha
      · by_cases hb : 2 < b
        · exact Or.inr hb
        · exfalso
          have ha2 : a ≤ 2 := Nat.not_lt.mp ha
          have hb2 : b ≤ 2 := Nat.not_lt.mp hb
          have hne' : a ≠ 2 ∨ b ≠ 2 :=
            not_and_or.mp (fun ⟨ha_eq, hb_eq⟩ => hne (Prod.ext ha_eq hb_eq))
          dsimp only at hab
          rcases hne' with ha_ne | hb_ne
          · have := Nat.lt_of_le_of_ne ha2 ha_ne; linarith
          · have := Nat.lt_of_le_of_ne hb2 hb_ne; linarith
    rcases hgt with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hb), mul_zero]

private lemma quadraticPerturb_flatCoord_one_or_two {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2)
    (hconst : ∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) {d : ℕ}
    (hd : d = 1 ∨ d = 2) :
    flatCoord1D ℏ theta 4 P 1 d = P.coeff d := by
  ext α
  rw [MvPowerSeries.coeff_apply]
  unfold flatCoord1D oscIntegral1DCoeff
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (1, d) →
        (if k % 4 = d % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 d k / ℏ ^ (k / 4))
        else 0) = 0 := by
    intro m k hne
    split_ifs with hcond
    · rcases hcond with ⟨hmod, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · exfalso
        apply hne
        have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hm1 : m = 1 := by omega
        have hkd : k = d := by omega
        exact Prod.ext hm1 hkd
    · rfl
  by_cases hsum0 : α.sum (fun _ n => n) = 0
  · have hα0 : α = 0 := finsupp_sum_eq_zero_imp_zero hsum0
    subst hα0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hconst d]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mem_range] at hm
    have hm0 : m = 0 := by omega
    exact hterm_zero m k (by simp [hm0])
  · have hm1_mem : 1 ∈ Finset.range (α.sum (fun _ n => n) + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1 (fun m _ hm1 => Finset.sum_eq_zero fun k _ =>
        hterm_zero m k (fun h => hm1 (congrArg Prod.fst h)))
      (fun h => absurd hm1_mem h)]
    by_cases hdeg_d : d ≤ (P ^ 1 * 1).natDegree
    · have hd_mem : d ∈ Finset.range ((P ^ 1 * 1).natDegree + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single d (fun k _ hkd =>
          hterm_zero 1 k (fun h => hkd (congrArg Prod.snd h)))
        (fun h => absurd hd_mem h)]
      have hcond : d % 4 = d % 4 ∧ ((1 : ℕ) : ℤ) - ((d / 4 : ℕ) : ℤ) = 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hd4 : d / 4 = 0 := by omega
      simp [hd4]
    · have hcoeff0 : (P ^ 1 * 1).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hP0 : P.coeff d = 0 := by simpa using hcoeff0
      rw [hP0, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact hterm_zero 1 k (by intro h; have := congrArg Prod.snd h; omega)

private lemma quadraticPerturb_flatCoord_zero {D : Type*} {ℏ : ℂ} {theta : ℝ}
    (hℏ : IsArgBranch ℏ theta) {P : Polynomial (MvPowerSeries D ℂ)} (hdeg : P.natDegree ≤ 2)
    (hconst : ∀ k, MvPowerSeries.constantCoeff (P.coeff k) = 0) :
    flatCoord1D ℏ theta 4 P 1 0 = P.coeff 0 - ((1 / 8 : ℂ) • (P.coeff 2) ^ 2) := by
  ext α
  rw [MvPowerSeries.coeff_apply]
  unfold flatCoord1D oscIntegral1DCoeff
  have hterm_zero :
      ∀ m k : ℕ, (m, k) ≠ (1, 0) → (m, k) ≠ (2, 4) →
        (if k % 4 = 0 % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = 0 := by
    intro m k hne1 hne2
    split_ifs with hcond
    · rcases hcond with ⟨hmod, hmj⟩
      by_cases hk : 2 * m < k
      · rw [quadraticPerturb_coeff_eq_zero_of_gt hdeg m k hk, map_zero, zero_div, zero_mul]
      · exfalso
        have hk_le : k ≤ 2 * m := Nat.not_lt.mp hk
        have hq : k / 4 = 0 ∨ k / 4 = 1 := by omega
        rcases hq with hq0 | hq1
        · apply hne1
          exact Prod.ext (by omega) (by omega)
        · apply hne2
          exact Prod.ext (by omega) (by omega)
    · rfl
  have hval1 :
      (∑ k ∈ Finset.range ((P ^ 1 * 1).natDegree + 1),
        if k % 4 = 0 % 4 ∧ ((1 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ 1 * 1).coeff k) / ((1 : ℕ).factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = MvPowerSeries.coeff α (P.coeff 0) := by
    have h0_mem : 0 ∈ Finset.range ((P ^ 1 * 1).natDegree + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun k _ hk0 =>
        hterm_zero 1 k (fun h => hk0 (congrArg Prod.snd h)) (by intro h; cases h))
      (fun h => absurd h0_mem h)]
    have hcond : 0 % 4 = 0 % 4 ∧ ((1 : ℕ) : ℤ) - ((0 / 4 : ℕ) : ℤ) = 1 := ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp
  have hval2 :
      (∑ k ∈ Finset.range ((P ^ 2 * 1).natDegree + 1),
        if k % 4 = 0 % 4 ∧ ((2 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
          (MvPowerSeries.coeff α ((P ^ 2 * 1).coeff k) / ((2 : ℕ).factorial : ℂ)) *
            (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
        else 0) = -(1 / 8 : ℂ) * MvPowerSeries.coeff α ((P.coeff 2) ^ 2) := by
    by_cases hdeg4 : 4 ≤ (P ^ 2 * 1).natDegree
    · have h4_mem : 4 ∈ Finset.range ((P ^ 2 * 1).natDegree + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 4 (fun k _ hk4 =>
          hterm_zero 2 k (by intro h; cases h) (fun h => hk4 (congrArg Prod.snd h)))
        (fun h => absurd h4_mem h)]
      have hcond : 4 % 4 = 0 % 4 ∧ ((2 : ℕ) : ℤ) - ((4 / 4 : ℕ) : ℤ) = 1 := by decide
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), quadraticPerturb_sq_coeff_four hdeg]
      have h4split : (4 : ℕ) = 1 * 4 + 0 := rfl
      rw [h4split, dualCycleOscIntegral_pow_mul_add (by omega) hℏ 0 1 0,
        dualCycleOscIntegral_monomial (by omega) hℏ (by omega) (by omega),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [Finset.prod_range_one, Nat.cast_zero, zero_add, pow_one, mul_one,
        Nat.factorial_two, Nat.cast_ofNat]
      field_simp [hℏ.1]
      ring
    · have hcoeff0 : (P ^ 2 * 1).coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [quadraticPerturb_sq_coeff_four hdeg] at hcoeff0
      rw [hcoeff0, map_zero, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact hterm_zero 2 k (by intro h; cases h)
        (by intro h; have := congrArg Prod.snd h; omega)
  let N := α.sum (fun _ n => n)
  rcases Nat.lt_trichotomy N 1 with hN0 | hN1 | hN2
  · have hN_eq0 : N = 0 := by omega
    have hα0 : α = 0 := finsupp_sum_eq_zero_imp_zero hN_eq0
    subst hα0
    simp only [map_sub, map_smul, MvPowerSeries.coeff_zero_eq_constantCoeff, hconst 0, map_pow,
      hconst 2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero,
      sub_self]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mem_range] at hm
    have hm0 : m = 0 := by omega
    exact hterm_zero m k (by simp [hm0]) (by simp [hm0])
  · have hrange2 : Finset.range (N + 1) = {0, 1} := by
      rw [hN1]
      decide
    rw [hrange2, Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0_zero :
        (∑ k ∈ Finset.range ((P ^ 0 * 1).natDegree + 1),
          if k % 4 = 0 % 4 ∧ ((0 : ℕ) : ℤ) - (k / 4 : ℕ) = 1 then
            (MvPowerSeries.coeff α ((P ^ 0 * 1).coeff k) / ((0 : ℕ).factorial : ℂ)) *
              (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
          else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => hterm_zero 0 k (by intro h; cases h) (by intro h; cases h)
    rw [h0_zero, zero_add, hval1]
    have hsq0 : MvPowerSeries.coeff α ((P.coeff 2) ^ 2) = 0 := by
      refine MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) ?_ ?_
      · rw [pow_one]
        exact hconst 2
      · change 1 + α.sum (fun _ n => n) ≤ 2
        omega
    rw [map_sub, map_smul, hsq0, smul_eq_mul, mul_zero, sub_zero]
  · have hmem1 : 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hmem2 : 2 ∈ (Finset.range (N + 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hrest :
        (∑ m ∈ ((Finset.range (N + 1)).erase 1).erase 2,
          ∑ k ∈ Finset.range ((P ^ m * 1).natDegree + 1),
            if k % 4 = 0 % 4 ∧ (m : ℤ) - (k / 4 : ℕ) = 1 then
              (MvPowerSeries.coeff α ((P ^ m * 1).coeff k) / (m.factorial : ℂ)) *
                (dualCycleOscIntegral ℏ theta 4 0 k / ℏ ^ (k / 4))
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      exact hterm_zero m k (fun h => hm.2.1 (congrArg Prod.fst h))
        (fun h => hm.1 (congrArg Prod.fst h))
    rw [hrest, add_zero, hval1, hval2, map_sub, map_smul, smul_eq_mul]
    ring

/-- Universal unfolding perturbation `y_2 x^2 + y_1 x + y_0` of the quartic `W_0 = x^4`
(`Example 3.3`). -/
noncomputable def quarticPerturbY : Polynomial (MvPowerSeries (Fin 3) ℂ) :=
  Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
    Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
    Polynomial.C (MvPowerSeries.X 0)

/-- Quartic unfolding rewritten in flat coordinates `t_2 x^2 + t_1 x + t_0 + t_2^2 / 8`
(`Example 3.3`). -/
noncomputable def quarticPerturbT : Polynomial (MvPowerSeries (Fin 3) ℂ) :=
  Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
    Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
    Polynomial.C (MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2))

lemma quarticPerturbT_def :
    quarticPerturbT =
      Polynomial.C (MvPowerSeries.X 2) * Polynomial.X ^ 2 +
        Polynomial.C (MvPowerSeries.X 1) * Polynomial.X +
        Polynomial.C (MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2)) :=
  rfl

private lemma quarticPerturbY_natDegree_le : quarticPerturbY.natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [quarticPerturbY, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp at * <;> omega

private lemma quarticPerturbT_natDegree_le : quarticPerturbT.natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [quarticPerturbT, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp at * <;> omega

private lemma quarticPerturbY_coeff_zero : quarticPerturbY.coeff 0 = MvPowerSeries.X 0 := by
  simp [quarticPerturbY, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma quarticPerturbY_coeff_one : quarticPerturbY.coeff 1 = MvPowerSeries.X 1 := by
  simp [quarticPerturbY, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private lemma quarticPerturbY_coeff_two : quarticPerturbY.coeff 2 = MvPowerSeries.X 2 := by
  simp [quarticPerturbY, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private lemma quarticPerturbY_const (k : ℕ) :
    MvPowerSeries.constantCoeff (quarticPerturbY.coeff k) = 0 := by
  simp only [quarticPerturbY, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp

private lemma quarticPerturbT_coeff_zero :
    quarticPerturbT.coeff 0 = MvPowerSeries.X 0 + ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2) := by
  simp [quarticPerturbT, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma quarticPerturbT_coeff_one : quarticPerturbT.coeff 1 = MvPowerSeries.X 1 := by
  simp [quarticPerturbT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]

private lemma quarticPerturbT_coeff_two : quarticPerturbT.coeff 2 = MvPowerSeries.X 2 := by
  simp [quarticPerturbT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private lemma quarticPerturbT_const (k : ℕ) :
    MvPowerSeries.constantCoeff (quarticPerturbT.coeff k) = 0 := by
  simp only [quarticPerturbT, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp

/-- For the quartic unfolding `W = x^4 + y_2 x^2 + y_1 x + y_0`, the standard volume form `dx`
is already a primitive form (`Example 3.3`). -/
theorem quarticPerturbY_isPrimitiveForm {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta 4 quarticPerturbY 1 :=
  quadraticPerturb_isPrimitiveForm hℏ quarticPerturbY_natDegree_le

/-- Zeroth flat coordinate `t_0 = y_0 - y_2^2 / 8` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_zero {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 0 =
      MvPowerSeries.X 0 - ((1 / 8 : ℂ) • (MvPowerSeries.X 2) ^ 2) := by
  rw [quadraticPerturb_flatCoord_zero hℏ quarticPerturbY_natDegree_le quarticPerturbY_const,
    quarticPerturbY_coeff_zero, quarticPerturbY_coeff_two]

/-- First flat coordinate `t_1 = y_1` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_one {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 1 = MvPowerSeries.X 1 := by
  rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbY_natDegree_le quarticPerturbY_const
    (Or.inl rfl), quarticPerturbY_coeff_one]

/-- Second flat coordinate `t_2 = y_2` for the quartic unfolding (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbY_two {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    flatCoord1D ℏ theta 4 quarticPerturbY 1 2 = MvPowerSeries.X 2 := by
  rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbY_natDegree_le quarticPerturbY_const
    (Or.inr rfl), quarticPerturbY_coeff_two]

/-- In flat coordinates `W_t = x^4 + t_2 x^2 + t_1 x + t_0 + t_2^2 / 8`, `dx` remains a
primitive form (`Example 3.3`). -/
theorem quarticPerturbT_isPrimitiveForm {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta) :
    IsPrimitiveForm1D ℏ theta 4 quarticPerturbT 1 :=
  quadraticPerturb_isPrimitiveForm hℏ quarticPerturbT_natDegree_le

/-- Flat-coordinate expansion `∫_{Ξ_d} e^{W_t / ℏ} dx = δ_{0, d} + t_d ℏ^{-1} + O(ℏ^{-2})`
for all `d ∈ {0, 1, 2}` (`Example 3.3`). -/
theorem flatCoord1D_quarticPerturbT {ℏ : ℂ} {theta : ℝ} (hℏ : IsArgBranch ℏ theta)
    (d : ℕ) (hd : d < 3) :
    flatCoord1D ℏ theta 4 quarticPerturbT 1 d = MvPowerSeries.X ⟨d, hd⟩ := by
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · rw [quadraticPerturb_flatCoord_zero hℏ quarticPerturbT_natDegree_le quarticPerturbT_const,
      quarticPerturbT_coeff_zero, quarticPerturbT_coeff_two]
    abel
  · rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbT_natDegree_le quarticPerturbT_const
      (Or.inl rfl), quarticPerturbT_coeff_one]
    rfl
  · rw [quadraticPerturb_flatCoord_one_or_two hℏ quarticPerturbT_natDegree_le quarticPerturbT_const
      (Or.inr rfl), quarticPerturbT_coeff_two]
    rfl

end Papers.arxiv_2203_02423
