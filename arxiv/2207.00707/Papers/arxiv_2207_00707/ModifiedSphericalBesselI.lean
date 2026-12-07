module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v4),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedSphericalBessel
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2207_00707.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modified Spherical Bessel Functions of the First Kind and Their Real Inverses

Formalization of Section 4 (, lines 986–1156) of `arXiv:2207.00707v4`,
defining `modifiedSphericalBesselI n x` as the real part of `Complex.sphericalBesselI n (x : ℂ)`:

1. **Power-series bridge, values at `0`, and Table 5 closed forms**: `modifiedSphericalBesselI`,
   `ofReal_modifiedSphericalBesselI`, `hasSum_modifiedSphericalBesselI`,
   `modifiedSphericalBesselI_eq_tsum`, values at `0`, low-order closed forms for `n = 0, 1, 2, 3`
   (both for `x ≠ 0` and piecewise on all of `ℝ`), and the three-term recurrence (Eq. 13).
2. **Differentiability and Rayleigh-type formula**: complex-to-real differentiation on `ℝ`,
   lowering and zero-order derivative identities, and the Rayleigh formula supplemented at `x = 0`.
3. **Strict Laurent sinh-cosh expansions**: recursive construction of `(iLaurentSinhPoly n,
   iLaurentCoshPoly n)` in `LaurentPolynomial ℤ` with `IsStrictLaurentPoly`, the Table 5
   piecewise left-hand side `iTableLHS`, and exact real expansion for all `x : ℝ`.
4. **Parity, monotonicity, branch structure, and solution counts**: even/odd symmetry, strict
   monotonicity on `[0, ∞)`, `Tendsto ... atTop atTop`, active branch intervals, and exact
   solution-count classification for `i_n(x) = c₀`.
5. **Proposition 3 (`eq:inOfxeqc0`), Figure 10 example, `Real.arsinh x / x = c₀`, and Hyperbolic
   Kepler near miss**: branch-inverse solution formulas (Eqs. 14–15) on all of `ℝ`, unique root
   of `i_1(x) = π` in `(3.409, 3.410)`, reduction of `Real.arsinh x / x = c₀` on both positive
   and negative branches to `i_0`, and uniqueness of `H = 0` for `0 = e * Real.sinh H - H` when
   `e > 1` (Section 4.1, Eq. 16).
-/

public section

noncomputable section

open Filter Set
open scoped LaurentPolynomial Nat Topology

namespace Papers.arxiv_2207_00707

/-! ### Power-series bridge, values at zero, and Table 5 closed forms -/

/-- The `k`-th power-series summand `x^(n + 2*k) / (2^k * k! * (2*(n + k) + 1)!!)` of `i_n(x)`. -/
def modifiedSphericalBesselITerm (n k : ℕ) (x : ℝ) : ℝ :=
  x ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ)

/-- Definitional unfolding of `modifiedSphericalBesselITerm`. -/
theorem modifiedSphericalBesselITerm_def (n k : ℕ) (x : ℝ) :
    modifiedSphericalBesselITerm n k x =
      x ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  unfold modifiedSphericalBesselITerm
  rfl

/-- Embedding `modifiedSphericalBesselITerm n k x` into `ℂ` recovers
`Complex.sphericalBesselITerm n k (x : ℂ)`. -/
theorem ofReal_modifiedSphericalBesselITerm (n k : ℕ) (x : ℝ) :
    (modifiedSphericalBesselITerm n k x : ℂ) = Complex.sphericalBesselITerm n k (x : ℂ) := by
  simp [modifiedSphericalBesselITerm_def, Complex.sphericalBesselITerm_def]

/-- Evaluation of `modifiedSphericalBesselITerm` at index `k = 0`. -/
@[simp]
theorem modifiedSphericalBesselITerm_zero_right (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselITerm n 0 x = x ^ n / ((2 * n + 1)‼ : ℝ) := by
  simp [modifiedSphericalBesselITerm]

/-- Evaluation of `modifiedSphericalBesselITerm` at `k + 1` and `x = 0`. -/
@[simp]
theorem modifiedSphericalBesselITerm_succ_zero_arg (n k : ℕ) :
    modifiedSphericalBesselITerm n (k + 1) 0 = 0 := by
  simp [modifiedSphericalBesselITerm, zero_pow (by omega : n + 2 * (k + 1) ≠ 0)]

/-- The modified spherical Bessel function of the first kind `i_n(x)`, defined on `ℝ` as the
real part of `Complex.sphericalBesselI n (x : ℂ)`. -/
def modifiedSphericalBesselI (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.sphericalBesselI n (x : ℂ)).re

/-- Definitional unfolding of `modifiedSphericalBesselI`. -/
theorem modifiedSphericalBesselI_def (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselI n x = (Complex.sphericalBesselI n (x : ℂ)).re := by
  unfold modifiedSphericalBesselI
  rfl

private lemma hasSum_ofReal_modifiedSphericalBesselITerm (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (modifiedSphericalBesselITerm n k x : ℂ))
      (Complex.sphericalBesselI n (x : ℂ)) :=
  (Complex.hasSum_sphericalBesselI n (x : ℂ)).congr_fun fun k ↦
    ofReal_modifiedSphericalBesselITerm n k x

/-- `HasSum` witness for `modifiedSphericalBesselI n x` derived from
`Complex.hasSum_sphericalBesselI`. -/
theorem hasSum_modifiedSphericalBesselI (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ modifiedSphericalBesselITerm n k x) (modifiedSphericalBesselI n x) :=
  Complex.hasSum_re (hasSum_ofReal_modifiedSphericalBesselITerm n x)

/-- Summability of the power-series terms of `modifiedSphericalBesselI n x`. -/
theorem summable_modifiedSphericalBesselITerm (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ modifiedSphericalBesselITerm n k x :=
  (hasSum_modifiedSphericalBesselI n x).summable

/-- Absolute summability of the power-series terms of `modifiedSphericalBesselI n x`. -/
theorem summable_norm_modifiedSphericalBesselITerm (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖modifiedSphericalBesselITerm n k x‖ :=
  (summable_modifiedSphericalBesselITerm n x).norm

/-- Power-series representation
`modifiedSphericalBesselI n x = ∑' k, modifiedSphericalBesselITerm n k x`. -/
theorem modifiedSphericalBesselI_eq_tsum (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselI n x = ∑' k : ℕ, modifiedSphericalBesselITerm n k x :=
  (hasSum_modifiedSphericalBesselI n x).tsum_eq.symm

/-- Embedding `modifiedSphericalBesselI n x` into `ℂ` recovers
`Complex.sphericalBesselI n (x : ℂ)`. -/
theorem ofReal_modifiedSphericalBesselI (n : ℕ) (x : ℝ) :
    (modifiedSphericalBesselI n x : ℂ) = Complex.sphericalBesselI n (x : ℂ) := by
  have him : (Complex.sphericalBesselI n (x : ℂ)).im = 0 :=
    (Complex.hasSum_im (hasSum_ofReal_modifiedSphericalBesselITerm n x)).unique hasSum_zero
  exact Complex.ext rfl him.symm

/-- Value at the origin for order `0`: `i_0(0) = 1`. -/
@[simp]
theorem modifiedSphericalBesselI_zero_arg : modifiedSphericalBesselI 0 0 = 1 := by
  simp [modifiedSphericalBesselI]

/-- Value at the origin for positive order `n + 1`: `i_{n+1}(0) = 0`. -/
@[simp]
theorem modifiedSphericalBesselI_succ_zero_arg (n : ℕ) :
    modifiedSphericalBesselI (n + 1) 0 = 0 := by
  simp [modifiedSphericalBesselI]

/-- Table 5 closed form for `n = 0`: `i_0(x) = sinh x / x` for `x ≠ 0`. -/
theorem modifiedSphericalBesselI_zero_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI 0 x = Real.sinh x / x := by
  apply Complex.ofReal_injective
  rw [ofReal_modifiedSphericalBesselI,
    Complex.sphericalBesselI_zero_eq (Complex.ofReal_ne_zero.mpr hx)]
  simp

/-- Global identity `x * i_0(x) = sinh x` valid for all `x : ℝ`. -/
theorem mul_modifiedSphericalBesselI_zero_eq_sinh (x : ℝ) :
    x * modifiedSphericalBesselI 0 x = Real.sinh x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [modifiedSphericalBesselI_zero_eq hx, mul_div_cancel₀ _ hx]

/-- Table 5 closed form for `n = 1`: `i_1(x) = -sinh x / x^2 + cosh x / x` for `x ≠ 0`. -/
theorem modifiedSphericalBesselI_one_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI 1 x = -Real.sinh x / x ^ 2 + Real.cosh x / x := by
  apply Complex.ofReal_injective
  rw [ofReal_modifiedSphericalBesselI,
    Complex.sphericalBesselI_one_eq (Complex.ofReal_ne_zero.mpr hx)]
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sinh,
    Complex.ofReal_pow, Complex.ofReal_cosh]
  ring

/-- Global identity `x^2 * i_1(x) = x * cosh x - sinh x` valid for all `x : ℝ`. -/
theorem sq_mul_modifiedSphericalBesselI_one_eq (x : ℝ) :
    x ^ 2 * modifiedSphericalBesselI 1 x = x * Real.cosh x - Real.sinh x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [modifiedSphericalBesselI_one_eq hx]
    field_simp [hx]
    ring

/-! ### Three-term recurrence Eq. (13) and Table 5 closed forms -/

/-- Global polynomial-form three-term recurrence
`x * i_{n+2}(x) = x * i_n(x) - (2*n + 3) * i_{n+1}(x)` valid for all `x : ℝ`. -/
theorem mul_modifiedSphericalBesselI_add_two (n : ℕ) (x : ℝ) :
    x * modifiedSphericalBesselI (n + 2) x =
      x * modifiedSphericalBesselI n x -
        (2 * (n : ℝ) + 3) * modifiedSphericalBesselI (n + 1) x := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_modifiedSphericalBesselI]
  exact Complex.mul_sphericalBesselI_add_two n (x : ℂ)

/-- Three-term contiguous recurrence (Eq. 13) for `x ≠ 0`:
`i_{n+2}(x) = i_n(x) - ((2*n + 3) / x) * i_{n+1}(x)`. -/
theorem modifiedSphericalBesselI_add_two (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI (n + 2) x =
      modifiedSphericalBesselI n x - (2 * (n : ℝ) + 3) / x * modifiedSphericalBesselI (n +
        1) x := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_modifiedSphericalBesselI]
  exact Complex.sphericalBesselI_add_two n (Complex.ofReal_ne_zero.mpr hx)

/-- Table 5 closed form for `n = 2`:
`i_2(x) = (3 / x^3 + 1 / x) * sinh x - (3 / x^2) * cosh x` for `x ≠ 0`. -/
theorem modifiedSphericalBesselI_two_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI 2 x =
      (3 / x ^ 3 + 1 / x) * Real.sinh x - (3 / x ^ 2) * Real.cosh x := by
  rw [modifiedSphericalBesselI_add_two 0 hx, modifiedSphericalBesselI_zero_eq hx,
    modifiedSphericalBesselI_one_eq hx]
  push_cast; field_simp [hx]; ring

/-- Closed form for `n = 3`:
`i_3(x) = (-15 / x^4 - 6 / x^2) * sinh x + (15 / x^3 + 1 / x) * cosh x` for `x ≠ 0`
(correcting the sign `-15 / x^3` printed in Table 5 of the source). -/
theorem modifiedSphericalBesselI_three_eq {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI 3 x =
      (-15 / x ^ 4 - 6 / x ^ 2) * Real.sinh x + (15 / x ^ 3 + 1 / x) * Real.cosh x := by
  rw [modifiedSphericalBesselI_add_two 1 hx, modifiedSphericalBesselI_one_eq hx,
    modifiedSphericalBesselI_two_eq hx]
  push_cast; field_simp [hx]; ring

/-- Piecewise closed form for `i_0(x)` on all of `ℝ` (Table 5, row `n = 0`). -/
theorem modifiedSphericalBesselI_zero_piecewise (x : ℝ) :
    modifiedSphericalBesselI 0 x = if x = 0 then 1 else Real.sinh x / x := by
  split_ifs with hx
  · subst hx; exact modifiedSphericalBesselI_zero_arg
  · exact modifiedSphericalBesselI_zero_eq hx

/-- Piecewise closed form for `i_1(x)` on all of `ℝ` (Table 5, row `n = 1`). -/
theorem modifiedSphericalBesselI_one_piecewise (x : ℝ) :
    modifiedSphericalBesselI 1 x =
      if x = 0 then 0 else -Real.sinh x / x ^ 2 + Real.cosh x / x := by
  split_ifs with hx
  · subst hx; exact modifiedSphericalBesselI_succ_zero_arg 0
  · exact modifiedSphericalBesselI_one_eq hx

/-- Piecewise closed form for `i_2(x)` on all of `ℝ` (Table 5, row `n = 2`). -/
theorem modifiedSphericalBesselI_two_piecewise (x : ℝ) :
    modifiedSphericalBesselI 2 x =
      if x = 0 then 0 else (3 / x ^ 3 + 1 / x) * Real.sinh x - (3 / x ^ 2) * Real.cosh x := by
  split_ifs with hx
  · subst hx; exact modifiedSphericalBesselI_succ_zero_arg 1
  · exact modifiedSphericalBesselI_two_eq hx

/-- Piecewise closed form for `i_3(x)` on all of `ℝ` (Table 5, row `n = 3`, with repaired sign
`+15 / x^3`). -/
theorem modifiedSphericalBesselI_three_piecewise (x : ℝ) :
    modifiedSphericalBesselI 3 x =
      if x = 0 then 0
      else (-15 / x ^ 4 - 6 / x ^ 2) * Real.sinh x + (15 / x ^ 3 + 1 / x) * Real.cosh x := by
  split_ifs with hx
  · subst hx; exact modifiedSphericalBesselI_succ_zero_arg 2
  · exact modifiedSphericalBesselI_three_eq hx

/-! ### Derivatives on `ℝ` and Rayleigh-type differential formula -/

private lemma hasDerivAt_complex_sphericalBesselI_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (Complex.sphericalBesselI n)
      ((n : ℂ) / z * Complex.sphericalBesselI n z + Complex.sphericalBesselI (n + 1) z) z := by
  have hIz : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hJ := (Complex.hasDerivAt_sphericalBesselJ n hIz).comp z
    ((hasDerivAt_id' z).const_mul Complex.I)
  have hI : HasDerivAt (fun w : ℂ ↦ (-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * w))
      ((-Complex.I) ^ n * (((n : ℂ) / (Complex.I * z) *
        Complex.sphericalBesselJ n (Complex.I * z) -
        Complex.sphericalBesselJ (n + 1) (Complex.I * z)) * (Complex.I * 1))) z :=
    hJ.const_mul ((-Complex.I) ^ n)
  rw [show (fun w : ℂ ↦ (-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * w)) =
      Complex.sphericalBesselI n from
        funext fun w ↦ (Complex.sphericalBesselI_eq_mul_sphericalBesselJ n w).symm]
    at hI
  refine hI.congr_deriv ?_
  rw [Complex.sphericalBesselI_eq_mul_sphericalBesselJ n z,
    Complex.sphericalBesselI_eq_mul_sphericalBesselJ (n + 1) z, pow_succ (-Complex.I) n]
  have hnegI_I : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_sq
  have h1 : (-Complex.I) ^ n * ((n : ℂ) / (Complex.I * z) *
      Complex.sphericalBesselJ n (Complex.I * z) * (Complex.I * 1)) =
      (n : ℂ) / z * ((-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * z)) := by
    field_simp [hz, Complex.I_ne_zero]
  have h2 : (-Complex.I) ^ n * (Complex.sphericalBesselJ (n + 1) (Complex.I * z) *
      (Complex.I * 1)) =
      -((-Complex.I) ^ n * -Complex.I * Complex.sphericalBesselJ (n + 1) (Complex.I * z)) := by
    ring
  calc (-Complex.I) ^ n * (((n : ℂ) / (Complex.I * z) *
        Complex.sphericalBesselJ n (Complex.I * z) -
        Complex.sphericalBesselJ (n + 1) (Complex.I * z)) * (Complex.I * 1))
      = (-Complex.I) ^ n * ((n : ℂ) / (Complex.I * z) *
          Complex.sphericalBesselJ n (Complex.I * z) * (Complex.I * 1)) -
        (-Complex.I) ^ n * (Complex.sphericalBesselJ (n + 1) (Complex.I * z) *
          (Complex.I * 1)) := by ring
    _ = (n : ℂ) / z * ((-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * z)) +
        (-Complex.I) ^ n * -Complex.I * Complex.sphericalBesselJ (n + 1) (Complex.I * z) := by
          rw [h1, h2]; ring

/-- Derivative of `modifiedSphericalBesselI n` at the origin: `i_1'(0) = 1 / 3` and `i_n'(0) = 0`
for `n ≠ 1`. -/
theorem hasDerivAt_modifiedSphericalBesselI_zero_arg (n : ℕ) :
    HasDerivAt (modifiedSphericalBesselI n) (if n = 1 then (3 : ℝ)⁻¹ else 0) 0 := by
  have hJ0 : HasDerivAt (Complex.sphericalBesselJ n)
      (if n = 1 then (3 : ℂ)⁻¹ else 0) (Complex.I * 0) := by
    simpa [mul_zero] using Complex.hasDerivAt_sphericalBesselJ_zero n
  have hJ := hJ0.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul Complex.I)
  have hI : HasDerivAt (fun w : ℂ ↦ (-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * w))
      ((-Complex.I) ^ n * ((if n = 1 then (3 : ℂ)⁻¹ else 0) * (Complex.I * 1))) 0 :=
    hJ.const_mul ((-Complex.I) ^ n)
  rw [show (fun w : ℂ ↦ (-Complex.I) ^ n * Complex.sphericalBesselJ n (Complex.I * w)) =
      Complex.sphericalBesselI n from
        funext fun w ↦ (Complex.sphericalBesselI_eq_mul_sphericalBesselJ n w).symm]
    at hI
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hI.comp_ofReal)
  refine hreal.congr_deriv ?_
  split_ifs with hn1
  · subst hn1
    simp
  · simp

/-- Every `modifiedSphericalBesselI n` is differentiable everywhere on `ℝ`. -/
theorem differentiable_modifiedSphericalBesselI (n : ℕ) :
    Differentiable ℝ (modifiedSphericalBesselI n) :=
  Complex.reCLM.differentiable.comp
    (((Complex.differentiable_sphericalBesselI n).restrictScalars ℝ).comp
      Complex.ofRealCLM.differentiable)

/-- Every `modifiedSphericalBesselI n` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_modifiedSphericalBesselI (n : ℕ) :
    Continuous (modifiedSphericalBesselI n) :=
  (differentiable_modifiedSphericalBesselI n).continuous

/-- Lowering derivative identity `i_n'(x) = (n / x) * i_n(x) + i_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_modifiedSphericalBesselI (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (modifiedSphericalBesselI n)
      ((n : ℝ) / x * modifiedSphericalBesselI n x + modifiedSphericalBesselI (n + 1) x) x := by
  have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hc := (hasDerivAt_complex_sphericalBesselI_of_ne_zero n hz).comp_ofReal
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  refine hr.congr_deriv ?_
  have hcast :
      (((n : ℝ) / x * modifiedSphericalBesselI n x + modifiedSphericalBesselI (n + 1) x : ℝ) : ℂ) =
      (n : ℂ) / (x : ℂ) * Complex.sphericalBesselI n (x : ℂ) +
        Complex.sphericalBesselI (n + 1) (x : ℂ) := by
    push_cast
    simp only [ofReal_modifiedSphericalBesselI]
  rw [← hcast, Complex.reCLM_apply, Complex.ofReal_re]

/-- `deriv` form of `hasDerivAt_modifiedSphericalBesselI`. -/
theorem deriv_modifiedSphericalBesselI (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (modifiedSphericalBesselI n) x =
      (n : ℝ) / x * modifiedSphericalBesselI n x + modifiedSphericalBesselI (n + 1) x :=
  (hasDerivAt_modifiedSphericalBesselI n hx).deriv

/-- Global derivative identity `i_0'(x) = i_1(x)` valid for all `x : ℝ`. -/
theorem hasDerivAt_modifiedSphericalBesselI_zero (x : ℝ) :
    HasDerivAt (modifiedSphericalBesselI 0) (modifiedSphericalBesselI 1 x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hasDerivAt_modifiedSphericalBesselI_zero_arg 0
  · simpa using hasDerivAt_modifiedSphericalBesselI 0 hx

/-- `deriv` form of `hasDerivAt_modifiedSphericalBesselI_zero`. -/
theorem deriv_modifiedSphericalBesselI_zero (x : ℝ) :
    deriv (modifiedSphericalBesselI 0) x = modifiedSphericalBesselI 1 x :=
  (hasDerivAt_modifiedSphericalBesselI_zero x).deriv

/-- Induction step for the Rayleigh-type formula: for `x ≠ 0`,
`(x⁻¹ * d/dx)^n (sinh x / x) = x^(-n) * i_n(x)`. -/
theorem sphericalDerivOp_sinh_div_eq :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      sphericalDerivOp n (fun t ↦ Real.sinh t / t) x =
        x ^ (-(n : ℤ)) * modifiedSphericalBesselI n x
  | 0, x, hx => by
      simp [sphericalDerivOp_zero, modifiedSphericalBesselI_zero_eq hx]
  | n + 1, x, hx => by
      have hev : sphericalDerivOp n (fun t ↦ Real.sinh t / t) =ᶠ[𝓝 x]
          fun t ↦ t ^ (-(n : ℤ)) * modifiedSphericalBesselI n t := by
        filter_upwards [isOpen_ne.mem_nhds hx] with t ht
        exact sphericalDerivOp_sinh_div_eq n ht
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℤ)))
          (-(n : ℝ) * x ^ (-(n : ℤ) - 1)) x :=
        (hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)).congr_deriv (by push_cast; ring)
      have hprod := hpow.mul (hasDerivAt_modifiedSphericalBesselI n hx)
      change HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℤ)) * modifiedSphericalBesselI n t) _ x at hprod
      rw [sphericalDerivOp_succ, hev.deriv_eq, hprod.deriv]
      have h1 : x ^ (-(n : ℤ) - 1) = x ^ (-(n : ℤ)) * x⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ hx, zpow_neg_one]
      have h2 : x ^ (-((n + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(n : ℤ)) := by
        rw [show (-((n + 1 : ℕ) : ℤ)) = -1 + -(n : ℤ) by push_cast; ring,
          zpow_add₀ hx, zpow_neg_one]
      rw [h1, h2]
      field_simp [hx]
      ring

/-- Rayleigh-type formula (lines 998–1004) for `x ≠ 0`:
`i_n(x) = x^n * (x⁻¹ * d/dx)^n (sinh x / x)`. -/
theorem modifiedSphericalBesselI_eq_pow_mul_sphericalDerivOp (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI n x = x ^ n * sphericalDerivOp n (fun t ↦ Real.sinh t / t) x := by
  rw [sphericalDerivOp_sinh_div_eq n hx, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hx]
  simp

/-- Supplemented Rayleigh-type formula (lines 998–1004) valid for all `x : ℝ`. -/
theorem modifiedSphericalBesselI_eq_rayleigh_piecewise (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselI n x =
      if x = 0 then (if n = 0 then 1 else 0)
      else x ^ n * sphericalDerivOp n (fun t ↦ Real.sinh t / t) x := by
  split_ifs with hx hn
  · subst hx hn; exact modifiedSphericalBesselI_zero_arg
  · subst hx; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact modifiedSphericalBesselI_succ_zero_arg m
  · exact modifiedSphericalBesselI_eq_pow_mul_sphericalDerivOp n hx

/-! ### Strict Laurent sinh-cosh polynomial expansions and Table 5 LHS -/

/-- Recursive pair `(p_n, q_n)` of strict integer Laurent polynomials such that
`i_n(x) = p_n(x) * sinh x + q_n(x) * cosh x` for `x ≠ 0`. -/
def iLaurentPair : ℕ → LaurentPolynomial ℤ × LaurentPolynomial ℤ
  | 0 => (LaurentPolynomial.T (-1), 0)
  | 1 => (-LaurentPolynomial.T (-2), LaurentPolynomial.T (-1))
  | n + 2 =>
      let prev0 := iLaurentPair n
      let prev1 := iLaurentPair (n + 1)
      let c := LaurentPolynomial.C (2 * (n : ℤ) + 3)
      (prev0.1 - c * (LaurentPolynomial.T (-1) * prev1.1),
       prev0.2 - c * (LaurentPolynomial.T (-1) * prev1.2))

/-- The strict integer Laurent polynomial multiplying `sinh x` in the expansion of `i_n(x)`. -/
def iLaurentSinhPoly (n : ℕ) : LaurentPolynomial ℤ :=
  (iLaurentPair n).1

/-- The strict integer Laurent polynomial multiplying `cosh x` in the expansion of `i_n(x)`. -/
def iLaurentCoshPoly (n : ℕ) : LaurentPolynomial ℤ :=
  (iLaurentPair n).2

/-- Base case `n = 0` for `iLaurentSinhPoly`. -/
@[simp]
theorem iLaurentSinhPoly_zero : iLaurentSinhPoly 0 = LaurentPolynomial.T (-1) := by
  unfold iLaurentSinhPoly iLaurentPair
  rfl

/-- Base case `n = 1` for `iLaurentSinhPoly`. -/
@[simp]
theorem iLaurentSinhPoly_one : iLaurentSinhPoly 1 = -LaurentPolynomial.T (-2) := by
  unfold iLaurentSinhPoly iLaurentPair
  rfl

/-- Recurrence step `n + 2` for `iLaurentSinhPoly`. -/
theorem iLaurentSinhPoly_add_two (n : ℕ) :
    iLaurentSinhPoly (n + 2) =
      iLaurentSinhPoly n -
        LaurentPolynomial.C (2 * (n : ℤ) + 3) *
          (LaurentPolynomial.T (-1) * iLaurentSinhPoly (n + 1)) := by
  unfold iLaurentSinhPoly iLaurentPair
  rcases n with _ | _ | k <;> rfl

/-- Base case `n = 0` for `iLaurentCoshPoly`. -/
@[simp]
theorem iLaurentCoshPoly_zero : iLaurentCoshPoly 0 = 0 := by
  unfold iLaurentCoshPoly iLaurentPair
  rfl

/-- Base case `n = 1` for `iLaurentCoshPoly`. -/
@[simp]
theorem iLaurentCoshPoly_one : iLaurentCoshPoly 1 = LaurentPolynomial.T (-1) := by
  unfold iLaurentCoshPoly iLaurentPair
  rfl

/-- Recurrence step `n + 2` for `iLaurentCoshPoly`. -/
theorem iLaurentCoshPoly_add_two (n : ℕ) :
    iLaurentCoshPoly (n + 2) =
      iLaurentCoshPoly n -
        LaurentPolynomial.C (2 * (n : ℤ) + 3) *
          (LaurentPolynomial.T (-1) * iLaurentCoshPoly (n + 1)) := by
  unfold iLaurentCoshPoly iLaurentPair
  rcases n with _ | _ | k <;> rfl

private lemma isStrictLaurentPoly_iLaurentPair :
    ∀ n : ℕ, IsStrictLaurentPoly (iLaurentPair n).1 ∧ IsStrictLaurentPoly (iLaurentPair n).2
  | 0 => ⟨isStrictLaurentPoly_T_neg_succ 0, isStrictLaurentPoly_zero⟩
  | 1 => ⟨isStrictLaurentPoly_neg (isStrictLaurentPoly_T_neg_succ 1),
      isStrictLaurentPoly_T_neg_succ 0⟩
  | n + 2 => by
      obtain ⟨hp0, hq0⟩ := isStrictLaurentPoly_iLaurentPair n
      obtain ⟨hp1, hq1⟩ := isStrictLaurentPoly_iLaurentPair (n + 1)
      refine ⟨isStrictLaurentPoly_sub hp0
          (isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_one_mul hp1)),
        isStrictLaurentPoly_sub hq0
          (isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_one_mul hq1))⟩

/-- Every `iLaurentSinhPoly n` is a strict univariate integer Laurent polynomial. -/
theorem isStrictLaurentPoly_iLaurentSinhPoly (n : ℕ) :
    IsStrictLaurentPoly (iLaurentSinhPoly n) :=
  (isStrictLaurentPoly_iLaurentPair n).1

/-- Every `iLaurentCoshPoly n` is a strict univariate integer Laurent polynomial. -/
theorem isStrictLaurentPoly_iLaurentCoshPoly (n : ℕ) :
    IsStrictLaurentPoly (iLaurentCoshPoly n) :=
  (isStrictLaurentPoly_iLaurentPair n).2

/-- Exact strict Laurent sinh-cosh expansion of `i_n(x)` for `x ≠ 0`:
`i_n(x) = evalLaurentReal (iLaurentSinhPoly n) x * sinh x +
evalLaurentReal (iLaurentCoshPoly n) x * cosh x`. -/
theorem modifiedSphericalBesselI_eq_evalLaurentReal :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      modifiedSphericalBesselI n x =
        evalLaurentReal (iLaurentSinhPoly n) x * Real.sinh x +
          evalLaurentReal (iLaurentCoshPoly n) x * Real.cosh x
  | 0, x, hx => by
      rw [modifiedSphericalBesselI_zero_eq hx, iLaurentSinhPoly_zero, iLaurentCoshPoly_zero,
        evalLaurentReal_T, evalLaurentReal_zero, zpow_neg_one, zero_mul, add_zero, div_eq_mul_inv,
        mul_comm]
  | 1, x, hx => by
      rw [modifiedSphericalBesselI_one_eq hx, iLaurentSinhPoly_one, iLaurentCoshPoly_one,
        evalLaurentReal_neg, evalLaurentReal_T, evalLaurentReal_T,
        show (-2 : ℤ) = -((1 + 1 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_neg_one]
      ring
  | n + 2, x, hx => by
      rw [modifiedSphericalBesselI_add_two n hx,
        modifiedSphericalBesselI_eq_evalLaurentReal n hx,
        modifiedSphericalBesselI_eq_evalLaurentReal (n + 1) hx,
        iLaurentSinhPoly_add_two, iLaurentCoshPoly_add_two,
        evalLaurentReal_sub, evalLaurentReal_sub,
        evalLaurentReal_C_mul, evalLaurentReal_C_mul,
        evalLaurentReal_T_neg_one_mul _ hx, evalLaurentReal_T_neg_one_mul _ hx]
      push_cast
      ring

/-- The piecewise expression in the middle column of Table 5
(`Table:SphericalBesselinToSinhCoshLaurent`), extended to all `n : ℕ` via `iLaurentSinhPoly n` and
`iLaurentCoshPoly n` and supplemented at `x = 0` by `1` for `n = 0` and `0` for `n > 0`. -/
def iTableLHS (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then (if n = 0 then 1 else 0)
  else evalLaurentReal (iLaurentSinhPoly n) x * Real.sinh x +
    evalLaurentReal (iLaurentCoshPoly n) x * Real.cosh x

/-- Definitional unfolding of `iTableLHS`. -/
theorem iTableLHS_def (n : ℕ) (x : ℝ) :
    iTableLHS n x =
      if x = 0 then (if n = 0 then 1 else 0)
      else evalLaurentReal (iLaurentSinhPoly n) x * Real.sinh x +
        evalLaurentReal (iLaurentCoshPoly n) x * Real.cosh x := by
  unfold iTableLHS
  rfl

/-- Evaluation of `iTableLHS` at `x = 0`. -/
@[simp]
theorem iTableLHS_zero_arg (n : ℕ) : iTableLHS n 0 = if n = 0 then 1 else 0 := by
  simp [iTableLHS]

/-- Evaluation of `iTableLHS` at `x ≠ 0`. -/
theorem iTableLHS_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iTableLHS n x =
      evalLaurentReal (iLaurentSinhPoly n) x * Real.sinh x +
        evalLaurentReal (iLaurentCoshPoly n) x * Real.cosh x := by
  simp [iTableLHS, hx]

/-- Global agreement `i_n(x) = iTableLHS n x` for all `n : ℕ` and all `x : ℝ`. -/
theorem modifiedSphericalBesselI_eq_iTableLHS (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselI n x = iTableLHS n x := by
  unfold iTableLHS
  split_ifs with hx hn
  · subst hx hn; exact modifiedSphericalBesselI_zero_arg
  · subst hx; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact modifiedSphericalBesselI_succ_zero_arg m
  · exact modifiedSphericalBesselI_eq_evalLaurentReal n hx

/-! ### Parity, asymptotics, monotonicity, branch structure, and solution counts -/

/-- Parity symmetry (lines 1065–1066): `i_n(-x) = (-1)^n * i_n(x)`. -/
theorem modifiedSphericalBesselI_neg (n : ℕ) (x : ℝ) :
    modifiedSphericalBesselI n (-x) = (-1 : ℝ) ^ n * modifiedSphericalBesselI n x := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_modifiedSphericalBesselI]
  simpa [Complex.ofReal_neg] using Complex.sphericalBesselI_neg n (x : ℂ)

/-- Even-order modified spherical Bessel functions are even. -/
theorem modifiedSphericalBesselI_neg_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    modifiedSphericalBesselI n (-x) = modifiedSphericalBesselI n x := by
  rw [modifiedSphericalBesselI_neg, hn.neg_one_pow, one_mul]

/-- Odd-order modified spherical Bessel functions are odd. -/
theorem modifiedSphericalBesselI_neg_of_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    modifiedSphericalBesselI n (-x) = -modifiedSphericalBesselI n x := by
  rw [modifiedSphericalBesselI_neg, hn.neg_one_pow, neg_one_mul]

/-- Every `i_n(x)` is strictly positive for `x > 0`. -/
theorem modifiedSphericalBesselI_pos_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < modifiedSphericalBesselI n x := by
  have hnonneg : ∀ k : ℕ, 0 ≤ modifiedSphericalBesselITerm n k x := fun k ↦ by
    unfold modifiedSphericalBesselITerm; positivity
  have hle : modifiedSphericalBesselITerm n 0 x ≤ modifiedSphericalBesselI n x := by
    rw [modifiedSphericalBesselI_eq_tsum]
    exact (summable_modifiedSphericalBesselITerm n x).le_tsum 0 fun k _ ↦ hnonneg k
  have h0pos : 0 < modifiedSphericalBesselITerm n 0 x := by
    rw [modifiedSphericalBesselITerm_zero_right]; positivity
  exact lt_of_lt_of_le h0pos hle

/-- Asymptotic growth: `i_n(x) → +∞` as `x → +∞`. -/
theorem tendsto_modifiedSphericalBesselI_atTop (n : ℕ) :
    Tendsto (modifiedSphericalBesselI n) atTop atTop := by
  let c : ℝ := ((2 ^ 1 * (1 : ℕ).factorial * (2 * (n + 1) + 1)‼ : ℕ) : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (n + 2) / c) atTop atTop :=
    (tendsto_pow_atTop (by omega : n + 2 ≠ 0)).atTop_div_const hc
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hnonneg : ∀ k : ℕ, 0 ≤ modifiedSphericalBesselITerm n k x := fun k ↦ by
    unfold modifiedSphericalBesselITerm; positivity
  have hle := (summable_modifiedSphericalBesselITerm n x).le_tsum 1 fun k _ ↦ hnonneg k
  calc x ^ (n + 2) / c = modifiedSphericalBesselITerm n 1 x := by
        simp [modifiedSphericalBesselITerm, c]
    _ ≤ modifiedSphericalBesselI n x := by rw [modifiedSphericalBesselI_eq_tsum]; exact hle

/-- Every `i_n` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_modifiedSphericalBesselI_Ici (n : ℕ) :
    StrictMonoOn (modifiedSphericalBesselI n) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_modifiedSphericalBesselI n).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rcases n with _ | m
  · rw [deriv_modifiedSphericalBesselI_zero]
    exact modifiedSphericalBesselI_pos_of_pos 1 hx
  · rw [deriv_modifiedSphericalBesselI (m + 1) hx.ne']
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h1 := modifiedSphericalBesselI_pos_of_pos (m + 1) hx
    have h2 := modifiedSphericalBesselI_pos_of_pos (m + 2) hx
    exact add_pos (mul_pos (div_pos hm hx) h1) h2

/-- The image of `[0, ∞)` under `i_n` is `[i_n(0), ∞)`. -/
theorem image_modifiedSphericalBesselI_Ici (n : ℕ) :
    modifiedSphericalBesselI n '' Ici 0 = Ici (modifiedSphericalBesselI n 0) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (strictMonoOn_modifiedSphericalBesselI_Ici n).monotoneOn le_rfl hx hx
  · exact intermediate_value_Ici (continuous_modifiedSphericalBesselI n).continuousOn
      (tendsto_modifiedSphericalBesselI_atTop n)

/-- Odd-order `i_n` is strictly increasing on all of `ℝ` (branch 1 only). -/
theorem strictMono_modifiedSphericalBesselI_of_odd {n : ℕ} (hn : Odd n) :
    StrictMono (modifiedSphericalBesselI n) := by
  have hmono_Iic : StrictMonoOn (modifiedSphericalBesselI n) (Iic 0) := by
    intro x hx y hy hxy
    have h1 := (strictMonoOn_modifiedSphericalBesselI_Ici n) (neg_nonneg.mpr hy)
      (neg_nonneg.mpr hx) (neg_lt_neg hxy)
    rw [modifiedSphericalBesselI_neg_of_odd hn, modifiedSphericalBesselI_neg_of_odd hn] at h1
    linarith
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact strictMonoOn_modifiedSphericalBesselI_Ici n hx (hx.trans hxy.le) hxy
  · rcases le_or_gt y 0 with hy | hy
    · exact hmono_Iic hx.le hy hxy
    · exact (hmono_Iic hx.le le_rfl hx).trans
        (strictMonoOn_modifiedSphericalBesselI_Ici n le_rfl hy.le hy)

/-- Odd-order `i_n` maps `ℝ` surjectively onto `ℝ`. -/
theorem image_modifiedSphericalBesselI_univ_of_odd {n : ℕ} (hn : Odd n) :
    modifiedSphericalBesselI n '' univ = univ := by
  obtain ⟨m, rfl⟩ := hn
  have h0 : modifiedSphericalBesselI (2 * m + 1) 0 = 0 :=
    modifiedSphericalBesselI_succ_zero_arg (2 * m)
  ext c₀
  simp only [mem_image, mem_univ, true_and, iff_true]
  rcases le_or_gt 0 c₀ with hc | hc
  · have hmem : c₀ ∈ modifiedSphericalBesselI (2 * m + 1) '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici, h0]; exact hc
    obtain ⟨x, _, rfl⟩ := hmem
    exact ⟨x, rfl⟩
  · have hmem : -c₀ ∈ modifiedSphericalBesselI (2 * m + 1) '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici, h0, mem_Ici]; linarith
    obtain ⟨x, _, hx⟩ := hmem
    refine ⟨-x, ?_⟩
    rw [modifiedSphericalBesselI_neg_of_odd ⟨m, rfl⟩, hx, neg_neg]

/-- Even-order `i_n` is strictly decreasing on `(-∞, 0]` (branch 0). -/
theorem strictAntiOn_modifiedSphericalBesselI_Iic_of_even {n : ℕ} (hn : Even n) :
    StrictAntiOn (modifiedSphericalBesselI n) (Iic 0) := by
  intro x hx y hy hxy
  have h1 := (strictMonoOn_modifiedSphericalBesselI_Ici n) (neg_nonneg.mpr hy)
    (neg_nonneg.mpr hx) (neg_lt_neg hxy)
  rw [modifiedSphericalBesselI_neg_of_even hn, modifiedSphericalBesselI_neg_of_even hn] at h1
  exact h1

/-- Even-order `i_n` maps `(-∞, 0]` onto `[i_n(0), ∞)`. -/
theorem image_modifiedSphericalBesselI_Iic_of_even {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselI n '' Iic 0 = Ici (modifiedSphericalBesselI n 0) := by
  ext c₀
  simp only [mem_image, mem_Iic, mem_Ici]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn).antitoneOn hx le_rfl hx
  · intro hc
    have hmem : c₀ ∈ modifiedSphericalBesselI n '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici]; exact hc
    obtain ⟨x, hx, rfl⟩ := hmem
    exact ⟨-x, neg_nonpos.mpr hx, modifiedSphericalBesselI_neg_of_even hn x⟩

/-- Even-order `i_n` maps `(-∞, 0)` onto `(i_n(0), ∞)`. -/
theorem image_modifiedSphericalBesselI_Iio_of_even {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselI n '' Iio 0 = Ioi (modifiedSphericalBesselI n 0) := by
  ext c₀
  simp only [mem_image, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn) hx.le le_rfl hx
  · intro hc
    have hmem : c₀ ∈ modifiedSphericalBesselI n '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici]
      exact hc.le
    obtain ⟨x, hx, rfl⟩ := hmem
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ hc
    have hx_pos : 0 < x := lt_of_le_of_ne hx hx_ne.symm
    exact ⟨-x, neg_lt_zero.mpr hx_pos, modifiedSphericalBesselI_neg_of_even hn x⟩

/-- For even `n` and `c₀ > i_n(0)`, the branch inverse on `(-∞, 0)` agrees with the branch
inverse on `(-∞, 0]`. -/
theorem branchInverse_modifiedSphericalBesselI_Iio_eq_Iic {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : modifiedSphericalBesselI n 0 < c₀) :
    branchInverse (modifiedSphericalBesselI n) (Iio 0) c₀ =
      branchInverse (modifiedSphericalBesselI n) (Iic 0) c₀ := by
  have hc0 : c₀ ∈ modifiedSphericalBesselI n '' Iio 0 := by
    rw [image_modifiedSphericalBesselI_Iio_of_even hn]
    exact hc
  have hc1 : c₀ ∈ modifiedSphericalBesselI n '' Iic 0 := by
    rw [image_modifiedSphericalBesselI_Iic_of_even hn]
    exact hc.le
  exact ((branchInverse_eq_iff_of_strictAntiOn
    (strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn) hc1
    (branchInverse_mem hc0).le).mpr (apply_branchInverse hc0)).symm

/-- Odd-order solution uniqueness (item 4, bullet 1): `i_n(x) = c₀` has a unique real solution
`x = branchInverse (modifiedSphericalBesselI n) univ c₀` for every `c₀ : ℝ`. -/
theorem existsUnique_modifiedSphericalBesselI_eq_of_odd {n : ℕ} (hn : Odd n) (c₀ : ℝ) :
    ∃! x : ℝ, modifiedSphericalBesselI n x = c₀ := by
  have hmem : c₀ ∈ modifiedSphericalBesselI n '' univ := by
    rw [image_modifiedSphericalBesselI_univ_of_odd hn]; exact mem_univ c₀
  refine ⟨branchInverse (modifiedSphericalBesselI n) univ c₀, apply_branchInverse hmem, ?_⟩
  intro y hy
  exact (strictMono_modifiedSphericalBesselI_of_odd hn).injective
    (hy.trans (apply_branchInverse hmem).symm)

/-- Branch-inverse characterization for odd `n` on branch 1 (`univ`). -/
theorem eq_branchInverse_univ_iff_of_odd {n : ℕ} (hn : Odd n) (x c₀ : ℝ) :
    modifiedSphericalBesselI n x = c₀ ↔
      x = branchInverse (modifiedSphericalBesselI n) univ c₀ := by
  have hmem : c₀ ∈ modifiedSphericalBesselI n '' univ := by
    rw [image_modifiedSphericalBesselI_univ_of_odd hn]; exact mem_univ c₀
  rw [iff_comm, eq_comm]
  exact branchInverse_eq_iff (strictMono_modifiedSphericalBesselI_of_odd hn).injective.injOn
    hmem (mem_univ x)

private lemma even_solutionSet_of_lt {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : c₀ < modifiedSphericalBesselI n 0) :
    {x : ℝ | modifiedSphericalBesselI n x = c₀} = ∅ := by
  ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro rfl
  rcases le_or_gt 0 x with hx | hx
  · exact not_lt.mpr ((strictMonoOn_modifiedSphericalBesselI_Ici n).monotoneOn le_rfl hx hx) hc
  · exact not_lt.mpr
      ((strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn).antitoneOn hx.le le_rfl hx.le) hc

private lemma even_solutionSet_of_eq_zero_val {n : ℕ} (hn : Even n) :
    {x : ℝ | modifiedSphericalBesselI n x = modifiedSphericalBesselI n 0} = {0} := by
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact absurd hx ((strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn)
        hlt.le le_rfl hlt).ne'
    · rfl
    · exact absurd hx ((strictMonoOn_modifiedSphericalBesselI_Ici n)
        le_rfl hgt.le hgt).ne'
  · rintro rfl; rfl

private lemma even_solutionSet_of_gt {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : modifiedSphericalBesselI n 0 < c₀) :
    {x : ℝ | modifiedSphericalBesselI n x = c₀} =
      {branchInverse (modifiedSphericalBesselI n) (Iic 0) c₀,
       branchInverse (modifiedSphericalBesselI n) (Ici 0) c₀} := by
  have hc0 : c₀ ∈ modifiedSphericalBesselI n '' Iic 0 := by
    rw [image_modifiedSphericalBesselI_Iic_of_even hn]; exact hc.le
  have hc1 : c₀ ∈ modifiedSphericalBesselI n '' Ici 0 := by
    rw [image_modifiedSphericalBesselI_Ici]; exact hc.le
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    rcases le_or_gt x 0 with hle | hgt
    · exact Or.inl ((branchInverse_eq_iff_of_strictAntiOn
        (strictAntiOn_modifiedSphericalBesselI_Iic_of_even hn) hc0 hle).mpr hx).symm
    · exact Or.inr ((branchInverse_eq_iff_of_strictMonoOn
        (strictMonoOn_modifiedSphericalBesselI_Ici n) hc1 hgt.le).mpr hx).symm
  · rintro (rfl | rfl)
    · exact apply_branchInverse hc0
    · exact apply_branchInverse hc1

/-- Solution-count classification for `n = 0` when `c₀ < 1`: no real solution. -/
theorem solutionSet_modifiedSphericalBesselI_zero_of_lt {c₀ : ℝ} (hc : c₀ < 1) :
    {x : ℝ | modifiedSphericalBesselI 0 x = c₀} = ∅ :=
  even_solutionSet_of_lt Even.zero (by simpa using hc)

/-- Solution-count classification for `n = 0` when `c₀ = 1` (item 4, bullet 2): unique real
solution `x = 0`. -/
theorem solutionSet_modifiedSphericalBesselI_zero_of_eq_one :
    {x : ℝ | modifiedSphericalBesselI 0 x = 1} = {0} := by
  simpa using even_solutionSet_of_eq_zero_val Even.zero

/-- Solution-count classification for `n = 0` when `c₀ > 1` (item 4, bullet 2): two distinct
real solutions from branches `0` (`Iic 0`) and `1` (`Ici 0`). -/
theorem solutionSet_modifiedSphericalBesselI_zero_of_gt {c₀ : ℝ} (hc : 1 < c₀) :
    {x : ℝ | modifiedSphericalBesselI 0 x = c₀} =
      {branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀,
       branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀} ∧
    branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀ < 0 ∧
    0 < branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀ := by
  have hc' : modifiedSphericalBesselI 0 0 < c₀ := by simpa using hc
  refine ⟨even_solutionSet_of_gt Even.zero hc', ?_, ?_⟩
  · have hc0 : c₀ ∈ modifiedSphericalBesselI 0 '' Iic 0 := by
      rw [image_modifiedSphericalBesselI_Iic_of_even Even.zero]; exact hc'.le
    refine lt_of_le_of_ne (branchInverse_mem hc0) ?_
    intro heq
    have hval := apply_branchInverse hc0
    rw [heq, modifiedSphericalBesselI_zero_arg] at hval
    linarith
  · have hc1 : c₀ ∈ modifiedSphericalBesselI 0 '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici]; exact hc'.le
    refine lt_of_le_of_ne (branchInverse_mem hc1) ?_
    intro heq
    have hval := apply_branchInverse hc1
    rw [← heq, modifiedSphericalBesselI_zero_arg] at hval
    linarith

/-- Solution-count classification for even `n ≥ 2` when `c₀ < 0`: no real solution. -/
theorem solutionSet_modifiedSphericalBesselI_even_pos_of_lt {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    {c₀ : ℝ} (hc : c₀ < 0) :
    {x : ℝ | modifiedSphericalBesselI n x = c₀} = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  exact even_solutionSet_of_lt hn (by simpa using hc)

/-- Solution-count classification for even `n ≥ 2` when `c₀ = 0` (item 4, bullet 3): unique real
solution `x = 0`. -/
theorem solutionSet_modifiedSphericalBesselI_even_pos_of_eq_zero {n : ℕ} (hn : Even n)
    (hn0 : n ≠ 0) :
    {x : ℝ | modifiedSphericalBesselI n x = 0} = {0} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  simpa using even_solutionSet_of_eq_zero_val hn

/-- Solution-count classification for even `n ≥ 2` when `c₀ > 0` (item 4, bullet 3): two
distinct real solutions from branches `0` (`Iic 0`) and `1` (`Ici 0`). -/
theorem solutionSet_modifiedSphericalBesselI_even_pos_of_gt {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    {c₀ : ℝ} (hc : 0 < c₀) :
    {x : ℝ | modifiedSphericalBesselI n x = c₀} =
      {branchInverse (modifiedSphericalBesselI n) (Iic 0) c₀,
       branchInverse (modifiedSphericalBesselI n) (Ici 0) c₀} ∧
    branchInverse (modifiedSphericalBesselI n) (Iic 0) c₀ < 0 ∧
    0 < branchInverse (modifiedSphericalBesselI n) (Ici 0) c₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hc' : modifiedSphericalBesselI (m + 1) 0 < c₀ := by simpa using hc
  refine ⟨even_solutionSet_of_gt hn hc', ?_, ?_⟩
  · have hc0 : c₀ ∈ modifiedSphericalBesselI (m + 1) '' Iic 0 := by
      rw [image_modifiedSphericalBesselI_Iic_of_even hn]; exact hc'.le
    refine lt_of_le_of_ne (branchInverse_mem hc0) ?_
    intro heq
    have hval := apply_branchInverse hc0
    rw [heq, modifiedSphericalBesselI_succ_zero_arg] at hval
    linarith
  · have hc1 : c₀ ∈ modifiedSphericalBesselI (m + 1) '' Ici 0 := by
      rw [image_modifiedSphericalBesselI_Ici]; exact hc'.le
    refine lt_of_le_of_ne (branchInverse_mem hc1) ?_
    intro heq
    have hval := apply_branchInverse hc1
    rw [← heq, modifiedSphericalBesselI_succ_zero_arg] at hval
    linarith

/-! ### Proposition 3, Figure 10 example, `arsinh x / x`, and Hyperbolic Kepler near miss -/

/-- Branch interval `I_{n,b}` of `modifiedSphericalBesselI n` indexed by `b : ℤ`:
for even `n`, branch `0` is `(-∞, 0)` (`Iio 0`) and branch `1` is `[0, ∞)` (`Ici 0`); for odd
`n`, branch `1` is all of `ℝ` (`univ`), following the endpoint convention that left endpoints
belong to the branch and right endpoints belong only to the rightmost branch. -/
def iBranchInterval (n : ℕ) (b : ℤ) : Set ℝ :=
  if Even n then
    if b = 0 then Iio 0 else if b = 1 then Ici 0 else ∅
  else
    if b = 1 then univ else ∅

/-- Definitional unfolding of `iBranchInterval`. -/
theorem iBranchInterval_def (n : ℕ) (b : ℤ) :
    iBranchInterval n b =
      if Even n then
        if b = 0 then Iio 0 else if b = 1 then Ici 0 else ∅
      else
        if b = 1 then univ else ∅ := by
  unfold iBranchInterval
  rfl

/-- The set of active real branch indices of `modifiedSphericalBesselI n`: `{0, 1}` when `n` is
even, and `{1}` when `n` is odd. -/
def iActiveBranches (n : ℕ) : Set ℤ :=
  if Even n then {0, 1} else {1}

/-- Definitional unfolding of `iActiveBranches`. -/
theorem iActiveBranches_def (n : ℕ) :
    iActiveBranches n = if Even n then {0, 1} else {1} := by
  unfold iActiveBranches
  rfl

private lemma iBranchInterval_eq_empty_of_not_mem {n : ℕ} {b : ℤ} (hb : b ∉ iActiveBranches n) :
    iBranchInterval n b = ∅ := by
  unfold iActiveBranches at hb
  unfold iBranchInterval
  split_ifs at hb ⊢ with heven hb0 hb1 hb1'
  · exact absurd (Or.inl hb0) hb
  · exact absurd (Or.inr hb1) hb
  · rfl
  · exact absurd hb1' hb
  · rfl

/-- The canonical branch intervals `iBranchInterval n b` are pairwise disjoint for every
`n : ℕ`. -/
theorem pairwise_disjoint_iBranchInterval (n : ℕ) :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (iBranchInterval n b₁) (iBranchInterval n b₂) := by
  intro b₁ b₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  unfold iBranchInterval at hx₁ hx₂
  by_cases hn : Even n
  · split_ifs at hx₁ hx₂ <;> first
      | exact False.elim hx₁ | exact False.elim hx₂ | exact hne (by omega)
      | (simp only [mem_Iio, mem_Ici] at hx₁ hx₂; linarith)
  · split_ifs at hx₁ hx₂ <;> first
      | exact False.elim hx₁ | exact False.elim hx₂ | exact hne (by omega)

/-- The canonical branch intervals `iBranchInterval n b` cover `ℝ` (`univ`) for every `n : ℕ`. -/
theorem iUnion_iBranchInterval (n : ℕ) : (⋃ b : ℤ, iBranchInterval n b) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases heven : Even n
  · rcases lt_or_ge x 0 with hx | hx
    · exact ⟨0, by simp [iBranchInterval, heven, hx]⟩
    · exact ⟨1, by simp [iBranchInterval, heven, hx]⟩
  · exact ⟨1, by simp [iBranchInterval, heven]⟩

/-- `modifiedSphericalBesselI n` is injective on each canonical branch interval
`iBranchInterval n b` for every `n : ℕ` and `b : ℤ`. -/
theorem injOn_iBranchInterval (n : ℕ) (b : ℤ) :
    Set.InjOn (modifiedSphericalBesselI n) (iBranchInterval n b) := by
  unfold iBranchInterval
  split_ifs with heven hb0 hb1 hb1'
  · exact ((strictAntiOn_modifiedSphericalBesselI_Iic_of_even heven).mono
      Iio_subset_Iic_self).injOn
  · exact (strictMonoOn_modifiedSphericalBesselI_Ici n).injOn
  · exact Set.injOn_empty _
  · exact (strictMono_modifiedSphericalBesselI_of_odd
      (Nat.not_even_iff_odd.mp heven)).injective.injOn
  · exact Set.injOn_empty _

/-- Image of branch `0` under even-order `i_n`: `(i_n(0), ∞)`. -/
theorem image_iBranchInterval_even_zero {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselI n '' iBranchInterval n 0 = Ioi (modifiedSphericalBesselI n 0) := by
  have h : iBranchInterval n 0 = Iio 0 := by simp [iBranchInterval, hn]
  rw [h, image_modifiedSphericalBesselI_Iio_of_even hn]

/-- Image of branch `1` under even-order `i_n`: `[i_n(0), ∞)`. -/
theorem image_iBranchInterval_even_one {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselI n '' iBranchInterval n 1 = Ici (modifiedSphericalBesselI n 0) := by
  have h : iBranchInterval n 1 = Ici 0 := by simp [iBranchInterval, hn]
  rw [h, image_modifiedSphericalBesselI_Ici]

/-- Image of branch `1` under odd-order `i_n`: all of `ℝ` (`univ`). -/
theorem image_iBranchInterval_odd_one {n : ℕ} (hn : Odd n) :
    modifiedSphericalBesselI n '' iBranchInterval n 1 = univ := by
  have h : iBranchInterval n 1 = univ := by
    simp [iBranchInterval, Nat.not_even_iff_odd.mpr hn]
  rw [h, image_modifiedSphericalBesselI_univ_of_odd hn]

/-- **Proposition 3 (`eq:inOfxeqc0`, Eqs. 14–15) for `i_n(x) = c₀`**: for all `n : ℕ` and
`x, c₀ : ℝ`, `i_n(x) = c₀` if and only if there exists an active branch `b ∈ iActiveBranches n`
whose image contains `c₀` and
`x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀`. -/
theorem prop3_modifiedSphericalBesselI_eq_iff (n : ℕ) (x c₀ : ℝ) :
    modifiedSphericalBesselI n x = c₀ ↔
      ∃ b ∈ iActiveBranches n,
        c₀ ∈ modifiedSphericalBesselI n '' iBranchInterval n b ∧
        x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀ := by
  rw [mem_domain_and_eq_iff_exists_branch (iUnion_iBranchInterval n).superset
    (injOn_iBranchInterval n) (mem_univ x)]
  constructor
  · rintro ⟨b, hc₀, rfl⟩
    by_cases hb : b ∈ iActiveBranches n
    · exact ⟨b, hb, hc₀, rfl⟩
    · rw [iBranchInterval_eq_empty_of_not_mem hb, image_empty] at hc₀
      exact False.elim hc₀
  · rintro ⟨b, _, hc₀, rfl⟩
    exact ⟨b, hc₀, rfl⟩

/-- **Proposition 3 (`eq:inOfxeqc0`, Eqs. 14–15) in strict Laurent sinh-cosh form**: for `x ≠ 0`,
`evalLaurentReal (iLaurentSinhPoly n) x * sinh x +
evalLaurentReal (iLaurentCoshPoly n) x * cosh x = c₀`
holds if and only if `x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀`
for some active branch `b ∈ iActiveBranches n` containing `c₀` in its image. -/
theorem prop3_laurentSinhCosh_eq_iff (n : ℕ) {x : ℝ} (hx : x ≠ 0) (c₀ : ℝ) :
    evalLaurentReal (iLaurentSinhPoly n) x * Real.sinh x +
        evalLaurentReal (iLaurentCoshPoly n) x * Real.cosh x = c₀ ↔
      ∃ b ∈ iActiveBranches n,
        c₀ ∈ modifiedSphericalBesselI n '' iBranchInterval n b ∧
        x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀ := by
  rw [← modifiedSphericalBesselI_eq_evalLaurentReal n hx]
  exact prop3_modifiedSphericalBesselI_eq_iff n x c₀

/-- **Proposition 3 (`eq:inOfxeqc0`, Eqs. 14–15) in Table 5 piecewise form**: for all `n : ℕ` and
all real `x, c₀ : ℝ` (including `x = 0`), `iTableLHS n x = c₀` holds if and only if
`x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀` for some active branch
`b ∈ iActiveBranches n` containing `c₀` in its image. -/
theorem prop3_table5_eq_iff (n : ℕ) (x c₀ : ℝ) :
    iTableLHS n x = c₀ ↔
      ∃ b ∈ iActiveBranches n,
        c₀ ∈ modifiedSphericalBesselI n '' iBranchInterval n b ∧
        x = branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀ := by
  rw [← modifiedSphericalBesselI_eq_iTableLHS n x]
  exact prop3_modifiedSphericalBesselI_eq_iff n x c₀

/-- Uniqueness of the canonical branch index `b : ℤ` representing a solution via
`branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b) c₀`. -/
theorem prop3_unique_branch (n : ℕ) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ modifiedSphericalBesselI n '' iBranchInterval n b₁)
    (hc₂ : c₀ ∈ modifiedSphericalBesselI n '' iBranchInterval n b₂)
    (heq : branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b₁) c₀ =
      branchInverse (modifiedSphericalBesselI n) (iBranchInterval n b₂) c₀) :
    b₁ = b₂ :=
  unique_branch_of_pairwise_disjoint (pairwise_disjoint_iBranchInterval n) hc₁ hc₂ heq

private lemma modifiedSphericalBesselI_one_le_partial_add_tail {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    modifiedSphericalBesselI 1 x ≤
      (∑ k ∈ Finset.range 7, modifiedSphericalBesselITerm 1 k x) +
        2 * modifiedSphericalBesselITerm 1 7 x := by
  rw [modifiedSphericalBesselI_eq_tsum,
    ← (summable_modifiedSphericalBesselITerm 1 x).sum_add_tsum_nat_add 7]
  gcongr
  have hgeom : HasSum (fun m : ℕ ↦ modifiedSphericalBesselITerm 1 7 x * ((1 / 2 : ℝ)) ^ m)
      (2 * modifiedSphericalBesselITerm 1 7 x) := by
    simpa [one_div, mul_comm] using
      (hasSum_geometric_two.mul_left (modifiedSphericalBesselITerm 1 7 x))
  rw [← hgeom.tsum_eq]
  refine ((summable_nat_add_iff 7).mpr (summable_modifiedSphericalBesselITerm 1 x)).tsum_le_tsum
    (fun m ↦ ?_) hgeom.summable
  unfold modifiedSphericalBesselITerm
  have hexp : x ^ (1 + 2 * (m + 7)) ≤ x ^ (1 + 2 * 7) * 16 ^ m := by
    rw [show 1 + 2 * (m + 7) = (1 + 2 * 7) + 2 * m by omega, pow_add, pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 _)
    exact pow_le_pow_left₀ (sq_nonneg x) (by nlinarith) m
  have hden_step : ∀ j : ℕ,
      (2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ : ℕ) * 32 ^ j ≤
        2 ^ (j + 7) * (j + 7).factorial * (2 * (1 + (j + 7)) + 1)‼ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hfac : (j + 1 + 7).factorial = (j + 8) * (j + 7).factorial := by
          rw [show j + 1 + 7 = (j + 7) + 1 by omega, Nat.factorial_succ]
        have hdf : (2 * (1 + (j + 1 + 7)) + 1)‼ =
            (2 * j + 19) * (2 * (1 + (j + 7)) + 1)‼ := by
          rw [show 2 * (1 + (j + 1 + 7)) + 1 = (2 * (1 + (j + 7)) + 1) + 2 by omega,
            Nat.doubleFactorial_add_two, show 2 * (1 + (j + 7)) + 1 + 2 = 2 * j + 19 by omega]
        rw [show j + 1 + 7 = (j + 7) + 1 by omega, pow_succ 2 (j + 7), hfac, hdf, pow_succ 32 j]
        have hstep : 32 ≤ 2 * (j + 8) * (2 * j + 19) := by nlinarith
        calc 2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ * (32 ^ j * 32)
            = (2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ * 32 ^ j) * 32 := by ring
          _ ≤ (2 ^ (j + 7) * (j + 7).factorial * (2 * (1 + (j + 7)) + 1)‼) *
                (2 * (j + 8) * (2 * j + 19)) := Nat.mul_le_mul ih hstep
          _ = 2 ^ (j + 7) * 2 * ((j + 8) * (j + 7).factorial) *
                ((2 * j + 19) * (2 * (1 + (j + 7)) + 1)‼) := by ring
  have hden_real :
      ((2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ : ℕ) : ℝ) * (16 : ℝ) ^ m * (2 : ℝ) ^ m ≤
        ((2 ^ (m + 7) * (m + 7).factorial * (2 * (1 + (m + 7)) + 1)‼ : ℕ) : ℝ) := by
    have h32 : ((32 : ℕ) : ℝ) ^ m = (16 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, ← h32]
    exact_mod_cast hden_step m
  calc x ^ (1 + 2 * (m + 7)) /
          ((2 ^ (m + 7) * (m + 7).factorial * (2 * (1 + (m + 7)) + 1)‼ : ℕ) : ℝ)
      ≤ (x ^ (1 + 2 * 7) * 16 ^ m) /
          ((2 ^ (m + 7) * (m + 7).factorial * (2 * (1 + (m + 7)) + 1)‼ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hexp (by positivity)
    _ ≤ (x ^ (1 + 2 * 7) * 16 ^ m) /
          (((2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ : ℕ) : ℝ) *
            (16 : ℝ) ^ m * (2 : ℝ) ^ m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_real
    _ = (x ^ (1 + 2 * 7) / ((2 ^ 7 * (7 : ℕ).factorial * (2 * (1 + 7) + 1)‼ : ℕ) : ℝ)) *
          ((1 / 2 : ℝ)) ^ m := by
        have h16 : (16 : ℝ) ^ m ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp [h16, h2]

private lemma modifiedSphericalBesselI_one_left_lt_pi :
    modifiedSphericalBesselI 1 (3409 / 1000 : ℝ) < Real.pi := by
  have hbound := modifiedSphericalBesselI_one_le_partial_add_tail
    (by norm_num : (0 : ℝ) ≤ 3409 / 1000) (by norm_num : (3409 / 1000 : ℝ) ≤ 4)
  have hnum :
      (∑ k ∈ Finset.range 7, modifiedSphericalBesselITerm 1 k (3409 / 1000 : ℝ)) +
        2 * modifiedSphericalBesselITerm 1 7 (3409 / 1000 : ℝ) < 31415 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, modifiedSphericalBesselITerm,
      Nat.doubleFactorial]
    norm_num
  linarith [Real.pi_gt_d4]

private lemma pi_lt_modifiedSphericalBesselI_one_right :
    Real.pi < modifiedSphericalBesselI 1 (3410 / 1000 : ℝ) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ modifiedSphericalBesselITerm 1 k (3410 / 1000 : ℝ) := fun k ↦ by
    unfold modifiedSphericalBesselITerm; positivity
  have hsum_le :
      ∑ k ∈ Finset.range 7, modifiedSphericalBesselITerm 1 k (3410 / 1000 : ℝ) ≤
        modifiedSphericalBesselI 1 (3410 / 1000 : ℝ) := by
    rw [modifiedSphericalBesselI_eq_tsum]
    exact (summable_modifiedSphericalBesselITerm 1 (3410 / 1000 : ℝ)).sum_le_tsum
      (Finset.range 7) fun k _ ↦ hnonneg k
  have hnum :
      (31416 / 10000 : ℝ) <
        ∑ k ∈ Finset.range 7, modifiedSphericalBesselITerm 1 k (3410 / 1000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, modifiedSphericalBesselITerm,
      Nat.doubleFactorial]
    norm_num
  linarith [Real.pi_lt_d4]

/-- **Figure 10 Worked Example (`i1xequalsPi.png`, lines 1054–1062)**: the equation `i_1(x) = π`
has a unique real solution `x`, lying in `(3.409, 3.410)` (plotted at `{3.40961, π}`) and equal
to `branchInverse (modifiedSphericalBesselI 1) univ Real.pi`. -/
theorem existsUnique_modifiedSphericalBesselI_one_eq_pi :
    ∃! x : ℝ, modifiedSphericalBesselI 1 x = Real.pi ∧
      x ∈ Ioo (3409 / 1000 : ℝ) (3410 / 1000 : ℝ) ∧
      x = branchInverse (modifiedSphericalBesselI 1) univ Real.pi := by
  have hodd : Odd 1 := ⟨0, rfl⟩
  have hivt := intermediate_value_Ioo (by norm_num : (3409 / 1000 : ℝ) ≤ 3410 / 1000)
    (continuous_modifiedSphericalBesselI 1).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt
    ⟨modifiedSphericalBesselI_one_left_lt_pi, pi_lt_modifiedSphericalBesselI_one_right⟩
  have hr_br : r = branchInverse (modifiedSphericalBesselI 1) univ Real.pi :=
    (eq_branchInverse_univ_iff_of_odd hodd r Real.pi).mp hr_eq
  refine ⟨r, ⟨hr_eq, hr_mem, hr_br⟩, ?_⟩
  intro y ⟨hy_eq, _, _⟩
  exact (strictMono_modifiedSphericalBesselI_of_odd hodd).injective (hy_eq.trans hr_eq.symm)

/-- Strict lower bound `1 < i_0(x)` for all `x ≠ 0`. -/
theorem one_lt_modifiedSphericalBesselI_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    1 < modifiedSphericalBesselI 0 x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simpa using (strictAntiOn_modifiedSphericalBesselI_Iic_of_even Even.zero) hlt.le le_rfl hlt
  · exact absurd rfl hx
  · simpa using (strictMonoOn_modifiedSphericalBesselI_Ici 0) le_rfl hgt.le hgt

/-- Range bound (lines 1112–1119): for every nonzero `x : ℝ`, `Real.arsinh x / x ∈ (0, 1)`. -/
theorem arsinh_div_mem_Ioo {x : ℝ} (hx : x ≠ 0) :
    Real.arsinh x / x ∈ Ioo (0 : ℝ) 1 := by
  have hy_ne : Real.arsinh x ≠ 0 := by
    intro h
    exact hx (by simpa using congrArg Real.sinh h)
  have hpos : 0 < Real.arsinh x / x := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact div_pos_of_neg_of_neg (Real.arsinh_neg_iff.mpr hlt) hlt
    · exact absurd rfl hx
    · exact div_pos (Real.arsinh_pos_iff.mpr hgt) hgt
  have hi0 : 1 < modifiedSphericalBesselI 0 (Real.arsinh x) :=
    one_lt_modifiedSphericalBesselI_zero_of_ne_zero hy_ne
  rw [modifiedSphericalBesselI_zero_eq hy_ne, Real.sinh_arsinh] at hi0
  have hinv : (x / Real.arsinh x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hi0
  rw [inv_div] at hinv
  exact ⟨hpos, hinv⟩

/-- Reduction of `Real.arsinh x / x = c₀` (lines 1112–1117) to `i_0(c₀ * x) = c₀⁻¹` for nonzero
`x` and `c₀`. -/
theorem arsinh_div_eq_iff_modifiedSphericalBesselI_zero {x c₀ : ℝ} (hx : x ≠ 0) (hc : c₀ ≠ 0) :
    Real.arsinh x / x = c₀ ↔ modifiedSphericalBesselI 0 (c₀ * x) = c₀⁻¹ := by
  have hcx : c₀ * x ≠ 0 := mul_ne_zero hc hx
  rw [modifiedSphericalBesselI_zero_eq hcx, div_eq_iff hx, div_eq_iff hcx]
  constructor
  · intro h
    calc Real.sinh (c₀ * x) = Real.sinh (Real.arsinh x) := by rw [h]
      _ = x := Real.sinh_arsinh x
      _ = c₀⁻¹ * (c₀ * x) := by field_simp [hc]
  · intro h
    have hsinh : Real.sinh (c₀ * x) = x := by
      calc Real.sinh (c₀ * x) = c₀⁻¹ * (c₀ * x) := h
        _ = x := by field_simp [hc]
    calc Real.arsinh x = Real.arsinh (Real.sinh (c₀ * x)) := by rw [hsinh]
      _ = c₀ * x := Real.arsinh_sinh (c₀ * x)

/-- Branch-1 solution formula (lines 1112–1117) for positive solutions `x > 0` to
`Real.arsinh x / x = c₀`. -/
theorem arsinh_div_eq_iff_branchInverse_pos {x c₀ : ℝ} (hx : 0 < x) :
    Real.arsinh x / x = c₀ ↔
      0 < c₀ ∧ c₀⁻¹ ∈ modifiedSphericalBesselI 0 '' Ici 0 ∧
        x = branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀⁻¹ / c₀ := by
  constructor
  · intro h
    have hc : 0 < c₀ := by
      rw [← h]; exact (arsinh_div_mem_Ioo hx.ne').1
    have hi0 := (arsinh_div_eq_iff_modifiedSphericalBesselI_zero hx.ne' hc.ne').mp h
    have hcx_mem : c₀ * x ∈ Ici 0 := mul_nonneg hc.le hx.le
    have hmem : c₀⁻¹ ∈ modifiedSphericalBesselI 0 '' Ici 0 := ⟨c₀ * x, hcx_mem, hi0⟩
    have hbr : branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀⁻¹ = c₀ * x :=
      (branchInverse_eq_iff_of_strictMonoOn
        (strictMonoOn_modifiedSphericalBesselI_Ici 0) hmem hcx_mem).mpr hi0
    refine ⟨hc, hmem, ?_⟩
    rw [hbr]
    field_simp [hc.ne']
  · rintro ⟨hc, hmem, rfl⟩
    have hbr := apply_branchInverse hmem
    have hmul : c₀ * (branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀⁻¹ / c₀) =
        branchInverse (modifiedSphericalBesselI 0) (Ici 0) c₀⁻¹ := by
      field_simp [hc.ne']
    rw [arsinh_div_eq_iff_modifiedSphericalBesselI_zero hx.ne' hc.ne', hmul]
    exact hbr

/-- Branch-0 solution formula (lines 1112–1119) for negative solutions `x < 0` to
`Real.arsinh x / x = c₀`. -/
theorem arsinh_div_eq_iff_branchInverse_neg {x c₀ : ℝ} (hx : x < 0) :
    Real.arsinh x / x = c₀ ↔
      0 < c₀ ∧ c₀⁻¹ ∈ modifiedSphericalBesselI 0 '' Iic 0 ∧
        x = branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀⁻¹ / c₀ := by
  constructor
  · intro h
    have hc : 0 < c₀ := by
      rw [← h]; exact (arsinh_div_mem_Ioo hx.ne).1
    have hi0 := (arsinh_div_eq_iff_modifiedSphericalBesselI_zero hx.ne hc.ne').mp h
    have hcx_mem : c₀ * x ∈ Iic 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hx.le
    have hmem : c₀⁻¹ ∈ modifiedSphericalBesselI 0 '' Iic 0 := ⟨c₀ * x, hcx_mem, hi0⟩
    have hbr : branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀⁻¹ = c₀ * x :=
      (branchInverse_eq_iff_of_strictAntiOn
        (strictAntiOn_modifiedSphericalBesselI_Iic_of_even Even.zero) hmem hcx_mem).mpr hi0
    refine ⟨hc, hmem, ?_⟩
    rw [hbr]
    field_simp [hc.ne']
  · rintro ⟨hc, hmem, rfl⟩
    have hbr := apply_branchInverse hmem
    have hmul : c₀ * (branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀⁻¹ / c₀) =
        branchInverse (modifiedSphericalBesselI 0) (Iic 0) c₀⁻¹ := by
      field_simp [hc.ne']
    rw [arsinh_div_eq_iff_modifiedSphericalBesselI_zero hx.ne hc.ne', hmul]
    exact hbr

/-! ### Section 4.1: Hyperbolic Kepler Equation near miss (Eq. 16) -/

/-- Algebraic rearrangement of the hyperbolic Kepler equation `M = e * sinh H - H` (Eq. 16)
into `sinh H = e⁻¹ * H + M / e` for `e ≠ 0`. -/
theorem hyperbolicKepler_rearrange {M e H : ℝ} (he : e ≠ 0) :
    M = e * Real.sinh H - H ↔ Real.sinh H = e⁻¹ * H + M / e := by
  constructor
  · intro h
    have h1 : e * Real.sinh H = H + M := by linarith
    calc Real.sinh H = (e * Real.sinh H) / e := by field_simp [he]
      _ = (H + M) / e := by rw [h1]
      _ = e⁻¹ * H + M / e := by ring
  · intro h
    have h1 : e * Real.sinh H = e * (e⁻¹ * H + M / e) := congrArg (e * ·) h
    have h2 : e * (e⁻¹ * H + M / e) = H + M := by field_simp [he]
    linarith

/-- For zero mean anomaly `M = 0` and nonzero `H`, the hyperbolic Kepler equation reduces to
`i_0(H) = e⁻¹`. -/
theorem hyperbolicKepler_zero_meanAnomaly_iff {e H : ℝ} (he : e ≠ 0) (hH : H ≠ 0) :
    (0 : ℝ) = e * Real.sinh H - H ↔ modifiedSphericalBesselI 0 H = e⁻¹ := by
  rw [hyperbolicKepler_rearrange he, zero_div, add_zero, modifiedSphericalBesselI_zero_eq hH,
    div_eq_iff hH, mul_comm]

/-- Global lower bound `1 ≤ i_0(H)` for all `H : ℝ`, with equality only at `H = 0`. -/
theorem one_le_modifiedSphericalBesselI_zero (H : ℝ) :
    1 ≤ modifiedSphericalBesselI 0 H := by
  rcases le_or_gt 0 H with hH | hH
  · simpa using (strictMonoOn_modifiedSphericalBesselI_Ici 0).monotoneOn le_rfl hH hH
  · have h1 := (strictAntiOn_modifiedSphericalBesselI_Iic_of_even Even.zero).antitoneOn
      hH.le le_rfl hH.le
    simpa using h1

/-- **Section 4.1 Hyperbolic Kepler near miss**: for hyperbolic eccentricity `e > 1`, the slope
`e⁻¹ < 1` lies strictly below `i_0(H) ≥ 1`, so `H = 0` is the unique real solution to
`0 = e * sinh H - H`. -/
theorem hyperbolicKepler_zero_meanAnomaly_unique {e : ℝ} (he : 1 < e) :
    ∃! H : ℝ, (0 : ℝ) = e * Real.sinh H - H := by
  have he0 : e ≠ 0 := by linarith
  refine ⟨0, by simp, ?_⟩
  intro H hH
  by_contra hH0
  have hi0 := (hyperbolicKepler_zero_meanAnomaly_iff he0 hH0).mp hH
  have hge := one_le_modifiedSphericalBesselI_zero H
  have hlt : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ he
  linarith

end Papers.arxiv_2207_00707
