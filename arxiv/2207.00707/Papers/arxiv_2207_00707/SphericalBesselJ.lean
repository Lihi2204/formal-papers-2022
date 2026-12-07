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

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2207_00707.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inverses of Spherical Bessel Functions `j_n(x)` (Section 3)

Formalization of Section 3 (`sec:SolvableViajn`, lines 707–985) of `arXiv:2207.00707v4`, using
`Real.sphericalBesselJ` as the canonical carrier for `j_n(x)`:

1. **Three-term recurrence, Rayleigh's formula supplemented at `0`, and parity**:
   - Recurrence `j_{n+2}(x) = (2n + 3) / x * j_{n+1}(x) - j_n(x)` for `x ≠ 0` (Eq. (6)).
   - Rayleigh's formula `j_n(x) = (-x)^n * (x⁻¹ * d/dx)^n (sin x / x)` for `x ≠ 0`,
     supplemented at `x = 0` by `j_0(0) = 1` and `j_{n+1}(0) = 0`.
   - Parity `j_n(-x) = (-1)^n * j_n(x)`.
2. **Strict Laurent sin-cos expansions (Table 3) and Proposition 2 (Eq. (9))**:
   - Recursive construction `(jLaurentSinPoly n, jLaurentCosPoly n)` in `LaurentPolynomial ℤ`
     satisfying `IsStrictLaurentPoly` and
     `j_n(x) = evalLaurentReal (jLaurentSinPoly n) x * sin x +`
     `evalLaurentReal (jLaurentCosPoly n) x * cos x`
     for `x ≠ 0`, together with explicit closed forms for `n = 0, 1, 2, 3`.
   - Proposition 2 characterizing all real solutions of strict Laurent sin-cos equations
     `p(x) sin x + q(x) cos x = c₀` via monotonic branches of `Real.sphericalBesselJ n`,
     together with the unconditional canonical branch-partition witness `j0InfsupumAbscissa` /
     `j0BranchInterval` for `j_0` (`Real.sphericalBesselJ 0`).
3. **Worked examples and Section 3.1 elliptic Kepler near miss**:
   - `sin x = (1 / 2) * x` (Eq. (7), OEIS A199460): equivalence with `j_0(x) = 1 / 2` on
     `x ≠ 0`, branch monotonicity on `(-4, 0]` (branch `0`) and `(0, 4)` (branch `1`), the
     unique positive root `sincHalfRootPos ∈ (1.89549, 1.89550)` and negative root
     `sincHalfRootNeg = -sincHalfRootPos`, plus generalized `sin x = c₀ * x` (Eq. (8)) regimes
     for `|c₀| ≥ 1` and `c₀ = 0`.
   - `tan x - x = 0` (Eqs. (10)–(11), OEIS A115365): equivalence with `j_1(x) = 0` on
     `x ≠ 0`, strict decrease of `j_1` on `(3, 5)` (branch `2`), least positive root
     `tanFixedRootPos ∈ (4.49340, 4.49342)` coinciding with `Real.sphericalBesselJZero 1 1`,
     and characterization as the least positive local minimum `x_{0,1}` of `j_0` (Table 4).
   - Section 3.1 elliptic Kepler equation `M = E - e * sin E` (`0 ≤ e < 1`, Eq. (12)): for
     `M = 0`, `E = 0` is the unique real solution because `1 / e > 1` lies above `j_0(E)`.

## Main declarations

* `sphericalBesselJ_recurrence`, `sphericalDerivOp_sinc_eq`,
  `sphericalBesselJ_rayleigh_of_ne_zero`, `sphericalBesselJ_rayleigh_supplemented`,
  `sphericalBesselJ_neg`.
* `jLaurentSinPoly`, `jLaurentCosPoly`, `isStrictLaurentPoly_jLaurentSinPoly`,
  `isStrictLaurentPoly_jLaurentCosPoly`, `sphericalBesselJ_eq_evalLaurentReal`.
* `sphericalBesselJ_zero_at_zero`, `sphericalBesselJ_succ_at_zero`,
  `sphericalBesselJ_zero_closed_form`, `sphericalBesselJ_one_closed_form`,
  `sphericalBesselJ_two_closed_form`, `sphericalBesselJ_three_closed_form`.
* `strictLaurentSinCos_eq_iff_sphericalBesselJ_eq`,
  `prop2_strictLaurentSinCos_eq_iff_exists_branch`, `prop2_unique_branch_of_pairwise_disjoint`.
* `j0InfsupumAbscissa`, `j0InfsupumAbscissa_def`, `j0InfsupumAbscissa_zero`,
  `j0InfsupumAbscissa_one`, `j0InfsupumAbscissa_neg`, `strictMono_j0InfsupumAbscissa`,
  `tendsto_j0InfsupumAbscissa_atTop`, `tendsto_j0InfsupumAbscissa_atBot`,
  `j0BranchInterval`, `j0BranchInterval_def`, `pairwise_disjoint_j0BranchInterval`,
  `iUnion_j0BranchInterval`, `strictMonoOn_or_strictAntiOn_j0BranchInterval`,
  `injOn_j0BranchInterval`, `mem_image_j0BranchInterval_iff`,
  `prop2_j0_canonical_solutions`, `prop2_j0_unique_branch`.
* `sincHalfRootPos`, `sincHalfRootNeg`, `sincHalfRootPos_mem_Ioo`,
  `sincHalfRootPos_eq_branchInverse`, `sincHalfRootNeg_eq_branchInverse`,
  `sin_eq_half_mul_iff_three_solutions`, `sin_eq_mul_iff_zero_of_one_le_abs`,
  `sin_eq_zero_mul_iff`.
* `tanFixedRootPos`, `tanFixedRootPos_mem_Ioo`, `tanFixedRootPos_eq_branchInverse`,
  `tanFixedRootPos_least_pos_sphericalBesselJ_one`, `tanFixedRootPos_least_pos_tan_sub_self`,
  `tanFixedRootPos_eq_sphericalBesselJZero`, `deriv_sphericalBesselJ_zero_tanFixedRootPos`,
  `tanFixedRootPos_least_pos_deriv_sphericalBesselJ_zero`,
  `sphericalBesselJ_zero_tanFixedRootPos_neg`.
* `kepler_elliptic_eq_iff_sin_eq`, `kepler_elliptic_zero_meanAnomaly_iff`,
  `sin_eq_inv_eccentricity_mul_iff`, `sphericalBesselJ_zero_ne_inv_eccentricity`.
-/

public section

noncomputable section

open Filter Set
open scoped LaurentPolynomial Topology

namespace Papers.arxiv_2207_00707

/-! ### Three-term recurrence, Rayleigh's formula, and parity -/

/-- **Equation (6)**: Three-term recurrence
`j_{n+2}(x) = (2n + 3) / x * j_{n+1}(x) - j_n(x)` for `x ≠ 0`. -/
theorem sphericalBesselJ_recurrence (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ (n + 2) x =
      (2 * (n : ℝ) + 3) / x * Real.sphericalBesselJ (n + 1) x - Real.sphericalBesselJ n x :=
  Real.sphericalBesselJ_add_two n hx

/-- Auxiliary induction for Rayleigh's formula: on `x ≠ 0`,
`(x⁻¹ * d/dx)^n (sin x / x) = (-1)^n * x^(-n) * j_n(x)`. -/
theorem sphericalDerivOp_sinc_eq :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      sphericalDerivOp n (fun t ↦ Real.sin t / t) x =
        (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.sphericalBesselJ n x
  | 0, x, hx => by
      simp [Real.sphericalBesselJ_zero_eq hx]
  | n + 1, x, hx => by
      have hev : sphericalDerivOp n (fun t ↦ Real.sin t / t) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (-1 : ℝ) ^ n * y ^ (-(n : ℤ)) * Real.sphericalBesselJ n y := by
        filter_upwards [eventually_ne_nhds hx] with y hy
        exact sphericalDerivOp_sinc_eq n hy
      have hzpow : HasDerivAt (fun y : ℝ ↦ y ^ (-(n : ℤ)))
          (((-(n : ℤ) : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1)) x :=
        hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)
      have hj := Real.hasDerivAt_sphericalBesselJ n hx
      have hprod : HasDerivAt
          (fun y : ℝ ↦ (-1 : ℝ) ^ n * y ^ (-(n : ℤ)) * Real.sphericalBesselJ n y)
          ((-1 : ℝ) ^ (n + 1) * x ^ (-(n : ℤ)) * Real.sphericalBesselJ (n + 1) x) x := by
        refine ((hzpow.const_mul ((-1 : ℝ) ^ n)).mul hj).congr_deriv ?_
        have hstep : x ^ (-(n : ℤ) - 1) = x ^ (-(n : ℤ)) * x⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ hx, zpow_neg_one]
        simp only [Int.cast_neg, Int.cast_natCast]
        rw [hstep, pow_succ (-1 : ℝ) n]
        ring
      rw [sphericalDerivOp_succ, hev.deriv_eq, hprod.deriv]
      have hexp : x⁻¹ * x ^ (-(n : ℤ)) = x ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hx]
        congr 1
        omega
      calc x⁻¹ * ((-1 : ℝ) ^ (n + 1) * x ^ (-(n : ℤ)) * Real.sphericalBesselJ (n + 1) x)
          = (-1 : ℝ) ^ (n + 1) * (x⁻¹ * x ^ (-(n : ℤ))) * Real.sphericalBesselJ (n + 1) x := by
            ring
        _ = (-1 : ℝ) ^ (n + 1) * x ^ (-((n + 1 : ℕ) : ℤ)) * Real.sphericalBesselJ (n + 1) x := by
            rw [hexp]

/-- **Rayleigh's formula** for `x ≠ 0`:
`j_n(x) = (-x)^n * (x⁻¹ * d/dx)^n (sin x / x)`. -/
theorem sphericalBesselJ_rayleigh_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ n x =
      (-x) ^ n * sphericalDerivOp n (fun t ↦ Real.sin t / t) x := by
  rw [sphericalDerivOp_sinc_eq n hx, neg_eq_neg_one_mul x, mul_pow, ← zpow_natCast x n]
  calc Real.sphericalBesselJ n x
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ (n : ℤ) * x ^ (-(n : ℤ))) *
          Real.sphericalBesselJ n x := by
        rw [← pow_add, Even.neg_one_pow ⟨n, rfl⟩, ← zpow_add₀ hx, add_neg_cancel,
          zpow_zero, one_mul, one_mul]
    _ = (-1 : ℝ) ^ n * x ^ (n : ℤ) *
          ((-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.sphericalBesselJ n x) := by ring

/-- **Supplemented Rayleigh formula** valid for all `x : ℝ`, taking value `1` at `(n, x) = (0, 0)`
and `0` at `(n + 1, 0)`. -/
theorem sphericalBesselJ_rayleigh_supplemented (n : ℕ) (x : ℝ) :
    Real.sphericalBesselJ n x =
      if x = 0 then (if n = 0 then 1 else 0)
      else (-x) ^ n * sphericalDerivOp n (fun t ↦ Real.sin t / t) x := by
  split_ifs with hx hn
  · subst hx hn
    exact Real.sphericalBesselJ_zero_arg
  · subst hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Real.sphericalBesselJ_succ_zero_arg m
  · exact sphericalBesselJ_rayleigh_of_ne_zero n hx

/-- Parity of spherical Bessel functions: `j_n(-x) = (-1)^n * j_n(x)` for all `n : ℕ` and
`x : ℝ`. -/
theorem sphericalBesselJ_neg (n : ℕ) (x : ℝ) :
    Real.sphericalBesselJ n (-x) = (-1 : ℝ) ^ n * Real.sphericalBesselJ n x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases n with _ | m <;> simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    induction n using Nat.twoStepInduction with
    | zero =>
        rw [Real.sphericalBesselJ_zero_eq hnx, Real.sphericalBesselJ_zero_eq hx, Real.sin_neg]
        field_simp [hx]
    | one =>
        rw [Real.sphericalBesselJ_one_eq hnx, Real.sphericalBesselJ_one_eq hx, Real.sin_neg,
          Real.cos_neg]
        field_simp [hx]
        ring
    | more k ih0 ih1 =>
        rw [sphericalBesselJ_recurrence k hnx, sphericalBesselJ_recurrence k hx, ih0, ih1,
          pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]
        field_simp [hx]

/-! ### Strict Laurent sin-cos polynomials and Table 3 closed forms -/

/-- Recursive strict integer Laurent polynomial coefficient of `sin x` in the expansion of
`j_n(x)`. -/
def jLaurentSinPoly : ℕ → LaurentPolynomial ℤ
  | 0 => LaurentPolynomial.T (-1)
  | 1 => LaurentPolynomial.T (-2)
  | n + 2 =>
      LaurentPolynomial.C (2 * (n : ℤ) + 3) *
        (LaurentPolynomial.T (-1) * jLaurentSinPoly (n + 1)) - jLaurentSinPoly n

/-- Recursive strict integer Laurent polynomial coefficient of `cos x` in the expansion of
`j_n(x)`. -/
def jLaurentCosPoly : ℕ → LaurentPolynomial ℤ
  | 0 => 0
  | 1 => -LaurentPolynomial.T (-1)
  | n + 2 =>
      LaurentPolynomial.C (2 * (n : ℤ) + 3) *
        (LaurentPolynomial.T (-1) * jLaurentCosPoly (n + 1)) - jLaurentCosPoly n

/-- Base value `jLaurentSinPoly 0 = T (-1)`. -/
@[simp]
theorem jLaurentSinPoly_zero : jLaurentSinPoly 0 = LaurentPolynomial.T (-1) := by
  unfold jLaurentSinPoly
  rfl

/-- First value `jLaurentSinPoly 1 = T (-2)`. -/
@[simp]
theorem jLaurentSinPoly_one : jLaurentSinPoly 1 = LaurentPolynomial.T (-2) := by
  unfold jLaurentSinPoly
  rfl

/-- Recurrence step for `jLaurentSinPoly (n + 2)`. -/
@[simp]
theorem jLaurentSinPoly_add_two (n : ℕ) :
    jLaurentSinPoly (n + 2) =
      LaurentPolynomial.C (2 * (n : ℤ) + 3) *
        (LaurentPolynomial.T (-1) * jLaurentSinPoly (n + 1)) - jLaurentSinPoly n := by
  conv_lhs => unfold jLaurentSinPoly

/-- Base value `jLaurentCosPoly 0 = 0`. -/
@[simp]
theorem jLaurentCosPoly_zero : jLaurentCosPoly 0 = 0 := by
  unfold jLaurentCosPoly
  rfl

/-- First value `jLaurentCosPoly 1 = -T (-1)`. -/
@[simp]
theorem jLaurentCosPoly_one : jLaurentCosPoly 1 = -LaurentPolynomial.T (-1) := by
  unfold jLaurentCosPoly
  rfl

/-- Recurrence step for `jLaurentCosPoly (n + 2)`. -/
@[simp]
theorem jLaurentCosPoly_add_two (n : ℕ) :
    jLaurentCosPoly (n + 2) =
      LaurentPolynomial.C (2 * (n : ℤ) + 3) *
        (LaurentPolynomial.T (-1) * jLaurentCosPoly (n + 1)) - jLaurentCosPoly n := by
  conv_lhs => unfold jLaurentCosPoly

/-- For every `n : ℕ`, `jLaurentSinPoly n` is a strict univariate integer Laurent polynomial. -/
theorem isStrictLaurentPoly_jLaurentSinPoly (n : ℕ) :
    IsStrictLaurentPoly (jLaurentSinPoly n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact isStrictLaurentPoly_T_neg_succ 0
  | one => exact isStrictLaurentPoly_T_neg_succ 1
  | more k ih0 ih1 =>
      rw [jLaurentSinPoly_add_two]
      exact isStrictLaurentPoly_sub
        (isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_one_mul ih1)) ih0

/-- For every `n : ℕ`, `jLaurentCosPoly n` is a strict univariate integer Laurent polynomial. -/
theorem isStrictLaurentPoly_jLaurentCosPoly (n : ℕ) :
    IsStrictLaurentPoly (jLaurentCosPoly n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact isStrictLaurentPoly_zero
  | one => exact isStrictLaurentPoly_neg (isStrictLaurentPoly_T_neg_succ 0)
  | more k ih0 ih1 =>
      rw [jLaurentCosPoly_add_two]
      exact isStrictLaurentPoly_sub
        (isStrictLaurentPoly_C_mul _ (isStrictLaurentPoly_T_neg_one_mul ih1)) ih0

/-- **Table 3 strict Laurent sin-cos expansion**: for every `n : ℕ` and `x ≠ 0`,
`j_n(x) = evalLaurentReal (jLaurentSinPoly n) x * sin x +`
`evalLaurentReal (jLaurentCosPoly n) x * cos x`. -/
theorem sphericalBesselJ_eq_evalLaurentReal (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ n x =
      evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly n) x * Real.cos x := by
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [Real.sphericalBesselJ_zero_eq hx, jLaurentSinPoly_zero, jLaurentCosPoly_zero,
        evalLaurentReal_zero, zero_mul, add_zero, evalLaurentReal_T, zpow_neg_one,
        div_eq_inv_mul]
  | one =>
      rw [Real.sphericalBesselJ_one_eq hx, jLaurentSinPoly_one, jLaurentCosPoly_one,
        evalLaurentReal_neg, evalLaurentReal_T, evalLaurentReal_T]
      have h2 : (-2 : ℤ) = -((1 + 1 : ℕ) : ℤ) := by norm_num
      rw [h2, zpow_neg, zpow_natCast, zpow_neg_one]
      ring
  | more k ih0 ih1 =>
      rw [sphericalBesselJ_recurrence k hx, ih0, ih1, jLaurentSinPoly_add_two,
        jLaurentCosPoly_add_two, evalLaurentReal_sub, evalLaurentReal_sub,
        evalLaurentReal_C_mul, evalLaurentReal_C_mul, evalLaurentReal_T_neg_one_mul _ hx,
        evalLaurentReal_T_neg_one_mul _ hx]
      push_cast
      ring

/-- Table 3 origin value for `n = 0`: `j_0(0) = 1`. -/
theorem sphericalBesselJ_zero_at_zero : Real.sphericalBesselJ 0 0 = 1 :=
  Real.sphericalBesselJ_zero_arg

/-- Table 3 origin value for `n + 1`: `j_{n+1}(0) = 0`. -/
theorem sphericalBesselJ_succ_at_zero (n : ℕ) : Real.sphericalBesselJ (n + 1) 0 = 0 :=
  Real.sphericalBesselJ_succ_zero_arg n

/-- **Table 3 closed form (`n = 0`)**: `j_0(x) = sin x / x` for `x ≠ 0`. -/
theorem sphericalBesselJ_zero_closed_form {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ 0 x = Real.sin x / x :=
  Real.sphericalBesselJ_zero_eq hx

/-- **Table 3 closed form (`n = 1`)**: `j_1(x) = sin x / x^2 - cos x / x` for `x ≠ 0`. -/
theorem sphericalBesselJ_one_closed_form {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ 1 x = Real.sin x / x ^ 2 - Real.cos x / x :=
  Real.sphericalBesselJ_one_eq hx

/-- **Table 3 closed form (`n = 2`)**:
`j_2(x) = (3 / x^3 - 1 / x) * sin x - (3 / x^2) * cos x` for `x ≠ 0`. -/
theorem sphericalBesselJ_two_closed_form {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ 2 x =
      (3 / x ^ 3 - 1 / x) * Real.sin x - (3 / x ^ 2) * Real.cos x := by
  rw [sphericalBesselJ_recurrence 0 hx, sphericalBesselJ_one_closed_form hx,
    sphericalBesselJ_zero_closed_form hx]
  field_simp [hx]
  ring

/-- **Table 3 closed form (`n = 3`)**:
`j_3(x) = (15 / x^4 - 6 / x^2) * sin x + (-15 / x^3 + 1 / x) * cos x` for `x ≠ 0`
(correcting the sign of the `sin x` term in Table 3 of `arXiv:2207.00707v4`). -/
theorem sphericalBesselJ_three_closed_form {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ 3 x =
      (15 / x ^ 4 - 6 / x ^ 2) * Real.sin x + (-15 / x ^ 3 + 1 / x) * Real.cos x := by
  rw [sphericalBesselJ_recurrence 1 hx, sphericalBesselJ_two_closed_form hx,
    sphericalBesselJ_one_closed_form hx]
  field_simp [hx]
  ring

/-- Piecewise closed form for `j_0(x)` on all of `ℝ` (Table 3, row `n = 0`). -/
theorem sphericalBesselJ_zero_piecewise (x : ℝ) :
    Real.sphericalBesselJ 0 x = if x = 0 then 1 else Real.sin x / x := by
  split_ifs with hx
  · subst hx; exact sphericalBesselJ_zero_at_zero
  · exact sphericalBesselJ_zero_closed_form hx

/-- Piecewise closed form for `j_1(x)` on all of `ℝ` (Table 3, row `n = 1`). -/
theorem sphericalBesselJ_one_piecewise (x : ℝ) :
    Real.sphericalBesselJ 1 x = if x = 0 then 0 else Real.sin x / x ^ 2 - Real.cos x / x := by
  split_ifs with hx
  · subst hx; exact sphericalBesselJ_succ_at_zero 0
  · exact sphericalBesselJ_one_closed_form hx

/-- Piecewise closed form for `j_2(x)` on all of `ℝ` (Table 3, row `n = 2`). -/
theorem sphericalBesselJ_two_piecewise (x : ℝ) :
    Real.sphericalBesselJ 2 x =
      if x = 0 then 0 else (3 / x ^ 3 - 1 / x) * Real.sin x - (3 / x ^ 2) * Real.cos x := by
  split_ifs with hx
  · subst hx; exact sphericalBesselJ_succ_at_zero 1
  · exact sphericalBesselJ_two_closed_form hx

/-- Piecewise closed form for `j_3(x)` on all of `ℝ` (Table 3, row `n = 3`). -/
theorem sphericalBesselJ_three_piecewise (x : ℝ) :
    Real.sphericalBesselJ 3 x =
      if x = 0 then 0
      else (15 / x ^ 4 - 6 / x ^ 2) * Real.sin x + (-15 / x ^ 3 + 1 / x) * Real.cos x := by
  split_ifs with hx
  · subst hx; exact sphericalBesselJ_succ_at_zero 2
  · exact sphericalBesselJ_three_closed_form hx

/-! ### Proposition 2 (`eq:jnOfxeqc0`, Equation (9)) -/

/-- For `x ≠ 0`, the row-`n` strict Laurent sin-cos equation equals `j_n(x) = c₀`. -/
theorem strictLaurentSinCos_eq_iff_sphericalBesselJ_eq (n : ℕ) {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly n) x * Real.cos x = c₀ ↔
      Real.sphericalBesselJ n x = c₀ := by
  rw [← sphericalBesselJ_eq_evalLaurentReal n hx]

/-- **Proposition 2 (Equation (9))**: on any domain `D ⊆ {x : ℝ | x ≠ 0}` covered by intervals
`I : ℤ → Set ℝ` on each of which `Real.sphericalBesselJ n` is injective, a point `x ∈ D` solves
the strict Laurent sin-cos equation `p(x) sin x + q(x) cos x = c₀` if and only if there exists
a branch `b : ℤ` such that `c₀ ∈ Real.sphericalBesselJ n '' I b` and
`x = branchInverse (Real.sphericalBesselJ n) (I b) c₀`. -/
theorem prop2_strictLaurentSinCos_eq_iff_exists_branch (n : ℕ)
    {D : Set ℝ} {I : ℤ → Set ℝ} (hD : ∀ x ∈ D, x ≠ 0) (hcov : D ⊆ ⋃ b : ℤ, I b)
    (hinj : ∀ b : ℤ, Set.InjOn (Real.sphericalBesselJ n) (I b)) {x c₀ : ℝ} (hxD : x ∈ D) :
    evalLaurentReal (jLaurentSinPoly n) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly n) x * Real.cos x = c₀ ↔
      ∃ b : ℤ, c₀ ∈ Real.sphericalBesselJ n '' I b ∧
        x = branchInverse (Real.sphericalBesselJ n) (I b) c₀ := by
  rw [strictLaurentSinCos_eq_iff_sphericalBesselJ_eq n (hD x hxD)]
  exact mem_domain_and_eq_iff_exists_branch hcov hinj hxD

/-- When the branch intervals `I b` for `Real.sphericalBesselJ n` are pairwise disjoint, any
solution represented via `branchInverse` comes from a unique branch index `b`. -/
theorem prop2_unique_branch_of_pairwise_disjoint (n : ℕ) {I : ℤ → Set ℝ}
    (hdisj : ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (I b₁) (I b₂)) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ Real.sphericalBesselJ n '' I b₁) (hc₂ : c₀ ∈ Real.sphericalBesselJ n '' I b₂)
    (heq : branchInverse (Real.sphericalBesselJ n) (I b₁) c₀ =
      branchInverse (Real.sphericalBesselJ n) (I b₂) c₀) :
    b₁ = b₂ :=
  unique_branch_of_pairwise_disjoint hdisj hc₁ hc₂ heq

/-! ### Private Taylor polynomial bounds for numerical root enclosures -/

private lemma pos_of_hasDerivAt_pos_Ioi {f f' : ℝ → ℝ} (hf : Continuous f)
    (hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf0 : f 0 = 0)
    (hpos : ∀ s : ℝ, 0 < s → 0 < f' s) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hderiv s).deriv]
    exact hpos s hs
  simpa [hf0] using hmono (by simp) ht.le ht

private lemma cos_lt_taylor4 {t : ℝ} (ht : 0 < t) :
    Real.cos t < 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_Ioi (by fun_prop)
    (fun s ↦ (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s))).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (Real.sin_gt_sub_cube hs)) ht

private lemma sin_lt_taylor5 {t : ℝ} (ht : 0 < t) :
    Real.sin t < t - t ^ 3 / 6 + t ^ 5 / 120 :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_Ioi (by fun_prop)
    (fun s ↦ ((((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (cos_lt_taylor4 hs)) ht

private lemma taylor6_lt_cos {t : ℝ} (ht : 0 < t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 < Real.cos t :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_Ioi (by fun_prop)
    (fun s ↦ ((Real.hasDerivAt_cos s).sub
      (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub
        ((hasDerivAt_pow 6 s).div_const 720)))).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (sin_lt_taylor5 hs)) ht

private lemma taylor7_lt_sin {t : ℝ} (ht : 0 < t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 < Real.sin t :=
  sub_pos.mp <| pos_of_hasDerivAt_pos_Ioi (by fun_prop)
    (fun s ↦ ((Real.hasDerivAt_sin s).sub
      (((((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub
        ((hasDerivAt_pow 7 s).div_const 5040)))).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring))
    (by simp) (fun _ hs ↦ sub_pos.mpr (taylor6_lt_cos hs)) ht

/-! ### Worked Example 1: `sin x = (1 / 2) * x` (Equation (7), OEIS A199460) -/

/-- **Equation (7)**: for `x ≠ 0`, `sin x = (1 / 2) * x` is equivalent to `j_0(x) = 1 / 2`. -/
theorem sin_eq_half_mul_iff_sphericalBesselJ_zero_eq {x : ℝ} (hx : x ≠ 0) :
    Real.sin x = (1 / 2) * x ↔ Real.sphericalBesselJ 0 x = 1 / 2 := by
  rw [Real.sphericalBesselJ_zero_eq hx, div_eq_iff hx]

private lemma x_mul_cos_sub_sin_neg {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 4) :
    x * Real.cos x - Real.sin x < 0 := by
  rcases le_or_gt x Real.pi with hxpi | hxpi
  · let g : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t
    have hderiv : ∀ t : ℝ, deriv g t = -t * Real.sin t := by
      intro t
      have hd : HasDerivAt g (-t * Real.sin t) t := by
        refine (((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub
          (Real.hasDerivAt_sin t)).congr_deriv ?_
        ring
      exact hd.deriv
    have hanti : StrictAntiOn g (Icc 0 Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [hderiv t]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht.1)
        (Real.sin_pos_of_mem_Ioo ⟨ht.1, ht.2⟩)
    have h0 : g x < g 0 := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hxpi⟩ hx0
    dsimp only [g] at h0
    simp only [zero_mul, Real.sin_zero, sub_self] at h0
    exact h0
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsub0 : 0 ≤ x - Real.pi := sub_nonneg.mpr hxpi.le
    have hsub_le : x - Real.pi ≤ Real.pi / 3 := by linarith
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos (x - Real.pi) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hsub0, hsub_le.trans (by linarith)⟩
        ⟨by positivity, by linarith⟩ hsub_le
    rw [Real.cos_pi_div_three, Real.cos_sub_pi] at hcos_ge
    have hsin_ge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    nlinarith

/-- On `[0, 4]` (containing branch `1`), `Real.sphericalBesselJ 0` is strictly decreasing. -/
theorem strictAntiOn_sphericalBesselJ_zero_Icc :
    StrictAntiOn (Real.sphericalBesselJ 0) (Icc 0 4) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 4)
    (Real.continuous_sphericalBesselJ 0).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [Real.deriv_sphericalBesselJ 0 hx.1.ne', Nat.cast_zero, zero_div, zero_mul, zero_sub,
    Real.sphericalBesselJ_one_eq hx.1.ne']
  have hnum : x * Real.cos x - Real.sin x < 0 := x_mul_cos_sub_sin_neg hx.1 hx.2.le
  have hden : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have heq : -(Real.sin x / x ^ 2 - Real.cos x / x) = (x * Real.cos x - Real.sin x) / x ^ 2 := by
    field_simp [hx.1.ne']
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos hnum hden

/-- On `(0, 4)` (branch `1`), `Real.sphericalBesselJ 0` is strictly decreasing. -/
theorem strictAntiOn_sphericalBesselJ_zero_Ioo :
    StrictAntiOn (Real.sphericalBesselJ 0) (Ioo 0 4) :=
  strictAntiOn_sphericalBesselJ_zero_Icc.mono Ioo_subset_Icc_self

/-- On `[-4, 0]` (containing branch `0`), `Real.sphericalBesselJ 0` is strictly increasing. -/
theorem strictMonoOn_sphericalBesselJ_zero_Icc :
    StrictMonoOn (Real.sphericalBesselJ 0) (Icc (-4) 0) := by
  intro x hx y hy hxy
  have h0 : Real.sphericalBesselJ 0 (-x) = Real.sphericalBesselJ 0 x := by
    simpa using sphericalBesselJ_neg 0 x
  have h1 : Real.sphericalBesselJ 0 (-y) = Real.sphericalBesselJ 0 y := by
    simpa using sphericalBesselJ_neg 0 y
  rw [← h0, ← h1]
  exact strictAntiOn_sphericalBesselJ_zero_Icc ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)

/-- On `(-4, 0]` (branch `0`), `Real.sphericalBesselJ 0` is strictly increasing. -/
theorem strictMonoOn_sphericalBesselJ_zero_Ioc :
    StrictMonoOn (Real.sphericalBesselJ 0) (Ioc (-4) 0) :=
  strictMonoOn_sphericalBesselJ_zero_Icc.mono Ioc_subset_Icc_self

private lemma half_lt_sphericalBesselJ_zero_left :
    (1 / 2 : ℝ) < Real.sphericalBesselJ 0 (189549 / 100000) := by
  set x₁ : ℝ := 189549 / 100000
  have hx₁ : x₁ ≠ 0 := by norm_num [x₁]
  rw [Real.sphericalBesselJ_zero_eq hx₁, lt_div_iff₀ (by norm_num [x₁])]
  set u : ℝ := x₁ - Real.pi / 2
  have hpi1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hu_lo : (32469367 / 10 ^ 8 : ℝ) < u := by dsimp [u, x₁]; linarith
  have hu_hi : u < (32469368 / 10 ^ 8 : ℝ) := by dsimp [u, x₁]; linarith
  have hu_pos : 0 < u := by linarith
  have hsin_eq : Real.sin x₁ = Real.cos u := by
    have : x₁ = u + Real.pi / 2 := by dsimp [u]; ring
    rw [this, Real.sin_add_pi_div_two]
  have hcos_gt := taylor6_lt_cos hu_pos
  have hu2 : u ^ 2 < (32469368 / 10 ^ 8 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hu_hi hu_pos.le two_ne_zero
  have hu4 : (32469367 / 10 ^ 8 : ℝ) ^ 4 < u ^ 4 :=
    pow_lt_pow_left₀ hu_lo (by positivity) (by omega)
  have hu6 : u ^ 6 < (32469368 / 10 ^ 8 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hu_hi hu_pos.le (by omega)
  rw [hsin_eq]
  norm_num [x₁] at hu2 hu4 hu6 hcos_gt ⊢
  linarith

private lemma sphericalBesselJ_zero_right_lt_half :
    Real.sphericalBesselJ 0 (189550 / 100000) < (1 / 2 : ℝ) := by
  set x₂ : ℝ := 189550 / 100000
  have hx₂ : x₂ ≠ 0 := by norm_num [x₂]
  rw [Real.sphericalBesselJ_zero_eq hx₂, div_lt_iff₀ (by norm_num [x₂])]
  set u : ℝ := x₂ - Real.pi / 2
  have hpi1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hu_lo : (32470367 / 10 ^ 8 : ℝ) < u := by dsimp [u, x₂]; linarith
  have hu_hi : u < (32470368 / 10 ^ 8 : ℝ) := by dsimp [u, x₂]; linarith
  have hu_pos : 0 < u := by linarith
  have hsin_eq : Real.sin x₂ = Real.cos u := by
    have : x₂ = u + Real.pi / 2 := by dsimp [u]; ring
    rw [this, Real.sin_add_pi_div_two]
  have hcos_lt := cos_lt_taylor4 hu_pos
  have hu2 : (32470367 / 10 ^ 8 : ℝ) ^ 2 < u ^ 2 :=
    pow_lt_pow_left₀ hu_lo (by positivity) two_ne_zero
  have hu4 : u ^ 4 < (32470368 / 10 ^ 8 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hu_hi hu_pos.le (by omega)
  rw [hsin_eq]
  norm_num [x₂] at hu2 hu4 hcos_lt ⊢
  linarith

/-- Existence and uniqueness of the positive solution to `sin x = (1 / 2) * x` (OEIS A199460). -/
theorem exists_unique_sincHalfRootPos :
    ∃! x : ℝ, 0 < x ∧ Real.sin x = (1 / 2) * x := by
  have hivt := intermediate_value_Ioo' (a := 189549 / 100000) (b := 189550 / 100000)
    (by norm_num) (Real.continuous_sphericalBesselJ 0).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt
    ⟨sphericalBesselJ_zero_right_lt_half, half_lt_sphericalBesselJ_zero_left⟩
  have hr_pos : 0 < r := lt_trans (by norm_num) hr_mem.1
  refine ⟨r, ⟨hr_pos, (sin_eq_half_mul_iff_sphericalBesselJ_zero_eq hr_pos.ne').mpr hr_eq⟩, ?_⟩
  intro y ⟨hy_pos, hy_eq⟩
  have hy_lt4 : y < 4 := by
    by_contra hge
    push Not at hge
    have := Real.sin_le_one y
    linarith
  have hy_j0 := (sin_eq_half_mul_iff_sphericalBesselJ_zero_eq hy_pos.ne').mp hy_eq
  exact strictAntiOn_sphericalBesselJ_zero_Ioo.injOn
    ⟨hy_pos, hy_lt4⟩ ⟨hr_pos, lt_trans hr_mem.2 (by norm_num)⟩ (hy_j0.trans hr_eq.symm)

/-- The unique positive solution `sincHalfRootPos ≈ 1.89549` (OEIS A199460) to
`sin x = (1 / 2) * x`. -/
def sincHalfRootPos : ℝ :=
  Classical.choose exists_unique_sincHalfRootPos

/-- `sincHalfRootPos` is strictly positive. -/
theorem sincHalfRootPos_pos : 0 < sincHalfRootPos :=
  (Classical.choose_spec exists_unique_sincHalfRootPos).1.1

/-- `sincHalfRootPos` solves `sin x = (1 / 2) * x`. -/
theorem sin_sincHalfRootPos : Real.sin sincHalfRootPos = (1 / 2) * sincHalfRootPos :=
  (Classical.choose_spec exists_unique_sincHalfRootPos).1.2

/-- `sincHalfRootPos` solves `j_0(x) = 1 / 2`. -/
theorem sphericalBesselJ_zero_sincHalfRootPos :
    Real.sphericalBesselJ 0 sincHalfRootPos = 1 / 2 :=
  (sin_eq_half_mul_iff_sphericalBesselJ_zero_eq sincHalfRootPos_pos.ne').mp sin_sincHalfRootPos

/-- Uniqueness among positive reals: any `x > 0` with `sin x = (1 / 2) * x` equals
`sincHalfRootPos`. -/
theorem sincHalfRootPos_unique {x : ℝ} (hx : 0 < x) (h : Real.sin x = (1 / 2) * x) :
    x = sincHalfRootPos :=
  (Classical.choose_spec exists_unique_sincHalfRootPos).2 x ⟨hx, h⟩

/-- Numerical enclosure `1.89549 < sincHalfRootPos < 1.89550`. -/
theorem sincHalfRootPos_mem_Ioo :
    sincHalfRootPos ∈ Ioo (189549 / 100000) (189550 / 100000) := by
  have hivt := intermediate_value_Ioo' (a := 189549 / 100000) (b := 189550 / 100000)
    (by norm_num) (Real.continuous_sphericalBesselJ 0).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt
    ⟨sphericalBesselJ_zero_right_lt_half, half_lt_sphericalBesselJ_zero_left⟩
  have hr_pos : 0 < r := lt_trans (by norm_num) hr_mem.1
  have hr_unique := sincHalfRootPos_unique hr_pos
    ((sin_eq_half_mul_iff_sphericalBesselJ_zero_eq hr_pos.ne').mpr hr_eq)
  rwa [← hr_unique]

/-- Exact closed form on branch `b = 1` of `j_0`:
`sincHalfRootPos = branchInverse (Real.sphericalBesselJ 0) (Ioo 0 4) (1 / 2)`. -/
theorem sincHalfRootPos_eq_branchInverse :
    sincHalfRootPos = branchInverse (Real.sphericalBesselJ 0) (Ioo 0 4) (1 / 2) := by
  have hmem : sincHalfRootPos ∈ Ioo (0 : ℝ) 4 :=
    ⟨sincHalfRootPos_pos, lt_trans sincHalfRootPos_mem_Ioo.2 (by norm_num)⟩
  symm
  exact (branchInverse_eq_iff_of_strictAntiOn strictAntiOn_sphericalBesselJ_zero_Ioo
    ⟨sincHalfRootPos, hmem, sphericalBesselJ_zero_sincHalfRootPos⟩ hmem).mpr
    sphericalBesselJ_zero_sincHalfRootPos

/-- The unique negative solution `sincHalfRootNeg = -sincHalfRootPos ≈ -1.89549` to
`sin x = (1 / 2) * x`. -/
def sincHalfRootNeg : ℝ :=
  -sincHalfRootPos

/-- `sincHalfRootNeg` is strictly negative. -/
theorem sincHalfRootNeg_neg : sincHalfRootNeg < 0 :=
  neg_lt_zero.mpr sincHalfRootPos_pos

/-- `sincHalfRootNeg` solves `sin x = (1 / 2) * x`. -/
theorem sin_sincHalfRootNeg : Real.sin sincHalfRootNeg = (1 / 2) * sincHalfRootNeg := by
  simp only [sincHalfRootNeg, Real.sin_neg, sin_sincHalfRootPos]
  ring

/-- `sincHalfRootNeg` solves `j_0(x) = 1 / 2`. -/
theorem sphericalBesselJ_zero_sincHalfRootNeg :
    Real.sphericalBesselJ 0 sincHalfRootNeg = 1 / 2 := by
  rw [sincHalfRootNeg, show Real.sphericalBesselJ 0 (-sincHalfRootPos) =
      Real.sphericalBesselJ 0 sincHalfRootPos by simpa using sphericalBesselJ_neg 0 sincHalfRootPos]
  exact sphericalBesselJ_zero_sincHalfRootPos

/-- Numerical enclosure `-1.89550 < sincHalfRootNeg < -1.89549`. -/
theorem sincHalfRootNeg_mem_Ioo :
    sincHalfRootNeg ∈ Ioo (-(189550 / 100000)) (-(189549 / 100000)) :=
  ⟨neg_lt_neg sincHalfRootPos_mem_Ioo.2, neg_lt_neg sincHalfRootPos_mem_Ioo.1⟩

/-- Uniqueness among negative reals: any `x < 0` with `sin x = (1 / 2) * x` equals
`sincHalfRootNeg`. -/
theorem sincHalfRootNeg_unique {x : ℝ} (hx : x < 0) (h : Real.sin x = (1 / 2) * x) :
    x = sincHalfRootNeg := by
  have hneg : Real.sin (-x) = (1 / 2) * (-x) := by
    rw [Real.sin_neg, h]
    ring
  have hpos := sincHalfRootPos_unique (neg_pos.mpr hx) hneg
  linarith [show sincHalfRootNeg = -sincHalfRootPos from rfl]

/-- Exact closed form on branch `b = 0` of `j_0`:
`sincHalfRootNeg = branchInverse (Real.sphericalBesselJ 0) (Ioc (-4) 0) (1 / 2)`. -/
theorem sincHalfRootNeg_eq_branchInverse :
    sincHalfRootNeg = branchInverse (Real.sphericalBesselJ 0) (Ioc (-4) 0) (1 / 2) := by
  have hmem : sincHalfRootNeg ∈ Ioc (-4 : ℝ) 0 :=
    ⟨lt_trans (by norm_num) sincHalfRootNeg_mem_Ioo.1, sincHalfRootNeg_neg.le⟩
  symm
  exact (branchInverse_eq_iff_of_strictMonoOn strictMonoOn_sphericalBesselJ_zero_Ioc
    ⟨sincHalfRootNeg, hmem, sphericalBesselJ_zero_sincHalfRootNeg⟩ hmem).mpr
    sphericalBesselJ_zero_sincHalfRootNeg

/-- Complete real solution set of `sin x = (1 / 2) * x`: the three roots are `0`,
`sincHalfRootPos`, and `sincHalfRootNeg`. -/
theorem sin_eq_half_mul_iff_three_solutions (x : ℝ) :
    Real.sin x = (1 / 2) * x ↔
      x = 0 ∨ x = sincHalfRootPos ∨ x = sincHalfRootNeg := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact Or.inr (Or.inr (sincHalfRootNeg_unique hx h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (sincHalfRootPos_unique hx h))
  · rintro (rfl | rfl | rfl)
    · simp
    · exact sin_sincHalfRootPos
    · exact sin_sincHalfRootNeg

/-- **Equation (8) boundary regime (`|c₀| ≥ 1`)**: when `1 ≤ |c₀|`, `x = 0` is the unique real
solution to `sin x = c₀ * x`. -/
theorem sin_eq_mul_iff_zero_of_one_le_abs {c₀ : ℝ} (hc : 1 ≤ |c₀|) (x : ℝ) :
    Real.sin x = c₀ * x ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hlt : |Real.sin x| < |x| := Real.abs_sin_lt_abs hx
    have hge : |x| ≤ |c₀ * x| := by
      calc |x| = 1 * |x| := (one_mul _).symm
        _ ≤ |c₀| * |x| := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
        _ = |c₀ * x| := (abs_mul c₀ x).symm
    rw [h] at hlt
    linarith
  · rintro rfl
    simp

/-- **Equation (8) zero-slope regime (`c₀ = 0`)**: the real solutions of `sin x = 0 * x` are the
countably infinite integer multiples `k * π`. -/
theorem sin_eq_zero_mul_iff (x : ℝ) :
    Real.sin x = 0 * x ↔ ∃ k : ℤ, x = k * Real.pi := by
  rw [zero_mul, Real.sin_eq_zero_iff]
  exact exists_congr fun _ ↦ eq_comm

/-! ### Worked Example 2: `tan x - x = 0` (Equations (10)–(11), OEIS A115365) -/

/-- **Equations (10)–(11)**: for `x ≠ 0` with `cos x ≠ 0`, `tan x - x = 0` is equivalent to
`j_1(x) = 0`. -/
theorem tan_sub_self_eq_zero_iff_sphericalBesselJ_one_eq_zero {x : ℝ} (hx : x ≠ 0)
    (hcos : Real.cos x ≠ 0) :
    Real.tan x - x = 0 ↔ Real.sphericalBesselJ 1 x = 0 := by
  rw [Real.sphericalBesselJ_one_eq hx, Real.tan_eq_sin_div_cos, sub_eq_zero, sub_eq_zero,
    div_eq_iff hcos, div_eq_div_iff (pow_ne_zero 2 hx) hx]
  constructor
  · intro h
    calc Real.sin x * x = (x * Real.cos x) * x := by rw [h]
      _ = Real.cos x * x ^ 2 := by ring
  · intro h
    have hmul : (Real.sin x - x * Real.cos x) * x = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx)

/-- Any nonzero zero of `j_1` satisfies `cos x ≠ 0`. -/
theorem cos_ne_zero_of_sphericalBesselJ_one_eq_zero {x : ℝ} (hx : x ≠ 0)
    (h1 : Real.sphericalBesselJ 1 x = 0) :
    Real.cos x ≠ 0 := by
  intro hcos
  rw [Real.sphericalBesselJ_one_eq hx, hcos, zero_div, sub_zero, div_eq_zero_iff] at h1
  have hsin : Real.sin x = 0 := h1.resolve_right (pow_ne_zero 2 hx)
  have hsq := Real.sin_sq_add_cos_sq x
  rw [hsin, hcos] at hsq
  norm_num at hsq

/-- On `(0, π]`, `Real.sphericalBesselJ 1 x > 0`. -/
theorem sphericalBesselJ_one_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc 0 Real.pi) :
    0 < Real.sphericalBesselJ 1 x := by
  rw [Real.sphericalBesselJ_one_eq hx.1.ne']
  have hnum : 0 < Real.sin x - x * Real.cos x :=
    sub_pos.mpr (sub_neg.mp (x_mul_cos_sub_sin_neg hx.1 (hx.2.trans Real.pi_lt_four.le)))
  have heq : Real.sin x / x ^ 2 - Real.cos x / x = (Real.sin x - x * Real.cos x) / x ^ 2 := by
    field_simp [hx.1.ne']
  rw [heq]
  exact div_pos hnum (sq_pos_of_pos hx.1)

private lemma deriv_sphericalBesselJ_one_neg {x : ℝ} (hx3 : 3 < x) (hx5 : x < 5) :
    deriv (Real.sphericalBesselJ 1) x < 0 := by
  have hx0 : x ≠ 0 := by linarith
  rw [Real.deriv_sphericalBesselJ_succ 0 hx0, Nat.cast_zero, zero_add,
    Real.sphericalBesselJ_zero_eq hx0, Real.sphericalBesselJ_one_eq hx0]
  have heq : Real.sin x / x - 2 / x * (Real.sin x / x ^ 2 - Real.cos x / x) =
      ((x ^ 2 - 2) * Real.sin x + 2 * x * Real.cos x) / x ^ 3 := by
    field_simp [hx0]
    ring
  rw [heq]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (by linarith) 3)
  rcases le_or_gt x Real.pi with hxpi | hxpi
  · have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hsin_le : Real.sin x ≤ (15 / 100 : ℝ) := by
      rw [← Real.sin_pi_sub]
      exact (Real.sin_le (by linarith)).trans (by linarith)
    have hcos_le : Real.cos x ≤ Real.cos 3 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, hxpi⟩ hx3.le
    have hcos3 : Real.cos 3 < -(98 / 100 : ℝ) := by
      have hu : 0 < Real.pi - 3 := by linarith
      have hcos_pi : Real.cos 3 = -Real.cos (Real.pi - 3) := by
        rw [Real.cos_pi_sub, neg_neg]
      rw [hcos_pi]
      have h1 := Real.one_sub_sq_div_two_lt_cos hu.ne'
      nlinarith
    have hsin_nonneg : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hxpi
    have hxsq : x ^ 2 - 2 ≤ 8 := by nlinarith
    nlinarith
  · rcases le_or_gt x (9 / 2 : ℝ) with hx45 | hx45
    · have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsin_le : Real.sin x ≤ 0 := by
        have hsin_nonneg : 0 ≤ Real.sin (x - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsin_eq : Real.sin x = -Real.sin (x - Real.pi) := by
          rw [Real.sin_sub_pi, neg_neg]
        linarith
      have hsub_pos : 0 < x - Real.pi := sub_pos.mpr hxpi
      have hsub_lt : x - Real.pi < Real.pi / 2 := by linarith
      have hcos_neg : Real.cos x < 0 := by
        rw [← neg_pos, ← Real.cos_sub_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hsub_lt⟩
      have hxsq_pos : 0 < x ^ 2 - 2 := by nlinarith
      nlinarith
    · have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hsub_ge : (135 / 100 : ℝ) ≤ x - Real.pi := by linarith
      have hsub_le : x - Real.pi ≤ (186 / 100 : ℝ) := by linarith
      have hsin_sub_gt : (95 / 100 : ℝ) < Real.sin (x - Real.pi) := by
        set w : ℝ := Real.pi / 2 - (x - Real.pi)
        have hw_lo : -(3 / 10 : ℝ) < w := by dsimp [w]; linarith
        have hw_hi : w < (3 / 10 : ℝ) := by dsimp [w]; linarith
        have hw_sq : w ^ 2 ≤ (9 / 100 : ℝ) := by nlinarith
        have hsin_w : Real.sin (x - Real.pi) = Real.cos w := by
          have : x - Real.pi = Real.pi / 2 - w := by dsimp [w]; ring
          rw [this, Real.sin_pi_div_two_sub]
        rw [hsin_w]
        have h1 := Real.one_sub_sq_div_two_le_cos (x := w)
        linarith
      have hsin_lt : Real.sin x < -(95 / 100 : ℝ) := by
        have : Real.sin x = -Real.sin (x - Real.pi) := by rw [Real.sin_sub_pi, neg_neg]
        linarith
      have hxsq_ge : (1825 / 100 : ℝ) ≤ x ^ 2 - 2 := by nlinarith
      have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
      nlinarith

/-- On `[3, 5]` (containing branch `2`), `Real.sphericalBesselJ 1` is strictly decreasing. -/
theorem strictAntiOn_sphericalBesselJ_one_Icc :
    StrictAntiOn (Real.sphericalBesselJ 1) (Icc 3 5) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 3 5)
    (Real.continuous_sphericalBesselJ 1).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_sphericalBesselJ_one_neg hx.1 hx.2

/-- On `(3, 5)` (branch `2`), `Real.sphericalBesselJ 1` is strictly decreasing. -/
theorem strictAntiOn_sphericalBesselJ_one_Ioo :
    StrictAntiOn (Real.sphericalBesselJ 1) (Ioo 3 5) :=
  strictAntiOn_sphericalBesselJ_one_Icc.mono Ioo_subset_Icc_self

private lemma sphericalBesselJ_one_left_pos :
    (0 : ℝ) < Real.sphericalBesselJ 1 (449340 / 100000) := by
  set x₃ : ℝ := 449340 / 100000
  have hx₃ : x₃ ≠ 0 := by norm_num [x₃]
  rw [Real.sphericalBesselJ_one_eq hx₃]
  have heq : Real.sin x₃ / x₃ ^ 2 - Real.cos x₃ / x₃ =
      (Real.sin x₃ - x₃ * Real.cos x₃) / x₃ ^ 2 := by
    field_simp [hx₃]
  rw [heq]
  refine div_pos ?_ (by norm_num [x₃])
  set v : ℝ := 3 * Real.pi / 2 - x₃
  have hpi1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hv_lo : (21898898 / 10 ^ 8 : ℝ) < v := by dsimp [v, x₃]; linarith
  have hv_hi : v < (21898899 / 10 ^ 8 : ℝ) := by dsimp [v, x₃]; linarith
  have hv_pos : 0 < v := by linarith
  have hx_eq : x₃ = (Real.pi / 2 - v) + Real.pi := by dsimp [v]; ring
  have hsin_eq : Real.sin x₃ = -Real.cos v := by
    rw [hx_eq, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos x₃ = -Real.sin v := by
    rw [hx_eq, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_gt := taylor7_lt_sin hv_pos
  have hcos_lt := cos_lt_taylor4 hv_pos
  have hv2 : (21898898 / 10 ^ 8 : ℝ) ^ 2 < v ^ 2 :=
    pow_lt_pow_left₀ hv_lo (by positivity) two_ne_zero
  have hv3 : v ^ 3 < (21898899 / 10 ^ 8 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le (by omega)
  have hv4 : v ^ 4 < (21898899 / 10 ^ 8 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le (by omega)
  have hv5 : (21898898 / 10 ^ 8 : ℝ) ^ 5 < v ^ 5 :=
    pow_lt_pow_left₀ hv_lo (by positivity) (by omega)
  have hv7 : v ^ 7 < (21898899 / 10 ^ 8 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le (by omega)
  rw [hsin_eq, hcos_eq]
  norm_num [x₃] at hv2 hv3 hv4 hv5 hv7 hsin_gt hcos_lt ⊢
  linarith

private lemma sphericalBesselJ_one_right_neg :
    Real.sphericalBesselJ 1 (449342 / 100000) < (0 : ℝ) := by
  set x₄ : ℝ := 449342 / 100000
  have hx₄ : x₄ ≠ 0 := by norm_num [x₄]
  rw [Real.sphericalBesselJ_one_eq hx₄]
  have heq : Real.sin x₄ / x₄ ^ 2 - Real.cos x₄ / x₄ =
      (Real.sin x₄ - x₄ * Real.cos x₄) / x₄ ^ 2 := by
    field_simp [hx₄]
  rw [heq]
  refine div_neg_of_neg_of_pos ?_ (by norm_num [x₄])
  set v : ℝ := 3 * Real.pi / 2 - x₄
  have hpi1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hv_lo : (21896898 / 10 ^ 8 : ℝ) < v := by dsimp [v, x₄]; linarith
  have hv_hi : v < (21896899 / 10 ^ 8 : ℝ) := by dsimp [v, x₄]; linarith
  have hv_pos : 0 < v := by linarith
  have hx_eq : x₄ = (Real.pi / 2 - v) + Real.pi := by dsimp [v]; ring
  have hsin_eq : Real.sin x₄ = -Real.cos v := by
    rw [hx_eq, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos x₄ = -Real.sin v := by
    rw [hx_eq, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hsin_lt := sin_lt_taylor5 hv_pos
  have hcos_gt := taylor6_lt_cos hv_pos
  have hv2 : v ^ 2 < (21896899 / 10 ^ 8 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le two_ne_zero
  have hv3 : (21896898 / 10 ^ 8 : ℝ) ^ 3 < v ^ 3 :=
    pow_lt_pow_left₀ hv_lo (by positivity) (by omega)
  have hv4 : (21896898 / 10 ^ 8 : ℝ) ^ 4 < v ^ 4 :=
    pow_lt_pow_left₀ hv_lo (by positivity) (by omega)
  have hv5 : v ^ 5 < (21896899 / 10 ^ 8 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le (by omega)
  have hv6 : v ^ 6 < (21896899 / 10 ^ 8 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hv_hi hv_pos.le (by omega)
  rw [hsin_eq, hcos_eq]
  norm_num [x₄] at hv2 hv3 hv4 hv5 hv6 hsin_lt hcos_gt ⊢
  linarith

/-- Existence and uniqueness of the root of `j_1(x) = 0` in `(3, 5)` (branch `2`,
OEIS A115365). -/
theorem exists_unique_tanFixedRootPos :
    ∃! x : ℝ, x ∈ Ioo 3 5 ∧ Real.sphericalBesselJ 1 x = 0 := by
  have hivt := intermediate_value_Ioo' (a := 449340 / 100000) (b := 449342 / 100000)
    (by norm_num) (Real.continuous_sphericalBesselJ 1).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt ⟨sphericalBesselJ_one_right_neg, sphericalBesselJ_one_left_pos⟩
  have hr_branch : r ∈ Ioo (3 : ℝ) 5 :=
    ⟨lt_trans (by norm_num) hr_mem.1, lt_trans hr_mem.2 (by norm_num)⟩
  refine ⟨r, ⟨hr_branch, hr_eq⟩, ?_⟩
  intro y ⟨hy_branch, hy_eq⟩
  exact strictAntiOn_sphericalBesselJ_one_Ioo.injOn hy_branch hr_branch (hy_eq.trans hr_eq.symm)

/-- The least positive root `tanFixedRootPos ≈ 4.49341` (OEIS A115365) of `tan x - x = 0` and
`j_1(x) = 0`. -/
def tanFixedRootPos : ℝ :=
  Classical.choose exists_unique_tanFixedRootPos

/-- `tanFixedRootPos` lies in branch `2` (`Ioo 3 5`) of `j_1`. -/
theorem tanFixedRootPos_mem_Ioo_branch : tanFixedRootPos ∈ Ioo 3 5 :=
  (Classical.choose_spec exists_unique_tanFixedRootPos).1.1

/-- `tanFixedRootPos` is strictly positive. -/
theorem tanFixedRootPos_pos : 0 < tanFixedRootPos :=
  lt_trans (by norm_num) tanFixedRootPos_mem_Ioo_branch.1

/-- `tanFixedRootPos` solves `j_1(x) = 0`. -/
theorem sphericalBesselJ_one_tanFixedRootPos :
    Real.sphericalBesselJ 1 tanFixedRootPos = 0 :=
  (Classical.choose_spec exists_unique_tanFixedRootPos).1.2

/-- Numerical enclosure `4.49340 < tanFixedRootPos < 4.49342`. -/
theorem tanFixedRootPos_mem_Ioo :
    tanFixedRootPos ∈ Ioo (449340 / 100000) (449342 / 100000) := by
  have hivt := intermediate_value_Ioo' (a := 449340 / 100000) (b := 449342 / 100000)
    (by norm_num) (Real.continuous_sphericalBesselJ 1).continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := hivt ⟨sphericalBesselJ_one_right_neg, sphericalBesselJ_one_left_pos⟩
  have hr_branch : r ∈ Ioo (3 : ℝ) 5 :=
    ⟨lt_trans (by norm_num) hr_mem.1, lt_trans hr_mem.2 (by norm_num)⟩
  have hr_unique := (Classical.choose_spec exists_unique_tanFixedRootPos).2 r ⟨hr_branch, hr_eq⟩
  have hdef : tanFixedRootPos = Classical.choose exists_unique_tanFixedRootPos := by
    unfold tanFixedRootPos
    rfl
  rw [hdef, ← hr_unique]
  exact hr_mem

/-- `tanFixedRootPos` solves `tan x - x = 0`. -/
theorem tan_sub_tanFixedRootPos :
    Real.tan tanFixedRootPos - tanFixedRootPos = 0 :=
  (tan_sub_self_eq_zero_iff_sphericalBesselJ_one_eq_zero tanFixedRootPos_pos.ne'
    (cos_ne_zero_of_sphericalBesselJ_one_eq_zero tanFixedRootPos_pos.ne'
      sphericalBesselJ_one_tanFixedRootPos)).mpr sphericalBesselJ_one_tanFixedRootPos

/-- Exact closed form on branch `b = 2` of `j_1`:
`tanFixedRootPos = branchInverse (Real.sphericalBesselJ 1) (Ioo 3 5) 0`. -/
theorem tanFixedRootPos_eq_branchInverse :
    tanFixedRootPos = branchInverse (Real.sphericalBesselJ 1) (Ioo 3 5) 0 := by
  symm
  exact (branchInverse_eq_iff_of_strictAntiOn strictAntiOn_sphericalBesselJ_one_Ioo
    ⟨tanFixedRootPos, tanFixedRootPos_mem_Ioo_branch, sphericalBesselJ_one_tanFixedRootPos⟩
    tanFixedRootPos_mem_Ioo_branch).mpr sphericalBesselJ_one_tanFixedRootPos

/-- `tanFixedRootPos` is the least positive root of `j_1(x) = 0`. -/
theorem tanFixedRootPos_least_pos_sphericalBesselJ_one {x : ℝ} (hx : 0 < x)
    (h1 : Real.sphericalBesselJ 1 x = 0) :
    tanFixedRootPos ≤ x := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt x Real.pi with hxpi | hxpi
  · exact (sphericalBesselJ_one_pos_of_mem_Ioc ⟨hx, hxpi⟩).ne' h1
  · have hx3 : 3 < x := lt_trans Real.pi_gt_three hxpi
    have hx5 : x < 5 := lt_trans hlt tanFixedRootPos_mem_Ioo_branch.2
    have hgt : 0 < Real.sphericalBesselJ 1 x := by
      rw [← sphericalBesselJ_one_tanFixedRootPos]
      exact strictAntiOn_sphericalBesselJ_one_Ioo ⟨hx3, hx5⟩ tanFixedRootPos_mem_Ioo_branch hlt
    exact hgt.ne' h1

/-- `tanFixedRootPos` is the least positive root of `tan x - x = 0`. -/
theorem tanFixedRootPos_least_pos_tan_sub_self {x : ℝ} (hx : 0 < x)
    (htan : Real.tan x - x = 0) :
    tanFixedRootPos ≤ x := by
  have hcos : Real.cos x ≠ 0 := by
    intro h0
    rw [Real.tan_eq_sin_div_cos, h0, div_zero, zero_sub, neg_eq_zero] at htan
    exact hx.ne' htan
  exact tanFixedRootPos_least_pos_sphericalBesselJ_one hx
    ((tan_sub_self_eq_zero_iff_sphericalBesselJ_one_eq_zero hx.ne' hcos).mp htan)

/-- Identification with the first positive spherical Bessel zero `Real.sphericalBesselJZero 1 1`
(corresponding to `BesselJZero[3/2, 1]`). -/
theorem tanFixedRootPos_eq_sphericalBesselJZero :
    tanFixedRootPos = Real.sphericalBesselJZero 1 1 := by
  have h1 := tanFixedRootPos_least_pos_sphericalBesselJ_one
    (Real.sphericalBesselJZero_pos 1 (le_refl 1))
    (Real.sphericalBesselJ_sphericalBesselJZero 1 (le_refl 1))
  obtain ⟨m, hm1, hxm⟩ :=
    (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 1 tanFixedRootPos_pos).mp
      sphericalBesselJ_one_tanFixedRootPos
  have h2 : Real.sphericalBesselJZero 1 1 ≤ Real.sphericalBesselJZero 1 m :=
    (Real.strictMono_sphericalBesselJZero 1).monotone hm1
  linarith

/-- Critical-point property of `tanFixedRootPos` for `j_0`: `deriv (Real.sphericalBesselJ 0)`
vanishes at `tanFixedRootPos` because `(j_0)'(x) = -j_1(x)` for `x ≠ 0`. -/
theorem deriv_sphericalBesselJ_zero_tanFixedRootPos :
    deriv (Real.sphericalBesselJ 0) tanFixedRootPos = 0 := by
  rw [Real.deriv_sphericalBesselJ 0 tanFixedRootPos_pos.ne', Nat.cast_zero, zero_div,
    zero_mul, zero_sub, sphericalBesselJ_one_tanFixedRootPos, neg_zero]

/-- `tanFixedRootPos` is the least positive critical point of `Real.sphericalBesselJ 0`. -/
theorem tanFixedRootPos_least_pos_deriv_sphericalBesselJ_zero {x : ℝ} (hx : 0 < x)
    (hd : deriv (Real.sphericalBesselJ 0) x = 0) :
    tanFixedRootPos ≤ x := by
  rw [Real.deriv_sphericalBesselJ 0 hx.ne', Nat.cast_zero, zero_div, zero_mul, zero_sub,
    neg_eq_zero] at hd
  exact tanFixedRootPos_least_pos_sphericalBesselJ_one hx hd

/-- At `tanFixedRootPos ≈ 4.49341`, `Real.sphericalBesselJ 0` is strictly negative (confirming
that `tanFixedRootPos` is the least positive local minimum of `j_0`). -/
theorem sphericalBesselJ_zero_tanFixedRootPos_neg :
    Real.sphericalBesselJ 0 tanFixedRootPos < 0 := by
  rw [Real.sphericalBesselJ_zero_eq tanFixedRootPos_pos.ne']
  refine div_neg_of_neg_of_pos ?_ tanFixedRootPos_pos
  have hmem := tanFixedRootPos_mem_Ioo
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsub_pos : 0 < tanFixedRootPos - Real.pi := by linarith [hmem.1]
  have hsub_lt : tanFixedRootPos - Real.pi < Real.pi := by linarith [hmem.2]
  have hsin_sub : 0 < Real.sin (tanFixedRootPos - Real.pi) :=
    Real.sin_pos_of_mem_Ioo ⟨hsub_pos, hsub_lt⟩
  have hsin_eq : Real.sin tanFixedRootPos = -Real.sin (tanFixedRootPos - Real.pi) := by
    rw [Real.sin_sub_pi, neg_neg]
  linarith

/-! ### Section 3.1: Elliptic Kepler Equation near miss (Equation (12)) -/

/-- **Equation (12)** rearrangement for nonzero eccentricity `e ≠ 0`:
`M = E - e * sin E` is equivalent to `sin E = (1 / e) * E - M / e`. -/
theorem kepler_elliptic_eq_iff_sin_eq {M E e : ℝ} (he : e ≠ 0) :
    M = E - e * Real.sin E ↔ Real.sin E = (1 / e) * E - M / e := by
  constructor
  · intro h
    have hmul : e * Real.sin E = E - M := by linarith
    field_simp [he]
    linarith
  · intro h
    have hmul : e * Real.sin E = E - M := by
      calc e * Real.sin E = e * ((1 / e) * E - M / e) := by rw [h]
        _ = E - M := by field_simp [he]
    linarith

/-- **Section 3.1 zero-mean-anomaly case (`M = 0`)**: for `0 ≤ e < 1`, the unique real solution
of `0 = E - e * sin E` is `E = 0`. -/
theorem kepler_elliptic_zero_meanAnomaly_iff {e E : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    0 = E - e * Real.sin E ↔ E = 0 := by
  constructor
  · intro h
    by_contra hE
    have habsE : 0 < |E| := abs_pos.mpr hE
    have hsin : |Real.sin E| ≤ |E| := Real.abs_sin_le_abs
    have heq : |E| = e * |Real.sin E| := by
      have hEeq : E = e * Real.sin E := by linarith
      conv_lhs => rw [hEeq]
      rw [abs_mul, abs_of_nonneg he0]
    have hlt : e * |Real.sin E| < |E| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsin he0) (mul_lt_of_lt_one_left habsE he1)
    linarith
  · rintro rfl
    simp

/-- For `0 < e < 1` (`1 / e > 1`), `sin E = (1 / e) * E` has `E = 0` as its unique real
solution. -/
theorem sin_eq_inv_eccentricity_mul_iff {e E : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    Real.sin E = (1 / e) * E ↔ E = 0 := by
  rw [← sub_zero ((1 / e) * E), ← zero_div e, ← kepler_elliptic_eq_iff_sin_eq he0.ne',
    zero_div, kepler_elliptic_zero_meanAnomaly_iff he0.le he1]

/-- Geometric near-miss obstruction: for `0 < e < 1` and `E ≠ 0`, `j_0(E) ≠ 1 / e` because
`|j_0(E)| ≤ 1 < 1 / e`. -/
theorem sphericalBesselJ_zero_ne_inv_eccentricity {e E : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hE : E ≠ 0) :
    Real.sphericalBesselJ 0 E ≠ 1 / e := by
  intro h
  have h1 : Real.sphericalBesselJ 0 E = Real.sin E / E := Real.sphericalBesselJ_zero_eq hE
  rw [h1, div_eq_iff hE] at h
  exact hE ((sin_eq_inv_eccentricity_mul_iff he0 he1).mp h)

/-! ### Canonical branch-partition witness for `j_0` (Table 4 & Proposition 2) -/

/-- Canonical `ℤ`-indexed infsupum abscissas `x_{0,m}` of `j_0(x)` (`Table 4`):
`x_{0,0} = 0`, `x_{0,m} = Real.sphericalBesselJZero 1 m` for `m > 0`, and
`x_{0,-m} = -x_{0,m}` for `m < 0`. -/
def j0InfsupumAbscissa (m : ℤ) : ℝ :=
  if 0 ≤ m then Real.sphericalBesselJZero 1 m.toNat
  else -Real.sphericalBesselJZero 1 (-m).toNat

/-- Definitional unfolding of `j0InfsupumAbscissa`. -/
theorem j0InfsupumAbscissa_def (m : ℤ) :
    j0InfsupumAbscissa m =
      if 0 ≤ m then Real.sphericalBesselJZero 1 m.toNat
      else -Real.sphericalBesselJZero 1 (-m).toNat := by
  unfold j0InfsupumAbscissa
  rfl

/-- Evaluation of `j0InfsupumAbscissa` for nonnegative indices `m ≥ 0`. -/
theorem j0InfsupumAbscissa_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    j0InfsupumAbscissa m = Real.sphericalBesselJZero 1 m.toNat := by
  rw [j0InfsupumAbscissa_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

/-- Evaluation of `j0InfsupumAbscissa` for negative indices `m < 0`. -/
theorem j0InfsupumAbscissa_of_neg {m : ℤ} (hm : m < 0) :
    j0InfsupumAbscissa m = -Real.sphericalBesselJZero 1 (-m).toNat := by
  rw [j0InfsupumAbscissa_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm.not_ge

/-- Anchor infsupum abscissa at the origin: `x_{0,0} = 0`. -/
theorem j0InfsupumAbscissa_zero : j0InfsupumAbscissa 0 = 0 := by simp [j0InfsupumAbscissa_def]

/-- First positive infsupum abscissa: `x_{0,1} = tanFixedRootPos ≈ 4.49341`. -/
theorem j0InfsupumAbscissa_one : j0InfsupumAbscissa 1 = tanFixedRootPos := by
  rw [j0InfsupumAbscissa_of_nonneg zero_le_one, Int.toNat_one,
    tanFixedRootPos_eq_sphericalBesselJZero]

/-- Odd symmetry of the infsupum abscissas of `j_0`: `x_{0,-m} = -x_{0,m}`. -/
theorem j0InfsupumAbscissa_neg (m : ℤ) :
    j0InfsupumAbscissa (-m) = -j0InfsupumAbscissa m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [j0InfsupumAbscissa_of_nonneg (by omega), j0InfsupumAbscissa_of_neg hm, neg_neg]
  · simp [j0InfsupumAbscissa_zero]
  · rw [j0InfsupumAbscissa_of_neg (by omega), j0InfsupumAbscissa_of_nonneg hm.le, neg_neg]

/-- The sequence `m ↦ j0InfsupumAbscissa m` is strictly increasing on `ℤ`. -/
theorem strictMono_j0InfsupumAbscissa : StrictMono j0InfsupumAbscissa := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · rw [j0InfsupumAbscissa_of_nonneg ha, j0InfsupumAbscissa_of_nonneg (le_trans ha hab.le)]
    exact Real.strictMono_sphericalBesselJZero 1 (by omega)
  · have ha_lt : a < 0 := lt_of_not_ge ha
    rw [j0InfsupumAbscissa_of_neg ha_lt]
    have ha_pos := Real.sphericalBesselJZero_pos 1 (show 1 ≤ (-a).toNat by omega)
    by_cases hb : 0 ≤ b
    · rw [j0InfsupumAbscissa_of_nonneg hb]
      have hb_nn : 0 ≤ Real.sphericalBesselJZero 1 b.toNat := by
        simpa using (Real.strictMono_sphericalBesselJZero 1).monotone (Nat.zero_le b.toNat)
      linarith
    · rw [j0InfsupumAbscissa_of_neg (lt_of_not_ge hb)]
      linarith [Real.strictMono_sphericalBesselJZero 1 (show (-b).toNat < (-a).toNat by omega)]

/-- Divergence `j0InfsupumAbscissa m → +∞` as `m → +∞`. -/
theorem tendsto_j0InfsupumAbscissa_atTop : Tendsto j0InfsupumAbscissa atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (Real.tendsto_sphericalBesselJZero_atTop 1) M
  refine ⟨(N : ℤ), fun m hm ↦ ?_⟩
  rw [j0InfsupumAbscissa_of_nonneg (le_trans (Int.natCast_nonneg N) hm)]
  exact hN m.toNat (by omega)

/-- Divergence `j0InfsupumAbscissa m → -∞` as `m → -∞`. -/
theorem tendsto_j0InfsupumAbscissa_atBot : Tendsto j0InfsupumAbscissa atBot atBot := by
  rw [Filter.tendsto_atBot_atBot]
  intro M
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp tendsto_j0InfsupumAbscissa_atTop (-M)
  refine ⟨-K, fun m hm ↦ ?_⟩
  have hle := hK (-m) (le_neg.mp hm)
  rw [j0InfsupumAbscissa_neg] at hle
  linarith

/-- Canonical half-open branch interval `[x_{0, b-1}, x_{0, b})` for branch `b : ℤ` of
`Real.sphericalBesselJ 0`. -/
def j0BranchInterval (b : ℤ) : Set ℝ :=
  Ico (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b)

/-- Definitional unfolding of `j0BranchInterval`. -/
theorem j0BranchInterval_def (b : ℤ) :
    j0BranchInterval b = Ico (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b) := by
  unfold j0BranchInterval; rfl

/-- Distinct canonical branch intervals of `j_0` are pairwise disjoint. -/
theorem pairwise_disjoint_j0BranchInterval :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (j0BranchInterval b₁) (j0BranchInterval b₂) := by
  intro b₁ b₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_ge ((strictMono_j0InfsupumAbscissa.monotone (by omega)).trans hx₂.1) hx₁.2
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_ge ((strictMono_j0InfsupumAbscissa.monotone (by omega)).trans hx₁.1) hx₂.2

/-- The canonical branch intervals `j0BranchInterval b` (`b : ℤ`) partition all of `ℝ`. -/
theorem iUnion_j0BranchInterval : (⋃ b : ℤ, j0BranchInterval b) = univ := by
  classical
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨L, hL⟩ := Filter.tendsto_atBot_atBot.mp tendsto_j0InfsupumAbscissa_atBot x
  obtain ⟨U, hU⟩ := Filter.tendsto_atTop_atTop.mp tendsto_j0InfsupumAbscissa_atTop (x + 1)
  have hLU : L < U := strictMono_j0InfsupumAbscissa.lt_iff_lt.mp
    (by linarith [hL L le_rfl, hU U le_rfl])
  have hex : ∃ n : ℕ, x < j0InfsupumAbscissa (L + (n : ℤ)) := by
    refine ⟨(U - L).toNat, ?_⟩
    rw [show L + ((U - L).toNat : ℤ) = U by omega]
    linarith [hU U le_rfl]
  let k : ℕ := Nat.find hex
  have hk_spec : x < j0InfsupumAbscissa (L + (k : ℤ)) := Nat.find_spec hex
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, Nat.cast_zero, add_zero] at hk_spec; linarith [hL L le_rfl]
  obtain ⟨m, _⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  refine ⟨L + (k : ℤ), ?_⟩
  rw [j0BranchInterval_def, mem_Ico, show L + (k : ℤ) - 1 = L + (m : ℤ) by omega]
  exact ⟨not_lt.mp (Nat.find_min hex (show m < k by omega)), hk_spec⟩

private lemma mem_Ioo_j0InfsupumAbscissa_ne_zero (b : ℤ) {x : ℝ}
    (hx : x ∈ Ioo (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b)) : x ≠ 0 := by
  rcases le_or_gt b 0 with hb | hb
  · have hc : j0InfsupumAbscissa b ≤ 0 := by
      simpa [j0InfsupumAbscissa_zero] using strictMono_j0InfsupumAbscissa.monotone hb
    exact (hx.2.trans_le hc).ne
  · have ha : 0 ≤ j0InfsupumAbscissa (b - 1) := by
      simpa [j0InfsupumAbscissa_zero] using
        strictMono_j0InfsupumAbscissa.monotone (show (0 : ℤ) ≤ b - 1 by omega)
    exact (ha.trans_lt hx.1).ne'

private lemma sphericalBesselJ_one_ne_zero_Ioo_nat (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.sphericalBesselJZero 1 k) (Real.sphericalBesselJZero 1 (k + 1))) :
    Real.sphericalBesselJ 1 x ≠ 0 := by
  have hk0 : (0 : ℝ) ≤ Real.sphericalBesselJZero 1 k := by
    simpa using (Real.strictMono_sphericalBesselJZero 1).monotone (Nat.zero_le k)
  intro hzero
  obtain ⟨m, _, rfl⟩ :=
    (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 1 (hk0.trans_lt hx.1)).mp hzero
  have hm1 : k < m := (Real.strictMono_sphericalBesselJZero 1).lt_iff_lt.mp hx.1
  have hm2 : m < k + 1 := (Real.strictMono_sphericalBesselJZero 1).lt_iff_lt.mp hx.2
  omega

private lemma sphericalBesselJ_one_ne_zero_Ioo_abscissa (b : ℤ) {x : ℝ}
    (hx : x ∈ Ioo (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b)) :
    Real.sphericalBesselJ 1 x ≠ 0 := by
  rcases le_or_gt b 0 with hb | hb
  · have h1 := neg_lt_neg hx.2
    rw [← j0InfsupumAbscissa_neg, j0InfsupumAbscissa_of_nonneg (by omega)] at h1
    have h2 := neg_lt_neg hx.1
    rw [← j0InfsupumAbscissa_neg, j0InfsupumAbscissa_of_nonneg (by omega),
      show (-(b - 1)).toNat = (-b).toNat + 1 by omega] at h2
    intro hzero
    exact sphericalBesselJ_one_ne_zero_Ioo_nat (-b).toNat ⟨h1, h2⟩
      (by rw [sphericalBesselJ_neg, hzero, mul_zero])
  · have h1 := hx.1; rw [j0InfsupumAbscissa_of_nonneg (by omega)] at h1
    have h2 := hx.2
    rw [j0InfsupumAbscissa_of_nonneg (by omega), show b.toNat = (b - 1).toNat + 1 by omega] at h2
    exact sphericalBesselJ_one_ne_zero_Ioo_nat (b - 1).toNat ⟨h1, h2⟩

private lemma const_strict_sign_on_Ioo {f : ℝ → ℝ} {a c : ℝ} (hac : a < c) (hf : Continuous f)
    (hne : ∀ x ∈ Ioo a c, f x ≠ 0) :
    (∀ x ∈ Ioo a c, 0 < f x) ∨ (∀ x ∈ Ioo a c, f x < 0) := by
  set m : ℝ := (a + c) / 2 with hm_def
  have hm : m ∈ Ioo a c := ⟨by linarith [hm_def], by linarith [hm_def]⟩
  rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
  · right; intro x hx; refine lt_of_le_of_ne ?_ (hne x hx); by_contra! hgt
    rcases le_total x m with hxm | hmx
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxm hf.continuousOn ⟨hneg.le, hgt.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hm.2⟩ hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hmx hf.continuousOn ⟨hneg.le, hgt.le⟩
      exact hne z ⟨lt_of_lt_of_le hm.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
  · left; intro x hx; refine lt_of_le_of_ne ?_ (hne x hx).symm; by_contra! hlt
    rcases le_total x m with hxm | hmx
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxm hf.continuousOn ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hm.2⟩ hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hmx hf.continuousOn ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hm.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0

private lemma strictMonoOn_or_strictAntiOn_j0_Icc (b : ℤ) :
    StrictMonoOn (Real.sphericalBesselJ 0)
        (Icc (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b)) ∨
      StrictAntiOn (Real.sphericalBesselJ 0)
        (Icc (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b)) := by
  have hac : j0InfsupumAbscissa (b - 1) < j0InfsupumAbscissa b :=
    strictMono_j0InfsupumAbscissa (by omega)
  rcases const_strict_sign_on_Ioo hac (Real.continuous_sphericalBesselJ 1)
      (fun _ hx ↦ sphericalBesselJ_one_ne_zero_Ioo_abscissa b hx) with hpos | hneg
  · right; refine strictAntiOn_of_deriv_neg
      (convex_Icc (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b))
      (Real.continuous_sphericalBesselJ 0).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Real.deriv_sphericalBesselJ 0 (mem_Ioo_j0InfsupumAbscissa_ne_zero b hx),
      Nat.cast_zero, zero_div, zero_mul, zero_sub]
    exact neg_lt_zero.mpr (hpos x hx)
  · left; refine strictMonoOn_of_deriv_pos
      (convex_Icc (j0InfsupumAbscissa (b - 1)) (j0InfsupumAbscissa b))
      (Real.continuous_sphericalBesselJ 0).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Real.deriv_sphericalBesselJ 0 (mem_Ioo_j0InfsupumAbscissa_ne_zero b hx),
      Nat.cast_zero, zero_div, zero_mul, zero_sub]
    exact neg_pos.mpr (hneg x hx)

/-- On every canonical branch interval `j0BranchInterval b`, `Real.sphericalBesselJ 0` is either
strictly increasing or strictly decreasing. -/
theorem strictMonoOn_or_strictAntiOn_j0BranchInterval (b : ℤ) :
    StrictMonoOn (Real.sphericalBesselJ 0) (j0BranchInterval b) ∨
      StrictAntiOn (Real.sphericalBesselJ 0) (j0BranchInterval b) :=
  (strictMonoOn_or_strictAntiOn_j0_Icc b).imp
    (fun h ↦ h.mono Ico_subset_Icc_self) (fun h ↦ h.mono Ico_subset_Icc_self)

/-- On every canonical branch interval `j0BranchInterval b`, `Real.sphericalBesselJ 0` is
injective. -/
theorem injOn_j0BranchInterval (b : ℤ) :
    Set.InjOn (Real.sphericalBesselJ 0) (j0BranchInterval b) :=
  (strictMonoOn_or_strictAntiOn_j0BranchInterval b).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Exact range characterization of `Real.sphericalBesselJ 0 '' j0BranchInterval b` as the
half-open endpoint interval `[j_0(x_{0,b-1}), j_0(x_{0,b}))` (when increasing) or
`(j_0(x_{0,b}), j_0(x_{0,b-1})]` (when decreasing). -/
theorem mem_image_j0BranchInterval_iff (b : ℤ) (c₀ : ℝ) :
    c₀ ∈ Real.sphericalBesselJ 0 '' j0BranchInterval b ↔
      c₀ ∈ Ico (Real.sphericalBesselJ 0 (j0InfsupumAbscissa (b - 1)))
          (Real.sphericalBesselJ 0 (j0InfsupumAbscissa b)) ∨
        c₀ ∈ Ioc (Real.sphericalBesselJ 0 (j0InfsupumAbscissa b))
          (Real.sphericalBesselJ 0 (j0InfsupumAbscissa (b - 1))) := by
  have hac : j0InfsupumAbscissa (b - 1) < j0InfsupumAbscissa b :=
    strictMono_j0InfsupumAbscissa (by omega)
  rcases strictMonoOn_or_strictAntiOn_j0_Icc b with hmono | hanti
  · have hlt := hmono (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
    rw [j0BranchInterval_def, mem_Ico_image_of_strictMonoOn hac.le
      (Real.continuous_sphericalBesselJ 0).continuousOn (hmono.mono Ico_subset_Icc_self)]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ by linarith⟩
  · have hlt := hanti (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
    rw [j0BranchInterval_def, mem_Ioc_image_of_strictAntiOn hac.le
      (Real.continuous_sphericalBesselJ 0).continuousOn (hanti.mono Ico_subset_Icc_self)]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by linarith) id⟩

/-- **Unconditional Proposition 2 instantiation for `j_0`**: for every `x ≠ 0` and `c₀ : ℝ`,
the `n = 0` strict Laurent sin-cos equation `x⁻¹ * sin x = c₀` holds iff there exists a canonical
branch `b : ℤ` with `c₀ ∈ Real.sphericalBesselJ 0 '' j0BranchInterval b` and
`x = branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval b) c₀`. -/
theorem prop2_j0_canonical_solutions {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (jLaurentSinPoly 0) x * Real.sin x +
        evalLaurentReal (jLaurentCosPoly 0) x * Real.cos x = c₀ ↔
      ∃ b : ℤ, c₀ ∈ Real.sphericalBesselJ 0 '' j0BranchInterval b ∧
        x = branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval b) c₀ :=
  prop2_strictLaurentSinCos_eq_iff_exists_branch 0 (D := {t : ℝ | t ≠ 0}) (fun _ ht ↦ ht)
    (by rw [iUnion_j0BranchInterval]; exact subset_univ _) injOn_j0BranchInterval hx

/-- Uniqueness of the canonical branch index `b : ℤ` in `prop2_j0_canonical_solutions`. -/
theorem prop2_j0_unique_branch {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ Real.sphericalBesselJ 0 '' j0BranchInterval b₁)
    (hc₂ : c₀ ∈ Real.sphericalBesselJ 0 '' j0BranchInterval b₂)
    (heq : branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval b₁) c₀ =
      branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval b₂) c₀) :
    b₁ = b₂ :=
  prop2_unique_branch_of_pairwise_disjoint 0 pairwise_disjoint_j0BranchInterval hc₁ hc₂ heq

/-- Explicit endpoints of canonical branch `0` (`[-tanFixedRootPos, 0)`) and branch `1`
(`[0, tanFixedRootPos)`). -/
theorem j0BranchInterval_zero : j0BranchInterval 0 = Ico (-tanFixedRootPos) 0 := by
  rw [j0BranchInterval_def, zero_sub, j0InfsupumAbscissa_neg, j0InfsupumAbscissa_one,
    j0InfsupumAbscissa_zero]

/-- Explicit endpoints of canonical branch `1` (`[0, tanFixedRootPos)`). -/
theorem j0BranchInterval_one : j0BranchInterval 1 = Ico 0 tanFixedRootPos := by
  rw [j0BranchInterval_def, sub_self, j0InfsupumAbscissa_zero, j0InfsupumAbscissa_one]

/-- On canonical branch `1` (`[0, tanFixedRootPos)`), `Real.sphericalBesselJ 0` is strictly
decreasing. -/
theorem strictAntiOn_j0BranchInterval_one :
    StrictAntiOn (Real.sphericalBesselJ 0) (j0BranchInterval 1) := by
  refine (strictMonoOn_or_strictAntiOn_j0BranchInterval 1).resolve_left fun hmono ↦ ?_
  have h0 : (0 : ℝ) ∈ j0BranchInterval 1 := j0BranchInterval_one ▸ ⟨le_rfl, tanFixedRootPos_pos⟩
  have h1 : sincHalfRootPos ∈ j0BranchInterval 1 :=
    j0BranchInterval_one ▸ ⟨sincHalfRootPos_pos.le,
      by linarith [sincHalfRootPos_mem_Ioo.2, tanFixedRootPos_mem_Ioo.1]⟩
  have hlt := hmono h0 h1 sincHalfRootPos_pos
  rw [Real.sphericalBesselJ_zero_arg, sphericalBesselJ_zero_sincHalfRootPos] at hlt
  linarith

/-- On canonical branch `0` (`[-tanFixedRootPos, 0)`), `Real.sphericalBesselJ 0` is strictly
increasing. -/
theorem strictMonoOn_j0BranchInterval_zero :
    StrictMonoOn (Real.sphericalBesselJ 0) (j0BranchInterval 0) := by
  refine (strictMonoOn_or_strictAntiOn_j0BranchInterval 0).resolve_right fun hanti ↦ ?_
  have hpi : -Real.pi ∈ j0BranchInterval 0 :=
    j0BranchInterval_zero ▸ ⟨by linarith [Real.pi_lt_four, tanFixedRootPos_mem_Ioo.1],
      neg_lt_zero.mpr Real.pi_pos⟩
  have hr : sincHalfRootNeg ∈ j0BranchInterval 0 :=
    j0BranchInterval_zero ▸ ⟨by linarith [sincHalfRootNeg_mem_Ioo.1, tanFixedRootPos_mem_Ioo.1],
      sincHalfRootNeg_neg⟩
  have hlt := hanti hpi hr (by linarith [Real.pi_gt_three, sincHalfRootNeg_mem_Ioo.1])
  have hjpi : Real.sphericalBesselJ 0 (-Real.pi) = 0 := by
    rw [Real.sphericalBesselJ_zero_eq (neg_ne_zero.mpr Real.pi_ne_zero), Real.sin_neg,
      Real.sin_pi, neg_zero, zero_div]
  rw [hjpi, sphericalBesselJ_zero_sincHalfRootNeg] at hlt
  linarith

/-- Canonical branch-1 representation of `sincHalfRootPos`. -/
theorem sincHalfRootPos_eq_canonical_branchInverse :
    sincHalfRootPos = branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval 1) (1 / 2) := by
  have hmem : sincHalfRootPos ∈ j0BranchInterval 1 :=
    j0BranchInterval_one ▸ ⟨sincHalfRootPos_pos.le,
      by linarith [sincHalfRootPos_mem_Ioo.2, tanFixedRootPos_mem_Ioo.1]⟩
  symm
  exact (branchInverse_eq_iff_of_strictAntiOn strictAntiOn_j0BranchInterval_one
    ⟨sincHalfRootPos, hmem, sphericalBesselJ_zero_sincHalfRootPos⟩ hmem).mpr
    sphericalBesselJ_zero_sincHalfRootPos

/-- Canonical branch-0 representation of `sincHalfRootNeg`. -/
theorem sincHalfRootNeg_eq_canonical_branchInverse :
    sincHalfRootNeg = branchInverse (Real.sphericalBesselJ 0) (j0BranchInterval 0) (1 / 2) := by
  have hmem : sincHalfRootNeg ∈ j0BranchInterval 0 :=
    j0BranchInterval_zero ▸ ⟨by linarith [sincHalfRootNeg_mem_Ioo.1, tanFixedRootPos_mem_Ioo.1],
      sincHalfRootNeg_neg⟩
  symm
  exact (branchInverse_eq_iff_of_strictMonoOn strictMonoOn_j0BranchInterval_zero
    ⟨sincHalfRootNeg, hmem, sphericalBesselJ_zero_sincHalfRootNeg⟩ hmem).mpr
    sphericalBesselJ_zero_sincHalfRootNeg

end Papers.arxiv_2207_00707
