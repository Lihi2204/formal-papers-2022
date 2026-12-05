module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v1),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2207_00707.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Spherical Bessel Functions `y_n`, Proposition 1, and the Dottie Number

Formalization of Section 2 (`sec:SolvableViayn`) of `arXiv:2207.00707v1`:

1. **Real spherical Bessel functions `y_n(x)`** (`realSphericalBesselY`), defined as the real part
   of `Complex.sphericalBesselY n (x : ℂ)`, with low-order closed forms (`n = 0, 1, 2, 3`, Table 1),
   the three-term recurrence, cylindrical Bessel representation (`y_n = √(π/(2x)) Y_{n+1/2}`),
   first derivatives, the second-order spherical Bessel ODE, parity, and Lord Rayleigh's formula.
2. **Strict Laurent trigonometric expansions, asymptotics, & Proposition 1** (`yLaurentCosPoly`,
   `yLaurentSinPoly`, `laurent_cos_sin_eq_iff_realSphericalBesselY_eq`,
   `laurent_cos_sin_eq_iff_exists_branch`, `tendsto_mul_pow_realSphericalBesselY_nhdsNE_zero`,
   `tendsto_mul_realSphericalBesselY_even_sub_cos`, `tendsto_mul_realSphericalBesselY_odd_sub_sin`,
   `exists_pos_globalMax_realSphericalBesselY_of_odd`), characterizing real solutions of
   `p(x) cos x + q(x) sin x = c₀` via multi-branched real inverses of `y_n`, establishing the
   two-sided `O(x^{-(n+1)})` pole at `0`, positive global/local maximum for odd `n`, and
   large-`|x|` oscillatory asymptotics as `x → ±∞`.
3. **The Dottie number & generalized Dottie equation** (`dottieNumber`, `dottieExtrema1`,
   `dottieNumber_eq_branchInverse`, `arccos_dottieNumber`, `dottieNumberDeg`,
   `cos_eq_mul_iff_realSphericalBesselY_zero_eq`), establishing that `cos x = x` has unique real
   solution `inverse₁(y₀)(-1) ∈ (0.739085, 0.739086)` (which also solves `arccos x = x`), and
   that the degree-mode equation `cos (x * π / 180) = x` has unique real solution
   `dottieNumberDeg = (180 / π) * inverse₁(y₀)(-180 / π) ∈ (0.99984, 0.99985)`.

## Main declarations

* `realSphericalBesselY`, `ofReal_realSphericalBesselY`, `realSphericalBesselY_zero`,
  `realSphericalBesselY_one`, `realSphericalBesselY_two`, `realSphericalBesselY_three`,
  `realSphericalBesselY_add_two`, `realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half`,
  `hasDerivAt_realSphericalBesselY`, `realSphericalBesselY_ode`, `sphericalDerivOp_cos_div`,
  `realSphericalBesselY_rayleigh`, `realSphericalBesselY_neg_arg`,
  `realSphericalBesselY_neg_of_even`, `realSphericalBesselY_neg_of_odd`.
* `yLaurentCosPoly`, `yLaurentSinPoly`, `isStrictLaurentPoly_yLaurentCosPoly`,
  `isStrictLaurentPoly_yLaurentSinPoly`, `realSphericalBesselY_eq_evalLaurentReal`,
  `laurent_cos_sin_eq_iff_realSphericalBesselY_eq`, `laurent_cos_sin_eq_iff_exists_branch`,
  `prop1_unique_branch_of_pairwise_disjoint`, `tendsto_realSphericalBesselY_atTop`,
  `tendsto_mul_pow_realSphericalBesselY_nhdsGT_zero`,
  `tendsto_mul_pow_realSphericalBesselY_nhdsNE_zero`, `tendsto_realSphericalBesselY_nhdsGT_zero`,
  `tendsto_realSphericalBesselY_zero_nhdsLT_zero`,
  `tendsto_realSphericalBesselY_nhdsLT_zero_of_even`,
  `tendsto_realSphericalBesselY_nhdsLT_zero_of_odd`,
  `tendsto_mul_realSphericalBesselY_even_sub_cos`,
  `tendsto_mul_realSphericalBesselY_odd_sub_sin`,
  `tendsto_mul_realSphericalBesselY_even_sub_cos_atBot`,
  `tendsto_mul_realSphericalBesselY_odd_sub_sin_atBot`,
  `exists_realSphericalBesselY_eq_of_even`, `exists_pos_globalMax_realSphericalBesselY_of_odd`,
  `exists_two_realSphericalBesselY_eq_of_odd`.
* `dottieNumber`, `dottieNumber_spec`, `eq_dottieNumber_of_cos_eq`, `dottieNumber_bounds`,
  `dottieExtrema1`, `dottieExtrema1_mem_Ioo`, `deriv_realSphericalBesselY_zero_dottieExtrema1`,
  `strictMonoOn_realSphericalBesselY_zero_Ioo`, `neg_one_mem_image_realSphericalBesselY_zero`,
  `dottieNumber_eq_branchInverse`, `arccos_dottieNumber`, `dottieNumberDeg`,
  `dottieNumberDeg_def`, `neg_180_div_pi_mem_image_realSphericalBesselY_zero`,
  `dottieNumberDeg_spec`, `eq_dottieNumberDeg_of_cos_deg_eq`, `dottieNumberDeg_bounds`,
  `cos_eq_mul_iff_realSphericalBesselY_zero_eq`, `cos_eq_zero_mul_iff`,
  `existsUnique_cos_eq_one_mul`, `existsUnique_cos_eq_neg_one_mul`,
  `existsUnique_cos_eq_mul_of_one_lt_abs`, `cos_eq_mul_iff_branchInverse`.
-/

public section

noncomputable section

open Filter Set
open scoped LaurentPolynomial Topology

namespace Papers.arxiv_2207_00707

/-! ### Real spherical Bessel functions `y_n(x)` -/

/-- The real spherical Bessel function of the second kind `y_n(x)`, defined as the real part of
`Complex.sphericalBesselY n (x : ℂ)`. -/
def realSphericalBesselY (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.sphericalBesselY n (x : ℂ)).re

/-- Definitional unfolding of `realSphericalBesselY`. -/
theorem realSphericalBesselY_def (n : ℕ) (x : ℝ) :
    realSphericalBesselY n x = (Complex.sphericalBesselY n (x : ℂ)).re := by
  unfold realSphericalBesselY
  rfl

/-- Embedding `realSphericalBesselY n x` into `ℂ` recovers `Complex.sphericalBesselY n (x : ℂ)`. -/
theorem ofReal_realSphericalBesselY (n : ℕ) (x : ℝ) :
    (realSphericalBesselY n x : ℂ) = Complex.sphericalBesselY n (x : ℂ) :=
  Complex.ext rfl (Complex.sphericalBesselY_ofReal_im_eq_zero n x).symm

/-- Value at the origin: `realSphericalBesselY n 0 = 0`. -/
@[simp]
theorem realSphericalBesselY_zero_arg (n : ℕ) : realSphericalBesselY n 0 = 0 := by
  simp [realSphericalBesselY]

/-- Closed form for order `n = 0` (Table 1): `y_0(x) = -cos x / x`. -/
theorem realSphericalBesselY_zero (x : ℝ) :
    realSphericalBesselY 0 x = -Real.cos x / x := by
  have h : Complex.sphericalBesselY 0 (x : ℂ) = ((-Real.cos x / x : ℝ) : ℂ) := by
    simp [Complex.sphericalBesselY_zero]
  rw [realSphericalBesselY, h, Complex.ofReal_re]

/-- Closed form for order `n = 1` (Table 1): `y_1(x) = -cos x / x^2 - sin x / x`. -/
theorem realSphericalBesselY_one (x : ℝ) :
    realSphericalBesselY 1 x = -Real.cos x / x ^ 2 - Real.sin x / x := by
  have h : Complex.sphericalBesselY 1 (x : ℂ) =
      ((-Real.cos x / x ^ 2 - Real.sin x / x : ℝ) : ℂ) := by
    simp [Complex.sphericalBesselY_one]
  rw [realSphericalBesselY, h, Complex.ofReal_re]

/-- Three-term recurrence for `y_n(x)`:
`y_{n+2}(x) = (2n + 3) / x * y_{n+1}(x) - y_n(x)`. -/
theorem realSphericalBesselY_add_two (n : ℕ) (x : ℝ) :
    realSphericalBesselY (n + 2) x =
      (2 * (n : ℝ) + 3) / x * realSphericalBesselY (n + 1) x - realSphericalBesselY n x := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_realSphericalBesselY]
  exact Complex.sphericalBesselY_add_two n (x : ℂ)

/-- Closed form for order `n = 2` (Table 1):
`y_2(x) = (-3 / x^3 + 1 / x) * cos x - (3 / x^2) * sin x` for `x ≠ 0`. -/
theorem realSphericalBesselY_two {x : ℝ} (hx : x ≠ 0) :
    realSphericalBesselY 2 x =
      (-3 / x ^ 3 + 1 / x) * Real.cos x - (3 / x ^ 2) * Real.sin x := by
  rw [realSphericalBesselY_add_two 0 x, realSphericalBesselY_zero, realSphericalBesselY_one]
  push_cast
  field_simp [hx]
  ring

/-- Closed form for order `n = 3` (Table 1):
`y_3(x) = (-15 / x^4 + 6 / x^2) * cos x + (-15 / x^3 + 1 / x) * sin x` for `x ≠ 0`. -/
theorem realSphericalBesselY_three {x : ℝ} (hx : x ≠ 0) :
    realSphericalBesselY 3 x =
      (-15 / x ^ 4 + 6 / x ^ 2) * Real.cos x + (-15 / x ^ 3 + 1 / x) * Real.sin x := by
  rw [realSphericalBesselY_add_two 1 x, realSphericalBesselY_one, realSphericalBesselY_two hx]
  push_cast
  field_simp [hx]
  ring

/-- Parity symmetry of `y_n`: `y_n(-x) = (-1)^{n+1} y_n(x)`. -/
theorem realSphericalBesselY_neg_arg :
    ∀ (n : ℕ) (x : ℝ), realSphericalBesselY n (-x) = (-1 : ℝ) ^ (n + 1) * realSphericalBesselY n x
  | 0, x => by
      rw [realSphericalBesselY_zero, realSphericalBesselY_zero, Real.cos_neg]
      ring
  | 1, x => by
      rw [realSphericalBesselY_one, realSphericalBesselY_one, Real.cos_neg, Real.sin_neg]
      ring
  | n + 2, x => by
      rw [realSphericalBesselY_add_two, realSphericalBesselY_add_two,
        realSphericalBesselY_neg_arg (n + 1) x, realSphericalBesselY_neg_arg n x,
        pow_succ (-1 : ℝ) (n + 2), pow_succ (-1 : ℝ) (n + 1)]
      ring

/-- Odd symmetry of `y_n(x)` for even order `n` (Section 2, bullet 1): `y_n(-x) = -y_n(x)`. -/
theorem realSphericalBesselY_neg_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    realSphericalBesselY n (-x) = -realSphericalBesselY n x := by
  obtain ⟨m, rfl⟩ := hn
  rw [realSphericalBesselY_neg_arg, show m + m + 1 = 2 * m + 1 by omega, pow_add, pow_mul]
  norm_num

/-- Even symmetry of `y_n(x)` for odd order `n` (Section 2, bullet 1): `y_n(-x) = y_n(x)`. -/
theorem realSphericalBesselY_neg_of_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    realSphericalBesselY n (-x) = realSphericalBesselY n x := by
  obtain ⟨m, rfl⟩ := hn
  rw [realSphericalBesselY_neg_arg, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
  norm_num

private lemma sqrt_pi_div_two_mul_sqrt_two_div_pi_mul {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.pi / (2 * x)) * Real.sqrt (2 / (Real.pi * x)) = x⁻¹ := by
  rw [← Real.sqrt_mul (by positivity), show Real.pi / (2 * x) * (2 / (Real.pi * x)) = (x⁻¹) ^ 2
    by field_simp [Real.pi_ne_zero, hx.ne'], Real.sqrt_sq (by positivity)]

private lemma realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half_aux :
    ∀ (n : ℕ) {x : ℝ}, 0 < x →
      realSphericalBesselY n x =
        Real.sqrt (Real.pi / (2 * x)) * Real.besselY ((n : ℝ) + 1 / 2) x
  | 0, x, hx => by
      simp only [Nat.cast_zero, zero_add, realSphericalBesselY_zero, Real.besselY_one_half hx]
      rw [neg_div, div_eq_inv_mul, ← sqrt_pi_div_two_mul_sqrt_two_div_pi_mul hx]; ring
  | 1, x, hx => by
      have hrec := Real.two_mul_self_mul_besselY (1 / 2) x
      norm_num at hrec
      have hb : Real.besselY ((1 : ℝ) + 1 / 2) x =
          x⁻¹ * Real.besselY (1 / 2) x - Real.besselY (-1 / 2) x := by
        field_simp [hx.ne']; linarith
      simp only [Nat.cast_one]
      rw [hb, Real.besselY_one_half hx, Real.besselY_neg_one_half hx, realSphericalBesselY_one,
        show -Real.cos x / x ^ 2 - Real.sin x / x =
          -(x⁻¹ * x⁻¹) * Real.cos x - x⁻¹ * Real.sin x by field_simp [hx.ne'],
        ← sqrt_pi_div_two_mul_sqrt_two_div_pi_mul hx]
      ring
  | n + 2, x, hx => by
      have hrec := Real.two_mul_self_mul_besselY ((n : ℝ) + 3 / 2) x
      rw [show (n : ℝ) + 3 / 2 - 1 = (n : ℝ) + 1 / 2 by ring,
        show (n : ℝ) + 3 / 2 + 1 = ((n + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        show 2 * ((n : ℝ) + 3 / 2) = 2 * (n : ℝ) + 3 by ring] at hrec
      have hb : Real.besselY (((n + 2 : ℕ) : ℝ) + 1 / 2) x =
          (2 * (n : ℝ) + 3) / x * Real.besselY (((n + 1 : ℕ) : ℝ) + 1 / 2) x -
            Real.besselY ((n : ℝ) + 1 / 2) x := by
        rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 by push_cast; ring,
          ← mul_div_cancel_left₀ (Real.besselY (((n + 2 : ℕ) : ℝ) + 1 / 2) x) hx.ne',
          show x * Real.besselY (((n + 2 : ℕ) : ℝ) + 1 / 2) x =
            (2 * (n : ℝ) + 3) * Real.besselY ((n : ℝ) + 3 / 2) x -
              x * Real.besselY ((n : ℝ) + 1 / 2) x by linarith,
          sub_div, mul_div_right_comm, mul_div_cancel_left₀ _ hx.ne']
      rw [realSphericalBesselY_add_two,
        realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half_aux (n + 1) hx,
        realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half_aux n hx, hb]; ring

/-- **Cylindrical Bessel representation** (Section 2): for `x > 0`,
`y_n(x) = √(π / (2x)) * Y_{n + 1/2}(x)`. -/
theorem realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half (n : ℕ) {x : ℝ} (hx : 0 < x) :
    realSphericalBesselY n x =
      Real.sqrt (Real.pi / (2 * x)) * Real.besselY ((n : ℝ) + 1 / 2) x :=
  realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half_aux n hx

/-! ### Derivatives, spherical Bessel ODE, and Rayleigh's formula -/

/-- Lowering derivative identity `y_n'(x) = (n / x) * y_n(x) - y_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_realSphericalBesselY (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (realSphericalBesselY n)
      ((n : ℝ) / x * realSphericalBesselY n x - realSphericalBesselY (n + 1) x) x := by
  have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hc := (Complex.hasDerivAt_sphericalBesselY n hz).comp_ofReal
  have hre : HasDerivAt (fun t : ℝ ↦ Complex.reCLM (Complex.sphericalBesselY n (t : ℂ)))
      (Complex.reCLM ((n : ℂ) / (x : ℂ) * Complex.sphericalBesselY n (x : ℂ) -
        Complex.sphericalBesselY (n + 1) (x : ℂ))) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, ← ofReal_realSphericalBesselY]
  have hcast : ((n : ℂ) / (x : ℂ) * (realSphericalBesselY n x : ℂ) -
      (realSphericalBesselY (n + 1) x : ℂ)) =
      (((n : ℝ) / x * realSphericalBesselY n x - realSphericalBesselY (n + 1) x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Value of the first derivative `deriv (realSphericalBesselY n) x` for `x ≠ 0`. -/
theorem deriv_realSphericalBesselY (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (realSphericalBesselY n) x =
      (n : ℝ) / x * realSphericalBesselY n x - realSphericalBesselY (n + 1) x :=
  (hasDerivAt_realSphericalBesselY n hx).deriv

/-- Raising derivative identity `y_{n+1}'(x) = y_n(x) - ((n + 2) / x) * y_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_realSphericalBesselY_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (realSphericalBesselY (n + 1))
      (realSphericalBesselY n x - ((n : ℝ) + 2) / x * realSphericalBesselY (n + 1) x) x := by
  refine (hasDerivAt_realSphericalBesselY (n + 1) hx).congr_deriv ?_
  rw [realSphericalBesselY_add_two n x]
  push_cast
  field_simp [hx]
  ring

/-- Second-order spherical Bessel ODE satisfied by `y_n(x)` for `x ≠ 0`:
`x^2 y_n''(x) + 2 x y_n'(x) + (x^2 - n(n + 1)) y_n(x) = 0`. -/
theorem realSphericalBesselY_ode (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x ^ 2 * deriv (deriv (realSphericalBesselY n)) x +
      2 * x * deriv (realSphericalBesselY n) x +
      (x ^ 2 - (n : ℝ) * (n + 1)) * realSphericalBesselY n x = 0 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / t * realSphericalBesselY n t)
      ((-(n : ℝ) / x ^ 2) * realSphericalBesselY n x +
        (n : ℝ) / x * ((n : ℝ) / x * realSphericalBesselY n x -
          realSphericalBesselY (n + 1) x)) x := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / t) (-(n : ℝ) / x ^ 2) x := by
      refine (((hasDerivAt_inv hx).const_mul (n : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by rw [div_eq_mul_inv])).congr_deriv ?_
      ring
    exact hinv.mul (hasDerivAt_realSphericalBesselY n hx)
  have hd : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / t * realSphericalBesselY n t -
      realSphericalBesselY (n + 1) t)
      ((-(n : ℝ) / x ^ 2) * realSphericalBesselY n x +
        (n : ℝ) / x * ((n : ℝ) / x * realSphericalBesselY n x -
          realSphericalBesselY (n + 1) x) -
        (realSphericalBesselY n x - ((n : ℝ) + 2) / x * realSphericalBesselY (n + 1) x)) x :=
    hd1.sub (hasDerivAt_realSphericalBesselY_succ n hx)
  have hd2 : deriv (deriv (realSphericalBesselY n)) x =
      (-(n : ℝ) / x ^ 2) * realSphericalBesselY n x +
        (n : ℝ) / x * ((n : ℝ) / x * realSphericalBesselY n x -
          realSphericalBesselY (n + 1) x) -
        (realSphericalBesselY n x - ((n : ℝ) + 2) / x * realSphericalBesselY (n + 1) x) := by
    rw [← hd.deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact deriv_realSphericalBesselY n ht
  rw [hd2, deriv_realSphericalBesselY n hx]
  field_simp [hx]
  ring

/-- Iterated spherical derivative of `cos t / t` for `x ≠ 0`:
`(x⁻¹ d/dx)^n (cos x / x) = (-1)^{n+1} x^{-n} y_n(x)`. -/
theorem sphericalDerivOp_cos_div :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      sphericalDerivOp n (fun t ↦ Real.cos t / t) x =
        (-1 : ℝ) ^ (n + 1) * x ^ (-(n : ℤ)) * realSphericalBesselY n x
  | 0, x, _ => by
      rw [sphericalDerivOp_zero, realSphericalBesselY_zero]
      simp [div_eq_mul_inv]
  | n + 1, x, hx => by
      have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-(n : ℝ) * x ^ (-(n : ℤ) - 1)) x := by
        refine ((hasDerivAt_pow n x).inv (pow_ne_zero n hx)).congr_deriv ?_
        rcases n with _ | m
        · simp
        · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have h1 : (x ^ (m + 1)) ^ 2 = x ^ (2 * m + 2) := by rw [← pow_mul]; congr 1; omega
          have h2 : x ^ (-((m : ℤ) + 1) - 1) = x ^ m / x ^ (2 * m + 2) := by
            rw [← zpow_natCast x m, ← zpow_natCast x (2 * m + 2), ← zpow_sub₀ hx]
            congr 1
            omega
          rw [h1, h2]
          ring
      have hprod : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (t ^ n)⁻¹ *
          realSphericalBesselY n t)
          ((-1 : ℝ) ^ (n + 1) * ((-(n : ℝ) * x ^ (-(n : ℤ) - 1)) * realSphericalBesselY n x +
            (x ^ n)⁻¹ * ((n : ℝ) / x * realSphericalBesselY n x -
              realSphericalBesselY (n + 1) x))) x :=
        ((hpow.const_mul ((-1 : ℝ) ^ (n + 1))).mul
          (hasDerivAt_realSphericalBesselY n hx)).congr_deriv (by ring)
      have hderiv_eq : deriv (sphericalDerivOp n (fun t ↦ Real.cos t / t)) x =
          (-1 : ℝ) ^ (n + 1) * ((-(n : ℝ) * x ^ (-(n : ℤ) - 1)) * realSphericalBesselY n x +
            (x ^ n)⁻¹ * ((n : ℝ) / x * realSphericalBesselY n x -
              realSphericalBesselY (n + 1) x)) := by
        rw [← hprod.deriv]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [eventually_ne_nhds hx] with t ht
        rw [sphericalDerivOp_cos_div n ht, zpow_neg, zpow_natCast]
      rw [sphericalDerivOp_succ, hderiv_eq]
      have hxpow1 : (x ^ n)⁻¹ * ((n : ℝ) / x) = (n : ℝ) * x ^ (-(n : ℤ) - 1) := by
        rw [← zpow_natCast x n, ← zpow_neg, div_eq_mul_inv, ← zpow_neg_one, ← mul_assoc,
          mul_comm (x ^ (-(n : ℤ))) (n : ℝ), mul_assoc, ← zpow_add₀ hx]
        congr 2
      have hxpow2 : x⁻¹ * (x ^ n)⁻¹ = x ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_natCast x n, ← zpow_neg, ← zpow_add₀ hx]
        congr 1
        omega
      rw [mul_add, mul_sub, ← mul_assoc ((x ^ n)⁻¹), hxpow1,
        show n + 2 = (n + 1) + 1 by omega, pow_succ (-1 : ℝ) (n + 1), ← hxpow2]
      ring

/-- **Rayleigh's formula** (Eq. (2)) for `y_n(x)` on `x ≠ 0`:
`y_n(x) = -(-x)^n (x⁻¹ d/dx)^n (cos x / x)`. -/
theorem realSphericalBesselY_rayleigh (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    realSphericalBesselY n x =
      -((-x) ^ n * sphericalDerivOp n (fun t ↦ Real.cos t / t) x) := by
  rw [sphericalDerivOp_cos_div n hx, neg_eq_neg_one_mul x, mul_pow]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_add, pow_mul]
    norm_num
  have hxinv : x ^ n * x ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_natCast x n, ← zpow_add₀ hx, add_neg_cancel, zpow_zero]
  calc realSphericalBesselY n x
      = -((-1 : ℝ) * 1 * realSphericalBesselY n x) := by ring
    _ = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) * (x ^ n * x ^ (-(n : ℤ))) *
          realSphericalBesselY n x) := by rw [hsign, hxinv]
    _ = -((-1 : ℝ) ^ n * x ^ n *
          ((-1 : ℝ) ^ (n + 1) * x ^ (-(n : ℤ)) * realSphericalBesselY n x)) := by ring

/-! ### Strict Laurent trigonometric expansions and Proposition 1 -/

/-- Strict integer Laurent polynomial multiplying `cos x` in the exact expansion of `y_n(x)`. -/
def yLaurentCosPoly : ℕ → LaurentPolynomial ℤ
  | 0 => -LaurentPolynomial.T (-1)
  | 1 => -LaurentPolynomial.T (-2)
  | n + 2 =>
      LaurentPolynomial.C (2 * (n : ℤ) + 3) * LaurentPolynomial.T (-1) *
        yLaurentCosPoly (n + 1) - yLaurentCosPoly n

/-- Strict integer Laurent polynomial multiplying `sin x` in the exact expansion of `y_n(x)`. -/
def yLaurentSinPoly : ℕ → LaurentPolynomial ℤ
  | 0 => 0
  | 1 => -LaurentPolynomial.T (-1)
  | n + 2 =>
      LaurentPolynomial.C (2 * (n : ℤ) + 3) * LaurentPolynomial.T (-1) *
        yLaurentSinPoly (n + 1) - yLaurentSinPoly n

/-- Definitional unfolding of `yLaurentCosPoly`. -/
theorem yLaurentCosPoly_def (n : ℕ) :
    yLaurentCosPoly n = match n with
      | 0 => -LaurentPolynomial.T (-1)
      | 1 => -LaurentPolynomial.T (-2)
      | m + 2 =>
          LaurentPolynomial.C (2 * (m : ℤ) + 3) * LaurentPolynomial.T (-1) *
            yLaurentCosPoly (m + 1) - yLaurentCosPoly m := by
  rcases n with _ | _ | _ <;> rfl

/-- Definitional unfolding of `yLaurentSinPoly`. -/
theorem yLaurentSinPoly_def (n : ℕ) :
    yLaurentSinPoly n = match n with
      | 0 => 0
      | 1 => -LaurentPolynomial.T (-1)
      | m + 2 =>
          LaurentPolynomial.C (2 * (m : ℤ) + 3) * LaurentPolynomial.T (-1) *
            yLaurentSinPoly (m + 1) - yLaurentSinPoly m := by
  rcases n with _ | _ | _ <;> rfl

/-- `yLaurentCosPoly n` is a strict univariate integer Laurent polynomial for every `n`. -/
theorem isStrictLaurentPoly_yLaurentCosPoly : ∀ n : ℕ, IsStrictLaurentPoly (yLaurentCosPoly n)
  | 0 => isStrictLaurentPoly_neg (isStrictLaurentPoly_T_neg_succ 0)
  | 1 => isStrictLaurentPoly_neg (isStrictLaurentPoly_T_neg_succ 1)
  | n + 2 => by
      rw [yLaurentCosPoly, mul_assoc]
      exact isStrictLaurentPoly_sub
        (isStrictLaurentPoly_C_mul _
          (isStrictLaurentPoly_T_neg_one_mul (isStrictLaurentPoly_yLaurentCosPoly (n + 1))))
        (isStrictLaurentPoly_yLaurentCosPoly n)

/-- `yLaurentSinPoly n` is a strict univariate integer Laurent polynomial for every `n`. -/
theorem isStrictLaurentPoly_yLaurentSinPoly : ∀ n : ℕ, IsStrictLaurentPoly (yLaurentSinPoly n)
  | 0 => isStrictLaurentPoly_zero
  | 1 => isStrictLaurentPoly_neg (isStrictLaurentPoly_T_neg_succ 0)
  | n + 2 => by
      rw [yLaurentSinPoly, mul_assoc]
      exact isStrictLaurentPoly_sub
        (isStrictLaurentPoly_C_mul _
          (isStrictLaurentPoly_T_neg_one_mul (isStrictLaurentPoly_yLaurentSinPoly (n + 1))))
        (isStrictLaurentPoly_yLaurentSinPoly n)

/-- Exact strict Laurent `cos`–`sin` expansion of `y_n(x)` for `x ≠ 0`:
`y_n(x) = P_n(x) cos x + Q_n(x) sin x`. -/
theorem realSphericalBesselY_eq_evalLaurentReal :
    ∀ (n : ℕ) {x : ℝ}, x ≠ 0 →
      realSphericalBesselY n x =
        evalLaurentReal (yLaurentCosPoly n) x * Real.cos x +
          evalLaurentReal (yLaurentSinPoly n) x * Real.sin x
  | 0, x, _ => by
      simp [realSphericalBesselY_zero, yLaurentCosPoly, yLaurentSinPoly, evalLaurentReal_neg,
        div_eq_mul_inv]
      ring
  | 1, x, _ => by
      simp [realSphericalBesselY_one, yLaurentCosPoly, yLaurentSinPoly, evalLaurentReal_neg,
        zpow_neg, div_eq_mul_inv]
      ring
  | n + 2, x, hx => by
      rw [realSphericalBesselY_add_two, realSphericalBesselY_eq_evalLaurentReal (n + 1) hx,
        realSphericalBesselY_eq_evalLaurentReal n hx]
      simp only [yLaurentCosPoly, yLaurentSinPoly, mul_assoc, evalLaurentReal_sub,
        evalLaurentReal_C_mul, evalLaurentReal_T_neg_one_mul _ hx]
      push_cast
      ring

/-- **Proposition 1 (Part 1, Eq. (5))**: for `x ≠ 0`, the strict Laurent `cos`–`sin` equation
generated from row `n` of Table 1 is equivalent to `y_n(x) = c₀`. -/
theorem laurent_cos_sin_eq_iff_realSphericalBesselY_eq (n : ℕ) {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (yLaurentCosPoly n) x * Real.cos x +
      evalLaurentReal (yLaurentSinPoly n) x * Real.sin x = c₀ ↔
    realSphericalBesselY n x = c₀ := by
  rw [← realSphericalBesselY_eq_evalLaurentReal n hx]

/-- **Proposition 1 (Part 2, `thm:yn`, Eq. (5))**: over any partition `I : ℤ → Set ℝ` of `ℝ \ {0}`
into monotonic branch intervals on which `y_n` is injective, the nonzero real solutions of
`P_n(x) cos x + Q_n(x) sin x = c₀` are precisely `x = branchInverse (y_n) (I b) c₀` for branches
`b` whose range contains `c₀`. -/
theorem laurent_cos_sin_eq_iff_exists_branch (n : ℕ) {I : ℤ → Set ℝ}
    (hcov : ({0}ᶜ : Set ℝ) ⊆ ⋃ b : ℤ, I b)
    (hinj : ∀ b : ℤ, Set.InjOn (realSphericalBesselY n) (I b))
    {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (yLaurentCosPoly n) x * Real.cos x +
      evalLaurentReal (yLaurentSinPoly n) x * Real.sin x = c₀ ↔
    ∃ b : ℤ, c₀ ∈ realSphericalBesselY n '' I b ∧
      x = branchInverse (realSphericalBesselY n) (I b) c₀ := by
  rw [laurent_cos_sin_eq_iff_realSphericalBesselY_eq n hx]
  exact mem_domain_and_eq_iff_exists_branch hcov hinj hx

/-- When the branch intervals `I b` for `realSphericalBesselY n` are pairwise disjoint, any
solution represented via `branchInverse` comes from a unique branch index `b`. -/
theorem prop1_unique_branch_of_pairwise_disjoint (n : ℕ) {I : ℤ → Set ℝ}
    (hdisj : ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (I b₁) (I b₂)) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ realSphericalBesselY n '' I b₁) (hc₂ : c₀ ∈ realSphericalBesselY n '' I b₂)
    (heq : branchInverse (realSphericalBesselY n) (I b₁) c₀ =
      branchInverse (realSphericalBesselY n) (I b₂) c₀) :
    b₁ = b₂ :=
  unique_branch_of_pairwise_disjoint hdisj hc₁ hc₂ heq

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_evalLaurentReal_atTop {p : LaurentPolynomial ℤ}
    (hp : IsStrictLaurentPoly p) : Tendsto (evalLaurentReal p) atTop (𝓝 0) := by
  have heval : evalLaurentReal p = fun x ↦ p.coeff.sum fun k a ↦ (a : ℝ) * x ^ k :=
    funext (evalLaurentReal_def p)
  rw [heval]
  refine tendsto_finset_sum_zero p.coeff.support _ fun k hk ↦ ?_
  have hklt : k < 0 := (isStrictLaurentPoly_iff_support_lt_zero p).mp hp k hk
  let m : ℕ := (-k - 1).toNat
  have hkeq : k = -((m + 1 : ℕ) : ℤ) := by omega
  have hpow : Tendsto (fun x : ℝ ↦ x ^ k) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero m)).inv_tendsto_atTop
    refine h1.congr fun x ↦ ?_
    rw [hkeq, zpow_neg, zpow_natCast]
    rfl
  simpa using hpow.const_mul (p.coeff k : ℝ)

private lemma tendsto_mul_bdd_one_atTop {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ x : ℝ, |g x| ≤ 1) : Tendsto (fun x : ℝ ↦ f x * g x) atTop (𝓝 0) := by
  have habs0 : Tendsto (fun x : ℝ ↦ |f x|) atTop (𝓝 0) := by simpa using hf.abs
  have hneg0 : Tendsto (fun x : ℝ ↦ -|f x|) atTop (𝓝 0) := by simpa using habs0.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg0 habs0 (fun x ↦ ?_) (fun x ↦ ?_)
  · have h : |f x * g x| ≤ |f x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg x)
    exact (abs_le.mp h).1
  · have h : |f x * g x| ≤ |f x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg x)
    exact (abs_le.mp h).2

/-- **Section 2, bullet 5**: `y_n(x) → 0` as `x → +∞` for every order `n`. -/
theorem tendsto_realSphericalBesselY_atTop (n : ℕ) :
    Tendsto (realSphericalBesselY n) atTop (𝓝 0) := by
  have hcos := tendsto_mul_bdd_one_atTop
    (tendsto_evalLaurentReal_atTop (isStrictLaurentPoly_yLaurentCosPoly n)) Real.abs_cos_le_one
  have hsin := tendsto_mul_bdd_one_atTop
    (tendsto_evalLaurentReal_atTop (isStrictLaurentPoly_yLaurentSinPoly n)) Real.abs_sin_le_one
  have hsum : Tendsto (fun x : ℝ ↦ evalLaurentReal (yLaurentCosPoly n) x * Real.cos x +
      evalLaurentReal (yLaurentSinPoly n) x * Real.sin x) atTop (𝓝 0) := by
    simpa using hcos.add hsin
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [realSphericalBesselY_eq_evalLaurentReal n hx.ne']

/-- **Section 2, bullet 4**: `x^{n+1} y_n(x) → -(2n - 1)!!` as `x → 0⁺`, showing that `y_n` has
a pole of order `n + 1` at the origin with negative leading coefficient. -/
theorem tendsto_mul_pow_realSphericalBesselY_nhdsGT_zero (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (n + 1) * realSphericalBesselY n x)
      (𝓝[>] 0) (𝓝 (-(Nat.doubleFactorial (2 * n - 1) : ℝ))) := by
  have hcont : Tendsto (fun x : ℝ ↦ (Complex.hankelPolyFactor n (x : ℂ)).im)
      (𝓝 0) (𝓝 (-(Nat.doubleFactorial (2 * n - 1) : ℝ))) := by
    have h0 : (Complex.hankelPolyFactor n 0).im = -(Nat.doubleFactorial (2 * n - 1) : ℝ) := by
      rw [Complex.hankelPolyFactor_zero]
      simp
    rw [← h0]
    exact (Complex.continuous_im.comp
      ((Complex.continuous_hankelPolyFactor n).comp Complex.continuous_ofReal)).continuousAt
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hh := congr_arg Complex.im (Complex.mul_pow_sphericalHankel1_eq_hankelPolyFactor n hzx)
  rw [← Complex.ofReal_pow] at hh
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
    Complex.sphericalHankel1_def, Complex.add_im, Complex.I_re, Complex.I_im, one_mul,
    Complex.sphericalBesselJ_ofReal_im_eq_zero] at hh
  exact hh.symm

/-- **Section 2, bullet 4 & Table 2 (`m = 0`, `FromAbove`)**: `y_n(x) → -∞` as `x → 0⁺` for
every order `n`. -/
theorem tendsto_realSphericalBesselY_nhdsGT_zero (n : ℕ) :
    Tendsto (realSphericalBesselY n) (𝓝[>] 0) atBot := by
  have hmul := tendsto_mul_pow_realSphericalBesselY_nhdsGT_zero n
  have hpow : Tendsto (fun x : ℝ ↦ (x ^ (n + 1))⁻¹) (𝓝[>] 0) atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((continuous_pow (n + 1)).continuousAt (x := (0 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos hx (n + 1)
  have hneg : -(Nat.doubleFactorial (2 * n - 1) : ℝ) < 0 := by
    have hpos : (0 : ℝ) < (Nat.doubleFactorial (2 * n - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    linarith
  refine (hpow.atTop_mul_neg hneg hmul).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact inv_mul_cancel_left₀ (pow_ne_zero (n + 1) (ne_of_gt hx)) _

private lemma tendsto_neg_nhdsLT_nhdsGT :
    Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (0 : ℝ))
      (continuous_neg.continuousAt (x := (0 : ℝ)))),
    Eventually.mono self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx⟩

/-- **Section 2, bullet 4 (two-sided pole limit)**:
`x^{n+1} y_n(x) → -(2n - 1)!!` as `x → 0` (`x ≠ 0`). -/
theorem tendsto_mul_pow_realSphericalBesselY_nhdsNE_zero (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (n + 1) * realSphericalBesselY n x)
      (𝓝[≠] 0) (𝓝 (-(Nat.doubleFactorial (2 * n - 1) : ℝ))) := by
  have hgt := tendsto_mul_pow_realSphericalBesselY_nhdsGT_zero n
  have hlt : Tendsto (fun x : ℝ ↦ x ^ (n + 1) * realSphericalBesselY n x)
      (𝓝[<] 0) (𝓝 (-(Nat.doubleFactorial (2 * n - 1) : ℝ))) := by
    refine (hgt.comp tendsto_neg_nhdsLT_nhdsGT).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [realSphericalBesselY_neg_arg, neg_eq_neg_one_mul x, mul_pow]
    have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc, mul_left_comm (x ^ (n + 1)), ← mul_assoc, hsq, one_mul]
  rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Iio_union_Ioi]]
  exact hlt.sup hgt

/-- **Section 2, bullet 4 (left-hand pole limit, even order)**: `y_n(x) → +∞` as `x → 0⁻`
for every even order `n`. -/
theorem tendsto_realSphericalBesselY_nhdsLT_zero_of_even {n : ℕ} (hn : Even n) :
    Tendsto (realSphericalBesselY n) (𝓝[<] 0) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp
    ((tendsto_realSphericalBesselY_nhdsGT_zero n).comp tendsto_neg_nhdsLT_nhdsGT)).congr
    fun x ↦ by simp [realSphericalBesselY_neg_of_even hn x]

/-- **Section 2, bullet 4 (left-hand pole limit, odd order)**: `y_n(x) → -∞` as `x → 0⁻`
for every odd order `n`. -/
theorem tendsto_realSphericalBesselY_nhdsLT_zero_of_odd {n : ℕ} (hn : Odd n) :
    Tendsto (realSphericalBesselY n) (𝓝[<] 0) atBot :=
  ((tendsto_realSphericalBesselY_nhdsGT_zero n).comp tendsto_neg_nhdsLT_nhdsGT).congr
    fun x ↦ by simp [realSphericalBesselY_neg_of_odd hn x]

/-- **Table 2 (`m = 0`, `FromBelow`)**: `y_0(x) → +∞` as `x → 0⁻`. -/
theorem tendsto_realSphericalBesselY_zero_nhdsLT_zero :
    Tendsto (realSphericalBesselY 0) (𝓝[<] 0) atTop :=
  tendsto_realSphericalBesselY_nhdsLT_zero_of_even Even.zero

private lemma tendsto_mul_realSphericalBesselY_sub_im_atTop (n : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        x * realSphericalBesselY n x -
          ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ))).im)
      atTop (𝓝 0) := by
  let rem (x : ℝ) : ℂ :=
    ∑ i ∈ Finset.range n,
      ((Complex.hankelCoeff n (i + 1) : ℂ) / (2 : ℂ) ^ (i + 1)) *
        Complex.I ^ (i + 1) * ((x : ℂ) ^ (i + 1))⁻¹
  have hrem_tendsto : Tendsto (fun x : ℝ ↦ ‖rem x‖) atTop (𝓝 0) := by
    have hsum_le : ∀ x : ℝ,
        ‖rem x‖ ≤ ∑ i ∈ Finset.range n,
          ‖((Complex.hankelCoeff n (i + 1) : ℂ) / (2 : ℂ) ^ (i + 1)) *
            Complex.I ^ (i + 1)‖ * (|x| ^ (i + 1))⁻¹ := by
      intro x
      refine (norm_sum_le (Finset.range n) _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hsum_le ?_
    refine tendsto_finset_sum_zero (Finset.range n) _ fun i _ ↦ ?_
    have hpow : Tendsto (fun x : ℝ ↦ (|x| ^ (i + 1))⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero i)).inv_tendsto_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [abs_of_nonneg hx]
      rfl
    simpa using hpow.const_mul
      ‖((Complex.hankelCoeff n (i + 1) : ℂ) / (2 : ℂ) ^ (i + 1)) * Complex.I ^ (i + 1)‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrem_tendsto)
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hzn : (x : ℂ) ^ n ≠ 0 := pow_ne_zero n hzx
  have hhankel := Complex.mul_pow_sphericalHankel1_eq_hankelPolyFactor n hzx
  rw [Complex.hankelPolyFactor_def, Finset.sum_range_succ'] at hhankel
  simp only [Nat.sub_zero, Complex.hankelCoeff_zero_right, Nat.cast_one, pow_zero,
    div_one, one_mul] at hhankel
  have hdiv : (x : ℂ) * Complex.sphericalHankel1 n (x : ℂ) =
      (-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ)) * (1 + rem x) := by
    have h1 : (x : ℂ) * Complex.sphericalHankel1 n (x : ℂ) =
        ((x : ℂ) ^ (n + 1) * Complex.sphericalHankel1 n (x : ℂ)) / (x : ℂ) ^ n := by
      rw [pow_succ', mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hzn]
    rw [h1, hhankel, mul_div_assoc, add_div, div_self hzn, add_comm _ (1 : ℂ),
      div_eq_mul_inv, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < n := Finset.mem_range.mp hi
    have hsub : n - (i + 1) + (i + 1) = n := Nat.sub_add_cancel hilt
    have hpow_split : (x : ℂ) ^ n = (x : ℂ) ^ (n - (i + 1)) * (x : ℂ) ^ (i + 1) := by
      conv_lhs => rw [← hsub, pow_add]
    rw [mul_assoc]
    congr 1
    rw [hpow_split, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hzx), one_mul]
  have him_eq :
      x * realSphericalBesselY n x -
        ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ))).im =
      ((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ)) * rem x).im := by
    have hlhs : ((x : ℂ) * Complex.sphericalHankel1 n (x : ℂ)).im =
        x * realSphericalBesselY n x := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        zero_add, Complex.sphericalHankel1_def, Complex.add_im, Complex.I_re, Complex.I_im,
        one_mul, Complex.sphericalBesselJ_ofReal_im_eq_zero, realSphericalBesselY_def]
    rw [← hlhs, hdiv, mul_add, mul_one, Complex.add_im]
    ring
  rw [Real.norm_eq_abs, him_eq]
  calc |((-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ)) * rem x).im|
      ≤ ‖(-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ)) * rem x‖ :=
        Complex.abs_im_le_norm _
    _ = ‖(-Complex.I) ^ (n + 1)‖ * ‖Complex.exp (Complex.I * (x : ℂ))‖ * ‖rem x‖ := by
        rw [norm_mul, norm_mul]
    _ = ‖rem x‖ := by
        rw [norm_pow, norm_neg, Complex.norm_I, one_pow, Complex.norm_exp_I_mul_ofReal,
          one_mul, one_mul]

/-- **Section 2, bullet 5 (even order, `x → +∞`)**:
`x * y_{2m}(x) - (-1)^{m+1} cos x → 0` as `x → +∞`. -/
theorem tendsto_mul_realSphericalBesselY_even_sub_cos (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m) x - (-1 : ℝ) ^ (m + 1) * Real.cos x)
      atTop (𝓝 0) := by
  have hpowI : (-Complex.I) ^ (2 * m + 1) = (-1 : ℂ) ^ (m + 1) * Complex.I := by
    have h2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    calc (-Complex.I) ^ (2 * m + 1)
        = ((-Complex.I) ^ 2) ^ m * (-Complex.I) := by rw [pow_add, pow_mul, pow_one]
      _ = (-1 : ℂ) ^ m * (-Complex.I) := by rw [h2]
      _ = (-1 : ℂ) ^ (m + 1) * Complex.I := by rw [pow_succ]; ring
  refine (tendsto_mul_realSphericalBesselY_sub_im_atTop (2 * m)).congr fun x ↦ ?_
  have hlead : ((-Complex.I) ^ (2 * m + 1) * Complex.exp (Complex.I * (x : ℂ))).im =
      (-1 : ℝ) ^ (m + 1) * Real.cos x := by
    rw [hpowI, mul_assoc, mul_comm Complex.I (x : ℂ), Complex.exp_mul_I]
    rcases Nat.even_or_odd (m + 1) with he | ho
    · rw [he.neg_one_pow, he.neg_one_pow]
      simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    · rw [ho.neg_one_pow, ho.neg_one_pow]
      simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hlead]

/-- **Section 2, bullet 5 (odd order, `x → +∞`)**:
`x * y_{2m+1}(x) - (-1)^{m+1} sin x → 0` as `x → +∞`. -/
theorem tendsto_mul_realSphericalBesselY_odd_sub_sin (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m + 1) x - (-1 : ℝ) ^ (m + 1) * Real.sin x)
      atTop (𝓝 0) := by
  have hpowI : (-Complex.I) ^ (2 * m + 1 + 1) = (-1 : ℂ) ^ (m + 1) := by
    have h2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, h2]
  refine (tendsto_mul_realSphericalBesselY_sub_im_atTop (2 * m + 1)).congr fun x ↦ ?_
  have hlead : ((-Complex.I) ^ (2 * m + 1 + 1) * Complex.exp (Complex.I * (x : ℂ))).im =
      (-1 : ℝ) ^ (m + 1) * Real.sin x := by
    rw [hpowI, mul_comm Complex.I (x : ℂ), Complex.exp_mul_I]
    rcases Nat.even_or_odd (m + 1) with he | ho
    · rw [he.neg_one_pow, he.neg_one_pow]
      simp [Complex.sin_ofReal_re]
    · rw [ho.neg_one_pow, ho.neg_one_pow]
      simp [Complex.sin_ofReal_re]
  rw [hlead]

/-- **Section 2, bullet 5 (even order, `x → -∞`)**:
`x * y_{2m}(x) - (-1)^{m+1} cos x → 0` as `x → -∞`. -/
theorem tendsto_mul_realSphericalBesselY_even_sub_cos_atBot (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m) x - (-1 : ℝ) ^ (m + 1) * Real.cos x)
      atBot (𝓝 0) := by
  have hcomp := (tendsto_mul_realSphericalBesselY_even_sub_cos m).comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun x ↦ ?_
  simp only [Function.comp_apply, realSphericalBesselY_neg_of_even (even_two_mul m), Real.cos_neg]
  ring

/-- **Section 2, bullet 5 (odd order, `x → -∞`)**:
`x * y_{2m+1}(x) - (-1)^{m+1} sin x → 0` as `x → -∞`. -/
theorem tendsto_mul_realSphericalBesselY_odd_sub_sin_atBot (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m + 1) x - (-1 : ℝ) ^ (m + 1) * Real.sin x)
      atBot (𝓝 0) := by
  have hcomp :=
    ((tendsto_mul_realSphericalBesselY_odd_sub_sin m).comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at hcomp
  refine hcomp.congr fun x ↦ ?_
  simp only [Function.comp_apply, realSphericalBesselY_neg_of_odd ⟨m, rfl⟩, Real.sin_neg]
  ring

private lemma exists_realSphericalBesselY_eq_zero_of_even (m : ℕ) :
    ∃ x : ℝ, 0 < x ∧ realSphericalBesselY (2 * m) x = 0 := by
  let n : ℕ := 2 * m
  have hasymp : Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY n x - (-1 : ℝ) ^ (m + 1) * Real.cos x)
      atTop (𝓝 0) := tendsto_mul_realSphericalBesselY_even_sub_cos m
  rw [Metric.tendsto_atTop] at hasymp
  obtain ⟨B, hB⟩ := hasymp (1 / 2) (by norm_num)
  let k : ℕ := Nat.ceil (max B 1 / (2 * Real.pi))
  let x₁ : ℝ := 2 * (k : ℝ) * Real.pi
  let x₂ : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hk_ge : max B 1 ≤ x₁ := by
    have hceil : max B 1 / (2 * Real.pi) ≤ (k : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hpi2).mp hceil
    dsimp only [x₁]
    linarith
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (by positivity) ((le_max_right B 1).trans hk_ge)
  have hx₁_le_x₂ : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith [Real.pi_pos]
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁_le_x₂
  have hcos1 : Real.cos x₁ = 1 := by
    have h : x₁ = (k : ℕ) * (2 * Real.pi) := by dsimp only [x₁]; ring
    rw [h, Real.cos_nat_mul_two_pi]
  have hcos2 : Real.cos x₂ = -1 := by
    have h : x₂ = x₁ + Real.pi := by dsimp only [x₁, x₂]; ring
    rw [h, Real.cos_add_pi, hcos1]
  have h1 := hB x₁ ((le_max_left B 1).trans hk_ge)
  have h2 := hB x₂ (((le_max_left B 1).trans hk_ge).trans hx₁_le_x₂)
  rw [Real.dist_eq, sub_zero, abs_lt, hcos1] at h1
  rw [Real.dist_eq, sub_zero, abs_lt, hcos2] at h2
  have hs2 : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨m + 1, by omega⟩
  have hval1 : 0 < (-1 : ℝ) ^ (m + 1) * realSphericalBesselY n x₁ := by
    have hmul : 0 < (-1 : ℝ) ^ (m + 1) * (x₁ * realSphericalBesselY n x₁) := by
      have hid : (-1 : ℝ) ^ (m + 1) * (x₁ * realSphericalBesselY n x₁) =
          ((-1 : ℝ) ^ (m + 1)) ^ 2 +
            (-1 : ℝ) ^ (m + 1) * (x₁ * realSphericalBesselY n x₁ - (-1 : ℝ) ^ (m + 1) * 1) := by
        ring
      rw [hid, hs2]
      rcases Nat.even_or_odd (m + 1) with he | ho
      · rw [he.neg_one_pow] at *; linarith [h1.1]
      · rw [ho.neg_one_pow] at *; linarith [h1.2]
    have hmul' : 0 < x₁ * ((-1 : ℝ) ^ (m + 1) * realSphericalBesselY n x₁) := by linarith
    exact pos_of_mul_pos_right hmul' hx₁_pos.le
  have hval2 : (-1 : ℝ) ^ (m + 1) * realSphericalBesselY n x₂ < 0 := by
    have hmul : (-1 : ℝ) ^ (m + 1) * (x₂ * realSphericalBesselY n x₂) < 0 := by
      have hid : (-1 : ℝ) ^ (m + 1) * (x₂ * realSphericalBesselY n x₂) =
          -((-1 : ℝ) ^ (m + 1)) ^ 2 +
            (-1 : ℝ) ^ (m + 1) * (x₂ * realSphericalBesselY n x₂ - (-1 : ℝ) ^ (m + 1) * (-1)) := by
        ring
      rw [hid, hs2]
      rcases Nat.even_or_odd (m + 1) with he | ho
      · rw [he.neg_one_pow] at *; linarith [h2.2]
      · rw [ho.neg_one_pow] at *; linarith [h2.1]
    have hmul' : x₂ * ((-1 : ℝ) ^ (m + 1) * realSphericalBesselY n x₂) < 0 := by linarith
    exact neg_of_mul_neg_right hmul' hx₂_pos.le
  have hcont : ContinuousOn (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1) * realSphericalBesselY n t)
      (Icc x₁ x₂) := by
    refine ContinuousOn.const_smul ?_ ((-1 : ℝ) ^ (m + 1))
    intro t ht
    exact (hasDerivAt_realSphericalBesselY n
      (lt_of_lt_of_le hx₁_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc' hx₁_le_x₂ hcont ⟨hval2.le, hval1.le⟩
  have hsne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨x, lt_of_lt_of_le hx₁_pos hxmem.1, (mul_eq_zero.mp hxeq).resolve_left hsne⟩

private lemma exists_realSphericalBesselY_eq_of_neg {n : ℕ} {c₀ : ℝ} (hc : c₀ < 0) :
    ∃ x : ℝ, 0 < x ∧ realSphericalBesselY n x = c₀ := by
  have ha_ev : ∀ᶠ a : ℝ in 𝓝[>] 0, realSphericalBesselY n a < c₀ :=
    (tendsto_realSphericalBesselY_nhdsGT_zero n).eventually (eventually_lt_atBot c₀)
  obtain ⟨a, ha_lt, ha_pos⟩ := (ha_ev.and self_mem_nhdsWithin).exists
  have hb_ev : ∀ᶠ b : ℝ in atTop, c₀ < realSphericalBesselY n b :=
    (tendsto_realSphericalBesselY_atTop n).eventually (eventually_gt_nhds hc)
  obtain ⟨b, hb_gt, hb_gt_a⟩ := (hb_ev.and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (realSphericalBesselY n) (Icc a b) := fun t ht ↦
    (hasDerivAt_realSphericalBesselY n
      (lt_of_lt_of_le ha_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc hb_gt_a.le hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨x, lt_of_lt_of_le ha_pos hxmem.1, hxeq⟩

/-- **Section 2, bullet 2**: for every even order `n` and every real `c₀`, the equation
`y_n(x) = c₀` has at least one nonzero real solution. -/
theorem exists_realSphericalBesselY_eq_of_even {n : ℕ} (hn : Even n) (c₀ : ℝ) :
    ∃ x : ℝ, x ≠ 0 ∧ realSphericalBesselY n x = c₀ := by
  rcases lt_trichotomy c₀ 0 with hlt | rfl | hgt
  · obtain ⟨x, hxpos, hxeq⟩ := exists_realSphericalBesselY_eq_of_neg hlt
    exact ⟨x, hxpos.ne', hxeq⟩
  · obtain ⟨m, rfl⟩ := hn
    rw [← two_mul]
    obtain ⟨x, hxpos, hxeq⟩ := exists_realSphericalBesselY_eq_zero_of_even m
    exact ⟨x, hxpos.ne', hxeq⟩
  · obtain ⟨x, hxpos, hxeq⟩ := exists_realSphericalBesselY_eq_of_neg (neg_lt_zero.mpr hgt)
    refine ⟨-x, neg_ne_zero.mpr hxpos.ne', ?_⟩
    rw [realSphericalBesselY_neg_of_even hn, hxeq, neg_neg]

/-- **Section 2, bullet 3 (positive global/local maximum for odd order)**: for every odd order
`n`, `y_n` attains a strictly positive global maximum on `(0, ∞)` at some `x₁ > 0`, with
`y_n'(x₁) = 0`. -/
theorem exists_pos_globalMax_realSphericalBesselY_of_odd {n : ℕ} (hn : Odd n) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ 0 < realSphericalBesselY n x₁ ∧
      deriv (realSphericalBesselY n) x₁ = 0 ∧
      ∀ x : ℝ, 0 < x → realSphericalBesselY n x ≤ realSphericalBesselY n x₁ := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (tendsto_mul_realSphericalBesselY_odd_sub_sin m)
    (1 / 2) (by norm_num)
  let k : ℕ := Nat.ceil (max B 1 / (2 * Real.pi))
  let x₀ : ℝ := (k : ℕ) * (2 * Real.pi) +
    if Even (m + 1) then Real.pi / 2 else Real.pi + Real.pi / 2
  have hx₀_ge : max B 1 ≤ x₀ := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
      (Nat.le_ceil (max B 1 / (2 * Real.pi)))
    dsimp only [x₀]; split_ifs <;> linarith [Real.pi_pos]
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by positivity) ((le_max_right B 1).trans hx₀_ge)
  have hlead : (-1 : ℝ) ^ (m + 1) * Real.sin x₀ = 1 := by
    dsimp only [x₀]; split_ifs with he
    · rw [he.neg_one_pow, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi, one_mul]
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, ← add_assoc, Real.sin_add_pi_div_two,
        Real.cos_add_pi, Real.cos_nat_mul_two_pi]; norm_num
  have hB0 := hB x₀ ((le_max_left B 1).trans hx₀_ge)
  rw [Real.dist_eq, sub_zero, abs_lt, hlead] at hB0
  have hy₀ : 0 < realSphericalBesselY (2 * m + 1) x₀ :=
    pos_of_mul_pos_right (by linarith [hB0.1]) hx₀_pos.le
  obtain ⟨u, hu_pos, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_realSphericalBesselY_nhdsGT_zero (2 * m + 1)).eventually (eventually_lt_atBot 0))
  let a : ℝ := min (u / 2) (x₀ / 2)
  have ha_pos : 0 < a := lt_min (half_pos hu_pos) (half_pos hx₀_pos)
  have ha_lt_x₀ : a < x₀ := (min_le_right _ _).trans_lt (half_lt_self hx₀_pos)
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    ((tendsto_realSphericalBesselY_atTop (2 * m + 1)).eventually (eventually_lt_nhds hy₀))
  let b : ℝ := max B₁ (x₀ + 1)
  have hx₀_lt_b : x₀ < b := lt_of_lt_of_le (lt_add_one x₀) (le_max_right _ _)
  have hcont : ContinuousOn (realSphericalBesselY (2 * m + 1)) (Icc a b) := fun t ht ↦
    (hasDerivAt_realSphericalBesselY (2 * m + 1)
      (lt_of_lt_of_le ha_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (ha_lt_x₀.trans hx₀_lt_b).le) hcont
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le ha_pos hx₁_mem.1
  have hy₁_ge_y₀ : realSphericalBesselY (2 * m + 1) x₀ ≤ realSphericalBesselY (2 * m + 1) x₁ :=
    hx₁_max ⟨ha_lt_x₀.le, hx₀_lt_b.le⟩
  have hmax : ∀ x : ℝ, 0 < x →
      realSphericalBesselY (2 * m + 1) x ≤ realSphericalBesselY (2 * m + 1) x₁ := fun x hx ↦ by
    rcases le_total x a with hxa | hax
    · have : realSphericalBesselY (2 * m + 1) x < 0 :=
        hu_sub ⟨hx, hxa.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hu_pos))⟩
      linarith
    · rcases le_total x b with hxb | hbx
      · exact hx₁_max ⟨hax, hxb⟩
      · exact (hB₁ x ((le_max_left B₁ (x₀ + 1)).trans hbx)).le.trans hy₁_ge_y₀
  exact ⟨x₁, hx₁_pos, hy₀.trans_le hy₁_ge_y₀,
    IsLocalMax.deriv_eq_zero (Eventually.mono (Ioi_mem_nhds hx₁_pos) hmax), hmax⟩

/-- **Section 2, bullet 3**: for every odd order `n`, any `x₁ > 0`, and every real `c₀ ≤ y_n(x₁)`,
the equation `y_n(x) = c₀` has at least two nonzero real solutions `x₁' ∈ (0, x₁]` and
`x₂' = -x₁' < 0`. -/
theorem exists_two_realSphericalBesselY_eq_of_odd {n : ℕ} (hn : Odd n) {x₁ : ℝ} (hx₁ : 0 < x₁)
    {c₀ : ℝ} (hc : c₀ ≤ realSphericalBesselY n x₁) :
    ∃ x₁' x₂' : ℝ,
      0 < x₁' ∧ x₁' ≤ x₁ ∧ x₂' < 0 ∧
      realSphericalBesselY n x₁' = c₀ ∧ realSphericalBesselY n x₂' = c₀ := by
  have ha_ev : ∀ᶠ a : ℝ in 𝓝[>] 0, realSphericalBesselY n a < c₀ :=
    (tendsto_realSphericalBesselY_nhdsGT_zero n).eventually (eventually_lt_atBot c₀)
  obtain ⟨a, ha_lt, ha_pos, ha_lt_x₁⟩ := (ha_ev.and (Ioo_mem_nhdsGT hx₁)).exists
  have hcont : ContinuousOn (realSphericalBesselY n) (Icc a x₁) := fun t ht ↦
    (hasDerivAt_realSphericalBesselY n
      (lt_of_lt_of_le ha_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x₁', hx₁'mem, hx₁'eq⟩ := intermediate_value_Icc ha_lt_x₁.le hcont ⟨ha_lt.le, hc⟩
  have hx₁'_pos : 0 < x₁' := lt_of_lt_of_le ha_pos hx₁'mem.1
  refine ⟨x₁', -x₁', hx₁'_pos, hx₁'mem.2, neg_lt_zero.mpr hx₁'_pos, hx₁'eq, ?_⟩
  rw [realSphericalBesselY_neg_of_odd hn, hx₁'eq]

/-! ### The Dottie number, its closed form via `y_0⁻¹`, and the generalized Dottie equation -/

private lemma cos_lt_deg4 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t = Real.sin t - (t - t ^ 3 / 6) := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.cos_zero] at h0
  norm_num at h0
  exact h0

private lemma sin_lt_deg5 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (cos_lt_deg4 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.sin_zero] at h0
  norm_num at h0
  exact h0

private lemma cos_gt_deg6 {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  let g (t : ℝ) : ℝ := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t = (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (sin_lt_deg5 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.cos_zero] at h0
  norm_num at h0
  exact h0

private lemma sin_gt_deg7 {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x := by
  let g (t : ℝ) : ℝ := Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t = Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (cos_gt_deg6 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.sin_zero] at h0
  norm_num at h0
  exact h0

private lemma cos_lt_deg8 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  let g (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t = Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (sin_gt_deg7 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.cos_zero] at h0
  norm_num at h0
  exact h0

private lemma sin_lt_deg9 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  let g (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t =
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (cos_lt_deg8 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.sin_zero] at h0
  norm_num at h0
  exact h0

private lemma cos_gt_deg10 {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 < Real.cos x := by
  let g (t : ℝ) : ℝ :=
    Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : deriv g t =
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := by
      simp (disch := fun_prop) [g]
      ring
    rw [hd]
    exact sub_pos.mpr (sin_lt_deg9 ht)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  simp only [g, Real.cos_zero] at h0
  norm_num at h0
  exact h0

/-- Existence of a real solution to `cos x = x` in `(0.739085, 0.739086)`. -/
theorem exists_cos_eq_self :
    ∃ x : ℝ, (0.739085 : ℝ) < x ∧ x < 0.739086 ∧ Real.cos x = x := by
  let a : ℝ := 0.739085
  let b : ℝ := 0.739086
  have ha : a < Real.cos a := by
    have h := cos_gt_deg10 (by norm_num : (0 : ℝ) < a)
    have hpoly : a < 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 +
        a ^ 8 / 40320 - a ^ 10 / 3628800 := by
      dsimp only [a]
      norm_num
    exact lt_trans hpoly h
  have hb : Real.cos b < b := by
    have h := cos_lt_deg8 (by norm_num : (0 : ℝ) < b)
    have hpoly : 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 + b ^ 8 / 40320 < b := by
      dsimp only [b]
      norm_num
    exact lt_trans h hpoly
  have h0 : (0 : ℝ) ∈ Icc (Real.cos b - b) (Real.cos a - a) := ⟨by linarith, by linarith⟩
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc' (by norm_num : a ≤ b)
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.cos t - t) (Icc a b)) h0
  have hxcos : Real.cos x = x := sub_eq_zero.mp hxeq
  have hxa : a < x := lt_of_le_of_ne hxmem.1 (by rintro rfl; linarith)
  have hxb : x < b := lt_of_le_of_ne hxmem.2 (by rintro rfl; linarith)
  exact ⟨x, hxa, hxb, hxcos⟩

/-- The Dottie number, the unique real fixed point of `cos x = x` (`≈ 0.73908513321516`). -/
def dottieNumber : ℝ :=
  Classical.choose exists_cos_eq_self

/-- Definitional unfolding of `dottieNumber`. -/
theorem dottieNumber_def : dottieNumber = Classical.choose exists_cos_eq_self := by
  unfold dottieNumber
  rfl

/-- The Dottie number satisfies `cos dottieNumber = dottieNumber`. -/
theorem dottieNumber_spec : Real.cos dottieNumber = dottieNumber :=
  (Classical.choose_spec exists_cos_eq_self).2.2

/-- Tight numerical enclosure `0.739085 < dottieNumber < 0.739086`. -/
theorem dottieNumber_bounds : (0.739085 : ℝ) < dottieNumber ∧ dottieNumber < 0.739086 :=
  ⟨(Classical.choose_spec exists_cos_eq_self).1,
   (Classical.choose_spec exists_cos_eq_self).2.1⟩

/-- Uniqueness of the Dottie number: any real solution to `cos x = x` equals `dottieNumber`. -/
theorem eq_dottieNumber_of_cos_eq {x : ℝ} (hx : Real.cos x = x) : x = dottieNumber := by
  have hx0 : 0 ≤ x := by
    by_contra hlt
    push Not at hlt
    have hge : -1 ≤ x := by linarith [Real.neg_one_le_cos x]
    have habs : |x| ≤ 1 := abs_le.mpr ⟨hge, by linarith⟩
    linarith [Real.cos_pos_of_le_one habs]
  have hx1 : x ≤ 1 := by linarith [Real.cos_le_one x]
  have hd0 : 0 ≤ dottieNumber := by linarith [dottieNumber_bounds.1]
  have hd1 : dottieNumber ≤ 1 := by linarith [dottieNumber_bounds.2]
  have hanti : StrictAntiOn (fun t : ℝ ↦ Real.cos t - t) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : deriv (fun s : ℝ ↦ Real.cos s - s) t = -Real.sin t - 1 := by
      simp (disch := fun_prop)
    rw [hd]
    have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_gt_three])
    linarith
  exact hanti.injOn ⟨hx0, hx1⟩ ⟨hd0, hd1⟩ (by simp [hx, dottieNumber_spec])

private lemma deriv_realSphericalBesselY_zero_eq {x : ℝ} (hx : x ≠ 0) :
    deriv (realSphericalBesselY 0) x = (Real.cos x + x * Real.sin x) / x ^ 2 := by
  rw [deriv_realSphericalBesselY 0 hx, realSphericalBesselY_one]
  push_cast
  field_simp [hx]
  ring

private lemma strictAntiOn_cos_add_mul_sin :
    StrictAntiOn (fun t : ℝ ↦ Real.cos t + t * Real.sin t) (Icc (Real.pi / 2) 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / 2) 3) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : deriv (fun s : ℝ ↦ Real.cos s + s * Real.sin s) t = t * Real.cos t := by
    simp (disch := fun_prop)
  rw [hd]
  have htpos : 0 < t := lt_trans (div_pos Real.pi_pos two_pos) ht.1
  have hcos : Real.cos t < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2, Real.pi_gt_three])
  exact mul_neg_of_pos_of_neg htpos hcos

/-- Existence of the unique stationary point `x_{0,1} ∈ (2, 3)` of `y_0(x)` with `y_0' > 0` on
`(0, x_{0,1})`. -/
theorem exists_dottieExtrema1 :
    ∃ x₁ ∈ Ioo (2 : ℝ) 3,
      deriv (realSphericalBesselY 0) x₁ = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) x₁, 0 < deriv (realSphericalBesselY 0) x := by
  let h (t : ℝ) : ℝ := Real.cos t + t * Real.sin t
  have hh2 : 0 < h 2 := by
    have hc : (-1 : ℝ) ≤ Real.cos 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2)]
    have hs : (2 / 3 : ℝ) < Real.sin 2 := by
      linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2)]
    dsimp [h]
    linarith
  have hh3 : h 3 < 0 := by
    have hc : Real.cos 3 < -0.97 := by
      have h := cos_lt_deg8 (by norm_num : (0 : ℝ) < 3)
      linarith [show (1 : ℝ) - 3 ^ 2 / 2 + 3 ^ 4 / 24 - 3 ^ 6 / 720 + 3 ^ 8 / 40320 < -0.97 by
        norm_num]
    have hs : Real.sin 3 < 0.15 := by
      have h := sin_lt_deg9 (by norm_num : (0 : ℝ) < 3)
      linarith [show (3 : ℝ) - 3 ^ 3 / 6 + 3 ^ 5 / 120 - 3 ^ 7 / 5040 + 3 ^ 9 / 362880 < 0.15 by
        norm_num]
    dsimp [h]
    linarith
  obtain ⟨x₁, hx₁mem, hx₁eq⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3)
    (by fun_prop : ContinuousOn h (Icc 2 3)) ⟨hh3.le, hh2.le⟩
  have hx₁_gt2 : 2 < x₁ := lt_of_le_of_ne hx₁mem.1 (by rintro rfl; linarith)
  have hx₁_lt3 : x₁ < 3 := lt_of_le_of_ne hx₁mem.2 (by rintro rfl; linarith)
  refine ⟨x₁, ⟨hx₁_gt2, hx₁_lt3⟩, ?_, fun x hx ↦ ?_⟩
  · rw [deriv_realSphericalBesselY_zero_eq (by linarith)]
    simp [h] at hx₁eq
    simp [hx₁eq]
  · rw [deriv_realSphericalBesselY_zero_eq hx.1.ne']
    refine div_pos ?_ (sq_pos_of_pos hx.1)
    by_cases hle : x ≤ Real.pi / 2
    · have hcos : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hle⟩
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_mem_Ioo ⟨hx.1, lt_of_le_of_lt hle (div_lt_self Real.pi_pos one_lt_two)⟩
      nlinarith [hx.1]
    · push Not at hle
      have hpi2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
      have hx_in : x ∈ Icc (Real.pi / 2) 3 := ⟨hle.le, by linarith [hx.2, hx₁_lt3]⟩
      have hx₁_in : x₁ ∈ Icc (Real.pi / 2) 3 := ⟨by linarith, hx₁_lt3.le⟩
      have hgt := strictAntiOn_cos_add_mul_sin hx_in hx₁_in hx.2
      dsimp [h] at hx₁eq
      linarith

/-- The least positive stationary point `x_{0,1} ∈ (2, 3)` (`≈ 2.79839`) of `y_0(x)`. -/
def dottieExtrema1 : ℝ :=
  Classical.choose exists_dottieExtrema1

/-- Definitional unfolding of `dottieExtrema1`. -/
theorem dottieExtrema1_def : dottieExtrema1 = Classical.choose exists_dottieExtrema1 := by
  unfold dottieExtrema1
  rfl

/-- `dottieExtrema1` lies strictly between `2` and `3`. -/
theorem dottieExtrema1_mem_Ioo : dottieExtrema1 ∈ Ioo (2 : ℝ) 3 :=
  (Classical.choose_spec exists_dottieExtrema1).1

/-- `dottieExtrema1` is a stationary point of `y_0(x)`: `y_0'(x_{0,1}) = 0`. -/
theorem deriv_realSphericalBesselY_zero_dottieExtrema1 :
    deriv (realSphericalBesselY 0) dottieExtrema1 = 0 :=
  (Classical.choose_spec exists_dottieExtrema1).2.1

/-- Minimality of `dottieExtrema1`: every positive stationary point of `y_0(x)` is at least
`dottieExtrema1`. -/
theorem dottieExtrema1_le_of_deriv_eq_zero {x : ℝ} (hx : 0 < x)
    (hd : deriv (realSphericalBesselY 0) x = 0) : dottieExtrema1 ≤ x := by
  by_contra hlt
  push Not at hlt
  have hpos := (Classical.choose_spec exists_dottieExtrema1).2.2 x ⟨hx, hlt⟩
  linarith

/-- `y_0(x)` is strictly increasing on `(0, x_{0,1})`, which constitutes branch `b = 1` of
`inverse_b(y_0)`. -/
theorem strictMonoOn_realSphericalBesselY_zero_Ioo :
    StrictMonoOn (realSphericalBesselY 0) (Ioo (0 : ℝ) dottieExtrema1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 dottieExtrema1)
    (fun x hx ↦ (hasDerivAt_realSphericalBesselY 0 hx.1.ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  exact (Classical.choose_spec exists_dottieExtrema1).2.2 x hx

/-- `dottieNumber` lies in branch `1` `(0, x_{0,1})` of `y_0` and solves `y_0(x) = -1`. -/
theorem dottieNumber_mem_Ioo_and_y0_eq :
    dottieNumber ∈ Ioo (0 : ℝ) dottieExtrema1 ∧ realSphericalBesselY 0 dottieNumber = -1 := by
  have hb := dottieNumber_bounds
  have hx₁ := dottieExtrema1_mem_Ioo
  have hmem : dottieNumber ∈ Ioo (0 : ℝ) dottieExtrema1 :=
    ⟨by linarith [hb.1], by linarith [hb.2, hx₁.1]⟩
  refine ⟨hmem, ?_⟩
  rw [realSphericalBesselY_zero, dottieNumber_spec]
  field_simp [hmem.1.ne']

/-- `-1` lies in the image `y_0 '' (0, x_{0,1})` of branch `1`. -/
theorem neg_one_mem_image_realSphericalBesselY_zero :
    (-1 : ℝ) ∈ realSphericalBesselY 0 '' Ioo (0 : ℝ) dottieExtrema1 :=
  ⟨dottieNumber, dottieNumber_mem_Ioo_and_y0_eq.1, dottieNumber_mem_Ioo_and_y0_eq.2⟩

/-- **Main Dottie Number Corollary (Section 2)**: the Dottie number is exactly
`inverse₁(y₀)(-1)`. -/
theorem dottieNumber_eq_branchInverse :
    dottieNumber = branchInverse (realSphericalBesselY 0) (Ioo (0 : ℝ) dottieExtrema1) (-1) :=
  ((branchInverse_eq_iff_of_strictMonoOn strictMonoOn_realSphericalBesselY_zero_Ioo
    neg_one_mem_image_realSphericalBesselY_zero dottieNumber_mem_Ioo_and_y0_eq.1).mpr
    dottieNumber_mem_Ioo_and_y0_eq.2).symm

/-- **Section 2.2 Fixed-Point Corollary**: the Dottie number is also the unique real fixed point
of principal-branch `arccos x = x`. -/
theorem arccos_dottieNumber : Real.arccos dottieNumber = dottieNumber := by
  have hb := dottieNumber_bounds
  calc Real.arccos dottieNumber
      = Real.arccos (Real.cos dottieNumber) := by rw [dottieNumber_spec]
    _ = dottieNumber := Real.arccos_cos (by linarith) (by linarith [Real.pi_gt_three])

/-- **Section 2 Degree-Mode Exercise**: the degree-mode Dottie number (`≈ 0.99984774°`), the
unique real fixed point of `cos (x * π / 180) = x`, expressed via `inverse₁(y₀)(-(180 / π))`. -/
def dottieNumberDeg : ℝ :=
  (180 / Real.pi) *
    branchInverse (realSphericalBesselY 0) (Ioo (0 : ℝ) dottieExtrema1) (-(180 / Real.pi))

/-- Definitional unfolding of `dottieNumberDeg`. -/
theorem dottieNumberDeg_def :
    dottieNumberDeg =
      (180 / Real.pi) *
        branchInverse (realSphericalBesselY 0) (Ioo (0 : ℝ) dottieExtrema1) (-(180 / Real.pi)) := by
  unfold dottieNumberDeg
  rfl

/-- `-(180 / π)` lies in the image `y_0 '' (0, x_{0,1})` of branch `1`. -/
theorem neg_180_div_pi_mem_image_realSphericalBesselY_zero :
    -(180 / Real.pi) ∈ realSphericalBesselY 0 '' Ioo (0 : ℝ) dottieExtrema1 := by
  have hd_mem := dottieNumber_mem_Ioo_and_y0_eq.1
  have hd_eq := dottieNumber_mem_Ioo_and_y0_eq.2
  have hlt : -(180 / Real.pi) < realSphericalBesselY 0 dottieNumber := by
    rw [hd_eq]
    have h45 : (45 : ℝ) < 180 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    linarith
  have ha_ev : ∀ᶠ a : ℝ in 𝓝[>] 0, realSphericalBesselY 0 a < -(180 / Real.pi) :=
    (tendsto_realSphericalBesselY_nhdsGT_zero 0).eventually (eventually_lt_atBot (-(180 / Real.pi)))
  obtain ⟨a, ha_lt, ha_pos, ha_lt_d⟩ := (ha_ev.and (Ioo_mem_nhdsGT hd_mem.1)).exists
  have hcont : ContinuousOn (realSphericalBesselY 0) (Icc a dottieNumber) := fun t ht ↦
    (hasDerivAt_realSphericalBesselY 0
      (lt_of_lt_of_le ha_pos ht.1).ne').continuousAt.continuousWithinAt
  obtain ⟨u, humem, hueq⟩ := intermediate_value_Icc ha_lt_d.le hcont ⟨ha_lt.le, hlt.le⟩
  exact ⟨u, ⟨lt_of_lt_of_le ha_pos humem.1, lt_of_le_of_lt humem.2 hd_mem.2⟩, hueq⟩

/-- `dottieNumberDeg` solves the degree-mode Dottie fixed-point equation
`cos (x * (π / 180)) = x`. -/
theorem dottieNumberDeg_spec :
    Real.cos (dottieNumberDeg * (Real.pi / 180)) = dottieNumberDeg := by
  let u : ℝ :=
    branchInverse (realSphericalBesselY 0) (Ioo (0 : ℝ) dottieExtrema1) (-(180 / Real.pi))
  have humem : u ∈ Ioo (0 : ℝ) dottieExtrema1 :=
    branchInverse_mem neg_180_div_pi_mem_image_realSphericalBesselY_zero
  have hueq : realSphericalBesselY 0 u = -(180 / Real.pi) :=
    apply_branchInverse neg_180_div_pi_mem_image_realSphericalBesselY_zero
  have hcos_u : Real.cos u = (180 / Real.pi) * u := by
    rw [realSphericalBesselY_zero] at hueq
    have hmul := (div_eq_iff humem.1.ne').mp hueq
    linarith
  have hrad : dottieNumberDeg * (Real.pi / 180) = u := by
    rw [dottieNumberDeg_def]
    change (180 / Real.pi) * u * (Real.pi / 180) = u
    field_simp [Real.pi_ne_zero]
  rw [hrad, hcos_u, ← dottieNumberDeg_def]

private lemma strictAnti_cos_deg_sub :
    StrictAnti (fun t : ℝ ↦ Real.cos (t * (Real.pi / 180)) - t) := by
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (s * (Real.pi / 180)) - s)
      (-Real.sin (t * (Real.pi / 180)) * (Real.pi / 180) - 1) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ s * (Real.pi / 180)) (Real.pi / 180) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.pi / 180)
    exact ((Real.hasDerivAt_cos (t * (Real.pi / 180))).comp t hmul).sub (hasDerivAt_id t)
  rw [hd.deriv]
  have hpi180 : Real.pi / 180 < 1 := by linarith [Real.pi_lt_four]
  have hsin : -1 ≤ Real.sin (t * (Real.pi / 180)) := Real.neg_one_le_sin _
  nlinarith [Real.pi_pos]

/-- Uniqueness of the degree-mode Dottie number: any real solution to `cos (x * (π / 180)) = x`
equals `dottieNumberDeg`. -/
theorem eq_dottieNumberDeg_of_cos_deg_eq {x : ℝ} (hx : Real.cos (x * (Real.pi / 180)) = x) :
    x = dottieNumberDeg := by
  refine strictAnti_cos_deg_sub.injective ?_
  rw [hx, dottieNumberDeg_spec, sub_self, sub_self]

/-- Tight numerical enclosure `0.99984 < dottieNumberDeg < 0.99985`. -/
theorem dottieNumberDeg_bounds :
    (0.99984 : ℝ) < dottieNumberDeg ∧ dottieNumberDeg < 0.99985 := by
  let a : ℝ := 0.99984
  let b : ℝ := 0.99985
  have ha_cos : a < Real.cos (a * (Real.pi / 180)) := by
    have harg_pos : 0 < a * (Real.pi / 180) := by positivity
    have harg_lt : a * (Real.pi / 180) < a * (3.1416 / 180) := by
      have hpi := Real.pi_lt_d4
      dsimp only [a]
      linarith
    have hsq : (a * (Real.pi / 180)) ^ 2 < (a * (3.1416 / 180)) ^ 2 := by nlinarith
    have hdeg2 : 1 - (a * (Real.pi / 180)) ^ 2 / 2 ≤ Real.cos (a * (Real.pi / 180)) :=
      Real.one_sub_sq_div_two_le_cos
    have hpoly : a < 1 - (a * (3.1416 / 180)) ^ 2 / 2 := by
      dsimp only [a]
      norm_num
    linarith
  have hb_cos : Real.cos (b * (Real.pi / 180)) < b := by
    have harg_pos : 0 < b * (Real.pi / 180) := by positivity
    have harg_gt : b * (3.1415 / 180) < b * (Real.pi / 180) := by
      have hpi := Real.pi_gt_d4
      dsimp only [b]
      linarith
    have harg_lt : b * (Real.pi / 180) < b * (3.1416 / 180) := by
      have hpi := Real.pi_lt_d4
      dsimp only [b]
      linarith
    have hsq : (b * (3.1415 / 180)) ^ 2 < (b * (Real.pi / 180)) ^ 2 := by
      have h0 : 0 < b * (3.1415 / 180) := by dsimp only [b]; norm_num
      nlinarith
    have hquad : (b * (Real.pi / 180)) ^ 4 < (b * (3.1416 / 180)) ^ 4 := by
      have h2 : (b * (Real.pi / 180)) ^ 2 < (b * (3.1416 / 180)) ^ 2 := by nlinarith
      have h0 : 0 < (b * (Real.pi / 180)) ^ 2 := sq_pos_of_pos harg_pos
      nlinarith
    have hdeg4 := cos_lt_deg4 harg_pos
    have hpoly : 1 - (b * (3.1415 / 180)) ^ 2 / 2 + (b * (3.1416 / 180)) ^ 4 / 24 < b := by
      dsimp only [b]
      norm_num
    linarith
  have ha_sub : Real.cos (dottieNumberDeg * (Real.pi / 180)) - dottieNumberDeg <
      Real.cos (a * (Real.pi / 180)) - a := by
    rw [dottieNumberDeg_spec, sub_self]
    exact sub_pos.mpr ha_cos
  have hb_sub : Real.cos (b * (Real.pi / 180)) - b <
      Real.cos (dottieNumberDeg * (Real.pi / 180)) - dottieNumberDeg := by
    rw [dottieNumberDeg_spec, sub_self]
    exact sub_neg.mpr hb_cos
  exact ⟨strictAnti_cos_deg_sub.lt_iff_gt.mp ha_sub, strictAnti_cos_deg_sub.lt_iff_gt.mp hb_sub⟩

/-- **Generalized Dottie Equation (Eq. (4))**: for `x ≠ 0`, `cos x = c₀ * x` is equivalent to
`y_0(x) = -c₀`. -/
theorem cos_eq_mul_iff_realSphericalBesselY_zero_eq {x c₀ : ℝ} (hx : x ≠ 0) :
    Real.cos x = c₀ * x ↔ realSphericalBesselY 0 x = -c₀ := by
  rw [realSphericalBesselY_zero, div_eq_iff hx]
  constructor <;> intro h <;> linarith

/-- **Generalized Dottie Equation (`c₀ = 0`, Eq. (4))**: when `c₀ = 0`, the real solutions of
`cos x = 0 * x` are precisely the zeros `(2 * k + 1) * π / 2` (`k : ℤ`) of `cos x`. -/
theorem cos_eq_zero_mul_iff (x : ℝ) :
    Real.cos x = 0 * x ↔ ∃ k : ℤ, x = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  rw [zero_mul, Real.cos_eq_zero_iff]

/-- **Generalized Dottie Equation (`c₀ = 1`, Eq. (4))**: when `c₀ = 1`, `cos x = 1 * x` has the
unique real solution `dottieNumber`. -/
theorem existsUnique_cos_eq_one_mul :
    ∃! x : ℝ, Real.cos x = (1 : ℝ) * x := by
  refine ⟨dottieNumber, ?_, fun y hy ↦ eq_dottieNumber_of_cos_eq (by simpa using hy)⟩
  dsimp only
  rw [one_mul, dottieNumber_spec]

/-- **Generalized Dottie Equation (`c₀ = -1`, Eq. (4))**: when `c₀ = -1`, `cos x = (-1) * x` has
the unique real solution `-dottieNumber`. -/
theorem existsUnique_cos_eq_neg_one_mul :
    ∃! x : ℝ, Real.cos x = (-1 : ℝ) * x := by
  refine ⟨-dottieNumber, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [Real.cos_neg, dottieNumber_spec]
    ring
  · dsimp only at hy
    have hneg : Real.cos (-y) = -y := by
      rw [Real.cos_neg, hy]
      ring
    linarith [eq_dottieNumber_of_cos_eq hneg]

/-- **Generalized Dottie Equation (`|c₀| > 1`, Eq. (4))**: when `1 < |c₀|`, the equation
`cos x = c₀ * x` has a unique real solution. -/
theorem existsUnique_cos_eq_mul_of_one_lt_abs {c₀ : ℝ} (hc : 1 < |c₀|) :
    ∃! x : ℝ, Real.cos x = c₀ * x := by
  let g (t : ℝ) : ℝ := Real.cos t - c₀ * t
  have hcont : ContinuousOn g (Icc (-1) 1) := by fun_prop
  have hex : ∃ x : ℝ, g x = 0 := by
    rcases lt_abs.mp hc with hgt | hlt
    · have hgm1 : 0 < g (-1) := by
        dsimp only [g]
        linarith [Real.neg_one_le_cos (-1)]
      have hg1 : g 1 < 0 := by
        dsimp only [g]
        linarith [Real.cos_le_one 1]
      obtain ⟨x, _, hgx⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hcont
        ⟨hg1.le, hgm1.le⟩
      exact ⟨x, hgx⟩
    · have hgm1 : g (-1) < 0 := by
        dsimp only [g]
        linarith [Real.cos_le_one (-1)]
      have hg1 : 0 < g 1 := by
        dsimp only [g]
        linarith [Real.neg_one_le_cos 1]
      obtain ⟨x, _, hgx⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
        ⟨hgm1.le, hg1.le⟩
      exact ⟨x, hgx⟩
  have hinj : Function.Injective g := by
    rcases lt_abs.mp hc with hgt | hlt
    · refine (strictAnti_of_deriv_neg fun t ↦ ?_).injective
      have hd : deriv g t = -Real.sin t - c₀ := by simp (disch := fun_prop) [g]
      rw [hd]
      linarith [Real.neg_one_le_sin t]
    · refine (strictMono_of_deriv_pos fun t ↦ ?_).injective
      have hd : deriv g t = -Real.sin t - c₀ := by simp (disch := fun_prop) [g]
      rw [hd]
      linarith [Real.sin_le_one t]
  obtain ⟨x, hgx⟩ := hex
  refine ⟨x, sub_eq_zero.mp hgx, fun y hy ↦ hinj ?_⟩
  dsimp only [g]
  linarith [sub_eq_zero.mp hgx]

/-- When `c₀ ≠ 0` and `x ∈ I` lies on an injective branch `I` of `y_0`, `cos x = c₀ * x` holds
if and only if `x = branchInverse (realSphericalBesselY 0) I (-c₀)`. -/
theorem cos_eq_mul_iff_branchInverse {I : Set ℝ} (hinj : Set.InjOn (realSphericalBesselY 0) I)
    {x c₀ : ℝ} (hx0 : x ≠ 0) (hxI : x ∈ I) (hcI : -c₀ ∈ realSphericalBesselY 0 '' I) :
    Real.cos x = c₀ * x ↔ x = branchInverse (realSphericalBesselY 0) I (-c₀) := by
  rw [cos_eq_mul_iff_realSphericalBesselY_zero_eq hx0,
    ← branchInverse_eq_iff hinj hcI hxI, eq_comm]

end Papers.arxiv_2207_00707
