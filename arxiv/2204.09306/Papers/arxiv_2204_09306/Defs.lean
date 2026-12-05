module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Imaginary-Order Bessel Functions, Asymptotic Coefficients, and Phase Definitions

Foundational definitions and structural APIs for the formalization of R. B. Paris,
*On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`),
covering Sections 1–3 of the compiled preprint:

1. **Imaginary-order Bessel functions**: Dunster's real companion functions $L_{i\nu}(x)$,
   $K_{i\nu}(x)$ (via the connection formula), $F_{i\nu}(x)$, and $G_{i\nu}(x)$ for purely
   imaginary order $i\nu$, together with Schwarz conjugation identities on $x \ge 0$, real/imaginary
   part formulas, parities in $\nu$, and zero characterizations.
2. **Stirling, hypergeometric, and Bessel asymptotic coefficients**: inverse-Gamma Stirling
   coefficients $\gamma_k$ ($0 \le k \le 6$), hypergeometric asymptotic polynomials $C_k(u)$
   ($0 \le k \le 6$), and convolution coefficients $a_k(u) = \sum_{r=0}^k \gamma_r C_{k-r}(u)$.
3. **Phase, tangent-inversion, and Lambert $W$ asymptotic apparatus**: phase parameter
   $\lambda = 2/(ex)$, phase function $\Phi(\nu, x) = \nu \log(\lambda\nu) + \pi/4$, derivative and
   monotonicity of $\Phi(\cdot, x)$, tangent-inversion coefficients $A_0, A_1, A_2$, Lambert $W$
   leading approximation $\xi = m / W_0(\lambda m)$, recursive sub-coefficients $b_0, b_1, b_2$,
   scaled coefficients $B_0, B_1, B_2$, right-hand shifts $m_\pm = (n \pm 1/4)\pi$, and the
   three-term asymptotic approximation.

## Main declarations

* `Papers.arxiv_2204_09306.besselLNum`, `Papers.arxiv_2204_09306.besselLImag`,
  `Papers.arxiv_2204_09306.besselKImagConnNum`,
  `Papers.arxiv_2204_09306.besselKImagConn`,
  `Papers.arxiv_2204_09306.besselFNum`, `Papers.arxiv_2204_09306.besselFImag`,
  `Papers.arxiv_2204_09306.besselGNum`, `Papers.arxiv_2204_09306.besselGImag`,
  `Papers.arxiv_2204_09306.besselGImagLiteral`: imaginary-order Bessel numerators and
  companion functions.
* `Papers.arxiv_2204_09306.besselI_conj_of_nonneg`,
  `Papers.arxiv_2204_09306.besselJ_conj_of_nonneg`,
  `Papers.arxiv_2204_09306.besselLImag_eq_re_div`,
  `Papers.arxiv_2204_09306.besselKImagConn_eq_neg_im_div`,
  `Papers.arxiv_2204_09306.besselFImag_eq_re_div`,
  `Papers.arxiv_2204_09306.besselGImag_eq_im_div`,
  `Papers.arxiv_2204_09306.besselGImagLiteral_eq_I_mul`,
  `Papers.arxiv_2204_09306.ofReal_besselLImag`,
  `Papers.arxiv_2204_09306.ofReal_besselKImagConn`,
  `Papers.arxiv_2204_09306.ofReal_besselFImag`,
  `Papers.arxiv_2204_09306.ofReal_besselGImag`: conjugation, real/imaginary extraction, and
  complex lift identities for $x \ge 0$.
* `Papers.arxiv_2204_09306.besselLImag_neg_left`,
  `Papers.arxiv_2204_09306.besselKImagConn_neg_left`,
  `Papers.arxiv_2204_09306.besselFImag_neg_left`,
  `Papers.arxiv_2204_09306.besselGImag_neg_left`,
  `Papers.arxiv_2204_09306.besselLImag_eq_zero_iff`,
  `Papers.arxiv_2204_09306.besselKImagConn_eq_zero_iff`,
  `Papers.arxiv_2204_09306.besselFImag_eq_zero_iff`,
  `Papers.arxiv_2204_09306.besselGImag_eq_zero_iff`: parities in $\nu$ and zero
  characterizations.
* `Papers.arxiv_2204_09306.stirlingInvCoeff`,
  `Papers.arxiv_2204_09306.hypergeomAsympCoeff`,
  `Papers.arxiv_2204_09306.besselAsympCoeff`,
  `Papers.arxiv_2204_09306.hatBesselAsympCoeffLiteral`: Stirling, hypergeometric, and Bessel
  large-order expansion coefficients.
* `Papers.arxiv_2204_09306.phaseParam`, `Papers.arxiv_2204_09306.phaseFn`,
  `Papers.arxiv_2204_09306.phaseFnLiteral`, `Papers.arxiv_2204_09306.tanInvCoeffA0`,
  `Papers.arxiv_2204_09306.tanInvCoeffA1`, `Papers.arxiv_2204_09306.tanInvCoeffA2`,
  `Papers.arxiv_2204_09306.asympBaseXi`, `Papers.arxiv_2204_09306.asympSubCoeffB0`,
  `Papers.arxiv_2204_09306.asympSubCoeffB1`, `Papers.arxiv_2204_09306.asympSubCoeffB1Literal`,
  `Papers.arxiv_2204_09306.asympSubCoeffB2`, `Papers.arxiv_2204_09306.asympCoeffB0`,
  `Papers.arxiv_2204_09306.asympCoeffB1`, `Papers.arxiv_2204_09306.asympCoeffB2`,
  `Papers.arxiv_2204_09306.mPlus`, `Papers.arxiv_2204_09306.mMinus`,
  `Papers.arxiv_2204_09306.zeroAsympApprox3`: phase function, tangent-inversion coefficients,
  Lambert $W$ root approximation, and equivalence between the $\xi$-expansion and $m$-expansion.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 1:
    `besselLNum`, `besselLImag`, `besselKImagConnNum`, `besselKImagConn`, `besselFNum`,
    `besselFImag`, `besselGNum`, `besselGImag`, `besselGImagLiteral`, parities, and real/imaginary
    identities.
  - Section 2:
    `stirlingInvCoeff`, `hypergeomAsympCoeff`, `besselAsympCoeff`, `phaseParam`, `phaseFn`,
    `phaseFnLiteral`, `tanInvCoeffA0`, `tanInvCoeffA1`, `tanInvCoeffA2`, `asympBaseXi`,
    `asympSubCoeffB0`, `asympSubCoeffB1`, `asympSubCoeffB1Literal`, `asympSubCoeffB2`,
    `asympCoeffB0`, `asympCoeffB1`, `asympCoeffB2`, `mPlus`, `mMinus`, `zeroAsympApprox3`.
  - Section 3 ( and unnumbered $\hat{a}_k$ display): `hatBesselAsympCoeffLiteral`,
    `besselAsympCoeff k (-chi)`.

## Formalization Notes

Four statement discrepancies in `arXiv:2204.09306v1` affect definitions formalized in this module:

1.  (line 89): the printed formula for $G_{i\nu}(x)$ omits the factor $i$ in the
   denominator (`besselGImagLiteral`), making the literal expression purely imaginary rather than
   real for $x \ge 0$, $\nu \ne 0$ (contrast  and Section 3). `besselGImag`
   implements Dunster's real function with $2 i \sinh(\frac{1}{2}\pi\nu)$ in the denominator.
2.  (line 142): the expanded form $\nu\log\nu - \nu + \nu\log(\frac{1}{2}x) + \pi/4$
   (`phaseFnLiteral`) has a plus sign on $\nu\log(\frac{1}{2}x)$ instead of a minus sign; the
   companion form $\nu\log(\lambda\nu) + \pi/4$ with $\lambda = 2/(ex)$ (`phaseFn`) equals
   $\nu\log\nu - \nu - \nu\log(\frac{1}{2}x) + \pi/4$.
3. Line 199: the printed formula $b_1 = (A_0 - A_1 b_0 - \frac{1}{2} b_0^2)/(1 + \log\lambda\xi)$
   (`asympSubCoeffB1Literal`) swaps the roles of $A_0 b_0$ and $-A_1$; equating the $\xi^{-3}$ terms
   yields $(A_0 b_0 - A_1 - \frac{1}{2} b_0^2)/(1 + \log\lambda\xi)$ (`asympSubCoeffB1`), matching
   the numerator of $B_1$ in  (line 211).
4. Line 263: the printed sum $\hat{a}_k = C_k(-\chi) + \sum_{r=1}^k \gamma_k C_{r-k}(-\chi)$
   (`hatBesselAsympCoeffLiteral`) writes $\gamma_k C_{r-k}(-\chi)$ instead of
   $\gamma_r C_{k-r}(-\chi)$ (`besselAsympCoeff k (-chi)`).
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Imaginary-order Bessel functions and real/complex symmetries -/

/-- Numerator `I_{i ν}(x) + I_{-i ν}(x)` of the companion modified Bessel function `L_{i ν}(x)`. -/
def besselLNum (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.besselI (Complex.I * ν) (x : ℂ) + Complex.besselI (-(Complex.I * ν)) (x : ℂ)

/-- Definitional unfolding of `besselLNum`. -/
theorem besselLNum_def (ν : ℂ) (x : ℝ) :
    besselLNum ν x =
      Complex.besselI (Complex.I * ν) (x : ℂ) + Complex.besselI (-(Complex.I * ν)) (x : ℂ) := by
  rfl

/-- Dunster's companion modified Bessel function `L_{i ν}(x)` of purely imaginary order. -/
def besselLImag (ν x : ℝ) : ℝ :=
  (((Real.pi : ℂ) / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
    besselLNum (ν : ℂ) x).re

/-- Definitional unfolding of `besselLImag`. -/
theorem besselLImag_def (ν x : ℝ) :
    besselLImag ν x =
      (((Real.pi : ℂ) / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
        besselLNum (ν : ℂ) x).re := by
  rfl

/-- Numerator `I_{i ν}(x) - I_{-i ν}(x)` in Macdonald's connection formula for `K_{i ν}(x)`. -/
def besselKImagConnNum (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.besselI (Complex.I * ν) (x : ℂ) - Complex.besselI (-(Complex.I * ν)) (x : ℂ)

/-- Definitional unfolding of `besselKImagConnNum`. -/
theorem besselKImagConnNum_def (ν : ℂ) (x : ℝ) :
    besselKImagConnNum ν x =
      Complex.besselI (Complex.I * ν) (x : ℂ) - Complex.besselI (-(Complex.I * ν)) (x : ℂ) := by
  rfl

/-- Macdonald's modified Bessel function `K_{i ν}(x)` expressed via the `I_{\pm i ν}(x)`
connection formula. -/
def besselKImagConn (ν x : ℝ) : ℝ :=
  (((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
    besselKImagConnNum (ν : ℂ) x).re

/-- Definitional unfolding of `besselKImagConn`. -/
theorem besselKImagConn_def (ν x : ℝ) :
    besselKImagConn ν x =
      (((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
        besselKImagConnNum (ν : ℂ) x).re := by
  rfl

/-- Numerator `J_{i ν}(x) + J_{-i ν}(x)` of Dunster's function `F_{i ν}(x)`. -/
def besselFNum (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.besselJ (Complex.I * ν) (x : ℂ) + Complex.besselJ (-(Complex.I * ν)) (x : ℂ)

/-- Definitional unfolding of `besselFNum`. -/
theorem besselFNum_def (ν : ℂ) (x : ℝ) :
    besselFNum ν x =
      Complex.besselJ (Complex.I * ν) (x : ℂ) + Complex.besselJ (-(Complex.I * ν)) (x : ℂ) := by
  rfl

/-- Dunster's real ordinary Bessel combination `F_{i ν}(x)` of purely imaginary order. -/
def besselFImag (ν x : ℝ) : ℝ :=
  ((1 / (2 * Complex.cosh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselFNum (ν : ℂ) x).re

/-- Definitional unfolding of `besselFImag`. -/
theorem besselFImag_def (ν x : ℝ) :
    besselFImag ν x =
      ((1 / (2 * Complex.cosh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselFNum (ν : ℂ) x).re := by
  rfl

/-- Numerator `J_{i ν}(x) - J_{-i ν}(x)` of Dunster's function `G_{i ν}(x)`. -/
def besselGNum (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.besselJ (Complex.I * ν) (x : ℂ) - Complex.besselJ (-(Complex.I * ν)) (x : ℂ)

/-- Definitional unfolding of `besselGNum`. -/
theorem besselGNum_def (ν : ℂ) (x : ℝ) :
    besselGNum ν x =
      Complex.besselJ (Complex.I * ν) (x : ℂ) - Complex.besselJ (-(Complex.I * ν)) (x : ℂ) := by
  rfl

/-- Repaired real ordinary Bessel combination `G_{i ν}(x)` of purely imaginary order, including the
denominator factor `i`. -/
def besselGImag (ν x : ℝ) : ℝ :=
  ((1 / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) *
    besselGNum (ν : ℂ) x).re

/-- Definitional unfolding of `besselGImag`. -/
theorem besselGImag_def (ν x : ℝ) :
    besselGImag ν x =
      ((1 / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) *
        besselGNum (ν : ℂ) x).re := by
  rfl

/-- Literal expression for `G_{i ν}(x)` omitting the factor `i` in the denominator. -/
def besselGImagLiteral (ν x : ℝ) : ℂ :=
  (1 / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselGNum (ν : ℂ) x

/-- Definitional unfolding of `besselGImagLiteral`. -/
theorem besselGImagLiteral_def (ν x : ℝ) :
    besselGImagLiteral ν x =
      (1 / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselGNum (ν : ℂ) x := by
  rfl

private lemma conj_besselTerm_base (μ : ℂ) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    starRingEnd ℂ (((x : ℂ) / 2) ^ (2 * (j : ℂ) + μ) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1))) =
      ((x : ℂ) / 2) ^ (2 * (j : ℂ) + starRingEnd ℂ μ) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + starRingEnd ℂ μ + 1)) := by
  have hx2 : 0 ≤ x / 2 := div_nonneg hx zero_le_two
  have hcast : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [map_div₀, map_mul, hcast, ← TauCeti.ofReal_cpow_conj hx2, ← Complex.Gamma_conj]
  simp [add_assoc, map_ofNat]

/-- Conjugation symmetry of `Complex.besselI` in the order at nonnegative real argument `x`. -/
theorem besselI_conj_of_nonneg (μ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselI (starRingEnd ℂ μ) (x : ℂ) = starRingEnd ℂ (Complex.besselI μ (x : ℂ)) := by
  have h1 := Complex.hasSum_besselI (starRingEnd ℂ μ) (x : ℂ)
  have h2 := Complex.conjCLE.toContinuousLinearMap.hasSum (Complex.hasSum_besselI μ (x : ℂ))
  refine h1.unique (h2.congr_fun fun j ↦ ?_)
  exact (conj_besselTerm_base μ hx j).symm

/-- Conjugation symmetry of `Complex.besselJ` in the order at nonnegative real argument `x`. -/
theorem besselJ_conj_of_nonneg (μ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselJ (starRingEnd ℂ μ) (x : ℂ) = starRingEnd ℂ (Complex.besselJ μ (x : ℂ)) := by
  have h1 := Complex.hasSum_besselJ (starRingEnd ℂ μ) (x : ℂ)
  have h2 := Complex.conjCLE.toContinuousLinearMap.hasSum (Complex.hasSum_besselJ μ (x : ℂ))
  refine h1.unique (h2.congr_fun fun j ↦ ?_)
  have hterm (a b c : ℂ) : (-1 : ℂ) ^ j * a / (b * c) = (-1 : ℂ) ^ j * (a / (b * c)) := by
    ring
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  rw [hterm, hterm, map_mul, map_pow, map_neg, map_one, conj_besselTerm_base μ hx j]

private lemma complex_sinh_ofReal_mul (r : ℝ) :
    Complex.sinh (r : ℂ) = (Real.sinh r : ℂ) := by
  rw [Complex.ofReal_sinh]

private lemma complex_cosh_ofReal_mul (r : ℝ) :
    Complex.cosh (r : ℂ) = (Real.cosh r : ℂ) := by
  rw [Complex.ofReal_cosh]

private lemma besselI_neg_I_mul_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselI (-(Complex.I * (ν : ℂ))) (x : ℂ) =
      starRingEnd ℂ (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)) := by
  have hconj : starRingEnd ℂ (Complex.I * (ν : ℂ)) = -(Complex.I * (ν : ℂ)) := by
    simp [mul_comm]
  rw [← hconj, besselI_conj_of_nonneg _ hx]

private lemma besselJ_neg_I_mul_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.besselJ (-(Complex.I * (ν : ℂ))) (x : ℂ) =
      starRingEnd ℂ (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)) := by
  have hconj : starRingEnd ℂ (Complex.I * (ν : ℂ)) = -(Complex.I * (ν : ℂ)) := by
    simp [mul_comm]
  rw [← hconj, besselJ_conj_of_nonneg _ hx]

/-- Real-part representation of `besselLNum` for `0 ≤ x`. -/
theorem besselLNum_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselLNum (ν : ℂ) x = ((2 * (Complex.besselI (Complex.I * ν) x).re : ℝ) : ℂ) := by
  rw [besselLNum_def, besselI_neg_I_mul_of_nonneg ν hx, Complex.add_conj]

/-- Imaginary-part representation of `besselKImagConnNum` for `0 ≤ x`. -/
theorem besselKImagConnNum_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselKImagConnNum (ν : ℂ) x =
      2 * ((Complex.besselI (Complex.I * ν) x).im : ℂ) * Complex.I := by
  rw [besselKImagConnNum_def, besselI_neg_I_mul_of_nonneg ν hx, Complex.sub_conj]
  push_cast; rfl

/-- Real-part representation of `besselFNum` for `0 ≤ x`. -/
theorem besselFNum_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselFNum (ν : ℂ) x = ((2 * (Complex.besselJ (Complex.I * ν) x).re : ℝ) : ℂ) := by
  rw [besselFNum_def, besselJ_neg_I_mul_of_nonneg ν hx, Complex.add_conj]

/-- Imaginary-part representation of `besselGNum` for `0 ≤ x`. -/
theorem besselGNum_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselGNum (ν : ℂ) x = 2 * ((Complex.besselJ (Complex.I * ν) x).im : ℂ) * Complex.I := by
  rw [besselGNum_def, besselJ_neg_I_mul_of_nonneg ν hx, Complex.sub_conj]
  push_cast; rfl

/-- Real-part formula for `besselLImag ν x` when `0 ≤ x`. -/
theorem besselLImag_eq_re_div (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselLImag ν x =
      Real.pi / Real.sinh (Real.pi * ν) * (Complex.besselI (Complex.I * ν) x).re := by
  rw [besselLImag_def, besselLNum_ofReal_eq ν hx, ← Complex.ofReal_mul, complex_sinh_ofReal_mul]
  have hcast : ((Real.pi : ℂ) / (2 * (Real.sinh (Real.pi * ν) : ℂ))) *
        ((2 * (Complex.besselI (Complex.I * ν) x).re : ℝ) : ℂ) =
      (((Real.pi / (2 * Real.sinh (Real.pi * ν))) *
        (2 * (Complex.besselI (Complex.I * ν) x).re) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  by_cases hs : Real.sinh (Real.pi * ν) = 0
  · simp [hs]
  · field_simp [hs]

/-- Imaginary-part formula for `besselKImagConn ν x` when `0 ≤ x`. -/
theorem besselKImagConn_eq_neg_im_div (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselKImagConn ν x =
      -(Real.pi / Real.sinh (Real.pi * ν) * (Complex.besselI (Complex.I * ν) x).im) := by
  rw [besselKImagConn_def, besselKImagConnNum_ofReal_eq ν hx, ← Complex.ofReal_mul,
    complex_sinh_ofReal_mul]
  set imVal : ℝ := (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im
  have hsq : ((Real.pi : ℂ) * Complex.I / (2 * (Real.sinh (Real.pi * ν) : ℂ))) *
        (2 * (imVal : ℂ) * Complex.I) =
      ((-((Real.pi / (2 * Real.sinh (Real.pi * ν))) * (2 * imVal)) : ℝ) : ℂ) := by
    calc ((Real.pi : ℂ) * Complex.I / (2 * (Real.sinh (Real.pi * ν) : ℂ))) *
          (2 * (imVal : ℂ) * Complex.I)
        = ((Real.pi : ℂ) / (2 * (Real.sinh (Real.pi * ν) : ℂ))) *
            (2 * (imVal : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = _ := by
          rw [Complex.I_mul_I]
          push_cast
          ring
  rw [hsq, Complex.ofReal_re]
  by_cases hs : Real.sinh (Real.pi * ν) = 0
  · simp [hs]
  · field_simp [hs]

/-- Real-part formula for `besselFImag ν x` when `0 ≤ x`. -/
theorem besselFImag_eq_re_div (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselFImag ν x = (Complex.besselJ (Complex.I * ν) x).re / Real.cosh (Real.pi * ν / 2) := by
  rw [besselFImag_def, besselFNum_ofReal_eq ν hx]
  have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, complex_cosh_ofReal_mul]
  have hcast : (1 / (2 * (Real.cosh (Real.pi * ν / 2) : ℂ))) *
        ((2 * (Complex.besselJ (Complex.I * ν) x).re : ℝ) : ℂ) =
      (((1 / (2 * Real.cosh (Real.pi * ν / 2))) *
        (2 * (Complex.besselJ (Complex.I * ν) x).re) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  field_simp [(Real.cosh_pos (Real.pi * ν / 2)).ne']

/-- Imaginary-part formula for `besselGImag ν x` when `0 ≤ x`. -/
theorem besselGImag_eq_im_div (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselGImag ν x = (Complex.besselJ (Complex.I * ν) x).im / Real.sinh (Real.pi * ν / 2) := by
  rw [besselGImag_def, besselGNum_ofReal_eq ν hx]
  have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, complex_sinh_ofReal_mul]
  by_cases hs : Real.sinh (Real.pi * ν / 2) = 0
  · simp [hs]
  · have hcast : (1 / (2 * Complex.I * (Real.sinh (Real.pi * ν / 2) : ℂ))) *
          (2 * ((Complex.besselJ (Complex.I * ν) x).im : ℂ) * Complex.I) =
        (((Complex.besselJ (Complex.I * ν) x).im / Real.sinh (Real.pi * ν / 2) : ℝ) : ℂ) := by
      push_cast
      field_simp [hs, Complex.I_ne_zero]
    rw [hcast, Complex.ofReal_re]

/-- Relationship between the literal formula `besselGImagLiteral` and the repaired real function
`besselGImag` for `0 ≤ x`. -/
theorem besselGImagLiteral_eq_I_mul (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselGImagLiteral ν x = Complex.I * (besselGImag ν x : ℂ) := by
  rw [besselGImagLiteral_def, besselGImag_eq_im_div ν hx, besselGNum_ofReal_eq ν hx]
  have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, complex_sinh_ofReal_mul]
  by_cases hs : Real.sinh (Real.pi * ν / 2) = 0
  · simp [hs]
  · push_cast
    field_simp [hs]

/-- Complex coercion of `besselLImag ν x` agrees with its defining complex expression for `ν ≠ 0`
and `0 ≤ x`. -/
theorem ofReal_besselLImag {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    (besselLImag ν x : ℂ) =
      ((Real.pi : ℂ) / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
        besselLNum (ν : ℂ) x := by
  have hsinh : Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, complex_sinh_ofReal_mul, Complex.ofReal_ne_zero]
    exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
  set reVal : ℝ := (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re
  rw [besselLImag_eq_re_div ν hx, besselLNum_ofReal_eq ν hx]
  change ((Real.pi / Real.sinh (Real.pi * ν) * reVal : ℝ) : ℂ) =
    ((Real.pi : ℂ) / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) * ((2 * reVal : ℝ) : ℂ)
  push_cast
  field_simp [hsinh]

/-- Complex coercion of `besselKImagConn ν x` agrees with its defining complex expression for
`ν ≠ 0` and `0 ≤ x`. -/
theorem ofReal_besselKImagConn {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    (besselKImagConn ν x : ℂ) =
      ((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
        besselKImagConnNum (ν : ℂ) x := by
  have hsinh : Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, complex_sinh_ofReal_mul, Complex.ofReal_ne_zero]
    exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
  set imVal : ℝ := (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im
  rw [besselKImagConn_eq_neg_im_div ν hx, besselKImagConnNum_ofReal_eq ν hx]
  change ((-(Real.pi / Real.sinh (Real.pi * ν) * imVal) : ℝ) : ℂ) =
    ((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
      (2 * (imVal : ℂ) * Complex.I)
  have hrhs :
      ((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
          (2 * (imVal : ℂ) * Complex.I) =
        -((Real.pi : ℂ) * (imVal : ℂ) / Complex.sinh ((Real.pi : ℂ) * (ν : ℂ))) := by
    calc ((Real.pi : ℂ) * Complex.I / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
          (2 * (imVal : ℂ) * Complex.I)
        = ((Real.pi : ℂ) * (2 * (imVal : ℂ)) / (2 * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ)))) *
            (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; field_simp [hsinh]
  rw [hrhs]
  push_cast
  field_simp [hsinh]

/-- Complex coercion of `besselFImag ν x` agrees with its defining complex expression for
`0 ≤ x`. -/
theorem ofReal_besselFImag {ν x : ℝ} (hx : 0 ≤ x) :
    (besselFImag ν x : ℂ) =
      (1 / (2 * Complex.cosh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselFNum (ν : ℂ) x := by
  have hcosh : Complex.cosh ((Real.pi : ℂ) * (ν : ℂ) / 2) ≠ 0 := by
    have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, complex_cosh_ofReal_mul, Complex.ofReal_ne_zero]
    exact (Real.cosh_pos _).ne'
  set reVal : ℝ := (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re
  rw [besselFImag_eq_re_div ν hx, besselFNum_ofReal_eq ν hx]
  change ((reVal / Real.cosh (Real.pi * ν / 2) : ℝ) : ℂ) =
    (1 / (2 * Complex.cosh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * ((2 * reVal : ℝ) : ℂ)
  push_cast
  field_simp [hcosh]

/-- Complex coercion of `besselGImag ν x` agrees with its defining complex expression for `ν ≠ 0`
and `0 ≤ x`. -/
theorem ofReal_besselGImag {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    (besselGImag ν x : ℂ) =
      (1 / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) *
        besselGNum (ν : ℂ) x := by
  have hsinh : Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2) ≠ 0 := by
    have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, complex_sinh_ofReal_mul, Complex.ofReal_ne_zero]
    exact Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hν) two_ne_zero)
  set imVal : ℝ := (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im
  rw [besselGImag_eq_im_div ν hx, besselGNum_ofReal_eq ν hx]
  change ((imVal / Real.sinh (Real.pi * ν / 2) : ℝ) : ℂ) =
    (1 / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) *
      (2 * (imVal : ℂ) * Complex.I)
  push_cast
  field_simp [hsinh, Complex.I_ne_zero]

/-- Symmetry `besselLNum (-ν) x = besselLNum ν x`. -/
theorem besselLNum_neg_left (ν : ℂ) (x : ℝ) : besselLNum (-ν) x = besselLNum ν x := by
  simp [besselLNum_def, add_comm]

/-- Antisymmetry `besselKImagConnNum (-ν) x = -besselKImagConnNum ν x`. -/
theorem besselKImagConnNum_neg_left (ν : ℂ) (x : ℝ) :
    besselKImagConnNum (-ν) x = -besselKImagConnNum ν x := by
  simp [besselKImagConnNum_def]

/-- Symmetry `besselFNum (-ν) x = besselFNum ν x`. -/
theorem besselFNum_neg_left (ν : ℂ) (x : ℝ) : besselFNum (-ν) x = besselFNum ν x := by
  simp [besselFNum_def, add_comm]

/-- Antisymmetry `besselGNum (-ν) x = -besselGNum ν x`. -/
theorem besselGNum_neg_left (ν : ℂ) (x : ℝ) : besselGNum (-ν) x = -besselGNum ν x := by
  simp [besselGNum_def]

/-- Odd parity of `besselLImag` in `ν`: `besselLImag (-ν) x = -besselLImag ν x`. -/
theorem besselLImag_neg_left (ν x : ℝ) : besselLImag (-ν) x = -besselLImag ν x := by
  rw [besselLImag_def, besselLImag_def, Complex.ofReal_neg, mul_neg, Complex.sinh_neg,
    besselLNum_neg_left]
  simp [div_neg]

/-- Even parity of `besselKImagConn` in `ν`: `besselKImagConn (-ν) x = besselKImagConn ν x`. -/
theorem besselKImagConn_neg_left (ν x : ℝ) : besselKImagConn (-ν) x = besselKImagConn ν x := by
  rw [besselKImagConn_def, besselKImagConn_def, Complex.ofReal_neg, mul_neg, Complex.sinh_neg,
    besselKImagConnNum_neg_left]
  simp [div_neg, mul_neg]

/-- Even parity of `besselFImag` in `ν`: `besselFImag (-ν) x = besselFImag ν x`. -/
theorem besselFImag_neg_left (ν x : ℝ) : besselFImag (-ν) x = besselFImag ν x := by
  rw [besselFImag_def, besselFImag_def, Complex.ofReal_neg, mul_neg, neg_div, Complex.cosh_neg,
    besselFNum_neg_left]

/-- Even parity of `besselGImag` in `ν`: `besselGImag (-ν) x = besselGImag ν x`. -/
theorem besselGImag_neg_left (ν x : ℝ) : besselGImag (-ν) x = besselGImag ν x := by
  rw [besselGImag_def, besselGImag_def, Complex.ofReal_neg, mul_neg, neg_div, Complex.sinh_neg,
    besselGNum_neg_left]
  simp [mul_neg, div_neg]

/-- Zero characterization of `besselLNum` for `0 ≤ x`. -/
theorem besselLNum_eq_zero_iff {ν x : ℝ} (hx : 0 ≤ x) :
    besselLNum (ν : ℂ) x = 0 ↔ (Complex.besselI (Complex.I * ν) x).re = 0 := by
  rw [besselLNum_ofReal_eq ν hx, Complex.ofReal_eq_zero]
  simp

/-- Zero characterization of `besselLImag` in terms of the real part for `ν ≠ 0` and `0 ≤ x`. -/
theorem besselLImag_eq_zero_iff {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselLImag ν x = 0 ↔ (Complex.besselI (Complex.I * ν) x).re = 0 := by
  have hsinh : Real.sinh (Real.pi * ν) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
  rw [besselLImag_eq_re_div ν hx]
  simp [Real.pi_ne_zero, hsinh]

/-- Zero characterization of `besselLImag` in terms of `besselLNum` for `ν ≠ 0` and `0 ≤ x`. -/
theorem besselLImag_eq_zero_iff_num {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselLImag ν x = 0 ↔ besselLNum (ν : ℂ) x = 0 :=
  (besselLImag_eq_zero_iff hν hx).trans (besselLNum_eq_zero_iff hx).symm

/-- Zero characterization of `besselKImagConnNum` for `0 ≤ x`. -/
theorem besselKImagConnNum_eq_zero_iff {ν x : ℝ} (hx : 0 ≤ x) :
    besselKImagConnNum (ν : ℂ) x = 0 ↔ (Complex.besselI (Complex.I * ν) x).im = 0 := by
  rw [besselKImagConnNum_ofReal_eq ν hx]
  simp [Complex.I_ne_zero]

/-- Zero characterization of `besselKImagConn` in terms of the imaginary part for `ν ≠ 0` and
`0 ≤ x`. -/
theorem besselKImagConn_eq_zero_iff {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselKImagConn ν x = 0 ↔ (Complex.besselI (Complex.I * ν) x).im = 0 := by
  have hsinh : Real.sinh (Real.pi * ν) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
  rw [besselKImagConn_eq_neg_im_div ν hx]
  simp [Real.pi_ne_zero, hsinh]

/-- Zero characterization of `besselKImagConn` in terms of `besselKImagConnNum` for `ν ≠ 0` and
`0 ≤ x`. -/
theorem besselKImagConn_eq_zero_iff_num {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselKImagConn ν x = 0 ↔ besselKImagConnNum (ν : ℂ) x = 0 :=
  (besselKImagConn_eq_zero_iff hν hx).trans (besselKImagConnNum_eq_zero_iff hx).symm

/-- Zero characterization of `besselFNum` for `0 ≤ x`. -/
theorem besselFNum_eq_zero_iff {ν x : ℝ} (hx : 0 ≤ x) :
    besselFNum (ν : ℂ) x = 0 ↔ (Complex.besselJ (Complex.I * ν) x).re = 0 := by
  rw [besselFNum_ofReal_eq ν hx, Complex.ofReal_eq_zero]
  simp

/-- Zero characterization of `besselFImag` in terms of the real part for `0 ≤ x`. -/
theorem besselFImag_eq_zero_iff {ν x : ℝ} (hx : 0 ≤ x) :
    besselFImag ν x = 0 ↔ (Complex.besselJ (Complex.I * ν) x).re = 0 := by
  rw [besselFImag_eq_re_div ν hx]
  simp [(Real.cosh_pos _).ne']

/-- Zero characterization of `besselFImag` in terms of `besselFNum` for `0 ≤ x`. -/
theorem besselFImag_eq_zero_iff_num {ν x : ℝ} (hx : 0 ≤ x) :
    besselFImag ν x = 0 ↔ besselFNum (ν : ℂ) x = 0 :=
  (besselFImag_eq_zero_iff hx).trans (besselFNum_eq_zero_iff hx).symm

/-- Zero characterization of `besselGNum` for `0 ≤ x`. -/
theorem besselGNum_eq_zero_iff {ν x : ℝ} (hx : 0 ≤ x) :
    besselGNum (ν : ℂ) x = 0 ↔ (Complex.besselJ (Complex.I * ν) x).im = 0 := by
  rw [besselGNum_ofReal_eq ν hx]
  simp [Complex.I_ne_zero]

/-- Zero characterization of `besselGImag` in terms of the imaginary part for `ν ≠ 0` and
`0 ≤ x`. -/
theorem besselGImag_eq_zero_iff {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselGImag ν x = 0 ↔ (Complex.besselJ (Complex.I * ν) x).im = 0 := by
  have hsinh : Real.sinh (Real.pi * ν / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hν) two_ne_zero)
  rw [besselGImag_eq_im_div ν hx]
  simp [hsinh]

/-- Zero characterization of `besselGImag` in terms of `besselGNum` for `ν ≠ 0` and `0 ≤ x`. -/
theorem besselGImag_eq_zero_iff_num {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    besselGImag ν x = 0 ↔ besselGNum (ν : ℂ) x = 0 :=
  (besselGImag_eq_zero_iff hν hx).trans (besselGNum_eq_zero_iff hx).symm

/-! ### Stirling, hypergeometric, and Bessel asymptotic coefficients -/

/-- Inverse-Gamma Stirling expansion coefficients `γ_k` for `0 ≤ k ≤ 6` (zero above `6`). -/
def stirlingInvCoeff (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -1 / 12
  | 2 => 1 / 288
  | 3 => 139 / 51840
  | 4 => -571 / 2488320
  | 5 => -163879 / 209018880
  | 6 => 5246819 / 75246796800
  | _ => 0

/-- Definitional unfolding of `stirlingInvCoeff`. -/
theorem stirlingInvCoeff_def (k : ℕ) :
    stirlingInvCoeff k =
      match k with
      | 0 => 1
      | 1 => -1 / 12
      | 2 => 1 / 288
      | 3 => 139 / 51840
      | 4 => -571 / 2488320
      | 5 => -163879 / 209018880
      | 6 => 5246819 / 75246796800
      | _ => 0 := by
  rfl

@[simp, grind =]
theorem stirlingInvCoeff_zero : stirlingInvCoeff 0 = 1 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_one : stirlingInvCoeff 1 = -1 / 12 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_two : stirlingInvCoeff 2 = 1 / 288 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_three : stirlingInvCoeff 3 = 139 / 51840 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_four : stirlingInvCoeff 4 = -571 / 2488320 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_five : stirlingInvCoeff 5 = -163879 / 209018880 := by rfl

@[simp, grind =]
theorem stirlingInvCoeff_six : stirlingInvCoeff 6 = 5246819 / 75246796800 := by rfl

/-- Hypergeometric large-order asymptotic polynomials `C_k(u)` for `0 ≤ k ≤ 6` (zero above
`6`). -/
def hypergeomAsympCoeff (k : ℕ) (u : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => u
  | 2 => u / 2 * (-2 + u)
  | 3 => u / 6 * (6 - 9 * u + u ^ 2)
  | 4 => u / 24 * (-24 + 84 * u - 24 * u ^ 2 + u ^ 3)
  | 5 => u / 120 * (120 - 900 * u + 500 * u ^ 2 - 50 * u ^ 3 + u ^ 4)
  | 6 => -u + 31 / 2 * u ^ 2 - 15 * u ^ 3 + 65 / 24 * u ^ 4 - 1 / 8 * u ^ 5 + 1 / 720 * u ^ 6
  | _ => 0

/-- Definitional unfolding of `hypergeomAsympCoeff`. -/
theorem hypergeomAsympCoeff_def (k : ℕ) (u : ℝ) :
    hypergeomAsympCoeff k u =
      match k with
      | 0 => 1
      | 1 => u
      | 2 => u / 2 * (-2 + u)
      | 3 => u / 6 * (6 - 9 * u + u ^ 2)
      | 4 => u / 24 * (-24 + 84 * u - 24 * u ^ 2 + u ^ 3)
      | 5 => u / 120 * (120 - 900 * u + 500 * u ^ 2 - 50 * u ^ 3 + u ^ 4)
      | 6 =>
          -u + 31 / 2 * u ^ 2 - 15 * u ^ 3 + 65 / 24 * u ^ 4 - 1 / 8 * u ^ 5 + 1 / 720 * u ^ 6
      | _ => 0 := by
  rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_zero (u : ℝ) : hypergeomAsympCoeff 0 u = 1 := by rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_one (u : ℝ) : hypergeomAsympCoeff 1 u = u := by rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_two (u : ℝ) : hypergeomAsympCoeff 2 u = u / 2 * (-2 + u) := by rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_three (u : ℝ) :
    hypergeomAsympCoeff 3 u = u / 6 * (6 - 9 * u + u ^ 2) := by
  rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_four (u : ℝ) :
    hypergeomAsympCoeff 4 u = u / 24 * (-24 + 84 * u - 24 * u ^ 2 + u ^ 3) := by
  rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_five (u : ℝ) :
    hypergeomAsympCoeff 5 u = u / 120 * (120 - 900 * u + 500 * u ^ 2 - 50 * u ^ 3 + u ^ 4) := by
  rfl

@[simp, grind =]
theorem hypergeomAsympCoeff_six (u : ℝ) :
    hypergeomAsympCoeff 6 u =
      -u + 31 / 2 * u ^ 2 - 15 * u ^ 3 + 65 / 24 * u ^ 4 - 1 / 8 * u ^ 5 + 1 / 720 * u ^ 6 := by
  rfl

/-- Large-order Bessel asymptotic expansion coefficients `a_k(u) = ∑_{r=0}^k γ_r C_{k-r}(u)`. -/
def besselAsympCoeff (k : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), stirlingInvCoeff r * hypergeomAsympCoeff (k - r) u

/-- Definitional unfolding of `besselAsympCoeff`. -/
theorem besselAsympCoeff_def (k : ℕ) (u : ℝ) :
    besselAsympCoeff k u =
      ∑ r ∈ Finset.range (k + 1), stirlingInvCoeff r * hypergeomAsympCoeff (k - r) u := by
  rfl

@[simp, grind =]
theorem besselAsympCoeff_zero (u : ℝ) : besselAsympCoeff 0 u = 1 := by
  simp [besselAsympCoeff_def]

/-- Decomposition of `besselAsympCoeff k u` separating the `r = 0` term `C_k(u)` from `1 ≤ r ≤ k`.
-/
theorem besselAsympCoeff_eq_add_sum_Icc (k : ℕ) (u : ℝ) :
    besselAsympCoeff k u =
      hypergeomAsympCoeff k u +
        ∑ r ∈ Finset.Icc 1 k, stirlingInvCoeff r * hypergeomAsympCoeff (k - r) u := by
  rw [besselAsympCoeff_def, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), Nat.sub_zero, stirlingInvCoeff_zero, one_mul]
  refine congrArg (hypergeomAsympCoeff k u + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext r
  simp [Finset.mem_Ico, Finset.mem_Icc]

/-- Successor decomposition of `besselAsympCoeff (k + 1) u` separating `C_{k+1}(u)` from
`1 ≤ r ≤ k + 1`. -/
theorem besselAsympCoeff_succ (k : ℕ) (u : ℝ) :
    besselAsympCoeff (k + 1) u =
      hypergeomAsympCoeff (k + 1) u +
        ∑ r ∈ Finset.Icc 1 (k + 1), stirlingInvCoeff r * hypergeomAsympCoeff (k + 1 - r) u :=
  besselAsympCoeff_eq_add_sum_Icc (k + 1) u

/-- Expansion of `besselAsympCoeff 1 u` in terms of `hypergeomAsympCoeff` and `stirlingInvCoeff`. -/
theorem besselAsympCoeff_one (u : ℝ) :
    besselAsympCoeff 1 u =
      hypergeomAsympCoeff 1 u + stirlingInvCoeff 1 * hypergeomAsympCoeff 0 u := by
  rw [besselAsympCoeff_succ, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]

/-- Closed-form polynomial expression for `besselAsympCoeff 1 u`. -/
theorem besselAsympCoeff_one_eq (u : ℝ) : besselAsympCoeff 1 u = u - 1 / 12 := by
  rw [besselAsympCoeff_one]
  simp
  ring

/-- Expansion of `besselAsympCoeff 2 u` in terms of `hypergeomAsympCoeff` and `stirlingInvCoeff`. -/
theorem besselAsympCoeff_two (u : ℝ) :
    besselAsympCoeff 2 u =
      hypergeomAsympCoeff 2 u + stirlingInvCoeff 1 * hypergeomAsympCoeff 1 u +
        stirlingInvCoeff 2 * hypergeomAsympCoeff 0 u := by
  rw [besselAsympCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, stirlingInvCoeff_zero, one_mul, Nat.reduceSub]

/-- Closed-form polynomial expression for `besselAsympCoeff 2 u`. -/
theorem besselAsympCoeff_two_eq (u : ℝ) :
    besselAsympCoeff 2 u = u ^ 2 / 2 - 13 / 12 * u + 1 / 288 := by
  rw [besselAsympCoeff_two]
  simp
  ring

/-- Literal printed form of `hat_a_k` with `γ_k C_{r-k}(-χ)` (with negative-index terms guarded as
`0`), retained for discrepancy verification against `besselAsympCoeff k (-χ)`. -/
def hatBesselAsympCoeffLiteral (k : ℕ) (chi : ℝ) : ℝ :=
  hypergeomAsympCoeff k (-chi) +
    ∑ r ∈ Finset.Icc 1 k,
      stirlingInvCoeff k * (if k ≤ r then hypergeomAsympCoeff (r - k) (-chi) else 0)

/-- Definitional unfolding of `hatBesselAsympCoeffLiteral`. -/
theorem hatBesselAsympCoeffLiteral_def (k : ℕ) (chi : ℝ) :
    hatBesselAsympCoeffLiteral k chi =
      hypergeomAsympCoeff k (-chi) +
        ∑ r ∈ Finset.Icc 1 k,
          stirlingInvCoeff k * (if k ≤ r then hypergeomAsympCoeff (r - k) (-chi) else 0) := by
  rfl

/-! ### Phase function, tangent inversion, and Lambert W asymptotics -/

/-- Phase parameter `λ(x) = 2 / (e * x)` for fixed `x`. -/
def phaseParam (x : ℝ) : ℝ :=
  2 / (Real.exp 1 * x)

/-- Definitional unfolding of `phaseParam`. -/
theorem phaseParam_def (x : ℝ) : phaseParam x = 2 / (Real.exp 1 * x) := by rfl

/-- Positivity of `phaseParam x` for `0 < x`. -/
theorem phaseParam_pos {x : ℝ} (hx : 0 < x) : 0 < phaseParam x := by
  rw [phaseParam_def]
  positivity

/-- Phase function `Φ(ν, x) = ν * log (phaseParam x * ν) + π / 4`. -/
def phaseFn (ν x : ℝ) : ℝ :=
  ν * Real.log (phaseParam x * ν) + Real.pi / 4

/-- Definitional unfolding of `phaseFn`. -/
theorem phaseFn_def (ν x : ℝ) : phaseFn ν x = ν * Real.log (phaseParam x * ν) + Real.pi / 4 := by
  rfl

/-- Logarithmic expansion `Φ(ν, x) = ν log ν - ν - ν log (x / 2) + π / 4` for `0 < ν` and
`0 < x`. -/
theorem phaseFn_eq_sub {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    phaseFn ν x = ν * Real.log ν - ν - ν * Real.log (x / 2) + Real.pi / 4 := by
  rw [phaseFn_def, phaseParam_def]
  have hx2 : 0 < x / 2 := half_pos hx
  have hrew : 2 / (Real.exp 1 * x) * ν = ν / (Real.exp 1 * (x / 2)) := by
    field_simp [hx.ne', (Real.exp_pos 1).ne']
  rw [hrew, Real.log_div hν.ne' (mul_pos (Real.exp_pos 1) hx2).ne',
    Real.log_mul (Real.exp_pos 1).ne' hx2.ne', Real.log_exp]
  ring

/-- Simplification `1 + log (phaseParam x * ν) = log (2 * ν / x)` for `0 < x` and `0 < ν`. -/
theorem one_add_log_phaseParam_mul {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν) :
    1 + Real.log (phaseParam x * ν) = Real.log (2 * ν / x) := by
  rw [phaseParam_def]
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hprod : Real.exp 1 * (2 / (Real.exp 1 * x) * ν) = 2 * ν / x := by
    field_simp [hx.ne', he]
  nth_rw 1 [← Real.log_exp 1]
  rw [← Real.log_mul he (mul_pos (by positivity : 0 < 2 / (Real.exp 1 * x)) hν).ne', hprod]

/-- Derivative of `ν ↦ phaseFn ν x` for `0 < x` and `0 < ν`. -/
theorem hasDerivAt_phaseFn {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν) :
    HasDerivAt (fun t : ℝ ↦ phaseFn t x) (1 + Real.log (phaseParam x * ν)) ν := by
  have hl : 0 < phaseParam x := phaseParam_pos hx
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (phaseParam x * t))
      (phaseParam x * 1 / (phaseParam x * ν)) ν :=
    ((hasDerivAt_id' ν).const_mul (phaseParam x)).log (mul_pos hl hν).ne'
  refine (((hasDerivAt_id' ν).mul hlog).add_const (Real.pi / 4)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (phaseFn_def t x).symm) |>.congr_deriv ?_
  simp only [one_mul]
  field_simp [hl.ne', hν.ne']
  ring

/-- Strict monotonicity of `ν ↦ phaseFn ν x` on `(x / 2, ∞)` for `0 < x`. -/
theorem strictMonoOn_phaseFn {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun ν : ℝ ↦ phaseFn ν x) (Ioi (x / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (x / 2)) ?_ ?_
  · intro ν hν
    have hνpos : 0 < ν := lt_trans (half_pos hx) hν
    exact (hasDerivAt_phaseFn hx hνpos).continuousAt.continuousWithinAt
  · intro ν hν
    rw [interior_Ioi] at hν
    have hνpos : 0 < ν := lt_trans (half_pos hx) hν
    rw [(hasDerivAt_phaseFn hx hνpos).deriv, one_add_log_phaseParam_mul hx hνpos]
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hx]
    linarith [mem_Ioi.mp hν]

/-- Unbounded growth `phaseFn ν x → +∞` as `ν → +∞` for `0 < x`. -/
theorem tendsto_phaseFn_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ν : ℝ ↦ phaseFn ν x) atTop atTop := by
  have hmul : Tendsto (fun ν : ℝ ↦ phaseParam x * ν) atTop atTop :=
    tendsto_id.const_mul_atTop (phaseParam_pos hx)
  have hlog : Tendsto (fun ν : ℝ ↦ Real.log (phaseParam x * ν)) atTop atTop :=
    Real.tendsto_log_atTop.comp hmul
  have hprod : Tendsto (fun ν : ℝ ↦ ν * Real.log (phaseParam x * ν)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ hlog
  simpa [phaseFn_def] using hprod.atTop_add tendsto_const_nhds

/-- Literal printed phase expression `ν log ν - ν + ν log (x / 2) + π / 4`. -/
def phaseFnLiteral (ν x : ℝ) : ℝ :=
  ν * Real.log ν - ν + ν * Real.log (x / 2) + Real.pi / 4

/-- Definitional unfolding of `phaseFnLiteral`. -/
theorem phaseFnLiteral_def (ν x : ℝ) :
    phaseFnLiteral ν x = ν * Real.log ν - ν + ν * Real.log (x / 2) + Real.pi / 4 := by
  rfl

/-- Leading tangent-inversion coefficient `A_0 = a_1`. -/
def tanInvCoeffA0 (a : ℕ → ℝ) : ℝ :=
  a 1

/-- Definitional unfolding of `tanInvCoeffA0`. -/
theorem tanInvCoeffA0_def (a : ℕ → ℝ) : tanInvCoeffA0 a = a 1 := by rfl

/-- Second tangent-inversion coefficient `A_1 = a_1 a_2 - a_3 - a_1^3 / 3`. -/
def tanInvCoeffA1 (a : ℕ → ℝ) : ℝ :=
  a 1 * a 2 - a 3 - a 1 ^ 3 / 3

/-- Definitional unfolding of `tanInvCoeffA1`. -/
theorem tanInvCoeffA1_def (a : ℕ → ℝ) : tanInvCoeffA1 a = a 1 * a 2 - a 3 - a 1 ^ 3 / 3 := by rfl

/-- Third tangent-inversion coefficient
`A_2 = a_1 a_2^2 + a_1^2 a_3 - a_1^3 a_2 - a_2 a_3 - a_1 a_4 + a_5 + a_1^5 / 5`. -/
def tanInvCoeffA2 (a : ℕ → ℝ) : ℝ :=
  a 1 * a 2 ^ 2 + a 1 ^ 2 * a 3 - a 1 ^ 3 * a 2 - a 2 * a 3 - a 1 * a 4 + a 5 + a 1 ^ 5 / 5

/-- Definitional unfolding of `tanInvCoeffA2`. -/
theorem tanInvCoeffA2_def (a : ℕ → ℝ) :
    tanInvCoeffA2 a =
      a 1 * a 2 ^ 2 + a 1 ^ 2 * a 3 - a 1 ^ 3 * a 2 - a 2 * a 3 - a 1 * a 4 + a 5 +
        a 1 ^ 5 / 5 := by
  rfl

/-- Leading Lambert-$W$ asymptotic approximation `ξ(x, m) = m / W_0(phaseParam x * m)`. -/
def asympBaseXi (x m : ℝ) : ℝ :=
  m / Real.lambertW (phaseParam x * m)

/-- Definitional unfolding of `asympBaseXi`. -/
theorem asympBaseXi_def (x m : ℝ) : asympBaseXi x m = m / Real.lambertW (phaseParam x * m) := by
  rfl

/-- Positivity of `asympBaseXi x m` for `0 < x` and `0 < m`. -/
theorem asympBaseXi_pos {x m : ℝ} (hx : 0 < x) (hm : 0 < m) : 0 < asympBaseXi x m := by
  rw [asympBaseXi_def]
  exact div_pos hm (Real.lambertW_pos (mul_pos (phaseParam_pos hx) hm))

/-- Logarithmic evaluation `log (phaseParam x * asympBaseXi x m) = W_0(phaseParam x * m)` for
`0 < x` and `0 < m`. -/
theorem log_phaseParam_mul_asympBaseXi {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.log (phaseParam x * asympBaseXi x m) = Real.lambertW (phaseParam x * m) := by
  have hl : 0 < phaseParam x := phaseParam_pos hx
  have harg : 0 < phaseParam x * m := mul_pos hl hm
  have hW : Real.lambertW (phaseParam x * m) ≠ 0 := (Real.lambertW_pos harg).ne'
  have hge : -Real.exp (-1) ≤ phaseParam x * m :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans harg.le
  rw [asympBaseXi_def, mul_div_assoc', ← Real.exp_lambertW hge hW, Real.log_exp]

/-- Transcendental root identity `ξ * log (λ ξ) = m` for `0 < x` and `0 < m`. -/
theorem asympBaseXi_mul_log {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    asympBaseXi x m * Real.log (phaseParam x * asympBaseXi x m) = m := by
  have hW : Real.lambertW (phaseParam x * m) ≠ 0 :=
    (Real.lambertW_pos (mul_pos (phaseParam_pos hx) hm)).ne'
  rw [log_phaseParam_mul_asympBaseXi hx hm, asympBaseXi_def, div_mul_cancel₀ _ hW]

/-- Evaluation `1 + log (λ ξ) = 1 + W_0(λ m)` for `0 < x` and `0 < m`. -/
theorem one_add_log_phaseParam_mul_asympBaseXi {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    1 + Real.log (phaseParam x * asympBaseXi x m) = 1 + Real.lambertW (phaseParam x * m) := by
  rw [log_phaseParam_mul_asympBaseXi hx hm]

/-- Quotient representation `1 + log (λ ξ) = (1 + ξ / m) / (ξ / m)` for `0 < x` and `0 < m`. -/
theorem one_add_log_phaseParam_mul_asympBaseXi_eq_div {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    1 + Real.log (phaseParam x * asympBaseXi x m) =
      (1 + asympBaseXi x m / m) / (asympBaseXi x m / m) := by
  have hW : Real.lambertW (phaseParam x * m) ≠ 0 :=
    (Real.lambertW_pos (mul_pos (phaseParam_pos hx) hm)).ne'
  have hchi : asympBaseXi x m / m = (Real.lambertW (phaseParam x * m))⁻¹ := by
    rw [asympBaseXi_def, div_div_cancel_left₀ hm.ne']
  rw [one_add_log_phaseParam_mul_asympBaseXi hx hm, hchi]
  field_simp [hW]
  ring

/-- Strict positivity `0 < 1 + log (phaseParam x * asympBaseXi x m)` for `0 < x` and `0 < m`. -/
theorem one_add_log_phaseParam_mul_asympBaseXi_pos {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    0 < 1 + Real.log (phaseParam x * asympBaseXi x m) := by
  rw [one_add_log_phaseParam_mul_asympBaseXi hx hm]
  linarith [Real.lambertW_pos (mul_pos (phaseParam_pos hx) hm)]

/-- Unbounded growth `asympBaseXi x m → +∞` as `m → +∞` for `0 < x`. -/
theorem tendsto_asympBaseXi_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (asympBaseXi x) atTop atTop := by
  have hl : 0 < phaseParam x := phaseParam_pos hx
  have hcomp : Tendsto (fun m : ℝ ↦ Real.invMulLog (phaseParam x * m)) atTop atTop :=
    Real.tendsto_invMulLog_atTop.comp (tendsto_id.const_mul_atTop hl)
  refine (hcomp.const_mul_atTop (inv_pos.mpr hl)).congr' ?_
  filter_upwards with m
  rw [Real.invMulLog_apply]
  simp only [asympBaseXi_def]
  field_simp [hl.ne']

/-- Vanishing ratio `asympBaseXi x m / m → 0` as `m → +∞` for `0 < x`. -/
theorem tendsto_asympBaseXi_div_self_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℝ ↦ asympBaseXi x m / m) atTop (𝓝 0) := by
  have hl : 0 < phaseParam x := phaseParam_pos hx
  have hinv : Tendsto (fun m : ℝ ↦ (Real.lambertW (phaseParam x * m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_lambertW_atTop.comp (tendsto_id.const_mul_atTop hl))
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [asympBaseXi_def, div_div_cancel_left₀ hm.ne']

/-- First-order ratio `asympBaseXi x m / (m / log (phaseParam x * m)) → 1` as `m → +∞` for
`0 < x`. -/
theorem tendsto_asympBaseXi_div_log_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℝ ↦ asympBaseXi x m / (m / Real.log (phaseParam x * m))) atTop (𝓝 1) := by
  have hl : 0 < phaseParam x := phaseParam_pos hx
  have hWlog : Tendsto (fun m : ℝ ↦ Real.lambertW (phaseParam x * m) /
      Real.log (phaseParam x * m)) atTop (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp (tendsto_id.const_mul_atTop hl)
  have hinv := hWlog.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  have hev : ∀ᶠ m : ℝ in atTop, 1 < phaseParam x * m :=
    (tendsto_id.const_mul_atTop hl).eventually_gt_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with m hm hm1
  have hlog : Real.log (phaseParam x * m) ≠ 0 := (Real.log_pos hm1).ne'
  have hW : Real.lambertW (phaseParam x * m) ≠ 0 := (Real.lambertW_pos (zero_lt_one.trans hm1)).ne'
  rw [asympBaseXi_def]
  field_simp [hm.ne', hlog, hW]

/-- Recursive coefficient `b_0 = -A_0 / (1 + log (λ ξ))` in the `ξ`-expansion. -/
def asympSubCoeffB0 (A0 x m : ℝ) : ℝ :=
  -A0 / (1 + Real.log (phaseParam x * asympBaseXi x m))

/-- Definitional unfolding of `asympSubCoeffB0`. -/
theorem asympSubCoeffB0_def (A0 x m : ℝ) :
    asympSubCoeffB0 A0 x m = -A0 / (1 + Real.log (phaseParam x * asympBaseXi x m)) := by
  rfl

/-- Recursive coefficient `b_1 = (A_0 b_0 - A_1 - b_0^2 / 2) / (1 + log (λ ξ))` in the
`ξ`-expansion. -/
def asympSubCoeffB1 (A0 A1 x m : ℝ) : ℝ :=
  (A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2) /
    (1 + Real.log (phaseParam x * asympBaseXi x m))

/-- Definitional unfolding of `asympSubCoeffB1`. -/
theorem asympSubCoeffB1_def (A0 A1 x m : ℝ) :
    asympSubCoeffB1 A0 A1 x m =
      (A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2) /
        (1 + Real.log (phaseParam x * asympBaseXi x m)) := by
  rfl

/-- Literal printed formula `(A_0 - A_1 b_0 - b_0^2 / 2) / (1 + log (λ ξ))` for `b_1`, retained
for discrepancy verification against `asympSubCoeffB1`. -/
def asympSubCoeffB1Literal (A0 A1 x m : ℝ) : ℝ :=
  (A0 - A1 * asympSubCoeffB0 A0 x m - asympSubCoeffB0 A0 x m ^ 2 / 2) /
    (1 + Real.log (phaseParam x * asympBaseXi x m))

/-- Definitional unfolding of `asympSubCoeffB1Literal`. -/
theorem asympSubCoeffB1Literal_def (A0 A1 x m : ℝ) :
    asympSubCoeffB1Literal A0 A1 x m =
      (A0 - A1 * asympSubCoeffB0 A0 x m - asympSubCoeffB0 A0 x m ^ 2 / 2) /
        (1 + Real.log (phaseParam x * asympBaseXi x m)) := by
  rfl

/-- Recursive coefficient
`b_2 = (3 A_1 b_0 - A_0 (b_0^2 - b_1) - A_2 - b_0 b_1 + b_0^3 / 6) / (1 + log (λ ξ))` in the
`ξ`-expansion. -/
def asympSubCoeffB2 (A0 A1 A2 x m : ℝ) : ℝ :=
  (3 * A1 * asympSubCoeffB0 A0 x m -
      A0 * (asympSubCoeffB0 A0 x m ^ 2 - asympSubCoeffB1 A0 A1 x m) - A2 -
      asympSubCoeffB0 A0 x m * asympSubCoeffB1 A0 A1 x m +
      asympSubCoeffB0 A0 x m ^ 3 / 6) /
    (1 + Real.log (phaseParam x * asympBaseXi x m))

/-- Definitional unfolding of `asympSubCoeffB2`. -/
theorem asympSubCoeffB2_def (A0 A1 A2 x m : ℝ) :
    asympSubCoeffB2 A0 A1 A2 x m =
      (3 * A1 * asympSubCoeffB0 A0 x m -
          A0 * (asympSubCoeffB0 A0 x m ^ 2 - asympSubCoeffB1 A0 A1 x m) - A2 -
          asympSubCoeffB0 A0 x m * asympSubCoeffB1 A0 A1 x m +
          asympSubCoeffB0 A0 x m ^ 3 / 6) /
        (1 + Real.log (phaseParam x * asympBaseXi x m)) := by
  rfl

/-- Scaled coefficient `B_0 = -A_0 / (1 + χ)` with `χ = ξ / m`. -/
def asympCoeffB0 (A0 x m : ℝ) : ℝ :=
  -A0 / (1 + asympBaseXi x m / m)

/-- Definitional unfolding of `asympCoeffB0`. -/
theorem asympCoeffB0_def (A0 x m : ℝ) :
    asympCoeffB0 A0 x m = -A0 / (1 + asympBaseXi x m / m) := by
  rfl

/-- Scaled coefficient `B_1 = (A_0 b_0 - A_1 - b_0^2 / 2) / (χ^2 (1 + χ))` with `χ = ξ / m`. -/
def asympCoeffB1 (A0 A1 x m : ℝ) : ℝ :=
  (A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2) /
    ((asympBaseXi x m / m) ^ 2 * (1 + asympBaseXi x m / m))

/-- Definitional unfolding of `asympCoeffB1`. -/
theorem asympCoeffB1_def (A0 A1 x m : ℝ) :
    asympCoeffB1 A0 A1 x m =
      (A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2) /
        ((asympBaseXi x m / m) ^ 2 * (1 + asympBaseXi x m / m)) := by
  rfl

/-- Scaled coefficient
`B_2 = (3 A_1 b_0 - A_0 (b_0^2 - b_1) - A_2 - b_0 b_1 + b_0^3 / 6) / (χ^4 (1 + χ))` with
`χ = ξ / m`. -/
def asympCoeffB2 (A0 A1 A2 x m : ℝ) : ℝ :=
  (3 * A1 * asympSubCoeffB0 A0 x m -
      A0 * (asympSubCoeffB0 A0 x m ^ 2 - asympSubCoeffB1 A0 A1 x m) - A2 -
      asympSubCoeffB0 A0 x m * asympSubCoeffB1 A0 A1 x m +
      asympSubCoeffB0 A0 x m ^ 3 / 6) /
    ((asympBaseXi x m / m) ^ 4 * (1 + asympBaseXi x m / m))

/-- Definitional unfolding of `asympCoeffB2`. -/
theorem asympCoeffB2_def (A0 A1 A2 x m : ℝ) :
    asympCoeffB2 A0 A1 A2 x m =
      (3 * A1 * asympSubCoeffB0 A0 x m -
          A0 * (asympSubCoeffB0 A0 x m ^ 2 - asympSubCoeffB1 A0 A1 x m) - A2 -
          asympSubCoeffB0 A0 x m * asympSubCoeffB1 A0 A1 x m +
          asympSubCoeffB0 A0 x m ^ 3 / 6) /
        ((asympBaseXi x m / m) ^ 4 * (1 + asympBaseXi x m / m)) := by
  rfl

/-- Right-hand shift parameter `m_+ = (n + 1 / 4) * π` for `L_{i ν}` and `F_{i ν}`. -/
def mPlus (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 4) * Real.pi

/-- Definitional unfolding of `mPlus`. -/
theorem mPlus_def (n : ℕ) : mPlus n = ((n : ℝ) + 1 / 4) * Real.pi := by rfl

/-- Positivity of `mPlus n` for all `n : ℕ`. -/
theorem mPlus_pos (n : ℕ) : 0 < mPlus n := by
  rw [mPlus_def]
  positivity

/-- Right-hand shift parameter `m_- = (n - 1 / 4) * π` for `K_{i ν}` and `G_{i ν}`. -/
def mMinus (n : ℕ) : ℝ :=
  ((n : ℝ) - 1 / 4) * Real.pi

/-- Definitional unfolding of `mMinus`. -/
theorem mMinus_def (n : ℕ) : mMinus n = ((n : ℝ) - 1 / 4) * Real.pi := by rfl

/-- Positivity of `mMinus n` for `1 ≤ n`. -/
theorem mMinus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mMinus n := by
  rw [mMinus_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) Real.pi_pos

/-- Three-term asymptotic approximation
`m / W_0(λ m) + B_0 / m + B_1 / m^3 + B_2 / m^5` for the `n`-th `ν`-zero. -/
def zeroAsympApprox3 (A0 A1 A2 x m : ℝ) : ℝ :=
  asympBaseXi x m + asympCoeffB0 A0 x m / m + asympCoeffB1 A0 A1 x m / m ^ 3 +
    asympCoeffB2 A0 A1 A2 x m / m ^ 5

/-- Definitional unfolding of `zeroAsympApprox3`. -/
theorem zeroAsympApprox3_def (A0 A1 A2 x m : ℝ) :
    zeroAsympApprox3 A0 A1 A2 x m =
      asympBaseXi x m + asympCoeffB0 A0 x m / m + asympCoeffB1 A0 A1 x m / m ^ 3 +
        asympCoeffB2 A0 A1 A2 x m / m ^ 5 := by
  rfl

private lemma asympDiv_bridge (N x m : ℝ) (k : ℕ) (hx : 0 < x) (hm : 0 < m) :
    (N / (1 + Real.log (phaseParam x * asympBaseXi x m))) / asympBaseXi x m ^ (2 * k + 1) =
      (N / ((asympBaseXi x m / m) ^ (2 * k) * (1 + asympBaseXi x m / m))) / m ^ (2 * k + 1) := by
  have hxi : asympBaseXi x m ≠ 0 := (asympBaseXi_pos hx hm).ne'
  have hchi : 0 < asympBaseXi x m / m := div_pos (asympBaseXi_pos hx hm) hm
  have h1chi : 1 + asympBaseXi x m / m ≠ 0 := by linarith
  have hpow : (asympBaseXi x m / m) ^ (2 * k) = asympBaseXi x m ^ (2 * k) / m ^ (2 * k) :=
    div_pow _ _ _
  rw [one_add_log_phaseParam_mul_asympBaseXi_eq_div hx hm, hpow, pow_add, pow_one]
  field_simp [hm.ne', hxi, hchi.ne', h1chi]
  ring

/-- Equivalence `b_0 / ξ = B_0 / m` for `0 < x` and `0 < m`. -/
theorem asympSubCoeffB0_div_asympBaseXi_eq (A0 : ℝ) {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    asympSubCoeffB0 A0 x m / asympBaseXi x m = asympCoeffB0 A0 x m / m := by
  simpa [asympSubCoeffB0_def, asympCoeffB0_def] using asympDiv_bridge (-A0) x m 0 hx hm

/-- Equivalence `b_1 / ξ^3 = B_1 / m^3` for `0 < x` and `0 < m`. -/
theorem asympSubCoeffB1_div_asympBaseXi_pow_three_eq (A0 A1 : ℝ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    asympSubCoeffB1 A0 A1 x m / asympBaseXi x m ^ 3 = asympCoeffB1 A0 A1 x m / m ^ 3 := by
  simpa [asympSubCoeffB1_def, asympCoeffB1_def] using
    asympDiv_bridge (A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2) x m 1 hx hm

/-- Equivalence `b_2 / ξ^5 = B_2 / m^5` for `0 < x` and `0 < m`. -/
theorem asympSubCoeffB2_div_asympBaseXi_pow_five_eq (A0 A1 A2 : ℝ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    asympSubCoeffB2 A0 A1 A2 x m / asympBaseXi x m ^ 5 = asympCoeffB2 A0 A1 A2 x m / m ^ 5 := by
  simpa [asympSubCoeffB2_def, asympCoeffB2_def] using
    asympDiv_bridge
      (3 * A1 * asympSubCoeffB0 A0 x m -
          A0 * (asympSubCoeffB0 A0 x m ^ 2 - asympSubCoeffB1 A0 A1 x m) - A2 -
          asympSubCoeffB0 A0 x m * asympSubCoeffB1 A0 A1 x m +
          asympSubCoeffB0 A0 x m ^ 3 / 6)
      x m 2 hx hm

/-- Equivalence between `zeroAsympApprox3` (in `B_k / m^{2k+1}`) and the `ξ`-expansion
`ξ + b_0 / ξ + b_1 / ξ^3 + b_2 / ξ^5` for `0 < x` and `0 < m`. -/
theorem zeroAsympApprox3_eq_asympBaseXi_sub (A0 A1 A2 : ℝ) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    zeroAsympApprox3 A0 A1 A2 x m =
      asympBaseXi x m + asympSubCoeffB0 A0 x m / asympBaseXi x m +
        asympSubCoeffB1 A0 A1 x m / asympBaseXi x m ^ 3 +
        asympSubCoeffB2 A0 A1 A2 x m / asympBaseXi x m ^ 5 := by
  rw [zeroAsympApprox3_def, asympSubCoeffB0_div_asympBaseXi_eq A0 hx hm,
    asympSubCoeffB1_div_asympBaseXi_pow_three_eq A0 A1 hx hm,
    asympSubCoeffB2_div_asympBaseXi_pow_five_eq A0 A1 A2 hx hm]

end Papers.arxiv_2204_09306

end
