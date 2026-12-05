module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mathieu
public import Papers.arxiv_2207_14407.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Complex Contour Reductions for the $\mathcal{PT}$-Deformed Mathieu Potential

Formalizes Sections 2, 3, and Appendix A of `arXiv:2207.14407v2` (`Text-Instanton.tex`),
establishing the $\mathcal{PT}$-symmetry of the deformed Mathieu potential, the complex line
shift reducing the $|\delta| < 1$ non-Hermitian Mathieu equation to a Hermitian shifted Mathieu
equation and constructing exact shifted Mathieu eigenfunctions, the real-nullifying shift for
$|\delta| > 1$, the original-axis trigonometric reduction of Appendix A, and explicit
counterexamples documenting typographical discrepancies in the source text. All results are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 2: `hermitianMathieuPotential_eq`, `hermitianMathieuPotentialReal_eq`,
  `mathieuOperator_eq_hermitianPotential`, `mathieuOperator_eigen_iff_hermitianPotential`,
  `mathieuOperator_mathieuEven`, `mathieuOperator_mathieuOdd`.
- Section 3 ($\mathcal{PT}$-symmetry and complex shift): `ptMathieuPotential_zero`,
  `deformedMathieuOperator_zero`, `ptMathieuPotential_pt_symm`,
  `ptMathieuPotential_pt_symm_real`, `ptMathieuPotential_add_I_mul`,
  `ptMathieuPotential_shiftParam`, `shift_im_eq_zero_iff`, `exists_shift_im_eq_zero_iff`,
  `deformedCosPotential_eq_hermitian`, `deformedMathieuOperator_shift_iff`,
  `deformedMathieuOperator_shift_iff_of_differentiableOn`,
  `deformedMathieuOperator_shift_iff_v2`,
  `deformedMathieuOperator_shift_iff_of_differentiableOn_v2`,
  `deformedMathieuOperator_shift_mathieuEven`, `deformedMathieuOperator_shift_mathieuOdd`,
  `deformedMathieuOperator_shift_witness`.
- Section 3 ($|\delta| > 1$): `ptMathieuPotential_shiftParamIm`,
  `ptMathieuPotential_shiftParamIm_neg_two_ne`, `shift_re_eq_zero_iff`,
  `exists_shift_re_eq_zero_iff`, `complex_tan_ofReal_ne_I_div`,
  `complex_tan_two_mul_I_shiftParamIm`, `sin_two_mul_add_pi_div_two`, `deformedImPotential_sq`,
  `deformedImPotential_add_pi_div_four_sq`, `deformedImPotential_eq_complex_sqrt`,
  `deformedImPotential_add_pi_div_four_eq`, `deformedMathieuOperator_shiftIm_eq`,
  `deformedMathieuOperator_shiftIm_iff_of_differentiableOn`,
  `deformedMathieuOperator_shiftIm_witness`.
- Appendix A: `cos_I_mul_mul_ptMathieuPotential`, `delta_mul_cos_I_eq_neg_sinh_iff`,
  `ptMathieuPotential_deltaFromEpsilon`, `appendixPotential_eq_repaired`,
  `hasDerivAt_appendixInstantonRepaired`, `deriv_appendixInstantonRepaired_sq`,
  `appendixInstantonRepaired_re_eq_deformedInstanton`,
  `tendsto_appendixInstantonRepaired_atBot`, `tendsto_appendixInstantonRepaired_atTop`, and
  counterexamples `appendixInstantonPotentialLit_ne`, `appendixInstantonLit_one_one_re_ne`.
-/

public section

open scoped Real Topology
open Filter PaperLib

namespace Papers.arxiv_2207_14407

/-! ### Section 2: Usual Hermitian Mathieu Potential and Operator -/

/-- The complex Hermitian Mathieu potential satisfies $V_U(z) = (1 - \cos(2z)) / 2$. -/
theorem hermitianMathieuPotential_eq (z : ℂ) :
    hermitianMathieuPotential z = (1 - Complex.cos (2 * z)) / 2 := by
  rw [hermitianMathieuPotential_apply, Complex.cos_two_mul_eq_one_sub]
  ring

/-- The real Hermitian Mathieu potential satisfies $V_U(x) = (1 - \cos(2x)) / 2$. -/
theorem hermitianMathieuPotentialReal_eq (x : ℝ) :
    hermitianMathieuPotentialReal x = (1 - Real.cos (2 * x)) / 2 := by
  rw [hermitianMathieuPotentialReal_apply, Real.cos_two_mul_eq_one_sub]
  ring

/-- Nonnegativity $0 \le V_U(x)$ of the real Hermitian Mathieu potential. -/
theorem hermitianMathieuPotentialReal_nonneg (x : ℝ) :
    0 ≤ hermitianMathieuPotentialReal x := by
  rw [hermitianMathieuPotentialReal_apply]
  exact sq_nonneg (Real.sin x)

/-- Upper bound $V_U(x) \le 1$ of the real Hermitian Mathieu potential. -/
theorem hermitianMathieuPotentialReal_le_one (x : ℝ) :
    hermitianMathieuPotentialReal x ≤ 1 := by
  rw [hermitianMathieuPotentialReal_apply]
  exact Real.sin_sq_le_one x

/-- Range bounds $0 \le V_U(x) \le 1$ for the real Hermitian Mathieu potential. -/
theorem hermitianMathieuPotentialReal_bounds (x : ℝ) :
    0 ≤ hermitianMathieuPotentialReal x ∧ hermitianMathieuPotentialReal x ≤ 1 :=
  ⟨hermitianMathieuPotentialReal_nonneg x, hermitianMathieuPotentialReal_le_one x⟩

/-- Rewriting the usual Mathieu operator in terms of $V_U(z) = \sin^2(z)$ via
$\cos(2z) = 1 - 2 V_U(z)$. -/
theorem mathieuOperator_eq_hermitianPotential (q : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    mathieuOperator q ψ z =
      -deriv (deriv ψ) z + 2 * (q : ℂ) * (1 - 2 * hermitianMathieuPotential z) * ψ z := by
  rw [mathieuOperator_def, hermitianMathieuPotential_eq]
  ring

/-- Eigenvalue equivalence rewriting $-\psi''(z) + 2q\cos(2z)\psi(z) = a\psi(z)$ in terms of
$V_U(z) = \sin^2(z)$ as $-\psi''(z) - 4q V_U(z)\psi(z) = (a - 2q)\psi(z)$. -/
theorem mathieuOperator_eigen_iff_hermitianPotential (q a : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    mathieuOperator q ψ z = (a : ℂ) * ψ z ↔
      -deriv (deriv ψ) z - 4 * (q : ℂ) * hermitianMathieuPotential z * ψ z =
        ((a : ℂ) - 2 * (q : ℂ)) * ψ z := by
  rw [mathieuOperator_eq_hermitianPotential]
  constructor <;> intro h <;> linear_combination h

/-- Canonical complex even Mathieu function $\mathcal{M}c(a, q, z)$ is an eigenfunction of
`mathieuOperator q` with eigenvalue $a$. -/
theorem mathieuOperator_mathieuEven (q a : ℝ) (z : ℂ) :
    mathieuOperator q (Complex.mathieuEven (a : ℂ) (q : ℂ)) z =
      (a : ℂ) * Complex.mathieuEven (a : ℂ) (q : ℂ) z := by
  rw [mathieuOperator_def]
  have hode := Complex.deriv_deriv_mathieuEven (a : ℂ) (q : ℂ) z
  linear_combination -hode

/-- Canonical complex odd Mathieu function $\mathcal{M}s(a, q, z)$ is an eigenfunction of
`mathieuOperator q` with eigenvalue $a$. -/
theorem mathieuOperator_mathieuOdd (q a : ℝ) (z : ℂ) :
    mathieuOperator q (Complex.mathieuOdd (a : ℂ) (q : ℂ)) z =
      (a : ℂ) * Complex.mathieuOdd (a : ℂ) (q : ℂ) z := by
  rw [mathieuOperator_def]
  have hode := Complex.deriv_deriv_mathieuOdd (a : ℂ) (q : ℂ) z
  linear_combination -hode

/-! ### Section 3: $\mathcal{PT}$-Symmetry of $V(z, \delta)$ -/

/-- At $\delta = 0$, the $\mathcal{PT}$-deformed potential reduces to $\cos(2z)$. -/
theorem ptMathieuPotential_zero (z : ℂ) :
    ptMathieuPotential 0 z = Complex.cos (2 * z) := by
  simp [ptMathieuPotential_apply]

/-- At $\delta = 0$, `deformedMathieuOperator` reduces to `mathieuOperator`. -/
theorem deformedMathieuOperator_zero (q : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    deformedMathieuOperator q 0 ψ z = mathieuOperator q ψ z := by
  rw [deformedMathieuOperator_def, mathieuOperator_def, ptMathieuPotential_zero]

/-- Complex $\mathcal{PT}$-symmetry $V^*(-z^*, \delta) = V(z, \delta)$ for real $\delta$. -/
theorem ptMathieuPotential_pt_symm (δ : ℝ) (z : ℂ) :
    star (ptMathieuPotential δ (-star z)) = ptMathieuPotential δ z := by
  rw [ptMathieuPotential_apply, ptMathieuPotential_apply]
  have harg : star (2 * -star z) = -(2 * z) := by
    simp only [star_mul, star_neg, star_star]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]; ring
  have hcos : star (Complex.cos (2 * -star z)) = Complex.cos (2 * z) := by
    rw [← starRingEnd_apply (R := ℂ), ← Complex.cos_conj, starRingEnd_apply, harg,
      Complex.cos_neg]
  have hsin : star (Complex.sin (2 * -star z)) = -Complex.sin (2 * z) := by
    rw [← starRingEnd_apply (R := ℂ), ← Complex.sin_conj, starRingEnd_apply, harg,
      Complex.sin_neg]
  have hI : star Complex.I = -Complex.I := by
    rw [← starRingEnd_apply (R := ℂ), Complex.conj_I]
  have hdelta : star (δ : ℂ) = (δ : ℂ) := by
    rw [← starRingEnd_apply (R := ℂ), Complex.conj_ofReal]
  simp only [star_add, star_mul, mul_assoc, hcos, hsin, hI, hdelta]
  ring

/-- Real-axis $\mathcal{PT}$-symmetry $V^*(-x, \delta) = V(x, \delta)$ for real $x, \delta$. -/
theorem ptMathieuPotential_pt_symm_real (δ x : ℝ) :
    star (ptMathieuPotential δ (-x)) = ptMathieuPotential δ x := by
  simpa using ptMathieuPotential_pt_symm δ (x : ℂ)

/-- Real part of $V(x, \delta)$ along the real axis. -/
theorem ptMathieuPotential_re_eq (δ x : ℝ) :
    (ptMathieuPotential δ x).re = Real.cos (2 * x) := by
  rw [ptMathieuPotential_apply]
  have h1 : Complex.cos (2 * (x : ℂ)) = (Real.cos (2 * x) : ℂ) := by norm_cast
  have h2 : Complex.sin (2 * (x : ℂ)) = (Real.sin (2 * x) : ℂ) := by norm_cast
  rw [h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- Imaginary part of $V(x, \delta)$ along the real axis. -/
theorem ptMathieuPotential_im_eq (δ x : ℝ) :
    (ptMathieuPotential δ x).im = δ * Real.sin (2 * x) := by
  rw [ptMathieuPotential_apply]
  have h1 : Complex.cos (2 * (x : ℂ)) = (Real.cos (2 * x) : ℂ) := by norm_cast
  have h2 : Complex.sin (2 * (x : ℂ)) = (Real.sin (2 * x) : ℂ) := by norm_cast
  rw [h1, h2]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

/-- Along the real axis, $\mathrm{Re}(V(x, \delta))$ is an even function of $x$. -/
theorem ptMathieuPotential_re_even (δ x : ℝ) :
    (ptMathieuPotential δ (-x)).re = (ptMathieuPotential δ x).re := by
  rw [← Complex.ofReal_neg, ptMathieuPotential_re_eq δ (-x), ptMathieuPotential_re_eq δ x]
  simp [Real.cos_neg]

/-- Along the real axis, $\mathrm{Im}(V(x, \delta))$ is an odd function of $x$. -/
theorem ptMathieuPotential_im_odd (δ x : ℝ) :
    (ptMathieuPotential δ (-x)).im = -(ptMathieuPotential δ x).im := by
  rw [← Complex.ofReal_neg, ptMathieuPotential_im_eq δ (-x), ptMathieuPotential_im_eq δ x]
  simp [Real.sin_neg]

/-- For every $\delta \neq 0$, $V(x, \delta)$ is non-real on the real axis (at $x = \pi/4$, its
imaginary part equals $\delta \neq 0$), witnessing non-Hermiticity. -/
theorem ptMathieuPotential_nonHermitian_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ x : ℝ, (ptMathieuPotential δ x).im ≠ 0 := by
  refine ⟨Real.pi / 4, ?_⟩
  rw [ptMathieuPotential_im_eq, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]
  exact hδ

/-! ### Section 3: Complex Line Shift $z = x + i\alpha$ and $|\delta| < 1$ Hermitian Reduction -/

/-- Exact evaluation of $V(x + i\alpha, \delta)$ for real $x, \alpha, \delta$. -/
theorem ptMathieuPotential_add_I_mul (δ x α : ℝ) :
    ptMathieuPotential δ ((x : ℂ) + Complex.I * (α : ℂ)) =
      ((Real.cos (2 * x) * (Real.cosh (2 * α) - δ * Real.sinh (2 * α)) : ℝ) : ℂ) +
        Complex.I *
          ((Real.sin (2 * x) * (-Real.sinh (2 * α) + δ * Real.cosh (2 * α)) : ℝ) : ℂ) := by
  rw [ptMathieuPotential_apply]
  have harg :
      2 * ((x : ℂ) + Complex.I * (α : ℂ)) =
        ((2 * x : ℝ) : ℂ) + ((2 * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.cos_add, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
  have hcosR : Complex.cos ((2 * x : ℝ) : ℂ) = (Real.cos (2 * x) : ℂ) := by norm_cast
  have hsinR : Complex.sin ((2 * x : ℝ) : ℂ) = (Real.sin (2 * x) : ℂ) := by norm_cast
  have hcoshR : Complex.cosh ((2 * α : ℝ) : ℂ) = (Real.cosh (2 * α) : ℂ) := by norm_cast
  have hsinhR : Complex.sinh ((2 * α : ℝ) : ℂ) = (Real.sinh (2 * α) : ℂ) := by norm_cast
  rw [hcosR, hsinR, hcoshR, hsinhR]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem mem_Ioo_of_abs_lt_one {δ : ℝ} (hδ : |δ| < 1) : δ ∈ Set.Ioo (-1 : ℝ) 1 :=
  abs_lt.mp hδ

/-- Evaluation $\cosh(2\alpha(\delta)) = (1 - \delta^2)^{-1/2}$ for $|\delta| < 1$. -/
theorem cosh_two_mul_shiftParam {δ : ℝ} (hδ : |δ| < 1) :
    Real.cosh (2 * shiftParam δ) = 1 / Real.sqrt (1 - δ ^ 2) := by
  rw [shiftParam_apply, mul_div_cancel₀ _ (by norm_num)]
  exact Real.cosh_artanh (mem_Ioo_of_abs_lt_one hδ)

/-- Evaluation $\sinh(2\alpha(\delta)) = \delta (1 - \delta^2)^{-1/2}$ for $|\delta| < 1$. -/
theorem sinh_two_mul_shiftParam {δ : ℝ} (hδ : |δ| < 1) :
    Real.sinh (2 * shiftParam δ) = δ / Real.sqrt (1 - δ ^ 2) := by
  rw [shiftParam_apply, mul_div_cancel₀ _ (by norm_num)]
  exact Real.sinh_artanh (mem_Ioo_of_abs_lt_one hδ)

/-- Evaluation $\tanh(2\alpha(\delta)) = \delta$ for $|\delta| < 1$. -/
theorem tanh_two_mul_shiftParam {δ : ℝ} (hδ : |δ| < 1) :
    Real.tanh (2 * shiftParam δ) = δ := by
  rw [shiftParam_apply, mul_div_cancel₀ _ (by norm_num)]
  exact Real.tanh_artanh (mem_Ioo_of_abs_lt_one hδ)

/-- On $[0, 1)$, the repaired shift agrees with the literal `arcosh` formula `shiftParamLit`. -/
theorem shiftParam_eq_shiftParamLit_of_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    shiftParam δ = shiftParamLit δ := by
  have hmem : δ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hδ1⟩
  have hcosh : Real.cosh (Real.artanh δ) = Real.sqrt (1 / (1 - δ ^ 2)) := by
    rw [Real.cosh_artanh hmem, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [shiftParam_apply, shiftParamLit_apply, ← hcosh,
    Real.arcosh_cosh (Real.artanh_nonneg hδ0)]

/-- Odd parity $\alpha(-\delta) = -\alpha(\delta)$ of the repaired shift parameter. -/
theorem shiftParam_neg (δ : ℝ) : shiftParam (-δ) = -shiftParam δ := by
  rw [shiftParam_apply, shiftParam_apply, Real.artanh_neg_eq_neg_artanh]; ring

/-- Counterexample showing the literal `arcosh` shift `shiftParamLit` fails to cancel the
imaginary part of $V(x + i\alpha, \delta)$ at $\delta = -1/2$. -/
theorem shiftParamLit_neg_half_im_coeff_ne_zero :
    -Real.sinh (2 * shiftParamLit (-1 / 2)) +
        (-1 / 2 : ℝ) * Real.cosh (2 * shiftParamLit (-1 / 2)) ≠ 0 := by
  have hlit0 : shiftParamLit (-1 / 2) = shiftParamLit (1 / 2) := by
    rw [shiftParamLit_apply, shiftParamLit_apply]; norm_num
  have hlit : shiftParamLit (-1 / 2) = shiftParam (1 / 2) := by
    rw [hlit0, ← shiftParam_eq_shiftParamLit_of_nonneg (by norm_num) (by norm_num)]
  have habs : |(1 / 2 : ℝ)| < 1 := by norm_num
  rw [hlit, sinh_two_mul_shiftParam habs, cosh_two_mul_shiftParam habs]
  have hne : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]; norm_num

/-- Potential reduction along the shifted line $z = x + i\alpha(\delta)$ for $|\delta| < 1$:
$V(x + i\alpha(\delta), \delta) = \sqrt{1 - \delta^2}\cos(2x)$. -/
theorem ptMathieuPotential_shiftParam {δ : ℝ} (hδ : |δ| < 1) (x : ℝ) :
    ptMathieuPotential δ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
      (deformedCosPotential δ x : ℂ) := by
  rw [ptMathieuPotential_add_I_mul, cosh_two_mul_shiftParam hδ, sinh_two_mul_shiftParam hδ,
    deformedCosPotential_apply]
  have h1d2 : 0 < 1 - δ ^ 2 := by
    have hmem := abs_lt.mp hδ
    nlinarith
  have hsqrt_ne : Real.sqrt (1 - δ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1d2)
  have hre :
      1 / Real.sqrt (1 - δ ^ 2) - δ * (δ / Real.sqrt (1 - δ ^ 2)) = Real.sqrt (1 - δ ^ 2) := by
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (le_of_lt h1d2)]
  have him : -(δ / Real.sqrt (1 - δ ^ 2)) + δ * (1 / Real.sqrt (1 - δ ^ 2)) = 0 := by ring
  rw [hre, him]
  simp [mul_comm]

/-- With the repaired shift `shiftParam δ`, the imaginary part of $V(x + i\alpha(\delta), \delta)$
vanishes identically for every $|\delta| < 1$ and $x \in \mathbb{R}$. -/
theorem ptMathieuPotential_shiftParam_im_eq_zero {δ : ℝ} (hδ : |δ| < 1) (x : ℝ) :
    (ptMathieuPotential δ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ))).im = 0 := by
  rw [ptMathieuPotential_shiftParam hδ x, Complex.ofReal_im]

/-- Characterization of imaginary-part cancellation along $z = x + i\alpha$:
$\mathrm{Im}\,V(x + i\alpha, \delta) = 0$ for all $x \in \mathbb{R}$ iff $|\delta| < 1$ and
$\alpha = \alpha(\delta)$. -/
theorem shift_im_eq_zero_iff (δ α : ℝ) :
    (∀ x : ℝ, (ptMathieuPotential δ ((x : ℂ) + Complex.I * (α : ℂ))).im = 0) ↔
      |δ| < 1 ∧ α = shiftParam δ := by
  constructor
  · intro h
    have hpi :
        (ptMathieuPotential δ (((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (α : ℂ))).im = 0 :=
      h (Real.pi / 4)
    rw [ptMathieuPotential_add_I_mul] at hpi
    have h2pi4 : (2 * (Real.pi / 4) : ℝ) = Real.pi / 2 := by ring
    rw [h2pi4, Real.sin_pi_div_two, one_mul] at hpi
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] at hpi
    have hcosh_pos : 0 < Real.cosh (2 * α) := Real.cosh_pos (2 * α)
    have htanh : Real.tanh (2 * α) = δ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff hcosh_pos.ne']
      linarith
    have hδ : |δ| < 1 := by
      rw [← htanh]
      exact Real.abs_tanh_lt_one (2 * α)
    refine ⟨hδ, ?_⟩
    rw [shiftParam_apply, ← htanh, Real.artanh_tanh]
    ring
  · rintro ⟨hδ, rfl⟩ x
    exact ptMathieuPotential_shiftParam_im_eq_zero hδ x

/-- Existence of an imaginary-nullifying line shift $z = x + i\alpha$ characterizes $|\delta| < 1$.
-/
theorem exists_shift_im_eq_zero_iff (δ : ℝ) :
    (∃ α : ℝ, ∀ x : ℝ, (ptMathieuPotential δ ((x : ℂ) + Complex.I * (α : ℂ))).im = 0) ↔
      |δ| < 1 := by
  rw [exists_congr (shift_im_eq_zero_iff δ)]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨shiftParam δ, h, rfl⟩⟩

/-- Relation between the cosineoidal and sine-squared Hermitian potentials:
$\sqrt{1-\delta^2}\cos(2x) = \sqrt{1-\delta^2} - 2 \mathcal{V}(x, \delta)$. -/
theorem deformedCosPotential_eq_hermitian (δ x : ℝ) :
    deformedCosPotential δ x = Real.sqrt (1 - δ ^ 2) - 2 * deformedHermitianPotential δ x := by
  rw [deformedCosPotential_apply, deformedHermitianPotential_apply, Real.cos_two_mul_eq_one_sub]
  ring

private theorem deriv_shift_real_eq {ψ : ℂ → ℂ} {x α : ℝ}
    (hψ : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (α : ℂ)))
    (hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (α : ℂ))) :
    deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (α : ℂ)))) x =
      deriv (deriv ψ) ((x : ℂ) + Complex.I * (α : ℂ)) := by
  set c : ℂ := Complex.I * (α : ℂ)
  have heq :
      deriv (fun y : ℝ ↦ ψ ((y : ℂ) + c)) =ᶠ[𝓝 x] fun y : ℝ ↦ deriv ψ ((y : ℂ) + c) := by
    filter_upwards [hψ] with y hy
    exact ((hy.hasDerivAt.comp_add_const (y : ℂ) c).comp_ofReal).deriv
  have hderiv :
      HasDerivAt (fun y : ℝ ↦ deriv ψ ((y : ℂ) + c)) (deriv (deriv ψ) ((x : ℂ) + c)) x :=
    (hψ'.hasDerivAt.comp_add_const (x : ℂ) c).comp_ofReal
  exact (hderiv.congr_of_eventuallyEq heq).deriv

/-- Exact operator identity relating the deformed $\mathcal{PT}$-symmetric Mathieu operator along
the contour $z = x + i\alpha(\delta)$ to the Hermitian shifted Mathieu operator with
$Q = q\sqrt{1 - \delta^2}$. -/
theorem deformedMathieuOperator_shift_eq {q δ x : ℝ} (hδ : |δ| < 1) {ψ : ℂ → ℂ}
    (hψ : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)))
    (hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParam δ : ℂ))) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
      hermitianShiftedMathieuOp (q * Real.sqrt (1 - δ ^ 2))
          (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ))) x +
        2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ) *
          ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
  rw [deformedMathieuOperator_def, hermitianShiftedMathieuOp_def,
    deriv_shift_real_eq hψ hψ', ptMathieuPotential_shiftParam hδ x,
    deformedCosPotential_eq_hermitian, deformedHermitianPotential_apply]
  push_cast; ring

/-- Equivalence of the $\mathcal{PT}$-deformed Mathieu eigenvalue equation on
$z = x + i\alpha(\delta)$ with the Hermitian shifted Mathieu eigenvalue equation on
$x \in \mathbb{R}$. -/
theorem deformedMathieuOperator_shift_iff {q δ a x : ℝ} (hδ : |δ| < 1) {ψ : ℂ → ℂ}
    (hψ : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)))
    (hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParam δ : ℂ))) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ↔
      hermitianShiftedMathieuOp (q * Real.sqrt (1 - δ ^ 2))
          (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ))) x =
        ((a : ℂ) - 2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ)) *
          ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
  rw [deformedMathieuOperator_shift_eq hδ hψ hψ']
  constructor <;> intro h <;> linear_combination h

/-- Holomorphic-domain version of `deformedMathieuOperator_shift_iff` requiring only
complex differentiability on an open neighborhood $U \subseteq \mathbb{C}$ of
$x + i\alpha(\delta)$. -/
theorem deformedMathieuOperator_shift_iff_of_differentiableOn {q δ a x : ℝ} (hδ : |δ| < 1)
    {ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hz : (x : ℂ) + Complex.I * (shiftParam δ : ℂ) ∈ U) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ↔
      hermitianShiftedMathieuOp (q * Real.sqrt (1 - δ ^ 2))
          (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ))) x =
        ((a : ℂ) - 2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ)) *
          ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
  have hcont : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I * (shiftParam δ : ℂ) :=
    Complex.continuous_ofReal.add continuous_const
  have hnhd :
      ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
    have hpre : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) + Complex.I * (shiftParam δ : ℂ) ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with y hy
    exact hψ.differentiableAt (hU.mem_nhds hy)
  have hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) :=
    (hψ.deriv hU).differentiableAt (hU.mem_nhds hz)
  exact deformedMathieuOperator_shift_iff hδ hnhd hψ'

/-- Equivalence of the $\mathcal{PT}$-deformed Mathieu eigenvalue equation on
$z = x + i\alpha(\delta)$ with the v2 Eq. (`eq:Hermitian`) sign convention
$[\frac{d^2}{dx^2} + 4Q\sin^2(x)]\varphi(x) = (2Q - a)\varphi(x)$ where $Q = q\sqrt{1-\delta^2}$. -/
theorem deformedMathieuOperator_shift_iff_v2 {q δ a x : ℝ} (hδ : |δ| < 1) {ψ : ℂ → ℂ}
    (hψ : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)))
    (hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParam δ : ℂ))) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ↔
      deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)))) x +
          4 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ) * ((Real.sin x ^ 2 : ℝ) : ℂ) *
            ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ) - (a : ℂ)) *
          ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
  rw [deformedMathieuOperator_shift_iff hδ hψ hψ', hermitianShiftedMathieuOp_def]
  constructor <;> intro h <;> linear_combination -h

/-- Holomorphic-domain version of `deformedMathieuOperator_shift_iff_v2` on an open neighborhood
$U \subseteq \mathbb{C}$ of $x + i\alpha(\delta)$. -/
theorem deformedMathieuOperator_shift_iff_of_differentiableOn_v2 {q δ a x : ℝ} (hδ : |δ| < 1)
    {ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hz : (x : ℂ) + Complex.I * (shiftParam δ : ℂ) ∈ U) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ↔
      deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ)))) x +
          4 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ) * ((Real.sin x ^ 2 : ℝ) : ℂ) *
            ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ) - (a : ℂ)) *
          ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) := by
  rw [deformedMathieuOperator_shift_iff_of_differentiableOn hδ hU hψ hz,
    hermitianShiftedMathieuOp_def]
  constructor <;> intro h <;> linear_combination -h

/-- For every $|\delta| < 1$ and $q, a \in \mathbb{R}$, the shifted canonical even Mathieu function
$\psi(z) = \mathcal{M}c(a, q\sqrt{1-\delta^2}, z - i\alpha(\delta))$ satisfies the
$\mathcal{PT}$-deformed Mathieu eigenvalue equation along the shifted line $z = x + i\alpha(\delta)$
with $\psi(i\alpha(\delta)) = 1 \ne 0$. -/
theorem deformedMathieuOperator_shift_mathieuEven {q a δ : ℝ} (hδ : |δ| < 1) (x : ℝ) :
    let ψ : ℂ → ℂ := fun z ↦
      Complex.mathieuEven (a : ℂ) ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ)
        (z - Complex.I * (shiftParam δ : ℂ))
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ∧
      ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) = 1 ∧
      ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) ≠ 0 := by
  intro ψ
  set c : ℂ := Complex.I * (shiftParam δ : ℂ)
  set Q : ℝ := q * Real.sqrt (1 - δ ^ 2)
  set φ : ℂ → ℂ := Complex.mathieuEven (a : ℂ) (Q : ℂ)
  have hψ_def : ψ = fun z ↦ φ (z - c) := rfl
  have hd1 : deriv ψ = fun w ↦ deriv φ (w - c) := by
    ext w
    rw [hψ_def, deriv_comp_sub_const]
  have hd2 : deriv (deriv ψ) ((x : ℂ) + c) = deriv (deriv φ) (x : ℂ) := by
    rw [hd1, deriv_comp_sub_const, add_sub_cancel_right]
  have hval : ψ ((x : ℂ) + c) = φ (x : ℂ) := by
    rw [hψ_def]
    simp
  have hval0 : ψ (((0 : ℝ) : ℂ) + c) = 1 := by
    rw [hψ_def]
    simp [φ, Complex.mathieuEven_zero]
  refine ⟨?_, hval0, ?_⟩
  · rw [deformedMathieuOperator_def, hd2, hval, ptMathieuPotential_shiftParam hδ x,
      deformedCosPotential_apply]
    have heig := mathieuOperator_mathieuEven Q a (x : ℂ)
    rw [mathieuOperator_def] at heig
    have hpot :
        2 * (q : ℂ) * ((Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x) : ℝ) : ℂ) =
          2 * (Q : ℂ) * Complex.cos (2 * (x : ℂ)) := by
      have hcos : ((Real.cos (2 * x) : ℝ) : ℂ) = Complex.cos (2 * (x : ℂ)) := by norm_cast
      rw [Complex.ofReal_mul, hcos]
      dsimp [Q]
      push_cast
      ring
    rw [hpot]
    exact heig
  · rw [hval0]
    exact one_ne_zero

/-- For every $|\delta| < 1$ and $q, a \in \mathbb{R}$, the shifted canonical odd Mathieu function
$\psi(z) = \mathcal{M}s(a, q\sqrt{1-\delta^2}, z - i\alpha(\delta))$ satisfies the
$\mathcal{PT}$-deformed Mathieu eigenvalue equation along the shifted line $z = x + i\alpha(\delta)$
with $\psi(i\alpha(\delta)) = 0$ and $\psi'(i\alpha(\delta)) = 1$. -/
theorem deformedMathieuOperator_shift_mathieuOdd {q a δ : ℝ} (hδ : |δ| < 1) (x : ℝ) :
    let ψ : ℂ → ℂ := fun z ↦
      Complex.mathieuOdd (a : ℂ) ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ)
        (z - Complex.I * (shiftParam δ : ℂ))
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParam δ : ℂ)) ∧
      ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) = 0 ∧
      deriv ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) = 1 := by
  intro ψ
  set c : ℂ := Complex.I * (shiftParam δ : ℂ)
  set Q : ℝ := q * Real.sqrt (1 - δ ^ 2)
  set φ : ℂ → ℂ := Complex.mathieuOdd (a : ℂ) (Q : ℂ)
  have hψ_def : ψ = fun z ↦ φ (z - c) := rfl
  have hd1 : deriv ψ = fun w ↦ deriv φ (w - c) := by
    ext w
    rw [hψ_def, deriv_comp_sub_const]
  have hd2 : deriv (deriv ψ) ((x : ℂ) + c) = deriv (deriv φ) (x : ℂ) := by
    rw [hd1, deriv_comp_sub_const, add_sub_cancel_right]
  have hval : ψ ((x : ℂ) + c) = φ (x : ℂ) := by
    rw [hψ_def]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [deformedMathieuOperator_def, hd2, hval, ptMathieuPotential_shiftParam hδ x,
      deformedCosPotential_apply]
    have heig := mathieuOperator_mathieuOdd Q a (x : ℂ)
    rw [mathieuOperator_def] at heig
    have hpot :
        2 * (q : ℂ) * ((Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x) : ℝ) : ℂ) =
          2 * (Q : ℂ) * Complex.cos (2 * (x : ℂ)) := by
      have hcos : ((Real.cos (2 * x) : ℝ) : ℂ) = Complex.cos (2 * (x : ℂ)) := by norm_cast
      rw [Complex.ofReal_mul, hcos]
      dsimp [Q]
      push_cast
      ring
    rw [hpot]
    exact heig
  · rw [hψ_def]
    simp [φ, Complex.mathieuOdd_zero]
  · rw [hd1]
    simp [φ, Complex.deriv_mathieuOdd_zero]

/-- Non-degenerate witness instantiating `deformedMathieuOperator_shift_iff_of_differentiableOn` on
$\psi(z) = \mathrm{e}^{iz}$, $U = \mathbb{C}$, $q = 1$, $\delta = 1/2$, $a = 1$ at $x = 0$. -/
theorem deformedMathieuOperator_shift_witness :
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
    let U : Set ℂ := Set.univ
    let q : ℝ := 1
    let δ : ℝ := 1 / 2
    let a : ℝ := 1
    IsOpen U ∧
      DifferentiableOn ℂ ψ U ∧
      |δ| < 1 ∧
      ((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ) ∈ U ∧
      (deformedMathieuOperator q δ ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) =
          (a : ℂ) * ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ)) ↔
        hermitianShiftedMathieuOp (q * Real.sqrt (1 - δ ^ 2))
            (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParam δ : ℂ))) 0 =
          ((a : ℂ) - 2 * ((q * Real.sqrt (1 - δ ^ 2) : ℝ) : ℂ)) *
            ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ))) := by
  intro ψ U q δ a
  have hU : IsOpen U := isOpen_univ
  have hψ : DifferentiableOn ℂ ψ U :=
    (differentiable_id.const_mul Complex.I).cexp.differentiableOn
  have hδ : |δ| < 1 := by dsimp [δ]; norm_num
  have hz : ((0 : ℝ) : ℂ) + Complex.I * (shiftParam δ : ℂ) ∈ U := Set.mem_univ _
  exact ⟨hU, hψ, hδ, hz, deformedMathieuOperator_shift_iff_of_differentiableOn hδ hU hψ hz⟩

/-! ### Section 3: Real-Nullifying Shift for $|\delta| > 1$ -/

private theorem inv_mem_Ioo_of_one_lt_abs {δ : ℝ} (hδ : 1 < |δ|) : δ⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hδ)

private theorem ne_zero_of_one_lt_abs {δ : ℝ} (hδ : 1 < |δ|) : δ ≠ 0 := by
  intro h0
  rw [h0, abs_zero] at hδ
  linarith

private theorem sq_sub_one_pos_of_one_lt_abs {δ : ℝ} (hδ : 1 < |δ|) : 0 < δ ^ 2 - 1 := by
  have : 1 < δ ^ 2 := by nlinarith [sq_abs δ]
  linarith

/-- Evaluation $\cosh(2\alpha_{\mathrm{Im}}(\delta)) = |\delta| / \sqrt{\delta^2 - 1}$
for $|\delta| > 1$. -/
theorem cosh_two_mul_shiftParamIm {δ : ℝ} (hδ : 1 < |δ|) :
    Real.cosh (2 * shiftParamIm δ) = |δ| / Real.sqrt (δ ^ 2 - 1) := by
  rw [shiftParamIm_apply, mul_div_cancel₀ _ (by norm_num),
    Real.cosh_artanh (inv_mem_Ioo_of_one_lt_abs hδ)]
  have hδne := ne_zero_of_one_lt_abs hδ
  have hd2 := sq_sub_one_pos_of_one_lt_abs hδ
  have hsub : 1 - (δ⁻¹) ^ 2 = (δ ^ 2 - 1) / δ ^ 2 := by field_simp [hδne]
  rw [hsub, Real.sqrt_div (le_of_lt hd2), Real.sqrt_sq_eq_abs, one_div_div]

/-- Evaluation $\sinh(2\alpha_{\mathrm{Im}}(\delta)) = \mathrm{sgn}(\delta) / \sqrt{\delta^2 - 1}$
for $|\delta| > 1$. -/
theorem sinh_two_mul_shiftParamIm {δ : ℝ} (hδ : 1 < |δ|) :
    Real.sinh (2 * shiftParamIm δ) = (if 0 < δ then (1 : ℝ) else -1) / Real.sqrt (δ ^ 2 - 1) := by
  rw [shiftParamIm_apply, mul_div_cancel₀ _ (by norm_num),
    Real.sinh_artanh (inv_mem_Ioo_of_one_lt_abs hδ)]
  have hδne := ne_zero_of_one_lt_abs hδ
  have hd2 := sq_sub_one_pos_of_one_lt_abs hδ
  have hsub : 1 - (δ⁻¹) ^ 2 = (δ ^ 2 - 1) / δ ^ 2 := by field_simp [hδne]
  rw [hsub, Real.sqrt_div (le_of_lt hd2), Real.sqrt_sq_eq_abs]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp [ne_of_gt hpos]
  · have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδne
    rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]

/-- Evaluation $\tanh(2\alpha_{\mathrm{Im}}(\delta)) = \delta^{-1}$ for $|\delta| > 1$. -/
theorem tanh_two_mul_shiftParamIm {δ : ℝ} (hδ : 1 < |δ|) :
    Real.tanh (2 * shiftParamIm δ) = δ⁻¹ := by
  rw [shiftParamIm_apply, mul_div_cancel₀ _ (by norm_num)]
  exact Real.tanh_artanh (inv_mem_Ioo_of_one_lt_abs hδ)

/-- Along $z = x + i\alpha_{\mathrm{Im}}(\delta)$ with $|\delta| > 1$, the potential reduces to
$\pm i \sin(2x)\sqrt{\delta^2 - 1}$ (matching `deformedImPotential` for $\delta > 1$). -/
theorem ptMathieuPotential_shiftParamIm {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    ptMathieuPotential δ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
      (if 0 < δ then (1 : ℂ) else -1) * deformedImPotential δ x := by
  rw [ptMathieuPotential_add_I_mul, cosh_two_mul_shiftParamIm hδ, sinh_two_mul_shiftParamIm hδ,
    deformedImPotential_apply]
  have hd2 := sq_sub_one_pos_of_one_lt_abs hδ
  have hsqrt_ne : Real.sqrt (δ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd2)
  have hδne := ne_zero_of_one_lt_abs hδ
  split_ifs with hpos
  · rw [abs_of_pos hpos]
    have hre : δ / Real.sqrt (δ ^ 2 - 1) - δ * (1 / Real.sqrt (δ ^ 2 - 1)) = 0 := by ring
    have him :
        -(1 / Real.sqrt (δ ^ 2 - 1)) + δ * (δ / Real.sqrt (δ ^ 2 - 1)) =
          Real.sqrt (δ ^ 2 - 1) := by
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt (le_of_lt hd2)]; ring
    rw [hre, him]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδne
    rw [abs_of_neg hneg]
    have hre : -δ / Real.sqrt (δ ^ 2 - 1) - δ * (-1 / Real.sqrt (δ ^ 2 - 1)) = 0 := by ring
    have him :
        -(-1 / Real.sqrt (δ ^ 2 - 1)) + δ * (-δ / Real.sqrt (δ ^ 2 - 1)) =
          -Real.sqrt (δ ^ 2 - 1) := by
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt (le_of_lt hd2)]; ring
    rw [hre, him]
    simp; ring

/-- The real part of $V(x + i\alpha_{\mathrm{Im}}(\delta), \delta)$ vanishes for
$|\delta| > 1$. -/
theorem ptMathieuPotential_shiftParamIm_re_eq_zero {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    (ptMathieuPotential δ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ))).re = 0 := by
  rw [ptMathieuPotential_shiftParamIm hδ x, deformedImPotential_apply]
  split_ifs <;>
    · simp only [one_mul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring

/-- Characterization of real-part cancellation along $z = x + i\alpha$:
$\mathrm{Re}\,V(x + i\alpha, \delta) = 0$ for all $x \in \mathbb{R}$ iff $|\delta| > 1$ and
$\alpha = \alpha_{\mathrm{Im}}(\delta)$. -/
theorem shift_re_eq_zero_iff (δ α : ℝ) :
    (∀ x : ℝ, (ptMathieuPotential δ ((x : ℂ) + Complex.I * (α : ℂ))).re = 0) ↔
      1 < |δ| ∧ α = shiftParamIm δ := by
  constructor
  · intro h
    have h0 : (ptMathieuPotential δ (((0 : ℝ) : ℂ) + Complex.I * (α : ℂ))).re = 0 := h 0
    rw [ptMathieuPotential_add_I_mul] at h0
    simp only [mul_zero, Real.cos_zero, one_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_self,
      add_zero] at h0
    have hcosh_pos : 0 < Real.cosh (2 * α) := Real.cosh_pos (2 * α)
    have hδ_ne : δ ≠ 0 := by
      intro h0'
      rw [h0', zero_mul, sub_zero] at h0
      linarith
    have htanh : Real.tanh (2 * α) = δ⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff hcosh_pos.ne']
      apply mul_left_cancel₀ hδ_ne
      calc
        δ * Real.sinh (2 * α) = Real.cosh (2 * α) := by linarith
        _ = δ * (δ⁻¹ * Real.cosh (2 * α)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]
    have hinv_lt : |δ⁻¹| < 1 := by
      rw [← htanh]
      exact Real.abs_tanh_lt_one (2 * α)
    have hδ : 1 < |δ| := by
      rw [abs_inv] at hinv_lt
      exact (inv_lt_one₀ (abs_pos.mpr hδ_ne)).mp hinv_lt
    refine ⟨hδ, ?_⟩
    rw [shiftParamIm_apply, ← htanh, Real.artanh_tanh]
    ring
  · rintro ⟨hδ, rfl⟩ x
    exact ptMathieuPotential_shiftParamIm_re_eq_zero hδ x

/-- Existence of a real-nullifying line shift $z = x + i\alpha$ characterizes $|\delta| > 1$. -/
theorem exists_shift_re_eq_zero_iff (δ : ℝ) :
    (∃ α : ℝ, ∀ x : ℝ, (ptMathieuPotential δ ((x : ℂ) + Complex.I * (α : ℂ))).re = 0) ↔
      1 < |δ| := by
  rw [exists_congr (shift_re_eq_zero_iff δ)]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨shiftParamIm δ, h, rfl⟩⟩

/-- For $\delta > 1$, $V(x + i\alpha_{\mathrm{Im}}(\delta), \delta)$ equals
`deformedImPotential`. -/
theorem ptMathieuPotential_shiftParamIm_of_one_lt {δ : ℝ} (hδ : 1 < δ) (x : ℝ) :
    ptMathieuPotential δ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
      deformedImPotential δ x := by
  have habs : 1 < |δ| := lt_of_lt_of_le hδ (le_abs_self δ)
  have hpos : 0 < δ := lt_trans zero_lt_one hδ
  rw [ptMathieuPotential_shiftParamIm habs x, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
    one_mul]

/-- Counterexample at $\delta = -2$, $x = \pi/4$ showing that for $\delta < -1$ the shifted
potential $V(x + i\alpha_{\mathrm{Im}}(\delta), \delta)$ equals $-i\sin(2x)\sqrt{\delta^2 - 1}$
and therefore disagrees with the printed $+i\sin(2x)\sqrt{\delta^2 - 1}$. -/
theorem ptMathieuPotential_shiftParamIm_neg_two_ne :
    ptMathieuPotential (-2) (((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (shiftParamIm (-2) : ℂ)) ≠
      deformedImPotential (-2) (Real.pi / 4) := by
  rw [ptMathieuPotential_shiftParamIm (by norm_num : (1 : ℝ) < |(-2 : ℝ)|) (Real.pi / 4)]
  simp only [show ¬((0 : ℝ) < -2) by norm_num, ↓reduceIte, neg_one_mul]
  intro h
  have him := congrArg Complex.im h
  rw [deformedImPotential_apply, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two] at him
  simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im] at him
  have hsqrt : 0 < Real.sqrt ((-2 : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Counterexample to the literal equation $2\alpha(\delta) = \arctan(i/\delta)$ for
$\alpha \in \mathbb{R}$: $\tan(2\alpha)$ is real, whereas $i/\delta$ has nonzero imaginary part
for $\delta \neq 0$. -/
theorem complex_tan_ofReal_ne_I_div {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ) :
    Complex.tan (2 * (α : ℂ)) ≠ Complex.I / (δ : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  have hreal : Complex.tan (2 * (α : ℂ)) = (Real.tan (2 * α) : ℂ) := by
    have h2 : (2 * (α : ℂ)) = ((2 * α : ℝ) : ℂ) := by norm_cast
    rw [h2]; norm_cast
  rw [hreal, Complex.ofReal_im] at him
  have hdiv_im : (Complex.I / (δ : ℂ)).im = δ⁻¹ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]; simp
  rw [hdiv_im] at him
  exact hδ (inv_eq_zero.mp him.symm)

/-- Repaired complex tangent relation $\tan(2i\alpha_{\mathrm{Im}}(\delta)) = i/\delta$ for
$|\delta| > 1$. -/
theorem complex_tan_two_mul_I_shiftParamIm {δ : ℝ} (hδ : 1 < |δ|) :
    Complex.tan (2 * Complex.I * (shiftParamIm δ : ℂ)) = Complex.I / (δ : ℂ) := by
  have harg :
      2 * Complex.I * (shiftParamIm δ : ℂ) = ((2 * shiftParamIm δ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.tan_mul_I]
  have htanh :
      Complex.tanh ((2 * shiftParamIm δ : ℝ) : ℂ) = (Real.tanh (2 * shiftParamIm δ) : ℂ) := by
    norm_cast
  rw [htanh, tanh_two_mul_shiftParamIm hδ]
  simp [div_eq_mul_inv, mul_comm]

/-- Trigonometric $\pi/2$ phase shift $\sin(2x + \pi/2) = \cos(2x)$. -/
theorem sin_two_mul_add_pi_div_two (x : ℝ) :
    Real.sin (2 * x + Real.pi / 2) = Real.cos (2 * x) :=
  Real.sin_add_pi_div_two (2 * x)

/-- Moving $i$ into the square root for $|\delta| > 1$ squares to $1 - \delta^2$:
$(\mathcal{V}_{\mathrm{Im}}(x, \delta))^2 = \sin^2(2x)(1 - \delta^2)$. -/
theorem deformedImPotential_sq {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    deformedImPotential δ x ^ 2 = ((Real.sin (2 * x) ^ 2 * (1 - δ ^ 2) : ℝ) : ℂ) := by
  rw [deformedImPotential_apply, mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Real.sq_sqrt (sq_sub_one_pos_of_one_lt_abs hδ).le]
  push_cast; ring

/-- Phase-shifted $|\delta| > 1$ imaginary potential squared matches the $\cos(2x)$ factor of
the $|\delta| < 1$ potential:
$(\mathcal{V}_{\mathrm{Im}}(x + \pi/4, \delta))^2 = \cos^2(2x)(1 - \delta^2)$. -/
theorem deformedImPotential_add_pi_div_four_sq {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    deformedImPotential δ (x + Real.pi / 4) ^ 2 =
      ((Real.cos (2 * x) ^ 2 * (1 - δ ^ 2) : ℝ) : ℂ) := by
  rw [deformedImPotential_sq hδ,
    show 2 * (x + Real.pi / 4) = 2 * x + Real.pi / 2 by ring, sin_two_mul_add_pi_div_two]

/-- Complex square-root representation $\mathcal{V}_{\mathrm{Im}}(x, \delta) =
\sin(2x)\sqrt{1 - \delta^2}$ for $|\delta| > 1$ using the principal complex square root. -/
theorem deformedImPotential_eq_complex_sqrt {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    deformedImPotential δ x = (Real.sin (2 * x) : ℂ) * Complex.sqrt ((1 - δ ^ 2 : ℝ) : ℂ) := by
  have hd2 : 0 < δ ^ 2 - 1 := sq_sub_one_pos_of_one_lt_abs hδ
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : 1 - δ ^ 2 < 0),
    neg_sub, Complex.ofReal_re, Complex.ofReal_im, le_refl, ↓reduceIte, one_mul]
  rw [show ((δ ^ 2 - 1 + (1 - δ ^ 2)) / 2 : ℝ) = 0 by ring, Real.sqrt_zero,
    show ((δ ^ 2 - 1 - (1 - δ ^ 2)) / 2 : ℝ) = δ ^ 2 - 1 by ring,
    deformedImPotential_apply]
  push_cast
  ring

/-- Phase-shifted complex square-root representation
$\mathcal{V}_{\mathrm{Im}}(x + \pi/4, \delta) = \cos(2x)\sqrt{1 - \delta^2}$ for $|\delta| > 1$.
-/
theorem deformedImPotential_add_pi_div_four_eq {δ : ℝ} (hδ : 1 < |δ|) (x : ℝ) :
    deformedImPotential δ (x + Real.pi / 4) =
      (Real.cos (2 * x) : ℂ) * Complex.sqrt ((1 - δ ^ 2 : ℝ) : ℂ) := by
  rw [deformedImPotential_eq_complex_sqrt hδ,
    show 2 * (x + Real.pi / 4) = 2 * x + Real.pi / 2 by ring, sin_two_mul_add_pi_div_two]

/-- Operator reduction along $z = x + i\alpha_{\mathrm{Im}}(\delta)$ for $|\delta| > 1$. -/
theorem deformedMathieuOperator_shiftIm_eq {q δ x : ℝ} (hδ : 1 < |δ|) {ψ : ℂ → ℂ}
    (hψ : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParamIm δ : ℂ)))
    (hψ' : DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ))) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
      -deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParamIm δ : ℂ)))) x +
        2 * (q : ℂ) * ((if 0 < δ then (1 : ℂ) else -1) * deformedImPotential δ x) *
          ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) := by
  rw [deformedMathieuOperator_def, deriv_shift_real_eq hψ hψ', ptMathieuPotential_shiftParamIm hδ x]

/-- Holomorphic-domain equivalence for the $|\delta| > 1$ shifted Mathieu eigenvalue equation on an
open neighborhood $U \subseteq \mathbb{C}$ of $x + i\alpha_{\mathrm{Im}}(\delta)$. -/
theorem deformedMathieuOperator_shiftIm_iff_of_differentiableOn {q δ a x : ℝ} (hδ : 1 < |δ|)
    {ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hz : (x : ℂ) + Complex.I * (shiftParamIm δ : ℂ) ∈ U) :
    deformedMathieuOperator q δ ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) ↔
      -deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParamIm δ : ℂ)))) x +
          2 * (q : ℂ) * ((if 0 < δ then (1 : ℂ) else -1) * deformedImPotential δ x) *
            ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
        (a : ℂ) * ψ ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) := by
  have hcont : Continuous fun y : ℝ ↦ (y : ℂ) + Complex.I * (shiftParamIm δ : ℂ) :=
    Complex.continuous_ofReal.add continuous_const
  have hnhd :
      ∀ᶠ y : ℝ in 𝓝 x,
        DifferentiableAt ℂ ψ ((y : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) := by
    have hpre : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) + Complex.I * (shiftParamIm δ : ℂ) ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with y hy
    exact hψ.differentiableAt (hU.mem_nhds hy)
  have hψ' :
      DifferentiableAt ℂ (deriv ψ) ((x : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) :=
    (hψ.deriv hU).differentiableAt (hU.mem_nhds hz)
  rw [deformedMathieuOperator_shiftIm_eq hδ hnhd hψ']

/-- Non-degenerate witness instantiating
`deformedMathieuOperator_shiftIm_iff_of_differentiableOn` on
$\psi(z) = \mathrm{e}^{iz}$, $U = \mathbb{C}$, $q = 1$, $\delta = 2$, $a = 1$ at $x = 0$. -/
theorem deformedMathieuOperator_shiftIm_witness :
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
    let U : Set ℂ := Set.univ
    let q : ℝ := 1
    let δ : ℝ := 2
    let a : ℝ := 1
    IsOpen U ∧
      DifferentiableOn ℂ ψ U ∧
      1 < |δ| ∧
      ((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ) ∈ U ∧
      (deformedMathieuOperator q δ ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
          (a : ℂ) * ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) ↔
        -deriv (deriv (fun y : ℝ ↦ ψ ((y : ℂ) + Complex.I * (shiftParamIm δ : ℂ)))) 0 +
            2 * (q : ℂ) * ((if 0 < δ then (1 : ℂ) else -1) * deformedImPotential δ 0) *
              ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ)) =
          (a : ℂ) * ψ (((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ))) := by
  intro ψ U q δ a
  have hU : IsOpen U := isOpen_univ
  have hψ : DifferentiableOn ℂ ψ U :=
    (differentiable_id.const_mul Complex.I).cexp.differentiableOn
  have hδ : 1 < |δ| := by dsimp [δ]; norm_num
  have hz : ((0 : ℝ) : ℂ) + Complex.I * (shiftParamIm δ : ℂ) ∈ U := Set.mem_univ _
  exact ⟨hU, hψ, hδ, hz, deformedMathieuOperator_shiftIm_iff_of_differentiableOn hδ hU hψ hz⟩

/-! ### Appendix A: Working at the Original Axis -/

/-- For every $\epsilon \in \mathbb{R}$, $\delta(\epsilon) = -\tanh(\epsilon)$ satisfies
$|\delta(\epsilon)| < 1$. -/
theorem deltaFromEpsilon_abs_lt_one (ε : ℝ) : |deltaFromEpsilon ε| < 1 := by
  rw [deltaFromEpsilon_apply, abs_neg]
  exact Real.abs_tanh_lt_one ε

private theorem cos_I_mul_ofReal_eq_cosh (ε : ℝ) :
    Complex.cos (Complex.I * (ε : ℂ)) = (Real.cosh ε : ℂ) := by
  rw [mul_comm, Complex.cos_mul_I]; norm_cast

private theorem cos_I_mul_ofReal_ne_zero (ε : ℝ) : Complex.cos (Complex.I * (ε : ℂ)) ≠ 0 := by
  rw [cos_I_mul_ofReal_eq_cosh]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.cosh_pos ε))

/-- Original-axis trigonometric identity
$\cos(i\epsilon) V(z, -\tanh(\epsilon)) = \cos(2z + i\epsilon)$. -/
theorem cos_I_mul_mul_ptMathieuPotential (ε : ℝ) (z : ℂ) :
    Complex.cos (Complex.I * (ε : ℂ)) * ptMathieuPotential (deltaFromEpsilon ε) z =
      Complex.cos (2 * z + Complex.I * (ε : ℂ)) := by
  rw [ptMathieuPotential_apply, deltaFromEpsilon_apply, Complex.cos_add]
  have hcos : Complex.cos (Complex.I * (ε : ℂ)) = (Real.cosh ε : ℂ) := cos_I_mul_ofReal_eq_cosh ε
  have hsin : Complex.sin (Complex.I * (ε : ℂ)) = (Real.sinh ε : ℂ) * Complex.I := by
    rw [mul_comm, Complex.sin_mul_I]; norm_cast
  have htanh : Real.cosh ε * Real.tanh ε = Real.sinh ε := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_div_cancel₀ _ (ne_of_gt (Real.cosh_pos ε))
  have htanh_c : (Real.cosh ε : ℂ) * (Real.tanh ε : ℂ) = (Real.sinh ε : ℂ) := by
    exact_mod_cast htanh
  rw [hcos, hsin]
  calc
    (Real.cosh ε : ℂ) *
        (Complex.cos (2 * z) + Complex.I * ((-Real.tanh ε : ℝ) : ℂ) * Complex.sin (2 * z))
      = Complex.cos (2 * z) * (Real.cosh ε : ℂ) -
          Complex.sin (2 * z) * (((Real.cosh ε : ℂ) * (Real.tanh ε : ℂ)) * Complex.I) := by
        push_cast; ring
    _ = Complex.cos (2 * z) * (Real.cosh ε : ℂ) -
          Complex.sin (2 * z) * ((Real.sinh ε : ℂ) * Complex.I) := by
        rw [htanh_c]

/-- Equivalence $\delta \cos(i\epsilon) = -\sinh(\epsilon) \iff \delta = -\tanh(\epsilon)$. -/
theorem delta_mul_cos_I_eq_neg_sinh_iff (δ ε : ℝ) :
    (δ : ℂ) * Complex.cos (Complex.I * (ε : ℂ)) = -Complex.sinh (ε : ℂ) ↔
      δ = deltaFromEpsilon ε := by
  rw [cos_I_mul_ofReal_eq_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_inj, deltaFromEpsilon_apply,
    Real.tanh_eq_sinh_div_cosh, ← neg_div, eq_div_iff (Real.cosh_pos ε).ne']

/-- Equivalence $V(z, -\tanh(\epsilon)) = \cos(2z + i\epsilon) / \cos(i\epsilon)$ on
$\mathbb{C}$. -/
theorem ptMathieuPotential_deltaFromEpsilon (ε : ℝ) (z : ℂ) :
    ptMathieuPotential (deltaFromEpsilon ε) z = appendixPotential ε z := by
  rw [appendixPotential_apply]
  exact eq_div_of_mul_eq (cos_I_mul_ofReal_ne_zero ε) (by
    rw [mul_comm]; exact cos_I_mul_mul_ptMathieuPotential ε z)

/-- Repaired original-axis sine-squared identity:
$\mathcal{V}(z, -\tanh(\epsilon)) = \cos(i\epsilon)^{-1}
- 2\sin^2(z + i\epsilon/2)/\cos(i\epsilon)$. -/
theorem appendixPotential_eq_repaired (ε : ℝ) (z : ℂ) :
    appendixPotential ε z =
      (Complex.cos (Complex.I * (ε : ℂ)))⁻¹ - 2 * appendixInstantonPotentialRepaired ε z := by
  rw [appendixPotential_apply, appendixInstantonPotentialRepaired_def]
  have harg : 2 * z + Complex.I * (ε : ℂ) = 2 * (z + Complex.I * ((ε / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [harg, Complex.cos_two_mul_eq_one_sub]
  field_simp [cos_I_mul_ofReal_ne_zero ε]

/-- Value $\mathcal{V}(0, -\tanh(\epsilon)) = 1$. -/
theorem appendixPotential_at_zero (ε : ℝ) : appendixPotential ε 0 = 1 := by
  rw [appendixPotential_apply]
  simp [div_self (cos_I_mul_ofReal_ne_zero ε)]

/-- Counterexamples to the literal printed sine-squared formula `appendixInstantonPotentialLit`:
at $\epsilon = 1, z = 0$, neither `1 / cos(i) - appendixInstantonPotentialLit 1 0` equals
`appendixPotential 1 0` nor does `appendixInstantonPotentialLit 1 0` equal
`2 * appendixInstantonPotentialRepaired 1 0`. -/
theorem appendixInstantonPotentialLit_ne :
    appendixPotential 1 0 ≠ 1 / Complex.cos Complex.I - appendixInstantonPotentialLit 1 0 ∧
      appendixInstantonPotentialLit 1 0 ≠ 2 * appendixInstantonPotentialRepaired 1 0 := by
  have hcos1 : Complex.cos Complex.I = (Real.cosh 1 : ℂ) := by
    simpa using cos_I_mul_ofReal_eq_cosh 1
  have hsin1 : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
    simpa using Complex.sin_mul_I (x := (1 : ℂ))
  have hsin_half : Complex.sin (Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      (Real.sinh (1 / 2) : ℂ) * Complex.I := by
    rw [mul_comm]
    have h := Complex.sin_mul_I (x := ((1 / 2 : ℝ) : ℂ))
    norm_cast at h ⊢
  have hsqI : ∀ r : ℝ, ((r : ℂ) * Complex.I) ^ 2 = ((-r ^ 2 : ℝ) : ℂ) := fun r ↦ by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  constructor
  · intro h
    rw [appendixPotential_at_zero, appendixInstantonPotentialLit_def] at h
    simp only [zero_add, Complex.ofReal_one, mul_one] at h
    have hcosh2 : Real.cosh 2 = 1 + 2 * Real.sinh 1 ^ 2 := by
      have hadd : Real.cosh 2 = Real.cosh 1 * Real.cosh 1 + Real.sinh 1 * Real.sinh 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.cosh_add]
      have hsq : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
      linarith
    have hsub :
        1 / Complex.cos Complex.I - 2 * Complex.sin Complex.I ^ 2 / Complex.cos Complex.I =
          ((Real.cosh 2 / Real.cosh 1 : ℝ) : ℂ) := by
      rw [hcos1, hsin1, hsqI]
      have hnum : (1 : ℂ) - 2 * ((-Real.sinh 1 ^ 2 : ℝ) : ℂ) = (Real.cosh 2 : ℂ) := by
        rw [hcosh2]; push_cast; ring
      rw [Complex.ofReal_div, ← hnum]
      ring
    rw [hsub] at h
    have hre := congrArg Complex.re h
    simp only [Complex.one_re, Complex.ofReal_re] at hre
    have hcosh_lt : Real.cosh 1 < Real.cosh 2 :=
      Real.cosh_strictMonoOn (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) < 2)
    have hgt : 1 < Real.cosh 2 / Real.cosh 1 := (one_lt_div (Real.cosh_pos 1)).mpr hcosh_lt
    linarith
  · intro h
    rw [appendixInstantonPotentialLit_def, appendixInstantonPotentialRepaired_def] at h
    simp only [zero_add, Complex.ofReal_one, mul_one] at h
    rw [hcos1, hsin1, hsin_half, hsqI, hsqI] at h
    have hne : (Real.cosh 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.cosh_pos 1))
    have hmul := congrArg (fun z ↦ z * (Real.cosh 1 : ℂ)) h
    rw [div_mul_cancel₀ _ hne, mul_div_assoc', div_mul_cancel₀ _ hne] at hmul
    have hre := congrArg Complex.re hmul
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hsinh_lt : Real.sinh (1 / 2) < Real.sinh 1 := Real.sinh_strictMono (by norm_num)
    have hsinh_pos : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
    have hsq_lt : Real.sinh (1 / 2) ^ 2 < Real.sinh 1 ^ 2 := by nlinarith
    linarith

/-- Direct refutation of the literal printed potential `2 * sin(z + i*ε)^2 / cos(i*ε)`:
`appendixPotential 1 0 ≠ appendixInstantonPotentialLit 1 0`. -/
theorem appendixPotential_ne_appendixInstantonPotentialLit :
    appendixPotential 1 0 ≠ appendixInstantonPotentialLit 1 0 := by
  intro h
  rw [appendixPotential_at_zero, appendixInstantonPotentialLit_def] at h
  simp only [zero_add, Complex.ofReal_one, mul_one] at h
  have hcos1 : Complex.cos Complex.I = (Real.cosh 1 : ℂ) := by
    simpa using cos_I_mul_ofReal_eq_cosh 1
  have hsin1 : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
    simpa using Complex.sin_mul_I (x := (1 : ℂ))
  rw [hcos1, hsin1] at h
  have hre := congrArg Complex.re h
  have hsq : ((Real.sinh 1 : ℂ) * Complex.I) ^ 2 = ((-Real.sinh 1 ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hsq] at hre
  have hcast :
      2 * ((-Real.sinh 1 ^ 2 : ℝ) : ℂ) / (Real.cosh 1 : ℂ) =
        ((-2 * Real.sinh 1 ^ 2 / Real.cosh 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [Complex.one_re, hcast, Complex.ofReal_re] at hre
  have hle : -2 * Real.sinh 1 ^ 2 / Real.cosh 1 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.sinh 1)])
      (le_of_lt (Real.cosh_pos 1))
  linarith

/-- Repaired original-axis instanton satisfies the complex instanton ODE
$\dot{z}(t) = \sqrt{2 / \cosh(\epsilon)}\,\sin(z(t) + i\epsilon/2)$. -/
theorem hasDerivAt_appendixInstantonRepaired (ε t : ℝ) :
    HasDerivAt (fun s ↦ appendixInstantonRepaired ε s)
      ((Real.sqrt (2 / Real.cosh ε) : ℂ) *
        Complex.sin (appendixInstantonRepaired ε t + Complex.I * ((ε / 2 : ℝ) : ℂ))) t := by
  let ω : ℝ := Real.sqrt (2 * (Real.cosh ε)⁻¹)
  have hω : ω = Real.sqrt (2 / Real.cosh ε) := by simp [ω, div_eq_mul_inv]
  let f : ℝ → ℝ := fun s ↦ 2 * Real.arctan (Real.exp (s * ω))
  have hexp : HasDerivAt (fun s ↦ Real.exp (s * ω)) (Real.exp (t * ω) * ω) t := by
    simpa using ((hasDerivAt_id t).mul_const ω).exp
  have hf_real :
      HasDerivAt f (2 * (1 / (1 + Real.exp (t * ω) ^ 2) * (Real.exp (t * ω) * ω))) t :=
    hexp.arctan.const_mul 2
  have htrig :
      2 * (1 / (1 + Real.exp (t * ω) ^ 2) * (Real.exp (t * ω) * ω)) = ω * Real.sin (f t) := by
    have hf_sin : Real.sin (f t) =
        2 * Real.sin (Real.arctan (Real.exp (t * ω))) *
          Real.cos (Real.arctan (Real.exp (t * ω))) := by
      dsimp [f]; rw [Real.sin_two_mul]
    rw [hf_sin, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < 1 + Real.exp (t * ω) ^ 2 := by positivity
    field_simp [hpos.ne']
    rw [Real.sq_sqrt (le_of_lt hpos)]
  rw [htrig] at hf_real
  have hshift :
      HasDerivAt (fun s : ℝ ↦ -Complex.I * ((ε / 2 : ℝ) : ℂ) + ((f s : ℝ) : ℂ))
        ((ω * Real.sin (f t) : ℝ) : ℂ) t :=
    hf_real.ofReal_comp.const_add (-Complex.I * ((ε / 2 : ℝ) : ℂ))
  have hfun : (fun s : ℝ ↦ -Complex.I * ((ε / 2 : ℝ) : ℂ) + ((f s : ℝ) : ℂ)) =
      fun s ↦ appendixInstantonRepaired ε s := by
    ext s; rw [appendixInstantonRepaired_def]; dsimp [f, ω]; push_cast; rfl
  have hsin_c :
      Complex.sin (appendixInstantonRepaired ε t + Complex.I * ((ε / 2 : ℝ) : ℂ)) =
        (Real.sin (f t) : ℂ) := by
    rw [appendixInstantonRepaired_def]
    have harg :
        -Complex.I * ((ε / 2 : ℝ) : ℂ) +
            2 * (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ) +
          Complex.I * ((ε / 2 : ℝ) : ℂ) = ((f t : ℝ) : ℂ) := by
      dsimp [f, ω]; push_cast; ring
    rw [harg]; norm_cast
  rw [hfun] at hshift
  rw [hsin_c, ← hω]
  simpa [Complex.ofReal_mul] using hshift

/-- Squared ODE identity $(z'(t))^2 = 2\,\mathcal{V}_{\mathrm{inst}}(z(t), \epsilon)$ for the
repaired original-axis instanton. -/
theorem deriv_appendixInstantonRepaired_sq (ε t : ℝ) :
    deriv (appendixInstantonRepaired ε) t ^ 2 =
      2 * appendixInstantonPotentialRepaired ε (appendixInstantonRepaired ε t) := by
  rw [(hasDerivAt_appendixInstantonRepaired ε t).deriv, appendixInstantonPotentialRepaired_def]
  have hpos : 0 ≤ 2 / Real.cosh ε := div_nonneg zero_le_two (le_of_lt (Real.cosh_pos ε))
  have hsq : (Real.sqrt (2 / Real.cosh ε) : ℂ) ^ 2 = ((2 / Real.cosh ε : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hpos
  rw [mul_pow, hsq, cos_I_mul_ofReal_eq_cosh]
  push_cast; ring

/-- The real part of the repaired original-axis instanton equals `deformedInstanton (-tanh ε) t`
for every $\epsilon, t \in \mathbb{R}$. -/
theorem appendixInstantonRepaired_re_eq_deformedInstanton (ε t : ℝ) :
    (appendixInstantonRepaired ε t).re = deformedInstanton (deltaFromEpsilon ε) t := by
  rw [appendixInstantonRepaired_def, deformedInstanton_apply, deltaFromEpsilon_apply,
    instantonFreq_apply]
  have h1sub : 1 - (-Real.tanh ε) ^ 2 = (Real.cosh ε)⁻¹ ^ 2 := by
    rw [neg_sq, Real.tanh_eq_sinh_div_cosh]
    have hne : Real.cosh ε ≠ 0 := ne_of_gt (Real.cosh_pos ε)
    have hsq : Real.cosh ε ^ 2 - Real.sinh ε ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ε
    field_simp [hne]; linarith
  have hsqrt_inv : Real.sqrt ((Real.cosh ε)⁻¹ ^ 2) = (Real.cosh ε)⁻¹ :=
    Real.sqrt_sq (inv_nonneg.mpr (le_of_lt (Real.cosh_pos ε)))
  rw [h1sub, hsqrt_inv]
  set ω : ℝ := Real.sqrt (2 * (Real.cosh ε)⁻¹)
  have hre :
      (-Complex.I * ((ε / 2 : ℝ) : ℂ) + 2 * (Real.arctan (Real.exp (t * ω)) : ℂ)).re =
        2 * Real.arctan (Real.exp (t * ω)) := by simp
  rw [hre]
  have hneg : Real.exp (-t * ω) = (Real.exp (t * ω))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [hneg, Real.arccot_def, Real.arctan_inv_of_pos (Real.exp_pos (t * ω))]
  ring

/-- For every $\epsilon \in \mathbb{R}$ and $t \neq 0$, the literal printed formula
`appendixInstantonLit` disagrees with `deformedInstanton (deltaFromEpsilon ε) t` in its real
part. -/
theorem appendixInstantonLit_re_ne_deformedInstanton_of_ne_zero (ε : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (appendixInstantonLit ε t).re ≠ deformedInstanton (deltaFromEpsilon ε) t := by
  rw [← appendixInstantonRepaired_re_eq_deformedInstanton, appendixInstantonLit_def,
    appendixInstantonRepaired_def]
  have hre1 :
      (-Complex.I * (ε : ℂ) +
          2 * (Real.arctan (Real.exp (2 * t * Real.sqrt (Real.cosh ε)⁻¹)) : ℂ)).re =
        2 * Real.arctan (Real.exp (2 * t * Real.sqrt (Real.cosh ε)⁻¹)) := by simp
  have hre2 :
      (-Complex.I * ((ε / 2 : ℝ) : ℂ) +
          2 * (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ)).re =
        2 * Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) := by simp
  rw [hre1, hre2]
  have hpos : 0 < (Real.cosh ε)⁻¹ := inv_pos.mpr (Real.cosh_pos ε)
  have hlt_sqrt : Real.sqrt (2 * (Real.cosh ε)⁻¹) < 2 * Real.sqrt (Real.cosh ε)⁻¹ := by
    have h4 : 2 * Real.sqrt (Real.cosh ε)⁻¹ = Real.sqrt (4 * (Real.cosh ε)⁻¹) := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2, ← Real.sqrt_mul (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  intro heq
  have hlin : 2 * t * Real.sqrt (Real.cosh ε)⁻¹ = t * Real.sqrt (2 * (Real.cosh ε)⁻¹) :=
    Real.exp_injective (Real.arctan_inj.mp (by linarith))
  have hcancel : t * (2 * Real.sqrt (Real.cosh ε)⁻¹ - Real.sqrt (2 * (Real.cosh ε)⁻¹)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hcancel with ht0 | hdiff0
  · exact ht ht0
  · linarith

/-- Refutation of the literal printed curve comparison at $\epsilon = 1, t = 1$:
`(appendixInstantonLit 1 1).re ≠ deformedInstanton (deltaFromEpsilon 1) 1`. -/
theorem appendixInstantonLit_one_one_re_ne :
    (appendixInstantonLit 1 1).re ≠ deformedInstanton (deltaFromEpsilon 1) 1 :=
  appendixInstantonLit_re_ne_deformedInstanton_of_ne_zero 1 one_ne_zero

/-- As $t \to -\infty$, the repaired original-axis instanton approaches $-i\epsilon/2$. -/
theorem tendsto_appendixInstantonRepaired_atBot (ε : ℝ) :
    Tendsto (appendixInstantonRepaired ε) atBot (𝓝 (-Complex.I * ((ε / 2 : ℝ) : ℂ))) := by
  rw [appendixInstantonRepaired_def]
  have hω : 0 < Real.sqrt (2 * (Real.cosh ε)⁻¹) :=
    Real.sqrt_pos.mpr (by positivity [Real.cosh_pos ε])
  have harctan :
      Tendsto (fun t : ℝ ↦ Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))))
        atBot (𝓝 0) := by
    have h := (Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hω))
    simpa [Function.comp_def, Real.arctan_zero] using h
  have hc :
      Tendsto
        (fun t : ℝ ↦ (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ))
        atBot (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp harctan
  simpa using tendsto_const_nhds.add (hc.const_mul 2)

/-- As $t \to +\infty$, the repaired original-axis instanton approaches $-i\epsilon/2 + \pi$. -/
theorem tendsto_appendixInstantonRepaired_atTop (ε : ℝ) :
    Tendsto (appendixInstantonRepaired ε) atTop
      (𝓝 (-Complex.I * ((ε / 2 : ℝ) : ℂ) + (Real.pi : ℂ))) := by
  rw [appendixInstantonRepaired_def]
  have hω : 0 < Real.sqrt (2 * (Real.cosh ε)⁻¹) :=
    Real.sqrt_pos.mpr (by positivity [Real.cosh_pos ε])
  have harctan :
      Tendsto (fun t : ℝ ↦ Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))))
        atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hω))
  have hc :
      Tendsto
        (fun t : ℝ ↦ (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ))
        atTop (𝓝 ((Real.pi / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (Real.pi / 2)).comp harctan
  rw [show (Real.pi : ℂ) = 2 * ((Real.pi / 2 : ℝ) : ℂ) by
    push_cast; exact (mul_div_cancel₀ (Real.pi : ℂ) two_ne_zero).symm]
  exact tendsto_const_nhds.add (hc.const_mul 2)

/-- Under $\delta = -\tanh(\epsilon)$, the Section 3 shift satisfies $\alpha(\delta) = -\epsilon/2$.
-/
theorem shiftParam_deltaFromEpsilon (ε : ℝ) :
    shiftParam (deltaFromEpsilon ε) = -(ε / 2) := by
  rw [shiftParam_apply, deltaFromEpsilon_apply, Real.artanh_neg_eq_neg_artanh,
    Real.artanh_tanh, neg_div]

/-- The repaired original-axis instanton equals the real Section 5 instanton shifted by
$+i\alpha(\delta(\epsilon)) = -i\epsilon/2$. -/
theorem appendixInstantonRepaired_eq_shift (ε t : ℝ) :
    appendixInstantonRepaired ε t =
      (deformedInstanton (deltaFromEpsilon ε) t : ℂ) +
        Complex.I * (shiftParam (deltaFromEpsilon ε) : ℂ) := by
  apply Complex.ext
  · simp [appendixInstantonRepaired_re_eq_deformedInstanton]
  · rw [appendixInstantonRepaired_def, shiftParam_deltaFromEpsilon]
    simp

end Papers.arxiv_2207_14407
