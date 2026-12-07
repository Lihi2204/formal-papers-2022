module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamilet Quintana, José M. Rodríguez, José
   M. Sigarreta Almira, "Jensen-type inequalities for convex and $m$-convex functions via
   fractional calculus", arXiv:2202.03145, https://arxiv.org/abs/2202.03145. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fractional Integral and Derivative Operators of Generalized Riemann–Liouville Type

Formalizes Sections 2 and 3 of Quintana, Rodríguez, and Sigarreta Almira, *Jensen-type inequalities
for convex and $m$-convex functions via fractional calculus* (`arXiv:2202.03145v2`), together with
the kernel normalization Jacobian identity and normalized probability measure required for the
fractional Jensen–Mercer inequalities of Section 4, under standard Lean axioms.

Regarding lateral naming conventions: the source preprint refers to operators anchored at $a^+$
integrating over $(a, t)$ as "right side" operators (approaching $a$ from the right) and operators
anchored at $b^-$ integrating over $(t, b)$ as "left side" operators (approaching $b$ from the
left). To align with standard fractional-calculus terminology in `PaperLib`, declarations in
this module use `*Left` for operators integrating over $(a, t)$ (`a^+`) and `*Right` for operators
integrating over $(t, b)$ (`b^-`), documenting the integration interval explicitly on every
declaration.

For real-valued Hadamard fractional integrals and derivatives with non-integer exponent $\alpha$,
standard real positivity of the logarithmic kernel $\log(t / s) > 0$ on $s \in (a, t)$ holds
whenever $0 \le a$ (and positivity of $g(t) = \log t$ on $(a, b]$ holds whenever $1 \le a$).
Similarly, for the power-Gamma kernel $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$, continuity
at the boundary $x = 0$ holds when $0 < \alpha \le 1$, whereas continuity and positivity on
$(0, g(b) - g(a)]$ hold for all $\alpha > 0$ and already suffice for all fractional integral,
Jacobian, and probability-measure identities.

## Main declarations

- `Papers.arxiv_2202_03145.rlIntegralLeftComplex`,
  `Papers.arxiv_2202_03145.rlIntegralRightComplex`,
  `Papers.arxiv_2202_03145.rlIntegralLeft`,
  `Papers.arxiv_2202_03145.rlIntegralRight`,
  `Papers.arxiv_2202_03145.rlDerivLeft`,
  `Papers.arxiv_2202_03145.rlDerivRight`: complex- and real-order Riemann–Liouville fractional
  integrals and derivatives on $(a, t)$ and $(t, b)$, with exact bridges to
  `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleIntegralRight`.
- `Papers.arxiv_2202_03145.hadamardIntegralLeftComplex`,
  `Papers.arxiv_2202_03145.hadamardIntegralRightComplex`,
  `Papers.arxiv_2202_03145.hadamardIntegralLeft`,
  `Papers.arxiv_2202_03145.hadamardIntegralRight`,
  `Papers.arxiv_2202_03145.hadamardDerivLeft`,
  `Papers.arxiv_2202_03145.hadamardDerivRight`: complex- and real-order Hadamard fractional
  integrals and derivatives on $(a, t)$ and $(t, b)$.
- `Papers.arxiv_2202_03145.kmsIntegralLeft`,
  `Papers.arxiv_2202_03145.kmsIntegralRight`: fractional integrals of $f$ with respect to a
  monotone differentiable function $g$.
- `Papers.arxiv_2202_03145.genKernel`,
  `Papers.arxiv_2202_03145.genFractionalIntegralLeft`,
  `Papers.arxiv_2202_03145.genFractionalIntegralRight`,
  `Papers.arxiv_2202_03145.MemGenFractionalL1`,
  `Papers.arxiv_2202_03145.IsGenFractionalKernel`,
  `Papers.arxiv_2202_03145.IsGenFractionalKernelOrder`: general Riemann–Liouville-type kernel
  $T(t, s, \alpha) = G(|g(t) - g(s)|, \alpha) / g'(s)$, fractional integral operators, $L_T^1[a, b]$
  integrability space, and standing kernel regularity predicates with concrete instantiations.
- `Papers.arxiv_2202_03145.genFractionalIntegralLeft_id_eq_rlIntegralLeft`,
  `Papers.arxiv_2202_03145.genFractionalIntegralLeft_log_eq_hadamardIntegralLeft`,
  `Papers.arxiv_2202_03145.genFractionalIntegralLeft_eq_kmsIntegralLeft`,
  `Papers.arxiv_2202_03145.genFractionalDerivLeft`,
  `Papers.arxiv_2202_03145.genFractionalDerivRight`: specializations `(A)` (Riemann–Liouville),
  `(B)` (Hadamard, repaired together with counterexamples for the printed $t$-factor kernel), and
  `(C)` ($g$-fractional integrals), plus generalized fractional derivatives and their reductions.
- `Papers.arxiv_2202_03145.genKernelNorm`,
  `Papers.arxiv_2202_03145.integrableOn_one_div_genKernel_iff`,
  `Papers.arxiv_2202_03145.genKernelNorm_eq_integral_one_div_G`,
  `Papers.arxiv_2202_03145.genKernelProbMeasure`,
  `Papers.arxiv_2202_03145.isProbabilityMeasure_genKernelProbMeasure`,
  `Papers.arxiv_2202_03145.integral_genKernelProbMeasure`: normalization constant
  $\mathbb{T}(\alpha) = \int_c^d \frac{\mathrm{d}s}{T(d, s, \alpha)} =
  \int_0^{g(d) - g(c)} \frac{\mathrm{d}x}{G(x, \alpha)}$, strict positivity, normalized probability
  measure on $(c, d)$, and Bochner integral reduction for bounded measurable functions.

## Source correspondence

* `main.tex` (`arXiv:2202.03145v2`):
  - Section 2, Definition 1 (Eqs. (1)–(2)) and
    Riemann–Liouville fractional derivatives (lines 132–156): `rlIntegralLeftComplex`,
    `rlIntegralRightComplex`, `rlIntegralLeft`, `rlIntegralRight`, `rlIntegralLeftComplex_ofReal`,
    `rlIntegralRightComplex_ofReal`, `rlIntegralLeft_eq_riemannLiouvilleIntegral`,
    `rlIntegralRight_eq_riemannLiouvilleIntegralRight`, `rlDerivLeft`, `rlDerivRight`,
    `rlDerivLeft_eq_inv_gamma_mul_deriv`, `rlDerivRight_eq_neg_inv_gamma_mul_deriv`.
  - Section 2, Definition 2 (Eqs. (3)–(4)) and Hadamard fractional
    derivatives (lines 161–195): `hadamardIntegralLeftComplex`, `hadamardIntegralRightComplex`,
    `hadamardIntegralLeft`, `hadamardIntegralRight`, `hadamardIntegralLeftComplex_ofReal`,
    `hadamardIntegralRightComplex_ofReal`, `hadamardDerivLeft`, `hadamardDerivRight`,
    `hadamardDerivLeft_eq_inv_gamma_mul_deriv`, `hadamardDerivRight_eq_neg_inv_gamma_mul_deriv`.
  - Section 2, Definition 3 (Eqs. (5)–(6), lines 246–261):
    `kmsIntegralLeft`, `kmsIntegralRight`.
  - Section 3, Definition 4 (Eqs. (7)–(8), lines 274–295):
    `genKernel`, `genFractionalIntegralLeft`, `genFractionalIntegralRight`, `MemGenFractionalL1`,
    `IsGenFractionalKernel`, `IsGenFractionalKernelOrder`.
  - Section 3, Specializations `(A)`, `(B)`, `(C)` (lines 304–395): `genKernel_id`,
    `genFractionalIntegralLeft_id_eq_rlIntegralLeft`,
    `genFractionalIntegralRight_id_eq_rlIntegralRight`, `genKernel_log`,
    `genFractionalIntegralLeft_log_eq_hadamardIntegralLeft`,
    `genFractionalIntegralRight_log_eq_hadamardIntegralRight`, `hadamardPrintedKernel`,
    `hadamardPrintedKernel_ne_genKernel`,
    `genFractionalIntegralLeft_hadamardPrintedKernel_ne_hadamardIntegralLeft`,
    `genFractionalIntegralLeft_eq_kmsIntegralLeft`,
    `genFractionalIntegralRight_eq_kmsIntegralRight`.
  - Section 3, Definition 5 (Eq. (9), lines 419–446):
    `genFractionalDerivLeft`, `genFractionalDerivRight`,
    `genFractionalDerivLeft_id_eq_rlDerivLeft`, `genFractionalDerivRight_id_eq_rlDerivRight`,
    `genFractionalDerivLeft_log_eq_hadamardDerivLeft`,
    `genFractionalDerivRight_log_eq_hadamardDerivRight`.
  - Section 4, Propositions 18 and 19 normalization identity (lines 1046–1050, 1065–1068):
    `genKernelNorm`, `integrableOn_one_div_genKernel_iff`, `genKernelNorm_eq_integral_one_div_G`,
    `genKernelNorm_pos`, `genKernelProbMeasure`, `isProbabilityMeasure_genKernelProbMeasure`,
    `integrableOn_div_genKernel_of_mem_Icc`, `integral_genKernelProbMeasure`.

## Formalization Notes

- In Section 3, Specialization `(B)` (`arXiv:2202.03145v2`, `main.tex` line 331), substituting
  $g(t) = \log t$ and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ into
  $T(t, s, \alpha) = G(|g(t) - g(s)|, \alpha) / g'(s)$ with $g'(s) = 1 / s$ gives
  $T(t, s, \alpha) = \Gamma(\alpha) s |\log(t / s)|^{1 - \alpha}$ (`genKernel_log`), which recovers
  the Hadamard fractional integrals (`genFractionalIntegralLeft_log_eq_hadamardIntegralLeft`,
  `genFractionalIntegralRight_log_eq_hadamardIntegralRight`). Line 331 prints the factor $t$ in
  place of $s$, i.e. $\Gamma(\alpha) t |\log(t / s)|^{1 - \alpha}$; on $[1, e^2]$ at $t = e$,
  $\alpha = 1$, and $f = 1$, that printed kernel gives $(e - 1) / e \ne 1 = H_{1^+}^1 1(e)$
  (`hadamardPrintedKernel_ne_genKernel`,
  `genFractionalIntegralLeft_hadamardPrintedKernel_ne_hadamardIntegralLeft`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2202_03145

/-! ### Section 2.1: Riemann–Liouville Fractional Integrals and Derivatives -/

/-- Complex-order Riemann–Liouville fractional integral anchored at $a^+$ integrating over $(a, t)$
(termed the right-side operator ${}^{RL} J_{a^+}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(a, t)} (t - s)^{\alpha - 1} f(s)\,\mathrm{d}s$. -/
noncomputable def rlIntegralLeftComplex (α : ℂ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Complex.Gamma α)⁻¹ * ∫ s in Ioo a t, ((t - s : ℝ) : ℂ) ^ (α - 1) * (f s : ℂ)

/-- Definitional unfolding of `rlIntegralLeftComplex`. -/
lemma rlIntegralLeftComplex_def (α : ℂ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralLeftComplex α a f t =
      (Complex.Gamma α)⁻¹ * ∫ s in Ioo a t, ((t - s : ℝ) : ℂ) ^ (α - 1) * (f s : ℂ) := by
  rw [rlIntegralLeftComplex]

/-- Complex-order Riemann–Liouville fractional integral anchored at $b^-$ integrating over $(t, b)$
(termed the left-side operator ${}^{RL} J_{b^-}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(t, b)} (s - t)^{\alpha - 1} f(s)\,\mathrm{d}s$. -/
noncomputable def rlIntegralRightComplex (α : ℂ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Complex.Gamma α)⁻¹ * ∫ s in Ioo t b, ((s - t : ℝ) : ℂ) ^ (α - 1) * (f s : ℂ)

/-- Definitional unfolding of `rlIntegralRightComplex`. -/
lemma rlIntegralRightComplex_def (α : ℂ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralRightComplex α b f t =
      (Complex.Gamma α)⁻¹ * ∫ s in Ioo t b, ((s - t : ℝ) : ℂ) ^ (α - 1) * (f s : ℂ) := by
  rw [rlIntegralRightComplex]

/-- Real-order Riemann–Liouville fractional integral anchored at $a^+$ integrating over $(a, t)$:
$\frac{1}{\Gamma(\alpha)} \int_{(a, t)} (t - s)^{\alpha - 1} f(s)\,\mathrm{d}s$. -/
noncomputable def rlIntegralLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * f s

/-- Definitional unfolding of `rlIntegralLeft`. -/
lemma rlIntegralLeft_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralLeft α a f t = (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (t - s) ^ (α - 1) * f s := by
  rw [rlIntegralLeft]

/-- Real-order Riemann–Liouville fractional integral anchored at $b^-$ integrating over $(t, b)$:
$\frac{1}{\Gamma(\alpha)} \int_{(t, b)} (s - t)^{\alpha - 1} f(s)\,\mathrm{d}s$. -/
noncomputable def rlIntegralRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, (s - t) ^ (α - 1) * f s

/-- Definitional unfolding of `rlIntegralRight`. -/
lemma rlIntegralRight_def (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralRight α b f t = (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, (s - t) ^ (α - 1) * f s := by
  rw [rlIntegralRight]

/-- For real order $\alpha \in \mathbb{R}$, `rlIntegralLeftComplex` on $(a, t)$ agrees with the
complex coercion of `rlIntegralLeft`. -/
@[simp, grind =]
theorem rlIntegralLeftComplex_ofReal (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralLeftComplex (α : ℂ) a f t = (rlIntegralLeft α a f t : ℂ) := by
  rw [rlIntegralLeftComplex_def, rlIntegralLeft_def, Complex.Gamma_ofReal, Complex.ofReal_mul,
    Complex.ofReal_inv]
  congr 1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hts]
  push_cast
  rfl

/-- For real order $\alpha \in \mathbb{R}$, `rlIntegralRightComplex` on $(t, b)$ agrees with the
complex coercion of `rlIntegralRight`. -/
@[simp, grind =]
theorem rlIntegralRightComplex_ofReal (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralRightComplex (α : ℂ) b f t = (rlIntegralRight α b f t : ℂ) := by
  rw [rlIntegralRightComplex_def, rlIntegralRight_def, Complex.Gamma_ofReal, Complex.ofReal_mul,
    Complex.ofReal_inv]
  congr 1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hst : 0 ≤ s - t := (sub_pos.mpr hs.1).le
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hst]
  push_cast
  rfl

/-- Compatibility bridge identifying `rlIntegralLeft` on $(a, t)$ with
`MeasureTheory.riemannLiouvilleIntegral`. -/
theorem rlIntegralLeft_eq_riemannLiouvilleIntegral (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralLeft α a f t = MeasureTheory.riemannLiouvilleIntegral α a f t := by
  rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Compatibility bridge identifying `rlIntegralRight` on $(t, b)$ with
`MeasureTheory.riemannLiouvilleIntegralRight`. -/
theorem rlIntegralRight_eq_riemannLiouvilleIntegralRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegralRight α b f t = MeasureTheory.riemannLiouvilleIntegralRight α b f t := by
  rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_def,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- Interval-integral representation of `rlIntegralLeft` when $a \le t$. -/
theorem rlIntegralLeft_eq_intervalIntegral {α a t : ℝ} (hat : a ≤ t) (f : ℝ → ℝ) :
    rlIntegralLeft α a f t = (Real.Gamma α)⁻¹ * ∫ s in a..t, (t - s) ^ (α - 1) * f s := by
  rw [rlIntegralLeft_def, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]

/-- Interval-integral representation of `rlIntegralRight` when $t \le b$. -/
theorem rlIntegralRight_eq_intervalIntegral {α t b : ℝ} (htb : t ≤ b) (f : ℝ → ℝ) :
    rlIntegralRight α b f t = (Real.Gamma α)⁻¹ * ∫ s in t..b, (s - t) ^ (α - 1) * f s := by
  rw [rlIntegralRight_def, intervalIntegral.integral_of_le htb, integral_Ioc_eq_integral_Ioo]

/-- Riemann–Liouville fractional derivative of order $\alpha$ anchored at $a^+$ (integrating over
$(a, t)$): $\frac{\mathrm{d}}{\mathrm{d}t}({}^{RL} J_{a^+}^{1 - \alpha} f)(t)$. -/
noncomputable def rlDerivLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (rlIntegralLeft (1 - α) a f) t

/-- Definitional unfolding of `rlDerivLeft`. -/
lemma rlDerivLeft_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivLeft α a f t = deriv (rlIntegralLeft (1 - α) a f) t := by
  rw [rlDerivLeft]

/-- Riemann–Liouville fractional derivative of order $\alpha$ anchored at $b^-$ (integrating over
$(t, b)$): $-\frac{\mathrm{d}}{\mathrm{d}t}({}^{RL} J_{b^-}^{1 - \alpha} f)(t)$. -/
noncomputable def rlDerivRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (rlIntegralRight (1 - α) b f) t

/-- Definitional unfolding of `rlDerivRight`. -/
lemma rlDerivRight_def (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivRight α b f t = -deriv (rlIntegralRight (1 - α) b f) t := by
  rw [rlDerivRight]

/-- Compatibility bridge identifying `rlDerivLeft` with `MeasureTheory.riemannLiouvilleDeriv`. -/
theorem rlDerivLeft_eq_riemannLiouvilleDeriv (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivLeft α a f t = MeasureTheory.riemannLiouvilleDeriv α a f t := by
  rw [rlDerivLeft_def, MeasureTheory.riemannLiouvilleDeriv_def]
  congr 1
  ext u
  exact rlIntegralLeft_eq_riemannLiouvilleIntegral (1 - α) a f u

/-- Compatibility bridge identifying `rlDerivRight` with order-$1$
`MeasureTheory.riemannLiouvilleDerivRightOrder`. -/
theorem rlDerivRight_eq_riemannLiouvilleDerivRightOrder (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivRight α b f t = MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b f t := by
  rw [rlDerivRight_def, MeasureTheory.riemannLiouvilleDerivRightOrder_def, Nat.cast_one, pow_one,
    neg_one_smul, iteratedDeriv_one]
  congr 2
  ext u
  exact rlIntegralRight_eq_riemannLiouvilleIntegralRight (1 - α) b f u

/-- Integral-derivative expansion of `rlDerivLeft` as
$\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}}{\mathrm{d}t}
\int_{(a, t)} \frac{f(s)}{(t - s)^\alpha}\,\mathrm{d}s$. -/
theorem rlDerivLeft_eq_inv_gamma_mul_deriv (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivLeft α a f t =
      (Real.Gamma (1 - α))⁻¹ * deriv (fun u ↦ ∫ s in Ioo a u, f s / (u - s) ^ α) t := by
  rw [rlDerivLeft_def, ← deriv_const_mul_field]
  congr 1
  ext u
  rw [rlIntegralLeft_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hus : 0 ≤ u - s := (sub_pos.mpr hs.2).le
  rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hus, inv_mul_eq_div]

/-- Integral-derivative expansion of `rlDerivRight` as
$-\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}}{\mathrm{d}t}
\int_{(t, b)} \frac{f(s)}{(s - t)^\alpha}\,\mathrm{d}s$. -/
theorem rlDerivRight_eq_neg_inv_gamma_mul_deriv (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlDerivRight α b f t =
      -(Real.Gamma (1 - α))⁻¹ * deriv (fun u ↦ ∫ s in Ioo u b, f s / (s - u) ^ α) t := by
  rw [rlDerivRight_def, neg_mul, ← deriv_const_mul_field]
  congr 2
  ext u
  rw [rlIntegralRight_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsu : 0 ≤ s - u := (sub_pos.mpr hs.1).le
  rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hsu, inv_mul_eq_div]

/-! ### Section 2.2: Hadamard Fractional Integrals and Derivatives -/

/-- Complex-order Hadamard fractional integral anchored at $a^+$ integrating over $(a, t)$
(termed the right-side operator $H_{a^+}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(a, t)} (\log(t / s))^{\alpha - 1} \frac{f(s)}{s}\,\mathrm{d}s$. -/
noncomputable def hadamardIntegralLeftComplex (α : ℂ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Complex.Gamma α)⁻¹ *
    ∫ s in Ioo a t, ((Real.log (t / s) : ℝ) : ℂ) ^ (α - 1) * ((f s / s : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardIntegralLeftComplex`. -/
lemma hadamardIntegralLeftComplex_def (α : ℂ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardIntegralLeftComplex α a f t =
      (Complex.Gamma α)⁻¹ *
        ∫ s in Ioo a t, ((Real.log (t / s) : ℝ) : ℂ) ^ (α - 1) * ((f s / s : ℝ) : ℂ) := by
  rw [hadamardIntegralLeftComplex]

/-- Complex-order Hadamard fractional integral anchored at $b^-$ integrating over $(t, b)$
(termed the left-side operator $H_{b^-}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(t, b)} (\log(s / t))^{\alpha - 1} \frac{f(s)}{s}\,\mathrm{d}s$. -/
noncomputable def hadamardIntegralRightComplex (α : ℂ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (Complex.Gamma α)⁻¹ *
    ∫ s in Ioo t b, ((Real.log (s / t) : ℝ) : ℂ) ^ (α - 1) * ((f s / s : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardIntegralRightComplex`. -/
lemma hadamardIntegralRightComplex_def (α : ℂ) (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardIntegralRightComplex α b f t =
      (Complex.Gamma α)⁻¹ *
        ∫ s in Ioo t b, ((Real.log (s / t) : ℝ) : ℂ) ^ (α - 1) * ((f s / s : ℝ) : ℂ) := by
  rw [hadamardIntegralRightComplex]

/-- Real-order Hadamard fractional integral anchored at $a^+$ integrating over $(a, t)$:
$\frac{1}{\Gamma(\alpha)} \int_{(a, t)} (\log(t / s))^{\alpha - 1} \frac{f(s)}{s}\,\mathrm{d}s$. -/
noncomputable def hadamardIntegralLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (Real.log (t / s)) ^ (α - 1) * (f s / s)

/-- Definitional unfolding of `hadamardIntegralLeft`. -/
lemma hadamardIntegralLeft_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardIntegralLeft α a f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, (Real.log (t / s)) ^ (α - 1) * (f s / s) := by
  rw [hadamardIntegralLeft]

/-- Real-order Hadamard fractional integral anchored at $b^-$ integrating over $(t, b)$:
$\frac{1}{\Gamma(\alpha)} \int_{(t, b)} (\log(s / t))^{\alpha - 1} \frac{f(s)}{s}\,\mathrm{d}s$. -/
noncomputable def hadamardIntegralRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, (Real.log (s / t)) ^ (α - 1) * (f s / s)

/-- Definitional unfolding of `hadamardIntegralRight`. -/
lemma hadamardIntegralRight_def (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardIntegralRight α b f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, (Real.log (s / t)) ^ (α - 1) * (f s / s) := by
  rw [hadamardIntegralRight]

/-- When $0 \le a$ (in particular when $0 < a$), $\log(t / s) > 0$ on $s \in (a, t)$ and
`hadamardIntegralLeftComplex` agrees with the complex coercion of `hadamardIntegralLeft`. -/
theorem hadamardIntegralLeftComplex_ofReal {a : ℝ} (ha : 0 ≤ a) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardIntegralLeftComplex (α : ℂ) a f t = (hadamardIntegralLeft α a f t : ℂ) := by
  rw [hadamardIntegralLeftComplex_def, hadamardIntegralLeft_def, Complex.Gamma_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
  have hlog : 0 ≤ Real.log (t / s) :=
    (Real.log_pos ((one_lt_div hs_pos).mpr hs.2)).le
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hlog, Complex.ofReal_sub, Complex.ofReal_one]

/-- When $0 < t$ (in particular when $0 < a$ and $t \in (a, b)$), $\log(s / t) > 0$ on
$s \in (t, b)$ and `hadamardIntegralRightComplex` agrees with the complex coercion of
`hadamardIntegralRight`. -/
theorem hadamardIntegralRightComplex_ofReal {t : ℝ} (ht : 0 < t) (α b : ℝ) (f : ℝ → ℝ) :
    hadamardIntegralRightComplex (α : ℂ) b f t = (hadamardIntegralRight α b f t : ℂ) := by
  rw [hadamardIntegralRightComplex_def, hadamardIntegralRight_def, Complex.Gamma_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hlog : 0 ≤ Real.log (s / t) :=
    (Real.log_pos ((one_lt_div ht).mpr hs.1)).le
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hlog, Complex.ofReal_sub, Complex.ofReal_one]

/-- Interval-integral representation of `hadamardIntegralLeft` when $a \le t$. -/
theorem hadamardIntegralLeft_eq_intervalIntegral {α a t : ℝ} (hat : a ≤ t) (f : ℝ → ℝ) :
    hadamardIntegralLeft α a f t =
      (Real.Gamma α)⁻¹ * ∫ s in a..t, (Real.log (t / s)) ^ (α - 1) * (f s / s) := by
  rw [hadamardIntegralLeft_def, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]

/-- Interval-integral representation of `hadamardIntegralRight` when $t \le b$. -/
theorem hadamardIntegralRight_eq_intervalIntegral {α t b : ℝ} (htb : t ≤ b) (f : ℝ → ℝ) :
    hadamardIntegralRight α b f t =
      (Real.Gamma α)⁻¹ * ∫ s in t..b, (Real.log (s / t)) ^ (α - 1) * (f s / s) := by
  rw [hadamardIntegralRight_def, intervalIntegral.integral_of_le htb, integral_Ioc_eq_integral_Ioo]

/-- Hadamard fractional derivative of order $\alpha$ anchored at $a^+$ (integrating over $(a, t)$):
$t \frac{\mathrm{d}}{\mathrm{d}t}(H_{a^+}^{1 - \alpha} f)(t)$. -/
noncomputable def hadamardDerivLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * deriv (hadamardIntegralLeft (1 - α) a f) t

/-- Definitional unfolding of `hadamardDerivLeft`. -/
lemma hadamardDerivLeft_def (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardDerivLeft α a f t = t * deriv (hadamardIntegralLeft (1 - α) a f) t := by
  rw [hadamardDerivLeft]

/-- Hadamard fractional derivative of order $\alpha$ anchored at $b^-$ (integrating over $(t, b)$):
$-t \frac{\mathrm{d}}{\mathrm{d}t}(H_{b^-}^{1 - \alpha} f)(t)$. -/
noncomputable def hadamardDerivRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -t * deriv (hadamardIntegralRight (1 - α) b f) t

/-- Definitional unfolding of `hadamardDerivRight`. -/
lemma hadamardDerivRight_def (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardDerivRight α b f t = -t * deriv (hadamardIntegralRight (1 - α) b f) t := by
  rw [hadamardDerivRight]

/-- Integral-derivative expansion of `hadamardDerivLeft` as
$\frac{1}{\Gamma(1 - \alpha)} t \frac{\mathrm{d}}{\mathrm{d}t}
\int_{(a, t)} (\log(t / s))^{-\alpha} \frac{f(s)}{s}\,\mathrm{d}s$. -/
theorem hadamardDerivLeft_eq_inv_gamma_mul_deriv (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardDerivLeft α a f t =
      (Real.Gamma (1 - α))⁻¹ * t *
        deriv (fun u ↦ ∫ s in Ioo a u, (Real.log (u / s)) ^ (-α) * (f s / s)) t := by
  rw [hadamardDerivLeft_def]
  have hderiv :
      deriv (hadamardIntegralLeft (1 - α) a f) t =
        (Real.Gamma (1 - α))⁻¹ *
          deriv (fun u ↦ ∫ s in Ioo a u, (Real.log (u / s)) ^ (-α) * (f s / s)) t := by
    rw [← deriv_const_mul_field]
    congr 1
    ext u
    rw [hadamardIntegralLeft_def, show 1 - α - 1 = -α by ring]
  rw [hderiv]
  ring

/-- Integral-derivative expansion of `hadamardDerivRight` as
$-\frac{1}{\Gamma(1 - \alpha)} t \frac{\mathrm{d}}{\mathrm{d}t}
\int_{(t, b)} (\log(s / t))^{-\alpha} \frac{f(s)}{s}\,\mathrm{d}s$. -/
theorem hadamardDerivRight_eq_neg_inv_gamma_mul_deriv (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hadamardDerivRight α b f t =
      -(Real.Gamma (1 - α))⁻¹ * t *
        deriv (fun u ↦ ∫ s in Ioo u b, (Real.log (s / u)) ^ (-α) * (f s / s)) t := by
  rw [hadamardDerivRight_def]
  have hderiv :
      deriv (hadamardIntegralRight (1 - α) b f) t =
        (Real.Gamma (1 - α))⁻¹ *
          deriv (fun u ↦ ∫ s in Ioo u b, (Real.log (s / u)) ^ (-α) * (f s / s)) t := by
    rw [← deriv_const_mul_field]
    congr 1
    ext u
    rw [hadamardIntegralRight_def, show 1 - α - 1 = -α by ring]
  rw [hderiv]
  ring

/-! ### Section 2.3: Fractional Integrals of `f` with Respect to `g` -/

/-- Fractional integral of $f$ with respect to $g$ of order $\alpha$ anchored at $a^+$ integrating
over $(a, t)$ (termed the right-side operator $I_{g, a^+}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(a, t)}
\frac{g'(s) f(s)}{(g(t) - g(s))^{1 - \alpha}}\,\mathrm{d}s$. -/
noncomputable def kmsIntegralLeft (g : ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, deriv g s * f s / (g t - g s) ^ (1 - α)

/-- Definitional unfolding of `kmsIntegralLeft`. -/
lemma kmsIntegralLeft_def (g : ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    kmsIntegralLeft g α a f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo a t, deriv g s * f s / (g t - g s) ^ (1 - α) := by
  rw [kmsIntegralLeft]

/-- Fractional integral of $f$ with respect to $g$ of order $\alpha$ anchored at $b^-$ integrating
over $(t, b)$ (termed the left-side operator $I_{g, b^-}^\alpha f(t)$ in the source paper):
$\frac{1}{\Gamma(\alpha)} \int_{(t, b)}
\frac{g'(s) f(s)}{(g(s) - g(t))^{1 - \alpha}}\,\mathrm{d}s$. -/
noncomputable def kmsIntegralRight (g : ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, deriv g s * f s / (g s - g t) ^ (1 - α)

/-- Definitional unfolding of `kmsIntegralRight`. -/
lemma kmsIntegralRight_def (g : ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    kmsIntegralRight g α b f t =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo t b, deriv g s * f s / (g s - g t) ^ (1 - α) := by
  rw [kmsIntegralRight]

/-- Interval-integral representation of `kmsIntegralLeft` when $a \le t$. -/
theorem kmsIntegralLeft_eq_intervalIntegral (g : ℝ → ℝ) {α a t : ℝ} (hat : a ≤ t) (f : ℝ → ℝ) :
    kmsIntegralLeft g α a f t =
      (Real.Gamma α)⁻¹ * ∫ s in a..t, deriv g s * f s / (g t - g s) ^ (1 - α) := by
  rw [kmsIntegralLeft_def, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]

/-- Interval-integral representation of `kmsIntegralRight` when $t \le b$. -/
theorem kmsIntegralRight_eq_intervalIntegral (g : ℝ → ℝ) {α t b : ℝ} (htb : t ≤ b) (f : ℝ → ℝ) :
    kmsIntegralRight g α b f t =
      (Real.Gamma α)⁻¹ * ∫ s in t..b, deriv g s * f s / (g s - g t) ^ (1 - α) := by
  rw [kmsIntegralRight_def, intervalIntegral.integral_of_le htb, integral_Ioc_eq_integral_Ioo]

/-! ### Section 3.1: General Fractional Integral of Riemann–Liouville Type -/

/-- General Riemann–Liouville-type kernel
$T(t, s, \alpha) = \frac{G(|g(t) - g(s)|, \alpha)}{g'(s)}$. -/
noncomputable def genKernel (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (t s α : ℝ) : ℝ :=
  G |g t - g s| α / deriv g s

/-- Definitional unfolding of `genKernel`. -/
lemma genKernel_def (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (t s α : ℝ) :
    genKernel g G t s α = G |g t - g s| α / deriv g s := by
  rw [genKernel]

/-- General fractional integral operator anchored at $a^+$ integrating over $(a, t)$
(denoted $J_{T, a^+}^\alpha f(t)$ in the source paper):
$\int_{(a, t)} \frac{f(s)}{T(t, s, \alpha)}\,\mathrm{d}s$. -/
noncomputable def genFractionalIntegralLeft
    (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo a t, f s / T t s α

/-- Definitional unfolding of `genFractionalIntegralLeft`. -/
lemma genFractionalIntegralLeft_def
    (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralLeft T α a f t = ∫ s in Ioo a t, f s / T t s α := by
  rw [genFractionalIntegralLeft]

/-- General fractional integral operator anchored at $b^-$ integrating over $(t, b)$
(denoted $J_{T, b^-}^\alpha f(t)$ in the source paper):
$\int_{(t, b)} \frac{f(s)}{T(t, s, \alpha)}\,\mathrm{d}s$. -/
noncomputable def genFractionalIntegralRight
    (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo t b, f s / T t s α

/-- Definitional unfolding of `genFractionalIntegralRight`. -/
lemma genFractionalIntegralRight_def
    (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralRight T α b f t = ∫ s in Ioo t b, f s / T t s α := by
  rw [genFractionalIntegralRight]

/-- Closed-interval integral representation of `genFractionalIntegralLeft` (endpoints have
Lebesgue measure zero). -/
theorem genFractionalIntegralLeft_eq_integral_Icc
    (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralLeft T α a f t = ∫ s in Icc a t, f s / T t s α := by
  rw [genFractionalIntegralLeft_def, integral_Icc_eq_integral_Ioo]

/-- Closed-interval integral representation of `genFractionalIntegralRight` (endpoints have
Lebesgue measure zero). -/
theorem genFractionalIntegralRight_eq_integral_Icc
    (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralRight T α b f t = ∫ s in Icc t b, f s / T t s α := by
  rw [genFractionalIntegralRight_def, integral_Icc_eq_integral_Ioo]

/-- Interval-integral representation of `genFractionalIntegralLeft` when $a \le t$. -/
theorem genFractionalIntegralLeft_eq_intervalIntegral
    {T : ℝ → ℝ → ℝ → ℝ} {α a t : ℝ} (hat : a ≤ t) (f : ℝ → ℝ) :
    genFractionalIntegralLeft T α a f t = ∫ s in a..t, f s / T t s α := by
  rw [genFractionalIntegralLeft_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo]

/-- Interval-integral representation of `genFractionalIntegralRight` when $t \le b$. -/
theorem genFractionalIntegralRight_eq_intervalIntegral
    {T : ℝ → ℝ → ℝ → ℝ} {α t b : ℝ} (htb : t ≤ b) (f : ℝ → ℝ) :
    genFractionalIntegralRight T α b f t = ∫ s in t..b, f s / T t s α := by
  rw [genFractionalIntegralRight_def, intervalIntegral.integral_of_le htb,
    integral_Ioc_eq_integral_Ioo]

@[simp, grind =]
theorem genFractionalIntegralLeft_self (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) :
    genFractionalIntegralLeft T α a f a = 0 := by
  simp [genFractionalIntegralLeft_def]

@[simp, grind =]
theorem genFractionalIntegralRight_self (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) :
    genFractionalIntegralRight T α b f b = 0 := by
  simp [genFractionalIntegralRight_def]

/-- Weighted integrability predicate $f \in L_T^1[a, b]$: $f$ is strongly measurable on $[a, b]$
and both lateral integrals of $|f(s)| / T(t, s, \alpha)$ over $(a, t)$ and $(t, b)$ are integrable
for every $t \in [a, b]$. -/
def MemGenFractionalL1 (T : ℝ → ℝ → ℝ → ℝ) (α a b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
    ∀ t ∈ Icc a b,
      IntegrableOn (fun s ↦ |f s| / T t s α) (Ioo a t) ∧
        IntegrableOn (fun s ↦ |f s| / T t s α) (Ioo t b)

/-- Unfolding equivalence for `MemGenFractionalL1`. -/
theorem memGenFractionalL1_iff {T : ℝ → ℝ → ℝ → ℝ} {α a b : ℝ} {f : ℝ → ℝ} :
    MemGenFractionalL1 T α a b f ↔
      AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
        ∀ t ∈ Icc a b,
          IntegrableOn (fun s ↦ |f s| / T t s α) (Ioo a t) ∧
            IntegrableOn (fun s ↦ |f s| / T t s α) (Ioo t b) := by
  rw [MemGenFractionalL1]

/-- Standing regularity hypotheses on $(g, G)$ on $[a, b]$ ($a < b$) for general fractional
integrals across all orders $\alpha > 0$: $g$ is continuous on $[a, b]$, positive on $(a, b]$, and
differentiable on $(a, b)$ with continuous strictly positive derivative, while $G$ is continuous on
$[0, g(b) - g(a)] \times (0, \infty)$ and strictly positive on
$(0, g(b) - g(a)] \times (0, \infty)$. -/
structure IsGenFractionalKernel (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  continuousOn_g : ContinuousOn g (Icc a b)
  g_pos : ∀ t ∈ Ioc a b, 0 < g t
  differentiableAt_g : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s
  continuousOn_deriv_g : ContinuousOn (deriv g) (Ioo a b)
  deriv_g_pos : ∀ s ∈ Ioo a b, 0 < deriv g s
  continuousOn_G : ContinuousOn (Function.uncurry G) (Icc 0 (g b - g a) ×ˢ Ioi 0)
  G_pos : ∀ x ∈ Ioc 0 (g b - g a), ∀ α > 0, 0 < G x α

/-- Unfolding equivalence for `IsGenFractionalKernel`. -/
theorem isGenFractionalKernel_iff {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b : ℝ} :
    IsGenFractionalKernel g G a b ↔
      a < b ∧ ContinuousOn g (Icc a b) ∧ (∀ t ∈ Ioc a b, 0 < g t) ∧
        (∀ s ∈ Ioo a b, DifferentiableAt ℝ g s) ∧ ContinuousOn (deriv g) (Ioo a b) ∧
        (∀ s ∈ Ioo a b, 0 < deriv g s) ∧
        ContinuousOn (Function.uncurry G) (Icc 0 (g b - g a) ×ˢ Ioi 0) ∧
        (∀ x ∈ Ioc 0 (g b - g a), ∀ α > 0, 0 < G x α) :=
  ⟨fun h ↦ ⟨h.lt, h.continuousOn_g, h.g_pos, h.differentiableAt_g, h.continuousOn_deriv_g,
    h.deriv_g_pos, h.continuousOn_G, h.G_pos⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Fixed-order kernel regularity predicate at a given order $\alpha > 0$: captures the same
regularity on $g$ together with continuity of $x \mapsto G(x, \alpha)$ on $[0, g(b) - g(a)]$ and
strict positivity on $(0, g(b) - g(a)]$, accommodating
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ for $\alpha \in (0, 1]$. -/
structure IsGenFractionalKernelOrder (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α a b : ℝ) : Prop where
  lt : a < b
  alpha_pos : 0 < α
  continuousOn_g : ContinuousOn g (Icc a b)
  g_pos : ∀ t ∈ Ioc a b, 0 < g t
  differentiableAt_g : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s
  continuousOn_deriv_g : ContinuousOn (deriv g) (Ioo a b)
  deriv_g_pos : ∀ s ∈ Ioo a b, 0 < deriv g s
  continuousOn_G : ContinuousOn (fun x ↦ G x α) (Icc 0 (g b - g a))
  G_pos : ∀ x ∈ Ioc 0 (g b - g a), 0 < G x α

/-- Unfolding equivalence for `IsGenFractionalKernelOrder`. -/
theorem isGenFractionalKernelOrder_iff {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {α a b : ℝ} :
    IsGenFractionalKernelOrder g G α a b ↔
      a < b ∧ 0 < α ∧ ContinuousOn g (Icc a b) ∧ (∀ t ∈ Ioc a b, 0 < g t) ∧
        (∀ s ∈ Ioo a b, DifferentiableAt ℝ g s) ∧ ContinuousOn (deriv g) (Ioo a b) ∧
        (∀ s ∈ Ioo a b, 0 < deriv g s) ∧ ContinuousOn (fun x ↦ G x α) (Icc 0 (g b - g a)) ∧
        (∀ x ∈ Ioc 0 (g b - g a), 0 < G x α) :=
  ⟨fun h ↦ ⟨h.lt, h.alpha_pos, h.continuousOn_g, h.g_pos, h.differentiableAt_g,
    h.continuousOn_deriv_g, h.deriv_g_pos, h.continuousOn_G, h.G_pos⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Every `IsGenFractionalKernel` induces `IsGenFractionalKernelOrder` at each $\alpha > 0$. -/
theorem IsGenFractionalKernel.toOrder {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b α : ℝ}
    (hk : IsGenFractionalKernel g G a b) (hα : 0 < α) :
    IsGenFractionalKernelOrder g G α a b where
  lt := hk.lt
  alpha_pos := hα
  continuousOn_g := hk.continuousOn_g
  g_pos := hk.g_pos
  differentiableAt_g := hk.differentiableAt_g
  continuousOn_deriv_g := hk.continuousOn_deriv_g
  deriv_g_pos := hk.deriv_g_pos
  continuousOn_G :=
    hk.continuousOn_G.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hα⟩
  G_pos x hx := hk.G_pos x hx α hα

private lemma strictMonoOn_of_deriv_pos_Ioo {g : ℝ → ℝ} {c d : ℝ}
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s) :
    StrictMonoOn g (Icc c d) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc c d) hg_cont ?_
  rw [interior_Icc]
  exact hg_pos

/-- Concrete instantiation of `IsGenFractionalKernel` on $[a, b]$ with $g = \mathrm{id}$
($0 \le a < b$) and $G(x, \alpha) = \Gamma(\alpha) x^\alpha$. -/
theorem isGenFractionalKernel_id_rpow {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsGenFractionalKernel id (fun x α ↦ Real.Gamma α * x ^ α) a b where
  lt := hab
  continuousOn_g := continuousOn_id
  g_pos _ ht := lt_of_le_of_lt ha ht.1
  differentiableAt_g _ _ := differentiableAt_id
  continuousOn_deriv_g := by
    have hid : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ deriv_id _
    rw [hid]
    exact continuousOn_const
  deriv_g_pos _ _ := by simp
  continuousOn_G := by
    refine ContinuousOn.mul ?_ ?_
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp continuousOn_snd
        fun _ hp ↦ hp.2
    · intro p hp
      exact (Real.continuousAt_rpow p (Or.inr hp.2)).continuousWithinAt
  G_pos x hx α hα := mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 α)

/-- Concrete instantiation of `IsGenFractionalKernel` on $[a, b]$ with $g = \log$
($1 \le a < b$) and $G(x, \alpha) = \Gamma(\alpha) x^\alpha$. -/
theorem isGenFractionalKernel_log_rpow {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    IsGenFractionalKernel Real.log (fun x α ↦ Real.Gamma α * x ^ α) a b where
  lt := hab
  continuousOn_g :=
    Real.continuousOn_log.mono fun _ ht ↦ (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)).ne'
  g_pos _ ht := Real.log_pos (lt_of_le_of_lt ha ht.1)
  differentiableAt_g _ hs :=
    Real.differentiableAt_log (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le)).ne'
  continuousOn_deriv_g := by
    rw [Real.deriv_log']
    exact continuousOn_inv₀.mono fun _ hs ↦
      (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le)).ne'
  deriv_g_pos _ hs := by
    rw [Real.deriv_log]
    exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le))
  continuousOn_G := by
    refine ContinuousOn.mul ?_ ?_
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp continuousOn_snd
        fun _ hp ↦ hp.2
    · intro p hp
      exact (Real.continuousAt_rpow p (Or.inr hp.2)).continuousWithinAt
  G_pos x hx α hα := mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hx.1 α)

/-- Concrete instantiation of `IsGenFractionalKernelOrder` for any admissible $g$ on $[a, b]$ with
the Riemann–Liouville power-Gamma kernel $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ for
$\alpha \in (0, 1]$. -/
theorem isGenFractionalKernelOrder_rlPower {g : ℝ → ℝ} {α a b : ℝ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_pos : ∀ t ∈ Ioc a b, 0 < g t)
    (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hderiv_cont : ContinuousOn (deriv g) (Ioo a b))
    (hderiv_pos : ∀ s ∈ Ioo a b, 0 < deriv g s) :
    IsGenFractionalKernelOrder g (fun x β ↦ Real.Gamma β * x ^ (1 - β)) α a b where
  lt := hab
  alpha_pos := hα0
  continuousOn_g := hg_cont
  g_pos := hg_pos
  differentiableAt_g := hg_diff
  continuousOn_deriv_g := hderiv_cont
  deriv_g_pos := hderiv_pos
  continuousOn_G :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hα1)).const_mul (Real.Gamma α) |>.continuousOn
  G_pos _ hx := mul_pos (Real.Gamma_pos_of_pos hα0) (Real.rpow_pos_of_pos hx.1 (1 - α))

/-- Concrete instantiation of `IsGenFractionalKernelOrder` for Specialization `(A)`
($g = \mathrm{id}$, $0 \le a < b$, $\alpha \in (0, 1]$). -/
theorem isGenFractionalKernelOrder_id {α a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGenFractionalKernelOrder id (fun x β ↦ Real.Gamma β * x ^ (1 - β)) α a b :=
  isGenFractionalKernelOrder_rlPower hab hα0 hα1 continuousOn_id
    (fun _ ht ↦ lt_of_le_of_lt ha ht.1) (fun _ _ ↦ differentiableAt_id)
    (by
      have hid : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ deriv_id _
      rw [hid]
      exact continuousOn_const)
    (fun _ _ ↦ by simp)

/-- Concrete instantiation of `IsGenFractionalKernelOrder` for Specialization `(B)` ($g = \log$,
$1 \le a < b$, $\alpha \in (0, 1]$). -/
theorem isGenFractionalKernelOrder_log {α a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGenFractionalKernelOrder Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β)) α a b :=
  isGenFractionalKernelOrder_rlPower hab hα0 hα1
    (Real.continuousOn_log.mono fun _ ht ↦
      (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)).ne')
    (fun _ ht ↦ Real.log_pos (lt_of_le_of_lt ha ht.1))
    (fun _ hs ↦ Real.differentiableAt_log
      (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le)).ne')
    (by
      rw [Real.deriv_log']
      exact continuousOn_inv₀.mono fun _ hs ↦
        (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le)).ne')
    (fun _ hs ↦ by
      rw [Real.deriv_log]
      exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (ha.trans hs.1.le)))

/-- When $T(t, s, \alpha) > 0$ on $s₀$, integrability of $|f(s)| / T(t, s, \alpha)$ on $s₀$ for a
strongly measurable function $f$ on $s₀$ is equivalent to signed Bochner integrability of
$f(s) / T(t, s, \alpha)$ on $s₀$. -/
theorem integrableOn_abs_div_iff_integrableOn_div {T : ℝ → ℝ → ℝ → ℝ} {α : ℝ} {s₀ : Set ℝ}
    {t : ℝ} {f : ℝ → ℝ} (hs₀ : MeasurableSet s₀)
    (hf_meas : AEStronglyMeasurable f (volume.restrict s₀))
    (hT_meas : AEStronglyMeasurable (fun s ↦ T t s α) (volume.restrict s₀))
    (hT_pos : ∀ s ∈ s₀, 0 < T t s α) :
    IntegrableOn (fun s ↦ |f s| / T t s α) s₀ ↔ IntegrableOn (fun s ↦ f s / T t s α) s₀ := by
  have hnorm_eq : ∀ᵐ s ∂volume.restrict s₀, ‖f s / T t s α‖ = ‖|f s| / T t s α‖ := by
    filter_upwards [ae_restrict_mem hs₀] with s hs
    have hpos := hT_pos s hs
    simp [Real.norm_eq_abs, abs_of_pos hpos]
  constructor
  · intro hint
    exact ⟨hf_meas.div₀ hT_meas, hint.hasFiniteIntegral.congr' (hnorm_eq.mono fun _ h ↦ h.symm)⟩
  · intro hint
    exact ⟨hf_meas.norm.div₀ hT_meas, hint.hasFiniteIntegral.congr' hnorm_eq⟩

/-- Under positivity of $T$ on $(a, t)$ and $(t, b)$ for all $t \in [a, b]$, `MemGenFractionalL1`
implies signed Bochner integrability of $f(s) / T(t, s, \alpha)$ on both $(a, t)$ and $(t, b)$ when
$s \mapsto T(t, s, \alpha)$ is measurable on $(a, b)$. -/
theorem MemGenFractionalL1.integrableOn_div {T : ℝ → ℝ → ℝ → ℝ} {α a b : ℝ} {f : ℝ → ℝ}
    (hf : MemGenFractionalL1 T α a b f)
    (hT_meas : ∀ t ∈ Icc a b, AEStronglyMeasurable (fun s ↦ T t s α) (volume.restrict (Ioo a b)))
    (hT_pos_left : ∀ t ∈ Icc a b, ∀ s ∈ Ioo a t, 0 < T t s α)
    (hT_pos_right : ∀ t ∈ Icc a b, ∀ s ∈ Ioo t b, 0 < T t s α)
    {t : ℝ} (ht : t ∈ Icc a b) :
    IntegrableOn (fun s ↦ f s / T t s α) (Ioo a t) ∧
      IntegrableOn (fun s ↦ f s / T t s α) (Ioo t b) := by
  obtain ⟨hf_meas, hint⟩ := hf
  obtain ⟨hleft, hright⟩ := hint t ht
  have hsub_left : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hsub_right : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo_left ht.1
  refine ⟨?_, ?_⟩
  · exact (integrableOn_abs_div_iff_integrableOn_div measurableSet_Ioo
      (hf_meas.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
      ((hT_meas t ht).mono_set hsub_left) (hT_pos_left t ht)).mp hleft
  · exact (integrableOn_abs_div_iff_integrableOn_div measurableSet_Ioo
      (hf_meas.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)))
      ((hT_meas t ht).mono_set hsub_right) (hT_pos_right t ht)).mp hright

/-! ### Section 3.2: Specializations `(A)`, `(B)` (Discrepancy + Repair), and `(C)` -/

/-- Specialization `(A)` kernel identity: choosing $g = \mathrm{id}$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ yields
$T(t, s, \alpha) = \Gamma(\alpha) |t - s|^{1 - \alpha}$. -/
@[simp, grind =]
theorem genKernel_id (t s α : ℝ) :
    genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β)) t s α =
      Real.Gamma α * |t - s| ^ (1 - α) := by
  simp [genKernel_def]

/-- Specialization `(A)` left-endpoint integral identity: `genFractionalIntegralLeft` with
$g = \mathrm{id}$ and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recovers `rlIntegralLeft`. -/
theorem genFractionalIntegralLeft_id_eq_rlIntegralLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralLeft (genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a f t =
      rlIntegralLeft α a f t := by
  rw [genFractionalIntegralLeft_def, rlIntegralLeft_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [genKernel_id, abs_of_pos hts, show α - 1 = -(1 - α) by ring, Real.rpow_neg hts.le]
  ring

/-- Specialization `(A)` right-endpoint integral identity: `genFractionalIntegralRight` with
$g = \mathrm{id}$ and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recovers `rlIntegralRight`. -/
theorem genFractionalIntegralRight_id_eq_rlIntegralRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralRight (genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α b f t =
      rlIntegralRight α b f t := by
  rw [genFractionalIntegralRight_def, rlIntegralRight_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hst : 0 < s - t := sub_pos.mpr hs.1
  rw [genKernel_id, abs_sub_comm, abs_of_pos hst, show α - 1 = -(1 - α) by ring,
    Real.rpow_neg hst.le]
  ring

/-- Specialization `(B)` repaired kernel identity: for $0 < t$ and $0 < s$, choosing $g = \log$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ yields
$T(t, s, \alpha) = \Gamma(\alpha) s |\log(t / s)|^{1 - \alpha}$ (with factor $s$ from
$1 / g'(s) = s$, rather than $t$). -/
theorem genKernel_log {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (α : ℝ) :
    genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β)) t s α =
      Real.Gamma α * s * |Real.log (t / s)| ^ (1 - α) := by
  rw [genKernel_def, Real.deriv_log, ← Real.log_div ht.ne' hs.ne', div_inv_eq_mul]
  ring

/-- Specialization `(B)` repaired left-endpoint integral identity: for $0 \le a$,
`genFractionalIntegralLeft` with $g = \log$ and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$
recovers `hadamardIntegralLeft`. -/
theorem genFractionalIntegralLeft_log_eq_hadamardIntegralLeft
    {a : ℝ} (ha : 0 ≤ a) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalIntegralLeft
        (genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a f t =
      hadamardIntegralLeft α a f t := by
  rw [genFractionalIntegralLeft_def, hadamardIntegralLeft_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
  have ht_pos : 0 < t := hs_pos.trans hs.2
  have hlog : 0 < Real.log (t / s) := Real.log_pos ((one_lt_div hs_pos).mpr hs.2)
  rw [genKernel_log ht_pos hs_pos α, abs_of_pos hlog, show α - 1 = -(1 - α) by ring,
    Real.rpow_neg hlog.le]
  ring

/-- Specialization `(B)` repaired right-endpoint integral identity: for $0 < t$,
`genFractionalIntegralRight` with $g = \log$ and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$
recovers `hadamardIntegralRight`. -/
theorem genFractionalIntegralRight_log_eq_hadamardIntegralRight
    {t : ℝ} (ht : 0 < t) (α b : ℝ) (f : ℝ → ℝ) :
    genFractionalIntegralRight
        (genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α b f t =
      hadamardIntegralRight α b f t := by
  rw [genFractionalIntegralRight_def, hadamardIntegralRight_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_pos : 0 < s := ht.trans hs.1
  have hlog : 0 < Real.log (s / t) := Real.log_pos ((one_lt_div ht).mpr hs.1)
  have habs : |Real.log (t / s)| = Real.log (s / t) := by
    rw [Real.log_div ht.ne' hs_pos.ne', abs_sub_comm, ← Real.log_div hs_pos.ne' ht.ne',
      abs_of_pos hlog]
  rw [genKernel_log ht hs_pos α, habs, show α - 1 = -(1 - α) by ring, Real.rpow_neg hlog.le]
  ring

/-- The printed kernel expression $\Gamma(\alpha) t |\log(t / s)|^{1 - \alpha}$ in Specialization
`(B)` of the source paper (carrying factor $t$ in place of $s$). -/
noncomputable def hadamardPrintedKernel (t s α : ℝ) : ℝ :=
  Real.Gamma α * t * |Real.log (t / s)| ^ (1 - α)

/-- Definitional unfolding of `hadamardPrintedKernel`. -/
lemma hadamardPrintedKernel_def (t s α : ℝ) :
    hadamardPrintedKernel t s α = Real.Gamma α * t * |Real.log (t / s)| ^ (1 - α) := by
  rw [hadamardPrintedKernel]

/-- Counterexample on $[1, e^2]$ at $t = e$, $s = e^{1 / 2}$, $\alpha = 1$: the printed $t$-factor
kernel in Specialization `(B)` does not equal `genKernel Real.log`. -/
theorem hadamardPrintedKernel_ne_genKernel :
    hadamardPrintedKernel (Real.exp 1) (Real.exp (1 / 2)) 1 ≠
      genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))
        (Real.exp 1) (Real.exp (1 / 2)) 1 := by
  rw [hadamardPrintedKernel_def, genKernel_log (Real.exp_pos 1) (Real.exp_pos (1 / 2)) 1]
  simp only [sub_self, Real.rpow_zero, Real.Gamma_one, one_mul, mul_one]
  exact (Real.exp_strictMono (by norm_num : (1 / 2 : ℝ) < 1)).ne'

/-- Counterexample on $[1, e^2]$ ($1 \le a < b$ with $\log > 0$ on $(1, e^2]$) at $t = e \in
(1, e^2)$, $\alpha = 1$, and $f = 1$: `genFractionalIntegralLeft` with `hadamardPrintedKernel`
evaluates to $(e - 1) / e$, whereas `hadamardIntegralLeft` evaluates to $1$, and
$(e - 1) / e \ne 1$. -/
theorem genFractionalIntegralLeft_hadamardPrintedKernel_ne_hadamardIntegralLeft :
    genFractionalIntegralLeft hadamardPrintedKernel 1 1 (fun _ ↦ 1) (Real.exp 1) =
        (Real.exp 1 - 1) / Real.exp 1 ∧
      hadamardIntegralLeft 1 1 (fun _ ↦ 1) (Real.exp 1) = 1 ∧
      genFractionalIntegralLeft hadamardPrintedKernel 1 1 (fun _ ↦ 1) (Real.exp 1) ≠
        hadamardIntegralLeft 1 1 (fun _ ↦ 1) (Real.exp 1) := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hprinted :
      genFractionalIntegralLeft hadamardPrintedKernel 1 1 (fun _ ↦ 1) (Real.exp 1) =
        (Real.exp 1 - 1) / Real.exp 1 := by
    rw [genFractionalIntegralLeft_eq_intervalIntegral he1]
    have hcongr :
        (∫ s in (1 : ℝ)..Real.exp 1, 1 / hadamardPrintedKernel (Real.exp 1) s 1) =
          ∫ _ in (1 : ℝ)..Real.exp 1, (Real.exp 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [hadamardPrintedKernel_def]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  have hhad : hadamardIntegralLeft 1 1 (fun _ ↦ 1) (Real.exp 1) = 1 := by
    rw [hadamardIntegralLeft_eq_intervalIntegral he1, Real.Gamma_one, inv_one, one_mul]
    have hcongr :
        (∫ s in (1 : ℝ)..Real.exp 1, (Real.log (Real.exp 1 / s)) ^ ((1 : ℝ) - 1) * (1 / s)) =
          ∫ s in (1 : ℝ)..Real.exp 1, s⁻¹ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [one_div]
    rw [hcongr, integral_inv_of_pos zero_lt_one (Real.exp_pos 1), div_one, Real.log_exp]
  refine ⟨hprinted, hhad, ?_⟩
  rw [hprinted, hhad]
  intro hEq
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hmul : Real.exp 1 - 1 = 1 * Real.exp 1 := (div_eq_iff he_ne).mp hEq
  linarith

/-- Specialization `(C)` left-endpoint identity: for any $g$ monotone on $[a, b]$ and $t \in
[a, b]$, `genFractionalIntegralLeft` with $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recovers
`kmsIntegralLeft`. -/
theorem genFractionalIntegralLeft_eq_kmsIntegralLeft {g : ℝ → ℝ} {a b t : ℝ}
    (hg : MonotoneOn g (Icc a b)) (ht : t ∈ Icc a b) (α : ℝ) (f : ℝ → ℝ) :
    genFractionalIntegralLeft (genKernel g (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a f t =
      kmsIntegralLeft g α a f t := by
  rw [genFractionalIntegralLeft_def, kmsIntegralLeft_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hgts : 0 ≤ g t - g s := sub_nonneg.mpr (hg hs_mem ht hs.2.le)
  rw [genKernel_def, abs_of_nonneg hgts, div_div_eq_mul_div]
  ring

/-- Specialization `(C)` right-endpoint identity: for any $g$ monotone on $[a, b]$ and $t \in
[a, b]$, `genFractionalIntegralRight` with $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recovers
`kmsIntegralRight`. -/
theorem genFractionalIntegralRight_eq_kmsIntegralRight {g : ℝ → ℝ} {a b t : ℝ}
    (hg : MonotoneOn g (Icc a b)) (ht : t ∈ Icc a b) (α : ℝ) (f : ℝ → ℝ) :
    genFractionalIntegralRight (genKernel g (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α b f t =
      kmsIntegralRight g α b f t := by
  rw [genFractionalIntegralRight_def, kmsIntegralRight_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_mem : s ∈ Icc a b := ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hgst : 0 ≤ g s - g t := sub_nonneg.mpr (hg ht hs_mem hs.1.le)
  rw [genKernel_def, abs_sub_comm, abs_of_nonneg hgst, div_div_eq_mul_div]
  ring

/-! ### Section 3.3: Generalized Fractional Derivatives -/

/-- Generalized fractional derivative of order $\alpha$ anchored at $a^+$ (integrating over
$(a, t)$, denoted $D_{T, a^+}^\alpha f(t)$ in the source paper):
$\frac{1}{g'(t)} \frac{\mathrm{d}}{\mathrm{d}t}(J_{T, a^+}^{1 - \alpha} f)(t)$. -/
noncomputable def genFractionalDerivLeft
    (g : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv g t)⁻¹ * deriv (genFractionalIntegralLeft T (1 - α) a f) t

/-- Definitional unfolding of `genFractionalDerivLeft`. -/
lemma genFractionalDerivLeft_def
    (g : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalDerivLeft g T α a f t =
      (deriv g t)⁻¹ * deriv (genFractionalIntegralLeft T (1 - α) a f) t := by
  rw [genFractionalDerivLeft]

/-- Generalized fractional derivative of order $\alpha$ anchored at $b^-$ (integrating over
$(t, b)$, denoted $D_{T, b^-}^\alpha f(t)$ in the source paper):
$-\frac{1}{g'(t)} \frac{\mathrm{d}}{\mathrm{d}t}(J_{T, b^-}^{1 - \alpha} f)(t)$. -/
noncomputable def genFractionalDerivRight
    (g : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv g t)⁻¹ * deriv (genFractionalIntegralRight T (1 - α) b f) t

/-- Definitional unfolding of `genFractionalDerivRight`. -/
lemma genFractionalDerivRight_def
    (g : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalDerivRight g T α b f t =
      -(deriv g t)⁻¹ * deriv (genFractionalIntegralRight T (1 - α) b f) t := by
  rw [genFractionalDerivRight]

/-- Specialization `(A)` for generalized fractional derivatives: $g = \mathrm{id}$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recover `rlDerivLeft`. -/
theorem genFractionalDerivLeft_id_eq_rlDerivLeft (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalDerivLeft id (genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a f t =
      rlDerivLeft α a f t := by
  rw [genFractionalDerivLeft_def, rlDerivLeft_def, deriv_id, inv_one, one_mul]
  congr 1
  ext u
  exact genFractionalIntegralLeft_id_eq_rlIntegralLeft (1 - α) a f u

/-- Specialization `(A)` for generalized fractional derivatives: $g = \mathrm{id}$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recover `rlDerivRight`. -/
theorem genFractionalDerivRight_id_eq_rlDerivRight (α b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalDerivRight id (genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α b f t =
      rlDerivRight α b f t := by
  rw [genFractionalDerivRight_def, rlDerivRight_def, deriv_id, inv_one, neg_one_mul]
  congr 2
  ext u
  exact genFractionalIntegralRight_id_eq_rlIntegralRight (1 - α) b f u

/-- Specialization `(B)` for generalized fractional derivatives: when $0 \le a$, $g = \log$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recover `hadamardDerivLeft`. -/
theorem genFractionalDerivLeft_log_eq_hadamardDerivLeft
    {a : ℝ} (ha : 0 ≤ a) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    genFractionalDerivLeft Real.log
        (genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a f t =
      hadamardDerivLeft α a f t := by
  rw [genFractionalDerivLeft_def, hadamardDerivLeft_def, Real.deriv_log, inv_inv]
  congr 2
  ext u
  exact genFractionalIntegralLeft_log_eq_hadamardIntegralLeft ha (1 - α) f u

/-- Specialization `(B)` for generalized fractional derivatives: when $0 < t$, $g = \log$ and
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ recover `hadamardDerivRight`. -/
theorem genFractionalDerivRight_log_eq_hadamardDerivRight
    {t : ℝ} (ht : 0 < t) (α b : ℝ) (f : ℝ → ℝ) :
    genFractionalDerivRight Real.log
        (genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α b f t =
      hadamardDerivRight α b f t := by
  rw [genFractionalDerivRight_def, hadamardDerivRight_def, Real.deriv_log, inv_inv]
  congr 1
  have hev :
      genFractionalIntegralRight
          (genKernel Real.log (fun x β ↦ Real.Gamma β * x ^ (1 - β))) (1 - α) b f =ᶠ[𝓝 t]
        hadamardIntegralRight (1 - α) b f := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact genFractionalIntegralRight_log_eq_hadamardIntegralRight hu (1 - α) b f
  exact hev.deriv_eq

/-! ### Section 3.4: Kernel Normalization, Jacobian Identity, and Normalized Probability Measure -/

/-- Normalization constant
$\mathbb{T}(\alpha) = \int_{(c, d)} \frac{1}{T(d, s, \alpha)}\,\mathrm{d}s$ used in the fractional
Jensen–Mercer inequalities of Section 4. -/
noncomputable def genKernelNorm (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) : ℝ :=
  ∫ s in Ioo c d, 1 / T d s α

/-- Definitional unfolding of `genKernelNorm`. -/
lemma genKernelNorm_def (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    genKernelNorm T c d α = ∫ s in Ioo c d, 1 / T d s α := by
  rw [genKernelNorm]

/-- Closed-interval integral representation of `genKernelNorm`. -/
theorem genKernelNorm_eq_integral_Icc (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    genKernelNorm T c d α = ∫ s in Icc c d, 1 / T d s α := by
  rw [genKernelNorm_def, integral_Icc_eq_integral_Ioo]

/-- Pointwise simplification of `genKernel g G d s α` on $s \in (c, d)$ under strict positivity of
$g'$ on $(c, d)$. -/
theorem genKernel_right_endpoint_of_mem_Ioo {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d s α : ℝ}
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ u ∈ Ioo c d, 0 < deriv g u)
    (hs : s ∈ Ioo c d) :
    genKernel g G d s α = G (g d - g s) α / deriv g s := by
  have hmono := strictMonoOn_of_deriv_pos_Ioo hg_cont hg_pos
  have hlt : g s < g d :=
    hmono ⟨hs.1.le, hs.2.le⟩ ⟨hs.1.le.trans hs.2.le, le_rfl⟩ hs.2
  rw [genKernel_def, abs_of_pos (sub_pos.mpr hlt)]

/-- Pointwise simplification of $1 / T(d, s, \alpha)$ on $s \in (c, d)$ as
$g'(s) / G(g(d) - g(s), \alpha)$. -/
theorem one_div_genKernel_right_endpoint_of_mem_Ioo {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d s α : ℝ}
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ u ∈ Ioo c d, 0 < deriv g u)
    (hs : s ∈ Ioo c d) :
    1 / genKernel g G d s α = deriv g s / G (g d - g s) α := by
  rw [genKernel_right_endpoint_of_mem_Ioo hg_cont hg_pos hs, one_div_div]

/-- Strict positivity of `genKernel g G d s α` and $1 / \mathrm{genKernel}\ g\ G\ d\ s\ \alpha$ for
$s \in (c, d)$. -/
theorem genKernel_pos_of_mem_Ioo {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d s α : ℝ}
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ u ∈ Ioo c d, 0 < deriv g u)
    (hG_pos : ∀ x ∈ Ioc 0 (g d - g c), 0 < G x α)
    (hs : s ∈ Ioo c d) :
    0 < genKernel g G d s α ∧ 0 < 1 / genKernel g G d s α := by
  have hmono := strictMonoOn_of_deriv_pos_Ioo hg_cont hg_pos
  have hcd : c < d := hs.1.trans hs.2
  have hcs : g c < g s := hmono ⟨le_rfl, hcd.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
  have hsd : g s < g d := hmono ⟨hs.1.le, hs.2.le⟩ ⟨hcd.le, le_rfl⟩ hs.2
  have hx : g d - g s ∈ Ioc 0 (g d - g c) := ⟨sub_pos.mpr hsd, by linarith⟩
  have hT : 0 < genKernel g G d s α := by
    rw [genKernel_right_endpoint_of_mem_Ioo hg_cont hg_pos hs]
    exact div_pos (hG_pos _ hx) (hg_pos s hs)
  exact ⟨hT, one_div_pos.mpr hT⟩

/-- One-dimensional Jacobian integrability equivalence for $s \mapsto g(d) - g(s)$ on $(c, d)$:
$1 / T(d, s, \alpha)$ is integrable on $(c, d)$ if and only if $1 / G(x, \alpha)$ is integrable on
$(0, g(d) - g(c))$. -/
theorem integrableOn_one_div_genKernel_iff {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_diff : ∀ s ∈ Ioo c d, DifferentiableAt ℝ g s)
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s) :
    IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d) ↔
      IntegrableOn (fun x ↦ 1 / G x α) (Ioo 0 (g d - g c)) := by
  have hcongr :
      IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d) ↔
        IntegrableOn (fun s ↦ deriv g s * (1 / G (g d - g s) α)) (Ioo c d) := by
    refine integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [one_div_genKernel_right_endpoint_of_mem_Ioo hg_cont hg_pos hs, div_eq_mul_one_div]
  rw [hcongr, ← integrableOn_Icc_iff_integrableOn_Ioo, ← integrableOn_Icc_iff_integrableOn_Ioo]
  have hneg :
      IntegrableOn (fun s ↦ deriv g s * (1 / G (g d - g s) α)) (Icc c d) ↔
        IntegrableOn (fun s ↦ (-deriv g s) • (1 / G (g d - g s) α)) (Icc c d) := by
    constructor <;> intro h
    · simpa [smul_eq_mul, neg_mul] using h.neg
    · simpa [smul_eq_mul, neg_mul] using h.neg
  rw [hneg]
  have hderiv_sub : ∀ s ∈ Ioo c d, HasDerivAt (fun u ↦ g d - g u) (-deriv g s) s := by
    intro s hs
    have hd := (hasDerivAt_const s (g d)).sub (hg_diff s hs).hasDerivAt
    rw [zero_sub] at hd
    exact hd
  have hjac :=
    MeasureTheory.integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos
      (f := fun s ↦ g d - g s) (f' := fun s ↦ -deriv g s) (g := fun x ↦ 1 / G x α)
      (continuousOn_const.sub hg_cont) hderiv_sub
      (fun s hs ↦ neg_nonpos.mpr (hg_pos s hs).le) hcd.le
  simpa [sub_self] using hjac

/-- One-dimensional Jacobian normalization identity:
$\mathbb{T}(\alpha) = \int_{(c, d)} \frac{1}{T(d, s, \alpha)}\,\mathrm{d}s =
\int_{(0, g(d) - g(c))} \frac{1}{G(x, \alpha)}\,\mathrm{d}x$. -/
theorem genKernelNorm_eq_integral_one_div_G {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_diff : ∀ s ∈ Ioo c d, DifferentiableAt ℝ g s)
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s) :
    genKernelNorm (genKernel g G) c d α = ∫ x in Ioo 0 (g d - g c), 1 / G x α := by
  rw [genKernelNorm_def]
  have hcongr :
      (∫ s in Ioo c d, 1 / genKernel g G d s α) =
        ∫ s in Ioo c d, deriv g s * (1 / G (g d - g s) α) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [one_div_genKernel_right_endpoint_of_mem_Ioo hg_cont hg_pos hs, div_eq_mul_one_div]
  rw [hcongr, ← integral_Icc_eq_integral_Ioo]
  have hderiv_sub : ∀ s ∈ Ioo c d, HasDerivAt (fun u ↦ g d - g u) (-deriv g s) s := by
    intro s hs
    have hd := (hasDerivAt_const s (g d)).sub (hg_diff s hs).hasDerivAt
    rw [zero_sub] at hd
    exact hd
  have hjac :=
    MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonpos
      (f := fun s ↦ g d - g s) (f' := fun s ↦ -deriv g s) (g := fun x ↦ 1 / G x α)
      (continuousOn_const.sub hg_cont) hderiv_sub
      (fun s hs ↦ neg_nonpos.mpr (hg_pos s hs).le) hcd.le
  have hneg :
      (∫ s in Icc c d, (-deriv g s) • (1 / G (g d - g s) α)) =
        -∫ s in Icc c d, deriv g s * (1 / G (g d - g s) α) := by
    simp_rw [smul_eq_mul, neg_mul, integral_neg]
  rw [hneg, sub_self] at hjac
  have heq :
      (∫ s in Icc c d, deriv g s * (1 / G (g d - g s) α)) =
        ∫ u in Icc 0 (g d - g c), 1 / G u α := neg_injective hjac
  rw [heq, integral_Icc_eq_integral_Ioo]

/-- Strict positivity of `genKernelNorm T c d α` whenever $c < d$, $T(d, s, \alpha) > 0$ on
$(c, d)$, and $1 / T(d, s, \alpha)$ is integrable on $(c, d)$. -/
theorem genKernelNorm_pos_of_pos {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d)) :
    0 < genKernelNorm T c d α := by
  rw [genKernelNorm_def]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo c d)] fun s ↦ 1 / T d s α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (one_div_pos.mpr (hT_pos s hs)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (fun s ↦ 1 / T d s α) ∩ Ioo c d = Ioo c d := by
    ext s
    simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    exact fun hs ↦ (one_div_pos.mpr (hT_pos s hs)).ne'
  rw [hsupp, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)

/-- Strict positivity of `genKernelNorm (genKernel g G) c d α` under the kernel hypotheses on
$[c, d]$ and integrability of $1 / T(d, s, \alpha)$ on $(c, d)$. -/
theorem genKernelNorm_pos {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s)
    (hG_pos : ∀ x ∈ Ioc 0 (g d - g c), 0 < G x α)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    0 < genKernelNorm (genKernel g G) c d α :=
  genKernelNorm_pos_of_pos hcd
    (fun _ hs ↦ (genKernel_pos_of_mem_Ioo hg_cont hg_pos hG_pos hs).1) hint

/-- Normalized probability measure on $\mathbb{R}$ supported on $(c, d)$ with density
$s \mapsto (\mathbb{T}(\alpha))^{-1} / T(d, s, \alpha)$ against Lebesgue measure restricted to
$(c, d)$. -/
noncomputable def genKernelProbMeasure (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo c d)).withDensity
    (fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α))

/-- Definitional unfolding of `genKernelProbMeasure`. -/
lemma genKernelProbMeasure_def (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    genKernelProbMeasure T c d α =
      (volume.restrict (Ioo c d)).withDensity
        (fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α)) := by
  rw [genKernelProbMeasure]

/-- Almost every point under `genKernelProbMeasure T c d α` lies in $(c, d)$ (and hence in
$[c, d]$). -/
theorem ae_mem_Ioo_genKernelProbMeasure (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    ∀ᵐ s ∂genKernelProbMeasure T c d α, s ∈ Ioo c d := by
  rw [genKernelProbMeasure_def, ae_iff]
  refine withDensity_absolutelyContinuous (volume.restrict (Ioo c d)) _ ?_
  rw [← ae_iff]
  exact ae_restrict_mem measurableSet_Ioo

/-- Almost every point under `genKernelProbMeasure T c d α` lies in $[c, d]$. -/
theorem ae_mem_Icc_genKernelProbMeasure (T : ℝ → ℝ → ℝ → ℝ) (c d α : ℝ) :
    ∀ᵐ s ∂genKernelProbMeasure T c d α, s ∈ Icc c d :=
  (ae_mem_Ioo_genKernelProbMeasure T c d α).mono fun _ hs ↦ Ioo_subset_Icc_self hs

/-- `genKernelProbMeasure T c d α` is a probability measure whenever $c < d$,
$T(d, s, \alpha) > 0$ on $(c, d)$, and $1 / T(d, s, \alpha)$ is integrable on $(c, d)$. -/
theorem isProbabilityMeasure_genKernelProbMeasure_of_pos {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d)) :
    IsProbabilityMeasure (genKernelProbMeasure T c d α) := by
  have hnorm_pos : 0 < genKernelNorm T c d α := genKernelNorm_pos_of_pos hcd hT_pos hint
  constructor
  rw [genKernelProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfun :
      (fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α)) =
        fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ * (1 / T d s α)) := by
    ext s
    rw [div_eq_mul_one_div]
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (genKernelNorm T c d α)⁻¹)]
  · rw [MeasureTheory.integral_const_mul, ← genKernelNorm_def, inv_mul_cancel₀ hnorm_pos.ne',
      ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (one_div_pos.mpr (hT_pos s hs)).le

/-- `genKernelProbMeasure (genKernel g G) c d α` is a probability measure under the kernel
hypotheses on $[c, d]$ and integrability of $1 / T(d, s, \alpha)$ on $(c, d)$. -/
theorem isProbabilityMeasure_genKernelProbMeasure {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s)
    (hG_pos : ∀ x ∈ Ioc 0 (g d - g c), 0 < G x α)
    (hint : IntegrableOn (fun s ↦ 1 / genKernel g G d s α) (Ioo c d)) :
    IsProbabilityMeasure (genKernelProbMeasure (genKernel g G) c d α) :=
  isProbabilityMeasure_genKernelProbMeasure_of_pos hcd
    (fun _ hs ↦ (genKernel_pos_of_mem_Ioo hg_cont hg_pos hG_pos hs).1) hint

/-- Any strongly measurable function $h$ on $[c, d]$ taking values in $[A, B]$ on $(c, d)$ satisfies
$h(s) / T(d, s, \alpha) \in L^1[c, d]$ whenever $T(d, s, \alpha) > 0$ on $(c, d)$ and
$1 / T(d, s, \alpha)$ is integrable on $(c, d)$. -/
theorem integrableOn_div_genKernel_of_mem_Icc {T : ℝ → ℝ → ℝ → ℝ} {c d α A B : ℝ} {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc c d)))
    (hh_mem : ∀ s ∈ Ioo c d, h s ∈ Icc A B)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d)) :
    IntegrableOn (fun s ↦ h s / T d s α) (Icc c d) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  let C : ℝ := max |A| |B|
  have hdom : IntegrableOn (fun s ↦ C * (1 / T d s α)) (Ioo c d) := hint.const_mul C
  have hmeas_prod :
      AEStronglyMeasurable (fun s ↦ h s * (1 / T d s α)) (volume.restrict (Ioo c d)) :=
    (hh_meas.mono_set Ioo_subset_Icc_self).mul hint.aestronglyMeasurable
  have heq : (fun s ↦ h s / T d s α) = fun s ↦ h s * (1 / T d s α) := by
    ext s; rw [div_eq_mul_one_div]
  rw [heq]
  refine hdom.mono' hmeas_prod ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have habs_h : |h s| ≤ C := abs_le_max_abs_abs (hh_mem s hs).1 (hh_mem s hs).2
  have hpos : 0 < 1 / T d s α := one_div_pos.mpr (hT_pos s hs)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right habs_h hpos.le

private lemma aemeasurable_genKernelDensity {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ}
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d)) :
    AEMeasurable (fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α))
      (volume.restrict (Ioo c d)) := by
  have hsm :
      AEStronglyMeasurable (fun s ↦ (genKernelNorm T c d α)⁻¹ * (1 / T d s α))
        (volume.restrict (Ioo c d)) :=
    (hint.const_mul (genKernelNorm T c d α)⁻¹).aestronglyMeasurable
  have heq :
      (fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α)) =
        fun s ↦ ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ * (1 / T d s α)) := by
    ext s; rw [div_eq_mul_one_div]
  rw [heq]
  exact hsm.aemeasurable.ennreal_ofReal

/-- Integrability with respect to `genKernelProbMeasure T c d α` is equivalent to weighted
integrability of $h(s) / T(d, s, \alpha)$ on $[c, d]$ (and on $(c, d)$). -/
theorem integrable_genKernelProbMeasure_iff {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ} {h : ℝ → ℝ}
    (hcd : c < d)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d)) :
    Integrable h (genKernelProbMeasure T c d α) ↔
      IntegrableOn (fun s ↦ h s / T d s α) (Icc c d) := by
  have hnorm_pos : 0 < genKernelNorm T c d α := genKernelNorm_pos_of_pos hcd hT_pos hint
  rw [genKernelProbMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_genKernelDensity hint)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integrableOn_Icc_iff_integrableOn_Ioo]
  have hcongr :
      IntegrableOn
          (fun s ↦ (ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α)).toReal • h s)
          (Ioo c d) ↔
        IntegrableOn (fun s ↦ (genKernelNorm T c d α)⁻¹ * (h s / T d s α)) (Ioo c d) := by
    refine integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hpos : 0 ≤ (genKernelNorm T c d α)⁻¹ / T d s α :=
      div_nonneg (inv_nonneg.mpr hnorm_pos.le) (hT_pos s hs).le
    rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
    ring
  change IntegrableOn
      (fun s ↦ (ENNReal.ofReal ((genKernelNorm T c d α)⁻¹ / T d s α)).toReal • h s)
      (Ioo c d) ↔ _
  rw [hcongr]
  constructor
  · intro h1
    have hmul :
        IntegrableOn
          (fun s ↦ genKernelNorm T c d α * ((genKernelNorm T c d α)⁻¹ * (h s / T d s α)))
          (Ioo c d) := h1.const_mul (genKernelNorm T c d α)
    refine (integrableOn_congr_fun (fun s _ ↦ ?_) measurableSet_Ioo).mp hmul
    exact mul_inv_cancel_left₀ hnorm_pos.ne' (h s / T d s α)
  · exact fun h1 ↦ h1.const_mul (genKernelNorm T c d α)⁻¹

/-- Bochner integral against `genKernelProbMeasure T c d α` equals the normalized fractional
integral $(\mathbb{T}(\alpha))^{-1} \int_{[c, d]} \frac{h(s)}{T(d, s, \alpha)}\,\mathrm{d}s$. -/
theorem integral_genKernelProbMeasure {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    (h : ℝ → ℝ) :
    ∫ s, h s ∂genKernelProbMeasure T c d α =
      (genKernelNorm T c d α)⁻¹ * ∫ s in Icc c d, h s / T d s α := by
  have hnorm_pos : 0 < genKernelNorm T c d α := genKernelNorm_pos_of_pos hcd hT_pos hint
  rw [genKernelProbMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_genKernelDensity hint)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hpos : 0 ≤ (genKernelNorm T c d α)⁻¹ / T d s α :=
    div_nonneg (inv_nonneg.mpr hnorm_pos.le) (hT_pos s hs).le
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
  ring

/-- Open-interval variant of `integral_genKernelProbMeasure`: Bochner integral against
`genKernelProbMeasure T c d α` equals $(\mathbb{T}(\alpha))^{-1} \cdot J_{T, c^+}^\alpha h(d)$. -/
theorem integral_genKernelProbMeasure_eq_genFractionalIntegralLeft {T : ℝ → ℝ → ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d)
    (hT_pos : ∀ s ∈ Ioo c d, 0 < T d s α)
    (hint : IntegrableOn (fun s ↦ 1 / T d s α) (Ioo c d))
    (h : ℝ → ℝ) :
    ∫ s, h s ∂genKernelProbMeasure T c d α =
      (genKernelNorm T c d α)⁻¹ * genFractionalIntegralLeft T α c h d := by
  rw [integral_genKernelProbMeasure hcd hT_pos hint h, genFractionalIntegralLeft_eq_integral_Icc]

/-- Explicit normalization evaluation for the power-Gamma kernel
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$ across all $\alpha > 0$: $1 / T(d, s, \alpha)$ is
integrable on $(c, d)$ and
$\mathbb{T}(\alpha) = \frac{(g(d) - g(c))^\alpha}{\Gamma(\alpha + 1)}$. -/
theorem integrableOn_and_genKernelNorm_rlPower {g : ℝ → ℝ} {c d α : ℝ}
    (hcd : c < d) (hα : 0 < α)
    (hg_cont : ContinuousOn g (Icc c d))
    (hg_diff : ∀ s ∈ Ioo c d, DifferentiableAt ℝ g s)
    (hg_pos : ∀ s ∈ Ioo c d, 0 < deriv g s) :
    IntegrableOn
        (fun s ↦ 1 / genKernel g (fun x β ↦ Real.Gamma β * x ^ (1 - β)) d s α) (Ioo c d) ∧
      genKernelNorm (genKernel g (fun x β ↦ Real.Gamma β * x ^ (1 - β))) c d α =
        (g d - g c) ^ α / Real.Gamma (α + 1) := by
  have hmono := strictMonoOn_of_deriv_pos_Ioo hg_cont hg_pos
  have hM : 0 < g d - g c := sub_pos.mpr (hmono ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd)
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioo 0 (g d - g c)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hM.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hcongr_eq :
      EqOn (fun x : ℝ ↦ 1 / (Real.Gamma α * x ^ (1 - α)))
        (fun x : ℝ ↦ (Real.Gamma α)⁻¹ * x ^ (α - 1)) (Ioo 0 (g d - g c)) := by
    intro x hx
    change 1 / (Real.Gamma α * x ^ (1 - α)) = (Real.Gamma α)⁻¹ * x ^ (α - 1)
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx.1.le]
    ring
  have hint_G : IntegrableOn (fun x ↦ 1 / (Real.Gamma α * x ^ (1 - α))) (Ioo 0 (g d - g c)) :=
    (integrableOn_congr_fun hcongr_eq measurableSet_Ioo).mpr
      (hrpow_int.const_mul (Real.Gamma α)⁻¹)
  refine ⟨(integrableOn_one_div_genKernel_iff hcd hg_cont hg_diff hg_pos).mpr hint_G, ?_⟩
  rw [genKernelNorm_eq_integral_one_div_G hcd hg_cont hg_diff hg_pos,
    setIntegral_congr_fun measurableSet_Ioo hcongr_eq, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
    Real.Gamma_add_one hα.ne']
  ring

/-- Non-vacuity of `MemGenFractionalL1`: every continuous function $f$ on $[a, b]$ belongs to
$L_T^1[a, b]$ for the Riemann–Liouville kernel ($g = \mathrm{id}$,
$G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$) at any $\alpha > 0$. -/
theorem ContinuousOn.memGenFractionalL1_id {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : ContinuousOn f (Icc a b)) :
    MemGenFractionalL1
      (genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β))) α a b f := by
  refine ⟨hf.aestronglyMeasurable measurableSet_Icc, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hrl : MeasureTheory.RiemannLiouvilleIntegrable α a (fun s ↦ |f s|) t :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
        (hf.norm.mono (Icc_subset_Icc_right ht.2))
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
    refine (integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioo).mp hrl
    have hts : 0 < t - s := sub_pos.mpr hs.2
    simp only [smul_eq_mul, genKernel_id, abs_of_pos hts]
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hts.le]
    ring
  · have hf_ref : ContinuousOn (fun s ↦ |f (a + b - s)|) (Icc a (a + b - t)) := by
      refine hf.norm.comp ((continuous_const.sub continuous_id).continuousOn) fun s hs ↦ ?_
      exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
    have hrl : MeasureTheory.RiemannLiouvilleIntegrableRight α b (fun s ↦ |f s|) t :=
      (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub
        α a b (fun s ↦ |f s|) t).mpr
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hf_ref)
    rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff] at hrl
    refine (integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioo).mp hrl
    have hst : 0 < s - t := sub_pos.mpr hs.1
    change ((s - t) ^ (α - 1) / Real.Gamma α) * |f s| =
      |f s| / genKernel id (fun x β ↦ Real.Gamma β * x ^ (1 - β)) t s α
    rw [genKernel_id, abs_sub_comm, abs_of_pos hst, show α - 1 = -(1 - α) by ring,
      Real.rpow_neg hst.le]
    ring

end Papers.arxiv_2202_03145
