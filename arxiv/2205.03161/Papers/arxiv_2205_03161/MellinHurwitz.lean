module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral

/-!
# Fourier Sine/Cosine Transforms, Mellin--Hurwitz Integrals, and Ramanujan Integrals

This module formalizes the half-line Fourier sine and cosine transforms, Ramanujan's definite
Bose--Einstein integrals, the Hurwitz zeta Dirichlet series $\zeta(\mu, z) = \sum_{k=0}^\infty
(k + z)^{-\mu}$, the Mellin--Bose--Einstein integral evaluations, and their special values at
$\mu = 2$ from Section 1 of S. A. Dar, M. Kamarujjama, and R. B. Paris, `arXiv:2205.03161v1`.

## Main declarations

* `Papers.arxiv_2205_03161.fourierSineTransform`,
  `Papers.arxiv_2205_03161.fourierCosineTransform`,
  `Papers.arxiv_2205_03161.realFourierSineTransform`,
  `Papers.arxiv_2205_03161.realFourierCosineTransform`: infinite
  Fourier sine and cosine transforms over $(0, \infty)$, with `_def` unfolding lemmas and
  real-to-complex compatibility (`Papers.arxiv_2205_03161.ofReal_realFourierSineTransform`,
  `Papers.arxiv_2205_03161.ofReal_realFourierCosineTransform`).
* `Papers.arxiv_2205_03161.ramanujanSineIntegral`,
  `Papers.arxiv_2205_03161.ramanujanCosineIntegral`,
  `Papers.arxiv_2205_03161.realRamanujanSineIntegral`,
  `Papers.arxiv_2205_03161.realRamanujanCosineIntegral`:
  Ramanujan's definite integrals $\phi_{S,C}(m, n)$, with `_def` unfolding lemmas, real-to-complex
  compatibility (`Papers.arxiv_2205_03161.ofReal_realRamanujanSineIntegral`,
  `Papers.arxiv_2205_03161.ofReal_realRamanujanCosineIntegral`), and Fourier transform bridges for
  real $n$.
* `Papers.arxiv_2205_03161.hurwitzDirichlet`: the Hurwitz zeta Dirichlet series
  $\sum_{k=0}^\infty (k + z)^{-\mu}$, with
  `Papers.arxiv_2205_03161.summable_norm_hurwitzDirichlet_term`,
  `Papers.arxiv_2205_03161.hasSum_hurwitzDirichlet`, and the trigamma bridge
  `Papers.arxiv_2205_03161.hurwitzDirichlet_two_eq_polygamma_one`.
* `Papers.arxiv_2205_03161.integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi`,
  `Papers.arxiv_2205_03161.integral_cpow_mul_cos_div_exp_sub_one_Ioi`,
  `Papers.arxiv_2205_03161.integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi`,
  `Papers.arxiv_2205_03161.integral_cpow_mul_sin_div_exp_sub_one_Ioi`: integrability and
  closed-form Hurwitz
  Dirichlet evaluations of  $\int_0^\infty x^{\mu - 1} \cos(b x) / (e^{a x} - 1)\,dx$ and
  $\int_0^\infty x^{\mu - 1} \sin(b x) / (e^{a x} - 1)\,dx$ for $|\mathrm{Im}(b)| < \mathrm{Re}(a)$,
  together with divergence sharpness witnesses
  `Papers.arxiv_2205_03161.not_integrableOn_cos_div_exp_sub_one_of_le_im` and
  `Papers.arxiv_2205_03161.not_integrableOn_cos_pi_div_exp_two_pi_sub_one`.
* `Papers.arxiv_2205_03161.ramanujanCosineIntegral_one`,
  `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_one`,
  `Papers.arxiv_2205_03161.ramanujanSineIntegral_one`,
  `Papers.arxiv_2205_03161.ramanujanSineIntegral_one_eq_polygamma`,
  `Papers.arxiv_2205_03161.realRamanujanSineIntegral_one`: exact evaluations at $m = 1$ ($\mu =
  2$) in terms
  of elementary rational-hyperbolic functions and the trigamma function $\psi' = \psi^{(1)}$.

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Section 1):
  - `(1.6)` (line 96): `Papers.arxiv_2205_03161.fourierSineTransform`,
    `Papers.arxiv_2205_03161.fourierCosineTransform`,
    `Papers.arxiv_2205_03161.realFourierSineTransform`,
    `Papers.arxiv_2205_03161.realFourierCosineTransform`,
    `Papers.arxiv_2205_03161.ofReal_realFourierSineTransform`,
    `Papers.arxiv_2205_03161.ofReal_realFourierCosineTransform`.
  - Mellin--Hurwitz Bose--Einstein transforms (lines 98--102):
    `Papers.arxiv_2205_03161.hurwitzDirichlet`,
    `Papers.arxiv_2205_03161.summable_norm_hurwitzDirichlet_term`,
    `Papers.arxiv_2205_03161.hasSum_hurwitzDirichlet`,
    `Papers.arxiv_2205_03161.hurwitzDirichlet_two_eq_polygamma_one`,
    `Papers.arxiv_2205_03161.integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.integral_cpow_mul_cos_div_exp_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.integral_cpow_mul_sin_div_exp_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.not_integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi_of_le_im`,
    `Papers.arxiv_2205_03161.not_integrableOn_cos_div_exp_sub_one_of_le_im`,
    `Papers.arxiv_2205_03161.not_integrableOn_cos_pi_div_exp_two_pi_sub_one`.
  - `(1.7a)` (line 104): `Papers.arxiv_2205_03161.ramanujanCosineIntegral_one`,
    `Papers.arxiv_2205_03161.integral_mul_cos_pi_div_exp_two_pi_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_one`,
    `Papers.arxiv_2205_03161.real_integral_mul_cos_pi_div_exp_two_pi_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.ramanujanCosineIntegral_one_zero`,
    `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_one_zero`.
  - `(1.7b)` (line 108): `Papers.arxiv_2205_03161.ramanujanSineIntegral_one`,
    `Papers.arxiv_2205_03161.ramanujanSineIntegral_one_eq_polygamma`,
    `Papers.arxiv_2205_03161.integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi_eq_polygamma`,
    `Papers.arxiv_2205_03161.ramanujanSineIntegral_one_ofReal`,
    `Papers.arxiv_2205_03161.integral_mul_sin_pi_ofReal_div_exp_two_pi_sub_one_Ioi`,
    `Papers.arxiv_2205_03161.realRamanujanSineIntegral_one`,
    `Papers.arxiv_2205_03161.real_integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi`.
  - `(1.9)` (line 122): `Papers.arxiv_2205_03161.ramanujanSineIntegral`,
    `Papers.arxiv_2205_03161.ramanujanCosineIntegral`,
    `Papers.arxiv_2205_03161.realRamanujanSineIntegral`,
    `Papers.arxiv_2205_03161.realRamanujanCosineIntegral`,
    `Papers.arxiv_2205_03161.ofReal_realRamanujanSineIntegral`,
    `Papers.arxiv_2205_03161.ofReal_realRamanujanCosineIntegral`,
    `Papers.arxiv_2205_03161.ramanujanSineIntegral_ofReal_eq_fourierSineTransform`,
    `Papers.arxiv_2205_03161.ramanujanCosineIntegral_ofReal_eq_fourierCosineTransform`,
    `Papers.arxiv_2205_03161.realRamanujanSineIntegral_eq_realFourierSineTransform`,
    `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_eq_realFourierCosineTransform`.

## Formalization Notes

* `arXiv:2205.03161v1`, Section 1, lines 98--102: the prose condition $\mathrm{Re}(z) > 0$ and
  $\mathrm{Re}(b) > 0$ preceding the Mellin transforms of $\cos(b x)/(e^{a x} - 1)$ and
  $\sin(b x)/(e^{a x} - 1)$ mentions an unbound variable $z$ and does not prevent exponential
  divergence at $+\infty$ when $|\mathrm{Im}(b)| \ge \mathrm{Re}(a)$ (witnessed for $a = 1$,
  $b = 1 + 2 i$, $\mu = 2$ with $\mathrm{Re}(b) = 1 > 0$ by
  `Papers.arxiv_2205_03161.not_integrableOn_cos_div_exp_sub_one_of_le_im`) or divergence at $0^+$
  when $\mathrm{Re}(\mu) \le 1$ in the cosine case (witnessed at $\mu = 1$ by
  `Papers.arxiv_2205_03161.not_integrableOn_cos_pi_div_exp_two_pi_sub_one`). The sharp convergence
  hypothesis for the Hurwitz Dirichlet representations is $|\mathrm{Im}(b)| < \mathrm{Re}(a)$ (which
  implies $\mathrm{Re}(a) > 0$) and $\mathrm{Re}(\mu) > 1$ (with $\mathrm{Re}(\mu) > 0$ sufficient
  for integrability of the sine integral). (In `(1.7a)`, the nonzero-denominator condition $n \ne 0$
  and strip condition $|\mathrm{Im}(n)| < 2$ for complex $n$ are made explicit, with the removable
  $n = 0$ value $1 / 24$ recorded separately in
  `Papers.arxiv_2205_03161.ramanujanCosineIntegral_one_zero` and
  `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_one_zero`.)
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 1: Infinite Fourier Sine and Cosine Transforms -/

section ComplexFourier

open Complex

/-- Infinite Fourier sine transform $\int_0^\infty g(x) \sin(b x)\,dx$ of a complex-valued kernel
$g : \mathbb{R} \to \mathbb{C}$ at real frequency $b$. -/
def fourierSineTransform (g : ℝ → ℂ) (b : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * (Real.sin (b * x) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierSineTransform`. -/
theorem fourierSineTransform_def (g : ℝ → ℂ) (b : ℝ) :
    fourierSineTransform g b = ∫ x in Set.Ioi (0 : ℝ), g x * (Real.sin (b * x) : ℂ) := by rfl

@[simp, grind =]
theorem fourierSineTransform_zero_right (g : ℝ → ℂ) : fourierSineTransform g 0 = 0 := by
  simp [fourierSineTransform_def]

@[simp, grind =]
theorem fourierSineTransform_neg (g : ℝ → ℂ) (b : ℝ) :
    fourierSineTransform g (-b) = -fourierSineTransform g b := by
  simp only [fourierSineTransform_def, neg_mul, Real.sin_neg, ofReal_neg, mul_neg, integral_neg]

/-- Infinite Fourier cosine transform $\int_0^\infty g(x) \cos(b x)\,dx$ of a complex-valued kernel
$g : \mathbb{R} \to \mathbb{C}$ at real frequency $b$. -/
def fourierCosineTransform (g : ℝ → ℂ) (b : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * (Real.cos (b * x) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.fourierCosineTransform`. -/
theorem fourierCosineTransform_def (g : ℝ → ℂ) (b : ℝ) :
    fourierCosineTransform g b = ∫ x in Set.Ioi (0 : ℝ), g x * (Real.cos (b * x) : ℂ) := by rfl

@[simp, grind =]
theorem fourierCosineTransform_zero_right (g : ℝ → ℂ) :
    fourierCosineTransform g 0 = ∫ x in Set.Ioi (0 : ℝ), g x := by
  simp [fourierCosineTransform_def]

@[simp, grind =]
theorem fourierCosineTransform_neg (g : ℝ → ℂ) (b : ℝ) :
    fourierCosineTransform g (-b) = fourierCosineTransform g b := by
  simp only [fourierCosineTransform_def, neg_mul, Real.cos_neg]

end ComplexFourier

section RealFourier

/-- Infinite Fourier sine transform $\int_0^\infty g(x) \sin(b x)\,dx$ of a real-valued kernel
$g : \mathbb{R} \to \mathbb{R}$ at real frequency $b$. -/
def realFourierSineTransform (g : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * Real.sin (b * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realFourierSineTransform`. -/
theorem realFourierSineTransform_def (g : ℝ → ℝ) (b : ℝ) :
    realFourierSineTransform g b = ∫ x in Set.Ioi (0 : ℝ), g x * Real.sin (b * x) := by rfl

@[simp, grind =]
theorem realFourierSineTransform_zero_right (g : ℝ → ℝ) : realFourierSineTransform g 0 = 0 := by
  simp [realFourierSineTransform_def]

@[simp, grind =]
theorem realFourierSineTransform_neg (g : ℝ → ℝ) (b : ℝ) :
    realFourierSineTransform g (-b) = -realFourierSineTransform g b := by
  simp only [realFourierSineTransform_def, neg_mul, Real.sin_neg, mul_neg, integral_neg]

/-- Infinite Fourier cosine transform $\int_0^\infty g(x) \cos(b x)\,dx$ of a real-valued kernel
$g : \mathbb{R} \to \mathbb{R}$ at real frequency $b$. -/
def realFourierCosineTransform (g : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), g x * Real.cos (b * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realFourierCosineTransform`. -/
theorem realFourierCosineTransform_def (g : ℝ → ℝ) (b : ℝ) :
    realFourierCosineTransform g b = ∫ x in Set.Ioi (0 : ℝ), g x * Real.cos (b * x) := by rfl

@[simp, grind =]
theorem realFourierCosineTransform_zero_right (g : ℝ → ℝ) :
    realFourierCosineTransform g 0 = ∫ x in Set.Ioi (0 : ℝ), g x := by
  simp [realFourierCosineTransform_def]

@[simp, grind =]
theorem realFourierCosineTransform_neg (g : ℝ → ℝ) (b : ℝ) :
    realFourierCosineTransform g (-b) = realFourierCosineTransform g b := by
  simp only [realFourierCosineTransform_def, neg_mul, Real.cos_neg]

end RealFourier

section ComplexRamanujan

open Complex

/-- Coercion compatibility between `Papers.arxiv_2205_03161.realFourierSineTransform` and
`Papers.arxiv_2205_03161.fourierSineTransform`. -/
@[simp, grind =]
theorem ofReal_realFourierSineTransform (g : ℝ → ℝ) (b : ℝ) :
    (realFourierSineTransform g b : ℂ) = fourierSineTransform (fun x ↦ (g x : ℂ)) b := by
  rw [realFourierSineTransform_def, fourierSineTransform_def, ← integral_complex_ofReal]
  simp only [ofReal_mul]

/-- Coercion compatibility between `Papers.arxiv_2205_03161.realFourierCosineTransform` and
`Papers.arxiv_2205_03161.fourierCosineTransform`. -/
@[simp, grind =]
theorem ofReal_realFourierCosineTransform (g : ℝ → ℝ) (b : ℝ) :
    (realFourierCosineTransform g b : ℂ) = fourierCosineTransform (fun x ↦ (g x : ℂ)) b := by
  rw [realFourierCosineTransform_def, fourierCosineTransform_def, ← integral_complex_ofReal]
  simp only [ofReal_mul]

/-! ### Part 2: Ramanujan's Definite Integrals -/

/-- Ramanujan's definite sine integral
$\phi_S(m, n) = \int_0^\infty \frac{x^m}{e^{2\pi x} - 1} \sin(\pi n x)\,dx$ for complex parameters
$m, n \in \mathbb{C}$. -/
def ramanujanSineIntegral (m n : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * Complex.sin (Real.pi * n * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.ramanujanSineIntegral`. -/
theorem ramanujanSineIntegral_def (m n : ℂ) :
    ramanujanSineIntegral m n =
      ∫ x in Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) *
          Complex.sin (Real.pi * n * x) := by
  rfl

@[simp, grind =]
theorem ramanujanSineIntegral_zero_right (m : ℂ) : ramanujanSineIntegral m 0 = 0 := by
  simp [ramanujanSineIntegral_def]

@[simp, grind =]
theorem ramanujanSineIntegral_neg_right (m n : ℂ) :
    ramanujanSineIntegral m (-n) = -ramanujanSineIntegral m n := by
  simp only [ramanujanSineIntegral_def, mul_neg, neg_mul, Complex.sin_neg, integral_neg]

/-- Ramanujan's definite cosine integral
$\phi_C(m, n) = \int_0^\infty \frac{x^m}{e^{2\pi x} - 1} \cos(\pi n x)\,dx$ for complex parameters
$m, n \in \mathbb{C}$. -/
def ramanujanCosineIntegral (m n : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * Complex.cos (Real.pi * n * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.ramanujanCosineIntegral`. -/
theorem ramanujanCosineIntegral_def (m n : ℂ) :
    ramanujanCosineIntegral m n =
      ∫ x in Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) *
          Complex.cos (Real.pi * n * x) := by
  rfl

@[simp, grind =]
theorem ramanujanCosineIntegral_neg_right (m n : ℂ) :
    ramanujanCosineIntegral m (-n) = ramanujanCosineIntegral m n := by
  simp only [ramanujanCosineIntegral_def, mul_neg, neg_mul, Complex.cos_neg]

end ComplexRamanujan

section RealRamanujan

/-- Ramanujan's definite sine integral
$\phi_S(m, n) = \int_0^\infty \frac{x^m}{e^{2\pi x} - 1} \sin(\pi n x)\,dx$ for real parameters
$m, n \in \mathbb{R}$. -/
def realRamanujanSineIntegral (m n : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (x ^ m / (Real.exp (2 * Real.pi * x) - 1)) * Real.sin (Real.pi * n * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realRamanujanSineIntegral`. -/
theorem realRamanujanSineIntegral_def (m n : ℝ) :
    realRamanujanSineIntegral m n =
      ∫ x in Set.Ioi (0 : ℝ),
        (x ^ m / (Real.exp (2 * Real.pi * x) - 1)) * Real.sin (Real.pi * n * x) := by rfl

@[simp, grind =]
theorem realRamanujanSineIntegral_zero_right (m : ℝ) : realRamanujanSineIntegral m 0 = 0 := by
  simp [realRamanujanSineIntegral_def]

@[simp, grind =]
theorem realRamanujanSineIntegral_neg_right (m n : ℝ) :
    realRamanujanSineIntegral m (-n) = -realRamanujanSineIntegral m n := by
  simp only [realRamanujanSineIntegral_def, mul_neg, neg_mul, Real.sin_neg, integral_neg]

/-- Ramanujan's definite cosine integral
$\phi_C(m, n) = \int_0^\infty \frac{x^m}{e^{2\pi x} - 1} \cos(\pi n x)\,dx$ for real parameters
$m, n \in \mathbb{R}$. -/
def realRamanujanCosineIntegral (m n : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (x ^ m / (Real.exp (2 * Real.pi * x) - 1)) * Real.cos (Real.pi * n * x)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.realRamanujanCosineIntegral`. -/
theorem realRamanujanCosineIntegral_def (m n : ℝ) :
    realRamanujanCosineIntegral m n =
      ∫ x in Set.Ioi (0 : ℝ),
        (x ^ m / (Real.exp (2 * Real.pi * x) - 1)) * Real.cos (Real.pi * n * x) := by rfl

@[simp, grind =]
theorem realRamanujanCosineIntegral_neg_right (m n : ℝ) :
    realRamanujanCosineIntegral m (-n) = realRamanujanCosineIntegral m n := by
  simp only [realRamanujanCosineIntegral_def, mul_neg, neg_mul, Real.cos_neg]

/-- Bridge expressing `Papers.arxiv_2205_03161.realRamanujanSineIntegral m n` as the infinite
Fourier sine
transform of $x \mapsto x^m / (e^{2\pi x} - 1)$ at frequency $\pi n$. -/
theorem realRamanujanSineIntegral_eq_realFourierSineTransform (m n : ℝ) :
    realRamanujanSineIntegral m n =
      realFourierSineTransform
        (fun x : ℝ ↦ x ^ m / (Real.exp (2 * Real.pi * x) - 1)) (Real.pi * n) := by
  rfl

/-- Bridge expressing `Papers.arxiv_2205_03161.realRamanujanCosineIntegral m n` as the infinite
Fourier
cosine transform of $x \mapsto x^m / (e^{2\pi x} - 1)$ at frequency $\pi n$. -/
theorem realRamanujanCosineIntegral_eq_realFourierCosineTransform (m n : ℝ) :
    realRamanujanCosineIntegral m n =
      realFourierCosineTransform
        (fun x : ℝ ↦ x ^ m / (Real.exp (2 * Real.pi * x) - 1)) (Real.pi * n) := by
  rfl

end RealRamanujan

section HurwitzAndDivergence

open Complex

/-- Coercion compatibility between `Papers.arxiv_2205_03161.realRamanujanSineIntegral` and
`Papers.arxiv_2205_03161.ramanujanSineIntegral`. -/
@[simp, grind =]
theorem ofReal_realRamanujanSineIntegral (m n : ℝ) :
    (realRamanujanSineIntegral m n : ℂ) = ramanujanSineIntegral m n := by
  rw [realRamanujanSineIntegral_def, ramanujanSineIntegral_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [ofReal_mul, ofReal_div, ofReal_cpow hx.le, ofReal_sub, ofReal_one, ofReal_exp, ofReal_sin]
  push_cast; rfl

/-- Coercion compatibility between `Papers.arxiv_2205_03161.realRamanujanCosineIntegral` and
`Papers.arxiv_2205_03161.ramanujanCosineIntegral`. -/
@[simp, grind =]
theorem ofReal_realRamanujanCosineIntegral (m n : ℝ) :
    (realRamanujanCosineIntegral m n : ℂ) = ramanujanCosineIntegral m n := by
  rw [realRamanujanCosineIntegral_def, ramanujanCosineIntegral_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [ofReal_mul, ofReal_div, ofReal_cpow hx.le, ofReal_sub, ofReal_one, ofReal_exp, ofReal_cos]
  push_cast; rfl

/-- For real $n$, `Papers.arxiv_2205_03161.ramanujanSineIntegral m n` equals the infinite Fourier
sine
transform of $x \mapsto x^m / (e^{2\pi x} - 1)$ at frequency $\pi n$. -/
theorem ramanujanSineIntegral_ofReal_eq_fourierSineTransform (m : ℂ) (n : ℝ) :
    ramanujanSineIntegral m (n : ℂ) =
      fourierSineTransform
        (fun x : ℝ ↦ (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) (Real.pi * n) := by
  rw [ramanujanSineIntegral_def, fourierSineTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [ofReal_sin]; push_cast; rfl

/-- For real $n$, `Papers.arxiv_2205_03161.ramanujanCosineIntegral m n` equals the infinite
Fourier cosine
transform of $x \mapsto x^m / (e^{2\pi x} - 1)$ at frequency $\pi n$. -/
theorem ramanujanCosineIntegral_ofReal_eq_fourierCosineTransform (m : ℂ) (n : ℝ) :
    ramanujanCosineIntegral m (n : ℂ) =
      fourierCosineTransform
        (fun x : ℝ ↦ (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) (Real.pi * n) := by
  rw [ramanujanCosineIntegral_def, fourierCosineTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [ofReal_cos]; push_cast; rfl

/-! ### Part 3: Hurwitz Zeta Dirichlet Series and Mellin--Bose--Einstein Integrals -/

/-- The Hurwitz zeta Dirichlet series $\zeta(\mu, z) = \sum_{k=0}^\infty (k + z)^{-\mu}$. -/
def hurwitzDirichlet (μ z : ℂ) : ℂ :=
  ∑' k : ℕ, ((k : ℂ) + z) ^ (-μ)

/-- Definitional unfolding of `Papers.arxiv_2205_03161.hurwitzDirichlet`. -/
theorem hurwitzDirichlet_def (μ z : ℂ) :
    hurwitzDirichlet μ z = ∑' k : ℕ, ((k : ℂ) + z) ^ (-μ) := by rfl

/-- Absolute convergence of the Hurwitz Dirichlet series $\sum_{k=0}^\infty (k + z)^{-\mu}$ for
$\mathrm{Re}(\mu) > 1$ and $z$ avoiding the nonpositive integers ($\forall k \in \mathbb{N},\
k + z \ne 0$). -/
theorem summable_norm_hurwitzDirichlet_term {μ z : ℂ} (hμ : 1 < μ.re)
    (hz : ∀ k : ℕ, (k : ℂ) + z ≠ 0) :
    Summable fun k : ℕ ↦ ‖((k : ℂ) + z) ^ (-μ)‖ := by
  let C : ℝ := (2 : ℝ) ^ μ.re * Real.exp (Real.pi * |μ.im|)
  have hu : Summable fun k : ℕ ↦ C * (k : ℝ) ^ (-μ.re) :=
    (Real.summable_nat_rpow.mpr (by linarith : -μ.re < -1)).mul_left C
  refine hu.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (2 * ⌈‖z‖⌉₊ + 1)] with k hk
  have hkR : (2 : ℝ) * ⌈‖z‖⌉₊ + 1 ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) ⌈‖z‖⌉₊]
  have htri : (k : ℝ) - ‖z‖ ≤ ‖(k : ℂ) + z‖ := by
    simpa only [Complex.norm_natCast] using norm_sub_le_norm_add (k : ℂ) z
  have hlow : (k : ℝ) / 2 ≤ ‖(k : ℂ) + z‖ := by linarith [Nat.le_ceil ‖z‖]
  have hlow_pos : 0 < (k : ℝ) / 2 := half_pos hk_pos
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_cpow_of_ne_zero (hz k) (-μ), neg_re, neg_im]
  have hexp : (Real.exp (arg ((k : ℂ) + z) * -μ.im))⁻¹ ≤ Real.exp (Real.pi * |μ.im|) := by
    rw [← Real.exp_neg, mul_neg, neg_neg]
    refine Real.exp_le_exp.mpr ?_
    calc arg ((k : ℂ) + z) * μ.im
        ≤ |arg ((k : ℂ) + z) * μ.im| := le_abs_self _
      _ = |arg ((k : ℂ) + z)| * |μ.im| := abs_mul _ _
      _ ≤ Real.pi * |μ.im| :=
          mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  have hrpow : ‖(k : ℂ) + z‖ ^ (-μ.re) ≤ ((k : ℝ) / 2) ^ (-μ.re) :=
    Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)
  calc ‖(k : ℂ) + z‖ ^ (-μ.re) / Real.exp (arg ((k : ℂ) + z) * -μ.im)
      = ‖(k : ℂ) + z‖ ^ (-μ.re) * (Real.exp (arg ((k : ℂ) + z) * -μ.im))⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((k : ℝ) / 2) ^ (-μ.re) * Real.exp (Real.pi * |μ.im|) :=
        mul_le_mul hrpow hexp (by positivity) (Real.rpow_nonneg hlow_pos.le _)
    _ = C * (k : ℝ) ^ (-μ.re) := by
        dsimp only [C]
        rw [Real.div_rpow hk_pos.le zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, neg_neg]
        ring

/-- Absolute convergence of the Hurwitz Dirichlet series when $\mathrm{Re}(\mu) > 1$ and
$\mathrm{Re}(z) > 0$. -/
theorem summable_norm_hurwitzDirichlet_term_of_re_pos {μ z : ℂ} (hμ : 1 < μ.re) (hz : 0 < z.re) :
    Summable fun k : ℕ ↦ ‖((k : ℂ) + z) ^ (-μ)‖ :=
  summable_norm_hurwitzDirichlet_term hμ fun k h ↦ by
    have hre : ((k : ℂ) + z).re = (k : ℝ) + z.re := by simp
    rw [h, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- For $\mathrm{Re}(\mu) > 1$ and $\forall k \in \mathbb{N},\ k + z \ne 0$, the series
$\sum_{k=0}^\infty (k + z)^{-\mu}$ converges to `Papers.arxiv_2205_03161.hurwitzDirichlet μ z`. -/
theorem hasSum_hurwitzDirichlet {μ z : ℂ} (hμ : 1 < μ.re) (hz : ∀ k : ℕ, (k : ℂ) + z ≠ 0) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + z) ^ (-μ)) (hurwitzDirichlet μ z) :=
  (summable_norm_hurwitzDirichlet_term hμ hz).of_norm.hasSum

/-- Specialization of `Papers.arxiv_2205_03161.hasSum_hurwitzDirichlet` to $\mathrm{Re}(\mu) > 1$
and
$\mathrm{Re}(z) > 0$. -/
theorem hasSum_hurwitzDirichlet_of_re_pos {μ z : ℂ} (hμ : 1 < μ.re) (hz : 0 < z.re) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + z) ^ (-μ)) (hurwitzDirichlet μ z) :=
  (summable_norm_hurwitzDirichlet_term_of_re_pos hμ hz).of_norm.hasSum

/-- Shift recurrence $\zeta(\mu, z + 1) = \zeta(\mu, z) - z^{-\mu}$ for $\mathrm{Re}(\mu) > 1$ and
$\forall k \in \mathbb{N},\ k + z \ne 0$. -/
theorem hurwitzDirichlet_add_one {μ z : ℂ} (hμ : 1 < μ.re) (hz : ∀ k : ℕ, (k : ℂ) + z ≠ 0) :
    hurwitzDirichlet μ (z + 1) = hurwitzDirichlet μ z - z ^ (-μ) := by
  have hz1 (k : ℕ) : (k : ℂ) + (z + 1) ≠ 0 := by
    simpa [show (k : ℂ) + (z + 1) = ((k + 1 : ℕ) : ℂ) + z by push_cast; ring] using hz (k + 1)
  have hs := ((hasSum_nat_add_iff' 1).mpr (hasSum_hurwitzDirichlet hμ hz)).congr_fun
    (g := fun k : ℕ ↦ ((k : ℂ) + (z + 1)) ^ (-μ)) fun k ↦ by
      congr 1; push_cast; ring
  have heq := (hasSum_hurwitzDirichlet hμ hz1).unique hs
  simpa [Finset.sum_range_one] using heq

/-- At $\mu = 2$, the Hurwitz Dirichlet series $\zeta(2, z)$ agrees with the trigamma function
`Complex.polygamma 1 z` for every $z$ avoiding $-\mathbb{N}$. -/
theorem hurwitzDirichlet_two_eq_polygamma_one {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    hurwitzDirichlet 2 z = polygamma 1 z := by
  have hp := hasSum_polygamma (le_refl 1) hz
  have hcongr : HasSum (fun k : ℕ ↦ ((k : ℂ) + z) ^ (-(2 : ℂ))) (polygamma 1 z) := by
    refine hp.congr_fun fun k ↦ ?_
    rw [cpow_neg, show ((k : ℂ) + z) ^ (2 : ℂ) = (z + k) ^ 2 by
      rw [add_comm, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]]
    simp [one_div]
  rw [hurwitzDirichlet_def, hcongr.tsum_eq]

private lemma exp_mul_sub_one_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < Real.exp (a * x) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hx))

private lemma mul_le_exp_mul_sub_one {a x : ℝ} : a * x ≤ Real.exp (a * x) - 1 := by
  linarith [Real.add_one_le_exp (a * x)]

private lemma exp_sub_one_ge_mul_exp_of_ge_one {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    (1 - Real.exp (-a)) * Real.exp (a * x) ≤ Real.exp (a * x) - 1 := by
  have h1 : Real.exp (-(a * x)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : (1 - Real.exp (-(a * x))) * Real.exp (a * x) = Real.exp (a * x) - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (a * x)]

private lemma norm_cos_mul_ofReal_le (b : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.cos (b * x)‖ ≤ Real.exp (|b.im| * x) := by
  change ‖(exp (b * (x : ℂ) * I) + exp (-(b * (x : ℂ)) * I)) / 2‖ ≤ _
  rw [norm_div, RCLike.norm_ofNat]
  have hre1 : (b * (x : ℂ) * I).re = -b.im * x := by simp [mul_assoc, mul_re]
  have hre2 : (-(b * (x : ℂ)) * I).re = b.im * x := by simp [mul_assoc, mul_re]
  have h1 : Real.exp (-b.im * x) ≤ Real.exp (|b.im| * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs _) hx)
  have h2 : Real.exp (b.im * x) ≤ Real.exp (|b.im| * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hx)
  have htri := norm_add_le (exp (b * (x : ℂ) * I)) (exp (-(b * (x : ℂ)) * I))
  rw [norm_exp, norm_exp, hre1, hre2] at htri
  linarith

private lemma norm_sin_mul_ofReal_le (b : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.sin (b * x)‖ ≤ Real.exp (|b.im| * x) := by
  change ‖(exp (-(b * (x : ℂ)) * I) - exp (b * (x : ℂ) * I)) * I / 2‖ ≤ _
  rw [norm_div, norm_mul, norm_I, mul_one, RCLike.norm_ofNat]
  have hre1 : (-(b * (x : ℂ)) * I).re = b.im * x := by simp [mul_assoc, mul_re]
  have hre2 : (b * (x : ℂ) * I).re = -b.im * x := by simp [mul_assoc, mul_re]
  have h1 : Real.exp (b.im * x) ≤ Real.exp (|b.im| * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hx)
  have h2 : Real.exp (-b.im * x) ≤ Real.exp (|b.im| * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs _) hx)
  have htri := norm_sub_le (exp (-(b * (x : ℂ)) * I)) (exp (b * (x : ℂ) * I))
  rw [norm_exp, norm_exp, hre1, hre2] at htri
  linarith

private lemma norm_sin_mul_ofReal_le_linear (b : ℂ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖Complex.sin (b * x)‖ ≤ ‖b‖ * Real.exp |b.im| * x := by
  let f : ℝ → ℂ := fun t ↦ Complex.sin (b * t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x,
      HasDerivWithinAt f (b * Complex.cos (b * t)) (Icc 0 x) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ b * (u : ℂ)) b t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul b
    exact ((Complex.hasDerivAt_sin (b * (t : ℂ))).comp t h1
      |>.congr_deriv (mul_comm _ _)).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) x, ‖b * Complex.cos (b * t)‖ ≤ ‖b‖ * Real.exp |b.im| := by
    intro t ht
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg b)
    exact (norm_cos_mul_ofReal_le b ht.1).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg b.im, ht.2]))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ b * Complex.cos (b * t)) (s := Icc 0 x) (x := 0) (y := x)
    hderiv hbound (convex_Icc 0 x) (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_of_nonneg hx0] at hmvt
  exact hmvt

private lemma norm_cos_mul_ofReal_ge (b : ℂ) (x : ℝ) :
    (Real.exp (|b.im| * x) - Real.exp (-|b.im| * x)) / 2 ≤ ‖Complex.cos (b * x)‖ := by
  change _ ≤ ‖(exp (b * (x : ℂ) * I) + exp (-(b * (x : ℂ)) * I)) / 2‖
  rw [norm_div, RCLike.norm_ofNat]
  have hre1 : (b * (x : ℂ) * I).re = -b.im * x := by simp [mul_assoc, mul_re]
  have hre2 : (-(b * (x : ℂ)) * I).re = b.im * x := by simp [mul_assoc, mul_re]
  have hrev : |‖exp (b * (x : ℂ) * I)‖ - ‖exp (-(b * (x : ℂ)) * I)‖| ≤
      ‖exp (b * (x : ℂ) * I) + exp (-(b * (x : ℂ)) * I)‖ := by
    simpa [sub_neg_eq_add] using
      abs_norm_sub_norm_le (exp (b * (x : ℂ) * I)) (-exp (-(b * (x : ℂ)) * I))
  rw [norm_exp, norm_exp, hre1, hre2] at hrev
  have habs : Real.exp (|b.im| * x) - Real.exp (-|b.im| * x) ≤
      |Real.exp (-b.im * x) - Real.exp (b.im * x)| := by
    rcases le_total 0 b.im with hb | hb
    · rw [abs_of_nonneg hb, abs_sub_comm]; exact le_abs_self _
    · rw [abs_of_nonpos hb, neg_mul, neg_neg]; exact le_abs_self _
  linarith

/-- **Divergence sharpness for complex frequency**: whenever $a > 0$, $a \le |\mathrm{Im}(b)|$, and
$\mathrm{Re}(\mu) \ge 0$, the Mellin--Bose--Einstein cosine integrand
$x \mapsto x^{\mu - 1} \cos(b x) / (e^{a x} - 1)$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi_of_le_im {a : ℝ} {b μ : ℂ}
    (ha : 0 < a) (hb : a ≤ |b.im|) (hμ : 0 ≤ μ.re) :
    ¬ IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  intro hint
  have hint_sub : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1))
      (Ioi 1) :=
    hint.mono_set fun _ hx ↦ zero_lt_one.trans hx
  let c : ℝ := (1 - Real.exp (-2 * a)) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : Real.exp (-2 * a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ c * x ^ (μ.re - 1)) (Ioi 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ c * x ^ (μ.re - 1)) (Ioi 1) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun _ (hx : _ ∈ Ioi (1 : ℝ)) ↦ Or.inl (zero_lt_one.trans hx).ne').const_mul c
    refine hint_sub.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hden_eq : Complex.exp (a * x) - 1 = ((Real.exp (a * x) - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hden_pos : 0 < Real.exp (a * x) - 1 := exp_mul_sub_one_pos ha hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hx0.le _)),
      norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, hden_eq,
      norm_real, Real.norm_of_nonneg hden_pos.le]
    have hcos_ge : c * Real.exp (a * x) ≤ ‖Complex.cos (b * x)‖ := by
      have h1 : Real.exp (a * x) ≤ Real.exp (|b.im| * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hx0.le)
      have h2 : Real.exp (-|b.im| * x) ≤ Real.exp (-a * x) := Real.exp_le_exp.mpr (by nlinarith)
      have h3 : Real.exp (-2 * a * x) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by nlinarith)
      have h4 : (1 - Real.exp (-2 * a * x)) * Real.exp (a * x) =
          Real.exp (a * x) - Real.exp (-a * x) := by
        rw [sub_mul, one_mul, ← Real.exp_add, show -2 * a * x + a * x = -a * x by ring]
      have h5 := norm_cos_mul_ofReal_ge b x
      dsimp only [c]
      nlinarith [Real.exp_pos (a * x)]
    have hdiv_ge : c ≤ ‖Complex.cos (b * x)‖ / (Real.exp (a * x) - 1) :=
      (le_div_iff₀ hden_pos).mpr (by nlinarith [hc_pos])
    calc c * x ^ (μ.re - 1)
        = x ^ (μ.re - 1) * c := mul_comm _ _
      _ ≤ x ^ (μ.re - 1) * (‖Complex.cos (b * x)‖ / (Real.exp (a * x) - 1)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (Real.rpow_nonneg hx0.le _)
      _ = x ^ (μ.re - 1) * ‖Complex.cos (b * x)‖ / (Real.exp (a * x) - 1) :=
          (mul_div_assoc _ _ _).symm
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (μ.re - 1)) (Ioi 1) := by
    refine IntegrableOn.congr_fun (hdom.const_mul c⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
    change c⁻¹ * (c * x ^ (μ.re - 1)) = x ^ (μ.re - 1)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := μ.re - 1) (by linarith) hrpow

/-- **Concrete divergence witness for complex frequency** ($a = 1$, $b = 1 + 2 i$, $\mu = 2$):
although $\mathrm{Re}(b) = 1 > 0$, $|\mathrm{Im}(b)| = 2 \ge 1 = a$, and
$x \mapsto x \cos((1 + 2 i) x) / (e^x - 1)$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_cos_div_exp_sub_one_of_le_im :
    ¬ IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) * Complex.cos ((1 + 2 * Complex.I) * x) / (Complex.exp x - 1))
      (Set.Ioi 0) := by
  have h := not_integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi_of_le_im
    (a := 1) (b := 1 + 2 * Complex.I) (μ := 2) zero_lt_one (by simp) (by norm_num)
  refine fun hint ↦ h (hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi)
  simp [show (2 : ℂ) - 1 = 1 by ring, cpow_one]

end HurwitzAndDivergence

section RealDivergence

open Real

/-- **Divergence sharpness at $m = 0$ ($\mu = 1$)**: for every $n \in \mathbb{R}$, Ramanujan's
cosine integrand $\cos(\pi n x) / (e^{2\pi x} - 1)$ has a non-integrable $1 / (2\pi x)$ pole at
$x = 0^+$ and is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_cos_pi_div_exp_two_pi_sub_one (n : ℝ) :
    ¬ IntegrableOn
      (fun x : ℝ ↦ Real.cos (Real.pi * n * x) / (Real.exp (2 * Real.pi * x) - 1))
      (Set.Ioi 0) := by
  intro hint
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.cos (Real.pi * n * x)) 0 := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 0, (1 / 2 : ℝ) < Real.cos (Real.pi * n * x) :=
    hcont.eventually (lt_mem_nhds (by dsimp only; rw [mul_zero, Real.cos_zero]; norm_num))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₁ (1 / (2 * Real.pi))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hint_δ : IntegrableOn
      (fun x : ℝ ↦ Real.cos (Real.pi * n * x) / (Real.exp (2 * Real.pi * x) - 1))
      (Ioo 0 δ) :=
    hint.mono_set fun _ hx ↦ hx.1
  let c : ℝ := (4 * Real.pi * Real.exp 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hdom : IntegrableOn (fun x : ℝ ↦ c * x ^ (-1 : ℝ)) (Ioo 0 δ) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ c * x ^ (-1 : ℝ))
        (volume.restrict (Ioo 0 δ)) :=
      ((ContinuousOn.rpow_const continuousOn_id
        fun _ (hx : _ ∈ Ioo 0 δ) ↦ Or.inl hx.1.ne').const_mul c).aestronglyMeasurable
          measurableSet_Ioo
    refine Integrable.mono' hint_δ hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx_δ₁ : dist x 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hx.2.trans_le (min_le_left _ _)
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * n * x) := (hδ₁ hx_δ₁).le
    have hu_le : 2 * Real.pi * x ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mp (hx.2.le.trans (min_le_right _ _))
    have hexp_upper : Real.exp (2 * Real.pi * x) - 1 ≤ Real.exp 1 * (2 * Real.pi * x) := by
      have h1 : 1 - Real.exp (-(2 * Real.pi * x)) ≤ 2 * Real.pi * x := by
        linarith [Real.add_one_le_exp (-(2 * Real.pi * x))]
      have h2 : Real.exp (2 * Real.pi * x) - 1 =
          Real.exp (2 * Real.pi * x) * (1 - Real.exp (-(2 * Real.pi * x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp (2 * Real.pi * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le
      have h4 : 0 ≤ 1 - Real.exp (-(2 * Real.pi * x)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
      rw [h2]
      exact mul_le_mul h3 h1 h4 (Real.exp_pos 1).le
    have hden_pos : 0 < Real.exp (2 * Real.pi * x) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hx0.le _)),
      Real.rpow_neg_one]
    calc c * x⁻¹
        = (1 / 2 : ℝ) / (Real.exp 1 * (2 * Real.pi * x)) := by
            dsimp only [c]; field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hx0.ne']; ring
      _ ≤ Real.cos (Real.pi * n * x) / (Real.exp (2 * Real.pi * x) - 1) :=
          div_le_div₀ (by linarith) hcos hden_pos hexp_upper
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 δ) := by
    refine IntegrableOn.congr_fun (hdom.const_mul c⁻¹) (fun x _ ↦ ?_) measurableSet_Ioo
    change c⁻¹ * (c * x ^ (-1 : ℝ)) = x ^ (-1 : ℝ)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hlt : (-1 : ℝ) < -1 := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos).mp hrpow
  linarith

end RealDivergence

section BoseEinsteinIntegrals

open Complex

private lemma split_Ioi_zero : Set.Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
  ext x
  simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
  exact ⟨fun hx ↦ (lt_or_ge x 1).imp (fun h ↦ ⟨hx, h⟩) id,
    fun h ↦ h.elim And.left (fun h1 ↦ zero_lt_one.trans_le h1)⟩

private theorem integrableOn_rpow_mul_exp_div_exp_sub_one_Ioi {a σ r : ℝ}
    (ha : 0 < a) (hr : r < a) (hσ : 1 < σ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * Real.exp (r * x) / (Real.exp (a * x) - 1))
      (Set.Ioi 0) := by
  have hmeas : ∀ s ⊆ Set.Ioi (0 : ℝ), MeasurableSet s →
      AEStronglyMeasurable
        (fun x : ℝ ↦ x ^ (σ - 1) * Real.exp (r * x) / (Real.exp (a * x) - 1))
        (volume.restrict s) := by
    intro s hs hm
    refine ContinuousOn.aestronglyMeasurable ?_ hm
    refine ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hs hx).ne').mul
      (by fun_prop)).div (by fun_prop) fun x hx ↦ (exp_mul_sub_one_pos ha (hs hx)).ne'
  rw [split_Ioi_zero]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (σ - 2)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul (Real.exp |r| / a)).mono'
      (hmeas _ (fun _ hx ↦ hx.1) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hden_pos : 0 < Real.exp (a * x) - 1 := exp_mul_sub_one_pos ha hx0
    rw [Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le) hden_pos.le)]
    have hexp : Real.exp (r * x) ≤ Real.exp |r| :=
      Real.exp_le_exp.mpr (by
        calc r * x ≤ |r * x| := le_abs_self _
          _ = |r| * x := by rw [abs_mul, abs_of_pos hx0]
          _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg r)
          _ = |r| := mul_one _)
    have hxr : x ^ (σ - 1) / x = x ^ (σ - 2) := by
      rw [← Real.rpow_sub_one hx0.ne', show σ - 1 - 1 = σ - 2 by ring]
    calc x ^ (σ - 1) * Real.exp (r * x) / (Real.exp (a * x) - 1)
        ≤ (x ^ (σ - 1) * Real.exp |r|) / (a * x) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx0.le _))
            (mul_pos ha hx0) mul_le_exp_mul_sub_one
      _ = Real.exp |r| / a * (x ^ (σ - 1) / x) := by ring
      _ = Real.exp |r| / a * x ^ (σ - 2) := by rw [hxr]
  · have htail_all : IntegrableOn
        (fun x : ℝ ↦ x ^ (σ - 1) * Real.exp (-(a - r) * x ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one (sub_pos.mpr hr)
    have htail : IntegrableOn
        (fun x : ℝ ↦ x ^ (σ - 1) * Real.exp (-(a - r) * x)) (Ici 1) :=
      (htail_all.mono_set fun _ (hx : _ ∈ Ici (1 : ℝ)) ↦ zero_lt_one.trans_le hx).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ici
    have h1a : 0 < 1 - Real.exp (-a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine (htail.const_mul (1 - Real.exp (-a))⁻¹).mono'
      (hmeas _ (fun _ (hx : _ ∈ Ici (1 : ℝ)) ↦ zero_lt_one.trans_le hx) measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hden_pos : 0 < Real.exp (a * x) - 1 := exp_mul_sub_one_pos ha hx0
    rw [Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le) hden_pos.le)]
    calc x ^ (σ - 1) * Real.exp (r * x) / (Real.exp (a * x) - 1)
        ≤ x ^ (σ - 1) * Real.exp (r * x) / ((1 - Real.exp (-a)) * Real.exp (a * x)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (exp_sub_one_ge_mul_exp_of_ge_one ha hx)
      _ = (1 - Real.exp (-a))⁻¹ * (x ^ (σ - 1) * (Real.exp (r * x) / Real.exp (a * x))) := by
          field_simp [h1a.ne', (Real.exp_pos (a * x)).ne']
      _ = (1 - Real.exp (-a))⁻¹ * (x ^ (σ - 1) * Real.exp (-(a - r) * x)) := by
          rw [← Real.exp_sub]; congr 3; ring

private lemma complex_exp_mul_sub_one_ne_zero {a : ℂ} {x : ℝ} (ha : 0 < a.re) (hx : 0 < x) :
    Complex.exp (a * x) - 1 ≠ 0 := by
  intro h0
  have h1 : Complex.exp (a * x) = 1 := sub_eq_zero.mp h0
  have hnorm : ‖Complex.exp (a * x)‖ = 1 := by rw [h1, norm_one]
  rw [norm_exp, show (a * (x : ℂ)).re = a.re * x by simp] at hnorm
  linarith [Real.one_lt_exp_iff.mpr (mul_pos ha hx)]

private lemma exp_re_mul_sub_one_le_norm_exp_mul_sub_one {a : ℂ} {x : ℝ} :
    Real.exp (a.re * x) - 1 ≤ ‖Complex.exp (a * x) - 1‖ := by
  calc Real.exp (a.re * x) - 1
      = ‖Complex.exp (a * x)‖ - ‖(1 : ℂ)‖ := by
          rw [norm_exp, show (a * (x : ℂ)).re = a.re * x by simp, norm_one]
    _ ≤ ‖Complex.exp (a * x) - 1‖ := norm_sub_norm_le _ _

private theorem integrableOn_cpow_mul_exp_div_exp_sub_one_Ioi {a c μ : ℂ} (ha : 0 < a.re)
    (hc : c.re < a.re) (hμ : 1 < μ.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.exp (c * x) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_div_exp_sub_one_Ioi ha hc hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun x hx ↦ Or.inl (by simpa using hx)).mul (by fun_prop)).div (by fun_prop) ?_
    intro x hx
    exact complex_exp_mul_sub_one_ne_zero ha hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hden_pos : 0 < Real.exp (a.re * x) - 1 := exp_mul_sub_one_pos ha hx
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, norm_exp]
    have hre : (c * (x : ℂ)).re = c.re * x := by simp [mul_re]
    rw [hre]
    exact div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
      hden_pos exp_re_mul_sub_one_le_norm_exp_mul_sub_one

/-- For $|\mathrm{Im}(b)| < \mathrm{Re}(a)$ and $\mathrm{Re}(\mu) > 1$, the
Mellin--Bose--Einstein cosine integrand $x \mapsto x^{\mu - 1} \cos(b x) / (e^{a x} - 1)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi {a b μ : ℂ}
    (hb : |b.im| < a.re) (hμ : 1 < μ.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  have ha : 0 < a.re := (abs_nonneg b.im).trans_lt hb
  have hdom := integrableOn_rpow_mul_exp_div_exp_sub_one_Ioi ha hb hμ
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
    refine ((ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun x hx ↦ Or.inl (by simpa using hx)).mul (by fun_prop)).div (by fun_prop) ?_
    intro x hx
    exact complex_exp_mul_sub_one_ne_zero ha hx
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hden_pos : 0 < Real.exp (a.re * x) - 1 := exp_mul_sub_one_pos ha hx
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (norm_cos_mul_ofReal_le b hx.le) (Real.rpow_nonneg hx.le _))
    hden_pos exp_re_mul_sub_one_le_norm_exp_mul_sub_one

/-- For $|\mathrm{Im}(b)| < \mathrm{Re}(a)$ and $\mathrm{Re}(\mu) > 0$, the
Mellin--Bose--Einstein sine integrand $x \mapsto x^{\mu - 1} \sin(b x) / (e^{a x} - 1)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi {a b μ : ℂ}
    (hb : |b.im| < a.re) (hμ : 0 < μ.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.sin (b * x) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  have ha : 0 < a.re := (abs_nonneg b.im).trans_lt hb
  have hmeas : ∀ s ⊆ Set.Ioi (0 : ℝ), MeasurableSet s →
      AEStronglyMeasurable
        (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.sin (b * x) / (Complex.exp (a * x) - 1))
        (volume.restrict s) := by
    intro s hs hm
    refine ContinuousOn.aestronglyMeasurable ?_ hm
    refine ((ContinuousOn.cpow_const continuous_ofReal.continuousOn
      fun x hx ↦ Or.inl (by simpa using hs hx)).mul (by fun_prop)).div (by fun_prop) ?_
    intro x hx
    exact complex_exp_mul_sub_one_ne_zero ha (hs hx)
  rw [split_Ioi_zero]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (μ.re - 1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul (‖b‖ * Real.exp |b.im| / a.re)).mono'
      (hmeas _ (fun _ hx ↦ hx.1) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hden_pos : 0 < Real.exp (a.re * x) - 1 := exp_mul_sub_one_pos ha hx0
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
    calc x ^ (μ.re - 1) * ‖Complex.sin (b * x)‖ / ‖Complex.exp (a * x) - 1‖
        ≤ x ^ (μ.re - 1) * ‖Complex.sin (b * x)‖ / (Real.exp (a.re * x) - 1) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos
            exp_re_mul_sub_one_le_norm_exp_mul_sub_one
      _ ≤ (x ^ (μ.re - 1) * (‖b‖ * Real.exp |b.im| * x)) / (a.re * x) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (norm_sin_mul_ofReal_le_linear b hx0.le hx.2.le)
              (Real.rpow_nonneg hx0.le _))
            (mul_pos ha hx0) mul_le_exp_mul_sub_one
      _ = ‖b‖ * Real.exp |b.im| / a.re * x ^ (μ.re - 1) * (x / x) := by ring
      _ = ‖b‖ * Real.exp |b.im| / a.re * x ^ (μ.re - 1) := by rw [div_self hx0.ne', mul_one]
  · have htail_all : IntegrableOn
        (fun x : ℝ ↦ x ^ (μ.re - 1) * Real.exp (-(a.re - |b.im|) * x ^ (1 : ℝ))) (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one (sub_pos.mpr hb)
    have htail : IntegrableOn
        (fun x : ℝ ↦ x ^ (μ.re - 1) * Real.exp (-(a.re - |b.im|) * x)) (Ici 1) :=
      (htail_all.mono_set fun _ (hx : _ ∈ Ici (1 : ℝ)) ↦ zero_lt_one.trans_le hx).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ici
    have h1a : 0 < 1 - Real.exp (-a.re) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine (htail.const_mul (1 - Real.exp (-a.re))⁻¹).mono'
      (hmeas _ (fun _ (hx : _ ∈ Ici (1 : ℝ)) ↦ zero_lt_one.trans_le hx) measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hden_pos : 0 < Real.exp (a.re * x) - 1 := exp_mul_sub_one_pos ha hx0
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
    calc x ^ (μ.re - 1) * ‖Complex.sin (b * x)‖ / ‖Complex.exp (a * x) - 1‖
        ≤ x ^ (μ.re - 1) * ‖Complex.sin (b * x)‖ / (Real.exp (a.re * x) - 1) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos
            exp_re_mul_sub_one_le_norm_exp_mul_sub_one
      _ ≤ x ^ (μ.re - 1) * Real.exp (|b.im| * x) /
            ((1 - Real.exp (-a.re)) * Real.exp (a.re * x)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (norm_sin_mul_ofReal_le b hx0.le)
              (Real.rpow_nonneg hx0.le _))
            (by positivity) (exp_sub_one_ge_mul_exp_of_ge_one ha hx)
      _ = (1 - Real.exp (-a.re))⁻¹ * (x ^ (μ.re - 1) *
            (Real.exp (|b.im| * x) / Real.exp (a.re * x))) := by
          field_simp [h1a.ne', (Real.exp_pos (a.re * x)).ne']
      _ = (1 - Real.exp (-a.re))⁻¹ * (x ^ (μ.re - 1) * Real.exp (-(a.re - |b.im|) * x)) := by
          rw [← Real.exp_sub]; congr 3; ring

private lemma mul_cpow_of_re_pos {a w : ℂ} (ha : 0 < a.re) (haw : 0 < (a * w).re) (s : ℂ) :
    (a * w) ^ s = a ^ s * w ^ s := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have haw0 : a * w ≠ 0 := fun h ↦ by simp [h] at haw
  have hw0 : w ≠ 0 := right_ne_zero_of_mul haw0
  have ha_arg : |a.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have haw_arg : |(a * w).arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl haw)
  have him_gt : -Real.pi < (log (a * w) - log a).im := by
    rw [sub_im, log_im, log_im]
    linarith [(abs_lt.mp ha_arg).2, (abs_lt.mp haw_arg).1]
  have him_le : (log (a * w) - log a).im ≤ Real.pi := by
    rw [sub_im, log_im, log_im]
    linarith [(abs_lt.mp ha_arg).1, (abs_lt.mp haw_arg).2]
  have hlog : log (a * w) = log a + log w := by
    have h := log_exp him_gt him_le
    rw [exp_sub, exp_log haw0, exp_log ha0, mul_div_cancel_left₀ _ ha0] at h
    linear_combination -h
  rw [cpow_def_of_ne_zero haw0, cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero hw0, hlog, add_mul,
    exp_add]

/-- Master exponential Bose--Einstein integral: for $\mathrm{Re}(a) > 0$,
$\mathrm{Re}(c) < \mathrm{Re}(a)$, and $\mathrm{Re}(\mu) > 1$,
$\int_0^\infty x^{\mu - 1} e^{c x} / (e^{a x} - 1)\,dx =
  (\Gamma(\mu) / a^\mu) \zeta(\mu, 1 - c / a)$. -/
private theorem integral_cpow_mul_exp_div_exp_sub_one_Ioi {a c μ : ℂ} (ha : 0 < a.re)
    (hc : c.re < a.re) (hμ : 1 < μ.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * Complex.exp (c * x) / (Complex.exp (a * x) - 1) =
      (Complex.Gamma μ / a ^ μ) * hurwitzDirichlet μ (1 - c / a) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  let z : ℕ → ℂ := fun k ↦ a * ((k : ℂ) + (1 - c / a))
  have hz_eq (k : ℕ) : z k = a * ((k : ℂ) + 1) - c := by
    dsimp only [z]
    field_simp [ha0]; ring
  have hz_re (k : ℕ) : 0 < (z k).re := by
    rw [hz_eq]
    have hre : (a * ((k : ℂ) + 1) - c).re = a.re * ((k : ℝ) + 1) - c.re := by simp
    rw [hre]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hw_ne (k : ℕ) : (k : ℂ) + (1 - c / a) ≠ 0 := by
    intro h0
    have hz0 : z k = 0 := by simp [z, h0]
    have hre := hz_re k
    rw [hz0, zero_re] at hre
    exact lt_irrefl _ hre
  let F : ℕ → ℝ → ℂ := fun k x ↦ (x : ℂ) ^ (μ - 1) * Complex.exp (-(x : ℂ) * z k)
  let B : ℕ → ℝ → ℝ := fun k x ↦ x ^ (μ.re - 1) * Real.exp (-(a.re * ((k : ℝ) + 1) - c.re) * x)
  have hB_sum : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasSum (fun k : ℕ ↦ B k x)
        (x ^ (μ.re - 1) * Real.exp (c.re * x) / (Real.exp (a.re * x) - 1)) := by
    intro x (hx : 0 < x)
    have hlt : Real.exp (-(a.re * x)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hx))
    have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      (x ^ (μ.re - 1) * Real.exp ((c.re - a.re) * x))
    have hrhs : x ^ (μ.re - 1) * Real.exp ((c.re - a.re) * x) *
          (1 - Real.exp (-(a.re * x)))⁻¹ =
        x ^ (μ.re - 1) * Real.exp (c.re * x) / (Real.exp (a.re * x) - 1) := by
      have h1 : (1 - Real.exp (-(a.re * x))) * Real.exp (a.re * x) =
          Real.exp (a.re * x) - 1 := by
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hden1 : 1 - Real.exp (-(a.re * x)) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hden2 : Real.exp (a.re * x) - 1 ≠ 0 := (exp_mul_sub_one_pos ha hx).ne'
      have hexp_split : Real.exp ((c.re - a.re) * x) * Real.exp (a.re * x) =
          Real.exp (c.re * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdiv : (1 - Real.exp (-(a.re * x)))⁻¹ =
          Real.exp (a.re * x) / (Real.exp (a.re * x) - 1) := by
        rw [inv_eq_one_div, div_eq_div_iff hden1 hden2, one_mul]; linear_combination -h1
      rw [hdiv, ← mul_div_assoc, mul_assoc, hexp_split]
    rw [hrhs] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [B]; rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  have hF_sum : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasSum (fun k : ℕ ↦ F k x)
        ((x : ℂ) ^ (μ - 1) * Complex.exp (c * x) / (Complex.exp (a * x) - 1)) := by
    intro x (hx : 0 < x)
    have hnorm : ‖Complex.exp (-(a * (x : ℂ)))‖ < 1 := by
      rw [norm_exp, show (-(a * (x : ℂ))).re = -(a.re * x) by simp]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hx))
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      ((x : ℂ) ^ (μ - 1) * Complex.exp ((c - a) * x))
    have hrhs : (x : ℂ) ^ (μ - 1) * Complex.exp ((c - a) * x) *
          (1 - Complex.exp (-(a * x)))⁻¹ =
        (x : ℂ) ^ (μ - 1) * Complex.exp (c * x) / (Complex.exp (a * x) - 1) := by
      have h1 : (1 - Complex.exp (-(a * x))) * Complex.exp (a * x) =
          Complex.exp (a * x) - 1 := by
        rw [sub_mul, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hden1 : 1 - Complex.exp (-(a * x)) ≠ 0 := by
        intro h0
        have heq : Complex.exp (-(a * x)) = 1 := (sub_eq_zero.mp h0).symm
        rw [heq, norm_one] at hnorm; exact lt_irrefl _ hnorm
      have hden2 : Complex.exp (a * x) - 1 ≠ 0 := complex_exp_mul_sub_one_ne_zero ha hx
      have hexp_split : Complex.exp ((c - a) * x) * Complex.exp (a * x) =
          Complex.exp (c * x) := by rw [← Complex.exp_add]; congr 1; ring
      have hdiv : (1 - Complex.exp (-(a * x)))⁻¹ =
          Complex.exp (a * x) / (Complex.exp (a * x) - 1) := by
        rw [inv_eq_one_div, div_eq_div_iff hden1 hden2, one_mul]; linear_combination -h1
      rw [hdiv, ← mul_div_assoc, mul_assoc, hexp_split]
    rw [hrhs] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [F]; rw [hz_eq, mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring
  have hdct := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F)
    (f := fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * Complex.exp (c * x) / (Complex.exp (a * x) - 1))
    B
    (fun k ↦ (integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := μ) (z := z k)
      zero_lt_one (zero_lt_one.trans hμ) (hz_re k)).1.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _; simp [F]))
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      dsimp only [F, B]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, norm_exp, hz_eq,
        show (-(x : ℂ) * (a * ((k : ℂ) + 1) - c)).re =
          -(a.re * ((k : ℝ) + 1) - c.re) * x by simp; ring])
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact (hB_sum x hx).summable)
    ((integrableOn_rpow_mul_exp_div_exp_sub_one_Ioi ha hc hμ).congr_fun
      (fun x hx ↦ ((hB_sum x hx).tsum_eq).symm) measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hF_sum x hx)
  have hterm (k : ℕ) : ∫ x in Set.Ioi (0 : ℝ), F k x =
      (Complex.Gamma μ / a ^ μ) * ((k : ℂ) + (1 - c / a)) ^ (-μ) := by
    have heval := integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) (s := μ) (z := z k)
      zero_lt_one (zero_lt_one.trans hμ) (hz_re k)
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), F k x =
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (μ - 1) * exp (-((u : ℂ) ^ ((1 : ℝ) : ℂ)) * z k) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [F]
    rw [hcongr, heval, ofReal_one, inv_one, one_mul, div_one, div_one]
    dsimp only [z]
    rw [mul_cpow_of_re_pos ha (hz_re k) (-μ), cpow_neg]; ring
  exact hdct.unique (((hasSum_hurwitzDirichlet hμ hw_ne).mul_left
    (Complex.Gamma μ / a ^ μ)).congr_fun hterm)

/-- **Mellin--Bose--Einstein cosine integral**: for $|\mathrm{Im}(b)| < \mathrm{Re}(a)$ and
$\mathrm{Re}(\mu) > 1$,
$$\int_0^\infty \frac{x^{\mu - 1} \cos(b x)}{e^{a x} - 1}\,dx =
  \frac{\Gamma(\mu)}{2 a^\mu} \bigl(\zeta(\mu, 1 + i b / a) + \zeta(\mu, 1 - i b / a)\bigr).$$ -/
theorem integral_cpow_mul_cos_div_exp_sub_one_Ioi {a b μ : ℂ}
    (hb : |b.im| < a.re) (hμ : 1 < μ.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1) =
      (Complex.Gamma μ / (2 * a ^ μ)) *
        (hurwitzDirichlet μ (1 + Complex.I * b / a) +
          hurwitzDirichlet μ (1 - Complex.I * b / a)) := by
  have ha : 0 < a.re := (abs_nonneg b.im).trans_lt hb
  have hc_pos : (I * b).re < a.re := by
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    exact (neg_le_abs b.im).trans_lt hb
  have hc_neg : (-(I * b)).re < a.re := by
    simp only [neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg]
    exact (le_abs_self b.im).trans_lt hb
  have hdecomp : ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * Complex.cos (b * x) / (Complex.exp (a * x) - 1) =
      (2 : ℂ)⁻¹ * ((∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (μ - 1) * Complex.exp (-(I * b) * x) / (Complex.exp (a * x) - 1)) +
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (μ - 1) * Complex.exp (I * b * x) / (Complex.exp (a * x) - 1)) := by
    rw [← integral_add (integrableOn_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_neg hμ)
      (integrableOn_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_pos hμ), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    change _ * ((exp (b * (x : ℂ) * I) + exp (-(b * (x : ℂ)) * I)) / 2) / _ = _
    rw [show b * (x : ℂ) * I = I * b * x by ring,
      show -(b * (x : ℂ)) * I = -(I * b) * x by ring]
    ring
  rw [hdecomp, integral_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_neg hμ,
    integral_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_pos hμ,
    show 1 - -(I * b) / a = 1 + I * b / a by ring]
  ring

/-- **Mellin--Bose--Einstein sine integral**: for $|\mathrm{Im}(b)| < \mathrm{Re}(a)$ and
$\mathrm{Re}(\mu) > 1$,
$$\int_0^\infty \frac{x^{\mu - 1} \sin(b x)}{e^{a x} - 1}\,dx =
  \frac{i \Gamma(\mu)}{2 a^\mu} \bigl(\zeta(\mu, 1 + i b / a) - \zeta(\mu, 1 - i b / a)\bigr).$$ -/
theorem integral_cpow_mul_sin_div_exp_sub_one_Ioi {a b μ : ℂ}
    (hb : |b.im| < a.re) (hμ : 1 < μ.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * Complex.sin (b * x) / (Complex.exp (a * x) - 1) =
      (Complex.I * Complex.Gamma μ / (2 * a ^ μ)) *
        (hurwitzDirichlet μ (1 + Complex.I * b / a) -
          hurwitzDirichlet μ (1 - Complex.I * b / a)) := by
  have ha : 0 < a.re := (abs_nonneg b.im).trans_lt hb
  have hc_pos : (I * b).re < a.re := by
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    exact (neg_le_abs b.im).trans_lt hb
  have hc_neg : (-(I * b)).re < a.re := by
    simp only [neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg]
    exact (le_abs_self b.im).trans_lt hb
  have hdecomp : ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * Complex.sin (b * x) / (Complex.exp (a * x) - 1) =
      (I / 2) * ((∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (μ - 1) * Complex.exp (-(I * b) * x) / (Complex.exp (a * x) - 1)) -
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (μ - 1) * Complex.exp (I * b * x) / (Complex.exp (a * x) - 1)) := by
    rw [← integral_sub (integrableOn_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_neg hμ)
      (integrableOn_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_pos hμ), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    change _ * ((exp (-(b * (x : ℂ)) * I) - exp (b * (x : ℂ) * I)) * I / 2) / _ = _
    rw [show b * (x : ℂ) * I = I * b * x by ring,
      show -(b * (x : ℂ)) * I = -(I * b) * x by ring]
    ring
  rw [hdecomp, integral_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_neg hμ,
    integral_cpow_mul_exp_div_exp_sub_one_Ioi ha hc_pos hμ,
    show 1 - -(I * b) / a = 1 + I * b / a by ring]
  ring

/-- Real-frequency specialization of
`Papers.arxiv_2205_03161.integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi`
for all $b \in \mathbb{R}$, $a > 0$, and $\mathrm{Re}(\mu) > 1$. -/
theorem integrableOn_cpow_mul_cos_ofReal_div_exp_sub_one_Ioi {a : ℝ} (b : ℝ) {μ : ℂ}
    (ha : 0 < a) (hμ : 1 < μ.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * (Real.cos (b * x) : ℂ) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  refine (integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha) hμ).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [ofReal_cos]

/-- Real-frequency specialization of
`Papers.arxiv_2205_03161.integral_cpow_mul_cos_div_exp_sub_one_Ioi` for
all $b \in \mathbb{R}$, $a > 0$, and $\mathrm{Re}(\mu) > 1$. -/
theorem integral_cpow_mul_cos_ofReal_div_exp_sub_one_Ioi {a : ℝ} (b : ℝ) {μ : ℂ}
    (ha : 0 < a) (hμ : 1 < μ.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * (Real.cos (b * x) : ℂ) / (Complex.exp (a * x) - 1) =
      (Complex.Gamma μ / (2 * (a : ℂ) ^ μ)) *
        (hurwitzDirichlet μ (1 + Complex.I * b / a) +
          hurwitzDirichlet μ (1 - Complex.I * b / a)) := by
  rw [← integral_cpow_mul_cos_div_exp_sub_one_Ioi (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha) hμ]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [ofReal_cos]

/-- Real-frequency specialization of
`Papers.arxiv_2205_03161.integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi`
for all $b \in \mathbb{R}$, $a > 0$, and $\mathrm{Re}(\mu) > 0$. -/
theorem integrableOn_cpow_mul_sin_ofReal_div_exp_sub_one_Ioi {a : ℝ} (b : ℝ) {μ : ℂ}
    (ha : 0 < a) (hμ : 0 < μ.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1) * (Real.sin (b * x) : ℂ) / (Complex.exp (a * x) - 1))
      (Set.Ioi 0) := by
  refine (integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha) hμ).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [ofReal_sin]

/-- Real-frequency specialization of
`Papers.arxiv_2205_03161.integral_cpow_mul_sin_div_exp_sub_one_Ioi` for
all $b \in \mathbb{R}$, $a > 0$, and $\mathrm{Re}(\mu) > 1$. -/
theorem integral_cpow_mul_sin_ofReal_div_exp_sub_one_Ioi {a : ℝ} (b : ℝ) {μ : ℂ}
    (ha : 0 < a) (hμ : 1 < μ.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (μ - 1) * (Real.sin (b * x) : ℂ) / (Complex.exp (a * x) - 1) =
      (Complex.I * Complex.Gamma μ / (2 * (a : ℂ) ^ μ)) *
        (hurwitzDirichlet μ (1 + Complex.I * b / a) -
          hurwitzDirichlet μ (1 - Complex.I * b / a)) := by
  rw [← integral_cpow_mul_sin_div_exp_sub_one_Ioi (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha) hμ]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [ofReal_sin]

private lemma abs_im_pi_mul_lt_two_pi {n : ℂ} (hn : |n.im| < 2) :
    |((Real.pi : ℂ) * n).im| < 2 * Real.pi := by
  rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- Integrability of the integrand of `Papers.arxiv_2205_03161.ramanujanSineIntegral m n` for
$\mathrm{Re}(m) > -1$ and $|\mathrm{Im}(n)| < 2$. -/
theorem integrableOn_ramanujanSineIntegral {m n : ℂ} (hm : -1 < m.re) (hn : |n.im| < 2) :
    IntegrableOn
      (fun x : ℝ ↦
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * Complex.sin (Real.pi * n * x))
      (Set.Ioi 0) := by
  refine (integrableOn_cpow_mul_sin_div_exp_sub_one_Ioi (a := (2 * Real.pi : ℂ))
    (b := (Real.pi : ℂ) * n) (μ := m + 1) (by simpa using abs_im_pi_mul_lt_two_pi hn)
    (by simp; linarith)).congr_fun (fun _ _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right]; ring

/-- Integrability of the integrand of `Papers.arxiv_2205_03161.ramanujanCosineIntegral m n` for
$\mathrm{Re}(m) > 0$ and $|\mathrm{Im}(n)| < 2$. -/
theorem integrableOn_ramanujanCosineIntegral {m n : ℂ} (hm : 0 < m.re) (hn : |n.im| < 2) :
    IntegrableOn
      (fun x : ℝ ↦
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * Complex.cos (Real.pi * n * x))
      (Set.Ioi 0) := by
  refine (integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi (a := (2 * Real.pi : ℂ))
    (b := (Real.pi : ℂ) * n) (μ := m + 1) (by simpa using abs_im_pi_mul_lt_two_pi hn)
    (by simp; linarith)).congr_fun (fun _ _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right]; ring

/-! ### Part 4: Exact Bose--Einstein Special Evaluations at $\mu = 2$ ($m = 1$) -/

private lemma gamma_two_eq_one : Complex.Gamma 2 = 1 := by
  rw [show (2 : ℂ) = 1 + 1 by ring, Gamma_add_one 1 one_ne_zero, Gamma_one, one_mul]

private lemma two_pi_cpow_two : ((2 * Real.pi : ℝ) : ℂ) ^ (2 : ℂ) = 4 * (Real.pi : ℂ) ^ 2 := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; ring

private lemma eight_mul_sin_sq_half_I_mul {n : ℂ} :
    8 * Complex.sin (Real.pi * (Complex.I * n / 2)) ^ 2 =
      4 * (1 - Complex.cosh (Real.pi * n)) := by
  change 8 * ((exp (-(↑Real.pi * (I * n / 2)) * I) -
      exp (↑Real.pi * (I * n / 2) * I)) * I / 2) ^ 2 =
    4 * (1 - (exp (↑Real.pi * n) + exp (-(↑Real.pi * n))) / 2)
  have h1 : -(↑Real.pi * (I * n / 2)) * I = ↑Real.pi * n / 2 := by
    calc -(↑Real.pi * (I * n / 2)) * I = -(I * I) * (↑Real.pi * n / 2) := by ring
      _ = ↑Real.pi * n / 2 := by rw [I_mul_I]; ring
  have h2 : ↑Real.pi * (I * n / 2) * I = -(↑Real.pi * n / 2) := by
    calc ↑Real.pi * (I * n / 2) * I = (I * I) * (↑Real.pi * n / 2) := by ring
      _ = -(↑Real.pi * n / 2) := by rw [I_mul_I]; ring
  have h3 : exp (↑Real.pi * n) = exp (↑Real.pi * n / 2) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have h4 : exp (-(↑Real.pi * n)) = exp (-(↑Real.pi * n / 2)) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hprod : exp (↑Real.pi * n / 2) * exp (-(↑Real.pi * n / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [h1, h2, h3, h4]
  calc 8 * ((exp (↑Real.pi * n / 2) - exp (-(↑Real.pi * n / 2))) * I / 2) ^ 2
      = 2 * (I ^ 2) * (exp (↑Real.pi * n / 2) - exp (-(↑Real.pi * n / 2))) ^ 2 := by ring
    _ = -2 * (exp (↑Real.pi * n / 2) ^ 2 -
          2 * (exp (↑Real.pi * n / 2) * exp (-(↑Real.pi * n / 2))) +
          exp (-(↑Real.pi * n / 2)) ^ 2) := by rw [I_sq]; ring
    _ = 4 * (1 - (exp (↑Real.pi * n / 2) ^ 2 + exp (-(↑Real.pi * n / 2)) ^ 2) / 2) := by
        rw [hprod]; ring

/-- **Closed-form Ramanujan cosine integral at $m = 1$**: for $n \in \mathbb{C}$ with $n \ne 0$
and $|\mathrm{Im}(n)| < 2$,
$$\phi_C(1, n) = \int_0^\infty \frac{x \cos(\pi n x)}{e^{2\pi x} - 1}\,dx =
  \frac{1}{2\pi^2 n^2} + \frac{1}{4(1 - \cosh(\pi n))}.$$ -/
theorem ramanujanCosineIntegral_one {n : ℂ} (hn0 : n ≠ 0) (hn : |n.im| < 2) :
    ramanujanCosineIntegral 1 n =
      1 / (2 * (Real.pi : ℂ) ^ 2 * n ^ 2) + 1 / (4 * (1 - Complex.cosh (Real.pi * n))) := by
  have heval := integral_cpow_mul_cos_div_exp_sub_one_Ioi (a := ((2 * Real.pi : ℝ) : ℂ))
    (b := (Real.pi : ℂ) * n) (μ := 2) (by simpa using abs_im_pi_mul_lt_two_pi hn) (by norm_num)
  have hlhs : ramanujanCosineIntegral 1 n =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((2 : ℂ) - 1) * Complex.cos ((Real.pi : ℂ) * n * x) /
          (Complex.exp ((2 * Real.pi : ℝ) * x) - 1) := by
    rw [ramanujanCosineIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [show (2 : ℂ) - 1 = 1 by ring]; push_cast; ring
  rw [hlhs, heval]
  let w : ℂ := I * n / 2
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero hn0) two_ne_zero
  have hw_re_abs : |w.re| < 1 := by
    rw [show w.re = -n.im / 2 by simp [w], abs_div, abs_neg, abs_two]; linarith
  have hw_int : ∀ k : ℤ, w ≠ k := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hw0 (by simpa using hk)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hre : w.re = (k : ℝ) := by rw [hk, intCast_re]
      linarith [hre ▸ hw_re_abs]
  have hw_nat (k : ℕ) : w + k ≠ 0 := fun h ↦ hw_int (-k) (by push_cast; linear_combination h)
  have hw_pos (k : ℕ) : 1 + w + k ≠ 0 := fun h ↦ by
    have hre : (1 + w + (k : ℂ)).re = 1 + w.re + k := by simp
    rw [h, zero_re] at hre; linarith [(abs_lt.mp hw_re_abs).1, Nat.cast_nonneg (α := ℝ) k]
  have hw_neg (k : ℕ) : 1 - w + k ≠ 0 := fun h ↦ by
    have hre : (1 - w + (k : ℂ)).re = 1 - w.re + k := by simp
    rw [h, zero_re] at hre; linarith [(abs_lt.mp hw_re_abs).2, Nat.cast_nonneg (α := ℝ) k]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : 1 + I * ((Real.pi : ℂ) * n) / ((2 * Real.pi : ℝ) : ℂ) = 1 + w := by
    dsimp only [w]; push_cast; field_simp [hpi]
  have harg2 : 1 - I * ((Real.pi : ℂ) * n) / ((2 * Real.pi : ℝ) : ℂ) = 1 - w := by
    dsimp only [w]; push_cast; field_simp [hpi]
  rw [harg1, harg2, hurwitzDirichlet_two_eq_polygamma_one hw_pos,
    hurwitzDirichlet_two_eq_polygamma_one hw_neg]
  have hshift := polygamma_add_one (le_refl 1) hw_nat
  have hrefl := polygamma_one_one_sub_add hw_int
  have hsum : polygamma 1 (1 + w) + polygamma 1 (1 - w) =
      ((Real.pi : ℂ) / Complex.sin (Real.pi * w)) ^ 2 - 1 / w ^ 2 := by
    rw [add_comm (1 : ℂ) w, hshift]
    simp only [Nat.factorial_one, Nat.cast_one] at *
    linear_combination hrefl
  have hw_sq : w ^ 2 = -(n ^ 2 / 4) := by
    dsimp only [w]
    calc (I * n / 2) ^ 2 = (I ^ 2) * n ^ 2 / 4 := by ring
      _ = -(n ^ 2 / 4) := by rw [I_sq]; ring
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    exact hw_int k (mul_left_cancel₀ hpi (by linear_combination hk))
  rw [hsum, gamma_two_eq_one, two_pi_cpow_two, div_pow, hw_sq]
  calc 1 / (2 * (4 * (Real.pi : ℂ) ^ 2)) *
        ((Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * w) ^ 2 - 1 / -(n ^ 2 / 4))
      = ((Real.pi : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2) / (8 * Complex.sin (Real.pi * w) ^ 2) +
          1 / (2 * (Real.pi : ℂ) ^ 2 * n ^ 2) := by
        field_simp [hpi, hn0, hsin_ne]; ring
    _ = 1 / (2 * (Real.pi : ℂ) ^ 2 * n ^ 2) + 1 / (4 * (1 - Complex.cosh (Real.pi * n))) := by
        rw [div_self (pow_ne_zero 2 hpi), eight_mul_sin_sq_half_I_mul, add_comm]

/-- Raw integral form of `Papers.arxiv_2205_03161.ramanujanCosineIntegral_one` for $n \ne 0$ and
$|\mathrm{Im}(n)| < 2$. -/
theorem integral_mul_cos_pi_div_exp_two_pi_sub_one_Ioi {n : ℂ} (hn0 : n ≠ 0) (hn : |n.im| < 2) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) * Complex.cos (Real.pi * n * x) / (Complex.exp (2 * Real.pi * x) - 1) =
      1 / (2 * (Real.pi : ℂ) ^ 2 * n ^ 2) + 1 / (4 * (1 - Complex.cosh (Real.pi * n))) := by
  rw [← ramanujanCosineIntegral_one hn0 hn, ramanujanCosineIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [cpow_one, div_mul_eq_mul_div]

/-- Removable $n = 0$ value of `Papers.arxiv_2205_03161.ramanujanCosineIntegral 1 0`:
$\int_0^\infty \frac{x}{e^{2\pi x} - 1}\,dx = \frac{1}{24}$. -/
@[simp, grind =]
theorem ramanujanCosineIntegral_one_zero : ramanujanCosineIntegral 1 0 = 1 / 24 := by
  have heval := integral_cpow_mul_cos_div_exp_sub_one_Ioi (a := ((2 * Real.pi : ℝ) : ℂ))
    (b := 0) (μ := 2) (by rw [zero_im, abs_zero, ofReal_re]; positivity) (by norm_num)
  have hlhs : ramanujanCosineIntegral 1 0 =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((2 : ℂ) - 1) * Complex.cos ((0 : ℂ) * x) /
          (Complex.exp ((2 * Real.pi : ℝ) * x) - 1) := by
    rw [ramanujanCosineIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [show (2 : ℂ) - 1 = 1 by ring]; push_cast; simp [div_eq_mul_inv]
  have h1_ne (k : ℕ) : (1 : ℂ) + k ≠ 0 := by
    simpa [add_comm] using Nat.cast_add_one_ne_zero (R := ℂ) k
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hlhs, heval]
  simp only [mul_zero, zero_div, add_zero, sub_zero]
  rw [hurwitzDirichlet_two_eq_polygamma_one h1_ne, polygamma_one_one, gamma_two_eq_one,
    two_pi_cpow_two]
  field_simp [hpi]; ring

/-- **Closed-form Ramanujan sine integral at $m = 1$ via `Complex.polygamma 1`**: for
$|\mathrm{Im}(n)| < 2$,
$$\phi_S(1, n) = \frac{i}{8\pi^2}
  \bigl(\psi^{(1)}(1 + i n / 2) - \psi^{(1)}(1 - i n / 2)\bigr).$$ -/
theorem ramanujanSineIntegral_one_eq_polygamma {n : ℂ} (hn : |n.im| < 2) :
    ramanujanSineIntegral 1 n =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (polygamma 1 (1 + Complex.I * n / 2) - polygamma 1 (1 - Complex.I * n / 2)) := by
  have heval := integral_cpow_mul_sin_div_exp_sub_one_Ioi (a := ((2 * Real.pi : ℝ) : ℂ))
    (b := (Real.pi : ℂ) * n) (μ := 2) (by simpa using abs_im_pi_mul_lt_two_pi hn) (by norm_num)
  have hlhs : ramanujanSineIntegral 1 n =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((2 : ℂ) - 1) * Complex.sin ((Real.pi : ℂ) * n * x) /
          (Complex.exp ((2 * Real.pi : ℝ) * x) - 1) := by
    rw [ramanujanSineIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [show (2 : ℂ) - 1 = 1 by ring]; push_cast; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : 1 + I * ((Real.pi : ℂ) * n) / ((2 * Real.pi : ℝ) : ℂ) = 1 + I * n / 2 := by
    push_cast; field_simp [hpi]
  have harg2 : 1 - I * ((Real.pi : ℂ) * n) / ((2 * Real.pi : ℝ) : ℂ) = 1 - I * n / 2 := by
    push_cast; field_simp [hpi]
  have hw_pos (k : ℕ) : 1 + I * n / 2 + k ≠ 0 := fun h ↦ by
    have hre : (1 + I * n / 2 + (k : ℂ)).re = 1 - n.im / 2 + k := by simp; ring
    rw [h, zero_re] at hre; linarith [(abs_lt.mp hn).2, Nat.cast_nonneg (α := ℝ) k]
  have hw_neg (k : ℕ) : 1 - I * n / 2 + k ≠ 0 := fun h ↦ by
    have hre : (1 - I * n / 2 + (k : ℂ)).re = 1 + n.im / 2 + k := by simp; ring
    rw [h, zero_re] at hre; linarith [(abs_lt.mp hn).1, Nat.cast_nonneg (α := ℝ) k]
  rw [hlhs, heval, harg1, harg2, hurwitzDirichlet_two_eq_polygamma_one hw_pos,
    hurwitzDirichlet_two_eq_polygamma_one hw_neg, gamma_two_eq_one, two_pi_cpow_two]
  ring

/-- **Closed-form Ramanujan sine integral at $m = 1$ via `deriv Complex.digamma`**: for
$|\mathrm{Im}(n)| < 2$,
$$\phi_S(1, n) = \frac{i}{8\pi^2} \bigl(\psi'(1 + i n / 2) - \psi'(1 - i n / 2)\bigr).$$ -/
theorem ramanujanSineIntegral_one {n : ℂ} (hn : |n.im| < 2) :
    ramanujanSineIntegral 1 n =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2)) := by
  rw [ramanujanSineIntegral_one_eq_polygamma hn, polygamma_one, polygamma_one]

/-- Raw integral form of `Papers.arxiv_2205_03161.ramanujanSineIntegral_one_eq_polygamma` for
$|\mathrm{Im}(n)| < 2$. -/
theorem integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi_eq_polygamma {n : ℂ} (hn : |n.im| < 2) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) * Complex.sin (Real.pi * n * x) / (Complex.exp (2 * Real.pi * x) - 1) =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (polygamma 1 (1 + Complex.I * n / 2) - polygamma 1 (1 - Complex.I * n / 2)) := by
  rw [← ramanujanSineIntegral_one_eq_polygamma hn, ramanujanSineIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [cpow_one, div_mul_eq_mul_div]

/-- Raw integral form of `Papers.arxiv_2205_03161.ramanujanSineIntegral_one` for $|\mathrm{Im}(n)|
< 2$. -/
theorem integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi {n : ℂ} (hn : |n.im| < 2) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) * Complex.sin (Real.pi * n * x) / (Complex.exp (2 * Real.pi * x) - 1) =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2)) := by
  rw [integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi_eq_polygamma hn, polygamma_one,
    polygamma_one]

/-- Real-parameter specialization of `Papers.arxiv_2205_03161.ramanujanSineIntegral_one` for all
$n \in \mathbb{R}$. -/
theorem ramanujanSineIntegral_one_ofReal (n : ℝ) :
    ramanujanSineIntegral 1 (n : ℂ) =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2)) :=
  ramanujanSineIntegral_one (by simp)

/-- Raw integral form of `Papers.arxiv_2205_03161.ramanujanSineIntegral_one_ofReal` for all
$n \in \mathbb{R}$. -/
theorem integral_mul_sin_pi_ofReal_div_exp_two_pi_sub_one_Ioi (n : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) * Complex.sin (Real.pi * (n : ℂ) * x) / (Complex.exp (2 * Real.pi * x) - 1) =
      (Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2)) :=
  integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi (by simp)

end BoseEinsteinIntegrals

section RealSpecialValues

open Real

/-- **Real closed-form Ramanujan cosine integral at $m = 1$**: for all $n \in \mathbb{R}$ with
$n \ne 0$,
$$\int_0^\infty \frac{x \cos(\pi n x)}{e^{2\pi x} - 1}\,dx =
  \frac{1}{2\pi^2 n^2} + \frac{1}{4(1 - \cosh(\pi n))}.$$ -/
theorem realRamanujanCosineIntegral_one {n : ℝ} (hn0 : n ≠ 0) :
    realRamanujanCosineIntegral 1 n =
      1 / (2 * Real.pi ^ 2 * n ^ 2) + 1 / (4 * (1 - Real.cosh (Real.pi * n))) := by
  apply Complex.ofReal_injective
  rw [ofReal_realRamanujanCosineIntegral, Complex.ofReal_one,
    ramanujanCosineIntegral_one (Complex.ofReal_ne_zero.mpr hn0) (by simp)]
  push_cast
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]

/-- Raw integral form of `Papers.arxiv_2205_03161.realRamanujanCosineIntegral_one` for $n \in
\mathbb{R}$
with $n \ne 0$. -/
theorem real_integral_mul_cos_pi_div_exp_two_pi_sub_one_Ioi {n : ℝ} (hn0 : n ≠ 0) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.cos (Real.pi * n * x) / (Real.exp (2 * Real.pi * x) - 1) =
      1 / (2 * Real.pi ^ 2 * n ^ 2) + 1 / (4 * (1 - Real.cosh (Real.pi * n))) := by
  rw [← realRamanujanCosineIntegral_one hn0, realRamanujanCosineIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [rpow_one, div_mul_eq_mul_div]

/-- Removable $n = 0$ value of `Papers.arxiv_2205_03161.realRamanujanCosineIntegral 1 0`:
$\int_0^\infty \frac{x}{e^{2\pi x} - 1}\,dx = \frac{1}{24}$. -/
@[simp, grind =]
theorem realRamanujanCosineIntegral_one_zero : realRamanujanCosineIntegral 1 0 = 1 / 24 := by
  apply Complex.ofReal_injective
  rw [ofReal_realRamanujanCosineIntegral, Complex.ofReal_one, Complex.ofReal_zero,
    ramanujanCosineIntegral_one_zero]
  norm_num

/-- **Real closed-form Ramanujan sine integral at $m = 1$**: for all $n \in \mathbb{R}$,
$\phi_S(1, n)$ equals the real part of
$\frac{i}{8\pi^2} \bigl(\psi'(1 + i n / 2) - \psi'(1 - i n / 2)\bigr)$. -/
theorem realRamanujanSineIntegral_one (n : ℝ) :
    realRamanujanSineIntegral 1 n =
      ((Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2))).re := by
  have h := ofReal_realRamanujanSineIntegral 1 n
  rw [Complex.ofReal_one, ramanujanSineIntegral_one_ofReal] at h
  exact (Complex.ofReal_re (realRamanujanSineIntegral 1 n)).symm.trans (congrArg Complex.re h)

/-- Raw integral form of `Papers.arxiv_2205_03161.realRamanujanSineIntegral_one` for all $n \in
\mathbb{R}$.
-/
theorem real_integral_mul_sin_pi_div_exp_two_pi_sub_one_Ioi (n : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.sin (Real.pi * n * x) / (Real.exp (2 * Real.pi * x) - 1) =
      ((Complex.I / (8 * (Real.pi : ℂ) ^ 2)) *
        (deriv Complex.digamma (1 + Complex.I * n / 2) -
          deriv Complex.digamma (1 - Complex.I * n / 2))).re := by
  rw [← realRamanujanSineIntegral_one n, realRamanujanSineIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  rw [rpow_one, div_mul_eq_mul_div]

end RealSpecialValues

end Papers.arxiv_2205_03161

end
