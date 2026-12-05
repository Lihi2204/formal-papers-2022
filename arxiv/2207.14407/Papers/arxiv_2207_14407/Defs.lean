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

public import PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for $\mathcal{PT}$-Deformed Mathieu Instantons and Transseries

Shared canonical definitions and `@[simp]` / `_def` API lemmas for the formalization of
`arXiv:2207.14407v2` (*Instantons and transseries of the Mathieu potential deformed by a
$\mathcal{PT}$-symmetry parameter*).

## Main declarations

- Potentials and differential operators (`hermitianMathieuPotential`, `ptMathieuPotential`,
  `mathieuOperator`, `deformedMathieuOperator`, `hermitianShiftedMathieuOp`).
- Complex contour shifts (`shiftParam`, `shiftParamLit`, `shiftParamIm`) and Hermitian/imaginary
  reduced potentials (`deformedHermitianPotential`, `deformedCosPotential`, `deformedImPotential`).
- Zero-dimensional partition integrals and transseries coefficients (`usualPartitionIntegral`,
  `deformedPartitionIntegral`, `deformedLaplaceTerm`, `deformedLaplaceTermLit`,
  `usualPerturbativeThimbleIntegral`, `npThimbleIntegral`, `effectiveCouplingInv`,
  `transseriesCoeff`).
- Instanton profiles and actions (`usualInstanton`, `usualInstantonWith`, `usualInstantonAction`,
  `instantonFreq`, `deformedInstanton`, `deformedInstantonComplete`, `deformedInstantonAction`,
  `deltaOneInstanton`, `deltaOneInstantonLit`).
- Dilute instanton gas sums (`diluteGasSum`, `diluteGasTransitionAmp`, `poissonWeight`).
- Tilted washboard and Josephson junction quantities (`washboardPotential`, `washboardMinPoint`,
  `washboardMaxPoint`, `washboardBarrierHeight`, `criticalDelta`, `josephsonDelta`,
  `bounceSingleActionOverHbar`, `bounceInteraction`, `bounceTotalActionOverHbar`,
  `bounceTotalActionOverHbarLit`).
- Appendix A shifted-potential definitions (`deltaFromEpsilon`, `appendixPotential`,
  `appendixInstantonPotentialLit`, `appendixInstantonLit`, `appendixInstantonPotentialRepaired`,
  `appendixInstantonRepaired`).

## Source correspondence

Corresponds to definitions across Sections 2–7 and Appendix A of
`Text-Instanton.tex` (`arXiv:2207.14407v2`).

## Literal and Repaired Source Formulas

Literal printed formulas having typographical or normalization discrepancies
(`shiftParamLit`, `deformedLaplaceTermLit`, `deltaOneInstantonLit`,
`bounceTotalActionOverHbarLit`, `appendixInstantonPotentialLit`, `appendixInstantonLit`) are
defined alongside their repaired counterparts so both can be compared and verified explicitly in
downstream modules.
-/

public section

open scoped Real
open PaperLib

namespace Papers.arxiv_2207_14407

/-! ### Section 2 & 3: Mathieu Potentials, Operators, and Complex Shifts -/

/-- The shifted/rescaled Hermitian Mathieu potential $V_U(z) = \sin^2(z)$ on $\mathbb{C}$. -/
noncomputable def hermitianMathieuPotential (z : ℂ) : ℂ := Complex.sin z ^ 2

/-- Unfolds `hermitianMathieuPotential`. -/
theorem hermitianMathieuPotential_def :
    hermitianMathieuPotential = fun z ↦ Complex.sin z ^ 2 := by rfl

/-- Evaluates `hermitianMathieuPotential` at `z`. -/
@[simp]
theorem hermitianMathieuPotential_apply (z : ℂ) :
    hermitianMathieuPotential z = Complex.sin z ^ 2 := by
  rw [hermitianMathieuPotential_def]

/-- Real-variable restriction $V_U(x) = \sin^2(x)$ of the Hermitian Mathieu potential. -/
noncomputable def hermitianMathieuPotentialReal (x : ℝ) : ℝ := Real.sin x ^ 2

/-- Unfolds `hermitianMathieuPotentialReal`. -/
theorem hermitianMathieuPotentialReal_def :
    hermitianMathieuPotentialReal = fun x ↦ Real.sin x ^ 2 := by rfl

/-- Evaluates `hermitianMathieuPotentialReal` at `x`. -/
@[simp]
theorem hermitianMathieuPotentialReal_apply (x : ℝ) :
    hermitianMathieuPotentialReal x = Real.sin x ^ 2 := by
  rw [hermitianMathieuPotentialReal_def]

/-- The non-Hermitian $\mathcal{PT}$-symmetric Mathieu potential
$V(z, \delta) = \cos(2z) + i\delta \sin(2z)$. -/
noncomputable def ptMathieuPotential (δ : ℝ) (z : ℂ) : ℂ :=
  Complex.cos (2 * z) + Complex.I * (δ : ℂ) * Complex.sin (2 * z)

/-- Unfolds `ptMathieuPotential`. -/
theorem ptMathieuPotential_def (δ : ℝ) :
    ptMathieuPotential δ =
      fun z ↦ Complex.cos (2 * z) + Complex.I * (δ : ℂ) * Complex.sin (2 * z) := by rfl

/-- Evaluates `ptMathieuPotential` at `(δ, z)`. -/
@[simp]
theorem ptMathieuPotential_apply (δ : ℝ) (z : ℂ) :
    ptMathieuPotential δ z =
      Complex.cos (2 * z) + Complex.I * (δ : ℂ) * Complex.sin (2 * z) := by
  rw [ptMathieuPotential_def]

/-- The usual Hermitian Mathieu differential operator $-\psi''(z) + 2q\cos(2z)\psi(z)$. -/
noncomputable def mathieuOperator (q : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -deriv (deriv ψ) z + 2 * (q : ℂ) * Complex.cos (2 * z) * ψ z

/-- Unfolds `mathieuOperator`. -/
theorem mathieuOperator_def (q : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    mathieuOperator q ψ z = -deriv (deriv ψ) z + 2 * (q : ℂ) * Complex.cos (2 * z) * ψ z := by
  rfl

/-- The generalized $\mathcal{PT}$-symmetric Mathieu differential operator
$-\psi''(z) + 2q V(z, \delta)\psi(z)$. -/
noncomputable def deformedMathieuOperator (q δ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -deriv (deriv ψ) z + 2 * (q : ℂ) * ptMathieuPotential δ z * ψ z

/-- Unfolds `deformedMathieuOperator`. -/
theorem deformedMathieuOperator_def (q δ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    deformedMathieuOperator q δ ψ z =
      -deriv (deriv ψ) z + 2 * (q : ℂ) * ptMathieuPotential δ z * ψ z := by rfl

/-- The reduced Hermitian shifted Mathieu operator $-\varphi''(x) - 4Q\sin^2(x)\varphi(x)$
along $x \in \mathbb{R}$. -/
noncomputable def hermitianShiftedMathieuOp (Q : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv φ) x - 4 * (Q : ℂ) * ((Real.sin x ^ 2 : ℝ) : ℂ) * φ x

/-- Unfolds `hermitianShiftedMathieuOp`. -/
theorem hermitianShiftedMathieuOp_def (Q : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    hermitianShiftedMathieuOp Q φ x =
      -deriv (deriv φ) x - 4 * (Q : ℂ) * ((Real.sin x ^ 2 : ℝ) : ℂ) * φ x := by rfl

/-- Repaired imaginary shift parameter $\alpha(\delta) = \frac{1}{2}\mathrm{artanh}(\delta)$
for $\delta \in (-1, 1)$, matching
$\mathrm{sgn}(\delta)\cdot \frac{1}{2}\mathrm{arcosh}((1-\delta^2)^{-1/2})$. -/
noncomputable def shiftParam (δ : ℝ) : ℝ := Real.artanh δ / 2

/-- Unfolds `shiftParam`. -/
theorem shiftParam_def : shiftParam = fun δ ↦ Real.artanh δ / 2 := by rfl

/-- Evaluates `shiftParam` at `δ`. -/
@[simp]
theorem shiftParam_apply (δ : ℝ) : shiftParam δ = Real.artanh δ / 2 := by
  rw [shiftParam_def]

/-- Literal source shift formula
$\alpha_{\mathrm{lit}}(\delta) = \frac{1}{2}\mathrm{arcosh}(\sqrt{1/(1-\delta^2)})$,
which agrees with `shiftParam` on $[0, 1)$ but is nonnegative for $\delta < 0$. -/
noncomputable def shiftParamLit (δ : ℝ) : ℝ :=
  Real.arcosh (Real.sqrt (1 / (1 - δ ^ 2))) / 2

/-- Unfolds `shiftParamLit`. -/
theorem shiftParamLit_def :
    shiftParamLit = fun δ ↦ Real.arcosh (Real.sqrt (1 / (1 - δ ^ 2))) / 2 := by rfl

/-- Evaluates `shiftParamLit` at `δ`. -/
theorem shiftParamLit_apply (δ : ℝ) :
    shiftParamLit δ = Real.arcosh (Real.sqrt (1 / (1 - δ ^ 2))) / 2 := by
  rw [shiftParamLit_def]

/-- Repaired real shift
$\alpha_{\mathrm{Im}}(\delta) = \frac{1}{2}\mathrm{artanh}(\delta^{-1})$
nullifying the real part of $V(x + i\alpha, \delta)$ for $|\delta| > 1$. -/
noncomputable def shiftParamIm (δ : ℝ) : ℝ := Real.artanh (δ⁻¹) / 2

/-- Unfolds `shiftParamIm`. -/
theorem shiftParamIm_def : shiftParamIm = fun δ ↦ Real.artanh (δ⁻¹) / 2 := by rfl

/-- Evaluates `shiftParamIm` at `δ`. -/
@[simp]
theorem shiftParamIm_apply (δ : ℝ) : shiftParamIm δ = Real.artanh (δ⁻¹) / 2 := by
  rw [shiftParamIm_def]

/-- Real deformed Hermitian potential $\mathcal{V}(x, \delta) = \sqrt{1 - \delta^2}\sin^2(x)$. -/
noncomputable def deformedHermitianPotential (δ x : ℝ) : ℝ :=
  Real.sqrt (1 - δ ^ 2) * Real.sin x ^ 2

/-- Unfolds `deformedHermitianPotential`. -/
theorem deformedHermitianPotential_def (δ : ℝ) :
    deformedHermitianPotential δ = fun x ↦ Real.sqrt (1 - δ ^ 2) * Real.sin x ^ 2 := by rfl

/-- Evaluates `deformedHermitianPotential` at `(δ, x)`. -/
@[simp]
theorem deformedHermitianPotential_apply (δ x : ℝ) :
    deformedHermitianPotential δ x = Real.sqrt (1 - δ ^ 2) * Real.sin x ^ 2 := by
  rw [deformedHermitianPotential_def]

/-- Cosineoidal Hermitian reduced potential $\sqrt{1 - \delta^2}\cos(2x)$ for $|\delta| < 1$. -/
noncomputable def deformedCosPotential (δ x : ℝ) : ℝ :=
  Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x)

/-- Unfolds `deformedCosPotential`. -/
theorem deformedCosPotential_def (δ : ℝ) :
    deformedCosPotential δ = fun x ↦ Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x) := by rfl

/-- Evaluates `deformedCosPotential` at `(δ, x)`. -/
@[simp]
theorem deformedCosPotential_apply (δ x : ℝ) :
    deformedCosPotential δ x = Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x) := by
  rw [deformedCosPotential_def]

/-- Purely imaginary reduced potential $i \sin(2x)\sqrt{\delta^2 - 1}$ for $|\delta| > 1$. -/
noncomputable def deformedImPotential (δ x : ℝ) : ℂ :=
  Complex.I * (Real.sin (2 * x) : ℂ) * (Real.sqrt (δ ^ 2 - 1) : ℂ)

/-- Unfolds `deformedImPotential`. -/
theorem deformedImPotential_def (δ : ℝ) :
    deformedImPotential δ =
      fun x ↦ Complex.I * (Real.sin (2 * x) : ℂ) * (Real.sqrt (δ ^ 2 - 1) : ℂ) := by rfl

/-- Evaluates `deformedImPotential` at `(δ, x)`. -/
@[simp]
theorem deformedImPotential_apply (δ x : ℝ) :
    deformedImPotential δ x =
      Complex.I * (Real.sin (2 * x) : ℂ) * (Real.sqrt (δ ^ 2 - 1) : ℂ) := by
  rw [deformedImPotential_def]

/-! ### Section 2 & 4: Zero-Dimensional Partition Integrals and Transseries Coefficients -/

/-- Zero-dimensional Hermitian Mathieu partition integral
$Z_U(g) = \frac{1}{g\sqrt{\pi}} \int_{-\pi/2}^{\pi/2} \exp(-\sin^2(z)/g^2)\,dz$. -/
noncomputable def usualPartitionIntegral (g : ℝ) : ℝ :=
  (g * Real.sqrt Real.pi)⁻¹ *
    ∫ z in (-Real.pi / 2)..(Real.pi / 2), Real.exp (-(g ^ 2)⁻¹ * Real.sin z ^ 2)

/-- Unfolds `usualPartitionIntegral`. -/
theorem usualPartitionIntegral_def (g : ℝ) :
    usualPartitionIntegral g =
      (g * Real.sqrt Real.pi)⁻¹ *
        ∫ z in (-Real.pi / 2)..(Real.pi / 2), Real.exp (-(g ^ 2)⁻¹ * Real.sin z ^ 2) := by rfl

/-- Perturbative transseries coefficient
$a_0(k) = \frac{\Gamma(k + 1/2)^2}{\Gamma(k + 1)\Gamma(1/2)^2}$. -/
noncomputable def transseriesCoeff (k : ℕ) : ℝ :=
  Real.Gamma (k + 1 / 2) ^ 2 / (Real.Gamma (k + 1) * Real.Gamma (1 / 2) ^ 2)

/-- Unfolds `transseriesCoeff`. -/
theorem transseriesCoeff_def (k : ℕ) :
    transseriesCoeff k =
      Real.Gamma (k + 1 / 2) ^ 2 / (Real.Gamma (k + 1) * Real.Gamma (1 / 2) ^ 2) := by rfl

/-- Effective inverse coupling $A(\delta, g^2) = g^{-2}\sqrt{1 - \delta^2}$. -/
noncomputable def effectiveCouplingInv (δ g : ℝ) : ℝ :=
  (g ^ 2)⁻¹ * Real.sqrt (1 - δ ^ 2)

/-- Unfolds `effectiveCouplingInv`. -/
theorem effectiveCouplingInv_def (δ g : ℝ) :
    effectiveCouplingInv δ g = (g ^ 2)⁻¹ * Real.sqrt (1 - δ ^ 2) := by rfl

/-- Evaluates `effectiveCouplingInv` at `(δ, g)`. -/
@[simp]
theorem effectiveCouplingInv_apply (δ g : ℝ) :
    effectiveCouplingInv δ g = (g ^ 2)⁻¹ * Real.sqrt (1 - δ ^ 2) := by
  rw [effectiveCouplingInv_def]

/-- $\delta$-deformed partition integral
$Z(\delta, g^2) = \frac{2(1-\delta^2)^{1/4}}{g\sqrt{\pi}}
\int_0^{\pi/2} \exp\!\bigl(-\frac{\sqrt{1-\delta^2}}{g^2}\sin^2 x\bigr)\,dx$. -/
noncomputable def deformedPartitionIntegral (δ g : ℝ) : ℝ :=
  ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.sqrt Real.pi)) *
    (2 * ∫ x in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-effectiveCouplingInv δ g * Real.sin x ^ 2))

/-- Unfolds `deformedPartitionIntegral`. -/
theorem deformedPartitionIntegral_def (δ g : ℝ) :
    deformedPartitionIntegral δ g =
      ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.sqrt Real.pi)) *
        (2 * ∫ x in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-effectiveCouplingInv δ g * Real.sin x ^ 2)) := by rfl

/-- Repaired $k$-th binomial Laplace term for $Z(\delta, g^2)$ with negative damping exponent
$\exp(-s\sqrt{1-\delta^2}/g^2)$. -/
noncomputable def deformedLaplaceTerm (δ g : ℝ) (k : ℕ) : ℝ :=
  ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
    (Real.Gamma (k + 1 / 2) / (Real.Gamma (k + 1) * Real.Gamma (1 / 2))) *
      ∫ s in (0 : ℝ)..1, s ^ ((k : ℝ) - 1 / 2) * Real.exp (-s * effectiveCouplingInv δ g)

/-- Unfolds `deformedLaplaceTerm`. -/
theorem deformedLaplaceTerm_def (δ g : ℝ) (k : ℕ) :
    deformedLaplaceTerm δ g k =
      ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
        (Real.Gamma (k + 1 / 2) / (Real.Gamma (k + 1) * Real.Gamma (1 / 2))) *
          ∫ s in (0 : ℝ)..1,
            s ^ ((k : ℝ) - 1 / 2) * Real.exp (-s * effectiveCouplingInv δ g) := by rfl

/-- Literal printed $k$-th term in Section 4 (`Text-Instanton.tex:219`) with positive
exponent $\exp(+s\sqrt{1-\delta^2}/g^2)$. -/
noncomputable def deformedLaplaceTermLit (δ g : ℝ) (k : ℕ) : ℝ :=
  ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
    (Real.Gamma (k + 1 / 2) / (Real.Gamma (k + 1) * Real.Gamma (1 / 2))) *
      ∫ s in (0 : ℝ)..1, s ^ ((k : ℝ) - 1 / 2) * Real.exp (s * effectiveCouplingInv δ g)

/-- Unfolds `deformedLaplaceTermLit`. -/
theorem deformedLaplaceTermLit_def (δ g : ℝ) (k : ℕ) :
    deformedLaplaceTermLit δ g k =
      ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
        (Real.Gamma (k + 1 / 2) / (Real.Gamma (k + 1) * Real.Gamma (1 / 2))) *
          ∫ s in (0 : ℝ)..1,
            s ^ ((k : ℝ) - 1 / 2) * Real.exp (s * effectiveCouplingInv δ g) := by rfl

/-- Rescaled perturbative thimble integral $\sqrt{A/\pi}\cdot 2\int_0^{\pi/2} e^{-A\sin^2 x}\,dx$.
-/
noncomputable def usualPerturbativeThimbleIntegral (A : ℝ) : ℝ :=
  Real.sqrt (A / Real.pi) *
    (2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin x ^ 2))

/-- Unfolds `usualPerturbativeThimbleIntegral`. -/
theorem usualPerturbativeThimbleIntegral_def (A : ℝ) :
    usualPerturbativeThimbleIntegral A =
      Real.sqrt (A / Real.pi) *
        (2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin x ^ 2)) := by rfl

/-- Non-perturbative saddle Lefschetz thimble integral along $z = \pi/2 + i y$ ($y \in \mathbb{R}$),
$\sqrt{A/\pi} \int_{-\infty}^\infty \exp(-A(1 + \sinh^2 y))\,dy$. -/
noncomputable def npThimbleIntegral (A : ℝ) : ℝ :=
  Real.sqrt (A / Real.pi) * ∫ y in Set.Ioi (0 : ℝ), 2 * Real.exp (-A * (1 + Real.sinh y ^ 2))

/-- Unfolds `npThimbleIntegral`. -/
theorem npThimbleIntegral_def (A : ℝ) :
    npThimbleIntegral A =
      Real.sqrt (A / Real.pi) *
        ∫ y in Set.Ioi (0 : ℝ), 2 * Real.exp (-A * (1 + Real.sinh y ^ 2)) := by rfl

/-! ### Section 2.2 & 5: Instanton Solutions and Euclidean Actions -/

/-- Usual Hermitian instanton solution $x_{U,\mathcal{I}}(t) = 2\arctan(\exp(\sqrt{2}\,t))$. -/
noncomputable def usualInstanton (t : ℝ) : ℝ := 2 * Real.arctan (Real.exp (Real.sqrt 2 * t))

/-- Unfolds `usualInstanton`. -/
theorem usualInstanton_def :
    usualInstanton = fun t ↦ 2 * Real.arctan (Real.exp (Real.sqrt 2 * t)) := by rfl

/-- Evaluates `usualInstanton` at `t`. -/
@[simp]
theorem usualInstanton_apply (t : ℝ) :
    usualInstanton t = 2 * Real.arctan (Real.exp (Real.sqrt 2 * t)) := by
  rw [usualInstanton_def]

/-- General-parameter usual Hermitian instanton solving $\dot{x}_U = \sqrt{2 V_U(x_U)/(m g^2)}$
for $m, g > 0$. -/
noncomputable def usualInstantonWith (m g t : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (Real.sqrt (2 / (m * g ^ 2)) * t))

/-- Unfolds `usualInstantonWith`. -/
theorem usualInstantonWith_def (m g : ℝ) :
    usualInstantonWith m g =
      fun t ↦ 2 * Real.arctan (Real.exp (Real.sqrt (2 / (m * g ^ 2)) * t)) := by rfl

/-- Evaluates `usualInstantonWith` at `(m, g, t)`. -/
@[simp]
theorem usualInstantonWith_apply (m g t : ℝ) :
    usualInstantonWith m g t =
      2 * Real.arctan (Real.exp (Real.sqrt (2 / (m * g ^ 2)) * t)) := by
  rw [usualInstantonWith_def]

/-- Usual Hermitian instanton action $\int_0^\pi \sqrt{2 V_U(x)}\,dx$. -/
noncomputable def usualInstantonAction : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, Real.sqrt (2 * hermitianMathieuPotentialReal x)

/-- Unfolds `usualInstantonAction`. -/
theorem usualInstantonAction_def :
    usualInstantonAction =
      ∫ x in (0 : ℝ)..Real.pi, Real.sqrt (2 * hermitianMathieuPotentialReal x) := by rfl

/-- Deformed instanton harmonic frequency $\omega(\delta) = \sqrt{2\sqrt{1-\delta^2}}$. -/
noncomputable def instantonFreq (δ : ℝ) : ℝ := Real.sqrt (2 * Real.sqrt (1 - δ ^ 2))

/-- Unfolds `instantonFreq`. -/
theorem instantonFreq_def :
    instantonFreq = fun δ ↦ Real.sqrt (2 * Real.sqrt (1 - δ ^ 2)) := by rfl

/-- Evaluates `instantonFreq` at `δ`. -/
@[simp]
theorem instantonFreq_apply (δ : ℝ) :
    instantonFreq δ = Real.sqrt (2 * Real.sqrt (1 - δ ^ 2)) := by
  rw [instantonFreq_def]

/-- Deformed instanton solution
$x_{\mathcal{I}}(t) = 2\mathrm{arccot}(\exp(-t\sqrt{2\sqrt{1-\delta^2}}))$. -/
noncomputable def deformedInstanton (δ t : ℝ) : ℝ :=
  2 * Real.arccot (Real.exp (-t * instantonFreq δ))

/-- Unfolds `deformedInstanton`. -/
theorem deformedInstanton_def (δ : ℝ) :
    deformedInstanton δ = fun t ↦ 2 * Real.arccot (Real.exp (-t * instantonFreq δ)) := by rfl

/-- Evaluates `deformedInstanton` at `(δ, t)`. -/
@[simp]
theorem deformedInstanton_apply (δ t : ℝ) :
    deformedInstanton δ t = 2 * Real.arccot (Real.exp (-t * instantonFreq δ)) := by
  rw [deformedInstanton_def]

/-- Complete complex-constant expression from Eq. (`eq:completesol`) in Section 5,
$-4\arctan\!\bigl(e^{-\omega t} - \sqrt{1 + e^{-2\omega t}}\bigr) + 4\pi C_1$. -/
noncomputable def deformedInstantonComplete (δ : ℝ) (C₁ : ℂ) (t : ℝ) : ℂ :=
  -4 * (Real.arctan
      (Real.exp (-t * instantonFreq δ) -
        Real.sqrt (1 + Real.exp (-2 * t * instantonFreq δ))) : ℂ) +
    4 * (Real.pi : ℂ) * C₁

/-- Unfolds `deformedInstantonComplete`. -/
theorem deformedInstantonComplete_def (δ : ℝ) (C₁ : ℂ) :
    deformedInstantonComplete δ C₁ = fun t ↦
      -4 * (Real.arctan
          (Real.exp (-t * instantonFreq δ) -
            Real.sqrt (1 + Real.exp (-2 * t * instantonFreq δ))) : ℂ) +
        4 * (Real.pi : ℂ) * C₁ := by rfl

/-- Evaluates `deformedInstantonComplete` at `(δ, C₁, t)`. -/
@[simp]
theorem deformedInstantonComplete_apply (δ : ℝ) (C₁ : ℂ) (t : ℝ) :
    deformedInstantonComplete δ C₁ t =
      -4 * (Real.arctan
          (Real.exp (-t * instantonFreq δ) -
            Real.sqrt (1 + Real.exp (-2 * t * instantonFreq δ))) : ℂ) +
        4 * (Real.pi : ℂ) * C₁ := by
  rw [deformedInstantonComplete_def]

/-- Deformed instanton action $\int_0^\pi \sqrt{2}(1-\delta^2)^{1/4}\sin(x)\,dx$. -/
noncomputable def deformedInstantonAction (δ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, Real.sqrt 2 * (1 - δ ^ 2) ^ ((1 : ℝ) / 4) * Real.sin x

/-- Unfolds `deformedInstantonAction`. -/
theorem deformedInstantonAction_def (δ : ℝ) :
    deformedInstantonAction δ =
      ∫ x in (0 : ℝ)..Real.pi, Real.sqrt 2 * (1 - δ ^ 2) ^ ((1 : ℝ) / 4) * Real.sin x := by rfl

/-- Repaired complex $\delta = 1$ solution $z_{\mathcal{I}}(t) = i\ln(-i\sqrt{2}\,t)$
of $\dot{z} = \sqrt{2}\,e^{iz}$ for $V(z, 1) = e^{2iz}$. -/
noncomputable def deltaOneInstanton (t : ℝ) : ℂ :=
  Complex.I * Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ))

/-- Unfolds `deltaOneInstanton`. -/
theorem deltaOneInstanton_def :
    deltaOneInstanton =
      fun t : ℝ ↦ Complex.I * Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) := by rfl

/-- Evaluates `deltaOneInstanton` at `t`. -/
theorem deltaOneInstanton_apply (t : ℝ) :
    deltaOneInstanton t = Complex.I * Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) := by
  rw [deltaOneInstanton_def]

/-- Literal $\delta = 1$ formula $z_{\mathcal{I}}(t) = 2i\ln(-i t\sqrt{2}/2)$ from the source text.
-/
noncomputable def deltaOneInstantonLit (t : ℝ) : ℂ :=
  2 * Complex.I * Complex.log (-Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2)

/-- Unfolds `deltaOneInstantonLit`. -/
theorem deltaOneInstantonLit_def :
    deltaOneInstantonLit =
      fun t : ℝ ↦ 2 * Complex.I * Complex.log (-Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2) := by
  rfl

/-- Evaluates `deltaOneInstantonLit` at `t`. -/
theorem deltaOneInstantonLit_apply (t : ℝ) :
    deltaOneInstantonLit t =
      2 * Complex.I * Complex.log (-Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2) := by
  rw [deltaOneInstantonLit_def]

/-! ### Section 6: Dilute Gas of Deformed Instantons -/

/-- Dilute instanton gas double series over instanton/anti-instanton numbers $(n, \bar{n})$ with
fixed topological charge $n - \bar{n} = \Delta$. -/
noncomputable def diluteGasSum (y : ℝ) (Δ : ℤ) : ℝ :=
  ∑' p : ℕ × ℕ,
    if (p.1 : ℤ) - (p.2 : ℤ) = Δ then
      y ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))
    else 0

/-- Unfolds `diluteGasSum`. -/
theorem diluteGasSum_def (y : ℝ) (Δ : ℤ) :
    diluteGasSum y Δ =
      ∑' p : ℕ × ℕ,
        if (p.1 : ℤ) - (p.2 : ℤ) = Δ then
          y ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))
        else 0 := by rfl

/-- Repaired dilute instanton gas Euclidean transition amplitude
$\langle j_+ \mid e^{-HT/\hbar} \mid j_- \rangle$. -/
noncomputable def diluteGasTransitionAmp (ω K S hbar T : ℝ) (jPlus jMinus : ℤ) : ℝ :=
  Real.sqrt (ω / (Real.pi * hbar)) * Real.exp (-(ω * T / 2)) *
    diluteGasSum (K * Real.exp (-S / hbar) * T) (jPlus - jMinus)

/-- Unfolds `diluteGasTransitionAmp`. -/
theorem diluteGasTransitionAmp_def (ω K S hbar T : ℝ) (jPlus jMinus : ℤ) :
    diluteGasTransitionAmp ω K S hbar T jPlus jMinus =
      Real.sqrt (ω / (Real.pi * hbar)) * Real.exp (-(ω * T / 2)) *
        diluteGasSum (K * Real.exp (-S / hbar) * T) (jPlus - jMinus) := by rfl

/-- Exponential-series weight $y^k / k!$. -/
noncomputable def poissonWeight (y : ℝ) (k : ℕ) : ℝ := y ^ k / (Nat.factorial k : ℝ)

/-- Unfolds `poissonWeight`. -/
theorem poissonWeight_def (y : ℝ) (k : ℕ) :
    poissonWeight y k = y ^ k / (Nat.factorial k : ℝ) := by rfl

/-- Evaluates `poissonWeight` at `(y, k)`. -/
@[simp]
theorem poissonWeight_apply (y : ℝ) (k : ℕ) :
    poissonWeight y k = y ^ k / (Nat.factorial k : ℝ) := by
  rw [poissonWeight_def]

/-! ### Section 7: Tilted $\delta$-Deformed Washboard Potential and Josephson Junctions -/

/-- Tilted $\delta$-deformed washboard potential
$V(X) = -\frac{\sqrt{1-\delta^2}}{2}V_0\bigl(\cos(\frac{2\pi X}{X_0}) - \frac{1}{2}\bigr)
- V_{\mathrm{tilt}}\frac{2\pi X}{X_0}$. -/
noncomputable def washboardPotential (δ V₀ Vtilt X₀ X : ℝ) : ℝ :=
  -(Real.sqrt (1 - δ ^ 2) / 2) * V₀ * (Real.cos (2 * Real.pi * X / X₀) - 1 / 2) -
    Vtilt * (2 * Real.pi * X / X₀)

/-- Unfolds `washboardPotential`. -/
theorem washboardPotential_def (δ V₀ Vtilt X₀ : ℝ) :
    washboardPotential δ V₀ Vtilt X₀ = fun X ↦
      -(Real.sqrt (1 - δ ^ 2) / 2) * V₀ * (Real.cos (2 * Real.pi * X / X₀) - 1 / 2) -
        Vtilt * (2 * Real.pi * X / X₀) := by rfl

/-- Evaluates `washboardPotential` at `X`. -/
@[simp]
theorem washboardPotential_apply (δ V₀ Vtilt X₀ X : ℝ) :
    washboardPotential δ V₀ Vtilt X₀ X =
      -(Real.sqrt (1 - δ ^ 2) / 2) * V₀ * (Real.cos (2 * Real.pi * X / X₀) - 1 / 2) -
        Vtilt * (2 * Real.pi * X / X₀) := by
  rw [washboardPotential_def]

/-- Local minimum coordinate $X_1 \in (0, X_0/4)$ of the tilted washboard potential. -/
noncomputable def washboardMinPoint (δ V₀ Vtilt X₀ : ℝ) : ℝ :=
  (X₀ / (2 * Real.pi)) * Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2))

/-- Unfolds `washboardMinPoint`. -/
theorem washboardMinPoint_def (δ V₀ Vtilt X₀ : ℝ) :
    washboardMinPoint δ V₀ Vtilt X₀ =
      (X₀ / (2 * Real.pi)) * Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) := by rfl

/-- Local maximum coordinate $X_2 = X_0 / 2 - X_1 \in (X_0/4, X_0/2)$ of the tilted washboard. -/
noncomputable def washboardMaxPoint (δ V₀ Vtilt X₀ : ℝ) : ℝ :=
  X₀ / 2 - washboardMinPoint δ V₀ Vtilt X₀

/-- Unfolds `washboardMaxPoint`. -/
theorem washboardMaxPoint_def (δ V₀ Vtilt X₀ : ℝ) :
    washboardMaxPoint δ V₀ Vtilt X₀ = X₀ / 2 - washboardMinPoint δ V₀ Vtilt X₀ := by rfl

/-- Analytical barrier height formula
$V_b = 2\sqrt{((1-\delta^2)/4)V_0^2 - V_{\mathrm{tilt}}^2} -
2V_{\mathrm{tilt}}\arccos\bigl((V_{\mathrm{tilt}}/V_0)/(\sqrt{1-\delta^2}/2)\bigr)$. -/
noncomputable def washboardBarrierHeight (δ V₀ Vtilt : ℝ) : ℝ :=
  2 * Real.sqrt ((1 - δ ^ 2) / 4 * V₀ ^ 2 - Vtilt ^ 2) -
    2 * Vtilt * Real.arccos ((Vtilt / V₀) / (Real.sqrt (1 - δ ^ 2) / 2))

/-- Unfolds `washboardBarrierHeight`. -/
theorem washboardBarrierHeight_def (δ V₀ Vtilt : ℝ) :
    washboardBarrierHeight δ V₀ Vtilt =
      2 * Real.sqrt ((1 - δ ^ 2) / 4 * V₀ ^ 2 - Vtilt ^ 2) -
        2 * Vtilt * Real.arccos ((Vtilt / V₀) / (Real.sqrt (1 - δ ^ 2) / 2)) := by rfl

/-- Critical deformation threshold $\sqrt{1 - 4 V_{\mathrm{tilt}}^2 / V_0^2}$ separating the
tunneling and barrierless regimes. -/
noncomputable def criticalDelta (V₀ Vtilt : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * Vtilt ^ 2 / V₀ ^ 2)

/-- Unfolds `criticalDelta`. -/
theorem criticalDelta_def (V₀ Vtilt : ℝ) :
    criticalDelta V₀ Vtilt = Real.sqrt (1 - 4 * Vtilt ^ 2 / V₀ ^ 2) := by rfl

/-- Josephson supercurrent relation
$\sqrt{1 - I_c^2 h^2 / (4 V_0^2 \pi^2 e^2)}$ corresponding to $|\delta|$. -/
noncomputable def josephsonDelta (Ic hPlanck eCharge V₀ : ℝ) : ℝ :=
  Real.sqrt (1 - Ic ^ 2 * hPlanck ^ 2 / (4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2))

/-- Unfolds `josephsonDelta`. -/
theorem josephsonDelta_def (Ic hPlanck eCharge V₀ : ℝ) :
    josephsonDelta Ic hPlanck eCharge V₀ =
      Real.sqrt (1 - Ic ^ 2 * hPlanck ^ 2 / (4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2)) := by rfl

/-- Overdamped single-instanton Euclidean action divided by $\hbar$, matching
$\frac{M\gamma X_0^2}{2\pi\hbar}\bigl[1+\ln(\dots)\bigr]$. -/
noncomputable def bounceSingleActionOverHbar (M γ X₀ hbar V₀ ωc δ : ℝ) : ℝ :=
  (M * γ * X₀ ^ 2 / (2 * Real.pi * hbar)) *
    (1 + Real.log (Real.pi ^ 2 * V₀ * Real.sqrt (1 - δ ^ 2) / (M * γ * X₀ ^ 2 * ωc)))

/-- Unfolds `bounceSingleActionOverHbar`. -/
theorem bounceSingleActionOverHbar_def (M γ X₀ hbar V₀ ωc δ : ℝ) :
    bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ =
      (M * γ * X₀ ^ 2 / (2 * Real.pi * hbar)) *
        (1 + Real.log (Real.pi ^ 2 * V₀ * Real.sqrt (1 - δ ^ 2) / (M * γ * X₀ ^ 2 * ωc))) := by
  rfl

/-- Instanton–anti-instanton interaction $W(T)$ at separation $T$ and inverse temperature $\beta$.
-/
noncomputable def bounceInteraction (M γ X₀ hbar β ωc T : ℝ) : ℝ :=
  (M * γ * X₀ ^ 2 / (Real.pi * hbar)) *
    Real.log ((hbar * β * ωc / Real.pi) * Real.sin (Real.pi * T / (hbar * β)))

/-- Unfolds `bounceInteraction`. -/
theorem bounceInteraction_def (M γ X₀ hbar β ωc T : ℝ) :
    bounceInteraction M γ X₀ hbar β ωc T =
      (M * γ * X₀ ^ 2 / (Real.pi * hbar)) *
        Real.log ((hbar * β * ωc / Real.pi) * Real.sin (Real.pi * T / (hbar * β))) := by rfl

/-- Dimensionally consistent dimensionless bounce action $S(T)/\hbar = 2(S_{\mathcal{I}}/\hbar)
+ W(T) - \epsilon T$ with $\epsilon = 2\pi V_{\mathrm{tilt}} / \hbar$. -/
noncomputable def bounceTotalActionOverHbar (M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ) : ℝ :=
  2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ +
    bounceInteraction M γ X₀ hbar β ωc T - (2 * Real.pi * Vtilt / hbar) * T

/-- Unfolds `bounceTotalActionOverHbar`. -/
theorem bounceTotalActionOverHbar_def (M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ) :
    bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T =
      2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ +
        bounceInteraction M γ X₀ hbar β ωc T - (2 * Real.pi * Vtilt / hbar) * T := by rfl

/-- Literal source bounce formula dividing `bounceSingleActionOverHbar` by $\hbar$ a second time.
-/
noncomputable def bounceTotalActionOverHbarLit (M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ) : ℝ :=
  2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ / hbar +
    bounceInteraction M γ X₀ hbar β ωc T - (2 * Real.pi * Vtilt / hbar) * T

/-- Unfolds `bounceTotalActionOverHbarLit`. -/
theorem bounceTotalActionOverHbarLit_def (M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ) :
    bounceTotalActionOverHbarLit M γ X₀ hbar β ωc V₀ Vtilt δ T =
      2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ / hbar +
        bounceInteraction M γ X₀ hbar β ωc T - (2 * Real.pi * Vtilt / hbar) * T := by rfl

/-! ### Appendix A: Original-Axis Parameterization -/

/-- Hyperbolic parameterization $\delta(\epsilon) = -\tanh(\epsilon)$. -/
noncomputable def deltaFromEpsilon (ε : ℝ) : ℝ := -Real.tanh ε

/-- Unfolds `deltaFromEpsilon`. -/
theorem deltaFromEpsilon_def : deltaFromEpsilon = fun ε ↦ -Real.tanh ε := by rfl

/-- Evaluates `deltaFromEpsilon` at `ε`. -/
@[simp]
theorem deltaFromEpsilon_apply (ε : ℝ) : deltaFromEpsilon ε = -Real.tanh ε := by
  rw [deltaFromEpsilon_def]

/-- Original-axis complex cosine potential $\cos(2z + i\epsilon)/\cos(i\epsilon)$. -/
noncomputable def appendixPotential (ε : ℝ) (z : ℂ) : ℂ :=
  Complex.cos (2 * z + Complex.I * (ε : ℂ)) / Complex.cos (Complex.I * (ε : ℂ))

/-- Unfolds `appendixPotential`. -/
theorem appendixPotential_def (ε : ℝ) :
    appendixPotential ε =
      fun z ↦ Complex.cos (2 * z + Complex.I * (ε : ℂ)) / Complex.cos (Complex.I * (ε : ℂ)) := by
  rfl

/-- Evaluates `appendixPotential` at `(ε, z)`. -/
@[simp]
theorem appendixPotential_apply (ε : ℝ) (z : ℂ) :
    appendixPotential ε z =
      Complex.cos (2 * z + Complex.I * (ε : ℂ)) / Complex.cos (Complex.I * (ε : ℂ)) := by
  rw [appendixPotential_def]

/-- Literal printed sine-squared potential $2\sin^2(z + i\epsilon)/\cos(i\epsilon)$. -/
noncomputable def appendixInstantonPotentialLit (ε : ℝ) (z : ℂ) : ℂ :=
  2 * Complex.sin (z + Complex.I * (ε : ℂ)) ^ 2 / Complex.cos (Complex.I * (ε : ℂ))

/-- Unfolds `appendixInstantonPotentialLit`. -/
theorem appendixInstantonPotentialLit_def (ε : ℝ) :
    appendixInstantonPotentialLit ε =
      fun z ↦ 2 * Complex.sin (z + Complex.I * (ε : ℂ)) ^ 2 / Complex.cos (Complex.I * (ε : ℂ)) :=
  by rfl

/-- Literal printed shifted instanton formula
$z_{\mathcal{I}}(t) = -i\epsilon + 2\arctan(\exp(2t\sqrt{\mathrm{sech}(\epsilon)}))$. -/
noncomputable def appendixInstantonLit (ε t : ℝ) : ℂ :=
  -Complex.I * (ε : ℂ) +
    2 * (Real.arctan (Real.exp (2 * t * Real.sqrt (Real.cosh ε)⁻¹)) : ℂ)

/-- Unfolds `appendixInstantonLit`. -/
theorem appendixInstantonLit_def (ε : ℝ) :
    appendixInstantonLit ε = fun t ↦
      -Complex.I * (ε : ℂ) +
        2 * (Real.arctan (Real.exp (2 * t * Real.sqrt (Real.cosh ε)⁻¹)) : ℂ) := by rfl

/-- Repaired original-axis sine-squared potential $\sin^2(z + i\epsilon/2)/\cos(i\epsilon)$
matching the $1/2$ factor in $(1 - \cos(2z + i\epsilon)) / (2\cos(i\epsilon))$. -/
noncomputable def appendixInstantonPotentialRepaired (ε : ℝ) (z : ℂ) : ℂ :=
  Complex.sin (z + Complex.I * ((ε / 2 : ℝ) : ℂ)) ^ 2 / Complex.cos (Complex.I * (ε : ℂ))

/-- Unfolds `appendixInstantonPotentialRepaired`. -/
theorem appendixInstantonPotentialRepaired_def (ε : ℝ) :
    appendixInstantonPotentialRepaired ε = fun z ↦
      Complex.sin (z + Complex.I * ((ε / 2 : ℝ) : ℂ)) ^ 2 /
        Complex.cos (Complex.I * (ε : ℂ)) := by rfl

/-- Repaired original-axis instanton solution whose real part equals
`deformedInstanton (-Real.tanh ε) t`. -/
noncomputable def appendixInstantonRepaired (ε t : ℝ) : ℂ :=
  -Complex.I * ((ε / 2 : ℝ) : ℂ) +
    2 * (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ)

/-- Unfolds `appendixInstantonRepaired`. -/
theorem appendixInstantonRepaired_def (ε : ℝ) :
    appendixInstantonRepaired ε = fun t ↦
      -Complex.I * ((ε / 2 : ℝ) : ℂ) +
        2 * (Real.arctan (Real.exp (t * Real.sqrt (2 * (Real.cosh ε)⁻¹))) : ℂ) := by rfl

end Papers.arxiv_2207_14407
