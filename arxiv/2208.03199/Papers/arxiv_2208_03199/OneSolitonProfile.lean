module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.Defs

/-!
# Bullough–Dodd One-Soliton, Dyson Scaling, and Sturm–Liouville Zero-Mode Definitions

Definitions and `@[simp]`/`_def` APIs for the Type-I and Type-II Bullough–Dodd one-soliton
families, peakon and double-peakon singularity loci, 2D complex-moduli target metrics, Dyson
scaling and quadratic momentum differential operators, and Sturm–Liouville stability potentials
and zero modes of `arXiv:2208.03199v1` under standard Lean axioms.

## Main declarations

- **Type-I one-solitons & peakon poles**:
  `phiOneArg`, `phiOneRatioPlus`, `phiOneRatioMinus`, `phiOnePlus`, `phiOneMinus`,
  `phiOneStaticPlus`, `phiOneStaticMinus`, `brightOnePeakonPole`, `darkDoublePeakonPolePlus`,
  `darkDoublePeakonPoleMinus`, `oneSolitonComplex2DMetric`, `printedOneSolitonExpectation`.
- **Type-II complex-moduli one-solitons & Dyson scaling**:
  `sixthRootOmega`, `halfSixthRootOmegaPlus`, `halfSixthRootOmegaMinus`, `phiComplexOnePlus`,
  `phiComplexOneMinus`, `phiComplexOneStaticPlus`, `phiComplexOneStaticMinus`,
  `phiComplexTwoModuliPlus`, `phiComplexTwoModuliMinus`, `complexModuliMetricPlus`,
  `complexModuliMetricMinus`, `printedComplexModuliMetricMinus`, `dysonScale`, `quadDiffOp`.
- **Sturm–Liouville stability operator & zero modes**:
  `sturmLiouvillePotential`, `IsSturmLiouvilleEigenmode`, `zeroModePotentialPlus`,
  `zeroModePotentialMinus`, `printedZeroModePotentialMinus`, `zeroModePlus`, `zeroModeMinus`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Sections 3.1–3.3.

## Formalization Notes

Both repaired and literally printed expressions are defined where `arXiv:2208.03199v1` contains a
sign or hyperbolic-numerator discrepancy (`complexModuliMetricMinus` vs
`printedComplexModuliMetricMinus`, `zeroModePotentialMinus` vs `printedZeroModePotentialMinus`);
see `README.md#formalization-notes` and `Papers/arxiv_2208_03199/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex MeasureTheory
open scoped Real Interval

/-! ### Section 3.1: Type-I one-soliton profiles and peakon poles -/

/-- Travelling-wave phase `\beta + \sqrt{k^2 - 3}\,t + k x` of the Type-I Bullough–Dodd one-soliton
family. -/
def phiOneArg (β : ℂ) (k x t : ℝ) : ℂ :=
  β + ((√(k ^ 2 - 3) * t + k * x : ℝ) : ℂ)

theorem phiOneArg_def (β : ℂ) (k : ℝ) :
    phiOneArg β k = fun x t ↦ β + ((√(k ^ 2 - 3) * t + k * x : ℝ) : ℂ) := by rfl

@[simp]
theorem phiOneArg_apply (β : ℂ) (k x t : ℝ) :
    phiOneArg β k x t = β + ((√(k ^ 2 - 3) * t + k * x : ℝ) : ℂ) := by rfl

/-- Rational hyperbolic argument `(\cosh z + 2) / (\cosh z - 1)` of the bright Type-I soliton. -/
def phiOneRatioPlus (z : ℂ) : ℂ :=
  (Complex.cosh z + 2) / (Complex.cosh z - 1)

theorem phiOneRatioPlus_def :
    phiOneRatioPlus = fun z : ℂ ↦ (Complex.cosh z + 2) / (Complex.cosh z - 1) := by rfl

@[simp]
theorem phiOneRatioPlus_apply (z : ℂ) :
    phiOneRatioPlus z = (Complex.cosh z + 2) / (Complex.cosh z - 1) := by rfl

/-- Rational hyperbolic argument `(\cosh z - 2) / (\cosh z + 1)` of the dark Type-I soliton. -/
def phiOneRatioMinus (z : ℂ) : ℂ :=
  (Complex.cosh z - 2) / (Complex.cosh z + 1)

theorem phiOneRatioMinus_def :
    phiOneRatioMinus = fun z : ℂ ↦ (Complex.cosh z - 2) / (Complex.cosh z + 1) := by rfl

@[simp]
theorem phiOneRatioMinus_apply (z : ℂ) :
    phiOneRatioMinus z = (Complex.cosh z - 2) / (Complex.cosh z + 1) := by rfl

/-- Bright Type-I one-soliton profile `\varphi_I^+(x, t) = \ln[(\cosh z + 2)/(\cosh z - 1)]`. -/
def phiOnePlus (β : ℂ) (k x t : ℝ) : ℂ :=
  Complex.log (phiOneRatioPlus (phiOneArg β k x t))

theorem phiOnePlus_def (β : ℂ) (k : ℝ) :
    phiOnePlus β k = fun x t ↦ Complex.log (phiOneRatioPlus (phiOneArg β k x t)) := by rfl

@[simp]
theorem phiOnePlus_apply (β : ℂ) (k x t : ℝ) :
    phiOnePlus β k x t = Complex.log (phiOneRatioPlus (phiOneArg β k x t)) := by rfl

/-- Dark Type-I one-soliton profile `\varphi_I^-(x, t) = \ln[(\cosh z - 2)/(\cosh z + 1)]`. -/
def phiOneMinus (β : ℂ) (k x t : ℝ) : ℂ :=
  Complex.log (phiOneRatioMinus (phiOneArg β k x t))

theorem phiOneMinus_def (β : ℂ) (k : ℝ) :
    phiOneMinus β k = fun x t ↦ Complex.log (phiOneRatioMinus (phiOneArg β k x t)) := by rfl

@[simp]
theorem phiOneMinus_apply (β : ℂ) (k x t : ℝ) :
    phiOneMinus β k x t = Complex.log (phiOneRatioMinus (phiOneArg β k x t)) := by rfl

/-- Static bright Type-I one-soliton `\phi_I^+(x, u) = \ln[(\cosh(u + \sqrt{3}x) + 2) /
(\cosh(u + \sqrt{3}x) - 1)]`. -/
def phiOneStaticPlus (x : ℝ) (u : ℂ) : ℂ :=
  Complex.log (phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ)))

theorem phiOneStaticPlus_def :
    phiOneStaticPlus = fun x u ↦ Complex.log (phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ))) := by rfl

@[simp]
theorem phiOneStaticPlus_apply (x : ℝ) (u : ℂ) :
    phiOneStaticPlus x u = Complex.log (phiOneRatioPlus (u + ((√3 * x : ℝ) : ℂ))) := by rfl

/-- Static dark Type-I one-soliton `\phi_I^-(x, u) = \ln[(\cosh(u + \sqrt{3}x) - 2) /
(\cosh(u + \sqrt{3}x) + 1)]`. -/
def phiOneStaticMinus (x : ℝ) (u : ℂ) : ℂ :=
  Complex.log (phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ)))

theorem phiOneStaticMinus_def :
    phiOneStaticMinus = fun x u ↦ Complex.log (phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ))) := by rfl

@[simp]
theorem phiOneStaticMinus_apply (x : ℝ) (u : ℂ) :
    phiOneStaticMinus x u = Complex.log (phiOneRatioMinus (u + ((√3 * x : ℝ) : ℂ))) := by rfl

/-- Singularity location `x_0(t) = -(\beta + \sqrt{k^2 - 3}\,t) / k` of the unregularized bright
one-peakon. -/
def brightOnePeakonPole (β k t : ℝ) : ℝ :=
  -(β + √(k ^ 2 - 3) * t) / k

theorem brightOnePeakonPole_def (β k : ℝ) :
    brightOnePeakonPole β k = fun t ↦ -(β + √(k ^ 2 - 3) * t) / k := by rfl

@[simp]
theorem brightOnePeakonPole_apply (β k t : ℝ) :
    brightOnePeakonPole β k t = -(β + √(k ^ 2 - 3) * t) / k := by rfl

/-- Singularity location `x_+(t) = -(\beta + \mathrm{arccosh}(2) + \sqrt{k^2 - 3}\,t) / k` of the
unregularized dark double peakon. -/
def darkDoublePeakonPolePlus (β k t : ℝ) : ℝ :=
  -(β + Real.arcosh 2 + √(k ^ 2 - 3) * t) / k

theorem darkDoublePeakonPolePlus_def (β k : ℝ) :
    darkDoublePeakonPolePlus β k = fun t ↦ -(β + Real.arcosh 2 + √(k ^ 2 - 3) * t) / k := by rfl

@[simp]
theorem darkDoublePeakonPolePlus_apply (β k t : ℝ) :
    darkDoublePeakonPolePlus β k t = -(β + Real.arcosh 2 + √(k ^ 2 - 3) * t) / k := by rfl

/-- Singularity location `x_-(t) = -(\beta - \mathrm{arccosh}(2) + \sqrt{k^2 - 3}\,t) / k` of the
unregularized dark double peakon. -/
def darkDoublePeakonPoleMinus (β k t : ℝ) : ℝ :=
  -(β - Real.arcosh 2 + √(k ^ 2 - 3) * t) / k

theorem darkDoublePeakonPoleMinus_def (β k : ℝ) :
    darkDoublePeakonPoleMinus β k = fun t ↦ -(β - Real.arcosh 2 + √(k ^ 2 - 3) * t) / k := by rfl

@[simp]
theorem darkDoublePeakonPoleMinus_apply (β k t : ℝ) :
    darkDoublePeakonPoleMinus β k t = -(β - Real.arcosh 2 + √(k ^ 2 - 3) * t) / k := by rfl

/-- Degenerate 2×2 target metric `2\sqrt{3}\begin{pmatrix} -1 & -i \\ -i & 1 \end{pmatrix}` arising
from promoting `u = u_1 + i u_2` to two real moduli in `\phi_I^\pm`. -/
def oneSolitonComplex2DMetric : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * √3 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (-1 : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => -Complex.I
    | ⟨1, _⟩, ⟨0, _⟩ => -Complex.I
    | ⟨1, _⟩, ⟨1, _⟩ => (1 : ℂ)

@[simp]
theorem oneSolitonComplex2DMetric_00 :
    oneSolitonComplex2DMetric 0 0 = -((2 * √3 : ℝ) : ℂ) := by
  simp [oneSolitonComplex2DMetric]

@[simp]
theorem oneSolitonComplex2DMetric_01 :
    oneSolitonComplex2DMetric 0 1 = -((2 * √3 : ℝ) : ℂ) * Complex.I := by
  simp [oneSolitonComplex2DMetric, mul_neg]

@[simp]
theorem oneSolitonComplex2DMetric_10 :
    oneSolitonComplex2DMetric 1 0 = -((2 * √3 : ℝ) : ℂ) * Complex.I := by
  simp [oneSolitonComplex2DMetric, mul_neg]

@[simp]
theorem oneSolitonComplex2DMetric_11 :
    oneSolitonComplex2DMetric 1 1 = ((2 * √3 : ℝ) : ℂ) := by
  simp [oneSolitonComplex2DMetric]

/-- Literally printed one-soliton expectation expression `-\frac{1}{k}(\sqrt{k^2 - 3}\,t - \beta)`
with `-\beta` inside the bracket. -/
def printedOneSolitonExpectation (β : ℂ) (k t : ℝ) : ℂ :=
  -(1 / (k : ℂ)) * (((√(k ^ 2 - 3) * t : ℝ) : ℂ) - β)

theorem printedOneSolitonExpectation_def (β : ℂ) (k : ℝ) :
    printedOneSolitonExpectation β k = fun t ↦
      -(1 / (k : ℂ)) * (((√(k ^ 2 - 3) * t : ℝ) : ℂ) - β) := by rfl

@[simp]
theorem printedOneSolitonExpectation_apply (β : ℂ) (k t : ℝ) :
    printedOneSolitonExpectation β k t =
      -(1 / (k : ℂ)) * (((√(k ^ 2 - 3) * t : ℝ) : ℂ) - β) := by rfl

/-! ### Section 3.2: Type-II complex-moduli one-solitons and Dyson scaling -/

/-- Primitive sixth root of unity `\omega = e^{i\pi/3}` (`\omega^3 = -1`, `\omega^6 = 1`). -/
def sixthRootOmega : ℂ :=
  Complex.exp (Complex.I * Real.pi / 3)

theorem sixthRootOmega_def : sixthRootOmega = Complex.exp (Complex.I * Real.pi / 3) := by rfl

/-- Principal square root `\omega^{1/2} = e^{i\pi/6}` of `sixthRootOmega`. -/
def halfSixthRootOmegaPlus : ℂ :=
  Complex.exp (Complex.I * Real.pi / 6)

theorem halfSixthRootOmegaPlus_def :
    halfSixthRootOmegaPlus = Complex.exp (Complex.I * Real.pi / 6) := by rfl

/-- Reciprocal square root `\omega^{-1/2} = e^{-i\pi/6}` of `sixthRootOmega`. -/
def halfSixthRootOmegaMinus : ℂ :=
  Complex.exp (-Complex.I * Real.pi / 6)

theorem halfSixthRootOmegaMinus_def :
    halfSixthRootOmegaMinus = Complex.exp (-Complex.I * Real.pi / 6) := by rfl

/-- Positive-branch Type-II complex one-soliton `\varphi_{II}^+(x, t)` parameterized by `\beta`,
`k`, and dispersion frequency `\nu` satisfying `\nu^2 = k^2 + 3\omega`. -/
def phiComplexOnePlus (β k ν : ℂ) (x t : ℝ) : ℂ :=
  Complex.log (sixthRootOmega ^ (-2 : ℤ) *
    (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
      (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2))

theorem phiComplexOnePlus_def (β k ν : ℂ) :
    phiComplexOnePlus β k ν = fun (x : ℝ) (t : ℝ) ↦
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
          (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2)) := by rfl

@[simp]
theorem phiComplexOnePlus_apply (β k ν : ℂ) (x t : ℝ) :
    phiComplexOnePlus β k ν x t =
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
          (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2)) := by rfl

/-- Negative-branch Type-II complex one-soliton `\varphi_{II}^-(x, t)` parameterized by `\beta`,
`k`, and dispersion frequency `\nu` satisfying `\nu^2 = k^2 + 3\omega^{-1}`. -/
def phiComplexOneMinus (β k ν : ℂ) (x t : ℝ) : ℂ :=
  Complex.log (sixthRootOmega ^ (2 : ℤ) *
    (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
      (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2))

theorem phiComplexOneMinus_def (β k ν : ℂ) :
    phiComplexOneMinus β k ν = fun (x : ℝ) (t : ℝ) ↦
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
          (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2)) := by rfl

@[simp]
theorem phiComplexOneMinus_apply (β k ν : ℂ) (x t : ℝ) :
    phiComplexOneMinus β k ν x t =
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        (1 - 6 * (β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) /
          (1 + β * Complex.exp (ν * (t : ℂ) + k * (x : ℂ))) ^ 2)) := by rfl

/-- Static trigonometric form `\phi_{II}^+(x, u) = \ln[\omega^{-2}(\cos(\sqrt{3}\omega^{1/2}x + u)
- 2) / (\cos(\sqrt{3}\omega^{1/2}x + u) + 1)]`. -/
def phiComplexOneStaticPlus (x : ℝ) (u : ℂ) : ℂ :=
  Complex.log (sixthRootOmega ^ (-2 : ℤ) *
    ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) - 2) /
      (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1)))

theorem phiComplexOneStaticPlus_def :
    phiComplexOneStaticPlus = fun (x : ℝ) (u : ℂ) ↦
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) - 2) /
          (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1))) := by rfl

@[simp]
theorem phiComplexOneStaticPlus_apply (x : ℝ) (u : ℂ) :
    phiComplexOneStaticPlus x u =
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) - 2) /
          (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaPlus + u) + 1))) := by rfl

/-- Static trigonometric form `\phi_{II}^-(x, u) = \ln[\omega^{2}(\cos(\sqrt{3}\omega^{-1/2}x - u)
- 2) / (\cos(\sqrt{3}\omega^{-1/2}x - u) + 1)]`. -/
def phiComplexOneStaticMinus (x : ℝ) (u : ℂ) : ℂ :=
  Complex.log (sixthRootOmega ^ (2 : ℤ) *
    ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) - 2) /
      (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1)))

theorem phiComplexOneStaticMinus_def :
    phiComplexOneStaticMinus = fun (x : ℝ) (u : ℂ) ↦
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) - 2) /
          (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1))) := by rfl

@[simp]
theorem phiComplexOneStaticMinus_apply (x : ℝ) (u : ℂ) :
    phiComplexOneStaticMinus x u =
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        ((Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) - 2) /
          (Complex.cos (((√3 * x : ℝ) : ℂ) * halfSixthRootOmegaMinus - u) + 1))) := by rfl

/-- Two-coordinate static Type-II profile `\phi_2^+(x, a, b)` with real collective coordinates
`(a, b) = (ab 0, ab 1)`. -/
def phiComplexTwoModuliPlus (β₀ β₁ : ℂ) (x : ℝ) (ab : Fin 2 → ℝ) : ℂ :=
  Complex.log (sixthRootOmega ^ (-2 : ℤ) *
    (1 - 6 * β₀ * β₁ *
      Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
      (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2))

theorem phiComplexTwoModuliPlus_def (β₀ β₁ : ℂ) :
    phiComplexTwoModuliPlus β₀ β₁ = fun (x : ℝ) (ab : Fin 2 → ℝ) ↦
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        (1 - 6 * β₀ * β₁ *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
          (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2)) := by rfl

@[simp]
theorem phiComplexTwoModuliPlus_apply (β₀ β₁ : ℂ) (x : ℝ) (ab : Fin 2 → ℝ) :
    phiComplexTwoModuliPlus β₀ β₁ x ab =
      Complex.log (sixthRootOmega ^ (-2 : ℤ) *
        (1 - 6 * β₀ * β₁ *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ)) /
          (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (2 : ℤ))) ^ 2)) := by rfl

/-- Two-coordinate static Type-II profile `\phi_2^-(x, a, b)` with real collective coordinates
`(a, b) = (ab 0, ab 1)`. -/
def phiComplexTwoModuliMinus (β₀ β₁ : ℂ) (x : ℝ) (ab : Fin 2 → ℝ) : ℂ :=
  Complex.log (sixthRootOmega ^ (2 : ℤ) *
    (1 - 6 * β₀ * β₁ *
      Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) /
      (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
        ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2))

theorem phiComplexTwoModuliMinus_def (β₀ β₁ : ℂ) :
    phiComplexTwoModuliMinus β₀ β₁ = fun (x : ℝ) (ab : Fin 2 → ℝ) ↦
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        (1 - 6 * β₀ * β₁ *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) /
          (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2)) := by rfl

@[simp]
theorem phiComplexTwoModuliMinus_apply (β₀ β₁ : ℂ) (x : ℝ) (ab : Fin 2 → ℝ) :
    phiComplexTwoModuliMinus β₀ β₁ x ab =
      Complex.log (sixthRootOmega ^ (2 : ℤ) *
        (1 - 6 * β₀ * β₁ *
          Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ)) /
          (β₀ + β₁ * Complex.exp ((ab 0 : ℂ) + Complex.I * (ab 1 : ℂ) +
            ((√3 * x : ℝ) : ℂ) * sixthRootOmega ^ (-2 : ℤ))) ^ 2)) := by rfl

/-- Target metric `g^+ = 2\sqrt{3}\begin{pmatrix} \omega^4 & -\omega^{5/2} \\ -\omega^{5/2} &
\omega \end{pmatrix}` of `\phi_2^+(x, a, b)`. -/
def complexModuliMetricPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * √3 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => sixthRootOmega ^ (4 : ℤ)
    | ⟨0, _⟩, ⟨1, _⟩ => -(halfSixthRootOmegaPlus ^ (5 : ℕ))
    | ⟨1, _⟩, ⟨0, _⟩ => -(halfSixthRootOmegaPlus ^ (5 : ℕ))
    | ⟨1, _⟩, ⟨1, _⟩ => sixthRootOmega

@[simp]
theorem complexModuliMetricPlus_00 :
    complexModuliMetricPlus 0 0 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (4 : ℤ) := by
  simp [complexModuliMetricPlus]

@[simp]
theorem complexModuliMetricPlus_01 :
    complexModuliMetricPlus 0 1 = -((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaPlus ^ (5 : ℕ) := by
  simp [complexModuliMetricPlus, mul_neg]

@[simp]
theorem complexModuliMetricPlus_10 :
    complexModuliMetricPlus 1 0 = -((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaPlus ^ (5 : ℕ) := by
  simp [complexModuliMetricPlus, mul_neg]

@[simp]
theorem complexModuliMetricPlus_11 :
    complexModuliMetricPlus 1 1 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega := by
  simp [complexModuliMetricPlus]

/-- True target metric `g^- = 2\sqrt{3}\begin{pmatrix} \omega^{-4} & +\omega^{-5/2} \\
+\omega^{-5/2} & \omega^{-1} \end{pmatrix}` of `\phi_2^-(x, a, b)`. -/
def complexModuliMetricMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * √3 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => sixthRootOmega ^ (-4 : ℤ)
    | ⟨0, _⟩, ⟨1, _⟩ => halfSixthRootOmegaMinus ^ (5 : ℕ)
    | ⟨1, _⟩, ⟨0, _⟩ => halfSixthRootOmegaMinus ^ (5 : ℕ)
    | ⟨1, _⟩, ⟨1, _⟩ => sixthRootOmega ^ (-1 : ℤ)

@[simp]
theorem complexModuliMetricMinus_00 :
    complexModuliMetricMinus 0 0 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (-4 : ℤ) := by
  simp [complexModuliMetricMinus]

@[simp]
theorem complexModuliMetricMinus_01 :
    complexModuliMetricMinus 0 1 = ((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) := by
  simp [complexModuliMetricMinus]

@[simp]
theorem complexModuliMetricMinus_10 :
    complexModuliMetricMinus 1 0 = ((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) := by
  simp [complexModuliMetricMinus]

@[simp]
theorem complexModuliMetricMinus_11 :
    complexModuliMetricMinus 1 1 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (-1 : ℤ) := by
  simp [complexModuliMetricMinus]

/-- Printed matrix `2\sqrt{3}\begin{pmatrix} \omega^{-4} & -\omega^{-5/2} \\ -\omega^{-5/2} &
\omega^{-1} \end{pmatrix}` with minus sign on the off-diagonal entries of `g^-`. -/
def printedComplexModuliMetricMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * √3 : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => sixthRootOmega ^ (-4 : ℤ)
    | ⟨0, _⟩, ⟨1, _⟩ => -(halfSixthRootOmegaMinus ^ (5 : ℕ))
    | ⟨1, _⟩, ⟨0, _⟩ => -(halfSixthRootOmegaMinus ^ (5 : ℕ))
    | ⟨1, _⟩, ⟨1, _⟩ => sixthRootOmega ^ (-1 : ℤ)

@[simp]
theorem printedComplexModuliMetricMinus_00 :
    printedComplexModuliMetricMinus 0 0 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (-4 : ℤ) := by
  simp [printedComplexModuliMetricMinus]

@[simp]
theorem printedComplexModuliMetricMinus_01 :
    printedComplexModuliMetricMinus 0 1 =
      -((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) := by
  simp [printedComplexModuliMetricMinus, mul_neg]

@[simp]
theorem printedComplexModuliMetricMinus_10 :
    printedComplexModuliMetricMinus 1 0 =
      -((2 * √3 : ℝ) : ℂ) * halfSixthRootOmegaMinus ^ (5 : ℕ) := by
  simp [printedComplexModuliMetricMinus, mul_neg]

@[simp]
theorem printedComplexModuliMetricMinus_11 :
    printedComplexModuliMetricMinus 1 1 = ((2 * √3 : ℝ) : ℂ) * sixthRootOmega ^ (-1 : ℤ) := by
  simp [printedComplexModuliMetricMinus]

/-- Complex phase-scaling (Dyson dilation) operator `(\eta_\theta \psi)(z) = \psi(e^{i\theta} z)`
realizing `\exp(\theta \hat{p} \hat{q})` with `[\hat{q}, \hat{p}] = i`. -/
def dysonScale (θ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ψ (Complex.exp (Complex.I * (θ : ℂ)) * z)

theorem dysonScale_def (θ : ℝ) (ψ : ℂ → ℂ) :
    dysonScale θ ψ = fun z ↦ ψ (Complex.exp (Complex.I * (θ : ℂ)) * z) := by rfl

@[simp]
theorem dysonScale_apply (θ : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    dysonScale θ ψ z = ψ (Complex.exp (Complex.I * (θ : ℂ)) * z) := by rfl

/-- Quadratic momentum differential operator `(T_c \psi)(z) = -c\,\psi''(z)` representing
`c\,\hat{p}^2` in the position representation `\hat{p} = -i\partial_z`. -/
def quadDiffOp (c : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -c * deriv (deriv ψ) z

theorem quadDiffOp_def (c : ℂ) (ψ : ℂ → ℂ) :
    quadDiffOp c ψ = fun z ↦ -c * deriv (deriv ψ) z := by rfl

@[simp]
theorem quadDiffOp_apply (c : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    quadDiffOp c ψ z = -c * deriv (deriv ψ) z := by rfl

/-! ### Section 3.3: Sturm–Liouville stability operator and zero modes -/

/-- Bullough–Dodd linearized Sturm–Liouville potential `V(x) = e^{\phi(x)} + 2 e^{-2\phi(x)}`. -/
def sturmLiouvillePotential (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (φ x) + 2 * Complex.exp (-2 * φ x)

theorem sturmLiouvillePotential_def (φ : ℝ → ℂ) :
    sturmLiouvillePotential φ = fun x ↦ Complex.exp (φ x) + 2 * Complex.exp (-2 * φ x) := by rfl

@[simp]
theorem sturmLiouvillePotential_apply (φ : ℝ → ℂ) (x : ℝ) :
    sturmLiouvillePotential φ x = Complex.exp (φ x) + 2 * Complex.exp (-2 * φ x) := by rfl

/-- Sturm–Liouville eigenvalue equation `-\Phi''(x) + V(x)\Phi(x) = \omega^2 \Phi(x)`. -/
def IsSturmLiouvilleEigenmode (V : ℝ → ℂ) (ω : ℂ) (Φ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, -deriv (deriv Φ) x + V x * Φ x = ω ^ 2 * Φ x

@[simp]
theorem isSturmLiouvilleEigenmode_iff (V : ℝ → ℂ) (ω : ℂ) (Φ : ℝ → ℂ) :
    IsSturmLiouvilleEigenmode V ω Φ ↔ ∀ x : ℝ, -deriv (deriv Φ) x + V x * Φ x = ω ^ 2 * Φ x := by
  rfl

/-- Explicit Sturm–Liouville potential `V^+(x) = 1 - \frac{3}{1 - \cosh z} +
\frac{8\sinh^4(z/2)}{(2 + \cosh z)^2}` for `\phi_I^+(x, \beta)`. -/
def zeroModePotentialPlus (β : ℂ) (x : ℝ) : ℂ :=
  1 - 3 / (1 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
    8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
      (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2

theorem zeroModePotentialPlus_def (β : ℂ) :
    zeroModePotentialPlus β = fun (x : ℝ) ↦
      1 - 3 / (1 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

@[simp]
theorem zeroModePotentialPlus_apply (β : ℂ) (x : ℝ) :
    zeroModePotentialPlus β x =
      1 - 3 / (1 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

/-- Repaired Sturm–Liouville potential `V^-(x) = 1 - \frac{3}{1 + \cosh z} +
\frac{8\cosh^4(z/2)}{(2 - \cosh z)^2}` for `\phi_I^-(x, \beta)`. -/
def zeroModePotentialMinus (β : ℂ) (x : ℝ) : ℂ :=
  1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
    8 * Complex.cosh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
      (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2

theorem zeroModePotentialMinus_def (β : ℂ) :
    zeroModePotentialMinus β = fun (x : ℝ) ↦
      1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.cosh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

@[simp]
theorem zeroModePotentialMinus_apply (β : ℂ) (x : ℝ) :
    zeroModePotentialMinus β x =
      1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.cosh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

/-- Printed expression `1 - \frac{3}{1 + \cosh z} + \frac{8\sinh^4(z/2)}{(2 - \cosh z)^2}` for the
negative-branch Sturm–Liouville potential. -/
def printedZeroModePotentialMinus (β : ℂ) (x : ℝ) : ℂ :=
  1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
    8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
      (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2

theorem printedZeroModePotentialMinus_def (β : ℂ) :
    printedZeroModePotentialMinus β = fun (x : ℝ) ↦
      1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

@[simp]
theorem printedZeroModePotentialMinus_apply (β : ℂ) (x : ℝ) :
    printedZeroModePotentialMinus β x =
      1 - 3 / (1 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) +
        8 * Complex.sinh ((β + ((√3 * x : ℝ) : ℂ)) / 2) ^ 4 /
          (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) ^ 2 := by rfl

/-- Translational zero mode `\Phi_0^+(x) = -\frac{3 \tanh(z/2)^{-1}}{2 + \cosh z}` of the bright
Type-I static soliton. -/
def zeroModePlus (β : ℂ) (x : ℝ) : ℂ :=
  -3 * (Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2))⁻¹ /
    (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ)))

theorem zeroModePlus_def (β : ℂ) :
    zeroModePlus β = fun (x : ℝ) ↦
      -3 * (Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2))⁻¹ /
        (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) := by rfl

@[simp]
theorem zeroModePlus_apply (β : ℂ) (x : ℝ) :
    zeroModePlus β x =
      -3 * (Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2))⁻¹ /
        (2 + Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) := by rfl

/-- Translational zero mode `\Phi_0^-(x) = -\frac{3 \tanh(z/2)}{2 - \cosh z}` of the dark Type-I
static soliton. -/
def zeroModeMinus (β : ℂ) (x : ℝ) : ℂ :=
  -3 * Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2) /
    (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ)))

theorem zeroModeMinus_def (β : ℂ) :
    zeroModeMinus β = fun (x : ℝ) ↦
      -3 * Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2) /
        (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) := by rfl

@[simp]
theorem zeroModeMinus_apply (β : ℂ) (x : ℝ) :
    zeroModeMinus β x =
      -3 * Complex.tanh ((β + ((√3 * x : ℝ) : ℂ)) / 2) /
        (2 - Complex.cosh (β + ((√3 * x : ℝ) : ℂ))) := by rfl

end Papers.arxiv_2208_03199
