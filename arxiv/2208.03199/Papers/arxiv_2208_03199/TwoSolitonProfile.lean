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

public import Papers.arxiv_2208_03199.OneSolitonProfile

/-!
# Two-Soliton Moduli Integrands, Contour Poles, and Hirota Tau-Function Definitions

Definitions and `@[simp]`/`_def` APIs for the two-soliton superposition profiles, contour-integral
metric and reduced-potential integrands and closed forms, strip pole lattices, exact Hirota
tau-function two-soliton solutions, degenerate peakon/double-peakon moduli, triple-bouncing
collective coordinates, and asymptotic spatial displacements and time-delays of `arXiv:2208.03199v1`
under standard Lean axioms.

## Main declarations

- **Two-soliton superposition, contour integrands, closed forms & poles**:
  `phiTwoSuperposPlus`, `phiTwoSuperposMinus`, `twoSolitonMetricIntegrand`,
  `twoSolitonPotentialIntegrand`, `twoSolitonMetricClosed`, `twoSolitonPotentialClosed`,
  `twoSolitonStripPole`.
- **Exact Hirota tau-functions, collective coordinates, triple bouncing & scattering shifts**:
  `solitonGamma`, `tauZero`, `tauOne`, `phiTwoExact`, `paramP`, `paramQ`, `paramBeta`,
  `phiTwoDegenerateRatio`, `phiTwoDegenerate`, `waveNumberFromKappa`, `exactModulus`,
  `brightTwoSolitonPolePlus`, `brightTwoSolitonPoleMinus`, `darkPolePlusPlus`,
  `darkPolePlusMinus`, `darkPoleMinusPlus`, `darkPoleMinusMinus`, `tripleBounceModulusPlus`,
  `tripleBounceModulusMinus`, `spatialDisplacement`, `timeDelay`, `onePeakonModulusPlus`,
  `onePeakonModulusMinus`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Sections 3.4–3.7.
- Appendix A (, , , –,
  ).

## Formalization Notes

None in definitions; see `README.md#formalization-notes` and
`Papers/arxiv_2208_03199/Errata.lean` for branch-sign and contour prefactor notes in Sections
3.4–3.7 and Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex MeasureTheory
open scoped Real Interval

/-! ### Section 3.4 & Appendix A: Two-soliton superposition, contour integrands, and closed forms -/

/-- `\mathcal{PT}`-symmetric bright two-soliton superposition `\phi_+^{(2)}(x, u)`. -/
def phiTwoSuperposPlus (k β x u : ℝ) : ℂ :=
  Complex.log (1 + (3 + 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
    ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2)

theorem phiTwoSuperposPlus_def (k β : ℝ) :
    phiTwoSuperposPlus k β = fun (x : ℝ) (u : ℝ) ↦
      Complex.log (1 + (3 + 6 * (Real.cosh u : ℂ) *
          Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
        ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by rfl

@[simp]
theorem phiTwoSuperposPlus_apply (k β x u : ℝ) :
    phiTwoSuperposPlus k β x u =
      Complex.log (1 + (3 + 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
        ((Real.cosh u : ℂ) - Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by
  rfl

/-- `\mathcal{PT}`-symmetric dark two-soliton superposition `\phi_-^{(2)}(x, u)`. -/
def phiTwoSuperposMinus (k β x u : ℝ) : ℂ :=
  Complex.log (1 + (3 - 6 * (Real.cosh u : ℂ) *
      Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
    ((Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2)

theorem phiTwoSuperposMinus_def (k β : ℝ) :
    phiTwoSuperposMinus k β = fun (x : ℝ) (u : ℝ) ↦
      Complex.log (1 + (3 - 6 * (Real.cosh u : ℂ) *
          Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
        ((Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by rfl

@[simp]
theorem phiTwoSuperposMinus_apply (k β x u : ℝ) :
    phiTwoSuperposMinus k β x u =
      Complex.log (1 + (3 - 6 * (Real.cosh u : ℂ) *
        Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) /
        ((Real.cosh u : ℂ) + Complex.cosh (Complex.I * (β : ℂ) + ((k * x : ℝ) : ℂ))) ^ 2) := by
  rfl

/-- Meromorphic metric integrand `G(z)` for the two-soliton superposition `\phi_+^{(2)}`. -/
def twoSolitonMetricIntegrand (u k β : ℝ) (z : ℂ) : ℂ :=
  36 * (Real.sinh u : ℂ) ^ 2 *
    ((Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) +
      Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 + 1) ^ 2 /
    ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
      ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
      (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2)

theorem twoSolitonMetricIntegrand_def (u k β : ℝ) :
    twoSolitonMetricIntegrand u k β = fun (z : ℂ) ↦
      36 * (Real.sinh u : ℂ) ^ 2 *
        ((Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) +
          Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 + 1) ^ 2 /
        ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
          ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2) := by rfl

@[simp]
theorem twoSolitonMetricIntegrand_apply (u k β : ℝ) (z : ℂ) :
    twoSolitonMetricIntegrand u k β z =
      36 * (Real.sinh u : ℂ) ^ 2 *
        ((Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) +
          Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 + 1) ^ 2 /
        ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
          ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2) := by rfl

/-- Meromorphic reduced-potential integrand `W(z)` for the two-soliton superposition
`\phi_+^{(2)}`. -/
def twoSolitonPotentialIntegrand (u k β : ℝ) (z : ℂ) : ℂ :=
  (18 * (k : ℂ) ^ 2 * Complex.sinh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 *
      (1 + (Real.cosh u : ℂ) *
        ((Real.cosh u : ℂ) + Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 +
    (27 / 2 : ℂ) *
      (1 + 2 * (Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
      (2 + ((Real.cosh u : ℂ) +
        Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2)) /
    ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
      ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
      (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2)

theorem twoSolitonPotentialIntegrand_def (u k β : ℝ) :
    twoSolitonPotentialIntegrand u k β = fun (z : ℂ) ↦
      (18 * (k : ℂ) ^ 2 * Complex.sinh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 *
          (1 + (Real.cosh u : ℂ) *
            ((Real.cosh u : ℂ) + Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 +
        (27 / 2 : ℂ) *
          (1 + 2 * (Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + ((Real.cosh u : ℂ) +
            Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2)) /
        ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
          ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2) := by rfl

@[simp]
theorem twoSolitonPotentialIntegrand_apply (u k β : ℝ) (z : ℂ) :
    twoSolitonPotentialIntegrand u k β z =
      (18 * (k : ℂ) ^ 2 * Complex.sinh ((k : ℂ) * z + Complex.I * (β : ℂ)) ^ 2 *
          (1 + (Real.cosh u : ℂ) *
            ((Real.cosh u : ℂ) + Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 +
        (27 / 2 : ℂ) *
          (1 + 2 * (Real.cosh u : ℂ) * Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + ((Real.cosh u : ℂ) +
            Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2)) /
        ((2 + Complex.cosh ((u : ℂ) - ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2 *
          ((Real.cosh u : ℂ) - Complex.cosh ((k : ℂ) * z + Complex.I * (β : ℂ))) ^ 2 *
          (2 + Complex.cosh ((u : ℂ) + ((k : ℂ) * z + Complex.I * (β : ℂ)))) ^ 2) := by rfl

/-- Closed-form two-soliton moduli metric `g(u, k)`. -/
def twoSolitonMetricClosed (u k : ℝ) : ℝ :=
  (12 / k) *
    ((6 * u * (Real.cosh (2 * u) - 4) * (Real.cosh u / Real.sinh u) -
        4 * √3 * Real.arcosh 2 * Real.sinh u ^ 2) /
      ((Real.cosh (2 * u) - 7) * (Real.cosh (2 * u) + 2)) - 1)

theorem twoSolitonMetricClosed_def :
    twoSolitonMetricClosed = fun (u : ℝ) (k : ℝ) ↦
      (12 / k) *
        ((6 * u * (Real.cosh (2 * u) - 4) * (Real.cosh u / Real.sinh u) -
            4 * √3 * Real.arcosh 2 * Real.sinh u ^ 2) /
          ((Real.cosh (2 * u) - 7) * (Real.cosh (2 * u) + 2)) - 1) := by rfl

@[simp]
theorem twoSolitonMetricClosed_apply (u k : ℝ) :
    twoSolitonMetricClosed u k =
      (12 / k) *
        ((6 * u * (Real.cosh (2 * u) - 4) * (Real.cosh u / Real.sinh u) -
            4 * √3 * Real.arcosh 2 * Real.sinh u ^ 2) /
          ((Real.cosh (2 * u) - 7) * (Real.cosh (2 * u) + 2)) - 1) := by rfl

/-- Closed-form two-soliton reduced potential `V_{\mathrm{red}}(u, k)`. -/
def twoSolitonPotentialClosed (u k : ℝ) : ℝ :=
  2 * k * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
      2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) +
    (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / (2 * k) - 6 * u * k) +
    9 / (2 * k * (Real.cosh (2 * u) - 7) ^ 3) *
      (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
        4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
        Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
        94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u))

theorem twoSolitonPotentialClosed_def :
    twoSolitonPotentialClosed = fun (u : ℝ) (k : ℝ) ↦
      2 * k * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
          2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) +
        (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / (2 * k) - 6 * u * k) +
        9 / (2 * k * (Real.cosh (2 * u) - 7) ^ 3) *
          (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
            4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
            Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
            94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u)) := by rfl

@[simp]
theorem twoSolitonPotentialClosed_apply (u k : ℝ) :
    twoSolitonPotentialClosed u k =
      2 * k * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
          2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) +
        (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / (2 * k) - 6 * u * k) +
        9 / (2 * k * (Real.cosh (2 * u) - 7) ^ 3) *
          (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
            4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
            Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
            94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u)) := by rfl

/-- The six double-pole branches `x_p^{(1)}, \dots, x_p^{(6)}` (`j = 0, \dots, 5`) of `G` and `W`
in period `n \in \mathbb{Z}`. -/
def twoSolitonStripPole (u k β : ℝ) (j : Fin 6) (n : ℤ) : ℂ :=
  match j with
  | ⟨0, _⟩ => ((u : ℂ) - Complex.I * (β : ℂ) +
      2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)
  | ⟨1, _⟩ => (-(u : ℂ) - Complex.I * (β : ℂ) +
      2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)
  | ⟨2, _⟩ => ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) -
      (Real.arcosh 2 : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)
  | ⟨3, _⟩ => (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) +
      (Real.arcosh 2 : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)
  | ⟨4, _⟩ => ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) +
      (Real.arcosh 2 : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)
  | ⟨5, _⟩ => (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) -
      (Real.arcosh 2 : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ)

@[simp]
theorem twoSolitonStripPole_zero (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 0 n =
      ((u : ℂ) - Complex.I * (β : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by rfl

@[simp]
theorem twoSolitonStripPole_one (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 1 n =
      (-(u : ℂ) - Complex.I * (β : ℂ) + 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by
  rfl

@[simp]
theorem twoSolitonStripPole_two (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 2 n =
      ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) - (Real.arcosh 2 : ℂ) +
        2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by rfl

@[simp]
theorem twoSolitonStripPole_three (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 3 n =
      (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) + (Real.arcosh 2 : ℂ) +
        2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by rfl

@[simp]
theorem twoSolitonStripPole_four (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 4 n =
      ((u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) + (Real.arcosh 2 : ℂ) +
        2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by rfl

@[simp]
theorem twoSolitonStripPole_five (u k β : ℝ) (n : ℤ) :
    twoSolitonStripPole u k β 5 n =
      (-(u : ℂ) - Complex.I * (β : ℂ) + Complex.I * (Real.pi : ℂ) - (Real.arcosh 2 : ℂ) +
        2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) / (k : ℂ) := by rfl

/-! ### Sections 3.5–3.7: Hirota tau-functions, exact moduli, triple bouncing, and time-delays -/

/-- Hirota phase `\Gamma_i = \frac{\sqrt{3}}{2}[(\alpha_i - \alpha_i^{-1})t -
(\alpha_i + \alpha_i^{-1})x]`. -/
def solitonGamma (α : ℂ) (x t : ℝ) : ℂ :=
  ((√3 / 2 : ℝ) : ℂ) * ((α - α⁻¹) * (t : ℂ) - (α + α⁻¹) * (x : ℂ))

theorem solitonGamma_def (α : ℂ) :
    solitonGamma α = fun (x : ℝ) (t : ℝ) ↦
      ((√3 / 2 : ℝ) : ℂ) * ((α - α⁻¹) * (t : ℂ) - (α + α⁻¹) * (x : ℂ)) := by rfl

@[simp]
theorem solitonGamma_apply (α : ℂ) (x t : ℝ) :
    solitonGamma α x t =
      ((√3 / 2 : ℝ) : ℂ) * ((α - α⁻¹) * (t : ℂ) - (α + α⁻¹) * (x : ℂ)) := by rfl

/-- Numerator Hirota tau-function `\tau_0` of the exact Bullough–Dodd two-soliton solution. -/
def tauZero (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) : ℂ :=
  1 - 4 * c₁ * Complex.exp (solitonGamma α₁ x t) - 4 * c₂ * Complex.exp (solitonGamma α₂ x t) +
    c₁ ^ 2 * Complex.exp (solitonGamma α₁ x t) ^ 2 +
    c₂ ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 +
    8 * c₁ * c₂ *
      ((2 * α₁ ^ 4 - α₁ ^ 2 * α₂ ^ 2 + 2 * α₂ ^ 4) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) -
    4 * c₁ ^ 2 * c₂ *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) -
    4 * c₁ * c₂ ^ 2 *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) ^ 2 +
    c₁ ^ 2 * c₂ ^ 2 *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) ^ 2 *
      Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2

@[simp]
theorem tauZero_apply (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) :
    tauZero α₁ α₂ c₁ c₂ x t =
      1 - 4 * c₁ * Complex.exp (solitonGamma α₁ x t) -
        4 * c₂ * Complex.exp (solitonGamma α₂ x t) +
        c₁ ^ 2 * Complex.exp (solitonGamma α₁ x t) ^ 2 +
        c₂ ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 +
        8 * c₁ * c₂ *
          ((2 * α₁ ^ 4 - α₁ ^ 2 * α₂ ^ 2 + 2 * α₂ ^ 4) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) -
        4 * c₁ ^ 2 * c₂ *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) -
        4 * c₁ * c₂ ^ 2 *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) ^ 2 +
        c₁ ^ 2 * c₂ ^ 2 *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) ^ 2 *
          Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 := by rfl

/-- Denominator Hirota tau-function `\tau_1` of the exact Bullough–Dodd two-soliton solution. -/
def tauOne (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) : ℂ :=
  1 + 2 * c₁ * Complex.exp (solitonGamma α₁ x t) + 2 * c₂ * Complex.exp (solitonGamma α₂ x t) +
    c₁ ^ 2 * Complex.exp (solitonGamma α₁ x t) ^ 2 +
    c₂ ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 +
    4 * c₁ * c₂ *
      ((α₁ ^ 4 + 4 * α₁ ^ 2 * α₂ ^ 2 + α₂ ^ 4) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) +
    2 * c₁ ^ 2 * c₂ *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) +
    2 * c₁ * c₂ ^ 2 *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
      Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) ^ 2 +
    c₁ ^ 2 * c₂ ^ 2 *
      ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
        ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) ^ 2 *
      Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2

@[simp]
theorem tauOne_apply (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) :
    tauOne α₁ α₂ c₁ c₂ x t =
      1 + 2 * c₁ * Complex.exp (solitonGamma α₁ x t) +
        2 * c₂ * Complex.exp (solitonGamma α₂ x t) +
        c₁ ^ 2 * Complex.exp (solitonGamma α₁ x t) ^ 2 +
        c₂ ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 +
        4 * c₁ * c₂ *
          ((α₁ ^ 4 + 4 * α₁ ^ 2 * α₂ ^ 2 + α₂ ^ 4) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) +
        2 * c₁ ^ 2 * c₂ *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) +
        2 * c₁ * c₂ ^ 2 *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) *
          Complex.exp (solitonGamma α₁ x t) * Complex.exp (solitonGamma α₂ x t) ^ 2 +
        c₁ ^ 2 * c₂ ^ 2 *
          ((α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2) /
            ((α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2))) ^ 2 *
          Complex.exp (solitonGamma α₁ x t) ^ 2 * Complex.exp (solitonGamma α₂ x t) ^ 2 := by rfl

/-- Exact Bullough–Dodd two-soliton field `\tilde{\varphi}^{(2)}(x, t) = \ln(\tau_0 / \tau_1)`. -/
def phiTwoExact (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) : ℂ :=
  Complex.log (tauZero α₁ α₂ c₁ c₂ x t / tauOne α₁ α₂ c₁ c₂ x t)

theorem phiTwoExact_def (α₁ α₂ c₁ c₂ : ℂ) :
    phiTwoExact α₁ α₂ c₁ c₂ = fun (x : ℝ) (t : ℝ) ↦
      Complex.log (tauZero α₁ α₂ c₁ c₂ x t / tauOne α₁ α₂ c₁ c₂ x t) := by rfl

@[simp]
theorem phiTwoExact_apply (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) :
    phiTwoExact α₁ α₂ c₁ c₂ x t =
      Complex.log (tauZero α₁ α₂ c₁ c₂ x t / tauOne α₁ α₂ c₁ c₂ x t) := by rfl

/-- Amplitude ratio `P(\kappa) = \frac{(\kappa^2 + 3)\sqrt{\kappa^4 + 3\kappa^2 + 9}}
{(\kappa^2 - 3)\sqrt{\kappa^4 - 3\kappa^2 + 9}}`. -/
def paramP (κ : ℝ) : ℝ :=
  (κ ^ 2 + 3) * √(κ ^ 4 + 3 * κ ^ 2 + 9) / ((κ ^ 2 - 3) * √(κ ^ 4 - 3 * κ ^ 2 + 9))

theorem paramP_def :
    paramP = fun κ : ℝ ↦
      (κ ^ 2 + 3) * √(κ ^ 4 + 3 * κ ^ 2 + 9) / ((κ ^ 2 - 3) * √(κ ^ 4 - 3 * κ ^ 2 + 9)) := by rfl

@[simp]
theorem paramP_apply (κ : ℝ) :
    paramP κ =
      (κ ^ 2 + 3) * √(κ ^ 4 + 3 * κ ^ 2 + 9) / ((κ ^ 2 - 3) * √(κ ^ 4 - 3 * κ ^ 2 + 9)) := by rfl

/-- Soliton interaction parameter `Q(\kappa) = \frac{3(\kappa^2 + 3)^2}{\kappa^4 - 3\kappa^2 +
9}`. -/
def paramQ (κ : ℝ) : ℝ :=
  3 * (κ ^ 2 + 3) ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9)

theorem paramQ_def :
    paramQ = fun κ : ℝ ↦ 3 * (κ ^ 2 + 3) ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9) := by rfl

@[simp]
theorem paramQ_apply (κ : ℝ) :
    paramQ κ = 3 * (κ ^ 2 + 3) ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9) := by rfl

/-- Phase shift `\beta(\kappa, \lambda) = \frac{1}{2}\ln(P(\kappa)^2 / \lambda^2)`. -/
def paramBeta (κ lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (paramP κ ^ 2 / lam ^ 2)

theorem paramBeta_def :
    paramBeta = fun κ lam : ℝ ↦ (1 / 2 : ℝ) * Real.log (paramP κ ^ 2 / lam ^ 2) := by rfl

@[simp]
theorem paramBeta_apply (κ lam : ℝ) :
    paramBeta κ lam = (1 / 2 : ℝ) * Real.log (paramP κ ^ 2 / lam ^ 2) := by rfl

/-- Rational argument `1 + \frac{Q(\kappa) + 6 P(\kappa) C_t C_x}{(P(\kappa) C_t - C_x)^2}` inside
the logarithm of the specialized two-soliton solution. -/
def phiTwoDegenerateRatio (κ lam x t : ℝ) : ℝ :=
  1 + (paramQ κ + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) /
    (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2

theorem phiTwoDegenerateRatio_def (κ lam : ℝ) :
    phiTwoDegenerateRatio κ lam = fun (x : ℝ) (t : ℝ) ↦
      1 + (paramQ κ + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
          Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) /
        (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
          Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2 := by rfl

@[simp]
theorem phiTwoDegenerateRatio_apply (κ lam x t : ℝ) :
    phiTwoDegenerateRatio κ lam x t =
      1 + (paramQ κ + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
          Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) /
        (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
          Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2 := by rfl

/-- Specialized exact two-soliton field `\tilde{\varphi}^{(2)}(\kappa, x, t)` over `\mathbb{C}`. -/
def phiTwoDegenerate (κ lam x t : ℝ) : ℂ :=
  Complex.log (phiTwoDegenerateRatio κ lam x t : ℂ)

theorem phiTwoDegenerate_def (κ lam : ℝ) :
    phiTwoDegenerate κ lam = fun (x : ℝ) (t : ℝ) ↦
      Complex.log (phiTwoDegenerateRatio κ lam x t : ℂ) := by rfl

@[simp]
theorem phiTwoDegenerate_apply (κ lam x t : ℝ) :
    phiTwoDegenerate κ lam x t = Complex.log (phiTwoDegenerateRatio κ lam x t : ℂ) := by rfl

/-- Wave-number identification `k(\kappa) = \frac{3}{2\kappa} + \frac{\kappa}{2}`. -/
def waveNumberFromKappa (κ : ℝ) : ℝ :=
  3 / (2 * κ) + κ / 2

theorem waveNumberFromKappa_def : waveNumberFromKappa = fun κ : ℝ ↦ 3 / (2 * κ) + κ / 2 := by rfl

@[simp]
theorem waveNumberFromKappa_apply (κ : ℝ) :
    waveNumberFromKappa κ = 3 / (2 * κ) + κ / 2 := by rfl

/-- Analytic collective coordinate `u(t) = \mathrm{arccosh}[P(\kappa)\cosh((3/(2\kappa) -
\kappa/2)t)]` extracted from the exact two-soliton solution. -/
def exactModulus (κ t : ℝ) : ℝ :=
  Real.arcosh (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t))

theorem exactModulus_def (κ : ℝ) :
    exactModulus κ = fun t : ℝ ↦
      Real.arcosh (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t)) := by rfl

@[simp]
theorem exactModulus_apply (κ t : ℝ) :
    exactModulus κ t = Real.arcosh (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t)) := by rfl

/-- Upper pole position `x_+(t)` of the unregularized bright two-peakon solution. -/
def brightTwoSolitonPolePlus (κ lam t : ℝ) : ℝ :=
  (2 * κ / (κ ^ 2 + 3)) *
    (Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam)

theorem brightTwoSolitonPolePlus_def (κ lam : ℝ) :
    brightTwoSolitonPolePlus κ lam = fun t : ℝ ↦
      (2 * κ / (κ ^ 2 + 3)) *
        (Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam) := by rfl

@[simp]
theorem brightTwoSolitonPolePlus_apply (κ lam t : ℝ) :
    brightTwoSolitonPolePlus κ lam t =
      (2 * κ / (κ ^ 2 + 3)) *
        (Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam) := by rfl

/-- Lower pole position `x_-(t)` of the unregularized bright two-peakon solution. -/
def brightTwoSolitonPoleMinus (κ lam t : ℝ) : ℝ :=
  (2 * κ / (κ ^ 2 + 3)) *
    (-Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam)

theorem brightTwoSolitonPoleMinus_def (κ lam : ℝ) :
    brightTwoSolitonPoleMinus κ lam = fun t : ℝ ↦
      (2 * κ / (κ ^ 2 + 3)) *
        (-Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam) := by
  rfl

@[simp]
theorem brightTwoSolitonPoleMinus_apply (κ lam t : ℝ) :
    brightTwoSolitonPoleMinus κ lam t =
      (2 * κ / (κ ^ 2 + 3)) *
        (-Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) - paramBeta κ lam) := by
  rfl

/-- Singularity branch `x_+^+(t)` of the dark two-double-peakon solution (`+` overall, `+` root). -/
def darkPolePlusPlus (κ lam t : ℝ) : ℝ :=
  (waveNumberFromKappa κ)⁻¹ *
    Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) +
      √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
    paramBeta κ lam / waveNumberFromKappa κ

@[simp]
theorem darkPolePlusPlus_apply (κ lam t : ℝ) :
    darkPolePlusPlus κ lam t =
      (waveNumberFromKappa κ)⁻¹ *
        Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) +
          √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
        paramBeta κ lam / waveNumberFromKappa κ := by rfl

/-- Singularity branch `x_+^-(t)` of the dark two-double-peakon solution (`+` overall, `-` root). -/
def darkPolePlusMinus (κ lam t : ℝ) : ℝ :=
  (waveNumberFromKappa κ)⁻¹ *
    Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) -
      √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
    paramBeta κ lam / waveNumberFromKappa κ

@[simp]
theorem darkPolePlusMinus_apply (κ lam t : ℝ) :
    darkPolePlusMinus κ lam t =
      (waveNumberFromKappa κ)⁻¹ *
        Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) -
          √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
        paramBeta κ lam / waveNumberFromKappa κ := by rfl

/-- Singularity branch `x_-^+(t)` of the dark two-double-peakon solution (`-` overall, `+` root). -/
def darkPoleMinusPlus (κ lam t : ℝ) : ℝ :=
  -(waveNumberFromKappa κ)⁻¹ *
    Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) +
      √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
    paramBeta κ lam / waveNumberFromKappa κ

@[simp]
theorem darkPoleMinusPlus_apply (κ lam t : ℝ) :
    darkPoleMinusPlus κ lam t =
      -(waveNumberFromKappa κ)⁻¹ *
        Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) +
          √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
        paramBeta κ lam / waveNumberFromKappa κ := by rfl

/-- Singularity branch `x_-^-(t)` of the dark two-double-peakon solution (`-` overall, `-` root). -/
def darkPoleMinusMinus (κ lam t : ℝ) : ℝ :=
  -(waveNumberFromKappa κ)⁻¹ *
    Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) -
      √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
    paramBeta κ lam / waveNumberFromKappa κ

@[simp]
theorem darkPoleMinusMinus_apply (κ lam t : ℝ) :
    darkPoleMinusMinus κ lam t =
      -(waveNumberFromKappa κ)⁻¹ *
        Real.arcosh (-2 * paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) -
          √(3 * paramP κ ^ 2 * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) ^ 2 - paramQ κ)) -
        paramBeta κ lam / waveNumberFromKappa κ := by rfl

/-- Outer collective coordinate `u_+(t) = \frac{k}{2}(x_+^+(t) - x_-^+(t))` for dark double-peakon
scattering. -/
def tripleBounceModulusPlus (κ lam t : ℝ) : ℝ :=
  (waveNumberFromKappa κ / 2) * (darkPolePlusPlus κ lam t - darkPoleMinusPlus κ lam t)

theorem tripleBounceModulusPlus_def (κ lam : ℝ) :
    tripleBounceModulusPlus κ lam = fun t : ℝ ↦
      (waveNumberFromKappa κ / 2) * (darkPolePlusPlus κ lam t - darkPoleMinusPlus κ lam t) := by
  rfl

@[simp]
theorem tripleBounceModulusPlus_apply (κ lam t : ℝ) :
    tripleBounceModulusPlus κ lam t =
      (waveNumberFromKappa κ / 2) * (darkPolePlusPlus κ lam t - darkPoleMinusPlus κ lam t) := by
  rfl

/-- Inner collective coordinate `u_-(t) = \frac{k}{2}(x_+^-(t) - x_-^-(t))` capturing triple
bouncing in dark double-peakon scattering. -/
def tripleBounceModulusMinus (κ lam t : ℝ) : ℝ :=
  (waveNumberFromKappa κ / 2) * (darkPolePlusMinus κ lam t - darkPoleMinusMinus κ lam t)

theorem tripleBounceModulusMinus_def (κ lam : ℝ) :
    tripleBounceModulusMinus κ lam = fun t : ℝ ↦
      (waveNumberFromKappa κ / 2) * (darkPolePlusMinus κ lam t - darkPoleMinusMinus κ lam t) := by
  rfl

@[simp]
theorem tripleBounceModulusMinus_apply (κ lam t : ℝ) :
    tripleBounceModulusMinus κ lam t =
      (waveNumberFromKappa κ / 2) * (darkPolePlusMinus κ lam t - darkPoleMinusMinus κ lam t) := by
  rfl

/-- Asymptotic spatial displacement `\Delta x = \frac{2}{k}\beta(\kappa, \lambda)` in two-peakon
scattering. -/
def spatialDisplacement (κ lam : ℝ) : ℝ :=
  (2 / waveNumberFromKappa κ) * paramBeta κ lam

theorem spatialDisplacement_def :
    spatialDisplacement = fun κ lam : ℝ ↦ (2 / waveNumberFromKappa κ) * paramBeta κ lam := by rfl

@[simp]
theorem spatialDisplacement_apply (κ lam : ℝ) :
    spatialDisplacement κ lam = (2 / waveNumberFromKappa κ) * paramBeta κ lam := by rfl

/-- Asymptotic time-delay `\Delta t = \frac{2}{\sqrt{k^2 - 3}}\beta(\kappa, \lambda)` in two-peakon
scattering. -/
def timeDelay (κ lam : ℝ) : ℝ :=
  (2 / √(waveNumberFromKappa κ ^ 2 - 3)) * paramBeta κ lam

theorem timeDelay_def :
    timeDelay = fun κ lam : ℝ ↦
      (2 / √(waveNumberFromKappa κ ^ 2 - 3)) * paramBeta κ lam := by rfl

@[simp]
theorem timeDelay_apply (κ lam : ℝ) :
    timeDelay κ lam = (2 / √(waveNumberFromKappa κ ^ 2 - 3)) * paramBeta κ lam := by rfl

/-- Right-moving one-peakon moduli trajectory `u_1^+(t) = +\frac{1}{k}\sqrt{k^2 - 3}\,t` through the
origin. -/
def onePeakonModulusPlus (k t : ℝ) : ℝ :=
  (√(k ^ 2 - 3) / k) * t

theorem onePeakonModulusPlus_def (k : ℝ) :
    onePeakonModulusPlus k = fun t : ℝ ↦ (√(k ^ 2 - 3) / k) * t := by rfl

@[simp]
theorem onePeakonModulusPlus_apply (k t : ℝ) :
    onePeakonModulusPlus k t = (√(k ^ 2 - 3) / k) * t := by rfl

/-- Left-moving one-peakon moduli trajectory `u_1^-(t) = -\frac{1}{k}\sqrt{k^2 - 3}\,t` through the
origin. -/
def onePeakonModulusMinus (k t : ℝ) : ℝ :=
  -(√(k ^ 2 - 3) / k) * t

theorem onePeakonModulusMinus_def (k : ℝ) :
    onePeakonModulusMinus k = fun t : ℝ ↦ -(√(k ^ 2 - 3) / k) * t := by rfl

@[simp]
theorem onePeakonModulusMinus_apply (k t : ℝ) :
    onePeakonModulusMinus k t = -(√(k ^ 2 - 3) / k) * t := by rfl

end Papers.arxiv_2208_03199
