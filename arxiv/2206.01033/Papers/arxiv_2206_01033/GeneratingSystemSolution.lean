module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   extensions of the Kepler-Coulomb potential on the sphere", arXiv:2206.01033,
   https://arxiv.org/abs/2206.01033, DOI: https://doi.org/10.1016/j.aop.2023.169265. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01033.GeneratingFunctionHierarchy

/-!
# Higher-Order Generating-System Solutions and Section 4.2 Conjecture (`m = 4..7`)

Formalization under standard Lean axioms of the Appendix B (`m = 4, 5, 6, 7`) rational solutions
of the generating-function linear algebraic system, the corresponding generating-function ODE
satisfaction and coefficient positivity, the closed-form energy eigenvalues `(B.5)`–`(B.8)` with
errata repairs and counterexamples for the printed `(B.6)` and `(B.7)` typos, and the Section 4.2
general-`m` rational ansatz conjecture verified for `m = 2, 3, 4, 5, 6, 7`, from C. Quesne,
*Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of
Physics **451** (2023), 169265 (`arXiv:2206.01033v3`), Section 4.2 and Appendix B.

## Main declarations

* **Appendix B (`m = 4, 5, 6, 7`) coefficient solutions**: `kcGenCoeffFour`,
  `kcGenCoeffFour_def`, `kcGenCoeffFive`, `kcGenCoeffFive_def`, `kcGenCoeffSix`,
  `kcGenCoeffSix_def`, `kcGenCoeffSeven`, `kcGenCoeffSeven_def`,
  `isKCGeneratingCoeffSystem_four`, `isKCGeneratingCoeffSystem_five`,
  `isKCGeneratingCoeffSystem_six`, `isKCGeneratingCoeffSystem_seven`,
  `kcGenWPos_ode_four`, `kcGenWPos_ode_five`, `kcGenWPos_ode_six`, `kcGenWPos_ode_seven`,
  `kcGenCoeffFour_four_pos`, `kcGenCoeffFive_five_pos`, `kcGenCoeffSix_six_pos`,
  `kcGenCoeffSeven_seven_pos`.
* **Appendix B energy eigenvalues `(B.5)`–`(B.8)` and errata counterexamples**:
  `extFourEnergy₀`, `extFourEnergy₀_def`, `extFourEnergy₁`, `extFourEnergy₁_def`,
  `extFiveEnergy₀`, `extFiveEnergy₀_def`, `extFiveEnergy₁`, `extFiveEnergy₁_def`,
  `extSixEnergy₀`, `extSixEnergy₀_def`, `extSixEnergy₁`, `extSixEnergy₁_def`,
  `extSevenEnergy₀`, `extSevenEnergy₀_def`, `extSevenEnergy₁`, `extSevenEnergy₁_def`,
  `extFourEnergy₀_eq_kcGenEnergy₀`, `extFourEnergy₁_eq_kcGenEnergy₁`,
  `extFiveEnergy₀_eq_kcGenEnergy₀`, `extFiveEnergy₁_eq_kcGenEnergy₁`,
  `extSixEnergy₀_eq_kcGenEnergy₀`, `extSixEnergy₁_eq_kcGenEnergy₁`,
  `extSevenEnergy₀_eq_kcGenEnergy₀`, `extSevenEnergy₁_eq_kcGenEnergy₁`,
  `extFourEnergy₀_lt_extFourEnergy₁`, `extFiveEnergy₀_lt_extFiveEnergy₁`,
  `extSixEnergy₀_lt_extSixEnergy₁`, `extSevenEnergy₀_lt_extSevenEnergy₁`,
  `extFiveEnergy₀_literal_ne`, `extFiveEnergy₁_literal_ne`,
  `extSixEnergy₀_literal_ne`, `extSixEnergy₁_literal_ne`.
* **Section 4.2 rational ansatz conjecture and proofs for `m = 2..7`**:
  `kcConjectureOddCoeff`, `kcConjectureOddCoeff_def`, `kcConjectureEvenCoeff`,
  `kcConjectureEvenCoeff_def`, `IsKCGeneratingConjectureAt`, `isKCGeneratingConjectureAt_def`,
  `isKCGeneratingConjectureAt_iff`, `kcGeneratingSystemConjecture`,
  `kcGeneratingSystemConjecture_def`, `isKCGeneratingConjectureAt_two`,
  `isKCGeneratingConjectureAt_three`, `isKCGeneratingConjectureAt_four`,
  `isKCGeneratingConjectureAt_five`, `isKCGeneratingConjectureAt_six`,
  `isKCGeneratingConjectureAt_seven`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Appendix B
  (lines 1117–1238): rational solutions `(B.1)`–`(B.4)` for `m = 4, 5, 6, 7` and energy
  eigenvalues `(B.5)`–`(B.8)`.
- `QES-KC-3.tex`, Section 4.2 (lines 890–925): general-`m`
  rational ansatz conjecture for `m = 2μ + 1` and `m = 2μ` (`m > 1`).

## Formalization Notes

1. **Appendix B, Eq. `(B.6)` (`QES-KC-3.tex`, lines 1200–1207)**: in the `m = 5` eigenvalues
   `E₀` and `E₁`, the trailing `κ²` terms in the numerators are printed as `32 κ² (2L - 1)` and
   `32 κ² (2L + 7)`. Substituting `a₀ = (𝒬² + 4κ)(𝒬² + 16κ) / (𝒬⁴ + 40κ𝒬² + 264κ²)` into
   `kcGenEnergy₀`/`kcGenEnergy₁` gives `4 κ² (16L - 9)` and `4 κ² (16L + 57)` instead. At
   `κ = 1, L = 1, 𝒬 = 1`, the literal `(B.6)` formulas differ from `kcGenEnergy₀`/`kcGenEnergy₁`
   by `4152 / 18605` and `-21008 / 18605` (`extFiveEnergy₀_literal_ne`,
   `extFiveEnergy₁_literal_ne`).
2. **Appendix B, Eq. `(B.7)` (`QES-KC-3.tex`, lines 1213–1221)**: in the `m = 6` eigenvalues
   `E₀` and `E₁`, the denominators are printed with coefficient `912 κ² 𝒬²` instead of
   `919 κ² 𝒬²` (from `(B.3)`). At `κ = 1, L = 1, 𝒬 = 1`, the literal `(B.7)` formulas disagree
   with `kcGenEnergy₀`/`kcGenEnergy₁` (`extSixEnergy₀_literal_ne`, `extSixEnergy₁_literal_ne`).
3. **Section 4.2, Conjecture (`QES-KC-3.tex`, lines 911 and 919)**: two typographical missing
   closing parentheses in the even-`m` formulas (`(2μ - 1^2` for `(2μ - 1)^2` in `a₀`, and a
   missing `)` at the end of the numerator of `a_{2k+1}`) are restored in `kcConjectureEvenCoeff`.
-/

public section

open Filter Set
open scoped Nat

namespace Papers.arxiv_2206_01033

/-! ### 1. Appendix B (`m = 4, 5, 6, 7`) Coefficient Solutions `(B.1)`–`(B.4)` -/

/-- Explicit generating-function coefficients `(a₀, …, a₄)` for `m = 4` (Eq. `(B.1)`). -/
noncomputable def kcGenCoeffFour (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
  | 1 => 4 * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
  | 2 => 12 * κ * 𝒬 * (𝒬 ^ 2 + κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
  | 3 => 24 * κ * 𝒬 ^ 2 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
  | 4 => 24 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
  | _ => 0

/-- Definitional characterization of `kcGenCoeffFour`. -/
theorem kcGenCoeffFour_def (κ 𝒬 : ℝ) (i : ℕ) :
    kcGenCoeffFour κ 𝒬 i = match i with
      | 0 => (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
      | 1 => 4 * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
      | 2 => 12 * κ * 𝒬 * (𝒬 ^ 2 + κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
      | 3 => 24 * κ * 𝒬 ^ 2 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
      | 4 => 24 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)
      | _ => 0 := by rfl

/-- Evaluation of `kcGenCoeffFour` at `0`. -/
@[simp, grind =] theorem kcGenCoeffFour_zero (κ 𝒬 : ℝ) :
    kcGenCoeffFour κ 𝒬 0 =
      (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFour` at `1`. -/
@[simp, grind =] theorem kcGenCoeffFour_one (κ 𝒬 : ℝ) :
    kcGenCoeffFour κ 𝒬 1 =
      4 * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFour` at `2`. -/
@[simp, grind =] theorem kcGenCoeffFour_two (κ 𝒬 : ℝ) :
    kcGenCoeffFour κ 𝒬 2 =
      12 * κ * 𝒬 * (𝒬 ^ 2 + κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFour` at `3`. -/
@[simp, grind =] theorem kcGenCoeffFour_three (κ 𝒬 : ℝ) :
    kcGenCoeffFour κ 𝒬 3 =
      24 * κ * 𝒬 ^ 2 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFour` at `4`. -/
@[simp, grind =] theorem kcGenCoeffFour_four (κ 𝒬 : ℝ) :
    kcGenCoeffFour κ 𝒬 4 =
      24 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by rfl

/-- Explicit generating-function coefficients `(a₀, …, a₅)` for `m = 5` (Eq. `(B.2)`). -/
noncomputable def kcGenCoeffFive (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | 1 => 5 * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | 2 => 20 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | 3 => 60 * κ * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | 4 => 120 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | 5 => 120 * κ ^ 2 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
  | _ => 0

/-- Definitional characterization of `kcGenCoeffFive`. -/
theorem kcGenCoeffFive_def (κ 𝒬 : ℝ) (i : ℕ) :
    kcGenCoeffFive κ 𝒬 i = match i with
      | 0 => (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | 1 => 5 * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | 2 => 20 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | 3 => 60 * κ * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | 4 => 120 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | 5 => 120 * κ ^ 2 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)
      | _ => 0 := by rfl

/-- Evaluation of `kcGenCoeffFive` at `0`. -/
@[simp, grind =] theorem kcGenCoeffFive_zero (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 0 =
      (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFive` at `1`. -/
@[simp, grind =] theorem kcGenCoeffFive_one (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 1 =
      5 * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFive` at `2`. -/
@[simp, grind =] theorem kcGenCoeffFive_two (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 2 =
      20 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFive` at `3`. -/
@[simp, grind =] theorem kcGenCoeffFive_three (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 3 =
      60 * κ * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFive` at `4`. -/
@[simp, grind =] theorem kcGenCoeffFive_four (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 4 =
      120 * κ ^ 2 * 𝒬 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Evaluation of `kcGenCoeffFive` at `5`. -/
@[simp, grind =] theorem kcGenCoeffFive_five (κ 𝒬 : ℝ) :
    kcGenCoeffFive κ 𝒬 5 =
      120 * κ ^ 2 / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by rfl

/-- Explicit generating-function coefficients `(a₀, …, a₆)` for `m = 6` (Eq. `(B.3)`). -/
noncomputable def kcGenCoeffSix (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 1 => 6 * 𝒬 ^ 2 * (𝒬 ^ 4 + 30 * κ * 𝒬 ^ 2 + 149 * κ ^ 2) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 2 => 30 * κ * 𝒬 * (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 3 => 120 * κ * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 4 => 360 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 5 => 720 * κ ^ 2 * 𝒬 ^ 2 /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | 6 => 720 * κ ^ 3 * 𝒬 /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
  | _ => 0

/-- Definitional characterization of `kcGenCoeffSix`. -/
theorem kcGenCoeffSix_def (κ 𝒬 : ℝ) (i : ℕ) :
    kcGenCoeffSix κ 𝒬 i = match i with
      | 0 => (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 1 => 6 * 𝒬 ^ 2 * (𝒬 ^ 4 + 30 * κ * 𝒬 ^ 2 + 149 * κ ^ 2) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 2 => 30 * κ * 𝒬 * (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 3 => 120 * κ * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 4 => 360 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + κ) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 5 => 720 * κ ^ 2 * 𝒬 ^ 2 /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | 6 => 720 * κ ^ 3 * 𝒬 /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)
      | _ => 0 := by rfl

/-- Evaluation of `kcGenCoeffSix` at `0`. -/
@[simp, grind =] theorem kcGenCoeffSix_zero (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 0 =
      (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `1`. -/
@[simp, grind =] theorem kcGenCoeffSix_one (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 1 =
      6 * 𝒬 ^ 2 * (𝒬 ^ 4 + 30 * κ * 𝒬 ^ 2 + 149 * κ ^ 2) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `2`. -/
@[simp, grind =] theorem kcGenCoeffSix_two (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 2 =
      30 * κ * 𝒬 * (𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `3`. -/
@[simp, grind =] theorem kcGenCoeffSix_three (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 3 =
      120 * κ * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `4`. -/
@[simp, grind =] theorem kcGenCoeffSix_four (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 4 =
      360 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + κ) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `5`. -/
@[simp, grind =] theorem kcGenCoeffSix_five (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 5 =
      720 * κ ^ 2 * 𝒬 ^ 2 /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSix` at `6`. -/
@[simp, grind =] theorem kcGenCoeffSix_six (κ 𝒬 : ℝ) :
    kcGenCoeffSix κ 𝒬 6 =
      720 * κ ^ 3 * 𝒬 /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by rfl

/-- Explicit generating-function coefficients `(a₀, …, a₇)` for `m = 7` (Eq. `(B.4)`). -/
noncomputable def kcGenCoeffSeven (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 1 => 7 * (𝒬 ^ 6 + 50 * κ * 𝒬 ^ 4 + 544 * κ ^ 2 * 𝒬 ^ 2 + 720 * κ ^ 3) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 2 => 42 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 3 => 210 * κ * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 4 => 840 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + 4 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 5 => 2520 * κ ^ 2 * (𝒬 ^ 2 + 2 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 6 => 5040 * κ ^ 3 * 𝒬 /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | 7 => 5040 * κ ^ 3 /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
  | _ => 0

/-- Definitional characterization of `kcGenCoeffSeven`. -/
theorem kcGenCoeffSeven_def (κ 𝒬 : ℝ) (i : ℕ) :
    kcGenCoeffSeven κ 𝒬 i = match i with
      | 0 => (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 1 => 7 * (𝒬 ^ 6 + 50 * κ * 𝒬 ^ 4 + 544 * κ ^ 2 * 𝒬 ^ 2 + 720 * κ ^ 3) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 2 => 42 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 3 => 210 * κ * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 4 => 840 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + 4 * κ) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 5 => 2520 * κ ^ 2 * (𝒬 ^ 2 + 2 * κ) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 6 => 5040 * κ ^ 3 * 𝒬 /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | 7 => 5040 * κ ^ 3 /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)
      | _ => 0 := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `0`. -/
@[simp, grind =] theorem kcGenCoeffSeven_zero (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 0 =
      (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `1`. -/
@[simp, grind =] theorem kcGenCoeffSeven_one (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 1 =
      7 * (𝒬 ^ 6 + 50 * κ * 𝒬 ^ 4 + 544 * κ ^ 2 * 𝒬 ^ 2 + 720 * κ ^ 3) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `2`. -/
@[simp, grind =] theorem kcGenCoeffSeven_two (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 2 =
      42 * κ * 𝒬 * (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `3`. -/
@[simp, grind =] theorem kcGenCoeffSeven_three (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 3 =
      210 * κ * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `4`. -/
@[simp, grind =] theorem kcGenCoeffSeven_four (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 4 =
      840 * κ ^ 2 * 𝒬 * (𝒬 ^ 2 + 4 * κ) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `5`. -/
@[simp, grind =] theorem kcGenCoeffSeven_five (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 5 =
      2520 * κ ^ 2 * (𝒬 ^ 2 + 2 * κ) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `6`. -/
@[simp, grind =] theorem kcGenCoeffSeven_six (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 6 =
      5040 * κ ^ 3 * 𝒬 /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Evaluation of `kcGenCoeffSeven` at `7`. -/
@[simp, grind =] theorem kcGenCoeffSeven_seven (κ 𝒬 : ℝ) :
    kcGenCoeffSeven κ 𝒬 7 =
      5040 * κ ^ 3 /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by rfl

/-- Verification that `kcGenCoeffFour` satisfies `IsKCGeneratingCoeffSystem` at `m = 4`
whenever `𝒬⁴ + 22κ𝒬² + 45κ² ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_four {κ 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2 ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 4 (kcGenCoeffFour κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
  · rw [kcGenCoeffFour_zero, kcGenCoeffFour_one, Nat.cast_ofNat,
      show ((4 : ℝ) + 1) *
          ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) -
          4 * 𝒬 ^ 2 * (𝒬 ^ 2 + 7 * κ) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) =
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) / (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) by ring]
    exact div_self hd
  · rw [show (4 : ℕ) / 2 = 2 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), mul_one, show 2 * 2 = 4 by decide,
      kcGenCoeffFour_zero, kcGenCoeffFour_one, kcGenCoeffFour_two, kcGenCoeffFour_four,
      Nat.cast_ofNat]; ring
  · intro k hk
    have hk1 : k = 1 := by
      simp only [Finset.mem_Icc, show (4 - 1) / 2 = 1 by decide] at hk; omega
    subst hk1
    rw [show (4 : ℕ) / 2 = 2 by decide, Finset.Icc_self, Finset.sum_singleton, mul_one,
      show 2 * 1 + 1 = 3 by decide, show 2 * 2 = 4 by decide, kcGenCoeffFour_two,
      kcGenCoeffFour_three, kcGenCoeffFour_four, Nat.cast_ofNat, Nat.cast_one]; ring
  · intro k hk
    have hk1 : k = 1 := by
      simp only [Finset.mem_Icc, show 4 / 2 - 1 = 1 by decide] at hk; omega
    subst hk1
    rw [show 2 * 1 - 1 = 1 by decide, mul_one, show 2 * 1 + 1 = 3 by decide,
      kcGenCoeffFour_one, kcGenCoeffFour_two, kcGenCoeffFour_three, Nat.cast_ofNat,
      Nat.cast_one]; ring
  · rw [show 4 - 2 = 2 by decide, show 4 - 1 = 3 by decide, kcGenCoeffFour_two,
      kcGenCoeffFour_three, kcGenCoeffFour_four, show (-1 : ℝ) ^ 4 = 1 by norm_num]; ring

/-- Verification that `kcGenCoeffFive` satisfies `IsKCGeneratingCoeffSystem` at `m = 5`
whenever `𝒬⁴ + 40κ𝒬² + 264κ² ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_five {κ 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2 ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 5 (kcGenCoeffFive κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
  · rw [kcGenCoeffFive_zero, kcGenCoeffFive_one, Nat.cast_ofNat,
      show ((5 : ℝ) + 1) *
          ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) -
          5 * (𝒬 ^ 4 + 16 * κ * 𝒬 ^ 2 + 24 * κ ^ 2) /
            (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) =
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) /
          (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) by ring]
    exact div_self hd
  · rw [show (5 : ℕ) / 2 = 2 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), mul_one, show 2 * 2 = 4 by decide,
      kcGenCoeffFive_zero, kcGenCoeffFive_one, kcGenCoeffFive_two, kcGenCoeffFive_four,
      Nat.cast_ofNat]; ring
  · intro k hk
    have hk12 : k = 1 ∨ k = 2 := by
      simp only [Finset.mem_Icc, show (5 - 1) / 2 = 2 by decide] at hk; omega
    rcases hk12 with rfl | rfl
    · rw [show (5 : ℕ) / 2 = 2 by decide, Finset.Icc_self, Finset.sum_singleton, mul_one,
        show 2 * 1 + 1 = 3 by decide, show 2 * 2 = 4 by decide, kcGenCoeffFive_two,
        kcGenCoeffFive_three, kcGenCoeffFive_four, Nat.cast_ofNat, Nat.cast_one]; ring
    · rw [show (5 : ℕ) / 2 = 2 by decide, Finset.Icc_eq_empty (by decide : ¬3 ≤ 2),
        Finset.sum_empty, show 2 * 2 = 4 by decide, show 2 * 2 + 1 = 5 by decide,
        kcGenCoeffFive_four, kcGenCoeffFive_five, Nat.cast_ofNat]; ring
  · intro k hk
    have hk1 : k = 1 := by
      simp only [Finset.mem_Icc, show 5 / 2 - 1 = 1 by decide] at hk; omega
    subst hk1
    rw [show 2 * 1 - 1 = 1 by decide, mul_one, show 2 * 1 + 1 = 3 by decide,
      kcGenCoeffFive_one, kcGenCoeffFive_two, kcGenCoeffFive_three, Nat.cast_ofNat,
      Nat.cast_one]; ring
  · rw [show 5 - 2 = 3 by decide, show 5 - 1 = 4 by decide, kcGenCoeffFive_three,
      kcGenCoeffFive_four, kcGenCoeffFive_five, show (-1 : ℝ) ^ 5 = -1 by norm_num]; ring

/-- Verification that `kcGenCoeffSix` satisfies `IsKCGeneratingCoeffSystem` at `m = 6`
whenever `𝒬⁶ + 65κ𝒬⁴ + 919κ²𝒬² + 1575κ³ ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_six {κ 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3 ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 6 (kcGenCoeffSix κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
  · rw [kcGenCoeffSix_zero, kcGenCoeffSix_one, Nat.cast_ofNat,
      show ((6 : ℝ) + 1) *
          ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) -
          6 * 𝒬 ^ 2 * (𝒬 ^ 4 + 30 * κ * 𝒬 ^ 2 + 149 * κ ^ 2) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) =
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) /
          (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) by ring]
    exact div_self hd
  · rw [show (6 : ℕ) / 2 = 3 by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), mul_one,
      show 2 * 2 = 4 by decide, show 2 * 3 = 6 by decide, kcGenCoeffSix_zero,
      kcGenCoeffSix_one, kcGenCoeffSix_two, kcGenCoeffSix_four, kcGenCoeffSix_six,
      Nat.cast_ofNat]; ring
  · intro k hk
    have hk12 : k = 1 ∨ k = 2 := by
      simp only [Finset.mem_Icc, show (6 - 1) / 2 = 2 by decide] at hk; omega
    rcases hk12 with rfl | rfl
    · rw [show (6 : ℕ) / 2 = 3 by decide, show Finset.Icc 2 3 = {2, 3} by decide,
        Finset.sum_pair (by decide), mul_one, show 2 * 1 + 1 = 3 by decide,
        show 2 * 2 = 4 by decide, show 2 * 3 = 6 by decide, kcGenCoeffSix_two,
        kcGenCoeffSix_three, kcGenCoeffSix_four, kcGenCoeffSix_six, Nat.cast_ofNat,
        Nat.cast_one]; ring
    · rw [show (6 : ℕ) / 2 = 3 by decide, Finset.Icc_self, Finset.sum_singleton,
        show 2 * 2 = 4 by decide, show 2 * 2 + 1 = 5 by decide, show 2 * 3 = 6 by decide,
        kcGenCoeffSix_four, kcGenCoeffSix_five, kcGenCoeffSix_six, Nat.cast_ofNat]; ring
  · intro k hk
    have hk12 : k = 1 ∨ k = 2 := by
      simp only [Finset.mem_Icc, show 6 / 2 - 1 = 2 by decide] at hk; omega
    rcases hk12 with rfl | rfl
    · rw [show 2 * 1 - 1 = 1 by decide, mul_one, show 2 * 1 + 1 = 3 by decide,
        kcGenCoeffSix_one, kcGenCoeffSix_two, kcGenCoeffSix_three, Nat.cast_ofNat,
        Nat.cast_one]; ring
    · rw [show 2 * 2 - 1 = 3 by decide, show 2 * 2 = 4 by decide,
        show 2 * 2 + 1 = 5 by decide, kcGenCoeffSix_three, kcGenCoeffSix_four,
        kcGenCoeffSix_five, Nat.cast_ofNat]; ring
  · rw [show 6 - 2 = 4 by decide, show 6 - 1 = 5 by decide, kcGenCoeffSix_four,
      kcGenCoeffSix_five, kcGenCoeffSix_six, show (-1 : ℝ) ^ 6 = 1 by norm_num]; ring

/-- Verification that `kcGenCoeffSeven` satisfies `IsKCGeneratingCoeffSystem` at `m = 7`
whenever `𝒬⁶ + 98κ𝒬⁴ + 2464κ²𝒬² + 13392κ³ ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_seven {κ 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3 ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 7 (kcGenCoeffSeven κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
  · rw [kcGenCoeffSeven_zero, kcGenCoeffSeven_one, Nat.cast_ofNat,
      show ((7 : ℝ) + 1) *
          ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) -
          7 * (𝒬 ^ 6 + 50 * κ * 𝒬 ^ 4 + 544 * κ ^ 2 * 𝒬 ^ 2 + 720 * κ ^ 3) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) =
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) /
          (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) by ring]
    exact div_self hd
  · rw [show (7 : ℕ) / 2 = 3 by decide, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), mul_one,
      show 2 * 2 = 4 by decide, show 2 * 3 = 6 by decide, kcGenCoeffSeven_zero,
      kcGenCoeffSeven_one, kcGenCoeffSeven_two, kcGenCoeffSeven_four, kcGenCoeffSeven_six,
      Nat.cast_ofNat]; ring
  · intro k hk
    have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by
      simp only [Finset.mem_Icc, show (7 - 1) / 2 = 3 by decide] at hk; omega
    rcases hk123 with rfl | rfl | rfl
    · rw [show (7 : ℕ) / 2 = 3 by decide, show Finset.Icc 2 3 = {2, 3} by decide,
        Finset.sum_pair (by decide), mul_one, show 2 * 1 + 1 = 3 by decide,
        show 2 * 2 = 4 by decide, show 2 * 3 = 6 by decide, kcGenCoeffSeven_two,
        kcGenCoeffSeven_three, kcGenCoeffSeven_four, kcGenCoeffSeven_six, Nat.cast_ofNat,
        Nat.cast_one]; ring
    · rw [show (7 : ℕ) / 2 = 3 by decide, Finset.Icc_self, Finset.sum_singleton,
        show 2 * 2 = 4 by decide, show 2 * 2 + 1 = 5 by decide, show 2 * 3 = 6 by decide,
        kcGenCoeffSeven_four, kcGenCoeffSeven_five, kcGenCoeffSeven_six, Nat.cast_ofNat]; ring
    · rw [show (7 : ℕ) / 2 = 3 by decide, Finset.Icc_eq_empty (by decide : ¬4 ≤ 3),
        Finset.sum_empty, show 2 * 3 = 6 by decide, show 2 * 3 + 1 = 7 by decide,
        kcGenCoeffSeven_six, kcGenCoeffSeven_seven, Nat.cast_ofNat]; ring
  · intro k hk
    have hk12 : k = 1 ∨ k = 2 := by
      simp only [Finset.mem_Icc, show 7 / 2 - 1 = 2 by decide] at hk; omega
    rcases hk12 with rfl | rfl
    · rw [show 2 * 1 - 1 = 1 by decide, mul_one, show 2 * 1 + 1 = 3 by decide,
        kcGenCoeffSeven_one, kcGenCoeffSeven_two, kcGenCoeffSeven_three, Nat.cast_ofNat,
        Nat.cast_one]; ring
    · rw [show 2 * 2 - 1 = 3 by decide, show 2 * 2 = 4 by decide,
        show 2 * 2 + 1 = 5 by decide, kcGenCoeffSeven_three, kcGenCoeffSeven_four,
        kcGenCoeffSeven_five, Nat.cast_ofNat]; ring
  · rw [show 7 - 2 = 5 by decide, show 7 - 1 = 6 by decide, kcGenCoeffSeven_five,
      kcGenCoeffSeven_six, kcGenCoeffSeven_seven, show (-1 : ℝ) ^ 7 = -1 by norm_num]; ring

/-- Explicit generating-function ODE verification at `m = 4` on `(0, 1 / √κ)`. -/
theorem kcGenWPos_ode_four {κ L 𝒬 : ℝ} (hκ : 0 < κ)
    (hd : 𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2 ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 4 (kcGenCoeffFour κ 𝒬)) r =
        kcGenWPos κ L 𝒬 4 (kcGenCoeffFour κ 𝒬) r * kcGenWNeg κ 𝒬 4 r +
          kcGenEnergyGap κ L 𝒬 4 (kcGenCoeffFour κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_four hd)

/-- Explicit generating-function ODE verification at `m = 5` on `(0, 1 / √κ)`. -/
theorem kcGenWPos_ode_five {κ L 𝒬 : ℝ} (hκ : 0 < κ)
    (hd : 𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2 ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 5 (kcGenCoeffFive κ 𝒬)) r =
        kcGenWPos κ L 𝒬 5 (kcGenCoeffFive κ 𝒬) r * kcGenWNeg κ 𝒬 5 r +
          kcGenEnergyGap κ L 𝒬 5 (kcGenCoeffFive κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_five hd)

/-- Explicit generating-function ODE verification at `m = 6` on `(0, 1 / √κ)`. -/
theorem kcGenWPos_ode_six {κ L 𝒬 : ℝ} (hκ : 0 < κ)
    (hd : 𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3 ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 6 (kcGenCoeffSix κ 𝒬)) r =
        kcGenWPos κ L 𝒬 6 (kcGenCoeffSix κ 𝒬) r * kcGenWNeg κ 𝒬 6 r +
          kcGenEnergyGap κ L 𝒬 6 (kcGenCoeffSix κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_six hd)

/-- Explicit generating-function ODE verification at `m = 7` on `(0, 1 / √κ)`. -/
theorem kcGenWPos_ode_seven {κ L 𝒬 : ℝ} (hκ : 0 < κ)
    (hd : 𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3 ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 7 (kcGenCoeffSeven κ 𝒬)) r =
        kcGenWPos κ L 𝒬 7 (kcGenCoeffSeven κ 𝒬) r * kcGenWNeg κ 𝒬 7 r +
          kcGenEnergyGap κ L 𝒬 7 (kcGenCoeffSeven κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_seven hd)

/-- Strict positivity of `a₀` and `a₄` for `m = 4` whenever `0 < κ` and `0 < 𝒬`. -/
theorem kcGenCoeffFour_four_pos {κ 𝒬 : ℝ} (hκ : 0 < κ) (h𝒬 : 0 < 𝒬) :
    0 < kcGenCoeffFour κ 𝒬 4 ∧ 0 < kcGenCoeffFour κ 𝒬 0 := by
  rw [kcGenCoeffFour_four, kcGenCoeffFour_zero]; constructor <;> positivity

/-- Strict positivity of `a₀` and `a₅` for `m = 5` whenever `0 < κ` and `0 < 𝒬`. -/
theorem kcGenCoeffFive_five_pos {κ 𝒬 : ℝ} (hκ : 0 < κ) (h𝒬 : 0 < 𝒬) :
    0 < kcGenCoeffFive κ 𝒬 5 ∧ 0 < kcGenCoeffFive κ 𝒬 0 := by
  rw [kcGenCoeffFive_five, kcGenCoeffFive_zero]; constructor <;> positivity

/-- Strict positivity of `a₀` and `a₆` for `m = 6` whenever `0 < κ` and `0 < 𝒬`. -/
theorem kcGenCoeffSix_six_pos {κ 𝒬 : ℝ} (hκ : 0 < κ) (h𝒬 : 0 < 𝒬) :
    0 < kcGenCoeffSix κ 𝒬 6 ∧ 0 < kcGenCoeffSix κ 𝒬 0 := by
  rw [kcGenCoeffSix_six, kcGenCoeffSix_zero]; constructor <;> positivity

/-- Strict positivity of `a₀` and `a₇` for `m = 7` whenever `0 < κ` and `0 < 𝒬`. -/
theorem kcGenCoeffSeven_seven_pos {κ 𝒬 : ℝ} (hκ : 0 < κ) (h𝒬 : 0 < 𝒬) :
    0 < kcGenCoeffSeven κ 𝒬 7 ∧ 0 < kcGenCoeffSeven κ 𝒬 0 := by
  rw [kcGenCoeffSeven_seven, kcGenCoeffSeven_zero]; constructor <;> positivity

/-! ### 2. Appendix B Eigenvalues `(B.5)`–`(B.8)`, Errata Repairs, and Counterexamples -/

/-- Ground-state energy `E₀` of the QES fourth extension (`m = 4`, Eq. `(B.5)`). -/
noncomputable def extFourEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  25 * κ *
      (((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2

/-- Definitional expansion of `extFourEnergy₀`. -/
theorem extFourEnergy₀_def (κ L 𝒬 : ℝ) :
    extFourEnergy₀ κ L 𝒬 =
      25 * κ *
          (((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
            (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
            (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 := by rfl

/-- First-excited-state energy `E₁` of the QES fourth extension (`m = 4`, Eq. `(B.5)`). -/
noncomputable def extFourEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  25 * κ *
      (((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2

/-- Definitional expansion of `extFourEnergy₁`. -/
theorem extFourEnergy₁_def (κ L 𝒬 : ℝ) :
    extFourEnergy₁ κ L 𝒬 =
      25 * κ *
          (((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
            (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
            (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) ^ 2 := by rfl

/-- Repaired ground-state energy `E₀` of the QES fifth extension (`m = 5`, Eq. `(B.6)` with
`4 * κ ^ 2 * (16 * L - 9)` and `4 * κ ^ 2 * (16 * L + 57)` replacing the printed `32` typos). -/
noncomputable def extFiveEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  36 * κ *
      (((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2

/-- Definitional expansion of `extFiveEnergy₀`. -/
theorem extFiveEnergy₀_def (κ L 𝒬 : ℝ) :
    extFiveEnergy₀ κ L 𝒬 =
      36 * κ *
          (((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
            (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
            (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 := by rfl

/-- Repaired first-excited-state energy `E₁` of the QES fifth extension (`m = 5`, Eq. `(B.6)`
with `4 * κ ^ 2 * (16 * L - 9)` and `4 * κ ^ 2 * (16 * L + 57)` replacing the printed `32`
typos). -/
noncomputable def extFiveEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  36 * κ *
      (((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2

/-- Definitional expansion of `extFiveEnergy₁`. -/
theorem extFiveEnergy₁_def (κ L 𝒬 : ℝ) :
    extFiveEnergy₁ κ L 𝒬 =
      36 * κ *
          (((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
            (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
            (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) ^ 2 := by rfl

/-- Repaired ground-state energy `E₀` of the QES sixth extension (`m = 6`, Eq. `(B.7)` with
corrected denominator `𝒬⁶ + 65κ𝒬⁴ + 919κ²𝒬² + 1575κ³`). -/
noncomputable def extSixEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  49 * κ *
      (((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L - 2)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L + 5)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2

/-- Definitional expansion of `extSixEnergy₀`. -/
theorem extSixEnergy₀_def (κ L 𝒬 : ℝ) :
    extSixEnergy₀ κ L 𝒬 =
      49 * κ *
          (((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
              225 * κ ^ 3 * (L - 2)) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
              225 * κ ^ 3 * (L + 5)) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 := by rfl

/-- Repaired first-excited-state energy `E₁` of the QES sixth extension (`m = 6`, Eq. `(B.7)`
with corrected denominator `𝒬⁶ + 65κ𝒬⁴ + 919κ²𝒬² + 1575κ³`). -/
noncomputable def extSixEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  49 * κ *
      (((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L + 5)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L - 2)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2

/-- Definitional expansion of `extSixEnergy₁`. -/
theorem extSixEnergy₁_def (κ L 𝒬 : ℝ) :
    extSixEnergy₁ κ L 𝒬 =
      49 * κ *
          (((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
              225 * κ ^ 3 * (L + 5)) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
              225 * κ ^ 3 * (L - 2)) /
            (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) ^ 2 := by rfl

/-- Ground-state energy `E₀` of the QES seventh extension (`m = 7`, Eq. `(B.8)`). -/
noncomputable def extSevenEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  64 * κ *
      (((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L - 45)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L + 141)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2

/-- Definitional expansion of `extSevenEnergy₀`. -/
theorem extSevenEnergy₀_def (κ L 𝒬 : ℝ) :
    extSevenEnergy₀ κ L 𝒬 =
      64 * κ *
          (((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
              72 * κ ^ 3 * (32 * L - 45)) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
              72 * κ ^ 3 * (32 * L + 141)) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 := by rfl

/-- First-excited-state energy `E₁` of the QES seventh extension (`m = 7`, Eq. `(B.8)`). -/
noncomputable def extSevenEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  64 * κ *
      (((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L + 141)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 -
    𝒬 ^ 2 *
      (((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L - 45)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2

/-- Definitional expansion of `extSevenEnergy₁`. -/
theorem extSevenEnergy₁_def (κ L 𝒬 : ℝ) :
    extSevenEnergy₁ κ L 𝒬 =
      64 * κ *
          (((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
              72 * κ ^ 3 * (32 * L + 141)) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 -
        𝒬 ^ 2 *
          (((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
              72 * κ ^ 3 * (32 * L - 45)) /
            (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) ^ 2 := by rfl

/-- Exact agreement between `extFourEnergy₀` and `kcGenEnergy₀` at `kcGenCoeffFour κ 𝒬 0`. -/
theorem extFourEnergy₀_eq_kcGenEnergy₀ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2 ≠ 0) :
    extFourEnergy₀ κ L 𝒬 = kcGenEnergy₀ κ L 𝒬 4 (kcGenCoeffFour κ 𝒬 0) := by
  rw [extFourEnergy₀_def, kcGenEnergy₀_def, kcGenCoeffFour_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
      (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
      (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between `extFourEnergy₁` and `kcGenEnergy₁` at `kcGenCoeffFour κ 𝒬 0`. -/
theorem extFourEnergy₁_eq_kcGenEnergy₁ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2 ≠ 0) :
    extFourEnergy₁ κ L 𝒬 = kcGenEnergy₁ κ L 𝒬 4 (kcGenCoeffFour κ 𝒬 0) := by
  rw [extFourEnergy₁_def, kcGenEnergy₁_def, kcGenCoeffFour_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
      (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 4 + 2 * κ * (5 * L + 2) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L - 1)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) /
      (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 4 + 2 * κ * (5 * L + 13) * 𝒬 ^ 2 + 9 * κ ^ 2 * (L + 4)) /
        (𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between repaired `extFiveEnergy₀` and `kcGenEnergy₀` at
`kcGenCoeffFive κ 𝒬 0`. -/
theorem extFiveEnergy₀_eq_kcGenEnergy₀ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2 ≠ 0) :
    extFiveEnergy₀ κ L 𝒬 = kcGenEnergy₀ κ L 𝒬 5 (kcGenCoeffFive κ 𝒬 0) := by
  rw [extFiveEnergy₀_def, kcGenEnergy₀_def, kcGenCoeffFive_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
      (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
      (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between repaired `extFiveEnergy₁` and `kcGenEnergy₁` at
`kcGenCoeffFive κ 𝒬 0`. -/
theorem extFiveEnergy₁_eq_kcGenEnergy₁ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2 ≠ 0) :
    extFiveEnergy₁ κ L 𝒬 = kcGenEnergy₁ κ L 𝒬 5 (kcGenCoeffFive κ 𝒬 0) := by
  rw [extFiveEnergy₁_def, kcGenEnergy₁_def, kcGenCoeffFive_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
      (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 4 + 10 * κ * (2 * L + 1) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L - 9)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) /
      (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 4 + 10 * κ * (2 * L + 5) * 𝒬 ^ 2 + 4 * κ ^ 2 * (16 * L + 57)) /
        (𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between repaired `extSixEnergy₀` and `kcGenEnergy₀` at
`kcGenCoeffSix κ 𝒬 0`. -/
theorem extSixEnergy₀_eq_kcGenEnergy₀ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3 ≠ 0) :
    extSixEnergy₀ κ L 𝒬 = kcGenEnergy₀ κ L 𝒬 6 (kcGenCoeffSix κ 𝒬 0) := by
  rw [extSixEnergy₀_def, kcGenEnergy₀_def, kcGenCoeffSix_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L + 5)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L - 2)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between repaired `extSixEnergy₁` and `kcGenEnergy₁` at
`kcGenCoeffSix κ 𝒬 0`. -/
theorem extSixEnergy₁_eq_kcGenEnergy₁ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3 ≠ 0) :
    extSixEnergy₁ κ L 𝒬 = kcGenEnergy₁ κ L 𝒬 6 (kcGenCoeffSix κ 𝒬 0) := by
  rw [extSixEnergy₁_def, kcGenEnergy₁_def, kcGenCoeffSix_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 6 + 5 * κ * (7 * L + 4) * 𝒬 ^ 4 + κ ^ 2 * (259 * L - 71) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L - 2)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) * (𝒬 ^ 2 + 25 * κ) /
      (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 6 + 5 * κ * (7 * L + 17) * 𝒬 ^ 4 + κ ^ 2 * (259 * L + 848) * 𝒬 ^ 2 +
          225 * κ ^ 3 * (L + 5)) /
        (𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between `extSevenEnergy₀` and `kcGenEnergy₀` at `kcGenCoeffSeven κ 𝒬 0`. -/
theorem extSevenEnergy₀_eq_kcGenEnergy₀ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3 ≠ 0) :
    extSevenEnergy₀ κ L 𝒬 = kcGenEnergy₀ κ L 𝒬 7 (kcGenCoeffSeven κ 𝒬 0) := by
  rw [extSevenEnergy₀_def, kcGenEnergy₀_def, kcGenCoeffSeven_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L + 141)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L - 45)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Exact agreement between `extSevenEnergy₁` and `kcGenEnergy₁` at `kcGenCoeffSeven κ 𝒬 0`. -/
theorem extSevenEnergy₁_eq_kcGenEnergy₁ {κ L 𝒬 : ℝ}
    (hd : 𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3 ≠ 0) :
    extSevenEnergy₁ κ L 𝒬 = kcGenEnergy₁ κ L 𝒬 7 (kcGenCoeffSeven κ 𝒬 0) := by
  rw [extSevenEnergy₁_def, kcGenEnergy₁_def, kcGenCoeffSeven_zero, Nat.cast_ofNat]
  have h1 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) - 1 =
      2 * ((L + 1) * 𝒬 ^ 6 + 7 * κ * (8 * L + 5) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L - 1) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L - 45)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by
    rw [mul_div_assoc', div_sub_one hd]; congr 1; ring
  have h2 : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) * (𝒬 ^ 2 + 36 * κ) /
      (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3)) + 1 =
      2 * ((L + 2) * 𝒬 ^ 6 + 7 * κ * (8 * L + 19) * 𝒬 ^ 4 + 56 * κ ^ 2 * (14 * L + 43) * 𝒬 ^ 2 +
          72 * κ ^ 3 * (32 * L + 141)) /
        (𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3) := by
    rw [mul_div_assoc', div_add_one hd]; congr 1; ring
  rw [h1, h2]; ring

/-- Strict energy ordering `extFourEnergy₀ < extFourEnergy₁` for `0 < κ`, `-3 / 2 < L`,
`0 < 𝒬`. -/
theorem extFourEnergy₀_lt_extFourEnergy₁ {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    extFourEnergy₀ κ L 𝒬 < extFourEnergy₁ κ L 𝒬 := by
  have hd : 𝒬 ^ 4 + 22 * κ * 𝒬 ^ 2 + 45 * κ ^ 2 ≠ 0 := by positivity
  rw [extFourEnergy₀_eq_kcGenEnergy₀ hd, extFourEnergy₁_eq_kcGenEnergy₁ hd]
  exact kcGenEnergy₀_lt_kcGenEnergy₁ hκ hL (kcGenCoeffFour_four_pos hκ h𝒬).2

/-- Strict energy ordering `extFiveEnergy₀ < extFiveEnergy₁` for `0 < κ`, `-3 / 2 < L`,
`0 < 𝒬`. -/
theorem extFiveEnergy₀_lt_extFiveEnergy₁ {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    extFiveEnergy₀ κ L 𝒬 < extFiveEnergy₁ κ L 𝒬 := by
  have hd : 𝒬 ^ 4 + 40 * κ * 𝒬 ^ 2 + 264 * κ ^ 2 ≠ 0 := by positivity
  rw [extFiveEnergy₀_eq_kcGenEnergy₀ hd, extFiveEnergy₁_eq_kcGenEnergy₁ hd]
  exact kcGenEnergy₀_lt_kcGenEnergy₁ hκ hL (kcGenCoeffFive_five_pos hκ h𝒬).2

/-- Strict energy ordering `extSixEnergy₀ < extSixEnergy₁` for `0 < κ`, `-3 / 2 < L`, `0 < 𝒬`. -/
theorem extSixEnergy₀_lt_extSixEnergy₁ {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    extSixEnergy₀ κ L 𝒬 < extSixEnergy₁ κ L 𝒬 := by
  have hd : 𝒬 ^ 6 + 65 * κ * 𝒬 ^ 4 + 919 * κ ^ 2 * 𝒬 ^ 2 + 1575 * κ ^ 3 ≠ 0 := by positivity
  rw [extSixEnergy₀_eq_kcGenEnergy₀ hd, extSixEnergy₁_eq_kcGenEnergy₁ hd]
  exact kcGenEnergy₀_lt_kcGenEnergy₁ hκ hL (kcGenCoeffSix_six_pos hκ h𝒬).2

/-- Strict energy ordering `extSevenEnergy₀ < extSevenEnergy₁` for `0 < κ`, `-3 / 2 < L`,
`0 < 𝒬`. -/
theorem extSevenEnergy₀_lt_extSevenEnergy₁ {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (h𝒬 : 0 < 𝒬) :
    extSevenEnergy₀ κ L 𝒬 < extSevenEnergy₁ κ L 𝒬 := by
  have hd : 𝒬 ^ 6 + 98 * κ * 𝒬 ^ 4 + 2464 * κ ^ 2 * 𝒬 ^ 2 + 13392 * κ ^ 3 ≠ 0 := by positivity
  rw [extSevenEnergy₀_eq_kcGenEnergy₀ hd, extSevenEnergy₁_eq_kcGenEnergy₁ hd]
  exact kcGenEnergy₀_lt_kcGenEnergy₁ hκ hL (kcGenCoeffSeven_seven_pos hκ h𝒬).2

/-- Erratum counterexample for `m = 5` Eq. `(B.6)`: at `κ = 1, L = 1, 𝒬 = 1`, the literal printed
`E₀` formula with `32 κ² (2L - 1)` and `32 κ² (2L + 7)` disagrees with `kcGenEnergy₀` (and
`extFiveEnergy₀`). -/
theorem extFiveEnergy₀_literal_ne :
    let e0Lit : ℝ :=
      36 * 1 *
          (((1 + 1) * 1 ^ 4 + 10 * 1 * (2 * 1 + 1) * 1 ^ 2 + 32 * 1 ^ 2 * (2 * 1 - 1)) /
            (1 ^ 4 + 40 * 1 * 1 ^ 2 + 264 * 1 ^ 2)) ^ 2 -
        1 ^ 2 *
          (((1 + 2) * 1 ^ 4 + 10 * 1 * (2 * 1 + 5) * 1 ^ 2 + 32 * 1 ^ 2 * (2 * 1 + 7)) /
            (1 ^ 4 + 40 * 1 * 1 ^ 2 + 264 * 1 ^ 2)) ^ 2
    e0Lit ≠ kcGenEnergy₀ 1 1 1 5 (kcGenCoeffFive 1 1 0) := by
  intro e0Lit
  rw [kcGenEnergy₀_def, kcGenCoeffFive_zero]; dsimp only [e0Lit]; norm_num

/-- Erratum counterexample for `m = 5` Eq. `(B.6)`: at `κ = 1, L = 1, 𝒬 = 1`, the literal printed
`E₁` formula with `32 κ² (2L + 7)` and `32 κ² (2L - 1)` disagrees with `kcGenEnergy₁` (and
`extFiveEnergy₁`). -/
theorem extFiveEnergy₁_literal_ne :
    let e1Lit : ℝ :=
      36 * 1 *
          (((1 + 2) * 1 ^ 4 + 10 * 1 * (2 * 1 + 5) * 1 ^ 2 + 32 * 1 ^ 2 * (2 * 1 + 7)) /
            (1 ^ 4 + 40 * 1 * 1 ^ 2 + 264 * 1 ^ 2)) ^ 2 -
        1 ^ 2 *
          (((1 + 1) * 1 ^ 4 + 10 * 1 * (2 * 1 + 1) * 1 ^ 2 + 32 * 1 ^ 2 * (2 * 1 - 1)) /
            (1 ^ 4 + 40 * 1 * 1 ^ 2 + 264 * 1 ^ 2)) ^ 2
    e1Lit ≠ kcGenEnergy₁ 1 1 1 5 (kcGenCoeffFive 1 1 0) := by
  intro e1Lit
  rw [kcGenEnergy₁_def, kcGenCoeffFive_zero]; dsimp only [e1Lit]; norm_num

/-- Erratum counterexample for `m = 6` Eq. `(B.7)`: at `κ = 1, L = 1, 𝒬 = 1`, the literal printed
`E₀` formula with denominator `912 κ² 𝒬²` disagrees with `kcGenEnergy₀` (and `extSixEnergy₀`). -/
theorem extSixEnergy₀_literal_ne :
    let e0Lit : ℝ :=
      49 * 1 *
          (((1 + 1) * 1 ^ 6 + 5 * 1 * (7 * 1 + 4) * 1 ^ 4 + 1 ^ 2 * (259 * 1 - 71) * 1 ^ 2 +
              225 * 1 ^ 3 * (1 - 2)) /
            (1 ^ 6 + 65 * 1 * 1 ^ 4 + 912 * 1 ^ 2 * 1 ^ 2 + 1575 * 1 ^ 3)) ^ 2 -
        1 ^ 2 *
          (((1 + 2) * 1 ^ 6 + 5 * 1 * (7 * 1 + 17) * 1 ^ 4 + 1 ^ 2 * (259 * 1 + 848) * 1 ^ 2 +
              225 * 1 ^ 3 * (1 + 5)) /
            (1 ^ 6 + 65 * 1 * 1 ^ 4 + 912 * 1 ^ 2 * 1 ^ 2 + 1575 * 1 ^ 3)) ^ 2
    e0Lit ≠ kcGenEnergy₀ 1 1 1 6 (kcGenCoeffSix 1 1 0) := by
  intro e0Lit
  rw [kcGenEnergy₀_def, kcGenCoeffSix_zero]; dsimp only [e0Lit]; norm_num

/-- Erratum counterexample for `m = 6` Eq. `(B.7)`: at `κ = 1, L = 1, 𝒬 = 1`, the literal printed
`E₁` formula with denominator `912 κ² 𝒬²` disagrees with `kcGenEnergy₁` (and `extSixEnergy₁`). -/
theorem extSixEnergy₁_literal_ne :
    let e1Lit : ℝ :=
      49 * 1 *
          (((1 + 2) * 1 ^ 6 + 5 * 1 * (7 * 1 + 17) * 1 ^ 4 + 1 ^ 2 * (259 * 1 + 848) * 1 ^ 2 +
              225 * 1 ^ 3 * (1 + 5)) /
            (1 ^ 6 + 65 * 1 * 1 ^ 4 + 912 * 1 ^ 2 * 1 ^ 2 + 1575 * 1 ^ 3)) ^ 2 -
        1 ^ 2 *
          (((1 + 1) * 1 ^ 6 + 5 * 1 * (7 * 1 + 4) * 1 ^ 4 + 1 ^ 2 * (259 * 1 - 71) * 1 ^ 2 +
              225 * 1 ^ 3 * (1 - 2)) /
            (1 ^ 6 + 65 * 1 * 1 ^ 4 + 912 * 1 ^ 2 * 1 ^ 2 + 1575 * 1 ^ 3)) ^ 2
    e1Lit ≠ kcGenEnergy₁ 1 1 1 6 (kcGenCoeffSix 1 1 0) := by
  intro e1Lit
  rw [kcGenEnergy₁_def, kcGenCoeffSix_zero]; dsimp only [e1Lit]; norm_num

/-! ### 3. Section 4.2 Conjecture and Verification for `m = 2, 3, 4, 5, 6, 7` -/

/-- General rational ansatz coefficient `a_i` from the Section 4.2 Conjecture for odd index
`m = 2μ + 1`, parameterized by positive constants `b : ℕ → ℝ` (`b 1, …, b μ`) and
`c : ℕ → ℕ → ℝ` (`c k 1, …, c k (μ - k)`). -/
noncomputable def kcConjectureOddCoeff (μ : ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (κ 𝒬 : ℝ) (i : ℕ) :
    ℝ :=
  let denom : ℝ :=
    𝒬 ^ (2 * μ) + ∑ j ∈ Finset.Icc 1 μ, b j * κ ^ j * 𝒬 ^ (2 * μ - 2 * j)
  if i = 0 then
    (∏ j ∈ Finset.Icc 1 μ, (𝒬 ^ 2 + 4 * (j : ℝ) ^ 2 * κ)) / denom
  else if i % 2 = 0 then
    let k := i / 2
    if k ≤ μ then
      (((2 * μ + 1)! : ℝ) / ((2 * μ - 2 * k + 1)! : ℝ)) *
        (κ ^ k * 𝒬 * ∏ j ∈ Finset.Icc 1 (μ - k), (𝒬 ^ 2 + 4 * (j : ℝ) ^ 2 * κ)) / denom
    else 0
  else
    let k := (i - 1) / 2
    if k ≤ μ then
      (((2 * μ + 1)! : ℝ) / ((2 * μ - 2 * k)! : ℝ)) *
        (κ ^ k * (𝒬 ^ (2 * μ - 2 * k) +
          ∑ j ∈ Finset.Icc 1 (μ - k), c k j * κ ^ j * 𝒬 ^ (2 * μ - 2 * k - 2 * j))) / denom
    else 0

/-- Definitional unfolding of `kcConjectureOddCoeff`. -/
theorem kcConjectureOddCoeff_def (μ : ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (κ 𝒬 : ℝ) (i : ℕ) :
    kcConjectureOddCoeff μ b c κ 𝒬 i =
      let denom : ℝ :=
        𝒬 ^ (2 * μ) + ∑ j ∈ Finset.Icc 1 μ, b j * κ ^ j * 𝒬 ^ (2 * μ - 2 * j)
      if i = 0 then
        (∏ j ∈ Finset.Icc 1 μ, (𝒬 ^ 2 + 4 * (j : ℝ) ^ 2 * κ)) / denom
      else if i % 2 = 0 then
        let k := i / 2
        if k ≤ μ then
          (((2 * μ + 1)! : ℝ) / ((2 * μ - 2 * k + 1)! : ℝ)) *
            (κ ^ k * 𝒬 * ∏ j ∈ Finset.Icc 1 (μ - k), (𝒬 ^ 2 + 4 * (j : ℝ) ^ 2 * κ)) / denom
        else 0
      else
        let k := (i - 1) / 2
        if k ≤ μ then
          (((2 * μ + 1)! : ℝ) / ((2 * μ - 2 * k)! : ℝ)) *
            (κ ^ k * (𝒬 ^ (2 * μ - 2 * k) +
              ∑ j ∈ Finset.Icc 1 (μ - k), c k j * κ ^ j * 𝒬 ^ (2 * μ - 2 * k - 2 * j))) / denom
        else 0 := by rfl

/-- General rational ansatz coefficient `a_i` from the Section 4.2 Conjecture for even index
`m = 2μ` (with missing closing parentheses in `QES-KC-3.tex` lines 911 and 919 restored),
parameterized by positive constants `b : ℕ → ℝ` (`b 1, …, b μ`) and `c : ℕ → ℕ → ℝ`
(`c k 1, …, c k (μ - k - 1)`). -/
noncomputable def kcConjectureEvenCoeff (μ : ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (κ 𝒬 : ℝ) (i : ℕ) :
    ℝ :=
  let denom : ℝ :=
    𝒬 ^ (2 * μ) + ∑ j ∈ Finset.Icc 1 μ, b j * κ ^ j * 𝒬 ^ (2 * μ - 2 * j)
  if i = 0 then
    (∏ j ∈ Finset.Icc 1 μ, (𝒬 ^ 2 + (2 * (j : ℝ) - 1) ^ 2 * κ)) / denom
  else if i % 2 = 0 then
    let k := i / 2
    if k ≤ μ then
      (((2 * μ)! : ℝ) / ((2 * μ - 2 * k)! : ℝ)) *
        (κ ^ k * 𝒬 * ∏ j ∈ Finset.Icc 1 (μ - k), (𝒬 ^ 2 + (2 * (j : ℝ) - 1) ^ 2 * κ)) / denom
    else 0
  else
    let k := (i - 1) / 2
    if k < μ then
      (((2 * μ)! : ℝ) / ((2 * μ - 2 * k - 1)! : ℝ)) *
        (κ ^ k * 𝒬 ^ 2 * (𝒬 ^ (2 * μ - 2 * k - 2) +
          ∑ j ∈ Finset.Icc 1 (μ - k - 1),
            c k j * κ ^ j * 𝒬 ^ (2 * μ - 2 * k - 2 - 2 * j))) / denom
    else 0

/-- Definitional unfolding of `kcConjectureEvenCoeff`. -/
theorem kcConjectureEvenCoeff_def (μ : ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (κ 𝒬 : ℝ) (i : ℕ) :
    kcConjectureEvenCoeff μ b c κ 𝒬 i =
      let denom : ℝ :=
        𝒬 ^ (2 * μ) + ∑ j ∈ Finset.Icc 1 μ, b j * κ ^ j * 𝒬 ^ (2 * μ - 2 * j)
      if i = 0 then
        (∏ j ∈ Finset.Icc 1 μ, (𝒬 ^ 2 + (2 * (j : ℝ) - 1) ^ 2 * κ)) / denom
      else if i % 2 = 0 then
        let k := i / 2
        if k ≤ μ then
          (((2 * μ)! : ℝ) / ((2 * μ - 2 * k)! : ℝ)) *
            (κ ^ k * 𝒬 * ∏ j ∈ Finset.Icc 1 (μ - k), (𝒬 ^ 2 + (2 * (j : ℝ) - 1) ^ 2 * κ)) / denom
        else 0
      else
        let k := (i - 1) / 2
        if k < μ then
          (((2 * μ)! : ℝ) / ((2 * μ - 2 * k - 1)! : ℝ)) *
            (κ ^ k * 𝒬 ^ 2 * (𝒬 ^ (2 * μ - 2 * k - 2) +
              ∑ j ∈ Finset.Icc 1 (μ - k - 1),
                c k j * κ ^ j * 𝒬 ^ (2 * μ - 2 * k - 2 - 2 * j))) / denom
        else 0 := by rfl

/-- Pointwise formulation of Quesne's Section 4.2 Conjecture at index `m`: for odd `m = 2μ + 1`
(`1 ≤ μ`) or even `m = 2μ` (`1 ≤ μ`), there exist positive constants `b_j` (`1 ≤ j ≤ μ`) and
`c^{(k)}_j` such that `kcConjectureOddCoeff` or `kcConjectureEvenCoeff` solves
`IsKCGeneratingCoeffSystem κ 𝒬 m` for all `0 < κ` and `0 < 𝒬`. -/
def IsKCGeneratingConjectureAt (m : ℕ) : Prop :=
  if m % 2 = 1 then
    let μ := (m - 1) / 2
    ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
      (∀ k ∈ Finset.range (μ + 1), ∀ j ∈ Finset.Icc 1 (μ - k), 0 < c k j) ∧
      ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
        IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureOddCoeff μ b c κ 𝒬)
  else
    let μ := m / 2
    ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
      (∀ k ∈ Finset.range μ, ∀ j ∈ Finset.Icc 1 (μ - k - 1), 0 < c k j) ∧
      ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
        IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureEvenCoeff μ b c κ 𝒬)

/-- Definitional unfolding of `IsKCGeneratingConjectureAt`. -/
theorem isKCGeneratingConjectureAt_def (m : ℕ) :
    IsKCGeneratingConjectureAt m =
      if m % 2 = 1 then
        let μ := (m - 1) / 2
        ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
          (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
          (∀ k ∈ Finset.range (μ + 1), ∀ j ∈ Finset.Icc 1 (μ - k), 0 < c k j) ∧
          ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
            IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureOddCoeff μ b c κ 𝒬)
      else
        let μ := m / 2
        ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
          (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
          (∀ k ∈ Finset.range μ, ∀ j ∈ Finset.Icc 1 (μ - k - 1), 0 < c k j) ∧
          ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
            IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureEvenCoeff μ b c κ 𝒬) := by rfl

/-- Logical equivalence unfolding `IsKCGeneratingConjectureAt`. -/
@[simp] theorem isKCGeneratingConjectureAt_iff (m : ℕ) :
    IsKCGeneratingConjectureAt m ↔
      if m % 2 = 1 then
        let μ := (m - 1) / 2
        ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
          (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
          (∀ k ∈ Finset.range (μ + 1), ∀ j ∈ Finset.Icc 1 (μ - k), 0 < c k j) ∧
          ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
            IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureOddCoeff μ b c κ 𝒬)
      else
        let μ := m / 2
        ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
          (∀ j ∈ Finset.Icc 1 μ, 0 < b j) ∧
          (∀ k ∈ Finset.range μ, ∀ j ∈ Finset.Icc 1 (μ - k - 1), 0 < c k j) ∧
          ∀ κ 𝒬 : ℝ, 0 < κ → 0 < 𝒬 →
            IsKCGeneratingCoeffSystem κ 𝒬 m (kcConjectureEvenCoeff μ b c κ 𝒬) := Iff.rfl

/-- Section 4.2 Conjecture (Quesne 2023): for every `m ≥ 2`, `IsKCGeneratingConjectureAt m` holds
with positive rational-ansatz constants `b_j` and `c^{(k)}_j`. -/
def kcGeneratingSystemConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → IsKCGeneratingConjectureAt m

/-- Definitional unfolding of `kcGeneratingSystemConjecture`. -/
theorem kcGeneratingSystemConjecture_def :
    kcGeneratingSystemConjecture = (∀ m : ℕ, 2 ≤ m → IsKCGeneratingConjectureAt m) := by rfl

private lemma kcGeneratingCoeff_congr {κ 𝒬 : ℝ} {m : ℕ} (hm : 1 ≤ m) {a a' : ℕ → ℝ}
    (h : ∀ i, i ≤ m → a i = a' i) (ha' : IsKCGeneratingCoeffSystem κ 𝒬 m a') :
    IsKCGeneratingCoeffSystem κ 𝒬 m a := by
  rw [isKCGeneratingCoeffSystem_iff] at ha' ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h 0 (by omega), h 1 hm]; exact h1
  · rw [h 0 (by omega), h 1 hm, Finset.sum_congr rfl fun k hk ↦ ?_]
    · exact h2
    · have hk2 := (Finset.mem_Icc.mp hk).2
      exact h (2 * k) (by omega)
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    rw [h (2 * k) (by omega), h (2 * k + 1) (by omega), Finset.sum_congr rfl fun l hl ↦ ?_]
    · exact h3 k hk
    · have hl2 := (Finset.mem_Icc.mp hl).2
      exact h (2 * l) (by omega)
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    rw [h (2 * k - 1) (by omega), h (2 * k) (by omega), h (2 * k + 1) (by omega)]
    exact h4 k hk
  · intro hm2
    rw [h (m - 2) (by omega), h (m - 1) (by omega), h m le_rfl]
    exact h5 hm2

/-- Verification of the Section 4.2 Conjecture at `m = 2` (`b₁ = 3`). -/
theorem isKCGeneratingConjectureAt_two : IsKCGeneratingConjectureAt 2 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_right (by decide : ¬((2 : ℕ) % 2 = 1))]
  let b : ℕ → ℝ := fun j ↦ if j = 1 then 3 else 0
  let c : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj1 : j = 1 := by simp only [Finset.mem_Icc, show (2 : ℕ) / 2 = 1 by decide] at hj; omega
    subst hj1; norm_num [b]
  · intro k hk j hj
    have hk0 : k = 0 := by simp only [Finset.mem_range, show (2 : ℕ) / 2 = 1 by decide] at hk; omega
    subst hk0; simp at hj
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffTwo κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_two (by positivity))
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi012 with rfl | rfl | rfl
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffTwo_zero]
      simp [b]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffTwo_one]
      simp [b]
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffTwo_two]
      simp [b]; ring

/-- Verification of the Section 4.2 Conjecture at `m = 3` (`b₁ = 10`, `c⁽⁰⁾₁ = 2`). -/
theorem isKCGeneratingConjectureAt_three : IsKCGeneratingConjectureAt 3 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_left (by decide : (3 : ℕ) % 2 = 1)]
  let b : ℕ → ℝ := fun j ↦ if j = 1 then 10 else 0
  let c : ℕ → ℕ → ℝ := fun k j ↦ if k = 0 ∧ j = 1 then 2 else 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc, show (3 - 1 : ℕ) / 2 = 1 by decide] at hj; omega
    subst hj1; norm_num [b]
  · intro k hk j hj
    have hk0 : k = 0 := by
      simp only [Finset.mem_range, show (3 - 1 : ℕ) / 2 + 1 = 2 by decide] at hk
      simp only [Finset.mem_Icc, show (3 - 1 : ℕ) / 2 = 1 by decide] at hj; omega
    subst hk0
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc, show (3 - 1 : ℕ) / 2 = 1 by decide] at hj; omega
    subst hj1; norm_num [c]
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffThree κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_three (by positivity))
    have hi03 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi03 with rfl | rfl | rfl | rfl
    · rw [kcConjectureOddCoeff_def, kcGenCoeffThree_zero]
      simp [b]
    · rw [kcConjectureOddCoeff_def, kcGenCoeffThree_one]
      simp [b, c, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffThree_two]
      simp [b, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffThree_three]
      simp [b, show (3 : ℕ)! = 6 by decide]

/-- Verification of the Section 4.2 Conjecture at `m = 4` (`b₁ = 22, b₂ = 45`, `c⁽⁰⁾₁ = 7`). -/
theorem isKCGeneratingConjectureAt_four : IsKCGeneratingConjectureAt 4 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_right (by decide : ¬((4 : ℕ) % 2 = 1))]
  let b : ℕ → ℝ := fun j ↦ if j = 1 then 22 else if j = 2 then 45 else 0
  let c : ℕ → ℕ → ℝ := fun k j ↦ if k = 0 ∧ j = 1 then 7 else 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj12 : j = 1 ∨ j = 2 := by
      simp only [Finset.mem_Icc, show (4 : ℕ) / 2 = 2 by decide] at hj; omega
    rcases hj12 with rfl | rfl <;> norm_num [b]
  · intro k hk j hj
    have hk0 : k = 0 := by
      simp only [Finset.mem_range, show (4 : ℕ) / 2 = 2 by decide] at hk
      simp only [Finset.mem_Icc, show (4 : ℕ) / 2 = 2 by decide] at hj; omega
    subst hk0
    have hj1 : j = 1 := by
      simp only [Finset.mem_Icc, show (4 : ℕ) / 2 - 0 - 1 = 1 by decide] at hj; omega
    subst hj1; norm_num [c]
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffFour κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_four (by positivity))
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hi04 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi04 with rfl | rfl | rfl | rfl | rfl
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffFour_zero]
      simp [hIcc2, b]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffFour_one]
      simp [hIcc2, b, c, show (4 : ℕ)! = 24 by decide, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffFour_two]
      simp [hIcc2, b, show (4 : ℕ)! = 24 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffFour_three]
      simp [hIcc2, b, show (4 : ℕ)! = 24 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffFour_four]
      simp [hIcc2, b, show (4 : ℕ)! = 24 by decide]; ring

/-- Verification of the Section 4.2 Conjecture at `m = 5` (`b₁ = 40, b₂ = 264`,
`c⁽⁰⁾₁ = 16, c⁽⁰⁾₂ = 24, c⁽¹⁾₁ = 2`). -/
theorem isKCGeneratingConjectureAt_five : IsKCGeneratingConjectureAt 5 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_left (by decide : (5 : ℕ) % 2 = 1)]
  let b : ℕ → ℝ := fun j ↦ if j = 1 then 40 else if j = 2 then 264 else 0
  let c : ℕ → ℕ → ℝ := fun k j ↦
    if k = 0 then (if j = 1 then 16 else if j = 2 then 24 else 0)
    else if k = 1 ∧ j = 1 then 2 else 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj12 : j = 1 ∨ j = 2 := by
      simp only [Finset.mem_Icc, show (5 - 1 : ℕ) / 2 = 2 by decide] at hj; omega
    rcases hj12 with rfl | rfl <;> norm_num [b]
  · intro k hk j hj
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by
      simp only [Finset.mem_range, show (5 - 1 : ℕ) / 2 + 1 = 3 by decide] at hk; omega
    rcases hk012 with rfl | rfl | rfl
    · have hj12 : j = 1 ∨ j = 2 := by
        simp only [Finset.mem_Icc, show (5 - 1 : ℕ) / 2 - 0 = 2 by decide] at hj; omega
      rcases hj12 with rfl | rfl <;> norm_num [c]
    · have hj1 : j = 1 := by
        simp only [Finset.mem_Icc, show (5 - 1 : ℕ) / 2 - 1 = 1 by decide] at hj; omega
      subst hj1; norm_num [c]
    · simp at hj
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffFive κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_five (by positivity))
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hi05 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi05 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_zero]
      simp [hIcc2, b]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_one]
      simp [hIcc2, b, c, show (5 : ℕ)! = 120 by decide, show (4 : ℕ)! = 24 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_two]
      simp [hIcc2, b, show (5 : ℕ)! = 120 by decide, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_three]
      simp [hIcc2, b, c, show (5 : ℕ)! = 120 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_four]
      simp [hIcc2, b, show (5 : ℕ)! = 120 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffFive_five]
      simp [hIcc2, b, show (5 : ℕ)! = 120 by decide]; ring

/-- Verification of the Section 4.2 Conjecture at `m = 6` (`b₁ = 65, b₂ = 919, b₃ = 1575`,
`c⁽⁰⁾₁ = 30, c⁽⁰⁾₂ = 149, c⁽¹⁾₁ = 7`). -/
theorem isKCGeneratingConjectureAt_six : IsKCGeneratingConjectureAt 6 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_right (by decide : ¬((6 : ℕ) % 2 = 1))]
  let b : ℕ → ℝ := fun j ↦ if j = 1 then 65 else if j = 2 then 919 else if j = 3 then 1575 else 0
  let c : ℕ → ℕ → ℝ := fun k j ↦
    if k = 0 then (if j = 1 then 30 else if j = 2 then 149 else 0)
    else if k = 1 ∧ j = 1 then 7 else 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by
      simp only [Finset.mem_Icc, show (6 : ℕ) / 2 = 3 by decide] at hj; omega
    rcases hj123 with rfl | rfl | rfl <;> norm_num [b]
  · intro k hk j hj
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by
      simp only [Finset.mem_range, show (6 : ℕ) / 2 = 3 by decide] at hk; omega
    rcases hk012 with rfl | rfl | rfl
    · have hj12 : j = 1 ∨ j = 2 := by
        simp only [Finset.mem_Icc, show (6 : ℕ) / 2 - 0 - 1 = 2 by decide] at hj; omega
      rcases hj12 with rfl | rfl <;> norm_num [c]
    · have hj1 : j = 1 := by
        simp only [Finset.mem_Icc, show (6 : ℕ) / 2 - 1 - 1 = 1 by decide] at hj; omega
      subst hj1; norm_num [c]
    · simp at hj
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffSix κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_six (by positivity))
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hi06 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi06 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_zero]
      simp [hIcc3, b]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_one]
      simp [hIcc2, hIcc3, b, c, show (6 : ℕ)! = 720 by decide, show (5 : ℕ)! = 120 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_two]
      simp [hIcc2, hIcc3, b, show (6 : ℕ)! = 720 by decide, show (4 : ℕ)! = 24 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_three]
      simp [hIcc3, b, c, show (6 : ℕ)! = 720 by decide, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_four]
      simp [hIcc3, b, show (6 : ℕ)! = 720 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_five]
      simp [hIcc3, b, show (6 : ℕ)! = 720 by decide]; ring
    · rw [kcConjectureEvenCoeff_def, kcGenCoeffSix_six]
      simp [hIcc3, b, show (6 : ℕ)! = 720 by decide]; ring

/-- Verification of the Section 4.2 Conjecture at `m = 7` (`b₁ = 98, b₂ = 2464, b₃ = 13392`,
`c⁽⁰⁾₁ = 50, c⁽⁰⁾₂ = 544, c⁽⁰⁾₃ = 720`, `c⁽¹⁾₁ = 16, c⁽¹⁾₂ = 24`, `c⁽²⁾₁ = 2`). -/
theorem isKCGeneratingConjectureAt_seven : IsKCGeneratingConjectureAt 7 := by
  rw [isKCGeneratingConjectureAt_iff, ite_eq_left (by decide : (7 : ℕ) % 2 = 1)]
  let b : ℕ → ℝ := fun j ↦
    if j = 1 then 98 else if j = 2 then 2464 else if j = 3 then 13392 else 0
  let c : ℕ → ℕ → ℝ := fun k j ↦
    if k = 0 then (if j = 1 then 50 else if j = 2 then 544 else if j = 3 then 720 else 0)
    else if k = 1 then (if j = 1 then 16 else if j = 2 then 24 else 0)
    else if k = 2 ∧ j = 1 then 2 else 0
  refine ⟨b, c, ?_, ?_, fun κ 𝒬 hκ h𝒬 ↦ ?_⟩
  · intro j hj
    have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by
      simp only [Finset.mem_Icc, show (7 - 1 : ℕ) / 2 = 3 by decide] at hj; omega
    rcases hj123 with rfl | rfl | rfl <;> norm_num [b]
  · intro k hk j hj
    have hk0123 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      simp only [Finset.mem_range, show (7 - 1 : ℕ) / 2 + 1 = 4 by decide] at hk; omega
    rcases hk0123 with rfl | rfl | rfl | rfl
    · have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by
        simp only [Finset.mem_Icc, show (7 - 1 : ℕ) / 2 - 0 = 3 by decide] at hj; omega
      rcases hj123 with rfl | rfl | rfl <;> norm_num [c]
    · have hj12 : j = 1 ∨ j = 2 := by
        simp only [Finset.mem_Icc, show (7 - 1 : ℕ) / 2 - 1 = 2 by decide] at hj; omega
      rcases hj12 with rfl | rfl <;> norm_num [c]
    · have hj1 : j = 1 := by
        simp only [Finset.mem_Icc, show (7 - 1 : ℕ) / 2 - 2 = 1 by decide] at hj; omega
      subst hj1; norm_num [c]
    · simp at hj
  · refine kcGeneratingCoeff_congr (by decide) (a' := kcGenCoeffSeven κ 𝒬) (fun i hi ↦ ?_)
      (isKCGeneratingCoeffSystem_seven (by positivity))
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hi07 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_zero]
      simp [hIcc3, b]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_one]
      simp [hIcc3, b, c, show (7 : ℕ)! = 5040 by decide, show (6 : ℕ)! = 720 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_two]
      simp [hIcc2, hIcc3, b, show (7 : ℕ)! = 5040 by decide, show (5 : ℕ)! = 120 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_three]
      simp [hIcc2, hIcc3, b, c, show (7 : ℕ)! = 5040 by decide, show (4 : ℕ)! = 24 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_four]
      simp [hIcc3, b, show (7 : ℕ)! = 5040 by decide, show (3 : ℕ)! = 6 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_five]
      simp [hIcc3, b, c, show (7 : ℕ)! = 5040 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_six]
      simp [hIcc3, b, show (7 : ℕ)! = 5040 by decide]; ring
    · rw [kcConjectureOddCoeff_def, kcGenCoeffSeven_seven]
      simp [hIcc3, b, show (7 : ℕ)! = 5040 by decide]; ring

end Papers.arxiv_2206_01033
