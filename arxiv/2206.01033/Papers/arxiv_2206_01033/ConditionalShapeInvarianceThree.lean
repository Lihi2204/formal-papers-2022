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

public import Papers.arxiv_2206_01033.ConditionalShapeInvarianceTwo

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditionally Deformed Shape Invariance: Third QES Extension (`m = 3`)

Formalization under standard Lean axioms of the exact quasi-exactly solvable (QES) bound-state
pair, Section 4.1 generating-function bridge, and literal-formula errata counterexamples for the
third (`m = 3`) extension of the Kepler–Coulomb potential on the `d`-dimensional sphere from
C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*,
Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`), Appendix A and Section 4.1.

## Main declarations

* **Appendix A (`m = 3` QES hierarchy)**: `extThreeCoeff`, `extThreeCoeff_def`,
  `extThreeCoeff_six_pos`, `extThreeSuperpotential₁`, `extThreeSuperpotential₁_def`,
  `extThreeSuperpotential₂`, `extThreeSuperpotential₂_def`, `extThreeEnergy₀`,
  `extThreeEnergy₀_def`, `extThreeEnergy₁`, `extThreeEnergy₁_def`, `extThreeGroundState`,
  `extThreeGroundState_def`, `extThreePartnerGroundState`, `extThreePartnerGroundState_def`,
  `extThreeExcitedState`, `extThreeExcitedState_def`, `dsusyPartnerPot₁_extThreeSuperpotential₁`,
  `dsusyPartnerPot₂_extThreeSuperpotential₁`, `extThreeEnergy₁_sub_extThreeEnergy₀`,
  `extThreeEnergy₀_lt_extThreeEnergy₁`, `dsusyOpNeg_extThreeGroundState`,
  `dsusyOpNeg_extThreePartnerGroundState`,
  `extThreePartnerSuperpotential_add_mul_partnerGroundState`,
  `dsusyOpPos_extThreePartnerGroundState`, `deformedSchrodingerOp_extThreeGroundState`,
  `deformedSchrodingerOp_extThreeExcitedState`, `integrableOn_sq_extThreeGroundState`,
  `integrableOn_sq_extThreeExcitedState`, `exists_extThreeGroundState_ne_zero`,
  `exists_extThreeExcitedState_ne_zero`, `deformedSchrodingerOp_extThreeGroundState_literal_ne`,
  `deformedSchrodingerOp_extThreeExcitedState_literal_ne`.
* **Section 4.1 (`m = 3` generating-function bridge)**: `genSuperpotential₁_three_eq_extThree`,
  `genSuperpotential₂_three_eq_extThree`, `kcGenEnergy₀_three_eq_extThree`,
  `kcGenEnergy₁_three_eq_extThree`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Appendix A (`m = 3`),
  `(A.1)`–`(A.5)`.
- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.1 (`m = 3`),
  lines 808–814, 822, and 848–850.

## Formalization Notes

1. **Appendix A, Eq. `(A.5)` (`QES-KC-3.tex`, lines 1100 and 1104)**: both printed wavefunctions
   `\psi_0(r)` and `\psi_1(r)` omit the factor `\arcsin(\sqrt{\kappa} r)` inside the first
   exponential factor, leaving a constant factor instead of the primitive of the constant term of
   `W(r) / f(r)` and `W'(r) / f(r)`. Both literal printed formulas fail the deformed Schrödinger
   equation at `\kappa = 1, L = 1, \mathcal{Q} = 1, r = 1/2`
   (`deformedSchrodingerOp_extThreeGroundState_literal_ne` and
   `deformedSchrodingerOp_extThreeExcitedState_literal_ne`); `extThreeGroundState` and
   `extThreeExcitedState` restore `* Real.arcsin (√κ * r)`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Third Extension (`m = 3`): QES Bound-State Pair and Repaired Wavefunctions -/

/-- Closed-form rational potential coefficients `B₁, …, B₆` of the QES third extension (`m = 3`)
in terms of `(κ, L, 𝒬)`. -/
noncomputable def extThreeCoeff (κ L 𝒬 : ℝ) : ℕ → ℝ
  | 1 => 6 * 𝒬 * ((L + 1) * (L + 2) * 𝒬 ^ 4 + 4 * κ * (L ^ 2 + 3 * L + 1) * 𝒬 ^ 2 -
      4 * κ ^ 2 * (3 * L ^ 2 + 9 * L + 13)) / (𝒬 ^ 2 + 10 * κ) ^ 2
  | 2 => 3 * ((7 * L ^ 2 + 19 * L + 14) * 𝒬 ^ 4 + 4 * κ * (3 * L ^ 2 + 5 * L + 7) * 𝒬 ^ 2 -
      4 * κ ^ 2 * (13 * L ^ 2 + 29 * L - 17)) / (𝒬 ^ 2 + 10 * κ) ^ 2
  | 3 => 6 * κ * (2 * L + 3) * 𝒬 * (4 * (L + 1) * 𝒬 ^ 2 + 5 * κ * (2 * L - 1)) /
      (𝒬 ^ 2 + 10 * κ) ^ 2
  | 4 => 9 * κ * (2 * L + 3) * (4 * (L + 1) * 𝒬 ^ 2 + κ * (2 * L - 17)) / (𝒬 ^ 2 + 10 * κ) ^ 2
  | 5 => 18 * κ ^ 2 * (2 * L + 3) ^ 2 * 𝒬 / (𝒬 ^ 2 + 10 * κ) ^ 2
  | 6 => 9 * κ ^ 2 * (2 * L + 3) ^ 2 / (𝒬 ^ 2 + 10 * κ) ^ 2
  | _ => 0

/-- Definitional characterization of `extThreeCoeff`. -/
theorem extThreeCoeff_def (κ L 𝒬 : ℝ) (k : ℕ) :
    extThreeCoeff κ L 𝒬 k = match k with
      | 1 => 6 * 𝒬 * ((L + 1) * (L + 2) * 𝒬 ^ 4 + 4 * κ * (L ^ 2 + 3 * L + 1) * 𝒬 ^ 2 -
          4 * κ ^ 2 * (3 * L ^ 2 + 9 * L + 13)) / (𝒬 ^ 2 + 10 * κ) ^ 2
      | 2 => 3 * ((7 * L ^ 2 + 19 * L + 14) * 𝒬 ^ 4 + 4 * κ * (3 * L ^ 2 + 5 * L + 7) * 𝒬 ^ 2 -
          4 * κ ^ 2 * (13 * L ^ 2 + 29 * L - 17)) / (𝒬 ^ 2 + 10 * κ) ^ 2
      | 3 => 6 * κ * (2 * L + 3) * 𝒬 * (4 * (L + 1) * 𝒬 ^ 2 + 5 * κ * (2 * L - 1)) /
          (𝒬 ^ 2 + 10 * κ) ^ 2
      | 4 => 9 * κ * (2 * L + 3) * (4 * (L + 1) * 𝒬 ^ 2 + κ * (2 * L - 17)) /
          (𝒬 ^ 2 + 10 * κ) ^ 2
      | 5 => 18 * κ ^ 2 * (2 * L + 3) ^ 2 * 𝒬 / (𝒬 ^ 2 + 10 * κ) ^ 2
      | 6 => 9 * κ ^ 2 * (2 * L + 3) ^ 2 / (𝒬 ^ 2 + 10 * κ) ^ 2
      | _ => 0 := by rfl

@[simp] private lemma extThreeCoeff_one (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 1 = 6 * 𝒬 * ((L + 1) * (L + 2) * 𝒬 ^ 4 +
      4 * κ * (L ^ 2 + 3 * L + 1) * 𝒬 ^ 2 - 4 * κ ^ 2 * (3 * L ^ 2 + 9 * L + 13)) /
      (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl
@[simp] private lemma extThreeCoeff_two (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 2 = 3 * ((7 * L ^ 2 + 19 * L + 14) * 𝒬 ^ 4 +
      4 * κ * (3 * L ^ 2 + 5 * L + 7) * 𝒬 ^ 2 - 4 * κ ^ 2 * (13 * L ^ 2 + 29 * L - 17)) /
      (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl
@[simp] private lemma extThreeCoeff_three (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 3 = 6 * κ * (2 * L + 3) * 𝒬 *
      (4 * (L + 1) * 𝒬 ^ 2 + 5 * κ * (2 * L - 1)) / (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl
@[simp] private lemma extThreeCoeff_four (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 4 = 9 * κ * (2 * L + 3) * (4 * (L + 1) * 𝒬 ^ 2 + κ * (2 * L - 17)) /
      (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl
@[simp] private lemma extThreeCoeff_five (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 5 = 18 * κ ^ 2 * (2 * L + 3) ^ 2 * 𝒬 / (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl
@[simp] private lemma extThreeCoeff_six (κ L 𝒬 : ℝ) :
    extThreeCoeff κ L 𝒬 6 = 9 * κ ^ 2 * (2 * L + 3) ^ 2 / (𝒬 ^ 2 + 10 * κ) ^ 2 := rfl

/-- Strict positivity `0 < extThreeCoeff κ L 𝒬 6` of the leading confining coefficient for
`0 < κ` and `-3 / 2 < L`. -/
theorem extThreeCoeff_six_pos {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) :
    0 < extThreeCoeff κ L 𝒬 6 := by
  rw [extThreeCoeff_six]; have h2L3 : 0 < 2 * L + 3 := by linarith
  positivity

/-- First superpotential `W(r)` of the QES third extension (`m = 3`). -/
noncomputable def extThreeSuperpotential₁ (κ L 𝒬 r : ℝ) : ℝ :=
  -(L + 1) / r * sphereFactor κ r + 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ) +
    3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r +
    3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
    3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3

/-- Definitional expansion of `extThreeSuperpotential₁`. -/
theorem extThreeSuperpotential₁_def (κ L 𝒬 r : ℝ) :
    extThreeSuperpotential₁ κ L 𝒬 r =
      -(L + 1) / r * sphereFactor κ r +
        𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ) +
        3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r +
        3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
        3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3 := by rfl

/-- Partner superpotential `W'(r)` of the QES third extension (`m = 3`). -/
noncomputable def extThreeSuperpotential₂ (κ L 𝒬 r : ℝ) : ℝ :=
  -(L + 2) / r * sphereFactor κ r + 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ) +
    3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r +
    3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
    3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3

/-- Definitional expansion of `extThreeSuperpotential₂`. -/
theorem extThreeSuperpotential₂_def (κ L 𝒬 r : ℝ) :
    extThreeSuperpotential₂ κ L 𝒬 r =
      -(L + 2) / r * sphereFactor κ r +
        𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ) +
        3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r +
        3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
        3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3 := by rfl

/-- Ground-state energy `E₀` of the QES third extension (`m = 3`). -/
noncomputable def extThreeEnergy₀ (κ L 𝒬 : ℝ) : ℝ :=
  16 * κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
    𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2

/-- Definitional expansion of `extThreeEnergy₀`. -/
theorem extThreeEnergy₀_def (κ L 𝒬 : ℝ) :
    extThreeEnergy₀ κ L 𝒬 =
      16 * κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 := by rfl

/-- First-excited-state energy `E₁` of the QES third extension (`m = 3`). -/
noncomputable def extThreeEnergy₁ (κ L 𝒬 : ℝ) : ℝ :=
  16 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
    𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2

/-- Definitional expansion of `extThreeEnergy₁`. -/
theorem extThreeEnergy₁_def (κ L 𝒬 : ℝ) :
    extThreeEnergy₁ κ L 𝒬 =
      16 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 := by rfl

/-- Repaired unnormalized ground-state wavefunction `ψ₀(r)` of the QES third extension (`m = 3`),
with `* Real.arcsin (√κ * r)` restored in the first exponential term. -/
noncomputable def extThreeGroundState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 1) *
    sphereFactor κ r ^ (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) *
        Real.arcsin (√κ * r)) -
      3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
      3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2)

/-- Definitional expansion of `extThreeGroundState`. -/
theorem extThreeGroundState_def (κ L 𝒬 r : ℝ) :
    extThreeGroundState κ L 𝒬 r =
      r ^ (L + 1) * sphereFactor κ r ^
          (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) *
            Real.arcsin (√κ * r)) -
          3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
          3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2) := by rfl

/-- Repaired partner ground-state wavefunction `ψ'₀(r)` of the QES third extension (`m = 3`). -/
noncomputable def extThreePartnerGroundState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 2) * sphereFactor κ r ^
      (((6 * L + 11) * 𝒬 ^ 2 + 2 * κ * (6 * L + 19)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) *
        Real.arcsin (√κ * r)) -
      3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
      3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2)

/-- Definitional expansion of `extThreePartnerGroundState`. -/
theorem extThreePartnerGroundState_def (κ L 𝒬 r : ℝ) :
    extThreePartnerGroundState κ L 𝒬 r =
      r ^ (L + 2) * sphereFactor κ r ^
          (((6 * L + 11) * 𝒬 ^ 2 + 2 * κ * (6 * L + 19)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) *
            Real.arcsin (√κ * r)) -
          3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
          3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2) := by rfl

/-- Repaired unnormalized first-excited-state wavefunction `ψ₁(r)` of the QES third extension
(`m = 3`), with `* Real.arcsin (√κ * r)` restored in the first exponential term. -/
noncomputable def extThreeExcitedState (κ L 𝒬 r : ℝ) : ℝ :=
  r ^ (L + 1) *
    sphereFactor κ r ^ (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) *
        Real.arcsin (√κ * r)) -
      3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
      3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2) *
    (𝒬 * (1 - ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2) * r * sphereFactor κ r - 1 +
      ((5 * 𝒬 ^ 2 + 32 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2 -
      4 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ ^ 2 * r ^ 4)

/-- Definitional expansion of `extThreeExcitedState`. -/
theorem extThreeExcitedState_def (κ L 𝒬 r : ℝ) :
    extThreeExcitedState κ L 𝒬 r =
      r ^ (L + 1) * sphereFactor κ r ^
          (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
        Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) *
            Real.arcsin (√κ * r)) -
          3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
          3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2) *
        (𝒬 * (1 - ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2) * r * sphereFactor κ r - 1 +
          ((5 * 𝒬 ^ 2 + 32 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2 -
          4 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ ^ 2 * r ^ 4) := by rfl

private lemma extThreeSuperpotential₁_eq_gen (κ L 𝒬 : ℝ) :
    extThreeSuperpotential₁ κ L 𝒬 = fiveTermSuperpotential κ (-(L + 1))
      (𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
      (3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)) :=
  funext fun r ↦ by rw [extThreeSuperpotential₁_def, fiveTermSuperpotential_def]

private lemma extThreeSuperpotential₂_eq_gen (κ L 𝒬 : ℝ) :
    extThreeSuperpotential₂ κ L 𝒬 = fiveTermSuperpotential κ (-(L + 2))
      (𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
      (3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)) :=
  funext fun r ↦ by rw [extThreeSuperpotential₂_def, fiveTermSuperpotential_def]

private lemma extThreeGroundState_eq_gen {κ : ℝ} (hκ : 0 < κ) (L 𝒬 : ℝ) :
    extThreeGroundState κ L 𝒬 = fiveTermState κ (-(L + 1))
      (𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
      (3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)) :=
  funext fun r ↦ by
    rw [extThreeGroundState_def, fiveTermState_def]
    have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
    have hexp : 3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ) / κ - 1 / 2 =
        ((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ)) := by
      field_simp; ring
    have htau : 3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) / (2 * κ * sphereFactor κ r ^ 2) =
        3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2 := by
      rcases eq_or_ne (sphereFactor κ r) 0 with hf0 | hf0
      · simp [hf0]
      · field_simp
    rw [neg_neg, hexp, htau]; congr 2; ring

private lemma extThreePartnerGroundState_eq_gen {κ : ℝ} (hκ : 0 < κ) (L 𝒬 : ℝ) :
    extThreePartnerGroundState κ L 𝒬 = fiveTermState κ (-(L + 2))
      (𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ))
      (3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
      (3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)) :=
  funext fun r ↦ by
    rw [extThreePartnerGroundState_def, fiveTermState_def]
    have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
    have hexp : 3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ) / κ - 1 / 2 =
        ((6 * L + 11) * 𝒬 ^ 2 + 2 * κ * (6 * L + 19)) / (2 * (𝒬 ^ 2 + 10 * κ)) := by
      field_simp; ring
    have htau : 3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) / (2 * κ * sphereFactor κ r ^ 2) =
        3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2 := by
      rcases eq_or_ne (sphereFactor κ r) 0 with hf0 | hf0
      · simp [hf0]
      · field_simp
    rw [neg_neg, hexp, htau]; congr 2; ring

/-- Exact Riccati factorization `V₁ + E₀ = V` on `(0, 1 / √κ)` for the QES third extension
(`m = 3`). -/
theorem dsusyPartnerPot₁_extThreeSuperpotential₁ {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (extThreeSuperpotential₁ κ L 𝒬) r + extThreeEnergy₀ κ L 𝒬 =
      extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 3 (extThreeCoeff κ L 𝒬) r := by
  rw [extThreeSuperpotential₁_eq_gen, dsusyPartnerPot₁_fiveTermSuperpotential hκ hr,
    extThreeEnergy₀_def, extendedKCPotential_three]
  simp only [extThreeCoeff_one, extThreeCoeff_two, extThreeCoeff_three, extThreeCoeff_four,
    extThreeCoeff_five, extThreeCoeff_six]
  have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
  set η := 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)
  set ζ := 3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ)
  set σ := 3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ)
  set τ := 3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)
  have hc0 : -κ * (-(L + 1)) ^ 2 + 2 * -(L + 1) * ζ + η ^ 2 - ζ ^ 2 / κ +
      (16 * κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2) = 0 := by
    dsimp only [η, ζ]; field_simp; ring
  have hcQ : 2 * -(L + 1) * (η + σ) = -(2 * (L + 1) * (L + 2) * 𝒬) := by
    dsimp only [η, σ]; field_simp; ring
  have hc1 : 2 * (η * ζ + κ * -(L + 1) * σ) = κ * (6 * 𝒬 * ((L + 1) * (L + 2) * 𝒬 ^ 4 +
      4 * κ * (L ^ 2 + 3 * L + 1) * 𝒬 ^ 2 - 4 * κ ^ 2 * (3 * L ^ 2 + 9 * L + 13)) /
      (𝒬 ^ 2 + 10 * κ) ^ 2) := by dsimp only [η, ζ, σ]; field_simp; ring
  have hc2 : 2 * η * σ + ζ * (ζ - κ) / κ + 2 * -(L + 1) * τ - 2 * ζ * τ / κ + 2 * τ =
      κ * (3 * ((7 * L ^ 2 + 19 * L + 14) * 𝒬 ^ 4 + 4 * κ * (3 * L ^ 2 + 5 * L + 7) * 𝒬 ^ 2 -
        4 * κ ^ 2 * (13 * L ^ 2 + 29 * L - 17)) / (𝒬 ^ 2 + 10 * κ) ^ 2) := by
    dsimp only [η, ζ, σ, τ]; field_simp; ring
  have hc3 : 2 * σ * (ζ - κ) + 2 * η * τ = κ * (6 * κ * (2 * L + 3) * 𝒬 *
      (4 * (L + 1) * 𝒬 ^ 2 + 5 * κ * (2 * L - 1)) / (𝒬 ^ 2 + 10 * κ) ^ 2) := by
    dsimp only [η, ζ, σ, τ]; field_simp; ring
  have hc4 : σ ^ 2 + 2 * ζ * τ / κ - τ ^ 2 / κ - 3 * τ = κ * (9 * κ * (2 * L + 3) *
      (4 * (L + 1) * 𝒬 ^ 2 + κ * (2 * L - 17)) / (𝒬 ^ 2 + 10 * κ) ^ 2) := by
    dsimp only [ζ, σ, τ]; field_simp; ring
  have hc5 : 2 * σ * τ = κ * (18 * κ ^ 2 * (2 * L + 3) ^ 2 * 𝒬 / (𝒬 ^ 2 + 10 * κ) ^ 2) := by
    dsimp only [σ, τ]; field_simp; ring
  have hc6 : τ ^ 2 / κ = κ * (9 * κ ^ 2 * (2 * L + 3) ^ 2 / (𝒬 ^ 2 + 10 * κ) ^ 2) := by
    dsimp only [τ]; field_simp; ring
  rw [show -(L + 1) * (-(L + 1) + 1) = L * (L + 1) by ring, hcQ, hc1, hc2, hc3, hc4, hc5, hc6]
  linear_combination hc0

/-- Exact DSUSY partner compatibility `V₂ + E₀ = V'₁ + E₁` on `(0, 1 / √κ)` for `m = 3`. -/
theorem dsusyPartnerPot₂_extThreeSuperpotential₁ {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (extThreeSuperpotential₁ κ L 𝒬) r + extThreeEnergy₀ κ L 𝒬 =
      dsusyPartnerPot₁ (sphereFactor κ) (extThreeSuperpotential₂ κ L 𝒬) r +
        extThreeEnergy₁ κ L 𝒬 := by
  rw [extThreeSuperpotential₁_eq_gen, extThreeSuperpotential₂_eq_gen,
    dsusyPartnerPot₂_fiveTermSuperpotential hκ hr,
    dsusyPartnerPot₁_fiveTermSuperpotential hκ hr,
    extThreeEnergy₀_def, extThreeEnergy₁_def]
  have hκne := hκ.ne'; have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
  set η := 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)
  set ζ := 3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ)
  set η' := 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)
  set ζ' := 3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ)
  set σ := 3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ)
  set τ := 3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)
  have hc0 : -κ * (-(L + 1)) ^ 2 + 2 * -(L + 1) * ζ + η ^ 2 - ζ ^ 2 / κ +
      (16 * κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2) =
      -κ * (-(L + 2)) ^ 2 + 2 * -(L + 2) * ζ' + η' ^ 2 - ζ' ^ 2 / κ +
      (16 * κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) ^ 2 -
        𝒬 ^ 2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) ^ 2) := by
    dsimp only [η, ζ, η', ζ']; field_simp; ring
  have hcQ : 2 * -(L + 1) * (η + σ) = 2 * -(L + 2) * (η' + σ) := by
    dsimp only [η, η', σ]; field_simp; ring
  have hc1 : 2 * (η * ζ + κ * -(L + 1) * σ) = 2 * (η' * ζ' + κ * -(L + 2) * σ) := by
    dsimp only [η, ζ, η', ζ', σ]; field_simp; ring
  have hc2 : 2 * η * σ + ζ * (ζ + κ) / κ + 2 * -(L + 1) * τ - 2 * ζ * τ / κ - 2 * τ =
      2 * η' * σ + ζ' * (ζ' - κ) / κ + 2 * -(L + 2) * τ - 2 * ζ' * τ / κ + 2 * τ := by
    dsimp only [η, ζ, η', ζ', σ, τ]; field_simp; ring
  have hc3 : 2 * σ * (ζ + κ) + 2 * η * τ = 2 * σ * (ζ' - κ) + 2 * η' * τ := by
    dsimp only [η, ζ, η', ζ', σ, τ]; field_simp; ring
  have hc4 : σ ^ 2 + 2 * ζ * τ / κ - τ ^ 2 / κ + 3 * τ =
      σ ^ 2 + 2 * ζ' * τ / κ - τ ^ 2 / κ - 3 * τ := by
    dsimp only [ζ, ζ', σ, τ]; field_simp; ring
  rw [show -(L + 1) * (-(L + 1) - 1) = -(L + 2) * (-(L + 2) + 1) by ring,
    hcQ, hc1, hc2, hc3, hc4]
  linear_combination hc0

/-- Factored energy gap `E₁ - E₀ = (2 L + 3)(𝒬² + 4 κ)(𝒬² + 16 κ) / (𝒬² + 10 κ)` for `m = 3`. -/
theorem extThreeEnergy₁_sub_extThreeEnergy₀ {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    extThreeEnergy₁ κ L 𝒬 - extThreeEnergy₀ κ L 𝒬 =
      (2 * L + 3) * (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 2 + 10 * κ) := by
  rw [extThreeEnergy₁_def, extThreeEnergy₀_def]
  have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
  field_simp; ring

/-- Strict energy ordering `extThreeEnergy₀ κ L 𝒬 < extThreeEnergy₁ κ L 𝒬` for `0 < κ` and
`-3 / 2 < L`. -/
theorem extThreeEnergy₀_lt_extThreeEnergy₁ {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) :
    extThreeEnergy₀ κ L 𝒬 < extThreeEnergy₁ κ L 𝒬 := by
  have hsub := extThreeEnergy₁_sub_extThreeEnergy₀ (L := L) (𝒬 := 𝒬) hκ
  have h2L3 : 0 < 2 * L + 3 := by linarith
  have hpos : 0 < (2 * L + 3) * (𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 2 + 10 * κ) := by
    positivity
  linarith

/-- Annihilation `Â⁻_W ψ₀ = 0` on `(0, 1 / √κ)` for `extThreeGroundState`. -/
theorem dsusyOpNeg_extThreeGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extThreeSuperpotential₁ κ L 𝒬)
      (extThreeGroundState κ L 𝒬) r = 0 := by
  rw [extThreeSuperpotential₁_eq_gen, extThreeGroundState_eq_gen hκ]
  exact dsusyOpNeg_fiveTermState hκ hr

/-- Annihilation `Â⁻_{W'} ψ'₀ = 0` on `(0, 1 / √κ)` for `extThreePartnerGroundState`. -/
theorem dsusyOpNeg_extThreePartnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extThreeSuperpotential₂ κ L 𝒬)
      (extThreePartnerGroundState κ L 𝒬) r = 0 := by
  rw [extThreeSuperpotential₂_eq_gen, extThreePartnerGroundState_eq_gen hκ]
  exact dsusyOpNeg_fiveTermState hκ hr

/-- Pointwise algebraic identity `(W'(r) + W(r)) ψ'₀(r) = (2 L + 3) ψ₁(r)` on `(0, 1 / √κ)` for
`m = 3`. -/
theorem extThreePartnerSuperpotential_add_mul_partnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    (extThreeSuperpotential₂ κ L 𝒬 r + extThreeSuperpotential₁ κ L 𝒬 r) *
      extThreePartnerGroundState κ L 𝒬 r = (2 * L + 3) * extThreeExcitedState κ L 𝒬 r := by
  have hfpos := sphereFactor_pos hκ hr; have hdne : 𝒬 ^ 2 + 10 * κ ≠ 0 := by positivity
  have hr_split : r ^ (L + 2) = r ^ (L + 1) * r := by
    rw [show L + 2 = (L + 1) + 1 by ring, Real.rpow_add_one hr.1.ne']
  have hf_split :
      sphereFactor κ r ^
          (((6 * L + 11) * 𝒬 ^ 2 + 2 * κ * (6 * L + 19)) / (2 * (𝒬 ^ 2 + 10 * κ))) =
      sphereFactor κ r ^
          (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
        sphereFactor κ r ^ 3 := by
    rw [show ((6 * L + 11) * 𝒬 ^ 2 + 2 * κ * (6 * L + 19)) / (2 * (𝒬 ^ 2 + 10 * κ)) =
        ((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ)) + (3 : ℕ) by
          field_simp; ring,
      Real.rpow_add hfpos, Real.rpow_natCast]
  have hpoly : (extThreeSuperpotential₂ κ L 𝒬 r + extThreeSuperpotential₁ κ L 𝒬 r) *
      (r * sphereFactor κ r ^ 3) =
      (2 * L + 3) * (𝒬 * (1 - ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2) * r *
        sphereFactor κ r - 1 + ((5 * 𝒬 ^ 2 + 32 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2 -
          4 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ ^ 2 * r ^ 4) := by
    rw [extThreeSuperpotential₂_def, extThreeSuperpotential₁_def]
    have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
    have hf3 : sphereFactor κ r ^ 3 = (1 - κ * r ^ 2) * sphereFactor κ r := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hf2]
    have hf4 : sphereFactor κ r ^ 4 = (1 - κ * r ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hf2]
    have hrne := hr.1.ne'; have hfne := hfpos.ne'
    field_simp; ring_nf; rw [hf4, hf3, hf2]; ring
  rw [extThreePartnerGroundState_def, extThreeExcitedState_def, hr_split, hf_split]
  linear_combination r ^ (L + 1) *
    sphereFactor κ r ^ (((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ))) *
    Real.exp (-(𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) *
        Real.arcsin (√κ * r)) -
      3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r -
      3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)) / sphereFactor κ r ^ 2) * hpoly

/-- Intertwining action `Â⁺_W ψ'₀(r) = (2 L + 3) ψ₁(r)` on `(0, 1 / √κ)` for `m = 3`. -/
theorem dsusyOpPos_extThreePartnerGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpPos (sphereFactor κ) (extThreeSuperpotential₁ κ L 𝒬)
      (extThreePartnerGroundState κ L 𝒬) r = (2 * L + 3) * extThreeExcitedState κ L 𝒬 r := by
  rw [dsusyOpPos_eq_of_dsusyOpNeg_eq_zero (dsusyOpNeg_extThreePartnerGroundState hκ hr),
    extThreePartnerSuperpotential_add_mul_partnerGroundState hκ hr]

/-- Exact deformed Schrödinger ground-state eigenvalue equation on `(0, 1 / √κ)` for
`extThreeGroundState` with energy `extThreeEnergy₀`. -/
theorem deformedSchrodingerOp_extThreeGroundState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ)
      (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 3 (extThreeCoeff κ L 𝒬))
      (extThreeGroundState κ L 𝒬) r = extThreeEnergy₀ κ L 𝒬 * extThreeGroundState κ L 𝒬 r := by
  rw [extThreeGroundState_eq_gen hκ]
  refine deformedSchrodingerOp_fiveTermState hκ (fun s hs ↦ ?_) r hr
  rw [← extThreeSuperpotential₁_eq_gen, ← dsusyPartnerPot₁_extThreeSuperpotential₁ hκ hs]

/-- Exact deformed Schrödinger first-excited-state eigenvalue equation on `(0, 1 / √κ)` for
`extThreeExcitedState` with energy `extThreeEnergy₁` (`-3 / 2 < L`). -/
theorem deformedSchrodingerOp_extThreeExcitedState {κ L 𝒬 r : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ)
      (extendedKCPotential κ L (2 * (L + 1) * (L + 2) * 𝒬) 3 (extThreeCoeff κ L 𝒬))
      (extThreeExcitedState κ L 𝒬) r = extThreeEnergy₁ κ L 𝒬 * extThreeExcitedState κ L 𝒬 r := by
  have hc : 2 * L + 3 ≠ 0 := by linarith
  refine deformedSchrodingerOp_fiveTermExcited
    (ξ' := -(L + 2)) (η' := 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ))
    (ζ' := 3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ))
    (σ' := 3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
    (τ' := 3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ)) (c := 2 * L + 3) hκ hc
    (fun s hs ↦ by
      rw [← extThreeSuperpotential₁_eq_gen, ← dsusyPartnerPot₁_extThreeSuperpotential₁ hκ hs])
    (fun s hs ↦ by
      rw [← extThreeSuperpotential₂_eq_gen, ← extThreeSuperpotential₁_eq_gen,
        (dsusyPartnerPot₂_extThreeSuperpotential₁ hκ hs).symm])
    (fun s hs ↦ by
      rw [← extThreeSuperpotential₂_eq_gen, ← extThreeSuperpotential₁_eq_gen,
        ← extThreePartnerGroundState_eq_gen hκ,
        extThreePartnerSuperpotential_add_mul_partnerGroundState hκ hs]) r hr

/-- Square-integrability of `extThreeGroundState` in `L²(0, 1 / √κ)` for `0 < κ` and
`-3 / 2 < L`. -/
theorem integrableOn_sq_extThreeGroundState {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) :
    MeasureTheory.IntegrableOn (fun r ↦ (extThreeGroundState κ L 𝒬 r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have h2L3 : 0 < 2 * L + 3 := by linarith
  refine (integrableOn_sq_dampedExpTwo
    (γ := ((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ)))
    (a := 𝒬 / √κ * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)))
    (b := 3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
    (d := 3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)))
    hκ (by linarith : -(1 / 2 : ℝ) < L + 1) (by positivity)
    (continuous_const (y := (1 : ℝ)))).congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [extThreeGroundState_def, mul_one, neg_mul]

/-- Square-integrability of `extThreeExcitedState` in `L²(0, 1 / √κ)` for `0 < κ` and
`-3 / 2 < L`. -/
theorem integrableOn_sq_extThreeExcitedState {κ L 𝒬 : ℝ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) :
    MeasureTheory.IntegrableOn (fun r ↦ (extThreeExcitedState κ L 𝒬 r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have h2L3 : 0 < 2 * L + 3 := by linarith
  have hg : Continuous (fun r ↦
      𝒬 * (1 - ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2) * r * sphereFactor κ r - 1 +
        ((5 * 𝒬 ^ 2 + 32 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2 -
        4 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ ^ 2 * r ^ 4) :=
    ((((((continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_id.pow 2)))).mul continuous_id).mul (continuous_sphereFactor κ)).sub
      continuous_const).add (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul (continuous_id.pow 4)))
  refine (integrableOn_sq_dampedExpTwo
    (γ := ((6 * L + 5) * 𝒬 ^ 2 + 2 * κ * (6 * L - 11)) / (2 * (𝒬 ^ 2 + 10 * κ)))
    (a := 𝒬 / √κ * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)))
    (b := 3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ))
    (d := 3 * κ * (2 * L + 3) / (2 * (𝒬 ^ 2 + 10 * κ)))
    hκ (by linarith : -(1 / 2 : ℝ) < L + 1) (by positivity) hg).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [extThreeExcitedState_def, neg_mul]

/-- Non-vanishing of `extThreeGroundState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem exists_extThreeGroundState_ne_zero {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), extThreeGroundState κ L 𝒬 r ≠ 0 := by
  have hr : 1 / (2 * √κ) ∈ Set.Ioo 0 (1 / √κ) := by
    have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
    exact ⟨by positivity, by rw [show 1 / (2 * √κ) = (1 / √κ) / 2 by ring]; linarith⟩
  refine ⟨1 / (2 * √κ), hr, ?_⟩
  rw [extThreeGroundState_def]
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)) (Real.exp_pos _)).ne'

/-- Non-vanishing of `extThreeExcitedState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem exists_extThreeExcitedState_ne_zero {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), extThreeExcitedState κ L 𝒬 r ≠ 0 := by
  let P : ℝ → ℝ := fun r ↦
    𝒬 * (1 - ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2) * r * sphereFactor κ r - 1 +
      ((5 * 𝒬 ^ 2 + 32 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ * r ^ 2 -
      4 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) * κ ^ 2 * r ^ 4
  have hP_cont : Continuous P :=
    ((((((continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_id.pow 2)))).mul continuous_id).mul (continuous_sphereFactor κ)).sub
      continuous_const).add (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul (continuous_id.pow 4)))
  refine exists_mem_Ioo_mul_ne_zero hκ hP_cont (by simp [P]) fun r hr hPr ↦ ?_
  rw [extThreeExcitedState_def]
  exact mul_ne_zero (mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _)
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)) (Real.exp_pos _)).ne' hPr

private noncomputable def threeUnitPhase (ξ η ζ σ τ s : ℝ) : ℝ :=
  ξ * Real.log s - ζ * Real.log (sphereFactor 1 s) + η * Real.arcsin s +
    σ * (s / sphereFactor 1 s) + τ / 2 * (1 / sphereFactor 1 s ^ 2)

private lemma hasDerivAt_threeUnitPhase (ξ η ζ σ τ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (1 / √(1 : ℝ))) :
    HasDerivAt (threeUnitPhase ξ η ζ σ τ)
      (fiveTermSuperpotential 1 ξ η ζ σ τ s / sphereFactor 1 s) s := by
  have hκ1 : (0 : ℝ) < 1 := by norm_num
  have hfpos := sphereFactor_pos hκ1 hs
  have h1 := (Real.hasDerivAt_log hs.1.ne').const_mul ξ
  have h2 := ((hasDerivAt_sphereFactor hκ1 hs).log hfpos.ne').const_mul ζ
  have ha := hasDerivAt_arcsin_sqrt_mul hκ1 hs
  rw [Real.sqrt_one, show (fun t : ℝ ↦ Real.arcsin (1 * t)) = Real.arcsin from
    funext fun t ↦ by rw [one_mul]] at ha
  have h3 := ha.const_mul η
  have h4 := (hasDerivAt_div_sphereFactor hκ1 hs).const_mul σ
  have h5 := (hasDerivAt_inv_pow_sphereFactor hκ1 hs 2).const_mul (τ / 2)
  refine ((((h1.fun_sub h2).fun_add h3).fun_add h4).fun_add h5).congr_deriv ?_
  rw [fiveTermSuperpotential_def]
  have hfne := hfpos.ne'; have hsne := hs.1.ne'; field_simp; ring

private lemma exp_neg_threeUnitPhase_eq (ξ η ζ σ τ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (1 / √(1 : ℝ))) :
    1 * sphereFactor 1 s ^ (-(1 / 2 : ℝ)) * Real.exp (-threeUnitPhase ξ η ζ σ τ s) =
      fiveTermState 1 ξ η ζ σ τ s := by
  have hfpos := sphereFactor_pos (by norm_num) hs
  rw [fiveTermState_def]; dsimp only [threeUnitPhase]
  simp only [Real.sqrt_one, div_one, one_mul, mul_one]
  rw [show -(ξ * Real.log s - ζ * Real.log (sphereFactor 1 s) + η * Real.arcsin s +
        σ * (s / sphereFactor 1 s) + τ / 2 * (1 / sphereFactor 1 s ^ 2)) =
      Real.log s * (-ξ) + Real.log (sphereFactor 1 s) * ζ +
      (-η * Real.arcsin s - σ * s / sphereFactor 1 s -
        τ / (2 * sphereFactor 1 s ^ 2)) by ring,
    Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hs.1, ← Real.rpow_def_of_pos hfpos,
    show sphereFactor 1 s ^ (-(1 / 2 : ℝ)) *
      (s ^ (-ξ) * sphereFactor 1 s ^ ζ *
        Real.exp (-η * Real.arcsin s - σ * s / sphereFactor 1 s -
          τ / (2 * sphereFactor 1 s ^ 2))) =
      s ^ (-ξ) * (sphereFactor 1 s ^ ζ * sphereFactor 1 s ^ (-(1 / 2 : ℝ))) *
        Real.exp (-η * Real.arcsin s - σ * s / sphereFactor 1 s -
          τ / (2 * sphereFactor 1 s ^ 2)) by ring,
    ← Real.rpow_add hfpos, show ζ + -(1 / 2 : ℝ) = ζ - 1 / 2 by ring]

private lemma contDiffOn_arcsin_unit :
    ContDiffOn ℝ 2 Real.arcsin (Set.Ioo 0 (1 / √(1 : ℝ))) := by
  have hκ1 : (0 : ℝ) < 1 := by norm_num
  have hd : ContDiffOn ℝ 1 (deriv Real.arcsin) (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    refine ((contDiffOn_const (c := (1 : ℝ))).div (contDiffOn_sphereFactor hκ1)
      fun _ hs ↦ sphereFactor_ne_zero hκ1 hs).congr fun s hs ↦ ?_
    have ha := hasDerivAt_arcsin_sqrt_mul hκ1 hs
    rw [Real.sqrt_one, show (fun t : ℝ ↦ Real.arcsin (1 * t)) = Real.arcsin from
      funext fun t ↦ by rw [one_mul]] at ha
    exact ha.deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦ ?_, by simp, hd⟩
  have ha := hasDerivAt_arcsin_sqrt_mul hκ1 hs
  rw [Real.sqrt_one, show (fun t : ℝ ↦ Real.arcsin (1 * t)) = Real.arcsin from
    funext fun t ↦ by rw [one_mul]] at ha
  exact ha.differentiableAt.differentiableWithinAt

private lemma dsusyOpNeg_mul_exp_arcsin {W φ : ℝ → ℝ} {c s : ℝ}
    (hs : s ∈ Set.Ioo 0 (1 / √(1 : ℝ))) (hφ : DifferentiableAt ℝ φ s) :
    dsusyOpNeg (sphereFactor 1) W (fun t ↦ φ t * Real.exp (c * Real.arcsin t)) s =
      Real.exp (c * Real.arcsin s) * (dsusyOpNeg (sphereFactor 1) W φ s + c * φ s) := by
  have hκ1 : (0 : ℝ) < 1 := by norm_num
  have hfpos := sphereFactor_pos hκ1 hs
  have hu_diff : DifferentiableAt ℝ (fun t ↦ √(sphereFactor 1 t) * φ t) s :=
    ((differentiableAt_sphereFactor hκ1 hs).sqrt hfpos.ne').mul hφ
  have ha := hasDerivAt_arcsin_sqrt_mul hκ1 hs
  rw [Real.sqrt_one, show (fun t : ℝ ↦ Real.arcsin (1 * t)) = Real.arcsin from
    funext fun t ↦ by rw [one_mul]] at ha
  have hdexp := (ha.const_mul c).exp
  rw [dsusyOpNeg_def, dsusyOpNeg_def,
    show (fun t ↦ √(sphereFactor 1 t) * (φ t * Real.exp (c * Real.arcsin t))) =
      fun t ↦ (√(sphereFactor 1 t) * φ t) * Real.exp (c * Real.arcsin t) from
      funext fun _ ↦ by ring,
    (hu_diff.hasDerivAt.fun_mul hdexp).deriv]
  have hsqf := Real.mul_self_sqrt hfpos.le
  have hfne := hfpos.ne'
  calc
    √(sphereFactor 1 s) *
        (deriv (fun t ↦ √(sphereFactor 1 t) * φ t) s * Real.exp (c * Real.arcsin s) +
          √(sphereFactor 1 s) * φ s *
            (Real.exp (c * Real.arcsin s) * (c * (1 / sphereFactor 1 s)))) +
        W s * (φ s * Real.exp (c * Real.arcsin s))
      = Real.exp (c * Real.arcsin s) *
          (√(sphereFactor 1 s) * deriv (fun t ↦ √(sphereFactor 1 t) * φ t) s + W s * φ s) +
          (√(sphereFactor 1 s) * √(sphereFactor 1 s)) / sphereFactor 1 s * c *
            (φ s * Real.exp (c * Real.arcsin s)) := by field_simp; ring
    _ = Real.exp (c * Real.arcsin s) *
          (√(sphereFactor 1 s) * deriv (fun t ↦ √(sphereFactor 1 t) * φ t) s +
            W s * φ s + c * φ s) := by
      rw [hsqf, div_self hfne, one_mul]; ring

private lemma dsusyOpPos_mul_exp_arcsin {W φ : ℝ → ℝ} {c s : ℝ}
    (hs : s ∈ Set.Ioo 0 (1 / √(1 : ℝ))) (hφ : DifferentiableAt ℝ φ s) :
    dsusyOpPos (sphereFactor 1) W (fun t ↦ φ t * Real.exp (c * Real.arcsin t)) s =
      Real.exp (c * Real.arcsin s) * (dsusyOpPos (sphereFactor 1) W φ s - c * φ s) := by
  have hsum1 := dsusyOpPos_add_dsusyOpNeg (sphereFactor 1) W W
    (fun t ↦ φ t * Real.exp (c * Real.arcsin t)) s
  have hsum2 := dsusyOpPos_add_dsusyOpNeg (sphereFactor 1) W W φ s
  have hneg := dsusyOpNeg_mul_exp_arcsin (W := W) (c := c) hs hφ
  linear_combination hsum1 - hneg - Real.exp (c * Real.arcsin s) * hsum2

private lemma dsusyOpPos_add_right {f W φ₁ φ₂ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : DifferentiableAt ℝ f r)
    (hφ₁ : DifferentiableAt ℝ φ₁ r) (hφ₂ : DifferentiableAt ℝ φ₂ r) :
    dsusyOpPos f W (fun s ↦ φ₁ s + φ₂ s) r = dsusyOpPos f W φ₁ r + dsusyOpPos f W φ₂ r := by
  have hsq := (hf.hasDerivAt.sqrt hf_pos.ne').differentiableAt
  have hd : deriv (fun t ↦ √(f t) * (φ₁ t + φ₂ t)) r =
      deriv (fun t ↦ √(f t) * φ₁ t) r + deriv (fun t ↦ √(f t) * φ₂ t) r := by
    rw [show (fun t ↦ √(f t) * (φ₁ t + φ₂ t)) = fun t ↦ √(f t) * φ₁ t + √(f t) * φ₂ t from
      funext fun _ ↦ mul_add _ _ _]
    exact (((hsq.mul hφ₁).hasDerivAt).fun_add ((hsq.mul hφ₂).hasDerivAt)).deriv
  rw [dsusyOpPos_def, dsusyOpPos_def, dsusyOpPos_def, hd]; ring

/-- Genuine-carrier counterexample showing that the literal printed ground-state wavefunction for
`m = 3` (which omits `* Real.arcsin (√κ * r)` inside the first exponential factor) fails the
deformed Schrödinger eigenvalue equation at `κ = 1, L = 1, 𝒬 = 1` (`Q = 12`) and
`r = 1 / 2 ∈ (0, 1 / √1)`. -/
theorem deformedSchrodingerOp_extThreeGroundState_literal_ne :
    let ψlit : ℝ → ℝ := fun s ↦
      s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
          (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
        Real.exp (-(1 / √(1 : ℝ) * (((1 + 2) * 1 ^ 2 + 1 * (4 * 1 + 11)) / (1 ^ 2 + 10 * 1)))) *
        Real.exp (-(3 * 1 * (2 * 1 + 3) * 1 / (1 ^ 2 + 10 * 1) * s / sphereFactor 1 s) -
          3 * 1 * (2 * 1 + 3) / (2 * (1 ^ 2 + 10 * 1)) / sphereFactor 1 s ^ 2)
    (1 / 2 : ℝ) ∈ Set.Ioo 0 (1 / √(1 : ℝ)) ∧
      deformedSchrodingerOp (sphereFactor 1)
        (extendedKCPotential 1 1 12 3 (extThreeCoeff 1 1 1)) ψlit (1 / 2) ≠
        extThreeEnergy₀ 1 1 1 * ψlit (1 / 2) := by
  intro ψlit
  have hκ1 : (0 : ℝ) < 1 := by norm_num
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo 0 (1 / √(1 : ℝ)) := by
    rw [Real.sqrt_one]; constructor <;> norm_num
  refine ⟨hr, ?_⟩
  let c₀ : ℝ := 18 / 11
  let W : ℝ → ℝ := extThreeSuperpotential₁ 1 1 1
  let E₀ : ℝ := extThreeEnergy₀ 1 1 1
  let ψrep : ℝ → ℝ := extThreeGroundState 1 1 1
  let ψtilde : ℝ → ℝ := fun s ↦ ψrep s * Real.exp (c₀ * Real.arcsin s)
  have hψlit_eq : ψlit = fun s ↦ Real.exp (-c₀) * ψtilde s := funext fun s ↦ by
    dsimp only [ψlit, ψtilde, ψrep, c₀]
    rw [extThreeGroundState_def, Real.sqrt_one]
    have hcoeff : ((1 + 2) * (1 : ℝ) ^ 2 + 1 * (4 * 1 + 11)) / (1 ^ 2 + 10 * 1) = 18 / 11 := by
      norm_num
    have hcoeff2 : (3 * (1 : ℝ) * (2 * 1 + 3) * 1 / (1 ^ 2 + 10 * 1)) = 15 / 11 := by norm_num
    have hcoeff3 : (3 * (1 : ℝ) * (2 * 1 + 3) / (2 * (1 ^ 2 + 10 * 1))) = 15 / 22 := by norm_num
    have hexp :
        Real.exp (-(18 / 11 : ℝ)) *
          (Real.exp (-(1 / 1 * (18 / 11 : ℝ) * Real.arcsin (1 * s)) -
              (15 / 11 : ℝ) * s / sphereFactor 1 s -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
            Real.exp ((18 / 11 : ℝ) * Real.arcsin s)) =
        Real.exp (-(1 / 1 * (18 / 11 : ℝ))) *
          Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
            (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) := by
      simp only [one_mul, div_one]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hcoeff, hcoeff2, hcoeff3]
    calc
      s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          Real.exp (-(1 / 1 * (18 / 11 : ℝ))) *
          Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
            (15 / 22 : ℝ) / sphereFactor 1 s ^ 2)
        = s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          (Real.exp (-(1 / 1 * (18 / 11 : ℝ))) *
            Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2)) := by ring
      _ = s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          (Real.exp (-(18 / 11 : ℝ)) *
            (Real.exp (-(1 / 1 * (18 / 11 : ℝ) * Real.arcsin (1 * s)) -
                (15 / 11 : ℝ) * s / sphereFactor 1 s -
                (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
              Real.exp ((18 / 11 : ℝ) * Real.arcsin s))) := by rw [← hexp]
      _ = Real.exp (-(18 / 11 : ℝ)) *
          (s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
              (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
            Real.exp (-(1 / 1 * (18 / 11 : ℝ) * Real.arcsin (1 * s)) -
              (15 / 11 : ℝ) * s / sphereFactor 1 s -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
            Real.exp ((18 / 11 : ℝ) * Real.arcsin s)) := by ring
  have hψrep_cd : ContDiffOn ℝ 2 ψrep (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    have hcd := contDiffOn_exp_groundState isOpen_Ioo (fun _ hs ↦ sphereFactor_pos hκ1 hs)
      (contDiffOn_sphereFactor hκ1)
      (contDiffOn_fiveTermSuperpotential hκ1 (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11))
      (fun _ hs ↦ hasDerivAt_threeUnitPhase (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11) hs) 1
    refine hcd.congr fun s hs ↦ ?_
    have heq := extThreeGroundState_eq_gen hκ1 1 1
    have hgen := exp_neg_threeUnitPhase_eq (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11) hs
    dsimp only [ψrep]; rw [heq]
    norm_num at hgen ⊢; exact hgen.symm
  have hneg_tilde : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
      dsusyOpNeg (sphereFactor 1) W ψtilde s = c₀ * ψtilde s := fun s hs ↦ by
    have hψ_diff := (hψrep_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hann : dsusyOpNeg (sphereFactor 1) W ψrep s = 0 :=
      dsusyOpNeg_extThreeGroundState (L := 1) (𝒬 := 1) hκ1 hs
    dsimp only [ψtilde]
    rw [dsusyOpNeg_mul_exp_arcsin hs hψ_diff, hann, zero_add]; ring
  have htilde_cd : ContDiffAt ℝ 2 ψtilde (1 / 2) := by
    have harcsin : ContDiffAt ℝ 2 (fun s : ℝ ↦ c₀ * Real.arcsin s) (1 / 2) :=
      contDiffAt_const.mul (contDiffOn_arcsin_unit.contDiffAt (isOpen_Ioo.mem_nhds hr))
    exact (hψrep_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).mul harcsin.exp
  have hW_diff : DifferentiableAt ℝ W (1 / 2) := by
    have hcd := contDiffOn_fiveTermSuperpotential hκ1 (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11)
    have hWeq : W = fiveTermSuperpotential 1 (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11) := by
      dsimp only [W]; rw [extThreeSuperpotential₁_eq_gen]; norm_num
    rw [hWeq]
    exact (hcd.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero
  have hH_tilde : dsusyHamiltonian₁ (sphereFactor 1) W E₀ ψtilde (1 / 2) - E₀ * ψtilde (1 / 2) =
      c₀ * (2 * W (1 / 2) - c₀) * ψtilde (1 / 2) := by
    have hfact := dsusyOpPos_dsusyOpNeg_add_eq (sphereFactor_pos hκ1 hr)
      (contDiffAt_sphereFactor hκ1 hr) hW_diff htilde_cd E₀
    rw [← hfact, dsusyOpPos_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hneg_tilde),
      dsusyOpPos_const_mul]
    have hsum := dsusyOpPos_add_dsusyOpNeg (sphereFactor 1) W W ψtilde (1 / 2)
    rw [hneg_tilde (1 / 2) hr] at hsum
    linear_combination c₀ * hsum
  have hV_eq : extendedKCPotential 1 1 12 3 (extThreeCoeff 1 1 1) (1 / 2) =
      dsusyPartnerPot₁ (sphereFactor 1) W (1 / 2) + E₀ := by
    have hric := dsusyPartnerPot₁_extThreeSuperpotential₁ (L := 1) (𝒬 := 1) hκ1 hr
    rw [show (2 : ℝ) * (1 + 1) * (1 + 2) * 1 = 12 by norm_num] at hric
    exact hric.symm
  rw [deformedSchrodingerOp_congr (V₂ := fun t ↦ dsusyPartnerPot₁ (sphereFactor 1) W t + E₀)
      Filter.EventuallyEq.rfl hV_eq Filter.EventuallyEq.rfl,
    ← dsusyHamiltonian₁_def, hψlit_eq, dsusyHamiltonian₁_const_mul]
  intro heq
  have hdiff0 : Real.exp (-c₀) * (dsusyHamiltonian₁ (sphereFactor 1) W E₀ ψtilde (1 / 2) -
      E₀ * ψtilde (1 / 2)) = 0 := by linear_combination heq
  rw [hH_tilde] at hdiff0
  have h2W_ne : 2 * W (1 / 2) - c₀ ≠ 0 := fun h0 ↦ by
    have hfpos := sphereFactor_pos hκ1 hr
    have hf2 : sphereFactor 1 (1 / 2) ^ 2 = 3 / 4 := by
      rw [sq_sphereFactor_of_mem_Ioo hκ1 hr]; norm_num
    have hf3 : sphereFactor 1 (1 / 2) ^ 3 = 3 / 4 * sphereFactor 1 (1 / 2) := by
      rw [pow_succ, hf2]
    have hf4 : sphereFactor 1 (1 / 2) ^ 4 = 9 / 16 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hf2]; norm_num
    have hmul : (2 * W (1 / 2) - c₀) * sphereFactor 1 (1 / 2) ^ 3 = 0 := by rw [h0, zero_mul]
    dsimp only [W, c₀] at hmul
    rw [extThreeSuperpotential₁_def] at hmul
    have hfne := hfpos.ne'
    have hlin_f : 957 / 2 * sphereFactor 1 (1 / 2) - 330 = 0 := by
      field_simp at hmul
      ring_nf at hmul
      rw [hf4, hf3, hf2] at hmul
      linarith
    have hf_val : sphereFactor 1 (1 / 2) = 20 / 29 := by linarith
    rw [hf_val] at hf2; norm_num at hf2
  have htilde_ne : ψtilde (1 / 2) ≠ 0 := by
    dsimp only [ψtilde, ψrep]; rw [extThreeGroundState_def]
    exact mul_ne_zero (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ1 hr) _)) (Real.exp_pos _)).ne'
      (Real.exp_pos _).ne'
  have hc₀_ne : c₀ ≠ 0 := by simp [c₀]
  exact mul_ne_zero (Real.exp_pos _).ne'
    (mul_ne_zero (mul_ne_zero hc₀_ne h2W_ne) htilde_ne) hdiff0

/-- Genuine-carrier counterexample showing that the literal printed first-excited-state
wavefunction for `m = 3` (which omits `* Real.arcsin (√κ * r)` inside the first exponential factor)
fails the deformed Schrödinger eigenvalue equation at `κ = 1, L = 1, 𝒬 = 1` (`Q = 12`) and
`r = 1 / 2 ∈ (0, 1 / √1)`. -/
theorem deformedSchrodingerOp_extThreeExcitedState_literal_ne :
    let ψlit : ℝ → ℝ := fun s ↦
      s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
          (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
        Real.exp (-(1 / √(1 : ℝ) * (((1 + 1) * 1 ^ 2 + 1 * (4 * 1 + 1)) / (1 ^ 2 + 10 * 1)))) *
        Real.exp (-(3 * 1 * (2 * 1 + 3) * 1 / (1 ^ 2 + 10 * 1) * s / sphereFactor 1 s) -
          3 * 1 * (2 * 1 + 3) / (2 * (1 ^ 2 + 10 * 1)) / sphereFactor 1 s ^ 2) *
        (1 * (1 - ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2) * s * sphereFactor 1 s - 1 +
          ((5 * 1 ^ 2 + 32 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2 -
          4 * ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 ^ 2 * s ^ 4)
    (1 / 2 : ℝ) ∈ Set.Ioo 0 (1 / √(1 : ℝ)) ∧
      deformedSchrodingerOp (sphereFactor 1)
        (extendedKCPotential 1 1 12 3 (extThreeCoeff 1 1 1)) ψlit (1 / 2) ≠
        extThreeEnergy₁ 1 1 1 * ψlit (1 / 2) := by
  intro ψlit
  have hκ1 : (0 : ℝ) < 1 := by norm_num
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo 0 (1 / √(1 : ℝ)) := by
    rw [Real.sqrt_one]; constructor <;> norm_num
  refine ⟨hr, ?_⟩
  let c' : ℝ := 7 / 11
  let W : ℝ → ℝ := extThreeSuperpotential₁ 1 1 1
  let W' : ℝ → ℝ := extThreeSuperpotential₂ 1 1 1
  let E₀ : ℝ := extThreeEnergy₀ 1 1 1
  let E₁ : ℝ := extThreeEnergy₁ 1 1 1
  let ψ'₀ : ℝ → ℝ := extThreePartnerGroundState 1 1 1
  let ψ₁ : ℝ → ℝ := extThreeExcitedState 1 1 1
  let ψtilde : ℝ → ℝ := fun s ↦ ψ₁ s * Real.exp (c' * Real.arcsin s)
  have hψlit_eq : ψlit = fun s ↦ Real.exp (-c') * ψtilde s := funext fun s ↦ by
    dsimp only [ψlit, ψtilde, ψ₁, c']
    rw [extThreeExcitedState_def, Real.sqrt_one]
    have hcoeff : ((1 + 1) * (1 : ℝ) ^ 2 + 1 * (4 * 1 + 1)) / (1 ^ 2 + 10 * 1) = 7 / 11 := by
      norm_num
    have hcoeff2 : (3 * (1 : ℝ) * (2 * 1 + 3) * 1 / (1 ^ 2 + 10 * 1)) = 15 / 11 := by norm_num
    have hcoeff3 : (3 * (1 : ℝ) * (2 * 1 + 3) / (2 * (1 ^ 2 + 10 * 1))) = 15 / 22 := by norm_num
    have hexp :
        Real.exp (-(7 / 11 : ℝ)) *
          (Real.exp (-(1 / 1 * (7 / 11 : ℝ) * Real.arcsin (1 * s)) -
              (15 / 11 : ℝ) * s / sphereFactor 1 s -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
            Real.exp ((7 / 11 : ℝ) * Real.arcsin s)) =
        Real.exp (-(1 / 1 * (7 / 11 : ℝ))) *
          Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
            (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) := by
      simp only [one_mul, div_one]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hcoeff, hcoeff2, hcoeff3]
    calc
      s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          Real.exp (-(1 / 1 * (7 / 11 : ℝ))) *
          Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
            (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
          (1 * (1 - ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2) * s * sphereFactor 1 s -
            1 + ((5 * 1 ^ 2 + 32 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2 -
            4 * ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 ^ 2 * s ^ 4)
        = s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          (Real.exp (-(1 / 1 * (7 / 11 : ℝ))) *
            Real.exp (-((15 / 11 : ℝ) * s / sphereFactor 1 s) -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2)) *
          (1 * (1 - ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2) * s * sphereFactor 1 s -
            1 + ((5 * 1 ^ 2 + 32 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2 -
            4 * ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 ^ 2 * s ^ 4) := by ring
      _ = s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
            (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
          (Real.exp (-(7 / 11 : ℝ)) *
            (Real.exp (-(1 / 1 * (7 / 11 : ℝ) * Real.arcsin (1 * s)) -
                (15 / 11 : ℝ) * s / sphereFactor 1 s -
                (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
              Real.exp ((7 / 11 : ℝ) * Real.arcsin s))) *
          (1 * (1 - ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2) * s * sphereFactor 1 s -
            1 + ((5 * 1 ^ 2 + 32 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2 -
            4 * ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 ^ 2 * s ^ 4) := by rw [← hexp]
      _ = Real.exp (-(7 / 11 : ℝ)) *
          (s ^ (1 + 1 : ℝ) * sphereFactor 1 s ^
              (((6 * 1 + 5) * 1 ^ 2 + 2 * 1 * (6 * 1 - 11)) / (2 * (1 ^ 2 + 10 * 1)) : ℝ) *
            Real.exp (-(1 / 1 * (7 / 11 : ℝ) * Real.arcsin (1 * s)) -
              (15 / 11 : ℝ) * s / sphereFactor 1 s -
              (15 / 22 : ℝ) / sphereFactor 1 s ^ 2) *
            (1 * (1 - ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2) * s * sphereFactor 1 s -
              1 + ((5 * 1 ^ 2 + 32 * 1) / (1 ^ 2 + 10 * 1)) * 1 * s ^ 2 -
              4 * ((1 ^ 2 + 4 * 1) / (1 ^ 2 + 10 * 1)) * 1 ^ 2 * s ^ 4) *
            Real.exp ((7 / 11 : ℝ) * Real.arcsin s)) := by ring
  have hWeq : W = fiveTermSuperpotential 1 (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11) := by
    dsimp only [W]; rw [extThreeSuperpotential₁_eq_gen]; norm_num
  have hW'eq : W' = fiveTermSuperpotential 1 (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) := by
    dsimp only [W']; rw [extThreeSuperpotential₂_eq_gen]; norm_num
  have hW_cd : ContDiffOn ℝ 1 W (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    rw [hWeq]
    exact contDiffOn_fiveTermSuperpotential hκ1 (-2) (18 / 11) (6 / 11) (15 / 11) (15 / 11)
  have hW'_cd : ContDiffOn ℝ 1 W' (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    rw [hW'eq]
    exact contDiffOn_fiveTermSuperpotential hκ1 (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11)
  have hψ'₀_eq : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
      1 * sphereFactor 1 s ^ (-(1 / 2 : ℝ)) *
        Real.exp (-threeUnitPhase (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) s) = ψ'₀ s :=
    fun s hs ↦ by
      have heq := extThreePartnerGroundState_eq_gen hκ1 1 1
      have hgen := exp_neg_threeUnitPhase_eq (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) hs
      dsimp only [ψ'₀]; rw [heq]; norm_num at hgen ⊢; exact hgen
  have hψ'₀_cd : ContDiffOn ℝ 2 ψ'₀ (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    have hcd := contDiffOn_exp_groundState isOpen_Ioo (fun _ hs ↦ sphereFactor_pos hκ1 hs)
      (contDiffOn_sphereFactor hκ1) hW'_cd (fun s hs ↦ by
        rw [hW'eq]
        exact hasDerivAt_threeUnitPhase (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) hs) 1
    exact hcd.congr fun s hs ↦ (hψ'₀_eq s hs).symm
  have hpot : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
      dsusyPartnerPot₁ (sphereFactor 1) W' s + E₁ = dsusyPartnerPot₂ (sphereFactor 1) W s + E₀ :=
    fun s hs ↦ (dsusyPartnerPot₂_extThreeSuperpotential₁ (L := 1) (𝒬 := 1) hκ1 hs).symm
  have hψ₁_cd : ContDiffOn ℝ 2 ψ₁ (Set.Ioo 0 (1 / √(1 : ℝ))) := by
    have hcd_pos := contDiffOn_dsusy_excitedState isOpen_Ioo (fun _ hs ↦ sphereFactor_pos hκ1 hs)
      (contDiffOn_sphereFactor hκ1) hW_cd hW'_cd hpot (fun s hs ↦ by
        rw [hW'eq]
        exact hasDerivAt_threeUnitPhase (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) hs) 1
    have heq_pos : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
        (1 / 5 : ℝ) * dsusyOpPos (sphereFactor 1) W
          (fun t ↦ 1 * sphereFactor 1 t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-threeUnitPhase (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) t)) s =
          ψ₁ s := fun s hs ↦ by
      have hcon : dsusyOpPos (sphereFactor 1) W
          (fun t ↦ 1 * sphereFactor 1 t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-threeUnitPhase (-3) (7 / 11) (39 / 11) (15 / 11) (15 / 11) t)) s =
          dsusyOpPos (sphereFactor 1) W ψ'₀ s :=
        dsusyOpPos_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hψ'₀_eq)
      have hpos := dsusyOpPos_extThreePartnerGroundState (L := 1) (𝒬 := 1) hκ1 hs
      dsimp only [W, ψ'₀, ψ₁] at hcon hpos ⊢
      rw [hcon, hpos]; ring
    exact (contDiffOn_const.mul hcd_pos).congr fun s hs ↦ (heq_pos s hs).symm
  have hneg_ψ₁ : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
      dsusyOpNeg (sphereFactor 1) W ψ₁ s = ((E₁ - E₀) / 5) * ψ'₀ s := fun s hs ↦ by
    have h2 := dsusyOpNeg_dsusyOpPos_add_eq_of_isOpen isOpen_Ioo hs
      (fun _ ht ↦ sphereFactor_pos hκ1 ht) (contDiffOn_sphereFactor hκ1) hW_cd hψ'₀_cd E₀
    have hpos_ev : dsusyOpPos (sphereFactor 1) W ψ'₀ =ᶠ[𝓝 s] fun t ↦ 5 * ψ₁ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      have hpos := dsusyOpPos_extThreePartnerGroundState (L := 1) (𝒬 := 1) hκ1 ht
      dsimp only [W, ψ'₀, ψ₁] at hpos ⊢
      linarith [hpos]
    rw [dsusyOpNeg_congr hpos_ev, dsusyOpNeg_const_mul] at h2
    have hH2 : dsusyHamiltonian₂ (sphereFactor 1) W E₀ ψ'₀ s = E₁ * ψ'₀ s := by
      rw [dsusyHamiltonian₂_def,
        deformedSchrodingerOp_congr (V₂ := fun t ↦ dsusyPartnerPot₁ (sphereFactor 1) W' t + E₁)
          Filter.EventuallyEq.rfl (hpot s hs).symm Filter.EventuallyEq.rfl,
        ← dsusyHamiltonian₁_def,
        ← dsusyOpPos_dsusyOpNeg_add_eq_of_isOpen isOpen_Ioo hs
          (fun _ ht ↦ sphereFactor_pos hκ1 ht) (contDiffOn_sphereFactor hκ1) hW'_cd hψ'₀_cd E₁,
        dsusyOpPos_congr (ψ₂ := 0) (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
          fun t ht ↦ dsusyOpNeg_extThreePartnerGroundState (L := 1) (𝒬 := 1) hκ1 ht),
        dsusyOpPos_zero_right, zero_add]
    linarith
  let Q : ℝ → ℝ := fun s ↦ ((E₁ - E₀) / 5) * ψ'₀ s + c' * ψ₁ s
  have hneg_tilde : ∀ s ∈ Set.Ioo 0 (1 / √(1 : ℝ)),
      dsusyOpNeg (sphereFactor 1) W ψtilde s = Q s * Real.exp (c' * Real.arcsin s) :=
    fun s hs ↦ by
      have hψ₁_diff := (hψ₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
      dsimp only [ψtilde, Q]
      rw [dsusyOpNeg_mul_exp_arcsin hs hψ₁_diff, hneg_ψ₁ s hs]; ring
  have htilde_cd : ContDiffAt ℝ 2 ψtilde (1 / 2) := by
    have harcsin : ContDiffAt ℝ 2 (fun s : ℝ ↦ c' * Real.arcsin s) (1 / 2) :=
      contDiffAt_const.mul (contDiffOn_arcsin_unit.contDiffAt (isOpen_Ioo.mem_nhds hr))
    exact (hψ₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).mul harcsin.exp
  have hW_diff : DifferentiableAt ℝ W (1 / 2) :=
    (hW_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero
  have hψ'₀_diff : DifferentiableAt ℝ ψ'₀ (1 / 2) :=
    (hψ'₀_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
  have hψ₁_diff : DifferentiableAt ℝ ψ₁ (1 / 2) :=
    (hψ₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)
  have hQ_diff : DifferentiableAt ℝ Q (1 / 2) :=
    (hψ'₀_diff.const_mul _).add (hψ₁_diff.const_mul _)
  have hQ_pos_eq : dsusyOpPos (sphereFactor 1) W Q (1 / 2) =
      (E₁ - E₀) * ψ₁ (1 / 2) +
        c' * (2 * W (1 / 2) * ψ₁ (1 / 2) - ((E₁ - E₀) / 5) * ψ'₀ (1 / 2)) := by
    have hadd := dsusyOpPos_add_right (W := W) (sphereFactor_pos hκ1 hr)
      (differentiableAt_sphereFactor hκ1 hr)
      (hψ'₀_diff.const_mul ((E₁ - E₀) / 5)) (hψ₁_diff.const_mul c')
    have hpos_ψ'₀ : dsusyOpPos (sphereFactor 1) W ψ'₀ (1 / 2) = 5 * ψ₁ (1 / 2) := by
      have hpos := dsusyOpPos_extThreePartnerGroundState (L := 1) (𝒬 := 1) hκ1 hr
      dsimp only [W, ψ'₀, ψ₁] at hpos ⊢; linarith
    have hsum_ψ₁ := dsusyOpPos_add_dsusyOpNeg (sphereFactor 1) W W ψ₁ (1 / 2)
    rw [hneg_ψ₁ (1 / 2) hr] at hsum_ψ₁
    dsimp only [Q]; rw [hadd, dsusyOpPos_const_mul, dsusyOpPos_const_mul, hpos_ψ'₀]
    linarith
  have hH_tilde : dsusyHamiltonian₁ (sphereFactor 1) W E₀ ψtilde (1 / 2) - E₁ * ψtilde (1 / 2) =
      Real.exp (c' * Real.arcsin (1 / 2)) *
        (c' * (2 * W (1 / 2) - c') * ψ₁ (1 / 2) - 2 * c' * ((E₁ - E₀) / 5) * ψ'₀ (1 / 2)) := by
    have hfact := dsusyOpPos_dsusyOpNeg_add_eq (sphereFactor_pos hκ1 hr)
      (contDiffAt_sphereFactor hκ1 hr) hW_diff htilde_cd E₀
    rw [← hfact, dsusyOpPos_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hneg_tilde),
      dsusyOpPos_mul_exp_arcsin hr hQ_diff, hQ_pos_eq]
    dsimp only [ψtilde, Q]; ring
  have hV_eq : extendedKCPotential 1 1 12 3 (extThreeCoeff 1 1 1) (1 / 2) =
      dsusyPartnerPot₁ (sphereFactor 1) W (1 / 2) + E₀ := by
    have hric := dsusyPartnerPot₁_extThreeSuperpotential₁ (L := 1) (𝒬 := 1) hκ1 hr
    rw [show (2 : ℝ) * (1 + 1) * (1 + 2) * 1 = 12 by norm_num] at hric
    exact hric.symm
  rw [deformedSchrodingerOp_congr (V₂ := fun t ↦ dsusyPartnerPot₁ (sphereFactor 1) W t + E₀)
      Filter.EventuallyEq.rfl hV_eq Filter.EventuallyEq.rfl,
    ← dsusyHamiltonian₁_def, hψlit_eq, dsusyHamiltonian₁_const_mul]
  intro heq
  have hdiff0 : Real.exp (-c') * (dsusyHamiltonian₁ (sphereFactor 1) W E₀ ψtilde (1 / 2) -
      E₁ * ψtilde (1 / 2)) = 0 := by linear_combination heq
  rw [hH_tilde] at hdiff0
  have hmul5 : (c' * (2 * W (1 / 2) - c') * ψ₁ (1 / 2) -
      2 * c' * ((E₁ - E₀) / 5) * ψ'₀ (1 / 2)) * 5 =
      c' * ((2 * W (1 / 2) - c') * (W' (1 / 2) + W (1 / 2)) - 2 * (E₁ - E₀)) * ψ'₀ (1 / 2) := by
    have hrel := extThreePartnerSuperpotential_add_mul_partnerGroundState (L := 1) (𝒬 := 1) hκ1 hr
    have hrel' : (W' (1 / 2) + W (1 / 2)) * ψ'₀ (1 / 2) = 5 * ψ₁ (1 / 2) := by
      dsimp only [W', W, ψ'₀, ψ₁]; linarith
    linear_combination c' * (2 * W (1 / 2) - c') * hrel'.symm
  have hcore_ne : (2 * W (1 / 2) - c') * (W' (1 / 2) + W (1 / 2)) - 2 * (E₁ - E₀) ≠ 0 := by
    intro h0
    have hfpos := sphereFactor_pos hκ1 hr; have hfne := hfpos.ne'
    have hf2 : sphereFactor 1 (1 / 2) ^ 2 = 3 / 4 := by
      rw [sq_sphereFactor_of_mem_Ioo hκ1 hr]; norm_num
    have hf3 : sphereFactor 1 (1 / 2) ^ 3 = 3 / 4 * sphereFactor 1 (1 / 2) := by
      rw [pow_succ, hf2]
    have hf4 : sphereFactor 1 (1 / 2) ^ 4 = 9 / 16 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hf2]; norm_num
    have hWf : W (1 / 2) * sphereFactor 1 (1 / 2) = 38 / 11 * sphereFactor 1 (1 / 2) - 20 / 11 := by
      dsimp only [W]; rw [extThreeSuperpotential₁_def]
      field_simp; ring_nf; rw [hf4, hf3, hf2]; ring
    have hW'f : W' (1 / 2) * sphereFactor 1 (1 / 2) =
        27 / 11 * sphereFactor 1 (1 / 2) - 20 / 11 := by
      dsimp only [W']; rw [extThreeSuperpotential₂_def]
      field_simp; ring_nf; rw [hf4, hf3, hf2]; ring
    have hE : E₁ - E₀ = 425 / 11 := by
      dsimp only [E₁, E₀]; rw [extThreeEnergy₁_def, extThreeEnergy₀_def]; norm_num
    have hmul : ((2 * W (1 / 2) - c') * sphereFactor 1 (1 / 2)) *
        ((W' (1 / 2) + W (1 / 2)) * sphereFactor 1 (1 / 2)) -
        2 * (E₁ - E₀) * sphereFactor 1 (1 / 2) ^ 2 = 0 := by
      linear_combination sphereFactor 1 (1 / 2) ^ 2 * h0
    rw [sub_mul, mul_assoc 2 (W (1 / 2)), add_mul, hWf, hW'f, hE, hf2] at hmul
    dsimp only [c'] at hmul
    have hlin : 5360 / 121 * sphereFactor 1 (1 / 2) + 8195 / 484 = 0 := by
      linear_combination -hmul + (4485 / 121) * hf2
    linarith
  have hψ'₀_ne : ψ'₀ (1 / 2) ≠ 0 := by
    dsimp only [ψ'₀]; rw [extThreePartnerGroundState_def]
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ1 hr) _)) (Real.exp_pos _)).ne'
  have hbr_ne : c' * (2 * W (1 / 2) - c') * ψ₁ (1 / 2) - 2 * c' * ((E₁ - E₀) / 5) * ψ'₀ (1 / 2) ≠
      0 := by
    intro hb0
    rw [hb0, zero_mul] at hmul5
    exact mul_ne_zero (mul_ne_zero (by dsimp only [c']; norm_num) hcore_ne) hψ'₀_ne hmul5.symm
  exact mul_ne_zero (Real.exp_pos _).ne'
    (mul_ne_zero (Real.exp_pos _).ne' hbr_ne) hdiff0

/-! ### 2. Section 4.1 Generating-Function Bridge for `m = 3` -/

/-- Exact identification of the generating-function superpotential `W = (W_+ - W_-) / 2` at
`m = 3` with `extThreeSuperpotential₁` whenever `𝒬² + 10 κ ≠ 0`. -/
theorem genSuperpotential₁_three_eq_extThree {κ L 𝒬 r : ℝ} (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    genSuperpotential₁ (kcGenWPos κ L 𝒬 3 (kcGenCoeffThree κ 𝒬)) (kcGenWNeg κ 𝒬 3) r =
      extThreeSuperpotential₁ κ L 𝒬 r := by
  rw [genSuperpotential₁_def, kcGenWPos_three, kcGenWNeg_three, extThreeSuperpotential₁_def]
  have hden : (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) = 1 := div_self hd
  have h0 : ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) + 𝒬) / 2 =
      𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ) := by
    calc ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) + 𝒬) / 2
        = ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) +
            𝒬 * ((𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ))) / 2 := by rw [hden, mul_one]
      _ = 𝒬 * ((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ) := by ring
  have h1 : ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) - 3 * κ) / 2 =
      3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ) := by
    calc ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) - 3 * κ) / 2
        = ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) -
            3 * κ * ((𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ))) / 2 := by rw [hden, mul_one]
      _ = 3 * κ * ((L + 1) * 𝒬 ^ 2 + 2 * κ * (L - 1)) / (𝒬 ^ 2 + 10 * κ) := by ring
  calc
    ((2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) +
          3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ)) * (r / sphereFactor κ r) +
          6 * κ * 𝒬 / (𝒬 ^ 2 + 10 * κ) * (1 / sphereFactor κ r ^ 2) +
          6 * κ ^ 2 / (𝒬 ^ 2 + 10 * κ) * (r / sphereFactor κ r ^ 3)) -
        (-sphereFactor κ r / r - 𝒬 + 3 * κ * r / sphereFactor κ r)) / 2
      = -(L + 1) / r * sphereFactor κ r +
          ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) + 𝒬) / 2 +
          ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) - 3 * κ) / 2 *
            r / sphereFactor κ r +
          3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
          3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3 := by ring
    _ = extThreeSuperpotential₁ κ L 𝒬 r := by rw [h0, h1, ← extThreeSuperpotential₁_def]

/-- Exact identification of the partner generating-function superpotential `W' = (W_+ + W_-) / 2`
at `m = 3` with `extThreeSuperpotential₂` whenever `𝒬² + 10 κ ≠ 0`. -/
theorem genSuperpotential₂_three_eq_extThree {κ L 𝒬 r : ℝ} (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    genSuperpotential₂ (kcGenWPos κ L 𝒬 3 (kcGenCoeffThree κ 𝒬)) (kcGenWNeg κ 𝒬 3) r =
      extThreeSuperpotential₂ κ L 𝒬 r := by
  rw [genSuperpotential₂_def, kcGenWPos_three, kcGenWNeg_three, extThreeSuperpotential₂_def]
  have hden : (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) = 1 := div_self hd
  have h0 : ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) - 𝒬) / 2 =
      𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ) := by
    calc ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) - 𝒬) / 2
        = ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) -
            𝒬 * ((𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ))) / 2 := by rw [hden, mul_one]
      _ = 𝒬 * ((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ) := by ring
  have h1 : ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) + 3 * κ) / 2 =
      3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ) := by
    calc ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) + 3 * κ) / 2
        = ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) +
            3 * κ * ((𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ))) / 2 := by rw [hden, mul_one]
      _ = 3 * κ * ((L + 2) * 𝒬 ^ 2 + 2 * κ * (L + 4)) / (𝒬 ^ 2 + 10 * κ) := by ring
  calc
    ((2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) +
          3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ)) * (r / sphereFactor κ r) +
          6 * κ * 𝒬 / (𝒬 ^ 2 + 10 * κ) * (1 / sphereFactor κ r ^ 2) +
          6 * κ ^ 2 / (𝒬 ^ 2 + 10 * κ) * (r / sphereFactor κ r ^ 3)) +
        (-sphereFactor κ r / r - 𝒬 + 3 * κ * r / sphereFactor κ r)) / 2
      = -(L + 2) / r * sphereFactor κ r +
          ((2 * L + 3) * (𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ))) - 𝒬) / 2 +
          ((2 * L + 3) * (3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ))) + 3 * κ) / 2 *
            r / sphereFactor κ r +
          3 * κ * (2 * L + 3) * 𝒬 / (𝒬 ^ 2 + 10 * κ) / sphereFactor κ r ^ 2 +
          3 * κ ^ 2 * (2 * L + 3) / (𝒬 ^ 2 + 10 * κ) * r / sphereFactor κ r ^ 3 := by ring
    _ = extThreeSuperpotential₂ κ L 𝒬 r := by rw [h0, h1, ← extThreeSuperpotential₂_def]

/-- Exact identification of the generating-function ground-state energy `kcGenEnergy₀` at `m = 3`
with `extThreeEnergy₀` whenever `𝒬² + 10 κ ≠ 0`. -/
theorem kcGenEnergy₀_three_eq_extThree {κ L 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    kcGenEnergy₀ κ L 𝒬 3 (kcGenCoeffThree κ 𝒬 0) = extThreeEnergy₀ κ L 𝒬 := by
  rw [kcGenEnergy₀_def, kcGenCoeffThree_zero, extThreeEnergy₀_def, Nat.cast_ofNat]
  have hden : (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) = 1 := div_self hd
  have hp : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) + 1 =
      2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) := by
    calc (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) + 1
        = (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) +
            (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) := by rw [hden]
      _ = 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) := by ring
  have hm : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) - 1 =
      2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) := by
    calc (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) - 1
        = (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) -
            (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) := by rw [hden]
      _ = 2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) := by ring
  rw [hp, hm]; ring

/-- Exact identification of the generating-function first-excited-state energy `kcGenEnergy₁` at
`m = 3` with `extThreeEnergy₁` whenever `𝒬² + 10 κ ≠ 0`. -/
theorem kcGenEnergy₁_three_eq_extThree {κ L 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    kcGenEnergy₁ κ L 𝒬 3 (kcGenCoeffThree κ 𝒬 0) = extThreeEnergy₁ κ L 𝒬 := by
  rw [kcGenEnergy₁_def, kcGenCoeffThree_zero, extThreeEnergy₁_def, Nat.cast_ofNat]
  have hden : (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) = 1 := div_self hd
  have hp : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) + 1 =
      2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) := by
    calc (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) + 1
        = (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) +
            (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) := by rw [hden]
      _ = 2 * (((L + 2) * 𝒬 ^ 2 + κ * (4 * L + 11)) / (𝒬 ^ 2 + 10 * κ)) := by ring
  have hm : (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) - 1 =
      2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) := by
    calc (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) - 1
        = (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) -
            (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) := by rw [hden]
      _ = 2 * (((L + 1) * 𝒬 ^ 2 + κ * (4 * L + 1)) / (𝒬 ^ 2 + 10 * κ)) := by ring
  rw [hp, hm]; ring

end Papers.arxiv_2206_01033
