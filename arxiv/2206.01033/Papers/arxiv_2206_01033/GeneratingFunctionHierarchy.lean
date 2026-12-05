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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2206_01033.DeformedSupersymmetry

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Generating-Function Hierarchy for Extended Kepler–Coulomb Potentials on the Sphere

Formalization under standard Lean axioms of the generating-function hierarchy for `m`-member
quasi-exactly solvable extensions of the Kepler–Coulomb potential on the `d`-dimensional sphere
from C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*,
Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`), Section 4.1 and Section 4.2.

## Main declarations

* **General-`m` generating ansatz and low-`m` (`m = 1, 2, 3`) solutions**: `kcGenWPos`,
  `kcGenWPos_def`, `kcGenWNeg`, `kcGenWNeg_def`, `kcGenEnergyGap`, `kcGenEnergyGap_def`,
  `kcGenCoeffOne`, `kcGenCoeffTwo`, `kcGenCoeffThree`, `kcGenWPos_one`, `kcGenWPos_two`,
  `kcGenWPos_three`, `kcGenWPos_ode_one`, `kcGenWPos_ode_two`, `kcGenWPos_ode_three`.
* **Basis-reduction identities and ODE-to-linear-system equivalence**:
  `mul_sq_eq_one_sub_sq_sphereFactor`, `one_div_mul_pow_even_sphereFactor`,
  `one_div_mul_pow_odd_sphereFactor`, `IsKCGeneratingCoeffSystem`,
  `isKCGeneratingCoeffSystem_def`, `isKCGeneratingCoeffSystem_iff`, `kcGeneratingCoeff_cond_six`,
  `isKCGeneratingCoeffSystem_one`, `isKCGeneratingCoeffSystem_two`,
  `isKCGeneratingCoeffSystem_three`, `kcGenWPos_ode_of_isKCGeneratingCoeffSystem`,
  `kcGenWPos_ode_iff_isKCGeneratingCoeffSystem`, `kcGenEnergy₀`, `kcGenEnergy₀_def`,
  `kcGenEnergy₁`, `kcGenEnergy₁_def`, `kcGenEnergy₁_sub_kcGenEnergy₀`,
  `kcGenEnergy₀_lt_kcGenEnergy₁`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.1 (lines
  786–853): low-`m` (`m = 1, 2, 3`) generating functions and energy gaps, general-`m` ansatz
  `\label{eq:gen-m}`, and explicit coefficient table `\label{eq:a}`.
- `QES-KC-3.tex`, Section 4.2 (lines 857–888 and 957–963):
  basis-reduction identities (lines 862–869), the `(m + 1) × (m + 1)` linear algebraic system
  `\label{eq:cond-1}`–`\label{eq:cond-6}` equivalent to the generating-function differential
  equation, and the general two-level eigenvalue formulas `E₀` and `E₁` in terms of `a₀`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. General-`m` Generating Ansatz and Low-`m` (`m = 1, 2, 3`) Solutions -/

/-- General `m`-member primary generating function `W_+(r)` for extended Kepler–Coulomb potentials
on the sphere. -/
noncomputable def kcGenWPos (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  (2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * a 0 +
    κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1)) +
    ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k))

/-- Definitional unfolding of `kcGenWPos`. -/
theorem kcGenWPos_def (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    kcGenWPos κ L 𝒬 m a r = (2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * a 0 +
      κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1)) +
      ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k)) := by rfl

/-- General `m`-member accompanying generating function `W_-(r) = -f(r)/r - 𝒬 + m κ r / f(r)`. -/
noncomputable def kcGenWNeg (κ 𝒬 : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  -sphereFactor κ r / r - 𝒬 + (m : ℝ) * κ * r / sphereFactor κ r

/-- Definitional unfolding of `kcGenWNeg`. -/
theorem kcGenWNeg_def (κ 𝒬 : ℝ) (m : ℕ) (r : ℝ) :
    kcGenWNeg κ 𝒬 m r = -sphereFactor κ r / r - 𝒬 + (m : ℝ) * κ * r / sphereFactor κ r := by rfl

/-- Energy gap `E₁ - E₀ = (2L + 3) a₀ (𝒬² + (m + 1)² κ)` of the `m`-member hierarchy. -/
def kcGenEnergyGap (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) : ℝ :=
  (2 * L + 3) * a₀ * (𝒬 ^ 2 + ((m : ℝ) + 1) ^ 2 * κ)

/-- Definitional unfolding of `kcGenEnergyGap`. -/
theorem kcGenEnergyGap_def (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) :
    kcGenEnergyGap κ L 𝒬 m a₀ = (2 * L + 3) * a₀ * (𝒬 ^ 2 + ((m : ℝ) + 1) ^ 2 * κ) := by rfl

/-- Explicit generating-function coefficients `(a₀, a₁) = (1, 1)` for `m = 1`. -/
def kcGenCoeffOne : ℕ → ℝ
  | 0 | 1 => 1
  | _ => 0

/-- Definitional unfolding of `kcGenCoeffOne`. -/
theorem kcGenCoeffOne_def (i : ℕ) :
    kcGenCoeffOne i = if i = 0 ∨ i = 1 then 1 else 0 := by cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

/-- Explicit generating-function coefficients `(a₀, a₁, a₂)` for `m = 2`. -/
noncomputable def kcGenCoeffTwo (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)
  | 1 => 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ)
  | 2 => 2 * κ * 𝒬 / (𝒬 ^ 2 + 3 * κ)
  | _ => 0

/-- Explicit generating-function coefficients `(a₀, a₁, a₂, a₃)` for `m = 3`. -/
noncomputable def kcGenCoeffThree (κ 𝒬 : ℝ) : ℕ → ℝ
  | 0 => (𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)
  | 1 => 3 * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ)
  | 2 => 6 * κ * 𝒬 / (𝒬 ^ 2 + 10 * κ)
  | 3 => 6 * κ / (𝒬 ^ 2 + 10 * κ)
  | _ => 0

/-- Evaluation of `kcGenCoeffOne` at `0`. -/
@[simp] theorem kcGenCoeffOne_zero : kcGenCoeffOne 0 = 1 := by rfl
/-- Evaluation of `kcGenCoeffOne` at `1`. -/
@[simp] theorem kcGenCoeffOne_one : kcGenCoeffOne 1 = 1 := by rfl
/-- Evaluation of `kcGenCoeffTwo` at `0`. -/
@[simp] theorem kcGenCoeffTwo_zero (κ 𝒬 : ℝ) :
    kcGenCoeffTwo κ 𝒬 0 = (𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ) := by rfl
/-- Evaluation of `kcGenCoeffTwo` at `1`. -/
@[simp] theorem kcGenCoeffTwo_one (κ 𝒬 : ℝ) :
    kcGenCoeffTwo κ 𝒬 1 = 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) := by rfl
/-- Evaluation of `kcGenCoeffTwo` at `2`. -/
@[simp] theorem kcGenCoeffTwo_two (κ 𝒬 : ℝ) :
    kcGenCoeffTwo κ 𝒬 2 = 2 * κ * 𝒬 / (𝒬 ^ 2 + 3 * κ) := by rfl
/-- Evaluation of `kcGenCoeffThree` at `0`. -/
@[simp] theorem kcGenCoeffThree_zero (κ 𝒬 : ℝ) :
    kcGenCoeffThree κ 𝒬 0 = (𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ) := by rfl
/-- Evaluation of `kcGenCoeffThree` at `1`. -/
@[simp] theorem kcGenCoeffThree_one (κ 𝒬 : ℝ) :
    kcGenCoeffThree κ 𝒬 1 = 3 * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ) := by rfl
/-- Evaluation of `kcGenCoeffThree` at `2`. -/
@[simp] theorem kcGenCoeffThree_two (κ 𝒬 : ℝ) :
    kcGenCoeffThree κ 𝒬 2 = 6 * κ * 𝒬 / (𝒬 ^ 2 + 10 * κ) := by rfl
/-- Evaluation of `kcGenCoeffThree` at `3`. -/
@[simp] theorem kcGenCoeffThree_three (κ 𝒬 : ℝ) :
    kcGenCoeffThree κ 𝒬 3 = 6 * κ / (𝒬 ^ 2 + 10 * κ) := by rfl

/-- Specialization of `kcGenWPos` at `m = 1` with `kcGenCoeffOne`. -/
theorem kcGenWPos_one (κ L 𝒬 r : ℝ) :
    kcGenWPos κ L 𝒬 1 kcGenCoeffOne r =
      (2 * L + 3) * (-sphereFactor κ r / r + 𝒬 + κ * r / sphereFactor κ r) := by
  rw [kcGenWPos_def, show (1 - 1) / 2 + 1 = 1 by decide, show (1 : ℕ) / 2 = 0 by decide]
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
    Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, kcGenCoeffOne_zero,
    kcGenCoeffOne_one]; ring

/-- Specialization of `kcGenWNeg` at `m = 1`. -/
theorem kcGenWNeg_one (κ 𝒬 r : ℝ) :
    kcGenWNeg κ 𝒬 1 r = -sphereFactor κ r / r - 𝒬 + κ * r / sphereFactor κ r := by
  rw [kcGenWNeg_def, Nat.cast_one, one_mul]

/-- Specialization of `kcGenEnergyGap` at `m = 1` with `kcGenCoeffOne`. -/
theorem kcGenEnergyGap_one (κ L 𝒬 : ℝ) :
    kcGenEnergyGap κ L 𝒬 1 (kcGenCoeffOne 0) = (2 * L + 3) * (𝒬 ^ 2 + 4 * κ) := by
  rw [kcGenEnergyGap_def, kcGenCoeffOne_zero, Nat.cast_one]; ring

/-- Specialization of `kcGenWPos` at `m = 2` with `kcGenCoeffTwo`. -/
theorem kcGenWPos_two (κ L 𝒬 r : ℝ) :
    kcGenWPos κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬) r =
      (2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) +
        2 * κ * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) * (r / sphereFactor κ r) +
        2 * κ * 𝒬 / (𝒬 ^ 2 + 3 * κ) * (1 / sphereFactor κ r ^ 2)) := by
  rw [kcGenWPos_def, show (2 - 1) / 2 + 1 = 1 by decide, show (2 : ℕ) / 2 = 1 by decide]
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one, Finset.Icc_self,
    mul_one, kcGenCoeffTwo_zero, kcGenCoeffTwo_one, kcGenCoeffTwo_two]; ring

/-- Specialization of `kcGenWNeg` at `m = 2`. -/
theorem kcGenWNeg_two (κ 𝒬 r : ℝ) :
    kcGenWNeg κ 𝒬 2 r = -sphereFactor κ r / r - 𝒬 + 2 * κ * r / sphereFactor κ r := by
  rw [kcGenWNeg_def, Nat.cast_ofNat]

/-- Specialization of `kcGenEnergyGap` at `m = 2` with `kcGenCoeffTwo`. -/
theorem kcGenEnergyGap_two (κ L 𝒬 : ℝ) :
    kcGenEnergyGap κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬 0) =
      (2 * L + 3) * ((𝒬 ^ 2 + κ) * (𝒬 ^ 2 + 9 * κ) / (𝒬 ^ 2 + 3 * κ)) := by
  rw [kcGenEnergyGap_def, kcGenCoeffTwo_zero, Nat.cast_ofNat]; ring

/-- Specialization of `kcGenWPos` at `m = 3` with `kcGenCoeffThree`. -/
theorem kcGenWPos_three (κ L 𝒬 r : ℝ) :
    kcGenWPos κ L 𝒬 3 (kcGenCoeffThree κ 𝒬) r =
      (2 * L + 3) * (-sphereFactor κ r / r + 𝒬 * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) +
        3 * κ * ((𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ)) * (r / sphereFactor κ r) +
        6 * κ * 𝒬 / (𝒬 ^ 2 + 10 * κ) * (1 / sphereFactor κ r ^ 2) +
        6 * κ ^ 2 / (𝒬 ^ 2 + 10 * κ) * (r / sphereFactor κ r ^ 3)) := by
  rw [kcGenWPos_def, show Finset.range ((3 - 1) / 2 + 1) = {0, 1} by decide,
    Finset.sum_pair zero_ne_one, show (3 : ℕ) / 2 = 1 by decide, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [mul_zero, zero_add, pow_one, mul_one, show (2 : ℕ) + 1 = 3 by decide,
    kcGenCoeffThree_zero, kcGenCoeffThree_one, kcGenCoeffThree_two, kcGenCoeffThree_three]; ring

/-- Specialization of `kcGenWNeg` at `m = 3`. -/
theorem kcGenWNeg_three (κ 𝒬 r : ℝ) :
    kcGenWNeg κ 𝒬 3 r = -sphereFactor κ r / r - 𝒬 + 3 * κ * r / sphereFactor κ r := by
  rw [kcGenWNeg_def, Nat.cast_ofNat]

/-- Specialization of `kcGenEnergyGap` at `m = 3` with `kcGenCoeffThree`. -/
theorem kcGenEnergyGap_three (κ L 𝒬 : ℝ) :
    kcGenEnergyGap κ L 𝒬 3 (kcGenCoeffThree κ 𝒬 0) =
      (2 * L + 3) * ((𝒬 ^ 2 + 4 * κ) * (𝒬 ^ 2 + 16 * κ) / (𝒬 ^ 2 + 10 * κ)) := by
  rw [kcGenEnergyGap_def, kcGenCoeffThree_zero, Nat.cast_ofNat]; ring

/-! ### 2. Basis-Reduction Identities and ODE-to-Linear-System Equivalence -/

/-- Algebraic identity `κ r² = 1 - f(r)²` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem mul_sq_eq_one_sub_sq_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    κ * r ^ 2 = 1 - sphereFactor κ r ^ 2 := by linarith [sq_sphereFactor_of_mem_Ioo hκ hr]

/-- Even-power basis reduction `1 / (r f(r)^{2k}) = 1 / r + κ ∑_{j=1}^k r / f(r)^{2j}` on
`(0, 1 / √κ)`. -/
theorem one_div_mul_pow_even_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ))
    (k : ℕ) :
    1 / (r * sphereFactor κ r ^ (2 * k)) =
      1 / r + κ * ∑ j ∈ Finset.Icc 1 k, r / sphereFactor κ r ^ (2 * j) := by
  have hr_ne : r ≠ 0 := hr.1.ne'; have hf_ne := sphereFactor_ne_zero hκ hr
  have hsq : κ * r * r = 1 - sphereFactor κ r ^ 2 := by
    linear_combination mul_sq_eq_one_sub_sq_sphereFactor hκ hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 1 / (r * sphereFactor κ r ^ (2 * (k + 1))) =
        1 / (r * sphereFactor κ r ^ (2 * k)) + κ * (r / sphereFactor κ r ^ (2 * (k + 1))) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, show κ * (r / sphereFactor κ r ^ (2 * k + 2)) =
        (κ * r * r) / (r * sphereFactor κ r ^ (2 * k + 2)) by field_simp, hsq]; field_simp; ring
    rw [hstep, ih, Finset.sum_Icc_succ_top (by omega)]; ring

/-- Odd-power basis reduction `1 / (r f(r)^{2k+1}) = f(r) / r + κ ∑_{j=0}^k r / f(r)^{2j+1}` on
`(0, 1 / √κ)`. -/
theorem one_div_mul_pow_odd_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ))
    (k : ℕ) :
    1 / (r * sphereFactor κ r ^ (2 * k + 1)) =
      sphereFactor κ r / r +
        κ * ∑ j ∈ Finset.range (k + 1), r / sphereFactor κ r ^ (2 * j + 1) := by
  have hr_ne : r ≠ 0 := hr.1.ne'; have hf_ne := sphereFactor_ne_zero hκ hr
  have hsq : κ * r * r = 1 - sphereFactor κ r ^ 2 := by
    linear_combination mul_sq_eq_one_sub_sq_sphereFactor hκ hr
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_one]
    rw [show κ * (r / sphereFactor κ r) = (κ * r * r) / (r * sphereFactor κ r) by field_simp, hsq]
    field_simp; ring
  | succ k ih =>
    have hstep : 1 / (r * sphereFactor κ r ^ (2 * (k + 1) + 1)) =
        1 / (r * sphereFactor κ r ^ (2 * k + 1)) +
          κ * (r / sphereFactor κ r ^ (2 * (k + 1) + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        show κ * (r / sphereFactor κ r ^ ((2 * k + 1) + 2)) =
          (κ * r * r) / (r * sphereFactor κ r ^ ((2 * k + 1) + 2)) by field_simp, hsq]
      field_simp; ring
    rw [hstep, ih, Finset.sum_range_succ (n := k + 1)]; ring

/-- The `(m + 1) × (m + 1)` linear algebraic system characterizing the coefficients `a₀, …, aₘ`
of the `m`-member Kepler–Coulomb generating function `W_+(r)`. -/
def IsKCGeneratingCoeffSystem (κ 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ((m : ℝ) + 1) * a 0 - a 1 = 1 ∧
  (m : ℝ) * 𝒬 * a 0 - 𝒬 * a 1 - (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) = 0 ∧
  (∀ k ∈ Finset.Icc 1 ((m - 1) / 2),
    ((m : ℝ) - 2 * (k : ℝ)) * a (2 * k) - 𝒬 * a (2 * k + 1) -
      (∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l)) = 0) ∧
  (∀ k ∈ Finset.Icc 1 (m / 2 - 1),
    κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k - 1) - 𝒬 * a (2 * k) -
      κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) = 0) ∧
  (2 ≤ m →
    (1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ m) * (2 * κ * a (m - 2) - 𝒬 * a (m - 1) - 2 * κ * a m) +
      (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ m) * (κ * a (m - 1) - 𝒬 * a m) = 0)

/-- Definitional unfolding of `IsKCGeneratingCoeffSystem`. -/
theorem isKCGeneratingCoeffSystem_def (κ 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    IsKCGeneratingCoeffSystem κ 𝒬 m a =
      (((m : ℝ) + 1) * a 0 - a 1 = 1 ∧
      (m : ℝ) * 𝒬 * a 0 - 𝒬 * a 1 - (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) = 0 ∧
      (∀ k ∈ Finset.Icc 1 ((m - 1) / 2),
        ((m : ℝ) - 2 * (k : ℝ)) * a (2 * k) - 𝒬 * a (2 * k + 1) -
          (∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l)) = 0) ∧
      (∀ k ∈ Finset.Icc 1 (m / 2 - 1),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k - 1) - 𝒬 * a (2 * k) -
          κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) = 0) ∧
      (2 ≤ m →
        (1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ m) * (2 * κ * a (m - 2) - 𝒬 * a (m - 1) - 2 * κ * a m) +
          (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ m) * (κ * a (m - 1) - 𝒬 * a m) = 0)) := by rfl

/-- Logical equivalence unfolding `IsKCGeneratingCoeffSystem`. -/
@[simp] theorem isKCGeneratingCoeffSystem_iff (κ 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    IsKCGeneratingCoeffSystem κ 𝒬 m a ↔
      ((m : ℝ) + 1) * a 0 - a 1 = 1 ∧
      (m : ℝ) * 𝒬 * a 0 - 𝒬 * a 1 - (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) = 0 ∧
      (∀ k ∈ Finset.Icc 1 ((m - 1) / 2),
        ((m : ℝ) - 2 * (k : ℝ)) * a (2 * k) - 𝒬 * a (2 * k + 1) -
          (∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l)) = 0) ∧
      (∀ k ∈ Finset.Icc 1 (m / 2 - 1),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k - 1) - 𝒬 * a (2 * k) -
          κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) = 0) ∧
      (2 ≤ m →
        (1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ m) * (2 * κ * a (m - 2) - 𝒬 * a (m - 1) - 2 * κ * a m) +
          (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ m) * (κ * a (m - 1) - 𝒬 * a m) = 0) := Iff.rfl

/-- Derived sixth linear relation `𝒬 - 𝒬 a₀ - ∑_{k=1}^{⌊m/2⌋} a_{2k} = 0` implied by the first
two equations of `IsKCGeneratingCoeffSystem`. -/
theorem kcGeneratingCoeff_cond_six {κ 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (h : IsKCGeneratingCoeffSystem κ 𝒬 m a) :
    𝒬 - 𝒬 * a 0 - (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) = 0 := by
  obtain ⟨h1, h2, -⟩ := h; linear_combination -𝒬 * h1 + h2

/-- Verification that `kcGenCoeffOne` satisfies `IsKCGeneratingCoeffSystem` at `m = 1`. -/
theorem isKCGeneratingCoeffSystem_one (κ 𝒬 : ℝ) :
    IsKCGeneratingCoeffSystem κ 𝒬 1 kcGenCoeffOne := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨by norm_num, ?_, fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk, fun h ↦ by omega⟩
  simp [show (1 : ℕ) / 2 = 0 by decide]

/-- Verification that `kcGenCoeffTwo` satisfies `IsKCGeneratingCoeffSystem` at `m = 2` whenever
`𝒬² + 3κ ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_two {κ 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 2 (kcGenCoeffTwo κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk, fun _ ↦ ?_⟩
  · rw [kcGenCoeffTwo_zero, kcGenCoeffTwo_one, Nat.cast_ofNat,
      show ((2 : ℝ) + 1) * ((𝒬 ^ 2 + κ) / (𝒬 ^ 2 + 3 * κ)) - 2 * 𝒬 ^ 2 / (𝒬 ^ 2 + 3 * κ) =
        (𝒬 ^ 2 + 3 * κ) / (𝒬 ^ 2 + 3 * κ) by ring]
    exact div_self hd
  · rw [show (2 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton, mul_one,
      kcGenCoeffTwo_zero, kcGenCoeffTwo_one, kcGenCoeffTwo_two, Nat.cast_ofNat]; ring
  · rw [show 2 - 2 = 0 by decide, show 2 - 1 = 1 by decide, kcGenCoeffTwo_zero,
      kcGenCoeffTwo_one, kcGenCoeffTwo_two, show (-1 : ℝ) ^ 2 = 1 by norm_num]; ring

/-- Verification that `kcGenCoeffThree` satisfies `IsKCGeneratingCoeffSystem` at `m = 3` whenever
`𝒬² + 10κ ≠ 0`. -/
theorem isKCGeneratingCoeffSystem_three {κ 𝒬 : ℝ} (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    IsKCGeneratingCoeffSystem κ 𝒬 3 (kcGenCoeffThree κ 𝒬) := by
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, ?_, ?_, fun k hk ↦ by simp at hk, fun _ ↦ ?_⟩
  · rw [kcGenCoeffThree_zero, kcGenCoeffThree_one, Nat.cast_ofNat,
      show ((3 : ℝ) + 1) * ((𝒬 ^ 2 + 4 * κ) / (𝒬 ^ 2 + 10 * κ)) -
        3 * (𝒬 ^ 2 + 2 * κ) / (𝒬 ^ 2 + 10 * κ) = (𝒬 ^ 2 + 10 * κ) / (𝒬 ^ 2 + 10 * κ) by ring]
    exact div_self hd
  · rw [show (3 : ℕ) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton, mul_one,
      kcGenCoeffThree_zero, kcGenCoeffThree_one, kcGenCoeffThree_two, Nat.cast_ofNat]; ring
  · intro k hk
    have hk1 : k = 1 := by
      simp only [Finset.mem_Icc, show (3 - 1) / 2 = 1 by decide] at hk; omega
    subst hk1
    rw [show (3 : ℕ) / 2 = 1 by decide, Finset.Icc_eq_empty (by decide : ¬2 ≤ 1),
      Finset.sum_empty, mul_one, show 2 * 1 + 1 = 3 by decide, kcGenCoeffThree_two,
      kcGenCoeffThree_three, Nat.cast_ofNat, Nat.cast_one]; ring
  · rw [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, kcGenCoeffThree_one,
      kcGenCoeffThree_two, kcGenCoeffThree_three, show (-1 : ℝ) ^ 3 = -1 by norm_num]; ring

private noncomputable def kcGenWPosCore (κ 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  -sphereFactor κ r / r + 𝒬 * a 0 +
    κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1)) +
    ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k)

private lemma kcGenWPos_eq_mul_core (κ L 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    kcGenWPos κ L 𝒬 m a = fun r ↦ (2 * L + 3) * kcGenWPosCore κ 𝒬 m a r :=
  funext fun r ↦ kcGenWPos_def κ L 𝒬 m a r

private lemma hasDerivAt_kcGenWPosCore {κ 𝒬 : ℝ} (m : ℕ) (a : ℕ → ℝ) {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (kcGenWPosCore κ 𝒬 m a)
      (1 / (r ^ 2 * sphereFactor κ r) +
        κ * (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          a (2 * k + 1) * ((1 + (2 * (k : ℝ)) * κ * r ^ 2) / sphereFactor κ r ^ (2 * k + 3))) +
        ∑ k ∈ Finset.Icc 1 (m / 2),
          a (2 * k) * ((2 * (k : ℝ)) * κ * r / sphereFactor κ r ^ (2 * k + 2))) r := by
  have h1 : HasDerivAt (fun s ↦ -sphereFactor κ s / s + 𝒬 * a 0)
      (1 / (r ^ 2 * sphereFactor κ r)) r := by
    rw [show (fun s ↦ -sphereFactor κ s / s + 𝒬 * a 0) =
      fun s ↦ -(sphereFactor κ s / s) + 𝒬 * a 0 from funext fun _ ↦ by ring]
    exact ((hasDerivAt_sphereFactor_div hκ hr).fun_neg.add_const _).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * s / sphereFactor κ s ^ (2 * k + 1))
      (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * ((1 + (2 * (k : ℝ)) * κ * r ^ 2) / sphereFactor κ r ^ (2 * k + 3))) r :=
    HasDerivAt.fun_sum fun k _ ↦ by
      rw [show (fun s ↦ a (2 * k + 1) * s / sphereFactor κ s ^ (2 * k + 1)) =
        fun s ↦ a (2 * k + 1) * (s / sphereFactor κ s ^ (2 * k + 1)) from
        funext fun _ ↦ mul_div_assoc _ _ _]
      exact ((hasDerivAt_div_pow_sphereFactor hκ hr (2 * k + 1)).const_mul _).congr_deriv
        (by push_cast; ring)
  have h3 : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ s ^ (2 * k))
      (∑ k ∈ Finset.Icc 1 (m / 2),
        a (2 * k) * ((2 * (k : ℝ)) * κ * r / sphereFactor κ r ^ (2 * k + 2))) r :=
    HasDerivAt.fun_sum fun k _ ↦ by
      rw [show (fun s ↦ a (2 * k) / sphereFactor κ s ^ (2 * k)) =
        fun s ↦ a (2 * k) * (1 / sphereFactor κ s ^ (2 * k)) from
        funext fun _ ↦ div_eq_mul_one_div _ _]
      exact ((hasDerivAt_inv_pow_sphereFactor hκ hr (2 * k)).const_mul _).congr_deriv
        (by push_cast; ring)
  exact (h1.fun_add (h2.const_mul κ)).fun_add h3

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma sum_even_double_odd_basis {m : ℕ} (hm : 1 ≤ m) (a g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) * ∑ j ∈ Finset.range k, g j) =
      (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) * g 0 +
        ∑ j ∈ Finset.Icc 1 ((m - 1) / 2),
          (∑ l ∈ Finset.Icc (j + 1) (m / 2), a (2 * l)) * g j := by
  have hswap : (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) * ∑ j ∈ Finset.range k, g j) =
      ∑ j ∈ Finset.range (m / 2), (∑ l ∈ Finset.Icc (j + 1) (m / 2), a (2 * l)) * g j := by
    have hlhs : (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) * ∑ j ∈ Finset.range k, g j) =
        ∑ k ∈ Finset.Icc 1 (m / 2), ∑ j ∈ Finset.range (m / 2),
          if j < k then a (2 * k) * g j else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
  rw [hswap]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [show m / 2 = (m / 2 - 1) + 1 by omega, range_succ_eq_insert_Icc,
      Finset.sum_insert (by simp), zero_add, show (m / 2 - 1) + 1 = m / 2 by omega]
    congr 1
    refine Finset.sum_subset (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      fun j hj hnot ↦ by
        simp only [Finset.mem_Icc] at hj hnot
        rw [show j = m / 2 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_mul]

private lemma sum_range_odd_shift_even {m : ℕ} (hm : 1 ≤ m) (a h : ℕ → ℝ) :
    (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        (2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * h (k + 1)) =
      ∑ j ∈ Finset.Icc 1 (m / 2), -(((m : ℝ) + 1 - 2 * (j : ℝ)) * a (2 * j - 1) * h j) := by
  have hbij : (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      (2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * h (k + 1)) =
      ∑ j ∈ Finset.Icc 1 ((m - 1) / 2 + 1),
        -(((m : ℝ) + 1 - 2 * (j : ℝ)) * a (2 * j - 1) * h j) := by
    refine Finset.sum_nbij (· + 1)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ _ k₂ _ heq ↦ by dsimp only at heq; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
      fun k _ ↦ by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring
  rw [hbij]
  rcases Nat.even_or_odd' m with ⟨μ, rfl | rfl⟩
  · rw [show (2 * μ - 1) / 2 + 1 = μ by omega, show 2 * μ / 2 = μ by omega]
  · rw [show (2 * μ + 1 - 1) / 2 + 1 = μ + 1 by omega, show (2 * μ + 1) / 2 = μ by omega,
      Finset.sum_Icc_succ_top (by omega)]
    rw [show -((((2 * μ + 1 : ℕ) : ℝ) + 1 - 2 * ((μ + 1 : ℕ) : ℝ)) *
      a (2 * (μ + 1) - 1) * h (μ + 1)) = 0 by push_cast; ring, add_zero]

private noncomputable def kcOdeEvenCoeff (κ 𝒬 : ℝ) (m : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ m / 2 - 1 then
    -(κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k - 1) - 𝒬 * a (2 * k) -
      κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1))
  else
    -((1 / 2 : ℝ) * (1 - (-1 : ℝ) ^ m) * (2 * κ * a (m - 2) - 𝒬 * a (m - 1) - 2 * κ * a m) +
      (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ m) * (κ * a (m - 1) - 𝒬 * a m))

private lemma sum_even_ode_coeff_eq {κ 𝒬 : ℝ} {m : ℕ} (hm : 1 ≤ m) (a h : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (m / 2), -((κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k - 1) -
        𝒬 * a (2 * k)) * h k)) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) * h k) =
      ∑ k ∈ Finset.Icc 1 (m / 2), kcOdeEvenCoeff κ 𝒬 m a k * h k := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rcases Nat.even_or_odd' m with ⟨μ, rfl | rfl⟩
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + 1 := ⟨μ - 1, by omega⟩
      rw [show 2 * (ν + 1) / 2 = ν + 1 by omega, show (2 * (ν + 1) - 1) / 2 = ν by omega,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← add_right_comm,
        ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [kcOdeEvenCoeff, show k ≤ 2 * (ν + 1) / 2 - 1 by
          simp only [Finset.mem_Icc] at hk; omega, ↓reduceIte]; ring
      · simp only [kcOdeEvenCoeff, show ¬(ν + 1 ≤ 2 * (ν + 1) / 2 - 1) by omega, ↓reduceIte]
        rw [show (-1 : ℝ) ^ (2 * (ν + 1)) = 1 by rw [pow_mul, neg_one_sq, one_pow],
          show 2 * (ν + 1) - 1 = 2 * ν + 1 by omega, show 2 * (ν + 1) = 2 * ν + 2 by omega]
        push_cast; ring
    · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + 1 := ⟨μ - 1, by omega⟩
      rw [show (2 * (ν + 1) + 1) / 2 = ν + 1 by omega,
        show (2 * (ν + 1) + 1 - 1) / 2 = ν + 1 by omega, ← Finset.sum_add_distrib,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [kcOdeEvenCoeff, show k ≤ (2 * (ν + 1) + 1) / 2 - 1 by
          simp only [Finset.mem_Icc] at hk; omega, ↓reduceIte]; ring
      · simp only [kcOdeEvenCoeff, show ¬(ν + 1 ≤ (2 * (ν + 1) + 1) / 2 - 1) by omega, ↓reduceIte]
        rw [show (-1 : ℝ) ^ (2 * (ν + 1) + 1) = -1 by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul],
          show 2 * (ν + 1) + 1 - 2 = 2 * ν + 1 by omega,
          show 2 * (ν + 1) + 1 - 1 = 2 * ν + 2 by omega,
          show 2 * (ν + 1) - 1 = 2 * ν + 1 by omega,
          show 2 * (ν + 1) + 1 = 2 * ν + 3 by omega,
          show 2 * (ν + 1) = 2 * ν + 2 by omega]; push_cast; ring

private lemma kcGenWPosCore_ode_residual (κ 𝒬 : ℝ) {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ) {r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    sphereFactor κ r * deriv (kcGenWPosCore κ 𝒬 m a) r -
      kcGenWPosCore κ 𝒬 m a r * kcGenWNeg κ 𝒬 m r -
      a 0 * (𝒬 ^ 2 + ((m : ℝ) + 1) ^ 2 * κ) =
      -(𝒬 - 𝒬 * a 0 - ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) * (sphereFactor κ r / r) +
      -(((m : ℝ) + 1) * κ * (((m : ℝ) + 1) * a 0 - a 1 - 1)) +
      -(κ * ((m : ℝ) * 𝒬 * a 0 - 𝒬 * a 1 - ∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k))) *
        (r / sphereFactor κ r) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        -(κ * (((m : ℝ) - 2 * (k : ℝ)) * a (2 * k) - 𝒬 * a (2 * k + 1) -
          ∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l))) *
          (r / sphereFactor κ r ^ (2 * k + 1))) +
      ∑ k ∈ Finset.Icc 1 (m / 2),
        kcOdeEvenCoeff κ 𝒬 m a k * (1 / sphereFactor κ r ^ (2 * k)) := by
  rw [(hasDerivAt_kcGenWPosCore m a hκ hr).deriv]; dsimp only [kcGenWPosCore]
  have hr_ne : r ≠ 0 := hr.1.ne'; have hf_ne := sphereFactor_ne_zero hκ hr
  have hsq := mul_sq_eq_one_sub_sq_sphereFactor hκ hr
  have hhead : sphereFactor κ r * (1 / (r ^ 2 * sphereFactor κ r)) -
      (-sphereFactor κ r / r + 𝒬 * a 0) * kcGenWNeg κ 𝒬 m r -
      a 0 * (𝒬 ^ 2 + ((m : ℝ) + 1) ^ 2 * κ) =
      (-𝒬 + 𝒬 * a 0) * (sphereFactor κ r / r) +
        (((m : ℝ) + 1) * κ - ((m : ℝ) + 1) ^ 2 * κ * a 0) -
        (m : ℝ) * κ * 𝒬 * a 0 * (r / sphereFactor κ r) := by
    rw [kcGenWNeg_def]
    have hfr : (-sphereFactor κ r / r) * (-sphereFactor κ r / r) = 1 / r ^ 2 - κ := by
      rw [show (-sphereFactor κ r / r) * (-sphereFactor κ r / r) = sphereFactor κ r ^ 2 / r ^ 2 by
        ring, sq_sphereFactor_of_mem_Ioo hκ hr]; field_simp
    have hsplit : (-sphereFactor κ r / r + 𝒬 * a 0) *
        (-sphereFactor κ r / r - 𝒬 + (m : ℝ) * κ * r / sphereFactor κ r) =
        (-sphereFactor κ r / r) * (-sphereFactor κ r / r) +
        (-sphereFactor κ r / r) * (-𝒬 + (m : ℝ) * κ * r / sphereFactor κ r) +
        𝒬 * a 0 * (-sphereFactor κ r / r - 𝒬 + (m : ℝ) * κ * r / sphereFactor κ r) := by ring
    rw [hsplit, hfr]; field_simp; ring
  have hodd_sum : sphereFactor κ r * (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * ((1 + (2 * (k : ℝ)) * κ * r ^ 2) / sphereFactor κ r ^ (2 * k + 3))) -
      (κ * ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1)) * kcGenWNeg κ 𝒬 m r =
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        (κ * (2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k + 2)) +
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k)) +
        κ * 𝒬 * a (2 * k + 1) * (r / sphereFactor κ r ^ (2 * k + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kcGenWNeg_def]
    have h1 : 1 + 2 * (k : ℝ) * κ * r ^ 2 = 1 + 2 * (k : ℝ) * (1 - sphereFactor κ r ^ 2) := by
      linear_combination 2 * (k : ℝ) * hsq
    have h2 : (κ * (a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1))) *
        ((m : ℝ) * κ * r / sphereFactor κ r) =
        (m : ℝ) * κ * a (2 * k + 1) * (1 - sphereFactor κ r ^ 2) /
          sphereFactor κ r ^ (2 * k + 2) := by rw [← hsq]; field_simp; ring
    rw [h1, show (κ * (a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1))) *
        (-sphereFactor κ r / r - 𝒬 + (m : ℝ) * κ * r / sphereFactor κ r) =
        (κ * (a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1))) * (-sphereFactor κ r / r - 𝒬) +
        (κ * (a (2 * k + 1) * r / sphereFactor κ r ^ (2 * k + 1))) *
          ((m : ℝ) * κ * r / sphereFactor κ r) by ring, h2]
    field_simp; ring
  have heven_sum : sphereFactor κ r * (∑ k ∈ Finset.Icc 1 (m / 2),
        a (2 * k) * ((2 * (k : ℝ)) * κ * r / sphereFactor κ r ^ (2 * k + 2))) -
      (∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k) / sphereFactor κ r ^ (2 * k)) *
        kcGenWNeg κ 𝒬 m r =
      ∑ k ∈ Finset.Icc 1 (m / 2),
        (a (2 * k) * (sphereFactor κ r / r) +
        κ * a (2 * k) * (∑ j ∈ Finset.range k, r / sphereFactor κ r ^ (2 * j + 1)) +
        𝒬 * a (2 * k) * (1 / sphereFactor κ r ^ (2 * k)) +
        κ * (2 * (k : ℝ) - (m : ℝ)) * a (2 * k) * (r / sphereFactor κ r ^ (2 * k + 1))) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [kcGenWNeg_def]
    have hodd := one_div_mul_pow_odd_sphereFactor hκ hr (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hodd
    have hpow : sphereFactor κ r ^ (2 * k) = sphereFactor κ r ^ (2 * k - 1) * sphereFactor κ r := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    have h1 : -(a (2 * k) / sphereFactor κ r ^ (2 * k)) * (-sphereFactor κ r / r) =
        a (2 * k) * (1 / (r * sphereFactor κ r ^ (2 * k - 1))) := by rw [hpow]; field_simp
    have hrem : sphereFactor κ r * (a (2 * k) * (2 * (k : ℝ) * κ * r /
          sphereFactor κ r ^ (2 * k + 2))) -
        (a (2 * k) / sphereFactor κ r ^ (2 * k)) * (-𝒬 + (m : ℝ) * κ * r / sphereFactor κ r) =
        𝒬 * a (2 * k) * (1 / sphereFactor κ r ^ (2 * k)) +
          κ * (2 * (k : ℝ) - (m : ℝ)) * a (2 * k) * (r / sphereFactor κ r ^ (2 * k + 1)) := by
      field_simp; ring
    linear_combination h1 + a (2 * k) * hodd + hrem
  have hs1 : (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        κ * (2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k + 2))) =
      κ * ∑ j ∈ Finset.Icc 1 (m / 2),
        -(((m : ℝ) + 1 - 2 * (j : ℝ)) * a (2 * j - 1) * (1 / sphereFactor κ r ^ (2 * j))) := by
    refine (Finset.sum_congr rfl fun (k : ℕ) _ ↦ show
      κ * (2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k + 2)) =
      κ * ((2 * (k : ℝ) + 1 - (m : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * (k + 1)))) by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring).trans ?_
    rw [← Finset.mul_sum, sum_range_odd_shift_even hm a (fun j ↦ 1 / sphereFactor κ r ^ (2 * j))]
  have hs2 : (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k))) =
      κ * ((m : ℝ) + 1) * a 1 + ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k)) := by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, pow_zero, div_one, mul_one]
  have hs3 : (∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        κ * 𝒬 * a (2 * k + 1) * (r / sphereFactor κ r ^ (2 * k + 1))) =
      κ * 𝒬 * a 1 * (r / sphereFactor κ r) + ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * 𝒬 * a (2 * k + 1) * (r / sphereFactor κ r ^ (2 * k + 1)) := by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    simp only [mul_zero, zero_add, pow_one]
  have hs4 : (∑ k ∈ Finset.Icc 1 (m / 2),
        κ * a (2 * k) * ∑ j ∈ Finset.range k, r / sphereFactor κ r ^ (2 * j + 1)) =
      κ * ((∑ k ∈ Finset.Icc 1 (m / 2), a (2 * k)) * (r / sphereFactor κ r) +
        ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          (∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l)) *
            (r / sphereFactor κ r ^ (2 * k + 1))) := by
    refine (Finset.sum_congr rfl fun k _ ↦ mul_assoc κ (a (2 * k)) _).trans ?_
    rw [← Finset.mul_sum,
      sum_even_double_odd_basis hm a (fun j ↦ r / sphereFactor κ r ^ (2 * j + 1))]
    simp only [mul_zero, zero_add, pow_one]
  have hs5 : (∑ k ∈ Finset.Icc 1 (m / 2),
        κ * (2 * (k : ℝ) - (m : ℝ)) * a (2 * k) * (r / sphereFactor κ r ^ (2 * k + 1))) =
      ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * (2 * (k : ℝ) - (m : ℝ)) * a (2 * k) * (r / sphereFactor κ r ^ (2 * k + 1)) := by
    symm
    refine Finset.sum_subset (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      fun k hk hnot ↦ by
        simp only [Finset.mem_Icc] at hk hnot; rw [show m = 2 * k by omega]; push_cast; ring
  have hev' : κ * (∑ j ∈ Finset.Icc 1 (m / 2),
        -(((m : ℝ) + 1 - 2 * (j : ℝ)) * a (2 * j - 1) * (1 / sphereFactor κ r ^ (2 * j)))) +
      (∑ k ∈ Finset.Icc 1 (m / 2), 𝒬 * a (2 * k) * (1 / sphereFactor κ r ^ (2 * k))) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * ((m : ℝ) + 1 - 2 * (k : ℝ)) * a (2 * k + 1) * (1 / sphereFactor κ r ^ (2 * k))) =
      ∑ k ∈ Finset.Icc 1 (m / 2), kcOdeEvenCoeff κ 𝒬 m a k * (1 / sphereFactor κ r ^ (2 * k)) := by
    rw [← sum_even_ode_coeff_eq (κ := κ) (𝒬 := 𝒬) hm a (fun k ↦ 1 / sphereFactor κ r ^ (2 * k))]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hodd' : (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * 𝒬 * a (2 * k + 1) * (r / sphereFactor κ r ^ (2 * k + 1))) +
      κ * (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        (∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l)) * (r / sphereFactor κ r ^ (2 * k + 1))) +
      (∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        κ * (2 * (k : ℝ) - (m : ℝ)) * a (2 * k) * (r / sphereFactor κ r ^ (2 * k + 1))) =
      ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
        -(κ * (((m : ℝ) - 2 * (k : ℝ)) * a (2 * k) - 𝒬 * a (2 * k + 1) -
          ∑ l ∈ Finset.Icc (k + 1) (m / 2), a (2 * l))) * (r / sphereFactor κ r ^ (2 * k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Finset.sum_add_distrib] at hodd_sum heven_sum
  rw [hs1, hs2, hs3] at hodd_sum
  rw [← Finset.sum_mul, hs4, hs5] at heven_sum
  linear_combination hhead + hodd_sum + heven_sum + hev' + hodd'

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sphereFactor_right_endpoint {κ : ℝ} (hκ : 0 < κ) : sphereFactor κ (1 / √κ) = 0 := by
  rw [sphereFactor_def, one_div, inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne',
    sub_self, Real.sqrt_zero]

private lemma basis_lin_indep_pow {κ : ℝ} (hκ : 0 < κ) :
    ∀ (n : ℕ) {c₀ : ℝ} {d : ℕ → ℝ},
      (∀ r ∈ Set.Ioo 0 (1 / √κ),
        c₀ + ∑ j ∈ Finset.Icc 1 n, d j * (r ^ (j % 2) / sphereFactor κ r ^ j) = 0) →
      c₀ = 0 ∧ ∀ j ∈ Finset.Icc 1 n, d j = 0
  | 0, c₀, _, h => by
    have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
    have h0 := h ((1 / √κ) / 2) ⟨half_pos hb, half_lt_self hb⟩
    simp only [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.sum_empty, add_zero] at h0
    exact ⟨h0, fun j hj ↦ by simp at hj⟩
  | n + 1, c₀, d, h => by
    let b : ℝ := 1 / √κ; have hb : 0 < b := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
    let F : ℝ → ℝ := fun r ↦ c₀ * sphereFactor κ r ^ (n + 1) +
      ((∑ j ∈ Finset.Icc 1 n, d j * r ^ (j % 2) * sphereFactor κ r ^ (n + 1 - j)) +
        d (n + 1) * r ^ ((n + 1) % 2))
    have hF_cont : Continuous F := by have := continuous_sphereFactor κ; fun_prop
    have hF_zero : ∀ r ∈ Set.Ioo 0 b, F r = 0 := fun r hr ↦ by
      have hf_ne := sphereFactor_ne_zero hκ hr
      have hmul := congr_arg (· * sphereFactor κ r ^ (n + 1)) (h r hr)
      rw [zero_mul, Finset.sum_Icc_succ_top (by omega), add_mul, add_mul, Finset.sum_mul] at hmul
      refine Eq.trans ?_ hmul
      dsimp only [F]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2
        rw [show sphereFactor κ r ^ (n + 1) =
          sphereFactor κ r ^ j * sphereFactor κ r ^ (n + 1 - j) by
          rw [← pow_add, Nat.add_sub_of_le hj_le]]; field_simp
      · field_simp
    have hFb : F b = 0 := tendsto_nhds_unique
      (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hb) fun r hr ↦ (hF_zero r hr).symm))
    dsimp only [F, b] at hFb
    rw [sphereFactor_right_endpoint hκ, zero_pow (by omega), mul_zero, zero_add,
      Finset.sum_eq_zero fun j hj ↦ by
        rw [zero_pow (by simp only [Finset.mem_Icc] at hj; omega), mul_zero], zero_add] at hFb
    have hdn1 : d (n + 1) = 0 := (mul_eq_zero.mp hFb).resolve_right (pow_ne_zero _ hb.ne')
    obtain ⟨hc₀, hd_prev⟩ := basis_lin_indep_pow hκ n (c₀ := c₀) (d := d) fun r hr ↦ by
      have hrr := h r hr
      rwa [Finset.sum_Icc_succ_top (by omega), hdn1, zero_mul, add_zero] at hrr
    refine ⟨hc₀, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
    · exact hdn1
    · exact hd_prev j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)

private lemma sum_Icc_odd_even_split {m : ℕ} (hm : 1 ≤ m) (F : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 m, F j) =
      F 1 + (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), F (2 * k + 1)) +
        ∑ k ∈ Finset.Icc 1 (m / 2), F (2 * k) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun j ↦ j % 2 = 1)]
  congr 1
  · have hodd : (∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = 1), F j) =
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1), F (2 * k + 1) := by
      symm
      refine Finset.sum_nbij (fun k ↦ 2 * k + 1)
        (fun k hk ↦ by
          simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ _ k₂ _ heq ↦ by dsimp only at heq; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
          exact ⟨j / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
        fun _ _ ↦ rfl
    rw [hodd, range_succ_eq_insert_Icc, Finset.sum_insert (by simp), mul_zero, zero_add]
  · symm
    refine Finset.sum_nbij (fun k ↦ 2 * k)
      (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega)
      (fun k₁ _ k₂ _ heq ↦ by dsimp only at heq; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
        exact ⟨j / 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      fun _ _ ↦ rfl

private lemma basis_lin_indep_full {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 1 ≤ m)
    {c_fr c₀ d₁ : ℝ} {d_odd d_even : ℕ → ℝ}
    (h : ∀ r ∈ Set.Ioo 0 (1 / √κ),
      c_fr * (sphereFactor κ r / r) + c₀ + d₁ * (r / sphereFactor κ r) +
        (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), d_odd k * (r / sphereFactor κ r ^ (2 * k + 1))) +
        (∑ k ∈ Finset.Icc 1 (m / 2), d_even k * (1 / sphereFactor κ r ^ (2 * k))) = 0) :
    c_fr = 0 ∧ c₀ = 0 ∧ d₁ = 0 ∧
      (∀ k ∈ Finset.Icc 1 ((m - 1) / 2), d_odd k = 0) ∧
      (∀ k ∈ Finset.Icc 1 (m / 2), d_even k = 0) := by
  let d : ℕ → ℝ := fun j ↦
    if j % 2 = 1 then (if j = 1 then d₁ else d_odd (j / 2)) else d_even (j / 2)
  have hsum_eq : ∀ r : ℝ,
      d₁ * (r / sphereFactor κ r) +
        (∑ k ∈ Finset.Icc 1 ((m - 1) / 2), d_odd k * (r / sphereFactor κ r ^ (2 * k + 1))) +
        (∑ k ∈ Finset.Icc 1 (m / 2), d_even k * (1 / sphereFactor κ r ^ (2 * k))) =
      ∑ j ∈ Finset.Icc 1 m, d j * (r ^ (j % 2) / sphereFactor κ r ^ j) := fun r ↦ by
    rw [sum_Icc_odd_even_split hm]; congr 1
    · congr 1
      · simp only [d, show 1 % 2 = 1 by decide, ↓reduceIte, pow_one]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        simp only [d, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte,
          show 2 * k + 1 ≠ 1 by omega, show (2 * k + 1) / 2 = k by omega, pow_one]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [d, show (2 * k) % 2 = 0 by omega, Nat.zero_ne_one, ↓reduceIte,
        show 2 * k / 2 = k by omega, pow_zero]
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hc_fr : c_fr = 0 := by
    let F0 : ℝ → ℝ := fun r ↦ c_fr * sphereFactor κ r +
      r * (c₀ + ∑ j ∈ Finset.Icc 1 m, d j * (r ^ (j % 2) / sphereFactor κ r ^ j))
    have hF0_cont : ContinuousAt F0 0 := by
      have hf := (continuous_sphereFactor κ).continuousAt (x := 0)
      have hf0 : sphereFactor κ 0 ≠ 0 := by simp
      refine (continuousAt_const.mul hf).add (continuousAt_id.mul (continuousAt_const.add ?_))
      exact continuousAt_finset_sum_aux _ fun j _ ↦ continuousAt_const.mul
        ((continuousAt_id.pow _).div (hf.pow j) (pow_ne_zero j hf0))
    have hF0_zero : ∀ r ∈ Set.Ioo 0 (1 / √κ), F0 r = 0 := fun r hr ↦ by
      have hr_ne : r ≠ 0 := hr.1.ne'
      have hrr : c_fr * (sphereFactor κ r / r) +
          (c₀ + ∑ j ∈ Finset.Icc 1 m, d j * (r ^ (j % 2) / sphereFactor κ r ^ j)) = 0 := by
        linarith [h r hr, hsum_eq r]
      have hmul := congr_arg (r * ·) hrr
      rw [mul_zero] at hmul; refine Eq.trans ?_ hmul; dsimp only [F0]; field_simp
    simpa [F0] using tendsto_nhds_unique (hF0_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun r hr ↦ (hF0_zero r hr).symm))
  obtain ⟨hc₀, hd_all⟩ := basis_lin_indep_pow hκ m (c₀ := c₀) (d := d) fun r hr ↦ by
    have hrr := h r hr; rw [hc_fr] at hrr; linarith [hsum_eq r]
  refine ⟨hc_fr, hc₀, by simpa [d] using hd_all 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩),
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hj := hd_all (2 * k + 1) (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    simpa [d, show (2 * k + 1) % 2 = 1 by omega, show k ≠ 0 by omega,
      show (2 * k + 1) / 2 = k by omega] using hj
  · have hj := hd_all (2 * k) (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    simpa [d, show (2 * k) % 2 = 0 by omega, show 2 * k / 2 = k by omega] using hj

/-- Forward generating-function ODE satisfaction: whenever `IsKCGeneratingCoeffSystem κ 𝒬 m a`
holds (`1 ≤ m`, `0 < κ`), `kcGenWPos` and `kcGenWNeg` satisfy the generating-function differential
equation on `(0, 1 / √κ)` for every `L : ℝ`. -/
theorem kcGenWPos_ode_of_isKCGeneratingCoeffSystem {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hsys : IsKCGeneratingCoeffSystem κ 𝒬 m a) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 m a) r =
        kcGenWPos κ L 𝒬 m a r * kcGenWNeg κ 𝒬 m r + kcGenEnergyGap κ L 𝒬 m (a 0) := by
  intro r hr
  have hc6 := kcGeneratingCoeff_cond_six hsys; obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hsys
  rw [kcGenWPos_eq_mul_core, deriv_const_mul_field, kcGenEnergyGap_def]; dsimp only
  have hres := kcGenWPosCore_ode_residual κ 𝒬 hm a hκ hr
  rw [hc6, show ((m : ℝ) + 1) * a 0 - a 1 - 1 = 0 by linarith, hc2,
    Finset.sum_eq_zero fun k hk ↦ by rw [hc3 k hk]; ring,
    Finset.sum_eq_zero fun k hk ↦ by
      dsimp only [kcOdeEvenCoeff]; split_ifs with hle
      · rw [hc4 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)]; ring
      · rw [hc5 (by simp only [Finset.mem_Icc] at hk; omega)]; ring] at hres
  linear_combination (2 * L + 3) * hres

/-- **ODE-to-linear-system equivalence**: for `1 ≤ m`, `0 < κ`, and `2 * L + 3 ≠ 0`, the general
`m`-member ansatz `(kcGenWPos, kcGenWNeg, kcGenEnergyGap)` satisfies the generating-function ODE
`f W_+' = W_+ W_- + (E₁ - E₀)` on `(0, 1 / √κ)` if and only if `a` satisfies the `(m + 1) × (m + 1)`
linear system `IsKCGeneratingCoeffSystem κ 𝒬 m a`. -/
theorem kcGenWPos_ode_iff_isKCGeneratingCoeffSystem {κ L 𝒬 : ℝ} {m : ℕ} {a : ℕ → ℝ}
    (hm : 1 ≤ m) (hκ : 0 < κ) (hL : 2 * L + 3 ≠ 0) :
    (∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 m a) r =
        kcGenWPos κ L 𝒬 m a r * kcGenWNeg κ 𝒬 m r + kcGenEnergyGap κ L 𝒬 m (a 0)) ↔
      IsKCGeneratingCoeffSystem κ 𝒬 m a := by
  refine ⟨fun hode ↦ ?_, kcGenWPos_ode_of_isKCGeneratingCoeffSystem hm hκ⟩
  obtain ⟨_, hc0, hd1, hdo, hde⟩ := basis_lin_indep_full hκ hm fun r hr ↦ by
    rw [← kcGenWPosCore_ode_residual κ 𝒬 hm a hκ hr]
    have hrr := hode r hr
    rw [kcGenWPos_eq_mul_core, deriv_const_mul_field, kcGenEnergyGap_def] at hrr; dsimp only at hrr
    exact (mul_eq_zero.mp (show (2 * L + 3) * _ = 0 by linarith)).resolve_left hL
  have hκ_ne : κ ≠ 0 := hκ.ne'; have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [isKCGeneratingCoeffSystem_iff]
  refine ⟨?_, (mul_eq_zero.mp (neg_eq_zero.mp hd1)).resolve_left hκ_ne,
    fun k hk ↦ (mul_eq_zero.mp (neg_eq_zero.mp (hdo k hk))).resolve_left hκ_ne,
    fun k hk ↦ ?_, fun hm2 ↦ ?_⟩
  · have h2 : ((m : ℝ) + 1) * a 0 - a 1 - 1 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero hm1_pos.ne' hκ_ne)
    linarith
  · have h := hde k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    simp only [kcOdeEvenCoeff, (Finset.mem_Icc.mp hk).2, ↓reduceIte] at h; linarith
  · have h := hde (m / 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [kcOdeEvenCoeff, show ¬(m / 2 ≤ m / 2 - 1) by omega, ↓reduceIte] at h; linarith

/-- Explicit generating-function ODE verification at `m = 1` on `(0, 1 / √κ)`. -/
theorem kcGenWPos_ode_one {κ L 𝒬 : ℝ} (hκ : 0 < κ) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 1 kcGenCoeffOne) r =
        kcGenWPos κ L 𝒬 1 kcGenCoeffOne r * kcGenWNeg κ 𝒬 1 r +
          kcGenEnergyGap κ L 𝒬 1 (kcGenCoeffOne 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem le_rfl hκ (isKCGeneratingCoeffSystem_one κ 𝒬)

/-- Explicit generating-function ODE verification at `m = 2` on `(0, 1 / √κ)` when `𝒬² + 3κ ≠ 0`. -/
theorem kcGenWPos_ode_two {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hd : 𝒬 ^ 2 + 3 * κ ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬)) r =
        kcGenWPos κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬) r * kcGenWNeg κ 𝒬 2 r +
          kcGenEnergyGap κ L 𝒬 2 (kcGenCoeffTwo κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_two hd)

/-- Explicit generating-function ODE verification at `m = 3` on `(0, 1 / √κ)` when
`𝒬² + 10κ ≠ 0`. -/
theorem kcGenWPos_ode_three {κ L 𝒬 : ℝ} (hκ : 0 < κ) (hd : 𝒬 ^ 2 + 10 * κ ≠ 0) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      sphereFactor κ r * deriv (kcGenWPos κ L 𝒬 3 (kcGenCoeffThree κ 𝒬)) r =
        kcGenWPos κ L 𝒬 3 (kcGenCoeffThree κ 𝒬) r * kcGenWNeg κ 𝒬 3 r +
          kcGenEnergyGap κ L 𝒬 3 (kcGenCoeffThree κ 𝒬 0) :=
  kcGenWPos_ode_of_isKCGeneratingCoeffSystem (by decide) hκ (isKCGeneratingCoeffSystem_three hd)

/-- Closed-form ground-state energy
`E₀ = (1 / 4) (-𝒬² ((2L + 3) a₀ + 1)² + (m + 1)² κ ((2L + 3) a₀ - 1)²)` of the `m`-member
extended spherical Kepler–Coulomb potential in terms of `a₀`. -/
noncomputable def kcGenEnergy₀ (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-𝒬 ^ 2 * ((2 * L + 3) * a₀ + 1) ^ 2 +
    ((m : ℝ) + 1) ^ 2 * κ * ((2 * L + 3) * a₀ - 1) ^ 2)

/-- Definitional unfolding of `kcGenEnergy₀`. -/
theorem kcGenEnergy₀_def (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) :
    kcGenEnergy₀ κ L 𝒬 m a₀ = (1 / 4 : ℝ) * (-𝒬 ^ 2 * ((2 * L + 3) * a₀ + 1) ^ 2 +
      ((m : ℝ) + 1) ^ 2 * κ * ((2 * L + 3) * a₀ - 1) ^ 2) := by rfl

/-- Closed-form first-excited-state energy
`E₁ = (1 / 4) (-𝒬² ((2L + 3) a₀ - 1)² + (m + 1)² κ ((2L + 3) a₀ + 1)²)` of the `m`-member
extended spherical Kepler–Coulomb potential in terms of `a₀`. -/
noncomputable def kcGenEnergy₁ (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-𝒬 ^ 2 * ((2 * L + 3) * a₀ - 1) ^ 2 +
    ((m : ℝ) + 1) ^ 2 * κ * ((2 * L + 3) * a₀ + 1) ^ 2)

/-- Definitional unfolding of `kcGenEnergy₁`. -/
theorem kcGenEnergy₁_def (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) :
    kcGenEnergy₁ κ L 𝒬 m a₀ = (1 / 4 : ℝ) * (-𝒬 ^ 2 * ((2 * L + 3) * a₀ - 1) ^ 2 +
      ((m : ℝ) + 1) ^ 2 * κ * ((2 * L + 3) * a₀ + 1) ^ 2) := by rfl

/-- Exact energy difference `kcGenEnergy₁ - kcGenEnergy₀ = kcGenEnergyGap`. -/
theorem kcGenEnergy₁_sub_kcGenEnergy₀ (κ L 𝒬 : ℝ) (m : ℕ) (a₀ : ℝ) :
    kcGenEnergy₁ κ L 𝒬 m a₀ - kcGenEnergy₀ κ L 𝒬 m a₀ = kcGenEnergyGap κ L 𝒬 m a₀ := by
  rw [kcGenEnergy₁_def, kcGenEnergy₀_def, kcGenEnergyGap_def]; ring

/-- Strict energy ordering `kcGenEnergy₀ < kcGenEnergy₁` whenever `0 < κ`, `-(3 / 2) < L`, and
`0 < a₀`. -/
theorem kcGenEnergy₀_lt_kcGenEnergy₁ {κ L 𝒬 a₀ : ℝ} {m : ℕ}
    (hκ : 0 < κ) (hL : -(3 / 2 : ℝ) < L) (ha₀ : 0 < a₀) :
    kcGenEnergy₀ κ L 𝒬 m a₀ < kcGenEnergy₁ κ L 𝒬 m a₀ := by
  have hgap : 0 < kcGenEnergyGap κ L 𝒬 m a₀ := by
    rw [kcGenEnergyGap_def]
    have h2L3 : 0 < 2 * L + 3 := by linarith
    positivity
  linarith [kcGenEnergy₁_sub_kcGenEnergy₀ κ L 𝒬 m a₀]

end Papers.arxiv_2206_01033
