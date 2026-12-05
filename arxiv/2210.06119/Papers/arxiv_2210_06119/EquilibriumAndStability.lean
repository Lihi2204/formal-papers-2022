/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Data.Real.Sign
public import Papers.arxiv_2210_06119.BenchmarkNetworks
public import Papers.arxiv_2210_06119.ReactionNetworks

import PaperLib.Analysis.ODE.LinearInstability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equilibrium Uniqueness, Jacobian Linearization, and Routh--Hurwitz Stability Trichotomies

Positive equilibrium uniqueness, Jacobian linearization, cubic characteristic polynomial
invariants, Routh--Hurwitz stability trichotomies, and benchmark vertical Andronov--Hopf
bifurcations for Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular
mass-action system with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized in
standard Lean axioms.

- **Unique positive equilibrium**: `Papers.arxiv_2210_06119.posEquilibrium`, product and balance
  identities, `x^* - y^* + z^* = 0 ↔ κ_1 = κ_2 + κ_3`, and uniqueness in both `posOrthant3` and
  `nonnegOrthant3` (no boundary equilibria).
- **Jacobian and characteristic polynomial**: `Papers.arxiv_2210_06119.jacobianAtPosEquil`,
  Fréchet
  differentiability, `charpolyCoeffA2`, `charpolyCoeffA1`, `charpolyCoeffA0`, `hopfFreq`, negative
  real eigenvalue existence, and `\mathrm{sgn}(a_2 a_1 - a_0) = \mathrm{sgn}(κ_1 - κ_2 - κ_3)`.
- **Routh--Hurwitz trichotomy `(a), (b), (c)`**: Hurwitz stability, local exponential decay, and
  `ODE.IsLocallyAsymptoticallyStable` for `κ_2 + κ_3 < κ_1`; critical factorization
  `(X + C a_2)(X^2 + C (2 κ_2 κ_4))` with roots `-a_2` and `± i \sqrt{2 κ_2 κ_4}` at
  `κ_1 = κ_2 + κ_3`; and open right half-plane eigenvalues with `¬ ODE.IsLyapunovStable` for
  `κ_1 < κ_2 + κ_3`.
- **Section 2 bifurcation examples**: stability trichotomies for the nine-reaction May--Leonard
  system (`mayLeonardJacobian`) and the five-reaction non-bimolecular rank-`2` Lotka extension
  (`extendedLotkaNetwork`, `extendedLotkaField`).

## Main declarations

- `Papers.arxiv_2210_06119.posEquilibrium`,
  `Papers.arxiv_2210_06119.verticalHopfField_posEquilibrium`,
  `Papers.arxiv_2210_06119.posEquilibrium_zero_sub_one_add_two_eq_zero_iff`,
  `Papers.arxiv_2210_06119.mem_posOrthant3_and_verticalHopfField_eq_zero_iff`,
  `Papers.arxiv_2210_06119.mem_nonnegOrthant3_and_verticalHopfField_eq_zero_iff`,
  `Papers.arxiv_2210_06119.existsUnique_posOrthant3_verticalHopfField_eq_zero`.
- `Papers.arxiv_2210_06119.jacobianAtPosEquil`,
  `Papers.arxiv_2210_06119.hasFDerivAt_verticalHopfField_posEquilibrium`,
  `Papers.arxiv_2210_06119.charpolyCoeffA2`, `Papers.arxiv_2210_06119.charpolyCoeffA1`,
  `Papers.arxiv_2210_06119.charpolyCoeffA0`, `Papers.arxiv_2210_06119.hopfFreq`,
  `Papers.arxiv_2210_06119.charpoly_jacobianAtPosEquil`,
  `Papers.arxiv_2210_06119.routhDiff_jacobianAtPosEquil`,
  `Papers.arxiv_2210_06119.sign_routhDiff_eq_sign`.
- `Papers.arxiv_2210_06119.isHurwitzStable_jacobianAtPosEquil_iff`,
  `Papers.arxiv_2210_06119.exists_ball_localExpDecay_posEquilibrium_of_gt`,
  `Papers.arxiv_2210_06119.isLocallyAsymptoticallyStable_posEquilibrium_of_gt`,
  `Papers.arxiv_2210_06119.charpoly_jacobianAtPosEquil_of_eq`,
  `Papers.arxiv_2210_06119.aeval_charpoly_jacobianAtPosEquil_eq_zero_iff_of_eq`,
  `Papers.arxiv_2210_06119.exists_neg_real_and_two_pos_re_eigenvalues_of_lt`,
  `Papers.arxiv_2210_06119.not_isLyapunovStable_posEquilibrium_of_lt`.
- `Papers.arxiv_2210_06119.mayLeonardJacobian`,
  `Papers.arxiv_2210_06119.charpoly_mayLeonardJacobian`,
  `Papers.arxiv_2210_06119.isLocallyAsymptoticallyStable_mayLeonard_of_lt`,
  `Papers.arxiv_2210_06119.aeval_charpoly_mayLeonardJacobian_eq_zero_iff_of_eq`,
  `Papers.arxiv_2210_06119.not_isLyapunovStable_mayLeonard_of_gt`.
- `Papers.arxiv_2210_06119.extendedLotkaNetwork`, `Papers.arxiv_2210_06119.extendedLotkaField`,
  `Papers.arxiv_2210_06119.extendedLotkaEquilibrium`,
  `Papers.arxiv_2210_06119.extendedLotkaJacobian`,
  `Papers.arxiv_2210_06119.isLocallyAsymptoticallyStable_extendedLotka_of_lt`,
  `Papers.arxiv_2210_06119.extendedLotkaField_eq_lotkaField_of_eq`,
  `Papers.arxiv_2210_06119.not_isLyapunovStable_extendedLotka_of_gt`.

## Source correspondence

- `sections/3_analysis.tex` (`lines 6–23`, the exceptional ODE): `posEquilibrium`,
  `mem_posOrthant3_and_verticalHopfField_eq_zero_iff`,
  `mem_nonnegOrthant3_and_verticalHopfField_eq_zero_iff`, `jacobianAtPosEquil`,
  `charpoly_jacobianAtPosEquil`, `exists_neg_real_eigenvalue_jacobianAtPosEquil`,
  `routhDiff_jacobianAtPosEquil`, `sign_routhDiff_eq_sign`,
  `isLocallyAsymptoticallyStable_posEquilibrium_of_gt`,
  `aeval_charpoly_jacobianAtPosEquil_eq_zero_iff_of_eq`,
  `not_isLyapunovStable_posEquilibrium_of_lt`.
- `sections/2_context.tex` (`lines 11–19`, the nine-reaction May--Leonard system):
  `extendedLotkaNetwork`,
  `extendedLotkaField`, `not_isBimolecular_extendedLotkaNetwork`,
  `stoichiometricRank_extendedLotkaNetwork`, `isLocallyAsymptoticallyStable_extendedLotka_of_lt`,
  `not_isLyapunovStable_extendedLotka_of_gt`, `mayLeonardJacobian`,
  `isLocallyAsymptoticallyStable_mayLeonard_of_lt`,
  `aeval_charpoly_mayLeonardJacobian_eq_zero_iff_of_eq`, `not_isLyapunovStable_mayLeonard_of_gt`.
-/

@[expose] public section

open Filter Matrix Metric ODE ODE.MassActionNetwork Polynomial Set
open scoped Topology

open ODE

namespace Papers.arxiv_2210_06119

/-! ## 1. Unique Positive Equilibrium of the Exceptional System -/

/-- The unique positive equilibrium `(x^*, y^*, z^*)` of `verticalHopfField κ`, with coordinates
`(\sqrt{κ_3 κ_4 / (κ_1 κ_2)}, \sqrt{κ_1 κ_4 / (κ_2 κ_3)}, \sqrt{κ_2 κ_4 / (κ_1 κ_3)})`. -/
noncomputable def posEquilibrium (κ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)), Real.sqrt (κ 0 * κ 3 / (κ 1 * κ 2)),
    Real.sqrt (κ 1 * κ 3 / (κ 0 * κ 2))]

theorem posEquilibrium_def (κ : Fin 4 → ℝ) : posEquilibrium κ =
  ![Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)), Real.sqrt (κ 0 * κ 3 / (κ 1 * κ 2)),
    Real.sqrt (κ 1 * κ 3 / (κ 0 * κ 2))] := rfl
@[simp, grind =] theorem posEquilibrium_apply_zero (κ : Fin 4 → ℝ) :
    posEquilibrium κ 0 = Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)) := rfl
@[simp, grind =] theorem posEquilibrium_apply_one (κ : Fin 4 → ℝ) :
    posEquilibrium κ 1 = Real.sqrt (κ 0 * κ 3 / (κ 1 * κ 2)) := rfl
@[simp, grind =] theorem posEquilibrium_apply_two (κ : Fin 4 → ℝ) :
    posEquilibrium κ 2 = Real.sqrt (κ 1 * κ 3 / (κ 0 * κ 2)) := rfl

/-- When all four rate constants are positive, `posEquilibrium κ` lies in `posOrthant3`. -/
theorem posEquilibrium_mem_posOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ ∈ posOrthant3 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3
  intro i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, posEquilibrium_apply_zero,
      posEquilibrium_apply_one, posEquilibrium_apply_two, Real.sqrt_pos] <;> positivity

/-- When all four rate constants are positive, `posEquilibrium κ` lies in `nonnegOrthant3`. -/
theorem posEquilibrium_mem_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ ∈ nonnegOrthant3 :=
  posOrthant3_subset_nonnegOrthant3 (posEquilibrium_mem_posOrthant3 hκ)

private lemma sqrt_div_mul_sqrt_div {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : Real.sqrt (a * d / (b * c)) * Real.sqrt (b * d / (c * a)) = d / c := by
  rw [← Real.sqrt_mul (by positivity),
    show (a * d / (b * c)) * (b * d / (c * a)) = (d / c) ^ 2 by field_simp [ha.ne', hb.ne', hc.ne'],
    Real.sqrt_sq (by positivity)]

/-- Pairwise product `x^* y^* = κ_4 / κ_2` for `posEquilibrium κ` under positive rates. -/
theorem posEquilibrium_zero_mul_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ 0 * posEquilibrium κ 1 = κ 3 / κ 1 := by
  simpa [mul_comm (κ 1) (κ 2)] using sqrt_div_mul_sqrt_div (hκ 2) (hκ 0) (hκ 1) (hκ 3)

/-- Pairwise product `y^* z^* = κ_4 / κ_3` for `posEquilibrium κ` under positive rates. -/
theorem posEquilibrium_one_mul_two {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ 1 * posEquilibrium κ 2 = κ 3 / κ 2 := by
  simpa [mul_comm (κ 2) (κ 0)] using sqrt_div_mul_sqrt_div (hκ 0) (hκ 1) (hκ 2) (hκ 3)

/-- Pairwise product `x^* z^* = κ_4 / κ_1` for `posEquilibrium κ` under positive rates. -/
theorem posEquilibrium_zero_mul_two {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ 0 * posEquilibrium κ 2 = κ 3 / κ 0 := by
  simpa [mul_comm (κ 0) (κ 1), mul_comm (κ 0) (κ 2)] using
    sqrt_div_mul_sqrt_div (hκ 2) (hκ 1) (hκ 0) (hκ 3)

private lemma rate_balance_of_mul_eq {a b x u v c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (hu : x * u = c / a) (hv : x * v = c / b) : a * u = b * v :=
  mul_left_cancel₀ hx <| calc
    x * (a * u) = a * (x * u) := by ring
    _ = b * (x * v) := by rw [hu, hv, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
    _ = x * (b * v) := by ring

private lemma mul_posEquilibrium_two_eq_mul_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    κ 0 * posEquilibrium κ 2 = κ 1 * posEquilibrium κ 1 :=
  rate_balance_of_mul_eq (hκ 0).ne' (hκ 1).ne' (posEquilibrium_mem_posOrthant3 hκ 0).ne'
    (posEquilibrium_zero_mul_two hκ) (posEquilibrium_zero_mul_one hκ)
private lemma mul_posEquilibrium_zero_eq_mul_two {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    κ 1 * posEquilibrium κ 0 = κ 2 * posEquilibrium κ 2 :=
  rate_balance_of_mul_eq (hκ 1).ne' (hκ 2).ne' (posEquilibrium_mem_posOrthant3 hκ 1).ne'
    (by rw [mul_comm]; exact posEquilibrium_zero_mul_one hκ) (posEquilibrium_one_mul_two hκ)
private lemma mul_posEquilibrium_zero_eq_mul_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    κ 0 * posEquilibrium κ 0 = κ 2 * posEquilibrium κ 1 :=
  rate_balance_of_mul_eq (hκ 0).ne' (hκ 2).ne' (posEquilibrium_mem_posOrthant3 hκ 2).ne'
    (by rw [mul_comm]; exact posEquilibrium_zero_mul_two hκ)
    (by rw [mul_comm]; exact posEquilibrium_one_mul_two hκ)

/-- The alternating equilibrium coordinate sum `x^* - y^* + z^*` vanishes iff `κ_1 = κ_2 + κ_3`. -/
theorem posEquilibrium_zero_sub_one_add_two_eq_zero_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    posEquilibrium κ 0 - posEquilibrium κ 1 + posEquilibrium κ 2 = 0 ↔ κ 0 = κ 1 + κ 2 := by
  have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  have hprod : (posEquilibrium κ 0 - posEquilibrium κ 1 + posEquilibrium κ 2) *
      posEquilibrium κ 1 = (κ 3 / (κ 1 * κ 2)) * (κ 1 + κ 2 - κ 0) := by
    have hy_sq : posEquilibrium κ 1 ^ 2 = κ 0 * κ 3 / (κ 1 * κ 2) := by
      rw [posEquilibrium_apply_one, Real.sq_sqrt (by have := hκ 0; positivity)]
    linear_combination posEquilibrium_zero_mul_one hκ - hy_sq + posEquilibrium_one_mul_two hκ +
      (by field_simp [h1.ne', h2.ne']; ring : κ 3 / κ 1 - κ 0 * κ 3 / (κ 1 * κ 2) + κ 3 / κ 2 =
        (κ 3 / (κ 1 * κ 2)) * (κ 1 + κ 2 - κ 0))
  rw [← mul_eq_zero_iff_right (posEquilibrium_mem_posOrthant3 hκ 1).ne', hprod,
    mul_eq_zero_iff_left (div_pos h3 (mul_pos h1 h2)).ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `κ_1 = κ_2 + κ_3`, `posEquilibrium κ` satisfies `x^* - y^* + z^* = 0`. -/
theorem posEquilibrium_zero_sub_one_add_two_of_eq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 0 = κ 1 + κ 2) : posEquilibrium κ 0 - posEquilibrium κ 1 + posEquilibrium κ 2 = 0 :=
  (posEquilibrium_zero_sub_one_add_two_eq_zero_iff hκ).mpr h

/-- `posEquilibrium κ` is an equilibrium of `verticalHopfField κ` when `∀ i, 0 < κ i`. -/
theorem verticalHopfField_posEquilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    verticalHopfField κ (posEquilibrium κ) = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, verticalHopfField_apply_zero, Pi.zero_apply,
      mul_posEquilibrium_two_eq_mul_one hκ, sub_self, mul_zero]
  · simp only [Fin.mk_one, verticalHopfField_apply_one, Pi.zero_apply,
      mul_posEquilibrium_zero_eq_mul_two hκ, sub_self, mul_zero]
  · simp only [Fin.reduceFinMk, verticalHopfField_apply_two, Pi.zero_apply]
    linear_combination -κ 2 * posEquilibrium_one_mul_two hκ -
      κ 0 * posEquilibrium_zero_mul_two hκ - mul_div_cancel₀ (κ 3) (hκ 2).ne' -
      mul_div_cancel₀ (κ 3) (hκ 0).ne'

/-- In `nonnegOrthant3`, `posEquilibrium κ` is the **only** equilibrium of `verticalHopfField κ`
under positive rate constants (no boundary equilibria exist). -/
theorem mem_nonnegOrthant3_and_verticalHopfField_eq_zero_iff {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) {x : Fin 3 → ℝ} :
    x ∈ nonnegOrthant3 ∧ verticalHopfField κ x = 0 ↔ x = posEquilibrium κ := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  refine ⟨?_, fun h ↦ h ▸ ⟨posEquilibrium_mem_nonnegOrthant3 hκ,
    verticalHopfField_posEquilibrium hκ⟩⟩
  rintro ⟨hnn, heq⟩
  have e0 : x 0 * (κ 0 * x 2 - κ 1 * x 1) = 0 := by simpa using congrFun heq 0
  have e1 : x 1 * (κ 1 * x 0 - κ 2 * x 2) = 0 := by simpa using congrFun heq 1
  have e2 : x 2 * (-κ 2 * x 1 - κ 0 * x 0) + 2 * κ 3 = 0 := by simpa using congrFun heq 2
  have hx2_ne : x 2 ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_add] at e2; linarith
  have hx2_pos : 0 < x 2 := lt_of_le_of_ne (hnn 2) hx2_ne.symm
  have hx0_ne : x 0 ≠ 0 := fun h ↦ by
    rw [h] at e1 e2
    exact (mul_eq_zero.mp e1).elim (fun h1' ↦ by rw [h1'] at e2; linarith) fun _ ↦ by nlinarith
  have b0 : κ 0 * x 2 = κ 1 * x 1 := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left hx0_ne)
  have hx1_pos : 0 < x 1 := by nlinarith
  have b1 : κ 1 * x 0 = κ 2 * x 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hx1_pos.ne')
  have hz_prod : κ 0 * κ 2 * x 2 ^ 2 = κ 1 * κ 3 := by
    linear_combination (-κ 1 * e2 + κ 2 * x 2 * b0 - κ 0 * x 2 * b1) / 2
  have hz_sq : x 2 ^ 2 = κ 1 * κ 3 / (κ 0 * κ 2) :=
    eq_div_of_mul_eq (mul_pos h0 h2).ne' (by linarith)
  have hx_sq : x 0 ^ 2 = κ 2 * κ 3 / (κ 0 * κ 1) := eq_div_of_mul_eq (mul_pos h0 h1).ne' <|
    mul_left_cancel₀ h1.ne'
      (by linear_combination κ 0 * (κ 1 * x 0 + κ 2 * x 2) * b1 + κ 2 * hz_prod)
  have hy_sq : x 1 ^ 2 = κ 0 * κ 3 / (κ 1 * κ 2) := eq_div_of_mul_eq (mul_pos h1 h2).ne' <|
    mul_left_cancel₀ h1.ne'
      (by linear_combination -κ 2 * (κ 1 * x 1 + κ 0 * x 2) * b0 + κ 0 * hz_prod)
  ext i; fin_cases i
  · rw [Fin.zero_eta, posEquilibrium_apply_zero, ← hx_sq, Real.sqrt_sq (hnn 0)]
  · rw [Fin.mk_one, posEquilibrium_apply_one, ← hy_sq, Real.sqrt_sq (hnn 1)]
  · simp only [Fin.reduceFinMk, posEquilibrium_apply_two, ← hz_sq, Real.sqrt_sq (hnn 2)]

/-- Bidirectional characterization of the unique positive equilibrium of `verticalHopfField κ`. -/
theorem mem_posOrthant3_and_verticalHopfField_eq_zero_iff {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) {x : Fin 3 → ℝ} :
    x ∈ posOrthant3 ∧ verticalHopfField κ x = 0 ↔ x = posEquilibrium κ :=
  ⟨fun ⟨hpos, heq⟩ ↦ (mem_nonnegOrthant3_and_verticalHopfField_eq_zero_iff hκ).mp
      ⟨posOrthant3_subset_nonnegOrthant3 hpos, heq⟩,
   fun h ↦ h ▸ ⟨posEquilibrium_mem_posOrthant3 hκ, verticalHopfField_posEquilibrium hκ⟩⟩

/-- Existence and uniqueness of the positive equilibrium of `verticalHopfField κ` in
`posOrthant3`. -/
theorem existsUnique_posOrthant3_verticalHopfField_eq_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    ∃! x : Fin 3 → ℝ, x ∈ posOrthant3 ∧ verticalHopfField κ x = 0 :=
  ⟨posEquilibrium κ, (mem_posOrthant3_and_verticalHopfField_eq_zero_iff hκ).mpr rfl,
    fun _ hx ↦ (mem_posOrthant3_and_verticalHopfField_eq_zero_iff hκ).mp hx⟩

/-! ## 2. Jacobian Matrix, Characteristic Polynomial, and Routh--Hurwitz Sign Identity -/

/-- Explicit `3 × 3` Jacobian matrix `J` of `verticalHopfField κ` at `posEquilibrium κ`. -/
noncomputable def jacobianAtPosEquil (κ : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -κ 1 * posEquilibrium κ 0, κ 0 * posEquilibrium κ 0],
    ![κ 1 * posEquilibrium κ 1, 0, -κ 2 * posEquilibrium κ 1],
    ![-κ 0 * posEquilibrium κ 2, -κ 2 * posEquilibrium κ 2,
      -κ 2 * posEquilibrium κ 1 - κ 0 * posEquilibrium κ 0]]
theorem jacobianAtPosEquil_def (κ : Fin 4 → ℝ) : jacobianAtPosEquil κ =
  Matrix.of ![![0, -κ 1 * posEquilibrium κ 0, κ 0 * posEquilibrium κ 0],
    ![κ 1 * posEquilibrium κ 1, 0, -κ 2 * posEquilibrium κ 1],
    ![-κ 0 * posEquilibrium κ 2, -κ 2 * posEquilibrium κ 2,
      -κ 2 * posEquilibrium κ 1 - κ 0 * posEquilibrium κ 0]] := rfl

private lemma hasFDerivAt_coord_quad {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} (i j k : Fin n) (c a b d : ℝ)
    (hf : ∀ y : Fin n → ℝ, f y i = y i * (c + a * y j + b * y k) + d)
    (hent : ∀ v : Fin n → ℝ,
      (c + a * x₀ j + b * x₀ k) * v i + x₀ i * (a * v j + b * v k) = (J *ᵥ v) i) :
    HasFDerivAt (fun y ↦ f y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (Matrix.toLin' J).toContinuousLinearMap) x₀ := by
  have hp (m : Fin n) : HasFDerivAt (fun y : Fin n → ℝ ↦ y m)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m).hasFDerivAt (x := x₀)
  refine (((hp i).fun_mul (((hasFDerivAt_const c x₀).fun_add
    ((hp j).const_mul a)).fun_add ((hp k).const_mul b))).add_const d).congr_of_eventuallyEq
      (Eventually.of_forall hf) |>.congr_fderiv ?_
  ext v
  simpa only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    smul_eq_mul, zero_add, add_comm (x₀ i * _)] using hent v

/-- Fréchet derivative of `verticalHopfField κ` at `posEquilibrium κ` under positive rates. -/
theorem hasFDerivAt_verticalHopfField_posEquilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    HasFDerivAt (verticalHopfField κ)
      (Matrix.toLin' (jacobianAtPosEquil κ)).toContinuousLinearMap (posEquilibrium κ) := by
  have hb0 : 0 + κ 0 * posEquilibrium κ 2 + -κ 1 * posEquilibrium κ 1 = 0 := by
    linarith [mul_posEquilibrium_two_eq_mul_one hκ]
  have hb1 : 0 + κ 1 * posEquilibrium κ 0 + -κ 2 * posEquilibrium κ 2 = 0 := by
    linarith [mul_posEquilibrium_zero_eq_mul_two hκ]
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · exact hasFDerivAt_coord_quad 0 2 1 0 (κ 0) (-κ 1) 0
      (fun y ↦ by simp only [verticalHopfField_apply_zero]; ring) fun v ↦ by
        rw [hb0, zero_mul, zero_add, jacobianAtPosEquil_def]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val]; ring
  · exact hasFDerivAt_coord_quad 1 0 2 0 (κ 1) (-κ 2) 0
      (fun y ↦ by simp only [verticalHopfField_apply_one]; ring) fun v ↦ by
        rw [hb1, zero_mul, zero_add, jacobianAtPosEquil_def]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val]; ring
  · exact hasFDerivAt_coord_quad 2 1 0 0 (-κ 2) (-κ 0) (2 * κ 3)
      (fun y ↦ by simp only [verticalHopfField_apply_two]; ring) fun v ↦ by
        rw [jacobianAtPosEquil_def]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val]; ring

/-- Quadratic coefficient `a_2 = 2 \sqrt{κ_1 κ_3 κ_4 / κ_2}` of `jacobianAtPosEquil κ`. -/
noncomputable def charpolyCoeffA2 (κ : Fin 4 → ℝ) : ℝ := 2 * Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1)
theorem charpolyCoeffA2_def (κ : Fin 4 → ℝ) :
    charpolyCoeffA2 κ = 2 * Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1) := rfl

/-- Linear coefficient `a_1 = (κ_1 + κ_2 - κ_3) κ_4` of `jacobianAtPosEquil κ`. -/
def charpolyCoeffA1 (κ : Fin 4 → ℝ) : ℝ := (κ 0 + κ 1 - κ 2) * κ 3
theorem charpolyCoeffA1_def (κ : Fin 4 → ℝ) : charpolyCoeffA1 κ = (κ 0 + κ 1 - κ 2) * κ 3 := rfl

/-- Constant coefficient `a_0 = 4 \sqrt{κ_1 κ_2 κ_3 κ_4^3}` of `jacobianAtPosEquil κ`. -/
noncomputable def charpolyCoeffA0 (κ : Fin 4 → ℝ) : ℝ := 4 * Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3)
theorem charpolyCoeffA0_def (κ : Fin 4 → ℝ) :
    charpolyCoeffA0 κ = 4 * Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3) := rfl

/-- Critical Andronov--Hopf angular frequency `ω = \sqrt{2 κ_2 κ_4}` on `κ_1 = κ_2 + κ_3`. -/
noncomputable def hopfFreq (κ : Fin 4 → ℝ) : ℝ := Real.sqrt (2 * κ 1 * κ 3)
theorem hopfFreq_def (κ : Fin 4 → ℝ) : hopfFreq κ = Real.sqrt (2 * κ 1 * κ 3) := rfl

/-- `hopfFreq κ` is strictly positive when `∀ i, 0 < κ i`. -/
theorem hopfFreq_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) : 0 < hopfFreq κ := by
  have h1 := hκ 1; have h3 := hκ 3; exact Real.sqrt_pos.mpr (by positivity)

/-- Square identity `(hopfFreq κ)^2 = 2 κ_2 κ_4` when `∀ i, 0 < κ i`. -/
theorem hopfFreq_sq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) : hopfFreq κ ^ 2 = 2 * κ 1 * κ 3 := by
  have h1 := hκ 1; have h3 := hκ 3; exact Real.sq_sqrt (by positivity)

private lemma rate_zero_mul_posEquilibrium_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    κ 0 * posEquilibrium κ 0 = Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1) := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  rw [posEquilibrium_apply_zero]; nth_rw 1 [← Real.sqrt_sq h0.le]
  rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [h0.ne', h1.ne']

/-- Trace identity `(jacobianAtPosEquil κ).trace = -charpolyCoeffA2 κ` under positive rates. -/
theorem trace_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (jacobianAtPosEquil κ).trace = -charpolyCoeffA2 κ := by
  rw [Matrix.trace_fin_three, jacobianAtPosEquil_def, charpolyCoeffA2_def]
  simp only [Matrix.of_apply, Matrix.cons_val, zero_add]
  linear_combination (mul_posEquilibrium_zero_eq_mul_one hκ) -
    2 * rate_zero_mul_posEquilibrium_zero hκ

/-- Second principal minor sum `(jacobianAtPosEquil κ).principalMinorSum 2 = charpolyCoeffA1 κ`
under positive rates. -/
theorem principalMinorSum_two_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (jacobianAtPosEquil κ).principalMinorSum 2 = charpolyCoeffA1 κ := by
  have hm : (jacobianAtPosEquil κ).principalMinorSum 2 =
      κ 1 ^ 2 * (posEquilibrium κ 0 * posEquilibrium κ 1) +
        κ 0 ^ 2 * (posEquilibrium κ 0 * posEquilibrium κ 2) -
        κ 2 ^ 2 * (posEquilibrium κ 1 * posEquilibrium κ 2) := by
    rw [Matrix.principalMinorSum_two_fin_three, jacobianAtPosEquil_def]
    simp only [Matrix.of_apply, Matrix.cons_val]; ring
  rw [hm, posEquilibrium_zero_mul_one hκ, posEquilibrium_zero_mul_two hκ,
    posEquilibrium_one_mul_two hκ, charpolyCoeffA1_def]
  field_simp [(hκ 0).ne', (hκ 1).ne', (hκ 2).ne']; ring

/-- Determinant `(jacobianAtPosEquil κ).det = -charpolyCoeffA0 κ` under positive rates. -/
theorem det_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (jacobianAtPosEquil κ).det = -charpolyCoeffA0 κ := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  have hs0 : κ 0 * κ 1 * κ 3 * posEquilibrium κ 0 = Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3) := by
    rw [posEquilibrium_apply_zero, ← Real.sqrt_sq (by positivity : 0 ≤ κ 0 * κ 1 * κ 3),
      ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [h0.ne', h1.ne']
  have hs1 : κ 1 * κ 2 * κ 3 * posEquilibrium κ 1 = Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3) := by
    linear_combination hs0 - κ 1 * κ 3 * mul_posEquilibrium_zero_eq_mul_one hκ
  have hs2 : κ 0 * κ 2 * κ 3 * posEquilibrium κ 2 = Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3) := by
    linear_combination hs0 - κ 0 * κ 3 * mul_posEquilibrium_zero_eq_mul_two hκ
  have hd : (jacobianAtPosEquil κ).det = -(κ 1 * κ 2 * κ 3 * posEquilibrium κ 1) -
      (κ 0 * κ 1 * κ 3 * posEquilibrium κ 0) - 2 * (κ 0 * κ 2 * κ 3 * posEquilibrium κ 2) := by
    have ha : (jacobianAtPosEquil κ).det = (posEquilibrium κ 0 * posEquilibrium κ 1) *
        (-κ 1 ^ 2 * κ 2 * posEquilibrium κ 1 - κ 0 * κ 1 ^ 2 * posEquilibrium κ 0 -
          2 * κ 0 * κ 1 * κ 2 * posEquilibrium κ 2) := by
      rw [Matrix.det_fin_three, jacobianAtPosEquil_def]
      simp only [Matrix.of_apply, Matrix.cons_val]; ring
    rw [ha, posEquilibrium_zero_mul_one hκ]; field_simp [h1.ne']
  rw [hd, hs0, hs1, hs2, charpolyCoeffA0_def]; ring

/-- Explicit cubic characteristic polynomial `λ^3 + a_2 λ^2 + a_1 λ + a_0` of
`jacobianAtPosEquil κ` under positive rates. -/
theorem charpoly_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (jacobianAtPosEquil κ).charpoly = X ^ 3 + C (charpolyCoeffA2 κ) * X ^ 2 +
      C (charpolyCoeffA1 κ) * X + C (charpolyCoeffA0 κ) := by
  rw [Matrix.charpoly_fin_three, trace_jacobianAtPosEquil hκ,
    principalMinorSum_two_jacobianAtPosEquil hκ, det_jacobianAtPosEquil hκ, map_neg, map_neg]; ring

/-- `charpolyCoeffA2 κ` is strictly positive when `∀ i, 0 < κ i`. -/
theorem charpolyCoeffA2_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) : 0 < charpolyCoeffA2 κ := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3
  exact mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))

/-- `charpolyCoeffA0 κ` is strictly positive when `∀ i, 0 < κ i`. -/
theorem charpolyCoeffA0_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) : 0 < charpolyCoeffA0 κ := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))

/-- Because `a_0 > 0`, `(jacobianAtPosEquil κ).charpoly` always has at least one strictly negative
real root under positive rates. -/
theorem exists_neg_real_eigenvalue_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    ∃ r : ℝ, r < 0 ∧ (jacobianAtPosEquil κ).charpoly.eval r = 0 := by
  have hdet_pos : 0 < (-jacobianAtPosEquil κ).det := by
    rw [Matrix.det_neg, Fintype.card_fin, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul,
      det_jacobianAtPosEquil hκ, neg_neg]
    exact charpolyCoeffA0_pos hκ
  obtain ⟨s, hs_pos, hs_eval⟩ := Matrix.exists_pos_real_eigenvalue_fin_three_of_det_pos hdet_pos
  refine ⟨-s, neg_lt_zero.mpr hs_pos, ?_⟩
  rw [Matrix.eval_charpoly_fin_three, Matrix.trace_neg, Matrix.principalMinorSum_neg,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, Matrix.det_neg, Fintype.card_fin,
    show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul] at hs_eval
  rw [Matrix.eval_charpoly_fin_three]; linear_combination -hs_eval

/-- Exact Routh--Hurwitz difference `a_2 a_1 - a_0 = 2 \sqrt{κ_1 κ_3 κ_4^3 / κ_2} (κ_1 - κ_2 - κ_3)`
under positive rates. -/
theorem routhDiff_jacobianAtPosEquil {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    charpolyCoeffA2 κ * charpolyCoeffA1 κ - charpolyCoeffA0 κ =
      2 * Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) * (κ 0 - κ 1 - κ 2) := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  have hs2 : Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1) * κ 3 = Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) := by
    nth_rw 2 [← Real.sqrt_sq h3.le]; rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [h1.ne']
  have hs0 : Real.sqrt (κ 0 * κ 1 * κ 2 * κ 3 ^ 3) = Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) * κ 1 :=
    by symm; nth_rw 2 [← Real.sqrt_sq h1.le]; rw [← Real.sqrt_mul (by positivity)]
       congr 1; field_simp [h1.ne']
  rw [charpolyCoeffA2_def, charpolyCoeffA1_def, charpolyCoeffA0_def, hs0]
  linear_combination 2 * (κ 0 + κ 1 - κ 2) * hs2

/-- Exact sign identity `\mathrm{sgn}(a_2 a_1 - a_0) = \mathrm{sgn}(κ_1 - κ_2 - κ_3)` under
positive rates. -/
theorem sign_routhDiff_eq_sign {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    Real.sign (charpolyCoeffA2 κ * charpolyCoeffA1 κ - charpolyCoeffA0 κ) =
      Real.sign (κ 0 - κ 1 - κ 2) := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3
  have hc : 0 < 2 * Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) := by positivity
  rw [routhDiff_jacobianAtPosEquil hκ]
  rcases lt_trichotomy (κ 0 - κ 1 - κ 2) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
  · rw [heq, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]

/-! ## 3. Routh--Hurwitz Bifurcation Trichotomy -/

private theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap x₀) (hJ : J.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  have hf_lip : LocallyLipschitzOn univ f := hf_c1.locallyLipschitz.locallyLipschitzOn
  refine ODE.isLocallyAsymptoticallyStable_iff.mpr ⟨ODE.isLyapunovStable_iff.mpr ⟨hf0, ?_⟩, ?_⟩
  · intro ε hε; let r : ℝ := ε / 2; have hr : 0 < r := half_pos hε
    let φ : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
    let g : (ι → ℝ) → (ι → ℝ) := fun z ↦ φ z • f z
    have hg_eq : ∀ z ∈ closedBall x₀ r, g z = f z := fun z hz ↦ by
      simp only [g, φ.one_of_mem_closedBall hz, one_smul]
    obtain ⟨δ, ⟨hδ_pos, hδ_lt_r⟩, _, _, _, _, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
        (by rw [hg_eq x₀ (mem_closedBall_self hr.le), hf0])
        (hfderiv.congr_of_eventuallyEq (Filter.mem_of_superset (closedBall_mem_nhds x₀ hr) hg_eq))
        hJ
    refine ⟨δ, hδ_pos, fun T hT x hx hx0 t ht ↦ ?_⟩
    have htrap : ∀ S ≥ (0 : ℝ), ∀ y : ℝ → ι → ℝ, ODE.IsLocalForwardODESol g univ (x 0) S y →
        ∀ s ∈ Icc 0 S, y s ∈ closedBall x₀ (2 * r) := fun S _ y hy s hs ↦ by
      by_contra hout; rw [mem_closedBall, dist_eq_norm, not_le] at hout
      let A : Set ℝ := {u ∈ Icc 0 s | ‖y u - x₀‖ ≤ 2 * r}
      have hA_closed : IsClosed A := (continuous_norm.comp_continuousOn
        ((hy.continuousOn.mono (Icc_subset_Icc_right hs.2)).sub continuousOn_const))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let s₀ : ℝ := sSup A
      have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem
        ⟨0, ⟨le_rfl, hs.1⟩, by rw [hy.apply_zero]; linarith [hx0, hδ_lt_r]⟩
        ⟨s, fun _ hu ↦ hu.1.2⟩
      have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
        rw [heq] at hs₀_mem; linarith [hs₀_mem.2]
      have hg_zero : ∀ u ∈ Ioo s₀ s, HasDerivAt y 0 u := fun u hu ↦ by
        have hgt : 2 * r < ‖y u - x₀‖ := not_le.mp fun hle ↦
          not_le_of_gt hu.1 (le_csSup ⟨s, fun _ h ↦ h.1.2⟩ ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2.le⟩,
            hle⟩)
        simpa only [g, φ.zero_of_le_dist (by rw [dist_eq_norm]; exact hgt.le), zero_smul] using
          hy.hasDerivAt ⟨hs₀_mem.1.1.trans_lt hu.1, hu.2.trans_le hs.2⟩
      have hy_eq : y s = y s₀ := by
        ext i
        have hc : ContinuousOn (fun u ↦ y u i) (Icc s₀ s) :=
          (continuous_apply i).comp_continuousOn
            (hy.continuousOn.mono (Icc_subset_Icc hs₀_mem.1.1 hs.2))
        have hdw : ∀ u ∈ interior (Icc s₀ s),
            HasDerivWithinAt (fun τ ↦ y τ i) 0 (interior (Icc s₀ s)) u := fun u hu ↦ by
          rw [interior_Icc] at hu
          have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
            (x := y u)
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, map_zero] using
            (hpi.comp_hasDerivAt u (hg_zero u hu)).hasDerivWithinAt
        exact le_antisymm
          (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ s) hc hdw (fun _ _ ↦ le_rfl)
            ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le)
          (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ s) hc hdw (fun _ _ ↦ le_rfl)
            ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le)
      rw [hy_eq] at hout; exact not_lt_of_ge hs₀_mem.2 hout
    obtain ⟨y, hy_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
      (φ.contDiff.smul hf_c1).locallyLipschitz.locallyLipschitzOn
      (isCompact_closedBall x₀ (2 * r)) (subset_univ _)
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hx0, hδ_lt_r]) htrap
    have hy_ball : ∀ s ≥ (0 : ℝ), ‖y s - x₀‖ < r := fun s hs ↦
      (hdec y hy_sol.continuousOn (fun u hu ↦ hy_sol.hasDerivWithinAt hu)
        (by rwa [hy_sol.apply_zero]) s hs).1
    have hy_f : ODE.IsLocalForwardODESol f univ (x 0) T y :=
      ⟨hT, hy_sol.apply_zero, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        rw [← hg_eq (y s) (by rw [mem_closedBall, dist_eq_norm]; exact (hy_ball s hs.1).le)]
        exact (hy_sol.restrict_Icc hT).hasDerivWithinAt hs⟩
    rw [ODE.eqOn_Icc_of_locallyLipschitzOn hf_lip hx hy_f ht]
    exact (hy_ball t ht.1).trans (half_lt_self hε)
  · obtain ⟨δ, ⟨hδ_pos, _⟩, K, _, α, hα, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
    refine ⟨δ, hδ_pos, fun x hx hx0 ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hexp : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa only [mul_zero, zero_mul, neg_mul] using (h0.const_mul K).mul_const ‖x 0 - x₀‖
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht).2) hexp

/-- **Routh--Hurwitz characterization**: under positive rates, `jacobianAtPosEquil κ` is Hurwitz
stable if and only if `κ_2 + κ_3 < κ_1`. -/
theorem isHurwitzStable_jacobianAtPosEquil_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (jacobianAtPosEquil κ).IsHurwitzStable ↔ κ 1 + κ 2 < κ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have h3 := hκ 3
  have hc : 0 < 2 * Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) := by positivity
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly (charpoly_jacobianAtPosEquil hκ)]
  have hdiff := routhDiff_jacobianAtPosEquil hκ
  refine ⟨fun ⟨_, _, _, hlt⟩ ↦ ?_, fun hgt ↦
    ⟨charpolyCoeffA2_pos hκ, mul_pos (by linarith) h3, charpolyCoeffA0_pos hκ,
      by linarith [mul_pos hc (by linarith : 0 < κ 0 - κ 1 - κ 2)]⟩⟩
  have hpos : 0 < 2 * Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) * (κ 0 - κ 1 - κ 2) := by linarith
  linarith [pos_of_mul_pos_right hpos hc.le]

/-- **Case `(a)` (linear Hurwitz stability)**: when `κ_2 + κ_3 < κ_1`, `jacobianAtPosEquil κ` is
Hurwitz stable. -/
theorem isHurwitzStable_jacobianAtPosEquil_of_gt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 1 + κ 2 < κ 0) : (jacobianAtPosEquil κ).IsHurwitzStable :=
  (isHurwitzStable_jacobianAtPosEquil_iff hκ).mpr h

/-- **Case `(a)` (eigenvalue real parts)**: when `κ_2 + κ_3 < κ_1`, every complex root of
`(jacobianAtPosEquil κ).charpoly` has strictly negative real part. -/
theorem re_neg_of_aeval_charpoly_jacobianAtPosEquil_of_gt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 1 + κ 2 < κ 0) {z : ℂ} (hz : aeval z (jacobianAtPosEquil κ).charpoly = 0) :
    z.re < 0 :=
  Matrix.isHurwitzStable_iff.mp (isHurwitzStable_jacobianAtPosEquil_of_gt hκ h) z hz

/-- **Case `(a)` (local exponential decay)**: when `κ_2 + κ_3 < κ_1`, trajectories of
`verticalHopfField κ` starting sufficiently close to `posEquilibrium κ` remain in `ball x^* r` and
decay exponentially to `posEquilibrium κ`. -/
theorem exists_ball_localExpDecay_posEquilibrium_of_gt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 1 + κ 2 < κ 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (verticalHopfField κ (x t)) (Set.Ici 0) t) →
        ‖x 0 - posEquilibrium κ‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - posEquilibrium κ‖ < r ∧
          ‖x t - posEquilibrium κ‖ ≤ K * Real.exp (-α * t) * ‖x 0 - posEquilibrium κ‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (verticalHopfField_posEquilibrium hκ) (hasFDerivAt_verticalHopfField_posEquilibrium hκ)
    (isHurwitzStable_jacobianAtPosEquil_of_gt hκ h)

/-- **Case `(a)` (nonlinear local asymptotic stability)**: when `κ_2 + κ_3 < κ_1`,
`posEquilibrium κ` is locally asymptotically stable for `verticalHopfField κ`. -/
theorem isLocallyAsymptoticallyStable_posEquilibrium_of_gt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 1 + κ 2 < κ 0) :
    ODE.IsLocallyAsymptoticallyStable (verticalHopfField κ) (posEquilibrium κ) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    ((contDiff_verticalHopfField κ).of_le le_top) (verticalHopfField_posEquilibrium hκ)
    (hasFDerivAt_verticalHopfField_posEquilibrium hκ)
    (isHurwitzStable_jacobianAtPosEquil_of_gt hκ h)

/-- **Case `(b)` (critical characteristic polynomial factorization)**: on `κ_1 = κ_2 + κ_3`,
`(jacobianAtPosEquil κ).charpoly` factors as `(X + C a_2)(X^2 + C (2 κ_2 κ_4))`. -/
theorem charpoly_jacobianAtPosEquil_of_eq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 0 = κ 1 + κ 2) :
    (jacobianAtPosEquil κ).charpoly =
      (X + C (charpolyCoeffA2 κ)) * (X ^ 2 + C (2 * κ 1 * κ 3)) := by
  have ha1 : charpolyCoeffA1 κ = 2 * κ 1 * κ 3 := by rw [charpolyCoeffA1_def, h]; ring
  have ha0 : charpolyCoeffA0 κ = charpolyCoeffA2 κ * (2 * κ 1 * κ 3) := by
    have hdiff := routhDiff_jacobianAtPosEquil hκ
    rw [h, show κ 1 + κ 2 - κ 1 - κ 2 = 0 by ring, mul_zero, ha1, sub_eq_zero] at hdiff
    exact hdiff.symm
  rw [charpoly_jacobianAtPosEquil hκ, ha1, ha0]; simp only [C_mul, C_ofNat]; ring

private lemma aeval_linear_mul_X_sq_add_sq_eq_zero_iff (a ω : ℝ) (z : ℂ) :
    aeval z ((X + C a) * (X ^ 2 + C (ω ^ 2))) = 0 ↔
      z = -(a : ℂ) ∨ z = (ω : ℂ) * Complex.I ∨ z = -((ω : ℂ) * Complex.I) := by
  have haeval : aeval z ((X + C a) * (X ^ 2 + C (ω ^ 2))) =
      (z + (a : ℂ)) * (z - (ω : ℂ) * Complex.I) * (z + (ω : ℂ) * Complex.I) := by
    simp only [map_mul, map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    calc (z + (a : ℂ)) * (z ^ 2 + (ω : ℂ) ^ 2)
        = (z + (a : ℂ)) * (z ^ 2 - (ω : ℂ) ^ 2 * Complex.I ^ 2) := by rw [Complex.I_sq]; ring
      _ = (z + (a : ℂ)) * (z - (ω : ℂ) * Complex.I) * (z + (ω : ℂ) * Complex.I) := by ring
  rw [haeval, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero,
    add_eq_zero_iff_eq_neg, or_assoc]

/-- **Case `(b)` (critical eigenvalues)**: on `κ_1 = κ_2 + κ_3`, the complex roots of
`(jacobianAtPosEquil κ).charpoly` are `-a_2 < 0` and the purely imaginary pair
`± hopfFreq κ * i`. -/
theorem aeval_charpoly_jacobianAtPosEquil_eq_zero_iff_of_eq {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (h : κ 0 = κ 1 + κ 2) {z : ℂ} :
    aeval z (jacobianAtPosEquil κ).charpoly = 0 ↔
      z = -(charpolyCoeffA2 κ : ℂ) ∨ z = hopfFreq κ * Complex.I ∨
        z = -(hopfFreq κ * Complex.I) := by
  rw [charpoly_jacobianAtPosEquil_of_eq hκ h, ← hopfFreq_sq hκ]
  exact aeval_linear_mul_X_sq_add_sq_eq_zero_iff (charpolyCoeffA2 κ) (hopfFreq κ) z

private lemma jacobianAtPosEquil_antiHurwitz {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 0 < κ 1 + κ 2) : (jacobianAtPosEquil κ).det < 0 ∧
      -(jacobianAtPosEquil κ).trace * (jacobianAtPosEquil κ).principalMinorSum 2 <
        -(jacobianAtPosEquil κ).det := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3
  have hc : 0 < 2 * Real.sqrt (κ 0 * κ 2 * κ 3 ^ 3 / κ 1) := by positivity
  refine ⟨by rw [det_jacobianAtPosEquil hκ]; linarith [charpolyCoeffA0_pos hκ], ?_⟩
  rw [trace_jacobianAtPosEquil hκ, principalMinorSum_two_jacobianAtPosEquil hκ,
    det_jacobianAtPosEquil hκ, neg_neg, neg_neg]
  linarith [routhDiff_jacobianAtPosEquil hκ, mul_neg_of_pos_of_neg hc (by linarith :
    κ 0 - κ 1 - κ 2 < 0)]

/-- **Case `(c)` (anti-Hurwitz eigenvalue factorization)**: when `κ_1 < κ_2 + κ_3`,
`(jacobianAtPosEquil κ).charpoly` factors over `ℂ` into one negative real root `r < 0` and two
eigenvalues `z_1, z_2` with strictly positive real parts. -/
theorem exists_neg_real_and_two_pos_re_eigenvalues_of_lt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 0 < κ 1 + κ 2) :
    ∃ r : ℝ, ∃ z₁ z₂ : ℂ, r < 0 ∧ 0 < z₁.re ∧ 0 < z₂.re ∧
      (jacobianAtPosEquil κ).charpoly.map (algebraMap ℝ ℂ) =
        (X - C (r : ℂ)) * (X - C z₁) * (X - C z₂) :=
  let ⟨hdet, hrouth⟩ := jacobianAtPosEquil_antiHurwitz hκ h
  Matrix.exists_neg_real_and_two_pos_re_roots_charpoly_fin_three hdet hrouth

/-- **Case `(c)` (nonlinear Lyapunov instability)**: when `κ_1 < κ_2 + κ_3`, `posEquilibrium κ` is
not Lyapunov stable for `verticalHopfField κ`. -/
theorem not_isLyapunovStable_posEquilibrium_of_lt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (h : κ 0 < κ 1 + κ 2) :
    ¬ ODE.IsLyapunovStable (verticalHopfField κ) (posEquilibrium κ) :=
  let ⟨hdet, hrouth⟩ := jacobianAtPosEquil_antiHurwitz hκ h
  ODE.not_isLyapunovStable_fin_three_of_routhHurwitz_lt
    ((contDiff_verticalHopfField κ).of_le le_top).contDiffAt (verticalHopfField_posEquilibrium hκ)
    (hasFDerivAt_verticalHopfField_posEquilibrium hκ) hdet hrouth

/-! ## 4. Section 2 Bifurcation Examples -/

/-! ### 4.1 Stability Trichotomy of the Nine-Reaction May--Leonard System -/

/-- Circulant `3 × 3` Jacobian of `mayLeonardField α β γ` at `(γ / (α + β)) • ![1, 1, 1]`. -/
noncomputable def mayLeonardJacobian (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (γ / (α + β)) • Matrix.of ![![-β, -α, 0], ![0, -β, -α], ![-α, 0, -β]]
theorem mayLeonardJacobian_def (α β γ : ℝ) : mayLeonardJacobian α β γ =
    (γ / (α + β)) • Matrix.of ![![-β, -α, 0], ![0, -β, -α], ![-α, 0, -β]] := rfl
private lemma contDiff_mayLeonardField (α β γ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (mayLeonardField α β γ) :=
  funext (massActionDrift_mayLeonardNetwork α β γ) ▸
    (mayLeonardNetwork α β γ).contDiff_massActionDrift

/-- Fréchet derivative of `mayLeonardField α β γ` at `(γ / (α + β)) • ![1, 1, 1]` when `0 < α` and
`0 < β`. -/
theorem hasFDerivAt_mayLeonardField_equilibrium {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasFDerivAt (mayLeonardField α β γ)
      (Matrix.toLin' (mayLeonardJacobian α β γ)).toContinuousLinearMap
      ((γ / (α + β)) • ![1, 1, 1]) := by
  let c : ℝ := γ / (α + β)
  have hbal : γ + -β * c + -α * c = 0 := by linarith [mul_div_cancel₀ γ (add_pos hα hβ).ne']
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · exact hasFDerivAt_coord_quad 0 0 1 γ (-β) (-α) 0
      (fun y ↦ by simp only [mayLeonardField_apply_zero]; ring) fun v ↦ by
        simp only [Pi.smul_apply, cons_val, smul_eq_mul, mul_one, show γ / (α + β) = c from rfl,
          hbal, zero_mul, zero_add, mayLeonardJacobian_def, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.smul_apply, of_apply]; ring
  · exact hasFDerivAt_coord_quad 1 1 2 γ (-β) (-α) 0
      (fun y ↦ by simp only [mayLeonardField_apply_one]; ring) fun v ↦ by
        simp only [Pi.smul_apply, cons_val, smul_eq_mul, mul_one, show γ / (α + β) = c from rfl,
          hbal, zero_mul, zero_add, mayLeonardJacobian_def, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.smul_apply, of_apply]; ring
  · exact hasFDerivAt_coord_quad 2 2 0 γ (-β) (-α) 0
      (fun y ↦ by simp only [mayLeonardField_apply_two]; ring) fun v ↦ by
        simp only [Pi.smul_apply, cons_val, smul_eq_mul, mul_one, show γ / (α + β) = c from rfl,
          hbal, zero_mul, zero_add, mayLeonardJacobian_def, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.smul_apply, of_apply]; ring

/-- Trace of `mayLeonardJacobian α β γ`. -/
theorem trace_mayLeonardJacobian (α β γ : ℝ) :
    (mayLeonardJacobian α β γ).trace = -3 * β * (γ / (α + β)) := by
  rw [mayLeonardJacobian_def, trace_smul, trace_fin_three]
  simp only [of_apply, cons_val, smul_eq_mul]; ring

/-- Second principal minor sum of `mayLeonardJacobian α β γ`. -/
theorem principalMinorSum_two_mayLeonardJacobian (α β γ : ℝ) :
    (mayLeonardJacobian α β γ).principalMinorSum 2 = 3 * β ^ 2 * (γ / (α + β)) ^ 2 := by
  rw [mayLeonardJacobian_def, principalMinorSum_smul, principalMinorSum_two_fin_three]
  simp only [of_apply, cons_val]; ring

/-- Determinant of `mayLeonardJacobian α β γ`. -/
theorem det_mayLeonardJacobian (α β γ : ℝ) :
    (mayLeonardJacobian α β γ).det = -(α ^ 3 + β ^ 3) * (γ / (α + β)) ^ 3 := by
  rw [mayLeonardJacobian_def, det_smul, Fintype.card_fin, det_fin_three]
  simp only [of_apply, cons_val]; ring

/-- Factored characteristic polynomial of `mayLeonardJacobian α β γ` when `0 < α` and `0 < β`. -/
theorem charpoly_mayLeonardJacobian {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (mayLeonardJacobian α β γ).charpoly =
      (X + C γ) * (X ^ 2 + C ((2 * β - α) * (γ / (α + β))) * X +
        C ((α ^ 2 - α * β + β ^ 2) * (γ / (α + β)) ^ 2)) := by
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  let p : ℝ := (2 * β - α) * (γ / (α + β))
  let q : ℝ := (α ^ 2 - α * β + β ^ 2) * (γ / (α + β)) ^ 2
  have htr : (mayLeonardJacobian α β γ).trace = -(γ + p) := by
    rw [trace_mayLeonardJacobian]; dsimp only [p]; field_simp [hαβ]; ring
  have hm2 : (mayLeonardJacobian α β γ).principalMinorSum 2 = γ * p + q := by
    rw [principalMinorSum_two_mayLeonardJacobian]; dsimp only [p, q]; field_simp [hαβ]; ring
  have hdet : (mayLeonardJacobian α β γ).det = -(γ * q) := by
    rw [det_mayLeonardJacobian]; dsimp only [q]; field_simp [hαβ]; ring
  change (mayLeonardJacobian α β γ).charpoly = (X + C γ) * (X ^ 2 + C p * X + C q)
  rw [Matrix.charpoly_fin_three, htr, hm2, hdet]; simp only [map_neg, C_add, C_mul]; ring

/-- For `0 < α, β, γ`, `mayLeonardJacobian α β γ` is Hurwitz stable iff `α < 2 * β`. -/
theorem isHurwitzStable_mayLeonardJacobian_iff {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) : (mayLeonardJacobian α β γ).IsHurwitzStable ↔ α < 2 * β := by
  let p : ℝ := (2 * β - α) * (γ / (α + β))
  let q : ℝ := (α ^ 2 - α * β + β ^ 2) * (γ / (α + β)) ^ 2
  have hc : 0 < γ / (α + β) := div_pos hγ (add_pos hα hβ)
  have hq : 0 < q := mul_pos (by nlinarith [sq_nonneg (α - β)]) (sq_pos_of_pos hc)
  have ha (z : ℂ) : aeval z ((X + C γ) * (X ^ 2 + C p * X + C q)) =
      (z + (γ : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    simp only [map_mul, map_add, map_pow, aeval_X, aeval_C]; rfl
  rw [Matrix.isHurwitzStable_iff, charpoly_mayLeonardJacobian hα hβ]
  refine ⟨fun hall ↦ ?_, fun hlt z hz ↦ ?_⟩
  · have hquad : ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0 := fun z hz ↦
      hall z (by change aeval z ((X + C γ) * (X ^ 2 + C p * X + C q)) = 0; rw [ha z, hz, mul_zero])
    linarith [pos_of_mul_pos_left ((ODE.forall_re_neg_of_quadratic_iff p q).mp hquad).1 hc.le]
  · change aeval z ((X + C γ) * (X ^ 2 + C p * X + C q)) = 0 at hz; rw [ha z, mul_eq_zero] at hz
    exact hz.elim (fun h ↦ by
        rw [add_eq_zero_iff_eq_neg.mp h, Complex.neg_re, Complex.ofReal_re]; linarith)
      ((ODE.forall_re_neg_of_quadratic_iff p q).mpr ⟨mul_pos (by linarith) hc, hq⟩ z)

/-- **May--Leonard subcritical stability (`α < 2 β`)**: `(γ / (α + β)) • ![1, 1, 1]` is locally
asymptotically stable when `α < 2 * β`. -/
theorem isLocallyAsymptoticallyStable_mayLeonard_of_lt {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α < 2 * β) :
    ODE.IsLocallyAsymptoticallyStable (mayLeonardField α β γ) ((γ / (α + β)) • ![1, 1, 1]) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    ((contDiff_mayLeonardField α β γ).of_le le_top)
    ((mem_posOrthant3_and_mayLeonardField_eq_zero_iff hα hβ hγ).mpr rfl).2
    (hasFDerivAt_mayLeonardField_equilibrium hα hβ)
    ((isHurwitzStable_mayLeonardJacobian_iff hα hβ hγ).mpr h)

/-- **May--Leonard critical eigenvalues (`α = 2 β`)**: at `α = 2 * β` with `0 < α` and `0 < β`,
the complex roots of `(mayLeonardJacobian α β γ).charpoly` are `-γ` and
`± (\sqrt{3} / 3 * γ) * i`. -/
theorem aeval_charpoly_mayLeonardJacobian_eq_zero_iff_of_eq {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h : α = 2 * β) {z : ℂ} :
    aeval z (mayLeonardJacobian α β γ).charpoly = 0 ↔
      z = -(γ : ℂ) ∨ z = ((Real.sqrt 3 / 3 * γ : ℝ) : ℂ) * Complex.I ∨
        z = -(((Real.sqrt 3 / 3 * γ : ℝ) : ℂ) * Complex.I) := by
  let ω : ℝ := Real.sqrt 3 / 3 * γ
  have hω_sq : ((2 * β) ^ 2 - (2 * β) * β + β ^ 2) * (γ / (2 * β + β)) ^ 2 = ω ^ 2 := by
    dsimp only [ω]; field_simp [hβ.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [charpoly_mayLeonardJacobian hα hβ]; subst h
  rw [show (2 * β - 2 * β) * (γ / (2 * β + β)) = 0 by ring, map_zero, zero_mul, add_zero, hω_sq]
  exact aeval_linear_mul_X_sq_add_sq_eq_zero_iff γ ω z

/-- **May--Leonard supercritical instability (`2 β < α`)**: `(γ / (α + β)) • ![1, 1, 1]` is not
Lyapunov stable when `2 * β < α`. -/
theorem not_isLyapunovStable_mayLeonard_of_gt {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : 2 * β < α) :
    ¬ ODE.IsLyapunovStable (mayLeonardField α β γ) ((γ / (α + β)) • ![1, 1, 1]) := by
  have hc : 0 < γ / (α + β) := div_pos hγ (add_pos hα hβ)
  have hdet : (mayLeonardJacobian α β γ).det < 0 := by
    rw [det_mayLeonardJacobian]
    exact mul_neg_of_neg_of_pos (by nlinarith [pow_pos hα 3, pow_pos hβ 3]) (pow_pos hc 3)
  refine ODE.not_isLyapunovStable_fin_three_of_routhHurwitz_lt
    ((contDiff_mayLeonardField α β γ).of_le le_top).contDiffAt
    ((mem_posOrthant3_and_mayLeonardField_eq_zero_iff hα hβ hγ).mpr rfl).2
    (hasFDerivAt_mayLeonardField_equilibrium hα hβ) hdet ?_
  rw [trace_mayLeonardJacobian, principalMinorSum_two_mayLeonardJacobian, det_mayLeonardJacobian]
  have hpos : 0 < (α - 2 * β) * (α ^ 2 + 2 * α * β + 4 * β ^ 2) * (γ / (α + β)) ^ 3 :=
    mul_pos (mul_pos (by linarith) (by positivity)) (pow_pos hc 3)
  linarith [show -(-3 * β * (γ / (α + β))) * (3 * β ^ 2 * (γ / (α + β)) ^ 2) -
    -(-(α ^ 3 + β ^ 3) * (γ / (α + β)) ^ 3) =
    -((α - 2 * β) * (α ^ 2 + 2 * α * β + 4 * β ^ 2) * (γ / (α + β)) ^ 3) by ring]

/-! ### 4.2 Rank-2 Non-Bimolecular Extended Lotka Network -/

/-- The two-species, seven-complex, five-reaction extended Lotka network adding `2X →[κ 3] 3X` and
`2X →[κ 4] X` to `lotkaNetwork`: complexes `(0: X, 1: 2X, 2: X+Y, 3: 2Y, 4: Y, 5: 0, 6: 3X)`. -/
def extendedLotkaNetwork (κ : Fin 5 → ℝ) : ODE.MassActionNetwork (Fin 2) (Fin 7) (Fin 5) ℝ where
  complexMatrix := Matrix.of ![![1, 2, 1, 0, 0, 0, 3], ![0, 0, 1, 2, 1, 0, 0]]
  sourceComplex := ![0, 2, 4, 1, 1]
  targetComplex := ![1, 3, 5, 6, 0]
  rate := κ

theorem extendedLotkaNetwork_def (κ : Fin 5 → ℝ) :
    extendedLotkaNetwork κ = ⟨Matrix.of ![![1, 2, 1, 0, 0, 0, 3], ![0, 0, 1, 2, 1, 0, 0]],
      ![0, 2, 4, 1, 1], ![1, 3, 5, 6, 0], κ⟩ := rfl
@[simp, grind =] theorem extendedLotkaNetwork_complexMatrix (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).complexMatrix =
      Matrix.of ![![1, 2, 1, 0, 0, 0, 3], ![0, 0, 1, 2, 1, 0, 0]] := rfl
@[simp, grind =] theorem extendedLotkaNetwork_sourceComplex (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).sourceComplex = ![0, 2, 4, 1, 1] := rfl
@[simp, grind =] theorem extendedLotkaNetwork_targetComplex (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).targetComplex = ![1, 3, 5, 6, 0] := rfl
@[simp, grind =] theorem extendedLotkaNetwork_rate (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).rate = κ := rfl

/-- Drift `(x(κ_1 + (κ_4 - κ_5) x - κ_2 y), y(κ_2 x - κ_3))` of `extendedLotkaNetwork`. -/
def extendedLotkaField (κ : Fin 5 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (κ 0 + (κ 3 - κ 4) * x 0 - κ 1 * x 1), x 1 * (κ 1 * x 0 - κ 2)]
theorem extendedLotkaField_def (κ : Fin 5 → ℝ) (x : Fin 2 → ℝ) : extendedLotkaField κ x =
    ![x 0 * (κ 0 + (κ 3 - κ 4) * x 0 - κ 1 * x 1), x 1 * (κ 1 * x 0 - κ 2)] := rfl
@[simp, grind =] theorem extendedLotkaField_apply_zero (κ : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    extendedLotkaField κ x 0 = x 0 * (κ 0 + (κ 3 - κ 4) * x 0 - κ 1 * x 1) := rfl
@[simp, grind =] theorem extendedLotkaField_apply_one (κ : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    extendedLotkaField κ x 1 = x 1 * (κ 1 * x 0 - κ 2) := rfl

/-- All seven complexes of `extendedLotkaNetwork κ` are distinct. -/
theorem hasDistinctComplexes_extendedLotkaNetwork (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [extendedLotkaNetwork_complexMatrix]; decide

/-- `extendedLotkaNetwork κ` is loopless. -/
theorem isLoopless_extendedLotkaNetwork (κ : Fin 5 → ℝ) : (extendedLotkaNetwork κ).IsLoopless := by
  rw [isLoopless_def]; simp only [extendedLotkaNetwork_sourceComplex,
    extendedLotkaNetwork_targetComplex]; decide

/-- `extendedLotkaNetwork κ` is **not** bimolecular, since complex `3X` has molecularity `3`. -/
theorem not_isBimolecular_extendedLotkaNetwork (κ : Fin 5 → ℝ) :
    ¬ IsBimolecular (extendedLotkaNetwork κ) := by
  rw [isBimolecular_iff]; simp only [extendedLotkaNetwork_complexMatrix]; decide

/-- `extendedLotkaNetwork κ` has stoichiometric rank `2` over `ℝ`. -/
theorem stoichiometricRank_extendedLotkaNetwork (κ : Fin 5 → ℝ) :
    (extendedLotkaNetwork κ).stoichiometricRank ℝ = 2 := by
  let M := extendedLotkaNetwork κ
  have htop : M.stoichiometricSubspace ℝ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv : v = v 0 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 0) +
        (-v 1) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 2) := by
      ext i; fin_cases i; · simp [M]; norm_num
      · simp [M]
    rw [hv]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 0))
      (Submodule.smul_mem _ _ (M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 2))
  rw [stoichiometricRank_def, htop, finrank_top, Module.finrank_fin_fun]

/-- The mass-action drift of `extendedLotkaNetwork κ` equals `extendedLotkaField κ`. -/
theorem massActionDrift_extendedLotkaNetwork (κ : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    (extendedLotkaNetwork κ).massActionDrift x = extendedLotkaField κ x := by
  ext i; fin_cases i <;> simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
    Fin.sum_univ_five, Fin.prod_univ_two] <;> ring

/-- At `κ_4 = κ_5`, `extendedLotkaField κ` reduces identically to `lotkaField ![κ 0, κ 1, κ 2]`. -/
theorem extendedLotkaField_eq_lotkaField_of_eq {κ : Fin 5 → ℝ} (h : κ 3 = κ 4)
    (x : Fin 2 → ℝ) : extendedLotkaField κ x = lotkaField ![κ 0, κ 1, κ 2] x := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    extendedLotkaField_apply_zero, extendedLotkaField_apply_one, lotkaField_apply_zero,
    lotkaField_apply_one, cons_val, h, sub_self, zero_mul, add_zero]

/-- Unique positive equilibrium `(κ_3 / κ_2, (κ_1 + (κ_4 - κ_5) (κ_3 / κ_2)) / κ_2)` of
`extendedLotkaField κ`. -/
noncomputable def extendedLotkaEquilibrium (κ : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![κ 2 / κ 1, (κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) / κ 1]
theorem extendedLotkaEquilibrium_def (κ : Fin 5 → ℝ) :
    extendedLotkaEquilibrium κ = ![κ 2 / κ 1, (κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) / κ 1] := rfl
@[simp, grind =] theorem extendedLotkaEquilibrium_apply_zero (κ : Fin 5 → ℝ) :
    extendedLotkaEquilibrium κ 0 = κ 2 / κ 1 := rfl
@[simp, grind =] theorem extendedLotkaEquilibrium_apply_one (κ : Fin 5 → ℝ) :
    extendedLotkaEquilibrium κ 1 = (κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) / κ 1 := rfl

/-- At `κ_4 = κ_5`, `extendedLotkaEquilibrium κ` equals `![κ_3 / κ_2, κ_1 / κ_2]`. -/
theorem extendedLotkaEquilibrium_eq_of_eq {κ : Fin 5 → ℝ} (h : κ 3 = κ 4) :
    extendedLotkaEquilibrium κ = ![κ 2 / κ 1, κ 0 / κ 1] := by ext i; fin_cases i <;> simp [h]

/-- Exact characterization of the unique positive equilibrium of `extendedLotkaField κ` when
`∀ i, 0 < κ i` and `0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)`. -/
theorem pos_and_extendedLotkaField_eq_zero_iff {κ : Fin 5 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hpos : 0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) {x : Fin 2 → ℝ} :
    ((∀ i, 0 < x i) ∧ extendedLotkaField κ x = 0) ↔ x = extendedLotkaEquilibrium κ := by
  have h1 := hκ 1; have h2 := hκ 2
  refine ⟨fun ⟨hx_pos, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i ↦ by
      fin_cases i; exacts [div_pos h2 h1, div_pos hpos h1], by
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h1.ne']⟩⟩
  have e0 := (mul_eq_zero.mp (congrFun heq 0)).resolve_left (hx_pos 0).ne'
  have hx0 : x 0 = κ 2 / κ 1 := eq_div_of_mul_eq h1.ne' <| by
    linarith [(mul_eq_zero.mp (congrFun heq 1)).resolve_left (hx_pos 1).ne']
  ext i; fin_cases i
  · simpa using hx0
  · simpa using eq_div_of_mul_eq h1.ne' (by rw [hx0] at e0; linarith)

/-- Uniqueness of the positive equilibrium of `extendedLotkaField κ` when `∀ i, 0 < κ i` and
`0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)`. -/
theorem existsUnique_pos_extendedLotkaField_eq_zero {κ : Fin 5 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hpos : 0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) :
    ∃! x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ extendedLotkaField κ x = 0 :=
  ⟨extendedLotkaEquilibrium κ, (pos_and_extendedLotkaField_eq_zero_iff hκ hpos).mpr rfl,
    fun _ hx ↦ (pos_and_extendedLotkaField_eq_zero_iff hκ hpos).mp hx⟩

/-- Explicit `2 × 2` Jacobian matrix of `extendedLotkaField κ` at `extendedLotkaEquilibrium κ`. -/
noncomputable def extendedLotkaJacobian (κ : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(κ 3 - κ 4) * (κ 2 / κ 1), -κ 2], ![κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1), 0]]
theorem extendedLotkaJacobian_def (κ : Fin 5 → ℝ) : extendedLotkaJacobian κ =
  Matrix.of ![![(κ 3 - κ 4) * (κ 2 / κ 1), -κ 2], ![κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1), 0]] := rfl
private lemma contDiff_extendedLotkaField (κ : Fin 5 → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (extendedLotkaField κ) :=
  funext (massActionDrift_extendedLotkaNetwork κ) ▸
    (extendedLotkaNetwork κ).contDiff_massActionDrift

/-- Fréchet derivative of `extendedLotkaField κ` at `extendedLotkaEquilibrium κ` under `0 < κ 1`. -/
theorem hasFDerivAt_extendedLotkaField_equilibrium {κ : Fin 5 → ℝ} (hκ1 : 0 < κ 1) :
    HasFDerivAt (extendedLotkaField κ)
      (Matrix.toLin' (extendedLotkaJacobian κ)).toContinuousLinearMap
      (extendedLotkaEquilibrium κ) := by
  have hb0 : κ 0 + (κ 3 - κ 4) * extendedLotkaEquilibrium κ 0 +
      -κ 1 * extendedLotkaEquilibrium κ 1 = 0 := by
    simp only [extendedLotkaEquilibrium_apply_zero, extendedLotkaEquilibrium_apply_one]
    field_simp [hκ1.ne']; ring
  have hb1 : -κ 2 + κ 1 * extendedLotkaEquilibrium κ 0 + 0 * extendedLotkaEquilibrium κ 0 = 0 := by
    simp only [extendedLotkaEquilibrium_apply_zero]; field_simp [hκ1.ne']; ring
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · exact hasFDerivAt_coord_quad 0 0 1 (κ 0) (κ 3 - κ 4) (-κ 1) 0
      (fun y ↦ by simp only [extendedLotkaField_apply_zero]; ring) fun v ↦ by
        rw [hb0, zero_mul, zero_add, extendedLotkaJacobian_def]
        simp only [extendedLotkaEquilibrium_apply_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val]; field_simp [hκ1.ne']
  · exact hasFDerivAt_coord_quad 1 0 0 (-κ 2) (κ 1) 0 0
      (fun y ↦ by simp only [extendedLotkaField_apply_one]; ring) fun v ↦ by
        rw [hb1, zero_mul, zero_add, extendedLotkaJacobian_def]
        simp only [extendedLotkaEquilibrium_apply_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val]; field_simp [hκ1.ne']; ring

/-- Trace `(extendedLotkaJacobian κ).trace = (κ_4 - κ_5) (κ_3 / κ_2)`. -/
theorem trace_extendedLotkaJacobian (κ : Fin 5 → ℝ) :
    (extendedLotkaJacobian κ).trace = (κ 3 - κ 4) * (κ 2 / κ 1) := by
  rw [trace_fin_two, extendedLotkaJacobian_def]; simp only [of_apply, cons_val, add_zero]

/-- Determinant `(extendedLotkaJacobian κ).det = κ_3 (κ_1 + (κ_4 - κ_5) (κ_3 / κ_2))`. -/
theorem det_extendedLotkaJacobian (κ : Fin 5 → ℝ) :
    (extendedLotkaJacobian κ).det = κ 2 * (κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) := by
  rw [det_fin_two, extendedLotkaJacobian_def]; simp only [of_apply, cons_val]; ring

/-- **Extended Lotka subcritical stability (`κ_4 < κ_5`)**: when `∀ i, 0 < κ i`,
`0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)`, and `κ 3 < κ 4`, `extendedLotkaEquilibrium κ` is locally
asymptotically stable for `extendedLotkaField κ`. -/
theorem isLocallyAsymptoticallyStable_extendedLotka_of_lt {κ : Fin 5 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hpos : 0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1)) (h : κ 3 < κ 4) :
    ODE.IsLocallyAsymptoticallyStable (extendedLotkaField κ) (extendedLotkaEquilibrium κ) := by
  refine ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    ((pos_and_extendedLotkaField_eq_zero_iff hκ hpos).mpr rfl).2
    (hasFDerivAt_extendedLotkaField_equilibrium (hκ 1)) ?_ ?_
  · rw [trace_extendedLotkaJacobian]
    exact mul_neg_of_neg_of_pos (by linarith) (div_pos (hκ 2) (hκ 1))
  · rw [det_extendedLotkaJacobian]; exact mul_pos (hκ 2) hpos

/-- **Extended Lotka repelling eigenvalues (`κ_5 < κ_4`)**: when `∀ i, 0 < κ i` and `κ 4 < κ 3`,
both complex eigenvalues of `extendedLotkaJacobian κ` have strictly positive real part. -/
theorem re_pos_of_aeval_charpoly_extendedLotkaJacobian_of_gt {κ : Fin 5 → ℝ}
    (hκ : ∀ i, 0 < κ i) (h : κ 4 < κ 3) {z : ℂ}
    (hz : aeval z (extendedLotkaJacobian κ).charpoly = 0) : 0 < z.re := by
  have htr : 0 < (extendedLotkaJacobian κ).trace := by
    rw [trace_extendedLotkaJacobian]; exact mul_pos (by linarith) (div_pos (hκ 2) (hκ 1))
  have hdet : 0 < (extendedLotkaJacobian κ).det := by
    rw [det_extendedLotkaJacobian]
    exact mul_pos (hκ 2) (add_pos (hκ 0) (mul_pos (by linarith) (div_pos (hκ 2) (hκ 1))))
  rw [Matrix.charpoly_fin_two] at hz
  have hquad : (-z) ^ 2 + ((extendedLotkaJacobian κ).trace : ℂ) * (-z) +
      ((extendedLotkaJacobian κ).det : ℂ) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at hz
    linear_combination hz
  simpa only [Complex.neg_re, neg_lt_zero] using
    (ODE.forall_re_neg_of_quadratic_iff _ _).mpr ⟨htr, hdet⟩ (-z) hquad

/-- **Extended Lotka supercritical instability (`κ_5 < κ_4`)**: when `∀ i, 0 < κ i` and
`κ 4 < κ 3`, `extendedLotkaEquilibrium κ` is not Lyapunov stable for `extendedLotkaField κ`. -/
theorem not_isLyapunovStable_extendedLotka_of_gt {κ : Fin 5 → ℝ}
    (hκ : ∀ i, 0 < κ i) (h : κ 4 < κ 3) :
    ¬ ODE.IsLyapunovStable (extendedLotkaField κ) (extendedLotkaEquilibrium κ) := by
  have hpos : 0 < κ 0 + (κ 3 - κ 4) * (κ 2 / κ 1) :=
    add_pos (hκ 0) (mul_pos (by linarith) (div_pos (hκ 2) (hκ 1)))
  let P : ℂ[X] := (extendedLotkaJacobian κ).charpoly.map (algebraMap ℝ ℂ)
  obtain ⟨z, hzP⟩ := IsAlgClosed.exists_root P <| by
    rw [Polynomial.degree_eq_natDegree ((extendedLotkaJacobian κ).charpoly_monic.map _).ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; decide
  have hz : aeval z (extendedLotkaJacobian κ).charpoly = 0 := by
    rwa [IsRoot.def, Polynomial.eval_map_algebraMap] at hzP
  exact ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_re
    ((contDiff_extendedLotkaField κ).of_le le_top).contDiffAt
    ((pos_and_extendedLotkaField_eq_zero_iff hκ hpos).mpr rfl).2
    (hasFDerivAt_extendedLotkaField_equilibrium (hκ 1))
    ⟨z, hz, re_pos_of_aeval_charpoly_extendedLotkaJacobian_of_gt hκ h hz⟩

end Papers.arxiv_2210_06119
