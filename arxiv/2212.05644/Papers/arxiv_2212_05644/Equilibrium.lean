module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2212_05644.PolarReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria, Discriminant Non-Existence, and Jacobian Linearization of the Reduced Polar System

Formalization of the equilibrium points `(Δ₁, θ₁)` and `(Δ₂, θ₂)`, algebraic amplitude and
eigenvalue factorizations across all nonzero coupling signs `Atilde ≠ 0`, necessity of the
discriminant condition `eqDisc e C ≥ 0` for equilibrium existence, and exact Fréchet derivative,
trace, determinant, and characteristic-polynomial linearization of the reduced planar polar system
from Section 4.2 of Zulkarnain, H. Susanto, and C. G. Antonopoulos, *Energy-recurrence Breakdown
and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices* (`arXiv:2212.05644v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05644.eqDisc`, `Papers.arxiv_2212_05644.eqDelta1`,
  `Papers.arxiv_2212_05644.eqDelta2`, `Papers.arxiv_2212_05644.eqDelta`,
  `Papers.arxiv_2212_05644.eqTheta1`, `Papers.arxiv_2212_05644.eqTheta2`,
  `Papers.arxiv_2212_05644.eqEigSq1`, `Papers.arxiv_2212_05644.eqEigSq2`,
  `Papers.arxiv_2212_05644.eqEigSq`: equilibrium discriminant, coordinates, and squared
  eigenvalues.
* `Papers.arxiv_2212_05644.eq_two_mul_P_sub_Delta1`,
  `Papers.arxiv_2212_05644.eq_two_mul_P_sub_Delta2`,
  `Papers.arxiv_2212_05644.eq_nine_mul_P_add_Delta1`,
  `Papers.arxiv_2212_05644.eq_nine_mul_P_add_Delta2`,
  `Papers.arxiv_2212_05644.eqEigSq1_factor`, `Papers.arxiv_2212_05644.eqEigSq2_factor`,
  `Papers.arxiv_2212_05644.eqTheta1_of_Atilde_pos`,
  `Papers.arxiv_2212_05644.eqTheta1_of_mem_reducedOpenDomain`: exact algebraic factorizations and
  phase-angle characterizations.
* `Papers.arxiv_2212_05644.reducedVectorField_eqDelta1_eq_zero`,
  `Papers.arxiv_2212_05644.reducedVectorField_eqDelta2_eq_zero`,
  `Papers.arxiv_2212_05644.reducedVectorField_eqDelta2_pi_div_two_eq_zero`,
  `Papers.arxiv_2212_05644.eqDisc_nonneg_of_reducedVectorField_eq_zero`,
  `Papers.arxiv_2212_05644.reducedVectorField_ne_zero_of_eqDisc_neg`: equilibrium existence and
  non-existence theorems across all quadrants.
* `Papers.arxiv_2212_05644.reducedJacobian`,
  `Papers.arxiv_2212_05644.hasFDerivAt_reducedVectorField`,
  `Papers.arxiv_2212_05644.reducedJacobian_eq1_trace`,
  `Papers.arxiv_2212_05644.reducedJacobian_eq2_trace`,
  `Papers.arxiv_2212_05644.reducedJacobian_eq1_det`,
  `Papers.arxiv_2212_05644.reducedJacobian_eq2_det`,
  `Papers.arxiv_2212_05644.charpoly_reducedJacobian_eq1_iff`,
  `Papers.arxiv_2212_05644.charpoly_reducedJacobian_eq2_iff`: Jacobian matrix, `C¹` Fréchet
  differentiability, and characteristic-polynomial eigenvalue equations.

## Source correspondence

Covers `fput_csf_arXiv.tex`, Section 4.2 (`lines 460–490`):
- `\eqref{theta_1_2}`–`\eqref{equicrit}` (`lines 460–480`): `eqDisc`, `eqDelta1`, `eqDelta2`,
  `eqDelta`, `eqTheta1`, `eqTheta2`, `eqEigSq1`, `eqEigSq2`, `eqEigSq`,
  `reducedVectorField_eqDelta1_eq_zero`, `reducedVectorField_eqDelta2_eq_zero`,
  `eqDisc_nonneg_of_reducedVectorField_eq_zero`, `reducedJacobian`,
  `hasFDerivAt_reducedVectorField`, `charpoly_reducedJacobian_eq1_iff`,
  `charpoly_reducedJacobian_eq2_iff`.

## Formalization Notes

In `fput_csf_arXiv.tex` (`lines 461–464`, `\eqref{theta_1_2}`), the phase angles are written with
`θ₂ = π / 2` unconditionally and `θ₁ = 0` (`Btilde > 0`) vs `θ₁ = π / 2` (`Btilde < 0`). Because
`P - Δ > 0` takes the positive square root `s = √(2 (P - Δ)) > 0` in `\eqref{theta3}`, for general
`Atilde ≠ 0` the first equilibrium requires `θ₁ = 0` iff `0 < (√(eqDisc e C) - 1) / Atilde` (which
agrees with `Btilde > 0` vs `Btilde < 0` whenever `Δ₁ ∈ reducedOpenDomain e C`, proved in
`eqTheta1_of_mem_reducedOpenDomain`), while the second equilibrium requires `θ₂ = π / 2` for
`Atilde > 0` and `θ₂ = 0` for `Atilde < 0` (`eqTheta2`, `reducedVectorField_eqDelta2_eq_zero`).
See `Bifurcation.lean` (`theta2_pi_div_two_counterexample_neg_Atilde`) and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_05644

open Matrix

/-! ### 1. Equilibrium Coordinates, Phase Angles, and Algebraic Factorizations -/

/-- Equilibrium discriminant `1 + 6 * Atilde * (Atilde + Btilde) * C`. -/
def eqDisc (e : EnvelopeCoeffs) (C : ℝ) : ℝ := 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C
/-- Definitional formula for `eqDisc`. -/
theorem eqDisc_def (e : EnvelopeCoeffs) :
    eqDisc e = fun C ↦ 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C := by rfl
/-- Pointwise evaluation formula for `eqDisc`. -/
@[simp, grind =] theorem eqDisc_apply (e : EnvelopeCoeffs) (C : ℝ) :
    eqDisc e C = 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C := by rfl

/-- First equilibrium `Δ`-coordinate `Δ₁` of the reduced polar system. -/
noncomputable def eqDelta1 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C + Real.sqrt (eqDisc e C) - 1) *
    (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde)
/-- Definitional formula for `eqDelta1`. -/
theorem eqDelta1_def (e : EnvelopeCoeffs) : eqDelta1 e = fun C ↦
    (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C + Real.sqrt (eqDisc e C) - 1) *
      (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde) := by rfl
/-- Pointwise evaluation formula for `eqDelta1`. -/
@[simp, grind =] theorem eqDelta1_apply (e : EnvelopeCoeffs) (C : ℝ) : eqDelta1 e C =
    (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C + Real.sqrt (eqDisc e C) - 1) *
      (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde) := by rfl

/-- Second equilibrium `Δ`-coordinate `Δ₂` of the reduced polar system. -/
noncomputable def eqDelta2 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C - Real.sqrt (eqDisc e C) - 1) *
    (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde)
/-- Definitional formula for `eqDelta2`. -/
theorem eqDelta2_def (e : EnvelopeCoeffs) : eqDelta2 e = fun C ↦
    (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C - Real.sqrt (eqDisc e C) - 1) *
      (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde) := by rfl
/-- Pointwise evaluation formula for `eqDelta2`. -/
@[simp, grind =] theorem eqDelta2_apply (e : EnvelopeCoeffs) (C : ℝ) : eqDelta2 e C =
    (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C - Real.sqrt (eqDisc e C) - 1) *
      (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde) := by rfl

/-- Indexed equilibrium `Δ`-coordinate for `j : Fin 2` (`0 ↦ Δ₁`, `1 ↦ Δ₂`). -/
noncomputable def eqDelta (e : EnvelopeCoeffs) (C : ℝ) (j : Fin 2) : ℝ :=
  (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C -
    (-1 : ℝ) ^ (j.1 + 1) * Real.sqrt (eqDisc e C) - 1) *
    (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde)
/-- Definitional formula for `eqDelta`. -/
theorem eqDelta_def (e : EnvelopeCoeffs) (C : ℝ) : eqDelta e C = fun j : Fin 2 ↦
    (6 * e.Atilde ^ 2 * C - 3 * e.Atilde * e.Btilde * C -
      (-1 : ℝ) ^ (j.1 + 1) * Real.sqrt (eqDisc e C) - 1) *
      (e.Atilde + e.Btilde) / (18 * e.Atilde ^ 2 * e.Btilde) := by rfl
/-- Evaluation of `eqDelta` at `0 : Fin 2`. -/
@[simp, grind =] theorem eqDelta_zero (e : EnvelopeCoeffs) (C : ℝ) :
    eqDelta e C 0 = eqDelta1 e C := by
  simp only [eqDelta, eqDelta1, Fin.val_zero, zero_add, pow_one]; ring
/-- Evaluation of `eqDelta` at `1 : Fin 2`. -/
@[simp, grind =] theorem eqDelta_one (e : EnvelopeCoeffs) (C : ℝ) :
    eqDelta e C 1 = eqDelta2 e C := by
  simp only [eqDelta, eqDelta2, Fin.val_one, one_add_one_eq_two, neg_one_sq, one_mul]

/-- Phase coordinate `θ₁` of the first equilibrium in `[0, π)`, equal to `0` when
`0 < (√(eqDisc e C) - 1) / Atilde` and `π / 2` otherwise. -/
noncomputable def eqTheta1 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 0 else Real.pi / 2
/-- Definitional formula for `eqTheta1`. -/
theorem eqTheta1_def (e : EnvelopeCoeffs) : eqTheta1 e = fun C ↦
    if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 0 else Real.pi / 2 := by rfl
/-- Pointwise evaluation formula for `eqTheta1`. -/
@[simp, grind =] theorem eqTheta1_apply (e : EnvelopeCoeffs) (C : ℝ) :
    eqTheta1 e C = if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 0 else Real.pi / 2 := by rfl

/-- When `0 < Atilde`, `eqTheta1 e C` simplifies to `if 1 < √(eqDisc e C) then 0 else π / 2`. -/
theorem eqTheta1_of_Atilde_pos {e : EnvelopeCoeffs} (hA : 0 < e.Atilde) (C : ℝ) :
    eqTheta1 e C = if 1 < Real.sqrt (eqDisc e C) then 0 else Real.pi / 2 := by
  rw [eqTheta1_apply]
  exact if_congr ((div_pos_iff_of_pos_right hA).trans sub_pos) rfl rfl

/-- Phase coordinate `θ₂` of the second equilibrium in `[0, π)`, equal to `π / 2` when
`0 ≤ Atilde` and `0` when `Atilde < 0`. -/
noncomputable def eqTheta2 (e : EnvelopeCoeffs) : ℝ :=
  if 0 ≤ e.Atilde then Real.pi / 2 else 0
/-- Definitional formula for `eqTheta2`. -/
theorem eqTheta2_def :
    eqTheta2 = fun e : EnvelopeCoeffs ↦ if 0 ≤ e.Atilde then Real.pi / 2 else 0 := by rfl
/-- Pointwise evaluation formula for `eqTheta2`. -/
@[simp, grind =] theorem eqTheta2_apply (e : EnvelopeCoeffs) :
    eqTheta2 e = if 0 ≤ e.Atilde then Real.pi / 2 else 0 := by rfl

/-- For `0 ≤ Atilde`, the second equilibrium phase angle is `eqTheta2 e = π / 2`. -/
theorem eqTheta2_of_Atilde_nonneg {e : EnvelopeCoeffs} (hA : 0 ≤ e.Atilde) :
    eqTheta2 e = Real.pi / 2 := by rw [eqTheta2_apply]; split_ifs; rfl

/-- For `Atilde < 0`, the second equilibrium phase angle is `eqTheta2 e = 0`. -/
theorem eqTheta2_of_Atilde_neg {e : EnvelopeCoeffs} (hA : e.Atilde < 0) :
    eqTheta2 e = 0 := by
  rw [eqTheta2_apply]; split_ifs with h
  · exfalso; linarith
  · rfl

/-- Squared eigenvalue `λ₁ ^ 2` of the Jacobian at the first equilibrium. -/
noncomputable def eqEigSq1 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C - 6 * Real.sqrt (eqDisc e C)) / 9
/-- Definitional formula for `eqEigSq1`. -/
theorem eqEigSq1_def (e : EnvelopeCoeffs) : eqEigSq1 e = fun C ↦
    (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C -
      6 * Real.sqrt (eqDisc e C)) / 9 := by rfl
/-- Pointwise evaluation formula for `eqEigSq1`. -/
@[simp, grind =] theorem eqEigSq1_apply (e : EnvelopeCoeffs) (C : ℝ) : eqEigSq1 e C =
    (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C -
      6 * Real.sqrt (eqDisc e C)) / 9 := by rfl

/-- Squared eigenvalue `λ₂ ^ 2` of the Jacobian at the second equilibrium. -/
noncomputable def eqEigSq2 (e : EnvelopeCoeffs) (C : ℝ) : ℝ :=
  (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C + 6 * Real.sqrt (eqDisc e C)) / 9
/-- Definitional formula for `eqEigSq2`. -/
theorem eqEigSq2_def (e : EnvelopeCoeffs) : eqEigSq2 e = fun C ↦
    (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C +
      6 * Real.sqrt (eqDisc e C)) / 9 := by rfl
/-- Pointwise evaluation formula for `eqEigSq2`. -/
@[simp, grind =] theorem eqEigSq2_apply (e : EnvelopeCoeffs) (C : ℝ) : eqEigSq2 e C =
    (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C +
      6 * Real.sqrt (eqDisc e C)) / 9 := by rfl

/-- Indexed squared eigenvalue `(λ ^ (j)) ^ 2` for `j : Fin 2` (`0 ↦ λ₁ ^ 2`, `1 ↦ λ₂ ^ 2`). -/
noncomputable def eqEigSq (e : EnvelopeCoeffs) (C : ℝ) (j : Fin 2) : ℝ :=
  (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C +
    6 * (-1 : ℝ) ^ (j.1 + 1) * Real.sqrt (eqDisc e C)) / 9
/-- Definitional formula for `eqEigSq`. -/
theorem eqEigSq_def (e : EnvelopeCoeffs) (C : ℝ) : eqEigSq e C = fun j : Fin 2 ↦
    (-3 - 18 * e.Atilde ^ 2 * C - 18 * e.Atilde * e.Btilde * C +
      6 * (-1 : ℝ) ^ (j.1 + 1) * Real.sqrt (eqDisc e C)) / 9 := by rfl
/-- Evaluation of `eqEigSq` at `0 : Fin 2`. -/
@[simp, grind =] theorem eqEigSq_zero (e : EnvelopeCoeffs) (C : ℝ) :
    eqEigSq e C 0 = eqEigSq1 e C := by
  simp only [eqEigSq, eqEigSq1, Fin.val_zero, zero_add, pow_one]; ring
/-- Evaluation of `eqEigSq` at `1 : Fin 2`. -/
@[simp, grind =] theorem eqEigSq_one (e : EnvelopeCoeffs) (C : ℝ) :
    eqEigSq e C 1 = eqEigSq2 e C := by
  simp only [eqEigSq, eqEigSq2, Fin.val_one, one_add_one_eq_two, neg_one_sq, mul_one]

/-- Exact identity `2 * (P(Δ₁) - Δ₁) = ((√(eqDisc e C) - 1) / (3 * Atilde)) ^ 2`. -/
theorem eq_two_mul_P_sub_Delta1 {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    2 * (polarPFromDelta e C (eqDelta1 e C) - eqDelta1 e C) =
      ((Real.sqrt (eqDisc e C) - 1) / (3 * e.Atilde)) ^ 2 := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [polarPFromDelta_sub_self e hAB, eqDelta1_apply]
  calc _ = ((1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) - 2 * Real.sqrt (eqDisc e C) + 1) /
          (9 * e.Atilde ^ 2) := by field_simp [hA, hB, hAB]; ring
    _ = _ := by rw [hD]; ring

/-- Exact identity `2 * (P(Δ₂) - Δ₂) = ((√(eqDisc e C) + 1) / (3 * Atilde)) ^ 2`. -/
theorem eq_two_mul_P_sub_Delta2 {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    2 * (polarPFromDelta e C (eqDelta2 e C) - eqDelta2 e C) =
      ((Real.sqrt (eqDisc e C) + 1) / (3 * e.Atilde)) ^ 2 := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [polarPFromDelta_sub_self e hAB, eqDelta2_apply]
  calc _ = ((1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) + 2 * Real.sqrt (eqDisc e C) + 1) /
          (9 * e.Atilde ^ 2) := by field_simp [hA, hB, hAB]; ring
    _ = _ := by rw [hD]; ring

/-- Exact identity `9 * Atilde * Btilde * (P(Δ₁) + Δ₁) = (√(eqDisc e C) - 1) *
(√(eqDisc e C) + 2)`. -/
theorem eq_nine_mul_P_add_Delta1 {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    9 * e.Atilde * e.Btilde * (polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C) =
      (Real.sqrt (eqDisc e C) - 1) * (Real.sqrt (eqDisc e C) + 2) := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [polarPFromDelta_add_self e hAB, eqDelta1_apply]
  calc _ = (1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) + Real.sqrt (eqDisc e C) - 2 := by
        field_simp [hA, hB, hAB]; ring
    _ = _ := by rw [hD]; ring

/-- Exact identity `9 * Atilde * Btilde * (P(Δ₂) + Δ₂) = (√(eqDisc e C) - 2) *
(√(eqDisc e C) + 1)`. -/
theorem eq_nine_mul_P_add_Delta2 {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    9 * e.Atilde * e.Btilde * (polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C) =
      (Real.sqrt (eqDisc e C) - 2) * (Real.sqrt (eqDisc e C) + 1) := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [polarPFromDelta_add_self e hAB, eqDelta2_apply]
  calc _ = (1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) - Real.sqrt (eqDisc e C) - 2 := by
        field_simp [hA, hB, hAB]; ring
    _ = _ := by rw [hD]; ring

/-- Exact factorization `eqEigSq1 e C = -√(eqDisc e C) * (√(eqDisc e C) + 2) / 3`. -/
theorem eqEigSq1_factor (e : EnvelopeCoeffs) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    eqEigSq1 e C = -Real.sqrt (eqDisc e C) * (Real.sqrt (eqDisc e C) + 2) / 3 := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [eqEigSq1_apply]
  calc _ = (-3 * (1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) - 6 * Real.sqrt (eqDisc e C)) /
          9 := by ring
    _ = _ := by rw [hD]; ring

/-- Exact factorization `eqEigSq2 e C = -√(eqDisc e C) * (√(eqDisc e C) - 2) / 3`. -/
theorem eqEigSq2_factor (e : EnvelopeCoeffs) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    eqEigSq2 e C = -Real.sqrt (eqDisc e C) * (Real.sqrt (eqDisc e C) - 2) / 3 := by
  have hD : 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C = Real.sqrt (eqDisc e C) ^ 2 :=
    (Real.sq_sqrt hdisc).symm
  rw [eqEigSq2_apply]
  calc _ = (-3 * (1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C) + 6 * Real.sqrt (eqDisc e C)) /
          9 := by ring
    _ = _ := by rw [hD]; ring

/-- Whenever `eqDelta1 e C ∈ reducedOpenDomain e C` (`0 < P(Δ₁) + Δ₁`), the phase angle `eqTheta1`
depends only on the sign of `Btilde`: `0` for `Btilde > 0` and `π / 2` for `Btilde < 0`. -/
theorem eqTheta1_of_mem_reducedOpenDomain {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (hmem : eqDelta1 e C ∈ reducedOpenDomain e C) :
    eqTheta1 e C = if 0 < e.Btilde then 0 else Real.pi / 2 := by
  have hPadd : 0 < polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C :=
    (mem_reducedOpenDomain_iff.mp hmem).2
  have hD2 : 0 < Real.sqrt (eqDisc e C) + 2 := by linarith [Real.sqrt_nonneg (eqDisc e C)]
  have hrel : ((Real.sqrt (eqDisc e C) - 1) / e.Atilde) * (Real.sqrt (eqDisc e C) + 2) =
      9 * e.Btilde * (polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C) := by
    have h9 := eq_nine_mul_P_add_Delta1 hA hB hAB hdisc
    field_simp [hA]; linarith
  have hiff : 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde ↔ 0 < e.Btilde := by
    constructor
    · intro hpos
      have hmul : 0 < 9 * e.Btilde * (polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C) := by
        rw [← hrel]; exact mul_pos hpos hD2
      nlinarith
    · intro hBpos
      have hmul : 0 < ((Real.sqrt (eqDisc e C) - 1) / e.Atilde) *
          (Real.sqrt (eqDisc e C) + 2) := by
        rw [hrel]; positivity
      exact (mul_pos_iff_of_pos_right hD2).mp hmul
  rw [eqTheta1_apply]
  exact if_congr hiff rfl rfl

/-! ### 2. Equilibrium Zero Verification and Discriminant Necessity -/

private lemma sin_two_eqTheta1 (e : EnvelopeCoeffs) (C : ℝ) : Real.sin (2 * eqTheta1 e C) = 0 := by
  rw [eqTheta1_apply]; split_ifs
  · rw [mul_zero, Real.sin_zero]
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]

private lemma cos_two_eqTheta1 (e : EnvelopeCoeffs) (C : ℝ) :
    Real.cos (2 * eqTheta1 e C) =
      if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 1 else -1 := by
  rw [eqTheta1_apply]; split_ifs
  · rw [mul_zero, Real.cos_zero]
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]

private lemma sin_two_eqTheta2 (e : EnvelopeCoeffs) : Real.sin (2 * eqTheta2 e) = 0 := by
  rw [eqTheta2_apply]; split_ifs
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  · rw [mul_zero, Real.sin_zero]

private lemma cos_two_eqTheta2 (e : EnvelopeCoeffs) :
    Real.cos (2 * eqTheta2 e) = if 0 ≤ e.Atilde then -1 else 1 := by
  rw [eqTheta2_apply]; split_ifs
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  · rw [mul_zero, Real.cos_zero]

private lemma reducedVectorField_eq_zero_of_eq {e : EnvelopeCoeffs} {C Δ θ s : ℝ} (hs : 0 ≤ s)
    (hsin : Real.sin (2 * θ) = 0) (h2P : 2 * (polarPFromDelta e C Δ - Δ) = s ^ 2)
    (hnum : 2 * e.Atilde * Real.cos (2 * θ) * (-s ^ 2 / 2) +
      e.Btilde * Real.cos (2 * θ) * (Δ + polarPFromDelta e C Δ) - s = 0) :
    reducedVectorField e C (Δ, θ) = 0 := by
  rw [reducedVectorField_apply]; ext <;> dsimp only [Prod.fst_zero, Prod.snd_zero]
  · rw [reducedDeltaRHS_apply, hsin]; ring
  · rw [reducedThetaRHS_apply, h2P, Real.sqrt_sq hs,
      show Δ - polarPFromDelta e C Δ = -s ^ 2 / 2 by linarith, hnum, neg_zero, zero_div]

/-- Equilibrium verification for `(eqDelta1 e C, eqTheta1 e C)` across all quadrants (`Atilde ≠ 0`,
`Btilde ≠ 0`, `Atilde + Btilde ≠ 0`, `0 ≤ eqDisc e C`, `eqDisc e C ≠ 1`). -/
theorem reducedVectorField_eqDelta1_eq_zero {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ}
    (hdisc : 0 ≤ eqDisc e C) (hne : eqDisc e C ≠ 1) :
    reducedVectorField e C (eqDelta1 e C, eqTheta1 e C) = 0 := by
  let D := Real.sqrt (eqDisc e C)
  have hD_ne1 : D ≠ 1 := fun h ↦ hne (by
    have := congrArg (· ^ 2) h; rwa [one_pow, Real.sq_sqrt hdisc] at this)
  have h2P := eq_two_mul_P_sub_Delta1 hA hB hAB hdisc
  have hP_add : e.Btilde * (eqDelta1 e C + polarPFromDelta e C (eqDelta1 e C)) =
      (D - 1) * (D + 2) / (9 * e.Atilde) := by
    have h9 := eq_nine_mul_P_add_Delta1 hA hB hAB hdisc; field_simp [hA]; linarith
  have hquot_ne : (D - 1) / e.Atilde ≠ 0 := div_ne_zero (sub_ne_zero.mpr hD_ne1) hA
  have hcos := cos_two_eqTheta1 e C
  split_ifs at hcos with hq
  · have hs_nn : 0 ≤ (D - 1) / (3 * e.Atilde) := by
      rw [show (D - 1) / (3 * e.Atilde) = ((D - 1) / e.Atilde) / 3 by ring]; linarith
    refine reducedVectorField_eq_zero_of_eq hs_nn (sin_two_eqTheta1 e C) h2P ?_
    rw [hcos, mul_one, mul_one, hP_add]; field_simp [hA]; ring
  · have hq_neg : (D - 1) / e.Atilde < 0 := lt_of_le_of_ne (not_lt.mp hq) hquot_ne
    have hs_nn : 0 ≤ (1 - D) / (3 * e.Atilde) := by
      rw [show (1 - D) / (3 * e.Atilde) = -((D - 1) / e.Atilde) / 3 by ring]; linarith
    refine reducedVectorField_eq_zero_of_eq hs_nn (sin_two_eqTheta1 e C) (by rw [h2P]; ring) ?_
    rw [hcos, show e.Btilde * (-1 : ℝ) * (eqDelta1 e C + polarPFromDelta e C (eqDelta1 e C)) =
      -(e.Btilde * (eqDelta1 e C + polarPFromDelta e C (eqDelta1 e C))) by ring, hP_add]
    field_simp [hA]; ring

/-- Equilibrium verification for `(eqDelta2 e C, eqTheta2 e)` across all quadrants (`Atilde ≠ 0`,
`Btilde ≠ 0`, `Atilde + Btilde ≠ 0`, `0 ≤ eqDisc e C`). -/
theorem reducedVectorField_eqDelta2_eq_zero {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    reducedVectorField e C (eqDelta2 e C, eqTheta2 e) = 0 := by
  let D := Real.sqrt (eqDisc e C)
  have hD_pos : 0 < D + 1 := by linarith [Real.sqrt_nonneg (eqDisc e C)]
  have h2P := eq_two_mul_P_sub_Delta2 hA hB hAB hdisc
  have hP_add : e.Btilde * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C)) =
      (D - 2) * (D + 1) / (9 * e.Atilde) := by
    have h9 := eq_nine_mul_P_add_Delta2 hA hB hAB hdisc; field_simp [hA]; linarith
  have hcos := cos_two_eqTheta2 e
  split_ifs at hcos with hA_nn
  · have hA_pos : 0 < e.Atilde := lt_of_le_of_ne hA_nn hA.symm
    refine reducedVectorField_eq_zero_of_eq (s := (D + 1) / (3 * e.Atilde))
      (div_nonneg hD_pos.le (by linarith)) (sin_two_eqTheta2 e) h2P ?_
    rw [hcos, show e.Btilde * (-1 : ℝ) * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C)) =
      -(e.Btilde * (eqDelta2 e C + polarPFromDelta e C (eqDelta2 e C))) by ring, hP_add]
    field_simp [hA]; ring
  · have hA_neg : e.Atilde < 0 := not_le.mp hA_nn
    refine reducedVectorField_eq_zero_of_eq (s := (D + 1) / (-3 * e.Atilde))
      (div_nonneg hD_pos.le (by linarith)) (sin_two_eqTheta2 e) (by rw [h2P]; ring) ?_
    rw [hcos, mul_one, mul_one, hP_add]; field_simp [hA]; ring

/-- Equilibrium verification for `(eqDelta2 e C, π / 2)` when `0 < Atilde`. -/
theorem reducedVectorField_eqDelta2_pi_div_two_eq_zero {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    reducedVectorField e C (eqDelta2 e C, Real.pi / 2) = 0 := by
  rw [← eqTheta2_of_Atilde_nonneg hA.le]
  exact reducedVectorField_eqDelta2_eq_zero hA.ne' hB hAB hdisc

/-- Necessity of the discriminant bound `0 ≤ eqDisc e C`: if `reducedVectorField e C (Δ, θ) = 0` at
any point with `0 < polarPFromDelta e C Δ - Δ` and `Atilde + Btilde ≠ 0`, then `0 ≤ eqDisc e C`. -/
theorem eqDisc_nonneg_of_reducedVectorField_eq_zero {e : EnvelopeCoeffs}
    (hAB : e.Atilde + e.Btilde ≠ 0) {C Δ θ : ℝ}
    (hpos : 0 < polarPFromDelta e C Δ - Δ)
    (heq : reducedVectorField e C (Δ, θ) = 0) : 0 ≤ eqDisc e C := by
  let P := polarPFromDelta e C Δ
  let s := Real.sqrt (2 * (P - Δ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by dsimp [P]; linarith)
  have hs_sq : s ^ 2 = 2 * (P - Δ) := Real.sq_sqrt (by dsimp [P]; linarith)
  have hC_lin : (e.Atilde + e.Btilde) * C = e.Atilde * (P - Δ) + e.Btilde * (P + Δ) := by
    dsimp [P]; rw [polarPFromDelta_apply]; field_simp [hAB]; ring
  by_cases hPadd : P + Δ = 0
  · rw [eqDisc_apply, show 1 + 6 * e.Atilde * (e.Atilde + e.Btilde) * C =
      1 + 6 * e.Atilde * ((e.Atilde + e.Btilde) * C) by ring, hC_lin, hPadd, mul_zero, add_zero]
    have hPsub : 0 < P - Δ := hpos
    nlinarith [sq_nonneg e.Atilde]
  · have h1 : reducedDeltaRHS e C Δ θ = 0 := by
      have := congrArg Prod.fst heq; rwa [reducedVectorField_apply] at this
    have h2 : reducedThetaRHS e C Δ θ = 0 := by
      have := congrArg Prod.snd heq; rwa [reducedVectorField_apply] at this
    rw [reducedDeltaRHS_apply] at h1
    change s * Real.sin (2 * θ) * (P + Δ) * (e.Atilde + e.Btilde) / 2 = 0 at h1
    have hsin : Real.sin (2 * θ) = 0 := by
      have hm : s * Real.sin (2 * θ) * (P + Δ) * (e.Atilde + e.Btilde) = 0 := by linarith
      rcases mul_eq_zero.mp hm with hm1 | hAB0
      · rcases mul_eq_zero.mp hm1 with hm2 | hP0
        · exact (mul_eq_zero.mp hm2).resolve_left hs_pos.ne'
        · exact absurd hP0 hPadd
      · exact absurd hAB0 hAB
    have hcos_sq : Real.cos (2 * θ) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq (2 * θ); rw [hsin] at h; linarith
    rw [reducedThetaRHS_apply] at h2
    change -(2 * e.Atilde * Real.cos (2 * θ) * (Δ - P) +
      e.Btilde * Real.cos (2 * θ) * (Δ + P) - s) / (2 * s) = 0 at h2
    have hnum : 2 * e.Atilde * Real.cos (2 * θ) * (Δ - P) +
        e.Btilde * Real.cos (2 * θ) * (Δ + P) - s = 0 := by
      have hne : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_pos.ne'
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hne)
    have hdisc_sq : eqDisc e C = (3 * e.Atilde * Real.cos (2 * θ) * s + 1) ^ 2 := by
      rw [eqDisc_apply]
      linear_combination 6 * e.Atilde * hC_lin +
        6 * e.Atilde * Real.cos (2 * θ) * hnum -
        (3 * e.Atilde ^ 2 + 6 * e.Atilde ^ 2 * Real.cos (2 * θ) ^ 2) * hs_sq -
        (3 * e.Atilde ^ 2 * s ^ 2 + 6 * e.Atilde * e.Btilde * (P + Δ)) * hcos_sq
    rw [hdisc_sq]; exact sq_nonneg _

/-- Non-existence of equilibria when `eqDisc e C < 0`: the reduced vector field has no zeros on
`{Δ | 0 < polarPFromDelta e C Δ - Δ} × ℝ` (and in particular on `reducedDomain e C × ℝ`). -/
theorem reducedVectorField_ne_zero_of_eqDisc_neg {e : EnvelopeCoeffs}
    (hAB : e.Atilde + e.Btilde ≠ 0) {C Δ θ : ℝ} (hdisc : eqDisc e C < 0)
    (hpos : 0 < polarPFromDelta e C Δ - Δ) :
    reducedVectorField e C (Δ, θ) ≠ 0 :=
  fun heq ↦ hdisc.not_ge (eqDisc_nonneg_of_reducedVectorField_eq_zero hAB hpos heq)

/-! ### 3. Jacobian Matrix, Smoothness, Trace, Determinant, and Characteristic Polynomial -/

/-- Exact `2 × 2` Jacobian matrix of `reducedVectorField e C` at `(Δ, θ)`. -/
noncomputable def reducedJacobian (e : EnvelopeCoeffs) (C Δ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let m := (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)
  let P := polarPFromDelta e C Δ; let s := Real.sqrt (2 * (P - Δ))
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then ((e.Atilde + e.Btilde) / 2) * Real.sin (2 * θ) *
        ((m - 1) * (P + Δ) / s + (m + 1) * s)
      else s * (P + Δ) * (e.Atilde + e.Btilde) * Real.cos (2 * θ)
    else if j = 0 then ((e.Atilde * (m - 1) - e.Btilde * (m + 1)) / (2 * s) +
        e.Btilde * (m - 1) * (P + Δ) / (2 * s ^ 3)) * Real.cos (2 * θ)
      else (2 * e.Atilde * (Δ - P) + e.Btilde * (Δ + P)) * Real.sin (2 * θ) / s

/-- Definitional formula for `reducedJacobian`. -/
theorem reducedJacobian_def (e : EnvelopeCoeffs) (C Δ θ : ℝ) : reducedJacobian e C Δ θ =
    let m := (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde)
    let P := polarPFromDelta e C Δ; let s := Real.sqrt (2 * (P - Δ))
    Matrix.of fun i j ↦
      if i = 0 then if j = 0 then ((e.Atilde + e.Btilde) / 2) * Real.sin (2 * θ) *
          ((m - 1) * (P + Δ) / s + (m + 1) * s)
        else s * (P + Δ) * (e.Atilde + e.Btilde) * Real.cos (2 * θ)
      else if j = 0 then ((e.Atilde * (m - 1) - e.Btilde * (m + 1)) / (2 * s) +
          e.Btilde * (m - 1) * (P + Δ) / (2 * s ^ 3)) * Real.cos (2 * θ)
        else (2 * e.Atilde * (Δ - P) + e.Btilde * (Δ + P)) * Real.sin (2 * θ) / s := by rfl
/-- `(0, 0)` entry of `reducedJacobian`. -/
@[simp, grind =] theorem reducedJacobian_zero_zero (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedJacobian e C Δ θ 0 0 = ((e.Atilde + e.Btilde) / 2) * Real.sin (2 * θ) *
      (((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1) * (polarPFromDelta e C Δ + Δ) /
        Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) +
      ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) + 1) *
        Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) := by rw [reducedJacobian_def]; simp
/-- `(0, 1)` entry of `reducedJacobian`. -/
@[simp, grind =] theorem reducedJacobian_zero_one (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedJacobian e C Δ θ 0 1 = Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) *
      (polarPFromDelta e C Δ + Δ) * (e.Atilde + e.Btilde) * Real.cos (2 * θ) := by
  rw [reducedJacobian_def]; simp
/-- `(1, 0)` entry of `reducedJacobian`. -/
@[simp, grind =] theorem reducedJacobian_one_zero (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedJacobian e C Δ θ 1 0 =
      ((e.Atilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1) -
        e.Btilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) + 1)) /
          (2 * Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))) +
        e.Btilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1) *
          (polarPFromDelta e C Δ + Δ) /
          (2 * Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) ^ 3)) * Real.cos (2 * θ) := by
  rw [reducedJacobian_def]; simp
/-- `(1, 1)` entry of `reducedJacobian`. -/
@[simp, grind =] theorem reducedJacobian_one_one (e : EnvelopeCoeffs) (C Δ θ : ℝ) :
    reducedJacobian e C Δ θ 1 1 = (2 * e.Atilde * (Δ - polarPFromDelta e C Δ) +
      e.Btilde * (Δ + polarPFromDelta e C Δ)) * Real.sin (2 * θ) /
      Real.sqrt (2 * (polarPFromDelta e C Δ - Δ)) := by rw [reducedJacobian_def]; simp

private lemma contDiffAt_reducedVectorField (e : EnvelopeCoeffs) (C Δ θ : ℝ)
    (hpos : 0 < polarPFromDelta e C Δ - Δ) : ContDiffAt ℝ 1 (reducedVectorField e C) (Δ, θ) := by
  let m := (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde); let P : ℝ × ℝ → ℝ := fun p ↦ m * p.1 + C
  let g : ℝ × ℝ → ℝ := fun p ↦ 2 * (P p - p.1); let s : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (g p)
  let p₀ : ℝ × ℝ := (Δ, θ)
  have hg_pos : 0 < g p₀ := by simpa [g, P, m, p₀, polarPFromDelta_apply] using mul_pos two_pos hpos
  have hP_c1 : ContDiffAt ℝ 1 P p₀ := (contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const
  have hs_c1 : ContDiffAt ℝ 1 s p₀ := (show s = fun p ↦ g p ^ (1 / 2 : ℝ) from funext fun p ↦
    Real.sqrt_eq_rpow _) ▸ (contDiffAt_const.mul (hP_c1.sub contDiffAt_fst)).rpow
    contDiffAt_const hg_pos.ne'
  have hsin_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2)) p₀ :=
    Real.contDiff_sin.contDiffAt.comp p₀ (contDiffAt_const.mul contDiffAt_snd)
  have hcos_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos (2 * p.2)) p₀ :=
    Real.contDiff_cos.contDiffAt.comp p₀ (contDiffAt_const.mul contDiffAt_snd)
  have hf_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ reducedDeltaRHS e C p.1 p.2) p₀ := by
    have hfun : (fun p : ℝ × ℝ ↦ reducedDeltaRHS e C p.1 p.2) =
        fun p ↦ s p * Real.sin (2 * p.2) * (P p + p.1) * (e.Atilde + e.Btilde) / 2 :=
      funext fun p ↦ by simp [reducedDeltaRHS_apply, polarPFromDelta_apply, s, g, P, m]
    rw [hfun]
    exact (((hs_c1.mul hsin_c1).mul (hP_c1.add contDiffAt_fst)).mul contDiffAt_const).div_const 2
  have hg2_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ reducedThetaRHS e C p.1 p.2) p₀ := by
    have hnum_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ -(2 * e.Atilde * Real.cos (2 * p.2) *
        (p.1 - P p) + e.Btilde * Real.cos (2 * p.2) * (p.1 + P p) - s p)) p₀ :=
      (((contDiffAt_const.mul hcos_c1).mul (contDiffAt_fst.sub hP_c1)).add
        ((contDiffAt_const.mul hcos_c1).mul (contDiffAt_fst.add hP_c1)) |>.sub hs_c1).neg
    have hdiv := hnum_c1.div ((contDiffAt_const (c := (2 : ℝ))).mul hs_c1)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hg_pos).ne')
    rwa [show (fun p : ℝ × ℝ ↦ reducedThetaRHS e C p.1 p.2) = (fun p ↦ -(2 * e.Atilde *
        Real.cos (2 * p.2) * (p.1 - P p) + e.Btilde * Real.cos (2 * p.2) * (p.1 + P p) - s p)) /
        (fun p ↦ 2 * s p) from funext fun p ↦ by
      simp [reducedThetaRHS_apply, polarPFromDelta_apply, P, s, g, m]]
  simpa only [reducedVectorField_def] using hf_c1.prodMk hg2_c1

private lemma reducedTheta_fderiv_alg (A B C Δ m s v₁ v₂ c2 s2 : ℝ) (hs : s ≠ 0)
    (hsq : s ^ 2 = 2 * (m * Δ + C - Δ)) :
    (-(2 * A * c2 * (Δ - (m * Δ + C)) + B * c2 * (Δ + (m * Δ + C)) - s) *
        (2 * ((m - 1) / s * v₁) * -((2 * s) ^ 2)⁻¹) +
      (2 * s)⁻¹ * -((2 * A * c2) * ((1 - m) * v₁) + (Δ - (m * Δ + C)) * (2 * A * (-2 * s2 * v₂)) +
        (B * c2 * (v₁ + m * v₁) + (Δ + (m * Δ + C)) * (B * (-2 * s2 * v₂))) -
        (m - 1) / s * v₁)) =
    ((A * (m - 1) - B * (m + 1)) / (2 * s) +
      B * (m - 1) * (m * Δ + C + Δ) / (2 * s ^ 3)) * c2 * v₁ +
      (2 * A * (Δ - (m * Δ + C)) + B * (Δ + (m * Δ + C))) * s2 / s * v₂ := by
  have hC : C = s ^ 2 / 2 - m * Δ + Δ := by linarith [hsq]
  rw [hC]; field_simp [hs]; ring

/-- Smoothness (`C¹`) and exact Fréchet derivative of `reducedVectorField e C` at every `(Δ, θ)`
satisfying `0 < polarPFromDelta e C Δ - Δ`. -/
theorem hasFDerivAt_reducedVectorField (e : EnvelopeCoeffs) (C Δ θ : ℝ)
    (hpos : 0 < polarPFromDelta e C Δ - Δ) :
    ContDiffAt ℝ 1 (reducedVectorField e C) (Δ, θ) ∧
      HasFDerivAt (reducedVectorField e C)
        (ODE.prodMatrixCLM (reducedJacobian e C Δ θ)) (Δ, θ) := by
  refine ⟨contDiffAt_reducedVectorField e C Δ θ hpos, ?_⟩
  let m := (e.Atilde - e.Btilde) / (e.Atilde + e.Btilde); let P : ℝ × ℝ → ℝ := fun p ↦ m * p.1 + C
  let g : ℝ × ℝ → ℝ := fun p ↦ 2 * (P p - p.1); let s : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (g p)
  let p₀ : ℝ × ℝ := (Δ, θ)
  have hg_pos : 0 < g p₀ := by simpa [g, P, m, p₀, polarPFromDelta_apply] using mul_pos two_pos hpos
  have hs_pos : 0 < s p₀ := Real.sqrt_pos.mpr hg_pos
  have hs_sq : s p₀ ^ 2 = g p₀ := Real.sq_sqrt hg_pos.le
  let F1 := ContinuousLinearMap.fst ℝ ℝ ℝ; let F2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) F1 p₀ := F1.hasFDerivAt
  have hsnd_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) F2 p₀ := F2.hasFDerivAt
  have hP_d : HasFDerivAt P (m • F1) p₀ := by simpa [P] using (hfst_d.const_mul m).add_const C
  have hPadd_d : HasFDerivAt (fun p ↦ P p + p.1) ((m + 1) • F1) p₀ := (hP_d.add hfst_d).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by change m * F1 v + F1 v = (m + 1) * F1 v; ring)
  have hPsub_d : HasFDerivAt (fun p ↦ p.1 - P p) ((1 - m) • F1) p₀ := (hfst_d.sub hP_d).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by change F1 v - m * F1 v = (1 - m) * F1 v; ring)
  have hs_d : HasFDerivAt s (((m - 1) / s p₀) • F1) p₀ :=
    (((hP_d.sub hfst_d).const_mul 2).sqrt hg_pos.ne').congr_fderiv (ContinuousLinearMap.ext fun v ↦
      by change (1 / (2 * s p₀)) * (2 * (m * v.1 - v.1)) = ((m - 1) / s p₀) * v.1
         field_simp [hs_pos.ne'])
  have hsin_d : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2)) ((2 * Real.cos (2 * θ)) • F2)
      p₀ := ((Real.hasDerivAt_sin (2 * p₀.2)).comp_hasFDerivAt p₀ (hsnd_d.const_mul 2) :
      HasFDerivAt (Real.sin ∘ fun p : ℝ × ℝ ↦ 2 * p.2)
        (Real.cos (2 * p₀.2) • ((2 : ℝ) • F2)) p₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦
      by change Real.cos (2 * θ) * (2 * v.2) = (2 * Real.cos (2 * θ)) * v.2; ring)
  have hcos_d : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos (2 * p.2)) ((-2 * Real.sin (2 * θ)) • F2)
      p₀ := ((Real.hasDerivAt_cos (2 * p₀.2)).comp_hasFDerivAt p₀ (hsnd_d.const_mul 2) :
      HasFDerivAt (Real.cos ∘ fun p : ℝ × ℝ ↦ 2 * p.2)
        ((-Real.sin (2 * p₀.2)) • ((2 : ℝ) • F2)) p₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦
      by change -Real.sin (2 * θ) * (2 * v.2) = (-2 * Real.sin (2 * θ)) * v.2; ring)
  have hf_d : HasFDerivAt (fun p : ℝ × ℝ ↦ reducedDeltaRHS e C p.1 p.2)
      (reducedJacobian e C Δ θ 0 0 • F1 + reducedJacobian e C Δ θ 0 1 • F2) p₀ := by
    have hmul := ((hs_d.mul hsin_d).mul hPadd_d).const_mul ((e.Atilde + e.Btilde) / 2)
    rw [show (fun p : ℝ × ℝ ↦ reducedDeltaRHS e C p.1 p.2) = fun p ↦ ((e.Atilde + e.Btilde) / 2) *
        (s p * Real.sin (2 * p.2) * (P p + p.1)) from funext fun p ↦ by
      simp only [reducedDeltaRHS_apply, polarPFromDelta_apply, P, s, g, m]; ring]
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, F1, F2,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', reducedJacobian_zero_zero,
      reducedJacobian_zero_one, polarPFromDelta_apply]
    dsimp [s, P, g, m, p₀]; ring
  have hg2_d : HasFDerivAt (fun p : ℝ × ℝ ↦ reducedThetaRHS e C p.1 p.2)
      (reducedJacobian e C Δ θ 1 0 • F1 + reducedJacobian e C Δ θ 1 1 • F2) p₀ := by
    let num : ℝ × ℝ → ℝ := fun p ↦ -(2 * e.Atilde * Real.cos (2 * p.2) * (p.1 - P p) +
      e.Btilde * Real.cos (2 * p.2) * (p.1 + P p) - s p)
    have hnum_d := ((((hcos_d.const_mul (2 * e.Atilde)).mul hPsub_d).add
      ((hcos_d.const_mul e.Btilde).mul (hfst_d.add hP_d))).sub hs_d).neg
    have hinv_d : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 * s p)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((2 * s p₀) ^ 2)⁻¹)).comp
          ((2 : ℝ) • (((m - 1) / s p₀) • F1))) p₀ :=
      (hasFDerivAt_inv (by positivity : 2 * s p₀ ≠ 0)).comp p₀ (hs_d.const_mul 2)
    rw [show (fun p : ℝ × ℝ ↦ reducedThetaRHS e C p.1 p.2) = fun p ↦ num p * (2 * s p)⁻¹ from
      funext fun p ↦ by simp [reducedThetaRHS_apply, polarPFromDelta_apply, div_eq_mul_inv, num, P,
        s, g, m]]
    refine (hnum_d.mul hinv_d).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, F1, F2,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      reducedJacobian_one_zero, reducedJacobian_one_one, polarPFromDelta_apply]
    have halg := reducedTheta_fderiv_alg e.Atilde e.Btilde C Δ m (s p₀) v.1 v.2
      (Real.cos (2 * θ)) (Real.sin (2 * θ)) hs_pos.ne' hs_sq
    dsimp only [num, P, p₀] at *
    change -(2 * e.Atilde * Real.cos (2 * θ) * (Δ - (m * Δ + C)) +
        e.Btilde * Real.cos (2 * θ) * (Δ + (m * Δ + C)) - s (Δ, θ)) *
      (2 * ((m - 1) / s (Δ, θ) * v.1) * -((2 * s (Δ, θ)) ^ 2)⁻¹) +
      (2 * s (Δ, θ))⁻¹ * -(2 * e.Atilde * Real.cos (2 * θ) * ((1 - m) * v.1) +
        (Δ - (m * Δ + C)) * (2 * e.Atilde * (-2 * Real.sin (2 * θ) * v.2)) +
        (e.Btilde * Real.cos (2 * θ) * (v.1 + m * v.1) +
          (Δ + (m * Δ + C)) * (e.Btilde * (-2 * Real.sin (2 * θ) * v.2))) -
        (m - 1) / s (Δ, θ) * v.1) = _
    rw [show Real.sqrt (2 * (m * Δ + C - Δ)) = s (Δ, θ) from rfl]
    convert halg using 2
  rw [reducedVectorField_def]
  exact (hf_d.prodMk hg2_d).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [ODE.prodMatrixCLM_apply, F1, F2])

/-- Vanishing trace of `reducedJacobian` at `(eqDelta1 e C, eqTheta1 e C)`. -/
theorem reducedJacobian_eq1_trace (e : EnvelopeCoeffs) (C : ℝ) :
    (reducedJacobian e C (eqDelta1 e C) (eqTheta1 e C)).trace = 0 := by
  rw [Matrix.trace_fin_two, reducedJacobian_zero_zero, reducedJacobian_one_one,
    sin_two_eqTheta1]; ring

/-- Vanishing trace of `reducedJacobian` at `(eqDelta2 e C, eqTheta2 e)`. -/
theorem reducedJacobian_eq2_trace (e : EnvelopeCoeffs) (C : ℝ) :
    (reducedJacobian e C (eqDelta2 e C) (eqTheta2 e)).trace = 0 := by
  rw [Matrix.trace_fin_two, reducedJacobian_zero_zero, reducedJacobian_one_one,
    sin_two_eqTheta2]; ring

/-- Vanishing trace of `reducedJacobian` at `(eqDelta2 e C, π / 2)`. -/
theorem reducedJacobian_eq2_pi_div_two_trace (e : EnvelopeCoeffs) (C : ℝ) :
    (reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).trace = 0 := by
  rw [Matrix.trace_fin_two, reducedJacobian_zero_zero, reducedJacobian_one_one,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]; ring

private lemma neg_det_reducedJacobian_of_sin_zero {e : EnvelopeCoeffs}
    (hAB : e.Atilde + e.Btilde ≠ 0) {C Δ θ : ℝ} (hpos : 0 < polarPFromDelta e C Δ - Δ)
    (hsin : Real.sin (2 * θ) = 0) : -(reducedJacobian e C Δ θ).det =
      -2 * e.Atilde * e.Btilde * (polarPFromDelta e C Δ + Δ) -
      e.Btilde ^ 2 * (polarPFromDelta e C Δ + Δ) ^ 2 / (2 * (polarPFromDelta e C Δ - Δ)) := by
  let s := Real.sqrt (2 * (polarPFromDelta e C Δ - Δ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * (polarPFromDelta e C Δ - Δ) := Real.sq_sqrt (by linarith)
  have hcos_sq : Real.cos (2 * θ) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq (2 * θ); rw [hsin] at h; linarith
  rw [Matrix.det_fin_two, reducedJacobian_zero_zero, reducedJacobian_zero_one,
    reducedJacobian_one_zero, reducedJacobian_one_one, hsin]
  simp only [mul_zero, zero_mul, zero_div, zero_sub, neg_neg]
  calc _ = ((s * (polarPFromDelta e C Δ + Δ) * (e.Atilde + e.Btilde)) *
        ((e.Atilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1) -
          e.Btilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) + 1)) / (2 * s) +
        e.Btilde * ((e.Atilde - e.Btilde) / (e.Atilde + e.Btilde) - 1) *
          (polarPFromDelta e C Δ + Δ) / (2 * s ^ 3))) * Real.cos (2 * θ) ^ 2 := by ring
    _ = _ := by rw [hcos_sq, mul_one]; field_simp [hAB, hs_pos.ne', hpos.ne']; rw [hs_sq]; ring

/-- Determinant formula `-(reducedJacobian e C Δ₁ θ₁).det = eqEigSq1 e C` for all `Atilde ≠ 0`. -/
theorem reducedJacobian_eq1_det {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) (hne : eqDisc e C ≠ 1) :
    -(reducedJacobian e C (eqDelta1 e C) (eqTheta1 e C)).det = eqEigSq1 e C := by
  have hD_ne1 : Real.sqrt (eqDisc e C) ≠ 1 := fun h ↦ hne (by
    have := congrArg (· ^ 2) h; rwa [one_pow, Real.sq_sqrt hdisc] at this)
  have hpos : 0 < polarPFromDelta e C (eqDelta1 e C) - eqDelta1 e C := by
    have h2 := eq_two_mul_P_sub_Delta1 hA hB hAB hdisc
    linarith [sq_pos_of_ne_zero
      (div_ne_zero (sub_ne_zero.mpr hD_ne1) (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hA))]
  have hP_add : polarPFromDelta e C (eqDelta1 e C) + eqDelta1 e C =
      (Real.sqrt (eqDisc e C) - 1) * (Real.sqrt (eqDisc e C) + 2) / (9 * e.Atilde * e.Btilde) := by
    have h9 := eq_nine_mul_P_add_Delta1 hA hB hAB hdisc; field_simp [hA, hB]; linarith
  rw [neg_det_reducedJacobian_of_sin_zero hAB hpos (sin_two_eqTheta1 e C),
    eq_two_mul_P_sub_Delta1 hA hB hAB hdisc, hP_add, eqEigSq1_factor e hdisc]
  field_simp [hA, hB, sub_ne_zero.mpr hD_ne1]; ring

/-- Determinant formula `-(reducedJacobian e C Δ₂ θ₂).det = eqEigSq2 e C` for all `Atilde ≠ 0`. -/
theorem reducedJacobian_eq2_det {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0) (hB : e.Btilde ≠ 0)
    (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    -(reducedJacobian e C (eqDelta2 e C) (eqTheta2 e)).det = eqEigSq2 e C := by
  let D := Real.sqrt (eqDisc e C); have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hpos : 0 < polarPFromDelta e C (eqDelta2 e C) - eqDelta2 e C := by
    have h2 := eq_two_mul_P_sub_Delta2 hA hB hAB hdisc
    linarith [sq_pos_of_ne_zero
      (div_ne_zero (by linarith : D + 1 ≠ 0) (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hA))]
  have hP_add : polarPFromDelta e C (eqDelta2 e C) + eqDelta2 e C =
      (D - 2) * (D + 1) / (9 * e.Atilde * e.Btilde) := by
    have h9 := eq_nine_mul_P_add_Delta2 hA hB hAB hdisc; field_simp [hA, hB]; linarith
  rw [neg_det_reducedJacobian_of_sin_zero hAB hpos (sin_two_eqTheta2 e),
    eq_two_mul_P_sub_Delta2 hA hB hAB hdisc, hP_add, eqEigSq2_factor e hdisc]
  field_simp [hA, hB, show D + 1 ≠ 0 by linarith]; ring

/-- Determinant formula `-(reducedJacobian e C Δ₂ (π / 2)).det = eqEigSq2 e C` when
`0 < Atilde`. -/
theorem reducedJacobian_eq2_pi_div_two_det {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C) :
    -(reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).det = eqEigSq2 e C := by
  rw [← eqTheta2_of_Atilde_nonneg hA.le]
  exact reducedJacobian_eq2_det hA.ne' hB hAB hdisc

private lemma charpoly_eval_eq_zero_iff_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) {lamSq : ℝ} (hdet : -M.det = lamSq) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ ^ 2 = (lamSq : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
    ← Matrix.det_fin_two, htr, show M.det = -lamSq by linarith]
  simp [sub_eq_add_neg, add_eq_zero_iff_eq_neg]

/-- Characteristic-polynomial eigenvalue equivalence `μ ^ 2 = eqEigSq1 e C` at `(Δ₁, θ₁)` for all
`Atilde ≠ 0`. -/
theorem charpoly_reducedJacobian_eq1_iff {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ}
    (hdisc : 0 ≤ eqDisc e C) (hne : eqDisc e C ≠ 1) (μ : ℂ) :
    ((reducedJacobian e C (eqDelta1 e C) (eqTheta1 e C)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 = (eqEigSq1 e C : ℂ) :=
  charpoly_eval_eq_zero_iff_sq
    (reducedJacobian_eq1_trace e C) (reducedJacobian_eq1_det hA hB hAB hdisc hne) μ

/-- Characteristic-polynomial eigenvalue equivalence `μ ^ 2 = eqEigSq2 e C` at `(Δ₂, θ₂)` for all
`Atilde ≠ 0`. -/
theorem charpoly_reducedJacobian_eq2_iff {e : EnvelopeCoeffs} (hA : e.Atilde ≠ 0)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (μ : ℂ) :
    ((reducedJacobian e C (eqDelta2 e C) (eqTheta2 e)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 = (eqEigSq2 e C : ℂ) :=
  charpoly_eval_eq_zero_iff_sq
    (reducedJacobian_eq2_trace e C) (reducedJacobian_eq2_det hA hB hAB hdisc) μ

/-- Characteristic-polynomial eigenvalue equivalence `μ ^ 2 = eqEigSq2 e C` at `(Δ₂, π / 2)` when
`0 < Atilde`. -/
theorem charpoly_reducedJacobian_eq2_pi_div_two_iff {e : EnvelopeCoeffs} (hA : 0 < e.Atilde)
    (hB : e.Btilde ≠ 0) (hAB : e.Atilde + e.Btilde ≠ 0) {C : ℝ} (hdisc : 0 ≤ eqDisc e C)
    (μ : ℂ) :
    ((reducedJacobian e C (eqDelta2 e C) (Real.pi / 2)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 = (eqEigSq2 e C : ℂ) :=
  charpoly_eval_eq_zero_iff_sq
    (reducedJacobian_eq2_pi_div_two_trace e C)
    (reducedJacobian_eq2_pi_div_two_det hA hB hAB hdisc) μ

end Papers.arxiv_2212_05644
