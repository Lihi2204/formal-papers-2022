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

public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2210_06119.ReactionNetworks

import PaperLib.Analysis.ODE.AnalyticFlow
import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Analytic.Inverse

/-!
# Transformed Coordinates, Constant of Motion, and Planar Hamiltonian Center

Real-analytic coordinate diffeomorphism `\Psi`, conjugated three-dimensional dynamics, constant of
motion `V` and planar Hamiltonian `H`, and global real-analytic planar Hamiltonian flow
`\widehat{\Phi}` with minimal period `\tau_q` for Murad Banaji, Balázs Boros, and Josef Hofbauer,
*The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation*
(`arXiv:2210.06119`), formalized under standard Lean axioms.

## Main declarations

- **Coordinate diffeomorphism and conjugacy**: `Papers.«arxiv-2210.06119».xyPosSet`,
  `Papers.«arxiv-2210.06119».hopfAlpha`, `Papers.«arxiv-2210.06119».coordPsi`,
  `Papers.«arxiv-2210.06119».coordPsiInv`,
  `Papers.«arxiv-2210.06119».coordPsiOpenPartialHomeomorph`,
  `Papers.«arxiv-2210.06119».transformedField`,
  `Papers.«arxiv-2210.06119».hasDerivWithinAt_coordPsi_comp`,
  `Papers.«arxiv-2210.06119».hasDerivWithinAt_coordPsiInv_comp`,
  `Papers.«arxiv-2210.06119».trajectory_verticalHopfField_iff_transformedField`.
- **Constant of motion and Hamiltonian**: `Papers.«arxiv-2210.06119».potentialQ`,
  `Papers.«arxiv-2210.06119».hamiltonianH`, `Papers.«arxiv-2210.06119».lyapunovV`,
  `Papers.«arxiv-2210.06119».isCompact_hamiltonianH_sublevel`,
  `Papers.«arxiv-2210.06119».hamiltonianH_coordPsi_eq_lyapunovV_sub`,
  `Papers.«arxiv-2210.06119».hasDerivWithinAt_lyapunovV`,
  `Papers.«arxiv-2210.06119».lyapunovV_eq_const_Icc`.
- **Planar Hamiltonian global analytic flow and minimal period**:
  `Papers.«arxiv-2210.06119».planarField`,
  `Papers.«arxiv-2210.06119».planarFlow`, `Papers.«arxiv-2210.06119».planarFlowObj`,
  `Papers.«arxiv-2210.06119».analyticOnNhd_planarFlow`, `Papers.«arxiv-2210.06119».negTurnPoint`,
  `Papers.«arxiv-2210.06119».planarFlow_neg_zero_q`, `Papers.«arxiv-2210.06119».planarPeriod`,
  `Papers.«arxiv-2210.06119».planarFlow_planarPeriod`,
  `Papers.«arxiv-2210.06119».planarFlow_eq_self_iff_int_mul`,
  `Papers.«arxiv-2210.06119».existsUnique_planarFlow_orbit`,
  `Papers.«arxiv-2210.06119».analyticOnNhd_planarPeriod`.

## Source correspondence

- `sections/3_analysis.tex`:
  - `\label{thm:main}`(i): `Papers.«arxiv-2210.06119».lyapunovV`,
    `Papers.«arxiv-2210.06119».hasDerivWithinAt_lyapunovV`,
    `Papers.«arxiv-2210.06119».lyapunovV_eq_const_Icc`.
  - `\label{eq:Psi}` and `\label{eq:ode_pqr}`: `Papers.«arxiv-2210.06119».coordPsi`,
    `Papers.«arxiv-2210.06119».coordPsiInv`,
    `Papers.«arxiv-2210.06119».coordPsiOpenPartialHomeomorph`,
    `Papers.«arxiv-2210.06119».transformedField`,
    `Papers.«arxiv-2210.06119».trajectory_verticalHopfField_iff_transformedField`.
  - Planar Hamiltonian subsystem (`H`, `\widehat{\Phi}`, global center, `\tau_q`):
    `Papers.«arxiv-2210.06119».hamiltonianH`, `Papers.«arxiv-2210.06119».planarField`,
    `Papers.«arxiv-2210.06119».planarFlow`, `Papers.«arxiv-2210.06119».analyticOnNhd_planarFlow`,
    `Papers.«arxiv-2210.06119».negTurnPoint`, `Papers.«arxiv-2210.06119».planarPeriod`,
    `Papers.«arxiv-2210.06119».existsUnique_planarFlow_orbit`,
    `Papers.«arxiv-2210.06119».analyticOnNhd_planarPeriod`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped ContDiff Topology

open ODE

namespace Papers.arxiv_2210_06119

/-! ## 1. Analytic Coordinate Diffeomorphism `\Psi` and Transformed ODE -/

/-- The open subset `{x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1}` where both `x` and `y` are positive. -/
def xyPosSet : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}

theorem xyPosSet_def : xyPosSet = {x | 0 < x 0 ∧ 0 < x 1} := rfl
@[simp, grind =] theorem mem_xyPosSet_iff {x : Fin 3 → ℝ} : x ∈ xyPosSet ↔ 0 < x 0 ∧ 0 < x 1 :=
  Iff.rfl

/-- `xyPosSet` is open in `Fin 3 → ℝ`. -/
theorem isOpen_xyPosSet : IsOpen xyPosSet :=
  (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 1))

/-- Every point of the positive orthant `posOrthant3` belongs to `xyPosSet`. -/
theorem posOrthant3_subset_xyPosSet : posOrthant3 ⊆ xyPosSet := fun _ hx ↦ ⟨hx 0, hx 1⟩

/-- Scale parameter `\alpha = \sqrt{\kappa_1 \kappa_3 \kappa_4 / \kappa_2}` appearing in `\Psi^{-1}`
and the transformed vector field. -/
noncomputable def hopfAlpha (κ : Fin 4 → ℝ) : ℝ := Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1)

theorem hopfAlpha_def (κ : Fin 4 → ℝ) : hopfAlpha κ = Real.sqrt (κ 0 * κ 2 * κ 3 / κ 1) := rfl

/-- `hopfAlpha κ` is strictly positive when all four rate constants are strictly positive. -/
theorem hopfAlpha_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) : 0 < hopfAlpha κ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (hκ 0) (hκ 2)) (hκ 3)) (hκ 1))

/-- Square identity `(hopfAlpha κ)^2 = κ 0 * κ 2 * κ 3 / κ 1` under nonnegative rate constants. -/
theorem hopfAlpha_sq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    hopfAlpha κ ^ 2 = κ 0 * κ 2 * κ 3 / κ 1 :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (hκ 0) (hκ 2)) (hκ 3)) (hκ 1))

/-- Identity `\alpha / \kappa_1 = \sqrt{\kappa_3 \kappa_4 / (\kappa_1 \kappa_2)}` for positive
rate constants. -/
theorem hopfAlpha_div_zero_eq_sqrt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    hopfAlpha κ / κ 0 = Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)) := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  refine (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) h0.le) (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp

/-- Identity `\alpha / \kappa_3 = \sqrt{\kappa_1 \kappa_4 / (\kappa_2 \kappa_3)}` for positive
rate constants. -/
theorem hopfAlpha_div_two_eq_sqrt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    hopfAlpha κ / κ 2 = Real.sqrt (κ 0 * κ 3 / (κ 1 * κ 2)) := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  refine (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) h2.le) (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp

private lemma hopfAlpha_div_mul_div {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    (hopfAlpha κ / κ 0) * (hopfAlpha κ / κ 2) = κ 3 / κ 1 := by
  have h0 := (hκ 0).ne'; have h1 := (hκ 1).ne'; have h2 := (hκ 2).ne'
  rw [div_mul_div_comm, ← sq, hopfAlpha_sq (fun i ↦ (hκ i).le)]; field_simp

/-- Forward coordinate map `\Psi(x, y, z) = (p, q, r)` mapping `xyPosSet` onto `ℝ³`. -/
noncomputable def coordPsi (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 1 + x 2, Real.log (x 0) + Real.log (x 1) - Real.log (κ 3 / κ 1),
    -Real.log (x 0) + Real.log (Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)))]

theorem coordPsi_def (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    coordPsi κ x = ![x 0 - x 1 + x 2, Real.log (x 0) + Real.log (x 1) - Real.log (κ 3 / κ 1),
      -Real.log (x 0) + Real.log (Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1)))] := rfl

@[simp, grind =] theorem coordPsi_apply_zero (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    coordPsi κ x 0 = x 0 - x 1 + x 2 := rfl
@[simp, grind =] theorem coordPsi_apply_one (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    coordPsi κ x 1 = Real.log (x 0) + Real.log (x 1) - Real.log (κ 3 / κ 1) := rfl
@[simp, grind =] theorem coordPsi_apply_two (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    coordPsi κ x 2 = -Real.log (x 0) + Real.log (Real.sqrt (κ 2 * κ 3 / (κ 0 * κ 1))) := rfl

/-- Inverse coordinate map `\Psi^{-1}(p, q, r) = (x, y, z)` mapping `ℝ³` onto `xyPosSet`. -/
noncomputable def coordPsiInv (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![hopfAlpha κ / κ 0 * Real.exp (-w 2), hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2),
    w 0 - hopfAlpha κ / κ 0 * Real.exp (-w 2) + hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2)]

theorem coordPsiInv_def (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    coordPsiInv κ w =
      ![hopfAlpha κ / κ 0 * Real.exp (-w 2), hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2),
        w 0 - hopfAlpha κ / κ 0 * Real.exp (-w 2) + hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2)] :=
  rfl

@[simp, grind =] theorem coordPsiInv_apply_zero (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    coordPsiInv κ w 0 = hopfAlpha κ / κ 0 * Real.exp (-w 2) := rfl
@[simp, grind =] theorem coordPsiInv_apply_one (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    coordPsiInv κ w 1 = hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2) := rfl
@[simp, grind =] theorem coordPsiInv_apply_two (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    coordPsiInv κ w 2 =
      w 0 - hopfAlpha κ / κ 0 * Real.exp (-w 2) + hopfAlpha κ / κ 2 * Real.exp (w 1 + w 2) := rfl

/-- `coordPsiInv κ` maps every point `w : Fin 3 → ℝ` into `xyPosSet` when `∀ i, 0 < κ i`. -/
theorem coordPsiInv_mem_xyPosSet {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ) :
    coordPsiInv κ w ∈ xyPosSet :=
  ⟨mul_pos (div_pos (hopfAlpha_pos hκ) (hκ 0)) (Real.exp_pos _),
   mul_pos (div_pos (hopfAlpha_pos hκ) (hκ 2)) (Real.exp_pos _)⟩

/-- Right-inverse identity `\Psi(\Psi^{-1}(w)) = w` on `ℝ³` when `∀ i, 0 < κ i`. -/
theorem coordPsi_coordPsiInv {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ) :
    coordPsi κ (coordPsiInv κ w) = w := by
  have ha0 : 0 < hopfAlpha κ / κ 0 := div_pos (hopfAlpha_pos hκ) (hκ 0)
  have ha2 : 0 < hopfAlpha κ / κ 2 := div_pos (hopfAlpha_pos hκ) (hκ 2)
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, coordPsi_apply_one, coordPsiInv_apply_zero, coordPsiInv_apply_one]
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_mul ha2.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, ← hopfAlpha_div_mul_div hκ, Real.log_mul ha0.ne' ha2.ne']; ring
  · simp only [Fin.reduceFinMk, coordPsi_apply_two, coordPsiInv_apply_zero,
      ← hopfAlpha_div_zero_eq_sqrt hκ]
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Left-inverse identity `\Psi^{-1}(\Psi(x)) = x` on `xyPosSet` when `∀ i, 0 < κ i`. -/
theorem coordPsiInv_coordPsi {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {x : Fin 3 → ℝ}
    (hx : x ∈ xyPosSet) : coordPsiInv κ (coordPsi κ x) = x := by
  have ha0 : 0 < hopfAlpha κ / κ 0 := div_pos (hopfAlpha_pos hκ) (hκ 0)
  have ha2 : 0 < hopfAlpha κ / κ 2 := div_pos (hopfAlpha_pos hκ) (hκ 2)
  have hx0_eq : hopfAlpha κ / κ 0 * Real.exp (-coordPsi κ x 2) = x 0 := by
    simp only [coordPsi_apply_two, ← hopfAlpha_div_zero_eq_sqrt hκ]
    rw [show -(-Real.log (x 0) + Real.log (hopfAlpha κ / κ 0)) =
      Real.log (x 0) - Real.log (hopfAlpha κ / κ 0) by ring,
      Real.exp_sub, Real.exp_log hx.1, Real.exp_log ha0, mul_div_cancel₀ _ ha0.ne']
  have hx1_eq : hopfAlpha κ / κ 2 * Real.exp (coordPsi κ x 1 + coordPsi κ x 2) = x 1 := by
    simp only [coordPsi_apply_one, coordPsi_apply_two, ← hopfAlpha_div_zero_eq_sqrt hκ,
      ← hopfAlpha_div_mul_div hκ, Real.log_mul ha0.ne' ha2.ne']
    rw [show Real.log (x 0) + Real.log (x 1) -
        (Real.log (hopfAlpha κ / κ 0) + Real.log (hopfAlpha κ / κ 2)) +
        (-Real.log (x 0) + Real.log (hopfAlpha κ / κ 0)) =
      Real.log (x 1) - Real.log (hopfAlpha κ / κ 2) by ring,
      Real.exp_sub, Real.exp_log hx.2, Real.exp_log ha2, mul_div_cancel₀ _ ha2.ne']
  ext i; fin_cases i
  · exact hx0_eq
  · exact hx1_eq
  · simp only [Fin.reduceFinMk, coordPsiInv_apply_two, hx0_eq, hx1_eq, coordPsi_apply_zero]; ring

/-- `coordPsi κ` is real-analytic at every point `x ∈ xyPosSet`. -/
theorem analyticAt_coordPsi {κ : Fin 4 → ℝ} {x : Fin 3 → ℝ} (hx : x ∈ xyPosSet) :
    AnalyticAt ℝ (coordPsi κ) x := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt x
  have hlog (i : Fin 3) (hi : x i ≠ 0) : AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ Real.log (y i)) x := by
    have hl : AnalyticAt ℝ Real.log (x i) := (Real.contDiffAt_log (n := ω).mpr hi).analyticAt
    exact hl.comp_of_eq (hp i) rfl
  refine analyticAt_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact ((hp 0).sub (hp 1)).add (hp 2)
  · exact ((hlog 0 hx.1.ne').add (hlog 1 hx.2.ne')).sub analyticAt_const
  · exact (hlog 0 hx.1.ne').neg.add analyticAt_const

/-- `coordPsi κ` is real-analytic on `xyPosSet`. -/
theorem analyticOnNhd_coordPsi (κ : Fin 4 → ℝ) : AnalyticOnNhd ℝ (coordPsi κ) xyPosSet :=
  fun _ hx ↦ analyticAt_coordPsi hx

/-- `coordPsiInv κ` is real-analytic at every point `w : Fin 3 → ℝ`. -/
theorem analyticAt_coordPsiInv (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    AnalyticAt ℝ (coordPsiInv κ) w := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ z i) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt w
  have he0 := analyticAt_const (v := hopfAlpha κ / κ 0) |>.mul (hp 2).neg.rexp'
  have he1 := analyticAt_const (v := hopfAlpha κ / κ 2) |>.mul ((hp 1).add (hp 2)).rexp'
  refine analyticAt_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact he0
  · exact he1
  · exact ((hp 0).sub he0).add he1

/-- `coordPsiInv κ` is real-analytic on all of `ℝ³`. -/
theorem analyticOnNhd_coordPsiInv (κ : Fin 4 → ℝ) : AnalyticOnNhd ℝ (coordPsiInv κ) Set.univ :=
  fun w _ ↦ analyticAt_coordPsiInv κ w

/-- Open partial homeomorphism bundling `\Psi : xyPosSet \to ℝ³` and `\Psi^{-1} : ℝ³ \to xyPosSet`
for positive rate constants. -/
noncomputable def coordPsiOpenPartialHomeomorph (κ : Fin 4 → ℝ) (hκ : ∀ i, 0 < κ i) :
    OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ) where
  toFun := coordPsi κ
  invFun := coordPsiInv κ
  source := xyPosSet
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' w _ := coordPsiInv_mem_xyPosSet hκ w
  left_inv' _ hx := coordPsiInv_coordPsi hκ hx
  right_inv' w _ := coordPsi_coordPsiInv hκ w
  open_source := isOpen_xyPosSet
  open_target := isOpen_univ
  continuousOn_toFun := (analyticOnNhd_coordPsi κ).continuousOn
  continuousOn_invFun := (analyticOnNhd_coordPsiInv κ).continuousOn

@[simp, grind =] theorem coordPsiOpenPartialHomeomorph_source (κ : Fin 4 → ℝ)
    (hκ : ∀ i, 0 < κ i) : (coordPsiOpenPartialHomeomorph κ hκ).source = xyPosSet := rfl
@[simp, grind =] theorem coordPsiOpenPartialHomeomorph_target (κ : Fin 4 → ℝ)
    (hκ : ∀ i, 0 < κ i) : (coordPsiOpenPartialHomeomorph κ hκ).target = Set.univ := rfl
@[simp, grind =] theorem coordPsiOpenPartialHomeomorph_apply (κ : Fin 4 → ℝ)
    (hκ : ∀ i, 0 < κ i) (x : Fin 3 → ℝ) :
    coordPsiOpenPartialHomeomorph κ hκ x = coordPsi κ x := rfl
@[simp, grind =] theorem coordPsiOpenPartialHomeomorph_symm_apply (κ : Fin 4 → ℝ)
    (hκ : ∀ i, 0 < κ i) (w : Fin 3 → ℝ) :
    (coordPsiOpenPartialHomeomorph κ hκ).symm w = coordPsiInv κ w := rfl

/-- Transformed vector field
`(-2 \kappa_4 (e^q - 1), \kappa_2 p, -\kappa_1 p + \alpha (e^{-r} - e^{q+r}))`
on `ℝ³` in `(p, q, r)` coordinates. -/
noncomputable def transformedField (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-2 * κ 3 * (Real.exp (w 1) - 1), κ 1 * w 0,
    -κ 0 * w 0 + hopfAlpha κ * (Real.exp (-w 2) - Real.exp (w 1 + w 2))]

theorem transformedField_def (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    transformedField κ w = ![-2 * κ 3 * (Real.exp (w 1) - 1), κ 1 * w 0,
      -κ 0 * w 0 + hopfAlpha κ * (Real.exp (-w 2) - Real.exp (w 1 + w 2))] := rfl

@[simp, grind =] theorem transformedField_apply_zero (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    transformedField κ w 0 = -2 * κ 3 * (Real.exp (w 1) - 1) := rfl
@[simp, grind =] theorem transformedField_apply_one (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    transformedField κ w 1 = κ 1 * w 0 := rfl
@[simp, grind =] theorem transformedField_apply_two (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    transformedField κ w 2 =
      -κ 0 * w 0 + hopfAlpha κ * (Real.exp (-w 2) - Real.exp (w 1 + w 2)) := rfl

/-- `transformedField κ` is real-analytic at every point `w : Fin 3 → ℝ`. -/
theorem analyticAt_transformedField (κ : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    AnalyticAt ℝ (transformedField κ) w := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun z : Fin 3 → ℝ ↦ z i) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt w
  refine analyticAt_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact analyticAt_const.mul ((hp 1).rexp'.sub analyticAt_const)
  · exact analyticAt_const.mul (hp 0)
  · exact (analyticAt_const.mul (hp 0)).add
      (analyticAt_const.mul ((hp 2).neg.rexp'.sub ((hp 1).add (hp 2)).rexp'))

/-- `transformedField κ` is real-analytic on all of `ℝ³`. -/
theorem analyticOnNhd_transformedField (κ : Fin 4 → ℝ) :
    AnalyticOnNhd ℝ (transformedField κ) Set.univ := fun w _ ↦ analyticAt_transformedField κ w

/-- `transformedField κ` is smooth (`C^∞`) on `ℝ³`. -/
theorem contDiff_transformedField (κ : Fin 4 → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (transformedField κ) :=
  contDiff_iff_contDiffAt.mpr fun w ↦ (analyticAt_transformedField κ w).contDiffAt

private lemma exp_coordPsi_one {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {x : Fin 3 → ℝ}
    (hx : x ∈ xyPosSet) : Real.exp (coordPsi κ x 1) = κ 1 * x 0 * x 1 / κ 3 := by
  have h1 := hκ 1; have h3 := hκ 3
  simp only [coordPsi_apply_one, ← Real.log_mul hx.1.ne' hx.2.ne']
  rw [Real.exp_sub, Real.exp_log (mul_pos hx.1 hx.2), Real.exp_log (div_pos h3 h1)]; field_simp

/-- Forward chain-rule conjugacy: at `κ 0 = κ 1 + κ 2` with positive rates, if `x` solves
`verticalHopfField κ` within `s` at `t` with `x t ∈ xyPosSet`, then `\Psi \circ x` solves
`transformedField κ` within `s` at `t`. -/
theorem hasDerivWithinAt_coordPsi_comp {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hxt : x t ∈ xyPosSet) (hx : HasDerivWithinAt x (verticalHopfField κ (x t)) s t) :
    HasDerivWithinAt (coordPsi κ ∘ x) (transformedField κ (coordPsi κ (x t))) s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  have hlog0 : HasDerivWithinAt (fun τ ↦ Real.log (x τ 0)) (κ 0 * x t 2 - κ 1 * x t 1) s t :=
    ((hc 0).log hxt.1.ne').congr_deriv (by
      simp only [verticalHopfField_apply_zero]; exact mul_div_cancel_left₀ _ hxt.1.ne')
  have hlog1 : HasDerivWithinAt (fun τ ↦ Real.log (x τ 1)) (κ 1 * x t 0 - κ 2 * x t 2) s t :=
    ((hc 1).log hxt.2.ne').congr_deriv (by
      simp only [verticalHopfField_apply_one]; exact mul_div_cancel_left₀ _ hxt.2.ne')
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · refine (((hc 0).sub (hc 1)).add (hc 2)).congr_deriv ?_
    have h3ne := (hκ 3).ne'
    simp only [Fin.zero_eta, transformedField_apply_zero, exp_coordPsi_one hκ hxt,
      verticalHopfField_apply_zero, verticalHopfField_apply_one, verticalHopfField_apply_two]
    field_simp; ring
  · refine ((hlog0.add hlog1).sub_const _).congr_deriv ?_
    simp only [Fin.mk_one, transformedField_apply_one, coordPsi_apply_zero]
    linear_combination x t 2 * hcrit
  · refine (hlog0.neg.add_const _).congr_deriv ?_
    have hinv := coordPsiInv_coordPsi hκ hxt
    have hinv0 : hopfAlpha κ * Real.exp (-coordPsi κ (x t) 2) = κ 0 * x t 0 := by
      have h := congrFun hinv 0; simp only [coordPsiInv_apply_zero] at h
      have h0ne := (hκ 0).ne'
      rw [← h]; field_simp
    have hinv1 : hopfAlpha κ * Real.exp (coordPsi κ (x t) 1 + coordPsi κ (x t) 2) =
        κ 2 * x t 1 := by
      have h := congrFun hinv 1; simp only [coordPsiInv_apply_one] at h
      have h2ne := (hκ 2).ne'
      rw [← h]; field_simp
    simp only [Fin.reduceFinMk, transformedField_apply_two, coordPsi_apply_zero]
    rw [mul_sub, hinv0, hinv1]; linear_combination -x t 1 * hcrit

/-- Two-sided derivative form of `hasDerivWithinAt_coordPsi_comp`. -/
theorem hasDerivAt_coordPsi_comp {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hxt : x t ∈ xyPosSet) (hx : HasDerivAt x (verticalHopfField κ (x t)) t) :
    HasDerivAt (coordPsi κ ∘ x) (transformedField κ (coordPsi κ (x t))) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_coordPsi_comp hκ hcrit hxt
    (hasDerivWithinAt_univ.mpr hx))

/-- Inverse chain-rule conjugacy: at `κ 0 = κ 1 + κ 2` with positive rates, if `w` solves
`transformedField κ` within `s` at `t`, then `\Psi^{-1} \circ w` solves `verticalHopfField κ`
within `s` at `t`. -/
theorem hasDerivWithinAt_coordPsiInv_comp {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {w : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w (transformedField κ (w t)) s t) :
    HasDerivWithinAt (coordPsiInv κ ∘ w) (verticalHopfField κ (coordPsiInv κ (w t))) s t := by
  have hc := hasDerivWithinAt_pi.mp hw
  have hd0 : HasDerivWithinAt (fun τ ↦ coordPsiInv κ (w τ) 0)
      (verticalHopfField κ (coordPsiInv κ (w t)) 0) s t := by
    refine (((hc 2).neg.exp).const_mul (hopfAlpha κ / κ 0)).congr_deriv ?_
    have h0ne := (hκ 0).ne'; have h2ne := (hκ 2).ne'
    simp only [transformedField_apply_two, verticalHopfField_apply_zero,
      coordPsiInv_apply_zero, coordPsiInv_apply_one, coordPsiInv_apply_two, Pi.neg_apply]
    field_simp; rw [hcrit]; ring
  have hd1 : HasDerivWithinAt (fun τ ↦ coordPsiInv κ (w τ) 1)
      (verticalHopfField κ (coordPsiInv κ (w t)) 1) s t := by
    refine ((((hc 1).add (hc 2)).exp).const_mul (hopfAlpha κ / κ 2)).congr_deriv ?_
    have h0ne := (hκ 0).ne'; have h2ne := (hκ 2).ne'
    simp only [transformedField_apply_one, transformedField_apply_two, verticalHopfField_apply_one,
      coordPsiInv_apply_zero, coordPsiInv_apply_one, coordPsiInv_apply_two, Pi.add_apply]
    field_simp; rw [hcrit]; ring
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hd0
  · exact hd1
  · refine (((hc 0).sub hd0).add hd1).congr_deriv ?_
    have hprod : (coordPsiInv κ (w t) 0) * (coordPsiInv κ (w t) 1) =
        κ 3 / κ 1 * Real.exp (w t 1) := by
      simp only [coordPsiInv_apply_zero, coordPsiInv_apply_one]
      have hexp : Real.exp (-w t 2) * Real.exp (w t 1 + w t 2) = Real.exp (w t 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_mul_mul_comm, hopfAlpha_div_mul_div hκ, hexp]
    have hexp_w1 : -2 * κ 3 * (Real.exp (w t 1) - 1) =
        -2 * κ 1 * coordPsiInv κ (w t) 0 * coordPsiInv κ (w t) 1 + 2 * κ 3 := by
      have h1ne := (hκ 1).ne'
      rw [mul_assoc (-2 * κ 1), hprod]; field_simp; ring
    simp only [Fin.reduceFinMk, transformedField_apply_zero, hexp_w1,
      verticalHopfField_apply_zero, verticalHopfField_apply_one, verticalHopfField_apply_two]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_coordPsiInv_comp`. -/
theorem hasDerivAt_coordPsiInv_comp {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {w : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hw : HasDerivAt w (transformedField κ (w t)) t) :
    HasDerivAt (coordPsiInv κ ∘ w) (verticalHopfField κ (coordPsiInv κ (w t))) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_coordPsiInv_comp hκ hcrit
    (hasDerivWithinAt_univ.mpr hw))

/-- Bidirectional trajectory equivalence within `s` between `verticalHopfField κ` on `xyPosSet` and
`transformedField κ` on `ℝ³` when `∀ i, 0 < κ i` and `κ 0 = κ 1 + κ 2`. -/
theorem trajectory_verticalHopfField_iff_transformedField_within {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) {x : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hx_mem : ∀ t ∈ s, x t ∈ xyPosSet) :
    (∀ t ∈ s, HasDerivWithinAt x (verticalHopfField κ (x t)) s t) ↔
      (∀ t ∈ s, HasDerivWithinAt (coordPsi κ ∘ x)
        (transformedField κ (coordPsi κ (x t))) s t) := by
  refine ⟨fun hx t ht ↦ hasDerivWithinAt_coordPsi_comp hκ hcrit (hx_mem t ht) (hx t ht),
    fun hw t ht ↦ ?_⟩
  have h1 := hasDerivWithinAt_coordPsiInv_comp hκ hcrit (hw t ht)
  change HasDerivWithinAt (coordPsiInv κ ∘ coordPsi κ ∘ x)
    (verticalHopfField κ (coordPsiInv κ (coordPsi κ (x t)))) s t at h1
  rw [coordPsiInv_coordPsi hκ (hx_mem t ht)] at h1
  exact h1.congr (fun τ hτ ↦ (coordPsiInv_coordPsi hκ (hx_mem τ hτ)).symm)
    (coordPsiInv_coordPsi hκ (hx_mem t ht)).symm

/-- Bidirectional trajectory equivalence on an open set `s` (for two-sided derivatives) between
`verticalHopfField κ` on `xyPosSet` and `transformedField κ` on `ℝ³` when `∀ i, 0 < κ i` and
`κ 0 = κ 1 + κ 2`. -/
theorem trajectory_verticalHopfField_iff_transformedField {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) {x : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hx_mem : ∀ t ∈ s, x t ∈ xyPosSet) :
    (∀ t ∈ s, HasDerivAt x (verticalHopfField κ (x t)) t) ↔
      (∀ t ∈ s, HasDerivAt (coordPsi κ ∘ x) (transformedField κ (coordPsi κ (x t))) t) := by
  refine ⟨fun hx t ht ↦ hasDerivAt_coordPsi_comp hκ hcrit (hx_mem t ht) (hx t ht),
    fun hw t ht ↦ ?_⟩
  have h1 := hasDerivAt_coordPsiInv_comp hκ hcrit (hw t ht)
  change HasDerivAt (coordPsiInv κ ∘ coordPsi κ ∘ x)
    (verticalHopfField κ (coordPsiInv κ (coordPsi κ (x t)))) t at h1
  have hev : (coordPsiInv κ ∘ (coordPsi κ ∘ x)) =ᶠ[𝓝 t] x :=
    Filter.mem_of_superset (hs.mem_nhds ht) fun τ hτ ↦ coordPsiInv_coordPsi hκ (hx_mem τ hτ)
  rw [coordPsiInv_coordPsi hκ (hx_mem t ht)] at h1
  exact h1.congr_of_eventuallyEq hev.symm

/-! ## 2. Constant of Motion `V` and Planar Hamiltonian `H` -/

/-- Scalar potential `2 \kappa_4 (e^q - q - 1)` of the Newtonian `(p, q)` oscillator. -/
noncomputable def potentialQ (κ : Fin 4 → ℝ) (q : ℝ) : ℝ := 2 * κ 3 * (Real.exp q - q - 1)

theorem potentialQ_def (κ : Fin 4 → ℝ) (q : ℝ) :
    potentialQ κ q = 2 * κ 3 * (Real.exp q - q - 1) := rfl
@[simp, grind =] theorem potentialQ_zero (κ : Fin 4 → ℝ) : potentialQ κ 0 = 0 := by
  simp [potentialQ]

/-- Derivative of `potentialQ κ` at any `q : ℝ`. -/
theorem hasDerivAt_potentialQ (κ : Fin 4 → ℝ) (q : ℝ) :
    HasDerivAt (potentialQ κ) (2 * κ 3 * (Real.exp q - 1)) q :=
  ((((Real.hasDerivAt_exp q).sub (hasDerivAt_id q)).sub_const 1).const_mul (2 * κ 3)).congr_deriv
    (by simp)

/-- `potentialQ κ` is strictly increasing on `[0, ∞)` when `0 < κ 3`. -/
theorem strictMonoOn_potentialQ_Ici {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3) :
    StrictMonoOn (potentialQ κ) (Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun q _ ↦ (hasDerivAt_potentialQ κ q).continuousAt.continuousWithinAt)
    (fun q _ ↦ (hasDerivAt_potentialQ κ q).hasDerivWithinAt) fun q hq ↦ by
      rw [interior_Ici] at hq
      exact mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hq))

/-- `potentialQ κ` is strictly decreasing on `(-∞, 0]` when `0 < κ 3`. -/
theorem strictAntiOn_potentialQ_Iic {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3) :
    StrictAntiOn (potentialQ κ) (Iic 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0)
    (fun q _ ↦ (hasDerivAt_potentialQ κ q).continuousAt.continuousWithinAt)
    (fun q _ ↦ (hasDerivAt_potentialQ κ q).hasDerivWithinAt) fun q hq ↦ by
      rw [interior_Iic] at hq
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (Real.exp_lt_one_iff.mpr hq))

/-- `potentialQ κ q ≥ 0` when `0 ≤ κ 3`. -/
theorem potentialQ_nonneg {κ : Fin 4 → ℝ} (hκ3 : 0 ≤ κ 3) (q : ℝ) : 0 ≤ potentialQ κ q :=
  mul_nonneg (by positivity) (by linarith [Real.add_one_le_exp q])

/-- When `0 < κ 3`, `potentialQ κ q = 0 ↔ q = 0`. -/
theorem potentialQ_eq_zero_iff {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3) {q : ℝ} :
    potentialQ κ q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · linarith [strictAntiOn_potentialQ_Iic hκ3 hlt.le le_rfl hlt, potentialQ_zero κ]
  · rfl
  · linarith [strictMonoOn_potentialQ_Ici hκ3 le_rfl hgt.le hgt, potentialQ_zero κ]

private lemma abs_sub_one_le_exp_sub_sub_one (q : ℝ) : |q| - 1 ≤ Real.exp q - q - 1 := by
  rcases le_or_gt q 0 with hq | hq
  · rw [abs_of_nonpos hq]; linarith [Real.exp_pos q]
  · rw [abs_of_pos hq]
    have hsq : (q / 2 + 1) ^ 2 ≤ Real.exp q :=
      (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (q / 2)) 2).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    nlinarith [sq_nonneg (q / 2 - 1)]

/-- Hamiltonian `H(p, q) = (\kappa_2 / 2) p^2 + 2 \kappa_4 (e^q - q - 1)` of the planar `(p, q)`
subsystem. -/
noncomputable def hamiltonianH (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) : ℝ :=
  κ 1 / 2 * pq 0 ^ 2 + potentialQ κ (pq 1)

theorem hamiltonianH_def (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    hamiltonianH κ pq = κ 1 / 2 * pq 0 ^ 2 + potentialQ κ (pq 1) := rfl
@[simp, grind =] theorem hamiltonianH_zero (κ : Fin 4 → ℝ) : hamiltonianH κ 0 = 0 := by
  simp [hamiltonianH]

/-- `hamiltonianH κ` is nonnegative when all rate constants are positive. -/
theorem hamiltonianH_nonneg {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (pq : Fin 2 → ℝ) :
    0 ≤ hamiltonianH κ pq :=
  add_nonneg (mul_nonneg (div_nonneg (hκ 1).le zero_le_two) (sq_nonneg _))
    (potentialQ_nonneg (hκ 3).le _)

/-- When `∀ i, 0 < κ i`, `hamiltonianH κ pq = 0 ↔ pq = 0`. -/
theorem hamiltonianH_eq_zero_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {pq : Fin 2 → ℝ} :
    hamiltonianH κ pq = 0 ↔ pq = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := hκ 1; have h3 := hκ 3
  have hterm1 : 0 ≤ κ 1 / 2 * pq 0 ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hterm2 : 0 ≤ potentialQ κ (pq 1) := potentialQ_nonneg h3.le (pq 1)
  have hp_mul : κ 1 / 2 * pq 0 ^ 2 = 0 := by linarith [hamiltonianH_def κ pq]
  have hp0 : pq 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hp_mul).resolve_left (by positivity))
  have hq0 : pq 1 = 0 := (potentialQ_eq_zero_iff h3).mp (by linarith [hamiltonianH_def κ pq])
  ext i; fin_cases i
  · exact hp0
  · exact hq0

/-- Explicit coordinate bounds `|p| ≤ \sqrt{2 \max(L, 0) / \kappa_2}` and
`|q| ≤ \max(L, 0) / (2 \kappa_4) + 1` on `{pq | hamiltonianH κ pq ≤ L}`. -/
theorem hamiltonianH_coord_bounds {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ}
    {pq : Fin 2 → ℝ} (hpq : hamiltonianH κ pq ≤ L) :
    |pq 0| ≤ Real.sqrt (2 * max L 0 / κ 1) ∧ |pq 1| ≤ max L 0 / (2 * κ 3) + 1 := by
  have h1 := hκ 1; have h3 := hκ 3
  have hM : hamiltonianH κ pq ≤ max L 0 := hpq.trans (le_max_left L 0)
  have hterm1 : 0 ≤ κ 1 / 2 * pq 0 ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hp_sq : pq 0 ^ 2 ≤ 2 * max L 0 / κ 1 := (le_div_iff₀ h1).mpr
    (by linarith [potentialQ_nonneg h3.le (pq 1), hamiltonianH_def κ pq])
  have hpot : 2 * κ 3 * (Real.exp (pq 1) - pq 1 - 1) ≤ max L 0 := by
    linarith [hamiltonianH_def κ pq, potentialQ_def κ (pq 1)]
  have hexp_le : Real.exp (pq 1) - pq 1 - 1 ≤ max L 0 / (2 * κ 3) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hp_sq,
    by linarith [abs_sub_one_le_exp_sub_sub_one (pq 1)]⟩

/-- `hamiltonianH κ` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_hamiltonianH (κ : Fin 4 → ℝ) : Continuous (hamiltonianH κ) := by
  unfold hamiltonianH potentialQ; fun_prop

/-- Every sublevel set `{pq : Fin 2 → ℝ | hamiltonianH κ pq ≤ L}` is compact when `∀ i, 0 < κ i`. -/
theorem isCompact_hamiltonianH_sublevel {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (L : ℝ) :
    IsCompact {pq : Fin 2 → ℝ | hamiltonianH κ pq ≤ L} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_hamiltonianH κ) continuous_const)
    (isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ) |>.mpr
      ⟨max (Real.sqrt (2 * max L 0 / κ 1)) (max L 0 / (2 * κ 3) + 1), fun pq hpq ↦ ?_⟩)
  obtain ⟨hp, hq⟩ := hamiltonianH_coord_bounds hκ hpq
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg
    (le_trans (abs_nonneg _) (hp.trans (le_max_left _ _)))]
  intro i; fin_cases i
  · simpa using hp.trans (le_max_left _ _)
  · simpa using hq.trans (le_max_right _ _)

/-- Constant of motion
`V(x, y, z) = (\kappa_2 / 2)(x - y + z)^2 + 2 \kappa_2 x y - 2 \kappa_4 \log(x y)`
in the original coordinates. -/
noncomputable def lyapunovV (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  κ 1 / 2 * (x 0 - x 1 + x 2) ^ 2 + 2 * κ 1 * x 0 * x 1 - 2 * κ 3 * Real.log (x 0 * x 1)

theorem lyapunovV_def (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    lyapunovV κ x =
      κ 1 / 2 * (x 0 - x 1 + x 2) ^ 2 + 2 * κ 1 * x 0 * x 1 -
        2 * κ 3 * Real.log (x 0 * x 1) := rfl

/-- Exact additive-constant relation between `H(\Psi_0(x), \Psi_1(x))` and `V(x)` on `xyPosSet`. -/
theorem hamiltonianH_coordPsi_eq_lyapunovV_sub {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {x : Fin 3 → ℝ} (hx : x ∈ xyPosSet) :
    hamiltonianH κ ![coordPsi κ x 0, coordPsi κ x 1] =
      lyapunovV κ x - (2 * κ 3 - 2 * κ 3 * Real.log (κ 3 / κ 1)) := by
  have h3ne := (hκ 3).ne'
  have h0 : (![coordPsi κ x 0, coordPsi κ x 1] : Fin 2 → ℝ) 0 = coordPsi κ x 0 := rfl
  have h1 : (![coordPsi κ x 0, coordPsi κ x 1] : Fin 2 → ℝ) 1 = coordPsi κ x 1 := rfl
  rw [hamiltonianH_def, potentialQ_def, h0, h1, exp_coordPsi_one hκ hx, coordPsi_apply_zero,
    coordPsi_apply_one, lyapunovV_def, Real.log_mul hx.1.ne' hx.2.ne']
  field_simp; ring

/-- At the critical parameter `κ 0 = κ 1 + κ 2`, `lyapunovV κ` has zero derivative within `s` along
any trajectory `x` of `verticalHopfField κ` satisfying `0 < x t 0 * x t 1`. -/
theorem hasDerivWithinAt_lyapunovV {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2)
    {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} (hxy : 0 < x t 0 * x t 1)
    (hx : HasDerivWithinAt x (verticalHopfField κ (x t)) s t) :
    HasDerivWithinAt (lyapunovV κ ∘ x) 0 s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  have hu : HasDerivWithinAt (fun τ ↦ x τ 0 - x τ 1 + x τ 2)
      (-2 * κ 1 * x t 0 * x t 1 + 2 * κ 3) s t :=
    (((hc 0).sub (hc 1)).add (hc 2)).congr_deriv (by
      simp only [verticalHopfField_apply_zero, verticalHopfField_apply_one,
        verticalHopfField_apply_two]; ring)
  have hp : HasDerivWithinAt (fun τ ↦ x τ 0 * x τ 1)
      (κ 1 * (x t 0 * x t 1) * (x t 0 - x t 1 + x t 2)) s t :=
    ((hc 0).mul (hc 1)).congr_deriv (by
      simp only [verticalHopfField_apply_zero, verticalHopfField_apply_one]
      linear_combination x t 0 * x t 1 * x t 2 * hcrit)
  have hlog : HasDerivWithinAt (fun τ ↦ Real.log (x τ 0 * x τ 1))
      (κ 1 * (x t 0 - x t 1 + x t 2)) s t :=
    (hp.log hxy.ne').congr_deriv (by
      rw [show κ 1 * (x t 0 * x t 1) * (x t 0 - x t 1 + x t 2) =
        (x t 0 * x t 1) * (κ 1 * (x t 0 - x t 1 + x t 2)) by ring,
        mul_div_cancel_left₀ _ hxy.ne'])
  have hsq : HasDerivWithinAt (fun τ ↦ κ 1 / 2 * (x τ 0 - x τ 1 + x τ 2) ^ 2)
      (κ 1 * (x t 0 - x t 1 + x t 2) * (-2 * κ 1 * x t 0 * x t 1 + 2 * κ 3)) s t :=
    ((hu.pow 2).const_mul (κ 1 / 2)).congr_deriv (by ring)
  have hmul_p : HasDerivWithinAt (fun τ ↦ 2 * κ 1 * x τ 0 * x τ 1)
      (2 * κ 1 * (κ 1 * (x t 0 * x t 1) * (x t 0 - x t 1 + x t 2))) s t := by
    simpa only [mul_assoc] using hp.const_mul (2 * κ 1)
  exact ((hsq.add hmul_p).sub (hlog.const_mul (2 * κ 3))).congr_deriv (by ring)

/-- Two-sided derivative form of `hasDerivWithinAt_lyapunovV`. -/
theorem hasDerivAt_lyapunovV {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2)
    {x : ℝ → Fin 3 → ℝ} {t : ℝ} (hxy : 0 < x t 0 * x t 1)
    (hx : HasDerivAt x (verticalHopfField κ (x t)) t) :
    HasDerivAt (lyapunovV κ ∘ x) 0 t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_lyapunovV hcrit hxy (hasDerivWithinAt_univ.mpr hx))

private theorem eq_const_Icc_of_deriv_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hdw : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s := fun s hs ↦ by
    rw [interior_Icc] at hs; exact (hg_deriv s hs).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Constancy of `lyapunovV κ` on `[a, b]` along any trajectory of `verticalHopfField κ` with
`κ 0 = κ 1 + κ 2` and `0 < x t 0 * x t 1` on `[a, b]`. -/
theorem lyapunovV_eq_const_Icc {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2) {a b : ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxy : ∀ t ∈ Icc a b, 0 < x t 0 * x t 1) :
    ∀ t ∈ Icc a b, lyapunovV κ (x t) = lyapunovV κ (x a) := by
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  exact eq_const_Icc_of_deriv_zero
    (((continuousOn_const.mul (((hc 0).sub (hc 1)).add (hc 2) |>.pow 2)).add
      ((continuousOn_const.mul (hc 0)).mul (hc 1))).sub
      (continuousOn_const.mul (((hc 0).mul (hc 1)).log fun t ht ↦ (hxy t ht).ne')))
    (fun s hs ↦ hasDerivAt_lyapunovV hcrit (hxy s (Ioo_subset_Icc_self hs)) (hx_deriv s hs))

/-- Constancy of `lyapunovV κ` on `[a, ∞)` along any trajectory of `verticalHopfField κ` with
`κ 0 = κ 1 + κ 2` and `0 < x t 0 * x t 1` on `[a, ∞)`. -/
theorem lyapunovV_eq_const_Ici {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2) {a : ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxy : ∀ t ∈ Ici a, 0 < x t 0 * x t 1) :
    ∀ t ∈ Ici a, lyapunovV κ (x t) = lyapunovV κ (x a) := fun t ht ↦
  lyapunovV_eq_const_Icc hcrit (hx_cont.mono fun _ hs ↦ hs.1)
    (fun _ hs ↦ hx_deriv _ hs.1) (fun _ hs ↦ hxy _ hs.1) t ⟨ht, le_rfl⟩

/-- Constancy of `lyapunovV κ` on `ℝ` along any complete trajectory of `verticalHopfField κ` with
`κ 0 = κ 1 + κ 2` and `0 < x t 0 * x t 1` for all `t : ℝ`. -/
theorem lyapunovV_eq_const_univ {κ : Fin 4 → ℝ} (hcrit : κ 0 = κ 1 + κ 2)
    {x : ℝ → Fin 3 → ℝ} (hx_deriv : ∀ t : ℝ, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxy : ∀ t : ℝ, 0 < x t 0 * x t 1) (t a : ℝ) :
    lyapunovV κ (x t) = lyapunovV κ (x a) := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  rcases le_total a t with hat | hta
  · exact lyapunovV_eq_const_Icc hcrit hcont.continuousOn (fun s _ ↦ hx_deriv s)
      (fun s _ ↦ hxy s) t ⟨hat, le_rfl⟩
  · exact (lyapunovV_eq_const_Icc hcrit hcont.continuousOn (fun s _ ↦ hx_deriv s)
      (fun s _ ↦ hxy s) a ⟨hta, le_rfl⟩).symm

/-! ## 3. Planar Hamiltonian Global Analytic Flow `\widehat{\Phi}` and Minimal Period `\tau_q` -/

/-- Planar Hamiltonian vector field `(-2 \kappa_4 (e^q - 1), \kappa_2 p)` on `Fin 2 → ℝ`. -/
noncomputable def planarField (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-2 * κ 3 * (Real.exp (pq 1) - 1), κ 1 * pq 0]

theorem planarField_def (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    planarField κ pq = ![-2 * κ 3 * (Real.exp (pq 1) - 1), κ 1 * pq 0] := rfl
@[simp, grind =] theorem planarField_apply_zero (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    planarField κ pq 0 = -2 * κ 3 * (Real.exp (pq 1) - 1) := rfl
@[simp, grind =] theorem planarField_apply_one (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    planarField κ pq 1 = κ 1 * pq 0 := rfl

/-- `planarField κ` is real-analytic at every point `pq : Fin 2 → ℝ`. -/
theorem analyticAt_planarField (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    AnalyticAt ℝ (planarField κ) pq := by
  have hp (i : Fin 2) : AnalyticAt ℝ (fun z : Fin 2 → ℝ ↦ z i) pq :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).analyticAt pq
  refine analyticAt_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact analyticAt_const.mul ((hp 1).rexp'.sub analyticAt_const)
  · exact analyticAt_const.mul (hp 0)

/-- `planarField κ` is real-analytic on all of `ℝ²`. -/
theorem analyticOnNhd_planarField (κ : Fin 4 → ℝ) :
    AnalyticOnNhd ℝ (planarField κ) Set.univ := fun pq _ ↦ analyticAt_planarField κ pq

/-- Fréchet derivative of `hamiltonianH κ` at `pq : Fin 2 → ℝ`. -/
theorem hasFDerivAt_hamiltonianH (κ : Fin 4 → ℝ) (pq : Fin 2 → ℝ) :
    HasFDerivAt (hamiltonianH κ)
      ((κ 1 * pq 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * κ 3 * (Real.exp (pq 1) - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) pq := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ κ 1 / 2 * z 0 ^ 2)
      ((κ 1 * pq 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) pq := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := pq)
    refine (((hasDerivAt_pow 2 (pq 0)).const_mul (κ 1 / 2)).comp_hasFDerivAt pq hp).congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ potentialQ κ (z 1))
      ((2 * κ 3 * (Real.exp (pq 1) - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) pq := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := pq)
    have hcomp := (hasDerivAt_potentialQ κ (pq 1)).comp_hasFDerivAt pq hp
    exact hcomp
  exact h0.add h1

/-- Global two-sided trajectory existence for `planarField κ` under positive rate constants. -/
theorem exists_global_planarSol {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (pq₀ : Fin 2 → ℝ) :
    ∃ γ : ℝ → Fin 2 → ℝ, γ 0 = pq₀ ∧ ∀ t : ℝ, HasDerivAt γ (planarField κ (γ t)) t := by
  have hv_c1 : ContDiffOn ℝ 1 (planarField κ) Set.univ :=
    (contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_planarField κ z).contDiffAt).contDiffOn
  have hK : IsCompact {pq ∈ (Set.univ : Set (Fin 2 → ℝ)) |
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) pq = 0 ∧ hamiltonianH κ pq ≤ hamiltonianH κ pq₀} := by
    simpa using isCompact_hamiltonianH_sublevel hκ (hamiltonianH κ pq₀)
  obtain ⟨γp, hγp0, hγp, -⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel isOpen_univ hv_c1
      (fun z _ ↦ hasFDerivAt_hamiltonianH κ z)
      (fun z _ ↦ by simp [planarField]; ring_nf; exact le_rfl)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (fun _ _ ↦ rfl) (mem_univ pq₀) hK
  obtain ⟨γm, hγm0, hγm, -⟩ :=
    ODE.existsUnique_globalForward_of_lyapunov_compactSublevel isOpen_univ hv_c1.neg
      (fun z _ ↦ hasFDerivAt_hamiltonianH κ z)
      (fun z _ ↦ by simp [planarField]; ring_nf; exact le_rfl)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (fun _ _ ↦ rfl) (mem_univ pq₀) hK
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ if 0 ≤ t then γp t else γm (-t)
  refine ⟨γ, by simp [γ, hγp0], fun t ↦ ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hcomp : HasDerivAt (fun s ↦ γm (-s)) (planarField κ (γm (-t))) t := by
      simpa [Function.comp_def] using
        ((hγm (-t) (neg_nonneg.mpr hneg.le)).2.2.2).scomp t (hasDerivAt_neg t)
    simpa [γ, not_le_of_gt hneg] using hcomp.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hneg) fun s hs ↦ by
        dsimp only [γ]; simp [not_le_of_gt hs])
  · have hright : HasDerivWithinAt γ (planarField κ pq₀) (Ici 0) 0 := by
      have h0 := (hγp 0 le_rfl).2.2.2.hasDerivWithinAt (s := Ici 0)
      rw [hγp0] at h0
      exact h0.congr (fun s hs ↦ by dsimp only [γ]; simp [show 0 ≤ s from hs]) (by simp [γ, hγp0])
    have hleft : HasDerivWithinAt γ (planarField κ pq₀) (Iic 0) 0 := by
      have h0 : HasDerivAt (fun s ↦ γm (-s)) (planarField κ pq₀) 0 := by
        have hd := (hγm 0 le_rfl).2.2.2; rw [hγm0] at hd
        have hd' : HasDerivAt γm (-planarField κ pq₀) (-(0 : ℝ)) := by simpa using hd
        simpa [Function.comp_def] using hd'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      refine h0.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [γ, hγp0, hγm0])
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp [γ, hγp0, hγm0]
      · dsimp only [γ]; simp [not_le_of_gt hlt]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; simpa [γ, hγp0] using hunion
  · simpa [γ, hpos.le] using ((hγp t hpos.le).2.2.2).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hpos) fun s hs ↦ by dsimp only [γ]; simp [hs.le])

/-- Global two-sided flow `\widehat{\Phi}^t(p, q)` of the planar Hamiltonian vector field
`planarField κ` (totalized to `0` if `¬ ∀ i, 0 < κ i`). -/
noncomputable def planarFlow (κ : Fin 4 → ℝ) (t : ℝ) (pq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if hκ : ∀ i, 0 < κ i then (exists_global_planarSol hκ pq).choose t else 0

private lemma planarFlow_eq_choose {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (pq : Fin 2 → ℝ) :
    (fun s ↦ planarFlow κ s pq) = (exists_global_planarSol hκ pq).choose := by
  ext s i; simp [planarFlow, hκ]

/-- Initial condition `\widehat{\Phi}^0(p, q) = (p, q)` when `∀ i, 0 < κ i`. -/
@[simp] theorem planarFlow_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (pq : Fin 2 → ℝ) :
    planarFlow κ 0 pq = pq := by
  rw [congrFun (planarFlow_eq_choose hκ pq) 0]; exact (exists_global_planarSol hκ pq).choose_spec.1

/-- Differential equation satisfied by `t ↦ planarFlow κ t pq` for all `t : ℝ`. -/
theorem hasDerivAt_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (pq : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ planarFlow κ s pq) (planarField κ (planarFlow κ t pq)) t := by
  have hfun := planarFlow_eq_choose hκ pq
  rw [hfun, congrFun hfun t]; exact (exists_global_planarSol hκ pq).choose_spec.2 t

/-- Uniqueness of closed-interval trajectories of `planarField κ`. -/
theorem eqOn_Icc_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {γ : ℝ → Fin 2 → ℝ} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt γ (planarField κ (γ t)) (Icc a b) t)
    {pq : Fin 2 → ℝ} (hinit : γ t₀ = planarFlow κ t₀ pq) :
    EqOn γ (fun t ↦ planarFlow κ t pq) (Icc a b) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode ht₀ hinit hγ_cont
    (fun t _ ↦ (hasDerivAt_planarFlow hκ pq t).continuousAt.continuousWithinAt)
    hγ_ode (fun t _ ↦ (hasDerivAt_planarFlow hκ pq t).hasDerivWithinAt)
    (fun _ _ ↦ analyticAt_planarField κ _)

/-- Global uniqueness for two-sided trajectories of `planarField κ`. -/
theorem eq_planarFlow_of_hasDerivAt {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {γ : ℝ → Fin 2 → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (planarField κ (γ t)) t) (t : ℝ) :
    γ t = planarFlow κ t (γ 0) :=
  eqOn_Icc_planarFlow hκ (a := min 0 t) (b := max 0 t) (t₀ := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩
    (continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt).continuousOn
    (fun s _ ↦ (hγ s).hasDerivWithinAt) (by simp [planarFlow_zero hκ])
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Group property `\widehat{\Phi}^{s + t}(p, q) = \widehat{\Phi}^s(\widehat{\Phi}^t(p, q))`. -/
theorem planarFlow_add {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (s t : ℝ) (pq : Fin 2 → ℝ) :
    planarFlow κ (s + t) pq = planarFlow κ s (planarFlow κ t pq) := by
  have hshift : ∀ r : ℝ, HasDerivAt (fun u ↦ planarFlow κ (u + t) pq)
      (planarField κ (planarFlow κ (r + t) pq)) r := fun r ↦ by
    simpa [Function.comp_def] using
      (hasDerivAt_planarFlow hκ pq (r + t)).scomp r ((hasDerivAt_id r).add_const t)
  simpa [zero_add] using eq_planarFlow_of_hasDerivAt hκ hshift s

/-- The origin `0 : Fin 2 → ℝ` is a fixed point of `planarFlow κ`. -/
@[simp] theorem planarFlow_zero_state {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (t : ℝ) :
    planarFlow κ t 0 = 0 := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) (planarField κ 0) s := fun s ↦ by
    have h0 : planarField κ 0 = 0 := by ext i; fin_cases i <;> simp [planarField]
    rw [h0]; exact hasDerivAt_const s 0
  exact (eq_planarFlow_of_hasDerivAt hκ hconst t).symm

/-- Conservation of `hamiltonianH κ` along `planarFlow κ`. -/
@[simp] theorem hamiltonianH_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (t : ℝ) (pq : Fin 2 → ℝ) : hamiltonianH κ (planarFlow κ t pq) = hamiltonianH κ pq := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ hamiltonianH κ (planarFlow κ r pq)) 0 s := fun s ↦ by
    have hcomp := (hasFDerivAt_hamiltonianH κ (planarFlow κ s pq)).comp_hasDerivAt s
      (hasDerivAt_planarFlow hκ pq s)
    exact hcomp.congr_deriv (by simp [planarField]; ring)
  simpa [planarFlow_zero hκ] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Joint real-analyticity of `(pq, t) ↦ planarFlow κ t pq` on `(Fin 2 → ℝ) × ℝ`. -/
theorem analyticOnNhd_planarFlow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    AnalyticOnNhd ℝ (fun p : (Fin 2 → ℝ) × ℝ ↦ planarFlow κ p.2 p.1) Set.univ := by
  have h := ODE.analyticOnNhd_flow_of_analyticOnNhd (U := Set.univ) isOpen_univ
    (analyticOnNhd_planarField κ) (fun x _ ↦ planarFlow_zero hκ x)
    (fun x _ t ↦ ⟨mem_univ _, hasDerivAt_planarFlow hκ x t⟩)
  rwa [univ_prod_univ] at h

/-- `planarFlow κ` bundled as a Mathlib `Flow ℝ (Fin 2 → ℝ)` for positive rate constants. -/
noncomputable def planarFlowObj (κ : Fin 4 → ℝ) (hκ : ∀ i, 0 < κ i) : Flow ℝ (Fin 2 → ℝ) where
  toFun := planarFlow κ
  cont' :=
    (continuousOn_univ.mp (analyticOnNhd_planarFlow hκ).continuousOn).comp continuous_swap
  map_add' := planarFlow_add hκ
  map_zero' := planarFlow_zero hκ

@[simp, grind =] theorem planarFlowObj_apply (κ : Fin 4 → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : ℝ) (pq : Fin 2 → ℝ) : planarFlowObj κ hκ t pq = planarFlow κ t pq := rfl

/-- Time-reversal symmetry of `planarFlow κ` starting from `(0, q)`:
`\widehat{\Phi}^{-t}(0, q) = (-\widehat{\Phi}^t_0(0, q), \widehat{\Phi}^t_1(0, q))`. -/
theorem planarFlow_neg_zero_q {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (t q : ℝ) :
    planarFlow κ (-t) ![0, q] = ![-planarFlow κ t ![0, q] 0, planarFlow κ t ![0, q] 1] := by
  let γ : ℝ → Fin 2 → ℝ := fun s ↦ ![-planarFlow κ (-s) ![0, q] 0, planarFlow κ (-s) ![0, q] 1]
  have hγ_ode : ∀ s : ℝ, HasDerivAt γ (planarField κ (γ s)) s := fun s ↦ by
    have hc := hasDerivAt_pi.mp ((hasDerivAt_planarFlow hκ ![0, q] (-s)).scomp s (hasDerivAt_neg s))
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (hc 0).neg.congr_deriv (by simp [γ, planarField])
    · exact (hc 1).congr_deriv (by simp [γ, planarField])
  have hγ0 : γ 0 = ![0, q] := by ext i; fin_cases i <;> simp [γ, planarFlow_zero hκ]
  have heq := eq_planarFlow_of_hasDerivAt hκ hγ_ode (-t)
  rw [hγ0] at heq; simpa [γ] using heq.symm

/-- Existence of the negative turning point `q < 0` with `potentialQ κ q = L` for `L > 0`. -/
theorem exists_negTurnPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L) :
    ∃ q < 0, potentialQ κ q = L := by
  have h3 := hκ 3; let a : ℝ := -(L / (2 * κ 3) + 1)
  have ha_neg : a < 0 := by dsimp [a]; linarith [div_pos hL (by positivity : 0 < 2 * κ 3)]
  have hpot_a : L ≤ potentialQ κ a := by
    have h1 := abs_sub_one_le_exp_sub_sub_one a; rw [abs_of_neg ha_neg] at h1
    have h3' := mul_le_mul_of_nonneg_left (show L / (2 * κ 3) ≤ Real.exp a - a - 1 by
      dsimp [a] at h1; linarith) (by positivity : 0 ≤ 2 * κ 3)
    rw [mul_div_cancel₀ L (by positivity)] at h3'; linarith [potentialQ_def κ a]
  obtain ⟨q, hq_Icc, hq_eq⟩ := intermediate_value_Icc' ha_neg.le
    (fun x _ ↦ (hasDerivAt_potentialQ κ x).continuousAt.continuousWithinAt)
    (by rw [potentialQ_zero]; exact ⟨hL.le, hpot_a⟩)
  exact ⟨q, lt_of_le_of_ne hq_Icc.2 fun h ↦ by rw [h, potentialQ_zero] at hq_eq; linarith, hq_eq⟩

/-- Unique negative turning point `q < 0` with `potentialQ κ q = L` for `L > 0` (totalized to `0`
otherwise). -/
noncomputable def negTurnPoint (κ : Fin 4 → ℝ) (L : ℝ) : ℝ :=
  if hκ : ∀ i, 0 < κ i then
    if hL : 0 < L then (exists_negTurnPoint hκ hL).choose else 0
  else 0

private lemma negTurnPoint_eq_choose {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L) :
    negTurnPoint κ L = (exists_negTurnPoint hκ hL).choose := by
  simp [negTurnPoint, hκ, hL]

/-- For `∀ i, 0 < κ i` and `0 < L`, `negTurnPoint κ L < 0`. -/
theorem negTurnPoint_lt_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L) :
    negTurnPoint κ L < 0 := by
  rw [negTurnPoint_eq_choose hκ hL]; exact (exists_negTurnPoint hκ hL).choose_spec.1

/-- For `∀ i, 0 < κ i` and `0 < L`, `potentialQ κ (negTurnPoint κ L) = L`. -/
theorem potentialQ_negTurnPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L) :
    potentialQ κ (negTurnPoint κ L) = L := by
  rw [negTurnPoint_eq_choose hκ hL]; exact (exists_negTurnPoint hκ hL).choose_spec.2

/-- Uniqueness of `negTurnPoint κ L`: any `q ≤ 0` with `potentialQ κ q = L` equals
`negTurnPoint κ L`. -/
theorem eq_negTurnPoint_of_le_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L)
    {q : ℝ} (hq : q ≤ 0) (heq : potentialQ κ q = L) : q = negTurnPoint κ L :=
  (strictAntiOn_potentialQ_Iic (hκ 3)).injOn hq (negTurnPoint_lt_zero hκ hL).le
    (heq.trans (potentialQ_negTurnPoint hκ hL).symm)

/-- Lower turning-point bound: whenever `hamiltonianH κ pq = L` (`0 < L`),
`negTurnPoint κ L ≤ pq 1`. -/
theorem negTurnPoint_le_planar_coord {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L)
    {pq : Fin 2 → ℝ} (hH : hamiltonianH κ pq = L) : negTurnPoint κ L ≤ pq 1 := by
  rcases le_or_gt 0 (pq 1) with hq | hq
  · exact (negTurnPoint_lt_zero hκ hL).le.trans hq
  · by_contra hlt
    have hgt := strictAntiOn_potentialQ_Iic (hκ 3) hq.le (negTurnPoint_lt_zero hκ hL).le
      (not_le.mp hlt)
    rw [potentialQ_negTurnPoint hκ hL] at hgt
    have h1 := hκ 1; have hterm : 0 ≤ κ 1 / 2 * pq 0 ^ 2 := by positivity
    linarith [hamiltonianH_def κ pq]

private lemma exists_posTurnPoint {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {L : ℝ} (hL : 0 < L) :
    ∃ q > 0, potentialQ κ q = L := by
  have h3 := hκ 3; let b : ℝ := L / (2 * κ 3) + 1
  have hb_pos : 0 < b := by dsimp [b]; linarith [div_pos hL (by positivity : 0 < 2 * κ 3)]
  have hpot_b : L ≤ potentialQ κ b := by
    have h1 := abs_sub_one_le_exp_sub_sub_one b; rw [abs_of_pos hb_pos] at h1
    have h3' := mul_le_mul_of_nonneg_left (show L / (2 * κ 3) ≤ Real.exp b - b - 1 by
      dsimp [b] at h1; linarith) (by positivity : 0 ≤ 2 * κ 3)
    rw [mul_div_cancel₀ L (by positivity)] at h3'; linarith [potentialQ_def κ b]
  obtain ⟨q, hq_Icc, hq_eq⟩ := intermediate_value_Icc hb_pos.le
    (fun x _ ↦ (hasDerivAt_potentialQ κ x).continuousAt.continuousWithinAt)
    (by rw [potentialQ_zero]; exact ⟨hL.le, hpot_b⟩)
  exact ⟨q, lt_of_le_of_ne hq_Icc.1 fun h ↦ by rw [← h, potentialQ_zero] at hq_eq; linarith, hq_eq⟩

/-- Existence of the unique first positive zero `t > 0` of `p(t)` along the planar orbit starting
at `(0, q)` (`q > 0`), at which `q(t) = negTurnPoint κ (potentialQ κ q)`. -/
theorem exists_first_halfPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    ∃ t > 0, planarFlow κ t ![0, q] 0 = 0 ∧
      (∀ s ∈ Ioo 0 t, planarFlow κ s ![0, q] 0 < 0) ∧
      planarFlow κ t ![0, q] 1 = negTurnPoint κ (potentialQ κ q) := by
  have h1 := hκ 1; have h3 := hκ 3
  let p : ℝ → ℝ := fun t ↦ planarFlow κ t ![0, q] 0
  let qf : ℝ → ℝ := fun t ↦ planarFlow κ t ![0, q] 1
  have hp0 : p 0 = 0 := by simp [p, planarFlow_zero hκ]
  have hq0 : qf 0 = q := by simp [qf, planarFlow_zero hκ]
  have hL_pos : 0 < potentialQ κ q := by
    simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici h3 le_rfl hq.le hq
  have hH_const (t : ℝ) : hamiltonianH κ (planarFlow κ t ![0, q]) = potentialQ κ q := by
    rw [hamiltonianH_planarFlow hκ t ![0, q]]; simp [hamiltonianH]
  have hp_d (t : ℝ) : HasDerivAt p (-2 * κ 3 * (Real.exp (qf t) - 1)) t :=
    hasDerivAt_pi.mp (hasDerivAt_planarFlow hκ ![0, q] t) 0
  have hq_d (t : ℝ) : HasDerivAt qf (κ 1 * p t) t :=
    hasDerivAt_pi.mp (hasDerivAt_planarFlow hκ ![0, q] t) 1
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_d t).continuousAt
  have hq_cont : Continuous qf := continuous_iff_continuousAt.mpr fun t ↦ (hq_d t).continuousAt
  have hp_neg_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t < 0 := by
    have hp_d0 : -2 * κ 3 * (Real.exp (qf 0) - 1) < 0 := by
      rw [hq0]; exact mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hq))
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hp_d 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht ↦ ne_of_gt ht))
    filter_upwards [hslope.eventually (Iio_mem_nhds hp_d0), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hp0, sub_zero, sub_zero] at ht; linarith [(div_lt_iff₀ ht0).mp ht]
  rw [eventually_nhdsWithin_iff] at hp_neg_nhds
  obtain ⟨δ, hδ, hδ_neg⟩ := Metric.eventually_nhds_iff.mp hp_neg_nhds
  have hex_nonneg : ∃ t > 0, 0 ≤ p t := by
    by_contra hnone; push Not at hnone
    have hq_anti : StrictAntiOn qf (Ici 0) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hq_cont.continuousOn
        (fun s _ ↦ (hq_d s).hasDerivWithinAt) fun s hs ↦ by
          rw [interior_Ici] at hs; exact mul_neg_of_pos_of_neg h1 (hnone s hs)
    have hex_q_neg : ∃ t₁ > 0, qf t₁ < 0 := by
      by_contra hq_nn; push Not at hq_nn
      let s₀ : ℝ := δ / 2; have hs₀_pos : 0 < s₀ := half_pos hδ
      have hp_s₀_neg : p s₀ < 0 := hnone s₀ hs₀_pos
      have hp_anti : AntitoneOn p (Ici s₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s₀) hp_cont.continuousOn
          (fun s _ ↦ (hp_d s).hasDerivWithinAt) fun s hs ↦ by
            rw [interior_Ici] at hs
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (sub_nonneg.mpr (Real.one_le_exp (hq_nn s (hs₀_pos.trans hs))))
      let T : ℝ := s₀ + (q + 1) / (κ 1 * (-p s₀))
      have hT_gt : s₀ < T := by
        dsimp [T]; linarith [div_pos (by linarith : 0 < q + 1) (by nlinarith : 0 < κ 1 * (-p s₀))]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope qf (fun s ↦ κ 1 * p s) hT_gt
        hq_cont.continuousOn (fun s _ ↦ hq_d s)
      have hqT : qf T ≤ qf s₀ + κ 1 * p s₀ * (T - s₀) := by
        have h1' : (qf T - qf s₀) / (T - s₀) ≤ κ 1 * p s₀ := by
          rw [← hslope]; exact mul_le_mul_of_nonneg_left (hp_anti le_rfl hc.1.le hc.1.le) h1.le
        linarith [(div_le_iff₀ (sub_pos.mpr hT_gt)).mp h1']
      have hqs₀_le : qf s₀ ≤ q := by rw [← hq0]; exact (hq_anti le_rfl hs₀_pos.le hs₀_pos).le
      have hprod : κ 1 * p s₀ * (T - s₀) = -(q + 1) := by
        dsimp [T]; rw [add_sub_cancel_left]
        have h1ne := h1.ne'; have hpne := hp_s₀_neg.ne
        field_simp
      linarith [hq_nn T (hs₀_pos.trans hT_gt)]
    obtain ⟨t₁, ht₁_pos, hqt₁_neg⟩ := hex_q_neg
    let c₀ : ℝ := -2 * κ 3 * (Real.exp (qf t₁) - 1)
    have hc₀_pos : 0 < c₀ :=
      mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (Real.exp_lt_one_iff.mpr hqt₁_neg))
    let T₂ : ℝ := t₁ + (-p t₁ + 1) / c₀
    have hT₂_gt : t₁ < T₂ := by
      dsimp [T₂]; linarith [div_pos (by linarith [hnone t₁ ht₁_pos] : 0 < -p t₁ + 1) hc₀_pos]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope p
      (fun s ↦ -2 * κ 3 * (Real.exp (qf s) - 1)) hT₂_gt hp_cont.continuousOn (fun s _ ↦ hp_d s)
    have hderiv_ge : c₀ ≤ -2 * κ 3 * (Real.exp (qf c) - 1) := by
      have := Real.exp_le_exp.mpr ((hq_anti ht₁_pos.le (ht₁_pos.le.trans hc.1.le) hc.1).le)
      dsimp [c₀]; nlinarith
    have hpT₂ : p t₁ + c₀ * (T₂ - t₁) ≤ p T₂ := by
      have h1' : c₀ ≤ (p T₂ - p t₁) / (T₂ - t₁) := by rw [← hslope]; exact hderiv_ge
      linarith [(le_div_iff₀ (sub_pos.mpr hT₂_gt)).mp h1']
    have hprod : c₀ * (T₂ - t₁) = -p t₁ + 1 := by
      dsimp [T₂]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hc₀_pos.ne']
    linarith [hnone T₂ (ht₁_pos.trans hT₂_gt)]
  let S : Set ℝ := {t ∈ Ici (δ / 2) | 0 ≤ p t}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht_pos, hpt⟩ := hex_nonneg
    refine ⟨t, ?_, hpt⟩
    by_contra hlt; have hlt' : t < δ / 2 := not_le.mp hlt
    linarith [hδ_neg (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith) ht_pos]
  let th : ℝ := sInf S
  have hth_mem : th ∈ S :=
    (isClosed_Ici.inter (isClosed_le continuous_const hp_cont)).csInf_mem
      hS_ne ⟨δ / 2, fun _ h ↦ h.1⟩
  have hth_pos : 0 < th := lt_of_lt_of_le (half_pos hδ) hth_mem.1
  have hp_neg_before : ∀ s ∈ Ioo 0 th, p s < 0 := fun s hs ↦ by
    by_cases hs_lt : s < δ / 2
    · exact hδ_neg (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith) hs.1
    · by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨δ / 2, fun _ h ↦ h.1⟩ ⟨not_lt.mp hs_lt, not_lt.mp hge⟩)
  have hp_th_eq : p th = 0 := le_antisymm
    (le_of_tendsto (hp_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hth_pos) fun s hs ↦ (hp_neg_before s hs).le))
    hth_mem.2
  have hq_anti_th : StrictAntiOn qf (Icc 0 th) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 th) hq_cont.continuousOn
      (fun s _ ↦ (hq_d s).hasDerivWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; exact mul_neg_of_pos_of_neg h1 (hp_neg_before s hs)
  have hq_th_lt : qf th < q := by
    simpa [hq0] using hq_anti_th ⟨le_rfl, hth_pos.le⟩ ⟨hth_pos.le, le_rfl⟩ hth_pos
  have hpot_th : potentialQ κ (qf th) = potentialQ κ q := by
    have hH := hH_const th
    simp only [hamiltonianH_def, show planarFlow κ th ![0, q] 0 = 0 from hp_th_eq] at hH
    simpa [qf] using hH
  have hq_th_le_zero : qf th ≤ 0 := by
    by_contra hpos
    linarith [strictMonoOn_potentialQ_Ici h3 (not_le.mp hpos).le hq.le hq_th_lt]
  exact ⟨th, hth_pos, hp_th_eq, hp_neg_before,
    eq_negTurnPoint_of_le_zero hκ hL_pos hq_th_le_zero hpot_th⟩

/-- Minimal positive period `\tau_q` of the planar Hamiltonian orbit through `(0, q)` for `q > 0`
(totalized to `0` otherwise). -/
noncomputable def planarPeriod (κ : Fin 4 → ℝ) (q : ℝ) : ℝ :=
  if hκ : ∀ i, 0 < κ i then
    if hq : 0 < q then 2 * (exists_first_halfPeriod hκ hq).choose else 0
  else 0

private lemma planarPeriod_eq_two_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    planarPeriod κ q = 2 * (exists_first_halfPeriod hκ hq).choose := by
  simp [planarPeriod, hκ, hq]

/-- For `∀ i, 0 < κ i` and `0 < q`, `0 < planarPeriod κ q`. -/
theorem planarPeriod_pos {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    0 < planarPeriod κ q := by
  rw [planarPeriod_eq_two_mul hκ hq]; linarith [(exists_first_halfPeriod hκ hq).choose_spec.1]

/-- Sign profile of the planar orbit through `(0, q)` over one full period `[0, \tau_q]`:
`p < 0` on `(0, \tau_q / 2)`, `(p, q) = (0, negTurnPoint)` at `\tau_q / 2`, and `p > 0` on
`(\tau_q / 2, \tau_q)`. -/
theorem planarFlow_halfPeriod_spec {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    let th := planarPeriod κ q / 2
    0 < th ∧
      planarFlow κ th ![0, q] = ![0, negTurnPoint κ (potentialQ κ q)] ∧
      (∀ s ∈ Ioo 0 th, planarFlow κ s ![0, q] 0 < 0) ∧
      (∀ s ∈ Ioo th (planarPeriod κ q), 0 < planarFlow κ s ![0, q] 0) ∧
      planarFlow κ (planarPeriod κ q) ![0, q] = ![0, q] := by
  have hspec := (exists_first_halfPeriod hκ hq).choose_spec
  set t₀ := (exists_first_halfPeriod hκ hq).choose
  have hper : planarPeriod κ q = 2 * t₀ := planarPeriod_eq_two_mul hκ hq
  have hth_eq : planarPeriod κ q / 2 = t₀ := by rw [hper]; ring
  have hhalf_vec : planarFlow κ t₀ ![0, q] = ![0, negTurnPoint κ (potentialQ κ q)] := by
    ext i; fin_cases i
    · exact hspec.2.1
    · exact hspec.2.2.2
  have hneg_t₀ : planarFlow κ (-t₀) ![0, q] = planarFlow κ t₀ ![0, q] := by
    rw [planarFlow_neg_zero_q hκ t₀ q, hspec.2.1, hspec.2.2.2, neg_zero, hhalf_vec]
  have hfull : planarFlow κ (2 * t₀) ![0, q] = ![0, q] := by
    calc planarFlow κ (2 * t₀) ![0, q]
      _ = planarFlow κ (t₀ + t₀) ![0, q] := by ring_nf
      _ = planarFlow κ t₀ (planarFlow κ t₀ ![0, q]) := planarFlow_add hκ t₀ t₀ ![0, q]
      _ = planarFlow κ t₀ (planarFlow κ (-t₀) ![0, q]) := by rw [← hneg_t₀]
      _ = planarFlow κ (t₀ + -t₀) ![0, q] := (planarFlow_add hκ t₀ (-t₀) ![0, q]).symm
      _ = ![0, q] := by simp [planarFlow_zero hκ]
  have hpos_second : ∀ s ∈ Ioo t₀ (2 * t₀), 0 < planarFlow κ s ![0, q] 0 := fun s hs ↦ by
    have hrel : planarFlow κ s ![0, q] = planarFlow κ (-(2 * t₀ - s)) ![0, q] := by
      calc planarFlow κ s ![0, q]
        _ = planarFlow κ (-(2 * t₀ - s) + 2 * t₀) ![0, q] := by congr 1; ring
        _ = planarFlow κ (-(2 * t₀ - s)) (planarFlow κ (2 * t₀) ![0, q]) := planarFlow_add hκ _ _ _
        _ = planarFlow κ (-(2 * t₀ - s)) ![0, q] := by rw [hfull]
    rw [hrel, planarFlow_neg_zero_q hκ (2 * t₀ - s) q]; simp only [Matrix.cons_val_zero, neg_pos]
    exact hspec.2.2.1 (2 * t₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  dsimp only; rw [hth_eq, hper]
  exact ⟨hspec.1, hhalf_vec, hspec.2.2.1, hpos_second, hfull⟩

/-- Periodicity `\widehat{\Phi}^{\tau_q}(0, q) = (0, q)` for `q > 0`. -/
theorem planarFlow_planarPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    planarFlow κ (planarPeriod κ q) ![0, q] = ![0, q] :=
  (planarFlow_halfPeriod_spec hκ hq).2.2.2.2

/-- Minimality of `\tau_q`: for every `t ∈ (0, \tau_q)`, `\widehat{\Phi}^t(0, q) ≠ (0, q)`. -/
theorem planarFlow_ne_of_mem_Ioo_planarPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo 0 (planarPeriod κ q)) :
    planarFlow κ t ![0, q] ≠ ![0, q] := by
  obtain ⟨_, hhalf, hneg, hpos, -⟩ := planarFlow_halfPeriod_spec hκ hq
  intro heq
  rcases lt_trichotomy t (planarPeriod κ q / 2) with hlt | rfl | hgt
  · have := hneg t ⟨ht.1, hlt⟩; rw [heq] at this; simp at this
  · have hq_eq : negTurnPoint κ (potentialQ κ q) = q := by
      have h := congrFun (hhalf.symm.trans heq) 1; simpa using h
    have hL_pos : 0 < potentialQ κ q := by
      simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici (hκ 3) le_rfl hq.le hq
    linarith [negTurnPoint_lt_zero hκ hL_pos]
  · have := hpos t ⟨hgt, ht.2⟩; rw [heq] at this; simp at this

private lemma planarFlow_int_mul_planarPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) (n : ℤ) : planarFlow κ (n * planarPeriod κ q) ![0, q] = ![0, q] := by
  have hstep := planarFlow_planarPeriod hκ hq
  have hneg_step : planarFlow κ (-planarPeriod κ q) ![0, q] = ![0, q] := by
    calc planarFlow κ (-planarPeriod κ q) ![0, q]
      _ = planarFlow κ (-planarPeriod κ q) (planarFlow κ (planarPeriod κ q) ![0, q]) := by
          rw [hstep]
      _ = planarFlow κ (-planarPeriod κ q + planarPeriod κ q) ![0, q] :=
          (planarFlow_add hκ _ _ _).symm
      _ = ![0, q] := by simp [planarFlow_zero hκ]
  induction n using Int.induction_on with
  | zero => simp [planarFlow_zero hκ]
  | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, planarFlow_add hκ, hstep, ih]
  | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, add_comm,
        planarFlow_add hκ, ih, hneg_step]

/-- Exact return-time characterization: `\widehat{\Phi}^t(0, q) = (0, q)` if and only if
`t = n * \tau_q` for some integer `n : ℤ`. -/
theorem planarFlow_eq_self_iff_int_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q)
    (t : ℝ) : planarFlow κ t ![0, q] = ![0, q] ↔ ∃ n : ℤ, t = n * planarPeriod κ q := by
  refine ⟨fun heq ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ planarFlow_int_mul_planarPeriod hκ hq n⟩
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  let n : ℤ := ⌊t / planarPeriod κ q⌋; let r : ℝ := t - n * planarPeriod κ q
  have hr_nn : 0 ≤ r := by
    dsimp [r, n]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (t / planarPeriod κ q))]
  have hr_lt : r < planarPeriod κ q := by
    dsimp [r, n]; linarith [(div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (t / planarPeriod κ q))]
  have hr_eq : planarFlow κ r ![0, q] = ![0, q] := by
    have ht_eq : t = r + n * planarPeriod κ q := by dsimp [r]; ring
    rw [ht_eq, planarFlow_add hκ, planarFlow_int_mul_planarPeriod hκ hq n] at heq; exact heq
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · exact ⟨n, by dsimp [r] at hr0; linarith⟩
  · exact absurd hr_eq (planarFlow_ne_of_mem_Ioo_planarPeriod hκ hq ⟨hr_pos, hr_lt⟩)

/-- Global center property: every nonzero `pq : Fin 2 → ℝ` lies on a unique orbit through `(0, q)`
with `q > 0`, reached at a unique phase `s ∈ [0, \tau_q)`. -/
theorem existsUnique_planarFlow_orbit {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {pq : Fin 2 → ℝ}
    (hpq : pq ≠ 0) :
    ∃! q : ℝ, 0 < q ∧ ∃! s : ℝ, s ∈ Ico 0 (planarPeriod κ q) ∧ planarFlow κ s ![0, q] = pq := by
  have hL_pos : 0 < hamiltonianH κ pq :=
    lt_of_le_of_ne (hamiltonianH_nonneg hκ pq) fun h ↦
      hpq ((hamiltonianH_eq_zero_iff hκ).mp h.symm)
  obtain ⟨q₀, hq₀_pos, hq₀_eq⟩ := exists_posTurnPoint hκ hL_pos
  have hq_uniq : ∀ q : ℝ, 0 < q → (∃ s, planarFlow κ s ![0, q] = pq) → q = q₀ := by
    rintro q hq ⟨s, hs⟩
    have hH : potentialQ κ q = hamiltonianH κ pq := by
      have h1 := hamiltonianH_planarFlow hκ s ![0, q]; rw [hs] at h1
      simpa [hamiltonianH] using h1.symm
    exact (strictMonoOn_potentialQ_Ici (hκ 3)).injOn hq.le hq₀_pos.le (hH.trans hq₀_eq.symm)
  have hex_s : ∃ s ∈ Ico 0 (planarPeriod κ q₀), planarFlow κ s ![0, q₀] = pq := by
    obtain ⟨hth, hhalf, _, _, hfull⟩ := planarFlow_halfPeriod_spec hκ hq₀_pos
    have hτ₀ : 0 < planarPeriod κ q₀ := planarPeriod_pos hκ hq₀_pos
    have hq_cont : Continuous (fun s ↦ planarFlow κ s ![0, q₀] 1) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_pi.mp (hasDerivAt_planarFlow hκ ![0, q₀] s) 1).continuousAt
    have hq_lo : negTurnPoint κ (potentialQ κ q₀) ≤ pq 1 :=
      negTurnPoint_le_planar_coord hκ (hq₀_eq.symm ▸ hL_pos) hq₀_eq.symm
    have hq_hi : pq 1 ≤ q₀ := by
      rcases le_or_gt (pq 1) 0 with hle | hgt
      · exact hle.trans hq₀_pos.le
      · by_contra hnot
        have := strictMonoOn_potentialQ_Ici (hκ 3) hq₀_pos.le hgt.le (not_le.mp hnot)
        have h1 := hκ 1; have hterm : 0 ≤ κ 1 / 2 * pq 0 ^ 2 := by positivity
        linarith [hamiltonianH_def κ pq]
    have hmem_Icc : pq 1 ∈ Icc (planarFlow κ (planarPeriod κ q₀ / 2) ![0, q₀] 1)
        (planarFlow κ 0 ![0, q₀] 1) := by
      rw [hhalf, planarFlow_zero hκ]; simpa using ⟨hq_lo, hq_hi⟩
    obtain ⟨s₁, hs₁_Icc, hs₁_q⟩ := intermediate_value_Icc' hth.le hq_cont.continuousOn hmem_Icc
    dsimp only at hs₁_q
    have hp_sq_eq : planarFlow κ s₁ ![0, q₀] 0 ^ 2 = pq 0 ^ 2 := by
      have hH1 : hamiltonianH κ (planarFlow κ s₁ ![0, q₀]) = hamiltonianH κ pq := by
        rw [hamiltonianH_planarFlow hκ s₁ ![0, q₀]]; simpa [hamiltonianH] using hq₀_eq
      rw [hamiltonianH_def, hamiltonianH_def, hs₁_q] at hH1
      exact mul_left_cancel₀ (div_ne_zero (hκ 1).ne' two_ne_zero) (by linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp_sq_eq with hp_eq | hp_neg
    · refine ⟨s₁, ⟨hs₁_Icc.1, by linarith [hs₁_Icc.2]⟩, ?_⟩
      ext i; fin_cases i
      · exact hp_eq
      · exact hs₁_q
    · rcases eq_or_lt_of_le hs₁_Icc.1 with rfl | hs₁_pos
      · refine ⟨0, ⟨le_rfl, hτ₀⟩, ?_⟩
        ext i; fin_cases i
        · simp [planarFlow_zero hκ] at hp_neg ⊢; linarith
        · exact hs₁_q
      · let s₂ : ℝ := planarPeriod κ q₀ - s₁
        have hflow_s₂ : planarFlow κ s₂ ![0, q₀] =
            ![-planarFlow κ s₁ ![0, q₀] 0, planarFlow κ s₁ ![0, q₀] 1] := by
          rw [show s₂ = -s₁ + planarPeriod κ q₀ by dsimp [s₂]; ring,
            planarFlow_add hκ, hfull, planarFlow_neg_zero_q hκ s₁ q₀]
        refine ⟨s₂, ⟨by dsimp [s₂]; linarith [hs₁_Icc.2], by dsimp [s₂]; linarith⟩, ?_⟩
        rw [hflow_s₂]; ext i; fin_cases i
        · simp [hp_neg]
        · exact hs₁_q
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hex_s
  have hs_uniq : ∀ s : ℝ, s ∈ Ico 0 (planarPeriod κ q₀) ∧ planarFlow κ s ![0, q₀] = pq →
      s = s₀ := by
    rintro s ⟨hs_mem, hs_eq⟩
    have hdiff : planarFlow κ (s - s₀) ![0, q₀] = ![0, q₀] := by
      calc planarFlow κ (s - s₀) ![0, q₀]
        _ = planarFlow κ (-s₀ + s) ![0, q₀] := by ring_nf
        _ = planarFlow κ (-s₀) (planarFlow κ s ![0, q₀]) := planarFlow_add hκ (-s₀) s ![0, q₀]
        _ = planarFlow κ (-s₀) (planarFlow κ s₀ ![0, q₀]) := by rw [hs_eq, hs₀_eq]
        _ = planarFlow κ (-s₀ + s₀) ![0, q₀] := (planarFlow_add hκ (-s₀) s₀ ![0, q₀]).symm
        _ = ![0, q₀] := by simp [planarFlow_zero hκ]
    obtain ⟨n, hn⟩ := (planarFlow_eq_self_iff_int_mul hκ hq₀_pos (s - s₀)).mp hdiff
    have hτ := planarPeriod_pos hκ hq₀_pos
    have hn_lt : (n : ℝ) < 1 := lt_of_mul_lt_mul_right
      (by rw [← hn, one_mul]; linarith [hs_mem.2, hs₀_mem.1]) hτ.le
    have hn_gt : (-1 : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right
      (by rw [← hn]; linarith [hs_mem.1, hs₀_mem.2]) hτ.le
    have hn0 : n = 0 := by
      have h1 : n < 1 := by exact_mod_cast hn_lt
      have h2 : -1 < n := by exact_mod_cast hn_gt
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hn; linarith
  exact ⟨q₀, ⟨hq₀_pos, ⟨s₀, ⟨hs₀_mem, hs₀_eq⟩, hs_uniq⟩⟩,
    fun q ⟨hq_pos, ⟨s, ⟨_, hs_eq⟩, _⟩⟩ ↦ hq_uniq q hq_pos ⟨s, hs_eq⟩⟩

/-- **Real-analyticity of the minimal period `\tau_q`** (`planarPeriod κ`) on `(0, ∞)` via the
analytic implicit root theorem applied to `(q', t) ↦ \widehat{\Phi}^t_0(0, q')` at `(q, \tau_q)`. -/
theorem analyticOnNhd_planarPeriod {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    AnalyticOnNhd ℝ (planarPeriod κ) (Ioi 0) := by
  intro q (hq : 0 < q)
  let F : ℝ × ℝ → ℝ := fun u ↦ planarFlow κ u.2 ![0, u.1] 0
  let dF : ℝ × ℝ → ℝ := fun u ↦ -2 * κ 3 * (Real.exp (planarFlow κ u.2 ![0, u.1] 1) - 1)
  let embed : ℝ × ℝ → (Fin 2 → ℝ) × ℝ := fun u ↦ (![0, u.1], u.2)
  have hfl_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ planarFlow κ p.2 p.1) :=
    continuousOn_univ.mp (analyticOnNhd_planarFlow hκ).continuousOn
  have hemb_c : Continuous embed := by
    refine Continuous.prodMk ?_ continuous_snd
    refine continuous_pi ?_
    exact Fin.forall_fin_two.mpr ⟨continuous_const, continuous_fst⟩
  have hF_cont : Continuous F := (continuous_apply 0).comp (hfl_c.comp hemb_c)
  have hdF_cont : Continuous dF := continuous_const.mul
    ((Real.continuous_exp.comp
      ((continuous_apply 1).comp (hfl_c.comp hemb_c))).sub continuous_const)
  have hF_an : AnalyticAt ℝ F (q, planarPeriod κ q) := by
    have hembed_an : AnalyticAt ℝ embed (q, planarPeriod κ q) :=
      (analyticAt_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨analyticAt_const, analyticAt_fst⟩)).prod
        analyticAt_snd
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt _).comp
      ((analyticOnNhd_planarFlow hκ (embed (q, planarPeriod κ q)) (mem_univ _)).comp hembed_an)
  have hF_zero : F (q, planarPeriod κ q) = 0 := by
    change planarFlow κ (planarPeriod κ q) ![0, q] 0 = 0; rw [planarFlow_planarPeriod hκ hq]; simp
  have hF_deriv : deriv (fun z ↦ F (q, z)) (planarPeriod κ q) ≠ 0 := by
    have hd : HasDerivAt (fun z ↦ F (q, z)) (-2 * κ 3 * (Real.exp q - 1)) (planarPeriod κ q) := by
      have h1 := hasDerivAt_pi.mp (hasDerivAt_planarFlow hκ ![0, q] (planarPeriod κ q)) 0
      rw [planarFlow_planarPeriod hκ hq] at h1; simpa [F, planarField] using h1
    rw [hd.deriv]
    have h3 := hκ 3; have hexp : 0 < Real.exp q - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hq)
    nlinarith
  obtain ⟨g, hg_an, _, _, hg_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hg_iff
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hg_iff
  obtain ⟨ε₀, hε₀, hQ_ball⟩ := Metric.mem_nhds_iff.mp hQ
  have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq
  obtain ⟨_, _, hneg_half, hpos_half, -⟩ := planarFlow_halfPeriod_spec hκ hq
  have hdF_0_neg : dF (q, 0) < 0 := by
    have h3 := hκ 3; simp only [dF, planarFlow_zero hκ, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hq))
  have hneg_near0 := hdF_cont.continuousAt.eventually (Iio_mem_nhds hdF_0_neg)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hneg_near0
  obtain ⟨P₀, hP₀, Q₀, hQ₀, hPQ₀⟩ := hneg_near0
  obtain ⟨δ₀, hδ₀, hQ₀_ball⟩ := Metric.mem_nhds_iff.mp hQ₀
  let η : ℝ := min (ε₀ / 3) (min (planarPeriod κ q / 4) (δ₀ / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (half_pos hδ₀))
  have hη_lt_ε : 2 * η < ε₀ := by have : η ≤ ε₀ / 3 := min_le_left _ _; linarith
  have hη_le_q4 : η ≤ planarPeriod κ q / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_lt_δ₀ : η < δ₀ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₀)
  have hF_neg_L : ∀ᶠ q' in 𝓝 q, ∀ t ∈ Icc η (planarPeriod κ q / 2 - η), F (q', t) < 0 :=
    (isCompact_Icc (a := η) (b := planarPeriod κ q / 2 - η)).eventually_forall_of_forall_eventually
      fun t ht ↦ hF_cont.continuousAt.eventually
        (Iio_mem_nhds (hneg_half t ⟨lt_of_lt_of_le hη_pos ht.1, by linarith [ht.2]⟩))
  have hF_pos_mid : ∀ᶠ q' in 𝓝 q, 0 < F (q', planarPeriod κ q / 2 + η) :=
    (hF_cont.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).eventually
      (Ioi_mem_nhds (hpos_half _ ⟨by linarith, by linarith⟩))
  have hev : ∀ᶠ q' in 𝓝 q, g q' = planarPeriod κ q' := by
    filter_upwards [Ioi_mem_nhds hq, hP, hP₀, hF_neg_L, hF_pos_mid] with
      q' hq' hq'P hq'P₀ hnegL hmid_hi
    have hF_neg_init : ∀ t ∈ Ioc 0 η, F (q', t) < 0 := fun t ht ↦ by
      have hd_slice (s : ℝ) : HasDerivAt (fun r ↦ F (q', r)) (dF (q', s)) s :=
        hasDerivAt_pi.mp (hasDerivAt_planarFlow hκ ![0, q'] s) 0
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ F (q', r))
        (fun s ↦ dF (q', s)) ht.1
        (continuous_iff_continuousAt.mpr fun s ↦ (hd_slice s).continuousAt).continuousOn
        (fun s _ ↦ hd_slice s)
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact (hc.2.trans_le ht.2).trans hη_lt_δ₀
      have hF0 : F (q', 0) = 0 := by simp [F, planarFlow_zero hκ]
      rw [hF0, sub_zero, sub_zero] at hslope
      linarith [(div_lt_iff₀ ht.1).mp (hslope ▸ hPQ₀ hq'P₀ (hQ₀_ball hc_ball))]
    obtain ⟨hth', hhalf', hneg', _, hfull'⟩ := planarFlow_halfPeriod_spec hκ hq'
    set th' := planarPeriod κ q' / 2
    have hth'_root : F (q', th') = 0 := by
      change planarFlow κ th' ![0, q'] 0 = 0; rw [hhalf']; simp
    have hth'_ge : planarPeriod κ q / 2 - η < th' := by
      by_contra hle
      rcases le_or_gt th' η with h1 | h1
      · linarith [hF_neg_init th' ⟨hth', h1⟩]
      · linarith [hnegL th' ⟨h1.le, not_lt.mp hle⟩]
    have hth'_le : th' < planarPeriod κ q / 2 + η := by
      by_contra hge
      have hmem_neg : planarPeriod κ q / 2 + η ∈ Ioo 0 th' :=
        ⟨by linarith, lt_of_le_of_ne (not_lt.mp hge) fun h ↦ by rw [← h] at hth'_root; linarith⟩
      linarith [hneg' _ hmem_neg]
    have hper'_ball : planarPeriod κ q' ∈ Metric.ball (planarPeriod κ q) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [show planarPeriod κ q' = 2 * th' by dsimp [th']; ring]; exact ⟨by linarith, by linarith⟩
    have hF_per' : F (q', planarPeriod κ q') = 0 := by
      change planarFlow κ (planarPeriod κ q') ![0, q'] 0 = 0; rw [hfull']; simp
    exact (hPQ hq'P (hQ_ball hper'_ball)).mp hF_per'
  exact hg_an.congr hev

end Papers.arxiv_2210_06119
