/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208 (v3),
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Defs
public import PaperLib.Analysis.IntegralEquation.Volterra.Bounds
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2208_09208.IntegralRepresentation

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Neumann Series, Resolvent Bridge, and Scattering Densities

This module formalizes Section III.C.2 following Eq. (27) of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v3`, Phys. Rev. A 106, 052213
(2022)) under standard Lean axioms:
* Direct Banach-space Neumann series convergence, global existence for arbitrary `T > 0`,
  uniqueness among bounded continuous solutions, and real-valuedness (`main.tex:1032-1044`) for
  `IsFreeVolterraSolutionOn` (see `LinearLorentzVolterra.lean` for bounded-domain clamping of
  `linearLorentzForce2D` and an explicit nontrivial `B₁ ≠ 0` solution witness).
* Canonical `PaperLib.Analysis.IntegralEquation.Volterra` resolvent bridge on
  `BoundedContinuousFunction Mode2 ℝ` for spatially uniform data and force (`[Dimov2007]`).
* Scattering density `γ(t') exp(-∫_{t'}^t γ)` normalization, `t → ∞` saturation, and
  probabilistic expectation reformulation (`main.tex:1045-1056`).

## Main declarations

* Direct Neumann series for Eq. (27):
  `Papers.arxiv_2208_09208.freeVolterraZeroTerm`,
  `Papers.arxiv_2208_09208.freeVolterraKernelOp`,
  `Papers.arxiv_2208_09208.freeVolterraNeumannTerm`,
  `Papers.arxiv_2208_09208.freeVolterraNeumannSolution`,
  `Papers.arxiv_2208_09208.discreteSemiLocalOpBound`,
  `Papers.arxiv_2208_09208.abs_freeVolterraNeumannTerm_le`,
  `Papers.arxiv_2208_09208.summable_freeVolterraNeumannTerm`,
  `Papers.arxiv_2208_09208.tendstoUniformlyOn_freeVolterraNeumann`,
  `Papers.arxiv_2208_09208.continuous_freeVolterraNeumannSolution`,
  `Papers.arxiv_2208_09208.isFreeVolterraSolutionOn_freeVolterraNeumannSolution`,
  `Papers.arxiv_2208_09208.eq_of_isFreeVolterraSolutionOn`,
  `Papers.arxiv_2208_09208.discreteSemiLocalOpℂ`,
  `Papers.arxiv_2208_09208.IsComplexFreeVolterraSolutionOn`,
  `Papers.arxiv_2208_09208.im_eq_zero_of_isComplexFreeVolterraSolutionOn`.
* Canonical `PaperLib.Analysis.IntegralEquation.Volterra` bridge:
  `Papers.arxiv_2208_09208.semiLocalMomentumOp`,
  `Papers.arxiv_2208_09208.semiLocalVolterraKernel`,
  `Papers.arxiv_2208_09208.continuousOn_semiLocalVolterraKernel`,
  `Papers.arxiv_2208_09208.volterra_resolvent_bridge`,
  `Papers.arxiv_2208_09208.volterraNeumannSolution_eq_isFreeVolterraSolutionOn`.
* Scattering density and expectation interpretation:
  `Papers.arxiv_2208_09208.scatteringDensity`,
  `Papers.arxiv_2208_09208.scatteringDensity_nonneg`,
  `Papers.arxiv_2208_09208.integral_scatteringDensity_eq_one_sub_dampingFactor`,
  `Papers.arxiv_2208_09208.tendsto_integral_scatteringDensity_one`,
  `Papers.arxiv_2208_09208.tendsto_integral_scatteringDensity_one_const`,
  `Papers.arxiv_2208_09208.volterra_scattering_expectation_form`,
  `Papers.arxiv_2208_09208.isFreeVolterraSolutionOn_iff_scattering_expectation`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v3`):
* Section III.C.2, Eq. (27) (`main.tex:1032-1044`): Neumann series
  solvability, uniqueness, real-valuedness, and canonical Volterra resolvent representation.
* Section III.C.2 (`main.tex:1045-1056`): scattering density `γ(t') exp(-∫_{t'}^t γ)` and
  probabilistic expectation reformulation.

## Formalization Notes

* **Bounded force hypothesis**: `isFreeVolterraSolutionOn_freeVolterraNeumannSolution`,
  `eq_of_isFreeVolterraSolutionOn`, and `im_eq_zero_of_isComplexFreeVolterraSolutionOn` assume
  `|F M x i| ≤ M_F` (matching the bounded domain `Ω` and finite momentum mesh in
  `main.tex:255-278, 1143-1146`, since untruncated `linearLorentzForce2D` grows with `M, x`
  and prevents arbitrary-`T` Neumann convergence); see `LinearLorentzVolterra.lean`.
* **Spatially uniform resolvent bridge**: `PaperLib.Analysis.IntegralEquation.Volterra` requires
  operator-norm continuity in `E →L[ℝ] E`, whereas spatial translations are only strongly
  continuous (`‖T_h - T_{h'}‖ = 2`). Thus `volterra_resolvent_bridge` specializes to
  `Mode2 →ᵇ ℝ`, while Section 1 proves the full spatially non-local `B₁ ≠ 0` equation directly.
-/

public noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators BoundedContinuousFunction Nat Interval

namespace Papers.arxiv_2208_09208

/-! ### 1. Direct Neumann Series Solvability, Uniqueness, and Real-Valuedness for Eq. (27) -/

section FreeVolterraNeumann

/-- Free term of the Volterra equation Eq. (27) propagated backward along the
free-streaming characteristic: `exp(-∫_0^t γ) f₀(M, x - t P_M / m)`. -/
def freeVolterraZeroTerm (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℝ) (m : ℝ) (L : Vec2)
    (ℏ t : ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0)

theorem freeVolterraZeroTerm_def (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℝ) (m : ℝ) (L : Vec2)
    (ℏ t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraZeroTerm γ f₀ m L ℏ t M x =
      dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) := by
  rw [freeVolterraZeroTerm]

/-- Integral kernel operator of Eq. (27) acting on a time-dependent phase-space profile
`u : ℝ → Mode2 → Vec2 → ℝ`. -/
def freeVolterraKernelOp (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (u : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  ∫ t' in (0 : ℝ)..t,
    dampingFactor γ t' t *
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
        (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')

theorem freeVolterraKernelOp_def (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (u : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ u t M x =
      ∫ t' in (0 : ℝ)..t,
        dampingFactor γ t' t *
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
            (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') := by
  rw [freeVolterraKernelOp]

/-- `n`-th iterated Neumann series term `K^n g` for Eq. (27). -/
def freeVolterraNeumannTerm (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (n : ℕ) (g : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  Nat.rec g (fun _ ih ↦ freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ ih) n t M x

theorem freeVolterraNeumannTerm_def (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (n : ℕ) (g : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t M x =
      Nat.rec g (fun _ ih ↦ freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ ih) n t M x := by
  rw [freeVolterraNeumannTerm]

@[simp] theorem freeVolterraNeumannTerm_zero (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ : ℝ → ℝ) (g : ℝ → Mode2 → Vec2 → ℝ)
    (t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ 0 g t M x = g t M x := by
  rw [freeVolterraNeumannTerm_def]; rfl

@[simp] theorem freeVolterraNeumannTerm_succ (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ : ℝ → ℝ) (n : ℕ) (g : ℝ → Mode2 → Vec2 → ℝ)
    (t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ (n + 1) g t M x =
      freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ
        (freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g) t M x := by
  rw [freeVolterraNeumannTerm_def]; rfl

/-- Neumann / resolvent series solution `∑' n, K^n g` for Eq. (27). -/
def freeVolterraNeumannSolution (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (g : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  ∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t M x

theorem freeVolterraNeumannSolution_def (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (g : ℝ → Mode2 → Vec2 → ℝ) (t : ℝ) (M : Mode2) (x : Vec2) :
    freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ g t M x =
      ∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t M x := by
  rw [freeVolterraNeumannSolution]

/-- Uniform spatial operator bound on the 19-point stencil of `discreteSemiLocalOp` when
`|F M x i| ≤ M_F` and `|γ₀| ≤ M_γ`. -/
def discreteSemiLocalOpBound (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (M_F M_γ : ℝ) : ℝ :=
  M_γ + M_F / |ΔP 0| + M_F / |ΔP 1| +
    8 * |B₁ * ℏ ^ 2 * e / (12 * m) / (2 * Δx 0 * (ΔP 1) ^ 2)| +
    8 * |B₁ * ℏ ^ 2 * e / (12 * m) / (8 * ΔP 0 * ΔP 1 * Δx 1)|

theorem discreteSemiLocalOpBound_def (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (M_F M_γ : ℝ) :
    discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ =
      M_γ + M_F / |ΔP 0| + M_F / |ΔP 1| +
        8 * |B₁ * ℏ ^ 2 * e / (12 * m) / (2 * Δx 0 * (ΔP 1) ^ 2)| +
        8 * |B₁ * ℏ ^ 2 * e / (12 * m) / (8 * ΔP 0 * ΔP 1 * Δx 1)| := by
  rw [discreteSemiLocalOpBound]

private lemma discreteSemiLocalOpBound_nonneg (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) {M_F M_γ : ℝ}
    (hMF : 0 ≤ M_F) (hMγ : 0 ≤ M_γ) :
    0 ≤ discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ := by
  rw [discreteSemiLocalOpBound_def]; positivity

private lemma sum_ite_abs_le {α : Type*} [DecidableEq α] (s : Finset α) (q : α) (c : ℝ) :
    ∑ p ∈ s, |if p = q then c else 0| ≤ |c| := by
  have h1 : ∀ p ∈ s, |if p = q then c else 0| = if p = q then |c| else 0 := fun p _ ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs <;> simp

private lemma sum_abs_semiLocalStencilWeight_le (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {M_F M_γ γ₀ : ℝ} (hF : ∀ M x i, |F M x i| ≤ M_F)
    (hγ : |γ₀| ≤ M_γ) (M : Mode2) (x : Vec2) :
    ∑ p ∈ semiLocalStencil, |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p| ≤
      discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ := by
  classical
  set cQ := B₁ * ℏ ^ 2 * e / (12 * m)
  set wY := cQ / (2 * Δx 0 * (ΔP 1) ^ 2)
  set wXY := cQ / (8 * ΔP 0 * ΔP 1 * Δx 1)
  let rhs : Mode2 × Vec2 → ℝ := fun p ↦
    |if p = (0, 0) then γ₀ else 0| +
    |if p = (-modeUnitX, 0) then -F M x 0 / (2 * ΔP 0) else 0| +
    |if p = (modeUnitX, 0) then F M x 0 / (2 * ΔP 0) else 0| +
    |if p = (-modeUnitY, 0) then -F M x 1 / (2 * ΔP 1) else 0| +
    |if p = (modeUnitY, 0) then F M x 1 / (2 * ΔP 1) else 0| +
    |if p = (-modeUnitY, vecUnitX) then wY else 0| +
    |if p = (0, vecUnitX) then -2 * wY else 0| +
    |if p = (modeUnitY, vecUnitX) then wY else 0| +
    |if p = (-modeUnitY, -vecUnitX) then -wY else 0| +
    |if p = (0, -vecUnitX) then 2 * wY else 0| +
    |if p = (modeUnitY, -vecUnitX) then -wY else 0| +
    |if p = (-(modeUnitX + modeUnitY), vecUnitY) then -wXY else 0| +
    |if p = (-(modeUnitX - modeUnitY), vecUnitY) then wXY else 0| +
    |if p = (-(-modeUnitX + modeUnitY), vecUnitY) then wXY else 0| +
    |if p = (-(-modeUnitX - modeUnitY), vecUnitY) then -wXY else 0| +
    |if p = (-(modeUnitX + modeUnitY), -vecUnitY) then wXY else 0| +
    |if p = (-(modeUnitX - modeUnitY), -vecUnitY) then -wXY else 0| +
    |if p = (-(-modeUnitX + modeUnitY), -vecUnitY) then -wXY else 0| +
    |if p = (-(-modeUnitX - modeUnitY), -vecUnitY) then wXY else 0|
  have hterm : ∀ p ∈ semiLocalStencil,
      |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p| ≤ rhs p := fun p _ ↦ by
    simp only [semiLocalStencilWeight_def, rhs]
    repeat' refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact le_rfl
  calc ∑ p ∈ semiLocalStencil, |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p|
      ≤ ∑ p ∈ semiLocalStencil, rhs p := Finset.sum_le_sum hterm
    _ ≤ |γ₀| + |-F M x 0 / (2 * ΔP 0)| + |F M x 0 / (2 * ΔP 0)| +
          |-F M x 1 / (2 * ΔP 1)| + |F M x 1 / (2 * ΔP 1)| +
          |wY| + |-2 * wY| + |wY| + |-wY| + |2 * wY| + |-wY| +
          |-wXY| + |wXY| + |wXY| + |-wXY| + |wXY| + |-wXY| + |-wXY| + |wXY| := by
        dsimp only [rhs]; simp only [Finset.sum_add_distrib]
        repeat' refine add_le_add ?_ (sum_ite_abs_le _ _ _)
        exact sum_ite_abs_le _ _ _
    _ ≤ discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ := by
        have hF0 : |-F M x 0 / (2 * ΔP 0)| + |F M x 0 / (2 * ΔP 0)| ≤ M_F / |ΔP 0| := by
          rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (show |F M x 0| / (2 * |ΔP 0|) + |F M x 0| / (2 * |ΔP 0|) =
              |F M x 0| / |ΔP 0| by ring).symm ▸
            div_le_div_of_nonneg_right (hF M x 0) (abs_nonneg _)
        have hF1 : |-F M x 1 / (2 * ΔP 1)| + |F M x 1 / (2 * ΔP 1)| ≤ M_F / |ΔP 1| := by
          rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (show |F M x 1| / (2 * |ΔP 1|) + |F M x 1| / (2 * |ΔP 1|) =
              |F M x 1| / |ΔP 1| by ring).symm ▸
            div_le_div_of_nonneg_right (hF M x 1) (abs_nonneg _)
        have hwY : |wY| + |-2 * wY| + |wY| + |-wY| + |2 * wY| + |-wY| = 8 * |wY| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        have hwXY : |-wXY| + |wXY| + |wXY| + |-wXY| + |wXY| + |-wXY| + |-wXY| + |wXY| =
            8 * |wXY| := by
          simp only [abs_neg]; ring
        rw [discreteSemiLocalOpBound_def]; linarith

private lemma abs_discreteSemiLocalOp_le (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {M_F M_γ γ₀ C : ℝ} (hF : ∀ M x i, |F M x i| ≤ M_F)
    (hγ : |γ₀| ≤ M_γ) {u : Mode2 → Vec2 → ℝ} (hu : ∀ M x, |u M x| ≤ C)
    (M : Mode2) (x : Vec2) :
    |discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ u M x| ≤
      discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hu 0 0)
  rw [discreteSemiLocalOp_eq_kronecker_sum]
  calc |∑ p ∈ semiLocalStencil,
        semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p *
          u (M - p.1) (scaledShift Δx x p.2)|
      ≤ ∑ p ∈ semiLocalStencil,
          |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p *
            u (M - p.1) (scaledShift Δx x p.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ semiLocalStencil,
          |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p| * C := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu _ _) (abs_nonneg _)
    _ = (∑ p ∈ semiLocalStencil, |semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p|) * C :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ * C :=
        mul_le_mul_of_nonneg_right
          (sum_abs_semiLocalStencilWeight_le B₁ ℏ e m ΔP Δx F hF hγ M x) hC0

private lemma continuous_dampingFactor_prod {γ : ℝ → ℝ} (hγ : Continuous γ) :
    Continuous (fun p : ℝ × ℝ ↦ dampingFactor γ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ dampingFactor γ p.1 p.2) =
      fun p ↦ Real.exp ((∫ τ in (0 : ℝ)..p.1, γ τ) - (∫ τ in (0 : ℝ)..p.2, γ τ)) := by
    ext p
    rw [dampingFactor_def]
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hγ.intervalIntegrable 0 p.1) (hγ.intervalIntegrable p.1 p.2)
    linarith
  rw [heq]
  have hprim : Continuous (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, γ τ) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) 0
  exact Real.continuous_exp.comp ((hprim.comp continuous_fst).sub (hprim.comp continuous_snd))

private lemma continuousOn_discreteSemiLocalOp_uncurry_set (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {S : Set ℝ} {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ S)) (M : Mode2) :
    ContinuousOn
      (fun p : Vec2 × ℝ ↦ discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (u p.2) M p.1)
      (Set.univ ×ˢ S) := by
  classical
  have heq :
      (fun p : Vec2 × ℝ ↦ discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (u p.2) M p.1) =
        fun p ↦ ∑ q ∈ semiLocalStencil,
          semiLocalStencilWeight B₁ ℏ e m ΔP Δx F (γ p.2) M p.1 q *
            u p.2 (M - q.1) (scaledShift Δx p.1 q.2) := by
    ext p; exact discreteSemiLocalOp_eq_kronecker_sum _ _ _ _ _ _ _ _ _ _ _
  rw [heq]
  refine continuousOn_finsetSum _ fun q _ ↦ ContinuousOn.mul ?_ ?_
  · refine Continuous.continuousOn ?_
    have hw_cont (r : Mode2 × Vec2) {w : Vec2 × ℝ → ℝ} (hw : Continuous w) :
        Continuous (fun p : Vec2 × ℝ ↦ if q = r then w p else 0) := by
      by_cases hqr : q = r
      · simp [hqr, hw]
      · simp [hqr, continuous_const]
    have hF0 : Continuous (fun p : Vec2 × ℝ ↦ -F M p.1 0 / (2 * ΔP 0)) :=
      (((continuous_apply 0).comp ((hF M).comp continuous_fst)).neg).div_const _
    have hF0' : Continuous (fun p : Vec2 × ℝ ↦ F M p.1 0 / (2 * ΔP 0)) :=
      ((continuous_apply 0).comp ((hF M).comp continuous_fst)).div_const _
    have hF1 : Continuous (fun p : Vec2 × ℝ ↦ -F M p.1 1 / (2 * ΔP 1)) :=
      (((continuous_apply 1).comp ((hF M).comp continuous_fst)).neg).div_const _
    have hF1' : Continuous (fun p : Vec2 × ℝ ↦ F M p.1 1 / (2 * ΔP 1)) :=
      ((continuous_apply 1).comp ((hF M).comp continuous_fst)).div_const _
    have hγ' : Continuous (fun p : Vec2 × ℝ ↦ γ p.2) := hγ.comp continuous_snd
    simp only [semiLocalStencilWeight_def]
    repeat' refine Continuous.add ?_ (hw_cont _ continuous_const)
    · refine Continuous.add ?_ (hw_cont _ hF1')
      refine Continuous.add ?_ (hw_cont _ hF1)
      refine Continuous.add ?_ (hw_cont _ hF0')
      exact (hw_cont _ hγ').add (hw_cont _ hF0)
  · have hmap_eq : (fun p : Vec2 × ℝ ↦ (scaledShift Δx p.1 q.2, p.2)) =
        fun p ↦ (fun i ↦ p.1 i + q.2 i * Δx i, p.2) := by
      ext p i <;> simp
    have hmap : Continuous (fun p : Vec2 × ℝ ↦ (scaledShift Δx p.1 q.2, p.2)) := by
      rw [hmap_eq]
      exact (continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_fst).add continuous_const).prodMk continuous_snd
    exact (hu (M - q.1)).comp hmap.continuousOn fun p hp ↦ ⟨Set.mem_univ _, hp.2⟩

private lemma continuous_freeVolterraKernelOp (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {u : ℝ → Mode2 → Vec2 → ℝ} (hu : ∀ M, Continuous (fun p : Vec2 × ℝ ↦ u p.2 M p.1))
    (M : Mode2) :
    Continuous (fun p : Vec2 × ℝ ↦ freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ u p.2 M p.1) := by
  have heq : (fun p : Vec2 × ℝ ↦ freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ u p.2 M p.1) =
      fun p ↦ ∫ t' in (0 : ℝ)..p.2,
        dampingFactor γ t' p.2 *
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
            (freeTrajectoryPos m (discreteMomentum2D ℏ L M) p.1 p.2 t') :=
    funext fun p ↦ freeVolterraKernelOp_def B₁ ℏ e m L ΔP Δx F γ u p.2 M p.1
  rw [heq]
  let G : (Vec2 × ℝ) → ℝ → ℝ := fun p t' ↦
    dampingFactor γ t' p.2 *
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
        (freeTrajectoryPos m (discreteMomentum2D ℏ L M) p.1 p.2 t')
  have hG : Continuous G.uncurry := by
    have hdamp : Continuous (fun q : (Vec2 × ℝ) × ℝ ↦ dampingFactor γ q.2 q.1.2) :=
      (continuous_dampingFactor_prod hγ).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have htraj_eq :
        (fun q : (Vec2 × ℝ) × ℝ ↦
          freeTrajectoryPos m (discreteMomentum2D ℏ L M) q.1.1 q.1.2 q.2) =
        fun q i ↦ q.1.1 i - (q.1.2 - q.2) * (discreteMomentum2D ℏ L M i / m) := by
      ext q i; simp
    have htraj : Continuous (fun q : (Vec2 × ℝ) × ℝ ↦
        freeTrajectoryPos m (discreteMomentum2D ℏ L M) q.1.1 q.1.2 q.2) := by
      rw [htraj_eq]
      exact continuous_pi fun i ↦
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
          (((continuous_snd.comp continuous_fst).sub continuous_snd).mul continuous_const)
    have hop : Continuous (fun p : Vec2 × ℝ ↦
        discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (u p.2) M p.1) :=
      continuousOn_univ.mp <| by
        simpa [Set.univ_prod_univ] using continuousOn_discreteSemiLocalOp_uncurry_set B₁ ℏ e m
          ΔP Δx F hγ hF (S := Set.univ) (fun N ↦ (hu N).continuousOn) M
    exact hdamp.mul (hop.comp (htraj.prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd

private lemma continuousOn_freeVolterraKernelOp (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc a b))
    (M : Mode2) :
    ContinuousOn (fun p : Vec2 × ℝ ↦ freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ u p.2 M p.1)
      (Set.univ ×ˢ Icc a b) := by
  let proj := Set.projIcc a b (ha0.trans hb0)
  let uProj : ℝ → Mode2 → Vec2 → ℝ := fun t N y ↦ u (proj t : ℝ) N y
  have huProj : ∀ N, Continuous (fun p : Vec2 × ℝ ↦ uProj p.2 N p.1) := fun N ↦
    (hu N).comp_continuous (f := fun p : Vec2 × ℝ ↦ (p.1, (proj p.2 : ℝ)))
      (continuous_fst.prodMk
        (continuous_subtype_val.comp
          ((continuous_projIcc (h := ha0.trans hb0)).comp continuous_snd)))
      fun p ↦ ⟨Set.mem_univ _, (proj p.2).2⟩
  refine (continuous_freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F hγ hF huProj M).continuousOn.congr
    fun p hp ↦ ?_
  simp only [freeVolterraKernelOp_def]
  refine intervalIntegral.integral_congr fun t' ht' ↦ ?_
  have ht'_mem : t' ∈ Icc a b := uIcc_subset_Icc ⟨ha0, hb0⟩ hp.2 ht'
  have hproj_eq : uProj t' = u t' := by
    ext N y; simp [uProj, proj, Set.projIcc_of_mem (ha0.trans hb0) ht'_mem]
  rw [hproj_eq]

private lemma continuous_freeVolterraNeumannTerm (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {g : ℝ → Mode2 → Vec2 → ℝ} (hg : ∀ M, Continuous (fun p : Vec2 × ℝ ↦ g p.2 M p.1))
    (n : ℕ) (M : Mode2) :
    Continuous (fun p : Vec2 × ℝ ↦
      freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g p.2 M p.1) := by
  induction n generalizing M with
  | zero => exact hg M
  | succ _ ih => exact continuous_freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F hγ hF ih M

private lemma continuous_freeVolterraZeroTerm {γ : ℝ → ℝ} (hγ : Continuous γ)
    {f₀ : Mode2 → Vec2 → ℝ} (hf₀ : ∀ M, Continuous (f₀ M)) (m : ℝ) (L : Vec2) (ℏ : ℝ)
    (M : Mode2) :
    Continuous (fun p : Vec2 × ℝ ↦ freeVolterraZeroTerm γ f₀ m L ℏ p.2 M p.1) := by
  have heq : (fun p : Vec2 × ℝ ↦ freeVolterraZeroTerm γ f₀ m L ℏ p.2 M p.1) =
      fun p ↦ dampingFactor γ 0 p.2 *
        f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) p.1 p.2 0) :=
    funext fun p ↦ freeVolterraZeroTerm_def γ f₀ m L ℏ p.2 M p.1
  rw [heq]
  have hdamp : Continuous (fun p : Vec2 × ℝ ↦ dampingFactor γ 0 p.2) :=
    (continuous_dampingFactor_prod hγ).comp (continuous_const.prodMk continuous_snd)
  have htraj_eq :
      (fun p : Vec2 × ℝ ↦ freeTrajectoryPos m (discreteMomentum2D ℏ L M) p.1 p.2 0) =
      fun p i ↦ p.1 i - (p.2 - 0) * (discreteMomentum2D ℏ L M i / m) := by
    ext p i; simp
  have htraj : Continuous (fun p : Vec2 × ℝ ↦
      freeTrajectoryPos m (discreteMomentum2D ℏ L M) p.1 p.2 0) := by
    rw [htraj_eq]
    exact continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).sub
      ((continuous_snd.sub continuous_const).mul continuous_const)
  exact hdamp.mul ((hf₀ M).comp htraj)

private lemma abs_dampingFactor_le {γ : ℝ → ℝ} {R M_γ : ℝ} (hR : 0 ≤ R)
    (hMγ : ∀ τ ∈ Icc (-R) R, |γ τ| ≤ M_γ) {t' t : ℝ}
    (ht' : t' ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
    dampingFactor γ t' t ≤ Real.exp (M_γ * (2 * R)) := by
  rw [dampingFactor_def]
  refine Real.exp_le_exp.mpr ?_
  have hbd : ∀ τ ∈ uIoc t' t, ‖γ τ‖ ≤ M_γ := fun τ hτ ↦
    hMγ τ (uIcc_subset_Icc ht' ht (uIoc_subset_uIcc hτ))
  have hdist : |t - t'| ≤ 2 * R := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hMγ0 : 0 ≤ M_γ := (abs_nonneg _).trans (hMγ 0 ⟨neg_nonpos.2 hR, hR⟩)
  calc -∫ τ in t'..t, γ τ
      ≤ |-∫ τ in t'..t, γ τ| := le_abs_self _
    _ = |∫ τ in t'..t, γ τ| := abs_neg _
    _ ≤ M_γ * |t - t'| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ M_γ * (2 * R) := mul_le_mul_of_nonneg_left hdist hMγ0

private lemma abs_dampingFactor_le_Icc_zero {γ : ℝ → ℝ} {T M_γ : ℝ} (hT : 0 ≤ T)
    (hMγ : ∀ τ ∈ Icc (0 : ℝ) T, |γ τ| ≤ M_γ) {t' t : ℝ}
    (ht' : 0 ≤ t') (ht't : t' ≤ t) (ht : t ≤ T) :
    dampingFactor γ t' t ≤ Real.exp (M_γ * T) := by
  rw [dampingFactor_def]
  refine Real.exp_le_exp.mpr ?_
  have hbd : ∀ τ ∈ uIoc t' t, ‖γ τ‖ ≤ M_γ := fun τ hτ ↦
    hMγ τ (uIcc_subset_Icc ⟨ht', ht't.trans ht⟩ ⟨ht'.trans ht't, ht⟩ (uIoc_subset_uIcc hτ))
  have hMγ0 : 0 ≤ M_γ := (abs_nonneg _).trans (hMγ 0 ⟨le_rfl, hT⟩)
  have hdist : |t - t'| ≤ T := by rw [abs_of_nonneg (sub_nonneg.2 ht't)]; linarith
  calc -∫ τ in t'..t, γ τ
      ≤ |-∫ τ in t'..t, γ τ| := le_abs_self _
    _ = |∫ τ in t'..t, γ τ| := abs_neg _
    _ ≤ M_γ * |t - t'| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ M_γ * T := mul_le_mul_of_nonneg_left hdist hMγ0

private lemma intervalIntegrable_freeVolterra_integrand (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {a b : ℝ} {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc a b))
    {t : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (ht : t ∈ Icc a b) (M : Mode2) (x : Vec2) :
    IntervalIntegrable (fun t' : ℝ ↦
      dampingFactor γ t' t *
        discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
          (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')) volume 0 t := by
  have hop := continuousOn_discreteSemiLocalOp_uncurry_set B₁ ℏ e m ΔP Δx F hγ hF hu M
  have htraj_eq :
      (fun t' : ℝ ↦ freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') =
      fun t' i ↦ x i - (t - t') * (discreteMomentum2D ℏ L M i / m) := by
    ext t' i; simp
  have htraj : Continuous (fun t' : ℝ ↦
      (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t', t')) := by
    have h1 : Continuous (fun t' : ℝ ↦ freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') := by
      rw [htraj_eq]
      exact continuous_pi fun i ↦ continuous_const.sub
        ((continuous_const.sub continuous_id).mul continuous_const)
    exact h1.prodMk continuous_id
  have hsub : uIcc (0 : ℝ) t ⊆ Icc a b := uIcc_subset_Icc ⟨ha0, hb0⟩ ht
  have hdamp : Continuous (fun t' : ℝ ↦ dampingFactor γ t' t) :=
    (continuous_dampingFactor_prod hγ).comp (continuous_id.prodMk continuous_const)
  have hcont : ContinuousOn (fun t' : ℝ ↦
      dampingFactor γ t' t *
        discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
          (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')) (uIcc (0 : ℝ) t) :=
    hdamp.continuousOn.mul (hop.comp htraj.continuousOn fun t' ht' ↦ ⟨Set.mem_univ _, hsub ht'⟩)
  exact hcont.intervalIntegrable

private lemma abs_freeVolterraNeumannTerm_le_symm (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F R M_γ C : ℝ} (hR : 0 ≤ R) (hMF : ∀ M x i, |F M x i| ≤ M_F)
    (hMγ : ∀ τ ∈ Icc (-R) R, |γ τ| ≤ M_γ) {g : ℝ → Mode2 → Vec2 → ℝ}
    (hg_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ g p.2 M p.1) (Set.univ ×ˢ Icc (-R) R))
    (hg_bd : ∀ t ∈ Icc (-R) R, ∀ M x, |g t M x| ≤ C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-R) R) (M : Mode2) (x : Vec2) :
    let K_op := Real.exp (M_γ * (2 * R)) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
    (∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦
        freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g p.2 N p.1) (Set.univ ×ˢ Icc (-R) R)) ∧
      |freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t M x| ≤
        C * (K_op * |t|) ^ n / (n ! : ℝ) := by
  intro K_op
  have hMγ0 : 0 ≤ M_γ := (abs_nonneg _).trans (hMγ 0 ⟨neg_nonpos.2 hR, hR⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hg_bd 0 ⟨neg_nonpos.2 hR, hR⟩ 0 0)
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  suffices hmain : ∀ m' : ℕ,
      (∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦
          freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ m' g p.2 N p.1)
          (Set.univ ×ˢ Icc (-R) R)) ∧
        (∀ s ∈ Icc (-R) R, ∀ N y,
          |freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ m' g s N y| ≤
            C * (K_op * |s|) ^ m' / (m' ! : ℝ)) from
    ⟨(hmain n).1, (hmain n).2 t ht M x⟩
  intro m'
  induction m' with
  | zero =>
    refine ⟨hg_cont, fun s hs N y ↦ ?_⟩
    simpa using hg_bd s hs N y
  | succ m' ih =>
    have hcont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦
        freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ (m' + 1) g p.2 N p.1)
        (Set.univ ×ˢ Icc (-R) R) := fun N ↦
      continuousOn_freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F hγ hF (neg_nonpos.2 hR) hR ih.1 N
    refine ⟨hcont, fun s hs N y ↦ ?_⟩
    rw [freeVolterraNeumannTerm_succ, freeVolterraKernelOp_def]
    set u := freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ m' g
    set B := C * K_op ^ (m' + 1) / (m' ! : ℝ)
    have hbound : ∀ t' ∈ Ι (0 : ℝ) s,
        ‖dampingFactor γ t' s * discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') N
            (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')‖ ≤
          B * |t' - 0| ^ m' := by
      intro t' ht'
      have ht'_mem : t' ∈ Icc (-R) R :=
        uIcc_subset_Icc ⟨neg_nonpos.2 hR, hR⟩ hs (uIoc_subset_uIcc ht')
      have hdamp : ‖dampingFactor γ t' s‖ ≤ Real.exp (M_γ * (2 * R)) := by
        rw [Real.norm_of_nonneg (dampingFactor_pos γ t' s).le]
        exact abs_dampingFactor_le hR hMγ ht'_mem hs
      have hop : |discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') N
            (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')| ≤
          discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ *
            (C * (K_op * |t'|) ^ m' / (m' ! : ℝ)) :=
        abs_discreteSemiLocalOp_le B₁ ℏ e m ΔP Δx F hMF (hMγ t' ht'_mem)
          (fun N' y' ↦ ih.2 t' ht'_mem N' y') N _
      rw [Real.norm_eq_abs, abs_mul]
      calc |dampingFactor γ t' s| * |discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') N
              (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')|
          ≤ Real.exp (M_γ * (2 * R)) * (discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ *
              (C * (K_op * |t'|) ^ m' / (m' ! : ℝ))) :=
            mul_le_mul hdamp hop (abs_nonneg _) (Real.exp_pos _).le
        _ = B * |t' - 0| ^ m' := by
            simp only [B, K_op, sub_zero, mul_pow, pow_succ']; ring
    have hint_bd : IntervalIntegrable (fun t' : ℝ ↦ B * |t' - 0| ^ m') volume 0 s :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow m')).intervalIntegrable
        0 s
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound) hint_bd).trans_eq ?_
    have hint_pow : |∫ t' in (0 : ℝ)..s, |t' - 0| ^ m'| = |s| ^ (m' + 1) / (m' + 1) := by
      rw [intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, sub_zero,
        abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint_pow, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [B, mul_pow]
    push_cast
    field_simp

private lemma abs_freeVolterraKernelOp_le_Icc_zero (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} {T M_F M_γ C : ℝ}
    (hT : 0 ≤ T) (hMF : ∀ M x i, |F M x i| ≤ M_F) (hMγ : ∀ τ ∈ Icc (0 : ℝ) T, |γ τ| ≤ M_γ)
    (hC : 0 ≤ C) {w : ℝ → Mode2 → Vec2 → ℝ} (k : ℕ)
    (hw : ∀ t' ∈ Icc (0 : ℝ) T, ∀ N y,
      |w t' N y| ≤
        C * ((Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ) * t') ^ k /
          (k ! : ℝ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (N : Mode2) (y : Vec2) :
    |freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ w s N y| ≤
      C * ((Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ) * s) ^
          (k + 1) /
        ((k + 1) ! : ℝ) := by
  set K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  set B := C * K_op ^ (k + 1) / (k ! : ℝ)
  have hMγ0 : 0 ≤ M_γ := (abs_nonneg _).trans (hMγ 0 ⟨le_rfl, hT⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  rw [freeVolterraKernelOp_def]
  have hbound : ∀ t' ∈ Ι (0 : ℝ) s,
      ‖dampingFactor γ t' s * discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (w t') N
          (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')‖ ≤
        B * |t' - 0| ^ k := by
    intro t' ht'
    have ht'_mem : t' ∈ Icc (0 : ℝ) T := uIcc_subset_Icc ⟨le_rfl, hT⟩ hs (uIoc_subset_uIcc ht')
    have ht'_le_s : t' ≤ s := (uIcc_of_le hs.1 ▸ uIoc_subset_uIcc ht').2
    have hdamp := abs_dampingFactor_le_Icc_zero hT hMγ ht'_mem.1 ht'_le_s hs.2
    have hop := abs_discreteSemiLocalOp_le B₁ ℏ e m ΔP Δx F hMF (hMγ t' ht'_mem)
      (fun N' y' ↦ hw t' ht'_mem N' y') N
      (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dampingFactor_pos γ t' s)]
    calc dampingFactor γ t' s * |discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (w t') N _|
        ≤ Real.exp (M_γ * T) * (discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ *
            (C * (K_op * t') ^ k / (k ! : ℝ))) :=
          mul_le_mul hdamp hop (abs_nonneg _) (Real.exp_pos _).le
      _ = B * |t' - 0| ^ k := by
          rw [sub_zero, abs_of_nonneg ht'_mem.1]; simp only [B, K_op, mul_pow, pow_succ']; ring
  have hint_bd : IntervalIntegrable (fun t' : ℝ ↦ B * |t' - 0| ^ k) volume 0 s :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow k)).intervalIntegrable 0 s
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le
    (ae_restrict_of_forall_mem measurableSet_uIoc hbound) hint_bd).trans_eq ?_
  have hs0 : 0 ≤ s := hs.1
  have hint_pow : |∫ t' in (0 : ℝ)..s, |t' - 0| ^ k| = s ^ (k + 1) / (k + 1) := by
    rw [intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, sub_zero,
      abs_of_nonneg hs0, abs_of_nonneg (by positivity)]
  rw [intervalIntegral.integral_const_mul, abs_mul, hint_pow, abs_of_nonneg (by positivity),
    Nat.factorial_succ]
  simp only [B, mul_pow]; push_cast; field_simp

/-- **Factorial bound on iterated Volterra Neumann terms (Eq. (27))** on `[0, T]`:
if `|F M x i| ≤ M_F`, `|γ τ| ≤ M_γ` on `[0, T]`, and `|u t M x| ≤ C` on `[0, T]`, then
`|freeVolterraNeumannTerm ... n u t M x| ≤ C * (K_op * t) ^ n / n!` where
`K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ`. -/
theorem abs_freeVolterraNeumannTerm_le (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {T M_F M_γ C : ℝ} (hT : 0 ≤ T) (hMF : ∀ M x i, |F M x i| ≤ M_F)
    (hMγ : ∀ τ ∈ Icc (0 : ℝ) T, |γ τ| ≤ M_γ) {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    let K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
    |freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n u t M x| ≤
      C * (K_op * t) ^ n / (n ! : ℝ) := by
  intro K_op
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hu_bd 0 ⟨le_rfl, hT⟩ 0 0)
  suffices hmain : ∀ m' : ℕ,
      (∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦
          freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ m' u p.2 N p.1) (Set.univ ×ˢ Icc 0 T)) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ N y,
          |freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ m' u s N y| ≤
            C * (K_op * s) ^ m' / (m' ! : ℝ)) from (hmain n).2 t ht M x
  intro m'
  induction m' with
  | zero => exact ⟨hu_cont, fun s hs N y ↦ by simpa using hu_bd s hs N y⟩
  | succ m' ih =>
    refine ⟨fun N ↦ continuousOn_freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F hγ hF le_rfl hT ih.1 N,
      fun s hs N y ↦ ?_⟩
    rw [freeVolterraNeumannTerm_succ]
    exact abs_freeVolterraKernelOp_le_Icc_zero B₁ ℏ e m L ΔP Δx F hT hMF hMγ hC0 m' ih.2 hs N y

/-- Pointwise summability of the Volterra Neumann series terms for Eq. (27). -/
theorem summable_freeVolterraNeumannTerm (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F C : ℝ} (hMF : ∀ M x i, |F M x i| ≤ M_F) {u : ℝ → Mode2 → Vec2 → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    Summable fun n : ℕ ↦ freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n u t M x := by
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  set K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hsum : Summable fun n : ℕ ↦ C * ((K_op * t) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (K_op * t)).mul_left C
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  rw [Real.norm_eq_abs, ← mul_div_assoc]
  exact abs_freeVolterraNeumannTerm_le B₁ ℏ e m L ΔP Δx F hγ hF hT hMF
    (fun τ hτ ↦ hMγ τ hτ) hu_cont hu_bd n ht M x

/-- Uniform convergence of the partial sums of `freeVolterraNeumannTerm` on
`Icc 0 T × Mode2 × Vec2`. -/
theorem tendstoUniformlyOn_freeVolterraNeumann (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {T M_F C : ℝ} (hT : 0 ≤ T) (hMF : ∀ M x i, |F M x i| ≤ M_F) {u : ℝ → Mode2 → Vec2 → ℝ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ C) :
    TendstoUniformlyOn
      (fun N (q : ℝ × Mode2 × Vec2) ↦
        ∑ n ∈ Finset.range N, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n u q.1 q.2.1 q.2.2)
      (fun q : ℝ × Mode2 × Vec2 ↦
        freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ u q.1 q.2.1 q.2.2)
      atTop (Icc (0 : ℝ) T ×ˢ (Set.univ ×ˢ Set.univ)) := by
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hu_bd 0 ⟨le_rfl, hT⟩ 0 0)
  set K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  refine tendstoUniformlyOn_tsum_nat
    ((Real.summable_pow_div_factorial (K_op * T)).mul_left C) fun n q hq ↦ ?_
  rw [Real.norm_eq_abs, ← mul_div_assoc]
  calc |freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n u q.1 q.2.1 q.2.2|
      ≤ C * (K_op * q.1) ^ n / (n ! : ℝ) :=
        abs_freeVolterraNeumannTerm_le B₁ ℏ e m L ΔP Δx F hγ hF hT hMF
          (fun τ hτ ↦ hMγ τ hτ) hu_cont hu_bd n hq.1 q.2.1 q.2.2
    _ ≤ C * (K_op * T) ^ n / (n ! : ℝ) := by
        have hKq : 0 ≤ K_op * q.1 := mul_nonneg hKop0 hq.1.1
        gcongr; exact hq.1.2

/-- Global joint continuity in `(x, t)` (for each mode `M`) of the Neumann series solution
`freeVolterraNeumannSolution` when the initial data `f₀` is bounded and continuous. -/
theorem continuous_freeVolterraNeumannSolution (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F C₀ : ℝ} (hMF : ∀ M x i, |F M x i| ≤ M_F)
    {f₀ : Mode2 → Vec2 → ℝ} (hf₀_cont : ∀ M, Continuous (f₀ M))
    (hf₀_bd : ∀ M x, |f₀ M x| ≤ C₀) (M : Mode2) :
    Continuous (fun p : Vec2 × ℝ ↦
      freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ
        (freeVolterraZeroTerm γ f₀ m L ℏ) p.2 M p.1) := by
  let g := freeVolterraZeroTerm γ f₀ m L ℏ
  have hg_cont : ∀ N, Continuous (fun p : Vec2 × ℝ ↦ g p.2 N p.1) := fun N ↦
    continuous_freeVolterraZeroTerm hγ hf₀_cont m L ℏ N
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  set R : ℝ := |p₀.2| + 1
  have hR : 0 < R := by positivity
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc (-R) R))
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨neg_nonpos.2 hR.le, hR.le⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hg_bd : ∀ t ∈ Icc (-R) R, ∀ N x, |g t N x| ≤ Real.exp (M_γ * (2 * R)) * C₀ := by
    intro t ht N x; dsimp only [g]
    rw [freeVolterraZeroTerm_def, abs_mul, abs_of_pos (dampingFactor_pos γ 0 t)]
    exact mul_le_mul (abs_dampingFactor_le hR.le hMγ ⟨neg_nonpos.2 hR.le, hR.le⟩ ht)
      (hf₀_bd N _) (abs_nonneg _) (Real.exp_pos _).le
  set K_op := Real.exp (M_γ * (2 * R)) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  have hC0' : 0 ≤ Real.exp (M_γ * (2 * R)) * C₀ :=
    mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (hf₀_bd 0 0))
  have hunif : TendstoUniformlyOn
      (fun N (p : Vec2 × ℝ) ↦
        ∑ n ∈ Finset.range N, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g p.2 M p.1)
      (fun p : Vec2 × ℝ ↦ freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ g p.2 M p.1)
      atTop (Set.univ ×ˢ Icc (-R) R) := by
    refine tendstoUniformlyOn_tsum_nat
      ((Real.summable_pow_div_factorial (K_op * R)).mul_left (Real.exp (M_γ * (2 * R)) * C₀))
      fun n p hp ↦ ?_
    rw [Real.norm_eq_abs, ← mul_div_assoc]
    have hterm := (abs_freeVolterraNeumannTerm_le_symm B₁ ℏ e m L ΔP Δx F hγ hF hR.le hMF
      (fun τ hτ ↦ hMγ τ hτ) (fun N ↦ (hg_cont N).continuousOn) hg_bd n hp.2 M p.1).2
    have htp : |p.2| ≤ R := abs_le.2 hp.2
    exact hterm.trans (by gcongr)
  have hcontOn : ContinuousOn
      (fun p : Vec2 × ℝ ↦ freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ g p.2 M p.1)
      (Set.univ ×ˢ Icc (-R) R) :=
    hunif.continuousOn (Frequently.of_forall fun _ ↦
      continuousOn_finsetSum _ fun n _ ↦
        (continuous_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F hγ hF hg_cont n M).continuousOn)
  have hnhds : Set.univ ×ˢ Icc (-R) R ∈ 𝓝 p₀ := by
    refine Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ?_⟩)
      (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    exact abs_lt.1 (by simp [R])
  exact hcontOn.continuousAt hnhds

/-- **Global existence for Eq. (27) for arbitrary `T > 0` (`main.tex:1036-1040`):**
the Volterra Neumann series `freeVolterraNeumannSolution` solves `IsFreeVolterraSolutionOn`
on `[0, T]` for bounded continuous `f₀` and `F`. -/
theorem isFreeVolterraSolutionOn_freeVolterraNeumannSolution (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F C₀ : ℝ} (hMF : ∀ M x i, |F M x i| ≤ M_F)
    {f₀ : Mode2 → Vec2 → ℝ} (hf₀_cont : ∀ M, Continuous (f₀ M))
    (hf₀_bd : ∀ M x, |f₀ M x| ≤ C₀) {T : ℝ} (hT : 0 < T) :
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T
      (freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ (freeVolterraZeroTerm γ f₀ m L ℏ)) := by
  let g := freeVolterraZeroTerm γ f₀ m L ℏ
  let u := freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx F γ g
  have hg_cont : ∀ N, Continuous (fun p : Vec2 × ℝ ↦ g p.2 N p.1) := fun N ↦
    continuous_freeVolterraZeroTerm hγ hf₀_cont m L ℏ N
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc (0 : ℝ) T))
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT.le⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hf₀_bd 0 0)
  set C₀' := Real.exp (M_γ * T) * C₀
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ N y, |g t N y| ≤ C₀' := fun t ht N y ↦ by
    dsimp only [g]
    rw [freeVolterraZeroTerm_def, abs_mul, abs_of_pos (dampingFactor_pos γ 0 t)]
    exact mul_le_mul (abs_dampingFactor_le_Icc_zero hT.le hMγ le_rfl ht.1 ht.2)
      (hf₀_bd N _) (abs_nonneg _) (Real.exp_pos _).le
  set K_op := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  rw [isFreeVolterraSolutionOn_iff]
  intro t ht M x
  have hsum_t := summable_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F hγ hF hMF hT.le
    (fun N ↦ (hg_cont N).continuousOn) hg_bd ht M x
  let G : ℕ → ℝ → ℝ := fun n t' ↦
    dampingFactor γ t' t *
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t')
        (freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t') M
        (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')
  have hpt : ∀ t' ∈ uIcc (0 : ℝ) t,
      dampingFactor γ t' t * discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
          (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') =
        ∑' n : ℕ, G n t' := by
    intro t' ht'
    have ht'_mem : t' ∈ Icc (0 : ℝ) T := uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht ht'
    set y := freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t'
    have hs_summable : ∀ q ∈ semiLocalStencil,
        Summable fun n : ℕ ↦ semiLocalStencilWeight B₁ ℏ e m ΔP Δx F (γ t') M y q *
          freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t' (M - q.1)
            (scaledShift Δx y q.2) := fun q _ ↦
      (summable_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F hγ hF hMF hT.le
        (fun N ↦ (hg_cont N).continuousOn) hg_bd ht'_mem _ _).mul_left _
    have hsum_op : discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M y =
        ∑' n : ℕ, discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t')
          (freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t') M y := by
      simp_rw [discreteSemiLocalOp_eq_kronecker_sum]
      calc ∑ q ∈ semiLocalStencil,
            semiLocalStencilWeight B₁ ℏ e m ΔP Δx F (γ t') M y q *
              ∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t' (M - q.1)
                (scaledShift Δx y q.2)
          = ∑ q ∈ semiLocalStencil,
              ∑' n : ℕ, semiLocalStencilWeight B₁ ℏ e m ΔP Δx F (γ t') M y q *
                freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t' (M - q.1)
                  (scaledShift Δx y q.2) :=
              Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left.symm
        _ = ∑' n : ℕ, ∑ q ∈ semiLocalStencil,
              semiLocalStencilWeight B₁ ℏ e m ΔP Δx F (γ t') M y q *
                freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t' (M - q.1)
                  (scaledShift Δx y q.2) := (Summable.tsum_finsetSum hs_summable).symm
    rw [hsum_op, ← tsum_mul_left]
  have hint_eq :
      (∫ t' in (0 : ℝ)..t,
        dampingFactor γ t' t *
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') M
            (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')) =
        ∫ t' in (0 : ℝ)..t, ∑' n : ℕ, G n t' := intervalIntegral.integral_congr hpt
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (volume.restrict (Ι 0 t)) := fun n ↦ by
    have hu_n : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦
        freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
      fun N ↦ (continuous_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F hγ hF hg_cont n N).continuousOn
    have hi := intervalIntegrable_freeVolterra_integrand B₁ ℏ e m L ΔP Δx F hγ hF hu_n
      le_rfl hT.le ht M x
    rw [uIoc_of_le ht.1]; exact hi.1.aestronglyMeasurable
  set bound : ℕ → ℝ := fun n ↦ (K_op * C₀') * ((K_op * T) ^ n / (n ! : ℝ))
  have hG_bd : ∀ n : ℕ, ∀ t' ∈ Ι (0 : ℝ) t, ‖G n t'‖ ≤ bound n := by
    intro n t' ht'
    have ht'_mem : t' ∈ Icc (0 : ℝ) T :=
      uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht (uIoc_subset_uIcc ht')
    have ht'_le_t : t' ≤ t := (uIcc_of_le ht.1 ▸ uIoc_subset_uIcc ht').2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dampingFactor_pos γ t' t)]
    have hdamp := abs_dampingFactor_le_Icc_zero hT.le hMγ ht'_mem.1 ht'_le_t ht.2
    have hop := abs_discreteSemiLocalOp_le B₁ ℏ e m ΔP Δx F hMF (hMγ t' ht'_mem)
      (fun N y ↦ abs_freeVolterraNeumannTerm_le B₁ ℏ e m L ΔP Δx F hγ hF hT.le hMF
        (fun τ hτ ↦ hMγ τ hτ) (fun N' ↦ (hg_cont N').continuousOn) hg_bd n ht'_mem N y)
      M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')
    have hBound0 : 0 ≤ discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ :=
      discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0
    have hKt' : 0 ≤ K_op * t' := mul_nonneg hKop0 ht'_mem.1
    calc dampingFactor γ t' t *
          |discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t')
            (freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ n g t') M _|
        ≤ Real.exp (M_γ * T) * (discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ *
            (C₀' * (K_op * t') ^ n / (n ! : ℝ))) :=
          mul_le_mul hdamp hop (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (M_γ * T) * (discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ *
            (C₀' * (K_op * T) ^ n / (n ! : ℝ))) := by gcongr; exact ht'_mem.2
      _ = bound n := by simp only [bound, K_op]; ring
  have hbound_sum : Summable bound := (Real.summable_pow_div_factorial (K_op * T)).mul_left _
  have hsum_int : (∫ t' in (0 : ℝ)..t, ∑' n : ℕ, G n t') =
      ∑' n : ℕ, ∫ t' in (0 : ℝ)..t, G n t' :=
    (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ bound n) hG_meas
      (fun n ↦ ae_of_all _ fun t' ht' ↦ hG_bd n t' ht')
      (ae_of_all _ fun _ _ ↦ hbound_sum) intervalIntegrable_const
      (ae_of_all _ fun s hs ↦
        (Summable.of_norm_bounded hbound_sum fun n ↦ hG_bd n s hs).hasSum)).tsum_eq.symm
  have htsum_split : u t M x = g t M x +
      ∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx F γ (n + 1) g t M x := by
    dsimp only [u]; rw [freeVolterraNeumannSolution_def]
    simpa [freeVolterraNeumannTerm_zero] using hsum_t.tsum_eq_zero_add
  dsimp only [u] at htsum_split
  rw [htsum_split, hint_eq, hsum_int]
  congr 1

private lemma discreteSemiLocalOp_sub (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ) (f₁ f₂ : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ (fun N y ↦ f₁ N y - f₂ N y) M x =
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ f₁ M x -
        discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ f₂ M x := by
  simp only [discreteSemiLocalOp_eq_kronecker_sum, mul_sub, Finset.sum_sub_distrib]

/-- **Uniqueness for Eq. (27) (`main.tex:1036-1040`):** any two bounded continuous
solutions `u, v` of `IsFreeVolterraSolutionOn` with the same initial state `f₀` on `[0, T]`
(`T > 0`) coincide everywhere on `[0, T] × Mode2 × Vec2`. -/
theorem eq_of_isFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F Cu Cv T : ℝ} (hT : 0 < T) (hMF : ∀ M x i, |F M x i| ≤ M_F)
    (f₀ : Mode2 → Vec2 → ℝ) {u v : ℝ → Mode2 → Vec2 → ℝ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hv_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ v p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |u t M x| ≤ Cu)
    (hv_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, |v t M x| ≤ Cv)
    (hu : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u)
    (hv : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    u t M x = v t M x := by
  rw [isFreeVolterraSolutionOn_iff] at hu hv
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc (0 : ℝ) T))
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT.le⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0 0)
  have hCu0 : 0 ≤ Cu := (abs_nonneg _).trans (hu_bd 0 ⟨le_rfl, hT.le⟩ 0 0)
  have hCv0 : 0 ≤ Cv := (abs_nonneg _).trans (hv_bd 0 ⟨le_rfl, hT.le⟩ 0 0)
  set C_diff : ℝ := Cu + Cv
  have hC0 : 0 ≤ C_diff := add_nonneg hCu0 hCv0
  set K_op : ℝ := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hiter : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, ∀ N y,
      |u s N y - v s N y| ≤ C_diff * (K_op * s) ^ n / (n ! : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs N y
      calc |u s N y - v s N y|
          ≤ |u s N y| + |v s N y| := abs_sub _ _
        _ ≤ Cu + Cv := add_le_add (hu_bd s hs N y) (hv_bd s hs N y)
        _ = C_diff * (K_op * s) ^ 0 / ((0 : ℕ) ! : ℝ) := by simp [C_diff]
    | succ n ih =>
      intro s hs N y
      have hint_u := intervalIntegrable_freeVolterra_integrand B₁ ℏ e m L ΔP Δx F hγ hF
        hu_cont le_rfl hT.le hs N y
      have hint_v := intervalIntegrable_freeVolterra_integrand B₁ ℏ e m L ΔP Δx F hγ hF
        hv_cont le_rfl hT.le hs N y
      have hsub_int : u s N y - v s N y =
          (∫ t' in (0 : ℝ)..s, dampingFactor γ t' s *
            discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (u t') N
              (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')) -
          (∫ t' in (0 : ℝ)..s, dampingFactor γ t' s *
            discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (v t') N
              (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')) := by
        rw [hu s hs N y, hv s hs N y]; ring
      have hdiff_eq : u s N y - v s N y =
          freeVolterraKernelOp B₁ ℏ e m L ΔP Δx F γ
            (fun t' N' y' ↦ u t' N' y' - v t' N' y') s N y := by
        rw [freeVolterraKernelOp_def, hsub_int, ← intervalIntegral.integral_sub hint_u hint_v]
        exact intervalIntegral.integral_congr fun t' _ ↦ by
          rw [← mul_sub, ← discreteSemiLocalOp_sub]
      rw [hdiff_eq]
      exact abs_freeVolterraKernelOp_le_Icc_zero B₁ ℏ e m L ΔP Δx F hT.le hMF
        (fun τ hτ ↦ hMγ τ hτ) hC0 n ih hs N y
  have htend : Tendsto (fun n : ℕ ↦ C_diff * ((K_op * t) ^ n / (n ! : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.summable_pow_div_factorial (K_op * t)).tendsto_atTop_zero.const_mul C_diff
  have hle0 : |u t M x - v t M x| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun n ↦ by
      simpa only [mul_div_assoc] using hiter n t ht M x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Complex-valued semi-local finite-difference bracket operator in Eq. (27) acting on
`f : Mode2 → Vec2 → ℂ` with real coefficients (`main.tex:1044`). -/
def discreteSemiLocalOpℂ (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ)
    (f : Mode2 → Vec2 → ℂ) (M : Mode2) (x : Vec2) : ℂ :=
  let fdX := (f (M + modeUnitX) x - f (M - modeUnitX) x) / ((2 * ΔP 0 : ℝ) : ℂ)
  let fdY (N : Mode2) (y : Vec2) :=
    (f (N + modeUnitY) y - f (N - modeUnitY) y) / ((2 * ΔP 1 : ℝ) : ℂ)
  let fdYY (y : Vec2) :=
    (f (M + modeUnitY) y - 2 * f M y + f (M - modeUnitY) y) / (((ΔP 1) ^ 2 : ℝ) : ℂ)
  let fd3a :=
    (fdYY (shiftVec2 x vecUnitX (Δx 0)) - fdYY (shiftVec2 x vecUnitX (-(Δx 0)))) /
      ((2 * Δx 0 : ℝ) : ℂ)
  let fd3b :=
    ((fdY (M + modeUnitX) (shiftVec2 x vecUnitY (Δx 1)) -
        fdY (M - modeUnitX) (shiftVec2 x vecUnitY (Δx 1))) -
      (fdY (M + modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))) -
        fdY (M - modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))))) /
      ((4 * ΔP 0 * Δx 1 : ℝ) : ℂ)
  ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) * (fd3a - fd3b) -
    (((F M x 0 : ℝ) : ℂ) * fdX + ((F M x 1 : ℝ) : ℂ) * fdY M x) +
    (γ₀ : ℂ) * f M x

theorem discreteSemiLocalOpℂ_def (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ₀ : ℝ) (f : Mode2 → Vec2 → ℂ) (M : Mode2) (x : Vec2) :
    discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F γ₀ f M x =
      let fdX := (f (M + modeUnitX) x - f (M - modeUnitX) x) / ((2 * ΔP 0 : ℝ) : ℂ)
      let fdY (N : Mode2) (y : Vec2) :=
        (f (N + modeUnitY) y - f (N - modeUnitY) y) / ((2 * ΔP 1 : ℝ) : ℂ)
      let fdYY (y : Vec2) :=
        (f (M + modeUnitY) y - 2 * f M y + f (M - modeUnitY) y) / (((ΔP 1) ^ 2 : ℝ) : ℂ)
      let fd3a :=
        (fdYY (shiftVec2 x vecUnitX (Δx 0)) - fdYY (shiftVec2 x vecUnitX (-(Δx 0)))) /
          ((2 * Δx 0 : ℝ) : ℂ)
      let fd3b :=
        ((fdY (M + modeUnitX) (shiftVec2 x vecUnitY (Δx 1)) -
            fdY (M - modeUnitX) (shiftVec2 x vecUnitY (Δx 1))) -
          (fdY (M + modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))) -
            fdY (M - modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))))) /
          ((4 * ΔP 0 * Δx 1 : ℝ) : ℂ)
      ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) * (fd3a - fd3b) -
        (((F M x 0 : ℝ) : ℂ) * fdX + ((F M x 1 : ℝ) : ℂ) * fdY M x) +
        (γ₀ : ℂ) * f M x := by
  rw [discreteSemiLocalOpℂ]

/-- Real part commutes with `discreteSemiLocalOpℂ`. -/
theorem re_discreteSemiLocalOpℂ (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ₀ : ℝ) (f : Mode2 → Vec2 → ℂ) (M : Mode2) (x : Vec2) :
    (discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F γ₀ f M x).re =
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ (fun N y ↦ (f N y).re) M x := by
  rw [discreteSemiLocalOpℂ_def, discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def,
    fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def, fdMomentumY_def,
    fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

/-- Imaginary part commutes with `discreteSemiLocalOpℂ`. -/
theorem im_discreteSemiLocalOpℂ (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ₀ : ℝ) (f : Mode2 → Vec2 → ℂ) (M : Mode2) (x : Vec2) :
    (discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F γ₀ f M x).im =
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ (fun N y ↦ (f N y).im) M x := by
  rw [discreteSemiLocalOpℂ_def, discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def,
    fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def, fdMomentumY_def,
    fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
  simp only [Complex.add_im, Complex.sub_im, Complex.div_ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]

/-- Complex-valued Volterra integral equation Eq. (27) on `[0, T]`. -/
def IsComplexFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℂ) (T : ℝ)
    (f : ℝ → Mode2 → Vec2 → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
    f t M x =
      (dampingFactor γ 0 t : ℂ) *
          f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
        ∫ t' in (0 : ℝ)..t,
          (dampingFactor γ t' t : ℂ) *
            discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ t') (f t') M
              (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')

theorem isComplexFreeVolterraSolutionOn_iff (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℂ) (T : ℝ)
    (f : ℝ → Mode2 → Vec2 → ℂ) :
    IsComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T f ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
        f t M x =
          (dampingFactor γ 0 t : ℂ) *
              f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
            ∫ t' in (0 : ℝ)..t,
              (dampingFactor γ t' t : ℂ) *
                discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ t') (f t') M
                  (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') :=
  Iff.rfl

/-- **Real-valuedness of Eq. (27) (`main.tex:1044`):** if the initial condition `f₀` is
real-valued, then any bounded continuous complex solution `u` of `IsComplexFreeVolterraSolutionOn`
on `[0, T]` has vanishing imaginary part everywhere on `[0, T]`. -/
theorem im_eq_zero_of_isComplexFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ) (hF : ∀ M, Continuous (F M))
    {M_F C T : ℝ} (hT : 0 < T) (hMF : ∀ M x i, |F M x i| ≤ M_F)
    {f₀ : Mode2 → Vec2 → ℂ} (hf₀_im : ∀ M x, (f₀ M x).im = 0)
    {u : ℝ → Mode2 → Vec2 → ℂ}
    (hu_cont : ∀ M, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 M p.1) (Set.univ ×ˢ Icc 0 T))
    (hu_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ M x, ‖u t M x‖ ≤ C)
    (hu : IsComplexFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (M : Mode2) (x : Vec2) :
    (u t M x).im = 0 := by
  let uRe : ℝ → Mode2 → Vec2 → ℝ := fun s N y ↦ (u s N y).re
  let uIm : ℝ → Mode2 → Vec2 → ℝ := fun s N y ↦ (u s N y).im
  have huRe_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ uRe p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ Complex.continuous_re.comp_continuousOn (hu_cont N)
  have huIm_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ uIm p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ Complex.continuous_im.comp_continuousOn (hu_cont N)
  have huIm_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |uIm s N y| ≤ C := fun s hs N y ↦
    (Complex.abs_im_le_norm (u s N y)).trans (hu_bd s hs N y)
  have huIm_sol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ (fun _ _ ↦ 0) T uIm := by
    rw [isFreeVolterraSolutionOn_iff]
    intro s hs N y
    have hopRe := continuousOn_discreteSemiLocalOp_uncurry_set B₁ ℏ e m ΔP Δx F hγ hF huRe_cont N
    have hopIm := continuousOn_discreteSemiLocalOp_uncurry_set B₁ ℏ e m ΔP Δx F hγ hF huIm_cont N
    have hopℂ_eq :
        (fun p : Vec2 × ℝ ↦ discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ p.2) (u p.2) N p.1) =
        fun p ↦ (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (uRe p.2) N p.1 : ℂ) +
          Complex.I *
            (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (uIm p.2) N p.1 : ℂ) := by
      funext p; apply Complex.ext
      · rw [re_discreteSemiLocalOpℂ]; simp [uRe]
      · rw [im_discreteSemiLocalOpℂ]; simp [uIm]
    have hopℂ : ContinuousOn
        (fun p : Vec2 × ℝ ↦ discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ p.2) (u p.2) N p.1)
        (Set.univ ×ˢ Icc 0 T) := by
      rw [hopℂ_eq]
      exact (Complex.continuous_ofReal.comp_continuousOn hopRe).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hopIm))
    have htraj_eq :
        (fun t' : ℝ ↦ freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t') =
        fun t' i ↦ y i - (s - t') * (discreteMomentum2D ℏ L N i / m) := by
      ext t' i; simp
    have htraj : Continuous (fun t' : ℝ ↦
        (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t', t')) := by
      have h1 : Continuous (fun t' : ℝ ↦ freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t') :=
        by rw [htraj_eq]
           exact continuous_pi fun i ↦
             continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
      exact h1.prodMk continuous_id
    have hdampℂ : Continuous (fun t' : ℝ ↦ (dampingFactor γ t' s : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_dampingFactor_prod hγ).comp (continuous_id.prodMk continuous_const))
    have hintℂ : IntervalIntegrable (fun t' : ℝ ↦ (dampingFactor γ t' s : ℂ) *
        discreteSemiLocalOpℂ B₁ ℏ e m ΔP Δx F (γ t') (u t') N
          (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t')) volume 0 s :=
      (hdampℂ.continuousOn.mul (hopℂ.comp htraj.continuousOn fun t' ht' ↦
        ⟨Set.mem_univ _, uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs ht'⟩)).intervalIntegrable
    have him := congrArg Complex.im (hu s hs N y)
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hintℂ
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul] at hcomm
    dsimp only [uIm]
    rw [him, Complex.add_im, Complex.im_ofReal_mul, hf₀_im, mul_zero, zero_add, ← hcomm]
    simp only [zero_add]
    exact intervalIntegral.integral_congr fun t' _ ↦ by rw [im_discreteSemiLocalOpℂ]
  have hzero_sol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ (fun _ _ ↦ 0) T
      (fun _ _ _ ↦ (0 : ℝ)) := by
    rw [isFreeVolterraSolutionOn_iff]
    intro s _ N y
    have hop0' : ∀ t', discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (fun _ _ ↦ (0 : ℝ)) N
        (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s t') = 0 := fun t' ↦ by
      simp [discreteSemiLocalOp_eq_kronecker_sum]
    simp [hop0']
  exact eq_of_isFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F hγ hF hT hMF (fun _ _ ↦ 0)
    huIm_cont (fun _ ↦ continuousOn_const) huIm_bd (Cv := 0) (fun _ _ _ _ ↦ by simp)
    huIm_sol hzero_sol ht M x

end FreeVolterraNeumann

/-! ### 2. Canonical `PaperLib.Analysis.IntegralEquation.Volterra` Resolvent Bridge -/

section ResolventBridge

private def semiLocalMomentumFun (ΔP : Vec2) (F : Mode2 → Vec2) (γ₀ : ℝ)
    (u : Mode2 →ᵇ ℝ) (M : Mode2) : ℝ :=
  γ₀ * u M -
    F M 0 * ((u (M + modeUnitX) - u (M - modeUnitX)) / (2 * ΔP 0)) -
    F M 1 * ((u (M + modeUnitY) - u (M - modeUnitY)) / (2 * ΔP 1))

private lemma abs_semiLocalMomentumFun_le (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ₀ : ℝ) (u : Mode2 →ᵇ ℝ) (M : Mode2) :
    |semiLocalMomentumFun ΔP F γ₀ u M| ≤ (|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖ := by
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0)
  have hdiff (e : Mode2) (j : Fin 2) :
      |(u (M + e) - u (M - e)) / (2 * ΔP j)| ≤ ‖u‖ / |ΔP j| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |u (M + e) - u (M - e)| / (2 * |ΔP j|)
        ≤ (|u (M + e)| + |u (M - e)|) / (2 * |ΔP j|) :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ (‖u‖ + ‖u‖) / (2 * |ΔP j|) := by
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
          · exact BoundedContinuousFunction.norm_coe_le_norm u (M + e)
          · exact BoundedContinuousFunction.norm_coe_le_norm u (M - e)
      _ = ‖u‖ / |ΔP j| := by
          rw [← two_mul, mul_div_mul_left _ _ two_ne_zero]
  have h0 : |γ₀ * u M| ≤ |γ₀| * ‖u‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm u M) (abs_nonneg _)
  have h1 : |F M 0 * ((u (M + modeUnitX) - u (M - modeUnitX)) / (2 * ΔP 0))| ≤
      M_F / |ΔP 0| * ‖u‖ := by
    rw [abs_mul]
    exact (mul_le_mul (hMF M 0) (hdiff modeUnitX 0) (abs_nonneg _) hMF0).trans_eq (by ring)
  have h2 : |F M 1 * ((u (M + modeUnitY) - u (M - modeUnitY)) / (2 * ΔP 1))| ≤
      M_F / |ΔP 1| * ‖u‖ := by
    rw [abs_mul]
    exact (mul_le_mul (hMF M 1) (hdiff modeUnitY 1) (abs_nonneg _) hMF0).trans_eq (by ring)
  calc |semiLocalMomentumFun ΔP F γ₀ u M|
      ≤ |γ₀ * u M - F M 0 * ((u (M + modeUnitX) - u (M - modeUnitX)) / (2 * ΔP 0))| +
          |F M 1 * ((u (M + modeUnitY) - u (M - modeUnitY)) / (2 * ΔP 1))| := abs_sub _ _
    _ ≤ (|γ₀ * u M| + |F M 0 * ((u (M + modeUnitX) - u (M - modeUnitX)) / (2 * ΔP 0))|) +
          |F M 1 * ((u (M + modeUnitY) - u (M - modeUnitY)) / (2 * ΔP 1))| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|γ₀| * ‖u‖ + M_F / |ΔP 0| * ‖u‖) + M_F / |ΔP 1| * ‖u‖ :=
        add_le_add (add_le_add h0 h1) h2
    _ = (|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖ := by ring

/-- Bounded linear semi-local momentum finite-difference operator on `Mode2 →ᵇ ℝ` for spatially
uniform force `F : Mode2 → Vec2`. -/
def semiLocalMomentumOp (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ₀ : ℝ) : (Mode2 →ᵇ ℝ) →L[ℝ] (Mode2 →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.mkOfDiscrete
        (semiLocalMomentumFun ΔP F γ₀ u)
        (2 * ((|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖))
        (fun M₁ M₂ ↦ by
          rw [Real.dist_eq]
          calc |semiLocalMomentumFun ΔP F γ₀ u M₁ - semiLocalMomentumFun ΔP F γ₀ u M₂|
              ≤ |semiLocalMomentumFun ΔP F γ₀ u M₁| + |semiLocalMomentumFun ΔP F γ₀ u M₂| :=
                abs_sub _ _
            _ ≤ (|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖ +
                  (|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖ :=
                add_le_add (abs_semiLocalMomentumFun_le ΔP F hMF γ₀ u M₁)
                  (abs_semiLocalMomentumFun_le ΔP F hMF γ₀ u M₂)
            _ = 2 * ((|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|) * ‖u‖) := by ring)
      map_add' := fun u v ↦ by
        ext M
        simp only [BoundedContinuousFunction.mkOfDiscrete_apply, add_apply, semiLocalMomentumFun]
        ring
      map_smul' := fun c u ↦ by
        ext M
        simp only [BoundedContinuousFunction.mkOfDiscrete_apply, smul_apply, smul_eq_mul,
          RingHom.id_apply, semiLocalMomentumFun]
        ring }
    (|γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1|)
    (fun u ↦ by
      have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0)
      have hC0 : 0 ≤ |γ₀| + M_F / |ΔP 0| + M_F / |ΔP 1| := by positivity
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))).mpr fun M ↦ ?_
      simpa [BoundedContinuousFunction.mkOfDiscrete_apply, Real.norm_eq_abs] using
        abs_semiLocalMomentumFun_le ΔP F hMF γ₀ u M)

@[simp] theorem semiLocalMomentumOp_apply (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ₀ : ℝ) (u : Mode2 →ᵇ ℝ) (M : Mode2) :
    semiLocalMomentumOp ΔP F hMF γ₀ u M =
      γ₀ * u M -
        F M 0 * ((u (M + modeUnitX) - u (M - modeUnitX)) / (2 * ΔP 0)) -
        F M 1 * ((u (M + modeUnitY) - u (M - modeUnitY)) / (2 * ΔP 1)) := by
  rw [semiLocalMomentumOp, LinearMap.mkContinuous_apply]; rfl

/-- Canonical `PaperLib.Analysis.IntegralEquation.Volterra` operator kernel on `Mode2 →ᵇ ℝ`
for spatially uniform data and force: `K(t, s) = exp(-∫_s^t γ) • semiLocalMomentumOp`. -/
def semiLocalVolterraKernel (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ : ℝ → ℝ) (t s : ℝ) :
    (Mode2 →ᵇ ℝ) →L[ℝ] (Mode2 →ᵇ ℝ) :=
  dampingFactor γ s t • semiLocalMomentumOp ΔP F hMF (γ s)

theorem semiLocalVolterraKernel_def (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ : ℝ → ℝ) (t s : ℝ) :
    semiLocalVolterraKernel ΔP F hMF γ t s =
      dampingFactor γ s t • semiLocalMomentumOp ΔP F hMF (γ s) := by
  rw [semiLocalVolterraKernel]

@[simp] theorem semiLocalVolterraKernel_apply (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) (γ : ℝ → ℝ) (t s : ℝ) (u : Mode2 →ᵇ ℝ) (M : Mode2) :
    semiLocalVolterraKernel ΔP F hMF γ t s u M =
      dampingFactor γ s t * semiLocalMomentumOp ΔP F hMF (γ s) u M := by
  rw [semiLocalVolterraKernel_def]; rfl

/-- Joint operator-norm continuity of `semiLocalVolterraKernel` on `[0, T] × [0, T]`. -/
theorem continuousOn_semiLocalVolterraKernel (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) {γ : ℝ → ℝ} (hγ : Continuous γ) (T : ℝ) :
    ContinuousOn (semiLocalVolterraKernel ΔP F hMF γ).uncurry (Icc 0 T ×ˢ Icc 0 T) := by
  have heq : (semiLocalVolterraKernel ΔP F hMF γ).uncurry =
      fun p : ℝ × ℝ ↦
        (dampingFactor γ p.2 p.1 * γ p.2) • ContinuousLinearMap.id ℝ (Mode2 →ᵇ ℝ) +
          dampingFactor γ p.2 p.1 • semiLocalMomentumOp ΔP F hMF 0 := by
    ext ⟨t, s⟩ u M
    simp only [Function.uncurry_apply_pair, semiLocalVolterraKernel_apply,
      semiLocalMomentumOp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, zero_mul, zero_sub]
    ring
  rw [heq]
  have hdamp : Continuous (fun p : ℝ × ℝ ↦ dampingFactor γ p.2 p.1) :=
    (continuous_dampingFactor_prod hγ).comp continuous_swap
  exact (((hdamp.mul (hγ.comp continuous_snd)).smul continuous_const).add
    (hdamp.smul continuous_const)).continuousOn

/-- **Canonical `PaperLib.Analysis.IntegralEquation.Volterra` resolvent bridge
(`main.tex:1036-1040`, `[Dimov2007]`):** for spatially uniform bounded initial data `f₀_bd` and
bounded force `F`, the Volterra Neumann series on `Mode2 →ᵇ ℝ` solves
`IsVolterraSecondKindSolutionOn` on `[0, T]` and admits the exact resolvent-kernel formula. -/
theorem volterra_resolvent_bridge (ΔP : Vec2) (F : Mode2 → Vec2) {M_F : ℝ}
    (hMF : ∀ M i, |F M i| ≤ M_F) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (f₀_bd : Mode2 →ᵇ ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let K := semiLocalVolterraKernel ΔP F hMF γ
    let g_bd : ℝ → (Mode2 →ᵇ ℝ) := fun t ↦ dampingFactor γ 0 t • f₀_bd
    IsVolterraSecondKindSolutionOn K 0 T g_bd (volterraNeumannSolution K 0 g_bd) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        volterraNeumannSolution K 0 g_bd t =
          g_bd t + ∫ s in (0 : ℝ)..t, volterraResolventKernel K t s (g_bd s) := by
  intro K g_bd
  have hK := continuousOn_semiLocalVolterraKernel ΔP F hMF hγ T
  have hg : ContinuousOn g_bd (Icc 0 T) :=
    (((continuous_dampingFactor_prod hγ).comp
      (continuous_const.prodMk continuous_id)).smul continuous_const).continuousOn
  exact ⟨isVolterraSecondKindSolutionOn_volterraNeumannSolution hT hK hg,
    fun _ ht ↦ volterraNeumannSolution_eq_add_integral_volterraResolventKernel hT hK hg ht⟩

/-- Pointwise agreement between the abstract Banach-space `volterraNeumannSolution` on
`Mode2 →ᵇ ℝ` and the direct phase-space Neumann solution `freeVolterraNeumannSolution` for
spatially uniform initial data `f₀_bd` and spatially uniform force `F`. -/
theorem volterraNeumannSolution_eq_isFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2) {M_F : ℝ} (hMF : ∀ M i, |F M i| ≤ M_F) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (f₀_bd : Mode2 →ᵇ ℝ) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (M : Mode2) (x : Vec2) :
    volterraNeumannSolution (semiLocalVolterraKernel ΔP F hMF γ) 0
        (fun s ↦ dampingFactor γ 0 s • f₀_bd) t M =
      freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N) γ
        (freeVolterraZeroTerm γ (fun N _ ↦ f₀_bd N) m L ℏ) t M x := by
  set K := semiLocalVolterraKernel ΔP F hMF γ
  let g_bd : ℝ → (Mode2 →ᵇ ℝ) := fun s ↦ dampingFactor γ 0 s • f₀_bd
  set u_bd := volterraNeumannSolution K 0 g_bd
  let u : ℝ → Mode2 → Vec2 → ℝ := fun s N _ ↦ u_bd s N
  let f₀ : Mode2 → Vec2 → ℝ := fun N _ ↦ f₀_bd N
  let g := freeVolterraZeroTerm γ f₀ m L ℏ
  let v := freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N) γ g
  have hsol_bd := (volterra_resolvent_bridge ΔP F hMF hγ f₀_bd hT.le).1
  have hu_bd_cont : ContinuousOn u_bd (Icc 0 T) := hsol_bd.1
  have hu_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ u p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ (BoundedContinuousFunction.evalCLM ℝ N).continuous.comp_continuousOn
      (hu_bd_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_bd_cont
  have hu_bd_pt : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |u s N y| ≤ Cu := fun s hs N _ ↦
    (BoundedContinuousFunction.norm_coe_le_norm (u_bd s) N).trans (hCu s hs)
  have hK_cont := continuousOn_semiLocalVolterraKernel ΔP F hMF hγ T
  have hu_sol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N) γ f₀ T u := by
    rw [isFreeVolterraSolutionOn_iff]
    intro s hs N y
    have heq_bd : u_bd s = g_bd s + volterraOp K 0 u_bd s := by
      have h2 := hsol_bd.2 s hs
      change u_bd s - volterraOp K 0 u_bd s = g_bd s at h2
      rw [← h2]; abel
    have heval := congrArg (fun w : Mode2 →ᵇ ℝ ↦ w N) heq_bd
    have hKs_cont : ContinuousOn (fun τ ↦ K s τ (u_bd τ)) (Icc 0 T) :=
      (hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hs, hτ⟩).clm_apply
        hu_bd_cont
    have hint_K : IntervalIntegrable (fun τ ↦ K s τ (u_bd τ)) volume 0 s :=
      (hKs_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs)).intervalIntegrable
    have hcomm := (BoundedContinuousFunction.evalCLM ℝ N).intervalIntegral_comp_comm hint_K
    simp only [BoundedContinuousFunction.evalCLM_apply] at hcomm
    have hop_unif : ∀ τ : ℝ, K s τ (u_bd τ) N =
        dampingFactor γ τ s * discreteSemiLocalOp B₁ ℏ e m ΔP Δx (fun N' _ ↦ F N') (γ τ) (u τ) N
          (freeTrajectoryPos m (discreteMomentum2D ℏ L N) y s τ) := fun τ ↦ by
      rw [semiLocalVolterraKernel_apply, semiLocalMomentumOp_apply, discreteSemiLocalOp_def,
        fdThirdPyyX_def, fdThirdPxPyY_def, fdMomentumYY_def, fdMomentumYY_def, fdMomentumX_def,
        fdMomentumY_def, fdMomentumY_def, fdMomentumY_def, fdMomentumY_def, fdMomentumY_def]
      dsimp only [u]; ring
    dsimp only [u, f₀, g_bd] at heval ⊢
    rw [heval, add_apply, smul_apply, smul_eq_mul, volterraOp_apply, ← hcomm]
    exact congrArg (_ + ·) (intervalIntegral.integral_congr fun τ _ ↦ hop_unif τ)
  have hMF' : ∀ (N : Mode2) (_y : Vec2) (i : Fin 2), |F N i| ≤ M_F := fun N _ i ↦ hMF N i
  have hf₀_cont : ∀ N, Continuous (f₀ N) := fun _ ↦ continuous_const
  have hf₀_bd : ∀ N y, |f₀ N y| ≤ ‖f₀_bd‖ := fun N _ ↦
    BoundedContinuousFunction.norm_coe_le_norm f₀_bd N
  have hv_sol : IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N) γ f₀ T v :=
    isFreeVolterraSolutionOn_freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N)
      hγ (fun _ ↦ continuous_const) hMF' hf₀_cont hf₀_bd hT
  have hv_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ v p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ (continuous_freeVolterraNeumannSolution B₁ ℏ e m L ΔP Δx (fun N' _ ↦ F N')
      hγ (fun _ ↦ continuous_const) hMF' hf₀_cont hf₀_bd N).continuousOn
  obtain ⟨M_γ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn (s := Icc (0 : ℝ) T))
  have hMγ0 : 0 ≤ M_γ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT.le⟩)
  have hMF0 : 0 ≤ M_F := (abs_nonneg _).trans (hMF 0 0)
  set C₀' : ℝ := Real.exp (M_γ * T) * ‖f₀_bd‖
  set K_op : ℝ := Real.exp (M_γ * T) * discreteSemiLocalOpBound B₁ ℏ e m ΔP Δx M_F M_γ
  have hKop0 : 0 ≤ K_op := mul_nonneg (Real.exp_pos _).le
    (discreteSemiLocalOpBound_nonneg B₁ ℏ e m ΔP Δx hMF0 hMγ0)
  have hg_cont : ∀ N, ContinuousOn (fun p : Vec2 × ℝ ↦ g p.2 N p.1) (Set.univ ×ˢ Icc 0 T) :=
    fun N ↦ (continuous_freeVolterraZeroTerm hγ hf₀_cont m L ℏ N).continuousOn
  have hg_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |g s N y| ≤ C₀' := fun s hs N y ↦ by
    dsimp only [g]
    rw [freeVolterraZeroTerm_def, abs_mul, abs_of_pos (dampingFactor_pos γ 0 s)]
    exact mul_le_mul (abs_dampingFactor_le_Icc_zero hT.le hMγ le_rfl hs.1 hs.2)
      (hf₀_bd N y) (abs_nonneg _) (Real.exp_pos _).le
  have hv_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ N y, |v s N y| ≤ C₀' * Real.exp (K_op * T) := by
    intro s hs N y
    have hsum_s := summable_freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx (fun N' _ ↦ F N')
      hγ (fun _ ↦ continuous_const) hMF' hT.le hg_cont hg_bd hs N y
    have hmaj := (Real.summable_pow_div_factorial (K_op * T)).mul_left C₀'
    dsimp only [v]
    rw [freeVolterraNeumannSolution_def, ← Real.norm_eq_abs]
    calc ‖∑' n : ℕ, freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx (fun N' _ ↦ F N') γ n g s N y‖
        ≤ ∑' n : ℕ, ‖freeVolterraNeumannTerm B₁ ℏ e m L ΔP Δx (fun N' _ ↦ F N') γ n g s N y‖ :=
          norm_tsum_le_tsum_norm hsum_s.norm
      _ ≤ ∑' n : ℕ, C₀' * ((K_op * T) ^ n / (n ! : ℝ)) := by
          refine hsum_s.norm.tsum_le_tsum (fun n ↦ ?_) hmaj
          rw [Real.norm_eq_abs, ← mul_div_assoc]
          refine (abs_freeVolterraNeumannTerm_le B₁ ℏ e m L ΔP Δx (fun N' _ ↦ F N') hγ
            (fun _ ↦ continuous_const) hT.le hMF' (fun τ hτ ↦ hMγ τ hτ) hg_cont hg_bd n hs
            N y).trans ?_
          have hKs : 0 ≤ K_op * s := mul_nonneg hKop0 hs.1
          gcongr; exact hs.2
      _ = C₀' * Real.exp (K_op * T) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  change u t M x = v t M x
  exact eq_of_isFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx (fun N _ ↦ F N) hγ
    (fun _ ↦ continuous_const) hT hMF' f₀ hu_cont hv_cont hu_bd_pt hv_bd hu_sol hv_sol ht M x

end ResolventBridge

/-! ### 3. Scattering Probability Density and Expectation Reformulation -/

section ScatteringDensity

/-- Scattering-event probability density `γ(t') exp(-∫_{t'}^t γ(τ) dτ)` (`main.tex:1045-1056`). -/
def scatteringDensity (γ : ℝ → ℝ) (t' t : ℝ) : ℝ :=
  γ t' * dampingFactor γ t' t

theorem scatteringDensity_def (γ : ℝ → ℝ) (t' t : ℝ) :
    scatteringDensity γ t' t = γ t' * dampingFactor γ t' t := by
  rw [scatteringDensity]

/-- Nonnegativity of `scatteringDensity` whenever the out-scattering rate `γ` is nonnegative. -/
theorem scatteringDensity_nonneg {γ : ℝ → ℝ} {t' : ℝ} (hγ : 0 ≤ γ t') (t : ℝ) :
    0 ≤ scatteringDensity γ t' t := by
  rw [scatteringDensity_def]
  exact mul_nonneg hγ (dampingFactor_pos γ t' t).le

/-- Exact normalization integral (`main.tex:1046-1047`):
`∫_{0}^{t} γ(t') exp(-∫_{t'}^t γ) dt' = 1 - exp(-∫_{0}^{t} γ)`. -/
theorem integral_scatteringDensity_eq_one_sub_dampingFactor {γ : ℝ → ℝ} (hγ : Continuous γ)
    (t : ℝ) :
    ∫ t' in (0 : ℝ)..t, scatteringDensity γ t' t = 1 - dampingFactor γ 0 t := by
  have hd : ∀ t' ∈ [[(0 : ℝ), t]],
      HasDerivAt (fun s ↦ dampingFactor γ s t) (scatteringDensity γ t' t) t' := fun t' _ ↦ by
    rw [scatteringDensity_def]
    exact hasDerivAt_dampingFactor hγ t' t
  have hint : IntervalIntegrable (fun t' ↦ scatteringDensity γ t' t) volume 0 t := by
    have hcont : Continuous (fun t' ↦ scatteringDensity γ t' t) := by
      have heq : (fun t' ↦ scatteringDensity γ t' t) = fun t' ↦ γ t' * dampingFactor γ t' t :=
        funext fun t' ↦ scatteringDensity_def γ t' t
      rw [heq]
      exact hγ.mul ((continuous_dampingFactor_prod hγ).comp (continuous_id.prodMk continuous_const))
    exact hcont.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, dampingFactor_self]

/-- As `∫_0^t γ → ∞`, the total scattering probability `∫_0^t scatteringDensity γ t' t dt'`
converges to `1`. -/
theorem tendsto_integral_scatteringDensity_one {γ : ℝ → ℝ} (hγ : Continuous γ)
    (htop : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, γ τ) atTop atTop) :
    Tendsto (fun t ↦ ∫ t' in (0 : ℝ)..t, scatteringDensity γ t' t) atTop (𝓝 1) := by
  have heq : (fun t ↦ ∫ t' in (0 : ℝ)..t, scatteringDensity γ t' t) =
      fun t ↦ 1 - Real.exp (-∫ τ in (0 : ℝ)..t, γ τ) := by
    ext t
    rw [integral_scatteringDensity_eq_one_sub_dampingFactor hγ t, dampingFactor_def]
  rw [heq]
  have hexp : Tendsto (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, γ τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp htop)
  simpa using tendsto_const_nhds.sub hexp

/-- For a constant positive out-scattering rate `γ ≡ c > 0`, the total scattering probability
converges to `1` as `t → ∞`. -/
theorem tendsto_integral_scatteringDensity_one_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ ∫ t' in (0 : ℝ)..t, scatteringDensity (fun _ ↦ c) t' t) atTop (𝓝 1) := by
  refine tendsto_integral_scatteringDensity_one continuous_const ?_
  have heq : (fun t : ℝ ↦ ∫ _τ in (0 : ℝ)..t, c) = fun t ↦ c * t := by
    ext t; simp [mul_comm]
  rw [heq]
  exact Filter.Tendsto.const_mul_atTop hc tendsto_id

/-- **Expectation factorization (`main.tex:1045-1048`):** whenever `γ ≠ 0` on `[[0, t]]`, the
integral kernel in Eq. (27) factors as the scattering density `scatteringDensity γ t' t`
times the normalized after-scattering state `discreteSemiLocalOp / γ(t')`. -/
theorem volterra_scattering_expectation_form (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} {t : ℝ} (hγ_ne : ∀ τ ∈ [[(0 : ℝ), t]], γ τ ≠ 0)
    (f : ℝ → Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    ∫ t' in (0 : ℝ)..t,
        dampingFactor γ t' t *
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
            (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') =
      ∫ t' in (0 : ℝ)..t,
        scatteringDensity γ t' t *
          (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
              (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') /
            γ t') := by
  refine intervalIntegral.integral_congr fun t' ht' ↦ ?_
  rw [scatteringDensity_def, mul_comm (γ t') _, mul_assoc, mul_div_cancel₀ _ (hγ_ne t' ht')]

/-- **Probabilistic expectation reformulation of Eq. (27) (`main.tex:1045-1048`):** when
`γ` is nowhere zero on `[0, T]`, `IsFreeVolterraSolutionOn` holds iff `f` satisfies the
scattering-density expectation form on `[0, T]`. -/
theorem isFreeVolterraSolutionOn_iff_scattering_expectation (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (f₀ : Mode2 → Vec2 → ℝ) {T : ℝ}
    (hγ_ne : ∀ τ ∈ Icc (0 : ℝ) T, γ τ ≠ 0) (f : ℝ → Mode2 → Vec2 → ℝ) :
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T f ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
        f t M x =
          dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
            ∫ t' in (0 : ℝ)..t,
              scatteringDensity γ t' t *
                (discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
                    (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') /
                  γ t') := by
  rw [isFreeVolterraSolutionOn_iff]
  refine forall₄_congr fun t ht M x ↦ ?_
  have hsub : ∀ τ ∈ [[(0 : ℝ), t]], γ τ ≠ 0 := fun τ hτ ↦
    hγ_ne τ (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht hτ)
  rw [volterra_scattering_expectation_form B₁ ℏ e m L ΔP Δx F hsub f M x]

end ScatteringDensity

end Papers.arxiv_2208_09208
