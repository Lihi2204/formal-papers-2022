module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2207_02954.ElementCorrection
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Approximate Lax–Wendroff Procedure and Finite-Difference Stencils

Jacobian-free approximate Lax–Wendroff (ALW) nodal time-average procedures for degrees
`N = 1, 2, 3, 4`, exact linear-flux operator reductions, centered finite-difference stencils with
polynomial exactness and Taylor truncation error bounds, and Taylor accuracy theorems for the
ALW time-average flux approximations.

## Main declarations

* `Papers.«arxiv-2207.02954».fd1Order2`–`fd4Order2`: centered finite-difference
  stencils with polynomial exactness (`fd1Order2_eval_poly`–`fd4Order2_eval_poly`) and Taylor
  truncation error bounds (`abs_fd1Order2_sub_deriv_le`–`abs_fd4Order2_sub_iteratedDeriv_le`).
* `Papers.«arxiv-2207.02954».alwStepU`: single PDE step
  $-(\Delta t / \Delta x) D f^{(m-1)}$.
* `Papers.«arxiv-2207.02954».alwN1SolDerivs`–`alwN4SolDerivs`,
  `alwN1FluxDerivs`–`alwN4FluxDerivs`, `alwN1TimeAvgSol`–`alwN4TimeAvgSol`,
  `alwN1TimeAvgFlux`–`alwN4TimeAvgFlux`: nodal ALW sequences and time-averages for `N = 1..4`.
* `Papers.«arxiv-2207.02954».alwN1TimeAvgSol_linear`–`alwN4TimeAvgSol_linear`,
  `alwN1TimeAvgFlux_linear`–`alwN4TimeAvgFlux_linear`: exact truncated exponential operator
  identity for linear flux `f(u) = a * u`.
* `Papers.«arxiv-2207.02954».alwTimeTaylorPoly`,
  `alwN1TimeAvgFlux_eq_fd`–`alwN4TimeAvgFlux_eq_fd`,
  `alwN1TimeAvgFlux_taylor_accuracy`–`alwN4TimeAvgFlux_taylor_accuracy`: finite-difference
  bridges and `O(dt^{N+1})` Taylor accuracy theorems.
* `Papers.«arxiv-2207.02954».alw_gl1_linear_witness`: non-vacuity check on `2`-point
  Gauss–Legendre nodes (`N = 1`) for linear advection.

## Source correspondence

* `paper.tex` (`\label{sec:alw}`, `\label{eq:tavgsol}`):
  `alwStepU`, `alwN1SolDerivs`–`alwN4SolDerivs`, `alwN1FluxDerivs`–`alwN4FluxDerivs`,
  `alwN1TimeAvgSol`–`alwN4TimeAvgSol`, `alwN1TimeAvgFlux`–`alwN4TimeAvgFlux`,
  `alwN1TimeAvgSol_linear`–`alwN4TimeAvgSol_linear`, `fd1Order2`–`fd4Order2`, and Taylor accuracy
  theorems.
-/

@[expose] public section

open scoped Matrix Nat Polynomial ContDiff

namespace Papers.arxiv_2207_02954

/-! ### 1. Finite-Difference Stencils -/

section FiniteDifferenceDefs

/-- Second-order centered finite-difference first derivative: $(g(t + h) - g(t - h)) / (2 h)$. -/
noncomputable def fd1Order2 (g : ℝ → ℝ) (t h : ℝ) : ℝ := (g (t + h) - g (t - h)) / (2 * h)
theorem fd1Order2_def (g : ℝ → ℝ) (t h : ℝ) :
    fd1Order2 g t h = (g (t + h) - g (t - h)) / (2 * h) := rfl
@[grind =] theorem fd1Order2_apply (g : ℝ → ℝ) (t h : ℝ) :
    fd1Order2 g t h = (g (t + h) - g (t - h)) / (2 * h) := rfl

/-- Fourth-order centered finite-difference first derivative:
$(-g(t + 2h) + 8 g(t + h) - 8 g(t - h) + g(t - 2h)) / (12 h)$. -/
noncomputable def fd1Order4 (g : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (-g (t + 2 * h) + 8 * g (t + h) - 8 * g (t - h) + g (t - 2 * h)) / (12 * h)
theorem fd1Order4_def (g : ℝ → ℝ) (t h : ℝ) : fd1Order4 g t h =
    (-g (t + 2 * h) + 8 * g (t + h) - 8 * g (t - h) + g (t - 2 * h)) / (12 * h) := rfl
@[grind =] theorem fd1Order4_apply (g : ℝ → ℝ) (t h : ℝ) : fd1Order4 g t h =
    (-g (t + 2 * h) + 8 * g (t + h) - 8 * g (t - h) + g (t - 2 * h)) / (12 * h) := rfl

/-- Second-order centered finite-difference second derivative:
$(g(t + h) - 2 g(t) + g(t - h)) / h^2$. -/
noncomputable def fd2Order2 (g : ℝ → ℝ) (t h : ℝ) : ℝ := (g (t + h) - 2 * g t + g (t - h)) / h ^ 2
theorem fd2Order2_def (g : ℝ → ℝ) (t h : ℝ) :
    fd2Order2 g t h = (g (t + h) - 2 * g t + g (t - h)) / h ^ 2 := rfl
@[grind =] theorem fd2Order2_apply (g : ℝ → ℝ) (t h : ℝ) :
    fd2Order2 g t h = (g (t + h) - 2 * g t + g (t - h)) / h ^ 2 := rfl

/-- Fourth-order centered finite-difference second derivative:
$(-g(t + 2h) + 16 g(t + h) - 30 g(t) + 16 g(t - h) - g(t - 2h)) / (12 h^2)$. -/
noncomputable def fd2Order4 (g : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (-g (t + 2 * h) + 16 * g (t + h) - 30 * g t + 16 * g (t - h) - g (t - 2 * h)) / (12 * h ^ 2)
theorem fd2Order4_def (g : ℝ → ℝ) (t h : ℝ) : fd2Order4 g t h =
    (-g (t + 2 * h) + 16 * g (t + h) - 30 * g t + 16 * g (t - h) - g (t - 2 * h)) /
      (12 * h ^ 2) := rfl
@[grind =] theorem fd2Order4_apply (g : ℝ → ℝ) (t h : ℝ) : fd2Order4 g t h =
    (-g (t + 2 * h) + 16 * g (t + h) - 30 * g t + 16 * g (t - h) - g (t - 2 * h)) /
      (12 * h ^ 2) := rfl

/-- Second-order centered finite-difference third derivative:
$(g(t + 2h) - 2 g(t + h) + 2 g(t - h) - g(t - 2h)) / (2 h^3)$. -/
noncomputable def fd3Order2 (g : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (g (t + 2 * h) - 2 * g (t + h) + 2 * g (t - h) - g (t - 2 * h)) / (2 * h ^ 3)
theorem fd3Order2_def (g : ℝ → ℝ) (t h : ℝ) : fd3Order2 g t h =
    (g (t + 2 * h) - 2 * g (t + h) + 2 * g (t - h) - g (t - 2 * h)) / (2 * h ^ 3) := rfl
@[grind =] theorem fd3Order2_apply (g : ℝ → ℝ) (t h : ℝ) : fd3Order2 g t h =
    (g (t + 2 * h) - 2 * g (t + h) + 2 * g (t - h) - g (t - 2 * h)) / (2 * h ^ 3) := rfl

/-- Second-order centered finite-difference fourth derivative:
$(g(t + 2h) - 4 g(t + h) + 6 g(t) - 4 g(t - h) + g(t - 2h)) / h^4$. -/
noncomputable def fd4Order2 (g : ℝ → ℝ) (t h : ℝ) : ℝ :=
  (g (t + 2 * h) - 4 * g (t + h) + 6 * g t - 4 * g (t - h) + g (t - 2 * h)) / h ^ 4
theorem fd4Order2_def (g : ℝ → ℝ) (t h : ℝ) : fd4Order2 g t h =
    (g (t + 2 * h) - 4 * g (t + h) + 6 * g t - 4 * g (t - h) + g (t - 2 * h)) / h ^ 4 := rfl
@[grind =] theorem fd4Order2_apply (g : ℝ → ℝ) (t h : ℝ) : fd4Order2 g t h =
    (g (t + 2 * h) - 4 * g (t + h) + 6 * g t - 4 * g (t - h) + g (t - 2 * h)) / h ^ 4 := rfl

end FiniteDifferenceDefs

/-! ### 2. Nodal ALW Procedures (`N = 1, 2, 3, 4`) and Linear-Flux Reductions -/

section ALWNodal

/-- Single PDE step computing $u^{(m)} = -(\Delta t / \Delta x) D f^{(m-1)}$ from nodal values
`g = f^{(m-1)}`. -/
noncomputable def alwStepU {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (g : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  -(dt / dx) • (Lagrange.derivMatrix ξ *ᵥ g)

theorem alwStepU_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (g : Fin (N + 1) → ℝ) :
    alwStepU ξ dx dt g = -(dt / dx) • (Lagrange.derivMatrix ξ *ᵥ g) := rfl

@[grind =]
theorem alwStepU_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (g : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    alwStepU ξ dx dt g i = -(dt / dx) * (Lagrange.derivMatrix ξ *ᵥ g) i := rfl

private lemma alwStepU_smul {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwStepU ξ dx dt (fun j ↦ a * u j) =
      (-(a * dt / dx) • Lagrange.derivMatrix ξ) *ᵥ u := by
  ext i; rw [alwStepU_apply, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise `2`nd-order first flux derivative $f^{(1)}$ from $u, u^{(1)}$. -/
noncomputable def alwF1Order2 (f : ℝ → ℝ) (u0 u1 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f (u0 + u1) - f (u0 - u1))
theorem alwF1Order2_def (f : ℝ → ℝ) (u0 u1 : ℝ) :
    alwF1Order2 f u0 u1 = (1 / 2 : ℝ) * (f (u0 + u1) - f (u0 - u1)) := rfl

/-- Pointwise `4`th-order first flux derivative $f^{(1)}$ from $u, u^{(1)}$. -/
noncomputable def alwF1Order4 (f : ℝ → ℝ) (u0 u1 : ℝ) : ℝ :=
  (1 / 12 : ℝ) * (-f (u0 + 2 * u1) + 8 * f (u0 + u1) - 8 * f (u0 - u1) + f (u0 - 2 * u1))
theorem alwF1Order4_def (f : ℝ → ℝ) (u0 u1 : ℝ) : alwF1Order4 f u0 u1 =
    (1 / 12 : ℝ) * (-f (u0 + 2 * u1) + 8 * f (u0 + u1) - 8 * f (u0 - u1) + f (u0 - 2 * u1)) := rfl

/-- Pointwise `2`nd-order second flux derivative $f^{(2)}$ from $u, u^{(1)}, u^{(2)}$. -/
noncomputable def alwF2Order2 (f : ℝ → ℝ) (u0 u1 u2 : ℝ) : ℝ :=
  f (u0 + u1 + (1 / 2 : ℝ) * u2) - 2 * f u0 + f (u0 - u1 + (1 / 2 : ℝ) * u2)
theorem alwF2Order2_def (f : ℝ → ℝ) (u0 u1 u2 : ℝ) : alwF2Order2 f u0 u1 u2 =
    f (u0 + u1 + (1 / 2 : ℝ) * u2) - 2 * f u0 + f (u0 - u1 + (1 / 2 : ℝ) * u2) := rfl

/-- Pointwise `4`th-order second flux derivative $f^{(2)}$ from $u, u^{(1)}, u^{(2)}$. -/
noncomputable def alwF2Order4 (f : ℝ → ℝ) (u0 u1 u2 : ℝ) : ℝ :=
  (1 / 12 : ℝ) * (-f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2) +
    16 * f (u0 + u1 + (1 / (2! : ℝ)) * u2) - 30 * f u0 +
    16 * f (u0 - u1 + (1 / (2! : ℝ)) * u2) - f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2))
theorem alwF2Order4_def (f : ℝ → ℝ) (u0 u1 u2 : ℝ) : alwF2Order4 f u0 u1 u2 =
    (1 / 12 : ℝ) * (-f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2) +
      16 * f (u0 + u1 + (1 / (2! : ℝ)) * u2) - 30 * f u0 +
      16 * f (u0 - u1 + (1 / (2! : ℝ)) * u2) - f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2)) := rfl

/-- Pointwise `2`nd-order third flux derivative $f^{(3)}$ from $u, u^{(1)}, u^{(2)}, u^{(3)}$. -/
noncomputable def alwF3Order2 (f : ℝ → ℝ) (u0 u1 u2 u3 : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 + (2 ^ 3 / (3! : ℝ)) * u3) -
      2 * f (u0 + u1 + (1 / (2! : ℝ)) * u2 + (1 / (3! : ℝ)) * u3) +
      2 * f (u0 - u1 + (1 / (2! : ℝ)) * u2 - (1 / (3! : ℝ)) * u3) -
      f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 - (2 ^ 3 / (3! : ℝ)) * u3))
theorem alwF3Order2_def (f : ℝ → ℝ) (u0 u1 u2 u3 : ℝ) : alwF3Order2 f u0 u1 u2 u3 = (1 / 2 : ℝ) *
    (f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 + (2 ^ 3 / (3! : ℝ)) * u3) -
      2 * f (u0 + u1 + (1 / (2! : ℝ)) * u2 + (1 / (3! : ℝ)) * u3) +
      2 * f (u0 - u1 + (1 / (2! : ℝ)) * u2 - (1 / (3! : ℝ)) * u3) -
      f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 - (2 ^ 3 / (3! : ℝ)) * u3)) := rfl

/-- Pointwise `2`nd-order fourth flux derivative $f^{(4)}$ from
$u, u^{(1)}, u^{(2)}, u^{(3)}, u^{(4)}$. -/
noncomputable def alwF4Order2 (f : ℝ → ℝ) (u0 u1 u2 u3 u4 : ℝ) : ℝ :=
  f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 + (2 ^ 3 / (3! : ℝ)) * u3 + (2 ^ 4 / (4! : ℝ)) * u4) -
    4 * f (u0 + u1 + (1 / (2! : ℝ)) * u2 + (1 / (3! : ℝ)) * u3 + (1 / (4! : ℝ)) * u4) +
    6 * f u0 -
    4 * f (u0 - u1 + (1 / (2! : ℝ)) * u2 - (1 / (3! : ℝ)) * u3 + (1 / (4! : ℝ)) * u4) +
    f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 - (2 ^ 3 / (3! : ℝ)) * u3 + (2 ^ 4 / (4! : ℝ)) * u4)
theorem alwF4Order2_def (f : ℝ → ℝ) (u0 u1 u2 u3 u4 : ℝ) : alwF4Order2 f u0 u1 u2 u3 u4 =
    f (u0 + 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 + (2 ^ 3 / (3! : ℝ)) * u3 + (2 ^ 4 / (4! : ℝ)) * u4) -
      4 * f (u0 + u1 + (1 / (2! : ℝ)) * u2 + (1 / (3! : ℝ)) * u3 + (1 / (4! : ℝ)) * u4) +
      6 * f u0 -
      4 * f (u0 - u1 + (1 / (2! : ℝ)) * u2 - (1 / (3! : ℝ)) * u3 + (1 / (4! : ℝ)) * u4) +
      f (u0 - 2 * u1 + (2 ^ 2 / (2! : ℝ)) * u2 - (2 ^ 3 / (3! : ℝ)) * u3 +
        (2 ^ 4 / (4! : ℝ)) * u4) := rfl

private lemma alwF1Order2_linear (a u0 u1 : ℝ) : alwF1Order2 (fun v ↦ a * v) u0 u1 = a * u1 := by
  rw [alwF1Order2]; ring
private lemma alwF1Order4_linear (a u0 u1 : ℝ) : alwF1Order4 (fun v ↦ a * v) u0 u1 = a * u1 := by
  rw [alwF1Order4]; ring
private lemma alwF2Order2_linear (a u0 u1 u2 : ℝ) :
    alwF2Order2 (fun v ↦ a * v) u0 u1 u2 = a * u2 := by rw [alwF2Order2]; ring
private lemma alwF2Order4_linear (a u0 u1 u2 : ℝ) :
    alwF2Order4 (fun v ↦ a * v) u0 u1 u2 = a * u2 := by
  rw [alwF2Order4]; norm_num [Nat.factorial]; ring
private lemma alwF3Order2_linear (a u0 u1 u2 u3 : ℝ) :
    alwF3Order2 (fun v ↦ a * v) u0 u1 u2 u3 = a * u3 := by
  rw [alwF3Order2]; norm_num [Nat.factorial]; ring
private lemma alwF4Order2_linear (a u0 u1 u2 u3 u4 : ℝ) :
    alwF4Order2 (fun v ↦ a * v) u0 u1 u2 u3 u4 = a * u4 := by
  rw [alwF4Order2]; norm_num [Nat.factorial]; ring

/-- Scaled time derivatives $u^{(0)}, u^{(1)}$ of the nodal solution for `N = 1`. -/
noncomputable def alwN1SolDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 2) : Fin (N + 1) → ℝ :=
  match m with | 0 => u | 1 => alwStepU ξ dx dt (fun j ↦ f (u j))
theorem alwN1SolDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN1SolDerivs ξ dx dt f u =
      fun m ↦ match m with | 0 => u | 1 => alwStepU ξ dx dt (fun j ↦ f (u j)) := rfl
@[grind =] theorem alwN1SolDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 2) : alwN1SolDerivs ξ dx dt f u m =
      match m with | 0 => u | 1 => alwStepU ξ dx dt (fun j ↦ f (u j)) := rfl

/-- Scaled time derivatives $f^{(0)}, f^{(1)}$ of the nodal flux for `N = 1`. -/
noncomputable def alwN1FluxDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 2) : Fin (N + 1) → ℝ :=
  match m with
  | 0 => fun j ↦ f (u j)
  | 1 => fun j ↦ alwF1Order2 f (u j) (alwN1SolDerivs ξ dx dt f u 1 j)
theorem alwN1FluxDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN1FluxDerivs ξ dx dt f u = fun m ↦ match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order2 f (u j) (alwN1SolDerivs ξ dx dt f u 1 j) := rfl
@[grind =] theorem alwN1FluxDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 2) : alwN1FluxDerivs ξ dx dt f u m = match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order2 f (u j) (alwN1SolDerivs ξ dx dt f u 1 j) := rfl

/-- Time-averaged nodal solution $U = u + \frac{1}{2} u^{(1)}$ for `N = 1`. -/
noncomputable def alwN1TimeAvgSol {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  u + (1 / 2 : ℝ) • alwN1SolDerivs ξ dx dt f u 1
theorem alwN1TimeAvgSol_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) :
    alwN1TimeAvgSol ξ dx dt f u = u + (1 / 2 : ℝ) • alwN1SolDerivs ξ dx dt f u 1 := rfl
@[grind =] theorem alwN1TimeAvgSol_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    alwN1TimeAvgSol ξ dx dt f u j = u j + (1 / 2 : ℝ) * alwN1SolDerivs ξ dx dt f u 1 j := rfl

/-- Time-averaged nodal flux $F = f + \frac{1}{2} f^{(1)}$ for `N = 1`. -/
noncomputable def alwN1TimeAvgFlux {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  alwN1FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN1FluxDerivs ξ dx dt f u 1
theorem alwN1TimeAvgFlux_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN1TimeAvgFlux ξ dx dt f u =
      alwN1FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN1FluxDerivs ξ dx dt f u 1 := rfl
@[grind =] theorem alwN1TimeAvgFlux_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN1TimeAvgFlux ξ dx dt f u j =
      alwN1FluxDerivs ξ dx dt f u 0 j + (1 / 2 : ℝ) * alwN1FluxDerivs ξ dx dt f u 1 j := rfl

/-- Scaled time derivatives $u^{(0)}, u^{(1)}, u^{(2)}$ of the nodal solution for `N = 2`. -/
noncomputable def alwN2SolDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 3) : Fin (N + 1) → ℝ :=
  let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
  let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order2 f (u j) (u1 j))
  match m with | 0 => u | 1 => u1 | 2 => u2
theorem alwN2SolDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN2SolDerivs ξ dx dt f u = fun m ↦
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order2 f (u j) (u1 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 := rfl
@[grind =] theorem alwN2SolDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 3) : alwN2SolDerivs ξ dx dt f u m =
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order2 f (u j) (u1 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 := rfl

/-- Scaled time derivatives $f^{(0)}, f^{(1)}, f^{(2)}$ of the nodal flux for `N = 2`. -/
noncomputable def alwN2FluxDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 3) : Fin (N + 1) → ℝ :=
  match m with
  | 0 => fun j ↦ f (u j)
  | 1 => fun j ↦ alwF1Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j)
  | 2 => fun j ↦
      alwF2Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j) (alwN2SolDerivs ξ dx dt f u 2 j)
theorem alwN2FluxDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN2FluxDerivs ξ dx dt f u = fun m ↦ match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦ alwF2Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j)
          (alwN2SolDerivs ξ dx dt f u 2 j) := rfl
@[grind =] theorem alwN2FluxDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 3) : alwN2FluxDerivs ξ dx dt f u m = match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦ alwF2Order2 f (u j) (alwN2SolDerivs ξ dx dt f u 1 j)
          (alwN2SolDerivs ξ dx dt f u 2 j) := rfl

/-- Time-averaged nodal solution $U = u + \frac{1}{2} u^{(1)} + \frac{1}{6} u^{(2)}$
for `N = 2`. -/
noncomputable def alwN2TimeAvgSol {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  u + (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 1 + (1 / 6 : ℝ) • alwN2SolDerivs ξ dx dt f u 2
theorem alwN2TimeAvgSol_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN2TimeAvgSol ξ dx dt f u = u +
      (1 / 2 : ℝ) • alwN2SolDerivs ξ dx dt f u 1 + (1 / 6 : ℝ) • alwN2SolDerivs ξ dx dt f u 2 := rfl
@[grind =] theorem alwN2TimeAvgSol_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN2TimeAvgSol ξ dx dt f u j = u j +
      (1 / 2 : ℝ) * alwN2SolDerivs ξ dx dt f u 1 j +
      (1 / 6 : ℝ) * alwN2SolDerivs ξ dx dt f u 2 j := rfl

/-- Time-averaged nodal flux $F = f + \frac{1}{2} f^{(1)} + \frac{1}{6} f^{(2)}$
for `N = 2`. -/
noncomputable def alwN2TimeAvgFlux {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  alwN2FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN2FluxDerivs ξ dx dt f u 1 +
    (1 / 6 : ℝ) • alwN2FluxDerivs ξ dx dt f u 2
theorem alwN2TimeAvgFlux_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN2TimeAvgFlux ξ dx dt f u =
      alwN2FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN2FluxDerivs ξ dx dt f u 1 +
        (1 / 6 : ℝ) • alwN2FluxDerivs ξ dx dt f u 2 := rfl
@[grind =] theorem alwN2TimeAvgFlux_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN2TimeAvgFlux ξ dx dt f u j =
      alwN2FluxDerivs ξ dx dt f u 0 j + (1 / 2 : ℝ) * alwN2FluxDerivs ξ dx dt f u 1 j +
        (1 / 6 : ℝ) * alwN2FluxDerivs ξ dx dt f u 2 j := rfl

/-- Scaled time derivatives $u^{(0)}, u^{(1)}, u^{(2)}, u^{(3)}$ of the nodal solution
for `N = 3`. -/
noncomputable def alwN3SolDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 4) : Fin (N + 1) → ℝ :=
  let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
  let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
  let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order2 f (u j) (u1 j) (u2 j))
  match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3
theorem alwN3SolDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN3SolDerivs ξ dx dt f u = fun m ↦
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
      let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order2 f (u j) (u1 j) (u2 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3 := rfl
@[grind =] theorem alwN3SolDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 4) : alwN3SolDerivs ξ dx dt f u m =
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
      let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order2 f (u j) (u1 j) (u2 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3 := rfl

/-- Scaled time derivatives $f^{(0)}, f^{(1)}, f^{(2)}, f^{(3)}$ of the nodal flux
for `N = 3`. -/
noncomputable def alwN3FluxDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 4) : Fin (N + 1) → ℝ :=
  match m with
  | 0 => fun j ↦ f (u j)
  | 1 => fun j ↦ alwF1Order4 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
  | 2 => fun j ↦
      alwF2Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j) (alwN3SolDerivs ξ dx dt f u 2 j)
  | 3 => fun j ↦ alwF3Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
      (alwN3SolDerivs ξ dx dt f u 2 j) (alwN3SolDerivs ξ dx dt f u 3 j)
theorem alwN3FluxDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN3FluxDerivs ξ dx dt f u = fun m ↦ match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order4 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦
          alwF2Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j) (alwN3SolDerivs ξ dx dt f u 2 j)
      | 3 => fun j ↦ alwF3Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
          (alwN3SolDerivs ξ dx dt f u 2 j) (alwN3SolDerivs ξ dx dt f u 3 j) := rfl
@[grind =] theorem alwN3FluxDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 4) : alwN3FluxDerivs ξ dx dt f u m = match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order4 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦
          alwF2Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j) (alwN3SolDerivs ξ dx dt f u 2 j)
      | 3 => fun j ↦ alwF3Order2 f (u j) (alwN3SolDerivs ξ dx dt f u 1 j)
          (alwN3SolDerivs ξ dx dt f u 2 j) (alwN3SolDerivs ξ dx dt f u 3 j) := rfl

/-- Time-averaged nodal solution
$U = u + \frac{1}{2} u^{(1)} + \frac{1}{6} u^{(2)} + \frac{1}{24} u^{(3)}$ for `N = 3`. -/
noncomputable def alwN3TimeAvgSol {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  u + (1 / 2 : ℝ) • alwN3SolDerivs ξ dx dt f u 1 +
    (1 / 6 : ℝ) • alwN3SolDerivs ξ dx dt f u 2 + (1 / 24 : ℝ) • alwN3SolDerivs ξ dx dt f u 3
theorem alwN3TimeAvgSol_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN3TimeAvgSol ξ dx dt f u =
      u + (1 / 2 : ℝ) • alwN3SolDerivs ξ dx dt f u 1 +
        (1 / 6 : ℝ) • alwN3SolDerivs ξ dx dt f u 2 +
        (1 / 24 : ℝ) • alwN3SolDerivs ξ dx dt f u 3 := rfl
@[grind =] theorem alwN3TimeAvgSol_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN3TimeAvgSol ξ dx dt f u j =
      u j + (1 / 2 : ℝ) * alwN3SolDerivs ξ dx dt f u 1 j +
        (1 / 6 : ℝ) * alwN3SolDerivs ξ dx dt f u 2 j +
        (1 / 24 : ℝ) * alwN3SolDerivs ξ dx dt f u 3 j := rfl

/-- Time-averaged nodal flux
$F = f + \frac{1}{2} f^{(1)} + \frac{1}{6} f^{(2)} + \frac{1}{24} f^{(3)}$ for `N = 3`. -/
noncomputable def alwN3TimeAvgFlux {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  alwN3FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN3FluxDerivs ξ dx dt f u 1 +
    (1 / 6 : ℝ) • alwN3FluxDerivs ξ dx dt f u 2 + (1 / 24 : ℝ) • alwN3FluxDerivs ξ dx dt f u 3
theorem alwN3TimeAvgFlux_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN3TimeAvgFlux ξ dx dt f u =
      alwN3FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN3FluxDerivs ξ dx dt f u 1 +
        (1 / 6 : ℝ) • alwN3FluxDerivs ξ dx dt f u 2 +
        (1 / 24 : ℝ) • alwN3FluxDerivs ξ dx dt f u 3 := rfl
@[grind =] theorem alwN3TimeAvgFlux_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN3TimeAvgFlux ξ dx dt f u j =
      alwN3FluxDerivs ξ dx dt f u 0 j + (1 / 2 : ℝ) * alwN3FluxDerivs ξ dx dt f u 1 j +
        (1 / 6 : ℝ) * alwN3FluxDerivs ξ dx dt f u 2 j +
        (1 / 24 : ℝ) * alwN3FluxDerivs ξ dx dt f u 3 j := rfl

/-- Scaled time derivatives $u^{(0)}, \dots, u^{(4)}$ of the nodal solution for `N = 4`. -/
noncomputable def alwN4SolDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 5) : Fin (N + 1) → ℝ :=
  let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
  let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
  let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order4 f (u j) (u1 j) (u2 j))
  let u4 := alwStepU ξ dx dt (fun j ↦ alwF3Order2 f (u j) (u1 j) (u2 j) (u3 j))
  match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
theorem alwN4SolDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN4SolDerivs ξ dx dt f u = fun m ↦
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
      let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order4 f (u j) (u1 j) (u2 j))
      let u4 := alwStepU ξ dx dt (fun j ↦ alwF3Order2 f (u j) (u1 j) (u2 j) (u3 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 := rfl
@[grind =] theorem alwN4SolDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 5) : alwN4SolDerivs ξ dx dt f u m =
      let u1 := alwStepU ξ dx dt (fun j ↦ f (u j))
      let u2 := alwStepU ξ dx dt (fun j ↦ alwF1Order4 f (u j) (u1 j))
      let u3 := alwStepU ξ dx dt (fun j ↦ alwF2Order4 f (u j) (u1 j) (u2 j))
      let u4 := alwStepU ξ dx dt (fun j ↦ alwF3Order2 f (u j) (u1 j) (u2 j) (u3 j))
      match m with | 0 => u | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 := rfl

/-- Scaled time derivatives $f^{(0)}, \dots, f^{(4)}$ of the nodal flux for `N = 4`. -/
noncomputable def alwN4FluxDerivs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (m : Fin 5) : Fin (N + 1) → ℝ :=
  match m with
  | 0 => fun j ↦ f (u j)
  | 1 => fun j ↦ alwF1Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
  | 2 => fun j ↦
      alwF2Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j) (alwN4SolDerivs ξ dx dt f u 2 j)
  | 3 => fun j ↦ alwF3Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
      (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
  | 4 => fun j ↦ alwF4Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
      (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
      (alwN4SolDerivs ξ dx dt f u 4 j)
theorem alwN4FluxDerivs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN4FluxDerivs ξ dx dt f u = fun m ↦ match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦
          alwF2Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j) (alwN4SolDerivs ξ dx dt f u 2 j)
      | 3 => fun j ↦ alwF3Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
          (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
      | 4 => fun j ↦ alwF4Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
          (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
          (alwN4SolDerivs ξ dx dt f u 4 j) := rfl
@[grind =] theorem alwN4FluxDerivs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (m : Fin 5) : alwN4FluxDerivs ξ dx dt f u m = match m with
      | 0 => fun j ↦ f (u j)
      | 1 => fun j ↦ alwF1Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
      | 2 => fun j ↦
          alwF2Order4 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j) (alwN4SolDerivs ξ dx dt f u 2 j)
      | 3 => fun j ↦ alwF3Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
          (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
      | 4 => fun j ↦ alwF4Order2 f (u j) (alwN4SolDerivs ξ dx dt f u 1 j)
          (alwN4SolDerivs ξ dx dt f u 2 j) (alwN4SolDerivs ξ dx dt f u 3 j)
          (alwN4SolDerivs ξ dx dt f u 4 j) := rfl

/-- Time-averaged nodal solution
$U = u + \frac{1}{2} u^{(1)} + \frac{1}{6} u^{(2)} + \frac{1}{24} u^{(3)} + \frac{1}{120} u^{(4)}$
for `N = 4`. -/
noncomputable def alwN4TimeAvgSol {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  u + (1 / 2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
    (1 / 6 : ℝ) • alwN4SolDerivs ξ dx dt f u 2 +
    (1 / 24 : ℝ) • alwN4SolDerivs ξ dx dt f u 3 + (1 / 120 : ℝ) • alwN4SolDerivs ξ dx dt f u 4
theorem alwN4TimeAvgSol_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN4TimeAvgSol ξ dx dt f u =
      u + (1 / 2 : ℝ) • alwN4SolDerivs ξ dx dt f u 1 +
        (1 / 6 : ℝ) • alwN4SolDerivs ξ dx dt f u 2 +
        (1 / 24 : ℝ) • alwN4SolDerivs ξ dx dt f u 3 +
        (1 / 120 : ℝ) • alwN4SolDerivs ξ dx dt f u 4 := rfl
@[grind =] theorem alwN4TimeAvgSol_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN4TimeAvgSol ξ dx dt f u j =
      u j + (1 / 2 : ℝ) * alwN4SolDerivs ξ dx dt f u 1 j +
        (1 / 6 : ℝ) * alwN4SolDerivs ξ dx dt f u 2 j +
        (1 / 24 : ℝ) * alwN4SolDerivs ξ dx dt f u 3 j +
        (1 / 120 : ℝ) * alwN4SolDerivs ξ dx dt f u 4 j := rfl

/-- Time-averaged nodal flux
$F = f + \frac{1}{2} f^{(1)} + \frac{1}{6} f^{(2)} + \frac{1}{24} f^{(3)} + \frac{1}{120} f^{(4)}$
for `N = 4`. -/
noncomputable def alwN4TimeAvgFlux {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  alwN4FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN4FluxDerivs ξ dx dt f u 1 +
    (1 / 6 : ℝ) • alwN4FluxDerivs ξ dx dt f u 2 +
    (1 / 24 : ℝ) • alwN4FluxDerivs ξ dx dt f u 3 +
    (1 / 120 : ℝ) • alwN4FluxDerivs ξ dx dt f u 4
theorem alwN4TimeAvgFlux_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : alwN4TimeAvgFlux ξ dx dt f u =
      alwN4FluxDerivs ξ dx dt f u 0 + (1 / 2 : ℝ) • alwN4FluxDerivs ξ dx dt f u 1 +
        (1 / 6 : ℝ) • alwN4FluxDerivs ξ dx dt f u 2 +
        (1 / 24 : ℝ) • alwN4FluxDerivs ξ dx dt f u 3 +
        (1 / 120 : ℝ) • alwN4FluxDerivs ξ dx dt f u 4 := rfl
@[grind =] theorem alwN4TimeAvgFlux_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (f : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : alwN4TimeAvgFlux ξ dx dt f u j =
      alwN4FluxDerivs ξ dx dt f u 0 j + (1 / 2 : ℝ) * alwN4FluxDerivs ξ dx dt f u 1 j +
        (1 / 6 : ℝ) * alwN4FluxDerivs ξ dx dt f u 2 j +
        (1 / 24 : ℝ) * alwN4FluxDerivs ξ dx dt f u 3 j +
        (1 / 120 : ℝ) * alwN4FluxDerivs ξ dx dt f u 4 j := rfl

theorem alwN1SolDerivs_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ)
    (u : Fin (N + 1) → ℝ) :
    alwN1SolDerivs ξ dx dt (fun v ↦ a * v) u 1 =
      (-(a * dt / dx) • Lagrange.derivMatrix ξ) *ᵥ u := alwStepU_smul ξ dx dt a u

theorem alwN2SolDerivs_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ)
    (u : Fin (N + 1) → ℝ) :
    let M := -(a * dt / dx) • Lagrange.derivMatrix ξ
    alwN2SolDerivs ξ dx dt (fun v ↦ a * v) u 1 = M *ᵥ u ∧
      alwN2SolDerivs ξ dx dt (fun v ↦ a * v) u 2 = M ^ 2 *ᵥ u := by
  intro M
  have hstep : ∀ v : Fin (N + 1) → ℝ, alwStepU ξ dx dt (fun j ↦ a * v j) = M *ᵥ v :=
    fun v ↦ alwStepU_smul ξ dx dt a v
  refine ⟨hstep u, ?_⟩
  dsimp only [alwN2SolDerivs]; simp_rw [hstep, alwF1Order2_linear, hstep, sq, Matrix.mulVec_mulVec]

theorem alwN3SolDerivs_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ)
    (u : Fin (N + 1) → ℝ) :
    let M := -(a * dt / dx) • Lagrange.derivMatrix ξ
    alwN3SolDerivs ξ dx dt (fun v ↦ a * v) u 1 = M *ᵥ u ∧
      alwN3SolDerivs ξ dx dt (fun v ↦ a * v) u 2 = M ^ 2 *ᵥ u ∧
      alwN3SolDerivs ξ dx dt (fun v ↦ a * v) u 3 = M ^ 3 *ᵥ u := by
  intro M
  have hstep : ∀ v : Fin (N + 1) → ℝ, alwStepU ξ dx dt (fun j ↦ a * v j) = M *ᵥ v :=
    fun v ↦ alwStepU_smul ξ dx dt a v
  refine ⟨hstep u, ?_, ?_⟩
  · dsimp only [alwN3SolDerivs]
    simp_rw [hstep, alwF1Order4_linear, hstep, sq, Matrix.mulVec_mulVec]
  · dsimp only [alwN3SolDerivs]
    simp_rw [hstep, alwF1Order4_linear, hstep, alwF2Order2_linear, hstep, pow_succ', pow_zero,
      mul_one, Matrix.mulVec_mulVec]

theorem alwN4SolDerivs_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ)
    (u : Fin (N + 1) → ℝ) :
    let M := -(a * dt / dx) • Lagrange.derivMatrix ξ
    alwN4SolDerivs ξ dx dt (fun v ↦ a * v) u 1 = M *ᵥ u ∧
      alwN4SolDerivs ξ dx dt (fun v ↦ a * v) u 2 = M ^ 2 *ᵥ u ∧
      alwN4SolDerivs ξ dx dt (fun v ↦ a * v) u 3 = M ^ 3 *ᵥ u ∧
      alwN4SolDerivs ξ dx dt (fun v ↦ a * v) u 4 = M ^ 4 *ᵥ u := by
  intro M
  have hstep : ∀ v : Fin (N + 1) → ℝ, alwStepU ξ dx dt (fun j ↦ a * v j) = M *ᵥ v :=
    fun v ↦ alwStepU_smul ξ dx dt a v
  refine ⟨hstep u, ?_, ?_, ?_⟩
  · dsimp only [alwN4SolDerivs]
    simp_rw [hstep, alwF1Order4_linear, hstep, sq, Matrix.mulVec_mulVec]
  · dsimp only [alwN4SolDerivs]
    simp_rw [hstep, alwF1Order4_linear, hstep, alwF2Order4_linear, hstep, pow_succ', pow_zero,
      mul_one, Matrix.mulVec_mulVec]
  · dsimp only [alwN4SolDerivs]
    simp_rw [hstep, alwF1Order4_linear, hstep, alwF2Order4_linear, hstep, alwF3Order2_linear,
      hstep, pow_succ', pow_zero, mul_one, Matrix.mulVec_mulVec]

/-- For linear flux `f(u) = a * u`, `alwN1TimeAvgSol` is the degree-`1` truncated exponential
operator in `-(a * dt / dx) • D` applied to `u`. -/
theorem alwN1TimeAvgSol_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN1TimeAvgSol ξ dx dt (fun v ↦ a * v) u =
      (∑ m ∈ Finset.range 2,
        (1 / ((m + 1).factorial : ℝ)) • (-(a * dt / dx) • Lagrange.derivMatrix ξ) ^ m) *ᵥ u := by
  rw [alwN1TimeAvgSol_def, alwN1SolDerivs_linear, Matrix.sum_mulVec]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.smul_mulVec, pow_zero, Matrix.one_mulVec, pow_one, Nat.factorial]; norm_num

/-- For linear flux `f(u) = a * u`, `alwN1TimeAvgFlux = a • alwN1TimeAvgSol`. -/
theorem alwN1TimeAvgFlux_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN1TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • alwN1TimeAvgSol ξ dx dt (fun v ↦ a * v) u := by
  ext j; rw [alwN1TimeAvgFlux_apply, Pi.smul_apply, smul_eq_mul, alwN1TimeAvgSol_apply]
  change a * u j + (1 / 2 : ℝ) * alwF1Order2 (fun v ↦ a * v) (u j) _ = _
  rw [alwF1Order2_linear]; ring

/-- For linear flux `f(u) = a * u`, `alwN2TimeAvgSol` is the degree-`2` truncated exponential
operator in `-(a * dt / dx) • D` applied to `u`. -/
theorem alwN2TimeAvgSol_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN2TimeAvgSol ξ dx dt (fun v ↦ a * v) u =
      (∑ m ∈ Finset.range 3,
        (1 / ((m + 1).factorial : ℝ)) • (-(a * dt / dx) • Lagrange.derivMatrix ξ) ^ m) *ᵥ u := by
  obtain ⟨h1, h2⟩ := alwN2SolDerivs_linear ξ dx dt a u
  rw [alwN2TimeAvgSol_def, h1, h2, Matrix.sum_mulVec]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.smul_mulVec, pow_zero, Matrix.one_mulVec, pow_one, Nat.factorial]; norm_num

/-- For linear flux `f(u) = a * u`, `alwN2TimeAvgFlux = a • alwN2TimeAvgSol`. -/
theorem alwN2TimeAvgFlux_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN2TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • alwN2TimeAvgSol ξ dx dt (fun v ↦ a * v) u := by
  ext j; rw [alwN2TimeAvgFlux_apply, Pi.smul_apply, smul_eq_mul, alwN2TimeAvgSol_apply]
  change a * u j + (1 / 2 : ℝ) * alwF1Order2 (fun v ↦ a * v) (u j) _ +
      (1 / 6 : ℝ) * alwF2Order2 (fun v ↦ a * v) (u j) _ _ = _
  rw [alwF1Order2_linear, alwF2Order2_linear]; ring

/-- For linear flux `f(u) = a * u`, `alwN3TimeAvgSol` is the degree-`3` truncated exponential
operator in `-(a * dt / dx) • D` applied to `u`. -/
theorem alwN3TimeAvgSol_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN3TimeAvgSol ξ dx dt (fun v ↦ a * v) u =
      (∑ m ∈ Finset.range 4,
        (1 / ((m + 1).factorial : ℝ)) • (-(a * dt / dx) • Lagrange.derivMatrix ξ) ^ m) *ᵥ u := by
  obtain ⟨h1, h2, h3⟩ := alwN3SolDerivs_linear ξ dx dt a u
  rw [alwN3TimeAvgSol_def, h1, h2, h3, Matrix.sum_mulVec]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.smul_mulVec, pow_zero, Matrix.one_mulVec, pow_one, Nat.factorial]; norm_num

/-- For linear flux `f(u) = a * u`, `alwN3TimeAvgFlux = a • alwN3TimeAvgSol`. -/
theorem alwN3TimeAvgFlux_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN3TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • alwN3TimeAvgSol ξ dx dt (fun v ↦ a * v) u := by
  ext j; rw [alwN3TimeAvgFlux_apply, Pi.smul_apply, smul_eq_mul, alwN3TimeAvgSol_apply]
  change a * u j + (1 / 2 : ℝ) * alwF1Order4 (fun v ↦ a * v) (u j) _ +
      (1 / 6 : ℝ) * alwF2Order2 (fun v ↦ a * v) (u j) _ _ +
      (1 / 24 : ℝ) * alwF3Order2 (fun v ↦ a * v) (u j) _ _ _ = _
  rw [alwF1Order4_linear, alwF2Order2_linear, alwF3Order2_linear]; ring

/-- For linear flux `f(u) = a * u`, `alwN4TimeAvgSol` is the degree-`4` truncated exponential
operator in `-(a * dt / dx) • D` applied to `u`. -/
theorem alwN4TimeAvgSol_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN4TimeAvgSol ξ dx dt (fun v ↦ a * v) u =
      (∑ m ∈ Finset.range 5,
        (1 / ((m + 1).factorial : ℝ)) • (-(a * dt / dx) • Lagrange.derivMatrix ξ) ^ m) *ᵥ u := by
  obtain ⟨h1, h2, h3, h4⟩ := alwN4SolDerivs_linear ξ dx dt a u
  rw [alwN4TimeAvgSol_def, h1, h2, h3, h4, Matrix.sum_mulVec]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.smul_mulVec, pow_zero, Matrix.one_mulVec, pow_one, Nat.factorial]; norm_num

/-- For linear flux `f(u) = a * u`, `alwN4TimeAvgFlux = a • alwN4TimeAvgSol`. -/
theorem alwN4TimeAvgFlux_linear {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt a : ℝ) (u : Fin (N + 1) → ℝ) :
    alwN4TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • alwN4TimeAvgSol ξ dx dt (fun v ↦ a * v) u := by
  ext j; rw [alwN4TimeAvgFlux_apply, Pi.smul_apply, smul_eq_mul, alwN4TimeAvgSol_apply]
  change a * u j + (1 / 2 : ℝ) * alwF1Order4 (fun v ↦ a * v) (u j) _ +
      (1 / 6 : ℝ) * alwF2Order4 (fun v ↦ a * v) (u j) _ _ +
      (1 / 24 : ℝ) * alwF3Order2 (fun v ↦ a * v) (u j) _ _ _ +
      (1 / 120 : ℝ) * alwF4Order2 (fun v ↦ a * v) (u j) _ _ _ _ = _
  rw [alwF1Order4_linear, alwF2Order4_linear, alwF3Order2_linear, alwF4Order2_linear]; ring

end ALWNodal

/-! ### 3. Finite-Difference Error Bounds, Polynomial Exactness, and ALW Taylor Accuracy -/

section FiniteDifferenceAccuracy

private lemma taylor_rem_bound_sign {g : ℝ → ℝ} {t r h B s σ : ℝ} {n : ℕ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Set.Icc 0 (r * h))
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g)
    (hB : ∀ y ∈ Set.Icc (t - r * h) (t + r * h), |iteratedDeriv (n + 1) g y| ≤ B) :
    |g (t + σ * s) -
        ∑ m ∈ Finset.range (n + 1), ((m ! : ℝ)⁻¹ * (σ * s) ^ m) * iteratedDeriv m g t| ≤
      B * s ^ (n + 1) / (n ! : ℝ) := by
  have hab : (0 : ℝ) < r * h := mul_pos hr hh
  let gs : ℝ → ℝ := fun z ↦ g (t + σ * z)
  have hgs : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) gs :=
    hg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hderiv_eq : ∀ (k : ℕ) (z : ℝ), k ≤ n + 1 → z ∈ Set.Icc 0 (r * h) →
      iteratedDerivWithin k gs (Set.Icc 0 (r * h)) z =
        σ ^ k * iteratedDeriv k g (t + σ * z) := fun k z hk hz ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hgs.contDiffAt.of_le (by exact_mod_cast hk)) hz]
    rcases hσ with rfl | rfl
    · have h0 := congrFun (iteratedDerivWithin_comp_const_add (n := k) (f := g)
        (s := Set.univ) t) z
      simpa [gs, iteratedDerivWithin_univ, vadd_eq_add, Set.vadd_set_univ] using h0
    · have h0 := congrFun (iteratedDerivWithin_comp_const_sub (n := k) (f := g)
        (s := Set.univ) t) z
      simpa [gs, iteratedDerivWithin_univ, vadd_eq_add, Set.neg_univ, Set.vadd_set_univ,
        smul_eq_mul, sub_eq_add_neg] using h0
  have htay : taylorWithinEval gs n (Set.Icc 0 (r * h)) 0 s =
      ∑ m ∈ Finset.range (n + 1), ((m ! : ℝ)⁻¹ * (σ * s) ^ m) * iteratedDeriv m g t := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ n)
    rw [sub_zero, smul_eq_mul, hderiv_eq m 0 hm1 ⟨le_rfl, hab.le⟩, mul_zero, add_zero, mul_pow]
    ring
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) (r * h),
      ‖iteratedDerivWithin (n + 1) gs (Set.Icc 0 (r * h)) y‖ ≤ B := fun y hy ↦ by
    rw [hderiv_eq (n + 1) y le_rfl hy, Real.norm_eq_abs, abs_mul, abs_pow]
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hσ_abs, one_pow, one_mul]
    rcases hσ with rfl | rfl
    · exact hB (t + 1 * y) ⟨by linarith [hy.1, hab], by linarith [hy.2]⟩
    · exact hB (t + (-1) * y) ⟨by linarith [hy.2], by linarith [hy.1, hab]⟩
  simpa only [gs, htay, Real.norm_eq_abs, sub_zero] using
    taylor_mean_remainder_bound hgs.contDiffOn hs hbound

private lemma abs_four_term_combo_le (a b c d x2 x1 y1 y2 : ℝ) :
    |a * x2 + b * x1 + c * y1 + d * y2| ≤
      |a| * |x2| + |b| * |x1| + |c| * |y1| + |d| * |y2| := by
  calc |a * x2 + b * x1 + c * y1 + d * y2|
      ≤ |a * x2 + b * x1 + c * y1| + |d * y2| := abs_add_le _ _
    _ ≤ (|a * x2 + b * x1| + |c * y1|) + |d * y2| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|a * x2| + |b * x1|) + |c * y1|) + |d * y2| := by gcongr; exact abs_add_le _ _
    _ = |a| * |x2| + |b| * |x1| + |c| * |y1| + |d| * |y2| := by simp only [abs_mul]

private lemma abs_three_stencil_taylor_le {g : ℝ → ℝ} {t h B c1 c0 cm1 denom : ℝ}
    {n m : ℕ} (hh : 0 < h) (hd : 0 < denom) (hm : m ≤ n + 1)
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g)
    (hB : ∀ y ∈ Set.Icc (t - h) (t + h), |iteratedDeriv (n + 1) g y| ≤ B)
    (hT : let T : ℝ → ℝ := fun z ↦
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * z ^ k) * iteratedDeriv k g t
      (c1 * T h + c0 * g t + cm1 * T (-h)) / (denom * h ^ m) = iteratedDeriv m g t) :
    |(c1 * g (t + h) + c0 * g t + cm1 * g (t - h)) / (denom * h ^ m) - iteratedDeriv m g t| ≤
      (|c1| + |cm1|) * B * h ^ (n + 1 - m) / (denom * (n ! : ℝ)) := by
  dsimp only at hT
  set T : ℝ → ℝ := fun z ↦
    ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * z ^ k) * iteratedDeriv k g t
  have hB' : ∀ y ∈ Set.Icc (t - 1 * h) (t + 1 * h), |iteratedDeriv (n + 1) g y| ≤ B := by
    simpa only [one_mul] using hB
  have hp := taylor_rem_bound_sign (Or.inl rfl) zero_lt_one hh ⟨hh.le, by linarith⟩ hg hB'
  have hm_rem := taylor_rem_bound_sign (Or.inr rfl) zero_lt_one hh ⟨hh.le, by linarith⟩ hg hB'
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hm_rem
  have hden_pos : 0 < denom * h ^ m := mul_pos hd (pow_pos hh m)
  rw [show (c1 * g (t + h) + c0 * g t + cm1 * g (t - h)) / (denom * h ^ m) -
      iteratedDeriv m g t = (c1 * (g (t + h) - T h) + cm1 * (g (t - h) - T (-h))) /
        (denom * h ^ m) by rw [← hT]; ring, abs_div, abs_of_pos hden_pos]
  have htri : |c1 * (g (t + h) - T h) + cm1 * (g (t - h) - T (-h))| ≤
      (|c1| + |cm1|) * (B * h ^ (n + 1) / (n ! : ℝ)) := by
    calc |c1 * (g (t + h) - T h) + cm1 * (g (t - h) - T (-h))|
        ≤ |c1| * |g (t + h) - T h| + |cm1| * |g (t - h) - T (-h)| := by
          simpa only [abs_mul] using
            abs_add_le (c1 * (g (t + h) - T h)) (cm1 * (g (t - h) - T (-h)))
      _ ≤ |c1| * (B * h ^ (n + 1) / (n ! : ℝ)) + |cm1| * (B * h ^ (n + 1) / (n ! : ℝ)) := by
          gcongr
      _ = (|c1| + |cm1|) * (B * h ^ (n + 1) / (n ! : ℝ)) := by ring
  have hpow : h ^ (n + 1) / h ^ m = h ^ (n + 1 - m) := by
    rw [show h ^ (n + 1) = h ^ (n + 1 - m) * h ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
    field_simp [(pow_pos hh m).ne']
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine (div_le_div_of_nonneg_right htri hden_pos.le).trans_eq ?_
  rw [← hpow]; field_simp [hd.ne', (pow_pos hh m).ne', hfac]

private lemma abs_five_stencil_taylor_le {g : ℝ → ℝ} {t h B c2 c1 c0 cm1 cm2 denom : ℝ}
    {n m : ℕ} (hh : 0 < h) (hd : 0 < denom) (hm : m ≤ n + 1)
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g)
    (hB : ∀ y ∈ Set.Icc (t - 2 * h) (t + 2 * h), |iteratedDeriv (n + 1) g y| ≤ B)
    (hT : let T : ℝ → ℝ := fun z ↦
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * z ^ k) * iteratedDeriv k g t
      (c2 * T (2 * h) + c1 * T h + c0 * g t + cm1 * T (-h) + cm2 * T (-(2 * h))) /
        (denom * h ^ m) = iteratedDeriv m g t) :
    |(c2 * g (t + 2 * h) + c1 * g (t + h) + c0 * g t + cm1 * g (t - h) + cm2 * g (t - 2 * h)) /
        (denom * h ^ m) - iteratedDeriv m g t| ≤
      ((|c2| + |cm2|) * (2 : ℝ) ^ (n + 1) + |c1| + |cm1|) * B * h ^ (n + 1 - m) /
        (denom * (n ! : ℝ)) := by
  dsimp only at hT
  set T : ℝ → ℝ := fun z ↦
    ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * z ^ k) * iteratedDeriv k g t
  have hp1 := taylor_rem_bound_sign (Or.inl rfl) zero_lt_two hh ⟨hh.le, by linarith⟩ hg hB
  have hm1 := taylor_rem_bound_sign (Or.inr rfl) zero_lt_two hh ⟨hh.le, by linarith⟩ hg hB
  have hp2 := taylor_rem_bound_sign (Or.inl rfl) zero_lt_two hh ⟨by linarith, le_rfl⟩ hg hB
  have hm2 := taylor_rem_bound_sign (Or.inr rfl) zero_lt_two hh ⟨by linarith, le_rfl⟩ hg hB
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp1 hm1 hp2 hm2
  have hden_pos : 0 < denom * h ^ m := mul_pos hd (pow_pos hh m)
  rw [show (c2 * g (t + 2 * h) + c1 * g (t + h) + c0 * g t + cm1 * g (t - h) +
        cm2 * g (t - 2 * h)) / (denom * h ^ m) - iteratedDeriv m g t =
      (c2 * (g (t + 2 * h) - T (2 * h)) + c1 * (g (t + h) - T h) +
        cm1 * (g (t - h) - T (-h)) + cm2 * (g (t - 2 * h) - T (-(2 * h)))) / (denom * h ^ m) by
    rw [← hT]; ring, abs_div, abs_of_pos hden_pos]
  have htri := abs_four_term_combo_le c2 c1 cm1 cm2 (g (t + 2 * h) - T (2 * h))
    (g (t + h) - T h) (g (t - h) - T (-h)) (g (t - 2 * h) - T (-(2 * h)))
  have hcomb : |c2| * |g (t + 2 * h) - T (2 * h)| + |c1| * |g (t + h) - T h| +
      |cm1| * |g (t - h) - T (-h)| + |cm2| * |g (t - 2 * h) - T (-(2 * h))| ≤
      |c2| * (B * (2 * h) ^ (n + 1) / (n ! : ℝ)) + |c1| * (B * h ^ (n + 1) / (n ! : ℝ)) +
        |cm1| * (B * h ^ (n + 1) / (n ! : ℝ)) + |cm2| * (B * (2 * h) ^ (n + 1) / (n ! : ℝ)) := by
    gcongr
  have hpow : h ^ (n + 1) / h ^ m = h ^ (n + 1 - m) := by
    rw [show h ^ (n + 1) = h ^ (n + 1 - m) * h ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
    field_simp [(pow_pos hh m).ne']
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine (div_le_div_of_nonneg_right (htri.trans hcomb) hden_pos.le).trans_eq ?_
  rw [mul_pow, ← hpow]; field_simp [hd.ne', (pow_pos hh m).ne', hfac]; ring

/-- Taylor truncation error bound for `fd1Order2`:
`|fd1Order2 g t h - deriv g t| ≤ B * h^2 / 2` for `C^3` functions with `|g'''| ≤ B`. -/
theorem abs_fd1Order2_sub_deriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 3 g) (hB : ∀ s ∈ Set.Icc (t - h) (t + h), |iteratedDeriv 3 g s| ≤ B) :
    |fd1Order2 g t h - deriv g t| ≤ B * h ^ 2 / 2 := by
  have hbound := abs_three_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c1 := 1) (c0 := 0) (cm1 := -1) (denom := 2) (n := 2) (m := 1) hh (by norm_num) (by omega)
    (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_one]; field_simp [hh.ne']; ring)
  rw [← iteratedDeriv_one]
  exact (le_of_eq (by rw [fd1Order2_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

/-- Taylor truncation error bound for `fd1Order4`:
`|fd1Order4 g t h - deriv g t| ≤ 5 / 18 * B * h^4` for `C^5` functions with `|g^{(5)}| ≤ B`. -/
theorem abs_fd1Order4_sub_deriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h) (hg : ContDiff ℝ 5 g)
    (hB : ∀ s ∈ Set.Icc (t - 2 * h) (t + 2 * h), |iteratedDeriv 5 g s| ≤ B) :
    |fd1Order4 g t h - deriv g t| ≤ 5 / 18 * B * h ^ 4 := by
  have hbound := abs_five_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c2 := -1) (c1 := 8) (c0 := 0) (cm1 := -8) (cm2 := 1) (denom := 12) (n := 4) (m := 1)
    hh (by norm_num) (by omega) (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_one]; field_simp [hh.ne']; ring)
  rw [← iteratedDeriv_one]
  exact (le_of_eq (by rw [fd1Order4_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

/-- Taylor truncation error bound for `fd2Order2`:
`|fd2Order2 g t h - iteratedDeriv 2 g t| ≤ B * h^2 / 3` for `C^4` functions with
`|g^{(4)}| ≤ B`. -/
theorem abs_fd2Order2_sub_iteratedDeriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 4 g) (hB : ∀ s ∈ Set.Icc (t - h) (t + h), |iteratedDeriv 4 g s| ≤ B) :
    |fd2Order2 g t h - iteratedDeriv 2 g t| ≤ B * h ^ 2 / 3 := by
  have hbound := abs_three_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c1 := 1) (c0 := -2) (cm1 := 1) (denom := 1) (n := 3) (m := 2) hh (by norm_num) (by omega)
    (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_zero]; field_simp [hh.ne']; ring)
  exact (le_of_eq (by rw [fd2Order2_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

/-- Taylor truncation error bound for `fd2Order4`:
`|fd2Order4 g t h - iteratedDeriv 2 g t| ≤ B * h^4 / 9` for `C^6` functions with
`|g^{(6)}| ≤ B`. -/
theorem abs_fd2Order4_sub_iteratedDeriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 6 g)
    (hB : ∀ s ∈ Set.Icc (t - 2 * h) (t + 2 * h), |iteratedDeriv 6 g s| ≤ B) :
    |fd2Order4 g t h - iteratedDeriv 2 g t| ≤ B * h ^ 4 / 9 := by
  have hbound := abs_five_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c2 := -1) (c1 := 16) (c0 := -30) (cm1 := 16) (cm2 := -1) (denom := 12) (n := 5) (m := 2)
    hh (by norm_num) (by omega) (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_zero]; field_simp [hh.ne']; ring)
  exact (le_of_eq (by rw [fd2Order4_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

/-- Taylor truncation error bound for `fd3Order2`:
`|fd3Order2 g t h - iteratedDeriv 3 g t| ≤ 17 / 12 * B * h^2` for `C^5` functions with
`|g^{(5)}| ≤ B`. -/
theorem abs_fd3Order2_sub_iteratedDeriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 5 g)
    (hB : ∀ s ∈ Set.Icc (t - 2 * h) (t + 2 * h), |iteratedDeriv 5 g s| ≤ B) :
    |fd3Order2 g t h - iteratedDeriv 3 g t| ≤ 17 / 12 * B * h ^ 2 := by
  have hbound := abs_five_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c2 := 1) (c1 := -2) (c0 := 0) (cm1 := 2) (cm2 := -1) (denom := 2) (n := 4) (m := 3)
    hh (by norm_num) (by omega) (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]; field_simp [hh.ne']; ring)
  exact (le_of_eq (by rw [fd3Order2_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

/-- Taylor truncation error bound for `fd4Order2`:
`|fd4Order2 g t h - iteratedDeriv 4 g t| ≤ 17 / 15 * B * h^2` for `C^6` functions with
`|g^{(6)}| ≤ B`. -/
theorem abs_fd4Order2_sub_iteratedDeriv_le {g : ℝ → ℝ} {t h B : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 6 g)
    (hB : ∀ s ∈ Set.Icc (t - 2 * h) (t + 2 * h), |iteratedDeriv 6 g s| ≤ B) :
    |fd4Order2 g t h - iteratedDeriv 4 g t| ≤ 17 / 15 * B * h ^ 2 := by
  have hbound := abs_five_stencil_taylor_le (g := g) (t := t) (h := h) (B := B)
    (c2 := 1) (c1 := -4) (c0 := 6) (cm1 := -4) (cm2 := 1) (denom := 1) (n := 5) (m := 4)
    hh (by norm_num) (by omega) (by norm_num; exact hg) hB (by
      intro T; simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_zero]; field_simp [hh.ne']; ring)
  exact (le_of_eq (by rw [fd4Order2_apply]; ring_nf)).trans
    (hbound.trans_eq (by norm_num [Nat.factorial]; ring))

private lemma contDiff_poly_eval (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun s : ℝ ↦ p.eval s) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n
private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ p.eval s) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hcongr : deriv (fun s ↦ p.eval s) = fun s ↦ p.derivative.eval s :=
      funext fun s ↦ (Polynomial.hasDerivAt p s).deriv
    rw [hcongr, ih p.derivative]
private lemma poly_deriv_zero_of_bound {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (s : ℝ) :
    |iteratedDeriv (d + 1) (fun x ↦ p.eval x) s| ≤ 0 := by
  rw [iteratedDeriv_poly_eval, Polynomial.iterate_derivative_eq_zero (by omega),
    Polynomial.eval_zero, abs_zero]
private lemma eval_poly_neg_symm {F : ℝ → ℝ} (hneg : ∀ r, F (-r) = F r) {rhs : ℝ}
    (hpos : ∀ r : ℝ, 0 < r → |F r - rhs| ≤ 0) {h : ℝ} (hh : h ≠ 0) : F h = rhs := by
  have hpos' : ∀ r : ℝ, 0 < r → F r = rhs := fun r hr ↦ by
    have h0 := hpos r hr
    rw [abs_nonpos_iff, sub_eq_zero] at h0; exact h0
  rcases lt_or_gt_of_ne hh with hn | hp
  · rw [← hneg, hpos' (-h) (neg_pos.mpr hn)]
  · exact hpos' h hp

/-- Polynomial exactness of `fd1Order2` for polynomials of degree at most `2` (`h ≠ 0`). -/
theorem fd1Order2_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 2) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd1Order2 (fun s ↦ p.eval s) t h = p.derivative.eval t := by
  rw [← (Polynomial.hasDerivAt p t).deriv]
  exact eval_poly_neg_symm (fun r ↦ by rw [fd1Order2_apply, fd1Order2_apply]; ring_nf)
    (fun r hr ↦ (abs_fd1Order2_sub_deriv_le (t := t) hr (contDiff_poly_eval p 3)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Polynomial exactness of `fd1Order4` for polynomials of degree at most `4` (`h ≠ 0`). -/
theorem fd1Order4_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 4) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd1Order4 (fun s ↦ p.eval s) t h = p.derivative.eval t := by
  rw [← (Polynomial.hasDerivAt p t).deriv]
  exact eval_poly_neg_symm (fun r ↦ by
      rw [fd1Order4_apply, fd1Order4_apply]; simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      ring)
    (fun r hr ↦ (abs_fd1Order4_sub_deriv_le (t := t) hr (contDiff_poly_eval p 5)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Polynomial exactness of `fd2Order2` for polynomials of degree at most `3` (`h ≠ 0`). -/
theorem fd2Order2_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 3) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd2Order2 (fun s ↦ p.eval s) t h = (Polynomial.derivative^[2] p).eval t := by
  rw [← iteratedDeriv_poly_eval p 2 t]
  exact eval_poly_neg_symm (fun r ↦ by
      rw [fd2Order2_apply, fd2Order2_apply]; simp only [sub_neg_eq_add, ← sub_eq_add_neg, neg_sq]
      ring)
    (fun r hr ↦ (abs_fd2Order2_sub_iteratedDeriv_le (t := t) hr (contDiff_poly_eval p 4)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Polynomial exactness of `fd2Order4` for polynomials of degree at most `5` (`h ≠ 0`). -/
theorem fd2Order4_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 5) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd2Order4 (fun s ↦ p.eval s) t h = (Polynomial.derivative^[2] p).eval t := by
  rw [← iteratedDeriv_poly_eval p 2 t]
  exact eval_poly_neg_symm (fun r ↦ by
      rw [fd2Order4_apply, fd2Order4_apply]
      simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, neg_sq]; ring)
    (fun r hr ↦ (abs_fd2Order4_sub_iteratedDeriv_le (t := t) hr (contDiff_poly_eval p 6)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Polynomial exactness of `fd3Order2` for polynomials of degree at most `4` (`h ≠ 0`). -/
theorem fd3Order2_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 4) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd3Order2 (fun s ↦ p.eval s) t h = (Polynomial.derivative^[3] p).eval t := by
  rw [← iteratedDeriv_poly_eval p 3 t]
  exact eval_poly_neg_symm (fun r ↦ by
      rw [fd3Order2_apply, fd3Order2_apply]; simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      ring)
    (fun r hr ↦ (abs_fd3Order2_sub_iteratedDeriv_le (t := t) hr (contDiff_poly_eval p 5)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Polynomial exactness of `fd4Order2` for polynomials of degree at most `5` (`h ≠ 0`). -/
theorem fd4Order2_eval_poly {p : ℝ[X]} (hp : p.natDegree ≤ 5) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fd4Order2 (fun s ↦ p.eval s) t h = (Polynomial.derivative^[4] p).eval t := by
  rw [← iteratedDeriv_poly_eval p 4 t]
  exact eval_poly_neg_symm (fun r ↦ by
      rw [fd4Order2_apply, fd4Order2_apply]; simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      ring_nf)
    (fun r hr ↦ (abs_fd4Order2_sub_iteratedDeriv_le (t := t) hr (contDiff_poly_eval p 6)
      (fun s _ ↦ poly_deriv_zero_of_bound hp s)).trans_eq (by ring)) hh

/-- Degree-`k` time-Taylor polynomial $u_0 + \sum_{m=1}^k \frac{s^m}{m!} u_m$. -/
noncomputable def alwTimeTaylorPoly (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  u0 + ∑ m ∈ Finset.Icc 1 k, (s ^ m / (m.factorial : ℝ)) * u m
theorem alwTimeTaylorPoly_def (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) : alwTimeTaylorPoly u0 u k =
    fun s ↦ u0 + ∑ m ∈ Finset.Icc 1 k, (s ^ m / (m.factorial : ℝ)) * u m := rfl
@[grind =] theorem alwTimeTaylorPoly_apply (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    alwTimeTaylorPoly u0 u k s =
      u0 + ∑ m ∈ Finset.Icc 1 k, (s ^ m / (m.factorial : ℝ)) * u m := rfl

private lemma alwTimeTaylorPoly_eq_poly (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    alwTimeTaylorPoly u0 u k = fun s ↦ (Polynomial.C u0 +
      ∑ m ∈ Finset.Icc 1 k, Polynomial.C (u m / (m.factorial : ℝ)) * Polynomial.X ^ m).eval s := by
  ext s; simp only [alwTimeTaylorPoly_apply, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma contDiff_alwTimeTaylorPoly (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (alwTimeTaylorPoly u0 u k) := by
  rw [alwTimeTaylorPoly_eq_poly]; exact contDiff_poly_eval _ n

private lemma alwTimeTaylorPoly_one (u0 : ℝ) (u : ℕ → ℝ) (s : ℝ) :
    alwTimeTaylorPoly u0 u 1 s = u0 + s * u 1 := by
  rw [alwTimeTaylorPoly_apply]; norm_num [Nat.factorial]
private lemma alwTimeTaylorPoly_at_zero (u0 : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    alwTimeTaylorPoly u0 u k 0 = u0 := by
  rw [alwTimeTaylorPoly_apply, Finset.sum_eq_zero, add_zero]
  intro m hm; rw [zero_pow (by have := (Finset.mem_Icc.mp hm).1; omega), zero_div, zero_mul]
private lemma alwTimeTaylorPoly_two_mul (u0 : ℝ) (v : ℕ → ℝ) (c dt : ℝ) :
    alwTimeTaylorPoly u0 v 2 (0 + c * dt) =
      u0 + c * (dt * v 1) + (c ^ 2 / (2! : ℝ)) * (dt ^ 2 * v 2) := by
  rw [zero_add, alwTimeTaylorPoly_apply, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]; norm_num [Nat.factorial]; ring
private lemma alwTimeTaylorPoly_three_mul (u0 : ℝ) (v : ℕ → ℝ) (c dt : ℝ) :
    alwTimeTaylorPoly u0 v 3 (0 + c * dt) = u0 + c * (dt * v 1) +
      (c ^ 2 / (2! : ℝ)) * (dt ^ 2 * v 2) + (c ^ 3 / (3! : ℝ)) * (dt ^ 3 * v 3) := by
  rw [zero_add, alwTimeTaylorPoly_apply, show Finset.Icc 1 3 = insert 3 {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [Nat.factorial]; ring
private lemma alwTimeTaylorPoly_four_mul (u0 : ℝ) (v : ℕ → ℝ) (c dt : ℝ) :
    alwTimeTaylorPoly u0 v 4 (0 + c * dt) = u0 + c * (dt * v 1) +
      (c ^ 2 / (2! : ℝ)) * (dt ^ 2 * v 2) + (c ^ 3 / (3! : ℝ)) * (dt ^ 3 * v 3) +
      (c ^ 4 / (4! : ℝ)) * (dt ^ 4 * v 4) := by
  rw [zero_add, alwTimeTaylorPoly_apply,
    show Finset.Icc 1 4 = insert 4 (insert 3 {1, 2}) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [Nat.factorial]; ring

private lemma dt_mul_fd1Order2_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt * fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 v 1 s)) 0 dt =
      alwF1Order2 f u0 (dt * v 1) := by
  rw [fd1Order2_apply, alwF1Order2, alwTimeTaylorPoly_one, alwTimeTaylorPoly_one]
  rw [show dt * ((f (u0 + (0 + dt) * v 1) - f (u0 + (0 - dt) * v 1)) / (2 * dt)) =
      (1 / 2 : ℝ) * (f (u0 + (0 + dt) * v 1) - f (u0 + (0 - dt) * v 1)) by field_simp [hdt]]
  rw [show u0 + (0 + dt) * v 1 = u0 + dt * v 1 by ring,
    show u0 + (0 - dt) * v 1 = u0 - dt * v 1 by ring]

private lemma dt_mul_fd1Order4_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt * fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 v 1 s)) 0 dt =
      alwF1Order4 f u0 (dt * v 1) := by
  rw [fd1Order4_apply, alwF1Order4]; simp only [alwTimeTaylorPoly_one, zero_add, zero_sub]
  rw [show dt * ((-f (u0 + 2 * dt * v 1) + 8 * f (u0 + dt * v 1) -
      8 * f (u0 + -dt * v 1) + f (u0 + -(2 * dt) * v 1)) / (12 * dt)) =
      (1 / 12 : ℝ) * (-f (u0 + 2 * dt * v 1) + 8 * f (u0 + dt * v 1) -
        8 * f (u0 + -dt * v 1) + f (u0 + -(2 * dt) * v 1)) by field_simp [hdt]]
  rw [show u0 + 2 * dt * v 1 = u0 + 2 * (dt * v 1) by ring,
    show u0 + -dt * v 1 = u0 - dt * v 1 by ring,
    show u0 + -(2 * dt) * v 1 = u0 - 2 * (dt * v 1) by ring]

private lemma dt2_mul_fd2Order2_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt ^ 2 * fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 v 2 s)) 0 dt =
      alwF2Order2 f u0 (dt * v 1) (dt ^ 2 * v 2) := by
  rw [fd2Order2_apply, alwF2Order2, mul_div_cancel₀ _ (pow_ne_zero 2 hdt),
    show (0 + dt : ℝ) = 0 + 1 * dt by ring, show (0 - dt : ℝ) = 0 + (-1) * dt by ring]
  rw [show u0 + dt * v 1 + 1 / 2 * (dt ^ 2 * v 2) = alwTimeTaylorPoly u0 v 2 (0 + 1 * dt) by
      rw [alwTimeTaylorPoly_two_mul]; norm_num [Nat.factorial],
    show u0 - dt * v 1 + 1 / 2 * (dt ^ 2 * v 2) = alwTimeTaylorPoly u0 v 2 (0 + (-1) * dt) by
      rw [alwTimeTaylorPoly_two_mul]; norm_num [Nat.factorial]; ring,
    show 2 * f u0 = 2 * f (alwTimeTaylorPoly u0 v 2 0) by rw [alwTimeTaylorPoly_at_zero]]

private lemma dt2_mul_fd2Order4_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt ^ 2 * fd2Order4 (fun s ↦ f (alwTimeTaylorPoly u0 v 2 s)) 0 dt =
      alwF2Order4 f u0 (dt * v 1) (dt ^ 2 * v 2) := by
  rw [fd2Order4_apply, alwF2Order4, show (0 + dt : ℝ) = 0 + 1 * dt by ring,
    show (0 - dt : ℝ) = 0 + (-1) * dt by ring, show (0 - 2 * dt : ℝ) = 0 + (-2) * dt by ring]
  rw [show u0 + 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) =
      alwTimeTaylorPoly u0 v 2 (0 + 2 * dt) by rw [alwTimeTaylorPoly_two_mul],
    show u0 + dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) = alwTimeTaylorPoly u0 v 2 (0 + 1 * dt) by
      rw [alwTimeTaylorPoly_two_mul]; ring,
    show u0 - dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) = alwTimeTaylorPoly u0 v 2 (0 + (-1) * dt) by
      rw [alwTimeTaylorPoly_two_mul]; ring,
    show u0 - 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) =
      alwTimeTaylorPoly u0 v 2 (0 + (-2) * dt) by rw [alwTimeTaylorPoly_two_mul]; ring,
    show 30 * f u0 = 30 * f (alwTimeTaylorPoly u0 v 2 0) by rw [alwTimeTaylorPoly_at_zero]]
  field_simp [pow_ne_zero 2 hdt]

private lemma dt3_mul_fd3Order2_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt ^ 3 * fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 v 3 s)) 0 dt =
      alwF3Order2 f u0 (dt * v 1) (dt ^ 2 * v 2) (dt ^ 3 * v 3) := by
  rw [fd3Order2_apply, alwF3Order2, show (0 + dt : ℝ) = 0 + 1 * dt by ring,
    show (0 - dt : ℝ) = 0 + (-1) * dt by ring, show (0 - 2 * dt : ℝ) = 0 + (-2) * dt by ring]
  rw [show u0 + 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) + 2 ^ 3 / ↑3! * (dt ^ 3 * v 3) =
      alwTimeTaylorPoly u0 v 3 (0 + 2 * dt) by rw [alwTimeTaylorPoly_three_mul],
    show u0 + dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) + 1 / ↑3! * (dt ^ 3 * v 3) =
      alwTimeTaylorPoly u0 v 3 (0 + 1 * dt) by rw [alwTimeTaylorPoly_three_mul]; ring,
    show u0 - dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) - 1 / ↑3! * (dt ^ 3 * v 3) =
      alwTimeTaylorPoly u0 v 3 (0 + (-1) * dt) by rw [alwTimeTaylorPoly_three_mul]; ring,
    show u0 - 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) - 2 ^ 3 / ↑3! * (dt ^ 3 * v 3) =
      alwTimeTaylorPoly u0 v 3 (0 + (-2) * dt) by rw [alwTimeTaylorPoly_three_mul]; ring]
  field_simp [pow_ne_zero 3 hdt]

private lemma dt4_mul_fd4Order2_eq (f : ℝ → ℝ) (u0 : ℝ) (v : ℕ → ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dt ^ 4 * fd4Order2 (fun s ↦ f (alwTimeTaylorPoly u0 v 4 s)) 0 dt =
      alwF4Order2 f u0 (dt * v 1) (dt ^ 2 * v 2) (dt ^ 3 * v 3) (dt ^ 4 * v 4) := by
  rw [fd4Order2_apply, alwF4Order2, mul_div_cancel₀ _ (pow_ne_zero 4 hdt),
    show (0 + dt : ℝ) = 0 + 1 * dt by ring, show (0 - dt : ℝ) = 0 + (-1) * dt by ring,
    show (0 - 2 * dt : ℝ) = 0 + (-2) * dt by ring]
  rw [show u0 + 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) + 2 ^ 3 / ↑3! * (dt ^ 3 * v 3) +
      2 ^ 4 / ↑4! * (dt ^ 4 * v 4) = alwTimeTaylorPoly u0 v 4 (0 + 2 * dt) by
      rw [alwTimeTaylorPoly_four_mul],
    show u0 + dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) + 1 / ↑3! * (dt ^ 3 * v 3) +
      1 / ↑4! * (dt ^ 4 * v 4) = alwTimeTaylorPoly u0 v 4 (0 + 1 * dt) by
      rw [alwTimeTaylorPoly_four_mul]; ring,
    show u0 - dt * v 1 + 1 / ↑2! * (dt ^ 2 * v 2) - 1 / ↑3! * (dt ^ 3 * v 3) +
      1 / ↑4! * (dt ^ 4 * v 4) = alwTimeTaylorPoly u0 v 4 (0 + (-1) * dt) by
      rw [alwTimeTaylorPoly_four_mul]; ring,
    show u0 - 2 * (dt * v 1) + 2 ^ 2 / ↑2! * (dt ^ 2 * v 2) - 2 ^ 3 / ↑3! * (dt ^ 3 * v 3) +
      2 ^ 4 / ↑4! * (dt ^ 4 * v 4) = alwTimeTaylorPoly u0 v 4 (0 + (-2) * dt) by
      rw [alwTimeTaylorPoly_four_mul]; ring,
    show 6 * f u0 = 6 * f (alwTimeTaylorPoly u0 v 4 0) by rw [alwTimeTaylorPoly_at_zero]]

/-- Bridge identity (`N = 1`): when `alwN1SolDerivs ξ dx dt f u 1 j = dt * v 1` (`dt ≠ 0`),
`alwN1TimeAvgFlux` equals the `dt`-scaled `fd1Order2` time-average. -/
theorem alwN1TimeAvgFlux_eq_fd {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (hdt : dt ≠ 0)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (v : ℕ → ℝ)
    (hv1 : alwN1SolDerivs ξ dx dt f u 1 j = dt * v 1) : alwN1TimeAvgFlux ξ dx dt f u j = f (u j) +
      (1 / 2 : ℝ) * (dt * fd1Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 1 s)) 0 dt) := by
  rw [alwN1TimeAvgFlux_apply]; change f (u j) + (1 / 2 : ℝ) * alwF1Order2 f (u j) _ = _
  rw [hv1, dt_mul_fd1Order2_eq f (u j) v hdt]

/-- Bridge identity (`N = 2`): when `alwN2SolDerivs` matches `dt^m * v m` (`dt ≠ 0`),
`alwN2TimeAvgFlux` equals the `dt`-scaled `fd1Order2`/`fd2Order2` time-average. -/
theorem alwN2TimeAvgFlux_eq_fd {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (hdt : dt ≠ 0)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (v : ℕ → ℝ)
    (hv1 : alwN2SolDerivs ξ dx dt f u 1 j = dt * v 1)
    (hv2 : alwN2SolDerivs ξ dx dt f u 2 j = dt ^ 2 * v 2) :
    alwN2TimeAvgFlux ξ dx dt f u j =
      f (u j) + (1 / 2 : ℝ) * (dt * fd1Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 1 s)) 0 dt) +
        (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 2 s)) 0 dt) := by
  rw [alwN2TimeAvgFlux_apply]
  change f (u j) + (1 / 2 : ℝ) * alwF1Order2 f (u j) _ +
      (1 / 6 : ℝ) * alwF2Order2 f (u j) _ _ = _
  rw [hv1, hv2, dt_mul_fd1Order2_eq f (u j) v hdt, dt2_mul_fd2Order2_eq f (u j) v hdt]

/-- Bridge identity (`N = 3`): when `alwN3SolDerivs` matches `dt^m * v m` (`dt ≠ 0`),
`alwN3TimeAvgFlux` equals the `dt`-scaled `fd1Order4`/`fd2Order2`/`fd3Order2` time-average. -/
theorem alwN3TimeAvgFlux_eq_fd {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (hdt : dt ≠ 0)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (v : ℕ → ℝ)
    (hv1 : alwN3SolDerivs ξ dx dt f u 1 j = dt * v 1)
    (hv2 : alwN3SolDerivs ξ dx dt f u 2 j = dt ^ 2 * v 2)
    (hv3 : alwN3SolDerivs ξ dx dt f u 3 j = dt ^ 3 * v 3) :
    alwN3TimeAvgFlux ξ dx dt f u j = f (u j) +
      (1 / 2 : ℝ) * (dt * fd1Order4 (fun s ↦ f (alwTimeTaylorPoly (u j) v 1 s)) 0 dt) +
      (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 2 s)) 0 dt) +
      (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 3 s)) 0 dt) := by
  rw [alwN3TimeAvgFlux_apply]
  change f (u j) + (1 / 2 : ℝ) * alwF1Order4 f (u j) _ +
      (1 / 6 : ℝ) * alwF2Order2 f (u j) _ _ + (1 / 24 : ℝ) * alwF3Order2 f (u j) _ _ _ = _
  rw [hv1, hv2, hv3, dt_mul_fd1Order4_eq f (u j) v hdt, dt2_mul_fd2Order2_eq f (u j) v hdt,
    dt3_mul_fd3Order2_eq f (u j) v hdt]

/-- Bridge identity (`N = 4`): when `alwN4SolDerivs` matches `dt^m * v m` (`dt ≠ 0`),
`alwN4TimeAvgFlux` equals the `dt`-scaled `fd1Order4`/`fd2Order4`/`fd3Order2`/`fd4Order2`
time-average. -/
theorem alwN4TimeAvgFlux_eq_fd {N : ℕ} (ξ : Fin (N + 1) → ℝ) (dx dt : ℝ) (hdt : dt ≠ 0)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (v : ℕ → ℝ)
    (hv1 : alwN4SolDerivs ξ dx dt f u 1 j = dt * v 1)
    (hv2 : alwN4SolDerivs ξ dx dt f u 2 j = dt ^ 2 * v 2)
    (hv3 : alwN4SolDerivs ξ dx dt f u 3 j = dt ^ 3 * v 3)
    (hv4 : alwN4SolDerivs ξ dx dt f u 4 j = dt ^ 4 * v 4) :
    alwN4TimeAvgFlux ξ dx dt f u j = f (u j) +
      (1 / 2 : ℝ) * (dt * fd1Order4 (fun s ↦ f (alwTimeTaylorPoly (u j) v 1 s)) 0 dt) +
      (1 / 6 : ℝ) * (dt ^ 2 * fd2Order4 (fun s ↦ f (alwTimeTaylorPoly (u j) v 2 s)) 0 dt) +
      (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 3 s)) 0 dt) +
      (1 / 120 : ℝ) * (dt ^ 4 * fd4Order2 (fun s ↦ f (alwTimeTaylorPoly (u j) v 4 s)) 0 dt) := by
  rw [alwN4TimeAvgFlux_apply]
  change f (u j) + (1 / 2 : ℝ) * alwF1Order4 f (u j) _ +
      (1 / 6 : ℝ) * alwF2Order4 f (u j) _ _ + (1 / 24 : ℝ) * alwF3Order2 f (u j) _ _ _ +
      (1 / 120 : ℝ) * alwF4Order2 f (u j) _ _ _ _ = _
  rw [hv1, hv2, hv3, hv4, dt_mul_fd1Order4_eq f (u j) v hdt, dt2_mul_fd2Order4_eq f (u j) v hdt,
    dt3_mul_fd3Order2_eq f (u j) v hdt, dt4_mul_fd4Order2_eq f (u j) v hdt]

private lemma iteratedDeriv_alwTimeTaylorPoly_zero (u0 : ℝ) (u : ℕ → ℝ) {k j : ℕ}
    (hk : j ≤ k) : iteratedDeriv j (alwTimeTaylorPoly u0 u k) 0 = if j = 0 then u0 else u j := by
  rw [alwTimeTaylorPoly_eq_poly, iteratedDeriv_poly_eval]
  set p : ℝ[X] := Polynomial.C u0 +
    ∑ m ∈ Finset.Icc 1 k, Polynomial.C (u m / (m.factorial : ℝ)) * Polynomial.X ^ m
  have hp_eval : (Polynomial.derivative^[j] p).eval 0 = (j.factorial : ℝ) * p.coeff j := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, mul_comm]
  rw [hp_eval]
  have hcoeff : p.coeff j = if j = 0 then u0 else u j / (j.factorial : ℝ) := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj0
    · subst hj0
      have h0 : ∀ m ∈ Finset.Icc 1 k, m ≠ 0 := fun m hm ↦ by
        have := (Finset.mem_Icc.mp hm).1; omega
      rw [Finset.sum_eq_zero fun m hm ↦ by simp [(h0 m hm).symm]]; simp
    · have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hk⟩
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hj_mem h)]
      simp
  rw [hcoeff]; split_ifs with hj0
  · subst hj0; norm_num
  · have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac]

private lemma iteratedDeriv_comp_alwTimeTaylorPoly_eq {f : ℝ → ℝ} (m k : ℕ)
    (hf : ContDiff ℝ (k : WithTop ℕ∞) f) (u0 : ℝ) (u : ℕ → ℝ) (hm : m ≤ k) :
    iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u m s)) 0 =
      iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0 := by
  have hf_at : ContDiffAt ℝ (m : ℕ∞ω) f u0 := hf.contDiffAt.of_le (by exact_mod_cast hm)
  have h0m : alwTimeTaylorPoly u0 u m 0 = u0 := alwTimeTaylorPoly_at_zero u0 u m
  have h0k : alwTimeTaylorPoly u0 u k 0 = u0 := alwTimeTaylorPoly_at_zero u0 u k
  have hfm : ContDiffAt ℝ (m : ℕ∞ω) f (alwTimeTaylorPoly u0 u m 0) := by rw [h0m]; exact hf_at
  have hfk : ContDiffAt ℝ (m : ℕ∞ω) f (alwTimeTaylorPoly u0 u k 0) := by rw [h0k]; exact hf_at
  change iteratedDeriv m (f ∘ alwTimeTaylorPoly u0 u m) 0 =
    iteratedDeriv m (f ∘ alwTimeTaylorPoly u0 u k) 0
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hfm
      ((contDiff_alwTimeTaylorPoly u0 u m _).contDiffAt) le_rfl,
    iteratedDeriv_comp_eq_sum_orderedFinpartition hfk
      ((contDiff_alwTimeTaylorPoly u0 u k _).contDiffAt) le_rfl]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [h0m, h0k]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpart : c.partSize j ≤ m := c.partSize_le j
  rw [iteratedDeriv_alwTimeTaylorPoly_zero u0 u hpart,
    iteratedDeriv_alwTimeTaylorPoly_zero u0 u (hpart.trans hm)]

private lemma exists_bound_iteratedDeriv_comp_taylor {f : ℝ → ℝ} {d : ℕ}
    (hf : ContDiff ℝ (d : WithTop ℕ∞) f) (u0 : ℝ) (u : ℕ → ℝ) (m : ℕ) :
    ∃ B ≥ 0, ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv d (fun t ↦ f (alwTimeTaylorPoly u0 u m t)) s| ≤ B := by
  have hg : ContDiff ℝ (d : WithTop ℕ∞) (fun t ↦ f (alwTimeTaylorPoly u0 u m t)) :=
    hf.comp (contDiff_alwTimeTaylorPoly u0 u m _)
  have hcont : Continuous fun s ↦ |iteratedDeriv d (fun t ↦ f (alwTimeTaylorPoly u0 u m t)) s| :=
    (hg.continuous_iteratedDeriv' d).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun s hs ↦ ?_⟩
  have hsb := hB s hs; rw [Real.norm_eq_abs, abs_abs] at hsb; exact hsb.trans (le_max_left B 0)

private lemma icc_sub_one_subset {dt : ℝ} (hdt : dt ∈ Set.Ioc (0 : ℝ) 1) :
    Set.Icc (0 - dt) (0 + dt) ⊆ Set.Icc (-2 : ℝ) 2 := fun _ hs ↦
  ⟨by linarith [hs.1, hdt.2], by linarith [hs.2, hdt.2]⟩

private lemma icc_sub_two_subset {dt : ℝ} (hdt : dt ∈ Set.Ioc (0 : ℝ) 1) :
    Set.Icc (0 - 2 * dt) (0 + 2 * dt) ⊆ Set.Icc (-2 : ℝ) 2 := fun _ hs ↦
  ⟨by linarith [hs.1, hdt.2], by linarith [hs.2, hdt.2]⟩

private lemma abs_coeff_pow_err_le {c dt err M : ℝ} {k p N : ℕ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hdt : dt ∈ Set.Ioc (0 : ℝ) 1) (hkp : N + 1 ≤ k + p)
    (herr : |err| ≤ M * dt ^ p) : |(c * dt ^ k) * err| ≤ (c * M) * dt ^ (N + 1) := by
  have hdt0 : 0 ≤ dt := hdt.1.le
  rw [abs_mul, abs_of_nonneg (mul_nonneg hc (pow_nonneg hdt0 k))]
  calc (c * dt ^ k) * |err| ≤ (c * dt ^ k) * (M * dt ^ p) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ = (c * M) * dt ^ (k + p) := by rw [pow_add]; ring
    _ ≤ (c * M) * dt ^ (N + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdt0 hdt.2 hkp) (by positivity)

private lemma stage_fd1Order2_err_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (u0 : ℝ) (u : ℕ → ℝ)
    {k N : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) (hN : N ≤ 2) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * dt ^ 1) * (fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
          deriv (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0)| ≤ C * dt ^ (N + 1) := by
  have hf3 : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) f := by norm_num; exact hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedDeriv_comp_taylor hf3 u0 u 1
  refine ⟨B / 4, by positivity, fun dt hdt ↦ ?_⟩
  have herr := abs_fd1Order2_sub_deriv_le (g := fun s ↦ f (alwTimeTaylorPoly u0 u 1 s))
    (t := 0) (h := dt) (B := B) hdt.1 (hf.comp (contDiff_alwTimeTaylorPoly u0 u 1 _))
    (fun s hs ↦ hB s (icc_sub_one_subset hdt hs))
  have hd : deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 =
      deriv (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0 := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one]
    exact iteratedDeriv_comp_alwTimeTaylorPoly_eq 1 k (hf.of_le (by exact_mod_cast hk3)) u0 u hk
  rw [← hd]
  exact (abs_coeff_pow_err_le (c := 1 / 2) (k := 1) (p := 2) (N := N) (M := B / 2)
    (by norm_num) (by positivity) hdt (by omega) (herr.trans_eq (by ring))).trans_eq (by ring)

private lemma stage_fd1Order4_err_le {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (u0 : ℝ) (u : ℕ → ℝ)
    {k N : ℕ} (hk : 1 ≤ k) (hk5 : k ≤ 5) (hN : N ≤ 4) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |((1 / 2 : ℝ) * dt ^ 1) * (fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
          deriv (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0)| ≤ C * dt ^ (N + 1) := by
  have hf5 : ContDiff ℝ ((5 : ℕ) : WithTop ℕ∞) f := by norm_num; exact hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedDeriv_comp_taylor hf5 u0 u 1
  refine ⟨5 / 36 * B, by positivity, fun dt hdt ↦ ?_⟩
  have herr := abs_fd1Order4_sub_deriv_le (g := fun s ↦ f (alwTimeTaylorPoly u0 u 1 s))
    (t := 0) (h := dt) (B := B) hdt.1 (hf.comp (contDiff_alwTimeTaylorPoly u0 u 1 _))
    (fun s hs ↦ hB s (icc_sub_two_subset hdt hs))
  have hd : deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 =
      deriv (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0 := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one]
    exact iteratedDeriv_comp_alwTimeTaylorPoly_eq 1 k (hf.of_le (by exact_mod_cast hk5)) u0 u hk
  rw [← hd]
  exact (abs_coeff_pow_err_le (c := 1 / 2) (k := 1) (p := 4) (N := N) (M := 5 / 18 * B)
    (by norm_num) (by positivity) hdt (by omega) (herr.trans_eq (by ring))).trans_eq (by ring)

private lemma stage_fd2Order2_err_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (u0 : ℝ) (u : ℕ → ℝ)
    {k N : ℕ} (hk : 2 ≤ k) (hk4 : k ≤ 4) (hN : N ≤ 3) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |((1 / 6 : ℝ) * dt ^ 2) * (fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt -
          iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0)| ≤ C * dt ^ (N + 1) := by
  have hf4 : ContDiff ℝ ((4 : ℕ) : WithTop ℕ∞) f := by norm_num; exact hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedDeriv_comp_taylor hf4 u0 u 2
  refine ⟨B / 18, by positivity, fun dt hdt ↦ ?_⟩
  have herr := abs_fd2Order2_sub_iteratedDeriv_le (g := fun s ↦ f (alwTimeTaylorPoly u0 u 2 s))
    (t := 0) (h := dt) (B := B) hdt.1 (hf.comp (contDiff_alwTimeTaylorPoly u0 u 2 _))
    (fun s hs ↦ hB s (icc_sub_one_subset hdt hs))
  have hd : iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 =
      iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0 :=
    iteratedDeriv_comp_alwTimeTaylorPoly_eq 2 k (hf.of_le (by exact_mod_cast hk4)) u0 u hk
  rw [← hd]
  exact (abs_coeff_pow_err_le (c := 1 / 6) (k := 2) (p := 2) (N := N) (M := B / 3)
    (by norm_num) (by positivity) hdt (by omega) (herr.trans_eq (by ring))).trans_eq (by ring)

private lemma stage_fd3Order2_err_le {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (u0 : ℝ) (u : ℕ → ℝ)
    {k N : ℕ} (hk : 3 ≤ k) (hk5 : k ≤ 5) (hN : N ≤ 4) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |((1 / 24 : ℝ) * dt ^ 3) * (fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt -
          iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0)| ≤ C * dt ^ (N + 1) := by
  have hf5 : ContDiff ℝ ((5 : ℕ) : WithTop ℕ∞) f := by norm_num; exact hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedDeriv_comp_taylor hf5 u0 u 3
  refine ⟨17 / 288 * B, by positivity, fun dt hdt ↦ ?_⟩
  have herr := abs_fd3Order2_sub_iteratedDeriv_le (g := fun s ↦ f (alwTimeTaylorPoly u0 u 3 s))
    (t := 0) (h := dt) (B := B) hdt.1 (hf.comp (contDiff_alwTimeTaylorPoly u0 u 3 _))
    (fun s hs ↦ hB s (icc_sub_two_subset hdt hs))
  have hd : iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 =
      iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u k s)) 0 :=
    iteratedDeriv_comp_alwTimeTaylorPoly_eq 3 k (hf.of_le (by exact_mod_cast hk5)) u0 u hk
  rw [← hd]
  exact (abs_coeff_pow_err_le (c := 1 / 24) (k := 3) (p := 2) (N := N) (M := 17 / 12 * B)
    (by norm_num) (by positivity) hdt (by omega) (herr.trans_eq (by ring))).trans_eq (by ring)

private lemma sum_taylor_two (f : ℝ → ℝ) (u0 : ℝ) (u : ℕ → ℝ) (dt : ℝ) :
    ∑ m ∈ Finset.range 2, (dt ^ m / ((m + 1).factorial : ℝ)) *
        iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 =
      f u0 + (1 / 2 : ℝ) * dt * deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one,
    alwTimeTaylorPoly_at_zero]; ring
private lemma sum_taylor_three (f : ℝ → ℝ) (u0 : ℝ) (u : ℕ → ℝ) (dt : ℝ) :
    ∑ m ∈ Finset.range 3, (dt ^ m / ((m + 1).factorial : ℝ)) *
        iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 =
      f u0 + (1 / 2 : ℝ) * dt * deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 +
        (1 / 6 : ℝ) * dt ^ 2 * iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one,
    alwTimeTaylorPoly_at_zero]; ring
private lemma sum_taylor_four (f : ℝ → ℝ) (u0 : ℝ) (u : ℕ → ℝ) (dt : ℝ) :
    ∑ m ∈ Finset.range 4, (dt ^ m / ((m + 1).factorial : ℝ)) *
        iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 =
      f u0 + (1 / 2 : ℝ) * dt * deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 +
        (1 / 6 : ℝ) * dt ^ 2 * iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 +
        (1 / 24 : ℝ) * dt ^ 3 * iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one,
    alwTimeTaylorPoly_at_zero]; ring
private lemma sum_taylor_five (f : ℝ → ℝ) (u0 : ℝ) (u : ℕ → ℝ) (dt : ℝ) :
    ∑ m ∈ Finset.range 5, (dt ^ m / ((m + 1).factorial : ℝ)) *
        iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 =
      f u0 + (1 / 2 : ℝ) * dt * deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 +
        (1 / 6 : ℝ) * dt ^ 2 * iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 +
        (1 / 24 : ℝ) * dt ^ 3 * iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 +
        (1 / 120 : ℝ) * dt ^ 4 * iteratedDeriv 4 (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one,
    alwTimeTaylorPoly_at_zero]; ring

/-- Exact Taylor accuracy (`O(dt^2)`) of the `N = 1` ALW finite-difference stencil applied to
`alwTimeTaylorPoly`. -/
theorem alwN1TimeAvgFlux_taylor_accuracy {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (u0 : ℝ) (u : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |(f u0 + (1 / 2 : ℝ) * (dt * fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt)) -
          ∑ m ∈ Finset.range 2, (dt ^ m / ((m + 1).factorial : ℝ)) *
            iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0| ≤ C * dt ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := stage_fd1Order2_err_le hf u0 u (k := 1) (N := 1) le_rfl (by omega)
    (by omega)
  refine ⟨C1, hC1, fun dt hdt ↦ ?_⟩
  rw [sum_taylor_two, show (f u0 + (1 / 2 : ℝ) * (dt * fd1Order2 _ 0 dt)) - _ =
      ((1 / 2 : ℝ) * dt ^ 1) * (fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
        deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0) by ring]
  exact h1 dt hdt

/-- Exact Taylor accuracy (`O(dt^3)`) of the `N = 2` ALW finite-difference stencils applied to
`alwTimeTaylorPoly`. -/
theorem alwN2TimeAvgFlux_taylor_accuracy {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (u0 : ℝ) (u : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |(f u0 + (1 / 2 : ℝ) * (dt * fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt) +
            (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt)) -
          ∑ m ∈ Finset.range 3, (dt ^ m / ((m + 1).factorial : ℝ)) *
            iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0| ≤ C * dt ^ 3 := by
  obtain ⟨C1, hC1, h1⟩ := stage_fd1Order2_err_le (hf.of_le (by norm_num)) u0 u (k := 2) (N := 2)
    (by omega) (by omega) (by omega)
  obtain ⟨C2, hC2, h2⟩ := stage_fd2Order2_err_le hf u0 u (k := 2) (N := 2) le_rfl (by omega)
    (by omega)
  refine ⟨C1 + C2, by positivity, fun dt hdt ↦ ?_⟩
  rw [sum_taylor_three, show (f u0 + (1 / 2 : ℝ) * (dt * fd1Order2 _ 0 dt) +
        (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 _ 0 dt)) - _ =
      ((1 / 2 : ℝ) * dt ^ 1) * (fd1Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
          deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0) +
        ((1 / 6 : ℝ) * dt ^ 2) * (fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt -
          iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (h1 dt hdt) (h2 dt hdt))).trans_eq (by ring)

/-- Exact Taylor accuracy (`O(dt^4)`) of the `N = 3` ALW finite-difference stencils applied to
`alwTimeTaylorPoly`. -/
theorem alwN3TimeAvgFlux_taylor_accuracy {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (u0 : ℝ) (u : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |(f u0 + (1 / 2 : ℝ) * (dt * fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt) +
            (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt) +
            (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt)) -
          ∑ m ∈ Finset.range 4, (dt ^ m / ((m + 1).factorial : ℝ)) *
            iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0| ≤ C * dt ^ 4 := by
  obtain ⟨C1, hC1, h1⟩ := stage_fd1Order4_err_le hf u0 u (k := 3) (N := 3) (by omega) (by omega)
    (by omega)
  obtain ⟨C2, hC2, h2⟩ := stage_fd2Order2_err_le (hf.of_le (by norm_num)) u0 u (k := 3) (N := 3)
    (by omega) (by omega) (by omega)
  obtain ⟨C3, hC3, h3⟩ := stage_fd3Order2_err_le hf u0 u (k := 3) (N := 3) le_rfl (by omega)
    (by omega)
  refine ⟨C1 + C2 + C3, by positivity, fun dt hdt ↦ ?_⟩
  rw [sum_taylor_four, show (f u0 + (1 / 2 : ℝ) * (dt * fd1Order4 _ 0 dt) +
        (1 / 6 : ℝ) * (dt ^ 2 * fd2Order2 _ 0 dt) +
        (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 _ 0 dt)) - _ =
      ((1 / 2 : ℝ) * dt ^ 1) * (fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
          deriv (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0) +
        ((1 / 6 : ℝ) * dt ^ 2) * (fd2Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt -
          iteratedDeriv 2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0) +
        ((1 / 24 : ℝ) * dt ^ 3) * (fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt -
          iteratedDeriv 3 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h1 dt hdt)
    (h2 dt hdt))) (h3 dt hdt))).trans_eq (by ring)

/-- Exact Taylor accuracy (`O(dt^5)`) of the `N = 4` ALW finite-difference stencils applied to
`alwTimeTaylorPoly`. -/
theorem alwN4TimeAvgFlux_taylor_accuracy {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (u0 : ℝ) (u : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Ioc (0 : ℝ) 1,
      |(f u0 + (1 / 2 : ℝ) * (dt * fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt) +
            (1 / 6 : ℝ) * (dt ^ 2 * fd2Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)) 0 dt) +
            (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt) +
            (1 / 120 : ℝ) * (dt ^ 4 * fd4Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0 dt)) -
          ∑ m ∈ Finset.range 5, (dt ^ m / ((m + 1).factorial : ℝ)) *
            iteratedDeriv m (fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)) 0| ≤ C * dt ^ 5 := by
  have hf6 : ContDiff ℝ ((6 : ℕ) : WithTop ℕ∞) f := by norm_num; exact hf
  obtain ⟨C1, hC1, h1⟩ := stage_fd1Order4_err_le (hf.of_le (by norm_num)) u0 u (k := 4) (N := 4)
    (by omega) (by omega) le_rfl
  obtain ⟨C3, hC3, h3⟩ := stage_fd3Order2_err_le (hf.of_le (by norm_num)) u0 u (k := 4) (N := 4)
    (by omega) (by omega) le_rfl
  obtain ⟨B2, hB2_0, hB2⟩ := exists_bound_iteratedDeriv_comp_taylor hf6 u0 u 2
  obtain ⟨B4, hB4_0, hB4⟩ := exists_bound_iteratedDeriv_comp_taylor hf6 u0 u 4
  refine ⟨C1 + B2 / 54 + C3 + 17 / 1800 * B4, by positivity, fun dt hdt ↦ ?_⟩
  let g2 := fun s ↦ f (alwTimeTaylorPoly u0 u 2 s)
  let g4 := fun s ↦ f (alwTimeTaylorPoly u0 u 4 s)
  have h2 := abs_fd2Order4_sub_iteratedDeriv_le (g := g2) (t := 0) (h := dt) (B := B2) hdt.1
    (hf.comp (contDiff_alwTimeTaylorPoly u0 u 2 _)) (fun s hs ↦ hB2 s (icc_sub_two_subset hdt hs))
  have h4 := abs_fd4Order2_sub_iteratedDeriv_le (g := g4) (t := 0) (h := dt) (B := B4) hdt.1
    (hf.comp (contDiff_alwTimeTaylorPoly u0 u 4 _)) (fun s hs ↦ hB4 s (icc_sub_two_subset hdt hs))
  have hd2 : iteratedDeriv 2 g2 0 = iteratedDeriv 2 g4 0 :=
    iteratedDeriv_comp_alwTimeTaylorPoly_eq 2 4 (hf.of_le (by norm_num)) u0 u (by omega)
  rw [sum_taylor_five, show (f u0 + (1 / 2 : ℝ) * (dt * fd1Order4 _ 0 dt) +
        (1 / 6 : ℝ) * (dt ^ 2 * fd2Order4 g2 0 dt) + (1 / 24 : ℝ) * (dt ^ 3 * fd3Order2 _ 0 dt) +
        (1 / 120 : ℝ) * (dt ^ 4 * fd4Order2 g4 0 dt)) - _ =
      ((1 / 2 : ℝ) * dt ^ 1) * (fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
          deriv g4 0) +
        ((1 / 6 : ℝ) * dt ^ 2) * (fd2Order4 g2 0 dt - iteratedDeriv 2 g2 0) +
        ((1 / 24 : ℝ) * dt ^ 3) * (fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt -
          iteratedDeriv 3 g4 0) +
        ((1 / 120 : ℝ) * dt ^ 4) * (fd4Order2 g4 0 dt - iteratedDeriv 4 g4 0) by rw [hd2]; ring]
  have hb2 := abs_coeff_pow_err_le (c := 1 / 6) (k := 2) (p := 4) (N := 4) (M := B2 / 9)
    (by norm_num) (by positivity) hdt (by omega) (h2.trans_eq (by ring))
  have hb4 := abs_coeff_pow_err_le (c := 1 / 120) (k := 4) (p := 2) (N := 4) (M := 17 / 15 * B4)
    (by norm_num) (by positivity) hdt (by omega) (h4.trans_eq (by ring))
  have htri := abs_four_term_combo_le 1 1 1 1
    (((1 / 2 : ℝ) * dt ^ 1) * (fd1Order4 (fun s ↦ f (alwTimeTaylorPoly u0 u 1 s)) 0 dt -
      deriv g4 0))
    (((1 / 6 : ℝ) * dt ^ 2) * (fd2Order4 g2 0 dt - iteratedDeriv 2 g2 0))
    (((1 / 24 : ℝ) * dt ^ 3) * (fd3Order2 (fun s ↦ f (alwTimeTaylorPoly u0 u 3 s)) 0 dt -
      iteratedDeriv 3 g4 0))
    (((1 / 120 : ℝ) * dt ^ 4) * (fd4Order2 g4 0 dt - iteratedDeriv 4 g4 0))
  simp only [one_mul, abs_one] at htri
  exact (htri.trans (add_le_add (add_le_add (add_le_add (h1 dt hdt) hb2) (h3 dt hdt))
    hb4)).trans_eq (by ring)

end FiniteDifferenceAccuracy

/-! ### 4. Concrete Non-Vacuity Witness on Gauss–Legendre Nodes -/

section Witnesses

/-- Non-vacuity witness on `2`-point Gauss–Legendre nodes (`N = 1`) for linear advection
`f(u) = 2 * u` with `u = ![1, 3]`, `dx = 1`, `dt = 1 / 4`: the exact ALW nodal time-averaged
solution and flux satisfy `alwN1TimeAvgFlux = 2 • alwN1TimeAvgSol`. -/
theorem alw_gl1_linear_witness :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let u : Fin 2 → ℝ := ![1, 3]
    alwN1TimeAvgFlux ξ 1 (1 / 4) (fun v ↦ 2 * v) u =
      (2 : ℝ) • alwN1TimeAvgSol ξ 1 (1 / 4) (fun v ↦ 2 * v) u :=
  alwN1TimeAvgFlux_linear _ 1 (1 / 4) 2 ![1, 3]

end Witnesses

end Papers.arxiv_2207_02954
