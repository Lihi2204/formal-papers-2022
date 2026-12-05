module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12143.GridSpace
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.OperatorSchemes
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Directional Difference Operators, Elliptic Grid Coercivity, and Two-Level Weighted Stability

This module formalizes the spatial finite-difference operators, summation-by-parts energy
identities, semidiscrete Cauchy evolution problem, and unconditional two-level weighted stability
theory on the cell-centered rectangular grid space `GridH`, proved strictly under standard Lean
axioms:

- **Directional and total elliptic grid operators**: variable-coefficient cell-centered
  directional difference operators `gridDirOpX` ($A^{(1)}$) and `gridDirOpY` ($A^{(2)}$) with
  homogeneous Neumann boundary conditions on `GridH`, interior and boundary stencil branch
  characterizations, total elliptic operator `gridEllipticOp` ($A = A^{(1)} + A^{(2)}$), and exact
  specialization at constant coefficients to `Matrix.neumannLaplacian1D`.
- **Summation by parts, self-adjointness, coercivity, and operator norm bounds**: discrete
  summation-by-parts bilinear identities `inner_gridDirOpX` and `inner_gridDirOpY`, symmetry and
  self-adjointness of $A^{(1)}$, $A^{(2)}$, and $A$, coercivity bounds $A^{(d)} \ge \tfrac{1}{2}
  c_1 I$ and $A \ge c_1 I$ with invertibility for $c_1 > 0$, and sharp pointwise maximum-norm and
  $L^2$ operator-norm upper bounds under bounded coefficients $|k(x)| \le k_2$ and
  $|c(x)| \le c_2$.
- **Semidiscrete Cauchy problem and two-level weighted scheme**: semidiscrete evolution predicate
  `IsSemidiscreteCauchySolution`, continuous energy stability `semidiscrete_energy_bound` and
  `gridEllipticOp_semidiscrete_energy_bound`, weighted source `weightedTimeSource`, two-level
  weighted scheme `IsGridTwoLevelScheme`, Samarskii canonical equivalence
  `gridTwoLevel_canonical_iff`, unconditional energy stability `thm_one_twoLevel_stability`, and
  unique step-system solvability via `twoLevelStepRhs`.

## Main declarations

* `Papers.arxiv_2206_12143.gridDirOpXFun`, `Papers.arxiv_2206_12143.gridDirOpYFun`,
  `Papers.arxiv_2206_12143.gridDirOpX`, `Papers.arxiv_2206_12143.gridDirOpY`,
  `Papers.arxiv_2206_12143.gridEllipticOp`
* `Papers.arxiv_2206_12143.gridDirOpXFun_interior`, `gridDirOpXFun_left_boundary`,
  `gridDirOpXFun_right_boundary`, `gridDirOpYFun_interior`, `gridDirOpYFun_bottom_boundary`,
  `gridDirOpYFun_top_boundary`
* `Papers.arxiv_2206_12143.inner_gridDirOpX`, `inner_gridDirOpY`, `gridDirOpX_isSymmetric`,
  `gridDirOpY_isSymmetric`, `gridEllipticOp_isSymmetric`, `half_smul_le_gridDirOpX`,
  `half_smul_le_gridDirOpY`, `coercive_gridEllipticOp`,
  `gridDirOpX_const_eq_neumannLaplacian1D`, `gridDirOpY_const_eq_neumannLaplacian1D`
* `Papers.arxiv_2206_12143.IsSemidiscreteCauchySolution`, `semidiscrete_energy_bound`,
  `weightedTimeSource`, `IsGridTwoLevelScheme`, `gridTwoLevel_canonical_iff`,
  `thm_one_twoLevel_stability`, `twoLevelStepRhs`, `existsUnique_gridTwoLevelScheme`

## Source correspondence

Corresponds to Section 2 of `arXiv:2206.12143v1` (`ddm.tex`,
lines 178–316):
* `\label{2.4}`, `\label{2.5}`: `IsSemidiscreteCauchySolution`.
* `\label{2.6}`: `gridDirOpX`, `gridDirOpY`, `gridEllipticOp`, `gridEllipticOp_eq_add`.
* `\label{2.7}`: `gridDirOpX_isSymmetric`, `isSelfAdjoint_gridDirOpX`,
  `half_smul_le_gridDirOpX`, `gridDirOpY_isSymmetric`, `isSelfAdjoint_gridDirOpY`,
  `half_smul_le_gridDirOpY`, `gridEllipticOp_isSymmetric`, `isSelfAdjoint_gridEllipticOp`,
  `coercive_gridEllipticOp`, `smul_one_le_gridEllipticOp`.
* `\label{2.8}`: `semidiscrete_energy_bound`, `gridEllipticOp_semidiscrete_energy_bound`.
* `\label{2.9}`, `\label{2.10}`: `weightedTimeSource`, `IsGridTwoLevelScheme`.
* `\label{t-1}`, `\label{2.12}`: `gridTwoLevel_canonical_iff`,
  `twoLevelScheme_energy_bound`, `thm_one_twoLevel_stability`, `twoLevelStepRhs`,
  `isTwoLevelWeightedStep_iff_step_eq`, `existsUnique_gridTwoLevelScheme`.

## Formalization Notes

Three minor typographical slips in Section 2 of `arXiv:2206.12143v1` are noted and formalized in
their mathematically consistent forms:
1. In the display formulas for $A^{(1)} v$ (`ddm.tex` lines 199–200, 210, 218), the second spatial
   argument of $k$ and $v$ is written $h_2$ instead of $x_2$, and in the two boundary formulas
   (`ddm.tex` lines 210 and 218) $y$ is written on the right-hand side where $v$ appears on the
   left-hand side; `gridDirOpXFun` evaluates $k$ at `faceMidX h₁ h₂ ... j` (second coordinate
   $x_2 = (j + \tfrac{1}{2}) h_2$) and differences $v$ along the $x_1$-axis.
2. In `ddm.tex` line 227, $A^{(1)} = (A^{(2)})^* \ge \tfrac{1}{2} c_1 I$ writes superscript $(2)$
   for the adjoint of $A^{(1)}$; `isSelfAdjoint_gridDirOpX` establishes $A^{(1)} = (A^{(1)})^*$.
3. In the time-step linear system $(I + \sigma \tau A) y^{n+1} = \psi^n$ (`ddm.tex` line 309), the
   right-hand side $\psi^n = (I - (1 - \sigma) \tau A) y^{n+1} + \tau \varphi^{n+\sigma}$ writes
   $y^{n+1}$ instead of $y^n$; `twoLevelStepRhs` uses `y n`, for which
   `isTwoLevelWeightedStep_iff_step_eq` proves exact equivalence to `(2.9)` whenever $\tau \ne 0$.
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace Matrix
open PaperLib.NumericalAnalysis.SolutionSplitting

/-! ### 1. Directional Difference Operators and Total Elliptic Grid Operator -/

section GridOperators

variable {N₁ N₂ : ℕ}

/-- Pointwise action of the first directional difference operator $A^{(1)}$ on a cell-centered
rectangular grid function `v : Fin N₁ × Fin N₂ → ℝ`, incorporating homogeneous Neumann boundary
conditions at $x_1 = 0$ and $x_1 = l_1$ (including the single-cell case $N_1 \le 1$, where both
boundary conditions apply simultaneously and only $\tfrac{1}{2} c(x) v(x)$ remains). -/
noncomputable def gridDirOpXFun (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) : ℝ :=
  -(if hp_hi : p.1.1 + 1 < N₁ then
      (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨p.1.1, by omega⟩ p.2) *
        (v (⟨p.1.1 + 1, hp_hi⟩, p.2) - v p)
    else 0) +
  (if hp_lo : 0 < p.1.1 then
      (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨p.1.1 - 1, by omega⟩ p.2) *
        (v p - v (⟨p.1.1 - 1, by omega⟩, p.2))
    else 0) +
  (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p

theorem gridDirOpXFun_def (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpXFun h₁ h₂ k c v p =
      -(if hp_hi : p.1.1 + 1 < N₁ then
          (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨p.1.1, by omega⟩ p.2) *
            (v (⟨p.1.1 + 1, hp_hi⟩, p.2) - v p)
        else 0) +
      (if hp_lo : 0 < p.1.1 then
          (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨p.1.1 - 1, by omega⟩ p.2) *
            (v p - v (⟨p.1.1 - 1, by omega⟩, p.2))
        else 0) +
      (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p := by rfl

/-- Interior three-point stencil of `gridDirOpXFun` at cell indices $(i, j)$ with $0 < i$ and
$i + 1 < N_1$. -/
theorem gridDirOpXFun_interior (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hlo : 0 < i.1)
    (hhi : i.1 + 1 < N₁) :
    gridDirOpXFun h₁ h₂ k c v (i, j) =
      -(1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨i.1, by omega⟩ j) *
          (v (⟨i.1 + 1, hhi⟩, j) - v (i, j)) +
        (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨i.1 - 1, by omega⟩ j) *
          (v (i, j) - v (⟨i.1 - 1, by omega⟩, j)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpXFun_def]; dsimp only
  split_ifs; ring

/-- Left-boundary two-point homogeneous Neumann stencil of `gridDirOpXFun` at $i = 0$
($x_1 = \tfrac{1}{2} h_1$) when $N_1 \ge 2$. -/
theorem gridDirOpXFun_left_boundary (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hi0 : i.1 = 0) (hN₁ : 2 ≤ N₁) :
    gridDirOpXFun h₁ h₂ k c v (i, j) =
      -(1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨0, by omega⟩ j) *
          (v (⟨1, by omega⟩, j) - v (i, j)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpXFun_def]; dsimp only
  split_ifs with hhi hlo
  · omega
  · have h0 : (⟨i.1, by omega⟩ : Fin (N₁ - 1)) = ⟨0, by omega⟩ := Fin.ext hi0
    have h1 : (⟨i.1 + 1, hhi⟩ : Fin N₁) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h0, h1]; ring
  · omega
  · omega

/-- Right-boundary two-point homogeneous Neumann stencil of `gridDirOpXFun` at $i + 1 = N_1$
($x_1 = l_1 - \tfrac{1}{2} h_1$ when $N_1 h_1 = l_1$) for $N_1 \ge 2$. -/
theorem gridDirOpXFun_right_boundary (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hiN : i.1 + 1 = N₁) (hN₁ : 2 ≤ N₁) :
    gridDirOpXFun h₁ h₂ k c v (i, j) =
      (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ ⟨i.1 - 1, by omega⟩ j) *
          (v (i, j) - v (⟨i.1 - 1, by omega⟩, j)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpXFun_def]; dsimp only
  split_ifs <;> first | omega | ring

/-- Geometric characterization of the right-boundary node coordinate
$x_1 = l_1 - \tfrac{1}{2} h_1$ when $h_1 \ne 0$ and $N_1 h_1 = l_1$. -/
theorem gridNode_right_boundary_iff {h₁ h₂ l₁ : ℝ} (hh₁ : h₁ ≠ 0) (hl₁ : (N₁ : ℝ) * h₁ = l₁)
    (i : Fin N₁) (j : Fin N₂) :
    gridNode h₁ h₂ (i, j) 0 = l₁ - (1 / 2 : ℝ) * h₁ ↔ i.1 + 1 = N₁ := by
  rw [gridNode_apply_zero, ← hl₁]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : (i.1 : ℝ) + 1 = (N₁ : ℝ) := mul_right_cancel₀ hh₁ (by linarith)
    exact_mod_cast hcast
  · have hcast : (i.1 : ℝ) + 1 = (N₁ : ℝ) := by exact_mod_cast h
    linarith [congrArg (· * h₁) hcast]

/-- Degenerate single-cell evaluation of `gridDirOpXFun` when $N_1 \le 1$. -/
theorem gridDirOpXFun_single_cell (hN₁ : N₁ ≤ 1) (h₁ h₂ : ℝ)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpXFun h₁ h₂ k c v p = (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p := by
  have hp := p.1.2
  rw [gridDirOpXFun_def]
  split_ifs <;> first | omega | ring

/-- Pointwise action of the second directional difference operator $A^{(2)}$ along the $x_2$-axis
on a cell-centered rectangular grid function `v : Fin N₁ × Fin N₂ → ℝ`, incorporating homogeneous
Neumann boundary conditions at $x_2 = 0$ and $x_2 = l_2$. -/
noncomputable def gridDirOpYFun (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) : ℝ :=
  -(if hp_hi : p.2.1 + 1 < N₂ then
      (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 ⟨p.2.1, by omega⟩) *
        (v (p.1, ⟨p.2.1 + 1, hp_hi⟩) - v p)
    else 0) +
  (if hp_lo : 0 < p.2.1 then
      (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 ⟨p.2.1 - 1, by omega⟩) *
        (v p - v (p.1, ⟨p.2.1 - 1, by omega⟩))
    else 0) +
  (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p

theorem gridDirOpYFun_def (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpYFun h₁ h₂ k c v p =
      -(if hp_hi : p.2.1 + 1 < N₂ then
          (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 ⟨p.2.1, by omega⟩) *
            (v (p.1, ⟨p.2.1 + 1, hp_hi⟩) - v p)
        else 0) +
      (if hp_lo : 0 < p.2.1 then
          (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 ⟨p.2.1 - 1, by omega⟩) *
            (v p - v (p.1, ⟨p.2.1 - 1, by omega⟩))
        else 0) +
      (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p := by rfl

/-- Interior three-point stencil of `gridDirOpYFun` at cell indices $(i, j)$ with $0 < j$ and
$j + 1 < N_2$. -/
theorem gridDirOpYFun_interior (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hlo : 0 < j.1)
    (hhi : j.1 + 1 < N₂) :
    gridDirOpYFun h₁ h₂ k c v (i, j) =
      -(1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i ⟨j.1, by omega⟩) *
          (v (i, ⟨j.1 + 1, hhi⟩) - v (i, j)) +
        (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i ⟨j.1 - 1, by omega⟩) *
          (v (i, j) - v (i, ⟨j.1 - 1, by omega⟩)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpYFun_def]; dsimp only
  split_ifs; ring

/-- Bottom-boundary two-point homogeneous Neumann stencil of `gridDirOpYFun` at $j = 0$
($x_2 = \tfrac{1}{2} h_2$) when $N_2 \ge 2$. -/
theorem gridDirOpYFun_bottom_boundary (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hj0 : j.1 = 0) (hN₂ : 2 ≤ N₂) :
    gridDirOpYFun h₁ h₂ k c v (i, j) =
      -(1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i ⟨0, by omega⟩) *
          (v (i, ⟨1, by omega⟩) - v (i, j)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpYFun_def]; dsimp only
  split_ifs with hhi hlo
  · omega
  · have h0 : (⟨j.1, by omega⟩ : Fin (N₂ - 1)) = ⟨0, by omega⟩ := Fin.ext hj0
    have h1 : (⟨j.1 + 1, hhi⟩ : Fin N₂) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h0, h1]; ring
  · omega
  · omega

/-- Top-boundary two-point homogeneous Neumann stencil of `gridDirOpYFun` at $j + 1 = N_2$
($x_2 = l_2 - \tfrac{1}{2} h_2$ when $N_2 h_2 = l_2$) for $N_2 \ge 2$. -/
theorem gridDirOpYFun_top_boundary (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : Fin N₁ × Fin N₂ → ℝ) (i : Fin N₁) (j : Fin N₂) (hjN : j.1 + 1 = N₂) (hN₂ : 2 ≤ N₂) :
    gridDirOpYFun h₁ h₂ k c v (i, j) =
      (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i ⟨j.1 - 1, by omega⟩) *
          (v (i, j) - v (i, ⟨j.1 - 1, by omega⟩)) +
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ (i, j)) * v (i, j) := by
  rw [gridDirOpYFun_def]; dsimp only
  split_ifs <;> first | omega | ring

/-- Degenerate single-cell evaluation of `gridDirOpYFun` when $N_2 \le 1$. -/
theorem gridDirOpYFun_single_cell (hN₂ : N₂ ≤ 1) (h₁ h₂ : ℝ)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpYFun h₁ h₂ k c v p = (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p := by
  have hp := p.2.2
  rw [gridDirOpYFun_def]
  split_ifs <;> first | omega | ring

private lemma gridDirOpXFun_add (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpXFun h₁ h₂ k c (u + v) p =
      gridDirOpXFun h₁ h₂ k c u p + gridDirOpXFun h₁ h₂ k c v p := by
  rw [gridDirOpXFun_def, gridDirOpXFun_def, gridDirOpXFun_def]
  split_ifs <;> simp only [Pi.add_apply] <;> ring

private lemma gridDirOpXFun_smul (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℝ) (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpXFun h₁ h₂ k c (r • v) p = r * gridDirOpXFun h₁ h₂ k c v p := by
  rw [gridDirOpXFun_def, gridDirOpXFun_def]
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

private lemma gridDirOpYFun_add (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpYFun h₁ h₂ k c (u + v) p =
      gridDirOpYFun h₁ h₂ k c u p + gridDirOpYFun h₁ h₂ k c v p := by
  rw [gridDirOpYFun_def, gridDirOpYFun_def, gridDirOpYFun_def]
  split_ifs <;> simp only [Pi.add_apply] <;> ring

private lemma gridDirOpYFun_smul (h₁ h₂ : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : ℝ) (v : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridDirOpYFun h₁ h₂ k c (r • v) p = r * gridDirOpYFun h₁ h₂ k c v p := by
  rw [gridDirOpYFun_def, gridDirOpYFun_def]
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

/-- Algebraic linear map underlying `gridDirOpX` on `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridDirOpXLinear {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →ₗ[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ where
  toFun v := gridFunOf hh₁ hh₂ (gridDirOpXFun h₁ h₂ k c v)
  map_add' u v := gridH_ext fun p ↦ by
    have hcoe : ((u + v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : Fin N₁ × Fin N₂ → ℝ) =
        (u : Fin N₁ × Fin N₂ → ℝ) + (v : Fin N₁ × Fin N₂ → ℝ) := by
      ext q; exact SimpleGraph.weightedL2_apply_add u v q
    rw [gridFunOf_apply, SimpleGraph.weightedL2_apply_add, gridFunOf_apply, gridFunOf_apply,
      hcoe]
    exact gridDirOpXFun_add h₁ h₂ k c u v p
  map_smul' r v := gridH_ext fun p ↦ by
    have hcoe : ((r • v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : Fin N₁ × Fin N₂ → ℝ) =
        r • (v : Fin N₁ × Fin N₂ → ℝ) := by
      ext q; exact SimpleGraph.weightedL2_apply_smul r v q
    rw [gridFunOf_apply, RingHom.id_apply, SimpleGraph.weightedL2_apply_smul, gridFunOf_apply,
      hcoe]
    exact gridDirOpXFun_smul h₁ h₂ k c r v p

@[simp, grind =]
theorem gridDirOpXLinear_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (p : Fin N₁ × Fin N₂) :
    gridDirOpXLinear hh₁ hh₂ k c v p = gridDirOpXFun h₁ h₂ k c v p :=
  gridFunOf_apply hh₁ hh₂ _ p

/-- First directional finite-difference operator $A^{(1)}$ as a continuous linear operator on the
weighted grid Hilbert space `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridDirOpX {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  (gridDirOpXLinear hh₁ hh₂ k c).toContinuousLinearMap

theorem gridDirOpX_def {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridDirOpX (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c =
      (gridDirOpXLinear hh₁ hh₂ k c).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem gridDirOpX_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (p : Fin N₁ × Fin N₂) :
    gridDirOpX hh₁ hh₂ k c v p = gridDirOpXFun h₁ h₂ k c v p := by
  rw [gridDirOpX_def, LinearMap.coe_toContinuousLinearMap', gridDirOpXLinear_apply]

/-- Algebraic linear map underlying `gridDirOpY` on `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridDirOpYLinear {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →ₗ[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ where
  toFun v := gridFunOf hh₁ hh₂ (gridDirOpYFun h₁ h₂ k c v)
  map_add' u v := gridH_ext fun p ↦ by
    have hcoe : ((u + v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : Fin N₁ × Fin N₂ → ℝ) =
        (u : Fin N₁ × Fin N₂ → ℝ) + (v : Fin N₁ × Fin N₂ → ℝ) := by
      ext q; exact SimpleGraph.weightedL2_apply_add u v q
    rw [gridFunOf_apply, SimpleGraph.weightedL2_apply_add, gridFunOf_apply, gridFunOf_apply,
      hcoe]
    exact gridDirOpYFun_add h₁ h₂ k c u v p
  map_smul' r v := gridH_ext fun p ↦ by
    have hcoe : ((r • v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : Fin N₁ × Fin N₂ → ℝ) =
        r • (v : Fin N₁ × Fin N₂ → ℝ) := by
      ext q; exact SimpleGraph.weightedL2_apply_smul r v q
    rw [gridFunOf_apply, RingHom.id_apply, SimpleGraph.weightedL2_apply_smul, gridFunOf_apply,
      hcoe]
    exact gridDirOpYFun_smul h₁ h₂ k c r v p

@[simp, grind =]
theorem gridDirOpYLinear_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (p : Fin N₁ × Fin N₂) :
    gridDirOpYLinear hh₁ hh₂ k c v p = gridDirOpYFun h₁ h₂ k c v p :=
  gridFunOf_apply hh₁ hh₂ _ p

/-- Second directional finite-difference operator $A^{(2)}$ as a continuous linear operator on the
weighted grid Hilbert space `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridDirOpY {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  (gridDirOpYLinear hh₁ hh₂ k c).toContinuousLinearMap

theorem gridDirOpY_def {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridDirOpY (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c =
      (gridDirOpYLinear hh₁ hh₂ k c).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem gridDirOpY_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (p : Fin N₁ × Fin N₂) :
    gridDirOpY hh₁ hh₂ k c v p = gridDirOpYFun h₁ h₂ k c v p := by
  rw [gridDirOpY_def, LinearMap.coe_toContinuousLinearMap', gridDirOpYLinear_apply]

/-- Total spatial elliptic finite-difference operator $A = A^{(1)} + A^{(2)}$ on
`GridH N₁ N₂ h₁ h₂ hh₁ hh₂` approximating $-\nabla \cdot (k \nabla v) + c v$ with homogeneous
Neumann boundary conditions. -/
noncomputable def gridEllipticOp {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  gridDirOpX hh₁ hh₂ k c + gridDirOpY hh₁ hh₂ k c

theorem gridEllipticOp_def {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c =
      gridDirOpX hh₁ hh₂ k c + gridDirOpY hh₁ hh₂ k c := by rfl

/-- Additive directional splitting $A = A^{(1)} + A^{(2)}$ of `gridEllipticOp`. -/
theorem gridEllipticOp_eq_add {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c =
      gridDirOpX hh₁ hh₂ k c + gridDirOpY hh₁ hh₂ k c := by rfl

@[simp, grind =]
theorem gridEllipticOp_apply {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (p : Fin N₁ × Fin N₂) :
    gridEllipticOp hh₁ hh₂ k c v p =
      gridDirOpXFun h₁ h₂ k c v p + gridDirOpYFun h₁ h₂ k c v p := by
  rw [gridEllipticOp_def, add_apply, SimpleGraph.weightedL2_apply_add,
    gridDirOpX_apply, gridDirOpY_apply]

end GridOperators

/-! ### 2. Summation by Parts, Self-Adjointness, Coercivity, and 1D Neumann Laplacian Bridge -/

private def fluxDiff1D {N : ℕ} (a : Fin (N - 1) → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(if hhi : i.1 + 1 < N then a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0) +
    (if hlo : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩) else 0)

private lemma fluxDiff1D_eq_transpose_mulVec {N : ℕ} (a : Fin (N - 1) → ℝ) (u : Fin N → ℝ)
    (i : Fin N) :
    fluxDiff1D a u i =
      ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ
        fun r ↦ a r * (Matrix.neumannDiffMatrix N *ᵥ u) r) i := by
  let w : Fin (N - 1) → ℝ := fun r ↦ a r * (Matrix.neumannDiffMatrix N *ᵥ u) r
  have hpt : ∀ r : Fin (N - 1),
      Matrix.neumannDiffMatrix N r i * w r =
        (if i.1 = r.1 + 1 then w r else 0) - (if i.1 = r.1 then w r else 0) := fun r ↦ by
    rw [Matrix.neumannDiffMatrix_apply]
    split_ifs <;> first | omega | ring
  have hsum : ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ w) i =
      (if hlo : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0) -
        (if hhi : i.1 + 1 < N then w ⟨i.1, by omega⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    · split_ifs with hlo
      · have heq : ∀ r : Fin (N - 1),
            (if i.1 = r.1 + 1 then w r else 0) = if r = ⟨i.1 - 1, by omega⟩ then w r else 0 :=
          fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
        simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]
    · split_ifs with hhi
      · have heq : ∀ r : Fin (N - 1),
            (if i.1 = r.1 then w r else 0) = if r = ⟨i.1, by omega⟩ then w r else 0 :=
          fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
        simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]
  change fluxDiff1D a u i = ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ w) i
  rw [hsum]
  dsimp only [fluxDiff1D, w]
  have h1 : (if hhi : i.1 + 1 < N then
        a ⟨i.1, by omega⟩ * (Matrix.neumannDiffMatrix N *ᵥ u) ⟨i.1, by omega⟩ else 0) =
      (if hhi : i.1 + 1 < N then a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0) := by
    split_ifs with hhi <;> [rw [Matrix.neumannDiffMatrix_mulVec]; rfl]
  have h2 : (if hlo : 0 < i.1 then
        a ⟨i.1 - 1, by omega⟩ * (Matrix.neumannDiffMatrix N *ᵥ u) ⟨i.1 - 1, by omega⟩ else 0) =
      (if hlo : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩) else 0) := by
    split_ifs with hlo
    · rw [Matrix.neumannDiffMatrix_mulVec]
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
      rw [hidx]
    · rfl
  rw [h1, h2]; ring

private lemma sum_fluxDiff1D_mul {N : ℕ} (a : Fin (N - 1) → ℝ) (u v : Fin N → ℝ) :
    ∑ i : Fin N, fluxDiff1D a u i * v i =
      ∑ r : Fin (N - 1),
        a r * (u ⟨r.1 + 1, by omega⟩ - u ⟨r.1, by omega⟩) *
          (v ⟨r.1 + 1, by omega⟩ - v ⟨r.1, by omega⟩) := by
  let w : Fin (N - 1) → ℝ := fun r ↦ a r * (Matrix.neumannDiffMatrix N *ᵥ u) r
  have hdot : ∑ i : Fin N, fluxDiff1D a u i * v i =
      dotProduct ((Matrix.neumannDiffMatrix N)ᵀ *ᵥ w) v := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fluxDiff1D_eq_transpose_mulVec]
  rw [hdot, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, w]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.neumannDiffMatrix_mulVec, Matrix.neumannDiffMatrix_mulVec]; ring

private lemma fluxDiff1D_const {N : ℕ} (α : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    fluxDiff1D (fun _ ↦ α) u i = α * (Matrix.neumannLaplacian1D N *ᵥ u) i := by
  rw [fluxDiff1D_eq_transpose_mulVec]
  have hw : (fun r : Fin (N - 1) ↦ α * (Matrix.neumannDiffMatrix N *ᵥ u) r) =
      α • (Matrix.neumannDiffMatrix N *ᵥ u) := rfl
  rw [hw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
    ← Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff]

private lemma abs_fluxDiff1D_le {N : ℕ} {a : Fin (N - 1) → ℝ} {α M : ℝ} (hα : 0 ≤ α)
    (hM : 0 ≤ M) (ha : ∀ r, |a r| ≤ α) {u : Fin N → ℝ} (hu : ∀ i, |u i| ≤ M) (i : Fin N) :
    |fluxDiff1D a u i| ≤ 4 * α * M := by
  dsimp only [fluxDiff1D]
  have h1 : |if hhi : i.1 + 1 < N then a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0| ≤
      2 * α * M := by
    split_ifs with hhi
    · rw [abs_mul]
      have hd : |u ⟨i.1 + 1, hhi⟩ - u i| ≤ 2 * M := by
        linarith [abs_sub (u ⟨i.1 + 1, hhi⟩) (u i), hu ⟨i.1 + 1, hhi⟩, hu i]
      linarith [mul_le_mul (ha ⟨i.1, by omega⟩) hd (abs_nonneg _) hα,
        show α * (2 * M) = 2 * α * M by ring]
    · rw [abs_zero]; positivity
  have h2 : |if hlo : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩)
      else 0| ≤ 2 * α * M := by
    split_ifs with hlo
    · rw [abs_mul]
      have hd : |u i - u ⟨i.1 - 1, by omega⟩| ≤ 2 * M := by
        linarith [abs_sub (u i) (u ⟨i.1 - 1, by omega⟩), hu i, hu ⟨i.1 - 1, by omega⟩]
      linarith [mul_le_mul (ha ⟨i.1 - 1, by omega⟩) hd (abs_nonneg _) hα,
        show α * (2 * M) = 2 * α * M by ring]
    · rw [abs_zero]; positivity
  have htri := abs_add_le
    (-(if hhi : i.1 + 1 < N then a ⟨i.1, by omega⟩ * (u ⟨i.1 + 1, hhi⟩ - u i) else 0))
    (if hlo : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ * (u i - u ⟨i.1 - 1, by omega⟩) else 0)
  rw [abs_neg] at htri
  linarith

private lemma sum_diff_sq_le_four_mul_sum_sq {N : ℕ} (w : Fin N → ℝ) :
    ∑ i : Fin (N - 1), (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) ^ 2 ≤
      4 * ∑ j : Fin N, w j ^ 2 := by
  have hpt : ∀ i : Fin (N - 1),
      (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) ^ 2 ≤
        2 * w ⟨i.1 + 1, by omega⟩ ^ 2 + 2 * w ⟨i.1, by omega⟩ ^ 2 := fun i ↦ by
    nlinarith [sq_nonneg (w ⟨i.1 + 1, by omega⟩ + w ⟨i.1, by omega⟩)]
  let e₁ : Fin (N - 1) ↪ Fin N := ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ by
    simp only [Fin.ext_iff] at h ⊢; omega⟩
  let e₀ : Fin (N - 1) ↪ Fin N := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ by
    simp only [Fin.ext_iff] at h ⊢; omega⟩
  have hs₁ : ∑ i : Fin (N - 1), w ⟨i.1 + 1, by omega⟩ ^ 2 ≤ ∑ j : Fin N, w j ^ 2 :=
    ((Finset.sum_map Finset.univ e₁ fun j ↦ w j ^ 2).symm).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j))
  have hs₀ : ∑ i : Fin (N - 1), w ⟨i.1, by omega⟩ ^ 2 ≤ ∑ j : Fin N, w j ^ 2 :=
    ((Finset.sum_map Finset.univ e₀ fun j ↦ w j ^ 2).symm).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

private lemma abs_sum_flux_self_le {N : ℕ} {a : Fin (N - 1) → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∀ r, |a r| ≤ α) (w : Fin N → ℝ) :
    |∑ i : Fin (N - 1),
      a i * (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) *
        (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) * β| ≤
      4 * α * ∑ j : Fin N, w j ^ 2 * β := by
  calc |∑ i : Fin (N - 1),
        a i * (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) *
          (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) * β|
      ≤ ∑ i : Fin (N - 1),
          |a i * (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) *
            (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) * β| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (N - 1), α * (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) ^ 2 * β := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ]
        have hsq : |w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩| *
            |w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩| =
            (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) ^ 2 := by rw [← sq_abs]; ring
        rw [mul_assoc (|a i|), hsq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)) hβ
    _ = α * (∑ i : Fin (N - 1), (w ⟨i.1 + 1, by omega⟩ - w ⟨i.1, by omega⟩) ^ 2) * β := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ α * (4 * ∑ j : Fin N, w j ^ 2) * β :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_diff_sq_le_four_mul_sum_sq w) hα) hβ
    _ = 4 * α * ∑ j : Fin N, w j ^ 2 * β := by rw [← Finset.sum_mul]; ring

section CoercivityAndBounds

variable {N₁ N₂ : ℕ} {h₁ h₂ : ℝ}

/-- Discrete summation-by-parts bilinear identity for `gridDirOpX` in `GridH`. -/
theorem inner_gridDirOpX (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ⟪gridDirOpX hh₁ hh₂ k c u, v⟫_ℝ =
      (∑ j : Fin N₂, ∑ i : Fin (N₁ - 1),
        (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
          (u (⟨i.1 + 1, by omega⟩, j) - u (⟨i.1, by omega⟩, j)) *
          (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂)) +
      ∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := by
  rw [gridH_inner_eq_sum]
  have hsplit : ∀ p : Fin N₁ × Fin N₂,
      gridDirOpX hh₁ hh₂ k c u p * v p * (h₁ * h₂) =
        fluxDiff1D (fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2))
            (fun i' ↦ u (i', p.2)) p.1 * v p * (h₁ * h₂) +
          (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := fun p ↦ by
    rw [gridDirOpX_apply, gridDirOpXFun_def]; dsimp only [fluxDiff1D]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, sum_fluxDiff1D_mul, Finset.sum_mul]

/-- Discrete summation-by-parts bilinear identity for `gridDirOpY` in `GridH`. -/
theorem inner_gridDirOpY (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ⟪gridDirOpY hh₁ hh₂ k c u, v⟫_ℝ =
      (∑ i : Fin N₁, ∑ j : Fin (N₂ - 1),
        (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
          (u (i, ⟨j.1 + 1, by omega⟩) - u (i, ⟨j.1, by omega⟩)) *
          (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂)) +
      ∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := by
  rw [gridH_inner_eq_sum]
  have hsplit : ∀ p : Fin N₁ × Fin N₂,
      gridDirOpY hh₁ hh₂ k c u p * v p * (h₁ * h₂) =
        fluxDiff1D (fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r))
            (fun j' ↦ u (p.1, j')) p.2 * v p * (h₁ * h₂) +
          (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := fun p ↦ by
    rw [gridDirOpY_apply, gridDirOpYFun_def]; dsimp only [fluxDiff1D]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, sum_fluxDiff1D_mul, Finset.sum_mul]

/-- Discrete summation-by-parts bilinear identity for `gridEllipticOp` in `GridH`. -/
theorem inner_gridEllipticOp (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ⟪gridEllipticOp hh₁ hh₂ k c u, v⟫_ℝ =
      (∑ j : Fin N₂, ∑ i : Fin (N₁ - 1),
        (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
          (u (⟨i.1 + 1, by omega⟩, j) - u (⟨i.1, by omega⟩, j)) *
          (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂)) +
      (∑ i : Fin N₁, ∑ j : Fin (N₂ - 1),
        (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
          (u (i, ⟨j.1 + 1, by omega⟩) - u (i, ⟨j.1, by omega⟩)) *
          (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂)) +
      ∑ p : Fin N₁ × Fin N₂, c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := by
  rw [gridEllipticOp_def, add_apply, inner_add_left, inner_gridDirOpX, inner_gridDirOpY]
  have hc : (∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂)) +
      (∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂)) =
      ∑ p : Fin N₁ × Fin N₂, c (gridNode h₁ h₂ p) * u p * v p * (h₁ * h₂) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- `gridDirOpX` is symmetric in `GridH` for arbitrary spatial coefficient functions `k` and
`c`. -/
theorem gridDirOpX_isSymmetric (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridDirOpX (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).IsSymmetric := by
  intro u v
  change ⟪gridDirOpX hh₁ hh₂ k c u, v⟫_ℝ = ⟪u, gridDirOpX hh₁ hh₂ k c v⟫_ℝ
  rw [real_inner_comm (gridDirOpX hh₁ hh₂ k c v) u, inner_gridDirOpX, inner_gridDirOpX]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `gridDirOpX` is self-adjoint ($A^{(1)} = (A^{(1)})^*$) on `GridH`. -/
theorem isSelfAdjoint_gridDirOpX (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSelfAdjoint (gridDirOpX (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (gridDirOpX_isSymmetric hh₁ hh₂ k c)

@[simp, grind =]
theorem gridDirOpX_adjoint (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridDirOpX (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).adjoint = gridDirOpX hh₁ hh₂ k c :=
  (isSelfAdjoint_gridDirOpX hh₁ hh₂ k c).adjoint_eq

/-- `gridDirOpY` is symmetric in `GridH` for arbitrary spatial coefficient functions `k` and
`c`. -/
theorem gridDirOpY_isSymmetric (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridDirOpY (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).IsSymmetric := by
  intro u v
  change ⟪gridDirOpY hh₁ hh₂ k c u, v⟫_ℝ = ⟪u, gridDirOpY hh₁ hh₂ k c v⟫_ℝ
  rw [real_inner_comm (gridDirOpY hh₁ hh₂ k c v) u, inner_gridDirOpY, inner_gridDirOpY]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `gridDirOpY` is self-adjoint ($A^{(2)} = (A^{(2)})^*$) on `GridH`. -/
theorem isSelfAdjoint_gridDirOpY (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSelfAdjoint (gridDirOpY (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (gridDirOpY_isSymmetric hh₁ hh₂ k c)

@[simp, grind =]
theorem gridDirOpY_adjoint (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridDirOpY (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).adjoint = gridDirOpY hh₁ hh₂ k c :=
  (isSelfAdjoint_gridDirOpY hh₁ hh₂ k c).adjoint_eq

/-- `gridEllipticOp` is symmetric in `GridH` for arbitrary spatial coefficient functions `k` and
`c`. -/
theorem gridEllipticOp_isSymmetric (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).IsSymmetric :=
  (gridDirOpX_isSymmetric hh₁ hh₂ k c).add (gridDirOpY_isSymmetric hh₁ hh₂ k c)

/-- `gridEllipticOp` is self-adjoint ($A = A^*$) on `GridH`. -/
theorem isSelfAdjoint_gridEllipticOp (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsSelfAdjoint (gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (gridEllipticOp_isSymmetric hh₁ hh₂ k c)

@[simp, grind =]
theorem gridEllipticOp_adjoint (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c).adjoint = gridEllipticOp hh₁ hh₂ k c :=
  (isSelfAdjoint_gridEllipticOp hh₁ hh₂ k c).adjoint_eq

private lemma le_of_isSymmetric_and_inner_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : H →L[ℝ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hle : ∀ v : H, ⟪v, A v⟫_ℝ ≤ ⟪v, B v⟫_ℝ) :
    A ≤ B := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨hB.sub hA, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, RCLike.re_to_real,
    real_inner_comm v (B v), real_inner_comm v (A v)]
  linarith [hle v]

/-- Lower quadratic-form bound $\tfrac{1}{2} c_1 \|v\|^2 \le \langle v, A^{(1)} v \rangle$ when
$k \ge 0$ and $c \ge c_1$ on `rectDomain l₁ l₂`. -/
theorem half_mul_norm_sq_le_inner_gridDirOpX {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ((1 / 2 : ℝ) * c₁) * ‖v‖ ^ 2 ≤ ⟪v, gridDirOpX hh₁ hh₂ k c v⟫_ℝ := by
  have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  rw [real_inner_comm, inner_gridDirOpX, gridH_norm_sq_eq_sum, Finset.mul_sum]
  have hflux : 0 ≤ ∑ j : Fin N₂, ∑ i : Fin (N₁ - 1),
      (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
        (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
        (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂) := by
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    have hk_i := hk _ (faceMidX_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ i j)
    have hsq := mul_self_nonneg (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j))
    have hrew : (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
        (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
        (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂) =
        ((1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j)) *
          ((v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
            (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j))) * (h₁ * h₂) := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk_i) hsq) hprod
  have hreact : ∑ p : Fin N₁ × Fin N₂, (1 / 2 : ℝ) * c₁ * (v p ^ 2 * (h₁ * h₂)) ≤
      ∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p * v p * (h₁ * h₂) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hc_p := hc _ (gridNode_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p)
    nlinarith [mul_nonneg (sq_nonneg (v p)) hprod]
  linarith

/-- Operator order coercivity $\tfrac{1}{2} c_1 I \le A^{(1)}$ on `GridH`. -/
theorem half_smul_le_gridDirOpX {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    ((1 / 2 : ℝ) * c₁) • (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂) ≤
      gridDirOpX hh₁ hh₂ k c := by
  have h1sym : (((1 / 2 : ℝ) * c₁) •
      (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂)).IsSymmetric := by
    intro u v; simp [inner_smul_left, inner_smul_right]
  refine le_of_isSymmetric_and_inner_ge h1sym (gridDirOpX_isSymmetric hh₁ hh₂ k c) fun v ↦ ?_
  simpa [inner_smul_right, real_inner_self_eq_norm_sq] using
    half_mul_norm_sq_le_inner_gridDirOpX hh₁ hh₂ hl₁ hl₂ hk hc v

/-- Nonnegativity $0 \le A^{(1)}$ when $k \ge 0$ and $c \ge 0$ on `rectDomain l₁ l₂`. -/
theorem nonneg_gridDirOpX {l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ c x) :
    0 ≤ gridDirOpX (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c := by
  simpa using half_smul_le_gridDirOpX (N₁ := N₁) (N₂ := N₂) (c₁ := 0) hh₁ hh₂ hl₁ hl₂ hk hc

/-- Lower quadratic-form bound $\tfrac{1}{2} c_1 \|v\|^2 \le \langle v, A^{(2)} v \rangle$ when
$k \ge 0$ and $c \ge c_1$ on `rectDomain l₁ l₂`. -/
theorem half_mul_norm_sq_le_inner_gridDirOpY {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ((1 / 2 : ℝ) * c₁) * ‖v‖ ^ 2 ≤ ⟪v, gridDirOpY hh₁ hh₂ k c v⟫_ℝ := by
  have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  rw [real_inner_comm, inner_gridDirOpY, gridH_norm_sq_eq_sum, Finset.mul_sum]
  have hflux : 0 ≤ ∑ i : Fin N₁, ∑ j : Fin (N₂ - 1),
      (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
        (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
        (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hk_j := hk _ (faceMidY_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ i j)
    have hsq := mul_self_nonneg (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩))
    have hrew : (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
        (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
        (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂) =
        ((1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j)) *
          ((v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
            (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩))) * (h₁ * h₂) := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk_j) hsq) hprod
  have hreact : ∑ p : Fin N₁ × Fin N₂, (1 / 2 : ℝ) * c₁ * (v p ^ 2 * (h₁ * h₂)) ≤
      ∑ p : Fin N₁ × Fin N₂,
        (1 / 2 : ℝ) * c (gridNode h₁ h₂ p) * v p * v p * (h₁ * h₂) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hc_p := hc _ (gridNode_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p)
    nlinarith [mul_nonneg (sq_nonneg (v p)) hprod]
  linarith

/-- Operator order coercivity $\tfrac{1}{2} c_1 I \le A^{(2)}$ on `GridH`. -/
theorem half_smul_le_gridDirOpY {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    ((1 / 2 : ℝ) * c₁) • (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂) ≤
      gridDirOpY hh₁ hh₂ k c := by
  have h1sym : (((1 / 2 : ℝ) * c₁) •
      (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂)).IsSymmetric := by
    intro u v; simp [inner_smul_left, inner_smul_right]
  refine le_of_isSymmetric_and_inner_ge h1sym (gridDirOpY_isSymmetric hh₁ hh₂ k c) fun v ↦ ?_
  simpa [inner_smul_right, real_inner_self_eq_norm_sq] using
    half_mul_norm_sq_le_inner_gridDirOpY hh₁ hh₂ hl₁ hl₂ hk hc v

/-- Nonnegativity $0 \le A^{(2)}$ when $k \ge 0$ and $c \ge 0$ on `rectDomain l₁ l₂`. -/
theorem nonneg_gridDirOpY {l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ c x) :
    0 ≤ gridDirOpY (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c := by
  simpa using half_smul_le_gridDirOpY (N₁ := N₁) (N₂ := N₂) (c₁ := 0) hh₁ hh₂ hl₁ hl₂ hk hc

/-- Coercivity $c_1 \|v\|^2 \le \langle v, A v \rangle$ of the total elliptic grid operator
`gridEllipticOp` when $k \ge 0$ and $c \ge c_1$ on `rectDomain l₁ l₂`. -/
theorem coercive_gridEllipticOp {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    c₁ * ‖v‖ ^ 2 ≤ ⟪v, gridEllipticOp hh₁ hh₂ k c v⟫_ℝ := by
  rw [gridEllipticOp_def, add_apply, inner_add_right]
  linarith [half_mul_norm_sq_le_inner_gridDirOpX hh₁ hh₂ hl₁ hl₂ hk hc v,
    half_mul_norm_sq_le_inner_gridDirOpY hh₁ hh₂ hl₁ hl₂ hk hc v]

/-- Operator order coercivity $c_1 I \le A$ on `GridH`. -/
theorem smul_one_le_gridEllipticOp {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    c₁ • (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂) ≤
      gridEllipticOp hh₁ hh₂ k c := by
  have h1sym : (c₁ •
      (1 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂)).IsSymmetric := by
    intro u v; simp [inner_smul_left, inner_smul_right]
  refine le_of_isSymmetric_and_inner_ge h1sym
    (gridEllipticOp_isSymmetric hh₁ hh₂ k c) fun v ↦ ?_
  simpa [inner_smul_right, real_inner_self_eq_norm_sq] using
    coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk hc v

/-- Nonnegativity $0 \le A$ of `gridEllipticOp` when $k \ge 0$ and $c \ge c_1 \ge 0$ on
`rectDomain l₁ l₂`. -/
theorem nonneg_gridEllipticOp {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hc₁ : 0 ≤ c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c := by
  have hc0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ c x := fun x hx ↦ hc₁.trans (hc x hx)
  simpa using smul_one_le_gridEllipticOp (N₁ := N₁) (N₂ := N₂) (c₁ := 0) hh₁ hh₂ hl₁ hl₂ hk hc0

/-- Strict positivity $\langle v, A v \rangle > 0$ for every nonzero grid function $v \ne 0$ when
$c_1 > 0$. -/
theorem inner_gridEllipticOp_pos_of_ne_zero {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    {v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂} (hv : v ≠ 0) :
    0 < ⟪v, gridEllipticOp hh₁ hh₂ k c v⟫_ℝ :=
  (mul_pos hc₁ (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le
    (coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk hc v)

/-- Invertibility of `gridEllipticOp` as a continuous linear operator on `GridH` when
$c_1 > 0$. -/
theorem isUnit_gridEllipticOp {l₁ l₂ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    IsUnit (gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := ⟨c₁, hc₁.le⟩) (show (0 : NNReal) < ⟨c₁, hc₁.le⟩ from hc₁) fun v ↦ ?_
  have hcoer := coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk hc v
  rw [real_inner_comm] at hcoer
  calc ‖v‖ ^ 2 * (⟨c₁, hc₁.le⟩ : NNReal)
      = c₁ * ‖v‖ ^ 2 := mul_comm _ _
    _ ≤ ⟪gridEllipticOp hh₁ hh₂ k c v, v⟫_ℝ := hcoer
    _ ≤ ‖⟪gridEllipticOp hh₁ hh₂ k c v, v⟫_ℝ‖ :=
        (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm

/-! #### Upper Stencil and Operator Norm Bounds -/

private lemma norm_apply_le_of_isSymmetric_abs_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hT : T.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ z : H, |⟪T z, z⟫_ℝ| ≤ M * ‖z‖ ^ 2) (u : H) :
    ‖T u‖ ≤ M * ‖u‖ := by
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]; exact mul_nonneg hM (norm_nonneg u)
  have hu : u ≠ 0 := fun h0 ↦ hTu (by rw [h0, map_zero])
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnTu : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
  let x : H := (‖u‖)⁻¹ • u
  let y : H := (‖T u‖)⁻¹ • T u
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnTu.le), inv_mul_cancel₀ hnTu.ne']
  have hpol : 4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    have hxy : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by rw [hT.apply_clm y x, real_inner_comm]
    linarith
  have hle_pol : 4 * ⟪T x, y⟫_ℝ ≤ 4 * M := by
    have h1 := (le_abs_self _).trans (hquad (x + y))
    have h2 := (neg_le_abs _).trans (hquad (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
      rw [parallelogram_law_with_norm ℝ x y, hx_norm, hy_norm]; norm_num
    nlinarith
  have hTxy : ⟪T x, y⟫_ℝ = (‖u‖)⁻¹ * ‖T u‖ := by
    dsimp only [x, y]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [hnu.ne', hnTu.ne']
  rw [hTxy] at hle_pol
  have hmul := mul_le_mul_of_nonneg_left (show (‖u‖)⁻¹ * ‖T u‖ ≤ M by linarith) hnu.le
  rwa [mul_inv_cancel_left₀ hnu.ne', mul_comm] at hmul

/-- Pointwise stencil bound in `gridMaxNorm` for `gridEllipticOp` when $|k(x)| \le k_2$ and
$|c(x)| \le c_2$ on `rectDomain l₁ l₂`. -/
theorem abs_gridEllipticOp_apply_le [NeZero N₁] [NeZero N₂] {l₁ l₂ k₂ c₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (p : Fin N₁ × Fin N₂) :
    |gridEllipticOp hh₁ hh₂ k c v p| ≤
      (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * gridMaxNorm v := by
  have hx := abs_fluxDiff1D_le (a := fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2))
    (α := k₂ / h₁ ^ 2) (by positivity) (gridMaxNorm_nonneg v)
    (fun r ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₁ ^ 2)]
      have hkf := hk _ (faceMidX_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ r p.2)
      linarith [mul_le_mul_of_nonneg_left hkf (by positivity : 0 ≤ 1 / h₁ ^ 2),
        show (1 / h₁ ^ 2) * k₂ = k₂ / h₁ ^ 2 by ring])
    (fun i' ↦ abs_apply_le_gridMaxNorm v (i', p.2)) p.1
  have hy := abs_fluxDiff1D_le (a := fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r))
    (α := k₂ / h₂ ^ 2) (by positivity) (gridMaxNorm_nonneg v)
    (fun r ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₂ ^ 2)]
      have hkf := hk _ (faceMidY_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p.1 r)
      linarith [mul_le_mul_of_nonneg_left hkf (by positivity : 0 ≤ 1 / h₂ ^ 2),
        show (1 / h₂ ^ 2) * k₂ = k₂ / h₂ ^ 2 by ring])
    (fun j' ↦ abs_apply_le_gridMaxNorm v (p.1, j')) p.2
  have hc_bd : |c (gridNode h₁ h₂ p) * v p| ≤ c₂ * gridMaxNorm v := by
    have hcp := hc _ (gridNode_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p)
    rw [abs_mul]
    exact mul_le_mul hcp (abs_apply_le_gridMaxNorm v p) (abs_nonneg _) ((abs_nonneg _).trans hcp)
  have heq : gridEllipticOp hh₁ hh₂ k c v p =
      (fluxDiff1D (fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2))
          (fun i' ↦ v (i', p.2)) p.1 +
        fluxDiff1D (fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r))
          (fun j' ↦ v (p.1, j')) p.2) +
      c (gridNode h₁ h₂ p) * v p := by
    rw [gridEllipticOp_apply, gridDirOpXFun_def, gridDirOpYFun_def]
    dsimp only [fluxDiff1D]; ring
  rw [heq]
  have htri1 := abs_add_le
    (fluxDiff1D (fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2))
        (fun i' ↦ v (i', p.2)) p.1 +
      fluxDiff1D (fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r))
        (fun j' ↦ v (p.1, j')) p.2)
    (c (gridNode h₁ h₂ p) * v p)
  have htri2 := abs_add_le
    (fluxDiff1D (fun r ↦ (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ r p.2))
      (fun i' ↦ v (i', p.2)) p.1)
    (fluxDiff1D (fun r ↦ (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ p.1 r))
      (fun j' ↦ v (p.1, j')) p.2)
  linarith [show 4 * (k₂ / h₁ ^ 2) * gridMaxNorm v + 4 * (k₂ / h₂ ^ 2) * gridMaxNorm v +
      c₂ * gridMaxNorm v = (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * gridMaxNorm v by ring]

private lemma abs_inner_gridEllipticOp_self_le {l₁ l₂ k₂ c₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    |⟪gridEllipticOp hh₁ hh₂ k c v, v⟫_ℝ| ≤
      (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * ‖v‖ ^ 2 := by
  have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  rw [inner_gridEllipticOp]
  let sx := ∑ j : Fin N₂, ∑ i : Fin (N₁ - 1),
    (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
      (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
      (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂)
  let sy := ∑ i : Fin N₁, ∑ j : Fin (N₂ - 1),
    (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
      (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
      (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂)
  let sc := ∑ p : Fin N₁ × Fin N₂, c (gridNode h₁ h₂ p) * v p * v p * (h₁ * h₂)
  have hx : |sx| ≤ (4 * k₂ / h₁ ^ 2) * ‖v‖ ^ 2 :=
    calc |sx|
        ≤ ∑ j : Fin N₂, |∑ i : Fin (N₁ - 1),
            (1 / h₁ ^ 2) * k (faceMidX (N₁ := N₁) h₁ h₂ i j) *
              (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) *
              (v (⟨i.1 + 1, by omega⟩, j) - v (⟨i.1, by omega⟩, j)) * (h₁ * h₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N₂, 4 * (k₂ / h₁ ^ 2) * ∑ i : Fin N₁, v (i, j) ^ 2 * (h₁ * h₂) := by
          refine Finset.sum_le_sum fun j _ ↦
            abs_sum_flux_self_le (by positivity) hprod (fun i ↦ ?_) (fun i ↦ v (i, j))
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₁ ^ 2)]
          have hkf := hk _ (faceMidX_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ i j)
          linarith [mul_le_mul_of_nonneg_left hkf (by positivity : 0 ≤ 1 / h₁ ^ 2),
            show (1 / h₁ ^ 2) * k₂ = k₂ / h₁ ^ 2 by ring]
      _ = (4 * k₂ / h₁ ^ 2) * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, gridH_norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
          ring
  have hy : |sy| ≤ (4 * k₂ / h₂ ^ 2) * ‖v‖ ^ 2 :=
    calc |sy|
        ≤ ∑ i : Fin N₁, |∑ j : Fin (N₂ - 1),
            (1 / h₂ ^ 2) * k (faceMidY (N₂ := N₂) h₁ h₂ i j) *
              (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) *
              (v (i, ⟨j.1 + 1, by omega⟩) - v (i, ⟨j.1, by omega⟩)) * (h₁ * h₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N₁, 4 * (k₂ / h₂ ^ 2) * ∑ j : Fin N₂, v (i, j) ^ 2 * (h₁ * h₂) := by
          refine Finset.sum_le_sum fun i _ ↦
            abs_sum_flux_self_le (by positivity) hprod (fun j ↦ ?_) (fun j ↦ v (i, j))
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h₂ ^ 2)]
          have hkf := hk _ (faceMidY_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ i j)
          linarith [mul_le_mul_of_nonneg_left hkf (by positivity : 0 ≤ 1 / h₂ ^ 2),
            show (1 / h₂ ^ 2) * k₂ = k₂ / h₂ ^ 2 by ring]
      _ = (4 * k₂ / h₂ ^ 2) * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, gridH_norm_sq_eq_sum, Fintype.sum_prod_type]
          ring
  have hc_sum : |sc| ≤ c₂ * ‖v‖ ^ 2 :=
    calc |sc|
        ≤ ∑ p : Fin N₁ × Fin N₂, |c (gridNode h₁ h₂ p) * v p * v p * (h₁ * h₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin N₁ × Fin N₂, c₂ * (v p ^ 2 * (h₁ * h₂)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hcp := hc _ (gridNode_mem_rectDomain_of_mul_eq hh₁ hh₂ hl₁ hl₂ p)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hprod]
          have hvp2 : |v p| * |v p| = v p ^ 2 := by rw [← sq_abs]; ring
          rw [mul_assoc (|c (gridNode h₁ h₂ p)|), hvp2, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcp (mul_nonneg (sq_nonneg _) hprod)
      _ = c₂ * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, gridH_norm_sq_eq_sum]
  change |(sx + sy) + sc| ≤ (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * ‖v‖ ^ 2
  linarith [abs_add_le (sx + sy) sc, abs_add_le sx sy,
    show (4 * k₂ / h₁ ^ 2) * ‖v‖ ^ 2 + (4 * k₂ / h₂ ^ 2) * ‖v‖ ^ 2 + c₂ * ‖v‖ ^ 2 =
      (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * ‖v‖ ^ 2 by ring]

/-- Weighted $L^2$ norm bound $\|A v\| \le (4 k_2 / h_1^2 + 4 k_2 / h_2^2 + c_2) \|v\|$ for
`gridEllipticOp` under $|k(x)| \le k_2$ and $|c(x)| \le c_2$ on `rectDomain l₁ l₂`. -/
theorem norm_gridEllipticOp_apply_le {l₁ l₂ k₂ c₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) (hc₂ : 0 ≤ c₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖gridEllipticOp hh₁ hh₂ k c v‖ ≤
      (4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂) * ‖v‖ :=
  norm_apply_le_of_isSymmetric_abs_inner_le (gridEllipticOp_isSymmetric hh₁ hh₂ k c)
    (by positivity) (abs_inner_gridEllipticOp_self_le hh₁ hh₂ hl₁ hl₂ hk₂ hk hc) v

/-- Operator norm bound $\|A\| \le 4 k_2 / h_1^2 + 4 k_2 / h_2^2 + c_2$ for `gridEllipticOp` on
`GridH`. -/
theorem opNorm_gridEllipticOp_le {l₁ l₂ k₂ c₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₂ : 0 ≤ k₂) (hc₂ : 0 ≤ c₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂) :
    ‖gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c‖ ≤
      4 * k₂ / h₁ ^ 2 + 4 * k₂ / h₂ ^ 2 + c₂ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_gridEllipticOp_apply_le hh₁ hh₂ hl₁ hl₂ hk₂ hc₂ hk hc)

/-! #### Specialization to `Matrix.neumannLaplacian1D` at Constant Coefficients -/

/-- For spatially constant coefficients $k(x) = k_0$ and $c(x) = c_0$, `gridDirOpX` acts along
each grid row via the canonical 1D discrete Neumann Laplacian `Matrix.neumannLaplacian1D N₁`. -/
theorem gridDirOpX_const_eq_neumannLaplacian1D (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k₀ c₀ : ℝ)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (i : Fin N₁) (j : Fin N₂) :
    gridDirOpX hh₁ hh₂ (fun _ ↦ k₀) (fun _ ↦ c₀) v (i, j) =
      (k₀ / h₁ ^ 2) * (Matrix.neumannLaplacian1D N₁ *ᵥ fun i' ↦ v (i', j)) i +
        (1 / 2 : ℝ) * c₀ * v (i, j) := by
  rw [gridDirOpX_apply, gridDirOpXFun_def]
  have hflux :
      -(if hp_hi : i.1 + 1 < N₁ then
          (1 / h₁ ^ 2) * k₀ * (v (⟨i.1 + 1, hp_hi⟩, j) - v (i, j)) else 0) +
      (if hp_lo : 0 < i.1 then
          (1 / h₁ ^ 2) * k₀ * (v (i, j) - v (⟨i.1 - 1, by omega⟩, j)) else 0) =
      fluxDiff1D (fun _ ↦ k₀ / h₁ ^ 2) (fun i' ↦ v (i', j)) i := by
    dsimp only [fluxDiff1D]; split_ifs <;> ring
  rw [hflux, fluxDiff1D_const]

/-- For spatially constant coefficients $k(x) = k_0$ and $c(x) = c_0$, `gridDirOpY` acts along
each grid column via the canonical 1D discrete Neumann Laplacian
`Matrix.neumannLaplacian1D N₂`. -/
theorem gridDirOpY_const_eq_neumannLaplacian1D (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k₀ c₀ : ℝ)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (i : Fin N₁) (j : Fin N₂) :
    gridDirOpY hh₁ hh₂ (fun _ ↦ k₀) (fun _ ↦ c₀) v (i, j) =
      (k₀ / h₂ ^ 2) * (Matrix.neumannLaplacian1D N₂ *ᵥ fun j' ↦ v (i, j')) j +
        (1 / 2 : ℝ) * c₀ * v (i, j) := by
  rw [gridDirOpY_apply, gridDirOpYFun_def]
  have hflux :
      -(if hp_hi : j.1 + 1 < N₂ then
          (1 / h₂ ^ 2) * k₀ * (v (i, ⟨j.1 + 1, hp_hi⟩) - v (i, j)) else 0) +
      (if hp_lo : 0 < j.1 then
          (1 / h₂ ^ 2) * k₀ * (v (i, j) - v (i, ⟨j.1 - 1, by omega⟩)) else 0) =
      fluxDiff1D (fun _ ↦ k₀ / h₂ ^ 2) (fun j' ↦ v (i, j')) j := by
    dsimp only [fluxDiff1D]; split_ifs <;> ring
  rw [hflux, fluxDiff1D_const]

/-- For spatially constant coefficients $k(x) = k_0$ and $c(x) = c_0$, `gridEllipticOp` equals the
Kronecker sum of `Matrix.neumannLaplacian1D N₁` and `Matrix.neumannLaplacian1D N₂` plus
$c_0 I$. -/
theorem gridEllipticOp_const_eq_neumannLaplacian1D (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k₀ c₀ : ℝ)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (i : Fin N₁) (j : Fin N₂) :
    gridEllipticOp hh₁ hh₂ (fun _ ↦ k₀) (fun _ ↦ c₀) v (i, j) =
      (k₀ / h₁ ^ 2) * (Matrix.neumannLaplacian1D N₁ *ᵥ fun i' ↦ v (i', j)) i +
        (k₀ / h₂ ^ 2) * (Matrix.neumannLaplacian1D N₂ *ᵥ fun j' ↦ v (i, j')) j +
        c₀ * v (i, j) := by
  rw [gridEllipticOp_def, add_apply, SimpleGraph.weightedL2_apply_add,
    gridDirOpX_const_eq_neumannLaplacian1D, gridDirOpY_const_eq_neumannLaplacian1D]
  ring

/-- Tensor-product discrete cosine eigenmode of the constant-coefficient elliptic grid operator
`gridEllipticOp hh₁ hh₂ (fun _ ↦ k₀) (fun _ ↦ c₀)`. -/
theorem gridEllipticOp_const_discreteCosineMode (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (k₀ c₀ : ℝ) (m₁ : Fin N₁) (m₂ : Fin N₂) :
    gridEllipticOp hh₁ hh₂ (fun _ ↦ k₀) (fun _ ↦ c₀)
        (gridFunOf hh₁ hh₂ fun p ↦
          Matrix.discreteCosineMode N₁ m₁ p.1 * Matrix.discreteCosineMode N₂ m₂ p.2) =
      ((k₀ / h₁ ^ 2) * Matrix.neumannLaplacian1DEig N₁ m₁ +
        (k₀ / h₂ ^ 2) * Matrix.neumannLaplacian1DEig N₂ m₂ + c₀) •
        gridFunOf hh₁ hh₂ fun p ↦
          Matrix.discreteCosineMode N₁ m₁ p.1 * Matrix.discreteCosineMode N₂ m₂ p.2 := by
  refine gridH_ext fun ⟨i, j⟩ ↦ ?_
  rw [gridEllipticOp_const_eq_neumannLaplacian1D, SimpleGraph.weightedL2_apply_smul,
    gridFunOf_apply]
  have hrow : (fun i' : Fin N₁ ↦
      gridFunOf hh₁ hh₂ (fun p : Fin N₁ × Fin N₂ ↦
        Matrix.discreteCosineMode N₁ m₁ p.1 * Matrix.discreteCosineMode N₂ m₂ p.2) (i', j)) =
      Matrix.discreteCosineMode N₂ m₂ j • Matrix.discreteCosineMode N₁ m₁ := by
    ext i'; simp [mul_comm]
  have hcol : (fun j' : Fin N₂ ↦
      gridFunOf hh₁ hh₂ (fun p : Fin N₁ × Fin N₂ ↦
        Matrix.discreteCosineMode N₁ m₁ p.1 * Matrix.discreteCosineMode N₂ m₂ p.2) (i, j')) =
      Matrix.discreteCosineMode N₁ m₁ i • Matrix.discreteCosineMode N₂ m₂ := by
    ext j'; simp
  rw [hrow, hcol, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_neumannLaplacian1D_discreteCosineMode,
    Matrix.mulVec_neumannLaplacian1D_discreteCosineMode]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end CoercivityAndBounds

/-! ### 3. Semidiscrete Cauchy Problem and Two-Level Weighted Scheme -/

section EvolutionAndTwoLevel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the semidiscrete differential-operator Cauchy problem
$v'(t) + A v(t) = \varphi(t)$ on $[0, T]$ with initial value $v(0) = v_0$. -/
def IsSemidiscreteCauchySolution (A : H →L[ℝ] H) (T : ℝ) (φ : ℝ → H) (v₀ : H)
    (v : ℝ → H) : Prop :=
  v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (φ t - A (v t)) t

theorem isSemidiscreteCauchySolution_def (A : H →L[ℝ] H) (T : ℝ) (φ : ℝ → H) (v₀ : H)
    (v : ℝ → H) :
    IsSemidiscreteCauchySolution A T φ v₀ v =
      (v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (φ t - A (v t)) t) := by rfl

@[simp, grind =]
theorem isSemidiscreteCauchySolution_iff (A : H →L[ℝ] H) (T : ℝ) (φ : ℝ → H) (v₀ : H)
    (v : ℝ → H) :
    IsSemidiscreteCauchySolution A T φ v₀ v ↔
      v 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt v (φ t - A (v t)) t := by rfl

/-- Exact exponential eigenmode witness $v(t) = e^{-\mu t} v_0$ for
`IsSemidiscreteCauchySolution` when $A v_0 = \mu v_0$ and $\varphi = 0$. -/
theorem isSemidiscreteCauchySolution_exp_eigenmode (A : H →L[ℝ] H) (T μ : ℝ) (v₀ : H)
    (heig : A v₀ = μ • v₀) :
    IsSemidiscreteCauchySolution A T (fun _ ↦ 0) v₀ (fun t ↦ Real.exp (-μ * t) • v₀) := by
  rw [isSemidiscreteCauchySolution_iff]
  refine ⟨by simp, fun t _ ↦ ?_⟩
  have hscalar : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (Real.exp (-μ * t) * -μ) t := by
    simpa using ((hasDerivAt_id t).const_mul (-μ)).exp
  refine (hscalar.smul_const v₀).congr_deriv ?_
  rw [map_smul, heig, smul_smul, zero_sub, ← neg_smul]
  congr 1; ring

/-- Continuous a priori energy estimate $\|v(t)\|_A^2 \le \|v_0\|_A^2 +
\tfrac{1}{2} \int_0^t \|\varphi(\theta)\|^2\,d\theta$ for a symmetric operator `A` and any
solution of `IsSemidiscreteCauchySolution` at $t \in [0, T]$. -/
theorem semidiscrete_energy_bound {A : H →L[ℝ] H} (hA : A.IsSymmetric) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) {φ : ℝ → H} {v₀ : H} {v : ℝ → H}
    (hsol : IsSemidiscreteCauchySolution A T φ v₀ v)
    (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_sq : IntervalIntegrable (fun θ ↦ ‖φ θ‖ ^ 2) MeasureTheory.volume 0 t) :
    energyNormSq A (v t) ≤
      energyNormSq A v₀ + (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 := by
  rcases (isSemidiscreteCauchySolution_iff A T φ v₀ v).mp hsol with ⟨hv0, hderiv⟩
  have hv_sub : ∀ s ∈ Set.Icc 0 t, HasDerivAt v (φ s - A (v s)) s := fun s hs ↦
    hderiv s ⟨hs.1, hs.2.trans ht.2⟩
  have hle := inner_self_continuous_cauchy_le hA ht.1 hv_sub hφ_int hφ_sq
  rwa [← energyNormSq_eq_inner_right hA (v t), ← energyNormSq_eq_inner_right hA (v 0), hv0]
    at hle

/-- Continuous a priori energy estimate under continuity of the forcing term `φ` on `[0, T]`. -/
theorem semidiscrete_energy_bound_of_continuousOn {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {φ : ℝ → H} {v₀ : H} {v : ℝ → H}
    (hsol : IsSemidiscreteCauchySolution A T φ v₀ v)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) :
    energyNormSq A (v t) ≤
      energyNormSq A v₀ + (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 := by
  have hcont_t : ContinuousOn φ (Set.Icc 0 t) :=
    hφ_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  exact semidiscrete_energy_bound hA ht hsol (hcont_t.intervalIntegrable_of_Icc ht.1)
    ((hcont_t.norm.pow 2).intervalIntegrable_of_Icc ht.1)

/-- Weighted right-hand side sample $\varphi^{n+\sigma} = \sigma \varphi^{n+1} +
(1 - \sigma) \varphi^n$ for a two-level time-stepping scheme. -/
def weightedTimeSource {M : Type*} [AddCommMonoid M] [Module ℝ M] (σ : ℝ) (φ : ℕ → M) (n : ℕ) :
    M := σ • φ (n + 1) + (1 - σ) • φ n

theorem weightedTimeSource_def {M : Type*} [AddCommMonoid M] [Module ℝ M] (σ : ℝ) (φ : ℕ → M) :
    weightedTimeSource σ φ = fun n ↦ σ • φ (n + 1) + (1 - σ) • φ n := by rfl

@[simp, grind =]
theorem weightedTimeSource_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (σ : ℝ) (φ : ℕ → M) (n : ℕ) :
    weightedTimeSource σ φ n = σ • φ (n + 1) + (1 - σ) • φ n := by rfl

/-- At $\sigma = 0$ (explicit Euler), `weightedTimeSource 0 φ n = φ n`. -/
theorem weightedTimeSource_zero_weight {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (φ : ℕ → M) (n : ℕ) : weightedTimeSource 0 φ n = φ n := by simp

/-- At $\sigma = 1$ (fully implicit Euler), `weightedTimeSource 1 φ n = φ (n + 1)`. -/
theorem weightedTimeSource_one_weight {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (φ : ℕ → M) (n : ℕ) : weightedTimeSource 1 φ n = φ (n + 1) := by simp

/-- At $\sigma = \tfrac{1}{2}$ (symmetric Crank–Nicolson scheme),
`weightedTimeSource (1 / 2) φ n = (1 / 2) • (φ (n + 1) + φ n)`. -/
theorem weightedTimeSource_half_weight {M : Type*} [AddCommGroup M] [Module ℝ M]
    (φ : ℕ → M) (n : ℕ) :
    weightedTimeSource (1 / 2 : ℝ) φ n = (1 / 2 : ℝ) • (φ (n + 1) + φ n) := by
  rw [weightedTimeSource_apply]; module

/-- Two-level weighted operator-difference scheme on $n = 0, \dots, N - 1$ with initial state
$y^0 = v_0$ and weighted forcing $\varphi^{n+\sigma}$. -/
def IsGridTwoLevelScheme (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ : H) (φ y : ℕ → H) : Prop :=
  y 0 = v₀ ∧ ∀ n < N, IsTwoLevelWeightedStep A σ τ (y n) (y (n + 1)) (weightedTimeSource σ φ n)

theorem isGridTwoLevelScheme_def (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ : H) (φ y : ℕ → H) :
    IsGridTwoLevelScheme A σ τ N v₀ φ y = (y 0 = v₀ ∧
      ∀ n < N, IsTwoLevelWeightedStep A σ τ (y n) (y (n + 1)) (weightedTimeSource σ φ n)) := by
  rfl

@[simp, grind =]
theorem isGridTwoLevelScheme_iff (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ : H) (φ y : ℕ → H) :
    IsGridTwoLevelScheme A σ τ N v₀ φ y ↔ y 0 = v₀ ∧
      ∀ n < N, IsTwoLevelWeightedStep A σ τ (y n) (y (n + 1)) (weightedTimeSource σ φ n) := by
  rfl

/-- Equivalence between `IsGridTwoLevelScheme` and the Samarskii canonical form with regularizing
operator $D = (\sigma - \tfrac{1}{2}) A$ whenever $\tau \ne 0$. -/
theorem gridTwoLevel_canonical_iff (A : H →L[ℝ] H) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (N : ℕ) (v₀ : H) (φ y : ℕ → H) :
    IsGridTwoLevelScheme A σ τ N v₀ φ y ↔ y 0 = v₀ ∧ ∀ n < N,
      IsTwoLevelCanonicalStep A ((σ - 1 / 2) • A) τ (y n) (y (n + 1))
        (weightedTimeSource σ φ n) := by
  rw [isGridTwoLevelScheme_iff]
  refine and_congr_right' (forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_)
  exact isTwoLevelCanonicalStep_of_weighted A σ hτ (y n) (y (n + 1)) (weightedTimeSource σ φ n)

/-- Operator-level unconditional energy stability for `IsGridTwoLevelScheme` when $0 \le A$,
$\sigma \ge \tfrac{1}{2}$, and $\tau > 0$: for every $n < N$,
$\|y^{n+1}\|_A^2 \le \|v_0\|_A^2 + \tfrac{1}{2} \sum_{m=0}^n \tau \|\varphi^{m+\sigma}\|^2$. -/
theorem twoLevelScheme_energy_bound {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ}
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ} {v₀ : H} {φ y : ℕ → H}
    (hscheme : IsGridTwoLevelScheme A σ τ N v₀ φ y) {n : ℕ} (hn : n < N) :
    energyNormSq A (y (n + 1)) ≤
      energyNormSq A v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2 := by
  rcases (isGridTwoLevelScheme_iff A σ τ N v₀ φ y).mp hscheme with ⟨hy0, hstep⟩
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hle := twoLevelWeighted_energy_bound hA hσ hτ (φ := weightedTimeSource σ φ) n
    fun k hk ↦ hstep k (Nat.lt_of_le_of_lt hk hn)
  rwa [← energyNormSq_eq_inner_right hAsym (y (n + 1)),
    ← energyNormSq_eq_inner_right hAsym (y 0), hy0] at hle

/-- Right-hand side $\psi^n = (I - (1 - \sigma) \tau A) y^n + \tau \varphi^{n+\sigma}$ of the
linear time-step problem $(I + \sigma \tau A) y^{n+1} = \psi^n$. -/
def twoLevelStepRhs (A : H →L[ℝ] H) (σ τ : ℝ) (φ y : ℕ → H) (n : ℕ) : H :=
  (1 - ((1 - σ) * τ) • A) (y n) + τ • weightedTimeSource σ φ n

theorem twoLevelStepRhs_def (A : H →L[ℝ] H) (σ τ : ℝ) (φ y : ℕ → H) :
    twoLevelStepRhs A σ τ φ y =
      fun n ↦ (1 - ((1 - σ) * τ) • A) (y n) + τ • weightedTimeSource σ φ n := by rfl

@[simp, grind =]
theorem twoLevelStepRhs_apply (A : H →L[ℝ] H) (σ τ : ℝ) (φ y : ℕ → H) (n : ℕ) :
    twoLevelStepRhs A σ τ φ y n =
      (1 - ((1 - σ) * τ) • A) (y n) + τ • weightedTimeSource σ φ n := by rfl

/-- For any nonzero time step $\tau \ne 0$, one step of the weighted scheme is equivalent to the
linear operator equation $(I + \sigma \tau A) y^{n+1} = \psi^n$ with right-hand side
`twoLevelStepRhs A σ τ φ y n`. -/
theorem isTwoLevelWeightedStep_iff_step_eq (A : H →L[ℝ] H) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (φ y : ℕ → H) (n : ℕ) :
    IsTwoLevelWeightedStep A σ τ (y n) (y (n + 1)) (weightedTimeSource σ φ n) ↔
      (1 + (σ * τ) • A) (y (n + 1)) = twoLevelStepRhs A σ τ φ y n := by
  rw [isTwoLevelWeightedStep_iff, twoLevelStepRhs_apply]
  have hinv_ne : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ
  rw [← sub_eq_zero, ← sub_eq_zero (a := (1 + (σ * τ) • A) (y (n + 1)))]
  have hrel :
      (1 / τ) • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) -
          weightedTimeSource σ φ n =
        (1 / τ) • ((1 + (σ * τ) • A) (y (n + 1)) -
          ((1 - ((1 - σ) * τ) • A) (y n) + τ • weightedTimeSource σ φ n)) := by
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_smul,
      smul_add, smul_sub, smul_smul]
    have h1 : 1 / τ * (σ * τ) = σ := by field_simp [hτ]
    have h2 : 1 / τ * ((1 - σ) * τ) = 1 - σ := by field_simp [hτ]
    have h3 : 1 / τ * τ = 1 := by field_simp [hτ]
    rw [h1, h2, h3]; module
  rw [hrel, smul_eq_zero, or_iff_right hinv_ne]

/-- Invertibility of the implicit time-step operator $I + \sigma \tau A$ on a complete real
Hilbert space whenever $0 \le A$, $\sigma \ge 0$, and $\tau \ge 0$. -/
theorem isUnit_one_add_smul_of_nonneg [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    IsUnit ((1 : H →L[ℝ] H) + (σ * τ) • A) :=
  ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA).smul_of_nonneg
    (mul_nonneg hσ hτ)).isUnit_one_add

/-- Unconditional existence and uniqueness on $\{0, \dots, N\}$ of the two-level weighted scheme
trajectory `IsGridTwoLevelScheme` on any complete real Hilbert space when $0 \le A$,
$\sigma \ge 0$, and $\tau > 0$. -/
theorem existsUnique_gridTwoLevelScheme [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ) (v₀ : H) (φ : ℕ → H) :
    (∃ y : ℕ → H, IsGridTwoLevelScheme A σ τ N v₀ φ y) ∧
      ∀ y₁ y₂ : ℕ → H,
        IsGridTwoLevelScheme A σ τ N v₀ φ y₁ →
        IsGridTwoLevelScheme A σ τ N v₀ φ y₂ →
        ∀ n ≤ N, y₁ n = y₂ n := by
  classical
  have hstep_ex : ∀ (n : ℕ) (y_cur : H),
      ∃! y_next : H, IsTwoLevelWeightedStep A σ τ y_cur y_next (weightedTimeSource σ φ n) :=
    fun n y_cur ↦ existsUnique_twoLevelWeighted_step hA hσ hτ y_cur (weightedTimeSource σ φ n)
  let y : ℕ → H := fun n ↦ Nat.rec v₀ (fun k yk ↦ (hstep_ex k yk).choose) n
  refine ⟨⟨y, ?_⟩, fun y₁ y₂ hy₁ hy₂ n hn ↦ ?_⟩
  · rw [isGridTwoLevelScheme_iff]
    exact ⟨rfl, fun k _ ↦ (hstep_ex k (y k)).choose_spec.1⟩
  · rcases (isGridTwoLevelScheme_iff A σ τ N v₀ φ y₁).mp hy₁ with ⟨hy₁0, hs₁⟩
    rcases (isGridTwoLevelScheme_iff A σ τ N v₀ φ y₂).mp hy₂ with ⟨hy₂0, hs₂⟩
    induction n with
    | zero => rw [hy₁0, hy₂0]
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hn
      have hm_eq : y₁ m = y₂ m := ih (Nat.le_of_lt hm_lt)
      exact (hstep_ex m (y₁ m)).unique (hs₁ m hm_lt) (hm_eq ▸ hs₂ m hm_lt)

end EvolutionAndTwoLevel

/-! ### 4. Semidiscrete and Two-Level Stability Specialized to `gridEllipticOp` -/

section GridStability

variable {N₁ N₂ : ℕ} {h₁ h₂ : ℝ}

/-- Continuous a priori energy and $L^2$-coercivity estimate for the semidiscrete parabolic
Neumann problem with spatial operator `gridEllipticOp` on `GridH`. -/
theorem gridEllipticOp_semidiscrete_energy_bound {l₁ l₂ c₁ T t : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (ht : t ∈ Set.Icc 0 T) {φ v : ℝ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    {v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (hsol : IsSemidiscreteCauchySolution (gridEllipticOp hh₁ hh₂ k c) T φ v₀ v)
    (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_sq : IntervalIntegrable (fun θ ↦ ‖φ θ‖ ^ 2) MeasureTheory.volume 0 t) :
    c₁ * ‖v t‖ ^ 2 ≤ energyNormSq (gridEllipticOp hh₁ hh₂ k c) (v t) ∧
      energyNormSq (gridEllipticOp hh₁ hh₂ k c) (v t) ≤
        energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
          (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, ‖φ θ‖ ^ 2 := by
  have hsym := gridEllipticOp_isSymmetric (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c
  refine ⟨?_, semidiscrete_energy_bound hsym ht hsol hφ_int hφ_sq⟩
  rw [energyNormSq_eq_inner_right hsym]
  exact coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk hc (v t)

/-- Unconditional energy stability of the two-level weighted scheme with spatial operator
`gridEllipticOp` on `GridH` at $\sigma \ge \tfrac{1}{2}$ and $\tau > 0$ under elliptic PDE
coefficient lower bounds $0 < k_1 \le k(x)$ and $0 < c_1 \le c(x)$ on `rectDomain l₁ l₂`. -/
theorem thm_one_twoLevel_stability {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ} {v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    {φ y : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (hscheme : IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ y)
    {n : ℕ} (hn : n < N) :
    energyNormSq (gridEllipticOp hh₁ hh₂ k c) (y (n + 1)) ≤
      energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2 := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  exact twoLevelScheme_energy_bound
    (nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc) hσ hτ hscheme hn

/-- Coercive $L^2$ stability bound $c_1 \|y^{n+1}\|^2 \le \|v_0\|_A^2 +
\tfrac{1}{2} \sum_{m=0}^n \tau \|\varphi^{m+\sigma}\|^2$ deduced from
`thm_one_twoLevel_stability` and `coercive_gridEllipticOp`. -/
theorem thm_one_twoLevel_l2_stability {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ} {v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    {φ y : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (hscheme : IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ y)
    {n : ℕ} (hn : n < N) :
    c₁ * ‖y (n + 1)‖ ^ 2 ≤
      energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2 := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hcoer : c₁ * ‖y (n + 1)‖ ^ 2 ≤
      energyNormSq (gridEllipticOp hh₁ hh₂ k c) (y (n + 1)) := by
    rw [energyNormSq_eq_inner_right
      (gridEllipticOp_isSymmetric (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c)]
    exact coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hk0 hc (y (n + 1))
  exact hcoer.trans (thm_one_twoLevel_stability hh₁ hh₂ hl₁ hl₂ hk₁ hc₁ hk hc hσ hτ hscheme hn)

/-- Unconditional existence and uniqueness on $\{0, \dots, N\}$ of the two-level weighted scheme
with spatial operator `gridEllipticOp` on `GridH` for any $\sigma \ge 0$ and $\tau > 0$. -/
theorem gridEllipticOp_existsUnique_twoLevelScheme {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ) (v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂)
    (φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    (∃ y : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂,
        IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ y) ∧
      ∀ y₁ y₂ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂,
        IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ y₁ →
        IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ y₂ →
        ∀ n ≤ N, y₁ n = y₂ n := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  exact existsUnique_gridTwoLevelScheme
    (nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc) hσ hτ N v₀ φ

end GridStability

end Papers.arxiv_2206_12143
