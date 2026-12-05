module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Kovtunenko, L. Karpenko-Jereb, "Study
   of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel
   cells", arXiv:2201.09768v1, https://arxiv.org/abs/2201.09768v1, DOI:
   https://doi.org/10.1016/j.jpowsour.2021.229693. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_2201_09768.ReactionKinetics

import Mathlib.Analysis.Calculus.Taylor

/-!
# IMEX2 Finite-Difference Discretization, RK4 Integration, and Stability Bounds

Formalization under standard Lean axioms of the spatial finite-difference mesh, discrete
differential operators, modified Butler–Volmer reaction updates, classical RK4 tableau, IMEX2
diffusion-reaction solver, tridiagonal M-matrix well-posedness, discrete maximum principle,
Ascher–Ruuth–Spiteri IMEX(1,2,2) order-2 characterization, and small/large time-step
constraint-preservation versus negativity-instability results from Section 3 (`\eqref{6}`,
`\eqref{6a}`–`\eqref{6d}`) of V. A. Kovtunenko and L. Karpenko-Jereb, *Study of voltage cycling
conditions on Pt oxidation and dissolution in polymer electrolyte fuel cells*
(`arXiv:2201.09768v1`).

## Main declarations

All public declarations reside in `namespace Papers.arxiv_2201_09768.PtDegradation`:

- **1D spatial mesh & finite-difference operators**:
  - `SpatialMesh`, `uniformSpatialMesh`, `paperSpatialMesh`: ordered 1D spatial grids on $[0, L]$
    and uniform discretizations (including $N = 10$ with step $h = L / 10$).
  - `fwdDiff`, `bwdDiff`, `secondDiff`, `secondDiff_uniformSpatialMesh`, `secondDiff_affine`,
    `secondDiff_quadratic`, `abs_centeredSecondDiff_sub_iteratedDeriv_le`:
    non-uniform and uniform forward, backward, and interior second-order finite differences,
    polynomial exactness, and quantitative $O(h^2)$ consistency for $C^4$ functions.
- **Discrete reaction updates & RK4 integrator**:
  - `initialConc`, `initialDiam`, `initialTheta`, `stepDiameter`, `stepCoverage`: nodal initial
    state and explicit Euler reaction updates for nanoparticle diameter and oxide coverage.
  - `rk4Tableau`, `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`,
    `rk4Tableau_isOrderThree`: classical 4-stage explicit Runge–Kutta Butcher tableau.
- **IMEX2 diffusion-reaction scheme, tridiagonal solvability & ARS order-2 characterization**:
  - `HasMixedDiscreteBC`, `IsIMEXStageOne`, `imexCorrector`, `imexImplicitMatrix`: Stage-1 and
    Stage-2 IMEX equations, mixed discrete Neumann–Dirichlet boundary conditions, and the resulting
    $(m + 1) \times (m + 1)$ interior implicit matrix.
  - `imexImplicitMatrix_tridiag`, `imexImplicitMatrix_offDiag_nonpos`,
    `one_le_rowDomMargin_imexImplicitMatrix`, `imexImplicitMatrix_isStrictlyRowDiagDominant`,
    `imexImplicitMatrix_isUnit`, `imexImplicitMatrix_det_ne_zero`,
    `imexImplicitMatrix_mulVec_bijective`, `norm_inv_mulVec_imexImplicitMatrix_le`,
    `existsUnique_imexStageOne`, `nonneg_of_isIMEXStageOne`:
    tridiagonal structure, strict row diagonal dominance, unique solvability, $\ell_\infty$
    contractivity, and discrete nonnegativity (M-matrix maximum principle).
  - `arsMidpointIMEX`, `arsMidpointIMEX_isIMEXOrderTwo_iff`:
    parametric two-stage IMEX tableau and sharp `w = 1 / 2` order-2 characterization.
- **CFL constraint preservation & large-step negativity instability**:
  - `stepDiameter_nonneg_of_le`, `stepDiameter_nonneg_of_tau_le`,
    `stepCoverage_mem_Icc_of_le`, `stepCoverage_mem_Icc_of_tau_le`,
    `imexCorrector_nonneg_of_le`: small-time-step positivity and $[0, 1]$ coverage preservation.
  - `stepDiameter_neg_of_gt`, `stepDiameter_tableOne_neg_of_gt`, `stepCoverage_neg_of_gt`,
    `stepCoverage_reduction_neg_of_gt`, `imexCorrector_neg_of_gt`,
    `imexCorrector_flat_neg_of_gt`:
    explicit large-time-step negativity instability witnesses for $d^l$, $\theta^l$, and $c^l$.

## Source correspondence

- `kjkR1.tex` (`arXiv:2201.09768v1`), Section 3 (Numerical
  algorithm, lines 824–898):
  - Spatial mesh & discrete operators (lines 830–849, 886–888):
    `SpatialMesh`, `uniformSpatialMesh`, `paperSpatialMesh`, `fwdDiff`, `bwdDiff`, `secondDiff`,
    `secondDiff_uniformSpatialMesh`, `abs_centeredSecondDiff_sub_iteratedDeriv_le`.
  - Initial condition `\eqref{5d}`, discrete ODE equations `\eqref{6b}`–`\eqref{6c}`, and RK4
    solver (lines 838, 865–874, 883–884):
    `initialConc`, `initialDiam`, `initialTheta`, `stepDiameter`, `stepCoverage`, `rk4Tableau`,
    `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`, `rk4Tableau_isOrderThree`.
  - IMEX2 equations `\eqref{6a}`, mixed boundary conditions `\eqref{6d}`, TDMA solvability, and
    ARS(1,2,2) parameter `w = 0.5` (lines 827–828, 853–882):
    `HasMixedDiscreteBC`, `IsIMEXStageOne`, `imexCorrector`, `imexImplicitMatrix`,
    `imexImplicitMatrix_tridiag`, `imexImplicitMatrix_isStrictlyRowDiagDominant`,
    `existsUnique_imexStageOne`, `nonneg_of_isIMEXStageOne`, `arsMidpointIMEX`,
    `arsMidpointIMEX_isIMEXOrderTwo_iff`.
  - CFL constraint preservation versus negativity instabilities (lines 894–898):
    `stepDiameter_nonneg_of_le`, `stepDiameter_nonneg_of_tau_le`,
    `stepCoverage_mem_Icc_of_le`, `stepCoverage_mem_Icc_of_tau_le`,
    `imexCorrector_nonneg_of_le`, `stepDiameter_neg_of_gt`, `stepDiameter_tableOne_neg_of_gt`,
    `stepCoverage_neg_of_gt`, `stepCoverage_reduction_neg_of_gt`, `imexCorrector_neg_of_gt`,
    `imexCorrector_flat_neg_of_gt`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_09768.PtDegradation

/-! ### 1. 1D Spatial Mesh and Finite-Difference Operators -/

/-- A strictly increasing 1D spatial mesh of `N` subintervals on `[0, L]` represented by `N + 1`
grid nodes `x₀ = 0 < x₁ < ... < x_N = L`. -/
@[ext]
structure SpatialMesh (N : ℕ) (L : ℝ) where
  /-- Spatial grid nodes `x₀, x₁, ..., x_N`. -/
  nodes : Fin (N + 1) → ℝ
  /-- Left endpoint condition `x₀ = 0`. -/
  zero_eq : nodes 0 = 0
  /-- Right endpoint condition `x_N = L`. -/
  last_eq : nodes (Fin.last N) = L
  /-- Strict monotonicity `x_i < x_j` for `i < j`. -/
  strictMono : StrictMono nodes

namespace SpatialMesh

variable {N : ℕ} {L : ℝ}

/-- Left mesh spacing `x_{i+1} - x_i` on subinterval `i : Fin N`. -/
def step (M : SpatialMesh N L) (i : Fin N) : ℝ :=
  M.nodes i.succ - M.nodes i.castSucc

theorem step_def (M : SpatialMesh N L) (i : Fin N) :
    M.step i = M.nodes i.succ - M.nodes i.castSucc := rfl

/-- Positivity of every mesh subinterval length `x_{i+1} - x_i`. -/
theorem step_pos (M : SpatialMesh N L) (i : Fin N) : 0 < M.step i := by
  rw [step_def, sub_pos]
  exact M.strictMono i.castSucc_lt_succ

/-- Nonvanishing of every mesh subinterval length `x_{i+1} - x_i`. -/
theorem step_ne_zero (M : SpatialMesh N L) (i : Fin N) : M.step i ≠ 0 :=
  (M.step_pos i).ne'

/-- Positivity of the combined spacing `x_{j+1} - x_j` at interior node `j + 1`. -/
theorem innerStep_pos {m : ℕ} (M : SpatialMesh (m + 2) L) (j : Fin (m + 1)) :
    0 < M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc := by
  exact sub_pos.mpr (M.strictMono j.castSucc.castSucc_lt_succ)

/-- On a mesh with `m + 2` intervals, the right interior subinterval length equals
`step M j.succ`. -/
theorem rightStep_eq {m : ℕ} (M : SpatialMesh (m + 2) L) (j : Fin (m + 1)) :
    M.nodes j.succ.succ - M.nodes j.castSucc.succ = M.step j.succ := by
  rw [step_def, Fin.succ_castSucc]

/-- On a mesh with `m + 2` intervals, the left interior subinterval length equals
`step M j.castSucc`. -/
theorem leftStep_eq {m : ℕ} (M : SpatialMesh (m + 2) L) (j : Fin (m + 1)) :
    M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc = M.step j.castSucc := rfl

end SpatialMesh

/-- The uniform spatial mesh on `[0, L]` with `N` equal subintervals of length `h = L / N`. -/
noncomputable def uniformSpatialMesh (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L) :
    SpatialMesh N L where
  nodes k := (k : ℝ) * (L / N)
  zero_eq := by simp
  last_eq := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Fin.val_last, mul_div_cancel₀ _ hN0]
  strictMono i j hij := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hL hN0)

/-- Coordinate formula `(k : ℝ) * (L / N)` for node `k` of `uniformSpatialMesh`. -/
theorem uniformSpatialMesh_nodes (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L)
    (k : Fin (N + 1)) : (uniformSpatialMesh N hN L hL).nodes k = (k : ℝ) * (L / N) := rfl

@[simp, grind =]
theorem uniformSpatialMesh_step (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L) (i : Fin N) :
    (uniformSpatialMesh N hN L hL).step i = L / N := by
  rw [SpatialMesh.step_def, uniformSpatialMesh_nodes, uniformSpatialMesh_nodes]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- The 10-subinterval uniform spatial mesh on `[0, P.L]` with step `h = P.L / 10`. -/
noncomputable def paperSpatialMesh (P : PtCatalyst) (hL : 0 < P.L) : SpatialMesh 10 P.L :=
  uniformSpatialMesh 10 (by norm_num) P.L hL

theorem paperSpatialMesh_def (P : PtCatalyst) (hL : 0 < P.L) :
    paperSpatialMesh P hL = uniformSpatialMesh 10 (by norm_num) P.L hL := rfl

@[simp, grind =]
theorem paperSpatialMesh_step (P : PtCatalyst) (hL : 0 < P.L) (i : Fin 10) :
    (paperSpatialMesh P hL).step i = P.L / 10 := by
  rw [paperSpatialMesh_def, uniformSpatialMesh_step]
  norm_num

/-- Discrete forward difference `D^+ u_i = (u_{i+1} - u_i) / (x_{i+1} - x_i)` on subinterval
`i : Fin N`. -/
noncomputable def fwdDiff {N : ℕ} {L : ℝ} (M : SpatialMesh N L) (u : Fin (N + 1) → ℝ)
    (i : Fin N) : ℝ :=
  (u i.succ - u i.castSucc) / (M.nodes i.succ - M.nodes i.castSucc)

theorem fwdDiff_def {N : ℕ} {L : ℝ} (M : SpatialMesh N L) (u : Fin (N + 1) → ℝ) (i : Fin N) :
    fwdDiff M u i = (u i.succ - u i.castSucc) / (M.nodes i.succ - M.nodes i.castSucc) := rfl

/-- Discrete backward difference `D^- u_{i+1} = (u_{i+1} - u_i) / (x_{i+1} - x_i)` indexed by
subinterval `i : Fin N` (representing the backward difference at node `i.succ`). -/
noncomputable def bwdDiff {N : ℕ} {L : ℝ} (M : SpatialMesh N L) (u : Fin (N + 1) → ℝ)
    (i : Fin N) : ℝ :=
  (u i.succ - u i.castSucc) / (M.nodes i.succ - M.nodes i.castSucc)

theorem bwdDiff_def {N : ℕ} {L : ℝ} (M : SpatialMesh N L) (u : Fin (N + 1) → ℝ) (i : Fin N) :
    bwdDiff M u i = (u i.succ - u i.castSucc) / (M.nodes i.succ - M.nodes i.castSucc) := rfl

/-- On any spatial mesh, the backward difference at node `i.succ` agrees with the forward
difference at node `i.castSucc`. -/
@[simp, grind =]
theorem bwdDiff_eq_fwdDiff {N : ℕ} {L : ℝ} (M : SpatialMesh N L) (u : Fin (N + 1) → ℝ)
    (i : Fin N) : bwdDiff M u i = fwdDiff M u i := rfl

/-- Interior second-order finite-difference operator `[D^- D^+] u_{j+1}` on a spatial mesh with
`m + 2` subintervals (`m + 3` nodes), evaluated at interior node index `j.succ` for
`j : Fin (m + 1)`. -/
noncomputable def secondDiff {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (u : Fin (m + 3) → ℝ)
    (j : Fin (m + 1)) : ℝ :=
  (1 / (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc)) *
    ((u j.succ.succ - u j.castSucc.succ) / (M.nodes j.succ.succ - M.nodes j.castSucc.succ) -
      (u j.castSucc.succ - u j.castSucc.castSucc) /
        (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc))

theorem secondDiff_def {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (u : Fin (m + 3) → ℝ)
    (j : Fin (m + 1)) :
    secondDiff M u j =
      (1 / (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc)) *
        ((u j.succ.succ - u j.castSucc.succ) / (M.nodes j.succ.succ - M.nodes j.castSucc.succ) -
          (u j.castSucc.succ - u j.castSucc.castSucc) /
            (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc)) := rfl

/-- Expression of `secondDiff` in terms of `fwdDiff` and `bwdDiff`. -/
theorem secondDiff_eq_fwdDiff_sub_bwdDiff {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (u : Fin (m + 3) → ℝ) (j : Fin (m + 1)) :
    secondDiff M u j =
      (fwdDiff M u j.succ - bwdDiff M u j.castSucc) / M.step j.castSucc := by
  rw [secondDiff_def, fwdDiff_def, bwdDiff_def, SpatialMesh.step_def, Fin.succ_castSucc]
  ring

/-- `secondDiff` is linear in the grid vector `u`. -/
theorem secondDiff_add {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (u v : Fin (m + 3) → ℝ)
    (j : Fin (m + 1)) : secondDiff M (u + v) j = secondDiff M u j + secondDiff M v j := by
  simp only [secondDiff_def, Pi.add_apply]
  ring

/-- `secondDiff` commutes with scalar multiplication in the grid vector `u`. -/
theorem secondDiff_smul {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (α : ℝ)
    (u : Fin (m + 3) → ℝ) (j : Fin (m + 1)) :
    secondDiff M (α • u) j = α * secondDiff M u j := by
  simp only [secondDiff_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- On a uniform spatial mesh with `m + 2` intervals of step `h = L / (m + 2)`, `secondDiff`
reduces to the standard centered three-point stencil `(u_{j+2} - 2 u_{j+1} + u_j) / h^2`. -/
@[simp, grind =]
theorem secondDiff_uniformSpatialMesh {m : ℕ} (L : ℝ) (hL : 0 < L) (u : Fin (m + 3) → ℝ)
    (j : Fin (m + 1)) :
    secondDiff (uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL) u j =
      (u j.succ.succ - 2 * u j.castSucc.succ + u j.castSucc.castSucc) /
        (L / (m + 2 : ℝ)) ^ 2 := by
  let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
  have h1 : M.nodes j.succ.succ - M.nodes j.castSucc.succ = L / (m + 2 : ℝ) := by
    rw [M.rightStep_eq, uniformSpatialMesh_step]
    push_cast
    rfl
  have h0 : M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc = L / (m + 2 : ℝ) := by
    rw [M.leftStep_eq, uniformSpatialMesh_step]
    push_cast
    rfl
  rw [secondDiff_def, h1, h0]
  ring

/-- Exactness on affine functions: `secondDiff M (fun k ↦ a * M.nodes k + b) j = 0` on any
(possibly non-uniform) `SpatialMesh (m + 2) L`. -/
theorem secondDiff_affine {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (a b : ℝ)
    (j : Fin (m + 1)) :
    secondDiff M (fun k ↦ a * M.nodes k + b) j = 0 := by
  have h1 : M.nodes j.succ.succ - M.nodes j.castSucc.succ ≠ 0 := by
    rw [M.rightStep_eq]; exact M.step_ne_zero j.succ
  have h0 : M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc ≠ 0 := by
    rw [M.leftStep_eq]; exact M.step_ne_zero j.castSucc
  rw [secondDiff_def]
  have hf1 :
      ((a * M.nodes j.succ.succ + b) - (a * M.nodes j.castSucc.succ + b)) /
        (M.nodes j.succ.succ - M.nodes j.castSucc.succ) = a := by
    field_simp [h1]; ring
  have hf0 :
      ((a * M.nodes j.castSucc.succ + b) - (a * M.nodes j.castSucc.castSucc + b)) /
        (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc) = a := by
    field_simp [h0]; ring
  rw [hf1, hf0, sub_self, mul_zero]

/-- Exactness on quadratic functions on any `SpatialMesh (m + 2) L`: evaluating `secondDiff` on
`k ↦ a * (M.nodes k)^2 + b * M.nodes k + c` produces `2 * a` when the adjacent mesh spacings
coincide, and in general `a * (x_{j+2} - x_j) / (x_{j+1} - x_j)`. -/
theorem secondDiff_quadratic_general {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (a b c : ℝ)
    (j : Fin (m + 1)) :
    secondDiff M (fun k ↦ a * (M.nodes k) ^ 2 + b * M.nodes k + c) j =
      a * ((M.nodes j.succ.succ - M.nodes j.castSucc.castSucc) /
        (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc)) := by
  have h1 : M.nodes j.succ.succ - M.nodes j.castSucc.succ ≠ 0 := by
    rw [M.rightStep_eq]; exact M.step_ne_zero j.succ
  have h0 : M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc ≠ 0 := by
    rw [M.leftStep_eq]; exact M.step_ne_zero j.castSucc
  rw [secondDiff_def]
  have hq1 :
      ((a * (M.nodes j.succ.succ) ^ 2 + b * M.nodes j.succ.succ + c) -
        (a * (M.nodes j.castSucc.succ) ^ 2 + b * M.nodes j.castSucc.succ + c)) /
        (M.nodes j.succ.succ - M.nodes j.castSucc.succ) =
        a * (M.nodes j.succ.succ + M.nodes j.castSucc.succ) + b := by
    field_simp [h1]; ring
  have hq0 :
      ((a * (M.nodes j.castSucc.succ) ^ 2 + b * M.nodes j.castSucc.succ + c) -
        (a * (M.nodes j.castSucc.castSucc) ^ 2 + b * M.nodes j.castSucc.castSucc + c)) /
        (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc) =
        a * (M.nodes j.castSucc.succ + M.nodes j.castSucc.castSucc) + b := by
    field_simp [h0]; ring
  rw [hq1, hq0]
  ring

/-- On a uniform spatial mesh, `secondDiff` reproduces the exact second derivative `2 * a` on
quadratic polynomials `x ↦ a * x ^ 2 + b * x + c`. -/
theorem secondDiff_quadratic {m : ℕ} (L : ℝ) (hL : 0 < L) (a b c : ℝ) (j : Fin (m + 1)) :
    let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
    secondDiff M (fun k ↦ a * (M.nodes k) ^ 2 + b * M.nodes k + c) j = 2 * a := by
  dsimp only
  let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
  rw [secondDiff_quadratic_general M a b c j]
  have hdiff1 : M.nodes j.succ.succ - M.nodes j.castSucc.castSucc =
      2 * (L / ((m + 2 : ℕ) : ℝ)) := by
    rw [show M.nodes j.succ.succ - M.nodes j.castSucc.castSucc =
      (M.nodes j.succ.succ - M.nodes j.castSucc.succ) +
        (M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc) by ring,
      M.rightStep_eq, M.leftStep_eq, uniformSpatialMesh_step, uniformSpatialMesh_step]
    ring
  have hdiff0 : M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc =
      L / ((m + 2 : ℕ) : ℝ) := by
    rw [M.leftStep_eq, uniformSpatialMesh_step]
  have hstep_ne : L / ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hdiff1, hdiff0, mul_div_cancel_right₀ _ hstep_ne]
  ring

/-- **Quantitative second-order consistency error bound** for the centered three-point stencil on
`[x - h, x + h]`: for any $C^4$ function `f : ℝ → ℝ` on `[x - h, x + h]` with
`|iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ| ≤ K` throughout `[x - h, x + h]`, the
centered second difference approximates `iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x`
within `(K / 12) * h ^ 2`. -/
theorem abs_centeredSecondDiff_sub_iteratedDerivWithin_le {f : ℝ → ℝ} {x h K : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 4 f (Set.Icc (x - h) (x + h)))
    (hK : ∀ ξ ∈ Set.Icc (x - h) (x + h),
      |iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ| ≤ K) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
      iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x| ≤ (K / 12) * h ^ 2 := by
  have hx_lt_plus : x < x + h := lt_add_of_pos_right x hh
  have hminus_lt_x : x - h < x := sub_lt_self x hh
  have hsub_plus : Set.uIcc x (x + h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_le hx_lt_plus.le]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hsub_minus : Set.uIcc x (x - h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_ge hminus_lt_x.le]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hf_plus : ContDiffOn ℝ 4 f (Set.uIcc x (x + h)) := hf.mono hsub_plus
  have hf_minus : ContDiffOn ℝ 4 f (Set.uIcc x (x - h)) := hf.mono hsub_minus
  have hd_plus : DifferentiableOn ℝ (iteratedDerivWithin 3 f (Set.uIcc x (x + h)))
      (Set.uIoo x (x + h)) :=
    (hf_plus.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_uIcc hx_lt_plus.ne)).mono Set.Ioo_subset_Icc_self
  have hd_minus : DifferentiableOn ℝ (iteratedDerivWithin 3 f (Set.uIcc x (x - h)))
      (Set.uIoo x (x - h)) :=
    (hf_minus.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_uIcc hminus_lt_x.ne')).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ₁, hξ₁_mem, hrem₁⟩ := taylor_mean_remainder_lagrange hx_lt_plus.ne
    hf_plus.of_succ hd_plus
  obtain ⟨ξ₂, hξ₂_mem, hrem₂⟩ := taylor_mean_remainder_lagrange hminus_lt_x.ne'
    hf_minus.of_succ hd_minus
  have hξ₁_icc : ξ₁ ∈ Set.Icc (x - h) (x + h) := hsub_plus (Set.Ioo_subset_Icc_self hξ₁_mem)
  have hξ₂_icc : ξ₂ ∈ Set.Icc (x - h) (x + h) := hsub_minus (Set.Ioo_subset_Icc_self hξ₂_mem)
  have hbig : UniqueDiffOn ℝ (Set.Icc (x - h) (x + h)) := uniqueDiffOn_Icc (by linarith)
  have hderiv_eq : ∀ {s : Set ℝ} {ξ : ℝ} (hs : s ⊆ Set.Icc (x - h) (x + h))
      (hus : UniqueDiffOn ℝ s) (hξ : ξ ∈ interior s) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 4),
      iteratedDerivWithin k f s ξ = iteratedDerivWithin k f (Set.Icc (x - h) (x + h)) ξ := by
    intro s ξ hs hus hξ k hk
    have hcd4 : ContDiffAt ℝ 4 f ξ :=
      hf.contDiffAt (mem_nhds_iff.mpr ⟨interior s,
        (interior_mono hs).trans interior_subset, isOpen_interior, hξ⟩)
    have hcd : ContDiffAt ℝ k f ξ := hcd4.of_le hk
    rw [iteratedDerivWithin_eq_iteratedDeriv hus hcd (interior_subset hξ),
      iteratedDerivWithin_eq_iteratedDeriv hbig hcd (hs (interior_subset hξ))]
  have hcd_sub : ∀ {s : Set ℝ} (hs : s ⊆ Set.Icc (x - h) (x + h)) (hus : UniqueDiffOn ℝ s)
      (hx_s : x ∈ s) (k : ℕ) (hk : k ≤ 3),
      iteratedDerivWithin k f s x = iteratedDerivWithin k f (Set.Icc (x - h) (x + h)) x := by
    intro s hs hus hx_s k hk
    have hk4 : (k : WithTop ℕ∞) ≤ 4 := by norm_cast; omega
    have hcd4 : ContDiffAt ℝ 4 f x :=
      hf.contDiffAt (Icc_mem_nhds_iff.mpr ⟨hminus_lt_x, hx_lt_plus⟩)
    have hcd : ContDiffAt ℝ k f x := hcd4.of_le hk4
    rw [iteratedDerivWithin_eq_iteratedDeriv hus hcd hx_s,
      iteratedDerivWithin_eq_iteratedDeriv hbig hcd (hs hx_s)]
  have ht_x_plus : taylorWithinEval f 3 (Set.uIcc x (x + h)) x (x + h) =
      f x + iteratedDerivWithin 1 f (Set.Icc (x - h) (x + h)) x * h +
        iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x * h ^ 2 / 2 +
        iteratedDerivWithin 3 f (Set.Icc (x - h) (x + h)) x * h ^ 3 / 6 := by
    have hu : UniqueDiffOn ℝ (Set.uIcc x (x + h)) := uniqueDiffOn_uIcc hx_lt_plus.ne
    have hcd : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc x (x + h)) x =
        iteratedDerivWithin k f (Set.Icc (x - h) (x + h)) x := fun k hk ↦
      hcd_sub hsub_plus hu Set.left_mem_uIcc k hk
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_zero, smul_eq_mul, add_sub_cancel_left]
    rw [hcd 1 (by norm_num), hcd 2 (by norm_num), hcd 3 (by norm_num)]
    norm_num [Nat.factorial]
    ring
  have ht_x_minus : taylorWithinEval f 3 (Set.uIcc x (x - h)) x (x - h) =
      f x - iteratedDerivWithin 1 f (Set.Icc (x - h) (x + h)) x * h +
        iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x * h ^ 2 / 2 -
        iteratedDerivWithin 3 f (Set.Icc (x - h) (x + h)) x * h ^ 3 / 6 := by
    have hu : UniqueDiffOn ℝ (Set.uIcc x (x - h)) := uniqueDiffOn_uIcc hminus_lt_x.ne'
    have hcd : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc x (x - h)) x =
        iteratedDerivWithin k f (Set.Icc (x - h) (x + h)) x := fun k hk ↦
      hcd_sub hsub_minus hu Set.left_mem_uIcc k hk
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_zero, smul_eq_mul, sub_sub_cancel_left]
    rw [hcd 1 (by norm_num), hcd 2 (by norm_num), hcd 3 (by norm_num)]
    norm_num [Nat.factorial]
    ring
  have he1 : iteratedDerivWithin 4 f (Set.uIcc x (x + h)) ξ₁ =
      iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₁ := by
    refine hderiv_eq hsub_plus (uniqueDiffOn_uIcc hx_lt_plus.ne) ?_ 4 le_rfl
    rw [Set.uIcc_of_le hx_lt_plus.le, interior_Icc]
    rwa [Set.uIoo_of_le hx_lt_plus.le] at hξ₁_mem
  have he2 : iteratedDerivWithin 4 f (Set.uIcc x (x - h)) ξ₂ =
      iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₂ := by
    refine hderiv_eq hsub_minus (uniqueDiffOn_uIcc hminus_lt_x.ne') ?_ 4 le_rfl
    rw [Set.uIcc_of_ge hminus_lt_x.le, interior_Icc]
    rwa [Set.uIoo_of_ge hminus_lt_x.le] at hξ₂_mem
  have hsum :
      f (x + h) - 2 * f x + f (x - h) -
        iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x * h ^ 2 =
        (iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₁ +
          iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₂) * h ^ 4 / 24 := by
    rw [ht_x_plus, he1, show (x + h - x) ^ (3 + 1) = h ^ 4 by ring] at hrem₁
    rw [ht_x_minus, he2, show (x - h - x) ^ (3 + 1) = h ^ 4 by ring] at hrem₂
    norm_num [Nat.factorial] at hrem₁ hrem₂
    linarith
  have hh2_ne : h ^ 2 ≠ 0 := (pow_pos hh 2).ne'
  have hdiv :
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 -
        iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x =
        (iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₁ +
          iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₂) * h ^ 2 / 24 := by
    field_simp [hh2_ne]
    linarith
  rw [hdiv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_mul,
    abs_of_pos (pow_pos hh 2)]
  have htri :
      |iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₁ +
        iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₂| ≤ 2 * K :=
    (abs_add_le _ _).trans (by linarith [hK ξ₁ hξ₁_icc, hK ξ₂ hξ₂_icc])
  calc
    |iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₁ +
        iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ₂| * h ^ 2 / 24
      ≤ (2 * K) * h ^ 2 / 24 := by gcongr
    _ = (K / 12) * h ^ 2 := by ring

/-- Global `C^4` version of the $O(h^2)$ centered second-difference consistency bound using
`iteratedDeriv 2 f x`. -/
theorem abs_centeredSecondDiff_sub_iteratedDeriv_le {f : ℝ → ℝ} {x h K : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 4 f)
    (hK : ∀ ξ ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 4 f ξ| ≤ K) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ (K / 12) * h ^ 2 := by
  have hbig : UniqueDiffOn ℝ (Set.Icc (x - h) (x + h)) := uniqueDiffOn_Icc (by linarith)
  have hx_mem : x ∈ Set.Icc (x - h) (x + h) := ⟨by linarith, by linarith⟩
  have h2 : iteratedDerivWithin 2 f (Set.Icc (x - h) (x + h)) x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hbig (hf.contDiffAt.of_le (by norm_num)) hx_mem
  have hK' : ∀ ξ ∈ Set.Icc (x - h) (x + h),
      |iteratedDerivWithin 4 f (Set.Icc (x - h) (x + h)) ξ| ≤ K := fun ξ hξ ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hbig hf.contDiffAt hξ]
    exact hK ξ hξ
  simpa only [h2] using abs_centeredSecondDiff_sub_iteratedDerivWithin_le hh hf.contDiffOn hK'

/-- Uniform spatial mesh specialization of the $O(h^2)$ second-difference consistency error bound
for `secondDiff` at interior node `j : Fin (m + 1)`. -/
theorem abs_secondDiff_uniformSpatialMesh_sub_iteratedDeriv_le {m : ℕ} {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} {K : ℝ} (hf : ContDiff ℝ 4 f)
    (hK : ∀ x ∈ Set.Icc 0 L, |iteratedDeriv 4 f x| ≤ K) (j : Fin (m + 1)) :
    let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
    let h := L / (m + 2 : ℝ)
    |secondDiff M (fun k ↦ f (M.nodes k)) j - iteratedDeriv 2 f (M.nodes j.castSucc.succ)| ≤
      (K / 12) * h ^ 2 := by
  dsimp only
  let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
  let h := L / (m + 2 : ℝ)
  have hh : 0 < h := div_pos hL (by positivity)
  have hx_eq_plus : M.nodes j.succ.succ = M.nodes j.castSucc.succ + h := by
    have hdiff : M.nodes j.succ.succ - M.nodes j.castSucc.succ = h := by
      rw [M.rightStep_eq, uniformSpatialMesh_step]
      push_cast
      rfl
    linarith
  have hx_eq_minus : M.nodes j.castSucc.castSucc = M.nodes j.castSucc.succ - h := by
    have hdiff : M.nodes j.castSucc.succ - M.nodes j.castSucc.castSucc = h := by
      rw [M.leftStep_eq, uniformSpatialMesh_step]
      push_cast
      rfl
    linarith
  have h_sub_mem : Set.Icc (M.nodes j.castSucc.succ - h) (M.nodes j.castSucc.succ + h) ⊆
      Set.Icc 0 L := by
    rw [← hx_eq_minus, ← hx_eq_plus]
    intro y hy
    have h0 : (0 : ℝ) ≤ M.nodes j.castSucc.castSucc := by
      calc
        (0 : ℝ) = M.nodes 0 := M.zero_eq.symm
        _ ≤ M.nodes j.castSucc.castSucc := M.strictMono.monotone (Fin.zero_le _)
    have hL' : M.nodes j.succ.succ ≤ L := by
      calc
        M.nodes j.succ.succ ≤ M.nodes (Fin.last (m + 2)) := M.strictMono.monotone (Fin.le_last _)
        _ = L := M.last_eq
    exact ⟨h0.trans hy.1, hy.2.trans hL'⟩
  rw [secondDiff_uniformSpatialMesh L hL, hx_eq_plus, hx_eq_minus]
  exact abs_centeredSecondDiff_sub_iteratedDeriv_le hh hf fun ξ hξ ↦ hK ξ (h_sub_mem hξ)

/-! ### 2. Discrete Reaction Updates and RK4 Integrator -/

/-- Discrete initial $\mathrm{Pt}^{2+}$ concentration profile $c^0_h = 0$. -/
def initialConc (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 0

theorem initialConc_def (N : ℕ) : initialConc N = fun _ ↦ 0 := rfl

/-- Discrete initial platinum nanoparticle diameter profile $d^0_h = d_{\mathrm{Pt}}$. -/
def initialDiam (P : PtCatalyst) (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ P.dPt

theorem initialDiam_def (P : PtCatalyst) (N : ℕ) : initialDiam P N = fun _ ↦ P.dPt := rfl

/-- Discrete initial platinum oxide coverage profile $\theta^0_h = 0$. -/
def initialTheta (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 0

theorem initialTheta_def (N : ℕ) : initialTheta N = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem initialConc_apply (N : ℕ) (k : Fin (N + 1)) : initialConc N k = 0 := rfl

@[simp, grind =]
theorem initialDiam_apply (P : PtCatalyst) (N : ℕ) (k : Fin (N + 1)) :
    initialDiam P N k = P.dPt := rfl

@[simp, grind =]
theorem initialTheta_apply (N : ℕ) (k : Fin (N + 1)) : initialTheta N k = 0 := rfl

/-- Discrete explicit nodal update for platinum nanoparticle diameter:
`d^l_k = d^{l-1}_k - τ Ω r_dissol(T, c^{l-1}_k, d^{l-1}_k, θ^{l-1}_k, V)`. -/
noncomputable def stepDiameter (P : PtCatalyst) (T V τ : ℝ) {n : ℕ}
    (c d θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  d k - τ * P.Omega * P.rDissol T (c k) (d k) (θ k) V

theorem stepDiameter_def (P : PtCatalyst) (T V τ : ℝ) {n : ℕ}
    (c d θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    stepDiameter P T V τ c d θ k =
      d k - τ * P.Omega * P.rDissol T (c k) (d k) (θ k) V := rfl

/-- Discrete explicit nodal update for platinum oxide coverage:
$\theta^l_k = \theta^{l-1}_k + \tau \bigl(r_{\mathrm{oxide}}(T, \theta^{l-1}_k, V) / \Gamma
+ (2 \Omega \theta^{l-1}_k / d^{l-1}_k) r_{\mathrm{dissol}}(T, c^{l-1}_k, d^{l-1}_k,
\theta^{l-1}_k, V)\bigr)$. -/
noncomputable def stepCoverage (P : PtCatalyst) (T V τ : ℝ) {n : ℕ}
    (c d θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  θ k + τ * (P.rOxide T (θ k) V / P.Gamma +
    (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V)

theorem stepCoverage_def (P : PtCatalyst) (T V τ : ℝ) {n : ℕ}
    (c d θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    stepCoverage P T V τ c d θ k =
      θ k + τ * (P.rOxide T (θ k) V / P.Gamma +
        (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V) := rfl

/-- The classical 4-stage explicit Runge–Kutta (RK4) Butcher tableau with nodes `(0, 1/2, 1/2, 1)`
and weights `(1/6, 1/3, 1/3, 1/6)`. -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦ match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

theorem rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
       fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
       fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

/-- `rk4Tableau` is an explicit Butcher tableau (`a_{ij} = 0` for `i ≤ j`). -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- `rk4Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_four, rk4Tableau]

/-- `rk4Tableau` satisfies all classical Butcher order conditions up to order 3 (`IsOrderThree`). -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num [rk4Tableau]

/-! ### 3. IMEX2 Diffusion-Reaction Scheme, Mixed Boundary Conditions, and M-Matrix -/

/-- Mixed discrete Neumann–Dirichlet boundary conditions on a grid with `m + 2` subintervals
(`m + 3` nodes): zero-flux `u 0 = u 1` at `x = 0` and homogeneous Dirichlet
`u (Fin.last (m + 2)) = 0` at `x = L`. -/
def HasMixedDiscreteBC {m : ℕ} (u : Fin (m + 3) → ℝ) : Prop :=
  u 0 = u 1 ∧ u (Fin.last (m + 2)) = 0

theorem hasMixedDiscreteBC_def {m : ℕ} (u : Fin (m + 3) → ℝ) :
    HasMixedDiscreteBC u = (u 0 = u 1 ∧ u (Fin.last (m + 2)) = 0) := rfl

@[simp, grind =]
theorem hasMixedDiscreteBC_iff {m : ℕ} {u : Fin (m + 3) → ℝ} :
    HasMixedDiscreteBC u ↔ u 0 = u 1 ∧ u (Fin.last (m + 2)) = 0 := Iff.rfl

/-- Reconstruction of a full `(m + 3)`-node vector satisfying `HasMixedDiscreteBC` from its
`m + 1` interior nodal values `v : Fin (m + 1) → ℝ`: node `0` copies `v 0`, interior nodes
`j.castSucc.succ` take `v j`, and the right boundary node `m + 2` is `0`. -/
def extendWithMixedBC {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 3) → ℝ
  | ⟨0, _⟩ => v 0
  | ⟨k + 1, _⟩ =>
      if h : k < m + 1 then v ⟨k, h⟩ else 0

@[simp, grind =]
theorem extendWithMixedBC_zero {m : ℕ} (v : Fin (m + 1) → ℝ) :
    extendWithMixedBC v 0 = v 0 := rfl

@[simp, grind =]
theorem extendWithMixedBC_one {m : ℕ} (v : Fin (m + 1) → ℝ) :
    extendWithMixedBC v 1 = v 0 := by
  change (if h : 0 < m + 1 then v ⟨0, h⟩ else 0) = v 0
  rw [dite_eq_left (Nat.zero_lt_succ m)]
  rfl

@[simp, grind =]
theorem extendWithMixedBC_interior {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    extendWithMixedBC v j.castSucc.succ = v j := by
  change (if h : j.1 < m + 1 then v ⟨j.1, h⟩ else 0) = v j
  rw [dite_eq_left j.isLt]

@[simp, grind =]
theorem extendWithMixedBC_last {m : ℕ} (v : Fin (m + 1) → ℝ) :
    extendWithMixedBC v (Fin.last (m + 2)) = 0 := by
  change (if h : m + 1 < m + 1 then v ⟨m + 1, h⟩ else 0) = 0
  rw [dite_eq_right (lt_irrefl (m + 1))]

/-- Every extended vector `extendWithMixedBC v` satisfies `HasMixedDiscreteBC`. -/
theorem hasMixedDiscreteBC_extendWithMixedBC {m : ℕ} (v : Fin (m + 1) → ℝ) :
    HasMixedDiscreteBC (extendWithMixedBC v) := by
  rw [hasMixedDiscreteBC_iff]
  exact ⟨by rw [extendWithMixedBC_zero, extendWithMixedBC_one], extendWithMixedBC_last v⟩

/-- Interior restriction of a discrete grid function `u : Fin (m + 3) → ℝ` to `Fin (m + 1)`. -/
def interiorNodes {m : ℕ} (u : Fin (m + 3) → ℝ) (j : Fin (m + 1)) : ℝ :=
  u j.castSucc.succ

theorem interiorNodes_def {m : ℕ} (u : Fin (m + 3) → ℝ) (j : Fin (m + 1)) :
    interiorNodes u j = u j.castSucc.succ := rfl

/-- Reconstruction theorem: if `u : Fin (m + 3) → ℝ` satisfies `HasMixedDiscreteBC u`, then
`extendWithMixedBC (interiorNodes u) = u`. -/
theorem extendWithMixedBC_interiorNodes {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hbc : HasMixedDiscreteBC u) : extendWithMixedBC (interiorNodes u) = u := by
  funext k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    calc
      extendWithMixedBC (interiorNodes u) ⟨0, hk⟩ = interiorNodes u 0 := rfl
      _ = u 1 := by simp [interiorNodes_def]
      _ = u ⟨0, hk⟩ := hbc.1.symm
  | succ r =>
    by_cases hr : r < m + 1
    · have hk' : (⟨r + 1, hk⟩ : Fin (m + 3)) = (⟨r, hr⟩ : Fin (m + 1)).castSucc.succ := by
        ext; rfl
      rw [hk', extendWithMixedBC_interior, interiorNodes_def]
    · have hr_eq : r = m + 1 := by omega
      subst hr_eq
      have hlast : (⟨m + 2, hk⟩ : Fin (m + 3)) = Fin.last (m + 2) := by ext; rfl
      rw [hlast, extendWithMixedBC_last, hbc.2]

/-- Stage-1 implicit IMEX equation with mixed discrete boundary conditions: for
`cHalf : Fin (m + 3) → ℝ` satisfying `HasMixedDiscreteBC cHalf`, every interior node
`j : Fin (m + 1)` satisfies
$c^{l-1/2}_{j+1} - w \tau \sqrt{\varepsilon} D_{\mathrm{Pt}} [D^- D^+] c^{l-1/2}_{j+1}
= c^{l-1}_{j+1} + w \tau B_3 (d^l_{j+1})^2 r_{\mathrm{dissol}}(T, c^{l-1}_{j+1}, d^l_{j+1},
\theta^l_{j+1}, V)$. -/
def IsIMEXStageOne (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (T V w τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) : Prop :=
  HasMixedDiscreteBC cHalf ∧
    ∀ j : Fin (m + 1),
      cHalf j.castSucc.succ - w * τ * Real.sqrt P.eps * P.DPt * secondDiff M cHalf j =
        cPrev j.castSucc.succ +
          w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
            P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
              (thetaNext j.castSucc.succ) V

theorem isIMEXStageOne_def (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (T V w τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) :
    IsIMEXStageOne P M T V w τ cPrev dNext thetaNext cHalf =
      (HasMixedDiscreteBC cHalf ∧
        ∀ j : Fin (m + 1),
          cHalf j.castSucc.succ - w * τ * Real.sqrt P.eps * P.DPt * secondDiff M cHalf j =
            cPrev j.castSucc.succ +
              w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
                P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
                  (thetaNext j.castSucc.succ) V) := rfl

@[simp, grind =]
theorem isIMEXStageOne_iff {P : PtCatalyst} {m : ℕ} {L : ℝ} {M : SpatialMesh (m + 2) L}
    {T V w τ : ℝ} {cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ} :
    IsIMEXStageOne P M T V w τ cPrev dNext thetaNext cHalf ↔
      HasMixedDiscreteBC cHalf ∧
        ∀ j : Fin (m + 1),
          cHalf j.castSucc.succ - w * τ * Real.sqrt P.eps * P.DPt * secondDiff M cHalf j =
            cPrev j.castSucc.succ +
              w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
                P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
                  (thetaNext j.castSucc.succ) V := Iff.rfl

/-- Stage-2 IMEX corrector on interior nodes with mixed discrete boundary conditions enforced at
`0` (`c^l_0 = c^l_1`) and `m + 2` (`c^l_{m+2} = 0`). -/
noncomputable def imexCorrector (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (T V τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) : Fin (m + 3) → ℝ :=
  extendWithMixedBC fun j : Fin (m + 1) ↦
    cPrev j.castSucc.succ +
      τ * (Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
        P.B3 * (dNext j.castSucc.succ) ^ 2 *
          P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
            (thetaNext j.castSucc.succ) V)

theorem imexCorrector_def (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (T V τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) :
    imexCorrector P M T V τ cPrev dNext thetaNext cHalf =
      extendWithMixedBC fun j : Fin (m + 1) ↦
        cPrev j.castSucc.succ +
          τ * (Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
            P.B3 * (dNext j.castSucc.succ) ^ 2 *
              P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
                (thetaNext j.castSucc.succ) V) := rfl

/-- The Stage-2 IMEX corrector satisfies the mixed discrete Neumann–Dirichlet boundary
conditions. -/
theorem imexCorrector_hasMixedDiscreteBC (P : PtCatalyst) {m : ℕ} {L : ℝ}
    (M : SpatialMesh (m + 2) L) (T V τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) :
    HasMixedDiscreteBC (imexCorrector P M T V τ cPrev dNext thetaNext cHalf) :=
  hasMixedDiscreteBC_extendWithMixedBC _

@[simp, grind =]
theorem imexCorrector_interior (P : PtCatalyst) {m : ℕ} {L : ℝ}
    (M : SpatialMesh (m + 2) L) (T V τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ)
    (j : Fin (m + 1)) :
    imexCorrector P M T V τ cPrev dNext thetaNext cHalf j.castSucc.succ =
      cPrev j.castSucc.succ +
        τ * (Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
          P.B3 * (dNext j.castSucc.succ) ^ 2 *
            P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
              (thetaNext j.castSucc.succ) V) := by
  rw [imexCorrector_def, extendWithMixedBC_interior]

/-- Interior `(m + 1) × (m + 1)` linear-system matrix representing `u_{j+1} - κ * [D^- D^+] u_{j+1}`
for `j : Fin (m + 1)` after substituting the mixed discrete boundary conditions `u 0 = u 1` and
`u (m + 2) = 0`. -/
noncomputable def imexImplicitMatrix {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (κ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    let hL := M.step i.castSucc
    let hR := M.step i.succ
    if i = j then
      if i.1 = 0 then 1 + κ / (hL * hR) else 1 + κ * (1 / hL + 1 / hR) / hL
    else if j.1 + 1 = i.1 then
      -(κ / (hL * hL))
    else if i.1 + 1 = j.1 then
      -(κ / (hL * hR))
    else
      0

theorem imexImplicitMatrix_def {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (κ : ℝ) :
    imexImplicitMatrix M κ = Matrix.of fun i j ↦
      let hL := M.step i.castSucc
      let hR := M.step i.succ
      if i = j then
        if i.1 = 0 then 1 + κ / (hL * hR) else 1 + κ * (1 / hL + 1 / hR) / hL
      else if j.1 + 1 = i.1 then
        -(κ / (hL * hL))
      else if i.1 + 1 = j.1 then
        -(κ / (hL * hR))
      else
        0 := rfl

private lemma secondDiff_extendWithMixedBC {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    secondDiff M (extendWithMixedBC v) i =
      ((if hR : i.1 + 1 < m + 1 then v ⟨i.1 + 1, hR⟩ else 0) - v i) /
          (M.step i.castSucc * M.step i.succ) -
        (v i - (if hL : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else v i)) /
          (M.step i.castSucc * M.step i.castSucc) := by
  rw [secondDiff_def]
  have hstepR : M.nodes i.succ.succ - M.nodes i.castSucc.succ = M.step i.succ := M.rightStep_eq i
  have hstepL : M.nodes i.castSucc.succ - M.nodes i.castSucc.castSucc = M.step i.castSucc :=
    M.leftStep_eq i
  have hmid : extendWithMixedBC v i.castSucc.succ = v i := extendWithMixedBC_interior v i
  have hright : extendWithMixedBC v i.succ.succ =
      if hR : i.1 + 1 < m + 1 then v ⟨i.1 + 1, hR⟩ else 0 := by
    by_cases hR : i.1 + 1 < m + 1
    · have hi' : i.succ.succ = (⟨i.1 + 1, hR⟩ : Fin (m + 1)).castSucc.succ := by
        ext; simp [Fin.val_succ]
      rw [hi', extendWithMixedBC_interior, dite_eq_left hR]
    · have hlast : i.1 + 1 = m + 1 := by omega
      have hi' : i.succ.succ = Fin.last (m + 2) := by
        ext; simp [Fin.val_succ, Fin.val_last, hlast]
      rw [hi', extendWithMixedBC_last, dite_eq_right hR]
  have hleft : extendWithMixedBC v i.castSucc.castSucc =
      if hL : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else v i := by
    by_cases hL : 0 < i.1
    · have hi' : i.castSucc.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).castSucc.succ := by
        ext; simp [Fin.val_castSucc]; omega
      rw [hi', extendWithMixedBC_interior, dite_eq_left hL]
    · have hi0 : i.1 = 0 := by omega
      have h0 : i = 0 := Fin.ext hi0
      have hi' : i.castSucc.castSucc = 0 := by ext; simp [Fin.val_castSucc, hi0]
      rw [hi', extendWithMixedBC_zero, dite_eq_right hL, h0]
  rw [hstepR, hstepL, hmid, hright, hleft]
  ring

/-- Matrix-vector product equivalence: for any interior vector `v : Fin (m + 1) → ℝ`,
`((imexImplicitMatrix M κ) *ᵥ v) i` equals `v i - κ * secondDiff M (extendWithMixedBC v) i`. -/
theorem imexImplicitMatrix_mulVec_apply {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (κ : ℝ)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (imexImplicitMatrix M κ *ᵥ v) i =
      v i - κ * secondDiff M (extendWithMixedBC v) i := by
  classical
  rw [Matrix.mulVec_apply, Matrix.row, dotProduct, secondDiff_extendWithMixedBC]
  have hsum_split :
      (∑ j : Fin (m + 1), imexImplicitMatrix M κ i j * v j) =
        imexImplicitMatrix M κ i i * v i +
          (∑ j ∈ Finset.univ.erase i, imexImplicitMatrix M κ i j * v j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ imexImplicitMatrix M κ i j * v j)
      (Finset.mem_univ i)).symm
  have hdiag : imexImplicitMatrix M κ i i =
      if i.1 = 0 then 1 + κ / (M.step i.castSucc * M.step i.succ)
      else 1 + κ * (1 / M.step i.castSucc + 1 / M.step i.succ) / M.step i.castSucc := by
    simp [imexImplicitMatrix]
  have hleft_sum :
      (∑ j ∈ Finset.univ.erase i with j.1 + 1 = i.1, imexImplicitMatrix M κ i j * v j) =
        if hL : 0 < i.1 then -(κ / (M.step i.castSucc * M.step i.castSucc)) *
          v ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases hL : 0 < i.1
    · let jl : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
      have hjl_ne : jl ≠ i := by intro h; have := congrArg Fin.val h; dsimp [jl] at this; omega
      have hset : (Finset.univ.erase i).filter (fun j ↦ j.1 + 1 = i.1) = {jl} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, Fin.ext_iff, jl]
        constructor
        · rintro ⟨⟨_, -⟩, h1⟩; omega
        · intro h
          have hj : j = jl := Fin.ext h
          subst hj
          exact ⟨⟨hjl_ne, trivial⟩, by dsimp [jl]; omega⟩
      rw [hset, Finset.sum_singleton, dite_eq_left hL]
      have hmat : imexImplicitMatrix M κ i jl = -(κ / (M.step i.castSucc * M.step i.castSucc)) := by
        have hne : i ≠ jl := hjl_ne.symm
        have h1 : jl.1 + 1 = i.1 := by dsimp [jl]; omega
        simp [imexImplicitMatrix, hne, h1]
      rw [hmat]
    · have hset : (Finset.univ.erase i).filter (fun j ↦ j.1 + 1 = i.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          Finset.notMem_empty, iff_false]
        rintro ⟨_, h1⟩; omega
      rw [hset, Finset.sum_empty, dite_eq_right hL]
  have hright_sum :
      (∑ j ∈ Finset.univ.erase i with i.1 + 1 = j.1, imexImplicitMatrix M κ i j * v j) =
        if hR : i.1 + 1 < m + 1 then -(κ / (M.step i.castSucc * M.step i.succ)) *
          v ⟨i.1 + 1, hR⟩ else 0 := by
    by_cases hR : i.1 + 1 < m + 1
    · let jr : Fin (m + 1) := ⟨i.1 + 1, hR⟩
      have hjr_ne : jr ≠ i := by intro h; have := congrArg Fin.val h; dsimp [jr] at this; omega
      have hset : (Finset.univ.erase i).filter (fun j ↦ i.1 + 1 = j.1) = {jr} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, Fin.ext_iff, jr]
        constructor
        · rintro ⟨⟨_, -⟩, h2⟩; omega
        · intro h
          have hj : j = jr := Fin.ext h
          subst hj
          exact ⟨⟨hjr_ne, trivial⟩, rfl⟩
      rw [hset, Finset.sum_singleton, dite_eq_left hR]
      have hmat : imexImplicitMatrix M κ i jr = -(κ / (M.step i.castSucc * M.step i.succ)) := by
        have hne : i ≠ jr := hjr_ne.symm
        have h1 : ¬ (jr.1 + 1 = i.1) := by dsimp [jr]; omega
        have h2 : i.1 + 1 = jr.1 := by dsimp [jr]
        simp [imexImplicitMatrix, hne, h1, h2]
      rw [hmat]
    · have hset : (Finset.univ.erase i).filter (fun j ↦ i.1 + 1 = j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩; omega
      rw [hset, Finset.sum_empty, dite_eq_right hR]
  have hoff_split :
      (∑ j ∈ Finset.univ.erase i, imexImplicitMatrix M κ i j * v j) =
        (∑ j ∈ Finset.univ.erase i with j.1 + 1 = i.1, imexImplicitMatrix M κ i j * v j) +
          (∑ j ∈ Finset.univ.erase i with i.1 + 1 = j.1, imexImplicitMatrix M κ i j * v j) := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
      (fun j ↦ j.1 + 1 = i.1) (fun j ↦ imexImplicitMatrix M κ i j * v j)).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.erase i).filter (fun j ↦ ¬ (j.1 + 1 = i.1)))
      (fun j ↦ i.1 + 1 = j.1) (fun j ↦ imexImplicitMatrix M κ i j * v j)).symm
    have hfilter_eq :
        ((Finset.univ.erase i).filter (fun j ↦ ¬ (j.1 + 1 = i.1))).filter (fun j ↦ i.1 + 1 = j.1) =
          (Finset.univ.erase i).filter (fun j ↦ i.1 + 1 = j.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
      exact ⟨fun ⟨⟨⟨hne, _⟩, _⟩, h2⟩ ↦ ⟨⟨hne, trivial⟩, h2⟩,
        fun ⟨⟨hne, _⟩, h2⟩ ↦ ⟨⟨⟨hne, trivial⟩, fun h1 ↦ by omega⟩, h2⟩⟩
    have hzero :
        ∑ j ∈ ((Finset.univ.erase i).filter (fun j ↦ ¬ (j.1 + 1 = i.1))).filter
            (fun j ↦ ¬ (i.1 + 1 = j.1)),
          imexImplicitMatrix M κ i j * v j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hj
      have hne : i ≠ j := hj.1.1.1.symm
      have h1 : ¬ (j.1 + 1 = i.1) := hj.1.2
      have h2 : ¬ (i.1 + 1 = j.1) := hj.2
      simp [imexImplicitMatrix, hne, h1, h2]
    rw [hsplit1, hsplit2, hfilter_eq, hzero, add_zero]
  rw [hsum_split, hoff_split, hdiag, hleft_sum, hright_sum]
  by_cases hL : 0 < i.1 <;> by_cases hR : i.1 + 1 < m + 1
  · have hi0 : i.1 ≠ 0 := Nat.ne_of_gt hL
    simp only [hi0, ↓reduceIte, dite_eq_left hL, dite_eq_left hR]
    ring
  · have hi0 : i.1 ≠ 0 := Nat.ne_of_gt hL
    simp only [hi0, ↓reduceIte, dite_eq_left hL, dite_eq_right hR]
    ring
  · have hi0 : i.1 = 0 := by omega
    simp only [hi0, ↓reduceIte]
    split_ifs <;> first | omega | ring
  · have hi0 : i.1 = 0 := by omega
    simp only [hi0, ↓reduceIte]
    split_ifs <;> first | omega | ring

/-- Tridiagonal sparsity of `imexImplicitMatrix M κ`: entries outside the main, sub-, and
super-diagonals vanish identically. -/
theorem imexImplicitMatrix_tridiag {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) (κ : ℝ)
    {i j : Fin (m + 1)} (hij : 1 < (i.1 : ℤ) - (j.1 : ℤ) ∨ 1 < (j.1 : ℤ) - (i.1 : ℤ)) :
    imexImplicitMatrix M κ i j = 0 := by
  have hne : i ≠ j := by intro h; subst h; omega
  have h1 : ¬ (j.1 + 1 = i.1) := by omega
  have h2 : ¬ (i.1 + 1 = j.1) := by omega
  simp [imexImplicitMatrix, hne, h1, h2]

/-- Every diagonal entry of `imexImplicitMatrix M κ` is at least `1` whenever `0 ≤ κ`. -/
theorem one_le_imexImplicitMatrix_diag {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) (i : Fin (m + 1)) : 1 ≤ imexImplicitMatrix M κ i i := by
  have hL : 0 < M.step i.castSucc := M.step_pos i.castSucc
  have hR : 0 < M.step i.succ := M.step_pos i.succ
  simp only [imexImplicitMatrix, Matrix.of_apply, ↓reduceIte]
  split_ifs
  · linarith [div_nonneg hκ (mul_pos hL hR).le]
  · linarith [div_nonneg (mul_nonneg hκ (add_nonneg (div_nonneg zero_le_one hL.le)
      (div_nonneg zero_le_one hR.le))) hL.le]

/-- Every off-diagonal entry of `imexImplicitMatrix M κ` is nonpositive whenever `0 ≤ κ`
(Z-matrix sign condition). -/
theorem imexImplicitMatrix_offDiag_nonpos {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) {i j : Fin (m + 1)} (hij : i ≠ j) :
    imexImplicitMatrix M κ i j ≤ 0 := by
  have hL : 0 < M.step i.castSucc := M.step_pos i.castSucc
  have hR : 0 < M.step i.succ := M.step_pos i.succ
  simp only [imexImplicitMatrix, Matrix.of_apply, hij, ↓reduceIte]
  split_ifs <;> linarith [div_nonneg hκ (mul_pos hL hL).le, div_nonneg hκ (mul_pos hL hR).le]

/-- Quantitative strict row diagonal-dominance margin bound: every row of `imexImplicitMatrix M κ`
has dominance margin at least `1` for any `SpatialMesh (m + 2) L` and `0 ≤ κ` (strictly exceeding
`1` at the Dirichlet-adjacent boundary row `m`, and equal to `1` on interior rows). -/
theorem one_le_rowDomMargin_imexImplicitMatrix {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin (m + 1)) :
    1 ≤ (imexImplicitMatrix M κ).rowDomMargin i := by
  classical
  have hL : 0 < M.step i.castSucc := M.step_pos i.castSucc
  have hR : 0 < M.step i.succ := M.step_pos i.succ
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  have hdiag : ‖imexImplicitMatrix M κ i i‖ = imexImplicitMatrix M κ i i :=
    Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_imexImplicitMatrix_diag M hκ i))
  have hoff_eq :
      (∑ j ∈ Finset.univ.erase i, ‖imexImplicitMatrix M κ i j‖) =
        ∑ j ∈ Finset.univ.erase i, -imexImplicitMatrix M κ i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Real.norm_of_nonpos
      (imexImplicitMatrix_offDiag_nonpos M hκ (Finset.ne_of_mem_erase hj).symm)]
  rw [hdiag, hoff_eq, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hsum_all :
      imexImplicitMatrix M κ i i + ∑ j ∈ Finset.univ.erase i, imexImplicitMatrix M κ i j =
        (imexImplicitMatrix M κ *ᵥ (fun _ ↦ 1)) i := by
    rw [Matrix.mulVec_apply, Matrix.row, dotProduct]
    simp only [mul_one]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ imexImplicitMatrix M κ i j) (Finset.mem_univ i)
  rw [hsum_all, imexImplicitMatrix_mulVec_apply, secondDiff_extendWithMixedBC]
  have hr : ((if hR' : i.1 + 1 < m + 1 then (1 : ℝ) else 0) - 1) ≤ 0 := by
    split_ifs <;> norm_num
  have hsub_zero : (1 : ℝ) - (if hL' : 0 < i.1 then (1 : ℝ) else 1) = 0 := by
    split_ifs <;> norm_num
  have hl_zero :
      ((1 : ℝ) - (if hL' : 0 < i.1 then (1 : ℝ) else 1)) /
        (M.step i.castSucc * M.step i.castSucc) = 0 := by
    rw [hsub_zero, zero_div]
  rw [hl_zero, sub_zero]
  have hdiv_nonpos :
      ((if hR' : i.1 + 1 < m + 1 then (1 : ℝ) else 0) - 1) / (M.step i.castSucc * M.step i.succ) ≤
        0 :=
    div_nonpos_of_nonpos_of_nonneg hr (mul_pos hL hR).le
  linarith [mul_nonpos_of_nonneg_of_nonpos hκ hdiv_nonpos]

/-- Strict row diagonal dominance of `imexImplicitMatrix M κ` for every spatial mesh and
`0 ≤ κ`. -/
theorem imexImplicitMatrix_isStrictlyRowDiagDominant {m : ℕ} {L : ℝ}
    (M : SpatialMesh (m + 2) L) {κ : ℝ} (hκ : 0 ≤ κ) :
    (imexImplicitMatrix M κ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦
    lt_of_lt_of_le zero_lt_one (one_le_rowDomMargin_imexImplicitMatrix M hκ i)

/-- Invertibility (`IsUnit`) of `imexImplicitMatrix M κ` for all `0 ≤ κ`. -/
theorem imexImplicitMatrix_isUnit {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) : IsUnit (imexImplicitMatrix M κ) :=
  Matrix.isUnit_of_pos_le_rowDomMargin zero_lt_one (one_le_rowDomMargin_imexImplicitMatrix M hκ)

/-- Nonvanishing determinant of `imexImplicitMatrix M κ` for all `0 ≤ κ`. -/
theorem imexImplicitMatrix_det_ne_zero {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) : (imexImplicitMatrix M κ).det ≠ 0 :=
  (imexImplicitMatrix_isStrictlyRowDiagDominant M hκ).det_ne_zero

/-- Bijectivity of `(imexImplicitMatrix M κ).mulVec` on `Fin (m + 1) → ℝ` for all `0 ≤ κ`. -/
theorem imexImplicitMatrix_mulVec_bijective {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) : Function.Bijective (imexImplicitMatrix M κ).mulVec :=
  (imexImplicitMatrix_isStrictlyRowDiagDominant M hκ).mulVec_bijective

/-- Varah's `ℓ_∞` contractivity bound `‖(imexImplicitMatrix M κ)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖` for all
`0 ≤ κ`. -/
theorem norm_inv_mulVec_imexImplicitMatrix_le {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {κ : ℝ} (hκ : 0 ≤ κ) (rhs : Fin (m + 1) → ℝ) :
    ‖(imexImplicitMatrix M κ)⁻¹ *ᵥ rhs‖ ≤ ‖rhs‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one
    (one_le_rowDomMargin_imexImplicitMatrix M hκ) rhs

/-- Algebraic equivalence between Stage 1 of the IMEX2 scheme (`IsIMEXStageOne`) and the
tridiagonal linear system `(imexImplicitMatrix M κ) *ᵥ (interiorNodes cHalf) = rhs`. -/
theorem isIMEXStageOne_iff_mulVec {P : PtCatalyst} {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    (T V w τ : ℝ) (cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ) :
    IsIMEXStageOne P M T V w τ cPrev dNext thetaNext cHalf ↔
      HasMixedDiscreteBC cHalf ∧
        (imexImplicitMatrix M (w * τ * Real.sqrt P.eps * P.DPt) *ᵥ interiorNodes cHalf) =
          fun j : Fin (m + 1) ↦
            cPrev j.castSucc.succ +
              w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
                P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
                  (thetaNext j.castSucc.succ) V := by
  rw [isIMEXStageOne_def]
  refine and_congr_right fun hbc ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [imexImplicitMatrix_mulVec_apply, extendWithMixedBC_interiorNodes hbc, interiorNodes_def]

/-- **Unique solvability of the Stage-1 IMEX linear system**: whenever
`0 ≤ w * τ * Real.sqrt P.eps * P.DPt`, there exists a unique discrete concentration profile
`cHalf : Fin (m + 3) → ℝ` satisfying `IsIMEXStageOne`. -/
theorem existsUnique_imexStageOne (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {T V w τ : ℝ} (hκ : 0 ≤ w * τ * Real.sqrt P.eps * P.DPt)
    (cPrev dNext thetaNext : Fin (m + 3) → ℝ) :
    ∃! cHalf : Fin (m + 3) → ℝ, IsIMEXStageOne P M T V w τ cPrev dNext thetaNext cHalf := by
  let κ : ℝ := w * τ * Real.sqrt P.eps * P.DPt
  let rhs : Fin (m + 1) → ℝ := fun j ↦
    cPrev j.castSucc.succ +
      w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
        P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
          (thetaNext j.castSucc.succ) V
  obtain ⟨v, hv_eq, hv_uniq⟩ :=
    (imexImplicitMatrix_mulVec_bijective M hκ).existsUnique rhs
  refine ⟨extendWithMixedBC v, ?_, ?_⟩
  · dsimp only
    rw [isIMEXStageOne_iff_mulVec]
    refine ⟨hasMixedDiscreteBC_extendWithMixedBC v, ?_⟩
    have hv_int : interiorNodes (extendWithMixedBC v) = v := by
      funext j; simp [interiorNodes_def]
    simpa [hv_int, κ] using hv_eq
  · intro cHalf hcHalf
    rw [isIMEXStageOne_iff_mulVec] at hcHalf
    have hv_eq' : interiorNodes cHalf = v := hv_uniq (interiorNodes cHalf) hcHalf.2
    rw [← extendWithMixedBC_interiorNodes hcHalf.1, hv_eq']

/-- **Discrete M-matrix maximum / nonnegativity principle** for the implicit Stage-1 equation:
for any `M : SpatialMesh (m + 2) L`, `0 ≤ κ`, and any `u : Fin (m + 3) → ℝ` satisfying
`HasMixedDiscreteBC u` and `0 ≤ u_{j+1} - κ * [D^- D^+] u_{j+1}` on all interior nodes `j`, we have
`0 ≤ u k` for every grid node `k : Fin (m + 3)`. -/
theorem nonneg_of_sub_smul_secondDiff_nonneg {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L) {κ : ℝ}
    (hκ : 0 ≤ κ) {u : Fin (m + 3) → ℝ} (hbc : HasMixedDiscreteBC u)
    (hrhs : ∀ j : Fin (m + 1), 0 ≤ u j.castSucc.succ - κ * secondDiff M u j) :
    ∀ k : Fin (m + 3), 0 ≤ u k := by
  let f : Fin (m + 1) → ℝ := fun j ↦ u j.castSucc.succ
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hj₀_nonneg : 0 ≤ f j₀ := by
    by_contra! hneg
    have hD_nonneg : 0 ≤ secondDiff M u j₀ := by
      rw [secondDiff_def]
      have hL : 0 < M.nodes j₀.castSucc.succ - M.nodes j₀.castSucc.castSucc := M.innerStep_pos j₀
      have hR : 0 < M.nodes j₀.succ.succ - M.nodes j₀.castSucc.succ := by
        rw [M.rightStep_eq]; exact M.step_pos j₀.succ
      have hright : 0 ≤ u j₀.succ.succ - u j₀.castSucc.succ := by
        by_cases hR' : j₀.1 + 1 < m + 1
        · have hj₁ : j₀.succ.succ = (⟨j₀.1 + 1, hR'⟩ : Fin (m + 1)).castSucc.succ := by
            ext; simp [Fin.val_succ]
          rw [hj₁]
          exact sub_nonneg.mpr (hj₀_min ⟨j₀.1 + 1, hR'⟩ (Finset.mem_univ _))
        · have hlast_val : j₀.1 + 1 = m + 1 := by omega
          have hj₁ : j₀.succ.succ = Fin.last (m + 2) := by
            ext; simp [Fin.val_succ, Fin.val_last, hlast_val]
          rw [hj₁, hbc.2]
          linarith [hneg]
      have hleft : u j₀.castSucc.succ - u j₀.castSucc.castSucc ≤ 0 := by
        by_cases hL' : 0 < j₀.1
        · have hj_prev : j₀.castSucc.castSucc =
              (⟨j₀.1 - 1, by omega⟩ : Fin (m + 1)).castSucc.succ := by
            ext; simp [Fin.val_castSucc]; omega
          rw [hj_prev]
          exact sub_nonpos.mpr (hj₀_min ⟨j₀.1 - 1, by omega⟩ (Finset.mem_univ _))
        · have hj₀_zero : j₀.1 = 0 := by omega
          have h0 : j₀.castSucc.castSucc = 0 := by ext; simp [Fin.val_castSucc, hj₀_zero]
          have h1 : j₀.castSucc.succ = 1 := by ext; simp [Fin.val_castSucc, hj₀_zero]
          rw [h0, h1, hbc.1, sub_self]
      have hterm1 : 0 ≤ (u j₀.succ.succ - u j₀.castSucc.succ) /
          (M.nodes j₀.succ.succ - M.nodes j₀.castSucc.succ) := div_nonneg hright hR.le
      have hterm2 : (u j₀.castSucc.succ - u j₀.castSucc.castSucc) /
          (M.nodes j₀.castSucc.succ - M.nodes j₀.castSucc.castSucc) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hleft hL.le
      exact mul_nonneg (div_nonneg zero_le_one hL.le) (sub_nonneg.mpr (hterm2.trans hterm1))
    have hcontra : u j₀.castSucc.succ - κ * secondDiff M u j₀ < 0 := by
      nlinarith [mul_nonneg hκ hD_nonneg]
    exact hcontra.not_ge (hrhs j₀)
  intro k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    have hk0 : (⟨0, hk⟩ : Fin (m + 3)) = 0 := rfl
    rw [hk0, hbc.1]
    exact hj₀_nonneg.trans (hj₀_min 0 (Finset.mem_univ _))
  | succ r =>
    by_cases hr : r < m + 1
    · have hk' : (⟨r + 1, hk⟩ : Fin (m + 3)) = (⟨r, hr⟩ : Fin (m + 1)).castSucc.succ := by
        ext; rfl
      rw [hk']
      exact hj₀_nonneg.trans (hj₀_min ⟨r, hr⟩ (Finset.mem_univ _))
    · have hr_eq : r = m + 1 := by omega
      subst hr_eq
      have hlast : (⟨m + 2, hk⟩ : Fin (m + 3)) = Fin.last (m + 2) := by ext; rfl
      rw [hlast, hbc.2]

/-- Nonnegativity of any Stage-1 IMEX solution `cHalf` whenever `0 ≤ κ` and the Stage-1
right-hand side is nonnegative at every interior node. -/
theorem nonneg_of_isIMEXStageOne (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {T V w τ : ℝ} (hκ : 0 ≤ w * τ * Real.sqrt P.eps * P.DPt)
    {cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ}
    (hstage : IsIMEXStageOne P M T V w τ cPrev dNext thetaNext cHalf)
    (hrhs : ∀ j : Fin (m + 1),
      0 ≤ cPrev j.castSucc.succ +
        w * τ * P.B3 * (dNext j.castSucc.succ) ^ 2 *
          P.rDissol T (cPrev j.castSucc.succ) (dNext j.castSucc.succ)
            (thetaNext j.castSucc.succ) V) :
    ∀ k : Fin (m + 3), 0 ≤ cHalf k := by
  rw [isIMEXStageOne_def] at hstage
  exact nonneg_of_sub_smul_secondDiff_nonneg M hκ hstage.1 fun j ↦ by
    rw [hstage.2 j]; exact hrhs j

/-- Parametric 2-stage IMEX Butcher tableau with implicit matrix `[[0, 0], [0, w]]`, explicit
matrix `[[0, 0], [w, 0]]`, shared nodes `[0, w]`, and shared weights `[0, 1]`, specializing to
Ascher–Ruuth–Spiteri IMEX(1,2,2) at `w = 1 / 2`. -/
def arsMidpointIMEX (w : ℝ) : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => w | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => w }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => w | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => w }

theorem arsMidpointIMEX_def (w : ℝ) :
    arsMidpointIMEX w =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => w | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => w⟩,
       ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => w | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => w⟩⟩ := rfl

/-- `arsMidpointIMEX w` is DIRK–explicit for every `w : ℝ`. -/
theorem arsMidpointIMEX_isDIRKExplicit (w : ℝ) : (arsMidpointIMEX w).IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [arsMidpointIMEX]

/-- `arsMidpointIMEX w` has shared nodes `c = ĉ` for every `w : ℝ`. -/
theorem arsMidpointIMEX_hasSharedNodes (w : ℝ) : (arsMidpointIMEX w).HasSharedNodes := rfl

/-- `arsMidpointIMEX w` is node-consistent (including shared nodes `c = ĉ`) for every `w : ℝ`. -/
theorem arsMidpointIMEX_isNodeConsistent (w : ℝ) : (arsMidpointIMEX w).IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, arsMidpointIMEX_hasSharedNodes w⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_two, arsMidpointIMEX]

/-- `arsMidpointIMEX w` satisfies the order-1 IMEX conditions for every `w : ℝ`. -/
theorem arsMidpointIMEX_isIMEXOrderOne (w : ℝ) : (arsMidpointIMEX w).IsIMEXOrderOne := by
  rw [IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderOne_iff]
  simp [Fin.sum_univ_two, arsMidpointIMEX]

/-- **Sharp IMEX(1,2,2) order-2 characterization**: `(arsMidpointIMEX w).IsIMEXOrderTwo ↔
w = 1 / 2`, uniquely pinning the midpoint parameter `w = 1 / 2`. -/
theorem arsMidpointIMEX_isIMEXOrderTwo_iff (w : ℝ) :
    (arsMidpointIMEX w).IsIMEXOrderTwo ↔ w = 1 / 2 := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes (arsMidpointIMEX_hasSharedNodes w),
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, arsMidpointIMEX]
  norm_num

/-- At `w = 1 / 2`, `arsMidpointIMEX (1 / 2)` achieves second-order IMEX accuracy. -/
theorem arsMidpointIMEX_half_isIMEXOrderTwo : (arsMidpointIMEX (1 / 2)).IsIMEXOrderTwo :=
  (arsMidpointIMEX_isIMEXOrderTwo_iff (1 / 2)).mpr rfl

/-! ### 4. Small-Time-Step Constraint Preservation vs. Large-Time-Step Negativity Instability -/

/-- Small-time-step nonnegativity for `stepDiameter`: if
`τ * P.Omega * P.rDissol T (c k) (d k) (θ k) V ≤ d k`, then
`0 ≤ stepDiameter P T V τ c d θ k`. -/
theorem stepDiameter_nonneg_of_le (P : PtCatalyst) {T V τ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hstep : τ * P.Omega * P.rDissol T (c k) (d k) (θ k) V ≤ d k) :
    0 ≤ stepDiameter P T V τ c d θ k := by
  rw [stepDiameter_def]
  linarith

/-- Sufficient upper time-step bound preserving `0 ≤ stepDiameter P T V τ c d θ k` when
`0 < P.Omega * P.rDissol T (c k) (d k) (θ k) V`. -/
theorem stepDiameter_nonneg_of_tau_le (P : PtCatalyst) {T V τ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hOm : 0 < P.Omega)
    (hr : 0 < P.rDissol T (c k) (d k) (θ k) V)
    (hτ : τ ≤ d k / (P.Omega * P.rDissol T (c k) (d k) (θ k) V)) :
    0 ≤ stepDiameter P T V τ c d θ k := by
  have hden : 0 < P.Omega * P.rDissol T (c k) (d k) (θ k) V := mul_pos hOm hr
  exact stepDiameter_nonneg_of_le P (by rw [mul_assoc]; exact (le_div_iff₀ hden).mp hτ)

/-- Small-time-step invariant-interval preservation `stepCoverage P T V τ c d θ k ∈ Set.Icc 0 1`
under explicit lower and upper bounds on the step increment. -/
theorem stepCoverage_mem_Icc_of_le (P : PtCatalyst) {T V τ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hlo : -(θ k) ≤ τ * (P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V))
    (hhi : τ * (P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V) ≤ 1 - θ k) :
    stepCoverage P T V τ c d θ k ∈ Set.Icc 0 1 := by
  rw [stepCoverage_def, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Sufficient upper time-step bound preserving `stepCoverage P T V τ c d θ k ∈ Set.Icc 0 1`
when the net coverage rate `R_θ` is bounded in magnitude by `M_θ`. -/
theorem stepCoverage_mem_Icc_of_tau_le (P : PtCatalyst) {T V τ M_θ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hτ : 0 ≤ τ)
    (hM : |P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V| ≤ M_θ)
    (hτ_lo : τ * M_θ ≤ θ k) (hτ_hi : τ * M_θ ≤ 1 - θ k) :
    stepCoverage P T V τ c d θ k ∈ Set.Icc 0 1 := by
  have hrate := abs_le.mp hM
  have hmul_lo := mul_le_mul_of_nonneg_left hrate.1 hτ
  have hmul_hi := mul_le_mul_of_nonneg_left hrate.2 hτ
  refine stepCoverage_mem_Icc_of_le P (by linarith) (by linarith)

/-- Small-time-step nonnegativity of `imexCorrector` on all grid nodes when the Stage-2 increment
preserves nonnegativity at every interior node. -/
theorem imexCorrector_nonneg_of_le (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {T V τ : ℝ} {cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ}
    (hinterior : ∀ j : Fin (m + 1),
      0 ≤ cPrev j.castSucc.succ +
        τ * (Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
          P.B3 * (dNext j.castSucc.succ) ^ 2 *
            P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
              (thetaNext j.castSucc.succ) V)) :
    ∀ k : Fin (m + 3), 0 ≤ imexCorrector P M T V τ cPrev dNext thetaNext cHalf k := by
  intro k
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    change 0 ≤ imexCorrector P M T V τ cPrev dNext thetaNext cHalf 0
    rw [(imexCorrector_hasMixedDiscreteBC P M T V τ cPrev dNext thetaNext cHalf).1]
    have h1 : (1 : Fin (m + 3)) = (0 : Fin (m + 1)).castSucc.succ := by ext; rfl
    rw [h1, imexCorrector_interior]
    exact hinterior 0
  | succ r =>
    by_cases hr : r < m + 1
    · have hk' : (⟨r + 1, hk⟩ : Fin (m + 3)) = (⟨r, hr⟩ : Fin (m + 1)).castSucc.succ := by
        ext; rfl
      rw [hk', imexCorrector_interior]
      exact hinterior ⟨r, hr⟩
    · have hr_eq : r = m + 1 := by omega
      subst hr_eq
      have hlast : (⟨m + 2, hk⟩ : Fin (m + 3)) = Fin.last (m + 2) := by ext; rfl
      rw [hlast, (imexCorrector_hasMixedDiscreteBC P M T V τ cPrev dNext thetaNext cHalf).2]

/-- **Large-time-step negativity instability for nanoparticle diameter**: whenever `0 < P.Omega` and
`0 < P.rDissol T (c k) (d k) (θ k) V`, taking `τ > d k / (P.Omega * P.rDissol ...)` forces
`stepDiameter P T V τ c d θ k < 0`. -/
theorem stepDiameter_neg_of_gt (P : PtCatalyst) {T V τ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hOm : 0 < P.Omega)
    (hr : 0 < P.rDissol T (c k) (d k) (θ k) V)
    (hτ : d k / (P.Omega * P.rDissol T (c k) (d k) (θ k) V) < τ) :
    stepDiameter P T V τ c d θ k < 0 := by
  have hden : 0 < P.Omega * P.rDissol T (c k) (d k) (θ k) V := mul_pos hOm hr
  have hmul : d k < τ * (P.Omega * P.rDissol T (c k) (d k) (θ k) V) := (div_lt_iff₀ hden).mp hτ
  rw [stepDiameter_def]
  linarith

/-- **Concrete diameter negativity instability on `tableOneCatalyst`**: from the initial state
`(initialConc, initialDiam, initialTheta)` at `stdTemp = 353.15` K and `V = 1.0` V, forward
dissolution is strictly positive and every step exceeding the explicit threshold drives
`stepDiameter` strictly negative. -/
theorem stepDiameter_tableOne_neg_of_gt {n : ℕ} (k : Fin (n + 1)) {τ : ℝ}
    (hτ : tableOneCatalyst.dPt / (tableOneCatalyst.Omega *
      tableOneCatalyst.rDissol stdTemp 0 tableOneCatalyst.dPt 0 1.0) < τ) :
    stepDiameter tableOneCatalyst stdTemp 1.0 τ (initialConc n) (initialDiam tableOneCatalyst n)
      (initialTheta n) k < 0 := by
  have hphys := tableOneCatalyst_isPhysical
  have hr : 0 < tableOneCatalyst.rDissol stdTemp 0 tableOneCatalyst.dPt 0 1.0 := by
    rw [PtCatalyst.rDissol_conc_zero]
    exact tableOneCatalyst.rDissolForward_pos hphys zero_lt_one stdTemp tableOneCatalyst.dPt 1.0
  refine stepDiameter_neg_of_gt tableOneCatalyst hphys.Omega_pos ?_ ?_
  · simpa only [initialConc_apply, initialDiam_apply, initialTheta_apply] using hr
  · simpa only [initialConc_apply, initialDiam_apply, initialTheta_apply] using hτ

/-- **Large-time-step negativity instability for oxide coverage**: whenever the net reaction rate
`R_θ = P.rOxide T (θ k) V / P.Gamma + (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V`
is strictly negative (for example during cathodic reduction `V < V_eq,oxide` when `rDissol ≤ 0`),
taking `τ > θ k / (-R_θ)` forces `stepCoverage P T V τ c d θ k < 0`. -/
theorem stepCoverage_neg_of_gt (P : PtCatalyst) {T V τ : ℝ} {n : ℕ}
    {c d θ : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hneg : P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V < 0)
    (hτ : θ k / -(P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V) < τ) :
    stepCoverage P T V τ c d θ k < 0 := by
  have hden : 0 < -(P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V) := neg_pos.mpr hneg
  have hmul : θ k < τ * -(P.rOxide T (θ k) V / P.Gamma +
      (2 * P.Omega * θ k / d k) * P.rDissol T (c k) (d k) (θ k) V) := (div_lt_iff₀ hden).mp hτ
  rw [stepCoverage_def]
  linarith

/-- **Full-coverage cathodic reduction instability**: when `P.IsPhysical`, `0 < T`, and applied
voltage lies below the oxide equilibrium potential `V < P.oxideEquilVoltage T 1` (for example at
the `0.6` V reduction plateau of `ttuImpulseVoltage`), `P.rDissol` vanishes at `θ = 1` while
`P.rOxide T 1 V < 0`, so every step `τ > P.Gamma / (-P.rOxide T 1 V)` drives `stepCoverage < 0`. -/
theorem stepCoverage_reduction_neg_of_gt {P : PtCatalyst} (hP : P.IsPhysical) {T V τ : ℝ}
    (hT : 0 < T) (hV : V < P.oxideEquilVoltage T 1)
    (hτ : P.Gamma / (-P.rOxide T 1 V) < τ) {n : ℕ} (c d : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    stepCoverage P T V τ c d (fun _ ↦ 1) k < 0 := by
  have hox : P.rOxide T 1 V < 0 := (P.rOxide_neg_iff hP hT (by norm_num)).mpr hV
  have hG : 0 < P.Gamma := hP.Gamma_pos
  have hrate : P.rOxide T 1 V / P.Gamma +
      (2 * P.Omega * 1 / d k) * P.rDissol T (c k) (d k) 1 V < 0 := by
    rw [P.rDissol_theta_one, mul_zero, add_zero]
    exact div_neg_of_neg_of_pos hox hG
  refine stepCoverage_neg_of_gt P hrate ?_
  have hdiv_eq : (1 : ℝ) / -(P.rOxide T 1 V / P.Gamma +
      (2 * P.Omega * 1 / d k) * P.rDissol T (c k) (d k) 1 V) = P.Gamma / (-P.rOxide T 1 V) := by
    rw [P.rDissol_theta_one, mul_zero, add_zero, ← neg_div, one_div_div]
  rwa [hdiv_eq]

/-- **Large-time-step negativity instability for `Pt²⁺` concentration**: at an interior node
`j : Fin (m + 1)`, whenever the Stage-2 IMEX rate
`R_c := Real.sqrt P.eps * P.DPt * secondDiff M cHalf j + P.B3 * (dNext j.castSucc.succ)^2 *
P.rDissol ...` is strictly negative, any time step `τ > cPrev j.castSucc.succ / (-R_c)` drives
`imexCorrector` strictly negative at `j.castSucc.succ`. -/
theorem imexCorrector_neg_of_gt (P : PtCatalyst) {m : ℕ} {L : ℝ} (M : SpatialMesh (m + 2) L)
    {T V τ : ℝ} {cPrev dNext thetaNext cHalf : Fin (m + 3) → ℝ} {j : Fin (m + 1)}
    (hneg : Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
      P.B3 * (dNext j.castSucc.succ) ^ 2 *
        P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
          (thetaNext j.castSucc.succ) V < 0)
    (hτ : cPrev j.castSucc.succ / -(Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
      P.B3 * (dNext j.castSucc.succ) ^ 2 *
        P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
          (thetaNext j.castSucc.succ) V) < τ) :
    imexCorrector P M T V τ cPrev dNext thetaNext cHalf j.castSucc.succ < 0 := by
  have hden : 0 < -(Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
      P.B3 * (dNext j.castSucc.succ) ^ 2 *
        P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
          (thetaNext j.castSucc.succ) V) := neg_pos.mpr hneg
  have hmul : cPrev j.castSucc.succ < τ * -(Real.sqrt P.eps * P.DPt * secondDiff M cHalf j +
      P.B3 * (dNext j.castSucc.succ) ^ 2 *
        P.rDissol T (cHalf j.castSucc.succ) (dNext j.castSucc.succ)
          (thetaNext j.castSucc.succ) V) := (div_lt_iff₀ hden).mp hτ
  rw [imexCorrector_interior]
  linarith

/-- Explicit backward-dissolution CFL threshold violation at a spatially flat state
`cPrev = cHalf = fun _ ↦ c₀`: when `P.IsPhysical`, `d > 0`, `θ < 1`, and
`P.dissolEquilConc T d θ V < c₀`, the backward rate coefficient
`k_bwd := P.B3 * d ^ 2 * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)` is strictly positive,
and for `τ > c₀ / (k_bwd * (c₀ - c_eq))` the Stage-2 IMEX corrector becomes strictly negative. -/
theorem imexCorrector_flat_neg_of_gt {P : PtCatalyst} (hP : P.IsPhysical) {m : ℕ} {L : ℝ}
    (hL : 0 < L) {T V τ c₀ d θ : ℝ} (hd : 0 < d) (hθ : θ < 1)
    (hc₀ : P.dissolEquilConc T d θ V < c₀)
    (hτ : c₀ / (P.B3 * d ^ 2 * (P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)) *
      (c₀ - P.dissolEquilConc T d θ V)) < τ) (j : Fin (m + 1)) :
    let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
    let cVec : Fin (m + 3) → ℝ := fun _ ↦ c₀
    let dVec : Fin (m + 3) → ℝ := fun _ ↦ d
    let θVec : Fin (m + 3) → ℝ := fun _ ↦ θ
    imexCorrector P M T V τ cVec dVec θVec cVec j.castSucc.succ < 0 := by
  dsimp only
  let M := uniformSpatialMesh (m + 2) (Nat.succ_pos _) L hL
  have hD0 : secondDiff M (fun _ ↦ c₀) j = 0 := by
    rw [secondDiff_uniformSpatialMesh]; ring
  have hr_eq : P.rDissol T c₀ d θ V =
      -(P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) * (c₀ - P.dissolEquilConc T d θ V)) := by
    rw [P.rDissol_eq_dissolEquilConc_sub_mul hP hθ]; ring
  have hB3 : 0 < P.B3 := hP.B3_pos
  have hB2 : 0 < P.B2 T d θ := P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d
  have hprod_pos :
      0 < P.B3 * d ^ 2 * (P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)) *
        (c₀ - P.dissolEquilConc T d θ V) :=
    mul_pos (mul_pos (mul_pos hB3 (sq_pos_of_pos hd)) (mul_pos hB2 (Real.exp_pos _)))
      (sub_pos.mpr hc₀)
  refine imexCorrector_neg_of_gt P M ?_ ?_
  · rw [hD0, hr_eq]
    linarith [hprod_pos]
  · rw [hD0, hr_eq]
    simpa [mul_assoc, neg_mul, mul_neg, neg_neg] using hτ

end Papers.arxiv_2201_09768.PtDegradation
