module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Core Definitions for the 1D and 2D EL-RK-FV Method

Core definitions and API lemmas for the Eulerian–Lagrangian Runge–Kutta finite volume (EL-RK-FV)
discretization of convection and convection-diffusion equations on uniform periodic meshes, built on
canonical `NumericalAnalysis.FiniteVolume` and `intervalIntegral` carriers.

## Main declarations

- Uniform grid and Rankine–Hugoniot space-time geometry:
  `Papers.«arxiv-2204.03682».uniformMeshStep`, `Papers.«arxiv-2204.03682».gridFace`,
  `Papers.«arxiv-2204.03682».gridCellCenter`, `Papers.«arxiv-2204.03682».rankineHugoniotSpeed`,
  `Papers.«arxiv-2204.03682».tracebackFace`, `Papers.«arxiv-2204.03682».charTraceline`,
  `Papers.«arxiv-2204.03682».tracebackWidth`, `Papers.«arxiv-2204.03682».tracebackCellAvg`,
  `Papers.«arxiv-2204.03682».cflTimeStep1D`, `Papers.«arxiv-2204.03682».cflTimeStep2D`.
- Nonuniform-to-uniform affine pullback and source-note witness:
  `Papers.«arxiv-2204.03682».affineInterpCorrected`,
  `Papers.«arxiv-2204.03682».affineInterpPaper`,
  `Papers.«arxiv-2204.03682».auxiliaryUniformAvg`,
  `Papers.«arxiv-2204.03682».not_affineInterpPaper_endpoint`.
- Modified flux, Lax–Friedrichs numerical flux, and 5-point cell-average Laplacian:
  `Papers.«arxiv-2204.03682».modifiedFlux`, `Papers.«arxiv-2204.03682».laxFriedrichsModifiedFlux`,
  `Papers.«arxiv-2204.03682».fivePointCellLaplacian`,
  `Papers.«arxiv-2204.03682».fivePointCellLaplacianZMod`.
- Discrete error norms and bound:
  `Papers.«arxiv-2204.03682».discreteL1Error`, `Papers.«arxiv-2204.03682».discreteL2ErrorPaper`,
  `Papers.«arxiv-2204.03682».discreteL2ErrorQuad`, `Papers.«arxiv-2204.03682».discreteLInfError`,
  `Papers.«arxiv-2204.03682».discreteL1Error_le_domain_mul_discreteLInfError`.

## Source correspondence

- `ELRKFV_paper.tex:117-166` (`\label{sec2.1}`, `\label{CFL}`, `\label{RHjump}`,
  `\label{numflux}`): grid geometry, CFL time step, Rankine–Hugoniot speed, traceback faces,
  tracelines, and modified fluxes.
- `ELRKFV_paper.tex:176-184` (`\label{sec2.2}`): `tracebackCellAvg`.
- `ELRKFV_paper.tex:225-238` (`\label{sec2.3}`, `\label{eq: transform}`):
  `affineInterpCorrected`, `affineInterpPaper`, `auxiliaryUniformAvg`.
- `ELRKFV_paper.tex:287-293` (`\label{CFL2D}`): `cflTimeStep2D`.
- `ELRKFV_paper.tex:432-452` (`\label{5stencil}`): `fivePointCellLaplacian`.
- `ELRKFV_paper.tex:643-656`: discrete $L^1$, $L^2$, and $L^{\infty}$ error norms and inequality.

## Formalization notes

- `ELRKFV_paper.tex:233` (Section 2.3): the constant term inside the derivative of the linear
  interpolant formula has a sign error (`- (x_R * x̃_L + x_L * x̃_R) / Δx` instead of
  `+ (x_R * x̃_L - x_L * x̃_R) / Δx`), so it fails to interpolate the interval endpoints
  (`not_affineInterpPaper_endpoint`). Its derivative `|J| = Δx̃_j(t) / Δx` is unaffected for
  non-crossing cells (`Δx̃_j(t) > 0`), and `affineInterpCorrected` repairs the bijection.
-/

public section

namespace Papers.arxiv_2204_03682

open NumericalAnalysis.FiniteVolume

section UniformMesh

/-- Uniform mesh spacing `(b - a) / N` for a partition of `[a, b]` into `N` cells. -/
noncomputable def uniformMeshStep (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / (N : ℝ)

lemma uniformMeshStep_def (a b : ℝ) (N : ℕ) :
    uniformMeshStep a b N = (b - a) / (N : ℝ) := by rfl

@[simp, grind =] lemma uniformMeshStep_apply (a b : ℝ) (N : ℕ) :
    uniformMeshStep a b N = (b - a) / (N : ℝ) := by rfl

/-- Positivity of `uniformMeshStep a b N` when `a < b` and `0 < N`. -/
theorem uniformMeshStep_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < uniformMeshStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Face position `x_{j + 1/2} = a + j * Δx` indexed by integers `j : ℤ`, where cell `I_j`
spans `[gridFace a Δx (j - 1), gridFace a Δx j]` (`j = 1, ..., N` covers `[a, b]`). -/
def gridFace (a dx : ℝ) (j : ℤ) : ℝ :=
  a + (j : ℝ) * dx

lemma gridFace_def (a dx : ℝ) (j : ℤ) :
    gridFace a dx j = a + (j : ℝ) * dx := by rfl

@[simp, grind =] lemma gridFace_apply (a dx : ℝ) (j : ℤ) :
    gridFace a dx j = a + (j : ℝ) * dx := by rfl

lemma gridFace_zero (a dx : ℝ) : gridFace a dx 0 = a := by
  simp [gridFace_apply]

/-- Right boundary identity `gridFace a (uniformMeshStep a b N) N = b` for `N ≠ 0`. -/
lemma gridFace_nat_uniformMeshStep (a b : ℝ) {N : ℕ} (hN : N ≠ 0) :
    gridFace a (uniformMeshStep a b N) (N : ℤ) = b := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridFace_apply, uniformMeshStep_apply, Int.cast_natCast, mul_div_cancel₀ _ hNr]
  ring

/-- Alignment of `gridFace` with `NumericalAnalysis.FiniteVolume.cellRightEdge` via a shift. -/
theorem gridFace_eq_cellRightEdge_add (a dx : ℝ) (j : ℤ) :
    gridFace a dx j = cellRightEdge dx j + (a - dx / 2) := by
  rw [gridFace_apply, cellRightEdge_def]
  ring

/-- Alignment of `gridFace a dx (j - 1)` with `NumericalAnalysis.FiniteVolume.cellLeftEdge`. -/
theorem gridFace_sub_one_eq_cellLeftEdge_add (a dx : ℝ) (j : ℤ) :
    gridFace a dx (j - 1) = cellLeftEdge dx j + (a - dx / 2) := by
  rw [gridFace_apply, cellLeftEdge_def, Int.cast_sub, Int.cast_one]
  ring

/-- Cell width `gridFace a dx j - gridFace a dx (j - 1) = dx`. -/
theorem gridFace_sub_pred (a dx : ℝ) (j : ℤ) :
    gridFace a dx j - gridFace a dx (j - 1) = dx := by
  rw [gridFace_apply, gridFace_apply, Int.cast_sub, Int.cast_one]
  ring

/-- Period shift `gridFace a dx (j + N) = gridFace a dx j + N * dx`. -/
theorem gridFace_add_nat (a dx : ℝ) (j : ℤ) (N : ℕ) :
    gridFace a dx (j + (N : ℤ)) = gridFace a dx j + (N : ℝ) * dx := by
  rw [gridFace_apply, gridFace_apply, Int.cast_add, Int.cast_natCast]
  ring

/-- Period shift on `[a, b]`:
`gridFace a (uniformMeshStep a b N) (j + N) = gridFace a ... j + (b - a)` when `N ≠ 0`. -/
theorem gridFace_add_period {a b : ℝ} {N : ℕ} (hN : N ≠ 0) (j : ℤ) :
    gridFace a (uniformMeshStep a b N) (j + (N : ℤ)) =
      gridFace a (uniformMeshStep a b N) j + (b - a) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridFace_add_nat, uniformMeshStep_apply, mul_div_cancel₀ _ hNr]

/-- Cell center `x_j = (x_{j - 1/2} + x_{j + 1/2}) / 2` for cell `I_j`. -/
noncomputable def gridCellCenter (a dx : ℝ) (j : ℤ) : ℝ :=
  (gridFace a dx (j - 1) + gridFace a dx j) / 2

lemma gridCellCenter_def (a dx : ℝ) (j : ℤ) :
    gridCellCenter a dx j = (gridFace a dx (j - 1) + gridFace a dx j) / 2 := by rfl

@[simp, grind =] lemma gridCellCenter_apply (a dx : ℝ) (j : ℤ) :
    gridCellCenter a dx j = (gridFace a dx (j - 1) + gridFace a dx j) / 2 := by rfl

/-- Explicit coordinate formula `gridCellCenter a dx j = a + (j - 1 / 2) * dx`. -/
theorem gridCellCenter_eq (a dx : ℝ) (j : ℤ) :
    gridCellCenter a dx j = a + ((j : ℝ) - 1 / 2) * dx := by
  rw [gridCellCenter_apply, gridFace_apply, gridFace_apply, Int.cast_sub, Int.cast_one]
  ring

end UniformMesh

section SpaceTimeCharacteristics

/-- Rankine–Hugoniot approximate characteristic speed at an interface separating cell averages
`uL` and `uR` for flux `f : ℝ → ℝ`: `(f uR - f uL) / (uR - uL)` when `uR ≠ uL`, and `deriv f uL`
when `uR = uL` (Equation `\eqref{RHjump}`). -/
noncomputable def rankineHugoniotSpeed (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uR ≠ uL then (f uR - f uL) / (uR - uL) else deriv f uL

lemma rankineHugoniotSpeed_def (f : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f uL uR =
      if uR ≠ uL then (f uR - f uL) / (uR - uL) else deriv f uL := by rfl

@[simp, grind =] lemma rankineHugoniotSpeed_self (f : ℝ → ℝ) (u : ℝ) :
    rankineHugoniotSpeed f u u = deriv f u := by
  simp [rankineHugoniotSpeed]

theorem rankineHugoniotSpeed_of_ne (f : ℝ → ℝ) {uL uR : ℝ} (hne : uR ≠ uL) :
    rankineHugoniotSpeed f uL uR = (f uR - f uL) / (uR - uL) := by
  simp [rankineHugoniotSpeed, hne]

/-- The Rankine–Hugoniot jump condition `ν * (uR - uL) = f uR - f uL` holds unconditionally. -/
theorem rankineHugoniotSpeed_mul_sub (f : ℝ → ℝ) (uL uR : ℝ) :
    rankineHugoniotSpeed f uL uR * (uR - uL) = f uR - f uL := by
  by_cases h : uR = uL
  · subst h; simp
  · rw [rankineHugoniotSpeed_of_ne f h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

/-- Upstream traceback node `x* = x - ν * Δt` at time `t^n`. -/
def tracebackFace (x ν dt : ℝ) : ℝ :=
  x - ν * dt

lemma tracebackFace_def (x ν dt : ℝ) : tracebackFace x ν dt = x - ν * dt := by rfl

@[simp, grind =] lemma tracebackFace_apply (x ν dt : ℝ) :
    tracebackFace x ν dt = x - ν * dt := by rfl

/-- Linear approximate characteristic curve `x̃(t) = x* + ν * (t - t_n)` for `t ∈ [t_n, t_n + Δt]`.
Using `x* = x - ν * Δt`, we have `x̃(t_n) = x*` and `x̃(t_n + Δt) = x`. -/
def charTraceline (x ν tn dt t : ℝ) : ℝ :=
  tracebackFace x ν dt + ν * (t - tn)

lemma charTraceline_def (x ν tn dt t : ℝ) :
    charTraceline x ν tn dt t = tracebackFace x ν dt + ν * (t - tn) := by rfl

@[simp, grind =] lemma charTraceline_apply (x ν tn dt t : ℝ) :
    charTraceline x ν tn dt t = tracebackFace x ν dt + ν * (t - tn) := by rfl

/-- At `t = tn`, the traceline evaluates to the traceback node `tracebackFace x ν dt`. -/
theorem charTraceline_left (x ν tn dt : ℝ) :
    charTraceline x ν tn dt tn = tracebackFace x ν dt := by
  simp [charTraceline_apply]

/-- At `t = tn + dt`, the traceline returns to the Eulerian face `x`. -/
theorem charTraceline_right (x ν tn dt : ℝ) :
    charTraceline x ν tn dt (tn + dt) = x := by
  rw [charTraceline_apply, tracebackFace_apply]
  ring

/-- Time derivative of `t ↦ charTraceline x ν tn dt t` equals `ν`. -/
theorem hasDerivAt_charTraceline (x ν tn dt t : ℝ) :
    HasDerivAt (charTraceline x ν tn dt) ν t := by
  have h1 : HasDerivAt (fun s ↦ (tracebackFace x ν dt - ν * tn) + ν * s) (0 + ν * 1) t :=
    (hasDerivAt_const t (tracebackFace x ν dt - ν * tn)).add
      ((hasDerivAt_id' t).const_mul ν)
  have hlin : (charTraceline x ν tn dt) = fun s ↦ (tracebackFace x ν dt - ν * tn) + ν * s := by
    ext s; rw [charTraceline_apply]; ring
  rw [hlin]
  convert h1 using 1
  ring

/-- Width `Δx̃_j(t) = x̃_R(t) - x̃_L(t)` of a traceback cell. -/
def tracebackWidth (xL xR : ℝ) : ℝ := xR - xL

lemma tracebackWidth_def (xL xR : ℝ) : tracebackWidth xL xR = xR - xL := by rfl

@[simp, grind =] lemma tracebackWidth_apply (xL xR : ℝ) : tracebackWidth xL xR = xR - xL := by rfl

/-- Traceback cell average `ũ = (1 / (xR - xL)) ∫_{xL}^{xR} u(x) dx`. -/
noncomputable def tracebackCellAvg (xL xR : ℝ) (u : ℝ → ℝ) : ℝ :=
  (tracebackWidth xL xR)⁻¹ * ∫ x in xL..xR, u x

lemma tracebackCellAvg_def (xL xR : ℝ) (u : ℝ → ℝ) :
    tracebackCellAvg xL xR u = (tracebackWidth xL xR)⁻¹ * ∫ x in xL..xR, u x := by rfl

@[simp, grind =] lemma tracebackCellAvg_apply (xL xR : ℝ) (u : ℝ → ℝ) :
    tracebackCellAvg xL xR u = (tracebackWidth xL xR)⁻¹ * ∫ x in xL..xR, u x := by rfl

/-- 1D CFL time step `Δt = CFL * Δx / maxAbsFDeriv` (Equation `\eqref{CFL}`), wrapped over
`NumericalAnalysis.FiniteVolume.cflTimeStep`. -/
noncomputable def cflTimeStep1D (cfl dx maxAbsFDeriv : ℝ) : ℝ :=
  cflTimeStep cfl dx maxAbsFDeriv

lemma cflTimeStep1D_def (cfl dx maxAbsFDeriv : ℝ) :
    cflTimeStep1D cfl dx maxAbsFDeriv = cflTimeStep cfl dx maxAbsFDeriv := by rfl

@[simp, grind =] lemma cflTimeStep1D_apply (cfl dx maxAbsFDeriv : ℝ) :
    cflTimeStep1D cfl dx maxAbsFDeriv = cfl * dx / maxAbsFDeriv := by
  rw [cflTimeStep1D_def, cflTimeStep_def]

/-- 2D CFL time step `Δt = CFL / (maxFDeriv / Δx + maxGDeriv / Δy)` (Equation `\eqref{CFL2D}`). -/
noncomputable def cflTimeStep2D (cfl dx dy maxFDeriv maxGDeriv : ℝ) : ℝ :=
  cfl / (maxFDeriv / dx + maxGDeriv / dy)

lemma cflTimeStep2D_def (cfl dx dy maxFDeriv maxGDeriv : ℝ) :
    cflTimeStep2D cfl dx dy maxFDeriv maxGDeriv =
      cfl / (maxFDeriv / dx + maxGDeriv / dy) := by rfl

@[simp, grind =] lemma cflTimeStep2D_apply (cfl dx dy maxFDeriv maxGDeriv : ℝ) :
    cflTimeStep2D cfl dx dy maxFDeriv maxGDeriv =
      cfl / (maxFDeriv / dx + maxGDeriv / dy) := by rfl

/-- Positivity of `cflTimeStep2D` under positive `cfl`, `dx`, `dy`, and nonnegative wave speeds with
positive sum. -/
theorem cflTimeStep2D_pos {cfl dx dy maxFDeriv maxGDeriv : ℝ} (hcfl : 0 < cfl) (hdx : 0 < dx)
    (hdy : 0 < dy) (hf : 0 ≤ maxFDeriv) (hg : 0 ≤ maxGDeriv)
    (hpos : 0 < maxFDeriv + maxGDeriv) :
    0 < cflTimeStep2D cfl dx dy maxFDeriv maxGDeriv := by
  rw [cflTimeStep2D_apply]
  refine div_pos hcfl ?_
  rcases hf.eq_or_lt with h0 | hf_pos
  · have hg_pos : 0 < maxGDeriv := by linarith
    rw [← h0, zero_div, zero_add]
    exact div_pos hg_pos hdy
  · exact add_pos_of_pos_of_nonneg (div_pos hf_pos hdx) (div_nonneg hg hdy.le)

end SpaceTimeCharacteristics

section NonuniformToUniform

/-- Corrected linear bijection `ϕ_j⁻¹ : [xL, xR] → [xTildeL, xTildeR]` mapping `ξ ↦ x(ξ)`:
`((xTildeR - xTildeL) / (xR - xL)) * ξ + (xR * xTildeL - xL * xTildeR) / (xR - xL)`. -/
noncomputable def affineInterpCorrected (xL xR xTildeL xTildeR ξ : ℝ) : ℝ :=
  ((xTildeR - xTildeL) / (xR - xL)) * ξ + (xR * xTildeL - xL * xTildeR) / (xR - xL)

lemma affineInterpCorrected_def (xL xR xTildeL xTildeR ξ : ℝ) :
    affineInterpCorrected xL xR xTildeL xTildeR ξ =
      ((xTildeR - xTildeL) / (xR - xL)) * ξ +
        (xR * xTildeL - xL * xTildeR) / (xR - xL) := by rfl

@[simp, grind =] lemma affineInterpCorrected_apply (xL xR xTildeL xTildeR ξ : ℝ) :
    affineInterpCorrected xL xR xTildeL xTildeR ξ =
      ((xTildeR - xTildeL) / (xR - xL)) * ξ +
        (xR * xTildeL - xL * xTildeR) / (xR - xL) := by rfl

/-- Literal parenthesized linear interpolant printed in `ELRKFV_paper.tex:233`, which has a sign
typo (`- (xR * x̃L + xL * x̃R) / (xR - xL)` instead of `+ (xR * x̃L - xL * x̃R) / (xR - xL)`). -/
noncomputable def affineInterpPaper (xL xR xTildeL xTildeR ξ : ℝ) : ℝ :=
  ((xTildeR - xTildeL) / (xR - xL)) * ξ - (xR * xTildeL + xL * xTildeR) / (xR - xL)

lemma affineInterpPaper_def (xL xR xTildeL xTildeR ξ : ℝ) :
    affineInterpPaper xL xR xTildeL xTildeR ξ =
      ((xTildeR - xTildeL) / (xR - xL)) * ξ -
        (xR * xTildeL + xL * xTildeR) / (xR - xL) := by rfl

/-- Counterexample showing `affineInterpPaper` from `ELRKFV_paper.tex:233` fails to map the left
endpoint `0 ∈ [0, 1]` to `1 ∈ [1, 2]`, while `affineInterpCorrected` hits both endpoints. -/
theorem not_affineInterpPaper_endpoint :
    affineInterpPaper 0 1 1 2 0 ≠ 1 ∧
      affineInterpCorrected 0 1 1 2 0 = 1 ∧
      affineInterpCorrected 0 1 1 2 1 = 2 := by
  norm_num [affineInterpPaper_def, affineInterpCorrected_def]

/-- Auxiliary uniform cell average `ǔ_j(t) = (1 / (xR - xL)) ∫_{xL}^{xR} u(x(ξ)) dξ` defined via
`affineInterpCorrected` (Section 2.3). -/
noncomputable def auxiliaryUniformAvg (xL xR xTildeL xTildeR : ℝ) (u : ℝ → ℝ) : ℝ :=
  (xR - xL)⁻¹ * ∫ ξ in xL..xR, u (affineInterpCorrected xL xR xTildeL xTildeR ξ)

lemma auxiliaryUniformAvg_def (xL xR xTildeL xTildeR : ℝ) (u : ℝ → ℝ) :
    auxiliaryUniformAvg xL xR xTildeL xTildeR u =
      (xR - xL)⁻¹ * ∫ ξ in xL..xR, u (affineInterpCorrected xL xR xTildeL xTildeR ξ) := by rfl

@[simp, grind =] lemma auxiliaryUniformAvg_apply (xL xR xTildeL xTildeR : ℝ) (u : ℝ → ℝ) :
    auxiliaryUniformAvg xL xR xTildeL xTildeR u =
      (xR - xL)⁻¹ * ∫ ξ in xL..xR, u (affineInterpCorrected xL xR xTildeL xTildeR ξ) := by rfl

end NonuniformToUniform

section FluxAndStencil

/-- Modified flux `F_{j + 1/2}(t) = f(u(x̃_{j + 1/2}(t), t)) - ν_{j + 1/2} * u(x̃_{j + 1/2}(t), t)`
along an approximate characteristic curve with speed `ν` (Equation `\eqref{semidiscrete1}`). -/
def modifiedFlux (f : ℝ → ℝ) (ν uVal : ℝ) : ℝ :=
  f uVal - ν * uVal

lemma modifiedFlux_def (f : ℝ → ℝ) (ν uVal : ℝ) :
    modifiedFlux f ν uVal = f uVal - ν * uVal := by rfl

@[simp, grind =] lemma modifiedFlux_apply (f : ℝ → ℝ) (ν uVal : ℝ) :
    modifiedFlux f ν uVal = f uVal - ν * uVal := by rfl

/-- Lax–Friedrichs numerical flux applied to the modified flux `u ↦ f u - ν * u` with dissipation
parameter `α`, built directly on `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
noncomputable def laxFriedrichsModifiedFlux (f : ℝ → ℝ) (ν α uL uR : ℝ) : ℝ :=
  laxFriedrichsFlux (modifiedFlux f ν) α uL uR

lemma laxFriedrichsModifiedFlux_def (f : ℝ → ℝ) (ν α uL uR : ℝ) :
    laxFriedrichsModifiedFlux f ν α uL uR = laxFriedrichsFlux (modifiedFlux f ν) α uL uR := by rfl

@[simp, grind =] lemma laxFriedrichsModifiedFlux_self (f : ℝ → ℝ) (ν α u : ℝ) :
    laxFriedrichsModifiedFlux f ν α u u = modifiedFlux f ν u := by
  rw [laxFriedrichsModifiedFlux_def, laxFriedrichsFlux_self]

/-- Five-point fourth-order centered finite-volume cell-average second-derivative operator
`(D_4 ū)_j / Δx² = (-1/12 ū_{j-2} + 4/3 ū_{j-1} - 5/2 ū_j + 4/3 ū_{j+1} - 1/12 ū_{j+2}) / Δx²`
(Equation `\eqref{5stencil}`). -/
noncomputable def fivePointCellLaplacian (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
    (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2))

lemma fivePointCellLaplacian_def (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fivePointCellLaplacian dx u j =
      (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
        (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2)) := by rfl

@[simp, grind =] lemma fivePointCellLaplacian_apply (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fivePointCellLaplacian dx u j =
      (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
        (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2)) := by rfl

/-- Periodic five-point centered cell-average Laplacian on `ZMod N → ℝ`, corresponding to
`(1 / Δx²) * D_4 ū` in Algorithm 5 (Section 3.1). -/
noncomputable def fivePointCellLaplacianZMod {N : ℕ} (dx : ℝ) (u : ZMod N → ℝ)
    (j : ZMod N) : ℝ :=
  (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
    (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2))

lemma fivePointCellLaplacianZMod_def {N : ℕ} (dx : ℝ) (u : ZMod N → ℝ) (j : ZMod N) :
    fivePointCellLaplacianZMod dx u j =
      (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
        (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2)) := by rfl

@[simp, grind =] lemma fivePointCellLaplacianZMod_apply {N : ℕ} (dx : ℝ) (u : ZMod N → ℝ)
    (j : ZMod N) :
    fivePointCellLaplacianZMod dx u j =
      (dx ^ 2)⁻¹ * (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) -
        (5 / 2 : ℝ) * u j + (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2)) := by rfl

end FluxAndStencil

section DiscreteNorms

/-- Discrete `L¹` error `Δx ∑_{j=0}^{N-1} |u_j - v_j|` on a uniform 1D mesh (Section 4). -/
def discreteL1Error {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) : ℝ :=
  dx * ∑ j : Fin N, |u j - v j|

lemma discreteL1Error_def {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) :
    discreteL1Error dx u v = dx * ∑ j : Fin N, |u j - v j| := by rfl

@[simp, grind =] lemma discreteL1Error_apply {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) :
    discreteL1Error dx u v = dx * ∑ j : Fin N, |u j - v j| := by rfl

/-- Discrete `L²` error formula `Δx √(∑_{j=0}^{N-1} |u_j - v_j|²)` as written in Section 4
(`ELRKFV_paper.tex:649`). Note standard quadrature `L²` uses `√(Δx ∑ |u_j - v_j|²)`,
formalized separately as `discreteL2ErrorQuad`. -/
noncomputable def discreteL2ErrorPaper {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) : ℝ :=
  dx * Real.sqrt (∑ j : Fin N, |u j - v j| ^ 2)

lemma discreteL2ErrorPaper_def {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) :
    discreteL2ErrorPaper dx u v = dx * Real.sqrt (∑ j : Fin N, |u j - v j| ^ 2) := by rfl

/-- Quadrature-weighted discrete `L²` error `√(Δx ∑_{j=0}^{N-1} |u_j - v_j|²)`. -/
noncomputable def discreteL2ErrorQuad {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) : ℝ :=
  Real.sqrt (dx * ∑ j : Fin N, |u j - v j| ^ 2)

lemma discreteL2ErrorQuad_def {N : ℕ} (dx : ℝ) (u v : Fin N → ℝ) :
    discreteL2ErrorQuad dx u v = Real.sqrt (dx * ∑ j : Fin N, |u j - v j| ^ 2) := by rfl

/-- Counterexample showing `discreteL2ErrorPaper` (`ELRKFV_paper.tex:649`) puts `Δx` outside the
square root and differs from quadrature-weighted `discreteL2ErrorQuad` (`N = 1`, `Δx = 2`,
`u ≡ 1`, `v ≡ 0`). -/
theorem discreteL2ErrorPaper_ne_discreteL2ErrorQuad :
    discreteL2ErrorPaper (N := 1) 2 (fun _ ↦ 1) (fun _ ↦ 0) ≠
      discreteL2ErrorQuad (N := 1) 2 (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h
  simp only [discreteL2ErrorPaper_def, discreteL2ErrorQuad_def, Fin.sum_univ_one, sub_zero,
    abs_one, one_pow, Real.sqrt_one, mul_one] at h
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- On a uniform partition of `[a, b]` (`dx = (b - a) / N`, `a ≤ b`, `0 < N`) and constant
cellwise error `c`, `discreteL2ErrorQuad` gives the mesh-independent `√(b - a) * |c|`, whereas
`discreteL2ErrorPaper` scales as `((b - a) / √N) * |c|`. -/
theorem discreteL2ErrorPaper_vs_quad_const {a b c : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 0 < N) :
    let dx := uniformMeshStep a b N
    let u : Fin N → ℝ := fun _ ↦ c
    let v : Fin N → ℝ := fun _ ↦ 0
    discreteL2ErrorQuad dx u v = Real.sqrt (b - a) * |c| ∧
      discreteL2ErrorPaper dx u v = ((b - a) / Real.sqrt (N : ℝ)) * |c| := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : (∑ _j : Fin N, |c - 0| ^ 2) = (N : ℝ) * |c| ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [discreteL2ErrorQuad_def, discreteL2ErrorPaper_def, uniformMeshStep_apply, hsum]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · rw [show (b - a) / (N : ℝ) * ((N : ℝ) * |c| ^ 2) = (b - a) * |c| ^ 2 by
      field_simp [hN_pos.ne'], Real.sqrt_mul hba, Real.sqrt_sq (abs_nonneg c)]
  · rw [Real.sqrt_mul hN_pos.le, Real.sqrt_sq (abs_nonneg c)]
    field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    rw [Real.sq_sqrt hN_pos.le]

/-- Discrete `L^∞` error `sup_j |u_j - v_j|` (`0` when `N = 0`) (Section 4). -/
noncomputable def discreteLInfError {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ↑(Finset.univ.sup fun j : Fin N ↦ ‖u j - v j‖₊)

lemma discreteLInfError_def {N : ℕ} (u v : Fin N → ℝ) :
    discreteLInfError u v = ↑(Finset.univ.sup fun j : Fin N ↦ ‖u j - v j‖₊) := by rfl

/-- Nonnegativity of `discreteLInfError`. -/
theorem discreteLInfError_nonneg {N : ℕ} (u v : Fin N → ℝ) : 0 ≤ discreteLInfError u v :=
  NNReal.coe_nonneg _

/-- Every cellwise residual `|u j - v j|` is bounded above by `discreteLInfError u v`. -/
theorem abs_sub_le_discreteLInfError {N : ℕ} (u v : Fin N → ℝ) (j : Fin N) :
    |u j - v j| ≤ discreteLInfError u v := by
  have hsup : ((‖u j - v j‖₊ : NNReal) : ℝ) ≤ discreteLInfError u v :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin N ↦ ‖u k - v k‖₊)
      (Finset.mem_univ j))
  simpa [coe_nnNorm, Real.norm_eq_abs, discreteLInfError_def] using hsup

/-- Discrete norm bound `‖ū - ū_{exact}‖₁ ≤ |D| ‖ū - ū_{exact}‖_∞` noted in Section 4
(`ELRKFV_paper.tex:656`), where `|D| = N * Δx`. -/
theorem discreteL1Error_le_domain_mul_discreteLInfError {N : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (u v : Fin N → ℝ) :
    discreteL1Error dx u v ≤ ((N : ℝ) * dx) * discreteLInfError u v := by
  rw [discreteL1Error_apply]
  calc
    dx * ∑ j : Fin N, |u j - v j|
        ≤ dx * ∑ _j : Fin N, discreteLInfError u v :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ abs_sub_le_discreteLInfError u v j) hdx
    _ = ((N : ℝ) * dx) * discreteLInfError u v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end DiscreteNorms

end Papers.arxiv_2204_03682
