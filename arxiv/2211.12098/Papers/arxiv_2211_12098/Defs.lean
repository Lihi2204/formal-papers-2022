module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Core Definitions for Discrete Fracture Network Domain Decomposition

Shared geometry, trace regularity, piecewise PDE, and nonoverlapping Optimized Schwarz Method (OSM)
definitions for Stefano Berrone and Tommaso Vanzan, *Weak scalability of domain decomposition
methods for discrete fracture networks* (`arXiv:2211.12098`,
`Vanzan_mini06.tex`, lines 71–152).
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Set

/-- Valid 1D staircase fracture geometry: trace positions satisfy `0 < γ₁ < γ₂ < L`. -/
def IsStaircaseGeom (L γ₁ γ₂ : ℝ) : Prop :=
  0 < γ₁ ∧ γ₁ < γ₂ ∧ γ₂ < L

theorem isStaircaseGeom_def (L γ₁ γ₂ : ℝ) :
    IsStaircaseGeom L γ₁ γ₂ = (0 < γ₁ ∧ γ₁ < γ₂ ∧ γ₂ < L) := by
  unfold IsStaircaseGeom; rfl

@[simp, grind =]
theorem isStaircaseGeom_iff (L γ₁ γ₂ : ℝ) :
    IsStaircaseGeom L γ₁ γ₂ ↔ 0 < γ₁ ∧ γ₁ < γ₂ ∧ γ₂ < L := by
  unfold IsStaircaseGeom; exact Iff.rfl

/-- One-sided left derivative `dL` and right derivative `dR` of `v : ℝ → ℝ` at `γ`. -/
def HasOneSidedDerivAt (v : ℝ → ℝ) (γ dL dR : ℝ) : Prop :=
  HasDerivWithinAt v dL (Set.Iic γ) γ ∧ HasDerivWithinAt v dR (Set.Ici γ) γ

theorem hasOneSidedDerivAt_def (v : ℝ → ℝ) (γ dL dR : ℝ) :
    HasOneSidedDerivAt v γ dL dR =
      (HasDerivWithinAt v dL (Set.Iic γ) γ ∧ HasDerivWithinAt v dR (Set.Ici γ) γ) := by
  unfold HasOneSidedDerivAt; rfl

@[simp, grind =]
theorem hasOneSidedDerivAt_iff (v : ℝ → ℝ) (γ dL dR : ℝ) :
    HasOneSidedDerivAt v γ dL dR ↔
      HasDerivWithinAt v dL (Set.Iic γ) γ ∧ HasDerivWithinAt v dR (Set.Ici γ) γ := by
  unfold HasOneSidedDerivAt; exact Iff.rfl

/-- Jump of the first derivative across a trace: `[[∂v / ∂τ]] = dL - dR`. -/
def derivJump (dL dR : ℝ) : ℝ := dL - dR

theorem derivJump_def (dL dR : ℝ) : derivJump dL dR = dL - dR := by
  unfold derivJump; rfl

/-- Classical piecewise-$C^2$ solution predicate `-ν v'' = f` on `(a, b)` with continuity on
`[a, b]`. -/
def SolvesOnIoo (ν : ℝ) (f v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn v (Set.Icc a b) ∧
    ∃ v' v'' : ℝ → ℝ, ∀ τ ∈ Set.Ioo a b,
      HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧ -ν * v'' τ = f τ

theorem solvesOnIoo_def (ν : ℝ) (f v : ℝ → ℝ) (a b : ℝ) :
    SolvesOnIoo ν f v a b =
      (ContinuousOn v (Set.Icc a b) ∧
        ∃ v' v'' : ℝ → ℝ, ∀ τ ∈ Set.Ioo a b,
          HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧ -ν * v'' τ = f τ) := by
  unfold SolvesOnIoo; rfl

@[simp, grind =]
theorem solvesOnIoo_iff (ν : ℝ) (f v : ℝ → ℝ) (a b : ℝ) :
    SolvesOnIoo ν f v a b ↔
      ContinuousOn v (Set.Icc a b) ∧
        ∃ v' v'' : ℝ → ℝ, ∀ τ ∈ Set.Ioo a b,
          HasDerivAt v (v' τ) τ ∧ HasDerivAt v' (v'' τ) τ ∧ -ν * v'' τ = f τ := by
  unfold SolvesOnIoo; exact Iff.rfl

/-- Boundary condition regime at fracture endpoints (`dirichlet` everywhere, or `neumann` on
interior endpoints while keeping Dirichlet on the outer tips of `F_0` and `F_{N-1}`). -/
inductive BoundaryKind where
  | dirichlet
  | neumann
  deriving DecidableEq, Repr

/-- Local PDE, trace regularity, and endpoint boundary conditions on fracture `j : Fin N`
(`2 ≤ N`). -/
def SolvesFracture1D (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : ℝ)
    (f v : ℝ → ℝ) (j : Fin N) : Prop :=
  2 ≤ N ∧
    if j.val = 0 then
      SolvesOnIoo ν f v 0 γ₂ ∧ SolvesOnIoo ν f v γ₂ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧ v 0 = 0 ∧
      match bc with | .dirichlet => v L = 0 | .neumann => HasDerivWithinAt v 0 (Set.Iic L) L
    else if j.val + 1 = N then
      SolvesOnIoo ν f v 0 γ₁ ∧ SolvesOnIoo ν f v γ₁ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧
      (match bc with | .dirichlet => v 0 = 0 | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0) ∧
      v L = 0
    else
      SolvesOnIoo ν f v 0 γ₁ ∧ SolvesOnIoo ν f v γ₁ γ₂ ∧ SolvesOnIoo ν f v γ₂ L ∧
      (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧ (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧
      match bc with
      | .dirichlet => v 0 = 0 ∧ v L = 0
      | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt v 0 (Set.Iic L) L

theorem solvesFracture1D_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : ℝ)
    (f v : ℝ → ℝ) (j : Fin N) :
    SolvesFracture1D bc N L γ₁ γ₂ ν f v j = (2 ≤ N ∧
      if j.val = 0 then SolvesOnIoo ν f v 0 γ₂ ∧ SolvesOnIoo ν f v γ₂ L ∧
        (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧ v 0 = 0 ∧
        match bc with | .dirichlet => v L = 0 | .neumann => HasDerivWithinAt v 0 (Set.Iic L) L
      else if j.val + 1 = N then SolvesOnIoo ν f v 0 γ₁ ∧ SolvesOnIoo ν f v γ₁ L ∧
        (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧
        (match bc with | .dirichlet => v 0 = 0 | .neumann => HasDerivWithinAt v 0 (Set.Ici 0) 0) ∧
        v L = 0
      else SolvesOnIoo ν f v 0 γ₁ ∧ SolvesOnIoo ν f v γ₁ γ₂ ∧ SolvesOnIoo ν f v γ₂ L ∧
        (∃ dL dR, HasOneSidedDerivAt v γ₁ dL dR) ∧ (∃ dL dR, HasOneSidedDerivAt v γ₂ dL dR) ∧
        match bc with
        | .dirichlet => v 0 = 0 ∧ v L = 0
        | .neumann =>
          HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt v 0 (Set.Iic L) L) := by
  unfold SolvesFracture1D; rfl

/-- Global coupled 1D DFN solution predicate: valid staircase geometry, fracture-wise PDE/BCs,
and trace continuity plus conormal jump-flux balance across every trace `m : Fin (N - 1)`. -/
def Is1DDFNSolution (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (f u : Fin N → ℝ → ℝ) : Prop :=
  IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
    (∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ (ν j) (f j) (u j) j) ∧
    (∀ m : Fin (N - 1), u ⟨m.val, by omega⟩ γ₂ = u ⟨m.val + 1, by omega⟩ γ₁ ∧
      ∃ dLm dRm dLs dRs, HasOneSidedDerivAt (u ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
        HasOneSidedDerivAt (u ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
        ν ⟨m.val, by omega⟩ * derivJump dLm dRm + ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs = 0)

theorem is1DDFNSolution_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (f u : Fin N → ℝ → ℝ) : Is1DDFNSolution bc N L γ₁ γ₂ ν f u =
    (IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
      (∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ (ν j) (f j) (u j) j) ∧
      (∀ m : Fin (N - 1), u ⟨m.val, by omega⟩ γ₂ = u ⟨m.val + 1, by omega⟩ γ₁ ∧
        ∃ dLm dRm dLs dRs, HasOneSidedDerivAt (u ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
          HasOneSidedDerivAt (u ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
          ν ⟨m.val, by omega⟩ * derivJump dLm dRm +
            ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs = 0)) := by
  unfold Is1DDFNSolution; rfl

/-- One step of the 1D nonoverlapping Optimized Schwarz Method (OSM) from `uPrev` to `uNext`
with Robin transmission parameters `sMinus` and `sPlus`. -/
def Is1DOSMStep (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (f uPrev uNext : Fin N → ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) : Prop :=
  IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
    (∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ (ν j) (f j) (uNext j) j) ∧
    (∀ m : Fin (N - 1), ∃ dLm dRm dLsPrev dRsPrev,
      HasOneSidedDerivAt (uNext ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
      HasOneSidedDerivAt (uPrev ⟨m.val + 1, by omega⟩) γ₁ dLsPrev dRsPrev ∧
      ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * uNext ⟨m.val, by omega⟩ γ₂ =
        -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
          sMinus m * uPrev ⟨m.val + 1, by omega⟩ γ₁) ∧
    (∀ m : Fin (N - 1), ∃ dLs dRs dLmPrev dRmPrev,
      HasOneSidedDerivAt (uNext ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
      HasOneSidedDerivAt (uPrev ⟨m.val, by omega⟩) γ₂ dLmPrev dRmPrev ∧
      ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs + sPlus m * uNext ⟨m.val + 1, by omega⟩ γ₁ =
        -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
          sPlus m * uPrev ⟨m.val, by omega⟩ γ₂)

theorem is1DOSMStep_def (bc : BoundaryKind) (N : ℕ) (L γ₁ γ₂ : ℝ) (ν : Fin N → ℝ)
    (f uPrev uNext : Fin N → ℝ → ℝ) (sMinus sPlus : Fin (N - 1) → ℝ) :
    Is1DOSMStep bc N L γ₁ γ₂ ν f uPrev uNext sMinus sPlus =
      (IsStaircaseGeom L γ₁ γ₂ ∧ 2 ≤ N ∧
        (∀ j : Fin N, SolvesFracture1D bc N L γ₁ γ₂ (ν j) (f j) (uNext j) j) ∧
        (∀ m : Fin (N - 1), ∃ dLm dRm dLsPrev dRsPrev,
          HasOneSidedDerivAt (uNext ⟨m.val, by omega⟩) γ₂ dLm dRm ∧
          HasOneSidedDerivAt (uPrev ⟨m.val + 1, by omega⟩) γ₁ dLsPrev dRsPrev ∧
          ν ⟨m.val, by omega⟩ * derivJump dLm dRm + sMinus m * uNext ⟨m.val, by omega⟩ γ₂ =
            -(ν ⟨m.val + 1, by omega⟩ * derivJump dLsPrev dRsPrev) +
              sMinus m * uPrev ⟨m.val + 1, by omega⟩ γ₁) ∧
        (∀ m : Fin (N - 1), ∃ dLs dRs dLmPrev dRmPrev,
          HasOneSidedDerivAt (uNext ⟨m.val + 1, by omega⟩) γ₁ dLs dRs ∧
          HasOneSidedDerivAt (uPrev ⟨m.val, by omega⟩) γ₂ dLmPrev dRmPrev ∧
          ν ⟨m.val + 1, by omega⟩ * derivJump dLs dRs + sPlus m * uNext ⟨m.val + 1, by omega⟩ γ₁ =
            -(ν ⟨m.val, by omega⟩ * derivJump dLmPrev dRmPrev) +
              sPlus m * uPrev ⟨m.val, by omega⟩ γ₂)) := by
  unfold Is1DOSMStep; rfl

end

end Papers.arxiv_2211_12098
