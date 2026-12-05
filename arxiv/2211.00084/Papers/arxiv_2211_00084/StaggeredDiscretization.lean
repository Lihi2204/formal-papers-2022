module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2211_00084.PMLDamping

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Staggered Finite-Difference Discretization and Discrete Wave Operators (Section 3.2 & App. A.2)

Formalization of the staggered-grid layouts, 4th- and 8th-order staggered and collocated stencils,
polynomial exactness and Taylor error orders, and finite-domain zero-Dirichlet discrete operators
from Section 3.2 and Appendix A.2 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified
under standard Lean axioms.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  Section 3.2, Appendix A.2, and Appendix A.4 (stencil weights `h₁₁`).

## Formalization Notes

None in Section 3.2 or Appendix A.2.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Asymptotics Matrix Polynomial Topology

namespace Papers.arxiv_2211_00084

/-! ### 1. Staggered Grid Variable Layouts (TikZ Figures) -/

section GridLayouts

/-- 1D staggered grid node types matching `fig_staggered_1D_b`. -/
inductive GridNode1D : Type | centered | staggered deriving DecidableEq, Repr

/-- Normalized cell offset in `[0, 1)` along `x` for a 1D grid node type. -/
def GridNode1D.offset : GridNode1D → ℝ | .centered => 0 | .staggered => 1 / 2
theorem GridNode1D.offset_def (n : GridNode1D) :
    n.offset = match n with | .centered => 0 | .staggered => 1 / 2 := rfl
@[simp, grind =] theorem GridNode1D.offset_centered : GridNode1D.centered.offset = 0 := rfl
@[simp, grind =] theorem GridNode1D.offset_staggered : GridNode1D.staggered.offset = 1 / 2 := rfl

/-- 2D staggered grid node types matching `fig_staggered_2D` and `fig_staggered_2D_b`. -/
inductive GridNode2D : Type
  | redCentered | blackXHalf | plumYHalf | dandelionXYHalf
  deriving DecidableEq, Repr

/-- Normalized cell offset `(dx_frac, dy_frac)` in `[0, 1)²` for a 2D grid node type. -/
def GridNode2D.offset : GridNode2D → ℝ × ℝ
  | .redCentered => (0, 0) | .blackXHalf => (1 / 2, 0)
  | .plumYHalf => (0, 1 / 2) | .dandelionXYHalf => (1 / 2, 1 / 2)
theorem GridNode2D.offset_def (n : GridNode2D) : n.offset = match n with
    | .redCentered => (0, 0) | .blackXHalf => (1 / 2, 0)
    | .plumYHalf => (0, 1 / 2) | .dandelionXYHalf => (1 / 2, 1 / 2) := rfl
@[simp, grind =] theorem GridNode2D.offset_redCentered :
    GridNode2D.redCentered.offset = (0, 0) := rfl
@[simp, grind =] theorem GridNode2D.offset_blackXHalf :
    GridNode2D.blackXHalf.offset = (1 / 2, 0) := rfl
@[simp, grind =] theorem GridNode2D.offset_plumYHalf :
    GridNode2D.plumYHalf.offset = (0, 1 / 2) := rfl
@[simp, grind =] theorem GridNode2D.offset_dandelionXYHalf :
    GridNode2D.dandelionXYHalf.offset = (1 / 2, 1 / 2) := rfl

/-- Variables and parameters appearing in the 1D TikZ legend (`fig_staggered_1D_b`). -/
inductive Acoustic1DVar : Type | u | v | w | c deriving DecidableEq, Repr

/-- Grid placement map for 1D acoustic variables (`fig_staggered_1D_b`). -/
def acoustic1DGridLoc : Acoustic1DVar → GridNode1D
  | .u | .v | .c => .centered | .w => .staggered
theorem acoustic1DGridLoc_def (x : Acoustic1DVar) :
    acoustic1DGridLoc x = match x with | .u | .v | .c => .centered | .w => .staggered := rfl

/-- Variables and parameters in the 2D 1SD acoustic TikZ legend (`fig_staggered_2D`). -/
inductive Acoustic2D1SDVar : Type | u | vx | vy | wx | wy | c deriving DecidableEq, Repr

/-- Grid placement map for 2D 1SD acoustic variables (`fig_staggered_2D`). -/
def acoustic2D1SDGridLoc : Acoustic2D1SDVar → GridNode2D
  | .u | .wx | .wy | .c => .redCentered | .vx => .blackXHalf | .vy => .plumYHalf
theorem acoustic2D1SDGridLoc_def (x : Acoustic2D1SDVar) : acoustic2D1SDGridLoc x = match x with
    | .u | .wx | .wy | .c => .redCentered | .vx => .blackXHalf | .vy => .plumYHalf := rfl

/-- Variables and parameters in the 2D 2SD acoustic sector of `fig_staggered_2D_b`. -/
inductive Acoustic2D2SDVar : Type | u | v | wx | wy | c deriving DecidableEq, Repr

/-- Grid placement map for 2D 2SD acoustic variables (`fig_staggered_2D_b`). -/
def acoustic2D2SDGridLoc : Acoustic2D2SDVar → GridNode2D
  | .u | .v | .c => .redCentered | .wx => .blackXHalf | .wy => .plumYHalf
theorem acoustic2D2SDGridLoc_def (x : Acoustic2D2SDVar) : acoustic2D2SDGridLoc x = match x with
    | .u | .v | .c => .redCentered | .wx => .blackXHalf | .wy => .plumYHalf := rfl

/-- Variables and parameters in the 2D elastic sector of `fig_staggered_2D_b`. -/
inductive Elastic2DVar : Type
  | ux | uy | vx | vy | Txx | Txy | Tyy | wxx | wxy | wyx | wyy
  | rhoX | rhoY | muNormal | muShear | lam
  deriving DecidableEq, Repr

/-- Grid placement map for 2D elastic variables and parameters (`fig_staggered_2D_b`). -/
def elastic2DGridLoc : Elastic2DVar → GridNode2D
  | .ux | .vx | .rhoX => .redCentered
  | .Txx | .Tyy | .wxx | .wyy | .muNormal | .lam => .blackXHalf
  | .Txy | .wxy | .wyx | .muShear => .plumYHalf
  | .uy | .vy | .rhoY => .dandelionXYHalf
theorem elastic2DGridLoc_def (x : Elastic2DVar) : elastic2DGridLoc x = match x with
    | .ux | .vx | .rhoX => .redCentered
    | .Txx | .Tyy | .wxx | .wyy | .muNormal | .lam => .blackXHalf
    | .Txy | .wxy | .wyx | .muShear => .plumYHalf
    | .uy | .vy | .rhoY => .dandelionXYHalf := rfl

/-- Two 1D grid nodes are staggered by `1 / 2` cell. -/
def IsXStaggeredPair1D (a b : GridNode1D) : Prop := |a.offset - b.offset| = 1 / 2
@[simp, grind =] theorem isXStaggeredPair1D_iff (a b : GridNode1D) :
    IsXStaggeredPair1D a b ↔ |a.offset - b.offset| = 1 / 2 := Iff.rfl

/-- Two 2D grid nodes differ by `±1 / 2` along `x` and share the same `y` offset. -/
def IsXStaggeredPair2D (a b : GridNode2D) : Prop :=
  |a.offset.1 - b.offset.1| = 1 / 2 ∧ a.offset.2 = b.offset.2
@[simp, grind =] theorem isXStaggeredPair2D_iff (a b : GridNode2D) :
    IsXStaggeredPair2D a b ↔
      |a.offset.1 - b.offset.1| = 1 / 2 ∧ a.offset.2 = b.offset.2 := Iff.rfl

/-- Two 2D grid nodes share the same `x` offset and differ by `±1 / 2` along `y`. -/
def IsYStaggeredPair2D (a b : GridNode2D) : Prop :=
  a.offset.1 = b.offset.1 ∧ |a.offset.2 - b.offset.2| = 1 / 2
@[simp, grind =] theorem isYStaggeredPair2D_iff (a b : GridNode2D) :
    IsYStaggeredPair2D a b ↔
      a.offset.1 = b.offset.1 ∧ |a.offset.2 - b.offset.2| = 1 / 2 := Iff.rfl

/-- Every 1D 2SD spatial derivative and collocated coupling obeys `fig_staggered_1D_b`. -/
theorem acoustic1D_couplings :
    IsXStaggeredPair1D (acoustic1DGridLoc .u) (acoustic1DGridLoc .w) ∧
    IsXStaggeredPair1D (acoustic1DGridLoc .w) (acoustic1DGridLoc .v) ∧
    acoustic1DGridLoc .u = acoustic1DGridLoc .v ∧
    acoustic1DGridLoc .u = acoustic1DGridLoc .c := by simp [acoustic1DGridLoc]

/-- Every 2D 1SD spatial derivative coupling obeys `fig_staggered_2D`. -/
theorem acoustic2D1SD_couplings :
    IsXStaggeredPair2D (acoustic2D1SDGridLoc .u) (acoustic2D1SDGridLoc .vx) ∧
    IsXStaggeredPair2D (acoustic2D1SDGridLoc .wx) (acoustic2D1SDGridLoc .vx) ∧
    IsYStaggeredPair2D (acoustic2D1SDGridLoc .u) (acoustic2D1SDGridLoc .vy) ∧
    IsYStaggeredPair2D (acoustic2D1SDGridLoc .wy) (acoustic2D1SDGridLoc .vy) ∧
    acoustic2D1SDGridLoc .u = acoustic2D1SDGridLoc .wx ∧
    acoustic2D1SDGridLoc .u = acoustic2D1SDGridLoc .wy ∧
    acoustic2D1SDGridLoc .u = acoustic2D1SDGridLoc .c := by simp [acoustic2D1SDGridLoc]

/-- Every 2D 2SD spatial derivative coupling obeys `fig_staggered_2D_b`. -/
theorem acoustic2D2SD_couplings :
    IsXStaggeredPair2D (acoustic2D2SDGridLoc .u) (acoustic2D2SDGridLoc .wx) ∧
    IsXStaggeredPair2D (acoustic2D2SDGridLoc .wx) (acoustic2D2SDGridLoc .v) ∧
    IsYStaggeredPair2D (acoustic2D2SDGridLoc .u) (acoustic2D2SDGridLoc .wy) ∧
    IsYStaggeredPair2D (acoustic2D2SDGridLoc .wy) (acoustic2D2SDGridLoc .v) ∧
    acoustic2D2SDGridLoc .u = acoustic2D2SDGridLoc .v ∧
    acoustic2D2SDGridLoc .u = acoustic2D2SDGridLoc .c := by simp [acoustic2D2SDGridLoc]

/-- Every `x`- and `y`-derivative coupling in the 11-equation 2D elastic system obeys the exact
half-cell staggering in `fig_staggered_2D_b`. -/
theorem elastic2D_couplings :
    IsXStaggeredPair2D (elastic2DGridLoc .Txx) (elastic2DGridLoc .vx) ∧
    IsXStaggeredPair2D (elastic2DGridLoc .wxx) (elastic2DGridLoc .vx) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .Txy) (elastic2DGridLoc .vx) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .wxy) (elastic2DGridLoc .vx) ∧
    IsXStaggeredPair2D (elastic2DGridLoc .Txy) (elastic2DGridLoc .vy) ∧
    IsXStaggeredPair2D (elastic2DGridLoc .wyx) (elastic2DGridLoc .vy) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .Tyy) (elastic2DGridLoc .vy) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .wyy) (elastic2DGridLoc .vy) ∧
    IsXStaggeredPair2D (elastic2DGridLoc .ux) (elastic2DGridLoc .wxx) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .ux) (elastic2DGridLoc .wxy) ∧
    IsXStaggeredPair2D (elastic2DGridLoc .uy) (elastic2DGridLoc .wyx) ∧
    IsYStaggeredPair2D (elastic2DGridLoc .uy) (elastic2DGridLoc .wyy) ∧
    elastic2DGridLoc .vx = elastic2DGridLoc .rhoX ∧
    elastic2DGridLoc .vy = elastic2DGridLoc .rhoY ∧
    elastic2DGridLoc .Txx = elastic2DGridLoc .muNormal ∧
    elastic2DGridLoc .Txx = elastic2DGridLoc .lam ∧
    elastic2DGridLoc .Txy = elastic2DGridLoc .muShear := by simp [elastic2DGridLoc]

end GridLayouts

/-! ### 2. Fourth- and Eighth-Order Staggered First-Derivative Stencils -/

section StaggeredFirstDerivatives

/-- Fourth-order staggered first-derivative stencil evaluating `u'(x + dx / 2)`. -/
def staggeredDiff4 (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u (x - dx) - 27 * u x + 27 * u (x + dx) - u (x + 2 * dx)) / (24 * dx)
theorem staggeredDiff4_def (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : staggeredDiff4 dx u x =
    (u (x - dx) - 27 * u x + 27 * u (x + dx) - u (x + 2 * dx)) / (24 * dx) := rfl

/-- Integer-indexed fourth-order staggered first-derivative stencil (`i ↦ i + 1/2`). -/
def staggeredDiff4Grid (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (u (i - 1) - 27 * u i + 27 * u (i + 1) - u (i + 2)) / (24 * dx)
theorem staggeredDiff4Grid_def (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : staggeredDiff4Grid dx u i =
    (u (i - 1) - 27 * u i + 27 * u (i + 1) - u (i + 2)) / (24 * dx) := rfl

/-- Adjoint fourth-order staggered first-derivative stencil (`i + 1/2 ↦ i`). -/
def staggeredDiff4Adj (dx : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (v (x - 2 * dx) - 27 * v (x - dx) + 27 * v x - v (x + dx)) / (24 * dx)
theorem staggeredDiff4Adj_def (dx : ℝ) (v : ℝ → ℝ) (x : ℝ) : staggeredDiff4Adj dx v x =
    (v (x - 2 * dx) - 27 * v (x - dx) + 27 * v x - v (x + dx)) / (24 * dx) := rfl

/-- Integer-indexed adjoint fourth-order staggered first-derivative stencil (`i + 1/2 ↦ i`). -/
def staggeredDiff4AdjGrid (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (v (i - 2) - 27 * v (i - 1) + 27 * v i - v (i + 1)) / (24 * dx)
theorem staggeredDiff4AdjGrid_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : staggeredDiff4AdjGrid dx v i =
    (v (i - 2) - 27 * v (i - 1) + 27 * v i - v (i + 1)) / (24 * dx) := rfl

/-- Centered midpoint form of `staggeredDiff4` approximating `u'(x₀)` from `x₀ ± h/2, ±3h/2`. -/
def staggeredMid4 (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) : ℝ := staggeredDiff4 h u (x₀ - h / 2)
theorem staggeredMid4_def (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h u x₀ = staggeredDiff4 h u (x₀ - h / 2) := rfl
theorem staggeredMid4_apply (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) : staggeredMid4 h u x₀ =
    (u (x₀ - 3 / 2 * h) - 27 * u (x₀ - 1 / 2 * h) +
      27 * u (x₀ + 1 / 2 * h) - u (x₀ + 3 / 2 * h)) / (24 * h) := by
  rw [staggeredMid4_def, staggeredDiff4_def]; ring_nf
theorem staggeredDiff4_eq_staggeredMid4 (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff4 h u x = staggeredMid4 h u (x + h / 2) := by
  rw [staggeredMid4_def, add_sub_cancel_right]
theorem staggeredDiff4Adj_comp_add_half (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff4Adj h (fun y ↦ u (y + h / 2)) x = staggeredMid4 h u x := by
  rw [staggeredDiff4Adj_def, staggeredMid4_apply]; ring_nf

/-- Eighth-order staggered first-derivative stencil evaluating `u'(x + dx / 2)`. -/
def staggeredDiff8 (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1225 / (1024 * dx)) * ((u (x + dx) - u x) - (u (x + 2 * dx) - u (x - dx)) / 15 +
    (u (x + 3 * dx) - u (x - 2 * dx)) / 125 - (u (x + 4 * dx) - u (x - 3 * dx)) / 1715)
theorem staggeredDiff8_def (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : staggeredDiff8 dx u x =
    (1225 / (1024 * dx)) * ((u (x + dx) - u x) - (u (x + 2 * dx) - u (x - dx)) / 15 +
      (u (x + 3 * dx) - u (x - 2 * dx)) / 125 - (u (x + 4 * dx) - u (x - 3 * dx)) / 1715) := rfl

/-- Integer-indexed eighth-order staggered first-derivative stencil (`i ↦ i + 1/2`). -/
def staggeredDiff8Grid (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1225 / (1024 * dx)) * ((u (i + 1) - u i) - (u (i + 2) - u (i - 1)) / 15 +
    (u (i + 3) - u (i - 2)) / 125 - (u (i + 4) - u (i - 3)) / 1715)
theorem staggeredDiff8Grid_def (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : staggeredDiff8Grid dx u i =
    (1225 / (1024 * dx)) * ((u (i + 1) - u i) - (u (i + 2) - u (i - 1)) / 15 +
      (u (i + 3) - u (i - 2)) / 125 - (u (i + 4) - u (i - 3)) / 1715) := rfl

/-- Adjoint eighth-order staggered first-derivative stencil (`i + 1/2 ↦ i`). -/
def staggeredDiff8Adj (dx : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1225 / (1024 * dx)) * ((v x - v (x - dx)) - (v (x + dx) - v (x - 2 * dx)) / 15 +
    (v (x + 2 * dx) - v (x - 3 * dx)) / 125 - (v (x + 3 * dx) - v (x - 4 * dx)) / 1715)
theorem staggeredDiff8Adj_def (dx : ℝ) (v : ℝ → ℝ) (x : ℝ) : staggeredDiff8Adj dx v x =
    (1225 / (1024 * dx)) * ((v x - v (x - dx)) - (v (x + dx) - v (x - 2 * dx)) / 15 +
      (v (x + 2 * dx) - v (x - 3 * dx)) / 125 - (v (x + 3 * dx) - v (x - 4 * dx)) / 1715) := rfl

/-- Integer-indexed adjoint eighth-order staggered first-derivative stencil (`i + 1/2 ↦ i`). -/
def staggeredDiff8AdjGrid (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1225 / (1024 * dx)) * ((v i - v (i - 1)) - (v (i + 1) - v (i - 2)) / 15 +
    (v (i + 2) - v (i - 3)) / 125 - (v (i + 3) - v (i - 4)) / 1715)
theorem staggeredDiff8AdjGrid_def (dx : ℝ) (v : ℤ → ℝ) (i : ℤ) : staggeredDiff8AdjGrid dx v i =
    (1225 / (1024 * dx)) * ((v i - v (i - 1)) - (v (i + 1) - v (i - 2)) / 15 +
      (v (i + 2) - v (i - 3)) / 125 - (v (i + 3) - v (i - 4)) / 1715) := rfl

/-- Centered midpoint form of `staggeredDiff8` approximating `u'(x₀)` from `x₀ ± (2m + 1)h/2`. -/
def staggeredMid8 (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) : ℝ := staggeredDiff8 h u (x₀ - h / 2)
theorem staggeredMid8_def (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h u x₀ = staggeredDiff8 h u (x₀ - h / 2) := rfl
theorem staggeredMid8_apply (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) : staggeredMid8 h u x₀ =
    (1225 / (1024 * h)) * ((u (x₀ + 1 / 2 * h) - u (x₀ - 1 / 2 * h)) -
      (u (x₀ + 3 / 2 * h) - u (x₀ - 3 / 2 * h)) / 15 +
      (u (x₀ + 5 / 2 * h) - u (x₀ - 5 / 2 * h)) / 125 -
      (u (x₀ + 7 / 2 * h) - u (x₀ - 7 / 2 * h)) / 1715) := by
  rw [staggeredMid8_def, staggeredDiff8_def]; ring_nf

/-! #### Linearity and shift invariance -/

@[simp] theorem staggeredDiff4_add (dx : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff4 dx (fun y ↦ u y + v y) x =
      staggeredDiff4 dx u x + staggeredDiff4 dx v x := by simp only [staggeredDiff4_def]; ring
@[simp] theorem staggeredDiff4_sub (dx : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff4 dx (fun y ↦ u y - v y) x =
      staggeredDiff4 dx u x - staggeredDiff4 dx v x := by simp only [staggeredDiff4_def]; ring
@[simp] theorem staggeredDiff4_smul (dx c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff4 dx (fun y ↦ c * u y) x =
      c * staggeredDiff4 dx u x := by simp only [staggeredDiff4_def]; ring
@[simp] theorem staggeredDiff4_const (dx c x : ℝ) :
    staggeredDiff4 dx (fun _ ↦ c) x = 0 := by simp only [staggeredDiff4_def]; ring
@[simp] theorem staggeredMid4_add (h : ℝ) (u v : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h (fun y ↦ u y + v y) x₀ = staggeredMid4 h u x₀ + staggeredMid4 h v x₀ :=
  staggeredDiff4_add h u v (x₀ - h / 2)
@[simp] theorem staggeredMid4_sub (h : ℝ) (u v : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h (fun y ↦ u y - v y) x₀ = staggeredMid4 h u x₀ - staggeredMid4 h v x₀ :=
  staggeredDiff4_sub h u v (x₀ - h / 2)
@[simp] theorem staggeredMid4_smul (h c : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h (fun y ↦ c * u y) x₀ = c * staggeredMid4 h u x₀ :=
  staggeredDiff4_smul h c u (x₀ - h / 2)
@[simp] theorem staggeredMid4_const (h c x₀ : ℝ) :
    staggeredMid4 h (fun _ ↦ c) x₀ = 0 := staggeredDiff4_const h c (x₀ - h / 2)
theorem staggeredMid4_sum {ι : Type*} (s : Finset ι) (h : ℝ) (f : ι → ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h (fun y ↦ ∑ i ∈ s, f i y) x₀ = ∑ i ∈ s, staggeredMid4 h (f i) x₀ := by
  induction s using Finset.cons_induction <;> simp [*]
theorem staggeredMid4_shift (h a : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid4 h (fun y ↦ u (y + a)) x₀ = staggeredMid4 h u (x₀ + a) := by
  simp only [staggeredMid4_apply, add_sub_right_comm, add_right_comm]
@[simp] theorem staggeredDiff8_add (dx : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff8 dx (fun y ↦ u y + v y) x =
      staggeredDiff8 dx u x + staggeredDiff8 dx v x := by simp only [staggeredDiff8_def]; ring
@[simp] theorem staggeredDiff8_sub (dx : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    staggeredDiff8 dx (fun y ↦ u y - v y) x =
      staggeredDiff8 dx u x - staggeredDiff8 dx v x := by simp only [staggeredDiff8_def]; ring
@[simp] theorem staggeredDiff8_smul (dx c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    staggeredDiff8 dx (fun y ↦ c * u y) x =
      c * staggeredDiff8 dx u x := by simp only [staggeredDiff8_def]; ring
@[simp] theorem staggeredDiff8_const (dx c x : ℝ) :
    staggeredDiff8 dx (fun _ ↦ c) x = 0 := by simp only [staggeredDiff8_def]; ring
@[simp] theorem staggeredMid8_add (h : ℝ) (u v : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h (fun y ↦ u y + v y) x₀ = staggeredMid8 h u x₀ + staggeredMid8 h v x₀ :=
  staggeredDiff8_add h u v (x₀ - h / 2)
@[simp] theorem staggeredMid8_sub (h : ℝ) (u v : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h (fun y ↦ u y - v y) x₀ = staggeredMid8 h u x₀ - staggeredMid8 h v x₀ :=
  staggeredDiff8_sub h u v (x₀ - h / 2)
@[simp] theorem staggeredMid8_smul (h c : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h (fun y ↦ c * u y) x₀ = c * staggeredMid8 h u x₀ :=
  staggeredDiff8_smul h c u (x₀ - h / 2)
@[simp] theorem staggeredMid8_const (h c x₀ : ℝ) :
    staggeredMid8 h (fun _ ↦ c) x₀ = 0 := staggeredDiff8_const h c (x₀ - h / 2)
theorem staggeredMid8_sum {ι : Type*} (s : Finset ι) (h : ℝ) (f : ι → ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h (fun y ↦ ∑ i ∈ s, f i y) x₀ = ∑ i ∈ s, staggeredMid8 h (f i) x₀ := by
  induction s using Finset.cons_induction <;> simp [*]
theorem staggeredMid8_shift (h a : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    staggeredMid8 h (fun y ↦ u (y + a)) x₀ = staggeredMid8 h u (x₀ + a) := by
  simp only [staggeredMid8_apply, add_sub_right_comm, add_right_comm]

/-! #### Polynomial exactness and sharpness witnesses -/

/-- Monomial exactness of `staggeredMid4` at `x₀ = 0` for `k ≤ 4`. -/
theorem staggeredMid4_monomial_zero {k : ℕ} (hk : k ≤ 4) {h : ℝ} (hh : h ≠ 0) :
    staggeredMid4 h (fun t ↦ t ^ k) 0 = if k = 1 then 1 else 0 := by
  rw [staggeredMid4_apply]
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp only [ite_true, zero_sub, zero_add, pow_one]; field_simp; ring
  case succ.succ.succ.succ.succ => omega
  all_goals
    simp only [zero_sub, zero_add]
    split_ifs <;> [omega; (rw [div_eq_zero_iff]; left; ring)]

/-- Monomial exactness of `staggeredMid8` at `x₀ = 0` for `k ≤ 8`. -/
theorem staggeredMid8_monomial_zero {k : ℕ} (hk : k ≤ 8) {h : ℝ} (hh : h ≠ 0) :
    staggeredMid8 h (fun t ↦ t ^ k) 0 = if k = 1 then 1 else 0 := by
  rw [staggeredMid8_apply]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp
  · simp only [ite_true, zero_sub, zero_add, pow_one]; field_simp; ring
  case succ.succ.succ.succ.succ.succ.succ.succ.succ => omega
  all_goals
    simp only [zero_sub, zero_add]
    split_ifs <;> [omega; (rw [mul_eq_zero]; right; ring)]

private theorem poly_exact_of_monomial (D : (ℝ → ℝ) → ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hshift : ∀ a u x₀, D (fun y ↦ u (y + a)) x₀ = D u (x₀ + a))
    (hsum : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ → ℝ, ∀ x₀,
      D (fun y ↦ ∑ i ∈ s, f i y) x₀ = ∑ i ∈ s, D (f i) x₀)
    (hsmul : ∀ c u x₀, D (fun y ↦ c * u y) x₀ = c * D u x₀)
    (hmono : ∀ {k : ℕ}, k ≤ N → D (fun t ↦ t ^ k) 0 = if k = 1 then 1 else 0)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ N) (x₀ : ℝ) :
    D (fun t ↦ P.eval t) x₀ = P.derivative.eval x₀ := by
  let Q : ℝ[X] := P.comp (Polynomial.X + Polynomial.C x₀)
  have hQdeg : Q.natDegree ≤ N := by
    have hX : (Polynomial.X + Polynomial.C x₀).natDegree ≤ 1 := by simp
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  rw [show (fun t : ℝ ↦ P.eval t) = fun t ↦ Q.eval (t + -x₀) by
      ext t; simp [Q, Polynomial.eval_comp],
    hshift (-x₀) (fun t ↦ Q.eval t) x₀, add_neg_cancel,
    show (fun t : ℝ ↦ Q.eval t) = fun t ↦ ∑ k ∈ Finset.range (N + 1), Q.coeff k * t ^ k by
      ext t; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg)], hsum,
    Finset.sum_congr rfl (g := fun k ↦ if k = 1 then Q.coeff 1 else 0) (fun k hk ↦ by
      rw [hsmul, hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      split_ifs with hk1 <;> [subst hk1; skip] <;> ring),
    Finset.sum_ite_eq']
  simp only [Finset.mem_range, show 1 < N + 1 by omega, ↓reduceIte]
  rw [← show Q.derivative.eval 0 = Q.coeff 1 by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp]
  simp [Q, Polynomial.derivative_comp, Polynomial.eval_comp]

/-- `staggeredMid4` is exact on every real polynomial of degree `≤ 4`. -/
theorem staggeredMid4_polynomial_exact {P : ℝ[X]} (hdeg : P.natDegree ≤ 4)
    {h : ℝ} (hh : h ≠ 0) (x₀ : ℝ) :
    staggeredMid4 h (fun t ↦ P.eval t) x₀ = P.derivative.eval x₀ :=
  poly_exact_of_monomial (staggeredMid4 h) 4 (by omega) (staggeredMid4_shift h)
    (fun s f x₀ ↦ staggeredMid4_sum s h f x₀) (staggeredMid4_smul h)
    (fun hk ↦ staggeredMid4_monomial_zero hk hh) hdeg x₀

/-- `staggeredMid8` is exact on every real polynomial of degree `≤ 8`. -/
theorem staggeredMid8_polynomial_exact {P : ℝ[X]} (hdeg : P.natDegree ≤ 8)
    {h : ℝ} (hh : h ≠ 0) (x₀ : ℝ) :
    staggeredMid8 h (fun t ↦ P.eval t) x₀ = P.derivative.eval x₀ :=
  poly_exact_of_monomial (staggeredMid8 h) 8 (by omega) (staggeredMid8_shift h)
    (fun s f x₀ ↦ staggeredMid8_sum s h f x₀) (staggeredMid8_smul h)
    (fun hk ↦ staggeredMid8_monomial_zero hk hh) hdeg x₀

/-- Exact fifth-degree leading error of `staggeredMid4`: `-9 / 16 * h ^ 4`. -/
theorem staggeredMid4_pow_five {h : ℝ} (hh : h ≠ 0) :
    staggeredMid4 h (fun t ↦ t ^ 5) 0 = (-9 / 16 : ℝ) * h ^ 4 := by
  rw [staggeredMid4_apply]; simp only [zero_sub, zero_add]; field_simp; ring

/-- Sharpness witness: `staggeredMid4 1 (fun x ↦ x ^ 5) 0 = -9 / 16 ≠ 0`. -/
theorem staggeredMid4_pow_five_ne_deriv : staggeredMid4 1 (fun x ↦ x ^ 5) 0 = (-9 / 16 : ℝ) ∧
    staggeredMid4 1 (fun x ↦ x ^ 5) 0 ≠ deriv (fun x ↦ x ^ 5) 0 := by
  have h := staggeredMid4_pow_five (h := 1) one_ne_zero; rw [one_pow, mul_one] at h
  exact ⟨h, by rw [h]; simp⟩

/-- Exact ninth-degree leading error of `staggeredMid8`: `-11025 / 256 * h ^ 8`. -/
theorem staggeredMid8_pow_nine {h : ℝ} (hh : h ≠ 0) :
    staggeredMid8 h (fun t ↦ t ^ 9) 0 = (-11025 / 256 : ℝ) * h ^ 8 := by
  rw [staggeredMid8_apply]; simp only [zero_sub, zero_add]; field_simp; ring

/-- Sharpness witness: `staggeredMid8 1 (fun x ↦ x ^ 9) 0 = -11025 / 256 ≠ 0`. -/
theorem staggeredMid8_pow_nine_ne_deriv : staggeredMid8 1 (fun x ↦ x ^ 9) 0 = (-11025 / 256 : ℝ) ∧
    staggeredMid8 1 (fun x ↦ x ^ 9) 0 ≠ deriv (fun x ↦ x ^ 9) 0 := by
  have h := staggeredMid8_pow_nine (h := 1) one_ne_zero; rw [one_pow, mul_one] at h
  exact ⟨h, by rw [h]; simp⟩

/-! #### `O(h⁴)` and `O(h⁸)` Taylor truncation error bounds -/

private noncomputable def taylorPolyAt (u : ℝ → ℝ) (N : ℕ) (x₀ : ℝ) : ℝ[X] :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x₀) *
    (Polynomial.X - Polynomial.C x₀) ^ r

private theorem taylorPolyAt_natDegree_le (u : ℝ → ℝ) (N : ℕ) (x₀ : ℝ) :
    (taylorPolyAt u N x₀).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hx : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 := by simp
  exact (Polynomial.natDegree_C_mul_le _ _).trans <|
    Polynomial.natDegree_pow_le.trans (by nlinarith)

private theorem taylorPolyAt_derivative_eval {u : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (x₀ : ℝ) :
    (taylorPolyAt u N x₀).derivative.eval x₀ = deriv u x₀ := by
  rw [← Polynomial.coe_evalRingHom x₀]
  simp only [taylorPolyAt, Polynomial.derivative_C_mul, map_sum]
  rw [Finset.sum_congr rfl (g := fun r ↦ if r = 1 then deriv u x₀ else 0) fun r _ ↦ by
    rw [Polynomial.coe_evalRingHom]
    rcases r with _ | _ | r <;> simp [iteratedDeriv_one, Polynomial.derivative_pow],
    Finset.sum_ite_eq']
  simp only [Finset.mem_range, show 1 < N + 1 by omega, ↓reduceIte]

private theorem staggered_stencil_taylor_isBigO {N m : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (N + 1) u) (hN : 1 ≤ N) (x₀ scale : ℝ) (w α : Fin m → ℝ)
    (D : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (hD_sub : ∀ h f g, D h (fun t ↦ f t - g t) x₀ = D h f x₀ - D h g x₀)
    (hD_poly : ∀ {P : ℝ[X]}, P.natDegree ≤ N → ∀ {h}, h ≠ 0 →
      D h (fun t ↦ P.eval t) x₀ = P.derivative.eval x₀)
    (hD_form : ∀ {h}, h ≠ 0 → ∀ f : ℝ → ℝ,
      D h f x₀ = (scale * h⁻¹) * ∑ j : Fin m, w j * f (x₀ + α j * h)) :
    (fun h : ℝ ↦ D h u x₀ - deriv u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ N) := by
  set P := taylorPolyAt u N x₀
  have hPeval : ∀ z : ℝ, P.eval (x₀ + z) = ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x₀) * z ^ r := fun z ↦ by
    rw [← Polynomial.coe_evalRingHom]
    simp only [P, taylorPolyAt, map_sum, map_mul, map_pow, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
  have htay : ∀ c : ℝ, (fun h : ℝ ↦ u (x₀ + c * h) - P.eval (x₀ + c * h)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ (N + 1)) := fun c ↦ by
    have htay_O : (fun y ↦ u y - taylorWithinEval u N univ x₀ y) =O[𝓝 x₀]
        (fun y : ℝ ↦ (y - x₀) ^ (N + 1)) := by
      refine ((taylor_isLittleO_univ hu).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
        (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) u x₀))).congr_left fun _ ↦ ?_
      rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    have hpow : (fun h : ℝ ↦ (x₀ + c * h - x₀) ^ (N + 1)) =O[𝓝 0] (· ^ (N + 1)) := by
      simpa [add_sub_cancel_left, mul_pow] using
        (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (N + 1)) (𝓝 0)).const_mul_left (c ^ (N + 1))
    refine ((htay_O.comp_tendsto
      (by simpa using ((continuous_id.const_mul c).const_add x₀).tendsto 0)).trans
        hpow).congr_left fun h ↦ ?_
    rw [hPeval (c * h), Function.comp_apply, taylor_within_apply]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring
  have hsum : (fun h : ℝ ↦ ∑ j : Fin m,
      w j * (u (x₀ + α j * h) - P.eval (x₀ + α j * h))) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) :=
    (Asymptotics.IsBigO.sum fun j _ ↦ (htay (α j)).const_mul_left (w j)).congr_left
      fun h ↦ Finset.sum_apply h Finset.univ _
  refine (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).mul
      (hsum.mono nhdsWithin_le_nhds)).const_mul_left scale).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [← mul_assoc, ← hD_form hh (fun t ↦ u t - P.eval t), hD_sub,
      hD_poly (taylorPolyAt_natDegree_le u N x₀) hh, taylorPolyAt_derivative_eval hN x₀]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hh, one_mul]

/-- Fourth-order Taylor truncation error `staggeredMid4 h u x₀ - u'(x₀) = O(h⁴)` on `𝓝[≠] 0`. -/
theorem staggeredMid4_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x₀ : ℝ) :
    (fun h : ℝ ↦ staggeredMid4 h u x₀ - deriv u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) :=
  staggered_stencil_taylor_isBigO (N := 4) hu (by omega) x₀ (1 / 24)
    ![1, -27, 27, -1] ![-(3 / 2), -(1 / 2), 1 / 2, 3 / 2] staggeredMid4
    (fun h f g ↦ staggeredMid4_sub h f g x₀)
    (fun {_} hP {_} hh ↦ staggeredMid4_polynomial_exact hP hh x₀)
    (fun {_} _ f ↦ by
      simp [staggeredMid4_apply, Fin.sum_univ_four, neg_mul, sub_eq_add_neg]; ring)

/-- Eighth-order Taylor truncation error `staggeredMid8 h u x₀ - u'(x₀) = O(h⁸)` on `𝓝[≠] 0`. -/
theorem staggeredMid8_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 9 u) (x₀ : ℝ) :
    (fun h : ℝ ↦ staggeredMid8 h u x₀ - deriv u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) :=
  staggered_stencil_taylor_isBigO (N := 8) hu (by omega) x₀ (1225 / 1024)
    ![1, -1, -(1 / 15), 1 / 15, 1 / 125, -(1 / 125), -(1 / 1715), 1 / 1715]
    ![1 / 2, -(1 / 2), 3 / 2, -(3 / 2), 5 / 2, -(5 / 2), 7 / 2, -(7 / 2)] staggeredMid8
    (fun h f g ↦ staggeredMid8_sub h f g x₀)
    (fun {_} hP {_} hh ↦ staggeredMid8_polynomial_exact hP hh x₀)
    (fun {_} _ f ↦ by
      simp [staggeredMid8_apply, Fin.sum_univ_eight, neg_mul, sub_eq_add_neg]; ring)

end StaggeredFirstDerivatives

/-! ### 3. 4th- and 8th-Order Collocated Second-Derivative Stencils (2SD, Appendix A.4) -/

section CollocatedSecondDerivatives

/-- Fourth-order 5-point collocated second-derivative stencil (2SD), bridged directly to
`NumericalAnalysis.truncatedArsinhLaplacian1D 2`. -/
def centeredSecondDiff4 (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  NumericalAnalysis.truncatedArsinhLaplacian1D 2 dx u x
theorem centeredSecondDiff4_def (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredSecondDiff4 dx u x = NumericalAnalysis.truncatedArsinhLaplacian1D 2 dx u x := rfl

/-- Eighth-order 9-point collocated second-derivative stencil (2SD), bridged directly to
`NumericalAnalysis.truncatedArsinhLaplacian1D 4`. -/
def centeredSecondDiff8 (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  NumericalAnalysis.truncatedArsinhLaplacian1D 4 dx u x
theorem centeredSecondDiff8_def (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredSecondDiff8 dx u x = NumericalAnalysis.truncatedArsinhLaplacian1D 4 dx u x := rfl

/-- Explicit 5-point stencil expansion matching Appendix A.4 (`h₁₁` for 4th order). -/
theorem centeredSecondDiff4_eq_stencil (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredSecondDiff4 dx u x =
      (-u (x - 2 * dx) + 16 * u (x - dx) - 30 * u x + 16 * u (x + dx) - u (x + 2 * dx)) /
        (12 * dx ^ 2) := by
  rw [centeredSecondDiff4_def, NumericalAnalysis.truncatedArsinhLaplacian1D_def,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2),
    NumericalAnalysis.arsinhHalfSqCoeff_one, NumericalAnalysis.arsinhHalfSqCoeff_two,
    NumericalAnalysis.evenCenteredDiff_one, NumericalAnalysis.evenCenteredDiff_two]
  simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
  ring

/-- Explicit 9-point stencil expansion matching Appendix A.4 (`h₁₁` for 8th order). -/
theorem centeredSecondDiff8_eq_stencil (dx : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    centeredSecondDiff8 dx u x =
      (-(1 / 560 : ℝ) * (u (x - 4 * dx) + u (x + 4 * dx)) +
        (8 / 315 : ℝ) * (u (x - 3 * dx) + u (x + 3 * dx)) -
        (1 / 5 : ℝ) * (u (x - 2 * dx) + u (x + 2 * dx)) +
        (8 / 5 : ℝ) * (u (x - dx) + u (x + dx)) - (205 / 72 : ℝ) * u x) / dx ^ 2 := by
  rw [centeredSecondDiff8_def, NumericalAnalysis.truncatedArsinhLaplacian1D_def,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)), Finset.sum_pair (by decide : 3 ≠ 4),
    NumericalAnalysis.arsinhHalfSqCoeff_one, NumericalAnalysis.arsinhHalfSqCoeff_two,
    NumericalAnalysis.arsinhHalfSqCoeff_three, NumericalAnalysis.arsinhHalfSqCoeff_four,
    NumericalAnalysis.evenCenteredDiff_one, NumericalAnalysis.evenCenteredDiff_two,
    NumericalAnalysis.evenCenteredDiff_three, NumericalAnalysis.evenCenteredDiff_four]
  simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
  ring

/-- Fourth-order Taylor accuracy `O(h⁴)` for `centeredSecondDiff4`. -/
theorem centeredSecondDiff4_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h : ℝ ↦ centeredSecondDiff4 h u x - iteratedDeriv 2 u x) =O[𝓝[≠] 0] (· ^ 4) :=
  NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 2) (by omega) hu x

/-- Eighth-order Taylor accuracy `O(h⁸)` for `centeredSecondDiff8`. -/
theorem centeredSecondDiff8_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 10 u) (x : ℝ) :
    (fun h : ℝ ↦ centeredSecondDiff8 h u x - iteratedDeriv 2 u x) =O[𝓝[≠] 0] (· ^ 8) :=
  NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 4) (by omega) hu x

/-- Monomial exactness of `centeredSecondDiff4` for degree `d < 6`. -/
theorem centeredSecondDiff4_pow_exact {d : ℕ} (hd : d < 6) {h : ℝ} (hh : h ≠ 0) :
    centeredSecondDiff4 h (fun t : ℝ ↦ t ^ d) 0 = iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) 0 :=
  NumericalAnalysis.truncatedArsinhLaplacian1D_pow_eq_iteratedDeriv (p := 2) hd hh

/-- Monomial exactness of `centeredSecondDiff8` for degree `d < 10`. -/
theorem centeredSecondDiff8_pow_exact {d : ℕ} (hd : d < 10) {h : ℝ} (hh : h ≠ 0) :
    centeredSecondDiff8 h (fun t : ℝ ↦ t ^ d) 0 = iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) 0 :=
  NumericalAnalysis.truncatedArsinhLaplacian1D_pow_eq_iteratedDeriv (p := 4) hd hh

end CollocatedSecondDerivatives

/-! ### 4. Zero-Dirichlet Bounded-Domain Discrete 1D Acoustic Operator -/

section DiscreteFiniteDomainOperator

/-- Zero-Dirichlet extension of a grid vector `u : Fin N → ℝ` to all integers `ℤ`. -/
def zeroExtendGrid {N : ℕ} (u : Fin N → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < N then u ⟨i.toNat, by omega⟩ else 0
theorem zeroExtendGrid_def {N : ℕ} (u : Fin N → ℝ) (i : ℤ) :
    zeroExtendGrid u i = if h : 0 ≤ i ∧ i < N then u ⟨i.toNat, by omega⟩ else 0 := rfl

@[simp] theorem zeroExtendGrid_cast {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    zeroExtendGrid u (i : ℤ) = u i := by
  simp [zeroExtendGrid_def, Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt]

theorem zeroExtendGrid_of_lt_zero {N : ℕ} (u : Fin N → ℝ) {i : ℤ} (hi : i < 0) :
    zeroExtendGrid u i = 0 := by simp [zeroExtendGrid_def, show ¬(0 ≤ i ∧ i < N) by omega]

theorem zeroExtendGrid_of_le {N : ℕ} (u : Fin N → ℝ) {i : ℤ} (hi : (N : ℤ) ≤ i) :
    zeroExtendGrid u i = 0 := by simp [zeroExtendGrid_def, show ¬(0 ≤ i ∧ i < N) by omega]

private theorem sum_ite_cast_eq_zeroExtendGrid {N : ℕ} (u : Fin N → ℝ) (m : ℤ) :
    (∑ j : Fin N, if (j : ℤ) = m then u j else 0) = zeroExtendGrid u m := by
  by_cases hm : 0 ≤ m ∧ m < N
  · have hnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.1
    rw [Finset.sum_eq_single ⟨m.toNat, by omega⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
        (hj (Fin.ext (Int.ofNat.inj (by simpa [hnat] using h)))).elim)
      (fun h ↦ by simp at h)]
    simp [zeroExtendGrid_def, hm, hnat]
  · simp only [zeroExtendGrid_def, hm, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℤ) ≠ m by omega]

/-- `N × N` fourth-order staggered forward difference matrix with zero-Dirichlet boundaries. -/
def discreteStaggered4Mat (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℝ) else if (j : ℤ) = (i : ℤ) then (-27 : ℝ)
     else if (j : ℤ) = (i : ℤ) + 1 then (27 : ℝ) else if (j : ℤ) = (i : ℤ) + 2 then (-1 : ℝ)
     else 0) / (24 * dx)
theorem discreteStaggered4Mat_def (N : ℕ) (dx : ℝ) (i j : Fin N) :
    discreteStaggered4Mat N dx i j =
      (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℝ) else if (j : ℤ) = (i : ℤ) then (-27 : ℝ)
       else if (j : ℤ) = (i : ℤ) + 1 then (27 : ℝ) else if (j : ℤ) = (i : ℤ) + 2 then (-1 : ℝ)
       else 0) / (24 * dx) := rfl

/-- `N × N` adjoint fourth-order staggered difference matrix with zero-Dirichlet boundaries. -/
def discreteStaggered4AdjMat (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if (j : ℤ) = (i : ℤ) - 2 then (1 : ℝ) else if (j : ℤ) = (i : ℤ) - 1 then (-27 : ℝ)
     else if (j : ℤ) = (i : ℤ) then (27 : ℝ) else if (j : ℤ) = (i : ℤ) + 1 then (-1 : ℝ)
     else 0) / (24 * dx)
theorem discreteStaggered4AdjMat_def (N : ℕ) (dx : ℝ) (i j : Fin N) :
    discreteStaggered4AdjMat N dx i j =
      (if (j : ℤ) = (i : ℤ) - 2 then (1 : ℝ) else if (j : ℤ) = (i : ℤ) - 1 then (-27 : ℝ)
       else if (j : ℤ) = (i : ℤ) then (27 : ℝ) else if (j : ℤ) = (i : ℤ) + 1 then (-1 : ℝ)
       else 0) / (24 * dx) := rfl

/-- Exact skew-adjointness: `discreteStaggered4AdjMat = -(discreteStaggered4Mat)ᵀ`. -/
theorem discreteStaggered4AdjMat_eq_neg_transpose (N : ℕ) (dx : ℝ) :
    discreteStaggered4AdjMat N dx = -(discreteStaggered4Mat N dx)ᵀ := by
  ext i j; simp only [Matrix.neg_apply, Matrix.transpose_apply, discreteStaggered4AdjMat_def,
    discreteStaggered4Mat_def]; split_ifs <;> first | omega | ring

private theorem sum_four_stencil_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (m₁ m₂ m₃ m₄ : ℤ) (hm : m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₁ ≠ m₄ ∧ m₂ ≠ m₃ ∧ m₂ ≠ m₄ ∧ m₃ ≠ m₄)
    (dx : ℝ) (u : Fin N → ℝ) (i : Fin N)
    (hM : ∀ j : Fin N, M i j =
      (if (j : ℤ) = m₁ then (1 : ℝ) else if (j : ℤ) = m₂ then (-27 : ℝ)
       else if (j : ℤ) = m₃ then (27 : ℝ) else if (j : ℤ) = m₄ then (-1 : ℝ)
       else 0) / (24 * dx)) :
    (M.mulVec u) i = (zeroExtendGrid u m₁ - 27 * zeroExtendGrid u m₂ +
      27 * zeroExtendGrid u m₃ - zeroExtendGrid u m₄) / (24 * dx) := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin N, M i j * u j =
      ((if (j : ℤ) = m₁ then u j else 0) - 27 * (if (j : ℤ) = m₂ then u j else 0) +
        27 * (if (j : ℤ) = m₃ then u j else 0) - (if (j : ℤ) = m₄ then u j else 0)) /
        (24 * dx) := fun j ↦ by
    rw [hM j]
    by_cases h₁ : (j : ℤ) = m₁
    · simp only [h₁, hm.1, hm.2.1, hm.2.2.1, ↓reduceIte]; ring
    · by_cases h₂ : (j : ℤ) = m₂
      · simp only [h₂, hm.1.symm, hm.2.2.2.1, hm.2.2.2.2.1, ↓reduceIte]; ring
      · by_cases h₃ : (j : ℤ) = m₃
        · simp only [h₃, hm.2.1.symm, hm.2.2.2.1.symm, hm.2.2.2.2.2, ↓reduceIte]; ring
        · by_cases h₄ : (j : ℤ) = m₄
          · simp only [h₄, hm.2.2.1.symm, hm.2.2.2.2.1.symm, hm.2.2.2.2.2.symm, ↓reduceIte]; ring
          · simp [h₁, h₂, h₃, h₄]
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ite_cast_eq_zeroExtendGrid]

/-- Matrix-vector action of `discreteStaggered4Mat` equals `staggeredDiff4Grid`. -/
theorem discreteStaggered4Mat_mulVec (N : ℕ) (dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    ((discreteStaggered4Mat N dx).mulVec u) i = staggeredDiff4Grid dx (zeroExtendGrid u) i :=
  sum_four_stencil_mulVec (discreteStaggered4Mat N dx)
    ((i : ℤ) - 1) (i : ℤ) ((i : ℤ) + 1) ((i : ℤ) + 2) (by omega) dx u i
    (discreteStaggered4Mat_def N dx i)

/-- Matrix-vector action of `discreteStaggered4AdjMat` equals `staggeredDiff4AdjGrid`. -/
theorem discreteStaggered4AdjMat_mulVec (N : ℕ) (dx : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    ((discreteStaggered4AdjMat N dx).mulVec v) i =
      staggeredDiff4AdjGrid dx (zeroExtendGrid v) i :=
  sum_four_stencil_mulVec (discreteStaggered4AdjMat N dx)
    ((i : ℤ) - 2) ((i : ℤ) - 1) (i : ℤ) ((i : ℤ) + 1) (by omega) dx v i
    (discreteStaggered4AdjMat_def N dx i)

/-- Real `3N × 3N` fourth-order staggered-grid discrete operator matrix for the 1D 1SD acoustic
wave system with quadratic PML damping `pmlDamping1D` on `[a, a + N * dx]` and zero-Dirichlet
boundary conditions. -/
def discreteAcoustic1D1SD4Mat (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ) :
    Matrix (Fin N ⊕ Fin N ⊕ Fin N) (Fin N ⊕ Fin N ⊕ Fin N) ℝ :=
  let D := discreteStaggered4Mat N dx; let Dadj := discreteStaggered4AdjMat N dx
  let cSq := Matrix.diagonal fun i : Fin N ↦ (c (a + (i : ℝ) * dx)) ^ 2
  let bGrid := Matrix.diagonal fun i : Fin N ↦ pmlDamping1D a (a + N * dx) δ β₀ (a + i * dx)
  let bHalf := Matrix.diagonal fun i : Fin N ↦
    pmlDamping1D a (a + N * dx) δ β₀ (a + ((i : ℝ) + 1 / 2) * dx)
  Matrix.fromBlocks 0
    (Matrix.of fun i jk ↦ Sum.elim (fun j ↦ (cSq * Dadj) i j) (fun k ↦ (-cSq) i k) jk)
    (Matrix.of fun ij k ↦ Sum.elim (fun i ↦ D i k) (fun _ ↦ (0 : ℝ)) ij)
    (Matrix.fromBlocks (-bHalf) 0 (bGrid * Dadj) (-bGrid))

/-- Definitional block representation of `discreteAcoustic1D1SD4Mat`. -/
theorem discreteAcoustic1D1SD4Mat_def (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ) :
    discreteAcoustic1D1SD4Mat N a dx δ β₀ c =
      let D := discreteStaggered4Mat N dx; let Dadj := discreteStaggered4AdjMat N dx
      let cSq := Matrix.diagonal fun i : Fin N ↦ (c (a + (i : ℝ) * dx)) ^ 2
      let bGrid := Matrix.diagonal fun i : Fin N ↦ pmlDamping1D a (a + N * dx) δ β₀ (a + i * dx)
      let bHalf := Matrix.diagonal fun i : Fin N ↦
        pmlDamping1D a (a + N * dx) δ β₀ (a + ((i : ℝ) + 1 / 2) * dx)
      Matrix.fromBlocks 0
        (Matrix.of fun i jk ↦ Sum.elim (fun j ↦ (cSq * Dadj) i j) (fun k ↦ (-cSq) i k) jk)
        (Matrix.of fun ij k ↦ Sum.elim (fun i ↦ D i k) (fun _ ↦ (0 : ℝ)) ij)
        (Matrix.fromBlocks (-bHalf) 0 (bGrid * Dadj) (-bGrid)) := rfl

/-- Exact action of `discreteAcoustic1D1SD4Mat` on a state vector `(u, v, w)` matching the 1D 1SD
wave system with PML damping and zero-Dirichlet boundary conditions. -/
theorem discreteAcoustic1D1SD4Mat_mulVec (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ)
    (u v w : Fin N → ℝ) :
    (discreteAcoustic1D1SD4Mat N a dx δ β₀ c).mulVec (Sum.elim u (Sum.elim v w)) =
      Sum.elim (fun i : Fin N ↦ (c (a + (i : ℝ) * dx)) ^ 2 *
          (staggeredDiff4AdjGrid dx (zeroExtendGrid v) i - w i))
        (Sum.elim (fun i : Fin N ↦
            -pmlDamping1D a (a + N * dx) δ β₀ (a + ((i : ℝ) + 1 / 2) * dx) * v i +
              staggeredDiff4Grid dx (zeroExtendGrid u) i)
          (fun i : Fin N ↦ pmlDamping1D a (a + N * dx) δ β₀ (a + i * dx) *
            (-w i + staggeredDiff4AdjGrid dx (zeroExtendGrid v) i))) := by
  rw [discreteAcoustic1D1SD4Mat_def]; dsimp only; rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  set cSq := Matrix.diagonal fun i : Fin N ↦ (c (a + (i : ℝ) * dx)) ^ 2
  set bGrid := Matrix.diagonal fun i : Fin N ↦ pmlDamping1D a (a + N * dx) δ β₀ (a + i * dx)
  set bHalf := Matrix.diagonal fun i : Fin N ↦
    pmlDamping1D a (a + N * dx) δ β₀ (a + ((i : ℝ) + 1 / 2) * dx)
  ext (i | (i | i))
  · simp only [Sum.elim_inl, Matrix.zero_mulVec, zero_add]
    trans (cSq * discreteStaggered4AdjMat N dx).mulVec v i + (-cSq).mulVec w i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.neg_mulVec, Pi.neg_apply,
        Matrix.mulVec_diagonal, discreteStaggered4AdjMat_mulVec]; ring
  · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero]
    change (discreteStaggered4Mat N dx).mulVec u i + (-bHalf).mulVec v i = _
    rw [discreteStaggered4Mat_mulVec, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal]
    ring
  · simp only [Sum.elim_inr, Pi.add_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
    trans (bGrid * discreteStaggered4AdjMat N dx).mulVec v i + (-bGrid).mulVec w i
    · simp [Matrix.mulVec, dotProduct]
    · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, discreteStaggered4AdjMat_mulVec,
        Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_diagonal]; ring

/-- Imaginary part of every entry of `(discreteAcoustic1D1SD4Mat ...).map Complex.ofReal` is 0. -/
theorem discreteAcoustic1D1SD4Mat_map_ofReal_im (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ)
    (i j : Fin N ⊕ Fin N ⊕ Fin N) :
    (((discreteAcoustic1D1SD4Mat N a dx δ β₀ c).map Complex.ofReal) i j).im = 0 := by simp

/-- `(discreteAcoustic1D1SD4Mat ...).map Complex.ofReal` is invariant under conjugation. -/
theorem discreteAcoustic1D1SD4Mat_map_ofReal_conj (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ) :
    ((discreteAcoustic1D1SD4Mat N a dx δ β₀ c).map Complex.ofReal).map (starRingEnd ℂ) =
      (discreteAcoustic1D1SD4Mat N a dx δ β₀ c).map Complex.ofReal := by ext i j; simp

/-- Conjugation symmetry of the spectrum of the real discrete 1D 1SD acoustic operator. -/
theorem discreteAcoustic1D1SD4Mat_spectrum_conj_mem (N : ℕ) (a dx δ β₀ : ℝ) (c : ℝ → ℝ)
    {ζ : ℂ} (hζ : ζ ∈ spectrum ℂ ((discreteAcoustic1D1SD4Mat N a dx δ β₀ c).map Complex.ofReal)) :
    starRingEnd ℂ ζ ∈
      spectrum ℂ ((discreteAcoustic1D1SD4Mat N a dx δ β₀ c).map Complex.ofReal) := by
  rw [spectrum.mem_iff] at hζ ⊢; intro hunit; apply hζ
  convert hunit.map (starRingEnd ℂ).mapMatrix
  ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

end DiscreteFiniteDomainOperator

end Papers.arxiv_2211_00084
