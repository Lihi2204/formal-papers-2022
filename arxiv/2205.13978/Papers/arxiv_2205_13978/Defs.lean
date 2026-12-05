module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco de Angelis, "Exact bounds on the
   amplitude and phase of the interval discrete Fourier transform in polynomial time",
   arXiv:2205.13978 (v1), https://arxiv.org/abs/2205.13978v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Extension
public import PaperLib.Geometry.Convex.PlanarMinkowski
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Core Definitions for the Interval Discrete Fourier Transform (`arXiv:2205.13978`)

This module defines the discrete Fourier transform kernel and matrix, real and complex interval
boxes, united extensions, interval extensions, dependence joint sets, Minkowski addition, and DFT
addend diagonals for Marco de Angelis, *"Exact bounds on the amplitude and phase of the interval
discrete Fourier transform in polynomial time"* (`arXiv:2205.13978`).
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2205_13978

/-! ### Section 1.1: Discrete Fourier transform and Fourier matrix -/

/-- The `(h, n)`-entry of the `N`-point discrete Fourier transform matrix,
`w_{hn} = exp (-i * 2π h n / N)`. -/
noncomputable def dftCoeff (N h n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ)))

/-- Definitional expansion of `dftCoeff`. -/
theorem dftCoeff_def (N h n : ℕ) :
    dftCoeff N h n = Complex.exp (-Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) :=
  rfl

@[simp]
theorem dftCoeff_zero_left (N n : ℕ) : dftCoeff N 0 n = 1 := by
  simp [dftCoeff]

@[simp]
theorem dftCoeff_zero_right (N h : ℕ) : dftCoeff N h 0 = 1 := by
  simp [dftCoeff]

/-- The `N × N` discrete Fourier transform matrix `W` with `(h, n)`-entry `dftCoeff N h n`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (h n : Fin N) ↦ dftCoeff N h n

/-- Definitional expansion of `dftMatrix`. -/
theorem dftMatrix_def (N : ℕ) :
    dftMatrix N = Matrix.of fun (h n : Fin N) ↦ dftCoeff N h n := rfl

@[simp]
theorem dftMatrix_apply (N : ℕ) (h n : Fin N) :
    dftMatrix N h n = dftCoeff N h n := rfl

/-- The `h`-th row vector `w_h = (w_{h0}, ..., w_{h(N-1)})` of the `N × N` DFT matrix. -/
noncomputable def dftRow (N : ℕ) (h : Fin N) : Fin N → ℂ :=
  fun (n : Fin N) ↦ dftCoeff N h n

/-- Definitional expansion of `dftRow`. -/
theorem dftRow_def (N : ℕ) (h : Fin N) :
    dftRow N h = fun (n : Fin N) ↦ dftCoeff N h n := rfl

@[simp]
theorem dftRow_apply (N : ℕ) (h n : Fin N) :
    dftRow N h n = dftCoeff N h n := rfl

/-- The `h`-th harmonic `f_h(x) = ∑_{n=0}^{N-1} x_n w_{hn}` of the discrete Fourier transform
of a real signal `x : Fin N → ℝ`. -/
noncomputable def dftReal {N : ℕ} (h : Fin N) (x : Fin N → ℝ) : ℂ :=
  ∑ n : Fin N, (x n : ℂ) * dftCoeff N h n

/-- Definitional expansion of `dftReal`. -/
theorem dftReal_def {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = ∑ n : Fin N, (x n : ℂ) * dftCoeff N h n := rfl

/-! ### Section 2: Intervals, united extensions, and rectangular complex intervals -/

/-- A compact real interval `[a, b]` with `a ≤ b`, modeled on `NonemptyInterval ℝ`. -/
abbrev RealInterval := NonemptyInterval ℝ

/-- An `n`-dimensional compact interval box `Fin n → RealInterval`. -/
abbrev IntervalBox (n : ℕ) := Fin n → RealInterval

/-- An interval-valued map `IntervalBox n → IntervalBox m` between interval boxes. -/
abbrev IntervalMap (n m : ℕ) := IntervalBox n → IntervalBox m

/-- Inclusion monotonicity for an interval map `F : IntervalMap n m`:
if `X' i ≤ X i` for all `i`, then `F X' j ≤ F X j` for all `j`. -/
def IsInclusionMonotonic {n m : ℕ} (F : IntervalMap n m) : Prop :=
  NonemptyInterval.IsInclusionMonotonic F

/-- Definitional characterization of `IsInclusionMonotonic`. -/
theorem isInclusionMonotonic_def {n m : ℕ} (F : IntervalMap n m) :
    IsInclusionMonotonic F ↔
      ∀ X' X : IntervalBox n, (∀ i, X' i ≤ X i) → (∀ j, F X' j ≤ F X j) :=
  Iff.rfl

/-- An interval map is rigorous if it is inclusion monotonic. -/
def IsRigorous {n m : ℕ} (F : IntervalMap n m) : Prop :=
  IsInclusionMonotonic F

/-- Definitional characterization of `IsRigorous`. -/
theorem isRigorous_def {n m : ℕ} (F : IntervalMap n m) :
    IsRigorous F ↔ IsInclusionMonotonic F := Iff.rfl

@[simp]
theorem isRigorous_iff {n m : ℕ} (F : IntervalMap n m) :
    IsRigorous F ↔ IsInclusionMonotonic F := Iff.rfl

/-- An interval map `F` is an outward rounding of an exact interval map `F_exact` if
`F_exact X j ≤ F X j` for every input box `X` and output coordinate `j`. -/
def IsOutwardRoundingOf {n m : ℕ} (F_exact F : IntervalMap n m) : Prop :=
  ∀ X : IntervalBox n, ∀ j : Fin m, F_exact X j ≤ F X j

/-- Definitional characterization of `IsOutwardRoundingOf`. -/
theorem isOutwardRoundingOf_def {n m : ℕ} (F_exact F : IntervalMap n m) :
    IsOutwardRoundingOf F_exact F ↔
      ∀ X : IntervalBox n, ∀ j : Fin m, F_exact X j ≤ F X j :=
  Iff.rfl

/-- An interval map `F` is verified relative to an exact map `F_exact` if `F` is rigorous
(inclusion monotonic) and outward-encloses `F_exact`. -/
def IsVerified {n m : ℕ} (F_exact F : IntervalMap n m) : Prop :=
  IsRigorous F ∧ IsOutwardRoundingOf F_exact F

/-- Definitional characterization of `IsVerified`. -/
theorem isVerified_def {n m : ℕ} (F_exact F : IntervalMap n m) :
    IsVerified F_exact F ↔ IsRigorous F ∧ IsOutwardRoundingOf F_exact F :=
  Iff.rfl

/-- The united extension `UnitedSet f A = ⋃_{X ⊆ A} f '' X` of a function `f : (Fin n → ℝ) → β`
on a subset `A ⊆ Fin n → ℝ`. -/
def UnitedSet {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β) (A : Set (Fin n → ℝ)) : Set β :=
  NonemptyInterval.unitedExtensionSet f A

/-- Definitional characterization of `UnitedSet`. -/
theorem unitedSet_def {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β) (A : Set (Fin n → ℝ)) :
    UnitedSet f A = NonemptyInterval.unitedExtensionSet f A := rfl

/-- The united box `range(Y)` enclosing a nonempty bounded subset `Y ⊆ Fin m → ℝ`,
defined coordinatewise via `NonemptyInterval.intervalRange`. -/
noncomputable def unitedBoxRange {m : ℕ} (Y : Set (Fin m → ℝ))
    (hne : Y.Nonempty) (hbdd : Bornology.IsBounded Y) : IntervalBox m :=
  fun j ↦ NonemptyInterval.intervalRange ((fun y : Fin m → ℝ ↦ y j) '' Y) (hne.image _)
    ((LipschitzWith.mk_one fun y z ↦ norm_le_pi_norm (y - z) j).isBounded_image hbdd)

/-- Definitional characterization of `unitedBoxRange`. -/
theorem unitedBoxRange_def {m : ℕ} (Y : Set (Fin m → ℝ))
    (hne : Y.Nonempty) (hbdd : Bornology.IsBounded Y) (j : Fin m) :
    unitedBoxRange Y hne hbdd j =
      NonemptyInterval.intervalRange ((fun y : Fin m → ℝ ↦ y j) '' Y) (hne.image _)
        ((LipschitzWith.mk_one fun y z ↦ norm_le_pi_norm (y - z) j).isBounded_image hbdd) :=
  rfl

/-- An interval extension `F : IntervalBox n → RealInterval` of `f : (Fin n → ℝ) → ℝ` is
optimal on `X` if `range(F_united(X)) = F(X)`. -/
def IsOptimalExtension {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (F : IntervalBox n → RealInterval) (X : IntervalBox n) : Prop :=
  ∃ (hne : (NonemptyInterval.unitedExtensionBox f X).Nonempty)
    (hbdd : Bornology.IsBounded (NonemptyInterval.unitedExtensionBox f X)),
    NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox f X) hne hbdd = F X

/-- Characterization of `IsOptimalExtension` given explicit nonemptiness and boundedness proofs. -/
theorem isOptimalExtension_iff {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (F : IntervalBox n → RealInterval) (X : IntervalBox n)
    (hne : (NonemptyInterval.unitedExtensionBox f X).Nonempty)
    (hbdd : Bornology.IsBounded (NonemptyInterval.unitedExtensionBox f X)) :
    IsOptimalExtension f F X ↔
      NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox f X) hne hbdd = F X :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hne, hbdd, h⟩⟩

/-- The four elementary binary arithmetic operations `{+, -, *, /}` on real numbers and
intervals. -/
inductive ArithOp : Type
  | add
  | sub
  | mul
  | div
  deriving DecidableEq

/-- Real evaluation of an elementary binary arithmetic operation `ArithOp`. -/
noncomputable def ArithOp.evalReal : ArithOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

@[simp]
theorem ArithOp.evalReal_add (x y : ℝ) : ArithOp.evalReal .add x y = x + y := rfl

@[simp]
theorem ArithOp.evalReal_sub (x y : ℝ) : ArithOp.evalReal .sub x y = x - y := rfl

@[simp]
theorem ArithOp.evalReal_mul (x y : ℝ) : ArithOp.evalReal .mul x y = x * y := rfl

@[simp]
theorem ArithOp.evalReal_div (x y : ℝ) : ArithOp.evalReal .div x y = x / y := rfl

/-- Syntactic interval expression builder corresponding to `ArithOp`. -/
def ArithOp.toExpr {n : ℕ} :
    ArithOp → NonemptyInterval.IntervalExpr n → NonemptyInterval.IntervalExpr n →
      NonemptyInterval.IntervalExpr n
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

@[simp]
theorem ArithOp.toExpr_add {n : ℕ} (e₁ e₂ : NonemptyInterval.IntervalExpr n) :
    ArithOp.toExpr .add e₁ e₂ = .add e₁ e₂ := rfl

@[simp]
theorem ArithOp.toExpr_sub {n : ℕ} (e₁ e₂ : NonemptyInterval.IntervalExpr n) :
    ArithOp.toExpr .sub e₁ e₂ = .sub e₁ e₂ := rfl

@[simp]
theorem ArithOp.toExpr_mul {n : ℕ} (e₁ e₂ : NonemptyInterval.IntervalExpr n) :
    ArithOp.toExpr .mul e₁ e₂ = .mul e₁ e₂ := rfl

@[simp]
theorem ArithOp.toExpr_div {n : ℕ} (e₁ e₂ : NonemptyInterval.IntervalExpr n) :
    ArithOp.toExpr .div e₁ e₂ = .div e₁ e₂ := rfl

@[simp]
theorem ArithOp.evalReal_toExpr {n : ℕ} (op : ArithOp)
    (e₁ e₂ : NonemptyInterval.IntervalExpr n) (x : Fin n → ℝ) :
    (op.toExpr e₁ e₂).evalReal x = op.evalReal (e₁.evalReal x) (e₂.evalReal x) := by
  cases op <;> rfl

/-- A rectangular complex interval `[u_lo, u_hi] + i [v_lo, v_hi]`, modeled on
`ComplexInterval`. -/
abbrev RectComplexInterval := ComplexInterval

/-- Scoped `AddCommMonoid` instance on `ComplexInterval` under componentwise Minkowski
addition. -/
scoped instance instAddCommMonoidComplexInterval : AddCommMonoid ComplexInterval where
  add_assoc I J K := by ext <;> simp [add_assoc]
  zero_add I := by ext <;> simp
  add_zero I := by ext <;> simp
  add_comm I J := by ext <;> simp [add_comm]
  nsmul := nsmulRec

/-- Multiplication of a real interval `x` by a fixed complex scalar `z : ℂ`, scaling both the
real and imaginary parts (`⟨z.re • x, z.im • x⟩`). -/
def complexSmulReal (x : RealInterval) (z : ℂ) : ComplexInterval :=
  ComplexInterval.smulReal x z

/-- Definitional characterization of `complexSmulReal`. -/
theorem complexSmulReal_def (x : RealInterval) (z : ℂ) :
    complexSmulReal x z = ComplexInterval.smulReal x z := rfl

@[simp]
theorem complexSmulReal_re (x : RealInterval) (z : ℂ) :
    (complexSmulReal x z).re = z.re • x := rfl

@[simp]
theorem complexSmulReal_im (x : RealInterval) (z : ℂ) :
    (complexSmulReal x z).im = z.im • x := rfl

/-! ### Sections 3 and 4: Interval DFT, dependence structures, and Minkowski sums -/

/-- The interval extension `F_h(X) = ∑_{n=0}^{N-1} X_n w_{hn}` of the discrete Fourier
transform at harmonic `h` over a real interval box `X`. -/
noncomputable def dftIntervalExt {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    RectComplexInterval :=
  ∑ n : Fin N, complexSmulReal (X n) (dftCoeff N h n)

/-- Definitional expansion of `dftIntervalExt`. -/
theorem dftIntervalExt_def {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftIntervalExt h X = ∑ n : Fin N, complexSmulReal (X n) (dftCoeff N h n) :=
  rfl

/-- The united set `Z_h = F_h(X)` of the discrete Fourier transform at harmonic `h` over an
interval box `X`. -/
noncomputable def dftUnitedSet {N : ℕ} (h : Fin N) (X : IntervalBox N) : Set ℂ :=
  UnitedSet (dftReal h) (NonemptyInterval.boxSet X)

/-- Definitional expansion of `dftUnitedSet`. -/
theorem dftUnitedSet_def {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X = UnitedSet (dftReal h) (NonemptyInterval.boxSet X) :=
  rfl

/-- The joint set `{(x, y) | x ∈ X ∧ y ∈ Y}` of two non-interactive real intervals. -/
def nonInteractiveJointSet (x y : RealInterval) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ x ∧ p.2 ∈ y }

/-- Definitional expansion of `nonInteractiveJointSet`. -/
theorem nonInteractiveJointSet_def (x y : RealInterval) :
    nonInteractiveJointSet x y = { p | p.1 ∈ x ∧ p.2 ∈ y } :=
  rfl

@[simp, grind =]
theorem mem_nonInteractiveJointSet_iff {x y : RealInterval} {p : ℝ × ℝ} :
    p ∈ nonInteractiveJointSet x y ↔ p.1 ∈ x ∧ p.2 ∈ y :=
  Iff.rfl

/-- Midpoint `(x.snd + x.fst) / 2` of a compact real interval `x`. -/
noncomputable def intervalMid (x : RealInterval) : ℝ :=
  (x.snd + x.fst) / 2

/-- Definitional expansion of `intervalMid`. -/
theorem intervalMid_def (x : RealInterval) :
    intervalMid x = (x.snd + x.fst) / 2 :=
  rfl

/-- Radius `(x.snd - x.fst) / 2` of a compact real interval `x`. -/
noncomputable def intervalRad (x : RealInterval) : ℝ :=
  (x.snd - x.fst) / 2

/-- Definitional expansion of `intervalRad`. -/
theorem intervalRad_def (x : RealInterval) :
    intervalRad x = (x.snd - x.fst) / 2 :=
  rfl

/-- The joint set `(x, y)_×` of two linearly dependent real intervals `x` and `y`. -/
def linearDepJointSet (x y : RealInterval) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
    ∃ τ ∈ Set.Icc (-1 : ℝ) 1,
      p = (intervalMid x + s₁ * τ * intervalRad x,
           intervalMid y + s₂ * τ * intervalRad y) }

/-- Definitional expansion of `linearDepJointSet`. -/
theorem linearDepJointSet_def (x y : RealInterval) :
    linearDepJointSet x y =
      { p : ℝ × ℝ | ∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ),
        ∃ τ ∈ Set.Icc (-1 : ℝ) 1,
          p = (intervalMid x + s₁ * τ * intervalRad x,
               intervalMid y + s₂ * τ * intervalRad y) } :=
  rfl

/-- The four diagonal vertices obtained from `(x, y)_×` at `τ ∈ {-1, 1}`. -/
noncomputable def intervalDiagonalVertices (x y : RealInterval) : Finset (ℝ × ℝ) := by
  classical
  exact {(x.fst, y.fst), (x.snd, y.snd), (x.snd, y.fst), (x.fst, y.snd)}

@[simp]
theorem coe_intervalDiagonalVertices (x y : RealInterval) :
    (intervalDiagonalVertices x y : Set (ℝ × ℝ)) =
      {(x.fst, y.fst), (x.snd, y.snd), (x.snd, y.fst), (x.fst, y.snd)} := by
  classical
  simp [intervalDiagonalVertices]

/-- The four orientations of a linearly dependent pair of real intervals:
perfect `(+)`, perfect `(-)`, opposite `(+)`, and opposite `(-)`. -/
inductive DiagonalOrientation : Type
  | posPerfect
  | negPerfect
  | posOpposite
  | negOpposite
  deriving DecidableEq

/-- The oriented linearly dependent joint set parameterized by `t ∈ [0, 1]`. -/
def orientedLinearDepSet (o : DiagonalOrientation) (x y : RealInterval) : Set (ℝ × ℝ) :=
  match o with
  | .posPerfect =>
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.fst + t * (x.snd - x.fst), y.fst + t * (y.snd - y.fst)) }
  | .negPerfect =>
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.snd - t * (x.snd - x.fst), y.snd - t * (y.snd - y.fst)) }
  | .posOpposite =>
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.snd - t * (x.snd - x.fst), y.fst + t * (y.snd - y.fst)) }
  | .negOpposite =>
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.fst + t * (x.snd - x.fst), y.snd - t * (y.snd - y.fst)) }

@[simp]
theorem orientedLinearDepSet_posPerfect (x y : RealInterval) :
    orientedLinearDepSet .posPerfect x y =
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.fst + t * (x.snd - x.fst), y.fst + t * (y.snd - y.fst)) } := rfl

@[simp]
theorem orientedLinearDepSet_negPerfect (x y : RealInterval) :
    orientedLinearDepSet .negPerfect x y =
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.snd - t * (x.snd - x.fst), y.snd - t * (y.snd - y.fst)) } := rfl

@[simp]
theorem orientedLinearDepSet_posOpposite (x y : RealInterval) :
    orientedLinearDepSet .posOpposite x y =
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.snd - t * (x.snd - x.fst), y.fst + t * (y.snd - y.fst)) } := rfl

@[simp]
theorem orientedLinearDepSet_negOpposite (x y : RealInterval) :
    orientedLinearDepSet .negOpposite x y =
      { p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = (x.fst + t * (x.snd - x.fst), y.snd - t * (y.snd - y.fst)) } := rfl

/-- The initial vertex (`t = 0`) of an oriented interval diagonal. -/
def orientedDiagonalFirstVertex (o : DiagonalOrientation) (x y : RealInterval) : ℝ × ℝ :=
  match o with
  | .posPerfect => (x.fst, y.fst)
  | .negPerfect => (x.snd, y.snd)
  | .posOpposite => (x.snd, y.fst)
  | .negOpposite => (x.fst, y.snd)

/-- The terminal vertex (`t = 1`) of an oriented interval diagonal. -/
def orientedDiagonalSecondVertex (o : DiagonalOrientation) (x y : RealInterval) : ℝ × ℝ :=
  match o with
  | .posPerfect => (x.snd, y.snd)
  | .negPerfect => (x.fst, y.fst)
  | .posOpposite => (x.fst, y.snd)
  | .negOpposite => (x.snd, y.fst)

@[simp]
theorem orientedDiagonalFirstVertex_posPerfect (x y : RealInterval) :
    orientedDiagonalFirstVertex .posPerfect x y = (x.fst, y.fst) := rfl

@[simp]
theorem orientedDiagonalFirstVertex_negPerfect (x y : RealInterval) :
    orientedDiagonalFirstVertex .negPerfect x y = (x.snd, y.snd) := rfl

@[simp]
theorem orientedDiagonalFirstVertex_posOpposite (x y : RealInterval) :
    orientedDiagonalFirstVertex .posOpposite x y = (x.snd, y.fst) := rfl

@[simp]
theorem orientedDiagonalFirstVertex_negOpposite (x y : RealInterval) :
    orientedDiagonalFirstVertex .negOpposite x y = (x.fst, y.snd) := rfl

@[simp]
theorem orientedDiagonalSecondVertex_posPerfect (x y : RealInterval) :
    orientedDiagonalSecondVertex .posPerfect x y = (x.snd, y.snd) := rfl

@[simp]
theorem orientedDiagonalSecondVertex_negPerfect (x y : RealInterval) :
    orientedDiagonalSecondVertex .negPerfect x y = (x.fst, y.fst) := rfl

@[simp]
theorem orientedDiagonalSecondVertex_posOpposite (x y : RealInterval) :
    orientedDiagonalSecondVertex .posOpposite x y = (x.fst, y.snd) := rfl

@[simp]
theorem orientedDiagonalSecondVertex_negOpposite (x y : RealInterval) :
    orientedDiagonalSecondVertex .negOpposite x y = (x.snd, y.fst) := rfl

/-- The joint set `_{uv}x = {(u * r, v * r) | r ∈ x}` of two strongly linearly dependent
intervals generated by `x` with multipliers `u, v : ℝ`. -/
def strongLinearDepSet (u v : ℝ) (x : RealInterval) : Set (ℝ × ℝ) :=
  { p | ∃ r ∈ x, p = (u * r, v * r) }

/-- Definitional expansion of `strongLinearDepSet`. -/
theorem strongLinearDepSet_def (u v : ℝ) (x : RealInterval) :
    strongLinearDepSet u v x = { p | ∃ r ∈ x, p = (u * r, v * r) } :=
  rfl

@[simp, grind =]
theorem mem_strongLinearDepSet_iff {u v : ℝ} {x : RealInterval} {p : ℝ × ℝ} :
    p ∈ strongLinearDepSet u v x ↔ ∃ r ∈ x, p = (u * r, v * r) :=
  Iff.rfl

/-- Two real intervals `x₁` and `x₂` are strongly linearly dependent if there exist `u, v : ℝ`
and a generator interval `x` such that `u • x = x₁` and `v • x = x₂`. -/
def IsStronglyLinearlyDependent (x₁ x₂ : RealInterval) : Prop :=
  ∃ (u v : ℝ) (x : RealInterval), u • x = x₁ ∧ v • x = x₂

/-- Definitional expansion of `IsStronglyLinearlyDependent`. -/
theorem isStronglyLinearlyDependent_def (x₁ x₂ : RealInterval) :
    IsStronglyLinearlyDependent x₁ x₂ ↔
      ∃ (u v : ℝ) (x : RealInterval), u • x = x₁ ∧ v • x = x₂ :=
  Iff.rfl

/-- Minkowski addition `A ⊕ B = {a + b | a ∈ A, b ∈ B}` of two sets in an additive commutative
monoid. -/
def minkowskiAdd {E : Type*} [AddCommMonoid E] (A B : Set E) : Set E :=
  A + B

/-- Definitional expansion of `minkowskiAdd`. -/
theorem minkowskiAdd_def {E : Type*} [AddCommMonoid E] (A B : Set E) :
    minkowskiAdd A B = A + B :=
  rfl

@[simp]
theorem minkowskiAdd_eq_add {E : Type*} [AddCommMonoid E] (A B : Set E) :
    minkowskiAdd A B = A + B :=
  rfl

/-- The `n`-th complex interval diagonal `_{uv}x_{hn} = { r * w_{hn} | r ∈ X n }` in `ℂ`. -/
def dftAddendDiagonal {N : ℕ} (h : Fin N) (X : IntervalBox N) (n : Fin N) : Set ℂ :=
  { (r : ℂ) * dftCoeff N h n | r ∈ X n }

/-- Definitional expansion of `dftAddendDiagonal`. -/
theorem dftAddendDiagonal_def {N : ℕ} (h : Fin N) (X : IntervalBox N) (n : Fin N) :
    dftAddendDiagonal h X n = { (r : ℂ) * dftCoeff N h n | r ∈ X n } :=
  rfl

@[simp, grind =]
theorem mem_dftAddendDiagonal_iff {N : ℕ} {h : Fin N} {X : IntervalBox N} {n : Fin N} {z : ℂ} :
    z ∈ dftAddendDiagonal h X n ↔ ∃ r ∈ X n, (r : ℂ) * dftCoeff N h n = z :=
  Iff.rfl

end Papers.arxiv_2205_13978
