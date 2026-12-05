module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v1,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_02990.FourierHarmonicSystem

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Polynomial Recasting for Duffing and Rayleigh--Plesset Periodic ODEs

Formalizes the polynomial ODE formulations and exact recasting equivalences for the benchmark
nonlinear dynamical systems in Sections 3.1–3.2 of
`ReconstructionHarmoicBalance.tex` (`arXiv:2203.02990`):

1. **Duffing oscillator (Section 3.1)**: we define the periodic second-order solution predicate
   `HarmonicBalance.IsDuffingPeriodicSol` for $\ddot{x} + c\dot{x} + kx + \alpha x^\phi =
   F\sin(\omega t)$, construct the two-dimensional polynomial vector field
   `HarmonicBalance.duffingPolyField` with total degree bound `≤ max 1 φ` (and `≤ φ` for `1 ≤ φ`),
   define the forced vector field `HarmonicBalance.duffingVectorField`, and prove the exact
   equivalence `HarmonicBalance.isNonautPeriodicODESol_duffing_iff` with
   `HarmonicBalance.IsNonautPeriodicODESol`.
2. **Rayleigh--Plesset cavitation bubble equation and degree-4 polynomial recasting
   (Section 3.2)**: we define `HarmonicBalance.IsRayleighPlessetPeriodicSol` for positive radius
   solutions $R(t) > 0$ of $R\ddot{R} = -\frac{3}{2}\dot{R}^2 - \frac{A\dot{R}}{R} -
   \frac{B}{R} + \frac{C}{R^3} + D - E\cos(\omega t)$ (and establish equivalence with the
   cleared-denominator form `HarmonicBalance.isRayleighPlessetPeriodicSol_iff_mul`), construct the
   three-dimensional degree-4 polynomial field `HarmonicBalance.recastRayleighPlessetPolyField`
   in state coordinates $(u_0, u_1, u_2) = (R, \dot{R}, R^{-1})$, define the forced vector field
   `HarmonicBalance.recastRayleighPlessetVectorField`, prove global conservation of the algebraic
   invariant $u_0(t) u_2(t) = 1$ and strict positivity $u_0(t) > 0$ via two-sided Grönwall
   estimates (`HarmonicBalance.recastRayleighPlesset_invariant`), and prove the exact recasting
   equivalence `HarmonicBalance.rayleighPlesset_iff_recastPolyODE` (along with the direct
   projection `HarmonicBalance.isRayleighPlessetPeriodicSol_of_recastPolyODE`; note that line
   365 of the source prints the inertial term with a single dot $R\dot{R}$ as a typographical
   omission for the standard second-order $R\ddot{R}$ matching the degree-4 recasting and
   velocity curves).

## Main declarations

* `HarmonicBalance.IsDuffingPeriodicSol`, `HarmonicBalance.isDuffingPeriodicSol_def`,
  `HarmonicBalance.isDuffingPeriodicSol_iff`.
* `HarmonicBalance.duffingPolyField`, `HarmonicBalance.duffingPolyField_def`,
  `HarmonicBalance.duffingPolyField_apply`, `HarmonicBalance.duffingPolyField_zero`,
  `HarmonicBalance.duffingPolyField_one`, `HarmonicBalance.totalDegree_duffingPolyField_zero`,
  `HarmonicBalance.totalDegree_duffingPolyField_one_le`,
  `HarmonicBalance.totalDegree_duffingPolyField_le`,
  `HarmonicBalance.totalDegree_duffingPolyField_le_of_one_le`.
* `HarmonicBalance.duffingVectorField`, `HarmonicBalance.duffingVectorField_def`,
  `HarmonicBalance.duffingVectorField_apply`, `HarmonicBalance.duffingVectorField_zero`,
  `HarmonicBalance.duffingVectorField_one`,
  `HarmonicBalance.isNonautPeriodicODESol_duffing_iff`.
* `HarmonicBalance.IsRayleighPlessetPeriodicSol`,
  `HarmonicBalance.isRayleighPlessetPeriodicSol_def`,
  `HarmonicBalance.isRayleighPlessetPeriodicSol_iff`,
  `HarmonicBalance.isRayleighPlessetPeriodicSol_iff_mul`.
* `HarmonicBalance.recastRayleighPlessetPolyField`,
  `HarmonicBalance.recastRayleighPlessetPolyField_def`,
  `HarmonicBalance.recastRayleighPlessetPolyField_apply`,
  `HarmonicBalance.recastRayleighPlessetPolyField_zero`,
  `HarmonicBalance.recastRayleighPlessetPolyField_one`,
  `HarmonicBalance.recastRayleighPlessetPolyField_two`,
  `HarmonicBalance.totalDegree_recastRayleighPlessetPolyField_zero`,
  `HarmonicBalance.totalDegree_recastRayleighPlessetPolyField_one_le`,
  `HarmonicBalance.totalDegree_recastRayleighPlessetPolyField_two_le`,
  `HarmonicBalance.totalDegree_recastRayleighPlessetPolyField_le`.
* `HarmonicBalance.recastRayleighPlessetVectorField`,
  `HarmonicBalance.recastRayleighPlessetVectorField_def`,
  `HarmonicBalance.recastRayleighPlessetVectorField_apply`,
  `HarmonicBalance.recastRayleighPlessetVectorField_zero`,
  `HarmonicBalance.recastRayleighPlessetVectorField_one`,
  `HarmonicBalance.recastRayleighPlessetVectorField_two`.
* `HarmonicBalance.recastRayleighPlesset_invariant`,
  `HarmonicBalance.isRayleighPlessetPeriodicSol_of_recastPolyODE`,
  `HarmonicBalance.rayleighPlesset_iff_recastPolyODE`.

## Source correspondence

In `arXiv:2203.02990v1`:
* Section 3.1: `IsDuffingPeriodicSol`, `duffingPolyField`, `duffingVectorField`,
  `isNonautPeriodicODESol_duffing_iff`.
* Section 3.2: `IsRayleighPlessetPeriodicSol`, `recastRayleighPlessetPolyField`,
  `recastRayleighPlessetVectorField`, `recastRayleighPlesset_invariant`,
  `rayleighPlesset_iff_recastPolyODE`.
-/

@[expose] public section

namespace Papers.arxiv_2203_02990.HarmonicBalance

private lemma periodic_deriv_of_periodic {f f' : ℝ → ℝ} {T : ℝ}
    (hf_per : Function.Periodic f T) (hf' : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    Function.Periodic f' T := fun t ↦ by
  have hshift : (fun s : ℝ ↦ f (s + T)) = f := funext hf_per
  have hderiv : HasDerivAt (fun s : ℝ ↦ f (s + T)) (f' (t + T)) t := by
    simpa only [Function.comp_def, one_smul] using
      HasDerivAt.scomp (𝕜 := ℝ) t (hf' (t + T)) ((hasDerivAt_id' t).add_const T)
  rw [hshift] at hderiv
  exact hderiv.unique (hf' t)

/-! ### 1. Duffing Oscillator (Section 3.1) -/

section Duffing

/-- Periodic solution predicate for the forced nonlinear Duffing oscillator
`x'' + c * x' + k * x + α * x ^ φ = F * sin (ω * t)` with period `2 * π / ω`. -/
def IsDuffingPeriodicSol (c k α F ω : ℝ) (φ : ℕ) (x : ℝ → ℝ) : Prop :=
  Function.Periodic x (2 * Real.pi / ω) ∧
    ∃ x' : ℝ → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧
      (∀ t, HasDerivAt x' (-c * x' t - k * x t - α * (x t) ^ φ + F * Real.sin (ω * t)) t)

/-- Defining equality for `HarmonicBalance.IsDuffingPeriodicSol`. -/
theorem isDuffingPeriodicSol_def (c k α F ω : ℝ) (φ : ℕ) (x : ℝ → ℝ) :
    IsDuffingPeriodicSol c k α F ω φ x =
      (Function.Periodic x (2 * Real.pi / ω) ∧
        ∃ x' : ℝ → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧
          (∀ t, HasDerivAt x'
            (-c * x' t - k * x t - α * (x t) ^ φ + F * Real.sin (ω * t)) t)) :=
  rfl

/-- Characterization of `HarmonicBalance.IsDuffingPeriodicSol`. -/
@[simp, grind =]
theorem isDuffingPeriodicSol_iff (c k α F ω : ℝ) (φ : ℕ) (x : ℝ → ℝ) :
    IsDuffingPeriodicSol c k α F ω φ x ↔
      Function.Periodic x (2 * Real.pi / ω) ∧
        ∃ x' : ℝ → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧
          (∀ t, HasDerivAt x'
            (-c * x' t - k * x t - α * (x t) ^ φ + F * Real.sin (ω * t)) t) :=
  Iff.rfl

/-- Autonomous polynomial part of the first-order Duffing system on state `(x, x')`. -/
noncomputable def duffingPolyField (c k α : ℝ) (φ : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun i ↦
    if i = 0 then MvPolynomial.X 1
    else
      -MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C k * MvPolynomial.X 0 -
        MvPolynomial.C α * (MvPolynomial.X 0) ^ φ

/-- Defining equality for `HarmonicBalance.duffingPolyField`. -/
theorem duffingPolyField_def (c k α : ℝ) (φ : ℕ) :
    duffingPolyField c k α φ = fun i ↦
      if i = 0 then MvPolynomial.X 1
      else
        -MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C k * MvPolynomial.X 0 -
          MvPolynomial.C α * (MvPolynomial.X 0) ^ φ :=
  rfl

/-- Pointwise evaluation formula for `HarmonicBalance.duffingPolyField`. -/
@[simp, grind =]
theorem duffingPolyField_apply (c k α : ℝ) (φ : ℕ) (i : Fin 2) :
    duffingPolyField c k α φ i =
      if i = 0 then MvPolynomial.X 1
      else
        -MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C k * MvPolynomial.X 0 -
          MvPolynomial.C α * (MvPolynomial.X 0) ^ φ :=
  rfl

/-- Zero-th component of `HarmonicBalance.duffingPolyField`. -/
theorem duffingPolyField_zero (c k α : ℝ) (φ : ℕ) :
    duffingPolyField c k α φ 0 = MvPolynomial.X 1 := by
  simp

/-- First component of `HarmonicBalance.duffingPolyField`. -/
theorem duffingPolyField_one (c k α : ℝ) (φ : ℕ) :
    duffingPolyField c k α φ 1 =
      -MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C k * MvPolynomial.X 0 -
        MvPolynomial.C α * (MvPolynomial.X 0) ^ φ := by
  simp

/-- The zero-th component of `HarmonicBalance.duffingPolyField` has total degree `1`. -/
theorem totalDegree_duffingPolyField_zero (c k α : ℝ) (φ : ℕ) :
    (duffingPolyField c k α φ 0).totalDegree = 1 := by
  rw [duffingPolyField_zero, MvPolynomial.totalDegree_X]

/-- The first component of `HarmonicBalance.duffingPolyField` has total degree at most
`max 1 φ`. -/
theorem totalDegree_duffingPolyField_one_le (c k α : ℝ) (φ : ℕ) :
    (duffingPolyField c k α φ 1).totalDegree ≤ max 1 φ := by
  rw [duffingPolyField_one]
  have h1 : (-MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [neg_mul, MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_rfl])
  have h2 : (MvPolynomial.C k * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_rfl])
  have h3 :
      (MvPolynomial.C α * (MvPolynomial.X 0) ^ φ : MvPolynomial (Fin 2) ℝ).totalDegree ≤ φ :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add, le_rfl])
  have h12 :
      (-MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C k * MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le_max h12 h3)

/-- Every component of `HarmonicBalance.duffingPolyField` has total degree at most `max 1 φ`. -/
theorem totalDegree_duffingPolyField_le (c k α : ℝ) (φ : ℕ) (i : Fin 2) :
    (duffingPolyField c k α φ i).totalDegree ≤ max 1 φ := by
  fin_cases i
  · change (duffingPolyField c k α φ 0).totalDegree ≤ max 1 φ
    rw [totalDegree_duffingPolyField_zero]
    exact le_max_left 1 φ
  · exact totalDegree_duffingPolyField_one_le c k α φ

/-- Whenever `1 ≤ φ`, every component of `HarmonicBalance.duffingPolyField` has total degree at
most `φ`. -/
theorem totalDegree_duffingPolyField_le_of_one_le (c k α : ℝ) {φ : ℕ} (hφ : 1 ≤ φ) (i : Fin 2) :
    (duffingPolyField c k α φ i).totalDegree ≤ φ :=
  (totalDegree_duffingPolyField_le c k α φ i).trans (max_le hφ le_rfl)

/-- Nonautonomous first-order vector field associated with the forced Duffing oscillator on
`Fin 2 → ℝ`. -/
noncomputable def duffingVectorField (c k α F ω : ℝ) (φ : ℕ) (t : ℝ) (u : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  fun i ↦
    MvPolynomial.eval u (duffingPolyField c k α φ i) +
      if i = 1 then F * Real.sin (ω * t) else 0

/-- Defining equality for `HarmonicBalance.duffingVectorField`. -/
theorem duffingVectorField_def (c k α F ω : ℝ) (φ : ℕ) (t : ℝ) (u : Fin 2 → ℝ) :
    duffingVectorField c k α F ω φ t u = fun i ↦
      MvPolynomial.eval u (duffingPolyField c k α φ i) +
        if i = 1 then F * Real.sin (ω * t) else 0 :=
  rfl

/-- Pointwise evaluation formula for `HarmonicBalance.duffingVectorField`. -/
@[simp, grind =]
theorem duffingVectorField_apply (c k α F ω : ℝ) (φ : ℕ) (t : ℝ) (u : Fin 2 → ℝ)
    (i : Fin 2) :
    duffingVectorField c k α F ω φ t u i =
      MvPolynomial.eval u (duffingPolyField c k α φ i) +
        if i = 1 then F * Real.sin (ω * t) else 0 :=
  rfl

/-- Zero-th component of `HarmonicBalance.duffingVectorField`. -/
theorem duffingVectorField_zero (c k α F ω : ℝ) (φ : ℕ) (t : ℝ) (u : Fin 2 → ℝ) :
    duffingVectorField c k α F ω φ t u 0 = u 1 := by
  simp

/-- First component of `HarmonicBalance.duffingVectorField`. -/
theorem duffingVectorField_one (c k α F ω : ℝ) (φ : ℕ) (t : ℝ) (u : Fin 2 → ℝ) :
    duffingVectorField c k α F ω φ t u 1 =
      -c * u 1 - k * u 0 - α * (u 0) ^ φ + F * Real.sin (ω * t) := by
  simp

/-- Equivalence between `HarmonicBalance.IsDuffingPeriodicSol` and global `(2π / ω)`-periodic
first-order ODE solutions of `HarmonicBalance.duffingVectorField`. -/
theorem isNonautPeriodicODESol_duffing_iff (c k α F ω : ℝ) (φ : ℕ) (x : ℝ → ℝ) :
    IsDuffingPeriodicSol c k α F ω φ x ↔
      ∃ u : ℝ → Fin 2 → ℝ, (∀ t, u t 0 = x t) ∧
        IsNonautPeriodicODESol (2 * Real.pi / ω) (duffingVectorField c k α F ω φ) u := by
  constructor
  · intro hx
    obtain ⟨hx_per, x', hx', hx''⟩ := (isDuffingPeriodicSol_iff c k α F ω φ x).mp hx
    have hx'_per : Function.Periodic x' (2 * Real.pi / ω) :=
      periodic_deriv_of_periodic hx_per hx'
    let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then x t else x' t
    refine ⟨u, fun t ↦ rfl, ?_⟩
    rw [isNonautPeriodicODESol_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · ext i
      fin_cases i
      · exact hx_per t
      · exact hx'_per t
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [u] using hx' t
      · simpa [u] using hx'' t
  · rintro ⟨u, hu0, hu_sol⟩
    obtain ⟨hu_per, hu_deriv⟩ := isNonautPeriodicODESol_iff.mp hu_sol
    rw [isDuffingPeriodicSol_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ u t 1, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← hu0 (t + 2 * Real.pi / ω), ← hu0 t, hu_per t]
    · have h0 := (hasDerivAt_pi.mp (hu_deriv t)) 0
      rw [duffingVectorField_zero] at h0
      simpa only [hu0] using h0
    · have h1 := (hasDerivAt_pi.mp (hu_deriv t)) 1
      rw [duffingVectorField_one, hu0 t] at h1
      exact h1

end Duffing

/-! ### 2. Rayleigh--Plesset Cavitation Bubble Equation and Recasting (Section 3.2) -/

section RayleighPlesset

/-- Periodic positive-radius solution predicate for the second-order Rayleigh--Plesset cavitation
bubble equation `R * R'' = -3 / 2 * (R') ^ 2 - A * R' / R - B / R + C / R ^ 3 + D - E * cos (ω * t)`
with period `2 * π / ω`. -/
def IsRayleighPlessetPeriodicSol (A B C D E ω : ℝ) (R : ℝ → ℝ) : Prop :=
  Function.Periodic R (2 * Real.pi / ω) ∧
    (∀ t, 0 < R t) ∧
    ∃ R' : ℝ → ℝ, (∀ t, HasDerivAt R (R' t) t) ∧
      (∀ t, HasDerivAt R'
        ((-3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
          E * Real.cos (ω * t)) / R t) t)

/-- Defining equality for `HarmonicBalance.IsRayleighPlessetPeriodicSol`. -/
theorem isRayleighPlessetPeriodicSol_def (A B C D E ω : ℝ) (R : ℝ → ℝ) :
    IsRayleighPlessetPeriodicSol A B C D E ω R =
      (Function.Periodic R (2 * Real.pi / ω) ∧
        (∀ t, 0 < R t) ∧
        ∃ R' : ℝ → ℝ, (∀ t, HasDerivAt R (R' t) t) ∧
          (∀ t, HasDerivAt R'
            ((-3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
              E * Real.cos (ω * t)) / R t) t)) :=
  rfl

/-- Characterization of `HarmonicBalance.IsRayleighPlessetPeriodicSol`. -/
@[simp, grind =]
theorem isRayleighPlessetPeriodicSol_iff (A B C D E ω : ℝ) (R : ℝ → ℝ) :
    IsRayleighPlessetPeriodicSol A B C D E ω R ↔
      Function.Periodic R (2 * Real.pi / ω) ∧
        (∀ t, 0 < R t) ∧
        ∃ R' : ℝ → ℝ, (∀ t, HasDerivAt R (R' t) t) ∧
          (∀ t, HasDerivAt R'
            ((-3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
              E * Real.cos (ω * t)) / R t) t) :=
  Iff.rfl

/-- Equivalence between `HarmonicBalance.IsRayleighPlessetPeriodicSol` and the cleared-inertial
form `R t * R'' t = -3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
E * cos (ω * t)`. -/
theorem isRayleighPlessetPeriodicSol_iff_mul (A B C D E ω : ℝ) (R : ℝ → ℝ) :
    IsRayleighPlessetPeriodicSol A B C D E ω R ↔
      Function.Periodic R (2 * Real.pi / ω) ∧
        (∀ t, 0 < R t) ∧
        ∃ R' R'' : ℝ → ℝ,
          (∀ t, HasDerivAt R (R' t) t) ∧
          (∀ t, HasDerivAt R' (R'' t) t) ∧
          (∀ t, R t * R'' t =
            -3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
              E * Real.cos (ω * t)) := by
  rw [isRayleighPlessetPeriodicSol_iff]
  constructor
  · rintro ⟨hper, hpos, R', hR', hR''⟩
    refine ⟨hper, hpos, R', fun t ↦
      (-3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
        E * Real.cos (ω * t)) / R t, hR', hR'', fun t ↦ ?_⟩
    exact mul_div_cancel₀ _ (hpos t).ne'
  · rintro ⟨hper, hpos, R', R'', hR', hR'', heq⟩
    refine ⟨hper, hpos, R', hR', fun t ↦ ?_⟩
    have hdiv : R'' t =
        (-3 / 2 * (R' t) ^ 2 - A * R' t / R t - B / R t + C / (R t) ^ 3 + D -
          E * Real.cos (ω * t)) / R t :=
      eq_div_of_mul_eq (hpos t).ne' (by rw [mul_comm, heq t])
    exact hdiv ▸ hR'' t

/-- Autonomous degree-4 polynomial part of the recast Rayleigh--Plesset system in coordinates
`(u₀, u₁, u₂) = (R, R', R⁻¹)`. -/
noncomputable def recastRayleighPlessetPolyField (A B C D : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun i ↦
    if i = 0 then MvPolynomial.X 1
    else if i = 1 then
      MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
        MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 +
        MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 +
        MvPolynomial.C D * MvPolynomial.X 2
    else -MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2

/-- Defining equality for `HarmonicBalance.recastRayleighPlessetPolyField`. -/
theorem recastRayleighPlessetPolyField_def (A B C D : ℝ) :
    recastRayleighPlessetPolyField A B C D = fun i ↦
      if i = 0 then MvPolynomial.X 1
      else if i = 1 then
        MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
          MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
          MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 +
          MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 +
          MvPolynomial.C D * MvPolynomial.X 2
      else -MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `HarmonicBalance.recastRayleighPlessetPolyField`. -/
@[simp, grind =]
theorem recastRayleighPlessetPolyField_apply (A B C D : ℝ) (i : Fin 3) :
    recastRayleighPlessetPolyField A B C D i =
      if i = 0 then MvPolynomial.X 1
      else if i = 1 then
        MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
          MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
          MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 +
          MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 +
          MvPolynomial.C D * MvPolynomial.X 2
      else -MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 :=
  rfl

/-- Zero-th component of `HarmonicBalance.recastRayleighPlessetPolyField`. -/
theorem recastRayleighPlessetPolyField_zero (A B C D : ℝ) :
    recastRayleighPlessetPolyField A B C D 0 = MvPolynomial.X 1 := by
  simp

/-- First component of `HarmonicBalance.recastRayleighPlessetPolyField`. -/
theorem recastRayleighPlessetPolyField_one (A B C D : ℝ) :
    recastRayleighPlessetPolyField A B C D 1 =
      MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
        MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 +
        MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 +
        MvPolynomial.C D * MvPolynomial.X 2 := by
  simp

/-- Second component of `HarmonicBalance.recastRayleighPlessetPolyField`. -/
theorem recastRayleighPlessetPolyField_two (A B C D : ℝ) :
    recastRayleighPlessetPolyField A B C D 2 =
      -MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 := by
  simp

/-- The zero-th component of `HarmonicBalance.recastRayleighPlessetPolyField` has total degree
`1`. -/
theorem totalDegree_recastRayleighPlessetPolyField_zero (A B C D : ℝ) :
    (recastRayleighPlessetPolyField A B C D 0).totalDegree = 1 := by
  rw [recastRayleighPlessetPolyField_zero, MvPolynomial.totalDegree_X]

/-- The first component of `HarmonicBalance.recastRayleighPlessetPolyField` has total degree at
most `4`. -/
theorem totalDegree_recastRayleighPlessetPolyField_one_le (A B C D : ℝ) :
    (recastRayleighPlessetPolyField A B C D 1).totalDegree ≤ 4 := by
  rw [recastRayleighPlessetPolyField_one]
  have ht1 :
      (MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
    have hmul₁ := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 : MvPolynomial (Fin 3) ℝ)
      (MvPolynomial.X 2)
    have hmul₂ := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (-3 / 2 : ℝ) : MvPolynomial (Fin 3) ℝ)
      ((MvPolynomial.X 1) ^ 2)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow,
      MvPolynomial.totalDegree_X, zero_add] at hmul₁ hmul₂
    omega
  have ht2 :
      (MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 :
        MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
    have hmul₁ := MvPolynomial.totalDegree_mul
      (MvPolynomial.C A * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ)
      ((MvPolynomial.X 2) ^ 2)
    have hmul₂ := MvPolynomial.totalDegree_mul
      (MvPolynomial.C A : MvPolynomial (Fin 3) ℝ)
      (MvPolynomial.X 1)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow,
      MvPolynomial.totalDegree_X, zero_add] at hmul₁ hmul₂
    omega
  have ht3 :
      (MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.C B : MvPolynomial (Fin 3) ℝ) ((MvPolynomial.X 2) ^ 2)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add] at hmul
    exact hmul
  have ht4 :
      (MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 := by
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.C C : MvPolynomial (Fin 3) ℝ) ((MvPolynomial.X 2) ^ 4)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add] at hmul
    exact hmul
  have ht5 :
      (MvPolynomial.C D * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.C D : MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] at hmul
    exact hmul
  have hs1 :
      (MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 :
        MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  have hs2 :
      (MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
        MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hs1 (by omega))
  have hs3 :
      (MvPolynomial.C (-3 / 2 : ℝ) * (MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 -
        MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 2) ^ 2 -
        MvPolynomial.C B * (MvPolynomial.X 2) ^ 2 +
        MvPolynomial.C C * (MvPolynomial.X 2) ^ 4 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hs2 ht4)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hs3 (by omega))

/-- The second component of `HarmonicBalance.recastRayleighPlessetPolyField` has total degree at
most `3`. -/
theorem totalDegree_recastRayleighPlessetPolyField_two_le (A B C D : ℝ) :
    (recastRayleighPlessetPolyField A B C D 2).totalDegree ≤ 3 := by
  rw [recastRayleighPlessetPolyField_two, neg_mul, MvPolynomial.totalDegree_neg]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow, le_rfl])

/-- Every component of `HarmonicBalance.recastRayleighPlessetPolyField` has total degree at most
`4`. -/
theorem totalDegree_recastRayleighPlessetPolyField_le (A B C D : ℝ) (i : Fin 3) :
    (recastRayleighPlessetPolyField A B C D i).totalDegree ≤ 4 := by
  fin_cases i
  · change (recastRayleighPlessetPolyField A B C D 0).totalDegree ≤ 4
    rw [totalDegree_recastRayleighPlessetPolyField_zero]
    decide
  · exact totalDegree_recastRayleighPlessetPolyField_one_le A B C D
  · change (recastRayleighPlessetPolyField A B C D 2).totalDegree ≤ 4
    exact (totalDegree_recastRayleighPlessetPolyField_two_le A B C D).trans (by decide)

/-- Nonautonomous first-order vector field of the recast degree-4 polynomial Rayleigh--Plesset
system on `Fin 3 → ℝ`. -/
noncomputable def recastRayleighPlessetVectorField (A B C D E ω : ℝ) (t : ℝ)
    (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦
    MvPolynomial.eval u (recastRayleighPlessetPolyField A B C D i) +
      if i = 1 then -E * Real.cos (ω * t) * u 2 else 0

/-- Defining equality for `HarmonicBalance.recastRayleighPlessetVectorField`. -/
theorem recastRayleighPlessetVectorField_def (A B C D E ω : ℝ) (t : ℝ) (u : Fin 3 → ℝ) :
    recastRayleighPlessetVectorField A B C D E ω t u = fun i ↦
      MvPolynomial.eval u (recastRayleighPlessetPolyField A B C D i) +
        if i = 1 then -E * Real.cos (ω * t) * u 2 else 0 :=
  rfl

/-- Pointwise evaluation formula for `HarmonicBalance.recastRayleighPlessetVectorField`. -/
@[simp, grind =]
theorem recastRayleighPlessetVectorField_apply (A B C D E ω : ℝ) (t : ℝ) (u : Fin 3 → ℝ)
    (i : Fin 3) :
    recastRayleighPlessetVectorField A B C D E ω t u i =
      MvPolynomial.eval u (recastRayleighPlessetPolyField A B C D i) +
        if i = 1 then -E * Real.cos (ω * t) * u 2 else 0 :=
  rfl

/-- Zero-th component of `HarmonicBalance.recastRayleighPlessetVectorField`. -/
theorem recastRayleighPlessetVectorField_zero (A B C D E ω : ℝ) (t : ℝ) (u : Fin 3 → ℝ) :
    recastRayleighPlessetVectorField A B C D E ω t u 0 = u 1 := by
  simp

/-- First component of `HarmonicBalance.recastRayleighPlessetVectorField`. -/
theorem recastRayleighPlessetVectorField_one (A B C D E ω : ℝ) (t : ℝ) (u : Fin 3 → ℝ) :
    recastRayleighPlessetVectorField A B C D E ω t u 1 =
      -3 / 2 * (u 1) ^ 2 * u 2 - A * u 1 * (u 2) ^ 2 - B * (u 2) ^ 2 +
        C * (u 2) ^ 4 + D * u 2 - E * Real.cos (ω * t) * u 2 := by
  simp only [recastRayleighPlessetVectorField_apply, recastRayleighPlessetPolyField_one,
    map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, ↓reduceIte]
  ring

/-- Second component of `HarmonicBalance.recastRayleighPlessetVectorField`. -/
theorem recastRayleighPlessetVectorField_two (A B C D E ω : ℝ) (t : ℝ) (u : Fin 3 → ℝ) :
    recastRayleighPlessetVectorField A B C D E ω t u 2 = -u 1 * (u 2) ^ 2 := by
  simp

private lemma zero_of_linear_ode_right {z a : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (ha : Continuous a) (hz : ∀ s, HasDerivAt z (a s * z s) s) (hz0 : z 0 = 0) :
    z b = 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ s ∈ Set.Icc 0 b, |a s| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn ha.abs.continuousOn).bddAbove
    exact ⟨K, fun s hs ↦ hK (Set.mem_image_of_mem (fun s ↦ |a s|) hs)⟩
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun s ↦ (hz s).continuousAt
  have hgr : ‖z b‖ ≤ gronwallBound 0 K 0 (b - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le
      (hz_cont.continuousOn : ContinuousOn z (Set.Icc 0 b))
      (fun s _ ↦ (hz s).hasDerivWithinAt)
      (by simp [hz0])
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩) (abs_nonneg _))
      b ⟨hb, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact norm_le_zero_iff.mp hgr

/-- **Invariant conservation and positivity for the recast Rayleigh--Plesset system**: any global
`T`-periodic solution `u` of `recastRayleighPlessetVectorField` satisfying `0 < u 0 0` and
`u 0 0 * u 0 2 = 1` at `t = 0` preserves `u t 0 * u t 2 = 1` and `0 < u t 0` for all `t : ℝ`. -/
theorem recastRayleighPlesset_invariant {A B C D E ω T : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hu : IsNonautPeriodicODESol T (recastRayleighPlessetVectorField A B C D E ω) u)
    (hu0_pos : 0 < u 0 0) (hu0_inv : u 0 0 * u 0 2 = 1) :
    (∀ t : ℝ, u t 0 * u t 2 = 1) ∧ (∀ t : ℝ, 0 < u t 0) := by
  have hu_deriv := (isNonautPeriodicODESol_iff.mp hu).2
  have hu_cont : Continuous u := hu.continuous
  have hu0_cont : Continuous (fun t : ℝ ↦ u t 0) := (continuous_apply 0).comp hu_cont
  have hu1_cont : Continuous (fun t : ℝ ↦ u t 1) := (continuous_apply 1).comp hu_cont
  have hu2_cont : Continuous (fun t : ℝ ↦ u t 2) := (continuous_apply 2).comp hu_cont
  let z : ℝ → ℝ := fun t ↦ u t 0 * u t 2 - 1
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (-(u t 1 * u t 2) * z t) t := fun t ↦ by
    have hpi := hasDerivAt_pi.mp (hu_deriv t)
    have h0 : HasDerivAt (fun s ↦ u s 0) (u t 1) t := by
      simpa [recastRayleighPlessetVectorField_zero] using hpi 0
    have h2 : HasDerivAt (fun s ↦ u s 2) (-u t 1 * (u t 2) ^ 2) t := by
      simpa [recastRayleighPlessetVectorField_two] using hpi 2
    exact ((h0.mul h2).sub_const 1).congr_deriv (by dsimp only [z]; ring)
  have hinv : ∀ t : ℝ, u t 0 * u t 2 = 1 := fun t ↦ by
    have hz0 : z 0 = 0 := by simp [z, hu0_inv]
    have hzt : z t = 0 := by
      rcases le_total 0 t with ht | ht
      · exact zero_of_linear_ode_right ht (hu1_cont.mul hu2_cont).neg hz_deriv hz0
      · have hz_neg_deriv : ∀ s : ℝ,
            HasDerivAt (fun r ↦ z (-r)) ((u (-s) 1 * u (-s) 2) * z (-s)) s := fun s ↦
          ((hz_deriv (-s)).comp s (hasDerivAt_id' s).neg).congr_deriv (by ring)
        have hneg := zero_of_linear_ode_right (neg_nonneg.mpr ht)
          ((hu1_cont.mul hu2_cont).comp continuous_neg) hz_neg_deriv (by simpa using hz0)
        simpa using hneg
    dsimp only [z] at hzt
    linarith
  have hpos : ∀ t : ℝ, 0 < u t 0 := fun t ↦ by
    by_contra! hle
    obtain ⟨c, hc⟩ : ∃ c : ℝ, u c 0 = 0 :=
      intermediate_value_univ t 0 hu0_cont ⟨hle, hu0_pos.le⟩
    have hmul := hinv c
    rw [hc, zero_mul] at hmul
    norm_num at hmul
  exact ⟨hinv, hpos⟩

/-- Any global `(2π / ω)`-periodic solution of `HarmonicBalance.recastRayleighPlessetVectorField`
satisfying `0 < u 0 0` and `u 0 0 * u 0 2 = 1` projects via `R t = u t 0` to a positive periodic
solution of `HarmonicBalance.IsRayleighPlessetPeriodicSol`. -/
theorem isRayleighPlessetPeriodicSol_of_recastPolyODE {A B C D E ω : ℝ}
    {u : ℝ → Fin 3 → ℝ}
    (hu : IsNonautPeriodicODESol (2 * Real.pi / ω)
      (recastRayleighPlessetVectorField A B C D E ω) u)
    (hu0_pos : 0 < u 0 0) (hu0_inv : u 0 0 * u 0 2 = 1) :
    IsRayleighPlessetPeriodicSol A B C D E ω (fun t ↦ u t 0) := by
  obtain ⟨hu_inv, hu_pos⟩ := recastRayleighPlesset_invariant hu hu0_pos hu0_inv
  obtain ⟨hu_per, hu_deriv⟩ := isNonautPeriodicODESol_iff.mp hu
  rw [isRayleighPlessetPeriodicSol_iff]
  refine ⟨fun t ↦ congrFun (hu_per t) 0, hu_pos, fun t ↦ u t 1, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h0 := (hasDerivAt_pi.mp (hu_deriv t)) 0
    simpa [recastRayleighPlessetVectorField_zero] using h0
  · have h1 := (hasDerivAt_pi.mp (hu_deriv t)) 1
    rw [recastRayleighPlessetVectorField_one] at h1
    have hu2 : u t 2 = (u t 0)⁻¹ := eq_inv_of_mul_eq_one_right (hu_inv t)
    refine h1.congr_deriv ?_
    rw [hu2]
    field_simp [(hu_pos t).ne']

/-- **Exact recasting equivalence for the Rayleigh--Plesset equation**: `R` is a positive
`(2π / ω)`-periodic solution of `HarmonicBalance.IsRayleighPlessetPeriodicSol` if and only if
it is the `0`-th coordinate of a `(2π / ω)`-periodic solution `u` of the degree-4 polynomial ODE
system `HarmonicBalance.recastRayleighPlessetVectorField` satisfying `0 < u 0 0` and
`u 0 0 * u 0 2 = 1`. -/
theorem rayleighPlesset_iff_recastPolyODE (A B C D E ω : ℝ) (R : ℝ → ℝ) :
    IsRayleighPlessetPeriodicSol A B C D E ω R ↔
      ∃ u : ℝ → Fin 3 → ℝ,
        (∀ t, u t 0 = R t) ∧
        0 < u 0 0 ∧
        u 0 0 * u 0 2 = 1 ∧
        IsNonautPeriodicODESol (2 * Real.pi / ω)
          (recastRayleighPlessetVectorField A B C D E ω) u := by
  constructor
  · intro hR
    obtain ⟨hR_per, hR_pos, R', hR', hR''⟩ :=
      (isRayleighPlessetPeriodicSol_iff A B C D E ω R).mp hR
    have hR'_per : Function.Periodic R' (2 * Real.pi / ω) :=
      periodic_deriv_of_periodic hR_per hR'
    let u : ℝ → Fin 3 → ℝ := fun t i ↦
      if i = 0 then R t else if i = 1 then R' t else (R t)⁻¹
    refine ⟨u, fun t ↦ rfl, hR_pos 0, mul_inv_cancel₀ (hR_pos 0).ne', ?_⟩
    rw [isNonautPeriodicODESol_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · ext i
      fin_cases i
      · exact hR_per t
      · exact hR'_per t
      · simp [u, hR_per t]
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [u] using hR' t
      · have h1 : HasDerivAt (fun s ↦ u s 1)
            (recastRayleighPlessetVectorField A B C D E ω t (u t) 1) t := by
          rw [recastRayleighPlessetVectorField_one]
          refine (hR'' t).congr_deriv ?_
          dsimp only [u]
          simp only [Fin.reduceEq, ↓reduceIte]
          field_simp [(hR_pos t).ne']
        simpa [u] using h1
      · have h2 : HasDerivAt (fun s ↦ (R s)⁻¹)
            (recastRayleighPlessetVectorField A B C D E ω t (u t) 2) t := by
          rw [recastRayleighPlessetVectorField_two]
          refine ((hR' t).inv (hR_pos t).ne').congr_deriv ?_
          dsimp only [u]
          simp only [Fin.reduceEq, ↓reduceIte]
          field_simp [(hR_pos t).ne']
        simpa [u] using h2
  · rintro ⟨u, hu0, hu0_pos, hu0_inv, hu_sol⟩
    have hsol := isRayleighPlessetPeriodicSol_of_recastPolyODE hu_sol hu0_pos hu0_inv
    have hfun : (fun t ↦ u t 0) = R := funext hu0
    rwa [hfun] at hsol

end RayleighPlesset

end Papers.arxiv_2203_02990.HarmonicBalance
