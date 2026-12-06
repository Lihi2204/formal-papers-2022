module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions for Stability of First-Order Complex Differential-Difference Equations

Core definitions, API lemmas, and non-vacuity witnesses for Kapica and Zawiski,
*Conditions for asymptotic stability of first order scalar differential-difference equation with
complex coefficients*, `arXiv:2204.08729` (2022-10-24).

## Main declarations

* Half-planes (`cPlus`, `cMinus`, `piPlus`, `piMinus`) and characteristic functions (`charFun`,
  `isCharRoot`, `characteristicMatrix`, `characteristicDet`).
* Nonlinear retarded differential-difference equation equilibrium stability (`IsEquilibrium`,
  `IsDDESolution`, `IsExponentiallyStable`, `IsLyapunovStable`, `IsUnstable`), formalizing
  Definition 1, with concrete decay and instability witnesses.
* Auxiliary real functions `lFun`, `rFun`, and sublevel set `sublevelSet` from Section 2.
* Stability-region radii `sPiNeg`, `etaPiNormNeg`, `sPiPos`, `etaPiNormPos`, casewise regions
  `lambdaNeg`, `lambdaZero`, `lambdaPos`, and unified stability region `stabilityRegion`.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - Eq. (2) (L124): `charFun`, `isCharRoot`.
  - Definition 1 (L135-137): `IsEquilibrium`, `IsDDESolution`,
    `IsExponentiallyStable`, `IsLyapunovStable`, `IsUnstable`.
  - Eq. (5) (L145): `characteristicMatrix`,
    `characteristicDet`.
  - Eq. (8) (L192), L198: `lFun`, `rFun`, `sublevelSet`.
  - L231-234: `cPlus`, `cMinus`, `piPlus`, `piMinus`.
  - Eqs. (9)–(11) (L247-271): `argFunNeg`,
    `etaPiNormNeg`, `etaPiNormPos`, `lambdaNeg`, `lambdaZero`, `lambdaPos`, `stabilityRegion`.

At the positive critical parameter `a = 1 / τ`, the auxiliary equation in
Eq. (11) has no solution `η_π` with `‖η_π‖ > a`; here `etaPiNormPos` sets
the boundary radius to `a` when `a ≥ 1 / τ` and `stabilityRegion τ a` evaluates to `∅`. See
`README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2204_08729

/-! ### 1. Complex Half-Planes and Characteristic Functions -/

section HalfPlanes

/-- The open right half-plane $\mathbb{C}_+ = \{s \in \mathbb{C} \mid \mathrm{Re} s > 0\}$.
-/
@[nolint defsWithUnderscore]
def cPlus : Set ℂ := {s : ℂ | 0 < s.re}

/-- The open left half-plane $\mathbb{C}_- = \{s \in \mathbb{C} \mid \mathrm{Re} s < 0\}$.
-/
@[nolint defsWithUnderscore]
def cMinus : Set ℂ := {s : ℂ | s.re < 0}

/-- The open upper half-plane $\Pi_+ = \{s \in \mathbb{C} \mid \mathrm{Im} s > 0\}$. -/
@[nolint defsWithUnderscore]
def piPlus : Set ℂ := {s : ℂ | 0 < s.im}

/-- The open lower half-plane $\Pi_- = \{s \in \mathbb{C} \mid \mathrm{Im} s < 0\}$. -/
@[nolint defsWithUnderscore]
def piMinus : Set ℂ := {s : ℂ | s.im < 0}

/-- Definitional unfolding of `cPlus`. -/
theorem cPlus_def : cPlus = {s : ℂ | 0 < s.re} := by unfold cPlus; rfl

/-- Definitional unfolding of `cMinus`. -/
theorem cMinus_def : cMinus = {s : ℂ | s.re < 0} := by unfold cMinus; rfl

/-- Definitional unfolding of `piPlus`. -/
theorem piPlus_def : piPlus = {s : ℂ | 0 < s.im} := by unfold piPlus; rfl

/-- Definitional unfolding of `piMinus`. -/
theorem piMinus_def : piMinus = {s : ℂ | s.im < 0} := by unfold piMinus; rfl

/-- Membership characterization for `cPlus`. -/
@[simp, grind =]
theorem mem_cPlus_iff (s : ℂ) : s ∈ cPlus ↔ 0 < s.re := by unfold cPlus; rfl

/-- Membership characterization for `cMinus`. -/
@[simp, grind =]
theorem mem_cMinus_iff (s : ℂ) : s ∈ cMinus ↔ s.re < 0 := by unfold cMinus; rfl

/-- Membership characterization for `piPlus`. -/
@[simp, grind =]
theorem mem_piPlus_iff (s : ℂ) : s ∈ piPlus ↔ 0 < s.im := by unfold piPlus; rfl

/-- Membership characterization for `piMinus`. -/
@[simp, grind =]
theorem mem_piMinus_iff (s : ℂ) : s ∈ piMinus ↔ s.im < 0 := by unfold piMinus; rfl

/-- Membership in the closed left half-plane $\mathbb{C} \setminus \mathbb{C}_+$. -/
theorem mem_compl_cPlus_iff (s : ℂ) : s ∈ cPlusᶜ ↔ s.re ≤ 0 := by
  rw [mem_compl_iff, mem_cPlus_iff, not_lt]

end HalfPlanes

section CharacteristicEquations

/-- Characteristic exponential function $s - \lambda - \gamma e^{-s\tau}$ associated with
$x'(t) = \lambda x(t) + \gamma x(t - \tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def charFun (lam gam : ℂ) (τ : ℝ) (s : ℂ) : ℂ :=
  s - lam - gam * Complex.exp (-s * (τ : ℂ))

/-- Definitional unfolding of `charFun`. -/
theorem charFun_def (lam gam : ℂ) (τ : ℝ) :
    charFun lam gam τ = fun s ↦ s - lam - gam * Complex.exp (-s * (τ : ℂ)) := by
  unfold charFun; rfl

/-- Pointwise evaluation of `charFun`. -/
@[simp, grind =]
theorem charFun_apply (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    charFun lam gam τ s = s - lam - gam * Complex.exp (-s * (τ : ℂ)) := by
  unfold charFun; rfl

/-- Root predicate for `charFun lam gam τ s = 0`. -/
@[nolint defsWithUnderscore]
def isCharRoot (lam gam : ℂ) (τ : ℝ) (s : ℂ) : Prop :=
  charFun lam gam τ s = 0

/-- Definitional unfolding of `isCharRoot`. -/
theorem isCharRoot_def (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    isCharRoot lam gam τ s = (charFun lam gam τ s = 0) := by
  unfold isCharRoot; rfl

/-- Logical unfolding of `isCharRoot`. -/
@[simp, grind =]
theorem isCharRoot_iff (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    isCharRoot lam gam τ s ↔ charFun lam gam τ s = 0 := by
  unfold isCharRoot; rfl

/-- Conjugation symmetry of the scalar characteristic function. -/
theorem charFun_conj (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    starRingEnd ℂ (charFun lam gam τ s) =
      charFun (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ (starRingEnd ℂ s) := by
  rw [charFun_apply, charFun_apply, map_sub, map_sub, map_mul, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_ofReal]

/-- Root conjugation symmetry of `isCharRoot`. -/
theorem isCharRoot_conj_iff (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    isCharRoot (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ (starRingEnd ℂ s) ↔
      isCharRoot lam gam τ s := by
  rw [isCharRoot_iff, isCharRoot_iff, ← charFun_conj, map_eq_zero]

/-- Characteristic matrix $sI - A - B e^{-s\tau}$ for the linearized system
$x'(t) = A x(t) + B x(t - \tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def characteristicMatrix {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (s : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  s • (1 : Matrix (Fin n) (Fin n) ℂ) - A - Complex.exp (-s * (τ : ℂ)) • B

/-- Definitional unfolding of `characteristicMatrix`. -/
theorem characteristicMatrix_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) :
    characteristicMatrix A B τ =
      fun s ↦ s • (1 : Matrix (Fin n) (Fin n) ℂ) - A - Complex.exp (-s * (τ : ℂ)) • B := by
  unfold characteristicMatrix; rfl

/-- Pointwise evaluation of `characteristicMatrix`. -/
@[simp, grind =]
theorem characteristicMatrix_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (s : ℂ) :
    characteristicMatrix A B τ s =
      s • (1 : Matrix (Fin n) (Fin n) ℂ) - A - Complex.exp (-s * (τ : ℂ)) • B := by
  unfold characteristicMatrix; rfl

/-- Characteristic determinant $\det[sI - A - B e^{-s\tau}]$. -/
@[nolint defsWithUnderscore]
noncomputable def characteristicDet {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (s : ℂ) : ℂ :=
  (characteristicMatrix A B τ s).det

/-- Definitional unfolding of `characteristicDet`. -/
theorem characteristicDet_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) :
    characteristicDet A B τ = fun s ↦ (characteristicMatrix A B τ s).det := by
  unfold characteristicDet; rfl

/-- Pointwise evaluation of `characteristicDet`. -/
@[simp, grind =]
theorem characteristicDet_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (s : ℂ) :
    characteristicDet A B τ s = (characteristicMatrix A B τ s).det := by
  unfold characteristicDet; rfl

end CharacteristicEquations

/-! ### 2. Retarded DDE Solutions and Equilibrium Stability -/

section DDEStability

/-- Constant equilibrium condition $f(x_0, x_0) = 0$ for $x'(t) = f(x(t), x(t - \tau))$. -/
@[nolint defsWithUnderscore]
def IsEquilibrium {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  f x₀ x₀ = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium f x₀ = (f x₀ x₀ = 0) := by
  unfold IsEquilibrium; rfl

/-- Logical unfolding of `IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium f x₀ ↔ f x₀ x₀ = 0 := by
  unfold IsEquilibrium; rfl

/-- Solution of the autonomous retarded differential-difference equation
$x'(t) = f(x(t), x(t - \tau))$ on $[0, \infty)$ with continuous history on $[-\tau, \infty)$. -/
@[nolint defsWithUnderscore]
def IsDDESolution {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Ici (-τ)) ∧
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) (x (t - τ))) (Ici 0) t

/-- Definitional unfolding of `IsDDESolution`. -/
theorem isDDESolution_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDDESolution f τ x = (ContinuousOn x (Ici (-τ)) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) (x (t - τ))) (Ici 0) t) := by
  unfold IsDDESolution; rfl

/-- Logical unfolding of `IsDDESolution`. -/
@[simp, grind =]
theorem isDDESolution_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDDESolution f τ x ↔ ContinuousOn x (Ici (-τ)) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (f (x t) (x (t - τ))) (Ici 0) t := by
  unfold IsDDESolution; rfl

/-- Finite-horizon solution of $x'(t) = f(x(t), x(t - \tau))$ on $[0, T]$ with continuous history
on $[-\tau, T]$. -/
@[nolint defsWithUnderscore]
def IsDDESolutionOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc (-τ) T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t) (x (t - τ))) (Icc 0 T) t

/-- Definitional unfolding of `IsDDESolutionOn`. -/
theorem isDDESolutionOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDDESolutionOn f τ T x = (ContinuousOn x (Icc (-τ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t) (x (t - τ))) (Icc 0 T) t) := by
  unfold IsDDESolutionOn; rfl

/-- Logical unfolding of `IsDDESolutionOn`. -/
@[simp, grind =]
theorem isDDESolutionOn_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDDESolutionOn f τ T x ↔ ContinuousOn x (Icc (-τ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t) (x (t - τ))) (Icc 0 T) t := by
  unfold IsDDESolutionOn; rfl

/-- Any global DDE solution restricts to a finite-horizon solution on $[-\tau, T]$. -/
theorem IsDDESolution.isDDESolutionOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsDDESolution f τ x) (T : ℝ) :
    IsDDESolutionOn f τ T x := by
  rw [isDDESolutionOn_iff]
  rw [isDDESolution_iff] at hx
  refine ⟨hx.1.mono (fun _ ht ↦ ht.1), fun t ht ↦ (hx.2 t ht.1).mono (fun _ hu ↦ hu.1)⟩

/-- Exponential stability of an equilibrium $x^*(t) \equiv x_0 \in \mathbb{R}^n$
(Definition 1). -/
@[nolint defsWithUnderscore]
def IsExponentiallyStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ M > (0 : ℝ), ∃ ω > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsDDESolution f τ x →
      (∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ) →
      ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ M * Real.exp (-ω * t)

/-- Definitional unfolding of `IsExponentiallyStable`. -/
theorem isExponentiallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsExponentiallyStable f τ x₀ =
      (∃ M > (0 : ℝ), ∃ ω > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsDDESolution f τ x →
          (∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ) →
          ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ M * Real.exp (-ω * t)) := by
  unfold IsExponentiallyStable; rfl

/-- Logical unfolding of `IsExponentiallyStable`. -/
@[simp, grind =]
theorem isExponentiallyStable_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsExponentiallyStable f τ x₀ ↔
      ∃ M > (0 : ℝ), ∃ ω > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsDDESolution f τ x →
          (∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ) →
          ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ M * Real.exp (-ω * t) := by
  unfold IsExponentiallyStable; rfl

/-- Lyapunov stability of an equilibrium $x^*(t) \equiv x_0 \in \mathbb{R}^n$ over finite-horizon
forward solutions (capturing both unbounded growth and finite-time escape). -/
@[nolint defsWithUnderscore]
def IsLyapunovStable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsDDESolutionOn f τ T x →
      (∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ) → ∀ t ∈ Icc (0 : ℝ) T, ‖x t - x₀‖ < ε

/-- Definitional unfolding of `IsLyapunovStable`. -/
theorem isLyapunovStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStable f τ x₀ =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsDDESolutionOn f τ T x →
          (∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ) →
          ∀ t ∈ Icc (0 : ℝ) T, ‖x t - x₀‖ < ε) := by
  unfold IsLyapunovStable; rfl

/-- Instability of an equilibrium $x^*(t) \equiv x_0 \in \mathbb{R}^n$ (negation of Lyapunov
stability). -/
@[nolint defsWithUnderscore]
def IsUnstable {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ IsLyapunovStable f τ x₀

/-- Logical unfolding of `IsUnstable`. -/
@[simp, grind =]
theorem isUnstable_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsUnstable f τ x₀ ↔ ¬ IsLyapunovStable f τ x₀ := by
  unfold IsUnstable; rfl

/-- Non-trivial solution witness for `IsDDESolution`: `x(t) = e^{-t} e₁` solves
$x'(t) = -x(t)$ in $\mathbb{R}^1$ with delay `1` and satisfies `x 0 ≠ 0`. -/
theorem isDDESolution_neg_fst_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ -x
    let e₁ : EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • e₁
    x 0 ≠ 0 ∧ IsDDESolution f 1 x := by
  dsimp only
  set e₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have he₁ : e₁ ≠ 0 := by
    intro h
    have h0 : e₁ 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
    simp [e₁] at h0
  refine ⟨by simpa using he₁, ?_⟩
  rw [isDDESolution_iff]
  refine ⟨((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn,
    fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rw [mul_neg_one] at h
    exact h
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) • e₁) ((-Real.exp (-t)) • e₁) t :=
    hexp.smul_const e₁
  simpa [neg_smul] using hderiv.hasDerivWithinAt

/-- Non-vacuity witness for `IsExponentiallyStable`: the trivial equilibrium `0` of
$x'(t) = -x(t)$ in $\mathbb{R}^1$ with delay `1` is exponentially stable. -/
theorem isExponentiallyStable_neg_fst_witness :
    IsEquilibrium (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ -x) 0 ∧
      IsExponentiallyStable (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ -x) 1 0 := by
  refine ⟨by simp [IsEquilibrium], 1, one_pos, 1, one_pos, 1, one_pos, ?_⟩
  intro x hx hinit t ht
  rw [isDDESolution_iff] at hx
  have hdiff : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ Real.exp u • x u) 0 (Ici 0) s := by
    intro s hs
    have hd : HasDerivWithinAt (fun u ↦ Real.exp u) (Real.exp s) (Ici 0) s :=
      (Real.hasDerivAt_exp s).hasDerivWithinAt
    have hsmul := hd.smul (hx.2 s hs)
    convert hsmul using 1
    ext i
    simp
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hdiff s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hdiff s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
      simp)
    ht (le_refl 0)
  have hx_eq : x t = Real.exp (-t) • x 0 := by
    have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-t) • v) hconst
    simpa [smul_smul, ← Real.exp_add] using hmul
  rw [sub_zero, hx_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  have h0 := hinit 0 (by norm_num)
  rw [sub_zero] at h0
  calc Real.exp (-t) * ‖x 0‖ ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left h0.le (Real.exp_pos _).le
    _ = Real.exp (-1 * t) := by ring_nf

/-- Non-vacuity witness for `IsUnstable`: the trivial equilibrium `0` of
$x'(t) = x(t)$ in $\mathbb{R}^1$ with delay `1` is unstable. -/
theorem isUnstable_fst_witness :
    IsEquilibrium (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) 0 ∧
      IsUnstable (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) 1 0 := by
  refine ⟨by simp [IsEquilibrium], ?_⟩
  intro hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab 1 one_pos
  set v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.equiv (Fin 1) ℝ |>.symm (fun _ ↦ δ / 2)
  have hv_norm : ‖v‖ = δ / 2 := by
    have hnormSq : ‖v‖ ^ 2 = (δ / 2) ^ 2 := by
      simp [v, EuclideanSpace.norm_sq_eq, abs_of_pos hδ]
    nlinarith [norm_nonneg v, half_pos hδ]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (if t ≤ 0 then 1 else Real.exp t) • v
  have hx_cont : ContinuousOn x (Ici (-1 : ℝ)) := by
    have hc : Continuous x := by
      have hpiece : Continuous (fun t : ℝ ↦ if t ≤ 0 then (1 : ℝ) else Real.exp t) :=
        Continuous.if_le continuous_const Real.continuous_exp continuous_id continuous_const
          (fun _ h ↦ by simp [h])
      exact hpiece.smul continuous_const
    exact hc.continuousOn
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (x t) (Ici 0) t := by
    intro t ht
    have hEq : Set.EqOn x (fun u ↦ Real.exp u • v) (Ici 0) := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [x]
      · have : ¬ u ≤ 0 := not_le.mpr (lt_of_le_of_ne hu (Ne.symm hu0))
        simp [x, this]
    have hd : HasDerivWithinAt (fun u ↦ Real.exp u • v) (Real.exp t • v) (Ici 0) t :=
      ((Real.hasDerivAt_exp t).hasDerivWithinAt).smul_const v
    have hd' : HasDerivWithinAt x ((fun u ↦ Real.exp u • v) t) (Ici 0) t :=
      hd.congr hEq (hEq ht)
    rw [← hEq ht] at hd'
    exact hd'
  have hx_sol : IsDDESolution (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) 1 x :=
    ⟨hx_cont, hx_deriv⟩
  have hx_init : ∀ t ∈ Icc (-1 : ℝ) 0, ‖x t - 0‖ < δ := by
    intro t ht
    rw [sub_zero]
    simp only [x, ht.2, ↓reduceIte, one_smul, hv_norm]
    linarith
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (2 / δ)
  have ht_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm_ge : 1 ≤ ‖x ((n : ℝ) + 1) - 0‖ := by
    have hnot : ¬ ((n : ℝ) + 1 ≤ 0) := not_le.mpr ht_pos
    rw [sub_zero]
    simp only [x, hnot, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hv_norm]
    have hexp : (n : ℝ) + 2 ≤ Real.exp ((n : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
    have hn_gt : 2 < (n : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ] at hn
    nlinarith [half_pos hδ]
  have hlt := hbound ((n : ℝ) + 1) ht_pos.le x (hx_sol.isDDESolutionOn ((n : ℝ) + 1)) hx_init
    ((n : ℝ) + 1) ⟨ht_pos.le, le_rfl⟩
  exact absurd hlt (not_lt.mpr hnorm_ge)

end DDEStability

/-! ### 3. Auxiliary Rational-Trigonometric Functions -/

section AuxTrig

/-- Rational function $L(r) = \frac{r}{r^2 + 1}$ from Eq. (8). -/
@[nolint defsWithUnderscore]
noncomputable def lFun (r : ℝ) : ℝ := r / (r ^ 2 + 1)

/-- Shifted arctangent function $R(r) = \arctan r + \beta$ from
Eq. (8). -/
@[nolint defsWithUnderscore]
noncomputable def rFun (β r : ℝ) : ℝ := Real.arctan r + β

/-- Sublevel set $A(\beta) = \{r \in [0, \infty) \mid L(r) \le R(r)\}$. -/
@[nolint defsWithUnderscore]
def sublevelSet (β : ℝ) : Set ℝ := {r : ℝ | 0 ≤ r ∧ lFun r ≤ rFun β r}

/-- Definitional unfolding of `lFun`. -/
theorem lFun_def : lFun = fun r ↦ r / (r ^ 2 + 1) := by unfold lFun; rfl

/-- Pointwise evaluation of `lFun`. -/
@[simp, grind =]
theorem lFun_apply (r : ℝ) : lFun r = r / (r ^ 2 + 1) := by unfold lFun; rfl

/-- Definitional unfolding of `rFun`. -/
theorem rFun_def (β : ℝ) : rFun β = fun r ↦ Real.arctan r + β := by unfold rFun; rfl

/-- Pointwise evaluation of `rFun`. -/
@[simp, grind =]
theorem rFun_apply (β r : ℝ) : rFun β r = Real.arctan r + β := by unfold rFun; rfl

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (β : ℝ) : sublevelSet β = {r : ℝ | 0 ≤ r ∧ lFun r ≤ rFun β r} := by
  unfold sublevelSet; rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff (β r : ℝ) : r ∈ sublevelSet β ↔ 0 ≤ r ∧ lFun r ≤ rFun β r := by
  unfold sublevelSet; rfl

end AuxTrig

/-! ### 4. Stability Regions $\Lambda_{\tau, a}$ and Boundary Radii -/

section StabilityRegions

/-- Auxiliary radial phase function $s \mapsto \tau s + \arctan(-s / a)$ for $s \ge 0$. -/
@[nolint defsWithUnderscore]
noncomputable def argFunNeg (τ a s : ℝ) : ℝ :=
  τ * s + Real.arctan (-(1 / a) * s)

/-- Definitional unfolding of `argFunNeg`. -/
theorem argFunNeg_def (τ a : ℝ) :
    argFunNeg τ a = fun s ↦ τ * s + Real.arctan (-(1 / a) * s) := by
  unfold argFunNeg; rfl

/-- Pointwise evaluation of `argFunNeg`. -/
@[simp, grind =]
theorem argFunNeg_apply (τ a s : ℝ) :
    argFunNeg τ a s = τ * s + Real.arctan (-(1 / a) * s) := by
  unfold argFunNeg; rfl

/-- Continuous argument increment $\Delta\gamma_+(w)$ for $a < 0$
(Eq. (21)). -/
@[nolint defsWithUnderscore]
noncomputable def deltaGammaPosNeg (τ a w : ℝ) : ℝ :=
  argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2))

/-- Pointwise evaluation of `deltaGammaPosNeg`. -/
@[simp, grind =]
theorem deltaGammaPosNeg_apply (τ a w : ℝ) :
    deltaGammaPosNeg τ a w = argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) := by
  unfold deltaGammaPosNeg; rfl

/-- Continuous argument increment $\Delta\gamma_+(w)$ for $a > 0$
(Eq. (29)). -/
@[nolint defsWithUnderscore]
noncomputable def deltaGammaPosPos (τ a w : ℝ) : ℝ :=
  argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) + Real.pi

/-- Pointwise evaluation of `deltaGammaPosPos`. -/
@[simp, grind =]
theorem deltaGammaPosPos_apply (τ a w : ℝ) :
    deltaGammaPosPos τ a w = argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) + Real.pi := by
  unfold deltaGammaPosPos; rfl

/-- Continuity of `argFunNeg τ a`. -/
theorem continuous_argFunNeg (τ a : ℝ) : Continuous (argFunNeg τ a) := by
  unfold argFunNeg
  fun_prop

/-- For `τ > 0` and `a < 0`, `argFunNeg τ a` is strictly increasing on `ℝ`. -/
theorem strictMono_argFunNeg_of_neg {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) :
    StrictMono (argFunNeg τ a) := by
  intro s₁ s₂ hs
  have hk : 0 < -(1 / a) := neg_pos.mpr (one_div_neg.mpr ha)
  have h1 : τ * s₁ < τ * s₂ := mul_lt_mul_of_pos_left hs hτ
  have h2 : Real.arctan (-(1 / a) * s₁) < Real.arctan (-(1 / a) * s₂) :=
    Real.arctan_strictMono (mul_lt_mul_of_pos_left hs hk)
  simp only [argFunNeg_apply]
  linarith

/-- For `τ > 0` and `a < 0`, there is a unique `s > 0` where `argFunNeg τ a s = π`. -/
theorem existsUnique_sPiNeg {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) :
    ∃! s : ℝ, 0 < s ∧ argFunNeg τ a s = Real.pi := by
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  have hR : Real.pi ≤ argFunNeg τ a (Real.pi / τ) := by
    have hk : 0 < -(1 / a) * (Real.pi / τ) :=
      mul_pos (neg_pos.mpr (one_div_neg.mpr ha)) (div_pos Real.pi_pos hτ)
    have harctan : 0 ≤ Real.arctan (-(1 / a) * (Real.pi / τ)) := by
      rw [← Real.arctan_zero]
      exact (Real.arctan_strictMono hk).le
    rw [argFunNeg_apply, mul_div_cancel₀ _ hτ.ne']
    linarith
  have hIVT : Real.pi ∈ (argFunNeg τ a) '' Icc 0 (Real.pi / τ) :=
    intermediate_value_Icc (div_nonneg Real.pi_pos.le hτ.le)
      (continuous_argFunNeg τ a).continuousOn ⟨by linarith [Real.pi_pos], hR⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := hIVT
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_mem.1 with hzero | hpos
    · rw [← hzero, h0] at hs_eq
      exact absurd hs_eq.symm Real.pi_ne_zero
    · exact hpos
  refine ⟨s, ⟨hs_pos, hs_eq⟩, fun s' ⟨_, hs'_eq⟩ ↦ ?_⟩
  exact (strictMono_argFunNeg_of_neg hτ ha).injective (hs'_eq.trans hs_eq.symm)

/-- Unique nonnegative parameter $s_\pi = \sqrt{|\eta_\pi|^2 - a^2}$ for $a < 0, \tau > 0$
(totalized to `0` off-domain). -/
@[nolint defsWithUnderscore]
noncomputable def sPiNeg (τ a : ℝ) : ℝ :=
  if h : 0 < τ ∧ a < 0 then Classical.choose (existsUnique_sPiNeg h.1 h.2) else 0

/-- Specification of `sPiNeg` when `0 < τ` and `a < 0`. -/
theorem sPiNeg_spec {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) :
    0 < sPiNeg τ a ∧ argFunNeg τ a (sPiNeg τ a) = Real.pi := by
  have h := Classical.choose_spec (existsUnique_sPiNeg hτ ha)
  have hdef : sPiNeg τ a = Classical.choose (existsUnique_sPiNeg hτ ha) := by
    unfold sPiNeg
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hτ, ha⟩ hcond
  rw [hdef]
  exact h.1

/-- Radius $|\eta_\pi| = \sqrt{s_\pi^2 + a^2}$ for $a < 0$ (Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def etaPiNormNeg (τ a : ℝ) : ℝ :=
  Real.sqrt (sPiNeg τ a ^ 2 + a ^ 2)

/-- Definitional unfolding of `etaPiNormNeg`. -/
theorem etaPiNormNeg_def (τ a : ℝ) :
    etaPiNormNeg τ a = Real.sqrt (sPiNeg τ a ^ 2 + a ^ 2) := by
  unfold etaPiNormNeg; rfl

/-- Properties of `etaPiNormNeg` for `0 < τ` and `a < 0`: `|a| < etaPiNormNeg τ a` and
$\Delta\gamma_+(|\eta_\pi|) = \pi$. -/
theorem etaPiNormNeg_spec {τ a : ℝ} (hτ : 0 < τ) (ha : a < 0) :
    |a| < etaPiNormNeg τ a ∧ deltaGammaPosNeg τ a (etaPiNormNeg τ a) = Real.pi := by
  obtain ⟨hs_pos, hs_eq⟩ := sPiNeg_spec hτ ha
  have hsq : etaPiNormNeg τ a ^ 2 = sPiNeg τ a ^ 2 + a ^ 2 := by
    rw [etaPiNormNeg_def, Real.sq_sqrt (by positivity)]
  have hlt : |a| < etaPiNormNeg τ a := by
    rw [← Real.sqrt_sq_eq_abs, etaPiNormNeg_def]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos hs_pos])
  have hdelta : deltaGammaPosNeg τ a (etaPiNormNeg τ a) = Real.pi := by
    rw [deltaGammaPosNeg_apply, hsq, add_sub_cancel_right, Real.sqrt_sq hs_pos.le, hs_eq]
  exact ⟨hlt, hdelta⟩

/-- Derivative of `argFunNeg τ a` for `a ≠ 0`. -/
theorem hasDerivAt_argFunNeg {τ a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (argFunNeg τ a) (τ - a / (a ^ 2 + s ^ 2)) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(1 / a) * x) (-(1 / a)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(1 / a))
  have harctan : HasDerivAt (fun x : ℝ ↦ Real.arctan (-(1 / a) * x))
      (1 / (1 + (-(1 / a) * s) ^ 2) * -(1 / a)) s :=
    (Real.hasDerivAt_arctan (-(1 / a) * s)).comp s hlin
  have hτs : HasDerivAt (fun x : ℝ ↦ τ * x) τ s := by
    simpa using (hasDerivAt_id s).const_mul τ
  have hsum := hτs.add harctan
  have hval : τ + 1 / (1 + (-(1 / a) * s) ^ 2) * -(1 / a) = τ - a / (a ^ 2 + s ^ 2) := by
    have hden : a ^ 2 + s ^ 2 ≠ 0 := by positivity
    field_simp [ha, hden]
    ring
  rw [hval] at hsum
  have hfn : argFunNeg τ a = (fun x : ℝ ↦ τ * x) + fun x : ℝ ↦ Real.arctan (-(1 / a) * x) := by
    funext x
    simp [argFunNeg_apply]
  rw [hfn]
  exact hsum

/-- For `0 < τ`, `0 < a`, and `a < 1 / τ`, `argFunNeg τ a` is strictly decreasing on
`[0, √(a / τ - a^2)]` and strictly increasing on `[√(a / τ - a^2), ∞)`. -/
theorem argFunNeg_strictAnti_strictMono_of_pos {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) :
    let sₘ := Real.sqrt (a / τ - a ^ 2)
    StrictAntiOn (argFunNeg τ a) (Icc 0 sₘ) ∧ StrictMonoOn (argFunNeg τ a) (Ici sₘ) := by
  intro sₘ
  have haτ : a ^ 2 < a / τ := by
    rw [lt_div_iff₀ hτ]
    have : a * τ < 1 := (lt_div_iff₀ hτ).mp hat
    nlinarith
  have hsₘ_sq : sₘ ^ 2 = a / τ - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr haτ.le)
  have hanti : StrictAntiOn (argFunNeg τ a) (Icc 0 sₘ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 sₘ) (continuous_argFunNeg τ a).continuousOn
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_argFunNeg ha.ne' s).deriv]
    have hs_sq : s ^ 2 < sₘ ^ 2 := sq_lt_sq' (by linarith [hs.1, hs.2]) hs.2
    have hden : 0 < a ^ 2 + s ^ 2 := by positivity
    have hden_lt : a ^ 2 + s ^ 2 < a / τ := by linarith
    rw [sub_neg, lt_div_iff₀ hden]
    calc τ * (a ^ 2 + s ^ 2) < τ * (a / τ) := mul_lt_mul_of_pos_left hden_lt hτ
      _ = a := mul_div_cancel₀ a hτ.ne'
  have hmono : StrictMonoOn (argFunNeg τ a) (Ici sₘ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici sₘ) (continuous_argFunNeg τ a).continuousOn
    intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_argFunNeg ha.ne' s).deriv]
    have hsₘ_nonneg : 0 ≤ sₘ := Real.sqrt_nonneg _
    have hs_gt : sₘ < s := hs
    have hs_sq : sₘ ^ 2 < s ^ 2 := by nlinarith
    have hden : 0 < a ^ 2 + s ^ 2 := by positivity
    have hden_gt : a / τ < a ^ 2 + s ^ 2 := by linarith
    rw [sub_pos, div_lt_iff₀ hden]
    calc a = τ * (a / τ) := (mul_div_cancel₀ a hτ.ne').symm
      _ < τ * (a ^ 2 + s ^ 2) := mul_lt_mul_of_pos_left hden_gt hτ
  exact ⟨hanti, hmono⟩

/-- For `0 < τ`, `0 < a`, and `a < 1 / τ`, there is a unique `s > 0` where `argFunNeg τ a s = 0`,
and this `s` satisfies `√(a / τ - a^2) < s`. -/
theorem existsUnique_sPiPos {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) :
    ∃! s : ℝ, 0 < s ∧ argFunNeg τ a s = 0 := by
  set sₘ := Real.sqrt (a / τ - a ^ 2)
  have haτ : a ^ 2 < a / τ := by
    rw [lt_div_iff₀ hτ]
    nlinarith [(lt_div_iff₀ hτ).mp hat]
  have hsₘ_pos : 0 < sₘ := Real.sqrt_pos.mpr (sub_pos.mpr haτ)
  obtain ⟨hanti, hmono⟩ := argFunNeg_strictAnti_strictMono_of_pos hτ ha hat
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  have hm_neg : argFunNeg τ a sₘ < 0 := by
    rw [← h0]
    exact hanti ⟨le_rfl, hsₘ_pos.le⟩ ⟨hsₘ_pos.le, le_rfl⟩ hsₘ_pos
  set B := max sₘ (Real.pi / (2 * τ) + 1)
  have hsₘB : sₘ ≤ B := le_max_left _ _
  have hB_pos : 0 < argFunNeg τ a B := by
    have hB_gt : Real.pi / (2 * τ) < B :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have h1 : Real.pi / 2 < τ * B := by
      calc Real.pi / 2 = τ * (Real.pi / (2 * τ)) := by field_simp [hτ.ne']
        _ < τ * B := mul_lt_mul_of_pos_left hB_gt hτ
    have h2 : -(Real.pi / 2) < Real.arctan (-(1 / a) * B) := Real.neg_pi_div_two_lt_arctan _
    rw [argFunNeg_apply]
    linarith
  have hIVT : (0 : ℝ) ∈ (argFunNeg τ a) '' Icc sₘ B :=
    intermediate_value_Icc hsₘB (continuous_argFunNeg τ a).continuousOn ⟨hm_neg.le, hB_pos.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := hIVT
  have hs_gt : sₘ < s := by
    rcases eq_or_lt_of_le hs_mem.1 with heq | hlt
    · rw [← heq] at hs_eq
      exact absurd hs_eq hm_neg.ne
    · exact hlt
  refine ⟨s, ⟨hsₘ_pos.trans hs_gt, hs_eq⟩, fun s' ⟨hs'_pos, hs'_eq⟩ ↦ ?_⟩
  by_cases hs'm : s' ≤ sₘ
  · have hlt : argFunNeg τ a s' < 0 := by
      rw [← h0]
      exact hanti ⟨le_rfl, hsₘ_pos.le⟩ ⟨hs'_pos.le, hs'm⟩ hs'_pos
    exact absurd hs'_eq hlt.ne
  · push Not at hs'm
    exact hmono.injOn (le_of_lt hs_gt) (le_of_lt hs'm) (hs_eq.trans hs'_eq.symm) |>.symm

/-- Unique positive parameter $s_\pi = \sqrt{|\eta_\pi|^2 - a^2}$ for $0 < a < 1/\tau$
(totalized to `0` off-domain). -/
@[nolint defsWithUnderscore]
noncomputable def sPiPos (τ a : ℝ) : ℝ :=
  if h : 0 < τ ∧ 0 < a ∧ a < 1 / τ then
    Classical.choose (existsUnique_sPiPos h.1 h.2.1 h.2.2)
  else 0

/-- Specification of `sPiPos` for `0 < τ`, `0 < a`, and `a < 1 / τ`. -/
theorem sPiPos_spec {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) :
    0 < sPiPos τ a ∧ argFunNeg τ a (sPiPos τ a) = 0 := by
  have h := Classical.choose_spec (existsUnique_sPiPos hτ ha hat)
  have hdef : sPiPos τ a = Classical.choose (existsUnique_sPiPos hτ ha hat) := by
    unfold sPiPos
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hτ, ha, hat⟩ hcond
  rw [hdef]
  exact h.1

/-- Radius $|\eta_\pi| = \sqrt{s_\pi^2 + a^2}$ for $a > 0$ (Eq. (11)),
set to `a` when `a ≥ 1 / τ` where the interior region is empty. -/
@[nolint defsWithUnderscore]
noncomputable def etaPiNormPos (τ a : ℝ) : ℝ :=
  if a < 1 / τ then Real.sqrt (sPiPos τ a ^ 2 + a ^ 2) else a

/-- Definitional unfolding of `etaPiNormPos`. -/
theorem etaPiNormPos_def (τ a : ℝ) :
    etaPiNormPos τ a = if a < 1 / τ then Real.sqrt (sPiPos τ a ^ 2 + a ^ 2) else a := by
  unfold etaPiNormPos; rfl

/-- Properties of `etaPiNormPos` for `0 < τ`, `0 < a`, and `a < 1 / τ`: `a < etaPiNormPos τ a`
and $\Delta\gamma_+(|\eta_\pi|) = \pi$. -/
theorem etaPiNormPos_spec {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) :
    a < etaPiNormPos τ a ∧ deltaGammaPosPos τ a (etaPiNormPos τ a) = Real.pi := by
  obtain ⟨hs_pos, hs_eq⟩ := sPiPos_spec hτ ha hat
  have hdef : etaPiNormPos τ a = Real.sqrt (sPiPos τ a ^ 2 + a ^ 2) := by
    rw [etaPiNormPos_def]
    split_ifs
    rfl
  have hsq : etaPiNormPos τ a ^ 2 = sPiPos τ a ^ 2 + a ^ 2 := by
    rw [hdef, Real.sq_sqrt (by positivity)]
  have hlt : a < etaPiNormPos τ a := by
    rw [hdef]
    conv_lhs => rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos hs_pos])
  have hdelta : deltaGammaPosPos τ a (etaPiNormPos τ a) = Real.pi := by
    rw [deltaGammaPosPos_apply, hsq, add_sub_cancel_right, Real.sqrt_sq hs_pos.le, hs_eq,
      zero_add]
  exact ⟨hlt, hdelta⟩

/-- Stability region $\Lambda_{\tau, a}$ for $a < 0$ (Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaNeg (τ a : ℝ) : Set ℂ :=
  {η : ℂ | η ∉ ball (0 : ℂ) |a| ∧ η.re + a < 0 ∧ ‖η‖ < etaPiNormNeg τ a ∧
    deltaGammaPosNeg τ a ‖η‖ < |η.arg|} ∪ ball (0 : ℂ) |a|

/-- Stability region $\Lambda_{\tau, 0}$ for $a = 0$ (Eq. (10)). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaZero (τ : ℝ) : Set ℂ :=
  {η : ℂ | η ≠ 0 ∧ η.re < 0 ∧ ‖η‖ < Real.pi / (2 * τ) ∧
    τ * ‖η‖ + Real.pi / 2 < |η.arg|}

/-- Stability region $\Lambda_{\tau, a}$ for $0 < a \le 1 / \tau$
(Eq. (11)). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaPos (τ a : ℝ) : Set ℂ :=
  {η : ℂ | η.re + a < 0 ∧ ‖η‖ < etaPiNormPos τ a ∧ deltaGammaPosPos τ a ‖η‖ < |η.arg|}

/-- Unified stability region $\Lambda_{\tau, a} \subseteq \mathbb{C}$ for $\tau > 0$ and
$a \le 1 / \tau$ (empty when $a \ge 1 / \tau$). -/
@[nolint defsWithUnderscore]
noncomputable def stabilityRegion (τ a : ℝ) : Set ℂ :=
  if a < 0 then lambdaNeg τ a
  else if a = 0 then lambdaZero τ
  else if a < 1 / τ then lambdaPos τ a
  else ∅

/-- Definitional unfolding of `lambdaNeg`. -/
theorem lambdaNeg_def (τ a : ℝ) :
    lambdaNeg τ a =
      {η : ℂ | η ∉ ball (0 : ℂ) |a| ∧ η.re + a < 0 ∧ ‖η‖ < etaPiNormNeg τ a ∧
        deltaGammaPosNeg τ a ‖η‖ < |η.arg|} ∪ ball (0 : ℂ) |a| := by
  unfold lambdaNeg; rfl

/-- Definitional unfolding of `lambdaZero`. -/
theorem lambdaZero_def (τ : ℝ) :
    lambdaZero τ =
      {η : ℂ | η ≠ 0 ∧ η.re < 0 ∧ ‖η‖ < Real.pi / (2 * τ) ∧
        τ * ‖η‖ + Real.pi / 2 < |η.arg|} := by
  unfold lambdaZero; rfl

/-- Definitional unfolding of `lambdaPos`. -/
theorem lambdaPos_def (τ a : ℝ) :
    lambdaPos τ a =
      {η : ℂ | η.re + a < 0 ∧ ‖η‖ < etaPiNormPos τ a ∧
        deltaGammaPosPos τ a ‖η‖ < |η.arg|} := by
  unfold lambdaPos; rfl

/-- Definitional unfolding of `stabilityRegion`. -/
theorem stabilityRegion_def (τ a : ℝ) :
    stabilityRegion τ a =
      if a < 0 then lambdaNeg τ a
      else if a = 0 then lambdaZero τ
      else if a < 1 / τ then lambdaPos τ a
      else ∅ := by
  unfold stabilityRegion; rfl

/-- Case reduction of `stabilityRegion` for `a < 0`. -/
@[simp, grind =]
theorem stabilityRegion_of_neg {τ a : ℝ} (ha : a < 0) :
    stabilityRegion τ a = lambdaNeg τ a := by
  rw [stabilityRegion_def]
  split_ifs
  rfl

/-- Case reduction of `stabilityRegion` for `a = 0`. -/
@[simp, grind =]
theorem stabilityRegion_zero (τ : ℝ) :
    stabilityRegion τ 0 = lambdaZero τ := by
  rw [stabilityRegion_def]
  simp

/-- Case reduction of `stabilityRegion` for `0 < a < 1 / τ`. -/
theorem stabilityRegion_of_pos_of_lt {τ a : ℝ} (ha : 0 < a) (hat : a < 1 / τ) :
    stabilityRegion τ a = lambdaPos τ a := by
  rw [stabilityRegion_def]
  split_ifs <;> first | rfl | linarith

/-- Case reduction of `stabilityRegion` for `1 / τ ≤ a`. -/
theorem stabilityRegion_of_le {τ a : ℝ} (hτ : 0 < τ) (hat : 1 / τ ≤ a) :
    stabilityRegion τ a = ∅ := by
  have ha : 0 < a := lt_of_lt_of_le (one_div_pos.mpr hτ) hat
  rw [stabilityRegion_def]
  split_ifs <;> first | rfl | linarith

/-- Membership characterization for `lambdaNeg`. -/
@[simp, grind =]
theorem mem_lambdaNeg_iff (τ a : ℝ) (η : ℂ) :
    η ∈ lambdaNeg τ a ↔
      (‖η‖ ≥ |a| ∧ η.re + a < 0 ∧ ‖η‖ < etaPiNormNeg τ a ∧
        deltaGammaPosNeg τ a ‖η‖ < |η.arg|) ∨ ‖η‖ < |a| := by
  simp [lambdaNeg_def, mem_ball, dist_zero_right]

/-- Membership characterization for `lambdaZero`. -/
@[simp, grind =]
theorem mem_lambdaZero_iff (τ : ℝ) (η : ℂ) :
    η ∈ lambdaZero τ ↔
      η ≠ 0 ∧ η.re < 0 ∧ ‖η‖ < Real.pi / (2 * τ) ∧ τ * ‖η‖ + Real.pi / 2 < |η.arg| := by
  unfold lambdaZero; rfl

/-- Membership characterization for `lambdaPos`. -/
@[simp, grind =]
theorem mem_lambdaPos_iff (τ a : ℝ) (η : ℂ) :
    η ∈ lambdaPos τ a ↔
      η.re + a < 0 ∧ ‖η‖ < etaPiNormPos τ a ∧ deltaGammaPosPos τ a ‖η‖ < |η.arg| := by
  unfold lambdaPos; rfl

/-- Non-vacuity witness for `stabilityRegion` across all three regimes: `0 ∈ Λ_{1, -1}`,
`-1 ∈ Λ_{1, 0}`, and `-1 ∈ Λ_{1, 1/4}`. -/
theorem stabilityRegion_nonempty_witnesses :
    (0 : ℂ) ∈ stabilityRegion 1 (-1) ∧
      (-1 : ℂ) ∈ stabilityRegion 1 0 ∧
      (-1 : ℂ) ∈ stabilityRegion 1 (1 / 4 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [stabilityRegion_zero, mem_lambdaZero_iff]
    refine ⟨neg_ne_zero.mpr one_ne_zero, by simp, ?_, ?_⟩
    · simp only [norm_neg, norm_one]
      have hpi := Real.pi_gt_three
      linarith
    · have hpi := Real.pi_gt_three; simp only [norm_neg, norm_one, Complex.arg_neg_one]
      rw [abs_of_pos Real.pi_pos]; linarith
  · have ha : (0 : ℝ) < 1 / 4 := by norm_num
    have hat : (1 / 4 : ℝ) < 1 / 1 := by norm_num
    rw [stabilityRegion_of_pos_of_lt ha hat, mem_lambdaPos_iff]
    have hre : (-1 : ℂ).re + (1 / 4 : ℝ) < 0 := by simp; norm_num
    have hs_val : Real.sqrt ((1 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) = Real.sqrt 15 / 4 := by
      have : (1 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 = 15 / 16 := by norm_num
      rw [this, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hlt_neg : argFunNeg 1 (1 / 4 : ℝ) (Real.sqrt 15 / 4) < 0 := by
      rw [argFunNeg_apply]
      have harg_eq : -(1 / (1 / 4 : ℝ)) * (Real.sqrt 15 / 4) = -Real.sqrt 15 := by ring
      rw [harg_eq, Real.arctan_neg, one_mul, ← sub_eq_add_neg, sub_lt_zero]
      have hsqrt15_lt : Real.sqrt 15 / 4 < 1 := by
        rw [div_lt_one (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
      have hsqrt3_lt : Real.sqrt 3 < Real.sqrt 15 :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have harctan_gt : Real.pi / 3 < Real.arctan (Real.sqrt 15) := by
        rw [← Real.arctan_sqrt_three]
        exact Real.arctan_strictMono hsqrt3_lt
      linarith
    have hs_lt_sPi : Real.sqrt 15 / 4 < sPiPos 1 (1 / 4 : ℝ) := by
      set s := Real.sqrt 15 / 4
      set sPi := sPiPos 1 (1 / 4 : ℝ)
      obtain ⟨hsPi_pos, hsPi_eq⟩ := sPiPos_spec one_pos ha hat
      set sₘ := Real.sqrt ((1 / 4 : ℝ) / 1 - (1 / 4 : ℝ) ^ 2)
      obtain ⟨_, hmono⟩ := argFunNeg_strictAnti_strictMono_of_pos one_pos ha hat
      have hsₘ_lt_s : sₘ < s := by
        have : (1 / 4 : ℝ) / 1 - (1 / 4 : ℝ) ^ 2 = 3 / 16 := by norm_num
        dsimp [sₘ, s]
        rw [this, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
      have hsₘ_lt_sPi : sₘ < sPi := by
        by_contra hle
        push Not at hle
        obtain ⟨hanti, _⟩ := argFunNeg_strictAnti_strictMono_of_pos one_pos ha hat
        have h0 : argFunNeg 1 (1 / 4 : ℝ) 0 = 0 := by simp [argFunNeg_apply]
        have hsₘ_nonneg : 0 ≤ sₘ := Real.sqrt_nonneg _
        have hneg := hanti ⟨le_rfl, hsₘ_nonneg⟩ ⟨hsPi_pos.le, hle⟩ hsPi_pos
        linarith [h0, hsPi_eq]
      by_contra hle
      push Not at hle
      have hle_val := hmono.monotoneOn hsₘ_lt_sPi.le hsₘ_lt_s.le hle
      linarith
    have hnorm_lt : ‖(-1 : ℂ)‖ < etaPiNormPos 1 (1 / 4 : ℝ) := by
      rw [norm_neg, norm_one, etaPiNormPos_def]
      split_ifs
      conv_lhs => rw [← Real.sqrt_sq zero_le_one]
      have hsq_lt : (1 : ℝ) ^ 2 < sPiPos 1 (1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 := by
        have hs_nonneg : (0 : ℝ) ≤ Real.sqrt 15 / 4 := by positivity
        have hsq1 : (Real.sqrt 15 / 4) ^ 2 < sPiPos 1 (1 / 4 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith) hs_lt_sPi
        have hsq2 : (Real.sqrt 15 / 4) ^ 2 = 15 / 16 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      exact Real.sqrt_lt_sqrt (by norm_num) hsq_lt
    refine ⟨hre, hnorm_lt, ?_⟩
    rw [deltaGammaPosPos_apply, norm_neg, norm_one, hs_val, Complex.arg_neg_one,
      abs_of_pos Real.pi_pos]
    linarith

end StabilityRegions

end Papers.arxiv_2204_08729
