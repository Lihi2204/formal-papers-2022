/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "Inexact reduced gradient methods in nonconvex optimization", arXiv:2204.01806,
   https://arxiv.org/abs/2204.01806. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Inexact Reduced Gradient Methods (`arXiv:2204.01806v2`)

This module defines the paper-level mathematical predicates, step-size rules, Kurdyka–Łojasiewicz
properties, Fréchet `ε`-subdifferential, and the Master Inexact Reduced Gradient (`IRG`) scheme
from Sections 2–5 of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v2` (2022).

## Main declarations

- `IsStationaryPoint`, `DescentCondition` — stationarity and the `L`-descent condition
  (`\eqref{descent condition}`).
- `IsGradientAssociated`, `IsGradientRelated`, `IsSufficientDescent` — direction properties
  (`\ref{defi: approximate gradient}`, Bertsekas gradient-related directions, `\eqref{(b)}`).
- `IsArmijoStepsize`, `IsDiminishingStepsize`, `IsConstantStepsizeRange` — stepsize rules
  (`\eqref{armijo}`, `\eqref{diminishing}`, `\eqref{constant}`).
- `AbsilKLAt`, `AbsilPowerKLAt`, `AttouchKLAt`, `HasLocallyLipschitzGradAt` — Absil-type and
  Attouch-type KL properties (`\ref{KL ine}`, `\ref{KL-attouch}`) and local gradient Lipschitzness.
- `frechetEpsSubdiff` — Fréchet `ε`-subdifferential (`\eqref{ef}`).
- `IRGTrace`, `IRGBacktracking`, `nullIter`, `activeIdx`, `activeSeq`, `activeStep` — Algorithm 1
  (`al gd inexact`), backtracking linesearch (`\eqref{defi: tk}`), null iterations
  (`\ref{nul iter}`), and the active subsequence `z^k` (`\eqref{z_k}`).

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v2`), Sections 2–5:
`\eqref{descent condition}`, `\ref{defi: approximate gradient}`, `\ref{KL ine}`, `\ref{KL-attouch}`,
`\eqref{armijo}`, `\eqref{diminishing}`, `\eqref{constant}`, `\eqref{(b)}`, `\eqref{ef}`,
`Algorithm~\ref{al gd inexact}`, `\ref{nul iter}`, `\eqref{defi: tk}`, and `\eqref{z_k}`.

## Formalization Notes

None for the definitions in this file.
-/

public section

open Filter MeasureTheory Set
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01806

/-! ### Smoothness, descent, stepsize, and direction predicates -/

section BasicOptimizationDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `xBar` is a stationary point of `f` if `∇ f xBar = 0`. -/
def IsStationaryPoint (f : E → ℝ) (xBar : E) : Prop :=
  ∇ f xBar = 0

/-- Definitional equality unfolding `IsStationaryPoint`. -/
theorem isStationaryPoint_def (f : E → ℝ) (xBar : E) :
    IsStationaryPoint f xBar = (∇ f xBar = 0) := by
  rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {f : E → ℝ} {xBar : E} :
    IsStationaryPoint f xBar ↔ ∇ f xBar = 0 := by
  rfl

/-- A differentiable function `f : E → ℝ` satisfies the `L`-descent condition (`L > 0`) if
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y : E`. -/
def DescentCondition (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧
    ∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

/-- Definitional equality unfolding `DescentCondition`. -/
theorem descentCondition_def (L : ℝ) (f : E → ℝ) :
    DescentCondition L f =
      (0 < L ∧ Differentiable ℝ f ∧
        ∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2) := by
  rfl

/-- Characterization of `DescentCondition`. -/
@[simp, grind =]
theorem descentCondition_iff {L : ℝ} {f : E → ℝ} :
    DescentCondition L f ↔
      0 < L ∧ Differentiable ℝ f ∧
        ∀ x y : E, f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  rfl

/-- A direction sequence `d` is gradient associated with `x` for objective `f` (`Def. 2.1`) if
whenever `d` converges to `0` along an infinite set `J ⊆ ℕ`, `∇ f (x k)` also converges to `0`
along `J`. -/
def IsGradientAssociated (f : E → ℝ) (x d : ℕ → E) : Prop :=
  ∀ J : Set ℕ, J.Infinite → Tendsto d (atTop ⊓ 𝓟 J) (𝓝 0) →
    Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 0)

/-- Definitional equality unfolding `IsGradientAssociated`. -/
theorem isGradientAssociated_def (f : E → ℝ) (x d : ℕ → E) :
    IsGradientAssociated f x d =
      (∀ J : Set ℕ, J.Infinite → Tendsto d (atTop ⊓ 𝓟 J) (𝓝 0) →
        Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 0)) := by
  rfl

/-- Characterization of `IsGradientAssociated`. -/
@[simp, grind =]
theorem isGradientAssociated_iff {f : E → ℝ} {x d : ℕ → E} :
    IsGradientAssociated f x d ↔
      ∀ J : Set ℕ, J.Infinite → Tendsto d (atTop ⊓ 𝓟 J) (𝓝 0) →
        Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  rfl

/-- Bertsekas gradient-related direction sequence (`Remark 3.6`, Bertsekas p. 41): for every
infinite set `J` along which `x` converges to a non-stationary point `xBar`, `{d k}_{k ∈ J}` is
bounded and `⟪∇ f (x k), d k⟫` stays bounded strictly below `0` eventually along `J`. -/
def IsGradientRelated (f : E → ℝ) (x d : ℕ → E) : Prop :=
  ∀ (J : Set ℕ) (xBar : E), J.Infinite → Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) →
    ∇ f xBar ≠ 0 →
      (∃ M : ℝ, ∀ k ∈ J, ‖d k‖ ≤ M) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop ⊓ 𝓟 J, ⟪∇ f (x k), d k⟫ ≤ -c

/-- Definitional equality unfolding `IsGradientRelated`. -/
theorem isGradientRelated_def (f : E → ℝ) (x d : ℕ → E) :
    IsGradientRelated f x d =
      (∀ (J : Set ℕ) (xBar : E), J.Infinite → Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) →
        ∇ f xBar ≠ 0 →
          (∃ M : ℝ, ∀ k ∈ J, ‖d k‖ ≤ M) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop ⊓ 𝓟 J, ⟪∇ f (x k), d k⟫ ≤ -c) := by
  rfl

/-- Characterization of `IsGradientRelated`. -/
@[simp, grind =]
theorem isGradientRelated_iff {f : E → ℝ} {x d : ℕ → E} :
    IsGradientRelated f x d ↔
      ∀ (J : Set ℕ) (xBar : E), J.Infinite → Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) →
        ∇ f xBar ≠ 0 →
          (∃ M : ℝ, ∀ k ∈ J, ‖d k‖ ≤ M) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop ⊓ 𝓟 J, ⟪∇ f (x k), d k⟫ ≤ -c := by
  rfl

/-- Sufficient descent condition (`\eqref{(b)}`): `⟪∇ f (x k), d k⟫ ≤ -κ * ‖d k‖ ^ 2` for all
`k : ℕ`, with constant `κ > 0`. -/
def IsSufficientDescent (f : E → ℝ) (x d : ℕ → E) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ k : ℕ, ⟪∇ f (x k), d k⟫ ≤ -κ * ‖d k‖ ^ 2

/-- Definitional equality unfolding `IsSufficientDescent`. -/
theorem isSufficientDescent_def (f : E → ℝ) (x d : ℕ → E) (κ : ℝ) :
    IsSufficientDescent f x d κ = (0 < κ ∧ ∀ k : ℕ, ⟪∇ f (x k), d k⟫ ≤ -κ * ‖d k‖ ^ 2) := by
  rfl

/-- Characterization of `IsSufficientDescent`. -/
@[simp, grind =]
theorem isSufficientDescent_iff {f : E → ℝ} {x d : ℕ → E} {κ : ℝ} :
    IsSufficientDescent f x d κ ↔ 0 < κ ∧ ∀ k : ℕ, ⟪∇ f (x k), d k⟫ ≤ -κ * ‖d k‖ ^ 2 := by
  rfl

/-- Armijo stepsize condition (`\eqref{armijo}`) for sequence `(x, d, t)` with parameters `β` and
`γ ∈ (0, 1)`. -/
def IsArmijoStepsize (f : E → ℝ) (x d : ℕ → E) (t : ℕ → ℝ) (β γ : ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧
    ∀ k : ℕ, ∃ m : ℕ, t k = γ ^ m ∧
      f (x k + t k • d k) ≤ f (x k) + β * t k * ⟪∇ f (x k), d k⟫ ∧
      ∀ j < m, f (x k) + β * γ ^ j * ⟪∇ f (x k), d k⟫ < f (x k + γ ^ j • d k)

/-- Definitional equality unfolding `IsArmijoStepsize`. -/
theorem isArmijoStepsize_def (f : E → ℝ) (x d : ℕ → E) (t : ℕ → ℝ) (β γ : ℝ) :
    IsArmijoStepsize f x d t β γ =
      (0 < γ ∧ γ < 1 ∧
        ∀ k : ℕ, ∃ m : ℕ, t k = γ ^ m ∧
          f (x k + t k • d k) ≤ f (x k) + β * t k * ⟪∇ f (x k), d k⟫ ∧
          ∀ j < m, f (x k) + β * γ ^ j * ⟪∇ f (x k), d k⟫ < f (x k + γ ^ j • d k)) := by
  rfl

/-- Characterization of `IsArmijoStepsize`. -/
@[simp, grind =]
theorem isArmijoStepsize_iff {f : E → ℝ} {x d : ℕ → E} {t : ℕ → ℝ} {β γ : ℝ} :
    IsArmijoStepsize f x d t β γ ↔
      0 < γ ∧ γ < 1 ∧
        ∀ k : ℕ, ∃ m : ℕ, t k = γ ^ m ∧
          f (x k + t k • d k) ≤ f (x k) + β * t k * ⟪∇ f (x k), d k⟫ ∧
          ∀ j < m, f (x k) + β * γ ^ j * ⟪∇ f (x k), d k⟫ < f (x k + γ ^ j • d k) := by
  rfl

/-- Local Lipschitz continuity of `∇ f` around `xBar`. -/
def HasLocallyLipschitzGradAt (f : E → ℝ) (xBar : E) : Prop :=
  ∃ (L : ℝ≥0) (U : Set E), U ∈ 𝓝 xBar ∧ LipschitzOnWith L (∇ f) U

/-- Definitional equality unfolding `HasLocallyLipschitzGradAt`. -/
theorem hasLocallyLipschitzGradAt_def (f : E → ℝ) (xBar : E) :
    HasLocallyLipschitzGradAt f xBar =
      (∃ (L : ℝ≥0) (U : Set E), U ∈ 𝓝 xBar ∧ LipschitzOnWith L (∇ f) U) := by
  rfl

/-- Characterization of `HasLocallyLipschitzGradAt`. -/
@[simp, grind =]
theorem hasLocallyLipschitzGradAt_iff {f : E → ℝ} {xBar : E} :
    HasLocallyLipschitzGradAt f xBar ↔
      ∃ (L : ℝ≥0) (U : Set E), U ∈ 𝓝 xBar ∧ LipschitzOnWith L (∇ f) U := by
  rfl

end BasicOptimizationDefs

section StepsizeDefs

/-- Diminishing stepsize rule (`\eqref{diminishing}`): `t k > 0`, `t k → 0`,
and `¬ Summable t`. -/
def IsDiminishingStepsize (t : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ ¬ Summable t

/-- Definitional equality unfolding `IsDiminishingStepsize`. -/
theorem isDiminishingStepsize_def (t : ℕ → ℝ) :
    IsDiminishingStepsize t =
      ((∀ k : ℕ, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ ¬ Summable t) := by
  rfl

/-- Characterization of `IsDiminishingStepsize`. -/
@[simp, grind =]
theorem isDiminishingStepsize_iff {t : ℕ → ℝ} :
    IsDiminishingStepsize t ↔
      (∀ k : ℕ, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ ¬ Summable t := by
  rfl

/-- Bounded constant-stepsize band (`\eqref{constant}`): `t k ∈ [δ', (2 - δ) / L]` for all `k : ℕ`,
with `0 < δ`, `0 < δ'`, and `δ' ≤ (2 - δ) / L`. -/
def IsConstantStepsizeRange (L δ δ' : ℝ) (t : ℕ → ℝ) : Prop :=
  0 < L ∧ 0 < δ ∧ 0 < δ' ∧ δ' ≤ (2 - δ) / L ∧ ∀ k : ℕ, t k ∈ Set.Icc δ' ((2 - δ) / L)

/-- Definitional equality unfolding `IsConstantStepsizeRange`. -/
theorem isConstantStepsizeRange_def (L δ δ' : ℝ) (t : ℕ → ℝ) :
    IsConstantStepsizeRange L δ δ' t =
      (0 < L ∧ 0 < δ ∧ 0 < δ' ∧ δ' ≤ (2 - δ) / L ∧
        ∀ k : ℕ, t k ∈ Set.Icc δ' ((2 - δ) / L)) := by
  rfl

/-- Characterization of `IsConstantStepsizeRange`. -/
@[simp, grind =]
theorem isConstantStepsizeRange_iff {L δ δ' : ℝ} {t : ℕ → ℝ} :
    IsConstantStepsizeRange L δ δ' t ↔
      0 < L ∧ 0 < δ ∧ 0 < δ' ∧ δ' ≤ (2 - δ) / L ∧ ∀ k : ℕ, t k ∈ Set.Icc δ' ((2 - δ) / L) := by
  rfl

end StepsizeDefs

/-! ### Kurdyka–Łojasiewicz properties and Fréchet `ε`-subdifferential -/

section KLDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Absil-type Kurdyka–Łojasiewicz property (`\ref{KL ine}`): there exist `η > 0`, a
neighborhood `U ∈ 𝓝 xBar`, and a positive nondecreasing function `ψ : ℝ → ℝ` on `(0, η)` whose
reciprocal `1 / ψ` is integrable on `Ioo 0 η`, such that `ψ (f x - f xBar) ≤ ‖∇ f x‖` whenever
`x ∈ U` and `f xBar < f x < f xBar + η`. -/
def AbsilKLAt (f : E → ℝ) (xBar : E) : Prop :=
  ∃ (η : ℝ) (U : Set E) (ψ : ℝ → ℝ),
    0 < η ∧ U ∈ 𝓝 xBar ∧
      (∀ s ∈ Set.Ioo 0 η, 0 < ψ s) ∧
      MonotoneOn ψ (Set.Ioo 0 η) ∧
      IntegrableOn (fun s : ℝ ↦ (ψ s)⁻¹) (Set.Ioo 0 η) volume ∧
      ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖

/-- Definitional equality unfolding `AbsilKLAt`. -/
theorem absilKLAt_def (f : E → ℝ) (xBar : E) :
    AbsilKLAt f xBar =
      (∃ (η : ℝ) (U : Set E) (ψ : ℝ → ℝ),
        0 < η ∧ U ∈ 𝓝 xBar ∧
          (∀ s ∈ Set.Ioo 0 η, 0 < ψ s) ∧
          MonotoneOn ψ (Set.Ioo 0 η) ∧
          IntegrableOn (fun s : ℝ ↦ (ψ s)⁻¹) (Set.Ioo 0 η) volume ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖) := by
  rfl

/-- Characterization of `AbsilKLAt`. -/
@[simp, grind =]
theorem absilKLAt_iff {f : E → ℝ} {xBar : E} :
    AbsilKLAt f xBar ↔
      ∃ (η : ℝ) (U : Set E) (ψ : ℝ → ℝ),
        0 < η ∧ U ∈ 𝓝 xBar ∧
          (∀ s ∈ Set.Ioo 0 η, 0 < ψ s) ∧
          MonotoneOn ψ (Set.Ioo 0 η) ∧
          IntegrableOn (fun s : ℝ ↦ (ψ s)⁻¹) (Set.Ioo 0 η) volume ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖ := by
  rfl

/-- Power-type KL property with explicit exponent `q ∈ (0, 1)` and modulus `M > 0`, matching
`\eqref{KL M gradient}` (`ψ t = M * t ^ q`). -/
def AbsilPowerKLAt (f : E → ℝ) (xBar : E) (M q : ℝ) : Prop :=
  0 < M ∧ 0 < q ∧ q < 1 ∧
    ∃ (η : ℝ) (U : Set E), 0 < η ∧ U ∈ 𝓝 xBar ∧
      ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖

/-- Definitional equality unfolding `AbsilPowerKLAt`. -/
theorem absilPowerKLAt_def (f : E → ℝ) (xBar : E) (M q : ℝ) :
    AbsilPowerKLAt f xBar M q =
      (0 < M ∧ 0 < q ∧ q < 1 ∧
        ∃ (η : ℝ) (U : Set E), 0 < η ∧ U ∈ 𝓝 xBar ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖) := by
  rfl

/-- Characterization of `AbsilPowerKLAt`. -/
@[simp, grind =]
theorem absilPowerKLAt_iff {f : E → ℝ} {xBar : E} {M q : ℝ} :
    AbsilPowerKLAt f xBar M q ↔
      0 < M ∧ 0 < q ∧ q < 1 ∧
        ∃ (η : ℝ) (U : Set E), 0 < η ∧ U ∈ 𝓝 xBar ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖ := by
  rfl

/-- Attouch–Bolte–Redont–Soubeyran KL property (`\ref{KL-attouch}`): there exist `η > 0`,
`U ∈ 𝓝 xBar`, and a continuous concave `φ : ℝ → ℝ` on `Icc 0 η` with `φ 0 = 0`, `C¹`-smooth on
`Ioo 0 η`, `φ' > 0` on `Ioo 0 η`, and `1 ≤ deriv φ (f x - f xBar) * ‖∇ f x‖` for `x ∈ U` with
`f xBar < f x < f xBar + η`. -/
def AttouchKLAt (f : E → ℝ) (xBar : E) : Prop :=
  ∃ (η : ℝ) (U : Set E) (φ : ℝ → ℝ),
    0 < η ∧ U ∈ 𝓝 xBar ∧
      ContinuousOn φ (Set.Icc 0 η) ∧
      ConcaveOn ℝ (Set.Icc 0 η) φ ∧
      φ 0 = 0 ∧
      ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧
      (∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s) ∧
      ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖∇ f x‖

/-- Definitional equality unfolding `AttouchKLAt`. -/
theorem attouchKLAt_def (f : E → ℝ) (xBar : E) :
    AttouchKLAt f xBar =
      (∃ (η : ℝ) (U : Set E) (φ : ℝ → ℝ),
        0 < η ∧ U ∈ 𝓝 xBar ∧
          ContinuousOn φ (Set.Icc 0 η) ∧
          ConcaveOn ℝ (Set.Icc 0 η) φ ∧
          φ 0 = 0 ∧
          ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧
          (∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s) ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖∇ f x‖) := by
  rfl

/-- Characterization of `AttouchKLAt`. -/
@[simp, grind =]
theorem attouchKLAt_iff {f : E → ℝ} {xBar : E} :
    AttouchKLAt f xBar ↔
      ∃ (η : ℝ) (U : Set E) (φ : ℝ → ℝ),
        0 < η ∧ U ∈ 𝓝 xBar ∧
          ContinuousOn φ (Set.Icc 0 η) ∧
          ConcaveOn ℝ (Set.Icc 0 η) φ ∧
          φ 0 = 0 ∧
          ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧
          (∀ s ∈ Set.Ioo 0 η, 0 < deriv φ s) ∧
          ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖∇ f x‖ := by
  rfl

end KLDefs

section FrechetEpsSubdiffDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet `ε`-subdifferential (`\eqref{ef}`): vectors `v : E` such that
`liminf_{x → xBar, x ≠ xBar} ((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖) ≥ -ε` in `EReal`. -/
def frechetEpsSubdiff (f : E → ℝ) (xBar : E) (ε : ℝ) : Set E :=
  {v : E | ((-ε : ℝ) : EReal) ≤
    Filter.liminf (fun x : E ↦
      (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal)) (𝓝[≠] xBar)}

/-- Definitional equality unfolding `frechetEpsSubdiff`. -/
theorem frechetEpsSubdiff_def (f : E → ℝ) (xBar : E) (ε : ℝ) :
    frechetEpsSubdiff f xBar ε =
      {v : E | ((-ε : ℝ) : EReal) ≤
        Filter.liminf (fun x : E ↦
          (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal)) (𝓝[≠] xBar)} := by
  rfl

/-- Membership characterization for `frechetEpsSubdiff`. -/
@[simp, grind =]
theorem mem_frechetEpsSubdiff_iff {f : E → ℝ} {xBar : E} {ε : ℝ} {v : E} :
    v ∈ frechetEpsSubdiff f xBar ε ↔
      ((-ε : ℝ) : EReal) ≤
        Filter.liminf (fun x : E ↦
          (((f x - f xBar - ⟪v, x - xBar⟫) / ‖x - xBar‖ : ℝ) : EReal)) (𝓝[≠] xBar) := by
  rfl

end FrechetEpsSubdiffDefs

/-! ### General framework for Inexact Reduced Gradient (`IRG`) methods -/

section IRGDefinitions

/-- Execution trace of Algorithm 1 (`al gd inexact`) for objective `f : E → ℝ`, bundling the
initialization (`ε₀, r₀ > 0`, `μ, θ ∈ (0, 1)`, manual error bounds `ρ_k > 0`) and Steps 1–4 as
recurrence invariants across all `k : ℕ`. -/
structure IRGTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) where
  /-- Reduction factor `μ ∈ (0, 1)` for `r_k`. -/
  mu : ℝ
  /-- Reduction factor `θ ∈ (0, 1)` for `ε_k`. -/
  theta : ℝ
  /-- Manual error bound sequence `ρ_k > 0`. -/
  rho : ℕ → ℝ
  /-- Iterates `x^k`. -/
  x : ℕ → E
  /-- Inexact gradient approximations `g^k`. -/
  g : ℕ → E
  /-- Search directions `d^k`. -/
  d : ℕ → E
  /-- Stepsizes `t_k > 0`. -/
  t : ℕ → ℝ
  /-- Subdifferential tolerance radii `ε_k`. -/
  eps : ℕ → ℝ
  /-- Null-test radii `r_k`. -/
  r : ℕ → ℝ
  /-- Positivity of initial tolerance `ε_0 > 0`. -/
  eps_zero_pos : 0 < eps 0
  /-- Positivity of initial threshold `r_0 > 0`. -/
  r_zero_pos : 0 < r 0
  /-- Bounds `0 < μ < 1`. -/
  mu_mem : mu ∈ Set.Ioo (0 : ℝ) 1
  /-- Bounds `0 < θ < 1`. -/
  theta_mem : theta ∈ Set.Ioo (0 : ℝ) 1
  /-- Positivity of `ρ k` for all `k`. -/
  rho_pos : ∀ k : ℕ, 0 < rho k
  /-- Step 1 inexact gradient accuracy (`\eqref{calculate approx grad}`). -/
  approx_grad : ∀ k : ℕ, ‖g k - ∇ f (x k)‖ ≤ min (eps k) (rho k)
  /-- Step 2 update for `r_{k+1}`. -/
  r_succ : ∀ k : ℕ, r (k + 1) = if ‖g k‖ ≤ r k + eps k then mu * r k else r k
  /-- Step 2 update for `ε_{k+1}`. -/
  eps_succ : ∀ k : ℕ, eps (k + 1) = if ‖g k‖ ≤ r k + eps k then theta * eps k else eps k
  /-- Step 2 direction update (`\eqref{choose dk}`). -/
  d_eq : ∀ k : ℕ,
    d k = if ‖g k‖ ≤ r k + eps k then 0 else -(((‖g k‖ - eps k) / ‖g k‖) • g k)
  /-- Step 3 positivity of stepsizes `t_k > 0`. -/
  t_pos : ∀ k : ℕ, 0 < t k
  /-- Step 4 iterate update `x^{k+1} = x^k + t_k d^k`. -/
  x_succ : ∀ k : ℕ, x (k + 1) = x k + t k • d k

/-- Backtracking linesearch rule (`\eqref{defi: tk}`) for an `IRGTrace`: parameters
`β, γ, τ ∈ (0, 1)` where `t k = τ` whenever `d k = 0`, and otherwise `t k = γ ^ m` is the
largest power of `γ` in `{1, γ, γ^2, ...}` achieving sufficient decrease
`f (x k + t d k) ≤ f (x k) - β * t * ‖d k‖ ^ 2`. -/
structure IRGBacktracking {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (tr : IRGTrace f) where
  /-- Sufficient decrease scalar `β ∈ (0, 1)`. -/
  beta : ℝ
  /-- Stepsize reduction factor `γ ∈ (0, 1)`. -/
  gamma : ℝ
  /-- Artificial stepsize `τ ∈ (0, 1)` used on null iterations. -/
  tau : ℝ
  /-- Bounds `0 < β < 1`. -/
  beta_mem : beta ∈ Set.Ioo (0 : ℝ) 1
  /-- Bounds `0 < γ < 1`. -/
  gamma_mem : gamma ∈ Set.Ioo (0 : ℝ) 1
  /-- Bounds `0 < τ < 1`. -/
  tau_mem : tau ∈ Set.Ioo (0 : ℝ) 1
  /-- Artificial stepsize when `d k = 0`. -/
  t_null : ∀ k : ℕ, tr.d k = 0 → tr.t k = tau
  /-- Exact backtracking rule (`\eqref{defi: tk}`) when `d k ≠ 0`. -/
  t_backtrack : ∀ k : ℕ, tr.d k ≠ 0 →
    ∃ m : ℕ, tr.t k = gamma ^ m ∧
      f (tr.x k + tr.t k • tr.d k) ≤ f (tr.x k) - beta * tr.t k * ‖tr.d k‖ ^ 2 ∧
      ∀ j < m, f (tr.x k) - beta * gamma ^ j * ‖tr.d k‖ ^ 2 < f (tr.x k + gamma ^ j • tr.d k)

section NullAndActive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Set of null iterations `\mathcal{N} := {k : ℕ | tr.x (k + 1) = tr.x k}`
(`Definition~\ref{nul iter}`). -/
def nullIter {f : E → ℝ} (tr : IRGTrace f) : Set ℕ :=
  {k : ℕ | tr.x (k + 1) = tr.x k}

/-- Definitional equality unfolding `nullIter`. -/
theorem nullIter_def {f : E → ℝ} (tr : IRGTrace f) :
    nullIter tr = {k : ℕ | tr.x (k + 1) = tr.x k} := by
  rfl

/-- Membership characterization for `nullIter`. -/
@[simp, grind =]
theorem mem_nullIter_iff {f : E → ℝ} {tr : IRGTrace f} {k : ℕ} :
    k ∈ nullIter tr ↔ tr.x (k + 1) = tr.x k := by
  rfl

/-- The `k`-th non-null (active) iteration index `j_k` enumerating `(nullIter tr)ᶜ` in increasing
order when `(nullIter tr)ᶜ` is infinite (`\eqref{z_k}`). -/
noncomputable def activeIdx {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) : ℕ :=
  Nat.nth (fun i ↦ i ∉ nullIter tr) k

/-- Definitional equality unfolding `activeIdx`. -/
theorem activeIdx_def {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) :
    activeIdx tr k = Nat.nth (fun i ↦ i ∉ nullIter tr) k := by
  rfl

/-- The active iterate subsequence `z^k := x^{j_k}` (`\eqref{z_k}`). -/
noncomputable def activeSeq {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) : E :=
  tr.x (activeIdx tr k)

/-- Definitional equality unfolding `activeSeq`. -/
theorem activeSeq_def {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) :
    activeSeq tr k = tr.x (activeIdx tr k) := by
  rfl

/-- Active-step stepsizes `τ_k := t_{j_k}` used in the rate theorems of Section 5. -/
noncomputable def activeStep {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) : ℝ :=
  tr.t (activeIdx tr k)

/-- Definitional equality unfolding `activeStep`. -/
theorem activeStep_def {f : E → ℝ} (tr : IRGTrace f) (k : ℕ) :
    activeStep tr k = tr.t (activeIdx tr k) := by
  rfl

end NullAndActive

end IRGDefinitions

end Papers.arxiv_2204_01806
