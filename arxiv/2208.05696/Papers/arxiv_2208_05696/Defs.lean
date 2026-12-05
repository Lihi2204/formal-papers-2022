/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Core Definitions for $N$-Component Coupled Nonlinear Schrödinger Solitons

Defines soliton component polarities (bright vs. dark), the $N$-component coupled nonlinear
Schrödinger equation (CNLSE), the gauge-shifted CNLSE, the exact dark and bright vector soliton
profiles on canonical `Real.sech` (`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`), and
the algebraic parameter existence system.

## Main declarations

* `Papers.«arxiv-2208.05696».SolitonKind`: Bright vs. dark polarity tag with `sign` (`±1`) and
  `darkIndicator` (`0` or `1`).
* `Papers.«arxiv-2208.05696».IsCNLSESolution`: Exact classical solution predicate for the
  $N$-component CNLSE `i ∂_t ψ_i = -(1/2) ∂_{xx} ψ_i + (∑_j g_{ij} |ψ_j|^2) ψ_i`.
* `Papers.«arxiv-2208.05696».IsShiftedCNLSESolution`: Gauge-transformed CNLSE with subtracted
  dark background densities `|ψ̃_j|^2 - a_j^2 δ_{D,j}`.
* `Papers.«arxiv-2208.05696».bgPhase`, `Papers.«arxiv-2208.05696».brightPhase`,
  `Papers.«arxiv-2208.05696».shiftedSolitonComponent`,
  `Papers.«arxiv-2208.05696».solitonComponent`: Exact dark and bright vector soliton profiles.
* `Papers.«arxiv-2208.05696».IsSolitonParamValid`: Algebraic amplitude–width linear system and
  dark velocity–background relations.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`):
Eq. (`\label{xde}`), Eq. (`\label{shitan}`), the gauge phase transformation
`\psi_i / \tilde{\psi}_i = \mathrm{e}^{\mathrm{i}\theta_i(t)}`, and Eq. (`\label{solution}`).

## Formalization notes

See `Papers.«arxiv-2208.05696».Variational` and `Papers/arxiv-2208.05696/README.md` for the
missing factor of `1/2` in the off-diagonal cross-interaction sum of Eq. (`\label{int}`)
in `vectorletter.tex` (`arXiv:2208.05696v1`, line 70).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2208_05696

/-! ### 1. Auxiliary Hyperbolic Calculus Identities on Canonical `Real.sech` -/

/-- Fundamental hyperbolic identity `Real.sech x ^ 2 + Real.tanh x ^ 2 = 1`. -/
theorem sech_sq_add_tanh_sq (x : ℝ) : Real.sech x ^ 2 + Real.tanh x ^ 2 = 1 := by
  linarith [Real.one_sub_tanh_sq_eq_sech_sq x]

/-- Derivative of `Real.sech^2`: `(d/dx) (sech(x)^2) = -2 * sech(x)^2 * tanh(x)`. -/
theorem hasDerivAt_sech_sq (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sech y ^ 2) (-2 * Real.sech x ^ 2 * Real.tanh x) x := by
  have h := (Real.hasDerivAt_sech x).mul (Real.hasDerivAt_sech x)
  convert h using 1
  · ext y; dsimp; ring
  · ring

/-- Derivative of `Real.tanh` expressed via `Real.sech`: `(d/dx) tanh(x) = sech(x)^2`. -/
theorem hasDerivAt_tanh_sech_sq (x : ℝ) : HasDerivAt Real.tanh (Real.sech x ^ 2) x := by
  have h := Real.hasDerivAt_tanh x
  simpa [Real.sech_def, inv_pow, one_div] using h

/-! ### 2. Soliton Component Polarity -/

/-- Polarity of a vector soliton component: `bright` (`sech`-profile) or `dark` (`tanh`-profile). -/
inductive SolitonKind : Type
  | bright
  | dark
  deriving DecidableEq, Repr

namespace SolitonKind

/-- Algebraic sign `α_i ∈ {+1, -1}` associated with component polarity:
`+1` for bright solitons and `-1` for dark solitons. -/
@[expose] def sign : SolitonKind → ℝ
  | bright => 1
  | dark => -1

/-- Dark-soliton indicator `δ_{D,i} ∈ {0, 1}`: `0` for bright and `1` for dark. -/
@[expose] def darkIndicator : SolitonKind → ℝ
  | bright => 0
  | dark => 1

@[simp]
theorem sign_bright : bright.sign = 1 := rfl

@[simp]
theorem sign_dark : dark.sign = -1 := rfl

@[simp]
theorem darkIndicator_bright : bright.darkIndicator = 0 := rfl

@[simp]
theorem darkIndicator_dark : dark.darkIndicator = 1 := rfl

@[simp]
theorem sign_sq (k : SolitonKind) : k.sign ^ 2 = 1 := by
  cases k <;> norm_num

@[simp]
theorem sign_ne_zero (k : SolitonKind) : k.sign ≠ 0 := by
  cases k <;> norm_num

@[simp]
theorem darkIndicator_sq (k : SolitonKind) : k.darkIndicator ^ 2 = k.darkIndicator := by
  cases k <;> norm_num

@[simp]
theorem one_sub_darkIndicator_eq (k : SolitonKind) :
    |k.darkIndicator - 1| = 1 - k.darkIndicator := by
  cases k <;> norm_num

theorem sign_eq_one_sub_two_mul_darkIndicator (k : SolitonKind) :
    k.sign = 1 - 2 * k.darkIndicator := by
  cases k <;> norm_num

end SolitonKind

/-! ### 3. $N$-Component Coupled Nonlinear Schrödinger Equations -/

/-- Classical solution predicate for the $N$-component coupled nonlinear Schrödinger equation
(CNLSE), Eq. (`\label{xde}`):
`i ∂_t ψ_i(x, t) = -(1/2) ∂_{xx} ψ_i(x, t) + (∑_j g_{ij} |ψ_j(x, t)|^2) ψ_i(x, t)`. -/
def IsCNLSESolution {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin N → ℝ → ℝ → ℂ) : Prop :=
  ∀ (i : Fin N) (x t : ℝ),
    DifferentiableAt ℝ (fun y ↦ ψ i y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ i z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ ψ i x s) t ∧
    Complex.I * deriv (fun s ↦ ψ i x s) t =
      -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ i z t) y) x +
        ((∑ j : Fin N, g i j * Complex.normSq (ψ j x t) : ℝ) : ℂ) * ψ i x t

/-- Gauge-transformed $N$-component CNLSE with subtracted dark background intensities:
`i ∂_t ψ̃_i(x, t) = -(1/2) ∂_{xx} ψ̃_i(x, t) + (∑_j g_{ij} (|ψ̃_j|^2 - a_j^2 δ_{D,j})) ψ̃_i`. -/
def IsShiftedCNLSESolution {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (ψt : Fin N → ℝ → ℝ → ℂ) : Prop :=
  ∀ (i : Fin N) (x t : ℝ),
    DifferentiableAt ℝ (fun y ↦ ψt i y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψt i z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ ψt i x s) t ∧
    Complex.I * deriv (fun s ↦ ψt i x s) t =
      -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψt i z t) y) x +
        ((∑ j : Fin N,
          g i j * (Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator) : ℝ) : ℂ) *
          ψt i x t

/-! ### 4. Exact Vector Soliton Wavefunctions and Parameter Conditions -/

/-- Background phase `θ_i(t) = -(∑_j g_{ij} a_j^2 δ_{D,j}) t` relating `ψ_i` and `ψ̃_i`. -/
noncomputable def bgPhase {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  -(∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator) * t

/-- Total spatiotemporal phase `(1/2)(w^2 + v^2) t + (x - v t) v + θ_i(t)` of a bright soliton
component traveling at velocity `v` with width parameter `w`. -/
noncomputable def brightPhase {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (w v : ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  (1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v + bgPhase g kind a i t

/-- Unshifted `i`-th component soliton profile `ψ̃_i(x, t)` in the moving frame:
* `bright`: `f_i sech(w (x - v t)) exp(i ((1/2)(w^2 + v^2) t + (x - v t) v))`,
* `dark`: `i √(a_i^2 - f_i^2) + f_i tanh(w (x - v t))`. -/
noncomputable def shiftedSolitonComponent (k : SolitonKind) (f_i a_i w v x t : ℝ) : ℂ :=
  match k with
  | .bright =>
      (f_i * Real.sech (w * (x - v * t)) : ℝ) *
        Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v : ℝ) : ℂ))
  | .dark =>
      Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ) +
        (f_i * Real.tanh (w * (x - v * t)) : ℝ)

/-- Exact `i`-th component vector soliton wavefunction `ψ_i(x, t)` of Eq. (`\label{shitan}`):
* `bright`: `f_i sech(w (x - v t)) exp(i ((1/2)(w^2 + v^2) t + (x - v t) v + θ_i(t)))`,
* `dark`: `(i √(a_i^2 - f_i^2) + f_i tanh(w (x - v t))) exp(i θ_i(t))`. -/
noncomputable def solitonComponent {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) (i : Fin N) (x t : ℝ) : ℂ :=
  shiftedSolitonComponent (kind i) (f i) (a i) w v x t *
    Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ))

/-- Definitional unfolding of `bgPhase`. -/
theorem bgPhase_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    bgPhase g kind a i t = -(∑ j : Fin N, g i j * a j ^ 2 * (kind j).darkIndicator) * t := by
  rfl

/-- Definitional unfolding of `brightPhase`. -/
theorem brightPhase_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (w v : ℝ) (i : Fin N) (x t : ℝ) :
    brightPhase g kind a w v i x t =
      (1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v + bgPhase g kind a i t := by
  rfl

@[simp]
theorem shiftedSolitonComponent_bright (f_i a_i w v x t : ℝ) :
    shiftedSolitonComponent .bright f_i a_i w v x t =
      (f_i * Real.sech (w * (x - v * t)) : ℝ) *
        Complex.exp (Complex.I * (((1 / 2) * (w ^ 2 + v ^ 2) * t + (x - v * t) * v : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem shiftedSolitonComponent_dark (f_i a_i w v x t : ℝ) :
    shiftedSolitonComponent .dark f_i a_i w v x t =
      Complex.I * (Real.sqrt (a_i ^ 2 - f_i ^ 2) : ℝ) +
        (f_i * Real.tanh (w * (x - v * t)) : ℝ) := by
  rfl

/-- Bright component expression matching Eq. (`\label{shitan}`). -/
theorem solitonComponent_eq_bright {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) {i : Fin N}
    (hk : kind i = .bright) (x t : ℝ) :
    solitonComponent g kind f a w v i x t =
      (f i * Real.sech (w * (x - v * t)) : ℝ) *
        Complex.exp (Complex.I * (brightPhase g kind a w v i x t : ℂ)) := by
  simp only [solitonComponent, hk, shiftedSolitonComponent_bright, brightPhase_def,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

/-- Dark component expression matching Eq. (`\label{shitan}`). -/
theorem solitonComponent_eq_dark {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) {i : Fin N}
    (hk : kind i = .dark) (x t : ℝ) :
    solitonComponent g kind f a w v i x t =
      (Complex.I * (Real.sqrt (a i ^ 2 - f i ^ 2) : ℝ) +
        (f i * Real.tanh (w * (x - v * t)) : ℝ)) *
        Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ)) := by
  simp only [solitonComponent, hk, shiftedSolitonComponent_dark]

/-- Unfolding equivalence for `IsCNLSESolution`. -/
theorem isCNLSESolution_iff {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin N → ℝ → ℝ → ℂ) :
    IsCNLSESolution g ψ ↔
      ∀ (i : Fin N) (x t : ℝ),
        DifferentiableAt ℝ (fun y ↦ ψ i y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ i z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ψ i x s) t ∧
        Complex.I * deriv (fun s ↦ ψ i x s) t =
          -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ i z t) y) x +
            ((∑ j : Fin N, g i j * Complex.normSq (ψ j x t) : ℝ) : ℂ) * ψ i x t := by
  rfl

/-- Unfolding equivalence for `IsShiftedCNLSESolution`. -/
theorem isShiftedCNLSESolution_iff {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (a : Fin N → ℝ) (ψt : Fin N → ℝ → ℝ → ℂ) :
    IsShiftedCNLSESolution g kind a ψt ↔
      ∀ (i : Fin N) (x t : ℝ),
        DifferentiableAt ℝ (fun y ↦ ψt i y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψt i z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ ψt i x s) t ∧
        Complex.I * deriv (fun s ↦ ψt i x s) t =
          -(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψt i z t) y) x +
            ((∑ j : Fin N,
              g i j * (Complex.normSq (ψt j x t) - a j ^ 2 * (kind j).darkIndicator) : ℝ) : ℂ) *
              ψt i x t := by
  rfl

/-- Definitional unfolding of `solitonComponent`. -/
theorem solitonComponent_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) (i : Fin N) (x t : ℝ) :
    solitonComponent g kind f a w v i x t =
      shiftedSolitonComponent (kind i) (f i) (a i) w v x t *
        Complex.exp (Complex.I * (bgPhase g kind a i t : ℂ)) := by
  rfl

/-- Time-dependent trial bright-component wavefunction `ψ̃_{iB}(x, t)` of Eq. (`\label{shitan}`):
`f_i(t) sech(w_i(t)(x - b(t))) exp(i (ξ_i(t) + (x - b(t)) φ_i(t)))`. -/
noncomputable def trialBrightComponent (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (f_i t * Real.sech (w_i t * (x - b t)) : ℝ) *
    Complex.exp (Complex.I * ((ξ_i t + (x - b t) * φ_i t : ℝ) : ℂ))

/-- Time-dependent trial dark-component wavefunction `ψ̃_{iD}(x, t)` of Eq. (`\label{shitan}`):
`i √(a_i^2 - f_i(t)^2) + f_i(t) tanh(w_i(t)(x - b(t)))`. -/
noncomputable def trialDarkComponent (a_i : ℝ) (f_i w_i b : ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * (Real.sqrt (a_i ^ 2 - f_i t ^ 2) : ℝ) +
    (f_i t * Real.tanh (w_i t * (x - b t)) : ℝ)

/-- Unified time-dependent shifted trial wavefunction `ψ̃_i(x, t)` of Eq. (`\label{shitan}`). -/
noncomputable def trialShiftedSolitonComponent (k : SolitonKind) (a_i : ℝ)
    (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) : ℂ :=
  match k with
  | .bright => trialBrightComponent f_i w_i b ξ_i φ_i x t
  | .dark => trialDarkComponent a_i f_i w_i b x t

theorem trialBrightComponent_def (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) :
    trialBrightComponent f_i w_i b ξ_i φ_i x t =
      (f_i t * Real.sech (w_i t * (x - b t)) : ℝ) *
        Complex.exp (Complex.I * ((ξ_i t + (x - b t) * φ_i t : ℝ) : ℂ)) := by
  unfold trialBrightComponent; rfl

theorem trialDarkComponent_def (a_i : ℝ) (f_i w_i b : ℝ → ℝ) (x t : ℝ) :
    trialDarkComponent a_i f_i w_i b x t =
      Complex.I * (Real.sqrt (a_i ^ 2 - f_i t ^ 2) : ℝ) +
        (f_i t * Real.tanh (w_i t * (x - b t)) : ℝ) := by
  unfold trialDarkComponent; rfl

@[simp]
theorem trialShiftedSolitonComponent_bright (a_i : ℝ) (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) :
    trialShiftedSolitonComponent .bright a_i f_i w_i b ξ_i φ_i x t =
      trialBrightComponent f_i w_i b ξ_i φ_i x t := by
  unfold trialShiftedSolitonComponent; rfl

@[simp]
theorem trialShiftedSolitonComponent_dark (a_i : ℝ) (f_i w_i b ξ_i φ_i : ℝ → ℝ) (x t : ℝ) :
    trialShiftedSolitonComponent .dark a_i f_i w_i b ξ_i φ_i x t =
      trialDarkComponent a_i f_i w_i b x t := by
  unfold trialShiftedSolitonComponent; rfl

theorem trialShiftedSolitonComponent_const_eq (k : SolitonKind) (f_i a_i w v x t : ℝ) :
    trialShiftedSolitonComponent k a_i (fun _ ↦ f_i) (fun _ ↦ w) (fun s ↦ v * s)
      (fun s ↦ (1 / 2) * (w ^ 2 + v ^ 2) * s) (fun _ ↦ v) x t =
      shiftedSolitonComponent k f_i a_i w v x t := by
  cases k
  · rw [trialShiftedSolitonComponent_bright, trialBrightComponent_def,
      shiftedSolitonComponent_bright]
  · rw [trialShiftedSolitonComponent_dark, trialDarkComponent_def,
      shiftedSolitonComponent_dark]

/-- Algebraic existence conditions Eq. (`\label{solution}`) on soliton amplitudes `f_i`,
dark backgrounds `a_i`, common width `w`, and common velocity `v`:
1. `∑_{j=1}^N g_{ij} (α_j f_j^2) + w^2 = 0` for every component `i`, where `α_j = ±1`,
2. For every dark component `i`, `f_i^2 ≤ a_i^2` and `v f_i = w √(a_i^2 - f_i^2)`. -/
def IsSolitonParamValid {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) : Prop :=
  (∀ i : Fin N, ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) + w ^ 2 = 0) ∧
  (∀ i : Fin N, kind i = .dark → f i ^ 2 ≤ a i ^ 2 ∧ v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2))

/-- Unfolding equivalence for `IsSolitonParamValid`. -/
theorem isSolitonParamValid_iff {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v : ℝ) :
    IsSolitonParamValid g kind f a w v ↔
      (∀ i : Fin N, ∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2) + w ^ 2 = 0) ∧
      (∀ i : Fin N, kind i = .dark →
        f i ^ 2 ≤ a i ^ 2 ∧ v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2)) := by
  rfl

end Papers.arxiv_2208_05696
