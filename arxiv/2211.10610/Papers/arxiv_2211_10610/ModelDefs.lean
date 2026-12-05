/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Core Definitions for Single-Field Cosmological Models and Hamilton–Jacobi Formalism

This file defines the canonical phase-space, curve, cosmological ODE, similarity-group, and
Hamilton–Jacobi carriers used throughout the formalization of Calin Iuliu Lazaroiu,
*On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`).

## Main declarations

* `PosReal`, `SmoothPosPotential`, `CosmoPar`: positive reals (`ℝ≥0ˣ`), smooth
  everywhere-positive scalar potentials `Φ : ℝ → ℝ`, and the model parameter space
  `ℝ>0 × Pot(ℝ)`.
* `IsNondegInterval`, `SmoothCurve`: non-degenerate intervals `Int` and the disjoint union
  `C(ℝ) = ⨆ I ∈ Int, C^∞(I, ℝ)`.
* `rescaledHubble`, `cosmoEnergy`, `cosmoKineticEnergy`, `cosmoPotentialEnergy`,
  `cosmoVectorField`, `phaseLift`, `phaseOrbit`: phase-space observables and cosmological semispray.
* `IsCosmoCurve`, `IsCosmoFlowCurve`, `IsRegularCurve`, `IsRegularSubmanifold`, `curveSignature`,
  `speedFn`, `timeParamFn`: cosmological solutions, regular curves, regular phase-space
  submanifolds, signatures, and speed functions.
* `hjThreshold`, `hjRegion`, `hjLocus`, `hjMap`, `IsHJFunction`, `IsRegularHJFunction`,
  `hjPotential`, `IsDeformedHJFunction`: the Hamilton–Jacobi transformation, equation, and
  deformed equation.
* `scaleTransform`, `CosmoSimilarityGroup`, `rhoPar`, `rhoCurve`, `hatRho0`, `hjScaleAction`:
  universal similarity actions.

## Source correspondence

* `single.tex` (`sec:models`, `sec:sim`, `sec:HJ`, `sec:deformed`).

## Formalization Notes

* In Definition of regular Hamilton–Jacobi functions (`single.tex:1653–1659`), the source states
  `H > 2Φ (i.e. H' ≠ 0)` instead of `H > √(2Φ) / M₀`; `IsRegularHJFunction` encodes the true
  regularity condition `H' ≠ 0` (equivalently `H(x) > √(2Φ(x)) / M₀`).
-/

public section

namespace Papers.arxiv_2211_10610

open Set
open scoped ContDiff NNReal

/-! ### 1. Positive reals, non-degenerate intervals, and smooth potentials -/

/-- The multiplicative group `ℝ_{>0}` of strictly positive real numbers (`ℝ≥0ˣ`). -/
abbrev PosReal : Type := ℝ≥0ˣ

/-- Canonical positivity lemma in `ℝ` for `PosReal`. -/
theorem posReal_pos (r : PosReal) : 0 < (r.1 : ℝ) :=
  NNReal.coe_pos.mpr r.zero_lt

/-- Construct a `PosReal` from a positive real. -/
noncomputable def mkPosReal (r : ℝ) (hr : 0 < r) : PosReal :=
  Units.mk0 ⟨r, hr.le⟩ (NNReal.coe_ne_zero.mp hr.ne')

theorem mkPosReal_val (r : ℝ) (hr : 0 < r) : ((mkPosReal r hr).1 : ℝ) = r := by rfl

theorem posReal_one_val : ((1 : PosReal).1 : ℝ) = 1 :=
  NNReal.coe_one

theorem posReal_mul_val (a b : PosReal) :
    ((a * b : PosReal).1 : ℝ) = (a.1 : ℝ) * (b.1 : ℝ) :=
  NNReal.coe_mul a.1 b.1

theorem posReal_inv_val (a : PosReal) : ((a⁻¹ : PosReal).1 : ℝ) = (a.1 : ℝ)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]

theorem posReal_div_val (a b : PosReal) :
    ((a / b : PosReal).1 : ℝ) = (a.1 : ℝ) / (b.1 : ℝ) := by
  rw [Units.val_div_eq_div_val, NNReal.coe_div]

/-- An interval `I ⊂ ℝ` is non-degenerate if it is order-connected (an interval) and has at
least two distinct points. -/
def IsNondegInterval (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I.Nontrivial

theorem isNondegInterval_def (I : Set ℝ) :
    IsNondegInterval I ↔ I.OrdConnected ∧ I.Nontrivial := Iff.rfl

theorem IsNondegInterval.ordConnected {I : Set ℝ} (hI : IsNondegInterval I) :
    I.OrdConnected := hI.1

theorem IsNondegInterval.nontrivial {I : Set ℝ} (hI : IsNondegInterval I) :
    I.Nontrivial := hI.2

theorem IsNondegInterval.nonempty {I : Set ℝ} (hI : IsNondegInterval I) :
    I.Nonempty := hI.2.nonempty

theorem IsNondegInterval.convex {I : Set ℝ} (hI : IsNondegInterval I) :
    Convex ℝ I := convex_iff_ordConnected.mpr hI.1

theorem IsNondegInterval.isPreconnected {I : Set ℝ} (hI : IsNondegInterval I) :
    IsPreconnected I := hI.convex.isPreconnected

theorem IsNondegInterval.uniqueDiffOn {I : Set ℝ} (hI : IsNondegInterval I) :
    UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex hI.convex (hI.convex.nontrivial_iff_nonempty_interior.1 hI.2)

theorem IsNondegInterval.translate {I : Set ℝ} (hI : IsNondegInterval I) (T : ℝ) :
    IsNondegInterval ((fun t ↦ t - T) '' I) := by
  refine ⟨?_, hI.2.image (add_left_injective (-T))⟩
  rw [← convex_iff_ordConnected]
  simpa [sub_eq_add_neg, add_comm] using hI.convex.translate (-T)

theorem IsNondegInterval.smul {I : Set ℝ} (hI : IsNondegInterval I) {ε : ℝ} (hε : 0 < ε) :
    IsNondegInterval ((fun t ↦ ε * t) '' I) := by
  refine ⟨⟨?_⟩, hI.2.image (mul_right_injective₀ hε.ne')⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hz1, hz2⟩
  refine ⟨z / ε, hI.1.out hx hy ⟨?_, ?_⟩, mul_div_cancel₀ z hε.ne'⟩
  · exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hz1)
  · exact (div_le_iff₀ hε).mpr (by simpa [mul_comm] using hz2)

/-- Predicate for a smooth, everywhere strictly positive scalar potential `Φ : ℝ → ℝ`. -/
def IsSmoothPosPotential (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ ∀ x : ℝ, 0 < Φ x

theorem isSmoothPosPotential_def (Φ : ℝ → ℝ) :
    IsSmoothPosPotential Φ ↔ ContDiff ℝ ∞ Φ ∧ ∀ x : ℝ, 0 < Φ x := Iff.rfl

theorem IsSmoothPosPotential.contDiff {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    ContDiff ℝ ∞ Φ := hΦ.1

theorem IsSmoothPosPotential.pos {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) (x : ℝ) :
    0 < Φ x := hΦ.2 x

theorem IsSmoothPosPotential.ne_zero {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) (x : ℝ) :
    Φ x ≠ 0 := (hΦ.pos x).ne'

/-- The set `Pot(ℝ)` of smooth strictly positive scalar potentials on `ℝ`. -/
abbrev SmoothPosPotential : Type := { Φ : ℝ → ℝ // IsSmoothPosPotential Φ }

/-- The parameter space `Par = ℝ_{>0} × Pot(ℝ)` of single-field cosmological models `(M₀, Φ)`. -/
abbrev CosmoPar : Type := PosReal × SmoothPosPotential

/-- A smooth curve `φ : I → ℝ` defined on a non-degenerate interval `I ⊂ ℝ`, representing an
element of `C(ℝ) = ⨆ I ∈ Int, C^∞(I, ℝ)`. -/
@[ext]
structure SmoothCurve where
  /-- Domain interval of the curve. -/
  interval : Set ℝ
  /-- Proof that the domain interval is non-degenerate. -/
  nondeg : IsNondegInterval interval
  /-- Underlying real-valued function, extended by `0` outside `interval` for calculus APIs. -/
  toFun : ℝ → ℝ
  /-- Normalization outside `interval` to ensure canonical extensionality. -/
  eq_zero_off : ∀ t, t ∉ interval → toFun t = 0
  /-- Smoothness on `interval`. -/
  smooth : ContDiffOn ℝ ∞ toFun interval

instance : CoeFun SmoothCurve (fun _ ↦ ℝ → ℝ) := ⟨SmoothCurve.toFun⟩

/-- Construct a `SmoothCurve` from an arbitrary function `φ : ℝ → ℝ` smooth on `I`. -/
noncomputable def SmoothCurve.ofContDiffOn {I : Set ℝ} (hI : IsNondegInterval I)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I) : SmoothCurve where
  interval := I
  nondeg := hI
  toFun t := by classical exact if t ∈ I then φ t else 0
  eq_zero_off t ht := by classical exact ite_eq_right ht
  smooth := hφ.congr fun t ht ↦ by classical exact ite_eq_left ht

@[simp]
theorem SmoothCurve.ofContDiffOn_interval {I : Set ℝ} (hI : IsNondegInterval I)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I) :
    (SmoothCurve.ofContDiffOn hI φ hφ).interval = I := by rfl

@[simp]
theorem SmoothCurve.ofContDiffOn_apply {I : Set ℝ} (hI : IsNondegInterval I)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I) {t : ℝ} (ht : t ∈ I) :
    SmoothCurve.ofContDiffOn hI φ hφ t = φ t := by
  classical exact ite_eq_left ht

theorem SmoothCurve.ofContDiffOn_eq_zero_of_notMem {I : Set ℝ} (hI : IsNondegInterval I)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ ∞ φ I) {t : ℝ} (ht : t ∉ I) :
    SmoothCurve.ofContDiffOn hI φ hφ t = 0 := by
  classical exact ite_eq_right ht

/-- Predicate expressing that a `SmoothCurve` is pointed (`0 ∈ I`). -/
def SmoothCurve.IsPointed (γ : SmoothCurve) : Prop := (0 : ℝ) ∈ γ.interval

theorem SmoothCurve.isPointed_def (γ : SmoothCurve) :
    γ.IsPointed ↔ (0 : ℝ) ∈ γ.interval := Iff.rfl

/-- The `T`-translate `φ^T` on `I - T` defined by `φ^T(t) = φ(t + T)`. -/
noncomputable def SmoothCurve.translate (T : ℝ) (γ : SmoothCurve) : SmoothCurve :=
  SmoothCurve.ofContDiffOn (γ.nondeg.translate T) (fun t ↦ γ (t + T)) <| by
    have hmap : MapsTo (fun t ↦ t + T) ((fun s ↦ s - T) '' γ.interval) γ.interval := by
      rintro t ⟨s, hs, rfl⟩
      simpa using hs
    exact γ.smooth.comp (contDiff_id.add contDiff_const).contDiffOn hmap

@[simp]
theorem SmoothCurve.translate_interval (T : ℝ) (γ : SmoothCurve) :
    (γ.translate T).interval = (fun s ↦ s - T) '' γ.interval := by rfl

theorem SmoothCurve.translate_apply (T : ℝ) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (γ.translate T).interval) :
    γ.translate T t = γ (t + T) :=
  SmoothCurve.ofContDiffOn_apply _ _ _ ht

theorem SmoothCurve.translate_eq_zero_of_notMem (T : ℝ) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∉ (γ.translate T).interval) :
    γ.translate T t = 0 :=
  (γ.translate T).eq_zero_off t ht

/-! ### 2. Phase space, Hubble function, and cosmological ODEs -/

/-- The zero section `Z = ℝ × {0} ⊂ ℝ²` of phase space. -/
def zeroSection : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 = 0 }

@[simp]
theorem mem_zeroSection_iff (p : ℝ × ℝ) : p ∈ zeroSection ↔ p.2 = 0 := Iff.rfl

/-- The open upper sheet `T⁺ = {(x, v) ∈ ℝ² | v > 0}` of the slit tangent bundle. -/
def upperSheet : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 }

/-- The open lower sheet `T⁻ = {(x, v) ∈ ℝ² | v < 0}` of the slit tangent bundle. -/
def lowerSheet : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 < 0 }

@[simp]
theorem mem_upperSheet_iff (p : ℝ × ℝ) : p ∈ upperSheet ↔ 0 < p.2 := Iff.rfl

@[simp]
theorem mem_lowerSheet_iff (p : ℝ × ℝ) : p ∈ lowerSheet ↔ p.2 < 0 := Iff.rfl

/-- The sheet corresponding to a sign `ζ : ℤ` (`T⁺` for `ζ = 1`, `T⁻` for `ζ = -1`). -/
def signedSheet (ζ : ℝ) : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < ζ * p.2 }

@[simp]
theorem mem_signedSheet_iff (ζ : ℝ) (p : ℝ × ℝ) : p ∈ signedSheet ζ ↔ 0 < ζ * p.2 := Iff.rfl

/-- The rescaled Planck mass `M₀ = M * √(2/3)`. -/
noncomputable def rescaledPlanckMass (M : ℝ) : ℝ := M * Real.sqrt (2 / 3)

theorem rescaledPlanckMass_def (M : ℝ) :
    rescaledPlanckMass M = M * Real.sqrt (2 / 3) := by rfl

theorem rescaledPlanckMass_sq (M : ℝ) :
    rescaledPlanckMass M ^ 2 = (2 / 3 : ℝ) * M ^ 2 := by
  rw [rescaledPlanckMass_def, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The rescaled Hubble function `H(x, v) = (1 / M₀) * √(v² + 2 Φ(x))`. -/
noncomputable def rescaledHubble (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀

theorem rescaledHubble_def (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledHubble M₀ Φ p = Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀ := by rfl

@[simp]
theorem rescaledHubble_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    rescaledHubble M₀ Φ (x, v) = Real.sqrt (v ^ 2 + 2 * Φ x) / M₀ := by rfl

theorem rescaledHubble_pos {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x)
    (p : ℝ × ℝ) : 0 < rescaledHubble M₀ Φ p := by
  rw [rescaledHubble_def]
  exact div_pos (Real.sqrt_pos.mpr (by linarith [sq_nonneg p.2, hΦ p.1])) hM₀

/-- The cosmological kinetic energy `E_kin(x, v) = (1 / 2) * v²`. -/
noncomputable def cosmoKineticEnergy (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * p.2 ^ 2

theorem cosmoKineticEnergy_def (p : ℝ × ℝ) :
    cosmoKineticEnergy p = (1 / 2 : ℝ) * p.2 ^ 2 := by rfl

@[simp]
theorem cosmoKineticEnergy_apply (x v : ℝ) :
    cosmoKineticEnergy (x, v) = (1 / 2 : ℝ) * v ^ 2 := by rfl

/-- The cosmological potential energy `E_pot(x, v) = Φ(x)`. -/
def cosmoPotentialEnergy (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Φ p.1

theorem cosmoPotentialEnergy_def (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    cosmoPotentialEnergy Φ p = Φ p.1 := by rfl

@[simp]
theorem cosmoPotentialEnergy_apply (Φ : ℝ → ℝ) (x v : ℝ) :
    cosmoPotentialEnergy Φ (x, v) = Φ x := by rfl

/-- The cosmological energy function `E(x, v) = (1 / 2) * v² + Φ(x)`. -/
noncomputable def cosmoEnergy (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * p.2 ^ 2 + Φ p.1

theorem cosmoEnergy_def (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    cosmoEnergy Φ p = (1 / 2 : ℝ) * p.2 ^ 2 + Φ p.1 := by rfl

@[simp]
theorem cosmoEnergy_apply (Φ : ℝ → ℝ) (x v : ℝ) :
    cosmoEnergy Φ (x, v) = (1 / 2 : ℝ) * v ^ 2 + Φ x := by rfl

/-- The cosmological semispray vector field `S(x, v) = (v, -H(x, v) v - Φ'(x))`. -/
noncomputable def cosmoVectorField (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -rescaledHubble M₀ Φ p * p.2 - deriv Φ p.1)

theorem cosmoVectorField_def (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    cosmoVectorField M₀ Φ p = (p.2, -rescaledHubble M₀ Φ p * p.2 - deriv Φ p.1) := by rfl

@[simp]
theorem cosmoVectorField_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    cosmoVectorField M₀ Φ (x, v) = (v, -rescaledHubble M₀ Φ (x, v) * v - deriv Φ x) := by rfl

/-- The canonical phase space lift `c(φ)(t) = (φ(t), φ'(t))` along an interval `I`. -/
noncomputable def phaseLift (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : ℝ × ℝ :=
  (φ t, derivWithin φ I t)

theorem phaseLift_def (φ : ℝ → ℝ) (I : Set ℝ) :
    phaseLift φ I = fun t ↦ (φ t, derivWithin φ I t) := by rfl

@[simp]
theorem phaseLift_apply (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    phaseLift φ I t = (φ t, derivWithin φ I t) := by rfl

/-- The phase space manifold `O_φ = c(φ)(I) ⊂ ℝ²`. -/
noncomputable def phaseOrbit (φ : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  phaseLift φ I '' I

theorem phaseOrbit_def (φ : ℝ → ℝ) (I : Set ℝ) :
    phaseOrbit φ I = phaseLift φ I '' I := by rfl

@[simp]
theorem mem_phaseOrbit_iff (φ : ℝ → ℝ) (I : Set ℝ) (p : ℝ × ℝ) :
    p ∈ phaseOrbit φ I ↔ ∃ t ∈ I, phaseLift φ I t = p := Iff.rfl

/-- The dynamical reduction `F_φ(t) = F(φ(t), φ'(t))` of a basic observable `F : ℝ² → ℝ`. -/
noncomputable def dynamicalReduction (F : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : ℝ :=
  F (phaseLift φ I t)

theorem dynamicalReduction_def (F : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (I : Set ℝ) :
    dynamicalReduction F φ I = fun t ↦ F (phaseLift φ I t) := by rfl

@[simp]
theorem dynamicalReduction_apply (F : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    dynamicalReduction F φ I t = F (φ t, derivWithin φ I t) := by rfl

/-- A curve `φ : I → ℝ` satisfies the cosmological equation if `I` is a non-degenerate interval,
`φ` is smooth on `I`, and `φ''(t) + H(φ(t), φ'(t)) φ'(t) + Φ'(φ(t)) = 0` for all `t ∈ I`. -/
def IsCosmoCurve (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧
    ∀ t ∈ I,
      derivWithin (derivWithin φ I) I t +
        rescaledHubble M₀ Φ (φ t, derivWithin φ I t) * derivWithin φ I t +
        deriv Φ (φ t) = 0

theorem isCosmoCurve_def (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    IsCosmoCurve M₀ Φ I φ ↔
      IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧
      ∀ t ∈ I,
        derivWithin (derivWithin φ I) I t +
          rescaledHubble M₀ Φ (φ t, derivWithin φ I t) * derivWithin φ I t +
          deriv Φ (φ t) = 0 := Iff.rfl

/-- An integral curve `γ : I → ℝ²` of the cosmological vector field `S`. -/
def IsCosmoFlowCurve (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsNondegInterval I ∧ ContDiffOn ℝ ∞ γ I ∧
    ∀ t ∈ I, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ t)) I t

theorem isCosmoFlowCurve_def (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsCosmoFlowCurve M₀ Φ I γ ↔
      IsNondegInterval I ∧ ContDiffOn ℝ ∞ γ I ∧
        ∀ t ∈ I, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ t)) I t := Iff.rfl

/-- The set of singular times `I_sing = {t ∈ I | φ'(t) = 0}` of a curve `φ` on `I`. -/
def singularTimes (φ : ℝ → ℝ) (I : Set ℝ) : Set ℝ :=
  { t ∈ I | derivWithin φ I t = 0 }

theorem singularTimes_def (φ : ℝ → ℝ) (I : Set ℝ) :
    singularTimes φ I = { t ∈ I | derivWithin φ I t = 0 } := by rfl

@[simp]
theorem mem_singularTimes_iff (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    t ∈ singularTimes φ I ↔ t ∈ I ∧ derivWithin φ I t = 0 := Iff.rfl

/-- The set of regular times `I_reg = I \ I_sing` of a curve `φ` on `I`. -/
def regularTimes (φ : ℝ → ℝ) (I : Set ℝ) : Set ℝ :=
  { t ∈ I | derivWithin φ I t ≠ 0 }

theorem regularTimes_def (φ : ℝ → ℝ) (I : Set ℝ) :
    regularTimes φ I = { t ∈ I | derivWithin φ I t ≠ 0 } := by rfl

@[simp]
theorem mem_regularTimes_iff (φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    t ∈ regularTimes φ I ↔ t ∈ I ∧ derivWithin φ I t ≠ 0 := Iff.rfl

/-- The critical set `Crit Φ = {x ∈ ℝ | Φ'(x) = 0}` of the scalar potential `Φ`. -/
def critSet (Φ : ℝ → ℝ) : Set ℝ := { x : ℝ | deriv Φ x = 0 }

theorem critSet_def (Φ : ℝ → ℝ) :
    critSet Φ = { x : ℝ | deriv Φ x = 0 } := by rfl

@[simp]
theorem mem_critSet_iff (Φ : ℝ → ℝ) (x : ℝ) :
    x ∈ critSet Φ ↔ deriv Φ x = 0 := Iff.rfl

/-- The noncritical set `Noncrit Φ = ℝ \ Crit Φ`. -/
def noncritSet (Φ : ℝ → ℝ) : Set ℝ := { x : ℝ | deriv Φ x ≠ 0 }

theorem noncritSet_def (Φ : ℝ → ℝ) :
    noncritSet Φ = { x : ℝ | deriv Φ x ≠ 0 } := by rfl

@[simp]
theorem mem_noncritSet_iff (Φ : ℝ → ℝ) (x : ℝ) :
    x ∈ noncritSet Φ ↔ deriv Φ x ≠ 0 := Iff.rfl

/-- The set of critical times `I_crit = {t ∈ I | φ(t) ∈ Crit Φ}`. -/
def criticalTimes (Φ φ : ℝ → ℝ) (I : Set ℝ) : Set ℝ :=
  { t ∈ I | φ t ∈ critSet Φ }

theorem criticalTimes_def (Φ φ : ℝ → ℝ) (I : Set ℝ) :
    criticalTimes Φ φ I = { t ∈ I | φ t ∈ critSet Φ } := by rfl

@[simp]
theorem mem_criticalTimes_iff (Φ φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    t ∈ criticalTimes Φ φ I ↔ t ∈ I ∧ φ t ∈ critSet Φ := Iff.rfl

/-- The set of noncritical times `I_noncrit = I \ I_crit`. -/
def noncriticalTimes (Φ φ : ℝ → ℝ) (I : Set ℝ) : Set ℝ :=
  { t ∈ I | φ t ∉ critSet Φ }

theorem noncriticalTimes_def (Φ φ : ℝ → ℝ) (I : Set ℝ) :
    noncriticalTimes Φ φ I = { t ∈ I | φ t ∉ critSet Φ } := by rfl

@[simp]
theorem mem_noncriticalTimes_iff (Φ φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    t ∈ noncriticalTimes Φ φ I ↔ t ∈ I ∧ φ t ∉ critSet Φ := Iff.rfl

/-- A curve `φ : I → ℝ` is regular if `I` is a non-degenerate interval, `φ` is smooth on `I`,
and `φ'(t) ≠ 0` for all `t ∈ I`. -/
def IsRegularCurve (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧ ∀ t ∈ I, derivWithin φ I t ≠ 0

theorem isRegularCurve_def (I : Set ℝ) (φ : ℝ → ℝ) :
    IsRegularCurve I φ ↔
      IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧ ∀ t ∈ I, derivWithin φ I t ≠ 0 := Iff.rfl

/-- A phase-space curve `γ : I → ℝ²` is regular if `I` is non-degenerate, `γ` is smooth on `I`,
and `γ(t) ∉ Z` (i.e. `(γ t).2 ≠ 0`) for all `t ∈ I`. -/
def IsRegularPhaseCurve (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsNondegInterval I ∧ ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, (γ t).2 ≠ 0

theorem isRegularPhaseCurve_def (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsRegularPhaseCurve I γ ↔
      IsNondegInterval I ∧ ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, (γ t).2 ≠ 0 := Iff.rfl

/-- A regular phase-space submanifold `O ⊂ ℝ²` is a connected `C^∞` 1-dimensional manifold with
boundary smoothly embedded into `ℝ²` that is disjoint from the zero section `Z = ℝ × {0}`. -/
def IsRegularSubmanifold (O : Set (ℝ × ℝ)) : Prop :=
  (∃ (_ : ChartedSpace (EuclideanHalfSpace 1) O),
    IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ O ∧
      Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
        (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (Subtype.val : O → ℝ × ℝ)) ∧
    IsConnected O ∧ Disjoint O zeroSection

theorem isRegularSubmanifold_def (O : Set (ℝ × ℝ)) :
    IsRegularSubmanifold O ↔
      (∃ (_ : ChartedSpace (EuclideanHalfSpace 1) O),
        IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ O ∧
          Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
            (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (Subtype.val : O → ℝ × ℝ)) ∧
        IsConnected O ∧ Disjoint O zeroSection := Iff.rfl

/-- The signature `ζ_φ ∈ {-1, 1}` of a regular curve, given by the sign of `φ'` at any point of
`I` (chosen via `Classical.arbitrary` on `I`, proven constant on `I`). -/
noncomputable def curveSignature (I : Set ℝ) (φ : ℝ → ℝ) : ℝ :=
  by classical
    exact if h : I.Nonempty then
      if 0 < derivWithin φ I h.some then 1 else -1
    else 1

theorem curveSignature_of_nonempty {I : Set ℝ} {φ : ℝ → ℝ} (hI : I.Nonempty) :
    curveSignature I φ =
      by classical exact if 0 < derivWithin φ I hI.some then 1 else -1 := by
  classical
  unfold curveSignature
  exact dite_eq_left hI

theorem curveSignature_of_empty {I : Set ℝ} {φ : ℝ → ℝ} (hI : ¬ I.Nonempty) :
    curveSignature I φ = 1 := by
  classical
  unfold curveSignature
  exact dite_eq_right hI

theorem curveSignature_eq_one_or_neg_one (I : Set ℝ) (φ : ℝ → ℝ) :
    curveSignature I φ = 1 ∨ curveSignature I φ = -1 := by
  classical
  unfold curveSignature
  split_ifs <;> simp

/-- The inverse time parameterization `t_φ : φ(I) → ℝ` of a regular curve `φ` on `I`. -/
noncomputable def timeParamFn (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.invFunOn φ I x

theorem timeParamFn_def (I : Set ℝ) (φ : ℝ → ℝ) :
    timeParamFn I φ = Function.invFunOn φ I := by rfl

@[simp]
theorem timeParamFn_apply (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    timeParamFn I φ x = Function.invFunOn φ I x := by rfl

/-- The speed function `v_φ = φ' ∘ t_φ` on `J = φ(I)` for a regular curve `φ` on `I`. -/
noncomputable def speedFn (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin φ I (timeParamFn I φ x)

theorem speedFn_def (I : Set ℝ) (φ : ℝ → ℝ) :
    speedFn I φ = fun x ↦ derivWithin φ I (timeParamFn I φ x) := by rfl

@[simp]
theorem speedFn_apply (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    speedFn I φ x = derivWithin φ I (timeParamFn I φ x) := by rfl

/-! ### 3. Hamilton–Jacobi transformation, equation, and deformed equation -/

/-- The Hamilton–Jacobi threshold function `H₀(x) = √(2 Φ(x)) / M₀`. -/
noncomputable def hjThreshold (M₀ : ℝ) (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * Φ x) / M₀

theorem hjThreshold_def (M₀ : ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    hjThreshold M₀ Φ x = Real.sqrt (2 * Φ x) / M₀ := by rfl

theorem hjThreshold_pos {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x) (x : ℝ) :
    0 < hjThreshold M₀ Φ x :=
  div_pos (Real.sqrt_pos.mpr (by linarith [hΦ x])) hM₀

/-- The leading classical effective potential `V₀(x) = M₀² H₀(x) = M₀ √(2 Φ(x))`. -/
noncomputable def leadingEffPotential (M₀ : ℝ) (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  M₀ * Real.sqrt (2 * Φ x)

theorem leadingEffPotential_def (M₀ : ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    leadingEffPotential M₀ Φ x = M₀ * Real.sqrt (2 * Φ x) := by rfl

theorem leadingEffPotential_eq_mul_hjThreshold {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (Φ : ℝ → ℝ) (x : ℝ) :
    leadingEffPotential M₀ Φ x = M₀ ^ 2 * hjThreshold M₀ Φ x := by
  rw [leadingEffPotential_def, hjThreshold_def]
  field_simp

/-- The Hamilton–Jacobi region `U = {(x, h) ∈ ℝ × ℝ_{>0} | h ≥ √(2 Φ(x)) / M₀}`. -/
def hjRegion (M₀ : ℝ) (Φ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 < p.2 ∧ hjThreshold M₀ Φ p.1 ≤ p.2 }

theorem hjRegion_def (M₀ : ℝ) (Φ : ℝ → ℝ) :
    hjRegion M₀ Φ = { p : ℝ × ℝ | 0 < p.2 ∧ hjThreshold M₀ Φ p.1 ≤ p.2 } := by rfl

@[simp]
theorem mem_hjRegion_iff (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ hjRegion M₀ Φ ↔ 0 < p.2 ∧ hjThreshold M₀ Φ p.1 ≤ p.2 := Iff.rfl

/-- The Hamilton–Jacobi locus `B = ∂U = graph(H₀)`. -/
def hjLocus (M₀ : ℝ) (Φ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.2 = hjThreshold M₀ Φ p.1 }

theorem hjLocus_def (M₀ : ℝ) (Φ : ℝ → ℝ) :
    hjLocus M₀ Φ = { p : ℝ × ℝ | p.2 = hjThreshold M₀ Φ p.1 } := by rfl

@[simp]
theorem mem_hjLocus_iff (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ hjLocus M₀ Φ ↔ p.2 = hjThreshold M₀ Φ p.1 := Iff.rfl

/-- The Hamilton–Jacobi transformation `h : ℝ² → ℝ²`, `h(x, v) = (x, H(x, v))`. -/
noncomputable def hjMap (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, rescaledHubble M₀ Φ p)

theorem hjMap_def (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    hjMap M₀ Φ p = (p.1, rescaledHubble M₀ Φ p) := by rfl

@[simp]
theorem hjMap_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    hjMap M₀ Φ (x, v) = (x, rescaledHubble M₀ Φ (x, v)) := by rfl

/-- The `H`-function `H_O(x) = H(x, v_O(x))` of a regular submanifold given by speed `v`. -/
noncomputable def hjFnOfSpeed (M₀ : ℝ) (Φ v : ℝ → ℝ) (x : ℝ) : ℝ :=
  rescaledHubble M₀ Φ (x, v x)

theorem hjFnOfSpeed_def (M₀ : ℝ) (Φ v : ℝ → ℝ) :
    hjFnOfSpeed M₀ Φ v = fun x ↦ rescaledHubble M₀ Φ (x, v x) := by rfl

@[simp]
theorem hjFnOfSpeed_apply (M₀ : ℝ) (Φ v : ℝ → ℝ) (x : ℝ) :
    hjFnOfSpeed M₀ Φ v x = rescaledHubble M₀ Φ (x, v x) := by rfl

/-- The `H`-function `H_φ = H_φ ∘ t_φ` of a regular curve `φ` on `I`. -/
noncomputable def hjFnOfCurve (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjFnOfSpeed M₀ Φ (speedFn I φ) x

theorem hjFnOfCurve_def (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    hjFnOfCurve M₀ Φ I φ = hjFnOfSpeed M₀ Φ (speedFn I φ) := by rfl

@[simp]
theorem hjFnOfCurve_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    hjFnOfCurve M₀ Φ I φ x = hjFnOfSpeed M₀ Φ (speedFn I φ) x := by rfl

/-- A `C^1` positive function `H : J → ℝ_{>0}` on a non-degenerate interval `J` satisfies the
Hamilton–Jacobi equation `H(x) = √(M₀² H'(x)² + 2 Φ(x) / M₀²)`. -/
def IsHJFunction (M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsNondegInterval J ∧ ContDiffOn ℝ 1 H J ∧ (∀ x ∈ J, 0 < H x) ∧
    ∀ x ∈ J, H x = Real.sqrt (M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2)

theorem isHJFunction_def (M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsHJFunction M₀ Φ J H ↔
      IsNondegInterval J ∧ ContDiffOn ℝ 1 H J ∧ (∀ x ∈ J, 0 < H x) ∧
        ∀ x ∈ J, H x = Real.sqrt (M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2) :=
  Iff.rfl

/-- A Hamilton–Jacobi function `H : J → ℝ_{>0}` is regular if `H'(x) ≠ 0` on `J` (equivalently
`H(x) > √(2 Φ(x)) / M₀`, correcting the typographical `H > 2Φ` in `single.tex:1655`). -/
def IsRegularHJFunction (M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsHJFunction M₀ Φ J H ∧ ∀ x ∈ J, derivWithin H J x ≠ 0

theorem isRegularHJFunction_def (M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsRegularHJFunction M₀ Φ J H ↔ IsHJFunction M₀ Φ J H ∧ ∀ x ∈ J, derivWithin H J x ≠ 0 :=
  Iff.rfl

/-- The signed Hamilton–Jacobi equation with signature `ξ ∈ {-1, 1}`:
`H'(x) = (ξ / M₀) √(H(x)² - 2 Φ(x) / M₀²)`. -/
def IsSignedHJFunction (M₀ : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) (J : Set ℝ) (H : ℝ → ℝ) : Prop :=
  (ξ = 1 ∨ ξ = -1) ∧ IsNondegInterval J ∧ ContDiffOn ℝ 1 H J ∧ (∀ x ∈ J, 0 < H x) ∧
    ∀ x ∈ J, derivWithin H J x = (ξ / M₀) * Real.sqrt (H x ^ 2 - 2 * Φ x / M₀ ^ 2)

theorem isSignedHJFunction_def (M₀ : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsSignedHJFunction M₀ Φ ξ J H ↔
      (ξ = 1 ∨ ξ = -1) ∧ IsNondegInterval J ∧ ContDiffOn ℝ 1 H J ∧ (∀ x ∈ J, 0 < H x) ∧
        ∀ x ∈ J, derivWithin H J x = (ξ / M₀) * Real.sqrt (H x ^ 2 - 2 * Φ x / M₀ ^ 2) :=
  Iff.rfl

/-- The Hamilton–Jacobi potential `V_O(x) = M₀² H(x)` associated to an `H`-function. -/
def hjPotential (M₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := M₀ ^ 2 * H x

theorem hjPotential_def (M₀ : ℝ) (H : ℝ → ℝ) :
    hjPotential M₀ H = fun x ↦ M₀ ^ 2 * H x := by rfl

@[simp]
theorem hjPotential_apply (M₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    hjPotential M₀ H x = M₀ ^ 2 * H x := by rfl

/-- A positive smooth/C¹ function `u : J → ℝ_{>0}` satisfies the `ε`-deformed Hamilton–Jacobi
equation of `(M₀, Φ)` if `u(x) = √(ε² M₀² u'(x)² + 2 Φ(x) / M₀²)`. -/
def IsDeformedHJFunction (ε M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (u : ℝ → ℝ) : Prop :=
  IsNondegInterval J ∧ ContDiffOn ℝ 1 u J ∧ (∀ x ∈ J, 0 < u x) ∧
    ∀ x ∈ J, u x = Real.sqrt (ε ^ 2 * M₀ ^ 2 * derivWithin u J x ^ 2 + 2 * Φ x / M₀ ^ 2)

theorem isDeformedHJFunction_def (ε M₀ : ℝ) (Φ : ℝ → ℝ) (J : Set ℝ) (u : ℝ → ℝ) :
    IsDeformedHJFunction ε M₀ Φ J u ↔
      IsNondegInterval J ∧ ContDiffOn ℝ 1 u J ∧ (∀ x ∈ J, 0 < u x) ∧
        ∀ x ∈ J,
          u x = Real.sqrt (ε ^ 2 * M₀ ^ 2 * derivWithin u J x ^ 2 + 2 * Φ x / M₀ ^ 2) :=
  Iff.rfl

/-! ### 4. Scale transforms and universal similarity actions -/

/-- The `ε`-scale transform of a function `f : ℝ → ℝ`, given by `f_ε(t) = f(t / ε)`. -/
noncomputable def scaleFun (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t / ε)

theorem scaleFun_def (ε : ℝ) (f : ℝ → ℝ) : scaleFun ε f = fun t ↦ f (t / ε) := by rfl

@[simp]
theorem scaleFun_apply (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : scaleFun ε f t = f (t / ε) := by rfl

/-- The `ε`-scale transform `f_ε` of a `SmoothCurve` on `ε I`. -/
noncomputable def scaleTransform (ε : PosReal) (γ : SmoothCurve) : SmoothCurve :=
  SmoothCurve.ofContDiffOn (γ.nondeg.smul (posReal_pos ε)) (scaleFun (ε.1 : ℝ) γ) <| by
    have hmap : MapsTo (fun t ↦ t / (ε.1 : ℝ))
        ((fun s ↦ (ε.1 : ℝ) * s) '' γ.interval) γ.interval := by
      rintro t ⟨s, hs, rfl⟩
      simpa [mul_div_cancel_left₀ _ (posReal_pos ε).ne'] using hs
    exact γ.smooth.comp (contDiff_id.div_const (ε.1 : ℝ)).contDiffOn hmap

@[simp]
theorem scaleTransform_interval (ε : PosReal) (γ : SmoothCurve) :
    (scaleTransform ε γ).interval = (fun s ↦ (ε.1 : ℝ) * s) '' γ.interval := by rfl

theorem scaleTransform_apply (ε : PosReal) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (scaleTransform ε γ).interval) :
    scaleTransform ε γ t = γ (t / (ε.1 : ℝ)) :=
  SmoothCurve.ofContDiffOn_apply _ _ _ ht

theorem scaleTransform_eq_zero_of_notMem (ε : PosReal) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∉ (scaleTransform ε γ).interval) :
    scaleTransform ε γ t = 0 :=
  (scaleTransform ε γ).eq_zero_off t ht

/-- Scale transform of a smooth positive potential `Φ_ε(x) = Φ(x / ε)`. -/
noncomputable def scalePot (ε : PosReal) (Φ : SmoothPosPotential) : SmoothPosPotential :=
  ⟨scaleFun (ε.1 : ℝ) Φ.1,
    Φ.2.contDiff.comp (contDiff_id.div_const (ε.1 : ℝ)),
    fun x ↦ Φ.2.pos (x / (ε.1 : ℝ))⟩

@[simp]
theorem scalePot_apply (ε : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (scalePot ε Φ).1 x = Φ.1 (x / (ε.1 : ℝ)) := by rfl

/-- The cosmological similarity group `T = ℝ_{>0} × ℝ_{>0}`. -/
abbrev CosmoSimilarityGroup : Type := PosReal × PosReal

/-- Positive square root on `PosReal`. -/
noncomputable def posRealSqrt (r : PosReal) : PosReal :=
  mkPosReal (Real.sqrt (r.1 : ℝ)) (Real.sqrt_pos.mpr (posReal_pos r))

theorem posRealSqrt_val (r : PosReal) : ((posRealSqrt r).1 : ℝ) = Real.sqrt (r.1 : ℝ) := by rfl

theorem posRealSqrt_sq (r : PosReal) : posRealSqrt r * posRealSqrt r = r := by
  apply Units.ext
  apply NNReal.coe_injective
  rw [Units.val_mul, NNReal.coe_mul]
  exact Real.mul_self_sqrt (posReal_pos r).le

/-- Parameter action `ρ_par(λ, ε)(M₀, Φ) = (λ^{1/2} M₀, (λ / ε²) Φ_{λ^{1/2}})`. -/
noncomputable def rhoPar (g : CosmoSimilarityGroup) (p : CosmoPar) : CosmoPar :=
  (posRealSqrt g.1 * p.1,
    ⟨fun x ↦ ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 (x / Real.sqrt (g.1.1 : ℝ)),
      contDiff_const.mul (p.2.2.contDiff.comp (contDiff_id.div_const _)),
      fun _ ↦ mul_pos (div_pos (posReal_pos g.1) (sq_pos_of_pos (posReal_pos g.2)))
        (p.2.2.pos _)⟩)

@[simp]
theorem rhoPar_fst (g : CosmoSimilarityGroup) (p : CosmoPar) :
    (rhoPar g p).1 = posRealSqrt g.1 * p.1 := by rfl

@[simp]
theorem rhoPar_snd_apply (g : CosmoSimilarityGroup) (p : CosmoPar) (x : ℝ) :
    (rhoPar g p).2.1 x =
      ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2) * p.2.1 (x / Real.sqrt (g.1.1 : ℝ)) := by rfl

/-- Curve action `ρ₀(λ, ε)(φ) = λ^{1/2} φ_ε`. -/
noncomputable def rhoCurve (g : CosmoSimilarityGroup) (γ : SmoothCurve) : SmoothCurve :=
  SmoothCurve.ofContDiffOn (γ.nondeg.smul (posReal_pos g.2))
    (fun t ↦ Real.sqrt (g.1.1 : ℝ) * γ (t / (g.2.1 : ℝ))) <| by
    have hmap : MapsTo (fun t ↦ t / (g.2.1 : ℝ))
        ((fun s ↦ (g.2.1 : ℝ) * s) '' γ.interval) γ.interval := by
      rintro t ⟨s, hs, rfl⟩
      simpa [mul_div_cancel_left₀ _ (posReal_pos g.2).ne'] using hs
    exact contDiffOn_const.mul
      (γ.smooth.comp (contDiff_id.div_const (g.2.1 : ℝ)).contDiffOn hmap)

@[simp]
theorem rhoCurve_interval (g : CosmoSimilarityGroup) (γ : SmoothCurve) :
    (rhoCurve g γ).interval = (fun s ↦ (g.2.1 : ℝ) * s) '' γ.interval := by rfl

theorem rhoCurve_apply (g : CosmoSimilarityGroup) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∈ (rhoCurve g γ).interval) :
    rhoCurve g γ t = Real.sqrt (g.1.1 : ℝ) * γ (t / (g.2.1 : ℝ)) :=
  SmoothCurve.ofContDiffOn_apply _ _ _ ht

theorem rhoCurve_eq_zero_of_notMem (g : CosmoSimilarityGroup) (γ : SmoothCurve) {t : ℝ}
    (ht : t ∉ (rhoCurve g γ).interval) :
    rhoCurve g γ t = 0 :=
  (rhoCurve g γ).eq_zero_off t ht

/-- Phase space scaling action `ρ̂₀(λ, ε)(x, v) = (λ^{1/2} x, (λ^{1/2} / ε) v)`. -/
noncomputable def hatRho0 (g : CosmoSimilarityGroup) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (g.1.1 : ℝ) * p.1, (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * p.2)

theorem hatRho0_def (g : CosmoSimilarityGroup) (p : ℝ × ℝ) :
    hatRho0 g p = (Real.sqrt (g.1.1 : ℝ) * p.1, (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * p.2) := by
  rfl

@[simp]
theorem hatRho0_apply (g : CosmoSimilarityGroup) (x v : ℝ) :
    hatRho0 g (x, v) =
      (Real.sqrt (g.1.1 : ℝ) * x, (Real.sqrt (g.1.1 : ℝ) / (g.2.1 : ℝ)) * v) := by rfl

/-- Hamilton–Jacobi scaling action `r₀(λ, ε)(H) = (1 / ε) H_{λ^{1/2}}`. -/
noncomputable def hjScaleAction (g : CosmoSimilarityGroup) (H : SmoothCurve) : SmoothCurve :=
  SmoothCurve.ofContDiffOn (H.nondeg.smul (Real.sqrt_pos.mpr (posReal_pos g.1)))
    (fun x ↦ (g.2.1 : ℝ)⁻¹ * H (x / Real.sqrt (g.1.1 : ℝ))) <| by
    have hmap : MapsTo (fun x ↦ x / Real.sqrt (g.1.1 : ℝ))
        ((fun s ↦ Real.sqrt (g.1.1 : ℝ) * s) '' H.interval) H.interval := by
      rintro x ⟨s, hs, rfl⟩
      simpa [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'] using hs
    exact contDiffOn_const.mul
      (H.smooth.comp (contDiff_id.div_const _).contDiffOn hmap)

@[simp]
theorem hjScaleAction_interval (g : CosmoSimilarityGroup) (H : SmoothCurve) :
    (hjScaleAction g H).interval = (fun s ↦ Real.sqrt (g.1.1 : ℝ) * s) '' H.interval := by rfl

theorem hjScaleAction_apply (g : CosmoSimilarityGroup) (H : SmoothCurve) {x : ℝ}
    (hx : x ∈ (hjScaleAction g H).interval) :
    hjScaleAction g H x = (g.2.1 : ℝ)⁻¹ * H (x / Real.sqrt (g.1.1 : ℝ)) :=
  SmoothCurve.ofContDiffOn_apply _ _ _ hx

theorem hjScaleAction_eq_zero_of_notMem (g : CosmoSimilarityGroup) (H : SmoothCurve) {x : ℝ}
    (hx : x ∉ (hjScaleAction g H).interval) :
    hjScaleAction g H x = 0 :=
  (hjScaleAction g H).eq_zero_off x hx

end Papers.arxiv_2211_10610
