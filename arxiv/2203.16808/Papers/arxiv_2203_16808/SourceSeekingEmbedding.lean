/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_16808.SourceSeekingSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2203_16808.PeriodicBVP

/-!
# Rotating-Frame 3D Source-Seeking Embedding and Regularity (`arXiv:2203.16808v1`)

Exact embedding of the rotating-frame 3D source-seeking closed-loop system into the general
singularly perturbed two-timescale oscillatory framework of Section II
(–), verification of the standing regularity
hypotheses (`\thlabel{asmp:A}`), explicit evaluation of the first-order periodic corrector
`\bm{\varphi}_1`, and exact derivation of the reduced-order averaged vector field
`\bar{\mathbf{f}}` (–) for
Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired
3D Source Seeking* (`arXiv:2203.16808v1`, `3d_source_seeking.tex`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_16808.sourceSensorOffset`,
  `Papers.arxiv_2203_16808.sourceSingPertF1`–`Papers.arxiv_2203_16808.sourceSingPertG3`,
  `Papers.arxiv_2203_16808.singPertTotalX_sourceSeeking`,
  `Papers.arxiv_2203_16808.singPertTotalY_sourceSeeking`,
  `Papers.arxiv_2203_16808.isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn`.
* `Papers.arxiv_2203_16808.isRegularSingPert_sourceSeeking`.
* `Papers.arxiv_2203_16808.sourceReducedPhi1`,
  `Papers.arxiv_2203_16808.reducedPhi1_sourceSeeking`,
  `Papers.arxiv_2203_16808.filterC_reducedPhi1_sourceSeeking`,
  `Papers.arxiv_2203_16808.reducedAvgField_sourceSeeking`.

## Source correspondence (`arXiv:2203.16808v1`, `3d_source_seeking.tex`)

* –: `sourceSensorOffset`,
  `sourceSingPertF1`–`sourceSingPertG3`, `isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn`.
* `\thlabel{asmp:A}`: `isRegularSingPert_sourceSeeking`.
* –: `sourceReducedPhi1`,
  `reducedPhi1_sourceSeeking`, `filterC_reducedPhi1_sourceSeeking`.
* –: `reducedAvgField_sourceSeeking`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Rotating-Frame Sensor Offset and Singularly Perturbed Vector Fields -/

section SingularlyPerturbedEmbedding

/-- Unit rotating-frame sensor offset vector
`u(Q, τ) = Q *ᵥ (cos τ • e₂ + sin τ • e₃)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sourceSensorOffset (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Q *ᵥ (Real.cos τ • basisVec2 + Real.sin τ • basisVec3))

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSensorOffset`. -/
theorem sourceSensorOffset_def (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sourceSensorOffset Q τ =
      WithLp.toLp 2 (Q *ᵥ (Real.cos τ • basisVec2 + Real.sin τ • basisVec3)) := rfl

/-- Decomposition `sourceRotSensorPos r p Q τ = p + r • sourceSensorOffset Q τ`. -/
theorem sourceRotSensorPos_eq_add_smul_offset (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sourceRotSensorPos r p Q τ = p + r • sourceSensorOffset Q τ := by
  rw [sourceRotSensorPos_def, sourceSensorOffset_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

/-- `2 * Real.pi`-periodicity of `Papers.arxiv_2203_16808.sourceSensorOffset` in `τ`. -/
@[simp, grind =]
theorem sourceSensorOffset_add_two_pi (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sourceSensorOffset Q (τ + 2 * Real.pi) = sourceSensorOffset Q τ := by
  simp only [sourceSensorOffset_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Leading `O(√ω)` slow-state vector field `f₁((p, Q), y, τ)` for the rotating-frame 3D
source-seeking system. -/
noncomputable def sourceSingPertF1 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
  ((2 * Real.cos (2 * τ - c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
    x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y τ))

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertF1`. -/
theorem sourceSingPertF1_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    sourceSingPertF1 c x y τ =
      ((2 * Real.cos (2 * τ - c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y τ)) := rfl

/-- First component of `Papers.arxiv_2203_16808.sourceSingPertF1`. -/
@[simp, grind =]
theorem sourceSingPertF1_fst (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (sourceSingPertF1 c x y τ).1 =
      (2 * Real.cos (2 * τ - c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1) := rfl

/-- Second component of `Papers.arxiv_2203_16808.sourceSingPertF1`. -/
@[simp, grind =]
theorem sourceSingPertF1_snd (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (sourceSingPertF1 c x y τ).2 =
      x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y τ) := rfl

/-- Subleading `O(1)` slow-state vector field `f₂((p, Q), y, τ)` from the first-order Taylor
expansion of `cos(2τ - c(p_s))`. -/
noncomputable def sourceSingPertF2 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (_ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
  ((2 * Real.sin (2 * τ - c x.1) * fderiv ℝ c x.1 (sourceSensorOffset x.2 τ)) •
    WithLp.toLp 2 (x.2 *ᵥ basisVec1), 0)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertF2`. -/
theorem sourceSingPertF2_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    sourceSingPertF2 c x y τ =
      ((2 * Real.sin (2 * τ - c x.1) * fderiv ℝ c x.1 (sourceSensorOffset x.2 τ)) •
        WithLp.toLp 2 (x.2 *ᵥ basisVec1), 0) := rfl

/-- First component of `Papers.arxiv_2203_16808.sourceSingPertF2`. -/
@[simp, grind =]
theorem sourceSingPertF2_fst (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (sourceSingPertF2 c x y τ).1 =
      (2 * Real.sin (2 * τ - c x.1) * fderiv ℝ c x.1 (sourceSensorOffset x.2 τ)) •
        WithLp.toLp 2 (x.2 *ᵥ basisVec1) := rfl

/-- Second component of `Papers.arxiv_2203_16808.sourceSingPertF2`. -/
@[simp, grind =]
theorem sourceSingPertF2_snd (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : (sourceSingPertF2 c x y τ).2 = 0 := rfl

/-- Higher-order slow-state Taylor remainder `f₃((p, Q), y, t, ω)` scaled by `√ω` so that
`√ω • f₁ + f₂ + (√ω)⁻¹ • f₃` reproduces the exact rotating-frame `(p, Q)` vector field for
`0 < ω`. -/
noncomputable def sourceSingPertF3 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t ω : ℝ) :
    EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
  if 0 < ω then
    let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
    Real.sqrt ω •
      (((2 * Real.sqrt ω * Real.cos (2 * ω * t - c p_s)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        Real.sqrt ω • (x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y (ω * t)))) -
        (Real.sqrt ω • sourceSingPertF1 c x y (ω * t) + sourceSingPertF2 c x y (ω * t)))
  else 0

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertF3`. -/
theorem sourceSingPertF3_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t ω : ℝ) :
    sourceSingPertF3 c x y t ω =
      if 0 < ω then
        let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
        Real.sqrt ω •
          (((2 * Real.sqrt ω * Real.cos (2 * ω * t - c p_s)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
            Real.sqrt ω • (x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y (ω * t)))) -
            (Real.sqrt ω • sourceSingPertF1 c x y (ω * t) +
              sourceSingPertF2 c x y (ω * t)))
      else 0 := rfl

/-- Leading `O(√ω)` fast-state forcing `g₁((p, Q), y, τ) = Dc(p)(u(Q, τ)) • filterB`. -/
noncomputable def sourceSingPertG1 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (_ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (fderiv ℝ c x.1 (sourceSensorOffset x.2 τ)) • filterB

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertG1`. -/
theorem sourceSingPertG1_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    sourceSingPertG1 c x y τ = (fderiv ℝ c x.1 (sourceSensorOffset x.2 τ)) • filterB := rfl

/-- Subleading `O(1)` fast-state forcing
`g₂((p, Q), y, τ) = (1 / 2) * D²c(p)(u(Q, τ), u(Q, τ)) • filterB`. -/
noncomputable def sourceSingPertG2 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (_ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * fderiv ℝ (fun z ↦ fderiv ℝ c z (sourceSensorOffset x.2 τ)) x.1
    (sourceSensorOffset x.2 τ)) • filterB

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertG2`. -/
theorem sourceSingPertG2_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    sourceSingPertG2 c x y τ =
      ((1 / 2 : ℝ) * fderiv ℝ (fun z ↦ fderiv ℝ c z (sourceSensorOffset x.2 τ)) x.1
        (sourceSensorOffset x.2 τ)) • filterB := rfl

/-- Higher-order fast-state Taylor remainder `g₃((p, Q), y, t, ω)` scaled by `√ω` so that
`ω • filterA (y - sourcePhi0 c x) + √ω • g₁ + g₂ + (√ω)⁻¹ • g₃` reproduces
`ω • filterA y + (ω * c p_s) • filterB` for `0 < ω`. -/
noncomputable def sourceSingPertG3 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < ω then
    let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
    Real.sqrt ω • ((ω * (c p_s - c x.1)) • filterB -
      (Real.sqrt ω • sourceSingPertG1 c x y (ω * t) + sourceSingPertG2 c x y (ω * t)))
  else 0

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceSingPertG3`. -/
theorem sourceSingPertG3_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t ω : ℝ) :
    sourceSingPertG3 c x y t ω =
      if 0 < ω then
        let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
        Real.sqrt ω • ((ω * (c p_s - c x.1)) • filterB -
          (Real.sqrt ω • sourceSingPertG1 c x y (ω * t) + sourceSingPertG2 c x y (ω * t)))
      else 0 := rfl

/-- For `0 < ω`, `singPertTotalX` for the source-seeking vector fields equals the exact
rotating-frame `(p, Q)` right-hand side. -/
theorem singPertTotalX_sourceSeeking (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    singPertTotalX (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c) ω t x y =
      let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
      ((2 * Real.sqrt ω * Real.cos (2 * ω * t - c p_s)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        Real.sqrt ω • (x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel y (ω * t)))) := by
  have hsq_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  rw [singPertTotalX_apply, sourceSingPertF3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]
  dsimp only
  rw [inv_smul_smul₀ hsq_ne, add_sub_cancel]

/-- For `0 < ω`, `singPertTotalY` for the source-seeking vector fields equals
`ω • filterA y + (ω * c p_s) • filterB`. -/
theorem singPertTotalY_sourceSeeking (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    singPertTotalY (sourcePhi0 c) filterA (sourceSingPertG1 c) (sourceSingPertG2 c)
        (sourceSingPertG3 c) ω t x y =
      let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ x.1 x.2 (ω * t)
      ω • filterA y + (ω * c p_s) • filterB := by
  have hsq_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  rw [singPertTotalY_apply, sourceSingPertG3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]
  dsimp only
  rw [inv_smul_smul₀ hsq_ne, filterA_sub_sourcePhi0]
  module

/-- **Exact rotating-frame singularly perturbed trajectory equivalence**: for `0 < ω`, `(p, Q, y)`
is a rotating-frame solution (`IsSourceSeekingRotFrameSolOn`) if and only if
`((fun t ↦ (p t, Q t)), y)` solves the singularly perturbed system (`IsSingPertSolIn`) inside
`sourcePhaseManifold`. -/
theorem isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn
    {c : EuclideanSpace ℝ (Fin 3) → ℝ} {ω : ℝ} (hω : 0 < ω)
    {I : Set ℝ} {t₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {Q₀ : Matrix (Fin 3) (Fin 3) ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSourceSeekingRotFrameSolOn c ω I t₀ p₀ Q₀ y₀ p Q y ↔
      IsSingPertSolIn sourcePhaseManifold
        (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
        (sourceSingPertG1 c) (sourceSingPertG2 c) (sourceSingPertG3 c)
        (sourcePhi0 c) filterA ω I t₀ (p₀, Q₀) y₀ (fun t ↦ (p t, Q t)) y := by
  rw [isSourceSeekingRotFrameSolOn_iff, isSingPertSolIn_iff]
  simp only [Prod.mk.injEq, mem_sourcePhaseManifold_iff, singPertTotalX_sourceSeeking c hω,
    singPertTotalY_sourceSeeking c hω]
  refine ⟨fun ⟨hp0, hQ0, hy0, hsol⟩ ↦ ⟨⟨hp0, hQ0⟩, hy0, fun t ht ↦ ?_⟩,
    fun ⟨⟨hp0, hQ0⟩, hy0, hsol⟩ ↦ ⟨hp0, hQ0, hy0, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hSO, hp_d, hQ_d, hy_d⟩ := hsol t ht
    exact ⟨hSO, hp_d.prodMk hQ_d, hy_d⟩
  · obtain ⟨hSO, hx_d, hy_d⟩ := hsol t ht
    have hp_d := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hx_d
    have hQ_d := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hx_d
    exact ⟨hSO, hp_d, hQ_d, hy_d⟩

end SingularlyPerturbedEmbedding

/-! ### 2. Standing Regularity Verification (`\thlabel{asmp:A}`) -/

section RegularityVerification

private abbrev StateSpace := EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ
private abbrev FilterSpace := EuclideanSpace ℝ (Fin 2)
private abbrev JointSpace := StateSpace × FilterSpace

private noncomputable def frameAxisCLM (v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun Q ↦ Q *ᵥ v
        map_add' := fun Q₁ Q₂ ↦ Matrix.add_mulVec Q₁ Q₂ v
        map_smul' := fun r Q ↦ Matrix.smul_mulVec r Q v })

private lemma frameAxisCLM_apply (v : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    frameAxisCLM v Q = WithLp.toLp 2 (Q *ᵥ v) := rfl

private noncomputable def rightMulMatCLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q ↦ Q * M
      map_add' := fun Q₁ Q₂ ↦ Matrix.add_mul Q₁ Q₂ M
      map_smul' := fun r Q ↦ Matrix.smul_mul r Q M }

private lemma rightMulMatCLM_apply (M Q : Matrix (Fin 3) (Fin 3) ℝ) :
    rightMulMatCLM M Q = Q * M := rfl

private lemma fderiv_apply_const_eq {E₀ G₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] {f : E₀ → G₀} {p : E₀}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) p) (u w : E₀) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z u) p w = (fderiv ℝ (fderiv ℝ f) p w) u := by
  let ev : (E₀ →L[ℝ] G₀) →L[ℝ] G₀ := ContinuousLinearMap.apply ℝ G₀ u
  have hcomp : HasFDerivAt (fun z ↦ ev (fderiv ℝ f z)) (ev.comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    ev.hasFDerivAt.comp p hf.hasFDerivAt
  exact congrArg (fun L : E₀ →L[ℝ] G₀ ↦ L w) hcomp.fderiv

private lemma contDiffParam_const_val (k : ℕ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (a : α) : ContDiffParam k (fun _ : JointSpace ↦ fun _ : ℝ ↦ a) :=
  contDiffParam_const_time (φ := fun _ : JointSpace ↦ a) contDiff_const

private lemma contDiffParam_axis (k : ℕ) (v : Fin 3 → ℝ) :
    ContDiffParam k (fun q : JointSpace ↦ fun _ : ℝ ↦ frameAxisCLM v q.1.2) :=
  contDiffParam_const_time ((frameAxisCLM v).contDiff.comp (contDiff_snd.comp contDiff_fst))

private lemma contDiffParam_sourceSensorOffset (k : ℕ) :
    ContDiffParam k (fun q : JointSpace ↦ fun τ ↦ sourceSensorOffset q.1.2 τ) := by
  have heq : (fun q : JointSpace ↦ fun τ ↦ sourceSensorOffset q.1.2 τ) =
      fun q τ ↦ Real.cos τ • frameAxisCLM basisVec2 q.1.2 +
        Real.sin τ • frameAxisCLM basisVec3 q.1.2 := by
    ext q τ i
    simp [sourceSensorOffset_def, frameAxisCLM_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [heq]
  exact ((contDiffParam_const_space Real.continuous_cos).smul (contDiffParam_axis k basisVec2)).add
    ((contDiffParam_const_space Real.continuous_sin).smul (contDiffParam_axis k basisVec3))

private lemma contDiffParam_trig_two_mul_sub {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) :
    ContDiffParam 2 (fun q : JointSpace ↦ fun τ : ℝ ↦ Real.cos (2 * τ - c q.1.1)) ∧
      ContDiffParam 1 (fun q : JointSpace ↦ fun τ : ℝ ↦ Real.sin (2 * τ - c q.1.1)) := by
  have hcp : ContDiff ℝ 2 (fun q : JointSpace ↦ c q.1.1) :=
    (hc.of_le (by norm_num)).comp (contDiff_fst.comp contDiff_fst)
  have h2t : Continuous (fun τ : ℝ ↦ 2 * τ) := continuous_const.mul continuous_id
  have hcos2 := contDiffParam_const_space (k := 2) (E := JointSpace) (Real.continuous_cos.comp h2t)
  have hsin2 := contDiffParam_const_space (k := 2) (E := JointSpace) (Real.continuous_sin.comp h2t)
  have hcc := contDiffParam_const_time (Real.contDiff_cos.comp hcp)
  have hsc := contDiffParam_const_time (Real.contDiff_sin.comp hcp)
  refine ⟨?_, ?_⟩
  · rw [show (fun q : JointSpace ↦ fun τ : ℝ ↦ Real.cos (2 * τ - c q.1.1)) =
        fun q τ ↦ Real.cos (2 * τ) * Real.cos (c q.1.1) + Real.sin (2 * τ) * Real.sin (c q.1.1) from
      funext fun q ↦ funext fun τ ↦ Real.cos_sub (2 * τ) (c q.1.1)]
    exact (hcos2.smul hcc).add (hsin2.smul hsc)
  · rw [show (fun q : JointSpace ↦ fun τ : ℝ ↦ Real.sin (2 * τ - c q.1.1)) =
        fun q τ ↦ Real.sin (2 * τ) * Real.cos (c q.1.1) - Real.cos (2 * τ) * Real.sin (c q.1.1) from
      funext fun q ↦ funext fun τ ↦ Real.sin_sub (2 * τ) (c q.1.1)]
    exact ((hsin2.of_le (by norm_num)).smul (hcc.of_le (by norm_num))).sub
      ((hcos2.of_le (by norm_num)).smul (hsc.of_le (by norm_num)))

private lemma contDiffParam_fderiv_sensorOffset {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) :
    ContDiffParam 2 (fun q : JointSpace ↦ fun τ : ℝ ↦
      fderiv ℝ c q.1.1 (sourceSensorOffset q.1.2 τ)) :=
  (contDiffParam_const_time ((hc.fderiv_right (by norm_num)).comp
    (contDiff_fst.comp contDiff_fst))).clm_apply (contDiffParam_sourceSensorOffset 2)

private lemma contDiffSpatial_sourceSingPertF1 {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) : ContDiffSpatial 2 (sourceSingPertF1 c) := by
  rw [contDiffSpatial_iff]
  have hfst := ((contDiffParam_const_val 2 (2 : ℝ)).smul (contDiffParam_trig_two_mul_sub hc).1).smul
    (contDiffParam_axis 2 basisVec1)
  have hrot_eq :
      (fun q : JointSpace ↦ fun τ : ℝ ↦ (sourceSingPertF1 c q.1 q.2 τ).2) =
        fun q τ ↦ (-Real.sin τ * filterC q.2) •
          rightMulMatCLM (TauCeti.crossProductMatrix ℝ basisVec2) q.1.2 +
          (Real.cos τ * filterC q.2) •
            rightMulMatCLM (TauCeti.crossProductMatrix ℝ basisVec3) q.1.2 := by
    ext q τ i j
    simp [sourceSingPertF1_snd, sourceRotAngVel_def, rightMulMatCLM_apply, map_add, map_smul,
      Matrix.mul_add, smul_smul]; ring
  have hC := contDiffParam_const_time (E := JointSpace) (k := 2)
    (filterC.contDiff.comp contDiff_snd)
  have hM (v : Fin 3 → ℝ) := contDiffParam_const_time (E := JointSpace) (k := 2)
    ((rightMulMatCLM (TauCeti.crossProductMatrix ℝ v)).contDiff.comp
      (contDiff_snd.comp contDiff_fst))
  refine hfst.prodMk ?_
  change ContDiffParam 2
    (fun q : JointSpace ↦ fun τ ↦ (sourceSingPertF1 c q.1 q.2 τ).2)
  rw [hrot_eq]
  exact (((contDiffParam_const_space Real.continuous_sin.neg).smul hC).smul (hM basisVec2)).add
    (((contDiffParam_const_space Real.continuous_cos).smul hC).smul (hM basisVec3))

private lemma contDiffSpatial_sourceSingPertF2 {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) : ContDiffSpatial 1 (sourceSingPertF2 c) := by
  rw [contDiffSpatial_iff]
  exact (((contDiffParam_const_val 1 (2 : ℝ)).smul (contDiffParam_trig_two_mul_sub hc).2).smul
    ((contDiffParam_fderiv_sensorOffset hc).of_le (by norm_num))).smul
    (contDiffParam_axis 1 basisVec1) |>.prodMk (contDiffParam_const_val 1 0)

private lemma contDiffSpatial_sourceSingPertG1 {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) : ContDiffSpatial 2 (sourceSingPertG1 c) := by
  rw [contDiffSpatial_iff]
  exact (contDiffParam_fderiv_sensorOffset hc).smul (contDiffParam_const_val 2 filterB)

private lemma contDiffSpatial_sourceSingPertG2 {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) : ContDiffSpatial 1 (sourceSingPertG2 c) := by
  rw [contDiffSpatial_iff]
  have hD2c : ContDiff ℝ 1 (fun q : JointSpace ↦ fderiv ℝ (fderiv ℝ c) q.1.1) :=
    ((hc.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).fderiv_right
      (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).comp (contDiff_fst.comp contDiff_fst)
  have hu := contDiffParam_sourceSensorOffset 1
  rw [show (fun q : JointSpace ↦ fun τ : ℝ ↦ sourceSingPertG2 c q.1 q.2 τ) =
      fun q τ ↦ ((1 / 2 : ℝ) *
        (fderiv ℝ (fderiv ℝ c) q.1.1 (sourceSensorOffset q.1.2 τ))
          (sourceSensorOffset q.1.2 τ)) • filterB from
    funext fun q ↦ funext fun τ ↦ by
      rw [sourceSingPertG2_def, fderiv_apply_const_eq
        ((hc.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).differentiable
          (by norm_num : (2 : WithTop ℕ∞) ≠ 0) q.1.1)]]
  exact ((contDiffParam_const_val 1 (1 / 2 : ℝ)).smul
    (((contDiffParam_const_time hD2c).clm_apply hu).clm_apply hu)).smul
    (contDiffParam_const_val 1 filterB)

private lemma two_mul_add_two_pi_sub (τ θ : ℝ) :
    2 * (τ + 2 * Real.pi) - θ = (2 * τ - θ) + 2 * Real.pi + 2 * Real.pi := by ring

private lemma sourceSingPert_periodic (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : StateSpace) (y : FilterSpace) (τ : ℝ) :
    sourceSingPertF1 c x y (τ + 2 * Real.pi) = sourceSingPertF1 c x y τ ∧
      sourceSingPertF2 c x y (τ + 2 * Real.pi) = sourceSingPertF2 c x y τ ∧
      sourceSingPertG1 c x y (τ + 2 * Real.pi) = sourceSingPertG1 c x y τ ∧
      sourceSingPertG2 c x y (τ + 2 * Real.pi) = sourceSingPertG2 c x y τ := by
  have hcos : Real.cos (2 * (τ + 2 * Real.pi) - c x.1) = Real.cos (2 * τ - c x.1) := by
    rw [two_mul_add_two_pi_sub, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hsin : Real.sin (2 * (τ + 2 * Real.pi) - c x.1) = Real.sin (2 * τ - c x.1) := by
    rw [two_mul_add_two_pi_sub, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hΛ : sourceRotAngVel y (τ + 2 * Real.pi) = sourceRotAngVel y τ := by
    simp only [sourceRotAngVel_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
  exact ⟨by simp only [sourceSingPertF1_def, hcos, hΛ],
    by simp only [sourceSingPertF2_def, hsin, sourceSensorOffset_add_two_pi],
    by simp only [sourceSingPertG1_def, sourceSensorOffset_add_two_pi],
    by simp only [sourceSingPertG2_def, sourceSensorOffset_add_two_pi]⟩

private lemma trig_nat_mul_two_pi_sub (n : ℕ) (θ : ℝ) :
    Real.sin ((n : ℝ) * (2 * Real.pi) - θ) = Real.sin (-θ) ∧
      Real.cos ((n : ℝ) * (2 * Real.pi) - θ) = Real.cos (-θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) - θ =
        ((n : ℝ) * (2 * Real.pi) - θ) + 2 * Real.pi := by push_cast; ring
    rw [h, Real.sin_add_two_pi, Real.cos_add_two_pi]; exact ih

private lemma integral_cos_nat_mul_sub_two_pi (n : ℕ) (hn : n ≠ 0) (θ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * s - θ) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ (n : ℝ)⁻¹ * Real.sin ((n : ℝ) * t - θ))
        (Real.cos ((n : ℝ) * s - θ)) s := fun s _ ↦
    (((Real.hasDerivAt_sin ((n : ℝ) * s - θ)).scomp (h := fun t ↦ (n : ℝ) * t - θ) s
      (((hasDerivAt_id' (𝕜 := ℝ) s).const_mul (n : ℝ)).sub_const θ)).const_mul
        (n : ℝ)⁻¹).congr_deriv (by simp only [smul_eq_mul]; field_simp [hn_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by continuity) _ _),
    (trig_nat_mul_two_pi_sub n θ).1, mul_zero, zero_sub, sub_self]

private lemma integral_sin_nat_mul_sub_two_pi (n : ℕ) (hn : n ≠ 0) (θ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * s - θ) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ -(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * t - θ))
        (Real.sin ((n : ℝ) * s - θ)) s := fun s _ ↦
    (((Real.hasDerivAt_cos ((n : ℝ) * s - θ)).scomp (h := fun t ↦ (n : ℝ) * t - θ) s
      (((hasDerivAt_id' (𝕜 := ℝ) s).const_mul (n : ℝ)).sub_const θ)).const_mul
        (-(n : ℝ)⁻¹)).congr_deriv (by simp only [smul_eq_mul]; field_simp [hn_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by continuity) _ _),
    (trig_nat_mul_two_pi_sub n θ).2, mul_zero, zero_sub, sub_self]

private lemma integral_cos_two_mul_sub_two_pi (θ : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s - θ) = 0 := by
  simpa using integral_cos_nat_mul_sub_two_pi 2 (by norm_num) θ

private lemma integral_sin_two_pi : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s = 0 := by
  simpa using integral_sin_nat_mul_sub_two_pi 1 one_ne_zero 0

private lemma integral_cos_two_pi : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s = 0 := by
  simpa using integral_cos_nat_mul_sub_two_pi 1 one_ne_zero 0

private lemma intervalIntegral_pair_zero {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {f : ℝ → E₀ × F₀} {a b : ℝ}
    (h1 : Continuous fun t ↦ (f t).1) (h2 : Continuous fun t ↦ (f t).2)
    (hi1 : ∫ t in a..b, (f t).1 = 0) (hi2 : ∫ t in a..b, (f t).2 = 0) :
    ∫ t in a..b, f t = 0 := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b := (h1.prodMk h2).intervalIntegrable _ _
  exact Prod.ext
    ((ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.fst ℝ E₀ F₀) hf).symm.trans hi1)
    ((ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.snd ℝ E₀ F₀) hf).symm.trans hi2)

private lemma integral_sourceSingPertF1_eq_zero (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : StateSpace) (y : FilterSpace) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), sourceSingPertF1 c x y s = 0 := by
  have heq2 : (fun s : ℝ ↦ (sourceSingPertF1 c x y s).2) =
      fun s : ℝ ↦
        (-filterC y * Real.sin s) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec2) +
          (filterC y * Real.cos s) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec3) := by
    ext s i j
    simp [sourceSingPertF1_snd, sourceRotAngVel_def, map_add, map_smul, Matrix.mul_add, smul_smul]
    ring
  have hcont1 : Continuous (fun s : ℝ ↦ (sourceSingPertF1 c x y s).1) := by
    dsimp only [sourceSingPertF1_fst]; continuity
  have hcont2 : Continuous (fun s : ℝ ↦ (sourceSingPertF1 c x y s).2) := by
    rw [heq2]; continuity
  refine intervalIntegral_pair_zero hcont1 hcont2 ?_ ?_
  · simp only [sourceSingPertF1_fst, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_const_mul, integral_cos_two_mul_sub_two_pi, mul_zero, zero_smul]
  · rw [heq2, intervalIntegral.integral_add
      ((by continuity : Continuous fun s : ℝ ↦ (-filterC y * Real.sin s) •
        (x.2 * TauCeti.crossProductMatrix ℝ basisVec2)).intervalIntegrable _ _)
      ((by continuity : Continuous fun s : ℝ ↦ (filterC y * Real.cos s) •
        (x.2 * TauCeti.crossProductMatrix ℝ basisVec3)).intervalIntegrable _ _)]
    simp [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_sin_two_pi, integral_cos_two_pi]

private lemma continuousOn_sourceSingPertRemainder {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) :
    ContinuousOn (fun q : (JointSpace × ℝ) × ℝ ↦
      (sourceSingPertF3 c q.1.1.1 q.1.1.2 q.1.2 q.2,
        sourceSingPertG3 c q.1.1.1 q.1.1.2 q.1.2 q.2)) (univ ×ˢ Ici (1 : ℝ)) := by
  let D : Set ((JointSpace × ℝ) × ℝ) := univ ×ˢ Ici (1 : ℝ)
  have hsqrt : ContinuousOn (fun q : (JointSpace × ℝ) × ℝ ↦ Real.sqrt q.2) D :=
    (Real.continuous_sqrt.comp continuous_snd).continuousOn
  have hinv : ContinuousOn (fun q : (JointSpace × ℝ) × ℝ ↦ (Real.sqrt q.2)⁻¹) D :=
    hsqrt.inv₀ fun q hq ↦
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (show 1 ≤ q.2 from hq.2))).ne'
  have hu : Continuous (fun q : (JointSpace × ℝ) × ℝ ↦
      sourceSensorOffset q.1.1.1.2 (q.2 * q.1.2)) :=
    (contDiffParam_sourceSensorOffset 0).continuous.comp
      (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  have hps : ContinuousOn (fun q : (JointSpace × ℝ) × ℝ ↦
      sourceRotSensorPos (Real.sqrt q.2)⁻¹ q.1.1.1.1 q.1.1.1.2 (q.2 * q.1.2)) D := by
    rw [show (fun q : (JointSpace × ℝ) × ℝ ↦
        sourceRotSensorPos (Real.sqrt q.2)⁻¹ q.1.1.1.1 q.1.1.1.2 (q.2 * q.1.2)) =
        fun q ↦ q.1.1.1.1 + (Real.sqrt q.2)⁻¹ • sourceSensorOffset q.1.1.1.2 (q.2 * q.1.2) from
      funext fun q ↦ sourceRotSensorPos_eq_add_smul_offset _ _ _ _]
    exact continuous_fst.fst.fst.fst.continuousOn.add (hinv.smul hu.continuousOn)
  have hcps := hc.continuous.comp_continuousOn hps
  have hf1 := ((contDiffSpatial_sourceSingPertF1 hc).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))).continuousOn (s := D)
  have hf2 := ((contDiffSpatial_sourceSingPertF2 hc).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))).continuousOn (s := D)
  have hg1 := ((contDiffSpatial_sourceSingPertG1 hc).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))).continuousOn (s := D)
  have hg2 := ((contDiffSpatial_sourceSingPertG2 hc).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))).continuousOn (s := D)
  have hcos := Real.continuous_cos.comp_continuousOn
    (((continuous_const.mul (continuous_snd.mul continuous_fst.snd) :
      Continuous fun q : (JointSpace × ℝ) × ℝ ↦ 2 * (q.2 * q.1.2)).continuousOn).sub hcps)
  have hex1 := (((continuousOn_const : ContinuousOn (fun _ : (JointSpace × ℝ) × ℝ ↦ (2 : ℝ)) D).mul
    hsqrt).mul hcos).smul
    ((frameAxisCLM basisVec1).continuous.comp continuous_fst.fst.fst.snd).continuousOn
  have hf3_rhs := hsqrt.smul ((hex1.prodMk (hsqrt.smul (continuous_snd.comp_continuousOn hf1))).sub
    ((hsqrt.smul hf1).add hf2))
  have hcp := (hc.continuous.comp continuous_fst.fst.fst.fst).continuousOn (s := D)
  have hg3_rhs := hsqrt.smul (((continuous_snd.continuousOn.mul (hcps.sub hcp)).smul
    (continuousOn_const : ContinuousOn (fun _ : (JointSpace × ℝ) × ℝ ↦ filterB) D)).sub
    ((hsqrt.smul hg1).add hg2))
  exact (hf3_rhs.congr fun q hq ↦ by
    have hq2 : 0 < q.2 := lt_of_lt_of_le zero_lt_one (show 1 ≤ q.2 from hq.2)
    simp [sourceSingPertF3_def, ite_eq_left_iff.mpr fun h ↦ absurd hq2 h,
      frameAxisCLM_apply, sourceSingPertF1_snd, mul_assoc]).prodMk
    (hg3_rhs.congr fun q hq ↦ by
      have hq2 : 0 < q.2 := lt_of_lt_of_le zero_lt_one (show 1 ≤ q.2 from hq.2)
      simp [sourceSingPertG3_def, ite_eq_left_iff.mpr fun h ↦ absurd hq2 h])

private lemma lipschitz_sourceSingPertRemainder {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) {ω : ℝ} (hω : 1 ≤ ω) {K : Set JointSpace} (hK : IsCompact K)
    (a b : ℝ) :
    ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
      ‖sourceSingPertF3 c p₁.1 p₁.2 t ω - sourceSingPertF3 c p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
      ‖sourceSingPertG3 c p₁.1 p₁.2 t ω - sourceSingPertG3 c p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ := by
  have hω_pos : 0 < ω := by linarith
  have hsub_ω {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
      (b : JointSpace → ℝ → α) (hb : ContDiffParam 1 b) :
      ContDiffParam 1 (fun q : JointSpace ↦ fun t : ℝ ↦ b q (ω * t)) :=
    ⟨fun t ↦ hb.contDiff (ω * t), fun j hj ↦
      (hb.continuous_iteratedFDeriv hj).comp₂ continuous_fst
        (continuous_const.mul continuous_snd : Continuous fun p : JointSpace × ℝ ↦ ω * p.2)⟩
  have hps_c1 : ContDiffParam 1 (fun q : JointSpace ↦ fun t : ℝ ↦
      sourceRotSensorPos (Real.sqrt ω)⁻¹ q.1.1 q.1.2 (ω * t)) := by
    rw [show (fun q : JointSpace ↦ fun t : ℝ ↦
        sourceRotSensorPos (Real.sqrt ω)⁻¹ q.1.1 q.1.2 (ω * t)) =
        fun q t ↦ q.1.1 + (Real.sqrt ω)⁻¹ • sourceSensorOffset q.1.2 (ω * t) from
      funext fun q ↦ funext fun t ↦ sourceRotSensorPos_eq_add_smul_offset _ _ _ _]
    exact (contDiffParam_const_time (contDiff_fst.comp contDiff_fst)).add
      ((contDiffParam_const_val 1 _).smul (hsub_ω _ (contDiffParam_sourceSensorOffset 1)))
  have hcps_c1 := hps_c1.comp_contDiff_left (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  have hsq := contDiffParam_const_val 1 (Real.sqrt ω)
  have hf1_ω := hsub_ω _ ((contDiffSpatial_sourceSingPertF1 hc).of_le (by norm_num))
  have hf3_c1 : ContDiffParam 1 (fun q : JointSpace ↦ fun t : ℝ ↦
      sourceSingPertF3 c q.1 q.2 t ω) := by
    rw [show (fun q : JointSpace ↦ fun t : ℝ ↦ sourceSingPertF3 c q.1 q.2 t ω) =
        fun q t ↦ Real.sqrt ω •
          (((2 * Real.sqrt ω * Real.cos (2 * (ω * t) -
              c (sourceRotSensorPos (Real.sqrt ω)⁻¹ q.1.1 q.1.2 (ω * t)))) •
              frameAxisCLM basisVec1 q.1.2,
            Real.sqrt ω • (sourceSingPertF1 c q.1 q.2 (ω * t)).2) -
            (Real.sqrt ω • sourceSingPertF1 c q.1 q.2 (ω * t) +
              sourceSingPertF2 c q.1 q.2 (ω * t))) from
      funext fun q ↦ funext fun t ↦ by
        rw [sourceSingPertF3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω_pos h]
        dsimp only [frameAxisCLM_apply]; rw [mul_assoc 2 ω t, sourceSingPertF1_snd]]
    have hcos_c1 := ((contDiffParam_const_space (v := fun t : ℝ ↦ 2 * (ω * t))
      (by continuity)).sub hcps_c1).comp_contDiff_left Real.contDiff_cos
    exact hsq.smul (((((contDiffParam_const_val 1 (2 * Real.sqrt ω)).smul hcos_c1).smul
      (contDiffParam_axis 1 basisVec1)).prodMk
      (hsq.smul (hf1_ω.comp_contDiff_left contDiff_snd))).sub
      ((hsq.smul hf1_ω).add (hsub_ω _ (contDiffSpatial_sourceSingPertF2 hc))))
  have hg3_c1 : ContDiffParam 1 (fun q : JointSpace ↦ fun t : ℝ ↦
      sourceSingPertG3 c q.1 q.2 t ω) := by
    rw [show (fun q : JointSpace ↦ fun t : ℝ ↦ sourceSingPertG3 c q.1 q.2 t ω) =
        fun q t ↦ Real.sqrt ω • ((ω * (c (sourceRotSensorPos (Real.sqrt ω)⁻¹ q.1.1 q.1.2 (ω * t)) -
          c q.1.1)) • filterB -
          (Real.sqrt ω • sourceSingPertG1 c q.1 q.2 (ω * t) +
            sourceSingPertG2 c q.1 q.2 (ω * t))) from
      funext fun q ↦ funext fun t ↦ by
        rw [sourceSingPertG3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω_pos h]]
    have hcp := contDiffParam_const_time
      ((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp
        (contDiff_fst.comp contDiff_fst : ContDiff ℝ 1 fun q : JointSpace ↦ q.1.1))
    exact hsq.smul ((((contDiffParam_const_val 1 ω).smul (hcps_c1.sub hcp)).smul
      (contDiffParam_const_val 1 filterB)).sub
      ((hsq.smul (hsub_ω _ ((contDiffSpatial_sourceSingPertG1 hc).of_le (by norm_num)))).add
        (hsub_ω _ (contDiffSpatial_sourceSingPertG2 hc))))
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun _ _ _ hp1 ↦ False.elim hp1⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : JointSpace)
    have hcomp := (isCompact_closedBall (0 : JointSpace) R).prod (isCompact_Icc (a := a) (b := b))
    obtain ⟨Lf, hLf⟩ :=
      hcomp.exists_bound_of_continuousOn (hf3_c1.continuous_fderiv le_rfl).continuousOn
    obtain ⟨Lg, hLg⟩ :=
      hcomp.exists_bound_of_continuousOn (hg3_c1.continuous_fderiv le_rfl).continuousOn
    refine ⟨max (max Lf Lg) 0, fun t ht p₁ hp1 p₂ hp2 ↦
      ⟨(convex_closedBall (0 : JointSpace) R).norm_image_sub_le_of_norm_fderiv_le
          (fun q _ ↦ (hf3_c1.contDiff t).differentiable one_ne_zero q)
          (fun q hq ↦ (hLf (q, t) ⟨hq, ht⟩).trans ((le_max_left Lf Lg).trans (le_max_left _ 0)))
          (hR hp2) (hR hp1),
        (convex_closedBall (0 : JointSpace) R).norm_image_sub_le_of_norm_fderiv_le
          (fun q _ ↦ (hg3_c1.contDiff t).differentiable one_ne_zero q)
          (fun q hq ↦ (hLg (q, t) ⟨hq, ht⟩).trans ((le_max_right Lf Lg).trans (le_max_left _ 0)))
          (hR hp2) (hR hp1)⟩⟩

private lemma taylor_rem1_bound {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {c : E₀ → ℝ} (hc : ContDiff ℝ 2 c) {S : Set E₀} (hS : Convex ℝ S)
    {M₂ : ℝ} (hM₂ : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ c) z‖ ≤ M₂)
    {p u : E₀} {r : ℝ} (hr0 : 0 ≤ r)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + (s * r) • u ∈ S) :
    |c (p + r • u) - c p - r * fderiv ℝ c p u| ≤ M₂ * ‖u‖ ^ 2 * r ^ 2 := by
  have hc1 := hc.differentiable (by norm_num)
  have hDc1 := (hc.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hpS : p ∈ S := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ c) p)).trans (hM₂ p hpS)
  let φ : ℝ → ℝ := fun s ↦ c (p + (s * r) • u) - c p - (s * r) * fderiv ℝ c p u
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (r * (fderiv ℝ c (p + (s * r) • u) u - fderiv ℝ c p u)) s := fun s _ ↦
    (((hc1 (p + (s * r) • u)).hasFDerivAt.comp_hasDerivAt s
      ((((hasDerivAt_id' s).mul_const r).smul_const u).const_add p)).sub_const (c p) |>.sub
      (((hasDerivAt_id' s).mul_const r).mul_const (fderiv ℝ c p u))).congr_deriv
      (by simp [map_smul, smul_eq_mul]; ring)
  simpa [φ] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hφ_deriv s hs).differentiableAt)
    (fun s hs ↦ by
      rw [(hφ_deriv s hs).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0, ← Real.norm_eq_abs]
      have hDc_diff := hS.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hDc1 z) hM₂ hpS (hseg s hs)
      have hstep : ‖(p + (s * r) • u) - p‖ ≤ r * ‖u‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hr0)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr0 hs.2) (norm_nonneg u)
      calc r * ‖fderiv ℝ c (p + (s * r) • u) u - fderiv ℝ c p u‖
          = r * ‖(fderiv ℝ c (p + (s * r) • u) - fderiv ℝ c p) u‖ := rfl
        _ ≤ r * (M₂ * (r * ‖u‖) * ‖u‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right
              (hDc_diff.trans (mul_le_mul_of_nonneg_left hstep hM₂0)) (norm_nonneg u))) hr0
        _ = M₂ * ‖u‖ ^ 2 * r ^ 2 := by ring)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma taylor_rem2_bound {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {c : E₀ → ℝ} (hc : ContDiff ℝ 3 c) {S : Set E₀} (_hS : Convex ℝ S)
    {L₂ : ℝ} (hL₂0 : 0 ≤ L₂)
    (hL₂ : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖fderiv ℝ (fderiv ℝ c) z₁ - fderiv ℝ (fderiv ℝ c) z₂‖ ≤
      L₂ * ‖z₁ - z₂‖)
    {p u : E₀} {r : ℝ} (hr0 : 0 ≤ r) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + (s * r) • u ∈ S) :
    |c (p + r • u) - c p - r * fderiv ℝ c p u -
        (r ^ 2 / 2) * (fderiv ℝ (fderiv ℝ c) p u) u| ≤ L₂ * ‖u‖ ^ 3 * r ^ 3 := by
  have hc1 := hc.differentiable (by norm_num)
  have hDc1 := (hc.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hpS : p ∈ S := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  let D2 := fderiv ℝ (fderiv ℝ c)
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ c (p + (s * r) • u) u - fderiv ℝ c p u - (s * r) * (D2 p u) u| ≤
        L₂ * ‖u‖ ^ 3 * r ^ 2 := fun s hs ↦ by
    let η : ℝ → ℝ := fun t ↦
      fderiv ℝ c (p + (t * (s * r)) • u) u - fderiv ℝ c p u - (t * (s * r)) * (D2 p u) u
    have hη_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt η ((s * r) * ((D2 (p + (t * (s * r)) • u) - D2 p) u u)) t := fun t _ ↦
      (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t
        ((hDc1 (p + (t * (s * r)) • u)).hasFDerivAt.comp_hasDerivAt t
          ((((hasDerivAt_id' t).mul_const (s * r)).smul_const u).const_add p))).sub_const
        (fderiv ℝ c p u) |>.sub
        (((hasDerivAt_id' t).mul_const (s * r)).mul_const ((D2 p u) u))).congr_deriv
        (by simp [D2, map_smul, smul_eq_mul]; ring)
    simpa [η] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hη_d t ht).differentiableAt)
      (fun t ht ↦ by
        rw [(hη_d t ht).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hs.1 hr0)]
        have hts : t * s ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
        have hD2 := hL₂ _ (by simpa [mul_assoc] using hseg (t * s) hts) p hpS
        have hbilin : |((D2 (p + (t * (s * r)) • u) - D2 p) u) u| ≤
            ‖D2 (p + (t * (s * r)) • u) - D2 p‖ * ‖u‖ * ‖u‖ := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg u))
        have hstep : ‖(p + (t * (s * r)) • u) - p‖ ≤ r * ‖u‖ := by
          rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg ht.1 (mul_nonneg hs.1 hr0)), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr0 hts.2) (norm_nonneg u)
        exact (mul_le_mul (mul_le_of_le_one_left hr0 hs.2)
          (hbilin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hD2.trans (mul_le_mul_of_nonneg_left hstep hL₂0)) (norm_nonneg u))
            (norm_nonneg u))) (abs_nonneg _) hr0).trans_eq (by ring))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  let ψ : ℝ → ℝ := fun s ↦
    c (p + (s * r) • u) - c p - (s * r) * fderiv ℝ c p u - ((s * r) ^ 2 / 2) * (D2 p u) u
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ
        (r * (fderiv ℝ c (p + (s * r) • u) u - fderiv ℝ c p u - (s * r) * (D2 p u) u)) s :=
    fun s _ ↦
      ((((hc1 (p + (s * r) • u)).hasFDerivAt.comp_hasDerivAt s
        ((((hasDerivAt_id' s).mul_const r).smul_const u).const_add p)).sub_const (c p) |>.sub
        (((hasDerivAt_id' s).mul_const r).mul_const (fderiv ℝ c p u))).sub
        (((((hasDerivAt_id' s).mul_const r).pow 2).div_const (2 : ℝ)).mul_const
          ((D2 p u) u))).congr_deriv (by simp [map_smul, smul_eq_mul]; ring)
  simpa [ψ, D2] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hψ_d s hs).differentiableAt)
    (fun s hs ↦ by
      rw [(hψ_d s hs).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0]
      exact (mul_le_mul_of_nonneg_left (hinner s hs) hr0).trans_eq (by ring))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma cos_sub_taylor1_bound (θ δ : ℝ) :
    |Real.cos (θ - δ) - (Real.cos θ + Real.sin θ * δ)| ≤ δ ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ Real.cos (θ - s * δ) - Real.cos θ - s * Real.sin θ * δ
  have h_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt h (δ * (Real.sin (θ - s * δ) - Real.sin θ)) s := fun s _ ↦
    ((((Real.hasDerivAt_cos (θ - s * δ)).scomp (h := fun s ↦ θ - s * δ) s
      ((hasDerivAt_const s θ).sub ((hasDerivAt_id' (𝕜 := ℝ) s).mul_const δ))).sub_const
        (Real.cos θ)).sub (((hasDerivAt_id' (𝕜 := ℝ) s).mul_const (Real.sin θ)).mul_const
          δ)).congr_deriv (by ring)
  simpa [h, sub_sub] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (h_d s hs).differentiableAt)
    (fun s hs ↦ by
      rw [(h_d s hs).deriv, Real.norm_eq_abs, abs_mul]
      have hsin_lip : |Real.sin (θ - s * δ) - Real.sin θ| ≤ |s * δ| := by
        have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u ↦ Real.sin (θ - u * (s * δ)))
            (-(s * δ) * Real.cos (θ - t * (s * δ))) t := fun t _ ↦
          ((Real.hasDerivAt_sin (θ - t * (s * δ))).scomp (h := fun t ↦ θ - t * (s * δ)) t
            ((hasDerivAt_const t θ).sub ((hasDerivAt_id' (𝕜 := ℝ) t).mul_const
              (s * δ)))).congr_deriv (by ring)
        simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun t ht ↦ (hd t ht).differentiableAt)
          (fun t ht ↦ by
            rw [(hd t ht).deriv, Real.norm_eq_abs, abs_mul, abs_neg]
            simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (s * δ)))
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hsd : |s * δ| ≤ |δ| := by
        rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg δ) hs.2
      exact (mul_le_mul_of_nonneg_left (hsin_lip.trans hsd) (abs_nonneg δ)).trans_eq
        (by rw [← sq, sq_abs]))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma bounded_sourceSingPertRemainder {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 3 c) {K : Set JointSpace} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ ω ≥ (1 : ℝ), ∀ t : ℝ, ∀ p ∈ K,
      ‖sourceSingPertF3 c p.1 p.2 t ω‖ ≤ B ∧ ‖sourceSingPertG3 c p.1 p.2 t ω‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, fun _ _ _ _ hp ↦ False.elim hp⟩
  · obtain ⟨R₁, hR₁⟩ :=
      ((hK.image (continuous_fst.comp continuous_fst)).isBounded).subset_closedBall
        (0 : EuclideanSpace ℝ (Fin 3))
    obtain ⟨Mu, _, hMu⟩ := (contDiffParam_sourceSensorOffset 0).periodic_exists_norm_le
      Real.two_pi_pos (fun q τ ↦ sourceSensorOffset_add_two_pi q.1.2 τ) hK
    obtain ⟨Me1, _, hMe1⟩ := (contDiffParam_axis 0 basisVec1).periodic_exists_norm_le
      Real.two_pi_pos (fun _ _ ↦ rfl) hK
    let S : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (R₁ + Mu)
    have hS_comp : IsCompact S := isCompact_closedBall 0 (R₁ + Mu)
    obtain ⟨M₁, hM₁⟩ := hS_comp.exists_bound_of_continuousOn
      ((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M₂, hM₂⟩ := hS_comp.exists_bound_of_continuousOn
      (((hc.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨L₂, hL₂⟩ := hS_comp.exists_bound_of_continuousOn
      ((((hc.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).fderiv_right
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 1)).continuous_fderiv one_ne_zero).continuousOn
    let M₁' := max M₁ 0; let M₂' := max M₂ 0; let L₂' := max L₂ 0
    let Bf := 2 * ((M₁' * Mu) ^ 2 + M₂' * Mu ^ 2) * Me1
    let Bg := L₂' * Mu ^ 3 * ‖filterB‖
    refine ⟨max Bf Bg, fun ω hω t p hp ↦ ?_⟩
    have hω_pos : 0 < ω := by linarith
    have hsq_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω_pos
    have hsq_ge1 : 1 ≤ Real.sqrt ω := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hω
    let r : ℝ := (Real.sqrt ω)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr hsq_pos.le
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hsq_ge1
    have hsqr : Real.sqrt ω * r = 1 := mul_inv_cancel₀ hsq_pos.ne'
    have hωr2 : ω * r ^ 2 = 1 := by
      dsimp only [r]; rw [inv_pow, Real.sq_sqrt hω_pos.le, mul_inv_cancel₀ hω_pos.ne']
    let τ : ℝ := ω * t
    let u : EuclideanSpace ℝ (Fin 3) := sourceSensorOffset p.1.2 τ
    have hu_norm : ‖u‖ ≤ Mu := hMu p hp τ
    have hp1_mem : p.1.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ := hR₁ ⟨p, hp, rfl⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p.1.1 + (s * r) • u ∈ S := by
      intro s hs; rw [mem_closedBall, dist_zero_right]
      have hp1_le : ‖p.1.1‖ ≤ R₁ := by simpa [mem_closedBall, dist_zero_right] using hp1_mem
      have hsr_le : s * r ≤ 1 := (mul_le_of_le_one_left hr0 hs.2).trans hr1
      calc ‖p.1.1 + (s * r) • u‖ ≤ ‖p.1.1‖ + ‖(s * r) • u‖ := norm_add_le _ _
        _ = ‖p.1.1‖ + (s * r) * ‖u‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hr0)]
        _ ≤ R₁ + 1 * Mu := by nlinarith [norm_nonneg u]
        _ = R₁ + Mu := by ring
    have hL₂S : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
        ‖fderiv ℝ (fderiv ℝ c) z₁ - fderiv ℝ (fderiv ℝ c) z₂‖ ≤ L₂' * ‖z₁ - z₂‖ :=
      fun z₁ hz₁ z₂ hz₂ ↦
        (convex_closedBall 0 (R₁ + Mu)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hc.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).fderiv_right
            (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero z)
          (fun z hz ↦ (hL₂ z hz).trans (le_max_left L₂ 0)) hz₂ hz₁
    have hc_lip : |c (p.1.1 + r • u) - c p.1.1| ≤ M₁' * Mu * r := by
      have hmv := (convex_closedBall 0 (R₁ + Mu)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero z)
        (fun z hz ↦ (hM₁ z hz).trans (le_max_left M₁ 0))
        (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)
        (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
      rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0] at hmv
      exact hmv.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hr0)
        (le_max_right M₁ 0)).trans_eq (by ring))
    have hrem1 := taylor_rem1_bound (hc.of_le (by norm_num)) (convex_closedBall 0 (R₁ + Mu))
      (fun z hz ↦ (hM₂ z hz).trans (le_max_left M₂ 0)) hr0 hseg
    have hrem2 := taylor_rem2_bound hc (convex_closedBall 0 (R₁ + Mu))
      (le_max_right L₂ 0) hL₂S hr0 hseg
    have hps_eq : sourceRotSensorPos r p.1.1 p.1.2 τ = p.1.1 + r • u :=
      sourceRotSensorPos_eq_add_smul_offset r p.1.1 p.1.2 τ
    have hf3_eq : sourceSingPertF3 c p.1 p.2 t ω =
        ((2 * Real.sqrt ω * Real.sqrt ω *
          (Real.cos (2 * τ - c (p.1.1 + r • u)) - Real.cos (2 * τ - c p.1.1) -
            Real.sin (2 * τ - c p.1.1) * (r * fderiv ℝ c p.1.1 u))) •
          frameAxisCLM basisVec1 p.1.2, 0) := by
      rw [sourceSingPertF3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω_pos h]
      dsimp only [τ, u, r]; rw [hps_eq]
      refine Prod.ext ?_ (by simp [sourceSingPertF1_snd, sourceSingPertF2_snd])
      simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, sourceSingPertF1_fst,
        sourceSingPertF2_fst, frameAxisCLM_apply, ← sub_smul, ← add_smul, smul_smul]
      congr 1; dsimp only [r, u, τ]; rw [mul_assoc 2 ω t]
      have hsc : Real.sqrt ω * (Real.sqrt ω)⁻¹ = 1 := mul_inv_cancel₀ hsq_pos.ne'
      linear_combination
        2 * Real.sqrt ω * Real.sin (2 * (ω * t) - c p.1.1) *
          fderiv ℝ c p.1.1 (sourceSensorOffset p.1.2 (ω * t)) * hsc
    have hcos_rem :
        |Real.cos (2 * τ - c (p.1.1 + r • u)) - Real.cos (2 * τ - c p.1.1) -
          Real.sin (2 * τ - c p.1.1) * (r * fderiv ℝ c p.1.1 u)| ≤
          ((M₁' * Mu) ^ 2 + M₂' * Mu ^ 2) * r ^ 2 := by
      let θ := 2 * τ - c p.1.1
      let δ := c (p.1.1 + r • u) - c p.1.1
      rw [show Real.cos (2 * τ - c (p.1.1 + r • u)) - Real.cos (2 * τ - c p.1.1) -
          Real.sin (2 * τ - c p.1.1) * (r * fderiv ℝ c p.1.1 u) =
          (Real.cos (θ - δ) - (Real.cos θ + Real.sin θ * δ)) +
            Real.sin θ * (c (p.1.1 + r • u) - c p.1.1 - r * fderiv ℝ c p.1.1 u) by
        dsimp only [θ, δ]; ring_nf]
      have hM₁'_nonneg : 0 ≤ M₁' := le_max_right M₁ 0
      have hMu_nonneg : 0 ≤ Mu := (norm_nonneg u).trans hu_norm
      have hδ_sq : δ ^ 2 ≤ (M₁' * Mu) ^ 2 * r ^ 2 :=
        (sq_abs δ).symm.trans_le
          (((sq_le_sq₀ (abs_nonneg δ) (by positivity)).mpr hc_lip).trans_eq (by ring))
      have h2 : |Real.sin θ * (c (p.1.1 + r • u) - c p.1.1 - r * fderiv ℝ c p.1.1 u)| ≤
          M₂' * Mu ^ 2 * r ^ 2 := by
        rw [abs_mul]
        have hstep1 := mul_le_mul (Real.abs_sin_le_one θ) hrem1 (abs_nonneg _) zero_le_one
        rw [one_mul] at hstep1
        have hM₂'_nonneg : 0 ≤ M₂' := le_max_right M₂ 0
        have hu2 : ‖u‖ ^ 2 ≤ Mu ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
        refine hstep1.trans ?_; gcongr
      exact (abs_add_le _ _).trans
        ((add_le_add ((cos_sub_taylor1_bound θ δ).trans hδ_sq) h2).trans_eq (by ring))
    have hf3_le : ‖sourceSingPertF3 c p.1 p.2 t ω‖ ≤ Bf := by
      rw [hf3_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
        Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt ω * Real.sqrt ω)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hcos_rem (by positivity))
        (hMe1 p hp 0) (norm_nonneg _) (by positivity)).trans_eq
        (by calc 2 * Real.sqrt ω * Real.sqrt ω * (((M₁' * Mu) ^ 2 + M₂' * Mu ^ 2) * r ^ 2) * Me1
            = 2 * ((M₁' * Mu) ^ 2 + M₂' * Mu ^ 2) * (Real.sqrt ω * r) ^ 2 * Me1 := by ring
          _ = Bf := by rw [hsqr]; dsimp only [Bf]; ring)
    have hg3_eq : sourceSingPertG3 c p.1 p.2 t ω =
        (Real.sqrt ω * ω * (c (p.1.1 + r • u) - c p.1.1 - r * fderiv ℝ c p.1.1 u -
          (r ^ 2 / 2) * (fderiv ℝ (fderiv ℝ c) p.1.1 u) u)) • filterB := by
      rw [sourceSingPertG3_def, ite_eq_left_iff.mpr fun h ↦ absurd hω_pos h]
      dsimp only [τ, u, r]
      rw [hps_eq, sourceSingPertG1_def, sourceSingPertG2_def,
        fderiv_apply_const_eq
          (((hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right
            (by norm_num)).differentiable one_ne_zero p.1.1),
        smul_smul, ← add_smul, ← sub_smul, smul_smul]
      congr 1
      have h1 : ω * (Real.sqrt ω)⁻¹ = Real.sqrt ω := by
        calc ω * (Real.sqrt ω)⁻¹ = (Real.sqrt ω * Real.sqrt ω) * (Real.sqrt ω)⁻¹ := by
              rw [Real.mul_self_sqrt hω_pos.le]
          _ = Real.sqrt ω := by rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
      have h2 : ω * ((Real.sqrt ω)⁻¹ ^ 2 / 2) = 1 / 2 := by rw [← mul_div_assoc, hωr2]
      generalize fderiv ℝ c p.1.1 (sourceSensorOffset p.1.2 (ω * t)) = f₁
      generalize (fderiv ℝ (fderiv ℝ c) p.1.1 (sourceSensorOffset p.1.2 (ω * t)))
        (sourceSensorOffset p.1.2 (ω * t)) = f₂
      generalize c (p.1.1 + (Real.sqrt ω)⁻¹ • sourceSensorOffset p.1.2 (ω * t)) - c p.1.1 = dc
      linear_combination Real.sqrt ω * f₁ * h1 + Real.sqrt ω * f₂ * h2
    have hg3_le : ‖sourceSingPertG3 c p.1 p.2 t ω‖ ≤ Bg := by
      rw [hg3_eq, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Real.sqrt ω * ω)]
      have hpow : ‖u‖ ^ 3 ≤ Mu ^ 3 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 3
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hrem2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (le_max_right L₂ 0)) (by positivity)))
        (by positivity)) (norm_nonneg _)).trans_eq
        (by calc Real.sqrt ω * ω * (L₂' * Mu ^ 3 * r ^ 3) * ‖filterB‖
            = L₂' * Mu ^ 3 * (Real.sqrt ω * r) * (ω * r ^ 2) * ‖filterB‖ := by ring
          _ = Bg := by rw [hsqr, hωr2]; dsimp only [Bg]; ring)
    exact ⟨hf3_le.trans (le_max_left Bf Bg), hg3_le.trans (le_max_right Bf Bg)⟩

/-- **Standing regularity (`\thlabel{asmp:A}`) for the rotating-frame 3D source-seeking
system**: whenever `c ∈ C³(ℝ³; ℝ)`, the vector fields `sourceSingPertF1`–`sourceSingPertG3`,
quasi-steady manifold `sourcePhi0 c`, filter operator `filterA`, and period `T = 2 * Real.pi`
satisfy `Papers.arxiv_2203_16808.IsRegularSingPert`. -/
theorem isRegularSingPert_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 3 c) :
    IsRegularSingPert (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
      (sourceSingPertG1 c) (sourceSingPertG2 c) (sourceSingPertG3 c)
      (sourcePhi0 c) filterA (2 * Real.pi) :=
  ⟨contDiffSpatial_sourceSingPertF1 hc, contDiffSpatial_sourceSingPertF2 hc,
    contDiffSpatial_sourceSingPertG1 hc, contDiffSpatial_sourceSingPertG2 hc,
    Real.two_pi_pos, sourceSingPert_periodic c,
    ⟨1, zero_lt_one, continuousOn_sourceSingPertRemainder hc,
      fun _ hω _ hK a b ↦ lipschitz_sourceSingPertRemainder hc hω hK a b,
      fun _ hK ↦ bounded_sourceSingPertRemainder hc hK⟩,
    integral_sourceSingPertF1_eq_zero c, contDiff_sourcePhi0 hc, isHurwitzStable_filterA⟩

end RegularityVerification

end Papers.arxiv_2203_16808
