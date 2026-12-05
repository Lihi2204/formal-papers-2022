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

public import Papers.arxiv_2203_16808.SourceSeekingEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2203_16808.PeriodicBVP

/-!
# Rotating-Frame 3D Source-Seeking First-Order Corrector and Averaged Field (`arXiv:2203.16808v1`)

Explicit evaluation of the first-order periodic corrector `\bm{\varphi}_1` and exact derivation
of the reduced-order averaged vector field `\bar{\mathbf{f}}`
(–) for Abdelgalil, Eldesoukey, and Taha,
*Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking*
(`arXiv:2203.16808v1`, `3d_source_seeking.tex`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2203_16808.sourceReducedPhi1`,
  `Papers.arxiv_2203_16808.reducedPhi1_sourceSeeking`,
  `Papers.arxiv_2203_16808.filterC_reducedPhi1_sourceSeeking`,
  `Papers.arxiv_2203_16808.reducedAvgField_sourceSeeking`.

## Source correspondence (`arXiv:2203.16808v1`, `3d_source_seeking.tex`)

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

private abbrev StateSpace := EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ
private abbrev FilterSpace := EuclideanSpace ℝ (Fin 2)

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

private lemma two_mul_add_two_pi_sub (τ θ : ℝ) :
    2 * (τ + 2 * Real.pi) - θ = (2 * τ - θ) + 2 * Real.pi + 2 * Real.pi := by ring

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

private lemma integral_fst_pair {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {f : ℝ → E₀ × F₀} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    (∫ t in a..b, f t).1 = ∫ t in a..b, (f t).1 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ E₀ F₀) hf).symm

private lemma integral_snd_pair {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {f : ℝ → E₀ × F₀} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    (∫ t in a..b, f t).2 = ∫ t in a..b, (f t).2 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.snd ℝ E₀ F₀) hf).symm


/-! ### 3. Explicit First-Order Periodic Corrector `reducedPhi1` -/

section FirstOrderCorrector

/-- Explicit `2 * Real.pi`-periodic first-order boundary-layer corrector `φ₁(x, τ)` solving
`∂_τ φ₁ = filterA φ₁ + reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) x τ`. -/
noncomputable def sourceReducedPhi1 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let a₀ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1))
  let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
  let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
  WithLp.toLp 2
    ![(-(a₂ / 2)) * Real.cos τ + (a₁ / 2) * Real.sin τ - (4 / 25 : ℝ) * a₀ *
        Real.cos (2 * τ - c x.1) - (28 / 25 : ℝ) * a₀ * Real.sin (2 * τ - c x.1),
      ((a₁ - a₂) / 2) * Real.cos τ + ((a₁ + a₂) / 2) * Real.sin τ - (2 / 5 : ℝ) * a₀ *
        Real.cos (2 * τ - c x.1) - (4 / 5 : ℝ) * a₀ * Real.sin (2 * τ - c x.1)]

/-- Definitional unfolding of `Papers.arxiv_2203_16808.sourceReducedPhi1`. -/
theorem sourceReducedPhi1_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sourceReducedPhi1 c x τ =
      let a₀ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1))
      let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
      let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
      WithLp.toLp 2
        ![(-(a₂ / 2)) * Real.cos τ + (a₁ / 2) * Real.sin τ - (4 / 25 : ℝ) * a₀ *
            Real.cos (2 * τ - c x.1) - (28 / 25 : ℝ) * a₀ * Real.sin (2 * τ - c x.1),
          ((a₁ - a₂) / 2) * Real.cos τ + ((a₁ + a₂) / 2) * Real.sin τ - (2 / 5 : ℝ) * a₀ *
            Real.cos (2 * τ - c x.1) - (4 / 5 : ℝ) * a₀ * Real.sin (2 * τ - c x.1)] := rfl

/-- `2 * Real.pi`-periodicity of `Papers.arxiv_2203_16808.sourceReducedPhi1` in `τ`. -/
@[simp, grind =]
theorem sourceReducedPhi1_periodic (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sourceReducedPhi1 c x (τ + 2 * Real.pi) = sourceReducedPhi1 c x τ := by
  simp only [sourceReducedPhi1_def, two_mul_add_two_pi_sub, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private lemma reducedB1_sourceSeeking_eq {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : Differentiable ℝ c) (x : StateSpace) (τ : ℝ) :
    reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) x τ =
      let a₀ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1))
      let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
      let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
      WithLp.toLp 2
        ![-(2 * a₀ * Real.cos (2 * τ - c x.1)),
          a₁ * Real.cos τ + a₂ * Real.sin τ - 2 * a₀ * Real.cos (2 * τ - c x.1)] := by
  have hd := ((hc x.1).hasFDerivAt.comp x hasFDerivAt_fst).smul_const
    (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ))
  have hφ0_eq : sourcePhi0 c = fun y : StateSpace ↦
      (c ∘ Prod.fst) y • WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) := funext fun y ↦ sourcePhi0_def c y
  rw [reducedB1_def, hφ0_eq, hd.fderiv, sourceSingPertG1_def, sourceSensorOffset_def,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hlin : fderiv ℝ c x.1
      (WithLp.toLp 2 (Real.cos τ • (x.2 *ᵥ basisVec2) + Real.sin τ • (x.2 *ᵥ basisVec3))) =
      Real.cos τ * fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2)) +
        Real.sin τ * fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3)) := by
    have hvec : WithLp.toLp 2 (Real.cos τ • (x.2 *ᵥ basisVec2) + Real.sin τ • (x.2 *ᵥ basisVec3)) =
        Real.cos τ • WithLp.toLp 2 (x.2 *ᵥ basisVec2) +
          Real.sin τ • WithLp.toLp 2 (x.2 *ᵥ basisVec3) := rfl
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  ext i; fin_cases i <;> simp [sourceSingPertF1_fst, filterB_def, map_smul] <;> ring

private lemma hasDerivAt_sourceReducedPhi1 {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : Differentiable ℝ c) (x : StateSpace) (τ : ℝ) :
    HasDerivAt (sourceReducedPhi1 c x)
      (filterA (sourceReducedPhi1 c x τ) +
        reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) x τ) τ := by
  let a₀ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1))
  let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
  let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
  have hα : HasDerivAt (fun t ↦ 2 * t - c x.1) 2 τ :=
    (((hasDerivAt_id' (𝕜 := ℝ) τ).const_mul (2 : ℝ)).sub_const (c x.1)).congr_deriv (by ring)
  have hcos2 : HasDerivAt (fun t ↦ Real.cos (2 * t - c x.1)) (-2 * Real.sin (2 * τ - c x.1)) τ :=
    ((Real.hasDerivAt_cos (2 * τ - c x.1)).scomp (h := fun t ↦ 2 * t - c x.1) τ hα).congr_deriv
      (by ring)
  have hsin2 : HasDerivAt (fun t ↦ Real.sin (2 * t - c x.1)) (2 * Real.cos (2 * τ - c x.1)) τ :=
    ((Real.hasDerivAt_sin (2 * τ - c x.1)).scomp (h := fun t ↦ 2 * t - c x.1) τ hα).congr_deriv
      (by ring)
  have hd0 := ((((Real.hasDerivAt_cos τ).const_mul (-(a₂ / 2))).add
      ((Real.hasDerivAt_sin τ).const_mul (a₁ / 2))).sub
      (hcos2.const_mul ((4 / 25 : ℝ) * a₀))).sub (hsin2.const_mul ((28 / 25 : ℝ) * a₀))
  have hd1 := ((((Real.hasDerivAt_cos τ).const_mul ((a₁ - a₂) / 2)).add
      ((Real.hasDerivAt_sin τ).const_mul ((a₁ + a₂) / 2))).sub
      (hcos2.const_mul ((2 / 5 : ℝ) * a₀))).sub (hsin2.const_mul ((4 / 5 : ℝ) * a₀))
  let e0 : FilterSpace := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e1 : FilterSpace := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  have he0 : ∀ i : Fin 2, e0.ofLp i = ![1, 0] i := fun _ ↦ rfl
  have he1 : ∀ i : Fin 2, e1.ofLp i = ![0, 1] i := fun _ ↦ rfl
  have hvec : HasDerivAt (fun t ↦ sourceReducedPhi1 c x t)
      ((-(a₂ / 2) * -Real.sin τ + a₁ / 2 * Real.cos τ -
          4 / 25 * a₀ * (-2 * Real.sin (2 * τ - c x.1)) -
          28 / 25 * a₀ * (2 * Real.cos (2 * τ - c x.1))) • e0 +
        ((a₁ - a₂) / 2 * -Real.sin τ + (a₁ + a₂) / 2 * Real.cos τ -
          2 / 5 * a₀ * (-2 * Real.sin (2 * τ - c x.1)) -
          4 / 5 * a₀ * (2 * Real.cos (2 * τ - c x.1))) • e1) τ := by
    rw [show (fun t ↦ sourceReducedPhi1 c x t) =
        fun t ↦ (-(a₂ / 2) * Real.cos t + a₁ / 2 * Real.sin t -
            4 / 25 * a₀ * Real.cos (2 * t - c x.1) -
            28 / 25 * a₀ * Real.sin (2 * t - c x.1)) • e0 +
          ((a₁ - a₂) / 2 * Real.cos t + (a₁ + a₂) / 2 * Real.sin t -
            2 / 5 * a₀ * Real.cos (2 * t - c x.1) -
            4 / 5 * a₀ * Real.sin (2 * t - c x.1)) • e1 from by
      ext t i; fin_cases i <;>
        simp [he0, he1, sourceReducedPhi1_def, a₀, a₁, a₂]]
    exact (hd0.smul_const e0).add (hd1.smul_const e1)
  refine hvec.congr_deriv ?_
  rw [reducedB1_sourceSeeking_eq hc]
  ext i; fin_cases i <;>
    simp [he0, he1, filterA_apply, sourceReducedPhi1_def, a₀, a₁, a₂] <;>
    ring

/-- **Explicit first-order periodic corrector**: for `c ∈ C¹(ℝ³; ℝ)`, `reducedPhi1` for the
rotating-frame 3D source-seeking system equals `Papers.arxiv_2203_16808.sourceReducedPhi1`. -/
theorem reducedPhi1_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 1 c)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    reducedPhi1 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
      (sourceSingPertG1 c) x τ = sourceReducedPhi1 c x τ := by
  have hc_diff : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hb_cont : ∀ z, Continuous (reducedB1 (sourcePhi0 c) (sourceSingPertF1 c)
      (sourceSingPertG1 c) z) := fun z ↦ by
    rw [show reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) z =
        fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![-(2 * fderiv ℝ c z.1 (WithLp.toLp 2 (z.2 *ᵥ basisVec1)) * Real.cos (2 * s - c z.1)),
            fderiv ℝ c z.1 (WithLp.toLp 2 (z.2 *ᵥ basisVec2)) * Real.cos s +
              fderiv ℝ c z.1 (WithLp.toLp 2 (z.2 *ᵥ basisVec3)) * Real.sin s -
              2 * fderiv ℝ c z.1 (WithLp.toLp 2 (z.2 *ᵥ basisVec1)) * Real.cos (2 * s - c z.1)] from
      funext fun s ↦ reducedB1_sourceSeeking_eq hc_diff z s]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm).continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> continuity)
  have hb_per : ∀ z s,
      reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) z (s + 2 * Real.pi) =
        reducedB1 (sourcePhi0 c) (sourceSingPertF1 c) (sourceSingPertG1 c) z s := fun z s ↦ by
    rw [reducedB1_sourceSeeking_eq hc_diff, reducedB1_sourceSeeking_eq hc_diff]
    simp only [two_mul_add_two_pi_sub, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have huniq := eq_periodicBVPSol_of_periodic_hasDerivAt isHurwitzStable_filterA Real.two_pi_pos
    hb_cont hb_per x (sourceReducedPhi1_periodic c x) (hasDerivAt_sourceReducedPhi1 hc_diff x)
  rw [reducedPhi1_def]; exact congrFun huniq.symm τ

/-- Closed-form narrow band-pass filter output `filterC (reducedPhi1 ... x τ)` along the
first-order periodic corrector. -/
theorem filterC_reducedPhi1_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 1 c)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    filterC (reducedPhi1 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertG1 c) x τ) =
      (1 / 2 : ℝ) * (fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2)) * Real.cos τ +
        fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3)) * Real.sin τ) +
      (-(6 / 25 : ℝ) * Real.cos (2 * τ - c x.1) + (8 / 25 : ℝ) * Real.sin (2 * τ - c x.1)) *
        fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1)) := by
  rw [reducedPhi1_sourceSeeking hc, filterC_apply, sourceReducedPhi1_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end FirstOrderCorrector

/-! ### 4. Reduced-Order Averaged Vector Field Identity -/

section ReducedAveragedEvaluation

private lemma int2pi {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) :=
  hf.intervalIntegrable _ _

private lemma integral_cos_sq_two_pi :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 2 = Real.pi := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ (t + Real.sin t * Real.cos t) / 2) (Real.cos s ^ 2) s := fun s _ ↦
    (((hasDerivAt_id' s).add ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))).div_const
      (2 : ℝ)).congr_deriv (by have hsc := Real.sin_sq_add_cos_sq s; simp; linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (int2pi (by continuity))]; simp

private lemma integral_sin_sq_two_pi :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s ^ 2 = Real.pi := by
  have hadd := intervalIntegral.integral_add
    (int2pi (by continuity : Continuous fun s ↦ Real.sin s ^ 2))
    (int2pi (by continuity : Continuous fun s ↦ Real.cos s ^ 2))
  simp_rw [Real.sin_sq_add_cos_sq] at hadd
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_cos_sq_two_pi] at hadd; linarith

private lemma integral_sin_mul_cos_two_pi :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s * Real.cos s = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin s * Real.cos s) s := fun s _ ↦
    (((Real.hasDerivAt_sin s).pow 2).div_const (2 : ℝ)).congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (int2pi (by continuity))]; simp

private lemma integral_trig_two_mul_sub_two_pi (θ : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s - θ) * Real.sin s) = 0 ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s - θ) * Real.cos s) = 0 ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * s - θ) * Real.sin s) = 0 ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * s - θ) * Real.cos s) = 0 := by
  have h1 : ∀ s, 2 * s - θ + s = (3 : ℕ) * s - θ := fun s ↦ by push_cast; ring
  have h2 : ∀ s, 2 * s - θ - s = (1 : ℕ) * s - θ := fun s ↦ by push_cast; ring
  have hlin {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hfh : ∫ s in (0 : ℝ)..(2 * Real.pi), f s = 0)
      (hgh : ∫ s in (0 : ℝ)..(2 * Real.pi), g s = 0)
      (heq : ∀ s, h s = (1 / 2 : ℝ) * (f s + g s)) :
      ∫ s in (0 : ℝ)..(2 * Real.pi), h s = 0 := by
    rw [show h = fun s ↦ (1 / 2 : ℝ) * (f s + g s) from funext heq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (int2pi hf) (int2pi hg), hfh, hgh]; ring
  have hlin_sub {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hfh : ∫ s in (0 : ℝ)..(2 * Real.pi), f s = 0)
      (hgh : ∫ s in (0 : ℝ)..(2 * Real.pi), g s = 0)
      (heq : ∀ s, h s = (1 / 2 : ℝ) * (f s - g s)) :
      ∫ s in (0 : ℝ)..(2 * Real.pi), h s = 0 := by
    rw [show h = fun s ↦ (1 / 2 : ℝ) * (f s - g s) from funext heq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (int2pi hf) (int2pi hg), hfh, hgh]; ring
  have hs3 := integral_sin_nat_mul_sub_two_pi 3 (by norm_num) θ
  have hs1 := integral_sin_nat_mul_sub_two_pi 1 one_ne_zero θ
  have hc3 := integral_cos_nat_mul_sub_two_pi 3 (by norm_num) θ
  have hc1 := integral_cos_nat_mul_sub_two_pi 1 one_ne_zero θ
  exact ⟨hlin_sub (by continuity) (by continuity) hs3 hs1 fun s ↦ by
      rw [← h1, ← h2, Real.sin_add (2 * s - θ) s, Real.sin_sub (2 * s - θ) s]; ring,
    hlin (by continuity) (by continuity) hc3 hc1 fun s ↦ by
      rw [← h1, ← h2, Real.cos_add (2 * s - θ) s, Real.cos_sub (2 * s - θ) s]; ring,
    hlin_sub (by continuity) (by continuity) hc1 hc3 fun s ↦ by
      rw [← h1, ← h2, Real.cos_add (2 * s - θ) s, Real.cos_sub (2 * s - θ) s]; ring,
    hlin (by continuity) (by continuity) hs3 hs1 fun s ↦ by
      rw [← h1, ← h2, Real.sin_add (2 * s - θ) s, Real.sin_sub (2 * s - θ) s]; ring⟩

private lemma integral_cos_two_mul_two_pi :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s) = 0 := by
  simpa using integral_cos_nat_mul_sub_two_pi 2 (by norm_num) 0

private lemma reducedTildeF2_sourceSeeking_eq (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : StateSpace) (τ₁ : ℝ) :
    reducedTildeF2 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
      (sourceSingPertF2 c) (sourceSingPertG1 c) x τ₁ =
      let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
      let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
      let cφ := filterC (reducedPhi1 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertG1 c) x τ₁)
      ((2 * Real.sin (2 * τ₁ - c x.1) *
          (a₁ * Real.cos τ₁ + a₂ * Real.sin τ₁)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        (cφ * (-Real.sin τ₁)) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec2) +
          (cφ * Real.cos τ₁) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec3)) := by
  let L_mat : FilterSpace →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (rightMulMatCLM (TauCeti.crossProductMatrix ℝ
      (-Real.sin τ₁ • basisVec2 + Real.cos τ₁ • basisVec3))).comp
      ((ContinuousLinearMap.toSpanSingleton ℝ x.2).comp filterC)
  let L : FilterSpace →L[ℝ] StateSpace :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (Matrix (Fin 3) (Fin 3) ℝ)).comp L_mat
  have heq : (fun w : FilterSpace ↦ sourceSingPertF1 c x w τ₁) =
      fun w ↦ ((2 * Real.cos (2 * τ₁ - c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1), 0) + L w := by
    funext w; refine Prod.ext (by simp [L, sourceSingPertF1_fst]) ?_
    have hrot : sourceRotAngVel w τ₁ =
        (-w.ofLp 0 + w.ofLp 1) • (-Real.sin τ₁ • basisVec2 + Real.cos τ₁ • basisVec3) := by
      ext i; fin_cases i <;>
        simp [sourceRotAngVel_def, filterC_apply, basisVec2_def, basisVec3_def]
    have hrot_mat : x.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel w τ₁) =
        (-w.ofLp 0 + w.ofLp 1) • (x.2 * TauCeti.crossProductMatrix ℝ
          (-Real.sin τ₁ • basisVec2 + Real.cos τ₁ • basisVec3)) := by
      rw [hrot, map_smul, Matrix.mul_smul]
    simp [L, L_mat, sourceSingPertF1_snd, hrot_mat, rightMulMatCLM_apply]
  have hf1_at : HasFDerivAt (fun w : FilterSpace ↦ sourceSingPertF1 c x w τ₁) L
      (sourcePhi0 c x) := by
    rw [heq]; exact L.hasFDerivAt.const_add _
  have hfd : fderiv ℝ (fun w : FilterSpace ↦ sourceSingPertF1 c x w τ₁) (sourcePhi0 c x) = L :=
    hf1_at.fderiv
  rw [reducedTildeF2_def, reducedC_def]
  erw [hfd]
  rw [sourceSingPertF2_def, sourceSensorOffset_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  have hlin : fderiv ℝ c x.1
      (WithLp.toLp 2 (Real.cos τ₁ • (x.2 *ᵥ basisVec2) + Real.sin τ₁ • (x.2 *ᵥ basisVec3))) =
      fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2)) * Real.cos τ₁ +
        fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3)) * Real.sin τ₁ := by
    have hvec : WithLp.toLp 2 (Real.cos τ₁ • (x.2 *ᵥ basisVec2) +
        Real.sin τ₁ • (x.2 *ᵥ basisVec3)) =
        Real.cos τ₁ • WithLp.toLp 2 (x.2 *ᵥ basisVec2) +
          Real.sin τ₁ • WithLp.toLp 2 (x.2 *ᵥ basisVec3) := rfl
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hlin]
  refine Prod.ext (add_zero _) ?_
  change (0 : Matrix (Fin 3) (Fin 3) ℝ) + L_mat _ = _
  rw [zero_add]
  dsimp only [L_mat, ContinuousLinearMap.coe_comp, Function.comp_apply, rightMulMatCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  simp only [map_add, map_smul]
  rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_smul,
    smul_smul]

private lemma continuous_reducedTildeF2_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 1 c) (x : StateSpace) :
    Continuous (fun τ₁ : ℝ ↦
      reducedTildeF2 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertF2 c) (sourceSingPertG1 c) x τ₁) := by
  simp_rw [reducedTildeF2_sourceSeeking_eq, filterC_reducedPhi1_sourceSeeking hc]; continuity

private lemma avg_reducedTildeF2_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 1 c) (x : StateSpace) :
    (2 * Real.pi)⁻¹ • ∫ τ₁ in (0 : ℝ)..(2 * Real.pi),
        reducedTildeF2 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
          (sourceSingPertF2 c) (sourceSingPertG1 c) x τ₁ =
      (0, x.2 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2)) := by
  let a₀ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec1))
  let a₁ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec2))
  let a₂ := fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ basisVec3))
  let g : ℝ → ℝ := fun τ₁ ↦ (1 / 2 : ℝ) * (a₁ * Real.cos τ₁ + a₂ * Real.sin τ₁) +
    (-(6 / 25 : ℝ) * Real.cos (2 * τ₁ - c x.1) + (8 / 25 : ℝ) * Real.sin (2 * τ₁ - c x.1)) * a₀
  have htrig := integral_trig_two_mul_sub_two_pi (c x.1)
  have hint_pair := (continuous_reducedTildeF2_sourceSeeking hc x).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hint_eq : (∫ τ₁ in (0 : ℝ)..(2 * Real.pi),
      reducedTildeF2 (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertF2 c) (sourceSingPertG1 c) x τ₁) =
      (0, (2 * Real.pi) • (x.2 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2))) := by
    refine Prod.ext ?_ ?_
    · rw [integral_fst_pair hint_pair]; simp_rw [reducedTildeF2_sourceSeeking_eq]
      rw [intervalIntegral.integral_smul_const,
        show (fun τ₁ : ℝ ↦
            2 * Real.sin (2 * τ₁ - c x.1) * (a₁ * Real.cos τ₁ + a₂ * Real.sin τ₁)) =
          fun τ₁ ↦ (2 * a₁) * (Real.sin (2 * τ₁ - c x.1) * Real.cos τ₁) +
            (2 * a₂) * (Real.sin (2 * τ₁ - c x.1) * Real.sin τ₁) from by ext τ₁; ring,
        intervalIntegral.integral_add (int2pi (by continuity)) (int2pi (by continuity))]
      simp [intervalIntegral.integral_const_mul, htrig.2.2.1, htrig.2.2.2]
    · rw [integral_snd_pair hint_pair]
      simp_rw [reducedTildeF2_sourceSeeking_eq, filterC_reducedPhi1_sourceSeeking hc]
      change (∫ τ₁ in (0 : ℝ)..(2 * Real.pi),
        (g τ₁ * (-Real.sin τ₁)) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec2) +
          (g τ₁ * Real.cos τ₁) • (x.2 * TauCeti.crossProductMatrix ℝ basisVec3)) = _
      rw [intervalIntegral.integral_add
          ((by continuity : Continuous fun τ₁ : ℝ ↦ (g τ₁ * (-Real.sin τ₁)) •
            (x.2 * TauCeti.crossProductMatrix ℝ basisVec2)).intervalIntegrable
            (μ := MeasureTheory.volume) 0 (2 * Real.pi))
          ((by continuity : Continuous fun τ₁ : ℝ ↦ (g τ₁ * Real.cos τ₁) •
            (x.2 * TauCeti.crossProductMatrix ℝ basisVec3)).intervalIntegrable
            (μ := MeasureTheory.volume) 0 (2 * Real.pi)),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
      have hint4 : ∀ (c₁ c₂ c₃ c₄ : ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ),
          Continuous f₁ → Continuous f₂ → Continuous f₃ → Continuous f₄ →
          (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), c₁ * f₁ τ₁ + c₂ * f₂ τ₁ + c₃ * f₃ τ₁ + c₄ * f₄ τ₁) =
            c₁ * (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), f₁ τ₁) +
              c₂ * (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), f₂ τ₁) +
              c₃ * (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), f₃ τ₁) +
              c₄ * (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), f₄ τ₁) := by
        intro c₁ c₂ c₃ c₄ f₁ f₂ f₃ f₄ h1 h2 h3 h4
        repeat' rw [intervalIntegral.integral_add (int2pi (by continuity)) (int2pi (by continuity))]
        simp only [intervalIntegral.integral_const_mul]
      have hI_sin : (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), g τ₁ * (-Real.sin τ₁)) =
          -(1 / 2 : ℝ) * a₂ * Real.pi := by
        rw [show (fun τ₁ ↦ g τ₁ * (-Real.sin τ₁)) = fun τ₁ ↦
            (-(1 / 2 : ℝ) * a₁) * (Real.sin τ₁ * Real.cos τ₁) +
              (-(1 / 2 : ℝ) * a₂) * Real.sin τ₁ ^ 2 +
              ((6 / 25 : ℝ) * a₀) * (Real.cos (2 * τ₁ - c x.1) * Real.sin τ₁) +
              (-(8 / 25 : ℝ) * a₀) * (Real.sin (2 * τ₁ - c x.1) * Real.sin τ₁) from by
          ext τ₁; dsimp only [g]; ring,
          hint4 _ _ _ _ _ _ _ _ (by continuity) (by continuity) (by continuity) (by continuity),
          integral_sin_mul_cos_two_pi, integral_sin_sq_two_pi, htrig.1, htrig.2.2.1]; ring
      have hI_cos : (∫ τ₁ in (0 : ℝ)..(2 * Real.pi), g τ₁ * Real.cos τ₁) =
          (1 / 2 : ℝ) * a₁ * Real.pi := by
        rw [show (fun τ₁ ↦ g τ₁ * Real.cos τ₁) = fun τ₁ ↦
            ((1 / 2 : ℝ) * a₁) * Real.cos τ₁ ^ 2 +
              ((1 / 2 : ℝ) * a₂) * (Real.sin τ₁ * Real.cos τ₁) +
              (-(6 / 25 : ℝ) * a₀) * (Real.cos (2 * τ₁ - c x.1) * Real.cos τ₁) +
              ((8 / 25 : ℝ) * a₀) * (Real.sin (2 * τ₁ - c x.1) * Real.cos τ₁) from by
          ext τ₁; dsimp only [g]; ring,
          hint4 _ _ _ _ _ _ _ _ (by continuity) (by continuity) (by continuity) (by continuity),
          integral_cos_sq_two_pi, integral_sin_mul_cos_two_pi, htrig.2.1, htrig.2.2.2]; ring
      have ha_eq (e : Fin 3 → ℝ) :
          (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) ⬝ᵥ e =
            fderiv ℝ c x.1 (WithLp.toLp 2 (x.2 *ᵥ e)) := by
        rw [← inner_gradient_left (𝕜 := ℝ), PiLp.inner_apply]
        generalize WithLp.ofLp (gradient c x.1) = v
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have ha1_eq : (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) 1 = a₁ := by
        simpa [a₁, basisVec2_def, dotProduct, Fin.sum_univ_three] using ha_eq basisVec2
      have ha2_eq : (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) 2 = a₂ := by
        simpa [a₂, basisVec3_def, dotProduct, Fin.sum_univ_three] using ha_eq basisVec3
      have havg_vel : sourceAvgAngVel c x.1 x.2 =
          (-(1 / 4 : ℝ) * a₂) • basisVec2 + ((1 / 4 : ℝ) * a₁) • basisVec3 := by
        ext i; fin_cases i <;>
          simp [sourceAvgAngVel_def, basisVec1_def, basisVec2_def, basisVec3_def, ha1_eq, ha2_eq]
      rw [hI_sin, hI_cos, havg_vel]
      simp only [map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [Real.two_pi_pos.ne'] <;> ring
  rw [hint_eq, Prod.smul_mk, smul_zero, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

private lemma clm_prod_apply_fst {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : E₁ × E₂ →L[ℝ] F₁) (g : E₁ × E₂ →L[ℝ] F₂) (v : E₁ × E₂) :
    ((f.prod g) v).1 = f v := rfl

private lemma hasFDerivAt_prodMk_zero {E₀ G₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {f : E₀ → G₀} {f' : E₀ →L[ℝ] G₀} {x : E₀}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun w : E₀ ↦ (f w, (0 : F₀))) (f'.prod 0) x :=
  hf.prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : F₀) x)

private lemma lieBracket_reducedTildeF1_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 1 c) (x : StateSpace) (τ₁ : ℝ) :
    VectorField.lieBracket ℝ
      (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
      (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x =
    ((2 * fderiv ℝ c x.1 (frameAxisCLM basisVec1 x.2) * (1 - Real.cos (2 * τ₁))) •
      frameAxisCLM basisVec1 x.2, 0) := by
  have hc_diff : Differentiable ℝ c := hc.differentiable one_ne_zero
  have htilde1 : ∀ (w : StateSpace) (τ : ℝ),
      reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ =
        ((2 * Real.cos (2 * τ - c w.1)) • frameAxisCLM basisVec1 w.2,
          (0 : Matrix (Fin 3) (Fin 3) ℝ)) := fun w τ ↦ by
    have hrot : sourceRotAngVel (sourcePhi0 c w) τ = 0 := by
      simp only [sourceRotAngVel_def, filterC_sourcePhi0, zero_smul]
    simp [sourceSingPertF1_def, hrot, frameAxisCLM_apply]
  have hint_tilde1 : ∀ (w : StateSpace) (τ₁ : ℝ),
      (∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂) =
        ((Real.sin (2 * τ₁ - c w.1) + Real.sin (c w.1)) • frameAxisCLM basisVec1 w.2,
          (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro w τ₁; simp_rw [htilde1]
    have hint := (by continuity : Continuous (fun τ₂ : ℝ ↦
      ((2 * Real.cos (2 * τ₂ - c w.1)) • frameAxisCLM basisVec1 w.2,
        (0 : Matrix (Fin 3) (Fin 3) ℝ)))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 τ₁
    refine Prod.ext ?_ (by rw [integral_snd_pair hint, intervalIntegral.integral_zero])
    rw [integral_fst_pair hint, intervalIntegral.integral_smul_const]; congr 1
    have hd : ∀ s ∈ uIcc (0 : ℝ) τ₁,
        HasDerivAt (fun t ↦ Real.sin (2 * t - c w.1)) (2 * Real.cos (2 * s - c w.1)) s :=
      fun s _ ↦ ((Real.hasDerivAt_sin (2 * s - c w.1)).scomp (h := fun t ↦ 2 * t - c w.1) s
        (((hasDerivAt_id' (𝕜 := ℝ) s).const_mul (2 : ℝ)).sub_const (c w.1))).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by continuity) (0 : ℝ) τ₁)]
    simp [sub_eq_add_neg, Real.sin_neg]
  have hDc_x := (hc_diff x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have hq_x := (frameAxisCLM basisVec1).hasFDerivAt.comp x hasFDerivAt_snd
  have hU_deriv :=
    (hasFDerivAt_prodMk_zero (F₀ := Matrix (Fin 3) (Fin 3) ℝ)
      ((((Real.hasDerivAt_sin (2 * τ₁ - c x.1)).comp_hasFDerivAt (h₂ := Real.sin) x
          ((hasFDerivAt_const (𝕜 := ℝ) (2 * τ₁) x).sub hDc_x)).add
        ((Real.hasDerivAt_sin (c x.1)).comp_hasFDerivAt (h₂ := Real.sin) x
          hDc_x)).smul hq_x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ hint_tilde1 w τ₁)
  have hV_deriv :=
    (hasFDerivAt_prodMk_zero (F₀ := Matrix (Fin 3) (Fin 3) ℝ)
      ((((Real.hasDerivAt_cos (2 * τ₁ - c x.1)).comp_hasFDerivAt (h₂ := Real.cos) x
          ((hasFDerivAt_const (𝕜 := ℝ) (2 * τ₁) x).sub hDc_x)).const_mul (2 : ℝ)).smul
        hq_x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ htilde1 w τ₁)
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [hU_deriv.fderiv, hV_deriv.fderiv, hint_tilde1, htilde1]
  refine Prod.ext ?_ (by dsimp; exact sub_self 0)
  rw [Prod.fst_sub, clm_prod_apply_fst, clm_prod_apply_fst]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    smul_eq_mul]
  change (2 * Real.cos (2 * τ₁ - c x.1)) • frameAxisCLM basisVec1 0 +
      (2 * (-Real.sin (2 * τ₁ - c x.1) *
        (0 - fderiv ℝ c x.1 ((Real.sin (2 * τ₁ - c x.1) + Real.sin (c x.1)) •
          frameAxisCLM basisVec1 x.2)))) • frameAxisCLM basisVec1 x.2 -
    ((Real.sin (2 * τ₁ - c x.1) + Real.sin (c x.1)) • frameAxisCLM basisVec1 0 +
      (Real.cos (2 * τ₁ - c x.1) *
          (0 - fderiv ℝ c x.1 ((2 * Real.cos (2 * τ₁ - c x.1)) • frameAxisCLM basisVec1 x.2)) +
        Real.cos (c x.1) *
          fderiv ℝ c x.1 ((2 * Real.cos (2 * τ₁ - c x.1)) • frameAxisCLM basisVec1 x.2)) •
        frameAxisCLM basisVec1 x.2) = _
  simp only [map_zero, smul_zero, zero_add, zero_sub, map_smul, smul_eq_mul, ← sub_smul]
  congr 1
  set g₁ : ℝ := fderiv ℝ c x.1 (frameAxisCLM basisVec1 x.2)
  have hcos_add := Real.cos_add (c x.1) (2 * τ₁ - c x.1)
  rw [show c x.1 + (2 * τ₁ - c x.1) = 2 * τ₁ by ring] at hcos_add
  have hpyth := Real.sin_sq_add_cos_sq (2 * τ₁ - c x.1)
  linear_combination 2 * g₁ * hpyth + 2 * g₁ * hcos_add

private lemma inv_smul_integral_pair_zero_snd {E₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [CompleteSpace F₀] (s : ℝ) (f : ℝ → E₀) (hf : Continuous f) (a b : ℝ) :
    s • ∫ t in a..b, (f t, (0 : F₀)) = (s • ∫ t in a..b, f t, 0) := by
  have hint : IntervalIntegrable (fun t ↦ (f t, (0 : F₀))) MeasureTheory.volume a b :=
    (hf.prodMk continuous_const).intervalIntegrable a b
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, integral_fst_pair hint]
  · rw [Prod.smul_snd, integral_snd_pair hint, intervalIntegral.integral_zero, smul_zero]

private lemma avg_lieBracket_reducedTildeF1_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ 1 c) (x : StateSpace) :
    (2 * Real.pi)⁻¹ • ∫ τ₁ in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) • VectorField.lieBracket ℝ
          (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
          (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x =
      (((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        0) := by
  let q₁ : EuclideanSpace ℝ (Fin 3) := frameAxisCLM basisVec1 x.2
  let g₁ : ℝ := fderiv ℝ c x.1 q₁
  have hhalf : ∀ τ₁ : ℝ,
      (1 / 2 : ℝ) * (2 * g₁ * (1 - Real.cos (2 * τ₁))) = g₁ * (1 - Real.cos (2 * τ₁)) :=
    fun _ ↦ by ring
  have hfn : (fun τ₁ : ℝ ↦
      (1 / 2 : ℝ) • VectorField.lieBracket ℝ
        (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
        (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x) =
      fun τ₁ : ℝ ↦ ((g₁ * (1 - Real.cos (2 * τ₁))) • q₁, (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    funext τ₁
    rw [lieBracket_reducedTildeF1_sourceSeeking hc, Prod.smul_mk, smul_zero, smul_smul, hhalf]
  rw [hfn, inv_smul_integral_pair_zero_snd (2 * Real.pi)⁻¹
    (fun τ₁ : ℝ ↦ (g₁ * (1 - Real.cos (2 * τ₁))) • q₁)
    ((continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).smul continuous_const)
    0 (2 * Real.pi)]
  refine Prod.ext ?_ rfl
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (int2pi continuous_const) (int2pi (by continuity))]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_cos_two_mul_two_pi, sub_zero, smul_smul]
  refine congr_arg (· • q₁) ?_
  have hg1_dot : g₁ = (x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1) := by
    dsimp only [g₁, q₁, frameAxisCLM_apply]
    rw [← inner_gradient_left (𝕜 := ℝ), PiLp.inner_apply]
    simp [dotProduct, Fin.sum_univ_three]
  rw [hg1_dot]; field_simp [Real.two_pi_pos.ne']

private lemma intervalIntegral_pair_add_smul {E₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {f g : ℝ → E₀ × F₀} {a b : ℝ} {c : ℝ}
    (hf1 : Continuous fun t ↦ (f t).1) (hf2 : Continuous fun t ↦ (f t).2)
    (hg1 : Continuous fun t ↦ (g t).1) (hg2 : Continuous fun t ↦ (g t).2) :
    c • ∫ t in a..b, (f t + g t) =
      c • (∫ t in a..b, f t) + c • (∫ t in a..b, g t) := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf1.prodMk hf2).intervalIntegrable _ _
  have hg : IntervalIntegrable g MeasureTheory.volume a b :=
    (hg1.prodMk hg2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hf hg, smul_add]

/-- **Exact reduced-order averaged vector field identity**: for `c ∈ C¹(ℝ³; ℝ)`,
`reducedAvgField` applied to the rotating-frame 3D source-seeking system equals
`Papers.arxiv_2203_16808.sourceAvgField c`. -/
theorem reducedAvgField_sourceSeeking {c : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 1 c) :
    reducedAvgField (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
      (sourceSingPertF2 c) (sourceSingPertG1 c) = sourceAvgField c := by
  funext x
  rw [reducedAvgField_def]
  have hlb_eq : (fun τ₁ : ℝ ↦
      (1 / 2 : ℝ) • VectorField.lieBracket ℝ
        (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
        (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x) =
      fun τ₁ : ℝ ↦
        (((1 / 2 : ℝ) * (2 * fderiv ℝ c x.1 (frameAxisCLM basisVec1 x.2) *
          (1 - Real.cos (2 * τ₁)))) • frameAxisCLM basisVec1 x.2,
          (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    funext τ₁
    rw [lieBracket_reducedTildeF1_sourceSeeking hc x, Prod.smul_mk, smul_smul, smul_zero]
  have htf2_c := continuous_reducedTildeF2_sourceSeeking hc x
  have hlb1_c : Continuous (fun τ₁ : ℝ ↦
      ((1 / 2 : ℝ) • VectorField.lieBracket ℝ
        (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
        (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x).1) := by
    rw [show (fun τ₁ : ℝ ↦
        ((1 / 2 : ℝ) • VectorField.lieBracket ℝ
          (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
          (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x).1) =
        fun τ₁ : ℝ ↦
          ((1 / 2 : ℝ) * (2 * fderiv ℝ c x.1 (frameAxisCLM basisVec1 x.2) *
            (1 - Real.cos (2 * τ₁)))) • frameAxisCLM basisVec1 x.2 from
      funext fun τ₁ ↦ congrArg Prod.fst (congrFun hlb_eq τ₁)]
    continuity
  have hlb2_c : Continuous (fun τ₁ : ℝ ↦
      ((1 / 2 : ℝ) • VectorField.lieBracket ℝ
        (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
        (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x).2) := by
    rw [show (fun τ₁ : ℝ ↦
        ((1 / 2 : ℝ) • VectorField.lieBracket ℝ
          (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₂)
          (fun w ↦ reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) w τ₁) x).2) =
        fun _ : ℝ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ) from
      funext fun τ₁ ↦ congrArg Prod.snd (congrFun hlb_eq τ₁)]
    exact continuous_const
  rw [intervalIntegral_pair_add_smul (continuous_fst.comp htf2_c) (continuous_snd.comp htf2_c)
      hlb1_c hlb2_c,
    avg_reducedTildeF2_sourceSeeking hc x,
    avg_lieBracket_reducedTildeF1_sourceSeeking hc x, sourceAvgField_def]
  simp

end ReducedAveragedEvaluation

end Papers.arxiv_2203_16808
