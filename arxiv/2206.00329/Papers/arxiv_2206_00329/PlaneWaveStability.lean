/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00329.Dispersion

import PaperLib.Analysis.ODE.ComplexQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Plane-Wave Linear Stability Analysis and Dispersion Characterization

Plane-wave calculus, dispersion relations, Routh–Hurwitz criteria, and the linear instability
theorem from Section 4.1 of `arXiv:2206.00329v1`, proved under standard Lean axioms.

## Source correspondence & errata

* `arXiv:2206.00329v1` (`main.tex`, Section 4.1): `\eqref{eq:stab}`,
  `\eqref{eq:condition_existence}`, Proposition `\label{prop:linearStability}` (`\eqref{alphaA}`,
  `\eqref{eq:stable_case}`, `\eqref{alphaB}`, `\eqref{eq:RH1}`, `\eqref{eq:RH2}`), and Theorem
  `\label{th:linear_stability}` (`\eqref{eq:instability_condition}`).
* Erratum on `\eqref{alphaB}` (`main.tex` line 605): prints `d₁ (ρ₀ d₃ k₁² - d₂ k₀²)` instead of
  `d₁ (d₃ k₁² - d₂ k₀²)` (`dispPoly`, matching `\eqref{eq:condition_existence}`, `\eqref{eq:RH2}`);
  `exists_counterexample_dispPolySource` gives a positive-parameter counterexample (`ρ₀ = 1 / 4`).
-/

public section

open MeasureTheory Complex
open scoped RealInnerProductSpace Laplacian

namespace Papers.arxiv_2206_00329

private def unitRotEquiv {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have hunit : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  refine
    { toFun := fun x ↦ WithLp.toLp 2 ![u 0 * x 0 - u 1 * x 1, u 1 * x 0 + u 0 * x 1]
      invFun := fun y ↦ WithLp.toLp 2 ![u 0 * y 0 + u 1 * y 1, -u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun x ↦ by
        ext j; fin_cases j <;> simp <;>
          [linear_combination x.ofLp 0 * hunit; linear_combination x.ofLp 1 * hunit]
      right_inv := fun y ↦ by
        ext j; fin_cases j <;> simp <;>
          [linear_combination y.ofLp 0 * hunit; linear_combination y.ofLp 1 * hunit]
      norm_map' := fun x ↦ by
        let v : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![u 0 * x 0 - u 1 * x 1, u 1 * x 0 + u 0 * x 1]
        change ‖v‖ = ‖x‖
        have hsq : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Real.norm_eq_abs, sq_abs]
          linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hunit
        nlinarith [norm_nonneg v, norm_nonneg x] }

private lemma fourierTransform2D_integrable {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ_int : Integrable ϕ volume) (k : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ)) * (ϕ x : ℂ)) volume := by
  refine (Complex.ofRealCLM.integrable_comp hϕ_int).bdd_mul (c := 1) (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [show -Complex.I * (⟪k, x⟫ : ℂ) = ((-⟪k, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma fourierTransform2D_eq_radialFourierTransform {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D ϕ k = (radialFourierTransform ϕ ‖k‖ : ℂ) := by
  have hrot_eq : fourierTransform2D ϕ k =
      fourierTransform2D ϕ (‖k‖ • EuclideanSpace.single 0 (1 : ℝ)) := by
    by_cases hk : k = 0
    · simp [hk]
    · have hnorm_ne : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      let R := unitRotEquiv (u := ‖k‖⁻¹ • k) (by simp [norm_smul, hnorm_ne])
      let k₀ : EuclideanSpace ℝ (Fin 2) := ‖k‖ • EuclideanSpace.single 0 (1 : ℝ)
      have hRk : R k₀ = k := by
        ext j; fin_cases j <;> simp [R, k₀, unitRotEquiv, mul_inv_cancel_left₀ hnorm_ne]
      rw [fourierTransform2D_def, fourierTransform2D_def]; nth_rw 1 [← hRk]
      rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change Complex.exp (-Complex.I * (⟪R k₀, R y⟫ : ℂ)) * (ϕ (R y) : ℂ) = _
      have hϕ_eq : ϕ (R y) = ϕ y := (isRotationallyInvariant_def ϕ ▸ hϕ_rot) (R y) y (R.norm_map y)
      rw [R.inner_map_map, hϕ_eq]
  rw [hrot_eq, radialFourierTransform_def]
  set k₀ : EuclideanSpace ℝ (Fin 2) := ‖k‖ • EuclideanSpace.single 0 (1 : ℝ)
  have him : (fourierTransform2D ϕ k₀).im = 0 := by
    rw [fourierTransform2D_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (fourierTransform2D_integrable hϕ_int k₀)]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (Complex.exp (-Complex.I * (⟪k₀, x⟫ : ℂ)) * (ϕ x : ℂ)).im
    change ∫ x, g x = 0
    have hodd : ∀ x, g (-x) = -g x := fun x ↦ by
      dsimp only [g]
      have hϕ_even : ϕ (-x) = ϕ x := (isRotationallyInvariant_def ϕ ▸ hϕ_rot) (-x) x (norm_neg x)
      have h1 : -Complex.I * (⟪k₀, -x⟫ : ℂ) = ((⟪k₀, x⟫ : ℝ) : ℂ) * Complex.I := by
        rw [inner_neg_right]; push_cast; ring
      have h2 : -Complex.I * (⟪k₀, x⟫ : ℂ) = ((-⟪k₀, x⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hϕ_even, h1, h2, Complex.mul_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im]; simp [Real.sin_neg]
    have hneg := integral_neg_eq_self g volume; simp only [hodd, integral_neg] at hneg; linarith
  apply Complex.ext <;> simp [him]

private noncomputable def planeWavePhase (k x : EuclideanSpace ℝ (Fin 2)) (α : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ))
private lemma hasDerivAt_planeWaveScalar_time (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ)
    (t : ℝ) : HasDerivAt (planeWaveScalar k α ρAmp x) (α * planeWaveScalar k α ρAmp x t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (⟪k, x⟫ : ℂ) + α * (s : ℂ)) α t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α |>.const_add
      (Complex.I * (⟪k, x⟫ : ℂ))
  have hmul := hlin.cexp.const_mul ρAmp
  rw [show (fun s : ℝ ↦ ρAmp * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ) + α * (s : ℂ))) =
    planeWaveScalar k α ρAmp x from funext fun s ↦ (planeWaveScalar_def k α ρAmp x s).symm] at hmul
  convert hmul using 1; rw [planeWaveScalar_def]; ring
private lemma hasDerivAt_planeWaveVec_time (k x : EuclideanSpace ℝ (Fin 2)) (α : ℂ)
    (ΩAmp : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (planeWaveVec k α ΩAmp x) (α • planeWaveVec k α ΩAmp x t) t := by
  have h := (hasDerivAt_planeWaveScalar_time k x α 1 t).smul_const ΩAmp
  rw [show (fun s ↦ planeWaveScalar k α 1 x s • ΩAmp) = planeWaveVec k α ΩAmp x by
    ext s j; rw [planeWaveVec_def, planeWaveScalar_def]; simp [mul_comm]] at h
  convert h using 1; ext j; simp [planeWaveVec_def, planeWaveScalar_def]; ring
private lemma contDiff_planeWaveScalar_space (k : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ planeWaveScalar k α ρAmp y t) := by
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ (⟪k, y⟫ : ℂ)) :=
    (Complex.ofRealCLM.comp (innerSL ℝ k)).contDiff
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ρAmp * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ) + α * (t : ℂ))) :=
    contDiff_const.mul (Complex.contDiff_exp.comp ((contDiff_const.mul hinner).add contDiff_const))
  convert hexp using 1; ext y; rw [planeWaveScalar_def]
private lemma contDiff_planeWaveVec_space (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ)
    (ΩAmp : Fin 2 → ℂ) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ planeWaveVec k α ΩAmp y t) := by
  rw [contDiff_pi]; intro j; convert contDiff_planeWaveScalar_space k α (ΩAmp j) t using 1
  ext y; rw [planeWaveVec_def, planeWaveScalar_def]
private lemma hasFDerivAt_planeWaveScalar_space (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ)
    (t : ℝ) : HasFDerivAt (fun y ↦ planeWaveScalar k α ρAmp y t)
      ((Complex.I * planeWaveScalar k α ρAmp x t) • (Complex.ofRealCLM.comp (innerSL ℝ k))) x := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ k)
  have hL : HasFDerivAt (fun y ↦ Complex.I * L y + α * (t : ℂ)) (Complex.I • L) x := by
    simpa using (L.hasFDerivAt.const_smul Complex.I).add_const (α * (t : ℂ))
  have hexp := hL.cexp.const_mul ρAmp
  rw [show (fun y ↦ ρAmp * Complex.exp (Complex.I * L y + α * (t : ℂ))) =
    fun y ↦ planeWaveScalar k α ρAmp y t by ext y; rw [planeWaveScalar_def]; simp [L]] at hexp
  convert hexp using 1; ext v; rw [planeWaveScalar_def]; simp [L]; ring
private lemma fderiv_planeWaveScalar_apply (k x v : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ)
    (t : ℝ) : fderiv ℝ (fun y ↦ planeWaveScalar k α ρAmp y t) x v =
      Complex.I * (⟪k, v⟫ : ℂ) * planeWaveScalar k α ρAmp x t := by
  rw [(hasFDerivAt_planeWaveScalar_space k x α ρAmp t).fderiv]; simp; ring
private lemma fderiv_planeWaveVec_apply (k x v : EuclideanSpace ℝ (Fin 2)) (α : ℂ)
    (ΩAmp : Fin 2 → ℂ) (t : ℝ) : fderiv ℝ (fun y ↦ planeWaveVec k α ΩAmp y t) x v =
      (Complex.I * (⟪k, v⟫ : ℂ)) • planeWaveVec k α ΩAmp x t := by
  have h := (hasFDerivAt_planeWaveScalar_space k x α 1 t).smul_const ΩAmp
  rw [show (fun y ↦ planeWaveScalar k α 1 y t • ΩAmp) = fun y ↦ planeWaveVec k α ΩAmp y t by
    ext y j; rw [planeWaveVec_def, planeWaveScalar_def]; simp [mul_comm]] at h
  rw [h.fderiv]; ext j; simp [planeWaveVec_def, planeWaveScalar_def]; ring

/-- Spatial convolution of `planeWaveScalar k α ρAmp` with `ϕ` multiplies by `ϕ̂(k)`. -/
theorem spatialConv_planeWaveScalar (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    spatialConv (planeWaveScalar k α ρAmp) ϕ x t =
      fourierTransform2D ϕ k * planeWaveScalar k α ρAmp x t := by
  rw [spatialConv_def, MeasureTheory.convolution_def]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ planeWaveScalar k α ρAmp (x - z) t * (ϕ z : ℂ)) volume x
  rw [integral_congr_ae (g := fun y ↦ planeWaveScalar k α ρAmp (x - (x - y)) t * (ϕ (x - y) : ℂ))
      (Filter.Eventually.of_forall fun y ↦ by simp [sub_sub_cancel]), hsub,
    show (fun z : EuclideanSpace ℝ (Fin 2) ↦ planeWaveScalar k α ρAmp (x - z) t * (ϕ z : ℂ)) =
      fun z ↦ planeWaveScalar k α ρAmp x t *
        (Complex.exp (-Complex.I * (⟪k, z⟫ : ℂ)) * (ϕ z : ℂ)) by
      ext z; rw [planeWaveScalar_def, planeWaveScalar_def, inner_sub_right]
      rw [show Complex.I * ((⟪k, x⟫ - ⟪k, z⟫ : ℝ) : ℂ) + α * (t : ℂ) =
        (Complex.I * (⟪k, x⟫ : ℂ) + α * (t : ℂ)) + (-Complex.I * (⟪k, z⟫ : ℂ)) by push_cast; ring,
        Complex.exp_add]; ring,
    integral_const_mul, ← fourierTransform2D_def, mul_comm]

/-- Iterated spatial convolution `(ρ₁ * ϕ) * ϕ` on a plane wave multiplies by `ϕ̂(k) ^ 2`. -/
theorem spatialConv_spatialConv_planeWaveScalar (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    spatialConv (spatialConv (planeWaveScalar k α ρAmp) ϕ) ϕ x t =
      (fourierTransform2D ϕ k) ^ 2 * planeWaveScalar k α ρAmp x t := by
  rw [show spatialConv (planeWaveScalar k α ρAmp) ϕ =
      planeWaveScalar k α (fourierTransform2D ϕ k * ρAmp) by
    ext y s; rw [spatialConv_planeWaveScalar, planeWaveScalar_def, planeWaveScalar_def, mul_assoc],
    spatialConv_planeWaveScalar, planeWaveScalar_def, planeWaveScalar_def]; ring

/-- The spatial Laplacian of `planeWaveScalar k α ρAmp` equals `-(‖k‖² : ℂ) * planeWaveScalar`. -/
theorem laplacian_planeWaveScalar (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    Δ (fun y ↦ planeWaveScalar k α ρAmp y t) x =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * planeWaveScalar k α ρAmp x t := by
  rw [congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := fun y ↦ planeWaveScalar k α ρAmp y t) (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ k)
  have hf1 : fderiv ℝ (fun y ↦ planeWaveScalar k α ρAmp y t) =
      fun y ↦ (Complex.I * planeWaveScalar k α ρAmp y t) • L := by
    ext y v; rw [(hasFDerivAt_planeWaveScalar_space k y α ρAmp t).fderiv]
  have hterm : ∀ i : Fin 2, iteratedFDeriv ℝ 2 (fun y ↦ planeWaveScalar k α ρAmp y t) x
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
      -((k i : ℂ) ^ 2) * planeWaveScalar k α ρAmp x t := fun i ↦ by
    rw [iteratedFDeriv_two_apply, hf1]
    have hscalar := hasFDerivAt_planeWaveScalar_space k x α (Complex.I * ρAmp) t
    rw [show (fun y ↦ planeWaveScalar k α (Complex.I * ρAmp) y t) =
      fun y ↦ Complex.I * planeWaveScalar k α ρAmp y t by
        ext y; rw [planeWaveScalar_def, planeWaveScalar_def, mul_assoc]] at hscalar
    rw [(hscalar.smul_const L).fderiv]
    have hbi : ⟪k, (EuclideanSpace.basisFun (Fin 2) ℝ) i⟫ = k i := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ofRealCLM_apply, L, hbi, planeWaveScalar_def, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_add, Complex.ofReal_pow]; ring

/-- The spatial bi-Laplacian `Δ²` of `planeWaveScalar` multiplies by `(‖k‖⁴ : ℂ)`. -/
theorem biLaplacian_planeWaveScalar (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    biLaplacian (fun y ↦ planeWaveScalar k α ρAmp y t) x =
      ((‖k‖ ^ 4 : ℝ) : ℂ) * planeWaveScalar k α ρAmp x t := by
  rw [biLaplacian_def, show Δ (fun y ↦ planeWaveScalar k α ρAmp y t) =
      fun y ↦ planeWaveScalar k α (-((‖k‖ ^ 2 : ℝ) : ℂ) * ρAmp) y t by
    ext y; rw [laplacian_planeWaveScalar, planeWaveScalar_def, planeWaveScalar_def, mul_assoc],
    laplacian_planeWaveScalar, planeWaveScalar_def, planeWaveScalar_def]; push_cast; ring

private lemma laplacian_planeWaveVec (k x : EuclideanSpace ℝ (Fin 2)) (α : ℂ) (ΩAmp : Fin 2 → ℂ)
    (t : ℝ) : Δ (fun y ↦ planeWaveVec k α ΩAmp y t) x =
      (-((‖k‖ ^ 2 : ℝ) : ℂ)) • planeWaveVec k α ΩAmp x t := by
  ext j
  have hcomp := (((contDiff_planeWaveVec_space k α ΩAmp t).contDiffAt (x := x)).of_le
    (by decide)).laplacian_CLM_comp_left
    (l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j)
  rw [show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j ∘
      fun y ↦ planeWaveVec k α ΩAmp y t) = fun y ↦ planeWaveScalar k α (ΩAmp j) y t by
    ext y; simp [planeWaveVec_def, planeWaveScalar_def], laplacian_planeWaveScalar] at hcomp
  simpa [planeWaveVec_def, planeWaveScalar_def] using hcomp.symm
private lemma spatialGrad_planeWaveScalar (k x : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (t : ℝ) :
    spatialGrad (fun y ↦ planeWaveScalar k α ρAmp y t) x =
      (Complex.I * planeWaveScalar k α ρAmp x t) • (fun j ↦ (k j : ℂ)) := by
  ext j; rw [spatialGrad_apply, fderiv_planeWaveScalar_apply, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial, Pi.smul_apply, smul_eq_mul]; ring
private lemma spatialDiv_planeWaveVec (k x : EuclideanSpace ℝ (Fin 2)) (α : ℂ) (ΩAmp : Fin 2 → ℂ)
    (t : ℝ) : spatialDiv (fun y ↦ planeWaveVec k α ΩAmp y t) x =
      Complex.I * dotComplex k ΩAmp * planeWavePhase k x α t := by
  rw [spatialDiv_def, dotComplex_def]
  have hterm : ∀ j : Fin 2,
      fderiv ℝ (fun y ↦ planeWaveVec k α ΩAmp y t j) x (EuclideanSpace.single j (1 : ℝ)) =
        Complex.I * ((k j : ℂ) * ΩAmp j) * planeWavePhase k x α t := fun j ↦ by
    rw [show (fun y ↦ planeWaveVec k α ΩAmp y t j) = fun y ↦ planeWaveScalar k α (ΩAmp j) y t by
      ext y; rw [planeWaveVec_def, planeWaveScalar_def], fderiv_planeWaveScalar_apply,
      EuclideanSpace.inner_single_right, planeWaveScalar_def]; simp [planeWavePhase]; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hterm 0, hterm 1]; ring

/-- Plane-wave substitution theorem: `(planeWaveScalar k α ρAmp, planeWaveVec k α ΩAmp)` solves
`IsLinearizedSolution` if and only if `(ρAmp, ΩAmp)` satisfies the algebraic amplitude system. -/
theorem isLinearizedSolution_planeWave_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) (α ρAmp : ℂ) (ΩAmp : Fin 2 → ℂ) :
    IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
      (planeWaveScalar k α ρAmp) (planeWaveVec k α ΩAmp) ↔
    (ρAmp * α + Complex.I * ((d₁ * ⟪k, Ω₀⟫ : ℝ) : ℂ) * ρAmp +
        Complex.I * ((ρ₀ * d₁ : ℝ) : ℂ) * dotComplex k ΩAmp =
      -((‖k‖ ^ 2 * (μ / ζ) * ρ₀ : ℝ) : ℂ) * ρAmp +
        ((‖k‖ ^ 4 * (1 / (κ * ζ)) * ρ₀ * (radialFourierTransform ϕ ‖k‖) ^ 2 : ℝ) : ℂ) *
          ρAmp * (1 - ((η / κ : ℝ) : ℂ) * α)) ∧
    ((ρ₀ : ℂ) • (α • ΩAmp) + ((ρ₀ * d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) • (Complex.I • ΩAmp) +
        (Complex.I * ρAmp * (d₃ : ℂ)) • projPerpComplex Ω₀ (fun j ↦ (k j : ℂ)) =
      -((‖k‖ ^ 2 * ρ₀ * γ_s : ℝ) : ℂ) • ΩAmp) ∧
    dotComplex Ω₀ ΩAmp = 0 := by
  rw [isLinearizedSolution_def]
  have hft := fourierTransform2D_eq_radialFourierTransform hϕ_rot hϕ_int k
  have hconv : spatialConv (spatialConv (planeWaveScalar k α ρAmp) ϕ) ϕ =
      planeWaveScalar k α (((radialFourierTransform ϕ ‖k‖ : ℂ) ^ 2) * ρAmp) := by
    ext y s; rw [spatialConv_spatialConv_planeWaveScalar, hft, planeWaveScalar_def,
      planeWaveScalar_def, mul_assoc]
  have hconv_dt : ∀ t,
      (fun y ↦ deriv (fun s ↦ spatialConv (spatialConv (planeWaveScalar k α ρAmp) ϕ) ϕ y s) t) =
        fun y ↦ planeWaveScalar k α (α * ((radialFourierTransform ϕ ‖k‖ : ℂ) ^ 2 * ρAmp)) y t := by
    intro t; ext y; rw [hconv, (hasDerivAt_planeWaveScalar_time k y α _ t).deriv,
      planeWaveScalar_def, planeWaveScalar_def]; ring
  have hscalar_ph : ∀ c x t, planeWaveScalar k α c x t = c * planeWavePhase k x α t :=
    fun c x t ↦ planeWaveScalar_def k α c x t
  have hvec_ph : ∀ x t, planeWaveVec k α ΩAmp x t = planeWavePhase k x α t • ΩAmp := fun x t ↦ by
    rw [planeWaveVec_def]; ext j; simp [planeWavePhase, mul_comm]
  refine (forall_congr' fun x ↦ forall_congr' fun t ↦ ?_).trans ⟨fun h ↦ h 0 0, fun h _ _ ↦ h⟩
  rw [and_iff_right (hasDerivAt_planeWaveScalar_time k x α ρAmp t).differentiableAt,
    and_iff_right (((contDiff_planeWaveScalar_space k α ρAmp t).contDiffAt).of_le (by decide)),
    and_iff_right (hasDerivAt_planeWaveVec_time k x α ΩAmp t).differentiableAt,
    and_iff_right (((contDiff_planeWaveVec_space k α ΩAmp t).contDiffAt).of_le (by decide)),
    and_iff_right (by
      rw [hconv]; exact ((contDiff_planeWaveScalar_space k α _ t).contDiffAt).of_le (by decide)),
    and_iff_right (by
      rw [hconv]; exact (hasDerivAt_planeWaveScalar_time k x α _ t).differentiableAt),
    and_iff_right (by
      rw [hconv_dt t]
      exact ((contDiff_planeWaveScalar_space k α _ t).contDiffAt).of_le (by decide))]
  have hph_ne : planeWavePhase k x α t ≠ 0 := Complex.exp_ne_zero _
  rw [(hasDerivAt_planeWaveScalar_time k x α ρAmp t).deriv, fderiv_planeWaveScalar_apply,
    spatialDiv_planeWaveVec, laplacian_planeWaveScalar, hconv_dt t, hconv,
    biLaplacian_planeWaveScalar, biLaplacian_planeWaveScalar,
    (hasDerivAt_planeWaveVec_time k x α ΩAmp t).deriv, fderiv_planeWaveVec_apply,
    spatialGrad_planeWaveScalar, laplacian_planeWaveVec]
  simp only [hscalar_ph, hvec_ph]
  rw [show dotComplex Ω₀ (planeWavePhase k x α t • ΩAmp) = 0 ↔ dotComplex Ω₀ ΩAmp = 0 by
    rw [dotComplex_smul_right, mul_eq_zero, or_iff_right hph_ne]]
  refine and_congr ?_ (and_congr_left fun hN ↦ ?_)
  · exact ⟨fun hR ↦ mul_right_cancel₀ hph_ne (by push_cast at hR ⊢; linear_combination hR),
      fun hR ↦ by push_cast at hR ⊢; linear_combination planeWavePhase k x α t * hR⟩
  · rw [projPerpComplex_of_dotComplex_eq_zero (Ω₀ := Ω₀)
      (w := (-((‖k‖ ^ 2 : ℝ) : ℂ)) • (planeWavePhase k x α t • ΩAmp))
      (by rw [dotComplex_smul_right, dotComplex_smul_right, hN, mul_zero, mul_zero])]
    constructor <;> intro hO <;> ext j <;> have hj := congr_fun hO j <;>
      simp only [Pi.add_apply, Pi.smul_apply, projPerpComplex_apply, dotComplex_smul_right,
        smul_eq_mul] at hj ⊢
    · exact mul_right_cancel₀ hph_ne (by push_cast at hj ⊢; linear_combination hj)
    · push_cast at hj ⊢; linear_combination planeWavePhase k x α t * hj

private lemma exists_nontrivial_two_by_two_iff (a b c d : ℂ) :
    (∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a * x + b * y = 0 ∧ c * x + d * y = 0) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨x, y, hx | hy, h1, h2⟩
    · exact (mul_eq_zero.mp (by linear_combination d * h1 - b * h2 :
        (a * d - b * c) * x = 0)).resolve_right hx
    · exact (mul_eq_zero.mp (by linear_combination a * h2 - c * h1 :
        (a * d - b * c) * y = 0)).resolve_right hy
  · intro hdet; by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha], by simp [hc]⟩
      · exact ⟨d, -c, Or.inr (neg_ne_zero.mpr hc), by linear_combination hdet, by ring⟩
    · exact ⟨-b, a, Or.inr ha, by ring, by linear_combination hdet⟩
private lemma dispFG_algebraic_eq {ρ₀ μ κ ζ η : ℝ} (hκ : κ ≠ 0) (hζ : ζ ≠ 0)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) (α : ℂ) :
    (dispG ρ₀ κ ζ η ϕ z : ℂ) * α - (dispF ρ₀ μ κ ζ ϕ z : ℂ) =
      α + ((z ^ 2 * (μ / ζ) * ρ₀ : ℝ) : ℂ) -
        ((z ^ 4 * (1 / (κ * ζ)) * ρ₀ * (radialFourierTransform ϕ z) ^ 2 : ℝ) : ℂ) *
          (1 - ((η / κ : ℝ) : ℂ) * α) := by
  rw [dispG_def, dispF_def]
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hζc : (ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ
  push_cast; field_simp [hκc, hζc]; ring

/-- Determinant criterion for existence of a non-trivial plane-wave solution: a non-trivial plane
wave exists for `(k, α)` if and only if the `2 × 2` dispersion determinant vanishes. -/
theorem hasNontrivialPlaneWave_iff_determinant {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : κ ≠ 0) (hζ : ζ ≠ 0) (hϕ_rot : IsRotationallyInvariant ϕ)
    (hϕ_int : Integrable ϕ volume) (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α ↔
      ((dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α - (dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℂ) +
          Complex.I * ((d₁ * ⟪k, Ω₀⟫ : ℝ) : ℂ)) *
        (α + Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) + ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ)) +
      ((d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [hasNontrivialPlaneWave_def]
  let A₁₁ : ℂ := (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α - (dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℂ) +
    Complex.I * ((d₁ * ⟪k, Ω₀⟫ : ℝ) : ℂ)
  let B₂₂ : ℂ := α + Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) + ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ)
  have hproj_k : projPerpComplex Ω₀ (fun j ↦ (k j : ℂ)) =
      fun j ↦ (⟪k, rot90 Ω₀⟫ : ℂ) * (rot90 Ω₀ j : ℂ) := by
    rw [projPerpComplex_eq_dotComplex_rot90 hΩ₀, dotComplex_ofReal, real_inner_comm]
  have hdot (w : ℂ) : dotComplex k (fun j ↦ w * (rot90 Ω₀ j : ℂ)) = w * (⟪k, rot90 Ω₀⟫ : ℂ) := by
    change dotComplex k (w • fun j ↦ (rot90 Ω₀ j : ℂ)) = _
    rw [dotComplex_smul_right, dotComplex_ofReal]
  have hFG := dispFG_algebraic_eq (ρ₀ := ρ₀) (μ := μ) (η := η) hκ hζ ϕ ‖k‖ α
  trans (∃ ρAmp w : ℂ, (ρAmp ≠ 0 ∨ w ≠ 0) ∧
    A₁₁ * ρAmp + (Complex.I * ((ρ₀ * d₁ * ⟪k, rot90 Ω₀⟫ : ℝ) : ℂ)) * w = 0 ∧
    (Complex.I * ((d₃ * ⟪k, rot90 Ω₀⟫ : ℝ) : ℂ)) * ρAmp + ((ρ₀ : ℂ) * B₂₂) * w = 0)
  · constructor
    · rintro ⟨ρAmp, ΩAmp, hne, hsol⟩
      rcases (isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α ρAmp ΩAmp).mp hsol with
        ⟨hRho, hOm, hNorm⟩
      obtain ⟨w, rfl⟩ := (dotComplex_eq_zero_iff_exists_smul_rot90 hΩ₀ ΩAmp).mp hNorm
      rw [hdot w] at hRho; rw [hproj_k] at hOm
      have hOm' : (fun j ↦ ((Complex.I * ((d₃ * ⟪k, rot90 Ω₀⟫ : ℝ) : ℂ)) * ρAmp +
          ((ρ₀ : ℂ) * B₂₂) * w) * (rot90 Ω₀ j : ℂ)) = 0 := by
        ext j; have hj := congr_fun hOm j; dsimp only [B₂₂]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        push_cast at hj ⊢; linear_combination hj
      exact ⟨ρAmp, w, hne.imp_right fun hΩne hw0 ↦ hΩne ((smul_rot90_eq_zero_iff hΩ₀ w).mpr hw0),
        by dsimp only [A₁₁]; rw [hFG]; push_cast at hRho ⊢; linear_combination hRho,
        (smul_rot90_eq_zero_iff hΩ₀ _).mp hOm'⟩
    · rintro ⟨ρAmp, w, hne', h1, hOm'⟩
      let ΩAmp : Fin 2 → ℂ := fun j ↦ w * (rot90 Ω₀ j : ℂ)
      refine ⟨ρAmp, ΩAmp, hne'.imp_right fun hwne hΩ0 ↦
        hwne ((smul_rot90_eq_zero_iff hΩ₀ w).mp hΩ0),
        (isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α ρAmp ΩAmp).mpr
          ⟨?_, ?_, (dotComplex_eq_zero_iff_exists_smul_rot90 hΩ₀ ΩAmp).mpr ⟨w, rfl⟩⟩⟩
      · rw [hdot w]; dsimp only [A₁₁] at h1; rw [hFG] at h1; push_cast at h1 ⊢
        linear_combination h1
      · rw [hproj_k]; ext j; dsimp only [B₂₂] at hOm'
        simp only [ΩAmp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast at hOm' ⊢; linear_combination (rot90 Ω₀ j : ℂ) * hOm'
  · rw [exists_nontrivial_two_by_two_iff]
    have hρc : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀.ne'
    rw [show A₁₁ * ((ρ₀ : ℂ) * B₂₂) - (Complex.I * ((ρ₀ * d₁ * ⟪k, rot90 Ω₀⟫ : ℝ) : ℂ)) *
        (Complex.I * ((d₃ * ⟪k, rot90 Ω₀⟫ : ℝ) : ℂ)) =
        (ρ₀ : ℂ) * (A₁₁ * B₂₂ + ((d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 : ℝ) : ℂ)) by
      push_cast; ring_nf; rw [Complex.I_sq]; ring, mul_eq_zero, or_iff_right hρc]

private lemma parallel_factor1_iff {ρ₀ μ κ ζ η d₁ : ℝ} {Ω₀ k : EuclideanSpace ℝ (Fin 2)}
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hk : ⟪k, rot90 Ω₀⟫ = 0) (α : ℂ) :
    (dispG ρ₀ κ ζ η ϕ ‖k‖ : ℂ) * α - (dispF ρ₀ μ κ ζ ϕ ‖k‖ : ℂ) +
      Complex.I * ((d₁ * ⟪k, Ω₀⟫ : ℝ) : ℂ) = 0 ↔
    α = alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k := by
  rw [norm_eq_abs_inner_of_inner_rot90_eq_zero hΩ₀ hk, alphaParallelDensity_def]
  have hGc : (dispG ρ₀ κ ζ η ϕ (|⟪k, Ω₀⟫|) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dispG_pos hρ₀.le hζ hη ϕ (|⟪k, Ω₀⟫|)).ne'
  push_cast; exact ⟨fun h ↦ by field_simp [hGc]; linear_combination h,
    fun h ↦ by rw [h]; field_simp [hGc]; ring⟩
private lemma parallel_factor2_iff (d₂ γ_s : ℝ) (Ω₀ k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    α + Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) + ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ) = 0 ↔
    α = alphaParallelOrient d₂ γ_s Ω₀ k := by
  rw [alphaParallelOrient_def]; push_cast
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Pure density plane-wave mode for `⟪k, rot90 Ω₀⟫ = 0`: a non-trivial scalar density perturbation
with zero orientation perturbation exists iff `α = alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k`. -/
theorem planeWave_parallel_density_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ k : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η) (hϕ_rot : IsRotationallyInvariant ϕ)
    (hϕ_int : Integrable ϕ volume) (hk : ⟪k, rot90 Ω₀⟫ = 0) (α : ℂ) :
    (∃ ρAmp : ℂ, ρAmp ≠ 0 ∧ IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
      (planeWaveScalar k α ρAmp) (planeWaveVec k α 0)) ↔
    α = alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k := by
  rw [← parallel_factor1_iff hρ₀ hΩ₀ hζ hη hk α]
  have hproj_zero : projPerpComplex Ω₀ (fun j ↦ (k j : ℂ)) = 0 := by
    rw [projPerpComplex_eq_dotComplex_rot90 hΩ₀, dotComplex_ofReal, real_inner_comm, hk]
    ext j; simp
  have hFG := dispFG_algebraic_eq (ρ₀ := ρ₀) (μ := μ) (η := η) hκ.ne' hζ.ne' ϕ ‖k‖ α
  constructor
  · rintro ⟨ρAmp, hρne, hsol⟩
    have h1 := ((isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α ρAmp 0).mp hsol).1
    rw [dotComplex_zero_right, mul_zero, add_zero] at h1
    apply mul_right_cancel₀ hρne; rw [zero_mul, hFG]; push_cast at h1 ⊢; linear_combination h1
  · intro hbr
    refine ⟨1, one_ne_zero, (isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α 1 0).mpr
      ⟨?_, by simp [hproj_zero], by simp⟩⟩
    rw [dotComplex_zero_right, mul_zero, add_zero]; rw [hFG] at hbr
    push_cast at hbr ⊢; linear_combination hbr

/-- Pure orientation plane-wave mode for `⟪k, rot90 Ω₀⟫ = 0`: a non-trivial orientation
perturbation with zero density perturbation exists iff `α = alphaParallelOrient d₂ γ_s Ω₀ k`. -/
theorem planeWave_parallel_orient_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ k : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume)
    (hk : ⟪k, rot90 Ω₀⟫ = 0) (α : ℂ) :
    (∃ ΩAmp : Fin 2 → ℂ, ΩAmp ≠ 0 ∧ IsLinearizedSolution ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ
      (planeWaveScalar k α 0) (planeWaveVec k α ΩAmp)) ↔
    α = alphaParallelOrient d₂ γ_s Ω₀ k := by
  rw [← parallel_factor2_iff d₂ γ_s Ω₀ k α]
  have hρc : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀.ne'
  constructor
  · rintro ⟨ΩAmp, hΩne, hsol⟩
    rcases (isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α 0 ΩAmp).mp hsol with
      ⟨_, hOm, hNorm⟩
    obtain ⟨w, rfl⟩ := (dotComplex_eq_zero_iff_exists_smul_rot90 hΩ₀ ΩAmp).mp hNorm
    have hwne : w ≠ 0 := fun hw0 ↦ hΩne ((smul_rot90_eq_zero_iff hΩ₀ w).mpr hw0)
    have hOm' : (fun j ↦ ((ρ₀ : ℂ) * (α + Complex.I * ((d₂ * ⟪k, Ω₀⟫ : ℝ) : ℂ) +
        ((‖k‖ ^ 2 * γ_s : ℝ) : ℂ)) * w) * (rot90 Ω₀ j : ℂ)) = 0 := by
      ext j; have hj := congr_fun hOm j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_mul,
        add_zero] at hj ⊢; push_cast at hj ⊢; linear_combination hj
    exact ((mul_eq_zero.mp ((smul_rot90_eq_zero_iff hΩ₀ _).mp hOm')).resolve_right hwne
      |> mul_eq_zero.mp).resolve_left hρc
  · intro hbr
    let ΩAmp : Fin 2 → ℂ := fun j ↦ 1 * (rot90 Ω₀ j : ℂ)
    refine ⟨ΩAmp, fun h0 ↦ one_ne_zero ((smul_rot90_eq_zero_iff hΩ₀ 1).mp h0),
      (isLinearizedSolution_planeWave_iff hϕ_rot hϕ_int k α 0 ΩAmp).mpr ⟨?_, ?_,
        (dotComplex_eq_zero_iff_exists_smul_rot90 hΩ₀ ΩAmp).mpr ⟨1, rfl⟩⟩⟩
    · rw [show dotComplex k ΩAmp = 0 by
        change dotComplex k ((1 : ℂ) • fun j ↦ (rot90 Ω₀ j : ℂ)) = 0
        rw [dotComplex_smul_right, dotComplex_ofReal, hk]; simp]; simp
    · ext j; simp only [ΩAmp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul,
        add_zero]; push_cast at hbr ⊢; linear_combination (ρ₀ : ℂ) * (rot90 Ω₀ j : ℂ) * hbr

/-- Complete parallel-mode dispersion characterization (`⟪k, rot90 Ω₀⟫ = 0`): a non-trivial
plane-wave solution exists iff `α = alphaParallelDensity` or `α = alphaParallelOrient`. -/
theorem hasNontrivialPlaneWave_parallel_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ k : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η) (hϕ_rot : IsRotationallyInvariant ϕ)
    (hϕ_int : Integrable ϕ volume) (hk : ⟪k, rot90 Ω₀⟫ = 0) (α : ℂ) :
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α ↔
      α = alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k ∨ α = alphaParallelOrient d₂ γ_s Ω₀ k := by
  rw [hasNontrivialPlaneWave_iff_determinant hρ₀ hΩ₀ hκ.ne' hζ.ne' hϕ_rot hϕ_int, hk]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.ofReal_zero, add_zero, mul_eq_zero,
    parallel_factor1_iff hρ₀ hΩ₀ hζ hη hk α, parallel_factor2_iff]

/-- Quadratic polynomial equivalence for non-trivial plane-wave modes: for any wave vector `k`,
a non-trivial plane-wave solution exists iff `dispPoly ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α = 0`. -/
theorem hasNontrivialPlaneWave_iff_dispPoly_eq_zero {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : κ ≠ 0) (hζ : ζ ≠ 0) (hϕ_rot : IsRotationallyInvariant ϕ)
    (hϕ_int : Integrable ϕ volume) (k : EuclideanSpace ℝ (Fin 2)) (α : ℂ) :
    HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α ↔
      dispPoly ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α = 0 := by
  rw [hasNontrivialPlaneWave_iff_determinant hρ₀ hΩ₀ hκ hζ hϕ_rot hϕ_int, dispPoly_def]
  exact iff_of_eq (congrArg (· = 0) (by push_cast; ring_nf; rw [Complex.I_sq]; ring))

/-- Routh–Hurwitz root-stability criterion for `dispPoly`: every root `α ∈ ℂ` of `dispPoly` has
`Re(α) < 0` if and only if both `routhHurwitz1` and `routhHurwitz2` are strictly positive. -/
theorem forall_dispPoly_re_neg_iff_routhHurwitz {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hζ : 0 < ζ) (hη : 0 ≤ η) (Ω₀ k : EuclideanSpace ℝ (Fin 2))
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∀ α : ℂ, dispPoly ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α = 0 → α.re < 0) ↔
      0 < routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k ∧
      0 < routhHurwitz2 ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k := by
  set G := dispG ρ₀ κ ζ η ϕ ‖k‖ with hG_def
  set F := dispF ρ₀ μ κ ζ ϕ ‖k‖ with hF_def
  have hG : 0 < G := dispG_pos hρ₀ hζ hη ϕ ‖k‖
  have hGne : G ≠ 0 := hG.ne'
  have hGc : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGne
  let a : ℝ := (G * ‖k‖ ^ 2 * γ_s - F) / G
  let b : ℝ := ⟪k, Ω₀⟫ * (G * d₂ + d₁) / G
  let c : ℝ := (d₁ * (d₃ * ⟪k, rot90 Ω₀⟫ ^ 2 - d₂ * ⟪k, Ω₀⟫ ^ 2) - ‖k‖ ^ 2 * γ_s * F) / G
  let d : ℝ := (d₁ * ⟪k, Ω₀⟫ * ‖k‖ ^ 2 * γ_s - d₂ * ⟪k, Ω₀⟫ * F) / G
  have hpoly : ∀ α : ℂ, dispPoly ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α =
      (G : ℂ) * (α ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * α + ((c : ℂ) + (d : ℂ) * Complex.I)) :=
    fun α ↦ by
      rw [dispPoly_def, ← hG_def, ← hF_def]; dsimp only [a, b, c, d]; push_cast; field_simp [hGc]
      ring
  rw [forall_congr' fun α ↦ by rw [hpoly α, mul_eq_zero, or_iff_right hGc],
    ODE.forall_re_neg_of_complex_quadratic_iff, routhHurwitz1_def, routhHurwitz2_def,
    ← hG_def, ← hF_def]
  have ha_eq : G * a = G * ‖k‖ ^ 2 * γ_s - F := by dsimp only [a]; field_simp [hGne]
  have hdet_eq : G ^ 3 * (a * b * d + a ^ 2 * c - d ^ 2) =
      (G * ‖k‖ ^ 2 * γ_s - F) ^ 2 * (d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2) - γ_s * F * ‖k‖ ^ 2 *
        ((d₁ - d₂ * G) ^ 2 * ⟪k, Ω₀⟫ ^ 2 + (G * ‖k‖ ^ 2 * γ_s - F) ^ 2) := by
    dsimp only [a, b, c, d]; field_simp [hGne]; ring
  have hG3 : 0 < G ^ 3 := pow_pos hG 3
  exact and_congr
    (by rw [← ha_eq]; exact ⟨mul_pos hG, fun h ↦ pos_of_mul_pos_right h hG.le⟩)
    (by rw [← hdet_eq]; exact ⟨mul_pos hG3, fun h ↦ pos_of_mul_pos_right h hG3.le⟩)

/-- Plane-wave Routh–Hurwitz stability criterion: every non-trivial plane-wave mode at `k` has
`Re(α) < 0` if and only if both `routhHurwitz1` and `routhHurwitz2` are strictly positive. -/
theorem forall_planeWave_re_neg_iff_routhHurwitz {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ k : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η) (hϕ_rot : IsRotationallyInvariant ϕ)
    (hϕ_int : Integrable ϕ volume) :
    (∀ α : ℂ, HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k α → α.re < 0) ↔
      0 < routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k ∧
      0 < routhHurwitz2 ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k := by
  rw [forall_congr' fun α ↦ by
      rw [hasNontrivialPlaneWave_iff_dispPoly_eq_zero hρ₀ hΩ₀ hκ.ne' hζ.ne' hϕ_rot hϕ_int],
    forall_dispPoly_re_neg_iff_routhHurwitz hρ₀.le hζ hη]

private lemma dispF_eq_sub {ρ₀ μ κ ζ : ℝ} (hκ : κ ≠ 0) (hζ : ζ ≠ 0)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ) : dispF ρ₀ μ κ ζ ϕ z =
      (z ^ 2 * ρ₀ / (ζ * κ)) * (z ^ 2 * (radialFourierTransform ϕ z) ^ 2 - μ * κ) := by
  rw [dispF_def]; field_simp [hκ, hζ]
private lemma routhHurwitz_pos_of_dispF_nonpos {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ k : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hζ : 0 < ζ) (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃)
    (hγ_s : 0 < γ_s) (hk : ⟪k, rot90 Ω₀⟫ ≠ 0) (hF : dispF ρ₀ μ κ ζ ϕ ‖k‖ ≤ 0) :
    0 < routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k ∧
    0 < routhHurwitz2 ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ k := by
  have hk1_pos : 0 < ⟪k, rot90 Ω₀⟫ ^ 2 := sq_pos_of_ne_zero hk
  have hk_norm_sq : 0 < ‖k‖ ^ 2 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hΩ₀ k]; linarith [sq_nonneg ⟪k, Ω₀⟫]
  have hG_pos : 0 < dispG ρ₀ κ ζ η ϕ ‖k‖ := dispG_pos hρ₀.le hζ hη ϕ ‖k‖
  have hRH1 : 0 < routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k := by
    rw [routhHurwitz1_def]; linarith [show 0 < dispG ρ₀ κ ζ η ϕ ‖k‖ * ‖k‖ ^ 2 * γ_s by positivity]
  refine ⟨hRH1, ?_⟩; rw [routhHurwitz2_def, ← routhHurwitz1_def ρ₀ μ κ ζ η γ_s ϕ k]
  have hnegF : 0 ≤ -dispF ρ₀ μ κ ζ ϕ ‖k‖ := neg_nonneg.mpr hF
  linarith [show 0 < (routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k) ^ 2 * (d₁ * d₃ * ⟪k, rot90 Ω₀⟫ ^ 2) by
      positivity,
    show 0 ≤ γ_s * (-dispF ρ₀ μ κ ζ ϕ ‖k‖) * ‖k‖ ^ 2 * ((d₁ - d₂ * dispG ρ₀ κ ζ η ϕ ‖k‖) ^ 2 *
      ⟪k, Ω₀⟫ ^ 2 + (routhHurwitz1 ρ₀ μ κ ζ η γ_s ϕ k) ^ 2) by positivity]

/-- Necessary and sufficient Fourier criterion for linear instability of `(ρ₀, Ω₀)`: an
exponentially growing plane-wave mode exists iff `∃ z > 0, μ * κ < z ^ 2 * ϕ̂_z ^ 2`. -/
theorem isLinearlyUnstable_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ} {Ω₀ : EuclideanSpace ℝ (Fin 2)}
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ)
    (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s)
    (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume) :
    IsLinearlyUnstable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ↔
      ∃ z : ℝ, 0 < z ∧ μ * κ < z ^ 2 * (radialFourierTransform ϕ z) ^ 2 := by
  rw [isLinearlyUnstable_def]; constructor
  · rintro ⟨k, α, hα_pos, hpw⟩; by_contra! hle
    have hF_nonpos : ∀ z : ℝ, 0 ≤ z → dispF ρ₀ μ κ ζ ϕ z ≤ 0 := fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hz_pos
      · simp [dispF_def]
      · rw [dispF_eq_sub hκ.ne' hζ.ne']
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hle z hz_pos])
    by_cases hk : ⟪k, rot90 Ω₀⟫ = 0
    · rw [hasNontrivialPlaneWave_parallel_iff hρ₀ hΩ₀ hκ hζ hη hϕ_rot hϕ_int hk] at hpw
      rcases hpw with rfl | rfl
      · rw [alphaParallelDensity_re] at hα_pos
        exact absurd hα_pos (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
          (hF_nonpos _ (abs_nonneg _)) (dispG_pos (κ := κ) hρ₀.le hζ hη ϕ (|⟪k, Ω₀⟫|)).le))
      · rw [alphaParallelOrient_re] at hα_pos; linarith [show 0 ≤ ‖k‖ ^ 2 * γ_s by positivity]
    · linarith [(forall_planeWave_re_neg_iff_routhHurwitz (k := k) hρ₀ hΩ₀ hκ hζ hη
        hϕ_rot hϕ_int).mpr (routhHurwitz_pos_of_dispF_nonpos (d₂ := d₂) hρ₀ hΩ₀ hζ hη hd₁ hd₃ hγ_s
          hk (hF_nonpos ‖k‖ (norm_nonneg k))) α hpw]
  · rintro ⟨z₀, hz₀, hgt⟩
    let k : EuclideanSpace ℝ (Fin 2) := z₀ • Ω₀
    have hk_rot : ⟪k, rot90 Ω₀⟫ = 0 := by simp [k, inner_smul_left, inner_rot90_right]
    have habs : |⟪k, Ω₀⟫| = z₀ := by
      rw [show k = z₀ • Ω₀ from rfl, inner_smul_left, real_inner_self_eq_norm_sq, hΩ₀]
      simp [abs_of_pos hz₀]
    refine ⟨k, alphaParallelDensity ρ₀ μ κ ζ η d₁ Ω₀ ϕ k, ?_,
      (hasNontrivialPlaneWave_parallel_iff hρ₀ hΩ₀ hκ hζ hη hϕ_rot hϕ_int hk_rot _).mpr
        (Or.inl rfl)⟩
    rw [alphaParallelDensity_re, habs]
    exact div_pos (by rw [dispF_eq_sub hκ.ne' hζ.ne']; exact mul_pos (by positivity) (by linarith))
      (dispG_pos hρ₀.le hζ hη ϕ z₀)

/-- Strict linear damping below the instability threshold: if `z ^ 2 * ϕ̂_z ^ 2 < μ * κ` for all
`z > 0`, then both `IsStrictlyLinearlyStable` and `IsLinearlyStable` hold. -/
theorem isStrictlyLinearlyStable_of_forall_lt {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃)
    (hγ_s : 0 < γ_s) (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume)
    (hlt : ∀ z : ℝ, 0 < z → z ^ 2 * (radialFourierTransform ϕ z) ^ 2 < μ * κ) :
    IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ∧
    IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ := by
  have hF_neg : ∀ z : ℝ, 0 < z → dispF ρ₀ μ κ ζ ϕ z < 0 := fun z hz ↦ by
    rw [dispF_eq_sub hκ.ne' hζ.ne']
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith [hlt z hz])
  refine ⟨?_, ?_⟩
  · rw [isStrictlyLinearlyStable_def]; intro k α hk_ne hpw
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
    by_cases hk_rot : ⟪k, rot90 Ω₀⟫ = 0
    · rw [hasNontrivialPlaneWave_parallel_iff hρ₀ hΩ₀ hκ hζ hη hϕ_rot hϕ_int hk_rot] at hpw
      rcases hpw with rfl | rfl
      · rw [alphaParallelDensity_re, ← norm_eq_abs_inner_of_inner_rot90_eq_zero hΩ₀ hk_rot]
        exact div_neg_of_neg_of_pos (hF_neg ‖k‖ hk_pos) (dispG_pos hρ₀.le hζ hη ϕ ‖k‖)
      · rw [alphaParallelOrient_re]; linarith [show 0 < ‖k‖ ^ 2 * γ_s by positivity]
    · exact (forall_planeWave_re_neg_iff_routhHurwitz (k := k) hρ₀ hΩ₀ hκ hζ hη hϕ_rot hϕ_int).mpr
        (routhHurwitz_pos_of_dispF_nonpos hρ₀ hΩ₀ hζ hη hd₁ hd₃ hγ_s hk_rot
          (hF_neg ‖k‖ hk_pos).le) α hpw
  · rw [isLinearlyStable_def, isLinearlyUnstable_iff hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hϕ_rot hϕ_int]
    push Not; exact fun z hz ↦ (hlt z hz).le

private lemma integrable_obstacleRepulsionPotential_witness :
    Integrable (obstacleRepulsionPotential 5 (3 / 20)) volume := by
  have hcont : Continuous (obstacleRepulsionPotential 5 (3 / 20)) := by
    rw [funext (obstacleRepulsionPotential_def 5 (3 / 20))]; fun_prop
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 20)) fun x hx ↦ ?_)
  rw [Function.mem_support, obstacleRepulsionPotential_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt; simp [max_eq_right (by linarith : 1 - ‖x‖ / (3 / 20) ≤ 0)] at hx
private lemma radialFourierTransform_witness_pos :
    0 < radialFourierTransform (obstacleRepulsionPotential 5 (3 / 20)) 1 := by
  set ϕ := obstacleRepulsionPotential 5 (3 / 20)
  have hϕ_int := integrable_obstacleRepulsionPotential_witness
  let k₀ : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  rw [radialFourierTransform_def, fourierTransform2D_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (fourierTransform2D_integrable hϕ_int k₀),
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.reCLM (Complex.exp (-Complex.I * (⟪k₀, x⟫ : ℂ)) * (ϕ x : ℂ))) =
      fun x ↦ Real.cos (x 0) * ϕ x by
      ext x; have heq : -Complex.I * (⟪k₀, x⟫ : ℂ) = ((-x 0 : ℝ) : ℂ) * Complex.I := by
        simp [k₀, EuclideanSpace.inner_single_left]; ring
      rw [Complex.reCLM_apply, heq, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im]; simp [Real.cos_neg]]
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0) * ϕ x) volume :=
    hϕ_int.bdd_mul (c := 1)
      ((Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (x 0))
  have hpos_ball : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < 3 / 20 → 0 < Real.cos (x 0) * ϕ x :=
    fun x hx ↦ by
      have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 1)]
      have hx0 : |x 0| ≤ ‖x‖ := by nlinarith [norm_nonneg x, abs_nonneg (x 0)]
      refine mul_pos (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [abs_le.mp hx0, Real.two_le_pi], by linarith [abs_le.mp hx0, Real.two_le_pi]⟩)
        (by change 0 < obstacleRepulsionPotential 5 (3 / 20) x; rw [obstacleRepulsionPotential_def]
            have hmax : 0 < max (1 - ‖x‖ / (3 / 20)) 0 := lt_max_of_lt_left (by linarith)
            positivity)
  have hf_nn : 0 ≤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0) * ϕ x) := fun x ↦ by
    by_cases hx : ‖x‖ < 3 / 20
    · exact (hpos_ball x hx).le
    · push Not at hx; change 0 ≤ Real.cos (x 0) * obstacleRepulsionPotential 5 (3 / 20) x
      rw [obstacleRepulsionPotential_def, max_eq_right (by linarith)]; simp
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2))
    (by norm_num : (0 : ℝ) < 3 / 20)) (measure_mono fun x hx ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hx; exact Function.mem_support.mpr (hpos_ball x hx).ne'

/-- Intended-domain counterexample to `dispPolySource`: for positive physical parameters (`ρ₀ ≠ 1`)
and `obstacleRepulsionPotential 5 (3 / 20)`, both Routh–Hurwitz conditions hold and every true
plane-wave mode satisfies `Re(α) < 0`, yet `dispPolySource` fails on true modes and admits a
spurious unstable root with `Re(α) > 0`. -/
theorem exists_counterexample_dispPolySource :
    ∃ (ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ) (Ω₀ k : EuclideanSpace ℝ (Fin 2)),
      0 < ρ₀ ∧ ρ₀ ≠ 1 ∧ 0 < μ ∧ 0 < κ ∧ 0 < ζ ∧ 0 < η ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < γ_s ∧
      ‖Ω₀‖ = 1 ∧ ⟪k, rot90 Ω₀⟫ ≠ 0 ∧
      IsRotationallyInvariant (obstacleRepulsionPotential 5 (3 / 20)) ∧
      Integrable (obstacleRepulsionPotential 5 (3 / 20)) volume ∧
      0 < routhHurwitz1 ρ₀ μ κ ζ η γ_s (obstacleRepulsionPotential 5 (3 / 20)) k ∧
      0 < routhHurwitz2 ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential 5 (3 / 20)) k ∧
      (∀ α : ℂ, HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀
        (obstacleRepulsionPotential 5 (3 / 20)) k α → α.re < 0) ∧
      (∃ α : ℂ, HasNontrivialPlaneWave ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀
        (obstacleRepulsionPotential 5 (3 / 20)) k α ∧
        dispPolySource ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀
          (obstacleRepulsionPotential 5 (3 / 20)) k α ≠ 0) ∧
      (∃ α : ℂ, dispPolySource ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀
        (obstacleRepulsionPotential 5 (3 / 20)) k α = 0 ∧ 0 < α.re) := by
  set ϕ := obstacleRepulsionPotential 5 (3 / 20)
  have hϕ_rot := isRotationallyInvariant_obstacleRepulsionPotential 5 (3 / 20)
  have hϕ_int := integrable_obstacleRepulsionPotential_witness
  let r : ℝ := (radialFourierTransform ϕ 1) ^ 2
  have hr_pos : 0 < r := sq_pos_of_pos radialFourierTransform_witness_pos
  let Ω₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hΩ₀ : ‖Ω₀‖ = 1 := by simp [Ω₀, PiLp.norm_single]
  have hk_norm : ‖k‖ = 1 := by simp [k, PiLp.norm_single]
  have hk0 : ⟪k, Ω₀⟫ = 0 := by simp [k, Ω₀, EuclideanSpace.inner_single_right]
  have hk1 : ⟪k, rot90 Ω₀⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [k, Ω₀]
  set F : ℝ := dispF (1 / 4) (r / 2) 1 1 ϕ 1 with hF_def
  set G : ℝ := dispG (1 / 4) 1 1 1 ϕ 1 with hG_def
  have hF_eq : F = r / 8 := by rw [hF_def, dispF_def]; dsimp [r]; ring
  have hG_eq : G = 1 + r / 4 := by rw [hG_def, dispG_def]; dsimp [r]; ring
  have hF_pos : 0 < F := by linarith
  have hR1 : G * 1 ^ 2 * F - F = 2 * F ^ 2 := by rw [hG_eq, hF_eq]; ring
  have hRH1_pos : 0 < routhHurwitz1 (1 / 4) (r / 2) 1 1 1 F ϕ k := by
    rw [show routhHurwitz1 (1 / 4) (r / 2) 1 1 1 F ϕ k = 2 * F ^ 2 by
      rw [routhHurwitz1_def, hk_norm, ← hG_def, ← hF_def, hR1]]; positivity
  have hRH2_pos : 0 < routhHurwitz2 (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k := by
    rw [show routhHurwitz2 (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k = 4 * F ^ 6 by
      rw [routhHurwitz2_def, hk_norm, hk0, hk1, ← hG_def, ← hF_def, hR1]; ring]; positivity
  have hall_neg := (forall_planeWave_re_neg_iff_routhHurwitz (k := k) (by norm_num) hΩ₀ zero_lt_one
    zero_lt_one zero_le_one hϕ_rot hϕ_int).mpr ⟨hRH1_pos, hRH2_pos⟩
  have hex_true : ∃ α : ℂ,
      HasNontrivialPlaneWave (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α ∧
      dispPolySource (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α ≠ 0 := by
    let p : Polynomial ℂ := Polynomial.complexQuadratic ((2 * F ^ 2) / G) 0 ((F ^ 2) / G) 0
    obtain ⟨α₀, hα₀⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.complexQuadratic_ne_zero _ _ _ _),
        Polynomial.complexQuadratic_natDegree]; decide)
    rw [Polynomial.eval_complexQuadratic] at hα₀
    have hdisp0 : dispPoly (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α₀ = 0 := by
      rw [dispPoly_def, hk_norm, hk0, hk1, ← hG_def, ← hF_def, hR1]
      have hGc : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast at hα₀ ⊢; field_simp [hGc] at hα₀; linear_combination hα₀
    have hdiff : dispPoly (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α₀ -
        dispPolySource (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α₀ =
        ((3 / 2 * F ^ 2 : ℝ) : ℂ) := by
      rw [dispPoly_def, dispPolySource_def, hk1]; push_cast; ring
    refine ⟨α₀, (hasNontrivialPlaneWave_iff_dispPoly_eq_zero (by norm_num) hΩ₀ one_ne_zero
      one_ne_zero hϕ_rot hϕ_int k α₀).mpr hdisp0, fun h0 ↦ ?_⟩
    rw [hdisp0, h0, sub_zero] at hdiff
    exact (by positivity : (0 : ℝ) < 3 / 2 * F ^ 2).ne' (Complex.ofReal_eq_zero.mp hdiff.symm)
  have hex_spurious : ∃ α : ℂ,
      dispPolySource (1 / 4) (r / 2) 1 1 1 1 1 (2 * F ^ 2) F Ω₀ ϕ k α = 0 ∧ 0 < α.re := by
    let q : ℝ → ℝ := fun s ↦ G * s ^ 2 + (2 * F ^ 2) * s - F ^ 2 / 2
    have hq0 : q 0 < 0 := by dsimp [q]; nlinarith [sq_pos_of_pos hF_pos]
    have hqF : 0 < q F := by dsimp [q]; nlinarith [sq_pos_of_pos hF_pos, hG_eq, hr_pos]
    obtain ⟨s, hs_mem, hqs⟩ :=
      intermediate_value_Icc hF_pos.le (by fun_prop : ContinuousOn q (Set.Icc 0 F)) ⟨hq0.le, hqF.le⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by subst h; linarith
    refine ⟨(s : ℂ), ?_, by simp [hs_pos]⟩
    rw [dispPolySource_def, hk_norm, hk0, hk1, ← hG_def, ← hF_def, hR1]
    have hqs_c : ((q s : ℝ) : ℂ) = 0 := by rw [hqs, Complex.ofReal_zero]
    dsimp [q] at hqs_c; push_cast at hqs_c ⊢; linear_combination hqs_c
  exact ⟨1 / 4, r / 2, 1, 1, 1, 1, 1, 2 * F ^ 2, F, Ω₀, k, by norm_num, by norm_num,
    by positivity, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by positivity, hF_pos, hΩ₀, by rw [hk1]; exact one_ne_zero, hϕ_rot, hϕ_int,
    hRH1_pos, hRH2_pos, hall_neg, hex_true, hex_spurious⟩

end Papers.arxiv_2206_00329
