/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.MaxwellFictitiousWave
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Adjoint-State Sensitivity and Frequency-Domain Maxwell Adjoint Formulations

This module formalizes Subsection 3.1 (`\label{eq:matrixpde1}`–`\label{eq:gradsigmaij}`) and
Equations `\label{eq:adj1}`–`\label{eq:adj2}` of Pengliang Yang's *3D fictitious wave domain CSEM
inversion by adjoint source estimation* (`arXiv:2211.16665`).

## Main declarations

* Infinite-dimensional Hilbert-space Fréchet adjoint-state theorem (without finite-dimensionality
  restrictions): `dataMisfit`, `adjointSensitivityCLM`, `isInvertible_adjoint_of_isInvertible`,
  `hasFDerivAt_state_of_local_sol`, `hasFDerivAt_dataMisfit_adjointState`,
  `hasFDerivAt_totalDataMisfit_adjointState`.
* Continuous and discretized symmetric Maxwell block operators (`\label{eq:matrixpde1}`,
  `\label{eq:adj1}`): `maxwellDiffBlock`, `maxwellDiffBlock_eq_iff_satisfiesDiffusiveMaxwell`,
  `maxwellDiffBlock_box_bilinear_symm`, `maxwellDiffBlock_box_hermitian_adjoint`,
  `discretizedMaxwellBlock`, `discretizedMaxwellBlock_transpose`,
  `discretizedMaxwellBlock_conj_adjoint_mulVec`.
* Dirac restriction operator (`R`, lines 165–168) and repaired adjoint Mittet correspondence
  (`\label{eq:adj2}`): `integral_dirac_eq_eval`, `receiverEvalCLM`, `SatisfiesAdjointMaxwellConj`,
  `SatisfiesAdjointMittet`, `satisfiesAdjointMaxwellConj_iff_satisfiesAdjointMittet`.
* Anisotropic, VTI, and isotropic conductivity sensitivities (`\label{eq:gradsigmaij}`):
  `maxwellCellForwardOp`, `hasDerivAt_dataMisfit_sigmaEntry`, `hasDerivAt_dataMisfit_vti`,
  `hasDerivAt_dataMisfit_isotropic`.
* Non-vacuity and compiled-source discrepancy witnesses: `witnessCurl`,
  `exists_nontrivial_adjointSensitivity_witness`, `erratum_adj0_complex_transpose_ne_conjTranspose`,
  `erratum_gradsigmaij_index_swap`, `erratum_adj2_residual_swap`.

## Source correspondence

Corresponds to `CSEM_inversion.tex`:
* `\label{eq:matrixpde1}` (lines 135–146): `maxwellDiffBlock`,
  `maxwellDiffBlock_eq_iff_satisfiesDiffusiveMaxwell`, `discretizedMaxwellBlock`.
* `\label{eq:phid}` & restriction `R` (lines 151–169): `dataMisfit`, `integral_dirac_eq_eval`,
  `receiverEvalCLM`.
* `\label{eq:gradientderivation}` & `\label{eq:adj0}` (lines 173–191):
  `hasFDerivAt_state_of_local_sol`, `hasFDerivAt_dataMisfit_adjointState`,
  `hasFDerivAt_totalDataMisfit_adjointState`, `erratum_adj0_complex_transpose_ne_conjTranspose`.
* `\label{eq:gradsigmaij}` & lines 209–217: `maxwellCellForwardOp`,
  `hasDerivAt_dataMisfit_sigmaEntry`, `hasDerivAt_dataMisfit_vti`,
  `hasDerivAt_dataMisfit_isotropic`, `erratum_gradsigmaij_index_swap`.
* `\label{eq:adj1}` & `\label{eq:adj2}` (lines 223–236): `maxwellDiffBlock_box_bilinear_symm`,
  `discretizedMaxwellBlock_transpose`, `discretizedMaxwellBlock_conj_adjoint_mulVec`,
  `SatisfiesAdjointMaxwellConj`, `SatisfiesAdjointMittet`,
  `satisfiesAdjointMaxwellConj_iff_satisfiesAdjointMittet`, `erratum_adj2_residual_swap`.

## Formalization notes

* Line 189 (`\label{eq:adj0}`) writes $\mathbf{A}^\dagger(m)\mathbf{v} =
  \mathbf{R}^{\mathrm{T}}\mathbf{W}^{\mathrm{T}}\mathbf{W}(\mathbf{d} - \mathbf{R}\mathbf{u})$
  with real transposes rather than conjugate transposes $\mathbf{R}^\dagger\mathbf{W}^\dagger$
  matching line 182 (`erratum_adj0_complex_transpose_ne_conjTranspose`).
* Line 206 (`\label{eq:gradsigmaij}`) swaps indices $i$ and $j$, writing
  $-\Re \sum_s \sum_\omega \underline{\bar{E}}_j E_i$ instead of
  $-\Re \sum_s \sum_\omega \underline{\bar{E}}_i E_j$ (`erratum_gradsigmaij_index_swap`).
* Lines 231–236 (`\label{eq:adj2}`) swap $\overline{\delta d_E}$ and $\overline{\delta d_H}$ on the
  right-hand sides of Faraday's and Ampère's laws relative to `\label{eq:adj1}` and the Mittet
  correspondence (`erratum_adj2_residual_swap`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology ContinuousLinearMap
open scoped Matrix ComplexConjugate InnerProductSpace

/-! ### Infinite-Dimensional Hilbert-Space Adjoint-State Sensitivity -/

section InfiniteDimAdjoint

/-- Weighted least-squares data misfit functional (`\label{eq:phid}`):
$\phi_d(u) = \frac{1}{2} \|W (d - R u)\|^2$. -/
noncomputable def dataMisfit {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) (d : D) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖W (d - R u)‖ ^ 2

theorem dataMisfit_def {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) (d : D) (u : U) :
    dataMisfit W R d u = (1 / 2 : ℝ) * ‖W (d - R u)‖ ^ 2 := rfl

@[simp, grind =]
theorem dataMisfit_apply {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) (d : D) (u : U) :
    dataMisfit W R d u = (1 / 2 : ℝ) * ‖W (d - R u)‖ ^ 2 := rfl

/-- Nonnegativity of `dataMisfit`. -/
theorem dataMisfit_nonneg {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) (d : D) (u : U) : 0 ≤ dataMisfit W R d u := by
  rw [dataMisfit_def]; positivity

/-- When $R u = d$, the data misfit vanishes. -/
theorem dataMisfit_eq_zero_of_eq {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) {d : D} {u : U} (h : R u = d) :
    dataMisfit W R d u = 0 := by
  simp [h]

/-- Real Fréchet derivative linear functional $\delta m \mapsto \Re \langle A'(\delta m) u, v
\rangle_{\mathbb{C}}$ arising from the adjoint-state formula (`\label{eq:gradientderivation}`). -/
noncomputable def adjointSensitivityCLM {M U F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A' : M →L[ℝ] (U →L[ℂ] F)) (u : U) (v : F) : M →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)).comp
    (((ContinuousLinearMap.apply ℂ F u).restrictScalars ℝ).comp A')

@[simp, grind =]
theorem adjointSensitivityCLM_apply {M U F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A' : M →L[ℝ] (U →L[ℂ] F)) (u : U) (v : F) (dm : M) :
    adjointSensitivityCLM A' u v dm = Complex.re ⟪A' dm u, v⟫_ℂ := by
  change Complex.re ⟪v, A' dm u⟫_ℂ = Complex.re ⟪A' dm u, v⟫_ℂ
  rw [← inner_conj_symm, Complex.conj_re]

/-- If $A : U \toL[\mathbb{C}] F$ is invertible between complex Hilbert spaces, then $A^\dagger :
F \toL[\mathbb{C}] U$ is invertible and $(A^\dagger)^{-1} = (A^{-1})^\dagger$. -/
theorem isInvertible_adjoint_of_isInvertible {U F : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : U →L[ℂ] F} (hA : A.IsInvertible) :
    A.adjoint.IsInvertible ∧ A.adjoint.inverse = A.inverse.adjoint := by
  rcases hA with ⟨e, rfl⟩
  have h_left : (e : U →L[ℂ] F).adjoint ∘L (e.symm : F →L[ℂ] U).adjoint =
      ContinuousLinearMap.id ℂ U := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (e.symm : F →L[ℂ] U) ∘L (e : U →L[ℂ] F) = ContinuousLinearMap.id ℂ U := by
      ext x; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  have h_right : (e.symm : F →L[ℂ] U).adjoint ∘L (e : U →L[ℂ] F).adjoint =
      ContinuousLinearMap.id ℂ F := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (e : U →L[ℂ] F) ∘L (e.symm : F →L[ℂ] U) = ContinuousLinearMap.id ℂ F := by
      ext y; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  have hinv := ContinuousLinearMap.IsInvertible.of_inverse h_left h_right
  have heq := ContinuousLinearMap.inverse_eq h_left h_right
  rw [ContinuousLinearMap.inverse_equiv]
  exact ⟨hinv, heq⟩

private theorem eventually_isInvertible_of_hasFDerivAt {M U F : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : M → U →L[ℂ] F} {A' : M →L[ℝ] (U →L[ℂ] F)} {m : M}
    (hA : HasFDerivAt A A' m) (hA_inv : (A m).IsInvertible) :
    ∀ᶠ m' in 𝓝 m, (A m').IsInvertible := by
  rcases hA_inv with ⟨e, he⟩
  let O₂ : (U →L[ℂ] F) →L[ℝ] (U →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ U F U (e.symm : F →L[ℂ] U)).restrictScalars ℝ
  have hcont : ContinuousAt (fun m' ↦ (e.symm : F →L[ℂ] U) ∘L A m') m :=
    O₂.continuous.continuousAt.comp hA.continuousAt
  have hval : (e.symm : F →L[ℂ] U) ∘L A m = (1 : (U →L[ℂ] U)ˣ) := by
    rw [← he]; ext x; simp
  have hev := (hcont.tendsto).eventually (hval ▸ (1 : (U →L[ℂ] U)ˣ).nhds)
  refine hev.mono fun m' ⟨u, hu⟩ ↦ ?_
  have hcomp_inv : ((e.symm : F →L[ℂ] U) ∘L A m').IsInvertible := by
    have : (u : U →L[ℂ] U) = (e.symm : F →L[ℂ] U) ∘L A m' := hu
    rw [← this]
    exact .of_inverse (g := (↑u⁻¹ : U →L[ℂ] U))
      (by ext x; change (u * u⁻¹ : U →L[ℂ] U) x = x; simp)
      (by ext x; change (u⁻¹ * u : U →L[ℂ] U) x = x; simp)
  exact ContinuousLinearMap.isInvertible_equiv_comp.mp hcomp_inv

private noncomputable def invDerivCLM {M U F : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : U ≃L[ℂ] F) (A' : M →L[ℝ] (U →L[ℂ] F)) :
    M →L[ℝ] (F →L[ℂ] U) :=
  -((((((ContinuousLinearMap.compL ℂ F U U).flip (e.symm : F →L[ℂ] U)).restrictScalars ℝ).comp
    ((ContinuousLinearMap.compL ℂ U F U (e.symm : F →L[ℂ] U)).restrictScalars ℝ))).comp A')

private lemma invDerivCLM_apply {M U F : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : U ≃L[ℂ] F) (A' : M →L[ℝ] (U →L[ℂ] F)) (dm : M) (y : F) :
    invDerivCLM e A' dm y = -(e.symm ((A' dm) (e.symm y))) := by
  simp [invDerivCLM]

private theorem hasFDerivAt_inverse_of_hasFDerivAt {M U F : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : M → U →L[ℂ] F} {A' : M →L[ℝ] (U →L[ℂ] F)} {m : M}
    (hA : HasFDerivAt A A' m) (e : U ≃L[ℂ] F) (he : (e : U →L[ℂ] F) = A m) :
    HasFDerivAt (fun m' ↦ (A m').inverse) (invDerivCLM e A') m := by
  let O₁ : (U →L[ℂ] U) →L[ℝ] (F →L[ℂ] U) :=
    ((ContinuousLinearMap.compL ℂ F U U).flip (e.symm : F →L[ℂ] U)).restrictScalars ℝ
  let O₂ : (U →L[ℂ] F) →L[ℝ] (U →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ U F U (e.symm : F →L[ℂ] U)).restrictScalars ℝ
  have hcomp : (fun m' ↦ (A m').inverse) = fun m' ↦ O₁ (Ring.inverse (O₂ (A m'))) := by
    ext m' y
    change (A m').inverse y =
      ((Ring.inverse ((e.symm : F →L[ℂ] U).comp (A m'))).comp (e.symm : F →L[ℂ] U)) y
    rw [ContinuousLinearMap.inverse_eq_ringInverse e]
  have hO₂A : HasFDerivAt (fun m' ↦ O₂ (A m')) (O₂.comp A') m :=
    O₂.hasFDerivAt.comp m hA
  have hval : O₂ (A m) = (1 : (U →L[ℂ] U)ˣ) := by
    rw [← he]
    ext x
    simp [O₂]
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (U →L[ℂ] U)ˣ)
  rw [← hval] at hinv
  have hmid := hinv.comp m hO₂A
  have houter := O₁.hasFDerivAt.comp m hmid
  rw [hcomp]
  refine houter.congr_fderiv ?_
  ext dm y
  simp only [invDerivCLM_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mulLeftRight_apply,
    inv_one, Units.val_one, one_mul, mul_one, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, O₁, O₂]
  rfl

/-- Implicit state sensitivity (`∂u / ∂m = -A⁻¹(m) (∂A / ∂m) u`):
for any family `u : M → U` solving `A m' (u m') = f` in a neighborhood of `m` where `A` is
Fréchet-differentiable and `A m` is boundedly invertible, `u` is Fréchet-differentiable at `m`
with derivative `dm ↦ - (A m).inverse (A' dm (u m))`. -/
theorem hasFDerivAt_state_of_local_sol {M U F : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : M → U →L[ℂ] F} {A' : M →L[ℝ] (U →L[ℂ] F)} {u : M → U} {f : F} {m : M}
    (hA : HasFDerivAt A A' m) (hA_inv : (A m).IsInvertible)
    (hsol : ∀ᶠ m' in 𝓝 m, A m' (u m') = f) :
    HasFDerivAt u
      (-(((A m).inverse.restrictScalars ℝ).comp
        (((ContinuousLinearMap.apply ℂ F (u m)).restrictScalars ℝ).comp A'))) m := by
  rcases hA_inv with ⟨e, he⟩
  have hev_inv := eventually_isInvertible_of_hasFDerivAt hA ⟨e, he⟩
  have heq_u : u =ᶠ[𝓝 m] fun m' ↦ (A m').inverse f := by
    filter_upwards [hev_inv, hsol] with m' hm'_inv hm'_sol
    exact ((hm'_inv.inverse_apply_eq).mpr hm'_sol.symm).symm
  have hum : u m = (e.symm : F →L[ℂ] U) f := by
    rw [heq_u.eq_of_nhds, ← he, ContinuousLinearMap.inverse_equiv]
  have hev := ((ContinuousLinearMap.apply ℂ U f).restrictScalars ℝ).hasFDerivAt.comp m
    (hasFDerivAt_inverse_of_hasFDerivAt hA e he)
  refine (hev.congr_of_eventuallyEq heq_u).congr_fderiv ?_
  ext dm
  rw [← he, ContinuousLinearMap.inverse_equiv, hum]
  simp [invDerivCLM_apply]

/-- Fréchet derivative of `dataMisfit W R d ∘ u` directly in terms of `u'`. -/
theorem hasFDerivAt_dataMisfit_comp {M U D : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {W : D →L[ℂ] D} {R : U →L[ℂ] D} {d : D} {u : M → U} {u' : M →L[ℝ] U} {m : M}
    (hu : HasFDerivAt u u' m) :
    HasFDerivAt (fun m' ↦ dataMisfit W R d (u m'))
      (Complex.reCLM.comp
        (((innerSL ℂ (W (R (u m) - d))).restrictScalars ℝ).comp
          (((W.comp R).restrictScalars ℝ).comp u'))) m := by
  have hres : HasFDerivAt (fun m' ↦ W (d - R (u m')))
      (-(((W.comp R).restrictScalars ℝ).comp u')) m := by
    have hR : HasFDerivAt (fun m' ↦ d - R (u m')) (-((R.restrictScalars ℝ).comp u')) m := by
      simpa using (hasFDerivAt_const d m).fun_sub ((R.restrictScalars ℝ).hasFDerivAt.comp m hu)
    refine ((W.restrictScalars ℝ).hasFDerivAt.comp m hR).congr_fderiv ?_
    ext dm
    simp
  have hnorm : HasFDerivAt (fun m' ↦ Complex.re ⟪W (d - R (u m')), W (d - R (u m'))⟫_ℂ)
      ((2 : ℝ) • (Complex.reCLM.comp
        (((innerSL ℂ (W (d - R (u m)))).restrictScalars ℝ).comp
          (-(((W.comp R).restrictScalars ℝ).comp u'))))) m := by
    have hin := hres.inner ℂ hres
    have hre := Complex.reCLM.hasFDerivAt.comp m hin
    refine hre.congr_fderiv ?_
    ext dm
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, smul_eq_mul, neg_apply]
    rw [Complex.add_re, ← inner_conj_symm (-(W (R (u' dm)))) (W (d - R (u m))), Complex.conj_re]
    ring
  have hnorm_eq : ∀ m', ‖W (d - R (u m'))‖ ^ 2 =
      Complex.re ⟪W (d - R (u m')), W (d - R (u m'))⟫_ℂ :=
    fun m' ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hsq : HasFDerivAt (fun m' ↦ dataMisfit W R d (u m'))
      ((1 / 2 : ℝ) • ((2 : ℝ) • (Complex.reCLM.comp
        (((innerSL ℂ (W (d - R (u m)))).restrictScalars ℝ).comp
          (-(((W.comp R).restrictScalars ℝ).comp u')))))) m := by
    simp_rw [dataMisfit_def, hnorm_eq]
    exact hnorm.const_mul (1 / 2 : ℝ)
  refine hsq.congr_fderiv ?_
  ext dm
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, neg_apply, smul_eq_mul]
  rw [← neg_sub (R (u m)) d, map_neg W, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- **Infinite-dimensional adjoint-state gradient theorem** (`\label{eq:gradientderivation}` and
`\label{eq:adj0}`): given a `ℂ`-linear PDE operator family `A : M → (U →L[ℂ] F)` differentiable at
`m` with `A m` boundedly invertible, any local solution `A m' (u m') = f` yields the adjoint state
`v = (A m)†⁻¹ (R† W† W (d - R (u m)))` solving `(A m)† v = R† W† W (d - R (u m))` such that
`dataMisfit W R d ∘ u` has Fréchet derivative `dm ↦ Re ⟪A' dm (u m), v⟫_ℂ` at `m`. -/
theorem hasFDerivAt_dataMisfit_adjointState {M U F D : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {A : M → U →L[ℂ] F} {A' : M →L[ℝ] (U →L[ℂ] F)} {u : M → U} {f : F}
    (W : D →L[ℂ] D) (R : U →L[ℂ] D) (d : D) {m : M}
    (hA : HasFDerivAt A A' m) (hA_inv : (A m).IsInvertible)
    (hsol : ∀ᶠ m' in 𝓝 m, A m' (u m') = f) :
    let v : F := (A m).adjoint.inverse (R.adjoint (W.adjoint (W (d - R (u m)))))
    (A m).adjoint v = R.adjoint (W.adjoint (W (d - R (u m)))) ∧
      HasFDerivAt (fun m' ↦ dataMisfit W R d (u m')) (adjointSensitivityCLM A' (u m) v) m := by
  intro v
  have hAdj := isInvertible_adjoint_of_isInvertible hA_inv
  refine ⟨hAdj.1.self_apply_inverse _, ?_⟩
  have hu := hasFDerivAt_state_of_local_sol hA hA_inv hsol
  have hmisfit := hasFDerivAt_dataMisfit_comp (W := W) (R := R) (d := d) hu
  refine hmisfit.congr_fderiv ?_
  ext dm
  simp only [adjointSensitivityCLM_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, neg_apply,
    ContinuousLinearMap.apply_apply]
  have hv_adj : (A m).inverse.adjoint (R.adjoint (W.adjoint (W (d - R (u m))))) = v := by
    dsimp [v]; rw [hAdj.2]
  rw [← inner_conj_symm (W (R (u m) - d)), Complex.conj_re]
  have hid :
      ⟪W (R (-((A m).inverse (A' dm (u m))))), W (R (u m) - d)⟫_ℂ =
        ⟪A' dm (u m), v⟫_ℂ := by
    calc ⟪W (R (-((A m).inverse (A' dm (u m))))), W (R (u m) - d)⟫_ℂ
        = ⟪-((W.comp R) ((A m).inverse (A' dm (u m)))), W (R (u m) - d)⟫_ℂ := by
            simp [map_neg]
      _ = -⟪(W.comp R) ((A m).inverse (A' dm (u m))), W (R (u m) - d)⟫_ℂ := inner_neg_left _ _
      _ = ⟪(W.comp R) ((A m).inverse (A' dm (u m))), -(W (R (u m) - d))⟫_ℂ := by
            rw [inner_neg_right]
      _ = ⟪(W.comp R) ((A m).inverse (A' dm (u m))), W (d - R (u m))⟫_ℂ := by
            rw [← map_neg W, neg_sub]
      _ = ⟪(A m).inverse (A' dm (u m)), R.adjoint (W.adjoint (W (d - R (u m))))⟫_ℂ := by
            rw [ContinuousLinearMap.comp_apply, ← W.adjoint_inner_right, ← R.adjoint_inner_right]
      _ = ⟪A' dm (u m), (A m).inverse.adjoint (R.adjoint (W.adjoint (W (d - R (u m)))))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪A' dm (u m), v⟫_ℂ := by rw [hv_adj]
  rw [hid]

/-- Multi-source / multi-frequency adjoint-state gradient theorem (`\label{eq:gradientderivation}`):
for a finite index set `S` (indexing `(s, ω)` pairs), the total data misfit
$\sum_{p \in S} \phi_{d,p}(u_p(m))$ has Fréchet derivative
$\delta m \mapsto \sum_{p \in S} \Re \langle A'_p(\delta m) u_p(m), v_p \rangle_{\mathbb{C}}$. -/
theorem hasFDerivAt_totalDataMisfit_adjointState {ι M U F D : Type*} (S : Finset ι)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    (A : ι → M → U →L[ℂ] F) (A' : ι → M →L[ℝ] (U →L[ℂ] F)) (u : ι → M → U) (f : ι → F)
    (W : ι → D →L[ℂ] D) (R : ι → U →L[ℂ] D) (d : ι → D) {m : M}
    (hA : ∀ p ∈ S, HasFDerivAt (A p) (A' p) m) (hA_inv : ∀ p ∈ S, (A p m).IsInvertible)
    (hsol : ∀ p ∈ S, ∀ᶠ m' in 𝓝 m, A p m' (u p m') = f p) :
    let v : ι → F := fun p ↦
      (A p m).adjoint.inverse ((R p).adjoint ((W p).adjoint (W p (d p - R p (u p m)))))
    HasFDerivAt (fun m' ↦ ∑ p ∈ S, dataMisfit (W p) (R p) (d p) (u p m'))
      (∑ p ∈ S, adjointSensitivityCLM (A' p) (u p m) (v p)) m := by
  intro v
  exact HasFDerivAt.fun_sum fun p hp ↦
    (hasFDerivAt_dataMisfit_adjointState (W p) (R p) (d p) (hA p hp) (hA_inv p hp) (hsol p hp)).2

end InfiniteDimAdjoint

/-! ### Maxwell Block Operators (`\label{eq:matrixpde1}`, `\label{eq:adj1}`) -/

section MaxwellBlockOperator

/-- Block-matrix diffusive Maxwell operator $\mathbf{A}(m)(E, H) =
(-\sigma E + \nabla \times H, \nabla \times E - i \omega \mu H)$ from `\label{eq:matrixpde1}`. -/
noncomputable def maxwellDiffBlock (σ μ : Vec3R → Mat3R) (ω : ℝ)
    (E H : Vec3R → Vec3C) (x : Vec3R) : Vec3C × Vec3C :=
  (curl3DC H x - realToComplexMat (σ x) *ᵥ E x,
   curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x))

theorem maxwellDiffBlock_def (σ μ : Vec3R → Mat3R) (ω : ℝ) (E H : Vec3R → Vec3C) (x : Vec3R) :
    maxwellDiffBlock σ μ ω E H x =
      (curl3DC H x - realToComplexMat (σ x) *ᵥ E x,
       curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x)) := rfl

@[simp, grind =]
theorem maxwellDiffBlock_fst (σ μ : Vec3R → Mat3R) (ω : ℝ) (E H : Vec3R → Vec3C) (x : Vec3R) :
    (maxwellDiffBlock σ μ ω E H x).1 = curl3DC H x - realToComplexMat (σ x) *ᵥ E x := rfl

@[simp, grind =]
theorem maxwellDiffBlock_snd (σ μ : Vec3R → Mat3R) (ω : ℝ) (E H : Vec3R → Vec3C) (x : Vec3R) :
    (maxwellDiffBlock σ μ ω E H x).2 =
      curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) := rfl

/-- Equivalence between `\label{eq:matrixpde1}` (`maxwellDiffBlock σ μ ω E H x = (J x, M x)`)
and `SatisfiesDiffusiveMaxwell X σ μ J M ω E H`. -/
theorem maxwellDiffBlock_eq_iff_satisfiesDiffusiveMaxwell (X : Set Vec3R) (σ μ : Vec3R → Mat3R)
    (J M : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    (∀ x ∈ X, maxwellDiffBlock σ μ ω E H x = (J x, M x)) ↔
      SatisfiesDiffusiveMaxwell X σ μ J M ω E H := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [maxwellDiffBlock_def, Prod.mk.injEq, and_comm]

private lemma realToComplexMat_mulVec_dotProduct_symm {A : Mat3R} (hA : A.IsSymm)
    (u v : Vec3C) :
    (realToComplexMat A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (realToComplexMat A *ᵥ v) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ← realToComplexMat_transpose, hA.eq]

private lemma realToComplexMat_mulVec_hermitian_symm {A : Mat3R} (hA : A.IsSymm)
    (u v : Vec3C) :
    hermitianDot (realToComplexMat A *ᵥ u) v = hermitianDot u (realToComplexMat A *ᵥ v) := by
  rw [hermitianDot_def, hermitianDot_def]
  change ((fun i ↦ star ((realToComplexMat A *ᵥ u) i)) ⬝ᵥ v) =
    ((fun i ↦ star (u i)) ⬝ᵥ (realToComplexMat A *ᵥ v))
  have h1 : (fun i ↦ star ((realToComplexMat A *ᵥ u) i)) =
      realToComplexMat A *ᵥ (fun i ↦ star (u i)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h1, realToComplexMat_mulVec_dotProduct_symm hA]

private lemma hermitianDot_sub_left (u₁ u₂ v : Vec3C) :
    hermitianDot (u₁ - u₂) v = hermitianDot u₁ v - hermitianDot u₂ v := by
  simp [hermitianDot_def, sub_mul, Finset.sum_sub_distrib]

private lemma hermitianDot_sub_right (u v₁ v₂ : Vec3C) :
    hermitianDot u (v₁ - v₂) = hermitianDot u v₁ - hermitianDot u v₂ := by
  simp [hermitianDot_def, mul_sub, Finset.sum_sub_distrib]

/-- **Complex bilinear symmetry of `maxwellDiffBlock` (`\label{eq:adj1}`, line 227)**: on a 3D box
$X = [a, b]$ with symmetric $\sigma, \mu$, fields $E_1, H_1, E_2, H_2$ whose boundary cross
products vanish on $\partial [a, b]$ satisfy $\int_X \mathbf{A} \mathbf{u}_1 \cdot \mathbf{u}_2 =
\int_X \mathbf{u}_1 \cdot \mathbf{A} \mathbf{u}_2$ (without complex conjugation). -/
theorem maxwellDiffBlock_box_bilinear_symm {a b : Vec3R} (hab : a ≤ b)
    {σ μ : Vec3R → Mat3R} (hσ : ∀ x ∈ Set.Icc a b, IsSymmetricConductivity (σ x))
    (hμ : ∀ x ∈ Set.Icc a b, (μ x).IsSymm) (ω : ℝ) {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁_cont : ContinuousOn E₁ (Set.Icc a b)) (hH₁_cont : ContinuousOn H₁ (Set.Icc a b))
    (hE₂_cont : ContinuousOn E₂ (Set.Icc a b)) (hH₂_cont : ContinuousOn H₂ (Set.Icc a b))
    (hE₁_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ E₁ x)
    (hH₁_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ H₁ x)
    (hE₂_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ E₂ x)
    (hH₂_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ H₂ x)
    (hbdy_HE : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) →
      (H₁ x ⨯₃ E₂ x) i = 0)
    (hbdy_EH : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) →
      (E₁ x ⨯₃ H₂ x) i = 0)
    (hcurlH₁_int : IntegrableOn (fun x ↦ curl3DC H₁ x ⬝ᵥ E₂ x) (Set.Icc a b))
    (hcurlE₂_int : IntegrableOn (fun x ↦ H₁ x ⬝ᵥ curl3DC E₂ x) (Set.Icc a b))
    (hcurlE₁_int : IntegrableOn (fun x ↦ curl3DC E₁ x ⬝ᵥ H₂ x) (Set.Icc a b))
    (hcurlH₂_int : IntegrableOn (fun x ↦ E₁ x ⬝ᵥ curl3DC H₂ x) (Set.Icc a b))
    (hσ_int : IntegrableOn (fun x ↦ (realToComplexMat (σ x) *ᵥ E₁ x) ⬝ᵥ E₂ x) (Set.Icc a b))
    (hμ_int : IntegrableOn (fun x ↦ (Complex.I * (ω : ℂ)) *
      ((realToComplexMat (μ x) *ᵥ H₁ x) ⬝ᵥ H₂ x)) (Set.Icc a b)) :
    ∫ x in Set.Icc a b,
        ((maxwellDiffBlock σ μ ω E₁ H₁ x).1 ⬝ᵥ E₂ x +
          (maxwellDiffBlock σ μ ω E₁ H₁ x).2 ⬝ᵥ H₂ x) =
      ∫ x in Set.Icc a b,
        (E₁ x ⬝ᵥ (maxwellDiffBlock σ μ ω E₂ H₂ x).1 +
          H₁ x ⬝ᵥ (maxwellDiffBlock σ μ ω E₂ H₂ x).2) := by
  have hibp₁ := integral_box_curl3DC_dot_eq hab hH₁_cont hE₂_cont hH₁_diff hE₂_diff
    hcurlH₁_int hcurlE₂_int hbdy_HE
  have hibp₂ := integral_box_curl3DC_dot_eq hab hE₁_cont hH₂_cont hE₁_diff hH₂_diff
    hcurlE₁_int hcurlH₂_int hbdy_EH
  have hσ_eq : ∫ x in Set.Icc a b, (realToComplexMat (σ x) *ᵥ E₁ x) ⬝ᵥ E₂ x =
      ∫ x in Set.Icc a b, E₁ x ⬝ᵥ (realToComplexMat (σ x) *ᵥ E₂ x) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      realToComplexMat_mulVec_dotProduct_symm (hσ x hx) (E₁ x) (E₂ x)
  have hμ_eq : ∫ x in Set.Icc a b,
        ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) ⬝ᵥ H₂ x =
      ∫ x in Set.Icc a b,
        H₁ x ⬝ᵥ ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
      realToComplexMat_mulVec_dotProduct_symm (hμ x hx) (H₁ x) (H₂ x)]
  have hμ_int' : IntegrableOn (fun x ↦
      ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) ⬝ᵥ H₂ x) (Set.Icc a b) := by
    simpa [smul_dotProduct, smul_eq_mul] using hμ_int
  have hσ_int' : IntegrableOn (fun x ↦ E₁ x ⬝ᵥ (realToComplexMat (σ x) *ᵥ E₂ x))
      (Set.Icc a b) :=
    hσ_int.congr_fun (fun x hx ↦
      realToComplexMat_mulVec_dotProduct_symm (hσ x hx) (E₁ x) (E₂ x)) measurableSet_Icc
  have hμ_int'' : IntegrableOn (fun x ↦
      H₁ x ⬝ᵥ ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x))) (Set.Icc a b) :=
    hμ_int'.congr_fun (fun x hx ↦ by
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
        realToComplexMat_mulVec_dotProduct_symm (hμ x hx) (H₁ x) (H₂ x)]) measurableSet_Icc
  have hL1 : IntegrableOn (fun x ↦ curl3DC H₁ x ⬝ᵥ E₂ x -
      (realToComplexMat (σ x) *ᵥ E₁ x) ⬝ᵥ E₂ x) (Set.Icc a b) := hcurlH₁_int.sub hσ_int
  have hL2 : IntegrableOn (fun x ↦ curl3DC E₁ x ⬝ᵥ H₂ x -
      ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) ⬝ᵥ H₂ x) (Set.Icc a b) :=
    hcurlE₁_int.sub hμ_int'
  have hR1 : IntegrableOn (fun x ↦ E₁ x ⬝ᵥ curl3DC H₂ x -
      E₁ x ⬝ᵥ (realToComplexMat (σ x) *ᵥ E₂ x)) (Set.Icc a b) := hcurlH₂_int.sub hσ_int'
  have hR2 : IntegrableOn (fun x ↦ H₁ x ⬝ᵥ curl3DC E₂ x -
      H₁ x ⬝ᵥ ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x))) (Set.Icc a b) :=
    hcurlE₂_int.sub hμ_int''
  simp only [maxwellDiffBlock_fst, maxwellDiffBlock_snd, sub_dotProduct, dotProduct_sub]
  rw [integral_add hL1 hL2, integral_sub hcurlH₁_int hσ_int, integral_sub hcurlE₁_int hμ_int',
    integral_add hR1 hR2, integral_sub hcurlH₂_int hσ_int', integral_sub hcurlE₂_int hμ_int'',
    hibp₁, hibp₂, hσ_eq, hμ_eq]
  ring

/-- **Hermitian adjoint of `maxwellDiffBlock` on a 3D box (`\label{eq:adj0}`)** : taking Hermitian
inner products conjugates $-i\omega\mu$ to $+i\omega\mu$, explaining why conjugating the adjoint
system restores $\mathbf{A}^{\mathrm{T}} = \mathbf{A}$ in `\label{eq:adj1}`. -/
theorem maxwellDiffBlock_box_hermitian_adjoint {a b : Vec3R} (hab : a ≤ b)
    {σ μ : Vec3R → Mat3R} (hσ : ∀ x ∈ Set.Icc a b, IsSymmetricConductivity (σ x))
    (hμ : ∀ x ∈ Set.Icc a b, (μ x).IsSymm) (ω : ℝ) {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁_cont : ContinuousOn E₁ (Set.Icc a b)) (hH₁_cont : ContinuousOn H₁ (Set.Icc a b))
    (hE₂_cont : ContinuousOn E₂ (Set.Icc a b)) (hH₂_cont : ContinuousOn H₂ (Set.Icc a b))
    (hE₁_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ E₁ x)
    (hH₁_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ H₁ x)
    (hE₂_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ E₂ x)
    (hH₂_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ H₂ x)
    (hbdy_HE : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) →
      ((fun j ↦ star (H₁ x j)) ⨯₃ E₂ x) i = 0)
    (hbdy_EH : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) →
      ((fun j ↦ star (E₁ x j)) ⨯₃ H₂ x) i = 0)
    (hcurlH₁_int : IntegrableOn (fun x ↦ hermitianDot (curl3DC H₁ x) (E₂ x)) (Set.Icc a b))
    (hcurlE₂_int : IntegrableOn (fun x ↦ hermitianDot (H₁ x) (curl3DC E₂ x)) (Set.Icc a b))
    (hcurlE₁_int : IntegrableOn (fun x ↦ hermitianDot (curl3DC E₁ x) (H₂ x)) (Set.Icc a b))
    (hcurlH₂_int : IntegrableOn (fun x ↦ hermitianDot (E₁ x) (curl3DC H₂ x)) (Set.Icc a b))
    (hσ_int : IntegrableOn (fun x ↦ hermitianDot (realToComplexMat (σ x) *ᵥ E₁ x) (E₂ x))
      (Set.Icc a b))
    (hμ_int : IntegrableOn (fun x ↦
      hermitianDot ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) (H₂ x))
      (Set.Icc a b)) :
    ∫ x in Set.Icc a b,
        (hermitianDot (maxwellDiffBlock σ μ ω E₁ H₁ x).1 (E₂ x) +
          hermitianDot (maxwellDiffBlock σ μ ω E₁ H₁ x).2 (H₂ x)) =
      ∫ x in Set.Icc a b,
        (hermitianDot (E₁ x) (curl3DC H₂ x - realToComplexMat (σ x) *ᵥ E₂ x) +
          hermitianDot (H₁ x)
            (curl3DC E₂ x + (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x))) := by
  have hibp₁ := integral_box_curl3DC_hermitian_eq hab hH₁_cont hE₂_cont hH₁_diff hE₂_diff
    hcurlH₁_int hcurlE₂_int hbdy_HE
  have hibp₂ := integral_box_curl3DC_hermitian_eq hab hE₁_cont hH₂_cont hE₁_diff hH₂_diff
    hcurlE₁_int hcurlH₂_int hbdy_EH
  have hσ_eq : ∫ x in Set.Icc a b, hermitianDot (realToComplexMat (σ x) *ᵥ E₁ x) (E₂ x) =
      ∫ x in Set.Icc a b, hermitianDot (E₁ x) (realToComplexMat (σ x) *ᵥ E₂ x) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      realToComplexMat_mulVec_hermitian_symm (hσ x hx) (E₁ x) (E₂ x)
  have hμ_pt : ∀ x ∈ Set.Icc a b,
      hermitianDot ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) (H₂ x) =
        -(hermitianDot (H₁ x) ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x))) := by
    intro x hx
    rw [hermitianDot_smul_left, hermitianDot_smul_right,
      realToComplexMat_mulVec_hermitian_symm (hμ x hx) (H₁ x) (H₂ x)]
    have hconj : star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) := by simp
    rw [hconj, neg_mul]
  have hμ_eq : ∫ x in Set.Icc a b,
        hermitianDot ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) (H₂ x) =
      -(∫ x in Set.Icc a b,
        hermitianDot (H₁ x) ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x))) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hμ_pt x hx
  have hσ_int' : IntegrableOn
      (fun x ↦ hermitianDot (E₁ x) (realToComplexMat (σ x) *ᵥ E₂ x)) (Set.Icc a b) :=
    hσ_int.congr_fun (fun x hx ↦
      realToComplexMat_mulVec_hermitian_symm (hσ x hx) (E₁ x) (E₂ x)) measurableSet_Icc
  have hμ_int' : IntegrableOn
      (fun x ↦ hermitianDot (H₁ x) ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x)))
      (Set.Icc a b) := by
    have hneg : IntegrableOn (fun x ↦ -(hermitianDot
        ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) (H₂ x))) (Set.Icc a b) :=
      hμ_int.neg
    exact hneg.congr_fun (fun x hx ↦ by dsimp only; rw [hμ_pt x hx, neg_neg]) measurableSet_Icc
  have hL1 : IntegrableOn (fun x ↦ hermitianDot (curl3DC H₁ x) (E₂ x) -
      hermitianDot (realToComplexMat (σ x) *ᵥ E₁ x) (E₂ x)) (Set.Icc a b) :=
    hcurlH₁_int.sub hσ_int
  have hL2 : IntegrableOn (fun x ↦ hermitianDot (curl3DC E₁ x) (H₂ x) -
      hermitianDot ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₁ x)) (H₂ x))
      (Set.Icc a b) := hcurlE₁_int.sub hμ_int
  have hR1 : IntegrableOn (fun x ↦ hermitianDot (E₁ x) (curl3DC H₂ x) -
      hermitianDot (E₁ x) (realToComplexMat (σ x) *ᵥ E₂ x)) (Set.Icc a b) :=
    hcurlH₂_int.sub hσ_int'
  have hR2 : IntegrableOn (fun x ↦ hermitianDot (H₁ x) (curl3DC E₂ x) +
      hermitianDot (H₁ x) ((Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H₂ x)))
      (Set.Icc a b) := hcurlE₂_int.add hμ_int'
  simp only [maxwellDiffBlock_fst, maxwellDiffBlock_snd, hermitianDot_sub_left,
    hermitianDot_sub_right, hermitianDot_add_right]
  rw [integral_add hL1 hL2, integral_sub hcurlH₁_int hσ_int, integral_sub hcurlE₁_int hμ_int,
    integral_add hR1 hR2, integral_sub hcurlH₂_int hσ_int', integral_add hcurlE₂_int hμ_int',
    hibp₁, hibp₂, hσ_eq, hμ_eq]
  ring

/-- Discretized complex symmetric block Maxwell matrix
$\mathbf{A} = \begin{bmatrix} -\Sigma & C \\ C & -i\omega M_\mu \end{bmatrix}$ from
`\label{eq:matrixpde1}`. -/
def discretizedMaxwellBlock {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ) (ω : ℝ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  Matrix.fromBlocks (-(M_σ.map Complex.ofReal)) C C
    (-(Complex.I * (ω : ℂ)) • (M_μ.map Complex.ofReal))

theorem discretizedMaxwellBlock_def {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ)
    (ω : ℝ) :
    discretizedMaxwellBlock M_σ M_μ C ω =
      Matrix.fromBlocks (-(M_σ.map Complex.ofReal)) C C
        (-(Complex.I * (ω : ℂ)) • (M_μ.map Complex.ofReal)) := rfl

@[simp, grind =]
theorem discretizedMaxwellBlock_inl_inl {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ)
    (ω : ℝ) (i j : m) :
    discretizedMaxwellBlock M_σ M_μ C ω (Sum.inl i) (Sum.inl j) = -(M_σ i j : ℂ) := rfl

@[simp, grind =]
theorem discretizedMaxwellBlock_inl_inr {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ)
    (ω : ℝ) (i j : m) :
    discretizedMaxwellBlock M_σ M_μ C ω (Sum.inl i) (Sum.inr j) = C i j := rfl

@[simp, grind =]
theorem discretizedMaxwellBlock_inr_inl {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ)
    (ω : ℝ) (i j : m) :
    discretizedMaxwellBlock M_σ M_μ C ω (Sum.inr i) (Sum.inl j) = C i j := rfl

@[simp, grind =]
theorem discretizedMaxwellBlock_inr_inr {m : Type*} (M_σ M_μ : Matrix m m ℝ) (C : Matrix m m ℂ)
    (ω : ℝ) (i j : m) :
    discretizedMaxwellBlock M_σ M_μ C ω (Sum.inr i) (Sum.inr j) =
      -(Complex.I * (ω : ℂ)) * (M_μ i j : ℂ) := rfl

/-- Complex symmetry $\mathbf{A}^{\mathrm{T}}(m) = \mathbf{A}(m)$ (line 227) for symmetric
$M_\sigma, M_\mu$, and discrete curl matrix $C$. -/
theorem discretizedMaxwellBlock_transpose {m : Type*} {M_σ M_μ : Matrix m m ℝ} {C : Matrix m m ℂ}
    (hσ : M_σ.IsSymm) (hμ : M_μ.IsSymm) (hC : C.IsSymm) (ω : ℝ) :
    (discretizedMaxwellBlock M_σ M_μ C ω)ᵀ = discretizedMaxwellBlock M_σ M_μ C ω := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [Matrix.transpose_apply, hσ.apply, hμ.apply, hC.apply]

/-- **Conjugated adjoint identity (`\label{eq:adj1}`, lines 224–227)**: when
$\mathbf{A}^{\mathrm{T}} = \mathbf{A}$, solving $\mathbf{A}^\dagger \mathbf{v} = \mathrm{rhs}$ is
equivalent to solving $\mathbf{A} \bar{\mathbf{v}} = \overline{\mathrm{rhs}}$ using the forward
operator $\mathbf{A}$. -/
theorem discretizedMaxwellBlock_conj_adjoint_mulVec {m : Type*} [Fintype m]
    {M_σ M_μ : Matrix m m ℝ} {C : Matrix m m ℂ}
    (hσ : M_σ.IsSymm) (hμ : M_μ.IsSymm) (hC : C.IsSymm) (ω : ℝ) (v rhs : m ⊕ m → ℂ) :
    (discretizedMaxwellBlock M_σ M_μ C ω)ᴴ *ᵥ v = rhs ↔
      discretizedMaxwellBlock M_σ M_μ C ω *ᵥ (fun i ↦ star (v i)) = fun i ↦ star (rhs i) := by
  let A := discretizedMaxwellBlock M_σ M_μ C ω
  have hAT : Aᵀ = A := discretizedMaxwellBlock_transpose hσ hμ hC ω
  have hconj : Aᴴ *ᵥ v = fun i ↦ star ((A *ᵥ (fun j ↦ star (v j))) i) := by
    ext i
    have hrow : (Aᴴ *ᵥ v) i = ∑ j, star (A j i) * v j := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    have hrow' : star ((A *ᵥ (fun j ↦ star (v j))) i) = ∑ j, star (A i j) * v j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow, hrow']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by
      have := congr_fun (congr_fun hAT i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]
  rw [hconj]
  constructor
  · intro h
    ext i
    have hi := congr_arg star (congr_fun h i)
    simpa [A, star_star] using hi
  · intro h
    ext i
    have hi : (A *ᵥ (fun j ↦ star (v j))) i = star (rhs i) := congr_fun h i
    rw [hi, star_star]

end MaxwellBlockOperator

/-! ### Dirac Receiver Restriction and Adjoint Mittet Equivalence (`\label{eq:adj2}`) -/

section RestrictionAndAdjointMittet

/-- Receiver extraction by Dirac point measure (lines 166–168): integrating a field
`u : Vec3R → Vec3C` against `Measure.dirac x_r` over any spatial domain `X` containing `x_r`
evaluates `u x_r`. -/
theorem integral_dirac_eq_eval {X : Set Vec3R} (u : Vec3R → Vec3C) {x_r : Vec3R}
    (hx : x_r ∈ X) :
    ∫ x in X, u x ∂(Measure.dirac x_r) = u x_r := by
  classical
  rw [MeasureTheory.setIntegral_dirac u x_r]
  split_ifs
  rfl

/-- Finite-receiver restriction linear operator $R : \mathrm{EuclideanSpace}\,\mathbb{C}\,
(I \times \mathrm{Fin}\,3) \toL[\mathbb{C}] \mathrm{EuclideanSpace}\,\mathbb{C}\,
(J \times \mathrm{Fin}\,3)$ extracting field values at receiver indices `idx : J → I`
(`\label{eq:phid}`, line 165). -/
noncomputable def receiverEvalCLM {I J : Type*} [Fintype I] [Fintype J] (idx : J → I) :
    EuclideanSpace ℂ (I × Fin 3) →L[ℂ] EuclideanSpace ℂ (J × Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun (j, k) ↦ u (idx j, k)
      map_add' := fun u v ↦ by ext ⟨j, k⟩; simp
      map_smul' := fun c u ↦ by ext ⟨j, k⟩; simp }

@[simp, grind =]
theorem receiverEvalCLM_apply {I J : Type*} [Fintype I] [Fintype J] (idx : J → I)
    (u : EuclideanSpace ℂ (I × Fin 3)) (j : J) (k : Fin 3) :
    receiverEvalCLM idx u (j, k) = u (idx j, k) := rfl

/-- Adjoint of `receiverEvalCLM idx` injects weighted receiver residuals back at the receiver
locations `idx j = i` (line 191). -/
theorem receiverEvalCLM_adjoint_apply {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (idx : J → I) (w : EuclideanSpace ℂ (J × Fin 3)) (i : I) (k : Fin 3) :
    (receiverEvalCLM idx).adjoint w (i, k) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w (j, k) := by
  let e : EuclideanSpace ℂ (I × Fin 3) := EuclideanSpace.single (i, k) (1 : ℂ)
  have hinner := (receiverEvalCLM idx).adjoint_inner_right e w
  have hlhs : ⟪e, (receiverEvalCLM idx).adjoint w⟫_ℂ =
      (receiverEvalCLM idx).adjoint w (i, k) := by
    simp only [e, PiLp.inner_apply, PiLp.single_apply]
    rw [Finset.sum_eq_single (i, k)]
    · simp
    · intro p _ hp; simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ (i, k)) hmem
  have hrhs : ⟪receiverEvalCLM idx e, w⟫_ℂ =
      ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w (j, k) := by
    simp only [PiLp.inner_apply, receiverEvalCLM_apply, e, PiLp.single_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · by_cases hji : idx j = i <;> simp [hji]
    · intro l _ hlk; simp [Prod.mk.injEq, hlk]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  exact hlhs.symm.trans (hinner.trans hrhs)

/-- Conjugated frequency-domain adjoint Maxwell equations (`\label{eq:adj1}`):
$\mathbf{A}(m) (\overline{\underline{E}}, \overline{\underline{H}})^T =
(\overline{\delta d_E}, \overline{\delta d_H})^T$. -/
def SatisfiesAdjointMaxwellConj (X : Set Vec3R) (σ μ : Vec3R → Mat3R)
    (δdE δdH : Vec3R → Vec3C) (ω : ℝ) (Ebar Hbar : Vec3R → Vec3C) : Prop :=
  SatisfiesDiffusiveMaxwell X σ μ (fun x ↦ star (δdE x)) (fun x ↦ star (δdH x)) ω Ebar Hbar

theorem satisfiesAdjointMaxwellConj_def (X : Set Vec3R) (σ μ : Vec3R → Mat3R)
    (δdE δdH : Vec3R → Vec3C) (ω : ℝ) (Ebar Hbar : Vec3R → Vec3C) :
    SatisfiesAdjointMaxwellConj X σ μ δdE δdH ω Ebar Hbar ↔
      SatisfiesDiffusiveMaxwell X σ μ (fun x ↦ star (δdE x)) (fun x ↦ star (δdH x)) ω Ebar
        Hbar :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAdjointMaxwellConj_iff {X : Set Vec3R} {σ μ : Vec3R → Mat3R}
    {δdE δdH : Vec3R → Vec3C} {ω : ℝ} {Ebar Hbar : Vec3R → Vec3C} :
    SatisfiesAdjointMaxwellConj X σ μ δdE δdH ω Ebar Hbar ↔
      ∀ x ∈ X,
        curl3DC Ebar x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ Hbar x) =
          star (δdH x) ∧
        curl3DC Hbar x - (realToComplexMat (σ x) *ᵥ Ebar x) = star (δdE x) :=
  Iff.rfl

/-- Repaired fictitious-wave adjoint system (`\label{eq:adj2}`, lines 231–236):
Faraday's law carries the magnetic data residual $\overline{\delta d_H}$ while Ampère's law
carries the scaled electric data residual $\sqrt{-i\omega / (2\omega_0)}\,\overline{\delta d_E}$. -/
def SatisfiesAdjointMittet (X : Set Vec3R) (ε μ : Vec3R → Mat3R)
    (δdE δdH : Vec3R → Vec3C) (ω ω₀ : ℝ) (Ebar' Hbar' : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ X,
    curl3DC Ebar' x + (-Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (μ x) *ᵥ Hbar' x) = star (δdH x) ∧
    curl3DC Hbar' x - (-Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (ε x) *ᵥ Ebar' x) = mittetMagneticScale ω ω₀ • star (δdE x)

theorem satisfiesAdjointMittet_def (X : Set Vec3R) (ε μ : Vec3R → Mat3R)
    (δdE δdH : Vec3R → Vec3C) (ω ω₀ : ℝ) (Ebar' Hbar' : Vec3R → Vec3C) :
    SatisfiesAdjointMittet X ε μ δdE δdH ω ω₀ Ebar' Hbar' ↔
      ∀ x ∈ X,
        curl3DC Ebar' x + (-Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (μ x) *ᵥ Hbar' x) = star (δdH x) ∧
        curl3DC Hbar' x - (-Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (ε x) *ᵥ Ebar' x) = mittetMagneticScale ω ω₀ • star (δdE x) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAdjointMittet_iff {X : Set Vec3R} {ε μ : Vec3R → Mat3R}
    {δdE δdH : Vec3R → Vec3C} {ω ω₀ : ℝ} {Ebar' Hbar' : Vec3R → Vec3C} :
    SatisfiesAdjointMittet X ε μ δdE δdH ω ω₀ Ebar' Hbar' ↔
      ∀ x ∈ X,
        curl3DC Ebar' x + (-Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (μ x) *ᵥ Hbar' x) = star (δdH x) ∧
        curl3DC Hbar' x - (-Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (ε x) *ᵥ Ebar' x) = mittetMagneticScale ω ω₀ • star (δdE x) :=
  Iff.rfl

/-- Explicit square-root coefficient form of `SatisfiesAdjointMittet` (`\label{eq:adj2}`,
lines 233–234) using $-i\omega' = \sqrt{-i \cdot 2\omega\omega_0}$. -/
theorem satisfiesAdjointMittet_iff_sqrt (X : Set Vec3R) (ε μ : Vec3R → Mat3R)
    (δdE δdH : Vec3R → Vec3C) {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (Ebar' Hbar' : Vec3R → Vec3C) :
    SatisfiesAdjointMittet X ε μ δdE δdH ω ω₀ Ebar' Hbar' ↔
      ∀ x ∈ X,
        curl3DC Ebar' x + Complex.sqrt (-Complex.I * 2 * (ω : ℂ) * (ω₀ : ℂ)) •
            (realToComplexMat (μ x) *ᵥ Hbar' x) = star (δdH x) ∧
        curl3DC Hbar' x - Complex.sqrt (-Complex.I * 2 * (ω : ℂ) * (ω₀ : ℂ)) •
            (realToComplexMat (ε x) *ᵥ Ebar' x) = mittetMagneticScale ω ω₀ • star (δdE x) := by
  rw [satisfiesAdjointMittet_iff, ← neg_I_mul_fictitiousFrequency_eq_sqrt hω hω₀]

/-- **Mittet correspondence equivalence for the adjoint Maxwell system (`\label{eq:adj1}` ↔
repaired `\label{eq:adj2}`)** for $\omega, \omega_0 > 0$. -/
theorem satisfiesAdjointMaxwellConj_iff_satisfiesAdjointMittet (X : Set Vec3R)
    (σ μ : Vec3R → Mat3R) (δdE δdH : Vec3R → Vec3C) {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (Ebar Hbar : Vec3R → Vec3C) (hH : ∀ x ∈ X, DifferentiableAt ℝ Hbar x) :
    SatisfiesAdjointMaxwellConj X σ μ δdE δdH ω Ebar Hbar ↔
      SatisfiesAdjointMittet X (fictitiousPermittivity ω₀ σ) μ δdE δdH ω ω₀
        Ebar (fun x ↦ mittetMagneticScale ω ω₀ • Hbar x) := by
  rw [satisfiesAdjointMaxwellConj_def,
    satisfiesDiffusiveMaxwell_iff_satisfiesFictitiousWaveFreq X σ μ _ _ hω hω₀ Ebar Hbar hH,
    satisfiesFictitiousWaveFreq_iff, satisfiesAdjointMittet_iff]
  refine forall₂_congr fun x _ ↦ and_congr ?_ ?_
  · rw [sub_eq_add_neg, ← neg_smul, neg_mul]
  · rw [← sub_neg_eq_add, ← neg_smul, neg_mul]

end RestrictionAndAdjointMittet

/-! ### Anisotropic, VTI, and Isotropic Conductivity Sensitivities (`\label{eq:gradsigmaij}`) -/

section ConductivitySensitivity

/-- Cell-local $3 \times 3$ conductivity tensor lifted to a block matrix on `Cell × Fin 3`. -/
def cellConductivityMatrix {Cell : Type*} [DecidableEq Cell] (σ : Cell → Mat3R) :
    Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ :=
  Matrix.of fun (c₁, i) (c₂, j) ↦ if c₁ = c₂ then σ c₁ i j else 0

@[simp, grind =]
theorem cellConductivityMatrix_apply {Cell : Type*} [DecidableEq Cell] (σ : Cell → Mat3R)
    (c₁ c₂ : Cell) (i j : Fin 3) :
    cellConductivityMatrix σ (c₁, i) (c₂, j) = if c₁ = c₂ then σ c₁ i j else 0 := rfl

/-- Discretized forward Maxwell operator on `EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))`
parameterized by cellwise conductivity tensors `σ : Cell → Mat3R`. -/
noncomputable def maxwellCellForwardOp {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ : Cell → Mat3R) :
    EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ]
      EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) :=
  (discretizedMaxwellBlock (cellConductivityMatrix σ) M_μ C ω).toEuclideanLin.toContinuousLinearMap

theorem maxwellCellForwardOp_def {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ : Cell → Mat3R) :
    maxwellCellForwardOp C M_μ ω σ =
      LinearMap.toContinuousLinearMap
        (discretizedMaxwellBlock (cellConductivityMatrix σ) M_μ C ω).toEuclideanLin := rfl

@[simp, grind =]
theorem maxwellCellForwardOp_apply {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ : Cell → Mat3R)
    (u : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)))
    (p : (Cell × Fin 3) ⊕ (Cell × Fin 3)) :
    maxwellCellForwardOp C M_μ ω σ u p =
      (discretizedMaxwellBlock (cellConductivityMatrix σ) M_μ C ω *ᵥ u) p := rfl

private lemma sum_cellConductivity_mul {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (σ : Cell → Mat3R) (u : Cell → Fin 3 → ℂ) (c : Cell) (i : Fin 3) :
    (∑ x : Cell, ∑ j : Fin 3,
        (cellConductivityMatrix σ (c, i) (x, j) : ℂ) * u x j) =
      ∑ j : Fin 3, (σ c i j : ℂ) * u c j := by
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun j _ ↦ by simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Single-cell matrix perturbation operator on `EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))`
representing `-δσ` in the electric block of `maxwellCellForwardOp`. -/
private noncomputable def sigmaPerturbOp {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (δσ : Cell → Mat3R) :
    EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ]
      EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) :=
  (discretizedMaxwellBlock (cellConductivityMatrix δσ) 0 0 0).toEuclideanLin.toContinuousLinearMap

private lemma sigmaPerturbOp_apply {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (δσ : Cell → Mat3R) (u : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))) :
    (∀ c i, sigmaPerturbOp δσ u (Sum.inl (c, i)) =
      -∑ j : Fin 3, (δσ c i j : ℂ) * u (Sum.inl (c, j))) ∧
    (∀ c i, sigmaPerturbOp δσ u (Sum.inr (c, i)) = 0) := by
  refine ⟨fun c i ↦ ?_, fun c i ↦ ?_⟩
  · simp only [sigmaPerturbOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      discretizedMaxwellBlock_inl_inl, discretizedMaxwellBlock_inl_inr, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [sum_cellConductivity_mul δσ (fun x j ↦ u.ofLp (Sum.inl (x, j))) c i]
  · simp [sigmaPerturbOp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma maxwellCellForwardOp_affine {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ δσ : Cell → Mat3R) (t : ℝ) :
    maxwellCellForwardOp C M_μ ω (fun c ↦ σ₀ c + t • δσ c) =
      maxwellCellForwardOp C M_μ ω σ₀ + t • sigmaPerturbOp δσ := by
  apply ContinuousLinearMap.ext
  intro u
  ext p
  simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, maxwellCellForwardOp_apply,
    Complex.real_smul]
  rcases p with ⟨c, i⟩ | ⟨c, i⟩
  · rw [(sigmaPerturbOp_apply δσ u).1 c i]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      discretizedMaxwellBlock_inl_inl, discretizedMaxwellBlock_inl_inr, neg_mul,
      Finset.sum_neg_distrib]
    have hsum_sum :
        (∑ x : Cell, ∑ j : Fin 3,
          (cellConductivityMatrix (fun c ↦ σ₀ c + t • δσ c) (c, i) (x, j) : ℂ) *
            u.ofLp (Sum.inl (x, j))) =
          (∑ x : Cell, ∑ j : Fin 3,
            (cellConductivityMatrix σ₀ (c, i) (x, j) : ℂ) * u.ofLp (Sum.inl (x, j))) +
          (t : ℂ) * ∑ j : Fin 3, (δσ c i j : ℂ) * u.ofLp (Sum.inl (c, j)) := by
      rw [sum_cellConductivity_mul (fun c ↦ σ₀ c + t • δσ c)
            (fun x j ↦ u.ofLp (Sum.inl (x, j))) c i,
          sum_cellConductivity_mul σ₀ (fun x j ↦ u.ofLp (Sum.inl (x, j))) c i]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    rw [hsum_sum]
    ring
  · rw [(sigmaPerturbOp_apply δσ u).2 c i, mul_zero, add_zero]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      discretizedMaxwellBlock_inr_inl, discretizedMaxwellBlock_inr_inr]

private lemma hasDerivAt_dataMisfit_perturb {Cell U_d : Type*} [Fintype Cell] [DecidableEq Cell]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ δσ : Cell → Mat3R)
    (W : U_d →L[ℂ] U_d)
    (R : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ] U_d) (d : U_d)
    {u : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    {f : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))} {s₀ : ℝ}
    (hA_inv : (maxwellCellForwardOp C M_μ ω σ₀).IsInvertible)
    (hsol : ∀ᶠ s in 𝓝 s₀,
      maxwellCellForwardOp C M_μ ω (fun c ↦ σ₀ c + (s - s₀) • δσ c) (u s) = f) :
    let A₀ := maxwellCellForwardOp C M_μ ω σ₀
    let v := A₀.adjoint.inverse (R.adjoint (W.adjoint (W (d - R (u s₀)))))
    A₀.adjoint v = R.adjoint (W.adjoint (W (d - R (u s₀)))) ∧
      HasDerivAt (fun s ↦ dataMisfit W R d (u s))
        (-∑ c : Cell, ∑ i : Fin 3, ∑ j : Fin 3,
          (δσ c i j : ℝ) *
            Complex.re (star (v (Sum.inl (c, i))) * (u s₀) (Sum.inl (c, j)))) s₀ := by
  intro A₀ v
  let A_op : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ]
      EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) :=
    fun s ↦ maxwellCellForwardOp C M_μ ω (fun c ↦ σ₀ c + (s - s₀) • δσ c)
  have hA_eq : A_op = fun s ↦ A₀ + (s - s₀) • sigmaPerturbOp δσ := by
    ext1 s; exact maxwellCellForwardOp_affine C M_μ ω σ₀ δσ (s - s₀)
  let A' : ℝ →L[ℝ] _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (sigmaPerturbOp δσ)
  have hA_diff : HasFDerivAt A_op A' s₀ := by
    rw [hA_eq]
    have hs : HasFDerivAt (fun s : ℝ ↦ (s - s₀) • sigmaPerturbOp δσ) A' s₀ := by
      simpa [A'] using ((hasFDerivAt_id s₀).sub (hasFDerivAt_const s₀ s₀)).smul_const
        (sigmaPerturbOp δσ)
    exact hs.const_add A₀
  have hA₀ : A_op s₀ = A₀ := by simp [hA_eq, A₀]
  have hinv' : (A_op s₀).IsInvertible := by simpa [hA₀] using hA_inv
  have hadj := hasFDerivAt_dataMisfit_adjointState W R d hA_diff hinv' hsol
  rw [hA₀] at hadj
  refine ⟨hadj.1, ?_⟩
  have hd := hadj.2.hasDerivAt
  convert hd using 1
  simp only [adjointSensitivityCLM_apply, A', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, PiLp.inner_apply, Fintype.sum_sum_type,
    (sigmaPerturbOp_apply δσ (u s₀)).1, (sigmaPerturbOp_apply δσ (u s₀)).2, inner_zero_left,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [← Finset.sum_neg_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_neg_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_neg_left, Complex.neg_re]
  congr 1
  rw [sum_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change δσ c i j * (star (v.ofLp (Sum.inl (c, i))) * (u s₀).ofLp (Sum.inl (c, j))).re =
    (⟪δσ c i j • (u s₀).ofLp (Sum.inl (c, j)), v.ofLp (Sum.inl (c, i))⟫_ℂ).re
  rw [Complex.real_smul, RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
    mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [← Complex.conj_re, map_mul, Complex.conj_conj]

private lemma sum_cell_ite_eq {Cell : Type*} [Fintype Cell] [DecidableEq Cell] (c₀ : Cell)
    (M : Mat3R) (g : Cell → Fin 3 → Fin 3 → ℝ) :
    (∑ c : Cell, ∑ i : Fin 3, ∑ j : Fin 3, (if c = c₀ then M else 0) i j * g c i j) =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * g c₀ i j := by
  rw [Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · intro hc; exact absurd (Finset.mem_univ c₀) hc

/-- **Corrected anisotropic conductivity gradient (`\label{eq:gradsigmaij}`, line 206)**:
perturbing the $(i, j)$-entry of $\sigma$ at cell $c_0$ around $\sigma_0$ gives derivative
$-\Re\bigl(\underline{\bar{E}}_{c_0, i} \cdot E_{c_0, j}\bigr)$ (with adjoint index $i$ and forward
index $j$, not swapped). -/
theorem hasDerivAt_dataMisfit_sigmaEntry {Cell U_d : Type*} [Fintype Cell] [DecidableEq Cell]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ : Cell → Mat3R)
    (c₀ : Cell) (i j : Fin 3) (W : U_d →L[ℂ] U_d)
    (R : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ] U_d) (d : U_d)
    {u : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    {f : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    (hA_inv : (maxwellCellForwardOp C M_μ ω σ₀).IsInvertible)
    (hsol : ∀ᶠ s in 𝓝 (σ₀ c₀ i j),
      maxwellCellForwardOp C M_μ ω
        (fun c ↦ σ₀ c + (s - σ₀ c₀ i j) •
          (Matrix.of fun a b ↦ if c = c₀ ∧ a = i ∧ b = j then (1 : ℝ) else 0)) (u s) = f) :
    let A₀ := maxwellCellForwardOp C M_μ ω σ₀
    let v := A₀.adjoint.inverse (R.adjoint (W.adjoint (W (d - R (u (σ₀ c₀ i j))))))
    A₀.adjoint v = R.adjoint (W.adjoint (W (d - R (u (σ₀ c₀ i j))))) ∧
      HasDerivAt (fun s ↦ dataMisfit W R d (u s))
        (-Complex.re (star (v (Sum.inl (c₀, i))) * (u (σ₀ c₀ i j)) (Sum.inl (c₀, j))))
        (σ₀ c₀ i j) := by
  let M : Mat3R := Matrix.of fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0
  let δσ : Cell → Mat3R := fun c ↦ if c = c₀ then M else 0
  have hδ_eq : (fun c : Cell ↦
      Matrix.of fun a b : Fin 3 ↦ if c = c₀ ∧ a = i ∧ b = j then (1 : ℝ) else 0) = δσ := by
    ext c a b
    by_cases hc : c = c₀ <;> simp [δσ, M, hc]
  have hsol' : ∀ᶠ s in 𝓝 (σ₀ c₀ i j),
      maxwellCellForwardOp C M_μ ω (fun c ↦ σ₀ c + (s - σ₀ c₀ i j) • δσ c) (u s) = f := by
    simpa [← hδ_eq] using hsol
  have h := hasDerivAt_dataMisfit_perturb C M_μ ω σ₀ δσ W R d hA_inv hsol'
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  dsimp only [δσ]
  rw [sum_cell_ite_eq c₀ M]
  simp only [M, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **VTI conductivity sensitivities (lines 209–211)**: perturbing horizontal conductivity
$\sigma_h$ at cell $c_0$ gives $-\Re(\underline{\bar{E}}_x E_x + \underline{\bar{E}}_y E_y)$
and perturbing vertical conductivity $\sigma_v$ at cell $c_0$ gives
$-\Re(\underline{\bar{E}}_z E_z)$. -/
theorem hasDerivAt_dataMisfit_vti {Cell U_d : Type*} [Fintype Cell] [DecidableEq Cell]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ : Cell → Mat3R) (c₀ : Cell)
    (W : U_d →L[ℂ] U_d)
    (R : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ] U_d) (d : U_d)
    {uh uv : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    {f : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))} {sh₀ sv₀ : ℝ}
    (hA_inv : (maxwellCellForwardOp C M_μ ω σ₀).IsInvertible)
    (hh_sol : ∀ᶠ s in 𝓝 sh₀,
      maxwellCellForwardOp C M_μ ω
        (fun c ↦ σ₀ c + (s - sh₀) •
          (if c = c₀ then Matrix.diagonal ![1, 1, 0] else 0)) (uh s) = f)
    (hv_sol : ∀ᶠ s in 𝓝 sv₀,
      maxwellCellForwardOp C M_μ ω
        (fun c ↦ σ₀ c + (s - sv₀) •
          (if c = c₀ then Matrix.diagonal ![0, 0, 1] else 0)) (uv s) = f) :
    let A₀ := maxwellCellForwardOp C M_μ ω σ₀
    let vh := A₀.adjoint.inverse (R.adjoint (W.adjoint (W (d - R (uh sh₀)))))
    let vv := A₀.adjoint.inverse (R.adjoint (W.adjoint (W (d - R (uv sv₀)))))
    HasDerivAt (fun s ↦ dataMisfit W R d (uh s))
        (-Complex.re (star (vh (Sum.inl (c₀, 0))) * (uh sh₀) (Sum.inl (c₀, 0)) +
          star (vh (Sum.inl (c₀, 1))) * (uh sh₀) (Sum.inl (c₀, 1)))) sh₀ ∧
      HasDerivAt (fun s ↦ dataMisfit W R d (uv s))
        (-Complex.re (star (vv (Sum.inl (c₀, 2))) * (uv sv₀) (Sum.inl (c₀, 2)))) sv₀ := by
  let δσh : Cell → Mat3R := fun c ↦ if c = c₀ then Matrix.diagonal ![1, 1, 0] else 0
  let δσv : Cell → Mat3R := fun c ↦ if c = c₀ then Matrix.diagonal ![0, 0, 1] else 0
  have hh := (hasDerivAt_dataMisfit_perturb C M_μ ω σ₀ δσh W R d hA_inv hh_sol).2
  have hv := (hasDerivAt_dataMisfit_perturb C M_μ ω σ₀ δσv W R d hA_inv hv_sol).2
  refine ⟨?_, ?_⟩
  · convert hh using 1
    dsimp only [δσh]
    rw [sum_cell_ite_eq c₀ (Matrix.diagonal ![1, 1, 0])]
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, zero_mul, one_mul, add_zero,
      zero_add, Complex.add_re]
    simp
  · convert hv using 1
    dsimp only [δσv]
    rw [sum_cell_ite_eq c₀ (Matrix.diagonal ![0, 0, 1])]
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, zero_mul, add_zero, zero_add]
    simp

/-- **Isotropic conductivity sensitivity (lines 214–216)**: perturbing scalar conductivity
$\sigma = \sigma_0 I_3$ at cell $c_0$ gives
$-\Re(\underline{\bar{E}}_x E_x + \underline{\bar{E}}_y E_y + \underline{\bar{E}}_z E_z)$. -/
theorem hasDerivAt_dataMisfit_isotropic {Cell U_d : Type*} [Fintype Cell] [DecidableEq Cell]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    (C : Matrix (Cell × Fin 3) (Cell × Fin 3) ℂ)
    (M_μ : Matrix (Cell × Fin 3) (Cell × Fin 3) ℝ) (ω : ℝ) (σ₀ : Cell → Mat3R) (c₀ : Cell)
    (W : U_d →L[ℂ] U_d)
    (R : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3)) →L[ℂ] U_d) (d : U_d)
    {u : ℝ → EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))}
    {f : EuclideanSpace ℂ ((Cell × Fin 3) ⊕ (Cell × Fin 3))} {s₀ : ℝ}
    (hA_inv : (maxwellCellForwardOp C M_μ ω σ₀).IsInvertible)
    (hsol : ∀ᶠ s in 𝓝 s₀,
      maxwellCellForwardOp C M_μ ω
        (fun c ↦ σ₀ c + (s - s₀) • (if c = c₀ then (1 : Mat3R) else 0)) (u s) = f) :
    let A₀ := maxwellCellForwardOp C M_μ ω σ₀
    let v := A₀.adjoint.inverse (R.adjoint (W.adjoint (W (d - R (u s₀)))))
    HasDerivAt (fun s ↦ dataMisfit W R d (u s))
      (-Complex.re (star (v (Sum.inl (c₀, 0))) * (u s₀) (Sum.inl (c₀, 0)) +
        star (v (Sum.inl (c₀, 1))) * (u s₀) (Sum.inl (c₀, 1)) +
        star (v (Sum.inl (c₀, 2))) * (u s₀) (Sum.inl (c₀, 2)))) s₀ := by
  let δσ : Cell → Mat3R := fun c ↦ if c = c₀ then (1 : Mat3R) else 0
  have h := (hasDerivAt_dataMisfit_perturb C M_μ ω σ₀ δσ W R d hA_inv hsol).2
  convert h using 1
  dsimp only [δσ]
  rw [sum_cell_ite_eq c₀ (1 : Mat3R)]
  simp only [Fin.sum_univ_three, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, zero_mul, one_mul, add_zero, zero_add, Complex.add_re]

end ConductivitySensitivity

/-! ### Non-Vacuity and Compiled-Source Discrepancy Witnesses -/

section Witnesses

/-- Coupled nonzero symmetric discrete curl matrix on a single cell used for invertible
Maxwell sensitivity and index-ordering witnesses. -/
noncomputable def witnessCurl : Matrix (Unit × Fin 3) (Unit × Fin 3) ℂ :=
  Matrix.of fun p q ↦
    if (p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0) then 1 else 0

private lemma witnessCurl_isSymm : witnessCurl.IsSymm := by
  ext ⟨u, i⟩ ⟨v, j⟩
  cases u; cases v
  fin_cases i <;> fin_cases j <;> simp [witnessCurl]

private lemma witnessMaxwell_isInvertible :
    (maxwellCellForwardOp witnessCurl 1 1 (fun _ : Unit ↦ 1)).IsInvertible := by
  let Sinv : Matrix (Unit × Fin 3) (Unit × Fin 3) ℂ :=
    Matrix.diagonal fun p ↦ if p.2 = 2 then Complex.I else (1 + Complex.I) / 2
  let Bmat : Matrix ((Unit × Fin 3) ⊕ (Unit × Fin 3)) ((Unit × Fin 3) ⊕ (Unit × Fin 3)) ℂ :=
    Matrix.fromBlocks (-1 + witnessCurl * Sinv * witnessCurl) (witnessCurl * Sinv)
      (Sinv * witnessCurl) Sinv
  let A_op := maxwellCellForwardOp witnessCurl 1 1 (fun _ : Unit ↦ 1)
  let B_op := Bmat.toEuclideanLin.toContinuousLinearMap
  have hCC : witnessCurl * witnessCurl =
      Matrix.diagonal (fun p : Unit × Fin 3 ↦ if p.2 = 2 then (0 : ℂ) else 1) := by
    ext ⟨u, i⟩ ⟨v, j⟩
    cases u; cases v
    fin_cases i <;> fin_cases j <;>
      simp [witnessCurl, Matrix.mul_apply, Fintype.sum_prod_type]
  have hdiag : (-(Complex.I * (1 : ℂ))) • (1 : Matrix (Unit × Fin 3) (Unit × Fin 3) ℂ) +
      witnessCurl * witnessCurl =
      Matrix.diagonal (fun p : Unit × Fin 3 ↦ if p.2 = 2 then -Complex.I else 1 - Complex.I) := by
    rw [hCC]
    ext ⟨u, i⟩ ⟨v, j⟩
    cases u; cases v
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]
  have hS : ((-(Complex.I * (1 : ℂ))) • (1 : Matrix (Unit × Fin 3) (Unit × Fin 3) ℂ) +
      witnessCurl * witnessCurl) * Sinv = 1 := by
    rw [hdiag]
    dsimp [Sinv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext ⟨u, i⟩
    by_cases hi : i = 2 <;>
      · simp only [hi, ↓reduceIte]
        ring_nf; rw [Complex.I_sq]; norm_num
  have hS' : Sinv * ((-(Complex.I * (1 : ℂ))) • (1 : Matrix (Unit × Fin 3) (Unit × Fin 3) ℂ) +
      witnessCurl * witnessCurl) = 1 := by
    rw [hdiag]
    dsimp [Sinv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext ⟨u, i⟩
    by_cases hi : i = 2 <;>
      · simp only [hi, ↓reduceIte]
        ring_nf; rw [Complex.I_sq]; norm_num
  have hAB_mat :
      discretizedMaxwellBlock (cellConductivityMatrix fun _ : Unit ↦ 1) 1 witnessCurl 1 * Bmat =
        1 := by
    have hcell : (cellConductivityMatrix (fun _ : Unit ↦ (1 : Mat3R))).map Complex.ofReal = 1 := by
      ext ⟨u, i⟩ ⟨v, j⟩; cases u; cases v; fin_cases i <;> fin_cases j <;> simp
    have hM1 : (1 : Matrix (Unit × Fin 3) (Unit × Fin 3) ℝ).map Complex.ofReal = 1 := by
      ext ⟨u, i⟩ ⟨v, j⟩; cases u; cases v; fin_cases i <;> fin_cases j <;> simp
    rw [discretizedMaxwellBlock_def, hcell, hM1]
    dsimp [Bmat]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.mul_add, Matrix.neg_mul, Matrix.one_mul, neg_neg, Matrix.neg_mul, Matrix.one_mul,
        ← Matrix.mul_assoc witnessCurl Sinv witnessCurl, add_assoc, neg_add_cancel, add_zero]
    · rw [Matrix.neg_mul, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one,
        ← Matrix.mul_assoc witnessCurl (witnessCurl * Sinv) witnessCurl,
        ← Matrix.mul_assoc witnessCurl witnessCurl Sinv,
        ← Matrix.mul_assoc ((-(Complex.I * (1 : ℂ))) • (1 : Matrix _ _ ℂ)) Sinv witnessCurl,
        add_assoc, ← Matrix.add_mul, ← Matrix.add_mul,
        add_comm (witnessCurl * witnessCurl), hS, Matrix.one_mul, neg_add_cancel]
    · rw [← Matrix.mul_assoc, add_comm, ← Matrix.add_mul, hS]
  have hBA_mat :
      Bmat * discretizedMaxwellBlock (cellConductivityMatrix fun _ : Unit ↦ 1) 1 witnessCurl 1 =
        1 := by
    have hcell : (cellConductivityMatrix (fun _ : Unit ↦ (1 : Mat3R))).map Complex.ofReal = 1 := by
      ext ⟨u, i⟩ ⟨v, j⟩; cases u; cases v; fin_cases i <;> fin_cases j <;> simp
    have hM1 : (1 : Matrix (Unit × Fin 3) (Unit × Fin 3) ℝ).map Complex.ofReal = 1 := by
      ext ⟨u, i⟩ ⟨v, j⟩; cases u; cases v; fin_cases i <;> fin_cases j <;> simp
    rw [discretizedMaxwellBlock_def, hcell, hM1]
    dsimp [Bmat]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.add_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg, Matrix.mul_neg, Matrix.mul_one,
        add_assoc, neg_add_cancel, add_zero]
    · rw [Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, add_assoc,
        Matrix.mul_assoc (witnessCurl * Sinv) witnessCurl witnessCurl,
        Matrix.mul_assoc witnessCurl Sinv (witnessCurl * witnessCurl),
        Matrix.mul_assoc witnessCurl Sinv ((-(Complex.I * (1 : ℂ))) • (1 : Matrix _ _ ℂ)),
        ← Matrix.mul_add, ← Matrix.mul_add, add_comm (witnessCurl * witnessCurl), hS',
        Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.mul_neg, Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.mul_assoc Sinv witnessCurl, ← Matrix.mul_add, add_comm (witnessCurl * witnessCurl),
        hS']
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := B_op) ?_ ?_
  · ext p q
    change (discretizedMaxwellBlock (cellConductivityMatrix fun _ : Unit ↦ 1) 1 witnessCurl 1 *ᵥ
        (Bmat *ᵥ p.ofLp)) q = p.ofLp q
    rw [Matrix.mulVec_mulVec, hAB_mat, Matrix.one_mulVec]
  · ext p q
    change (Bmat *ᵥ (discretizedMaxwellBlock (cellConductivityMatrix fun _ : Unit ↦ 1) 1
        witnessCurl 1 *ᵥ p.ofLp)) q = p.ofLp q
    rw [Matrix.mulVec_mulVec, hBA_mat, Matrix.one_mulVec]

/-- Non-vacuity witness for `hasFDerivAt_dataMisfit_adjointState` and
`hasDerivAt_dataMisfit_sigmaEntry`: on a coupled 1-cell Maxwell system (`witnessCurl ≠ 0`,
$\sigma = I_3, \mu = I_3, \omega = 1$), the forward operator is invertible, both forward electric
and magnetic fields are nonzero, the adjoint state is nonzero, and the sensitivity with respect to
$\sigma_{1,0}$ is nonzero ($1/2 \ne 0$). -/
theorem exists_nontrivial_adjointSensitivity_witness :
    let σ₀ : Unit → Mat3R := fun _ ↦ 1
    let A₀ := maxwellCellForwardOp witnessCurl 1 1 σ₀
    let f : EuclideanSpace ℂ ((Unit × Fin 3) ⊕ (Unit × Fin 3)) :=
      EuclideanSpace.single (Sum.inl ((), 0)) 1
    let u₀ := A₀.inverse f
    let d : EuclideanSpace ℂ ((Unit × Fin 3) ⊕ (Unit × Fin 3)) :=
      u₀ + Complex.I • EuclideanSpace.single (Sum.inl ((), 1)) 1
    let v := A₀.adjoint.inverse (d - u₀)
    witnessCurl ≠ 0 ∧ A₀.IsInvertible ∧ u₀ ≠ 0 ∧ v ≠ 0 ∧
      -Complex.re (star (v (Sum.inl ((), 1))) * u₀ (Sum.inl ((), 0))) = (1 / 2 : ℝ) := by
  intro σ₀ A₀ f u₀ d v
  have hC : witnessCurl ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 ((), 0)) ((), 1)
    simp [witnessCurl] at h01
  have hinv : A₀.IsInvertible := witnessMaxwell_isInvertible
  have hAu : A₀ u₀ = f := hinv.self_apply_inverse f
  have hAdj := isInvertible_adjoint_of_isInvertible hinv
  have hAv : A₀.adjoint v = d - u₀ := hAdj.1.self_apply_inverse (d - u₀)
  have hAdj_mat : A₀.adjoint =
      LinearMap.toContinuousLinearMap
        ((discretizedMaxwellBlock (cellConductivityMatrix σ₀) 1 witnessCurl 1)ᴴ.toEuclideanLin) :=
    by
    dsimp [A₀, maxwellCellForwardOp]
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hu_vals : u₀ (Sum.inl ((), 0)) = (-1 + Complex.I) / 2 ∧
      u₀ (Sum.inl ((), 1)) = 0 ∧ u₀ (Sum.inl ((), 2)) = 0 ∧
      u₀ (Sum.inr ((), 0)) = 0 ∧ u₀ (Sum.inr ((), 1)) = (1 + Complex.I) / 2 ∧
      u₀ (Sum.inr ((), 2)) = 0 := by
    have hrow : ∀ p, (discretizedMaxwellBlock (cellConductivityMatrix σ₀) 1 witnessCurl 1 *ᵥ u₀) p =
        f p := fun p ↦ congrArg (fun z ↦ z p) hAu
    have h1 := hrow (Sum.inl ((), 0))
    have h2 := hrow (Sum.inl ((), 1))
    have h3 := hrow (Sum.inl ((), 2))
    have h4 := hrow (Sum.inr ((), 0))
    have h5 := hrow (Sum.inr ((), 1))
    have h6 := hrow (Sum.inr ((), 2))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_three, discretizedMaxwellBlock_inl_inl, discretizedMaxwellBlock_inl_inr,
      discretizedMaxwellBlock_inr_inl, discretizedMaxwellBlock_inr_inr,
      cellConductivityMatrix_apply, witnessCurl, σ₀, Matrix.one_apply, PiLp.single_apply, f]
      at h1 h2 h3 h4 h5 h6
    simp only [↓reduceIte, Matrix.of_apply, Fin.isValue, Complex.ofReal_one] at h1 h2 h3 h4 h5 h6
    norm_num at h1 h2 h3 h4 h5 h6
    rw [Complex.ext_iff] at h1 h2 h3 h4 h5 h6
    simp at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply Complex.ext <;> simp <;> linarith
  have hv_vals : v (Sum.inl ((), 0)) = 0 ∧ v (Sum.inl ((), 1)) = (1 - Complex.I) / 2 := by
    have hd_sub : d - u₀ = Complex.I • EuclideanSpace.single (Sum.inl ((), 1)) (1 : ℂ) := by
      simp [d]
    rw [hAdj_mat, hd_sub] at hAv
    have hrow : ∀ p,
        ((discretizedMaxwellBlock (cellConductivityMatrix σ₀) 1 witnessCurl 1)ᴴ *ᵥ v) p =
          (Complex.I • EuclideanSpace.single (Sum.inl ((), 1)) (1 : ℂ)) p :=
      fun p ↦ congrArg (fun z ↦ z p) hAv
    have h1 := hrow (Sum.inl ((), 0))
    have h2 := hrow (Sum.inl ((), 1))
    have h4 := hrow (Sum.inr ((), 0))
    have h5 := hrow (Sum.inr ((), 1))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, discretizedMaxwellBlock_inl_inl,
      discretizedMaxwellBlock_inl_inr, discretizedMaxwellBlock_inr_inl,
      discretizedMaxwellBlock_inr_inr, cellConductivityMatrix_apply, witnessCurl, σ₀,
      Matrix.one_apply, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
      at h1 h2 h4 h5
    norm_num [Complex.star_def] at h1 h2 h4 h5
    rw [Complex.ext_iff] at h1 h2 h4 h5
    simp at h1 h2 h4 h5
    refine ⟨?_, ?_⟩ <;>
      apply Complex.ext <;> simp <;> linarith
  have hu_ne : u₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z ↦ z (Sum.inl ((), 0))) h0
    rw [hu_vals.1] at this
    have hre := congrArg Complex.re this; norm_num at hre
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z ↦ z (Sum.inl ((), 1))) h0
    rw [hv_vals.2] at this
    have hre := congrArg Complex.re this; norm_num at hre
  refine ⟨hC, hinv, hu_ne, hv_ne, ?_⟩
  rw [hv_vals.2, hu_vals.1]
  have hst : star ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 := by
    rw [Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
    ring
  rw [hst]
  have hprod : ((1 + Complex.I) / 2) * ((-1 + Complex.I) / 2) = (-1 / 2 : ℂ) := by
    calc ((1 + Complex.I) / 2) * ((-1 + Complex.I) / 2)
        = (-1 + Complex.I ^ 2) / 4 := by ring
      _ = (-1 / 2 : ℂ) := by rw [Complex.I_sq]; norm_num
  rw [hprod]
  norm_num

/-- **Source erratum witness #1 (`\label{eq:adj0}`, line 189)**: for complex weighting $W = i I$,
the real transpose formula $R^{\mathrm{T}} W^{\mathrm{T}} W (d - R u)$ differs from the true
Hilbert-space adjoint $R^\dagger W^\dagger W (d - R u)$. -/
theorem erratum_adj0_complex_transpose_ne_conjTranspose :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let d : Fin 2 → ℂ := 0
    let u : Fin 2 → ℂ := ![1, 0]
    (Rᵀ * Wᵀ * W) *ᵥ (d - R *ᵥ u) ≠ (Rᴴ * Wᴴ * W) *ᵥ (d - R *ᵥ u) := by
  intro W R d u h
  have h0 := congr_fun h 0
  simp [W, R, d, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

/-- **Source erratum witness #2 (`\label{eq:gradsigmaij}`, line 206)**: on the coupled invertible
Maxwell witness from `exists_nontrivial_adjointSensitivity_witness`, the true sensitivity
$\partial \phi_d / \partial \sigma_{1,0} = -\Re(\underline{\bar{E}}_1 E_0)$ equals $1/2$, whereas
the paper's index-swapped expression $-\Re(\underline{\bar{E}}_0 E_1)$ equals $0$. -/
theorem erratum_gradsigmaij_index_swap :
    let σ₀ : Unit → Mat3R := fun _ ↦ 1
    let A₀ := maxwellCellForwardOp witnessCurl 1 1 σ₀
    let f : EuclideanSpace ℂ ((Unit × Fin 3) ⊕ (Unit × Fin 3)) :=
      EuclideanSpace.single (Sum.inl ((), 0)) 1
    let u₀ := A₀.inverse f
    let d : EuclideanSpace ℂ ((Unit × Fin 3) ⊕ (Unit × Fin 3)) :=
      u₀ + Complex.I • EuclideanSpace.single (Sum.inl ((), 1)) 1
    let v := A₀.adjoint.inverse (d - u₀)
    (-Complex.re (star (v (Sum.inl ((), 1))) * u₀ (Sum.inl ((), 0)))) ≠
      (-Complex.re (star (v (Sum.inl ((), 0))) * u₀ (Sum.inl ((), 1)))) := by
  intro σ₀ A₀ f u₀ d v
  obtain ⟨_, _, _, _, htrue⟩ := exists_nontrivial_adjointSensitivity_witness
  have hsw : -Complex.re (star (v (Sum.inl ((), 0))) * u₀ (Sum.inl ((), 1))) = 0 := by
    have hinv : A₀.IsInvertible := witnessMaxwell_isInvertible
    have hAu : A₀ u₀ = f := hinv.self_apply_inverse f
    have hrow : ∀ p, (discretizedMaxwellBlock (cellConductivityMatrix σ₀) 1 witnessCurl 1 *ᵥ u₀) p =
        f p := fun p ↦ congrArg (fun z ↦ z p) hAu
    have h2 := hrow (Sum.inl ((), 1))
    have h4 := hrow (Sum.inr ((), 0))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_three, discretizedMaxwellBlock_inl_inl, discretizedMaxwellBlock_inl_inr,
      discretizedMaxwellBlock_inr_inl, discretizedMaxwellBlock_inr_inr,
      cellConductivityMatrix_apply, witnessCurl, σ₀, Matrix.one_apply, PiLp.single_apply, f]
      at h2 h4
    norm_num at h2 h4
    rw [Complex.ext_iff] at h2 h4
    simp at h2 h4
    have hu1 : u₀ (Sum.inl ((), 1)) = 0 := by
      apply Complex.ext <;> simp <;> linarith
    simp [hu1]
  linarith [htrue, hsw]

/-- **Source erratum witness #3 (`\label{eq:adj2}`, lines 231–236)**: for an electric-only residual
$\delta d_E = (-1, 0, 0) \ne 0$, $\delta d_H = 0$ on $X = [0, 1]^3$ with $\sigma = I_3, \mu = I_3,
\omega = \omega_0 = 1$, the constant field $\overline{\underline{E}} = (1, 0, 0),
\overline{\underline{H}} = 0$ solves both `SatisfiesAdjointMaxwellConj` and the repaired
`SatisfiesAdjointMittet`, while the literal right-hand side of `\label{eq:adj2}` with $\delta d_E$
and $\delta d_H$ swapped fails Faraday's law. -/
theorem erratum_adj2_residual_swap :
    let X : Set Vec3R := Set.Icc (0 : Vec3R) 1
    let σ : Vec3R → Mat3R := fun _ ↦ 1
    let μ : Vec3R → Mat3R := fun _ ↦ 1
    let δdE : Vec3R → Vec3C := fun _ ↦ ![-1, 0, 0]
    let δdH : Vec3R → Vec3C := 0
    let Ebar : Vec3R → Vec3C := fun _ ↦ ![1, 0, 0]
    let Hbar : Vec3R → Vec3C := 0
    SatisfiesAdjointMaxwellConj X σ μ δdE δdH 1 Ebar Hbar ∧
      SatisfiesAdjointMittet X (fictitiousPermittivity 1 σ) μ δdE δdH 1 1 Ebar
        (fun x ↦ mittetMagneticScale 1 1 • Hbar x) ∧
      ¬ (∀ x ∈ X, curl3DC Ebar x + (-Complex.I * fictitiousFrequency 1 1) •
          (realToComplexMat (μ x) *ᵥ (mittetMagneticScale 1 1 • Hbar x)) = star (δdE x)) := by
  intro X σ μ δdE δdH Ebar Hbar
  have hconj : SatisfiesAdjointMaxwellConj X σ μ δdE δdH 1 Ebar Hbar := by
    intro x _
    refine ⟨?_, ?_⟩
    · simp [Ebar, Hbar, δdH, curl3DC_const]
    · ext i; fin_cases i <;> simp [Ebar, Hbar, δdE, σ]
  have hmit := (satisfiesAdjointMaxwellConj_iff_satisfiesAdjointMittet X σ μ δdE δdH
    zero_lt_one zero_lt_one Ebar Hbar (fun _ _ ↦ differentiableAt_const _)).mp hconj
  refine ⟨hconj, hmit, fun hbad ↦ ?_⟩
  have h0 := hbad 0 (Set.left_mem_Icc.mpr (fun _ ↦ zero_le_one))
  simp only [Ebar, Hbar, curl3DC_const, δdE] at h0
  have h00 := congr_fun h0 0
  norm_num at h00

end Witnesses

end Papers.arxiv_2211_16665
