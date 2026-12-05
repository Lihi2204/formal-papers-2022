module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Shared Definitions for Deforming the ODE/IM Correspondence with TTbar

Shared Wirtinger differential operators (`delZ`, `delZBar`), Pauli matrix generators built from
`TauCeti.pauli`, the modified sinh-Gordon potential `mShGPotential`, the ODE/IM cylinder
circumference parametrization `odeImVolume`, and the Schwarzian potential `schwarzianPot`.

## Main declarations

* `Papers.arxiv_2212_13957.delZ`, `Papers.arxiv_2212_13957.delZBar`: planar Wirtinger
  derivatives `∂_z` and `∂_{\bar z}` via `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`.
* `Papers.arxiv_2212_13957.sigma3`, `sigmaPlus`, `sigmaMinus`: Pauli matrix generators on
  `Matrix (Fin 2) (Fin 2) ℂ` built from `TauCeti.pauli`.
* `Papers.arxiv_2212_13957.odeImVolume`: Gamma-ratio volume parametrization
  `2√π s^{α+1} Γ(1+1/(2α))/Γ(3/2+1/(2α))`.
* `Papers.arxiv_2212_13957.mShGPotential`: `p(z, s) = z^{2α} - s^{2α}`.
* `Papers.arxiv_2212_13957.schwarzianPot`, `schwarzianPotBar`: `(∂_z η)^2 - ∂_z^2 η` and its
  conjugate counterpart.
* `Papers.arxiv_2212_13957.ttbScaleParam`: the rescaled deformation parameter `τ`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), equations `\eqref{eqn:def:r}`,
`\eqref{p(z)}`, `\eqref{laxpair}`, `\eqref{eq:uu1}`, `\eqref{mR:z}`, and
`\eqref{eqn: real perturbation parameter}`.

## Formalization Notes

None.
-/

public section

open Complex Matrix TauCeti
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Wirtinger differential operators on ℂ -/

section Wirtinger

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The holomorphic Wirtinger derivative `∂_z f(z)` of `f : ℂ → W`. -/
noncomputable def delZ (f : ℂ → W) (z : ℂ) : W :=
  TauCeti.wirtingerDeriv f z 1

/-- The anti-holomorphic Wirtinger derivative `∂_{\bar z} f(z)` of `f : ℂ → W`. -/
noncomputable def delZBar (f : ℂ → W) (z : ℂ) : W :=
  TauCeti.conjWirtingerDeriv f z 1

lemma delZ_def (f : ℂ → W) (z : ℂ) :
    delZ f z = TauCeti.wirtingerDeriv f z 1 := by rfl

lemma delZBar_def (f : ℂ → W) (z : ℂ) :
    delZBar f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

lemma delZ_congr_nhds {f g : ℂ → W} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delZ f z = delZ g z := by
  simp only [delZ_def, h.wirtingerDeriv_eq]

lemma delZBar_congr_nhds {f g : ℂ → W} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delZBar f z = delZBar g z := by
  simp only [delZBar_def, h.conjWirtingerDeriv_eq]

lemma delZ_const (c : W) (z : ℂ) :
    delZ (fun _ ↦ c) z = 0 := by
  simp [delZ_def]

lemma delZBar_const (c : W) (z : ℂ) :
    delZBar (fun _ ↦ c) z = 0 := by
  simp [delZBar_def]

lemma delZ_add {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w + g w) z = delZ f z + delZ g z := by
  change TauCeti.wirtingerDeriv (f + g) z 1 = _
  rw [TauCeti.wirtingerDeriv_add hf hg]
  rfl

lemma delZBar_add {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w + g w) z = delZBar f z + delZBar g z := by
  change TauCeti.conjWirtingerDeriv (f + g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_add hf hg]
  rfl

lemma delZ_sub {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w - g w) z = delZ f z - delZ g z := by
  change TauCeti.wirtingerDeriv (f - g) z 1 = _
  rw [TauCeti.wirtingerDeriv_sub hf hg]
  rfl

lemma delZBar_sub {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w - g w) z = delZBar f z - delZBar g z := by
  change TauCeti.conjWirtingerDeriv (f - g) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]
  rfl

lemma delZ_neg (f : ℂ → W) (z : ℂ) :
    delZ (fun w ↦ -f w) z = -delZ f z := by
  change TauCeti.wirtingerDeriv (-f) z 1 = -TauCeti.wirtingerDeriv f z 1
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_neg, neg_apply]
  module

lemma delZBar_neg (f : ℂ → W) (z : ℂ) :
    delZBar (fun w ↦ -f w) z = -delZBar f z := by
  change TauCeti.conjWirtingerDeriv (-f) z 1 = -TauCeti.conjWirtingerDeriv f z 1
  simp only [TauCeti.conjWirtingerDeriv_apply, fderiv_neg, neg_apply]
  module

lemma delZ_const_smul (c : ℂ) (f : ℂ → W) (z : ℂ) :
    delZ (fun w ↦ c • f w) z = c • delZ f z := by
  change TauCeti.wirtingerDeriv (c • f) z 1 = c • TauCeti.wirtingerDeriv f z 1
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_const_smul_field c, Pi.smul_apply, smul_apply]
  module

lemma delZBar_const_smul (c : ℂ) (f : ℂ → W) (z : ℂ) :
    delZBar (fun w ↦ c • f w) z = c • delZBar f z := by
  change TauCeti.conjWirtingerDeriv (c • f) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_const_smul c]
  rfl

lemma delZ_smul {c : ℂ → ℂ} {f : ℂ → W} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    delZ (fun w ↦ c w • f w) z = c z • delZ f z + delZ c z • f z := by
  simpa [delZ_def] using TauCeti.wirtingerDeriv_smul_apply hc hf 1

lemma delZBar_smul {c : ℂ → ℂ} {f : ℂ → W} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    delZBar (fun w ↦ c w • f w) z = c z • delZBar f z + delZBar c z • f z := by
  simpa [delZBar_def] using TauCeti.conjWirtingerDeriv_smul_apply hc hf 1

lemma delZ_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZ (fun w ↦ f w * g w) z = f z * delZ g z + delZ f z * g z := by
  simpa [smul_eq_mul] using delZ_smul hf hg

lemma delZBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delZBar (fun w ↦ f w * g w) z = f z * delZBar g z + delZBar f z * g z := by
  simpa [smul_eq_mul] using delZBar_smul hf hg

lemma delZ_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    delZ (fun w ↦ c * f w) z = c * delZ f z := by
  simpa [smul_eq_mul] using delZ_const_smul c f z

lemma delZBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    delZBar (fun w ↦ c * f w) z = c * delZBar f z := by
  simpa [smul_eq_mul] using delZBar_const_smul c f z

lemma delZ_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    delZ f z = deriv f z := by
  rw [delZ_def, hf.wirtingerDeriv_eq_fderiv, deriv]

lemma delZBar_of_differentiableAt_complex {f : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    delZBar f z = 0 := by
  rw [delZBar_def, hf.conjWirtingerDeriv_eq_zero]
  rfl

lemma delZ_comp_conj_complex {f : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) :
    delZ (fun w ↦ f (conj w)) z = 0 := by
  have hchain := (hf.hasFDerivAt.restrictScalars ℝ).comp z conjCLE.hasFDerivAt
  rw [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ f (conj w)) z = _ from hchain.fderiv]
  have hI1 : (I • (1 : ℂ)) = I := by simp
  simp only [hI1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_one, conj_I, ContinuousLinearMap.coe_restrictScalars']
  have hlin : (fderiv ℂ f (conj z)) (-I) = -(I • fderiv ℂ f (conj z) 1) := by
    have h := (fderiv ℂ f (conj z)).map_smul (-I : ℂ) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h
    rw [h, neg_smul]
  have hI2 : I • (fderiv ℂ f (conj z)) (-I) = fderiv ℂ f (conj z) 1 := by
    rw [hlin, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [hI2]
  module

lemma delZBar_comp_conj_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) :
    delZBar (fun w ↦ f (conj w)) z = deriv f (conj z) := by
  have hchain := (hf.hasFDerivAt.restrictScalars ℝ).comp z conjCLE.hasFDerivAt
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ f (conj w)) z = _ from hchain.fderiv]
  have hI1 : (I • (1 : ℂ)) = I := by simp
  simp only [hI1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_one, conj_I, ContinuousLinearMap.coe_restrictScalars']
  have hlin : (fderiv ℂ f (conj z)) (-I) = -I * fderiv ℂ f (conj z) 1 := by
    have h := (fderiv ℂ f (conj z)).map_smul (-I : ℂ) (1 : ℂ)
    rwa [smul_eq_mul, mul_one] at h
  have hderiv : fderiv ℂ f (conj z) 1 = deriv f (conj z) := rfl
  rw [hlin, smul_eq_mul, smul_eq_mul, hderiv]
  ring_nf
  rw [I_sq]
  ring

lemma delZ_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZ (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * delZ f z := by
  have hcomp :=
    ((Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  rw [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ Complex.exp (f w)) z = _ from hcomp.fderiv,
    delZ_def, TauCeti.wirtingerDeriv_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

lemma delZBar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZBar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * delZBar f z := by
  have hcomp :=
    ((Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ Complex.exp (f w)) z = _ from hcomp.fderiv,
    delZBar_def, TauCeti.conjWirtingerDeriv_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

lemma delZ_cexp_neg {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZ (fun w ↦ Complex.exp (-f w)) z = -Complex.exp (-f z) * delZ f z := by
  have h : delZ (fun w ↦ Complex.exp (-f w)) z =
      Complex.exp (-f z) * delZ (fun w ↦ -f w) z := delZ_cexp hf.neg
  rw [h, delZ_neg]
  ring

lemma delZBar_cexp_neg {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZBar (fun w ↦ Complex.exp (-f w)) z = -Complex.exp (-f z) * delZBar f z := by
  have h : delZBar (fun w ↦ Complex.exp (-f w)) z =
      Complex.exp (-f z) * delZBar (fun w ↦ -f w) z := delZBar_cexp hf.neg
  rw [h, delZBar_neg]
  ring

lemma delZ_sq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZ (fun w ↦ (f w) ^ 2) z = 2 * f z * delZ f z := by
  have h := delZ_mul hf hf
  have heq : (fun w ↦ (f w) ^ 2) = (fun w ↦ f w * f w) := by ext w; ring
  rw [heq, h]
  ring

lemma delZBar_sq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    delZBar (fun w ↦ (f w) ^ 2) z = 2 * f z * delZBar f z := by
  have h := delZBar_mul hf hf
  have heq : (fun w ↦ (f w) ^ 2) = (fun w ↦ f w * f w) := by ext w; ring
  rw [heq, h]
  ring

lemma delZ_delZBar_comm {f : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    delZBar (fun w ↦ delZ f w) z = delZ (fun w ↦ delZBar f w) z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd_w : HasFDerivAt (fun w ↦ delZ f w)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
    refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
      ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)).const_smul I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (.of_forall fun w ↦ by simp [delZ_def, TauCeti.wirtingerDeriv_apply]) |>.congr_fderiv ?_
    ext a
    simp
  have hfd_c := hf.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply, delZ_def, TauCeti.wirtingerDeriv_apply,
    hfd_w.fderiv]
  have hfd_c' : fderiv ℝ (fun w ↦ delZBar f w) z =
      (2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
        I • (fderiv ℝ (fderiv ℝ f) z).flip I) := by
    simpa [delZBar_def] using hfd_c.fderiv
  rw [hfd_c']
  have hI1 : (I • (1 : ℂ)) = I := by simp
  have hflip : fderiv ℝ (fderiv ℝ f) z I 1 = fderiv ℝ (fderiv ℝ f) z 1 I := hsymm I 1
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.flip_apply, hI1, hflip]
  module

lemma delZ_comp_holomorphic {f : ℂ → W} {g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℂ g z) :
    delZ (fun w ↦ f (g w)) z = deriv g z • delZ f (g z) := by
  have hcomp := hf.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  rw [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ f (g w)) z = _ from hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have hI1 : (I • (1 : ℂ)) = I := by simp
  have h1 : (fderiv ℂ g z) 1 = deriv g z := rfl
  have hI : (fderiv ℂ g z) I = I * deriv g z := by
    have h := (fderiv ℂ g z).map_smul I (1 : ℂ)
    rwa [hI1, smul_eq_mul, h1] at h
  rw [hI1, h1, hI,
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (g z) (deriv g z),
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (g z) (I * deriv g z),
    delZ_def, map_mul, conj_I]
  have hinner :
      (deriv g z • TauCeti.wirtingerDeriv f (g z) 1 +
          conj (deriv g z) • TauCeti.conjWirtingerDeriv f (g z) 1) -
        I • ((I * deriv g z) • TauCeti.wirtingerDeriv f (g z) 1 +
          (-I * conj (deriv g z)) • TauCeti.conjWirtingerDeriv f (g z) 1) =
      (2 : ℂ) • (deriv g z • TauCeti.wirtingerDeriv f (g z) 1) := by
    rw [smul_add, smul_smul, smul_smul,
      show I * (I * deriv g z) = -deriv g z by ring_nf; rw [I_sq]; ring,
      show I * (-I * conj (deriv g z)) = conj (deriv g z) by ring_nf; rw [I_sq]; ring,
      neg_smul]
    module
  rw [hinner, smul_smul]
  norm_num

lemma delZBar_comp_holomorphic {f : ℂ → W} {g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℂ g z) :
    delZBar (fun w ↦ f (g w)) z = conj (deriv g z) • delZBar f (g z) := by
  have hcomp := hf.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ f (g w)) z = _ from hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have hI1 : (I • (1 : ℂ)) = I := by simp
  have h1 : (fderiv ℂ g z) 1 = deriv g z := rfl
  have hI : (fderiv ℂ g z) I = I * deriv g z := by
    have h := (fderiv ℂ g z).map_smul I (1 : ℂ)
    rwa [hI1, smul_eq_mul, h1] at h
  rw [hI1, h1, hI,
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (g z) (deriv g z),
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) (g z) (I * deriv g z),
    delZBar_def, map_mul, conj_I]
  have hinner :
      (deriv g z • TauCeti.wirtingerDeriv f (g z) 1 +
          conj (deriv g z) • TauCeti.conjWirtingerDeriv f (g z) 1) +
        I • ((I * deriv g z) • TauCeti.wirtingerDeriv f (g z) 1 +
          (-I * conj (deriv g z)) • TauCeti.conjWirtingerDeriv f (g z) 1) =
      (2 : ℂ) • (conj (deriv g z) • TauCeti.conjWirtingerDeriv f (g z) 1) := by
    rw [smul_add, smul_smul, smul_smul,
      show I * (I * deriv g z) = -deriv g z by ring_nf; rw [I_sq]; ring,
      show I * (-I * conj (deriv g z)) = conj (deriv g z) by ring_nf; rw [I_sq]; ring,
      neg_smul]
    module
  rw [hinner, smul_smul]
  norm_num

lemma differentiableAt_delZ_of_contDiffAt {f : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun w ↦ delZ f w) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.clm_apply (differentiableAt_const (1 : ℂ))).sub
    ((hD.clm_apply (differentiableAt_const I)).const_smul I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  simp [delZ_def, TauCeti.wirtingerDeriv_apply]

lemma differentiableAt_delZBar_of_contDiffAt {f : ℂ → W} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun w ↦ delZBar f w) z :=
  (hf.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)).differentiableAt

end Wirtinger

/-! ### Pauli matrices via `TauCeti.pauli` -/

section Pauli

/-- The diagonal Pauli matrix `σ³ = diag(1, -1)` via `TauCeti.pauli`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- The raising Pauli matrix `σ⁺ = (σ¹ + i σ²)/2` via `TauCeti.pauli`. -/
noncomputable def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (TauCeti.pauli ![1, 0, 0] + I • TauCeti.pauli ![0, 1, 0])

/-- The lowering Pauli matrix `σ⁻ = (σ¹ - i σ²)/2` via `TauCeti.pauli`. -/
noncomputable def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (TauCeti.pauli ![1, 0, 0] - I • TauCeti.pauli ![0, 1, 0])

lemma sigma3_def : sigma3 = TauCeti.pauli ![0, 0, 1] := by rfl

lemma sigmaPlus_def :
    sigmaPlus = (2 : ℂ)⁻¹ • (TauCeti.pauli ![1, 0, 0] + I • TauCeti.pauli ![0, 1, 0]) := by rfl

lemma sigmaMinus_def :
    sigmaMinus = (2 : ℂ)⁻¹ • (TauCeti.pauli ![1, 0, 0] - I • TauCeti.pauli ![0, 1, 0]) := by rfl

@[simp]
lemma sigma3_apply : sigma3 = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma3_def, TauCeti.pauli_apply]

@[simp]
lemma sigmaPlus_apply : sigmaPlus = !![(0 : ℂ), 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaPlus_def, TauCeti.pauli_apply]; norm_num

@[simp]
lemma sigmaMinus_apply : sigmaMinus = !![(0 : ℂ), 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaMinus_def, TauCeti.pauli_apply]; norm_num

lemma sigma3_sq : sigma3 * sigma3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaPlus_sq : sigmaPlus * sigmaPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaMinus_sq : sigmaMinus * sigmaMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigma3_mul_sigmaPlus : sigma3 * sigmaPlus = sigmaPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaPlus_mul_sigma3 : sigmaPlus * sigma3 = -sigmaPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigma3_mul_sigmaMinus : sigma3 * sigmaMinus = -sigmaMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaMinus_mul_sigma3 : sigmaMinus * sigma3 = sigmaMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaPlus_mul_sigmaMinus :
    sigmaPlus * sigmaMinus = !![(1 : ℂ), 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sigmaMinus_mul_sigmaPlus :
    sigmaMinus * sigmaPlus = !![(0 : ℂ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma comm_sigma3_sigmaPlus :
    sigma3 * sigmaPlus - sigmaPlus * sigma3 = (2 : ℂ) • sigmaPlus := by
  rw [sigma3_mul_sigmaPlus, sigmaPlus_mul_sigma3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

lemma comm_sigma3_sigmaMinus :
    sigma3 * sigmaMinus - sigmaMinus * sigma3 = (-2 : ℂ) • sigmaMinus := by
  rw [sigma3_mul_sigmaMinus, sigmaMinus_mul_sigma3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

lemma comm_sigmaPlus_sigmaMinus :
    sigmaPlus * sigmaMinus - sigmaMinus * sigmaPlus = sigma3 := by
  rw [sigmaPlus_mul_sigmaMinus, sigmaMinus_mul_sigmaPlus]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Pauli

/-! ### Core ODE/IM parameters and potentials -/

section CoreObjects

/-- The dimensionless ODE/IM volume parametrization
`2 * √π * s ^ (α + 1) * Γ(1 + 1 / (2 * α)) / Γ(3 / 2 + 1 / (2 * α))`. -/
noncomputable def odeImVolume (α s : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * s ^ (α + 1) * Real.Gamma (1 + 1 / (2 * α)) /
    Real.Gamma (3 / 2 + 1 / (2 * α))

lemma odeImVolume_def (α s : ℝ) :
    odeImVolume α s =
      2 * Real.sqrt Real.pi * s ^ (α + 1) * Real.Gamma (1 + 1 / (2 * α)) /
        Real.Gamma (3 / 2 + 1 / (2 * α)) := by
  rfl

lemma odeImVolume_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    0 < odeImVolume α s := by
  rw [odeImVolume_def]
  have h1 : 0 < 1 + 1 / (2 * α) := by positivity
  have h2 : 0 < 3 / 2 + 1 / (2 * α) := by positivity
  have hg1 : 0 < Real.Gamma (1 + 1 / (2 * α)) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (3 / 2 + 1 / (2 * α)) := Real.Gamma_pos_of_pos h2
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow : 0 < s ^ (α + 1) := Real.rpow_pos_of_pos hs (α + 1)
  positivity

/-- The modified sinh-Gordon potential function `p(z, s) = z ^ (2 * α) - s ^ (2 * α)`. -/
noncomputable def mShGPotential (α s : ℝ) (z : ℂ) : ℂ :=
  z ^ (2 * α : ℂ) - (s : ℂ) ^ (2 * α : ℂ)

lemma mShGPotential_def (α s : ℝ) (z : ℂ) :
    mShGPotential α s z = z ^ (2 * α : ℂ) - (s : ℂ) ^ (2 * α : ℂ) := by
  rfl

lemma mShGPotential_conj (α : ℝ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    mShGPotential α s (conj z) = conj (mShGPotential α s z) := by
  rw [mShGPotential_def, mShGPotential_def, map_sub]
  have harg : z.arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    rcases Complex.mem_slitPlane_iff.mp hz with h | h
    · exact fun ⟨h1, _⟩ ↦ by linarith
    · exact fun ⟨_, h2⟩ ↦ h h2
  have hpow1 : (conj z) ^ (2 * (α : ℂ)) = conj (z ^ (2 * (α : ℂ))) := by
    have hc := Complex.cpow_conj z (2 * (α : ℂ)) harg
    have h2 : conj (2 * (α : ℂ)) = 2 * (α : ℂ) := by
      rw [map_mul, conj_ofReal, map_ofNat]
    rw [h2] at hc
    simpa using (congrArg conj hc).symm
  have hpow2 : (s : ℂ) ^ (2 * (α : ℂ)) = conj ((s : ℂ) ^ (2 * (α : ℂ))) := by
    have h2 : (2 * (α : ℂ)) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, ← Complex.ofReal_cpow hs (2 * α), Complex.conj_ofReal]
  rw [hpow1, ← hpow2]

lemma differentiableAt_mShGPotential (α s : ℝ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (mShGPotential α s) z := by
  change DifferentiableAt ℂ (fun w ↦ w ^ (2 * α : ℂ) - (s : ℂ) ^ (2 * α : ℂ)) z
  exact (DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _) hz).sub
    (differentiableAt_const _)

lemma deriv_mShGPotential (α s : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (mShGPotential α s) z = (2 * α : ℂ) * z ^ ((2 * α - 1 : ℝ) : ℂ) := by
  have hfd : HasDerivAt (fun w : ℂ ↦ w ^ (2 * α : ℂ) - (s : ℂ) ^ (2 * α : ℂ))
      ((2 * α : ℂ) * z ^ ((2 * α : ℂ) - 1)) z := by
    have h1 := HasDerivAt.cpow (hasDerivAt_id z) (hasDerivAt_const z (2 * α : ℂ)) hz
    simpa using h1.fun_sub (hasDerivAt_const z ((s : ℂ) ^ (2 * α : ℂ)))
  have hder : deriv (mShGPotential α s) z = (2 * α : ℂ) * z ^ ((2 * α : ℂ) - 1) :=
    hfd.deriv
  rw [hder]
  congr 2
  push_cast
  ring

/-- The Schwarzian-type potential `u(z) = (∂_z η)^2 - ∂_z^2 η` of a field `η : ℂ → ℂ`. -/
noncomputable def schwarzianPot (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  (delZ η z) ^ 2 - delZ (fun w ↦ delZ η w) z

/-- The anti-holomorphic Schwarzian-type potential
`\bar u(z) = (∂_{\bar z} η)^2 - ∂_{\bar z}^2 η`. -/
noncomputable def schwarzianPotBar (η : ℂ → ℂ) (z : ℂ) : ℂ :=
  (delZBar η z) ^ 2 - delZBar (fun w ↦ delZBar η w) z

lemma schwarzianPot_def (η : ℂ → ℂ) (z : ℂ) :
    schwarzianPot η z = (delZ η z) ^ 2 - delZ (fun w ↦ delZ η w) z := by rfl

lemma schwarzianPotBar_def (η : ℂ → ℂ) (z : ℂ) :
    schwarzianPotBar η z = (delZBar η z) ^ 2 - delZBar (fun w ↦ delZBar η w) z := by rfl

/-- The rescaled classical TTbar deformation parameter
`τ = -8 / (M^2 * tan(π / (2 * α))) * t`. -/
noncomputable def ttbScaleParam (α M t : ℝ) : ℝ :=
  -8 / (M ^ 2 * Real.tan (Real.pi / (2 * α))) * t

lemma ttbScaleParam_def (α M t : ℝ) :
    ttbScaleParam α M t = -8 / (M ^ 2 * Real.tan (Real.pi / (2 * α))) * t := by rfl

end CoreObjects

end Papers.arxiv_2212_13957
