module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Planar Green's Third Identity on Simple Closed AC Jordan Domains

Internal boundary-element Green's third identity infrastructure supporting `arXiv:2208.10443v4`
(`test225.tex`, Section 2.1 `\label{thm:green3}`), built on
`PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel` and `TauCeti.Analysis.Green.Jordan`.
All declarations live in `namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Euclidean–complex linear isometry and normal-speed factorization**:
  `toComplexLinearIsometryEquiv`, `deriv_toComplex_comp`, `fderiv_comp_toComplex_symm`,
  `toComplex_clockwiseRot2D`, `curveSpeed_smul_outerUnitNormalParam`.
* **Planar Green's third identity on simple closed AC Jordan domains**:
  `greenBoundaryFlux`, `greenBoundaryFlux_eq_fderiv_neg_I_mul`, `greenBoundaryFlux_toComplex_eq`,
  `integrableOn_planarNewtonianKernel_mul_laplacian`, `intervalIntegrable_greenBoundaryFlux`,
  `green_third_identity_jordan`.
* **Non-vacuity witnesses on the unit disk**:
  `green_third_identity_unitCircle_zero`, `green_third_identity_unitCircle_two`,
  `integral_greenBoundaryFlux_const_one_unitCircle_zero`,
  `integral_greenBoundaryFlux_const_one_unitCircle_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open BoundaryElement MeasureTheory Set
open scoped Topology

/-! ### Section 1: Bundled Euclidean–Complex Isometry and Normal-Speed Factorization -/

section IsometricBridge

/-- Bundled `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` whose forward
map is `BoundaryElement.toComplex`. -/
noncomputable def toComplexLinearIsometryEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun := toComplex
  invFun z := !₂[z.re, z.im]
  map_add' := toComplex_add
  map_smul' := toComplex_smul
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' := norm_toComplex

/-- Definitional forward evaluation of `toComplexLinearIsometryEquiv`. -/
theorem toComplexLinearIsometryEquiv_def (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv x = toComplex x := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv x = toComplex x := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_symm_apply_zero (z : ℂ) :
    toComplexLinearIsometryEquiv.symm z 0 = z.re := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_symm_apply_one (z : ℂ) :
    toComplexLinearIsometryEquiv.symm z 1 = z.im := rfl

@[simp, grind =]
theorem toComplex_symm_apply (z : ℂ) :
    toComplex (toComplexLinearIsometryEquiv.symm z) = z :=
  toComplexLinearIsometryEquiv.apply_symm_apply z

@[simp, grind =]
theorem symm_toComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv.symm (toComplex x) = x :=
  toComplexLinearIsometryEquiv.symm_apply_apply x

/-- Unconditional derivative commutation for `BoundaryElement.toComplex`:
`(toComplex ∘ γ)'(t) = toComplex (γ'(t))` for every curve `γ` and parameter `t`. -/
theorem deriv_toComplex_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (toComplex ∘ γ) t = toComplex (deriv γ t) := by
  let e := toComplexLinearIsometryEquiv.toContinuousLinearEquiv
  by_cases hd : DifferentiableAt ℝ γ t
  · exact (((e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv)
  · have hd' : ¬ DifferentiableAt ℝ (toComplex ∘ γ) t := fun h ↦ by
      have hback := (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).differentiableAt.comp t h
      have heq : (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ (toComplex ∘ γ) = γ :=
        funext fun s ↦ symm_toComplex_apply (γ s)
      exact hd (heq ▸ hback)
    rw [deriv_zero_of_not_differentiableAt hd', deriv_zero_of_not_differentiableAt hd,
      toComplex_zero]

/-- Unconditional Fréchet-derivative bridge for scalar functions pulled back along
`toComplexLinearIsometryEquiv.symm`. -/
theorem fderiv_comp_toComplex_symm
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (y v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) (toComplex v) =
      fderiv ℝ φ y v := by
  let e := toComplexLinearIsometryEquiv.toContinuousLinearEquiv
  by_cases hd : DifferentiableAt ℝ φ y
  · have hd_ey : HasFDerivAt φ (fderiv ℝ φ y) (e.symm (e y)) := by
      rw [e.symm_apply_apply]
      exact hd.hasFDerivAt
    have h1 : HasFDerivAt (φ ∘ e.symm)
        ((fderiv ℝ φ y).comp (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (e y) :=
      hd_ey.comp (e y) (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt
    have heq : fderiv ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) =
        (fderiv ℝ φ y).comp (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := h1.fderiv
    rw [heq, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ φ y) (symm_toComplex_apply v)
  · have hd' : ¬ DifferentiableAt ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) :=
      fun h ↦ by
        have hback := h.comp y (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).differentiableAt
        have heq : (φ ∘ toComplexLinearIsometryEquiv.symm) ∘
            (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = φ :=
          funext fun w ↦ congrArg φ (symm_toComplex_apply w)
        exact hd (heq ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Clockwise $90^\circ$ rotation on `EuclideanSpace ℝ (Fin 2)` corresponds to multiplication by
`-Complex.I` under `BoundaryElement.toComplex`. -/
theorem toComplex_clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (clockwiseRot2D v) = -Complex.I * toComplex v := by
  apply Complex.ext <;> simp

/-- Scaling the outer unit normal by the curve speed recovers `clockwiseRot2D` unconditionally. -/
theorem curveSpeed_smul_outerUnitNormalParam
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γDeriv t • outerUnitNormalParam γDeriv t = clockwiseRot2D (γDeriv t) := by
  rw [curveSpeed_def, outerUnitNormalParam_def, smul_smul]
  rcases eq_or_ne (γDeriv t) 0 with h0 | hne
  · rw [h0, norm_zero, zero_mul, zero_smul]
    ext i
    fin_cases i <;> simp
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]

end IsometricBridge

/-! ### Section 2: Planar Green's Third Identity on Simple Closed AC Jordan Domains -/

section GreenThirdIdentityCore

/-- The unnormalized boundary Green flux integrand in the `TauCeti.planarNewtonianKernel`
sign convention. -/
noncomputable def greenBoundaryFlux (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) : ℝ :=
  (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
      φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
    (deriv γ t).im -
  (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
      φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
    (deriv γ t).re

/-- Definitional expansion of `greenBoundaryFlux`. -/
theorem greenBoundaryFlux_def (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := rfl

@[simp, grind =]
theorem greenBoundaryFlux_apply (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := rfl

private lemma clm_apply_neg_I_mul (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L (-Complex.I * w) = L 1 * w.im - L Complex.I * w.re := by
  have hw : -Complex.I * w = w.im • (1 : ℂ) - w.re • Complex.I := by apply Complex.ext <;> simp
  rw [hw, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Directional Fréchet-derivative form of `greenBoundaryFlux` along `-Complex.I * deriv γ t`. -/
theorem greenBoundaryFlux_eq_fderiv_neg_I_mul
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      TauCeti.planarNewtonianKernel (x - γ t) *
          fderiv ℝ φ (γ t) (-Complex.I * deriv γ t) -
        φ (γ t) *
          fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t)
            (-Complex.I * deriv γ t) := by
  rw [greenBoundaryFlux_def, clm_apply_neg_I_mul, clm_apply_neg_I_mul]
  ring

/-- Euclidean bridge expressing `greenBoundaryFlux` under `BoundaryElement.toComplex`. -/
theorem greenBoundaryFlux_toComplex_eq
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ_E : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    greenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex ∘ γ_E) (toComplex x) t =
      (singleLayerKernel x (γ_E t) *
          fderiv ℝ φ (γ_E t) (outerUnitNormalParam (deriv γ_E) t) -
        φ (γ_E t) *
          doubleLayerKernel x (γ_E t) (outerUnitNormalParam (deriv γ_E) t)) *
        curveSpeed (deriv γ_E) t := by
  rw [greenBoundaryFlux_eq_fderiv_neg_I_mul]
  have hrot : -Complex.I * deriv (toComplex ∘ γ_E) t =
      curveSpeed (deriv γ_E) t • toComplex (outerUnitNormalParam (deriv γ_E) t) := by
    rw [deriv_toComplex_comp, ← toComplex_clockwiseRot2D, ← curveSpeed_smul_outerUnitNormalParam,
      toComplex_smul]
  rw [hrot, Function.comp_apply, Function.comp_apply, symm_toComplex_apply,
    ← singleLayerKernel_eq_planarNewtonianKernel, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_comp_toComplex_symm, ← doubleLayerKernel_eq_fderiv_planarNewtonianKernel]
  ring

private noncomputable abbrev greenFluxX (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z 1 - φ z * fderiv ℝ ψ z 1

private noncomputable abbrev greenFluxY (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z Complex.I - φ z * fderiv ℝ ψ z Complex.I

private lemma contDiffAt_greenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ContDiffAt ℝ 1 (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z := by
  have hφ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ φ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hψ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ ψ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hψ.fderiv_right (m := 1) (by norm_num))
  exact ((hψ.of_le (by norm_num)).mul hφ').sub ((hφ.of_le (by norm_num)).mul hψ')

private lemma fderiv_greenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z v =
      ψ z * fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v -
        φ z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z v := by
  have hdφ : DifferentiableAt ℝ φ z := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ z := hψ.differentiableAt (by norm_num)
  have hdφ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hdψ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ ψ w v) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h1 := ((hdψ.hasFDerivAt.mul hdφ'.hasFDerivAt).sub
    (hdφ.hasFDerivAt.mul hdψ'.hasFDerivAt)).fderiv
  change fderiv ℝ ((ψ * fun w ↦ fderiv ℝ φ w v) - φ * fun w ↦ fderiv ℝ ψ w v) z v = _
  rw [h1]
  simp only [FunLike.coe_sub, Pi.sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma div_greenFlux_eq {φ ψ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (greenFluxX φ ψ) z 1 + fderiv ℝ (greenFluxY φ ψ) z Complex.I =
      ψ z * Laplacian.laplacian φ z - φ z * Laplacian.laplacian ψ z := by
  have hdφ1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_greenFlux_coord 1 hφ hψ, fderiv_greenFlux_coord Complex.I hφ hψ,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdφ1,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdψ1]
  ring

private lemma contDiffAt_planarNewtonianKernel_x_sub {x z : ℂ} (hz : z ≠ x) :
    ContDiffAt ℝ 2 (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.contDiffAt_planarNewtonianKernel_sub hz

private lemma laplacian_planarNewtonianKernel_x_sub {x z : ℂ} :
    Laplacian.laplacian (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z = 0 := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.laplacian_planarNewtonianKernel_sub

private lemma cutoff_fundamental_solution_on_domain
    {U D : Set ℂ} {φ : ℂ → ℝ} {x : ℂ} {R : ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hxD : x ∈ D) (hR : 0 < R) (hclosedBallD : Metric.closedBall x R ⊆ D) :
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    ContDiff ℝ 2 φ₁ ∧
      IntegrableOn
        (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) D ∧
      (∫ z in D, TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) = -φ x := by
  intro c φ₁
  have hclosedBallU : Metric.closedBall x R ⊆ U := hclosedBallD.trans hDU
  have hφ₁_contDiff : ContDiff ℝ 2 φ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · have hev : φ₁ =ᶠ[𝓝 z] fun w ↦ c w * φ w := by
        filter_upwards [hU.mem_nhds hzU] with w hw
        exact Set.indicator_of_mem hw _
      exact (c.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hzU))).congr_of_eventuallyEq hev
    · have hz_not_cb : z ∉ Metric.closedBall x R := fun hcb ↦ hzU (hclosedBallU hcb)
      have hev : φ₁ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_not_cb] with w hw
        have hcz : c w = 0 := c.zero_of_le_dist (le_of_lt (by
          simpa [Metric.mem_closedBall, not_le] using hw))
        simp [φ₁, hcz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ₁_supp_sub : Function.support φ₁ ⊆ Metric.closedBall x R := by
    intro z hz
    by_contra hnot
    have hcz : c z = 0 := c.zero_of_le_dist (le_of_lt (by
      simpa [Metric.mem_closedBall, not_le] using hnot))
    exact hz (by simp [φ₁, hcz])
  have hφ₁_compact : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) hφ₁_supp_sub
  have hφ₁_int_all : Integrable fun z ↦
      TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z := by
    refine (TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub
      hφ₁_contDiff hφ₁_compact x).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm]
  refine ⟨hφ₁_contDiff, hφ₁_int_all.integrableOn, ?_⟩
  have htsupp_lap : tsupport (Laplacian.laplacian φ₁) ⊆ D :=
    (TauCeti.tsupport_laplacian_subset φ₁).trans
      ((Metric.isClosed_closedBall.closure_subset_iff.mpr hφ₁_supp_sub).trans hclosedBallD)
  have hset_eq :
      (∫ z in D, TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) =
        ∫ z, Laplacian.laplacian φ₁ z * TauCeti.planarNewtonianKernel (z - x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzD ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hzD (htsupp_lap hmem), mul_zero]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm])
  have hcx : c x = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
  rw [hset_eq,
    TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ₁_contDiff hφ₁_compact x]
  simp [φ₁, Set.indicator_of_mem (hDU hxD), hcx]

private lemma green_third_identity_jordan_interior
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hxD : x ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
          TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
        -φ x + (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ t in a..b, greenBoundaryFlux φ γ x t := by
  set C := γ '' uIcc a b
  set D := TauCeti.filledHull C \ C
  set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
  set ψ : ℂ → ℝ := fun w ↦ TauCeti.planarNewtonianKernel (x - w)
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  obtain ⟨ε, hε, hballD⟩ := Metric.isOpen_iff.mp hD_open x hxD
  set R := ε / 2
  have hR : 0 < R := half_pos hε
  have hclosedBallD : Metric.closedBall x R ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hballD
  let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
  let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
  obtain ⟨hφ₁_contDiff, hφ₁_intD, hφ₁_val⟩ :=
    cutoff_fundamental_solution_on_domain hU hDU hφ hxD hR hclosedBallD
  have hφ₂_zero_ball : ∀ w ∈ Metric.ball x (R / 2), φ₂ w = 0 := fun w hw ↦ by
    simp [φ₂, c.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  have hX₂Y₂_zero_ball : ∀ z ∈ Metric.ball x (R / 2),
      greenFluxX φ₂ ψ z = 0 ∧ greenFluxY φ₂ ψ z = 0 := fun z hz ↦ by
    have hev0 : φ₂ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hφ₂_zero_ball
    have hfd0 : fderiv ℝ φ₂ z = 0 := by rw [hev0.fderiv_eq]; simp
    simp [greenFluxX, greenFluxY, hfd0, hφ₂_zero_ball z hz]
  have hφ₂_contDiffAt : ∀ {z : ℂ}, z ∈ U → ContDiffAt ℝ 2 φ₂ z := fun {z} hzU ↦
    (contDiffAt_const.sub c.contDiffAt).mul (hφ.contDiffAt (hU.mem_nhds hzU))
  have hX₂_contDiffOn : ContDiffOn ℝ 1 (greenFluxX φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hX₂Y₂_zero_ball w hw).1)).contDiffWithinAt
    · exact (contDiffAt_greenFlux_coord 1 (hφ₂_contDiffAt hzU)
        (contDiffAt_planarNewtonianKernel_x_sub hzx)).contDiffWithinAt
  have hY₂_contDiffOn : ContDiffOn ℝ 1 (greenFluxY φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hX₂Y₂_zero_ball w hw).2)).contDiffWithinAt
    · exact (contDiffAt_greenFlux_coord Complex.I (hφ₂_contDiffAt hzU)
        (contDiffAt_planarNewtonianKernel_x_sub hzx)).contDiffWithinAt
  have hdiv₂ : ∀ z ∈ D,
      fderiv ℝ (greenFluxX φ₂ ψ) z 1 + fderiv ℝ (greenFluxY φ₂ ψ) z Complex.I =
        ψ z * Laplacian.laplacian φ₂ z := fun z hzD ↦ by
    by_cases hzx : z = x
    · subst hzx
      have hnhds : Metric.ball z (R / 2) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos)
      have hevX : greenFluxX φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hX₂Y₂_zero_ball w hw).1
      have hevY : greenFluxY φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hX₂Y₂_zero_ball w hw).2
      have hlap0 : Laplacian.laplacian φ₂ z = 0 := by
        simpa using (InnerProductSpace.laplacian_congr_nhds
          (Filter.mem_of_superset hnhds hφ₂_zero_ball)).self_of_nhds
      rw [hevX.fderiv_eq, hevY.fderiv_eq, hlap0]
      simp
    · rw [div_greenFlux_eq (hφ₂_contDiffAt (hDU hzD))
        (contDiffAt_planarNewtonianKernel_x_sub hzx),
        laplacian_planarNewtonianKernel_x_sub, mul_zero, sub_zero]
  have hgreen₂ := TauCeti.Green.green_ac_flux_jordan
    hab hγ hclosed hinj hU hregion hX₂_contDiffOn hY₂_contDiffOn
  have hbdy_eq : EqOn (greenBoundaryFlux φ₂ γ x) (greenBoundaryFlux φ γ x) (uIcc a b) :=
    fun t ht ↦ by
      have hγt_not_cb : γ t ∉ Metric.closedBall x R := fun hcb ↦ (hclosedBallD hcb).2 ⟨t, ht, rfl⟩
      have hev_φ₂ : φ₂ =ᶠ[𝓝 (γ t)] φ := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hγt_not_cb] with w hw
        have hcw : c w = 0 := c.zero_of_le_dist (le_of_lt (by
          simpa [Metric.mem_closedBall, not_le] using hw))
        simp [φ₂, hcw]
      simp only [greenBoundaryFlux_def, hev_φ₂.self_of_nhds, hev_φ₂.fderiv_eq]
  have hφ₂_intD : IntegrableOn (fun z ↦ ψ z * Laplacian.laplacian φ₂ z) D :=
    hgreen₂.2.1.congr_fun hdiv₂ hD_meas
  have hφ₂_val : (∫ z in D, ψ z * Laplacian.laplacian φ₂ z) =
      σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by
    have hflux_eq : (∫ t in a..b, greenBoundaryFlux φ₂ γ x t) =
        σ * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z := by
      have h := hgreen₂.2.2
      rw [setIntegral_congr_fun hD_meas hdiv₂] at h
      exact h
    calc (∫ z in D, ψ z * Laplacian.laplacian φ₂ z)
        = (σ * σ) * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z := by rw [hσsq, one_mul]
      _ = σ * (σ * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z) := mul_assoc _ _ _
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ₂ γ x t := by rw [← hflux_eq]
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by
        rw [intervalIntegral.integral_congr hbdy_eq]
  have hsum_D : ∀ z ∈ D,
      ψ z * Laplacian.laplacian φ₁ z + ψ z * Laplacian.laplacian φ₂ z =
        ψ z * Laplacian.laplacian φ z := fun z hzD ↦ by
    have hev_add : φ₁ + φ₂ =ᶠ[𝓝 z] φ := by
      filter_upwards [hU.mem_nhds (hDU hzD)] with w hw
      simp only [Pi.add_apply, φ₁, φ₂, Set.indicator_of_mem hw]
      ring
    have hlap_add : Laplacian.laplacian φ z =
        Laplacian.laplacian φ₁ z + Laplacian.laplacian φ₂ z := by
      rw [← (InnerProductSpace.laplacian_congr_nhds hev_add).self_of_nhds,
        hφ₁_contDiff.contDiffAt.laplacian_add (hφ₂_contDiffAt (hDU hzD))]
    rw [hlap_add, mul_add]
  refine ⟨hgreen₂.1.congr (hbdy_eq.mono uIoc_subset_uIcc),
    (hφ₁_intD.add hφ₂_intD).congr_fun hsum_D hD_meas, ?_⟩
  rw [← setIntegral_congr_fun hD_meas hsum_D, integral_add hφ₁_intD hφ₂_intD, hφ₁_val, hφ₂_val]

private theorem green_third_identity_jordan_combined
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
          TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
        -(TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
          (TauCeti.Contour.jordanSign γ a b : ℝ) *
            ∫ t in a..b, greenBoundaryFlux φ γ x t := by
  set C := γ '' uIcc a b
  set D := TauCeti.filledHull C \ C
  by_cases hxF : x ∈ TauCeti.filledHull C
  · have hxD : x ∈ D := ⟨hxF, hx⟩
    rw [Set.indicator_of_mem hxD]
    exact green_third_identity_jordan_interior hab hγ hclosed hinj hU hregion hφ hxD
  · have hxD : x ∉ D := fun h ↦ hxF h.1
    set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
    set ψ : ℂ → ℝ := fun w ↦ TauCeti.planarNewtonianKernel (x - w)
    have hD_meas : MeasurableSet D :=
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
        |>.measurableSet
    have hσsq : σ * σ = 1 := by
      rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
    have hU' : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
    have hregion' : TauCeti.filledHull C ⊆ U \ {x} :=
      fun z hz ↦ ⟨hregion hz, fun hzx ↦ hxF (hzx ▸ hz)⟩
    have hX_contDiffOn : ContDiffOn ℝ 1 (greenFluxX φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_greenFlux_coord 1 (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub hz.2)).contDiffWithinAt
    have hY_contDiffOn : ContDiffOn ℝ 1 (greenFluxY φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_greenFlux_coord Complex.I (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub hz.2)).contDiffWithinAt
    have hgreen := TauCeti.Green.green_ac_flux_jordan
      hab hγ hclosed hinj hU' hregion' hX_contDiffOn hY_contDiffOn
    have hdiv_D : ∀ z ∈ D,
        fderiv ℝ (greenFluxX φ ψ) z 1 + fderiv ℝ (greenFluxY φ ψ) z Complex.I =
          ψ z * Laplacian.laplacian φ z := fun z hzD ↦ by
      have hzU' : z ∈ U \ {x} := hregion' hzD.1
      rw [div_greenFlux_eq (hφ.contDiffAt (hU.mem_nhds hzU'.1))
        (contDiffAt_planarNewtonianKernel_x_sub hzU'.2),
        laplacian_planarNewtonianKernel_x_sub, mul_zero, sub_zero]
    refine ⟨hgreen.1, hgreen.2.1.congr_fun hdiv_D hD_meas, ?_⟩
    have hflux_eq : (∫ t in a..b, greenBoundaryFlux φ γ x t) =
        σ * ∫ z in D, ψ z * Laplacian.laplacian φ z := by
      have h := hgreen.2.2
      rw [setIntegral_congr_fun hD_meas hdiv_D] at h
      exact h
    rw [Set.indicator_of_notMem hxD, neg_zero, zero_add]
    calc (∫ z in D, ψ z * Laplacian.laplacian φ z)
        = (σ * σ) * ∫ z in D, ψ z * Laplacian.laplacian φ z := by rw [hσsq, one_mul]
      _ = σ * (σ * ∫ z in D, ψ z * Laplacian.laplacian φ z) := mul_assoc _ _ _
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by rw [← hflux_eq]

/-- Domain integrability of `z ↦ G(x - z) * Δ φ z` over the bounded Jordan interior. -/
theorem integrableOn_planarNewtonianKernel_mul_laplacian
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntegrableOn
      (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).2.1

/-- Interval integrability of `greenBoundaryFlux φ γ x` on `[a, b]`. -/
theorem intervalIntegrable_greenBoundaryFlux
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).1

/-- **Planar Green's third identity** on a bounded Jordan domain enclosed by a simple closed
absolutely continuous curve `γ : ℝ → ℂ` on `[a, b]`. -/
theorem green_third_identity_jordan
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
        TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
      -(TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ t in a..b, greenBoundaryFlux φ γ x t :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).2.2

end GreenThirdIdentityCore

/-! ### Section 3: Non-Vacuity Witnesses on the Unit Circle -/

section UnitCircleWitnesses

private lemma toComplex_comp_unitCircleCurve_eq_circleMap_lineMap :
    toComplex ∘ unitCircleCurve = circleMap 0 1 ∘ AffineMap.lineMap (0 : ℝ) (2 * Real.pi) := by
  funext t
  have hlin : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) t = 2 * Real.pi * t := by
    simp [AffineMap.lineMap_apply, mul_comm]
  apply Complex.ext
  · simp only [Function.comp_apply, toComplex_re, unitCircleCurve_apply_zero, hlin,
      circleMap_zero_re, one_mul]
  · simp only [Function.comp_apply, toComplex_im, unitCircleCurve_apply_one, hlin,
      circleMap_zero_im, one_mul]

private lemma ac_unitCircleCurve :
    AbsolutelyContinuousOnInterval (toComplex ∘ unitCircleCurve) 0 1 := by
  rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap]
  exact TauCeti.absolutelyContinuousOnInterval_comp_lineMap_iff.mpr
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))

private lemma image_unitCircleCurve_uIcc :
    (toComplex ∘ unitCircleCurve) '' uIcc 0 1 = Metric.sphere (0 : ℂ) 1 := by
  rw [uIcc_of_le zero_le_one]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap]
    exact circleMap_mem_sphere 0 zero_le_one _
  · intro z hz
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg z)
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg z)
    refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ_mem.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr hθ_mem.2.le⟩, ?_⟩
    rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap, Function.comp_apply]
    have hmul : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) (θ / (2 * Real.pi)) = θ := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul]
      exact div_mul_cancel₀ θ Real.two_pi_pos.ne'
    rw [hmul]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = Complex.arg z + k * (2 * Real.pi) :=
      ⟨-(toIcoDiv Real.two_pi_pos 0 (Complex.arg z)), by
        simp [θ, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, neg_mul]⟩
    have hper : circleMap 0 1 θ = circleMap 0 1 (Complex.arg z) := by
      rw [hk]
      simpa [mul_comm (k : ℝ)] using (periodic_circleMap 0 1).int_mul k (Complex.arg z)
    rw [hper, circleMap, zero_add, Complex.ofReal_one, one_mul]
    have hexp := Complex.norm_mul_exp_arg_mul_I z
    rwa [hnorm, Complex.ofReal_one, one_mul] at hexp

private lemma filledHull_sdiff_unitCircleCurve :
    TauCeti.filledHull ((toComplex ∘ unitCircleCurve) '' uIcc 0 1) \
        ((toComplex ∘ unitCircleCurve) '' uIcc 0 1) =
      Metric.ball (0 : ℂ) 1 := by
  rw [image_unitCircleCurve_uIcc, TauCeti.filledHull_sphere (0 : ℂ) zero_le_one,
    Metric.closedBall_sdiff_sphere]

private lemma jordanSign_unitCircleCurve :
    TauCeti.Contour.jordanSign (toComplex ∘ unitCircleCurve) 0 1 = 1 := by
  rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap,
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi)).jordanSign_comp_lineMap,
    TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero]

/-- Interior witness (`x = 0`) for Planar Green's third identity on the unit disk. -/
theorem green_third_identity_unitCircle_zero {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
        TauCeti.planarNewtonianKernel (-z) * Laplacian.laplacian φ z) =
      -φ 0 + ∫ t in (0 : ℝ)..1, greenBoundaryFlux φ (toComplex ∘ unitCircleCurve) 0 t := by
  have hclosed : (toComplex ∘ unitCircleCurve) 0 = (toComplex ∘ unitCircleCurve) 1 :=
    congrArg toComplex isClosedCurve_unitCircleCurve.endpoints_eq
  have hinj : InjOn (toComplex ∘ unitCircleCurve) (Ico 0 1) :=
    toComplex_injective.comp_injOn isClosedCurve_unitCircleCurve.injOn_Ico
  have hx : (0 : ℂ) ∉ (toComplex ∘ unitCircleCurve) '' uIcc 0 1 := by
    rw [image_unitCircleCurve_uIcc]
    simp
  have h := green_third_identity_jordan zero_lt_one ac_unitCircleCurve hclosed hinj
    isOpen_univ (subset_univ _) hφ.contDiffOn hx
  rw [filledHull_sdiff_unitCircleCurve, jordanSign_unitCircleCurve, Int.cast_one, one_mul,
    Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one)] at h
  simpa only [zero_sub] using h

/-- Exterior witness (`x = 2`) for Planar Green's third identity on the unit disk. -/
theorem green_third_identity_unitCircle_two {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
        TauCeti.planarNewtonianKernel (2 - z) * Laplacian.laplacian φ z) =
      ∫ t in (0 : ℝ)..1, greenBoundaryFlux φ (toComplex ∘ unitCircleCurve) 2 t := by
  have hclosed : (toComplex ∘ unitCircleCurve) 0 = (toComplex ∘ unitCircleCurve) 1 :=
    congrArg toComplex isClosedCurve_unitCircleCurve.endpoints_eq
  have hinj : InjOn (toComplex ∘ unitCircleCurve) (Ico 0 1) :=
    toComplex_injective.comp_injOn isClosedCurve_unitCircleCurve.injOn_Ico
  have hx : (2 : ℂ) ∉ (toComplex ∘ unitCircleCurve) '' uIcc 0 1 := by
    rw [image_unitCircleCurve_uIcc, Metric.mem_sphere, dist_zero_right]
    norm_num
  have hx_not_ball : (2 : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have h := green_third_identity_jordan zero_lt_one ac_unitCircleCurve hclosed hinj
    isOpen_univ (subset_univ _) hφ.contDiffOn hx
  rw [filledHull_sdiff_unitCircleCurve, jordanSign_unitCircleCurve, Int.cast_one, one_mul,
    Set.indicator_of_notMem hx_not_ball, neg_zero, zero_add] at h
  exact h

/-- Concrete Gauss-law interior evaluation witness for `φ ≡ 1` at `x = 0`. -/
theorem integral_greenBoundaryFlux_const_one_unitCircle_zero :
    ∫ t in (0 : ℝ)..1,
      greenBoundaryFlux (fun _ ↦ (1 : ℝ)) (toComplex ∘ unitCircleCurve) 0 t = 1 := by
  have h := green_third_identity_unitCircle_zero (contDiff_const (c := (1 : ℝ)))
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, integral_zero] at h
  linarith

/-- Concrete Gauss-law exterior evaluation witness for `φ ≡ 1` at `x = 2`. -/
theorem integral_greenBoundaryFlux_const_one_unitCircle_two :
    ∫ t in (0 : ℝ)..1,
      greenBoundaryFlux (fun _ ↦ (1 : ℝ)) (toComplex ∘ unitCircleCurve) 2 t = 0 := by
  have h := green_third_identity_unitCircle_two (contDiff_const (c := (1 : ℝ)))
  simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, integral_zero]
    using h.symm

end UnitCircleWitnesses

end Papers.arxiv_2208_10443
