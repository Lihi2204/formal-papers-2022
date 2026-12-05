module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.KasnerInvariant.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Conformal Transformation Laws and Angle-Preserving Invariance of Kasner's Invariant

This module formalizes the conformal transformation laws and full conformal invariance of Kasner's
horn-angle invariant (`main.tex`, Section 3, , line
224): holomorphic and anti-holomorphic curvature/arclength-derivative transformation laws,
generalized-circle curvature-difference scaling
(`abs_planarSignedCurvature_sub_genCircleCurve_conformalAt`), geometric rectilinear angle
preservation (`conformalAt_preserves_angle`), circle inversion conformality and orientation
reversal (`conformalAt_inversion`), the local holomorphic/anti-holomorphic dichotomy for `C¹`
`ConformalAt` maps (`analyticAt_or_analyticAt_comp_star_of_conformalAt`), and full signed and
unsigned `ConformalAt` invariance of `kasnerConformalInvariant`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3 (,
  line 224). All declarations are proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open EuclideanGeometry Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Kasner's Conformal Invariance Theorem for Holomorphic Maps -/

section HolomorphicConformalInvariance

private lemma hasDerivAt_comp_complex_second {f : ℂ → ℂ} {z : ℝ → ℂ} {t₀ : ℝ}
    (hf : AnalyticAt ℂ f (z t₀)) (hz : ContDiffAt ℝ 2 z t₀) :
    HasDerivAt (f ∘ z) (deriv z t₀ * deriv f (z t₀)) t₀ ∧
      HasDerivAt (deriv (f ∘ z))
        (deriv (deriv z) t₀ * deriv f (z t₀) + deriv z t₀ ^ 2 * deriv (deriv f) (z t₀)) t₀ := by
  have hd_ev : deriv (f ∘ z) =ᶠ[𝓝 t₀] fun t ↦ deriv z t * deriv f (z t) := by
    filter_upwards [(hz.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num),
      hz.continuousAt.eventually hf.eventually_analyticAt] with t hzt hft
    exact ((hft.differentiableAt.hasDerivAt).scomp t hzt.hasDerivAt).congr_deriv
      (smul_eq_mul _ _) |>.deriv
  have hd1 : HasDerivAt (f ∘ z) (deriv z t₀ * deriv f (z t₀)) t₀ :=
    ((hf.differentiableAt.hasDerivAt).scomp t₀
      (hz.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (smul_eq_mul _ _)
  have hz1 : HasDerivAt (deriv z) (deriv (deriv z) t₀) t₀ :=
    ((hz.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hf1 : HasDerivAt (fun t ↦ deriv f (z t)) (deriv z t₀ * deriv (deriv f) (z t₀)) t₀ :=
    ((hf.deriv.differentiableAt.hasDerivAt).scomp t₀
      (hz.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (smul_eq_mul _ _)
  exact ⟨hd1, ((hz1.mul hf1).congr_of_eventuallyEq hd_ev).congr_deriv (by ring)⟩

/-- **Holomorphic curvature transformation law (`main.tex` line 224)**: under a conformal
holomorphic map `F(p) = planeToComplex.symm (f (planeToComplex p))` with `f'(z₀) ≠ 0` at
`z₀ = planeToComplex (γ t₀)`, the signed curvature transforms as
`κ_{F ∘ γ}(t₀) = ‖f'(z₀)‖⁻¹ * (κ_γ(t₀) + Im((f''(z₀) / f'(z₀)) * T_γ(t₀)))`. -/
theorem planarSignedCurvature_holomorphic_comp
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    (hf : AnalyticAt ℂ f (planeToComplex (γ t₀)))
    (hf' : deriv f (planeToComplex (γ t₀)) ≠ 0) :
    planarSignedCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ t)))) t₀ =
      ‖deriv f (planeToComplex (γ t₀))‖⁻¹ *
        (planarSignedCurvature γ t₀ +
          ((deriv (deriv f) (planeToComplex (γ t₀)) / deriv f (planeToComplex (γ t₀))) *
            planeToComplex (planarUnitTangent γ t₀)).im) := by
  let z : ℝ → ℂ := fun t ↦ planeToComplex (γ t)
  obtain ⟨hd1, hd2⟩ := hasDerivAt_comp_complex_second (z := z) hf
    (planeToComplex.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ)
  change planarSignedCurvature (fun t ↦ planeToComplex.symm ((f ∘ z) t)) t₀ = _
  rw [planarSignedCurvature_symm_eq_complex, hd1.deriv, hd2.deriv]
  set v₀ : ℂ := deriv z t₀; set a₀ : ℂ := deriv (deriv z) t₀
  set f₁ : ℂ := deriv f (z t₀); set f₂ : ℂ := deriv (deriv f) (z t₀)
  have hv₀_eq : v₀ = planeToComplex (deriv γ t₀) := deriv_lie_comp planeToComplex γ t₀
  have ha₀_eq : a₀ = planeToComplex (deriv (deriv γ) t₀) :=
    deriv_deriv_lie_comp planeToComplex γ t₀
  have hs₀_pos : 0 < ‖deriv γ t₀‖ := norm_pos_iff.mpr hγ'
  have hf₁_pos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf'
  have hs₀_c : ((‖deriv γ t₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀_pos.ne'
  have hT_eq : planeToComplex (planarUnitTangent γ t₀) = (‖deriv γ t₀‖⁻¹ : ℂ) * v₀ := by
    rw [planarUnitTangent_def, map_smul, Complex.real_smul, hv₀_eq, Complex.ofReal_inv]
  have hstar_f₁ : star f₁ * f₁ = ((‖f₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hstar_v₀ : star v₀ * v₀ = ((‖deriv γ t₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hv₀_eq, LinearIsometryEquiv.norm_map,
      Complex.ofReal_pow]
  have hnum_expand : star (v₀ * f₁) * (a₀ * f₁ + v₀ ^ 2 * f₂) =
      ((‖f₁‖ ^ 2 : ℝ) : ℂ) * (star v₀ * a₀) + ((‖f₁‖ ^ 2 * ‖deriv γ t₀‖ ^ 3 : ℝ) : ℂ) *
        ((f₂ / f₁) * planeToComplex (planarUnitTangent γ t₀)) := by
    rw [mul_add, hT_eq]
    have h1 : star (v₀ * f₁) * (a₀ * f₁) = ((‖f₁‖ ^ 2 : ℝ) : ℂ) * (star v₀ * a₀) := by
      rw [star_mul, ← hstar_f₁]; ring
    have h2 : star (v₀ * f₁) * (v₀ ^ 2 * f₂) = ((‖f₁‖ ^ 2 * ‖deriv γ t₀‖ ^ 3 : ℝ) : ℂ) *
        ((f₂ / f₁) * ((‖deriv γ t₀‖⁻¹ : ℂ) * v₀)) := by
      calc star (v₀ * f₁) * (v₀ ^ 2 * f₂)
          = (star f₁ * f₁) * (star v₀ * v₀) * v₀ * (f₂ / f₁) := by rw [star_mul]; field_simp [hf']
        _ = ((‖f₁‖ ^ 2 : ℝ) : ℂ) * ((‖deriv γ t₀‖ ^ 2 : ℝ) : ℂ) * v₀ * (f₂ / f₁) := by
              rw [hstar_f₁, hstar_v₀]
        _ = ((‖f₁‖ ^ 2 * ‖deriv γ t₀‖ ^ 3 : ℝ) : ℂ) *
              ((f₂ / f₁) * ((‖deriv γ t₀‖⁻¹ : ℂ) * v₀)) := by push_cast; field_simp [hs₀_c]
    rw [h1, h2]
  have him : (star (v₀ * f₁) * (a₀ * f₁ + v₀ ^ 2 * f₂)).im = ‖f₁‖ ^ 2 * (star v₀ * a₀).im +
      ‖f₁‖ ^ 2 * ‖deriv γ t₀‖ ^ 3 * ((f₂ / f₁) * planeToComplex (planarUnitTangent γ t₀)).im := by
    rw [hnum_expand, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  have hcurv : planarSignedCurvature γ t₀ = (star v₀ * a₀).im / ‖deriv γ t₀‖ ^ 3 := by
    rw [planarSignedCurvature_def, hv₀_eq, ha₀_eq, planarCross_eq_im_conj_mul]
  rw [him, hcurv, norm_mul, hv₀_eq, LinearIsometryEquiv.norm_map, mul_pow]
  field_simp [hf₁_pos.ne', hs₀_pos.ne']

/-- **Holomorphic arclength-derivative curvature transformation law (`main.tex` line 224)**:
for a `C³` regular curve `γ` at `t₀` and a holomorphic map `f` near `z₀ = planeToComplex (γ t₀)`
with `f'(z₀) ≠ 0`, `arclengthDerivCurvature (F ∘ γ) t₀` equals
`‖f'(z₀)‖⁻¹ ^ 2 * arclengthDerivCurvature γ t₀` plus an additive term depending only on `f`,
`z₀`, and the unit tangent `T₀ = planeToComplex (planarUnitTangent γ t₀)`. -/
theorem arclengthDerivCurvature_holomorphic_comp
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    (hf : AnalyticAt ℂ f (planeToComplex (γ t₀)))
    (hf' : deriv f (planeToComplex (γ t₀)) ≠ 0) :
    arclengthDerivCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ t)))) t₀ =
      ‖deriv f (planeToComplex (γ t₀))‖⁻¹ ^ 2 * arclengthDerivCurvature γ t₀ +
        ‖deriv f (planeToComplex (γ t₀))‖⁻¹ ^ 2 *
          ((deriv (fun z ↦ deriv (deriv f) z / deriv f z) (planeToComplex (γ t₀)) *
              planeToComplex (planarUnitTangent γ t₀) ^ 2).im -
            ((deriv (deriv f) (planeToComplex (γ t₀)) / deriv f (planeToComplex (γ t₀))) *
              planeToComplex (planarUnitTangent γ t₀)).re *
            ((deriv (deriv f) (planeToComplex (γ t₀)) / deriv f (planeToComplex (γ t₀))) *
              planeToComplex (planarUnitTangent γ t₀)).im) := by
  let z : ℝ → ℂ := fun t ↦ planeToComplex (γ t)
  let g : ℂ → ℂ := fun w ↦ deriv (deriv f) w / deriv f w
  let T : ℝ → ℂ := fun t ↦ planeToComplex (planarUnitTangent γ t)
  let Fγ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planeToComplex.symm (f (planeToComplex (γ t)))
  have hz3 : ContDiffAt ℝ 3 z t₀ :=
    planeToComplex.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ
  have hz2 : ContDiffAt ℝ 2 z t₀ := hz3.of_le (by norm_num)
  have hγ2 : ContDiffAt ℝ 2 γ t₀ := hγ.of_le (by norm_num)
  have hd1_cont : ContinuousAt (deriv γ) t₀ := (hγ.derivWithin (m := 2) (by norm_num)).continuousAt
  have hcurv_ev : planarSignedCurvature Fγ =ᶠ[𝓝 t₀]
      fun t ↦ ‖deriv f (z t)‖⁻¹ * (planarSignedCurvature γ t + (g (z t) * T t).im) := by
    filter_upwards [hγ2.eventually (by norm_num), hd1_cont.eventually_ne hγ',
      hz2.continuousAt.eventually hf.eventually_analyticAt,
      (hf.deriv.continuousAt.comp (f := z) hz2.continuousAt).eventually_ne hf']
      with t hγt hγ't hft hf't
    exact planarSignedCurvature_holomorphic_comp hγt hγ't hft hf't
  have hz_deriv : HasDerivAt z (deriv z t₀) t₀ := (hz2.differentiableAt (by norm_num)).hasDerivAt
  have hs₀_pos : 0 < ‖deriv γ t₀‖ := norm_pos_iff.mpr hγ'
  have hf₁_pos : 0 < ‖deriv f (z t₀)‖ := norm_pos_iff.mpr hf'
  have hv₀_eq : deriv z t₀ = (‖deriv γ t₀‖ : ℂ) * T t₀ := by
    rw [deriv_lie_comp planeToComplex]
    conv_lhs => rw [deriv_eq_norm_smul_planarUnitTangent hγ']
    rw [map_smul, Complex.real_smul]
  have h_inv_norm : HasDerivAt (fun t ↦ ‖deriv f (z t)‖⁻¹)
      (-(‖deriv f (z t₀)‖⁻¹ * (‖deriv γ t₀‖ * (g (z t₀) * T t₀).re))) t₀ := by
    have hdf : HasDerivAt (fun t ↦ deriv f (z t)) (deriv z t₀ * deriv (deriv f) (z t₀)) t₀ :=
      (HasDerivAt.scomp (g₁ := deriv f) (h := z) t₀
        hf.deriv.differentiableAt.hasDerivAt hz_deriv).congr_deriv (smul_eq_mul _ _)
    refine (hasDerivAt_inv_norm_complex hdf hf').congr_deriv ?_
    rw [hv₀_eq, show (‖deriv γ t₀‖ : ℂ) * T t₀ * deriv (deriv f) (z t₀) / deriv f (z t₀) =
        (‖deriv γ t₀‖ : ℂ) * (g (z t₀) * T t₀) by simp only [g]; ring, Complex.re_ofReal_mul]
  have hg_an : AnalyticAt ℂ g (z t₀) := hf.deriv.deriv.div hf.deriv hf'
  have hg_deriv : HasDerivAt (fun t ↦ g (z t))
      ((‖deriv γ t₀‖ : ℂ) * (deriv g (z t₀) * T t₀)) t₀ := by
    refine ((hg_an.differentiableAt.hasDerivAt).scomp t₀ hz_deriv).congr_deriv ?_
    rw [smul_eq_mul, hv₀_eq]; ring
  have hT_deriv : HasDerivAt T
      (((‖deriv γ t₀‖ * planarSignedCurvature γ t₀ : ℝ) : ℂ) * (Complex.I * T t₀)) t₀ := by
    have hfrenet : HasDerivAt T
        (planeToComplex ((‖deriv γ t₀‖ * planarSignedCurvature γ t₀) • planarUnitNormal γ t₀))
        t₀ :=
      planeToComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀
        (hasDerivAt_planarUnitTangent hγ2 hγ')
    refine hfrenet.congr_deriv ?_
    rw [map_smul, Complex.real_smul, planarUnitNormal_def, planeToComplex_rot90]
  have him_deriv : HasDerivAt (fun t ↦ (g (z t) * T t).im)
      (‖deriv γ t₀‖ * (deriv g (z t₀) * T t₀ ^ 2).im +
        ‖deriv γ t₀‖ * planarSignedCurvature γ t₀ * (g (z t₀) * T t₀).re) t₀ := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hg_deriv.mul hT_deriv)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.add_im]
    rw [show ((‖deriv γ t₀‖ : ℂ) * (deriv g (z t₀) * T t₀)) * T t₀ =
        (‖deriv γ t₀‖ : ℂ) * (deriv g (z t₀) * T t₀ ^ 2) by ring, Complex.im_ofReal_mul,
      show g (z t₀) * (((‖deriv γ t₀‖ * planarSignedCurvature γ t₀ : ℝ) : ℂ) *
        (Complex.I * T t₀)) = ((‖deriv γ t₀‖ * planarSignedCurvature γ t₀ : ℝ) : ℂ) *
        (Complex.I * (g (z t₀) * T t₀)) by ring, Complex.im_ofReal_mul, Complex.I_mul_im]
  have hprod_deriv : HasDerivAt
      (fun t ↦ ‖deriv f (z t)‖⁻¹ * (planarSignedCurvature γ t + (g (z t) * T t).im))
      (-(‖deriv f (z t₀)‖⁻¹ * (‖deriv γ t₀‖ * (g (z t₀) * T t₀).re)) *
          (planarSignedCurvature γ t₀ + (g (z t₀) * T t₀).im) +
        ‖deriv f (z t₀)‖⁻¹ *
          (deriv (planarSignedCurvature γ) t₀ +
            (‖deriv γ t₀‖ * (deriv g (z t₀) * T t₀ ^ 2).im +
              ‖deriv γ t₀‖ * planarSignedCurvature γ t₀ * (g (z t₀) * T t₀).re))) t₀ := by
    convert
      h_inv_norm.mul ((differentiableAt_planarSignedCurvature hγ hγ').hasDerivAt.add him_deriv)
      using 1
  have hnorm_Fγ : ‖deriv Fγ t₀‖ = ‖deriv γ t₀‖ * ‖deriv f (z t₀)‖ := by
    have h1 : deriv (fun t ↦ planeToComplex (Fγ t)) t₀ = deriv z t₀ * deriv f (z t₀) := by
      have heq : (fun t ↦ planeToComplex (Fγ t)) = f ∘ z :=
        funext fun t ↦ planeToComplex.apply_symm_apply (f (z t))
      rw [heq]; exact (hasDerivAt_comp_complex_second (z := z) hf hz2).1.deriv
    rw [deriv_lie_comp planeToComplex] at h1
    have hdF : deriv Fγ t₀ = planeToComplex.symm (deriv z t₀ * deriv f (z t₀)) :=
      (planeToComplex.symm_apply_apply _).symm.trans (congrArg planeToComplex.symm h1)
    rw [hdF, LinearIsometryEquiv.norm_map, norm_mul, deriv_lie_comp planeToComplex,
      LinearIsometryEquiv.norm_map]
  rw [arclengthDerivCurvature_def, arclengthDerivCurvature_def, hcurv_ev.deriv_eq,
    hprod_deriv.deriv, hnorm_Fγ]
  dsimp only [g, T, z]
  field_simp [hf₁_pos.ne', hs₀_pos.ne']
  ring

/-- Under a conformal holomorphic map `F`, the difference `κ_{F ∘ γ₁}(t₀) - κ_{F ∘ γ₂}(t₀)` of
signed curvatures of two curves sharing a point and unit tangent scales by `‖f'(z₀)‖⁻¹`. -/
theorem planarSignedCurvature_sub_holomorphic_comp
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ₁ : ContDiffAt ℝ 2 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 2 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hf : AnalyticAt ℂ f (planeToComplex (γ₁ t₀)))
    (hf' : deriv f (planeToComplex (γ₁ t₀)) ≠ 0) :
    planarSignedCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₁ t)))) t₀ -
      planarSignedCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₂ t)))) t₀ =
        ‖deriv f (planeToComplex (γ₁ t₀))‖⁻¹ *
          (planarSignedCurvature γ₁ t₀ - planarSignedCurvature γ₂ t₀) := by
  rw [planarSignedCurvature_holomorphic_comp hγ₁ hγ₁' hf hf',
    planarSignedCurvature_holomorphic_comp hγ₂ hγ₂' (hpt ▸ hf) (hpt ▸ hf'), hpt, htan]
  ring

private lemma contDiffAt_genCircleCurve (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) :
    ContDiffAt ℝ 2 (genCircleCurve V u κ) 0 := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 2))
    (ContinuousLinearMap.id ℝ ℝ)
  let d : ℝ → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ L (Real.cos (κ * t) • u + Real.sin (κ * t) • rot90 u)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨d, ⟨Set.univ, Filter.univ_mem, fun t _ ↦ ?_⟩, ?_⟩
  · refine (hasDerivAt_genCircleCurve V u κ t).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext_ring
    simp [d, L, planarRot_apply]
  · have hrot : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (κ * t) • u + Real.sin (κ * t) • rot90 u) :=
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
    exact (L.contDiff.comp hrot).contDiffAt.of_le (by norm_num)

/-- **Generalized-circle curvature-difference scaling under holomorphic conformal maps (`main.tex`
line 224)**: for two generalized circles `genCircleCurve V u κ₁` and `genCircleCurve V u κ₂`
(`‖u‖ = 1`) tangent at `V`, under any holomorphic map `f` conformal at `planeToComplex V`, the
transformed curvature difference at `0` equals `‖deriv f (planeToComplex V)‖⁻¹ * (κ₁ - κ₂)`. -/
theorem planarSignedCurvature_sub_genCircleCurve_holomorphic_comp
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (κ₁ κ₂ : ℝ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (planeToComplex V))
    (hf' : deriv f (planeToComplex V) ≠ 0) :
    planarSignedCurvature
        (fun t ↦ planeToComplex.symm (f (planeToComplex (genCircleCurve V u κ₁ t)))) 0 -
      planarSignedCurvature
        (fun t ↦ planeToComplex.symm (f (planeToComplex (genCircleCurve V u κ₂ t)))) 0 =
      ‖deriv f (planeToComplex V)‖⁻¹ * (κ₁ - κ₂) := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have htan : planarUnitTangent (genCircleCurve V u κ₁) 0 =
      planarUnitTangent (genCircleCurve V u κ₂) 0 := by simp [planarUnitTangent_def]
  rw [planarSignedCurvature_sub_holomorphic_comp (contDiffAt_genCircleCurve V u κ₁)
      (contDiffAt_genCircleCurve V u κ₂) (by simp) (by simpa using hu_ne) (by simpa using hu_ne)
      htan (by simpa using hf) (by simpa using hf'),
    genCircleCurve_zero, planarSignedCurvature_genCircleCurve hu κ₁ 0,
    planarSignedCurvature_genCircleCurve hu κ₂ 0]

/-- Under a conformal holomorphic map `F`, the difference `κ̇_{F ∘ γ₁}(t₀) - κ̇_{F ∘ γ₂}(t₀)` of
arclength derivatives of signed curvature of two curves forming a horn angle at `t₀` scales by
`‖f'(z₀)‖⁻¹ ^ 2` (the additive conformal term cancels identically). -/
theorem arclengthDerivCurvature_sub_holomorphic_comp
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hf : AnalyticAt ℂ f (planeToComplex (γ₁ t₀)))
    (hf' : deriv f (planeToComplex (γ₁ t₀)) ≠ 0) :
    arclengthDerivCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₁ t)))) t₀ -
      arclengthDerivCurvature (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₂ t)))) t₀ =
        ‖deriv f (planeToComplex (γ₁ t₀))‖⁻¹ ^ 2 *
          (arclengthDerivCurvature γ₁ t₀ - arclengthDerivCurvature γ₂ t₀) := by
  rw [arclengthDerivCurvature_holomorphic_comp hγ₁ hγ₁' hf hf',
    arclengthDerivCurvature_holomorphic_comp hγ₂ hγ₂' (hpt ▸ hf) (hpt ▸ hf'), hpt, htan]
  ring

/-- **Kasner's Conformal Invariance Theorem (`main.tex` line 224)**: for any two `C³` regular
curves `γ₁, γ₂` forming a horn angle at `t₀` (`γ₁ t₀ = γ₂ t₀` and
`planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀`) with distinct arclength curvature
derivatives (`arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀`), and any
holomorphic map `f : ℂ → ℂ` conformal at `z₀ = planeToComplex (γ₁ t₀)` (`deriv f z₀ ≠ 0`),
Kasner's invariant `(κ₁ - κ₂) ^ 2 / (κ̇₁ - κ̇₂)` is strictly preserved under `F(p) =
planeToComplex.symm (f (planeToComplex p))`. -/
theorem kasnerConformalInvariant_holomorphic_comp
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hf : AnalyticAt ℂ f (planeToComplex (γ₁ t₀)))
    (hf' : deriv f (planeToComplex (γ₁ t₀)) ≠ 0)
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    kasnerConformalInvariant
        (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₁ t))))
        (fun t ↦ planeToComplex.symm (f (planeToComplex (γ₂ t)))) t₀ =
      kasnerConformalInvariant γ₁ γ₂ t₀ := by
  simp only [kasnerConformalInvariant_def]
  rw [planarSignedCurvature_sub_holomorphic_comp (hγ₁.of_le (by norm_num))
      (hγ₂.of_le (by norm_num)) hpt hγ₁' hγ₂' htan hf hf',
    arclengthDerivCurvature_sub_holomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hf hf']
  have hf'_norm : ‖deriv f (planeToComplex (γ₁ t₀))‖ ≠ 0 := norm_ne_zero_iff.mpr hf'
  have hden_sub : arclengthDerivCurvature γ₁ t₀ - arclengthDerivCurvature γ₂ t₀ ≠ 0 :=
    sub_ne_zero.mpr hden
  field_simp [hf'_norm, hden_sub]

end HolomorphicConformalInvariance

/-! ### Section 2: Conjugation and Anti-Holomorphic Conformal Invariance -/

section AntiholomorphicConformalInvariance

private noncomputable def planarConj :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planeToComplex.symm (star (planeToComplex v))
  invFun v := planeToComplex.symm (star (planeToComplex v))
  map_add' u v := by simp [map_add, star_add]
  map_smul' r v := by
    rw [map_smul, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
      mul_comm, ← Complex.real_smul, map_smul]; rfl
  left_inv v := by
    simp only [planeToComplex.apply_symm_apply, star_star, planeToComplex.symm_apply_apply]
  right_inv v := by
    simp only [planeToComplex.apply_symm_apply, star_star, planeToComplex.symm_apply_apply]
  norm_map' v := by
    change ‖planeToComplex.symm (star (planeToComplex v))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map, norm_star, LinearIsometryEquiv.norm_map]

private lemma planarConj_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarConj v = planeToComplex.symm (star (planeToComplex v)) := rfl

private lemma planarCross_planarConj (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross (planarConj u) (planarConj v) = -planarCross u v := by
  rw [planarCross_eq_im_conj_mul, planarCross_eq_im_conj_mul, planarConj_apply, planarConj_apply,
    planeToComplex.apply_symm_apply, planeToComplex.apply_symm_apply, star_star]
  have hconj : star (star (planeToComplex u) * planeToComplex v) =
      planeToComplex u * star (planeToComplex v) := by rw [star_mul, star_star, mul_comm]
  rw [← hconj, Complex.star_def, Complex.conj_im]

private lemma planarUnitTangent_conj_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarUnitTangent (fun s ↦ planeToComplex.symm (star (planeToComplex (γ s)))) t =
      planarConj (planarUnitTangent γ t) := by
  change planarUnitTangent (fun s ↦ planarConj (γ s)) t = planarConj (planarUnitTangent γ t)
  rw [planarUnitTangent_def, planarUnitTangent_def, deriv_lie_comp planarConj,
    LinearIsometryEquiv.norm_map, map_smul]

private lemma deriv_planarConj_comp_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ' : deriv γ t₀ ≠ 0) : deriv (fun t ↦ planarConj (γ t)) t₀ ≠ 0 := by
  rw [deriv_lie_comp planarConj]
  exact fun hc ↦ hγ' (planarConj.injective (hc.trans (map_zero planarConj).symm))

private lemma antiholo_comp_eq_planarConj (f : ℂ → ℂ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ t))))) =
      fun t ↦ planeToComplex.symm (f (planeToComplex (planarConj (γ t)))) :=
  funext fun t ↦ by rw [planarConj_apply, planeToComplex.apply_symm_apply]

/-- **Conjugation curvature law (`main.tex` line 224)**: complex conjugation
`p ↦ planeToComplex.symm (star (planeToComplex p))` negates planar signed curvature. -/
theorem planarSignedCurvature_conj_comp
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (fun t ↦ planeToComplex.symm (star (planeToComplex (γ t)))) t =
      -planarSignedCurvature γ t := by
  change planarSignedCurvature (fun s ↦ planarConj (γ s)) t = -planarSignedCurvature γ t
  rw [planarSignedCurvature_def, planarSignedCurvature_def,
    deriv_lie_comp planarConj, deriv_deriv_lie_comp planarConj,
    planarCross_planarConj, LinearIsometryEquiv.norm_map, neg_div]

/-- **Conjugation arclength-derivative curvature law (`main.tex` line 224)**: complex
conjugation `p ↦ planeToComplex.symm (star (planeToComplex p))` negates
`arclengthDerivCurvature`. -/
theorem arclengthDerivCurvature_conj_comp
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arclengthDerivCurvature (fun t ↦ planeToComplex.symm (star (planeToComplex (γ t)))) t =
      -arclengthDerivCurvature γ t := by
  have hcurv : planarSignedCurvature (fun s ↦ planeToComplex.symm (star (planeToComplex (γ s)))) =
      -planarSignedCurvature γ := funext (planarSignedCurvature_conj_comp γ)
  have hnorm : ‖deriv (fun s ↦ planeToComplex.symm (star (planeToComplex (γ s)))) t‖ =
      ‖deriv γ t‖ := by
    change ‖deriv (fun s ↦ planarConj (γ s)) t‖ = ‖deriv γ t‖
    rw [deriv_lie_comp planarConj, LinearIsometryEquiv.norm_map]
  rw [arclengthDerivCurvature_def, arclengthDerivCurvature_def, hcurv, deriv.neg, hnorm, neg_div]

/-- **Conjugation law for Kasner's conformal invariant (`main.tex` line 224)**: complex
conjugation negates `kasnerConformalInvariant`. -/
theorem kasnerConformalInvariant_conj_comp
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kasnerConformalInvariant
        (fun t ↦ planeToComplex.symm (star (planeToComplex (γ₁ t))))
        (fun t ↦ planeToComplex.symm (star (planeToComplex (γ₂ t)))) t =
      -kasnerConformalInvariant γ₁ γ₂ t := by
  simp only [kasnerConformalInvariant_def, planarSignedCurvature_conj_comp,
    arclengthDerivCurvature_conj_comp]
  have hnum : (-planarSignedCurvature γ₁ t - -planarSignedCurvature γ₂ t) ^ 2 =
      (planarSignedCurvature γ₁ t - planarSignedCurvature γ₂ t) ^ 2 := by ring
  have hden : -arclengthDerivCurvature γ₁ t - -arclengthDerivCurvature γ₂ t =
      -(arclengthDerivCurvature γ₁ t - arclengthDerivCurvature γ₂ t) := by ring
  rw [hnum, hden, div_neg]

/-- **Anti-holomorphic curvature transformation law (`main.tex` line 224)**: under an
anti-holomorphic conformal map `H(p) = planeToComplex.symm (f (star (planeToComplex p)))` with `f`
analytic and `f' ≠ 0` at `star (planeToComplex (γ t₀))`, the signed curvature transforms by
negating `κ_γ(t₀)` plus the conformal shift evaluated at the conjugate tangent. -/
theorem planarSignedCurvature_antiholomorphic_comp
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    (hf : AnalyticAt ℂ f (star (planeToComplex (γ t₀))))
    (hf' : deriv f (star (planeToComplex (γ t₀))) ≠ 0) :
    planarSignedCurvature (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ t))))) t₀ =
      ‖deriv f (star (planeToComplex (γ t₀)))‖⁻¹ *
        (-planarSignedCurvature γ t₀ +
          ((deriv (deriv f) (star (planeToComplex (γ t₀))) /
              deriv f (star (planeToComplex (γ t₀)))) *
            star (planeToComplex (planarUnitTangent γ t₀))).im) := by
  let gc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarConj (γ t)
  have hzc : planeToComplex (gc t₀) = star (planeToComplex (γ t₀)) := by
    dsimp only [gc]; rw [planarConj_apply, planeToComplex.apply_symm_apply]
  have hTc : planeToComplex (planarUnitTangent gc t₀) =
      star (planeToComplex (planarUnitTangent γ t₀)) := by
    change planeToComplex
      (planarUnitTangent (fun s ↦ planeToComplex.symm (star (planeToComplex (γ s)))) t₀) = _
    rw [planarUnitTangent_conj_comp, planarConj_apply, planeToComplex.apply_symm_apply]
  have hgc : ContDiffAt ℝ 2 gc t₀ :=
    planarConj.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ
  rw [antiholo_comp_eq_planarConj, planarSignedCurvature_holomorphic_comp hgc
      (deriv_planarConj_comp_ne_zero hγ') (hzc.symm ▸ hf) (hzc.symm ▸ hf'), hzc, hTc]
  change _ * (planarSignedCurvature (fun t ↦ planeToComplex.symm (star (planeToComplex (γ t)))) t₀
    + _) = _
  rw [planarSignedCurvature_conj_comp]

/-- **Anti-holomorphic arclength-derivative curvature transformation law (`main.tex` line 224)**:
under an anti-holomorphic conformal map `H(p) = planeToComplex.symm (f (star (planeToComplex p)))`,
`arclengthDerivCurvature (H ∘ γ) t₀` negates the rescaled term
`‖f'(z̄₀)‖⁻¹ ^ 2 * arclengthDerivCurvature γ t₀` plus the conformal tangent shift. -/
theorem arclengthDerivCurvature_antiholomorphic_comp
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hγ' : deriv γ t₀ ≠ 0)
    (hf : AnalyticAt ℂ f (star (planeToComplex (γ t₀))))
    (hf' : deriv f (star (planeToComplex (γ t₀))) ≠ 0) :
    arclengthDerivCurvature
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ t))))) t₀ =
      ‖deriv f (star (planeToComplex (γ t₀)))‖⁻¹ ^ 2 * (-arclengthDerivCurvature γ t₀) +
        ‖deriv f (star (planeToComplex (γ t₀)))‖⁻¹ ^ 2 *
          ((deriv (fun z ↦ deriv (deriv f) z / deriv f z) (star (planeToComplex (γ t₀))) *
              star (planeToComplex (planarUnitTangent γ t₀)) ^ 2).im -
            ((deriv (deriv f) (star (planeToComplex (γ t₀))) /
                deriv f (star (planeToComplex (γ t₀)))) *
              star (planeToComplex (planarUnitTangent γ t₀))).re *
            ((deriv (deriv f) (star (planeToComplex (γ t₀))) /
                deriv f (star (planeToComplex (γ t₀)))) *
              star (planeToComplex (planarUnitTangent γ t₀))).im) := by
  let gc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarConj (γ t)
  have hzc : planeToComplex (gc t₀) = star (planeToComplex (γ t₀)) := by
    dsimp only [gc]; rw [planarConj_apply, planeToComplex.apply_symm_apply]
  have hTc : planeToComplex (planarUnitTangent gc t₀) =
      star (planeToComplex (planarUnitTangent γ t₀)) := by
    change planeToComplex
      (planarUnitTangent (fun s ↦ planeToComplex.symm (star (planeToComplex (γ s)))) t₀) = _
    rw [planarUnitTangent_conj_comp, planarConj_apply, planeToComplex.apply_symm_apply]
  have hgc : ContDiffAt ℝ 3 gc t₀ :=
    planarConj.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ
  rw [antiholo_comp_eq_planarConj, arclengthDerivCurvature_holomorphic_comp hgc
      (deriv_planarConj_comp_ne_zero hγ') (hzc.symm ▸ hf) (hzc.symm ▸ hf'), hzc, hTc]
  change _ * arclengthDerivCurvature (fun t ↦ planeToComplex.symm (star (planeToComplex (γ t)))) t₀
    + _ = _
  rw [arclengthDerivCurvature_conj_comp]

/-- **Anti-holomorphic conformal invariance theorem (`main.tex` line 224)**: for any two `C³`
regular curves `γ₁, γ₂` forming a horn angle at `t₀` (`γ₁ t₀ = γ₂ t₀` and
`planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀`) with distinct arclength curvature
derivatives (`arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀`), and any
holomorphic map `f : ℂ → ℂ` conformal at `star (planeToComplex (γ₁ t₀))`, the anti-holomorphic
composition `H(p) = planeToComplex.symm (f (star (planeToComplex p)))` negates Kasner's
conformal invariant. -/
theorem kasnerConformalInvariant_antiholomorphic_comp
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hf : AnalyticAt ℂ f (star (planeToComplex (γ₁ t₀))))
    (hf' : deriv f (star (planeToComplex (γ₁ t₀))) ≠ 0)
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    kasnerConformalInvariant
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ₁ t)))))
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ₂ t))))) t₀ =
      -kasnerConformalInvariant γ₁ γ₂ t₀ := by
  let gc₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarConj (γ₁ t)
  let gc₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarConj (γ₂ t)
  have htan' : planarUnitTangent gc₁ t₀ = planarUnitTangent gc₂ t₀ := by
    change planarUnitTangent (fun s ↦ planeToComplex.symm (star (planeToComplex (γ₁ s)))) t₀ =
      planarUnitTangent (fun s ↦ planeToComplex.symm (star (planeToComplex (γ₂ s)))) t₀
    rw [planarUnitTangent_conj_comp, planarUnitTangent_conj_comp, htan]
  have hzc : planeToComplex (gc₁ t₀) = star (planeToComplex (γ₁ t₀)) := by
    dsimp only [gc₁]; rw [planarConj_apply, planeToComplex.apply_symm_apply]
  have hden' : arclengthDerivCurvature gc₁ t₀ ≠ arclengthDerivCurvature gc₂ t₀ := by
    change arclengthDerivCurvature (fun s ↦ planeToComplex.symm (star (planeToComplex (γ₁ s)))) t₀ ≠
      arclengthDerivCurvature (fun s ↦ planeToComplex.symm (star (planeToComplex (γ₂ s)))) t₀
    rw [arclengthDerivCurvature_conj_comp, arclengthDerivCurvature_conj_comp]
    exact neg_inj.ne.mpr hden
  have hgc₁ : ContDiffAt ℝ 3 gc₁ t₀ :=
    planarConj.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ₁
  have hgc₂ : ContDiffAt ℝ 3 gc₂ t₀ :=
    planarConj.toContinuousLinearMap.contDiff.contDiffAt.comp t₀ hγ₂
  rw [antiholo_comp_eq_planarConj f γ₁, antiholo_comp_eq_planarConj f γ₂,
    kasnerConformalInvariant_holomorphic_comp hgc₁ hgc₂
      (by simp only [gc₁, gc₂, hpt]) (deriv_planarConj_comp_ne_zero hγ₁')
      (deriv_planarConj_comp_ne_zero hγ₂') htan' (hzc.symm ▸ hf) (hzc.symm ▸ hf') hden']
  exact kasnerConformalInvariant_conj_comp γ₁ γ₂ t₀

/-- **Unsigned anti-holomorphic conformal invariance (`main.tex` line 224)**: under the hypotheses
of `kasnerConformalInvariant_antiholomorphic_comp`, the absolute value
`|kasnerConformalInvariant (H ∘ γ₁) (H ∘ γ₂) t₀|` is invariant. -/
theorem abs_kasnerConformalInvariant_antiholomorphic_comp
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {f : ℂ → ℂ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hf : AnalyticAt ℂ f (star (planeToComplex (γ₁ t₀))))
    (hf' : deriv f (star (planeToComplex (γ₁ t₀))) ≠ 0)
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    |kasnerConformalInvariant
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ₁ t)))))
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (γ₂ t))))) t₀| =
      |kasnerConformalInvariant γ₁ γ₂ t₀| := by
  rw [kasnerConformalInvariant_antiholomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hf hf' hden,
    abs_neg]

/-- **Generalized-circle curvature-difference scaling under anti-holomorphic conformal maps
(`main.tex` line 224)**: for two generalized circles `genCircleCurve V u κ₁` and
`genCircleCurve V u κ₂` (`‖u‖ = 1`) tangent at `V`, under any anti-holomorphic map
`H(p) = planeToComplex.symm (f (star (planeToComplex p)))` conformal at `V`, the transformed
curvature difference at `0` equals `-(‖deriv f (star (planeToComplex V))‖⁻¹ * (κ₁ - κ₂))`. -/
theorem planarSignedCurvature_sub_genCircleCurve_antiholomorphic_comp
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (κ₁ κ₂ : ℝ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (star (planeToComplex V)))
    (hf' : deriv f (star (planeToComplex V)) ≠ 0) :
    planarSignedCurvature
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (genCircleCurve V u κ₁ t))))) 0 -
      planarSignedCurvature
        (fun t ↦ planeToComplex.symm (f (star (planeToComplex (genCircleCurve V u κ₂ t))))) 0 =
      -(‖deriv f (star (planeToComplex V))‖⁻¹ * (κ₁ - κ₂)) := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have htan : planarUnitTangent (genCircleCurve V u κ₁) 0 =
      planarUnitTangent (genCircleCurve V u κ₂) 0 := by simp [planarUnitTangent_def]
  rw [planarSignedCurvature_antiholomorphic_comp (contDiffAt_genCircleCurve V u κ₁)
      (by simpa using hu_ne) (by simpa using hf) (by simpa using hf'),
    planarSignedCurvature_antiholomorphic_comp (contDiffAt_genCircleCurve V u κ₂)
      (by simpa using hu_ne) (by simpa using hf) (by simpa using hf'),
    genCircleCurve_zero, genCircleCurve_zero, htan, planarSignedCurvature_genCircleCurve hu κ₁ 0,
    planarSignedCurvature_genCircleCurve hu κ₂ 0]
  ring

end AntiholomorphicConformalInvariance

/-! ### Section 3: Geometric Angle-Preserving (`ConformalAt`) Invariance -/

section AnglePreservingConformalInvariance

/-- **Rectilinear angle preservation (`main.tex` line 224)**: if `F` is `ConformalAt F p`, then
its differential `fderiv ℝ F p` is nonzero and preserves all rectilinear angles
`InnerProductGeometry.angle`. -/
theorem conformalAt_preserves_angle
    {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ G] [Nontrivial E]
    {F : E → G} {p : E} (hF : ConformalAt F p) :
    fderiv ℝ F p ≠ 0 ∧
      ∀ v w : E, InnerProductGeometry.angle (fderiv ℝ F p v) (fderiv ℝ F p w) =
        InnerProductGeometry.angle v w := by
  have hc : IsConformalMap (fderiv ℝ F p) := conformalAt_iff_isConformalMap_fderiv.mp hF
  exact ⟨hc.ne_zero, InnerProductGeometry.IsConformalMap.preserves_angle hc⟩

private lemma conformalAt_complex_dichotomy {g : ℂ → ℂ} {z : ℂ} (hg : ConformalAt g z) :
    ((DifferentiableAt ℂ g z ∧ deriv g z ≠ 0) ∧
        0 < (fderiv ℝ g z Complex.I * star (fderiv ℝ g z 1)).im) ∨
      ((DifferentiableAt ℂ (g ∘ star) (star z) ∧ deriv (g ∘ star) (star z) ≠ 0) ∧
        (fderiv ℝ g z Complex.I * star (fderiv ℝ g z 1)).im < 0) := by
  rcases conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hg with ⟨hd | hd, hne⟩
  · left
    have hfd : fderiv ℝ g z =
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ := by
      rw [hd.fderiv_restrictScalars ℝ, hd.hasDerivAt.hasFDerivAt.fderiv]
    have h1 : fderiv ℝ g z 1 = deriv g z := by rw [hfd]; simp
    have hI : fderiv ℝ g z Complex.I = Complex.I * deriv g z := by rw [hfd]; simp
    have hnz : deriv g z ≠ 0 := fun h0 ↦ hne <| by
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
      rw [hw, map_add, map_smul, map_smul, h1, hI, h0]; simp
    have hJ : (fderiv ℝ g z Complex.I * star (fderiv ℝ g z 1)).im = ‖deriv g z‖ ^ 2 := by
      rw [h1, hI, mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.I_mul_im, Complex.ofReal_re]
    exact ⟨⟨hd, hnz⟩, by rw [hJ]; positivity⟩
  · right
    have hd_gs : DifferentiableAt ℂ (g ∘ star) (star z) := hd
    let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
    have hfc : fderiv ℝ g z =
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (g ∘ star) (star z))).restrictScalars
          ℝ).comp c := by
      have hcomp := ((hd_gs.restrictScalars ℝ).hasFDerivAt.comp z c.hasFDerivAt).fderiv
      rw [show (g ∘ star) ∘ star = g from funext fun w ↦ by simp] at hcomp
      rw [hcomp, hd_gs.fderiv_restrictScalars ℝ, hd_gs.hasDerivAt.hasFDerivAt.fderiv]
    have h1 : fderiv ℝ g z 1 = deriv (g ∘ star) (star z) := by rw [hfc]; simp [c]
    have hI : fderiv ℝ g z Complex.I = -(Complex.I * deriv (g ∘ star) (star z)) := by
      rw [hfc]; simp [c]
    have hnz : deriv (g ∘ star) (star z) ≠ 0 := fun h0 ↦ hne <| by
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
      rw [hw, map_add, map_smul, map_smul, h1, hI, h0]; simp
    have hJ : (fderiv ℝ g z Complex.I * star (fderiv ℝ g z 1)).im =
        -‖deriv (g ∘ star) (star z)‖ ^ 2 := by
      rw [h1, hI, neg_mul, mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
    exact ⟨⟨hd_gs, hnz⟩, by rw [hJ]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hnz))⟩

/-- **Local holomorphic / anti-holomorphic dichotomy (`main.tex` line 224)**: any `C¹` map
`F : ℝ² → ℝ²` that is angle-preserving (`ConformalAt F p`) on a neighborhood of `p₀` becomes,
under `planeToComplex`, either locally holomorphic (`AnalyticAt ℂ g z₀`, `g'(z₀) ≠ 0`, positive
Jacobian) or locally anti-holomorphic (`AnalyticAt ℂ (g ∘ star) (star z₀)`, `(g ∘ star)'(z̄₀) ≠ 0`,
negative Jacobian). -/
theorem analyticAt_or_analyticAt_comp_star_of_conformalAt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hFc1 : ContDiffAt ℝ 1 F p₀) (hconf : ∀ᶠ p in 𝓝 p₀, ConformalAt F p) :
    let g : ℂ → ℂ := fun z ↦ planeToComplex (F (planeToComplex.symm z))
    let z₀ : ℂ := planeToComplex p₀
    (0 < (fderiv ℝ g z₀ Complex.I * star (fderiv ℝ g z₀ 1)).im ∧
        AnalyticAt ℂ g z₀ ∧ deriv g z₀ ≠ 0) ∨
      ((fderiv ℝ g z₀ Complex.I * star (fderiv ℝ g z₀ 1)).im < 0 ∧
        AnalyticAt ℂ (g ∘ star) (star z₀) ∧ deriv (g ∘ star) (star z₀) ≠ 0) := by
  intro g z₀
  have hFc1' : ContDiffAt ℝ 1 F (planeToComplex.symm z₀) := by
    simpa [z₀, planeToComplex.symm_apply_apply] using hFc1
  have hconf' : ∀ᶠ p in 𝓝 (planeToComplex.symm z₀), ConformalAt F p := by
    simpa [z₀, planeToComplex.symm_apply_apply] using hconf
  have hg_c1 : ContDiffAt ℝ 1 g z₀ :=
    planeToComplex.toContinuousLinearMap.contDiff.contDiffAt.comp _
      (hFc1'.comp z₀ planeToComplex.symm.toContinuousLinearMap.contDiff.contDiffAt)
  have hg_conf : ∀ᶠ z in 𝓝 z₀, ConformalAt g z := by
    filter_upwards [planeToComplex.symm.continuous.continuousAt.eventually hconf'] with z hz
    exact ConformalAt.comp z ⟨planeToComplex.toContinuousLinearMap,
      planeToComplex.toContinuousLinearMap.hasFDerivAt,
      planeToComplex.toLinearIsometry.isConformalMap⟩ (hz.comp z
      ⟨planeToComplex.symm.toContinuousLinearMap,
        planeToComplex.symm.toContinuousLinearMap.hasFDerivAt,
        planeToComplex.symm.toLinearIsometry.isConformalMap⟩)
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hg_c1.eventually (by norm_num)).and hg_conf)
  let J : ℂ → ℝ := fun z ↦ (fderiv ℝ g z Complex.I * star (fderiv ℝ g z 1)).im
  have hJ_cont : ContinuousOn J (Metric.ball z₀ r) := fun z hz ↦ by
    have hcz : ContinuousAt (fderiv ℝ g) z := (hball z hz).1.continuousAt_fderiv one_ne_zero
    exact (Complex.imCLM.continuous.continuousAt.comp ((hcz.clm_apply continuousAt_const).mul
      (Complex.conjCLE.continuous.continuousAt.comp
        (hcz.clm_apply continuousAt_const)))).continuousWithinAt
  have hJ_ne : ∀ z ∈ Metric.ball z₀ r, J z ≠ 0 := fun z hz ↦ by
    rcases conformalAt_complex_dichotomy (hball z hz).2 with ⟨_, hp⟩ | ⟨_, hn⟩
    · exact hp.ne'
    · exact hn.ne
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr_pos
  rcases conformalAt_complex_dichotomy (hball z₀ hz₀).2 with ⟨⟨_, hg'_ne⟩, hJ₀_pos⟩ |
      ⟨⟨_, hgs'_ne⟩, hJ₀_neg⟩
  · left
    have hdiff_c : DifferentiableOn ℂ g (Metric.ball z₀ r) := fun z hz ↦ by
      have hJ_pos : 0 < J z := by
        by_contra hle
        obtain ⟨w, hw, hw0⟩ := (convex_ball z₀ r).isPreconnected.intermediate_value hz hz₀ hJ_cont
          ⟨not_lt.mp hle, hJ₀_pos.le⟩
        exact hJ_ne w hw hw0
      rcases conformalAt_complex_dichotomy (hball z hz).2 with ⟨⟨hd, _⟩, _⟩ | ⟨_, hn⟩
      · exact hd.differentiableWithinAt
      · exact False.elim (hJ_pos.not_ge hn.le)
    exact ⟨hJ₀_pos, hdiff_c.analyticAt (Metric.ball_mem_nhds z₀ hr_pos), hg'_ne⟩
  · right
    have hdiff_c : DifferentiableOn ℂ (g ∘ star) (Metric.ball (star z₀) r) := fun w hw ↦ by
      have hsw : star w ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        calc ‖star w - z₀‖ = ‖star (w - star z₀)‖ := by rw [star_sub, star_star]
          _ = ‖w - star z₀‖ := norm_star _
          _ < r := hw
      have hJ_neg : J (star w) < 0 := by
        by_contra hle
        obtain ⟨u, hu, hu0⟩ := (convex_ball z₀ r).isPreconnected.intermediate_value hz₀ hsw hJ_cont
          ⟨hJ₀_neg.le, not_lt.mp hle⟩
        exact hJ_ne u hu hu0
      rcases conformalAt_complex_dichotomy (hball (star w) hsw).2 with ⟨_, hp⟩ | ⟨⟨hd, _⟩, _⟩
      · exact False.elim (hJ_neg.not_ge hp.le)
      · simpa only [star_star] using hd.differentiableWithinAt
    exact ⟨hJ₀_neg, hdiff_c.analyticAt (Metric.ball_mem_nhds (star z₀) hr_pos), hgs'_ne⟩

private lemma planeToComplex_fderiv_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hFc1 : ContDiffAt ℝ 1 F p₀)
    (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (fderiv ℝ F p₀ v) =
      fderiv ℝ (fun z ↦ planeToComplex (F (planeToComplex.symm z))) (planeToComplex p₀)
        (planeToComplex v) := by
  have h1 := planeToComplex.toContinuousLinearMap.hasFDerivAt.comp p₀
    (hFc1.differentiableAt one_ne_zero).hasFDerivAt
  rw [← planeToComplex.symm_apply_apply p₀] at h1
  have h2 := (h1.comp (planeToComplex p₀)
    planeToComplex.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hv := DFunLike.congr_fun h2 (planeToComplex v)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    planeToComplex.symm_apply_apply] at hv
  exact hv.symm

private lemma planarCross_fderiv_sign_of_conformal
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hFc1 : ContDiffAt ℝ 1 F p₀)
    (e₀ : EuclideanSpace ℝ (Fin 2)) :
    (AnalyticAt ℂ (fun z ↦ planeToComplex (F (planeToComplex.symm z))) (planeToComplex p₀) →
        0 ≤ planarCross (fderiv ℝ F p₀ e₀) (fderiv ℝ F p₀ (rot90 e₀))) ∧
      (AnalyticAt ℂ ((fun z ↦ planeToComplex (F (planeToComplex.symm z))) ∘ star)
          (star (planeToComplex p₀)) →
        planarCross (fderiv ℝ F p₀ e₀) (fderiv ℝ F p₀ (rot90 e₀)) ≤ 0) := by
  let g : ℂ → ℂ := fun z ↦ planeToComplex (F (planeToComplex.symm z))
  set u : ℂ := planeToComplex e₀
  have hu2 : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  constructor
  · intro hgan
    have hgan' : AnalyticAt ℂ g (planeToComplex p₀) := hgan
    have hg_fd : ∀ w : ℂ, fderiv ℝ g (planeToComplex p₀) w = deriv g (planeToComplex p₀) * w :=
      fun w ↦ by
        have hd := (hgan'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
        rw [DFunLike.congr_fun hd w, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [planarCross_eq_im_conj_mul, planeToComplex_fderiv_eq hFc1 e₀,
      planeToComplex_fderiv_eq hFc1 (rot90 e₀), planeToComplex_rot90, hg_fd u,
        hg_fd (Complex.I * u)]
    set c : ℂ := deriv g (planeToComplex p₀)
    have hc2 : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hcalc : star (c * u) * (c * (Complex.I * u)) =
        Complex.I * ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      calc star (c * u) * (c * (Complex.I * u))
          = Complex.I * ((star c * c) * (star u * u)) := by rw [star_mul]; ring
        _ = Complex.I * ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by rw [hc2, hu2]; push_cast; ring
    rw [hcalc, Complex.I_mul_im, Complex.ofReal_re]; positivity
  · intro hgan
    have hgan' : AnalyticAt ℂ (g ∘ star) (star (planeToComplex p₀)) := hgan
    have hg_fd : ∀ w : ℂ, fderiv ℝ g (planeToComplex p₀) w =
        deriv (g ∘ star) (star (planeToComplex p₀)) * star w := fun w ↦ by
      let j : ℂ →L[ℝ] ℂ := Complex.conjCLE
      have hc : fderiv ℝ g (planeToComplex p₀) =
          (fderiv ℝ (g ∘ star) (star (planeToComplex p₀))).comp j := by
        conv_lhs => rw [show g = (g ∘ star) ∘ j from funext fun z ↦ by simp [j]]
        exact ((hgan'.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp (planeToComplex p₀)
          j.hasFDerivAt).fderiv
      have hd := (hgan'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [DFunLike.congr_fun hc w, ContinuousLinearMap.comp_apply,
        show j w = star w from rfl, DFunLike.congr_fun hd (star w),
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm]
    rw [planarCross_eq_im_conj_mul, planeToComplex_fderiv_eq hFc1 e₀,
      planeToComplex_fderiv_eq hFc1 (rot90 e₀), planeToComplex_rot90, hg_fd u,
        hg_fd (Complex.I * u)]
    set c : ℂ := deriv (g ∘ star) (star (planeToComplex p₀))
    have hc2 : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hI : star (Complex.I * u) = -Complex.I * star u := by
      rw [star_mul, Complex.star_def, Complex.conj_I, mul_comm]
    have hcalc : star (c * star u) * (c * star (Complex.I * u)) =
        -(Complex.I * ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hI]
      calc star (c * star u) * (c * (-Complex.I * star u))
          = -(Complex.I * ((star c * c) * (star u * u))) := by rw [star_mul, star_star]; ring
        _ = -(Complex.I * ((‖c‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ)) := by rw [hc2, hu2]; push_cast; ring
    rw [hcalc, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
    exact neg_nonpos.mpr (by positivity)

private lemma comp_holo_eq (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    F ∘ γ = fun t ↦
      planeToComplex.symm (planeToComplex (F (planeToComplex.symm (planeToComplex (γ t))))) :=
  funext fun t ↦ by simp only [planeToComplex.symm_apply_apply]; rfl

private lemma comp_antiholo_eq (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    F ∘ γ = fun t ↦ planeToComplex.symm
      (((fun z ↦ planeToComplex (F (planeToComplex.symm z))) ∘ star)
        (star (planeToComplex (γ t)))) :=
  funext fun t ↦ by simp only [Function.comp_apply, star_star, planeToComplex.symm_apply_apply]

/-- **Orientation-preserving `ConformalAt` invariance of Kasner's invariant (`main.tex` line 224)**:
if `F : ℝ² → ℝ²` is `C¹` and angle-preserving (`ConformalAt`) on a neighborhood of `γ₁ t₀` and
orientation-preserving (`0 < planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀))`),
then `kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = kasnerConformalInvariant γ₁ γ₂ t₀`. -/
theorem kasnerConformalInvariant_conformalAt_of_orientPres
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {e₀ : EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hFc1 : ContDiffAt ℝ 1 F (γ₁ t₀)) (hconf : ∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt F p)
    (horient : 0 < planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀)))
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = kasnerConformalInvariant γ₁ γ₂ t₀ := by
  rcases analyticAt_or_analyticAt_comp_star_of_conformalAt hFc1 hconf with
      ⟨_, hg_an, hg'⟩ | ⟨_, hgs_an, _⟩
  · rw [comp_holo_eq F γ₁, comp_holo_eq F γ₂]
    exact kasnerConformalInvariant_holomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hg_an hg' hden
  · exact False.elim (horient.not_ge ((planarCross_fderiv_sign_of_conformal hFc1 e₀).2 hgs_an))

/-- **Orientation-reversing `ConformalAt` invariance of Kasner's invariant (`main.tex` line 224)**:
if `F : ℝ² → ℝ²` is `C¹` and angle-preserving (`ConformalAt`) on a neighborhood of `γ₁ t₀` and
orientation-reversing (`planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀)) < 0`),
then `kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = -kasnerConformalInvariant γ₁ γ₂ t₀`. -/
theorem kasnerConformalInvariant_conformalAt_of_orientRev
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} {e₀ : EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hFc1 : ContDiffAt ℝ 1 F (γ₁ t₀)) (hconf : ∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt F p)
    (horient : planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀)) < 0)
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = -kasnerConformalInvariant γ₁ γ₂ t₀ := by
  rcases analyticAt_or_analyticAt_comp_star_of_conformalAt hFc1 hconf with
      ⟨_, hg_an, _⟩ | ⟨_, hgs_an, hgs'⟩
  · exact False.elim (horient.not_ge ((planarCross_fderiv_sign_of_conformal hFc1 e₀).1 hg_an))
  · rw [comp_antiholo_eq F γ₁, comp_antiholo_eq F γ₂]
    exact kasnerConformalInvariant_antiholomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hgs_an hgs' hden

/-- **Unconditional unsigned `ConformalAt` invariance of Kasner's invariant (`main.tex` line 224)**:
for any `C¹` map `F : ℝ² → ℝ²` that is angle-preserving (`ConformalAt`) on a neighborhood of
`γ₁ t₀`, the absolute value `|kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀|` equals
`|kasnerConformalInvariant γ₁ γ₂ t₀|` regardless of orientation. -/
theorem abs_kasnerConformalInvariant_conformalAt_comp
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hpt : γ₁ t₀ = γ₂ t₀) (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0)
    (htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀)
    (hFc1 : ContDiffAt ℝ 1 F (γ₁ t₀)) (hconf : ∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt F p)
    (hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀) :
    |kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀| = |kasnerConformalInvariant γ₁ γ₂ t₀| := by
  rcases analyticAt_or_analyticAt_comp_star_of_conformalAt hFc1 hconf with
      ⟨_, hg_an, hg'⟩ | ⟨_, hgs_an, hgs'⟩
  · rw [comp_holo_eq F γ₁, comp_holo_eq F γ₂,
      kasnerConformalInvariant_holomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hg_an hg' hden]
  · rw [comp_antiholo_eq F γ₁, comp_antiholo_eq F γ₂]
    exact abs_kasnerConformalInvariant_antiholomorphic_comp hγ₁ hγ₂ hpt hγ₁' hγ₂' htan hgs_an hgs'
      hden

/-- **Circle inversion is conformal and orientation-reversing (`main.tex` line 224)**: for any
center `c`, nonzero radius `R`, and point `x ≠ c` in `ℝ²`, `EuclideanGeometry.inversion c R` is
`ConformalAt` at `x` and reverses planar orientation
(`planarCross (fderiv ℝ (inversion c R) x e₀) (fderiv ℝ (inversion c R) x (rot90 e₀)) < 0` for
`e₀ ≠ 0`). -/
theorem conformalAt_inversion
    {c x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ c) :
    ConformalAt (EuclideanGeometry.inversion c R) x ∧
      ∀ e₀ : EuclideanSpace ℝ (Fin 2), e₀ ≠ 0 →
        planarCross (fderiv ℝ (EuclideanGeometry.inversion c R) x e₀)
          (fderiv ℝ (EuclideanGeometry.inversion c R) x (rot90 e₀)) < 0 := by
  constructor
  · rw [conformalAt_iff']
    refine ⟨(R / dist x c) ^ 4, ?_, fun u v ↦ EuclideanGeometry.inner_fderiv_inversion c x R u v⟩
    have hdist : dist x c ≠ 0 := dist_ne_zero.mpr hx
    positivity
  · intro e₀ he₀
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (fderiv ℝ (EuclideanGeometry.inversion c R) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    rw [← stdPlanarOrientation_areaForm]
    change stdPlanarOrientation.areaForm (L e₀) (L (rot90 e₀)) < 0
    rw [Orientation.areaForm_to_volumeForm]
    have hcomp : stdPlanarOrientation.volumeForm ![L e₀, L (rot90 e₀)] =
        (stdPlanarOrientation.volumeForm.compLinearMap L) ![e₀, rot90 e₀] := by
      rw [AlternatingMap.compLinearMap_apply]
      congr 1; ext i; fin_cases i <;> rfl
    rw [hcomp, AlternatingMap.compLinearMap_eq_det_smul b, smul_apply, smul_eq_mul,
      ← Orientation.areaForm_to_volumeForm, stdPlanarOrientation_areaForm, planarCross_self_rot90]
    exact mul_neg_of_neg_of_pos (EuclideanGeometry.det_fderiv_inversion_neg hR hx)
      (sq_pos_of_pos (norm_pos_iff.mpr he₀))

/-- **Unsigned generalized-circle curvature-difference scaling under `ConformalAt` maps (`main.tex`
line 224)**: for any `C¹` map `F : ℝ² → ℝ²` angle-preserving (`ConformalAt`) on a neighborhood of
`V`, and any unit tangent `u` (`‖u‖ = 1`) and curvatures `κ₁, κ₂`,
`|κ_{F ∘ γ₁}(0) - κ_{F ∘ γ₂}(0)| = ‖fderiv ℝ F V u‖⁻¹ * |κ₁ - κ₂|` where
`γᵢ = genCircleCurve V u κᵢ`. -/
theorem abs_planarSignedCurvature_sub_genCircleCurve_conformalAt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (κ₁ κ₂ : ℝ)
    (hFc1 : ContDiffAt ℝ 1 F V) (hconf : ∀ᶠ p in 𝓝 V, ConformalAt F p) :
    |planarSignedCurvature (F ∘ genCircleCurve V u κ₁) 0 -
      planarSignedCurvature (F ∘ genCircleCurve V u κ₂) 0| =
      ‖fderiv ℝ F V u‖⁻¹ * |κ₁ - κ₂| := by
  let g : ℂ → ℂ := fun z ↦ planeToComplex (F (planeToComplex.symm z))
  rcases analyticAt_or_analyticAt_comp_star_of_conformalAt hFc1 hconf with
      ⟨_, hg_an, hg'⟩ | ⟨_, hgs_an, hgs'⟩
  · have hg_an' : AnalyticAt ℂ g (planeToComplex V) := hg_an
    have hnorm : ‖deriv g (planeToComplex V)‖ = ‖fderiv ℝ F V u‖ := by
      have hd := (hg_an'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      have hfd : fderiv ℝ g (planeToComplex V) (planeToComplex u) =
          deriv g (planeToComplex V) * planeToComplex u := by
        rw [DFunLike.congr_fun hd (planeToComplex u), ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      rw [← LinearIsometryEquiv.norm_map planeToComplex (fderiv ℝ F V u),
        planeToComplex_fderiv_eq hFc1 u, hfd, norm_mul, LinearIsometryEquiv.norm_map, hu, mul_one]
    rw [comp_holo_eq F (genCircleCurve V u κ₁), comp_holo_eq F (genCircleCurve V u κ₂)]
    change |planarSignedCurvature
        (fun t ↦ planeToComplex.symm (g (planeToComplex (genCircleCurve V u κ₁ t)))) 0 -
      planarSignedCurvature
        (fun t ↦ planeToComplex.symm (g (planeToComplex (genCircleCurve V u κ₂ t)))) 0| = _
    rw [planarSignedCurvature_sub_genCircleCurve_holomorphic_comp hu κ₁ κ₂ hg_an' hg', abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hnorm]
  · have hgs_an' : AnalyticAt ℂ (g ∘ star) (star (planeToComplex V)) := hgs_an
    have hnorm : ‖deriv (g ∘ star) (star (planeToComplex V))‖ = ‖fderiv ℝ F V u‖ := by
      let j : ℂ →L[ℝ] ℂ := Complex.conjCLE
      have hc : fderiv ℝ g (planeToComplex V) =
          (fderiv ℝ (g ∘ star) (star (planeToComplex V))).comp j := by
        have hcomp := ((hgs_an'.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp
          (planeToComplex V) j.hasFDerivAt).fderiv
        rwa [show (g ∘ star) ∘ star = g from funext fun z ↦ by simp] at hcomp
      have hd := (hgs_an'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      have hfd : fderiv ℝ g (planeToComplex V) (planeToComplex u) =
          deriv (g ∘ star) (star (planeToComplex V)) * star (planeToComplex u) := by
        rw [DFunLike.congr_fun hc (planeToComplex u), ContinuousLinearMap.comp_apply,
          show j (planeToComplex u) = star (planeToComplex u) from rfl,
          DFunLike.congr_fun hd (star (planeToComplex u)),
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, mul_comm]
      rw [← LinearIsometryEquiv.norm_map planeToComplex (fderiv ℝ F V u),
        planeToComplex_fderiv_eq hFc1 u, hfd, norm_mul, norm_star, LinearIsometryEquiv.norm_map,
        hu, mul_one]
    rw [comp_antiholo_eq F (genCircleCurve V u κ₁), comp_antiholo_eq F (genCircleCurve V u κ₂)]
    change |planarSignedCurvature
        (fun t ↦ planeToComplex.symm ((g ∘ star) (star (planeToComplex (genCircleCurve V u κ₁ t)))))
        0 -
      planarSignedCurvature
        (fun t ↦ planeToComplex.symm ((g ∘ star) (star (planeToComplex (genCircleCurve V u κ₂ t)))))
        0| = _
    rw [planarSignedCurvature_sub_genCircleCurve_antiholomorphic_comp hu κ₁ κ₂ hgs_an' hgs',
      abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hnorm]

end AnglePreservingConformalInvariance

end Papers.arxiv_2206_09499
