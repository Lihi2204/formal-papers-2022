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

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2206_00329.Dispersion

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Radial Fourier Transform, Slice Integration by Parts, and Critical Stability Constant

This module establishes the analytical properties of the two-dimensional Fourier transform
`fourierTransform2D` and its real radial profile `radialFourierTransform` for rotationally
invariant potentials on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, together with
integration by parts along coordinate slices, Riemann–Lebesgue high-frequency decay of
`z * radialFourierTransform ϕ z`, and finiteness and attainment of the critical stability
constant `stabilityConst`.

## Main declarations

* `Papers.arxiv_2206_00329.IsRotationallyInvariant.neg_eq`,
  `fourierTransform2D_im_eq_zero`, `fourierTransform2D_eq_ofReal_re`,
  `fourierTransform2D_re_eq_integral_cos`: evenness, reality, and cosine integral representation
  of the 2D Fourier transform of a rotationally invariant integrable potential.
* `Papers.arxiv_2206_00329.fourierTransform2D_eq_of_norm_eq`,
  `fourierTransform2D_eq_radialFourierTransform`, `radialFourierTransform_neg`,
  `radialFourierTransform_abs`, `continuous_radialFourierTransform`: rotational invariance,
  radial reduction, evenness, and continuity of `radialFourierTransform`.
* `Papers.arxiv_2206_00329.fourier_slice_integration_by_parts`,
  `abs_mul_radialFourierTransform_le`, `tendsto_mul_radialFourierTransform_atTop`: slice
  integration by parts, `L¹` gradient bound, and Riemann–Lebesgue decay at infinity.
* `Papers.arxiv_2206_00329.bddAbove_sq_mul_radialFourierTransform_sq`,
  `isGreatest_stabilityConst`, `stabilityConst_nonneg`,
  `stabilityConst_le_sq_integral_norm_gradient`: boundedness and attainment of the global
  maximum `stabilityConst`.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 4.1, lines 491–495: reality and rotational
    invariance of `fourierTransform2D` and reduction to `radialFourierTransform`.
  * Section 4.1, `\eqref{eq:c_0}`, lines 510–526: integration by parts,
    boundedness of `|z| |ϕ̂_z|`, and attainment/finiteness of `c₀ = max_{z ≥ 0} z² ϕ̂_z²`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology FourierTransform

namespace Papers.arxiv_2206_00329

section RadialSymmetryAndContinuity

/-- Any rotationally invariant scalar function on `ℝ²` is even. -/
theorem IsRotationallyInvariant.neg_eq {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ϕ (-x) = ϕ x := by
  rw [isRotationallyInvariant_def] at hrot
  exact hrot (-x) x (norm_neg x)

private theorem norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have hr : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hr, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_I_mul_ofReal (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) = (Real.cos r : ℂ) - Complex.I * (Real.sin r : ℂ) := by
  have hr : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hr, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem integrable_exp_mul_ofReal {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hint : Integrable ϕ volume) (k : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ)) * (ϕ x : ℂ)) volume := by
  refine hint.norm.mono' ?_ ?_
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ))) := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real]

/-- For a rotationally invariant integrable potential `ϕ` on `ℝ²`, the imaginary part of
`fourierTransform2D ϕ k` vanishes for every wave vector `k`. -/
theorem fourierTransform2D_im_eq_zero {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    (fourierTransform2D ϕ k).im = 0 := by
  rw [fourierTransform2D_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (integrable_exp_mul_ofReal hint k)]
  have him : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.imCLM (Complex.exp (-Complex.I * (⟪k, x⟫ : ℂ)) * (ϕ x : ℂ))) =
      fun x ↦ -Real.sin ⟪k, x⟫ * ϕ x := by
    ext x
    rw [Complex.imCLM_apply, exp_neg_I_mul_ofReal]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]
  rw [him]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -Real.sin ⟪k, x⟫ * ϕ x
  have hneg_mp : MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)))
      volume volume :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hcomp : ∫ x, F (-x) = ∫ x, F x :=
    hneg_mp.integral_comp (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding F
  have hodd : ∀ x, F (-x) = -F x := fun x ↦ by
    simp only [F, inner_neg_right, Real.sin_neg, hrot.neg_eq x]; ring
  simp_rw [hodd, integral_neg] at hcomp
  linarith

/-- For a rotationally invariant integrable potential `ϕ`, `fourierTransform2D ϕ k` coincides
with the complex coercion of its real part. -/
theorem fourierTransform2D_eq_ofReal_re {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D ϕ k = ((fourierTransform2D ϕ k).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [fourierTransform2D_im_eq_zero hrot hint k]

/-- For any integrable real-valued potential `ϕ` on `ℝ²`, the real part of
`fourierTransform2D ϕ k` equals `∫ x, cos ⟪k, x⟫ * ϕ x`. -/
theorem fourierTransform2D_re_eq_integral_cos {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hint : Integrable ϕ volume) (k : EuclideanSpace ℝ (Fin 2)) :
    (fourierTransform2D ϕ k).re =
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.cos ⟪k, x⟫ * ϕ x := by
  rw [fourierTransform2D_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_exp_mul_ofReal hint k)]
  congr 1 with x
  rw [Complex.reCLM_apply, exp_neg_I_mul_ofReal]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Orthogonal linear isometry on `ℝ²` mapping the standard frame `(e₀, e₁)` to `(u, rot90 u)`
for any unit vector `u`. -/
private noncomputable def frameIsometry {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • u + x 1 • rot90 u
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun y :=
    ⟪y, u⟫ • EuclideanSpace.single 0 (1 : ℝ) +
      ⟪y, rot90 u⟫ • EuclideanSpace.single 1 (1 : ℝ)
  left_inv x := by
    dsimp only
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hrr : ⟪rot90 u, rot90 u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
    have h0 : ⟪x 0 • u + x 1 • rot90 u, u⟫ = x 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, huu, inner_rot90_left]; simp
    have h1 : ⟪x 0 • u + x 1 • rot90 u, rot90 u⟫ = x 1 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_rot90_right, hrr]; simp
    rw [h0, h1]
    ext j; fin_cases j <;> simp [EuclideanSpace.single]
  right_inv y := by
    dsimp only
    have h0 : (⟪y, u⟫ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ⟪y, rot90 u⟫ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = ⟪y, u⟫ := by
      simp [EuclideanSpace.single]
    have h1 : (⟪y, u⟫ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ⟪y, rot90 u⟫ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = ⟪y, rot90 u⟫ := by
      simp [EuclideanSpace.single]
    rw [h0, h1, ← eq_inner_smul_add_inner_rot90_smul hu y]
  norm_map' x := by
    change ‖x 0 • u + x 1 • rot90 u‖ = ‖x‖
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hrr : ⟪rot90 u, rot90 u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
    have hsq : ‖x 0 • u + x 1 • rot90 u‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu (x 0 • u + x 1 • rot90 u)]
      have h0 : ⟪x 0 • u + x 1 • rot90 u, u⟫ = x 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, huu, inner_rot90_left]; simp
      have h1 : ⟪x 0 • u + x 1 • rot90 u, rot90 u⟫ = x 1 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_rot90_right, hrr]; simp
      rw [h0, h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (x 0 • u + x 1 • rot90 u), norm_nonneg x]

private theorem fourierTransform2D_eq_norm_single {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D ϕ k =
      fourierTransform2D ϕ (‖k‖ • EuclideanSpace.single 0 (1 : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [fourierTransform2D_eq_ofReal_re hrot hint k,
      fourierTransform2D_eq_ofReal_re hrot hint (‖k‖ • EuclideanSpace.single 0 (1 : ℝ)),
      fourierTransform2D_re_eq_integral_cos hint k,
      fourierTransform2D_re_eq_integral_cos hint (‖k‖ • EuclideanSpace.single 0 (1 : ℝ))]
    congr 1
    have hknorm : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk0
    let u : EuclideanSpace ℝ (Fin 2) := ‖k‖⁻¹ • k
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hknorm]
    let e := frameIsometry hu
    have hek : e (‖k‖ • EuclideanSpace.single 0 (1 : ℝ)) = k := by
      change (‖k‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 • u +
        (‖k‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 • rot90 u = k
      simp [EuclideanSpace.single, u, smul_smul, mul_inv_cancel₀ hknorm]
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding (fun y ↦ Real.cos ⟪k, y⟫ * ϕ y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hphi : ϕ (e x) = ϕ x := by
      rw [isRotationallyInvariant_def] at hrot
      exact hrot (e x) x (e.norm_map x)
    have hinner : ⟪k, e x⟫ = ⟪‖k‖ • EuclideanSpace.single 0 (1 : ℝ), x⟫ := by
      nth_rw 1 [← hek]
      exact e.inner_map_map _ _
    rw [hinner, hphi]

/-- For a rotationally invariant integrable potential `ϕ`, `fourierTransform2D ϕ` depends on the
wave vector `k` only through its Euclidean norm `‖k‖`. -/
theorem fourierTransform2D_eq_of_norm_eq {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    {k₁ k₂ : EuclideanSpace ℝ (Fin 2)} (hk : ‖k₁‖ = ‖k₂‖) :
    fourierTransform2D ϕ k₁ = fourierTransform2D ϕ k₂ := by
  rw [fourierTransform2D_eq_norm_single hrot hint k₁,
    fourierTransform2D_eq_norm_single hrot hint k₂, hk]

/-- For a rotationally invariant integrable potential `ϕ`, `fourierTransform2D ϕ k` equals
`radialFourierTransform ϕ ‖k‖` cast to `ℂ`. -/
theorem fourierTransform2D_eq_radialFourierTransform {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierTransform2D ϕ k = (radialFourierTransform ϕ ‖k‖ : ℂ) := by
  rw [radialFourierTransform_def, fourierTransform2D_eq_norm_single hrot hint k,
    ← fourierTransform2D_eq_ofReal_re hrot hint (‖k‖ • EuclideanSpace.single 0 (1 : ℝ))]

/-- For a rotationally invariant integrable potential `ϕ`, `radialFourierTransform ϕ` is an even
function on `ℝ`. -/
theorem radialFourierTransform_neg {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume) (z : ℝ) :
    radialFourierTransform ϕ (-z) = radialFourierTransform ϕ z := by
  rw [radialFourierTransform_def, radialFourierTransform_def]
  have hnorm :
      ‖(-z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
        ‖z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by simp [norm_smul]
  rw [fourierTransform2D_eq_of_norm_eq hrot hint hnorm]

/-- For a rotationally invariant integrable potential `ϕ`, `radialFourierTransform ϕ |z|` equals
`radialFourierTransform ϕ z` for every `z ∈ ℝ`. -/
theorem radialFourierTransform_abs {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume) (z : ℝ) :
    radialFourierTransform ϕ |z| = radialFourierTransform ϕ z := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz, radialFourierTransform_neg hrot hint z]

/-- For any integrable potential `ϕ` on `ℝ²`, `radialFourierTransform ϕ` is continuous on `ℝ`. -/
theorem continuous_radialFourierTransform {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hint : Integrable ϕ volume) :
    Continuous (radialFourierTransform ϕ) := by
  have heq : radialFourierTransform ϕ =
      fun z : ℝ ↦
        Complex.re
          (∫ x : EuclideanSpace ℝ (Fin 2),
            Complex.exp (-Complex.I * (⟪z • EuclideanSpace.single 0 (1 : ℝ), x⟫ : ℂ)) *
              (ϕ x : ℂ)) := by
    ext z; rw [radialFourierTransform_def, fourierTransform2D_def]
  rw [heq]
  refine Complex.continuous_re.comp (MeasureTheory.continuous_of_dominated ?_ ?_ hint.norm ?_)
  · intro z
    exact (integrable_exp_mul_ofReal hint
      (z • EuclideanSpace.single 0 (1 : ℝ))).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real]
  · exact Filter.Eventually.of_forall fun x ↦ by
      have hlin : Continuous (fun z : ℝ ↦ ⟪z • EuclideanSpace.single 0 (1 : ℝ), x⟫) := by
        simp_rw [inner_smul_left, RCLike.conj_to_real]; fun_prop
      fun_prop

end RadialSymmetryAndContinuity

section SliceIntegrationByParts

/-- Measure-preserving equivalence `ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2)` sending `(y, t)` to
`WithLp.toLp 2 ![t, y]`. -/
private noncomputable def swapProdToEucl : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem swapProdToEucl_apply (y t : ℝ) :
    swapProdToEucl (y, t) = WithLp.toLp 2 ![t, y] :=
  rfl

private theorem measurePreserving_swapProdToEucl :
    MeasurePreserving swapProdToEucl volume volume :=
  (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).trans
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm)

/-- If an integrable scalar function on `ℝ` converges at `+∞`, its limit is `0`. -/
private theorem eq_zero_of_integrable_of_tendsto_atTop {ψ : ℝ → ℝ} {L : ℝ}
    (hψ : Integrable ψ volume) (htend : Tendsto ψ atTop (𝓝 L)) :
    L = 0 := by
  by_contra hL
  have hpos : 0 < |L| := abs_pos.mpr hL
  have hnorm_tend : Tendsto (fun t ↦ ‖ψ t‖) atTop (𝓝 |L|) := by
    have h := htend.norm; rwa [Real.norm_eq_abs] at h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hnorm_tend.eventually (Ici_mem_nhds (half_lt_self hpos)))
  let I := ∫ t : ℝ, ‖ψ t‖
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let R := M + 2 * (I + 1) / |L|
  have hMR : M ≤ R := by
    have : 0 ≤ 2 * (I + 1) / |L| := by positivity
    linarith
  have hconst_le : ∫ _ in M..R, (|L| / 2) ≤ ∫ t in M..R, ‖ψ t‖ :=
    intervalIntegral.integral_mono_on hMR intervalIntegrable_const hψ.norm.intervalIntegrable
      fun t ht ↦ hM t ht.1
  have hint_le : ∫ t in M..R, ‖ψ t‖ ≤ I := by
    rw [intervalIntegral.integral_of_le hMR]
    exact MeasureTheory.setIntegral_le_integral hψ.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hval : ∫ _ in M..R, (|L| / 2) = I + 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show R - M = 2 * (I + 1) / |L| by ring]
    field_simp [hpos.ne']
  linarith

/-- An absolutely continuous function on `ℝ` with `ψ, deriv ψ ∈ L¹(ℝ)` vanishes at `±∞`. -/
private theorem tendsto_zero_atTop_and_atBot_of_ac {ψ : ℝ → ℝ}
    (hψ : Integrable ψ volume) (hdψ : Integrable (deriv ψ) volume)
    (hac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval ψ a b) :
    Tendsto ψ atTop (𝓝 0) ∧ Tendsto (fun R : ℝ ↦ ψ (-R)) atTop (𝓝 0) := by
  constructor
  · let L := ψ 0 + ∫ t in Ioi (0 : ℝ), deriv ψ t
    have hftc : ∀ R : ℝ, ψ R = ψ 0 + ∫ t in (0 : ℝ)..R, deriv ψ t := fun R ↦ by
      rw [(hac 0 R).integral_deriv_eq_sub]; ring
    have htend : Tendsto ψ atTop (𝓝 L) :=
      (tendsto_const_nhds.add
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hdψ.integrableOn
          tendsto_id)).congr fun R ↦ (hftc R).symm
    rwa [eq_zero_of_integrable_of_tendsto_atTop hψ htend] at htend
  · let L' := ψ 0 - ∫ t in Iic (0 : ℝ), deriv ψ t
    have hftc : ∀ R : ℝ, ψ (-R) = ψ 0 - ∫ t in (-R)..(0 : ℝ), deriv ψ t := fun R ↦ by
      rw [(hac (-R) 0).integral_deriv_eq_sub]; ring
    have htend : Tendsto (fun R : ℝ ↦ ψ (-R)) atTop (𝓝 L') :=
      (tendsto_const_nhds.sub
        (MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 hdψ.integrableOn
          tendsto_neg_atTop_atBot)).congr fun R ↦ (hftc R).symm
    have hneg_mp : MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := ℝ)) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    have hψ_neg : Integrable (fun R : ℝ ↦ ψ (-R)) volume :=
      (hneg_mp.integrable_comp_emb
        (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding).mpr hψ
    rwa [eq_zero_of_integrable_of_tendsto_atTop hψ_neg htend] at htend

/-- One-dimensional integration by parts on `ℝ` against a `C¹` test function `u` with bounded
value and derivative. -/
private theorem integral_mul_slice_deriv_eq {u ψ ψ' : ℝ → ℝ}
    (hu_cd : ContDiff ℝ 1 u)
    (hu_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C)
    (hdu_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖deriv u t‖ ≤ C)
    (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable ψ' volume)
    (hψ_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval ψ a b)
    (hψ_deriv : ∀ᵐ t ∂volume, deriv ψ t = ψ' t) :
    ∫ t : ℝ, u t * ψ' t = -∫ t : ℝ, deriv u t * ψ t := by
  have hdψ_int : Integrable (deriv ψ) volume := hψ'_int.congr (hψ_deriv.mono fun _ ht ↦ ht.symm)
  obtain ⟨htop, hbot⟩ := tendsto_zero_atTop_and_atBot_of_ac hψ_int hdψ_int hψ_ac
  obtain ⟨Cu, hCu⟩ := hu_bdd
  obtain ⟨Cdu, hCdu⟩ := hdu_bdd
  have huψ'_int : Integrable (fun t ↦ u t * ψ' t) volume :=
    (hψ'_int.norm.const_mul (max Cu 0)).mono'
      (hu_cd.continuous.aestronglyMeasurable.mul hψ'_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hCu t).trans (le_max_left _ _)) (norm_nonneg _))
  have hduψ_int : Integrable (fun t ↦ deriv u t * ψ t) volume :=
    (hψ_int.norm.const_mul (max Cdu 0)).mono'
      ((hu_cd.continuous_deriv le_rfl).aestronglyMeasurable.mul hψ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hCdu t).trans (le_max_left _ _)) (norm_nonneg _))
  have hibp : ∀ R : ℝ,
      ∫ t in (-R)..R, u t * ψ' t =
        u R * ψ R - u (-R) * ψ (-R) - ∫ t in (-R)..R, deriv u t * ψ t := fun R ↦ by
    have hae : ∫ t in (-R)..R, u t * ψ' t = ∫ t in (-R)..R, u t * deriv ψ t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hψ_deriv] with t ht _ using by rw [ht]
    rw [hae]
    exact (hu_cd.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul
      (hψ_ac (-R) R)
  have hbnd_top : Tendsto (fun R : ℝ ↦ u R * ψ R) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_) (by simpa using htop.norm.const_mul (max Cu 0))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hCu R).trans (le_max_left _ _)) (norm_nonneg _)
  have hbnd_bot : Tendsto (fun R : ℝ ↦ u (-R) * ψ (-R)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_) (by simpa using hbot.norm.const_mul (max Cu 0))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hCu (-R)).trans (le_max_left _ _)) (norm_nonneg _)
  have hlhs : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, u t * ψ' t) atTop
      (𝓝 (∫ t : ℝ, u t * ψ' t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral huψ'_int tendsto_neg_atTop_atBot tendsto_id
  have hrhs : Tendsto
      (fun R : ℝ ↦ u R * ψ R - u (-R) * ψ (-R) - ∫ t in (-R)..R, deriv u t * ψ t) atTop
      (𝓝 (-∫ t : ℝ, deriv u t * ψ t)) := by
    simpa using (hbnd_top.sub hbnd_bot).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hduψ_int tendsto_neg_atTop_atBot tendsto_id)
  simp_rw [hibp] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private theorem slice_complex_ibp {ψ ψ' : ℝ → ℝ}
    (hψ_int : Integrable ψ volume)
    (hψ'_int : Integrable ψ' volume)
    (hψ_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval ψ a b)
    (hψ_deriv : ∀ᵐ t ∂volume, deriv ψ t = ψ' t) (z : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * ((z * t : ℝ) : ℂ)) * (ψ' t : ℂ) =
      Complex.I * (z : ℂ) *
        ∫ t : ℝ, Complex.exp (-Complex.I * ((z * t : ℝ) : ℂ)) * (ψ t : ℂ) := by
  have hdcos : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.cos (z * s)) t = -z * Real.sin (z * t) := fun t ↦ by
    have h := (Real.hasDerivAt_cos (z * t)).scomp t ((hasDerivAt_id t).const_mul z)
    erw [h.deriv]; simp only [smul_eq_mul]; ring
  have hdsin : ∀ t : ℝ, deriv (fun s : ℝ ↦ Real.sin (z * s)) t = z * Real.cos (z * t) := fun t ↦ by
    have h := (Real.hasDerivAt_sin (z * t)).scomp t ((hasDerivAt_id t).const_mul z)
    erw [h.deriv]; simp only [smul_eq_mul]; ring
  have hcos_ibp : ∫ t : ℝ, Real.cos (z * t) * ψ' t =
      z * ∫ t : ℝ, Real.sin (z * t) * ψ t := by
    have h1 := integral_mul_slice_deriv_eq (u := fun s ↦ Real.cos (z * s)) (by fun_prop)
      ⟨1, fun t ↦ by simp [Real.abs_cos_le_one]⟩
      ⟨|z|, fun t ↦ by
        rw [hdcos, Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _)⟩
      hψ_int hψ'_int hψ_ac hψ_deriv
    simp_rw [hdcos, mul_assoc, neg_mul, integral_neg, integral_const_mul, neg_neg] at h1
    exact h1
  have hsin_ibp : ∫ t : ℝ, Real.sin (z * t) * ψ' t =
      -(z * ∫ t : ℝ, Real.cos (z * t) * ψ t) := by
    have h1 := integral_mul_slice_deriv_eq (u := fun s ↦ Real.sin (z * s)) (by fun_prop)
      ⟨1, fun t ↦ by simp [Real.abs_sin_le_one]⟩
      ⟨|z|, fun t ↦ by
        rw [hdsin, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one _)⟩
      hψ_int hψ'_int hψ_ac hψ_deriv
    simp_rw [hdsin, mul_assoc, integral_const_mul] at h1
    exact h1
  have hexp_int : ∀ {g : ℝ → ℝ}, Integrable g volume →
      ∫ t : ℝ, Complex.exp (-Complex.I * ((z * t : ℝ) : ℂ)) * (g t : ℂ) =
        ((∫ t : ℝ, Real.cos (z * t) * g t : ℝ) : ℂ) -
          Complex.I * ((∫ t : ℝ, Real.sin (z * t) * g t : ℝ) : ℂ) := fun {g} hg ↦ by
    have hcos_re : Integrable (fun t : ℝ ↦ Real.cos (z * t) * g t) volume := by
      refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · have hc : Continuous (fun t : ℝ ↦ Real.cos (z * t)) := by fun_prop
        exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsin_re : Integrable (fun t : ℝ ↦ Real.sin (z * t) * g t) volume := by
      refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · have hs : Continuous (fun t : ℝ ↦ Real.sin (z * t)) := by fun_prop
        exact hs.aestronglyMeasurable.mul hg.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hcos_g : Integrable (fun t : ℝ ↦ Complex.ofRealCLM (Real.cos (z * t) * g t)) volume :=
      Complex.ofRealCLM.integrable_comp hcos_re
    have hsin_g : Integrable
        (fun t : ℝ ↦ Complex.I * Complex.ofRealCLM (Real.sin (z * t) * g t)) volume :=
      (Complex.ofRealCLM.integrable_comp hsin_re).const_mul Complex.I
    have hrewrite : (fun t : ℝ ↦ Complex.exp (-Complex.I * ((z * t : ℝ) : ℂ)) * (g t : ℂ)) =
        fun t : ℝ ↦ Complex.ofRealCLM (Real.cos (z * t) * g t) -
          Complex.I * Complex.ofRealCLM (Real.sin (z * t) * g t) := by
      ext t; rw [exp_neg_I_mul_ofReal]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
    rw [hrewrite, integral_sub hcos_g hsin_g, integral_const_mul,
      Complex.ofRealCLM.integral_comp_comm hcos_re,
      Complex.ofRealCLM.integral_comp_comm hsin_re]
    rfl
  rw [hexp_int hψ'_int, hexp_int hψ_int, hcos_ibp, hsin_ibp]
  push_cast
  linear_combination ((z : ℂ) * ((∫ t : ℝ, Real.sin (z * t) * ψ t : ℝ) : ℂ)) * Complex.I_sq

private theorem deriv_slice_eq_gradient_zero {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} {t y : ℝ}
    (hd : DifferentiableAt ℝ ϕ (WithLp.toLp 2 ![t, y])) :
    deriv (fun s : ℝ ↦ ϕ (WithLp.toLp 2 ![s, y])) t =
      gradient ϕ (WithLp.toLp 2 ![t, y]) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    s • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ)
  have hγ_eq : ∀ s : ℝ, γ s = WithLp.toLp 2 ![s, y] := fun s ↦ by
    ext j; fin_cases j <;> simp [γ, EuclideanSpace.single]
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single 0 (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single 0 1) t :=
      (hasDerivAt_id t).smul_const _
    have h2 : HasDerivAt (fun _ : ℝ ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 t :=
      hasDerivAt_const t _
    have h12 := h1.add h2
    simp only [one_smul, add_zero] at h12
    exact h12
  rw [← hγ_eq t] at hd
  have hcomp : HasDerivAt (fun s : ℝ ↦ ϕ (γ s))
      (fderiv ℝ ϕ (γ t) (EuclideanSpace.single 0 (1 : ℝ))) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hγ_deriv
  simp_rw [hγ_eq] at hcomp
  rw [hcomp.deriv, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

private theorem integrable_gradient_coord {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : Integrable (gradient ϕ) volume) (j : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ gradient ϕ x j) volume :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hgrad

/-- Integration by parts along horizontal coordinate slices for the two-dimensional Fourier
transform evaluated at `z • e₀`. -/
theorem fourier_slice_integration_by_parts {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b)
    (z : ℝ) :
    Complex.I * (z : ℂ) * fourierTransform2D ϕ (z • EuclideanSpace.single 0 (1 : ℝ)) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * ((z * x 0 : ℝ) : ℂ)) * ((gradient ϕ x 0 : ℝ) : ℂ) := by
  have hmp := measurePreserving_swapProdToEucl
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (-Complex.I * (⟪z • EuclideanSpace.single 0 (1 : ℝ), x⟫ : ℂ)) * (ϕ x : ℂ)
  let F₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (-Complex.I * ((z * x 0 : ℝ) : ℂ)) * ((gradient ϕ x 0 : ℝ) : ℂ)
  have hF₁_int : Integrable F₁ volume :=
    integrable_exp_mul_ofReal hint (z • EuclideanSpace.single 0 (1 : ℝ))
  have hgrad0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ gradient ϕ x 0) volume :=
    integrable_gradient_coord hgrad 0
  have hF₂_int : Integrable F₂ volume := by
    refine hgrad0.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-Complex.I * ((z * (EuclideanSpace.proj (𝕜 := ℝ) 0 x) : ℝ) : ℂ))) := by
        fun_prop
      exact hc.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hgrad0.aestronglyMeasurable)
    · rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real]
  have hφ_prod : Integrable (ϕ ∘ swapProdToEucl) volume :=
    (hmp.integrable_comp_emb swapProdToEucl.measurableEmbedding).mpr hint
  have hg_prod : Integrable ((fun x ↦ gradient ϕ x 0) ∘ swapProdToEucl) volume :=
    (hmp.integrable_comp_emb swapProdToEucl.measurableEmbedding).mpr hgrad0
  have hF₁_prod : Integrable (F₁ ∘ swapProdToEucl) volume :=
    (hmp.integrable_comp_emb swapProdToEucl.measurableEmbedding).mpr hF₁_int
  have hF₂_prod : Integrable (F₂ ∘ swapProdToEucl) volume :=
    (hmp.integrable_comp_emb swapProdToEucl.measurableEmbedding).mpr hF₂_int
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂volume, DifferentiableAt ℝ ϕ (swapProdToEucl p) :=
    hmp.quasiMeasurePreserving.ae hdiff
  rw [fourierTransform2D_def]
  change Complex.I * (z : ℂ) * (∫ x, F₁ x) = ∫ x, F₂ x
  rw [← hmp.integral_comp' F₁, ← hmp.integral_comp' F₂]
  have hprod1 : ∫ p : ℝ × ℝ, F₁ (swapProdToEucl p) =
      ∫ y : ℝ, ∫ t : ℝ, F₁ (swapProdToEucl (y, t)) :=
    MeasureTheory.integral_prod (fun p ↦ F₁ (swapProdToEucl p)) hF₁_prod
  have hprod2 : ∫ p : ℝ × ℝ, F₂ (swapProdToEucl p) =
      ∫ y : ℝ, ∫ t : ℝ, F₂ (swapProdToEucl (y, t)) :=
    MeasureTheory.integral_prod (fun p ↦ F₂ (swapProdToEucl p)) hF₂_prod
  rw [hprod1, hprod2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hφ_prod.prod_right_ae, hg_prod.prod_right_ae,
    Measure.ae_ae_of_ae_prod hdiff_prod] with y hy_φ hy_g hy_diff
  have hac_y : ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b := fun a b ↦ by
    rcases le_total a b with hab | hba
    · exact hac y a b hab
    · exact (hac y b a hba).symm
  have hderiv_y : ∀ᵐ t ∂volume,
      deriv (fun s ↦ ϕ (WithLp.toLp 2 ![s, y])) t =
        gradient ϕ (WithLp.toLp 2 ![t, y]) 0 := by
    filter_upwards [hy_diff] with t ht using deriv_slice_eq_gradient_zero ht
  have hibp_y := slice_complex_ibp hy_φ hy_g hac_y hderiv_y z
  have hinner_eq : ∀ t : ℝ,
      ⟪z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), WithLp.toLp 2 ![t, y]⟫ = z * t := fun t ↦ by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  simpa only [Function.comp_apply, swapProdToEucl_apply, F₁, F₂, hinner_eq,
    WithLp.ofLp_toLp, Matrix.cons_val_zero] using hibp_y.symm

end SliceIntegrationByParts

section DecayAndStabilityConst

private theorem I_mul_radialFourierTransform_eq_integral {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b)
    (z : ℝ) :
    Complex.I * ((z * radialFourierTransform ϕ z : ℝ) : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * ((z * x 0 : ℝ) : ℂ)) * ((gradient ϕ x 0 : ℝ) : ℂ) := by
  have hreal := fourierTransform2D_eq_ofReal_re hrot hint
    (z • EuclideanSpace.single 0 (1 : ℝ))
  rw [← radialFourierTransform_def] at hreal
  rw [Complex.ofReal_mul, ← mul_assoc, ← hreal]
  exact fourier_slice_integration_by_parts hint hgrad hdiff hac z

/-- Pointwise bound `|z| * |radialFourierTransform ϕ z| ≤ ∫ ‖gradient ϕ x‖ dx` obtained via
coordinate-slice integration by parts. -/
theorem abs_mul_radialFourierTransform_le {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b)
    (z : ℝ) :
    |z| * |radialFourierTransform ϕ z| ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient ϕ x‖ := by
  have hident := I_mul_radialFourierTransform_eq_integral hrot hint hgrad hdiff hac z
  have hnorm_lhs :
      ‖Complex.I * ((z * radialFourierTransform ϕ z : ℝ) : ℂ)‖ =
        |z| * |radialFourierTransform ϕ z| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rw [← hnorm_lhs, hident]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hgrad0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ gradient ϕ x 0) volume :=
    integrable_gradient_coord hgrad 0
  have hint_norm : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖Complex.exp (-Complex.I * ((z * x 0 : ℝ) : ℂ)) * ((gradient ϕ x 0 : ℝ) : ℂ)‖)
      volume := by
    refine hgrad0.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real]
  refine integral_mono hint_norm hgrad.norm fun x ↦ ?_
  rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul, Complex.norm_real, EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Fin.sum_univ_two]
  nlinarith [sq_nonneg ‖gradient ϕ x 1‖]

/-- High-frequency decay `z * radialFourierTransform ϕ z → 0` as `z → +∞` via slice integration
by parts and the Riemann–Lebesgue lemma. -/
theorem tendsto_mul_radialFourierTransform_atTop {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    Tendsto (fun z : ℝ ↦ z * radialFourierTransform ϕ z) atTop (𝓝 0) := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (z / (2 * Real.pi)) • EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  have hg_cocompact : Tendsto g atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin 2)), tendsto_comap_iff]
    have hdiv : Tendsto (fun z : ℝ ↦ z / (2 * Real.pi)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hdiv
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hnonneg : 0 ≤ z / (2 * Real.pi) := div_nonneg hz (by positivity)
    dsimp only [Function.comp_apply, g]
    rw [dist_zero_left, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hnonneg]
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((gradient ϕ x 0 : ℝ) : ℂ)
  have hrl : Tendsto (fun z : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), 𝐞 (-⟪x, g z⟫) • f x)
      atTop (𝓝 (0 : ℂ)) :=
    (tendsto_integral_exp_inner_smul_cocompact f).comp hg_cocompact
  have heq : (fun z : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), 𝐞 (-⟪x, g z⟫) • f x) =
      fun z : ℝ ↦ Complex.I * ((z * radialFourierTransform ϕ z : ℝ) : ℂ) := by
    ext z
    rw [I_mul_radialFourierTransform_eq_integral hrot hint hgrad hdiff hac z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : 2 * Real.pi * (-⟪x, g z⟫) = -(z * x 0) := by
      simp only [g, inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
        one_mul]
      field_simp [Real.pi_ne_zero]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hinner]
    congr 1; push_cast; ring
  rw [heq] at hrl
  have him : Tendsto
      (fun z : ℝ ↦ (Complex.I * ((z * radialFourierTransform ϕ z : ℝ) : ℂ)).im)
      atTop (𝓝 (0 : ℝ)) :=
    (Complex.continuous_im.tendsto (0 : ℂ)).comp hrl
  have him_eq :
      (fun z : ℝ ↦ (Complex.I * ((z * radialFourierTransform ϕ z : ℝ) : ℂ)).im) =
        fun z : ℝ ↦ z * radialFourierTransform ϕ z := by ext z; simp
  rwa [him_eq] at him

/-- The image `(fun z ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Ici 0` is bounded above. -/
theorem bddAbove_sq_mul_radialFourierTransform_sq {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    BddAbove ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Ici (0 : ℝ)) := by
  refine ⟨(∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient ϕ x‖) ^ 2, ?_⟩
  rintro _ ⟨z, -, rfl⟩
  have hle := abs_mul_radialFourierTransform_le hrot hint hgrad hdiff hac z
  have hprod_nonneg : 0 ≤ |z| * |radialFourierTransform ϕ z| := by positivity
  calc
    z ^ 2 * (radialFourierTransform ϕ z) ^ 2
      = (|z| * |radialFourierTransform ϕ z|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    _ ≤ (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient ϕ x‖) ^ 2 :=
      pow_le_pow_left₀ hprod_nonneg hle 2

/-- The critical stability constant `stabilityConst ϕ` is the attained global maximum of
`z ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2` over `[0, ∞)`. -/
theorem isGreatest_stabilityConst {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    IsGreatest ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Ici (0 : ℝ))
      (stabilityConst ϕ) := by
  let g : ℝ → ℝ := fun z ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2
  suffices ∃ z₀ ∈ Ici (0 : ℝ), ∀ z ∈ Ici (0 : ℝ), g z ≤ g z₀ by
    obtain ⟨z₀, hz₀, hmax⟩ := this
    have hgreat : IsGreatest (g '' Ici (0 : ℝ)) (g z₀) := by
      refine ⟨⟨z₀, hz₀, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hmax z hz
    have hg_def : (fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) = g := rfl
    rw [stabilityConst_def, hg_def, hgreat.csSup_eq]
    exact hgreat
  by_cases hzero : ∀ z ∈ Ici (0 : ℝ), g z ≤ 0
  · refine ⟨0, (le_rfl : (0 : ℝ) ∈ Ici 0), fun z hz ↦ ?_⟩
    simpa [g] using hzero z hz
  · push Not at hzero
    obtain ⟨z₁, hz₁, hg₁⟩ := hzero
    have htend : Tendsto g atTop (𝓝 0) := by
      have h1 := (tendsto_mul_radialFourierTransform_atTop hrot hint hgrad hdiff hac).pow 2
      simpa [g, mul_pow] using h1
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hg₁))
    let R := max z₁ R₀
    have hz₁_mem : z₁ ∈ Icc (0 : ℝ) R := ⟨hz₁, le_max_left _ _⟩
    have hg_cont : Continuous g :=
      (continuous_pow 2).mul ((continuous_radialFourierTransform hint).pow 2)
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨z₁, hz₁_mem⟩ hg_cont.continuousOn
    refine ⟨z₀, hz₀_mem.1, fun z hz ↦ ?_⟩
    rcases le_or_gt z R with hzR | hzR
    · exact hz₀_max ⟨hz, hzR⟩
    · exact (hR₀ z ((le_max_right z₁ R₀).trans hzR.le)).le.trans (hz₀_max hz₁_mem)

/-- The critical stability constant `stabilityConst ϕ` is nonnegative. -/
theorem stabilityConst_nonneg (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ stabilityConst ϕ := by
  rw [stabilityConst_def]
  apply Real.sSup_nonneg
  rintro _ ⟨z, -, rfl⟩
  positivity

/-- The critical stability constant `stabilityConst ϕ` is bounded above by the square of the
`L¹` norm of `gradient ϕ`. -/
theorem stabilityConst_le_sq_integral_norm_gradient {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hrot : IsRotationallyInvariant ϕ)
    (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume)
    (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    stabilityConst ϕ ≤ (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient ϕ x‖) ^ 2 := by
  obtain ⟨⟨z₀, -, hz₀_eq⟩, -⟩ := isGreatest_stabilityConst hrot hint hgrad hdiff hac
  rw [← hz₀_eq]
  have hle := abs_mul_radialFourierTransform_le hrot hint hgrad hdiff hac z₀
  have hprod_nonneg : 0 ≤ |z₀| * |radialFourierTransform ϕ z₀| := by positivity
  calc
    z₀ ^ 2 * (radialFourierTransform ϕ z₀) ^ 2
      = (|z₀| * |radialFourierTransform ϕ z₀|) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
    _ ≤ (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient ϕ x‖) ^ 2 :=
      pow_le_pow_left₀ hprod_nonneg hle 2

end DecayAndStabilityConst

end Papers.arxiv_2206_00329
