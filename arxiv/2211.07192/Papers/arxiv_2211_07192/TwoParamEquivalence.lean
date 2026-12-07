module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192,
   DOI: https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07192.LandauReduction
public import Papers.arxiv_2211_07192.StarRepresentation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Full Two-Parameter Unitary Equivalence for `(2.1)`

Formalizes the full unitary equivalence across arbitrary `(r, s)` and `(r', s')` in `ℝ × ℝ` for
the two-parameter `(2.1)` operators `(twoParamPosXOp, twoParamPosYOp, twoParamKinMomXOp,
twoParamKinMomYOp)` of Chowdhury and Chowdhury (`arXiv:2211.07192`, Section 2) on `𝓢(Plane2D, ℂ)`
and `Lp ℂ 2 (volume : Measure Plane2D)`, under standard Lean axioms: quadratic phase unitaries
(`quadPhaseSchwartz`, `quadPhaseL2`), Bayen–Flato `s`-intertwining, gauge-`r` intertwining at
`s = 1` (`twoParamRShiftSchwartzEquiv`, `twoParamRShiftL2Equiv`), full `(r, s) ↔ (r', s')`
equivalence (`twoParamSchwartzEquiv`, `twoParamL2Equiv`), and the concrete non-vacuity witness
`exists_nondegenerate_twoParamEquiv_witness`.
-/

public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory SchwartzMap
open scoped InnerProductSpace LineDeriv Real SchwartzMap

section QuadraticPhase

/-- The quadratic phase `p ↦ exp(i (a p₀² + b p₀ p₁ + c p₁²))` has temperate growth. -/
theorem hasTemperateGrowth_quadPhase (a b c : ℝ) :
    Function.HasTemperateGrowth (fun p : Plane2D ↦
      Complex.exp (Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ))) := by
  have h0 : Function.HasTemperateGrowth (fun p : Plane2D ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane2D →L[ℝ] ℝ).hasTemperateGrowth
  have h1 : Function.HasTemperateGrowth (fun p : Plane2D ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane2D →L[ℝ] ℝ).hasTemperateGrowth
  have h00 : Function.HasTemperateGrowth (fun p : Plane2D ↦ a * p 0 ^ 2) := by
    convert (Function.HasTemperateGrowth.const a).mul (h0.mul h0) using 1; ext p; simp [sq]
  have h01 : Function.HasTemperateGrowth (fun p : Plane2D ↦ b * p 0 * p 1) := by
    convert ((Function.HasTemperateGrowth.const b).mul h0).mul h1 using 1
  have h11 : Function.HasTemperateGrowth (fun p : Plane2D ↦ c * p 1 ^ 2) := by
    convert (Function.HasTemperateGrowth.const c).mul (h1.mul h1) using 1; ext p; simp [sq]
  have hpoly : Function.HasTemperateGrowth
      (fun p : Plane2D ↦ a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2) := (h00.add h01).add h11
  convert Complex.hasTemperateGrowth_exp_mul_I.comp hpoly using 1
  ext p; simp only [Function.comp_apply]; congr 1; ring

private lemma smulLeftCLM_quadPhase_cancel (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦
      Complex.exp (Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)))
      (SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦
        Complex.exp (Complex.I *
          (((-a) * p 0 ^ 2 + (-b) * p 0 * p 1 + (-c) * p 1 ^ 2 : ℝ) : ℂ))) ψ) = ψ := by
  ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadPhase a b c),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadPhase (-a) (-b) (-c)),
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    show Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ) +
      Complex.I * (((-a) * p 0 ^ 2 + (-b) * p 0 * p 1 + (-c) * p 1 ^ 2 : ℝ) : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, one_mul]

/-- Unitary quadratic phase multiplication `ψ ↦ exp(i (a x² + b x y + c y²)) ψ` on Schwartz space.
-/
noncomputable def quadPhaseSchwartz (a b c : ℝ) : 𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) where
  toLinearMap := (SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ Complex.exp (Complex.I *
    ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)))).toLinearMap
  invFun := SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ Complex.exp (Complex.I *
    (((-a) * p 0 ^ 2 + (-b) * p 0 * p 1 + (-c) * p 1 ^ 2 : ℝ) : ℂ)))
  left_inv ψ := by
    change SchwartzMap.smulLeftCLM ℂ _ (SchwartzMap.smulLeftCLM ℂ _ ψ) = ψ
    simpa only [neg_neg] using smulLeftCLM_quadPhase_cancel (-a) (-b) (-c) ψ
  right_inv ψ := smulLeftCLM_quadPhase_cancel a b c ψ
  continuous_toFun := (SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ Complex.exp (Complex.I *
    ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)))).continuous
  continuous_invFun := (SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ Complex.exp (Complex.I *
    (((-a) * p 0 ^ 2 + (-b) * p 0 * p 1 + (-c) * p 1 ^ 2 : ℝ) : ℂ)))).continuous

@[simp] theorem quadPhaseSchwartz_apply (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    quadPhaseSchwartz a b c ψ p =
      Complex.exp (Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)) * ψ p := by
  change SchwartzMap.smulLeftCLM ℂ _ ψ p = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadPhase a b c), smul_eq_mul]

@[simp] theorem quadPhaseSchwartz_symm_apply (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (quadPhaseSchwartz a b c).symm ψ = quadPhaseSchwartz (-a) (-b) (-c) ψ := by rfl

/-- Quadratic phase multiplication preserves the `L²` norm of Schwartz functions. -/
theorem norm_quadPhaseSchwartz_toLp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    ‖(quadPhaseSchwartz a b c ψ).toLp 2 (volume : Measure Plane2D)‖ =
      ‖ψ.toLp 2 (volume : Measure Plane2D)‖ := by
  rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top,
    SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [quadPhaseSchwartz_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Unitary quadratic phase multiplication on `Lp ℂ 2 (volume : Measure Plane2D)`. -/
noncomputable def quadPhaseL2 (a b c : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (quadPhaseSchwartz a b c).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane
    (fun ψ ↦ show ‖(quadPhaseSchwartz a b c ψ).toLp 2 volume‖ = ‖ψ.toLp 2 volume‖ from
      norm_quadPhaseSchwartz_toLp a b c ψ)

@[simp] theorem quadPhaseL2_toLp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseL2 a b c (ψ.toLp 2) = (quadPhaseSchwartz a b c ψ).toLp 2 :=
  (quadPhaseSchwartz a b c).toLinearEquiv.extendOfIsometry_eq
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane _ ψ

@[simp] theorem quadPhaseL2_symm_toLp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (quadPhaseL2 a b c).symm (ψ.toLp 2) = ((quadPhaseSchwartz a b c).symm ψ).toLp 2 := by
  apply (quadPhaseL2 a b c).injective
  rw [LinearIsometryEquiv.apply_symm_apply, quadPhaseL2_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Quadratic phase multiplication commutes with `posXOp`. -/
theorem quadPhaseSchwartz_posXOp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (posXOp ψ) = posXOp (quadPhaseSchwartz a b c ψ) := by
  ext p; simp only [quadPhaseSchwartz_apply, posXOp_apply]; ring

/-- Quadratic phase multiplication commutes with `posYOp`. -/
theorem quadPhaseSchwartz_posYOp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (posYOp ψ) = posYOp (quadPhaseSchwartz a b c ψ) := by
  ext p; simp only [quadPhaseSchwartz_apply, posYOp_apply]; ring

private lemma quadPhase_lineDeriv_aux (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p v : Plane2D)
    (c₁ c₂ : ℂ) (hc : ∀ t : ℝ,
      Complex.I * ((a * (p + t • v) 0 ^ 2 + b * (p + t • v) 0 * (p + t • v) 1 +
          c * (p + t • v) 1 ^ 2 : ℝ) : ℂ) =
        Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ) +
          c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2) :
    ∂_{v} (quadPhaseSchwartz a b c ψ) p = c₁ * quadPhaseSchwartz a b c ψ p +
      Complex.exp (Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)) *
        ∂_{v} ψ p := by
  rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply]
  set c₀ : ℂ := Complex.I * ((a * p 0 ^ 2 + b * p 0 * p 1 + c * p 1 ^ 2 : ℝ) : ℂ)
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have harg : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2) c₁ 0 :=
    (((ht.const_mul c₁).const_add c₀).add ((ht.pow 2).const_mul c₂)).congr_deriv (by simp)
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c₀ + c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2))
      (c₁ * Complex.exp c₀) 0 := by simpa [mul_comm] using harg.cexp
  have h2 : HasLineDerivAt ℝ (⇑ψ) (lineDeriv ℝ (⇑ψ) p v) p v :=
    ((SchwartzMap.hasFDerivAt ψ p).hasLineDerivAt v).lineDifferentiableAt.hasLineDerivAt
  have hprod : HasLineDerivAt ℝ (⇑(quadPhaseSchwartz a b c ψ))
      (c₁ * quadPhaseSchwartz a b c ψ p + Complex.exp c₀ * lineDeriv ℝ (⇑ψ) p v) p v := by
    rw [HasLineDerivAt, show (fun t : ℝ ↦ quadPhaseSchwartz a b c ψ (p + t • v)) =
      fun t : ℝ ↦ Complex.exp (c₀ + c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2) * ψ (p + t • v) from
      funext fun t ↦ by rw [quadPhaseSchwartz_apply, hc t]]
    refine (h1.mul h2).congr_deriv ?_; simp [quadPhaseSchwartz_apply, c₀]; ring
  exact hprod.lineDeriv

/-- Conjugation of `partialXOp` by quadratic phase multiplication `quadPhaseSchwartz a b c`. -/
theorem quadPhaseSchwartz_partialXOp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (partialXOp ψ) = (partialXOp - (Complex.I * ((2 * a : ℝ) : ℂ)) •
      posXOp - (Complex.I * (b : ℂ)) • posYOp) (quadPhaseSchwartz a b c ψ) := by
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, partialXOp_apply, posXOp_apply, posYOp_apply,
    quadPhaseSchwartz_apply]
  rw [quadPhase_lineDeriv_aux a b c ψ p eX
    (Complex.I * ((2 * a : ℝ) : ℂ) * (p 0 : ℂ) + Complex.I * (b : ℂ) * (p 1 : ℂ))
    (Complex.I * (a : ℂ)) (fun t ↦ by simp [eX_apply_zero, eX_apply_one]; ring),
    quadPhaseSchwartz_apply]; ring

/-- Conjugation of `partialYOp` by quadratic phase multiplication `quadPhaseSchwartz a b c`. -/
theorem quadPhaseSchwartz_partialYOp (a b c : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (partialYOp ψ) = (partialYOp - (Complex.I * (b : ℂ)) • posXOp -
      (Complex.I * ((2 * c : ℝ) : ℂ)) • posYOp) (quadPhaseSchwartz a b c ψ) := by
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, partialYOp_apply, posXOp_apply, posYOp_apply,
    quadPhaseSchwartz_apply]
  rw [quadPhase_lineDeriv_aux a b c ψ p eY
    (Complex.I * (b : ℂ) * (p 0 : ℂ) + Complex.I * ((2 * c : ℝ) : ℂ) * (p 1 : ℂ))
    (Complex.I * (c : ℂ)) (fun t ↦ by simp [eY_apply_zero, eY_apply_one]; ring),
    quadPhaseSchwartz_apply]; ring

/-- Conjugation of `momXOp ħ` by quadratic phase multiplication `quadPhaseSchwartz a b c`. -/
theorem quadPhaseSchwartz_momXOp (a b c ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (momXOp ħ ψ) = (momXOp ħ - ((2 * a * ħ : ℝ) : ℂ) • posXOp -
      ((b * ħ : ℝ) : ℂ) • posYOp) (quadPhaseSchwartz a b c ψ) := by
  rw [momXOp_def, smul_apply, map_smul, quadPhaseSchwartz_partialXOp]
  simp only [sub_apply, smul_apply, smul_sub, smul_smul]
  rw [show -Complex.I * (ħ : ℂ) * (Complex.I * ((2 * a : ℝ) : ℂ)) = ((2 * a * ħ : ℝ) : ℂ) by
      push_cast; linear_combination -(2 * (a : ℂ) * (ħ : ℂ)) * Complex.I_sq,
    show -Complex.I * (ħ : ℂ) * (Complex.I * (b : ℂ)) = ((b * ħ : ℝ) : ℂ) by
      push_cast; linear_combination -((b : ℂ) * (ħ : ℂ)) * Complex.I_sq]

/-- Conjugation of `momYOp ħ` by quadratic phase multiplication `quadPhaseSchwartz a b c`. -/
theorem quadPhaseSchwartz_momYOp (a b c ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz a b c (momYOp ħ ψ) = (momYOp ħ - ((b * ħ : ℝ) : ℂ) • posXOp -
      ((2 * c * ħ : ℝ) : ℂ) • posYOp) (quadPhaseSchwartz a b c ψ) := by
  rw [momYOp_def, smul_apply, map_smul, quadPhaseSchwartz_partialYOp]
  simp only [sub_apply, smul_apply, smul_sub, smul_smul]
  rw [show -Complex.I * (ħ : ℂ) * (Complex.I * (b : ℂ)) = ((b * ħ : ℝ) : ℂ) by
      push_cast; linear_combination -((b : ℂ) * (ħ : ℂ)) * Complex.I_sq,
    show -Complex.I * (ħ : ℂ) * (Complex.I * ((2 * c : ℝ) : ℂ)) = ((2 * c * ħ : ℝ) : ℂ) by
      push_cast; linear_combination -(2 * (c : ℂ) * (ħ : ℂ)) * Complex.I_sq]

end QuadraticPhase

section BayenFlatoTwoParam

private lemma bayenFlatoSchwartzEquiv_posXOp_mom (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (posXOp ψ) =
      (posXOp + (((s' - s) * ϑ / ħ : ℝ) : ℂ) • momYOp ħ) (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [bayenFlatoSchwartzEquiv_posXOp]; simp only [add_apply, smul_apply, momYOp_def, smul_smul]
  congr 2; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ; push_cast; field_simp; ring

private lemma bayenFlatoSchwartzEquiv_posYOp_mom (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (posYOp ψ) =
      (posYOp + (((s' - s) * ϑ / ħ : ℝ) : ℂ) • momXOp ħ) (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [bayenFlatoSchwartzEquiv_posYOp]; simp only [add_apply, smul_apply, momXOp_def, smul_smul]
  congr 2; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ; push_cast; field_simp; ring

/-- Bayen–Flato intertwining of `twoParamPosXOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamPosXOp (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamPosXOp s ħ ϑ ψ) =
      twoParamPosXOp s' ħ ϑ (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamPosXOp_def, twoParamPosXOp_def, bayenFlatoSchwartzEquiv_ncPosXOp s s' ϑ hħ]

/-- Bayen–Flato intertwining of `twoParamPosYOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamPosYOp (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamPosYOp s ħ ϑ ψ) =
      twoParamPosYOp s' ħ ϑ (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamPosYOp_def, twoParamPosYOp_def, bayenFlatoSchwartzEquiv_ncPosYOp s s' ϑ hħ]

/-- Bayen–Flato intertwining of `twoParamDualXOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamDualXOp (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamDualXOp s ħ ϑ ψ) =
      twoParamDualXOp s' ħ ϑ (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamDualXOp_def, twoParamDualXOp_def]
  simp only [add_apply, smul_apply, map_add, map_smul,
    bayenFlatoSchwartzEquiv_posXOp_mom s s' ϑ hħ, bayenFlatoSchwartzEquiv_momYOp]
  rw [add_assoc, ← add_smul]; congr 2
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ; push_cast; field_simp; ring

/-- Bayen–Flato intertwining of `twoParamDualYOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamDualYOp (s s' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamDualYOp s ħ ϑ ψ) =
      twoParamDualYOp s' ħ ϑ (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamDualYOp_def, twoParamDualYOp_def]
  simp only [add_apply, smul_apply, map_add, map_smul,
    bayenFlatoSchwartzEquiv_posYOp_mom s s' ϑ hħ, bayenFlatoSchwartzEquiv_momXOp]
  rw [add_assoc, ← add_smul]; congr 2
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ; push_cast; field_simp; ring

/-- Bayen–Flato intertwining of `twoParamKinMomXOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamKinMomXOp (r s s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamKinMomXOp r s ħ ϑ B ψ) =
      twoParamKinMomXOp r s' ħ ϑ B (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamKinMomXOp_def, twoParamKinMomXOp_def]
  simp only [add_apply, smul_apply, map_add, map_smul, bayenFlatoSchwartzEquiv_momXOp,
    bayenFlatoSchwartzEquiv_twoParamDualXOp s s' ϑ hħ,
    bayenFlatoSchwartzEquiv_twoParamDualYOp s s' ϑ hħ]

/-- Bayen–Flato intertwining of `twoParamKinMomYOp` across `s ↦ s'` (`ħ ≠ 0`). -/
theorem bayenFlatoSchwartzEquiv_twoParamKinMomYOp (r s s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv s s' ϑ (twoParamKinMomYOp r s ħ ϑ B ψ) =
      twoParamKinMomYOp r s' ħ ϑ B (bayenFlatoSchwartzEquiv s s' ϑ ψ) := by
  rw [twoParamKinMomYOp_def, twoParamKinMomYOp_def]
  simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul,
    bayenFlatoSchwartzEquiv_momYOp, bayenFlatoSchwartzEquiv_twoParamDualXOp s s' ϑ hħ,
    bayenFlatoSchwartzEquiv_twoParamDualYOp s s' ϑ hħ]

end BayenFlatoTwoParam

section RShiftAtOne

/-- Gauge-`r` shift equivalence on `𝓢(Plane2D, ℂ)` at `s = 1`, for all `ϑ : ℝ`. -/
noncomputable def twoParamRShiftSchwartzEquiv (r r' ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) := by
  classical
  let γ : ℝ := (r - r') * B / (2 * ħ)
  exact if ϑ = 0 then quadPhaseSchwartz γ (-2 * γ) γ
  else ((((quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).trans partialFourierYSchwartz).trans
    (quadPhaseSchwartz γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ))).trans
    partialFourierYSchwartz.symm).trans (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).symm

theorem twoParamRShiftSchwartzEquiv_of_eq_zero (r r' ħ B : ℝ) :
    twoParamRShiftSchwartzEquiv r r' ħ 0 B = quadPhaseSchwartz ((r - r') * B / (2 * ħ))
      (-2 * ((r - r') * B / (2 * ħ))) ((r - r') * B / (2 * ħ)) := by
  classical
  simp [twoParamRShiftSchwartzEquiv]
theorem twoParamRShiftSchwartzEquiv_of_ne_zero (r r' ħ : ℝ) {ϑ : ℝ} (hϑ : ϑ ≠ 0) (B : ℝ) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B =
      ((((quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).trans partialFourierYSchwartz).trans
        (quadPhaseSchwartz ((r - r') * B / (2 * ħ)) (4 * Real.pi * ϑ * ((r - r') * B / (2 * ħ)))
          (4 * Real.pi ^ 2 * ϑ ^ 2 * ((r - r') * B / (2 * ħ))))).trans
        partialFourierYSchwartz.symm).trans (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).symm := by
  classical
  simp [twoParamRShiftSchwartzEquiv, hϑ]

/-- Unitary `L²` gauge-`r` shift equivalence at `s = 1`, compatible with Schwartz shift. -/
noncomputable def twoParamRShiftL2Equiv (r r' ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) := by
  classical
  let γ : ℝ := (r - r') * B / (2 * ħ)
  exact if ϑ = 0 then quadPhaseL2 γ (-2 * γ) γ
  else ((((quadPhaseL2 0 0 (-(2 * ϑ)⁻¹)).trans partialFourierYL2).trans
    (quadPhaseL2 γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ))).trans
    partialFourierYL2.symm).trans (quadPhaseL2 0 0 (-(2 * ϑ)⁻¹)).symm
theorem twoParamRShiftL2Equiv_of_eq_zero (r r' ħ B : ℝ) :
    twoParamRShiftL2Equiv r r' ħ 0 B = quadPhaseL2 ((r - r') * B / (2 * ħ))
      (-2 * ((r - r') * B / (2 * ħ))) ((r - r') * B / (2 * ħ)) := by
  classical
  simp [twoParamRShiftL2Equiv]
theorem twoParamRShiftL2Equiv_of_ne_zero (r r' ħ : ℝ) {ϑ : ℝ} (hϑ : ϑ ≠ 0) (B : ℝ) :
    twoParamRShiftL2Equiv r r' ħ ϑ B =
      ((((quadPhaseL2 0 0 (-(2 * ϑ)⁻¹)).trans partialFourierYL2).trans
        (quadPhaseL2 ((r - r') * B / (2 * ħ)) (4 * Real.pi * ϑ * ((r - r') * B / (2 * ħ)))
          (4 * Real.pi ^ 2 * ϑ ^ 2 * ((r - r') * B / (2 * ħ))))).trans
        partialFourierYL2.symm).trans (quadPhaseL2 0 0 (-(2 * ϑ)⁻¹)).symm := by
  classical
  simp [twoParamRShiftL2Equiv, hϑ]

@[simp] theorem twoParamRShiftL2Equiv_toLp (r r' ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftL2Equiv r r' ħ ϑ B (ψ.toLp 2) =
      (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ).toLp 2 := by
  by_cases hϑ : ϑ = 0
  · subst hϑ
    rw [twoParamRShiftL2Equiv_of_eq_zero, twoParamRShiftSchwartzEquiv_of_eq_zero, quadPhaseL2_toLp]
  · rw [twoParamRShiftL2Equiv_of_ne_zero r r' ħ hϑ B,
      twoParamRShiftSchwartzEquiv_of_ne_zero r r' ħ hϑ B]
    simp only [LinearIsometryEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      quadPhaseL2_toLp, partialFourierYL2_toLp, partialFourierYL2_symm_toLp, quadPhaseL2_symm_toLp]

@[simp] theorem twoParamRShiftL2Equiv_symm_toLp (r r' ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (twoParamRShiftL2Equiv r r' ħ ϑ B).symm (ψ.toLp 2) =
      ((twoParamRShiftSchwartzEquiv r r' ħ ϑ B).symm ψ).toLp 2 := by
  apply (twoParamRShiftL2Equiv r r' ħ ϑ B).injective
  rw [LinearIsometryEquiv.apply_symm_apply, twoParamRShiftL2Equiv_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma partialFourierYSchwartz_posYOp_mom {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (posYOp ψ) =
      ((-(2 * Real.pi * ħ)⁻¹ : ℝ) : ℂ) • momYOp ħ (partialFourierYSchwartz ψ) := by
  rw [partialFourierYSchwartz_posYOp, momYOp_def, smul_apply, smul_smul]; congr 1
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp
private lemma rShift_aux_M_momX (ϑ ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) (momXOp ħ ψ) =
      momXOp ħ (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ) := by
  rw [quadPhaseSchwartz_momXOp]; simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_smul,
    sub_zero]
private lemma rShift_aux_M_momY {ϑ : ℝ} (hϑ : ϑ ≠ 0) (ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) (momYOp ħ ψ) =
      (momYOp ħ + ((ħ / ϑ : ℝ) : ℂ) • posYOp) (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ) := by
  rw [quadPhaseSchwartz_momYOp]
  simp only [zero_mul, Complex.ofReal_zero, zero_smul, sub_zero, add_apply, sub_apply, smul_apply]
  rw [sub_eq_add_neg, ← neg_smul, show -((2 * -(2 * ϑ)⁻¹ * ħ : ℝ) : ℂ) = ((ħ / ϑ : ℝ) : ℂ) by
    have hϑc : (ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϑ; push_cast; field_simp]
private lemma rShift_aux_U_dualDiff {ħ ϑ : ℝ} (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)
        ((twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ) ψ)) =
      (posXOp + ((2 * Real.pi * ϑ : ℝ) : ℂ) • posYOp)
        (partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ)) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hϑc : (ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϑ
  have hM : quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)
        ((twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ) ψ) =
      (posXOp + ((ϑ / ħ : ℝ) : ℂ) • momYOp ħ) (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ) := by
    rw [sub_apply, twoParamDualXOp_def, twoParamDualYOp_def]
    simp only [sub_self, zero_mul, zero_div, Complex.ofReal_zero, zero_smul, add_zero, one_mul,
      add_apply, smul_apply, map_sub, map_add, map_smul, quadPhaseSchwartz_posXOp,
      quadPhaseSchwartz_posYOp, rShift_aux_M_momY hϑ, smul_add, smul_smul]
    rw [show ((ϑ / ħ : ℝ) : ℂ) * ((ħ / ϑ : ℝ) : ℂ) = 1 by push_cast; field_simp, one_smul]; abel
  rw [hM, add_apply, smul_apply, map_add, map_smul, partialFourierYSchwartz_posXOp,
    partialFourierYSchwartz_momYOp, add_apply, smul_apply, smul_smul,
    show ((ϑ / ħ : ℝ) : ℂ) * ((2 * Real.pi * ħ : ℝ) : ℂ) = ((2 * Real.pi * ϑ : ℝ) : ℂ) by
      push_cast; field_simp]
private lemma rShift_aux_U_posY {ħ ϑ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) (twoParamPosYOp 1 ħ ϑ ψ)) =
      (((-(2 * Real.pi * ħ)⁻¹ : ℝ) : ℂ) • momYOp ħ + ((ϑ / ħ : ℝ) : ℂ) • momXOp ħ)
        (partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ)) := by
  rw [twoParamPosYOp_def, ncPosYOp_def]
  simp only [one_mul, add_apply, smul_apply, map_add, map_smul, quadPhaseSchwartz_posYOp,
    rShift_aux_M_momX, partialFourierYSchwartz_posYOp_mom hħ, partialFourierYSchwartz_momXOp]
private lemma rShift_aux_U_momY {ħ ϑ : ℝ} (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) (momYOp ħ ψ)) =
      (((2 * Real.pi * ħ : ℝ) : ℂ) • posYOp - (((2 * Real.pi * ϑ)⁻¹ : ℝ) : ℂ) • momYOp ħ)
        (partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) ψ)) := by
  rw [rShift_aux_M_momY hϑ, add_apply, smul_apply, map_add, map_smul,
    partialFourierYSchwartz_momYOp, partialFourierYSchwartz_posYOp_mom hħ,
    sub_apply, smul_apply, smul_apply, smul_smul, sub_eq_add_neg, ← neg_smul,
    show ((ħ / ϑ : ℝ) : ℂ) * ((-(2 * Real.pi * ħ)⁻¹ : ℝ) : ℂ) =
      -(((2 * Real.pi * ϑ)⁻¹ : ℝ) : ℂ) by
        have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
        have hϑc : (ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϑ
        have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp]
private lemma rShift_aux_P_momX (γ ϑ ħ : ℝ) (χ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ) (momXOp ħ χ) =
      (momXOp ħ - ((2 * γ * ħ : ℝ) : ℂ) • (posXOp + ((2 * Real.pi * ϑ : ℝ) : ℂ) • posYOp))
        (quadPhaseSchwartz γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ) χ) := by
  rw [quadPhaseSchwartz_momXOp]; simp only [sub_apply, add_apply, smul_apply, smul_add, smul_smul,
    sub_sub]
  rw [show ((4 * Real.pi * ϑ * γ * ħ : ℝ) : ℂ) =
    ((2 * γ * ħ : ℝ) : ℂ) * ((2 * Real.pi * ϑ : ℝ) : ℂ) by push_cast; ring]
private lemma rShift_aux_P_momY (γ ϑ ħ : ℝ) (χ : 𝓢(Plane2D, ℂ)) :
    quadPhaseSchwartz γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ) (momYOp ħ χ) =
      (momYOp ħ - ((4 * Real.pi * ϑ * γ * ħ : ℝ) : ℂ) •
        (posXOp + ((2 * Real.pi * ϑ : ℝ) : ℂ) • posYOp))
        (quadPhaseSchwartz γ (4 * Real.pi * ϑ * γ) (4 * Real.pi ^ 2 * ϑ ^ 2 * γ) χ) := by
  rw [quadPhaseSchwartz_momYOp]; simp only [sub_apply, add_apply, smul_apply, smul_add, smul_smul,
    sub_sub]
  rw [show ((2 * (4 * Real.pi ^ 2 * ϑ ^ 2 * γ) * ħ : ℝ) : ℂ) =
    ((4 * Real.pi * ϑ * γ * ħ : ℝ) : ℂ) * ((2 * Real.pi * ϑ : ℝ) : ℂ) by push_cast; ring]
private lemma rShift_FM_apply {r r' ħ ϑ B : ℝ} (hϑ : ϑ ≠ 0) (φ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)
        (twoParamRShiftSchwartzEquiv r r' ħ ϑ B φ)) =
      quadPhaseSchwartz ((r - r') * B / (2 * ħ)) (4 * Real.pi * ϑ * ((r - r') * B / (2 * ħ)))
        (4 * Real.pi ^ 2 * ϑ ^ 2 * ((r - r') * B / (2 * ħ)))
        (partialFourierYSchwartz (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹) φ)) := by
  rw [twoParamRShiftSchwartzEquiv_of_ne_zero r r' ħ hϑ B]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
private lemma sub_add_sub_cancel_of_add_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {a b : ℂ} {A C W : E} (h : a + b = 0) : (A - a • W) + (C - b • W) = A + C := by
  rw [show (A - a • W) + (C - b • W) = (A + C) - (a • W + b • W) by abel, ← add_smul, h,
    zero_smul, sub_zero]

/-- At `s = 1`, `twoParamRShiftSchwartzEquiv` fixes `twoParamPosXOp 1 ħ ϑ`. -/
theorem twoParamRShiftSchwartzEquiv_twoParamPosXOp (r r' ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (twoParamPosXOp 1 ħ ϑ ψ) =
      twoParamPosXOp 1 ħ ϑ (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  have hX1 (φ : 𝓢(Plane2D, ℂ)) : twoParamPosXOp 1 ħ ϑ φ = posXOp φ := by
    rw [twoParamPosXOp_def, ncPosXOp_def]; simp
  rw [hX1, hX1]
  by_cases hϑ : ϑ = 0
  · subst hϑ; rw [twoParamRShiftSchwartzEquiv_of_eq_zero, quadPhaseSchwartz_posXOp]
  · apply (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).injective; apply partialFourierYSchwartz.injective
    rw [rShift_FM_apply hϑ, quadPhaseSchwartz_posXOp, partialFourierYSchwartz_posXOp,
      quadPhaseSchwartz_posXOp, quadPhaseSchwartz_posXOp, partialFourierYSchwartz_posXOp,
      rShift_FM_apply hϑ]

/-- At `s = 1`, `twoParamRShiftSchwartzEquiv` fixes `twoParamPosYOp 1 ħ ϑ` (`ħ ≠ 0`). -/
theorem twoParamRShiftSchwartzEquiv_twoParamPosYOp (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (twoParamPosYOp 1 ħ ϑ ψ) =
      twoParamPosYOp 1 ħ ϑ (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  by_cases hϑ : ϑ = 0
  · subst hϑ
    have hY0 (φ : 𝓢(Plane2D, ℂ)) : twoParamPosYOp 1 ħ 0 φ = posYOp φ := by
      rw [twoParamPosYOp_def, ncPosYOp_def]; simp
    rw [hY0, hY0, twoParamRShiftSchwartzEquiv_of_eq_zero, quadPhaseSchwartz_posYOp]
  · apply (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).injective; apply partialFourierYSchwartz.injective
    rw [rShift_FM_apply hϑ, rShift_aux_U_posY hħ, rShift_aux_U_posY hħ, rShift_FM_apply hϑ]
    simp only [add_apply, smul_apply, map_add, map_smul, rShift_aux_P_momY, rShift_aux_P_momX,
      sub_apply, smul_sub, smul_smul]
    refine sub_add_sub_cancel_of_add_eq_zero ?_
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp; ring

/-- At `s = 1`, `twoParamRShiftSchwartzEquiv` fixes `twoParamDualXOp 1 - twoParamDualYOp 1`. -/
theorem twoParamRShiftSchwartzEquiv_dualDiff (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B ((twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ) ψ) =
      (twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ)
        (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  by_cases hϑ : ϑ = 0
  · subst hϑ
    have hW0 (φ : 𝓢(Plane2D, ℂ)) :
        (twoParamDualXOp 1 ħ 0 - twoParamDualYOp 1 ħ 0) φ = posXOp φ - posYOp φ := by
      rw [sub_apply, twoParamDualXOp_def, twoParamDualYOp_def]; simp
    rw [hW0, hW0, twoParamRShiftSchwartzEquiv_of_eq_zero, map_sub,
      quadPhaseSchwartz_posXOp, quadPhaseSchwartz_posYOp]
  · apply (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).injective; apply partialFourierYSchwartz.injective
    rw [rShift_FM_apply hϑ, rShift_aux_U_dualDiff hħ hϑ, rShift_aux_U_dualDiff hħ hϑ,
      rShift_FM_apply hϑ]
    simp only [add_apply, smul_apply, map_add, map_smul, quadPhaseSchwartz_posXOp,
      quadPhaseSchwartz_posYOp]

private lemma twoParamRShiftSchwartzEquiv_momXOp (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (momXOp ħ ψ) = (momXOp ħ -
      (((r - r') * B : ℝ) : ℂ) • (twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ))
        (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  have h2γ : (2 * ((r - r') * B / (2 * ħ)) * ħ : ℝ) = (r - r') * B := by field_simp [hħ]
  by_cases hϑ : ϑ = 0
  · subst hϑ; rw [twoParamRShiftSchwartzEquiv_of_eq_zero, quadPhaseSchwartz_momXOp]
    simp only [sub_apply, smul_apply, twoParamDualXOp_def, twoParamDualYOp_def, mul_zero, zero_div,
      Complex.ofReal_zero, zero_smul, add_zero]
    rw [h2γ, show (-2 * ((r - r') * B / (2 * ħ)) * ħ : ℝ) = -((r - r') * B) by field_simp [hħ],
      Complex.ofReal_neg, neg_smul, smul_sub]; abel
  · apply (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).injective; apply partialFourierYSchwartz.injective
    rw [rShift_FM_apply hϑ, rShift_aux_M_momX, partialFourierYSchwartz_momXOp, sub_apply,
      smul_apply, map_sub, map_sub, map_smul, map_smul, rShift_aux_M_momX,
      partialFourierYSchwartz_momXOp, rShift_aux_U_dualDiff hħ hϑ, rShift_FM_apply hϑ,
      rShift_aux_P_momX, sub_apply, smul_apply, h2γ]

private lemma twoParamRShiftSchwartzEquiv_momYOp (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (momYOp ħ ψ) = (momYOp ħ +
      (((r - r') * B : ℝ) : ℂ) • (twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ))
        (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  have h2γ : (2 * ((r - r') * B / (2 * ħ)) * ħ : ℝ) = (r - r') * B := by field_simp [hħ]
  by_cases hϑ : ϑ = 0
  · subst hϑ; rw [twoParamRShiftSchwartzEquiv_of_eq_zero, quadPhaseSchwartz_momYOp]
    simp only [add_apply, sub_apply, smul_apply, twoParamDualXOp_def, twoParamDualYOp_def,
      mul_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero]
    rw [h2γ, show (-2 * ((r - r') * B / (2 * ħ)) * ħ : ℝ) = -((r - r') * B) by field_simp [hħ],
      Complex.ofReal_neg, neg_smul, smul_sub]; abel
  · apply (quadPhaseSchwartz 0 0 (-(2 * ϑ)⁻¹)).injective; apply partialFourierYSchwartz.injective
    rw [rShift_FM_apply hϑ, rShift_aux_U_momY hħ hϑ, add_apply, smul_apply, map_add, map_add,
      map_smul, map_smul, rShift_aux_U_momY hħ hϑ, rShift_aux_U_dualDiff hħ hϑ, rShift_FM_apply hϑ]
    simp only [sub_apply, smul_apply, map_sub, map_smul, quadPhaseSchwartz_posYOp,
      rShift_aux_P_momY, smul_sub, smul_smul]
    rw [show (((2 * Real.pi * ϑ)⁻¹ : ℝ) : ℂ) *
        ((4 * Real.pi * ϑ * ((r - r') * B / (2 * ħ)) * ħ : ℝ) : ℂ) = (((r - r') * B : ℝ) : ℂ) by
      have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
      have hϑc : (ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϑ
      have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp; ring]; abel

/-- At `s = 1`, `twoParamRShiftSchwartzEquiv` intertwines `twoParamKinMomXOp r 1` to `r'`. -/
theorem twoParamRShiftSchwartzEquiv_twoParamKinMomXOp (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (twoParamKinMomXOp r 1 ħ ϑ B ψ) =
      twoParamKinMomXOp r' 1 ħ ϑ B (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  have hrew (u : ℝ) (φ : 𝓢(Plane2D, ℂ)) : twoParamKinMomXOp u 1 ħ ϑ B φ = momXOp ħ φ +
      (((u - 1) * B : ℝ) : ℂ) • (twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ) φ := by
    rw [twoParamKinMomXOp_def]; simp only [add_apply, sub_apply, smul_apply, smul_sub]
    rw [show (((1 - u) * B : ℝ) : ℂ) = -(((u - 1) * B : ℝ) : ℂ) by push_cast; ring, neg_smul]; abel
  rw [hrew r, hrew r', map_add, map_smul, twoParamRShiftSchwartzEquiv_momXOp r r' hħ ϑ B,
    twoParamRShiftSchwartzEquiv_dualDiff r r' hħ ϑ B]
  simp only [sub_apply, smul_apply]
  rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul,
    show -(((r - r') * B : ℝ) : ℂ) + (((r - 1) * B : ℝ) : ℂ) = (((r' - 1) * B : ℝ) : ℂ) by
      push_cast; ring]

/-- At `s = 1`, `twoParamRShiftSchwartzEquiv` intertwines `twoParamKinMomYOp r 1` to `r'`. -/
theorem twoParamRShiftSchwartzEquiv_twoParamKinMomYOp (r r' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamRShiftSchwartzEquiv r r' ħ ϑ B (twoParamKinMomYOp r 1 ħ ϑ B ψ) =
      twoParamKinMomYOp r' 1 ħ ϑ B (twoParamRShiftSchwartzEquiv r r' ħ ϑ B ψ) := by
  have hrew (u : ℝ) (φ : 𝓢(Plane2D, ℂ)) : twoParamKinMomYOp u 1 ħ ϑ B φ = momYOp ħ φ -
      ((u * B : ℝ) : ℂ) • (twoParamDualXOp 1 ħ ϑ - twoParamDualYOp 1 ħ ϑ) φ := by
    rw [twoParamKinMomYOp_def]; simp only [add_apply, sub_apply, smul_apply, smul_sub]; abel
  rw [hrew r, hrew r', map_sub, map_smul, twoParamRShiftSchwartzEquiv_momYOp r r' hħ ϑ B,
    twoParamRShiftSchwartzEquiv_dualDiff r r' hħ ϑ B]
  simp only [add_apply, smul_apply]
  rw [add_sub_assoc, ← sub_smul,
    show (((r - r') * B : ℝ) : ℂ) - ((r * B : ℝ) : ℂ) = -((r' * B : ℝ) : ℂ) by push_cast; ring,
    neg_smul, ← sub_eq_add_neg]

end RShiftAtOne

section FullTwoParamEquivalence

/-- Full two-parameter equivalence on `𝓢(Plane2D, ℂ)` from `(r, s)` to `(r', s')`. -/
noncomputable def twoParamSchwartzEquiv (r s r' s' ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) :=
  ((bayenFlatoSchwartzEquiv s 1 ϑ).trans (twoParamRShiftSchwartzEquiv r r' ħ ϑ B)).trans
    (bayenFlatoSchwartzEquiv 1 s' ϑ)
theorem twoParamSchwartzEquiv_def (r s r' s' ħ ϑ B : ℝ) :
    twoParamSchwartzEquiv r s r' s' ħ ϑ B = ((bayenFlatoSchwartzEquiv s 1 ϑ).trans
      (twoParamRShiftSchwartzEquiv r r' ħ ϑ B)).trans (bayenFlatoSchwartzEquiv 1 s' ϑ) := by rfl

/-- Full unitary two-parameter equivalence on `L²(Plane2D, ℂ)` from `(r, s)` to `(r', s')`. -/
noncomputable def twoParamL2Equiv (r s r' s' ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  ((bayenFlatoL2Equiv s 1 ϑ).trans (twoParamRShiftL2Equiv r r' ħ ϑ B)).trans
    (bayenFlatoL2Equiv 1 s' ϑ)
theorem twoParamL2Equiv_def (r s r' s' ħ ϑ B : ℝ) :
    twoParamL2Equiv r s r' s' ħ ϑ B = ((bayenFlatoL2Equiv s 1 ϑ).trans
      (twoParamRShiftL2Equiv r r' ħ ϑ B)).trans (bayenFlatoL2Equiv 1 s' ϑ) := by rfl

/-- Compatibility of `twoParamL2Equiv` and `twoParamSchwartzEquiv` on `𝓢(Plane2D, ℂ) ↪ L²`. -/
@[simp] theorem twoParamL2Equiv_toLp (r s r' s' ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamL2Equiv r s r' s' ħ ϑ B (ψ.toLp 2) =
      (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ).toLp 2 := by
  rw [twoParamL2Equiv_def, twoParamSchwartzEquiv_def]; simp only [LinearIsometryEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, bayenFlatoL2Equiv_toLp, twoParamRShiftL2Equiv_toLp]

/-- Inverse compatibility of `twoParamL2Equiv.symm` and `twoParamSchwartzEquiv.symm`. -/
@[simp] theorem twoParamL2Equiv_symm_toLp (r s r' s' ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (twoParamL2Equiv r s r' s' ħ ϑ B).symm (ψ.toLp 2) =
      ((twoParamSchwartzEquiv r s r' s' ħ ϑ B).symm ψ).toLp 2 := by
  apply (twoParamL2Equiv r s r' s' ħ ϑ B).injective
  rw [LinearIsometryEquiv.apply_symm_apply, twoParamL2Equiv_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Unitary inner-product preservation `⟪U f, U g⟫ = ⟪f, g⟫` on `L²(Plane2D, ℂ)`. -/
theorem inner_twoParamL2Equiv (r s r' s' ħ ϑ B : ℝ) (f g : Lp ℂ 2 (volume : Measure Plane2D)) :
    ⟪twoParamL2Equiv r s r' s' ħ ϑ B f, twoParamL2Equiv r s r' s' ħ ϑ B g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (twoParamL2Equiv r s r' s' ħ ϑ B).inner_map_map f g

/-- Full `(2.1)` intertwining of `twoParamPosXOp` across `(r, s) ↦ (r', s')` (`ħ ≠ 0`). -/
theorem twoParamSchwartzEquiv_twoParamPosXOp (r s r' s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamPosXOp s ħ ϑ ψ) =
      twoParamPosXOp s' ħ ϑ (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ) := by
  rw [twoParamSchwartzEquiv_def]; simp only [ContinuousLinearEquiv.trans_apply,
    bayenFlatoSchwartzEquiv_twoParamPosXOp s 1 ϑ hħ, twoParamRShiftSchwartzEquiv_twoParamPosXOp,
    bayenFlatoSchwartzEquiv_twoParamPosXOp 1 s' ϑ hħ]

/-- Full `(2.1)` intertwining of `twoParamPosYOp` across `(r, s) ↦ (r', s')` (`ħ ≠ 0`). -/
theorem twoParamSchwartzEquiv_twoParamPosYOp (r s r' s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamPosYOp s ħ ϑ ψ) =
      twoParamPosYOp s' ħ ϑ (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ) := by
  rw [twoParamSchwartzEquiv_def]; simp only [ContinuousLinearEquiv.trans_apply,
    bayenFlatoSchwartzEquiv_twoParamPosYOp s 1 ϑ hħ,
    twoParamRShiftSchwartzEquiv_twoParamPosYOp r r' hħ ϑ B,
    bayenFlatoSchwartzEquiv_twoParamPosYOp 1 s' ϑ hħ]

/-- Full `(2.1)` intertwining of `twoParamKinMomXOp` across `(r, s) ↦ (r', s')` (`ħ ≠ 0`). -/
theorem twoParamSchwartzEquiv_twoParamKinMomXOp (r s r' s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamKinMomXOp r s ħ ϑ B ψ) =
      twoParamKinMomXOp r' s' ħ ϑ B (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ) := by
  rw [twoParamSchwartzEquiv_def]; simp only [ContinuousLinearEquiv.trans_apply,
    bayenFlatoSchwartzEquiv_twoParamKinMomXOp r s 1 hħ ϑ B,
    twoParamRShiftSchwartzEquiv_twoParamKinMomXOp r r' hħ ϑ B,
    bayenFlatoSchwartzEquiv_twoParamKinMomXOp r' 1 s' hħ ϑ B]

/-- Full `(2.1)` intertwining of `twoParamKinMomYOp` across `(r, s) ↦ (r', s')` (`ħ ≠ 0`). -/
theorem twoParamSchwartzEquiv_twoParamKinMomYOp (r s r' s' : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamKinMomYOp r s ħ ϑ B ψ) =
      twoParamKinMomYOp r' s' ħ ϑ B (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ) := by
  rw [twoParamSchwartzEquiv_def]; simp only [ContinuousLinearEquiv.trans_apply,
    bayenFlatoSchwartzEquiv_twoParamKinMomYOp r s 1 hħ ϑ B,
    twoParamRShiftSchwartzEquiv_twoParamKinMomYOp r r' hħ ϑ B,
    bayenFlatoSchwartzEquiv_twoParamKinMomYOp r' 1 s' hħ ϑ B]

end FullTwoParamEquivalence

section NonVacuity

/-- Intended-domain non-vacuity witness at `(r, s) = (1/2, 1/3)`, `(r', s') = (1, 1/2)`,
`(ħ, ϑ, B) = (1, 1, 3)` on `SchwartzMap.hermitePiSchwartz 2 0`. -/
theorem exists_nondegenerate_twoParamEquiv_witness :
    let ψ₀ := SchwartzMap.hermitePiSchwartz 2 0
    ∃ r s r' s' ħ ϑ B : ℝ,
      r = 1 / 2 ∧ s = 1 / 3 ∧ r' = 1 ∧ s' = 1 / 2 ∧ ħ = 1 ∧ ϑ = 1 ∧ B = 3 ∧
        (r, s) ≠ (r', s') ∧
        (twoParamPosXOp s ħ ϑ, twoParamPosYOp s ħ ϑ,
            twoParamKinMomXOp r s ħ ϑ B, twoParamKinMomYOp r s ħ ϑ B) ≠
          (twoParamPosXOp s' ħ ϑ, twoParamPosYOp s' ħ ϑ,
            twoParamKinMomXOp r' s' ħ ϑ B, twoParamKinMomYOp r' s' ħ ϑ B) ∧
        ‖twoParamL2Equiv r s r' s' ħ ϑ B (ψ₀.toLp 2)‖ = ‖ψ₀.toLp 2‖ ∧ 0 < ‖ψ₀.toLp 2‖ ∧
        twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamPosXOp s ħ ϑ ψ₀) =
          twoParamPosXOp s' ħ ϑ (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ₀) ∧
        twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamPosYOp s ħ ϑ ψ₀) =
          twoParamPosYOp s' ħ ϑ (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ₀) ∧
        twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamKinMomXOp r s ħ ϑ B ψ₀) =
          twoParamKinMomXOp r' s' ħ ϑ B (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ₀) ∧
        twoParamSchwartzEquiv r s r' s' ħ ϑ B (twoParamKinMomYOp r s ħ ϑ B ψ₀) =
          twoParamKinMomYOp r' s' ħ ϑ B (twoParamSchwartzEquiv r s r' s' ħ ϑ B ψ₀) := by
  have hrs : ((1 / 2 : ℝ), (1 / 3 : ℝ)) ≠ ((1 : ℝ), (1 / 2 : ℝ)) := by
    intro h; have h1 := congrArg Prod.fst h; norm_num at h1
  have hrep := twoParamRep_ne_of_ne (r := 1 / 2) (r' := 1) (s := 1 / 3) (s' := 1 / 2)
    (ħ := 1) (ϑ := 1) (B := 3) one_ne_zero one_ne_zero (by norm_num) hrs
  have hnorm_pos : 0 < ‖(SchwartzMap.hermitePiSchwartz 2 0).toLp 2‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ SchwartzMap.hermitePiSchwartz_zero_ne_zero 2 ?_
    exact SchwartzMap.injective_toLp 2 volume
      (h0.trans (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).map_zero.symm)
  exact ⟨1 / 2, 1 / 3, 1, 1 / 2, 1, 1, 3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrs, hrep,
    (twoParamL2Equiv (1 / 2) (1 / 3) 1 (1 / 2) 1 1 3).norm_map _, hnorm_pos,
    twoParamSchwartzEquiv_twoParamPosXOp (1 / 2) (1 / 3) 1 (1 / 2) one_ne_zero 1 3 _,
    twoParamSchwartzEquiv_twoParamPosYOp (1 / 2) (1 / 3) 1 (1 / 2) one_ne_zero 1 3 _,
    twoParamSchwartzEquiv_twoParamKinMomXOp (1 / 2) (1 / 3) 1 (1 / 2) one_ne_zero 1 3 _,
    twoParamSchwartzEquiv_twoParamKinMomYOp (1 / 2) (1 / 3) 1 (1 / 2) one_ne_zero 1 3 _⟩

end NonVacuity

end Papers.arxiv_2211_07192
