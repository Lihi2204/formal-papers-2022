module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2211_07192.LandauReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Resolution of the Noncommutative Landau Hamiltonian

This module constructs the self-adjoint realization `Papers.arxiv_2211_07192.landauHamiltonian`
of the noncommutative Landau Hamiltonian of Chowdhury and Chowdhury on
`Lp ℂ 2 (volume : Measure Plane2D)` and establishes its complete spectral decomposition.

Using the unitary transformations from `Papers.arxiv_2211_07192.LandauReduction` (spatial
dilation by `lambdaBar`, gauge phase multiplication, partial Fourier transform in `y`,
area-preserving shear, and `x`-rescaling), `landauSchwartzOp` is conjugated into
`(ħ * |e * B| / (2 * mass)) • oscXSchwartzOp`. This yields essential self-adjointness on the
Schwartz core `landauCore`, the exact point spectrum `{ (ħ |e B| / m) (n + 1/2) | n : ℕ }`, empty
continuous spectrum, infinite degeneracy of every Landau level, invariance across all gauges `r` and
noncommutativity parameters `ϑ`, explicit unitary intertwining across gauges `(3.32)–(3.35)`, and
spectral gauge dependence of the naive prescription `(1.7)`.

## Main declarations

* `Papers.arxiv_2211_07192.posOrOne`, `Papers.arxiv_2211_07192.landauSchwartzEquiv`,
  `Papers.arxiv_2211_07192.landauUnitaryEquiv`,
  `Papers.arxiv_2211_07192.landauSchwartzEquiv_landauSchwartzOp`: explicit unitary equivalence
  reducing `landauSchwartzOp` to `(ħ * |e * B| / (2 * mass)) • oscXSchwartzOp`.
* `Papers.arxiv_2211_07192.landauEnergyLevel`,
  `Papers.arxiv_2211_07192.landauEnergyLevel_eq_deformed`,
  `Papers.arxiv_2211_07192.landauHamiltonian`,
  `Papers.arxiv_2211_07192.isSelfAdjoint_landauHamiltonian`,
  `Papers.arxiv_2211_07192.landauHamiltonian_apply_schwartz`: self-adjoint Landau Hamiltonian and
  its action on `𝓢(Plane2D, ℂ)`.
* `Papers.arxiv_2211_07192.landauEigenfunction`, `Papers.arxiv_2211_07192.finTwoNatEquiv`,
  `Papers.arxiv_2211_07192.lpReindexEquiv`, `Papers.arxiv_2211_07192.landauBasis`,
  `Papers.arxiv_2211_07192.landauHamiltonian_eigenfunction`: complete orthonormal eigenbasis in
  `𝓢(Plane2D, ℂ)` with exact eigenvalues `landauEnergyLevel mass e ħ B n`.
* `Papers.arxiv_2211_07192.schwartzSubmodule`, `Papers.arxiv_2211_07192.landauCore`,
  `Papers.arxiv_2211_07192.isEssentiallySelfAdjoint_landauCore`,
  `Papers.arxiv_2211_07192.hasUniqueSelfAdjointExtension_landauCore`: essential self-adjointness
  of the Schwartz core.
* `Papers.arxiv_2211_07192.landauHamiltonian_spectrum_eq`,
  `Papers.arxiv_2211_07192.landauHamiltonian_pointSpectrum_eq`,
  `Papers.arxiv_2211_07192.landauHamiltonian_continuousSpectrum_eq`,
  `Papers.arxiv_2211_07192.landauEigenspace`,
  `Papers.arxiv_2211_07192.landauHamiltonian_eigenspace_infinite`,
  `Papers.arxiv_2211_07192.landauHamiltonian_eigenspace_not_finiteDimensional`: exact point
  spectrum, empty continuous spectrum, and infinite degeneracy of every Landau level.
* `Papers.arxiv_2211_07192.landauHamiltonian_spectrum_eq_independent`,
  `Papers.arxiv_2211_07192.landauUnitaryIntertwiner`,
  `Papers.arxiv_2211_07192.landauHamiltonian_unitaryConj_eq`,
  `Papers.arxiv_2211_07192.landauCore_closure_unitaryConj_eq`,
  `Papers.arxiv_2211_07192.landauHamiltonian_unitaryIntertwiner_eigen`,
  `Papers.arxiv_2211_07192.landauCore_closure_unitaryIntertwiner_eigen`: gauge/`ϑ`-invariance of
  the spectrum and explicit unitary equivalence and eigenvector covariance across gauges.
* `Papers.arxiv_2211_07192.naiveLandauEnergyLevel`,
  `Papers.arxiv_2211_07192.naiveLandauEnergyLevel_half_ne_one`: spectral gauge dependence of the
  naive minimal coupling prescription.
* `Papers.arxiv_2211_07192.exists_nondegenerate_landauSpectrum_witness`: non-vacuity witness on
  non-degenerate parameter values.

## Source correspondence

From `main.tex`:
* `(1.7)`: `naiveLandauEnergyLevel`,
  `naiveLandauEnergyLevel_half_ne_one`.
* `(3.22)–(3.23)`: `landauEnergyLevel`,
  `landauEnergyLevel_eq_deformed`, `landauHamiltonian_spectrum_eq`,
  `landauHamiltonian_eigenspace_infinite`, `landauHamiltonian_spectrum_eq_independent`.
* `(3.32)–(3.35)`:
  `landauUnitaryIntertwiner`, `landauHamiltonian_unitaryConj_eq`,
  `landauCore_closure_unitaryConj_eq`, `landauHamiltonian_unitaryIntertwiner_eigen`,
  `landauCore_closure_unitaryIntertwiner_eigen`.

## Formalization Notes

None for the Landau spectrum and gauge-equivalence results formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv SchwartzMap

section LandauReduction

/-- Positive real totalization `if 0 < x then x else 1`. -/
noncomputable def posOrOne (x : ℝ) : ℝ := if 0 < x then x else 1

theorem posOrOne_ne_zero (x : ℝ) : posOrOne x ≠ 0 := by
  rw [posOrOne]; split_ifs with h <;> [exact h.ne'; exact one_ne_zero]

theorem posOrOne_eq_of_pos {x : ℝ} (hx : 0 < x) : posOrOne x = x := by
  simp only [posOrOne, hx, ↓reduceIte]

/-- Explicit continuous linear equivalence on `𝓢(Plane2D, ℂ)` reducing the noncommutative Landau
Hamiltonian `landauSchwartzOp` to `(ħ * |e * B| / (2 * mass)) • oscXSchwartzOp`. -/
noncomputable def landauSchwartzEquiv (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) :=
  let U₁ := linearRescaleSchwartz (dilationEquiv (posOrOne_ne_zero (lambdaBar r e ħ ϑ B)))
  let U₂ := gaugePhaseSchwartz (e * (1 - r) * B / ħ)
  let U₃ := partialFourierYSchwartz
  let U₄ := linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B)))
  let U₅ := (linearRescaleSchwartz (xScaleEquiv (posOrOne_ne_zero (Real.sqrt (|e * B| / ħ))))).symm
  (((U₁.trans U₂).trans U₃).trans U₄).trans U₅

/-- Explicit unitary equivalence on `Lp ℂ 2 (volume : Measure Plane2D)` reducing `landauHamiltonian`
to `(ħ * |e * B| / (2 * mass)) • oscXOperator`. -/
noncomputable def landauUnitaryEquiv (r e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  let U₁ := linearRescaleL2 (dilationEquiv (posOrOne_ne_zero (lambdaBar r e ħ ϑ B)))
  let U₂ := gaugePhaseL2 (e * (1 - r) * B / ħ)
  let U₃ := partialFourierYL2
  let U₄ := linearRescaleL2 (shearEquiv (2 * Real.pi * ħ / (e * B)))
  let U₅ := (linearRescaleL2 (xScaleEquiv (posOrOne_ne_zero (Real.sqrt (|e * B| / ħ))))).symm
  (((U₁.trans U₂).trans U₃).trans U₄).trans U₅

@[simp]
theorem landauUnitaryEquiv_toLp (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    landauUnitaryEquiv r e ħ ϑ B (ψ.toLp 2) = (landauSchwartzEquiv r e ħ ϑ B ψ).toLp 2 := by
  dsimp only [landauUnitaryEquiv, landauSchwartzEquiv]
  simp only [LinearIsometryEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    linearRescaleL2_toLp, gaugePhaseL2_toLp, partialFourierYL2_toLp, linearRescaleL2_symm_toLp]

@[simp]
theorem landauUnitaryEquiv_symm_toLp (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (landauUnitaryEquiv r e ħ ϑ B).symm (ψ.toLp 2) =
      ((landauSchwartzEquiv r e ħ ϑ B).symm ψ).toLp 2 := by
  apply (landauUnitaryEquiv r e ħ ϑ B).injective
  rw [LinearIsometryEquiv.apply_symm_apply, landauUnitaryEquiv_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma landauSchwartzEquiv_kinMomXOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (ψ : 𝓢(Plane2D, ℂ)) :
    landauSchwartzEquiv r e ħ ϑ B (kinMomXOp r e ħ ϑ B ψ) =
      ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) •
        momXOp ħ (landauSchwartzEquiv r e ħ ϑ B ψ) := by
  set μ := posOrOne (lambdaBar r e ħ ϑ B)
  have hμ : μ ≠ 0 := posOrOne_ne_zero _
  have hμ_eq : μ = lambdaBar r e ħ ϑ B := posOrOne_eq_of_pos (lambdaBar_pos hħ hdisc)
  have hκ : posOrOne (Real.sqrt (|e * B| / ħ)) ≠ 0 := posOrOne_ne_zero _
  have hmx : ncMomCoeffX r e ħ ϑ B * μ = e * (1 - r) * B := by
    rw [hμ_eq, ncMomCoeffX_eq_neg_mul_ncFieldCoeffX, ncFieldCoeffX_eq_mul_bBar]
    linear_combination e * (1 - r) * lambdaBar_mul_bBar hħ.ne' hdisc (ncDenom_ne_zero hħ)
  have hU1 : linearRescaleSchwartz (dilationEquiv hμ) (kinMomXOp r e ħ ϑ B ψ) =
      (momXOp ħ + ((e * (1 - r) * B : ℝ) : ℂ) • posYOp)
        (linearRescaleSchwartz (dilationEquiv hμ) ψ) := by
    rw [kinMomXOp_eq hħ.ne', add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul,
      dilationEquiv_posYOp, momXOp_def, smul_apply, map_smul, dilationEquiv_partialXOp, smul_smul,
      smul_smul, add_comm, add_apply, smul_apply, smul_apply, smul_smul, ← Complex.ofReal_mul,
      hmx]
    congr 1; congr 1
    rw [← hμ_eq]; have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    push_cast; field_simp
  have hU2 : gaugePhaseSchwartz (e * (1 - r) * B / ħ)
      ((momXOp ħ + ((e * (1 - r) * B : ℝ) : ℂ) • posYOp)
        (linearRescaleSchwartz (dilationEquiv hμ) ψ)) =
      momXOp ħ (gaugePhaseSchwartz (e * (1 - r) * B / ħ)
        (linearRescaleSchwartz (dilationEquiv hμ) ψ)) := by
    rw [add_apply, smul_apply, map_add, map_smul, gaugePhaseSchwartz_momXOp,
      gaugePhaseSchwartz_posYOp, sub_apply, smul_apply,
      show ħ * (e * (1 - r) * B / ħ) = e * (1 - r) * B by field_simp [hħ.ne']]
    abel
  have hU4 (φ : 𝓢(Plane2D, ℂ)) :
      linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B))) (momXOp ħ φ) =
        momXOp ħ (linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B))) φ) := by
    rw [momXOp_def, smul_apply, smul_apply, map_smul, shearEquiv_partialXOp]
  have hU5 (φ : 𝓢(Plane2D, ℂ)) :
      (linearRescaleSchwartz (xScaleEquiv hκ)).symm (momXOp ħ φ) =
        ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) •
          momXOp ħ ((linearRescaleSchwartz (xScaleEquiv hκ)).symm φ) := by
    apply (linearRescaleSchwartz (xScaleEquiv hκ)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, momXOp_def, smul_apply, smul_apply,
      map_smul, xScaleEquiv_partialXOp, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
      smul_smul]
    congr 1; have hκc : (posOrOne (Real.sqrt (|e * B| / ħ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hκ
    push_cast; field_simp
  change (linearRescaleSchwartz (xScaleEquiv hκ)).symm
      (linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B)))
        (partialFourierYSchwartz
          (gaugePhaseSchwartz (e * (1 - r) * B / ħ)
            (linearRescaleSchwartz (dilationEquiv hμ) (kinMomXOp r e ħ ϑ B ψ))))) = _
  rw [hU1, hU2, partialFourierYSchwartz_momXOp, hU4, hU5]; rfl

private lemma landauSchwartzEquiv_kinMomYOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    landauSchwartzEquiv r e ħ ϑ B (kinMomYOp r e ħ ϑ B ψ) =
      -((e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹ : ℝ) : ℂ) •
        posXOp (landauSchwartzEquiv r e ħ ϑ B ψ) := by
  set μ := posOrOne (lambdaBar r e ħ ϑ B)
  have hμ : μ ≠ 0 := posOrOne_ne_zero _
  have hμ_eq : μ = lambdaBar r e ħ ϑ B := posOrOne_eq_of_pos (lambdaBar_pos hħ hdisc)
  have hκ : posOrOne (Real.sqrt (|e * B| / ħ)) ≠ 0 := posOrOne_ne_zero _
  have hmy : ncMomCoeffY r e ħ ϑ B * μ = -(e * r * B) := by
    rw [hμ_eq, ncMomCoeffY_eq_neg_mul_ncFieldCoeffY, ncFieldCoeffY_eq_mul_bBar]
    linear_combination -e * r * lambdaBar_mul_bBar hħ.ne' hdisc (ncDenom_ne_zero hħ)
  have hU1 : linearRescaleSchwartz (dilationEquiv hμ) (kinMomYOp r e ħ ϑ B ψ) =
      (momYOp ħ - ((e * r * B : ℝ) : ℂ) • posXOp)
        (linearRescaleSchwartz (dilationEquiv hμ) ψ) := by
    rw [kinMomYOp_eq hħ.ne', add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul,
      dilationEquiv_posXOp, momYOp_def, smul_apply, map_smul, dilationEquiv_partialYOp, smul_smul,
      smul_smul, add_comm, sub_apply, smul_apply, smul_smul, ← Complex.ofReal_mul, hmy]
    rw [← hμ_eq]; have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    push_cast
    rw [show ((μ : ℂ) * (-Complex.I * (ħ : ℂ)) * (μ : ℂ)⁻¹) •
          partialYOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) =
        (-Complex.I * (ħ : ℂ)) • partialYOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) from by
      congr 1; field_simp, Pi.smul_apply, neg_smul, sub_eq_add_neg]
  have hU2 : gaugePhaseSchwartz (e * (1 - r) * B / ħ)
      ((momYOp ħ - ((e * r * B : ℝ) : ℂ) • posXOp)
        (linearRescaleSchwartz (dilationEquiv hμ) ψ)) =
      (momYOp ħ - ((e * B : ℝ) : ℂ) • posXOp)
        (gaugePhaseSchwartz (e * (1 - r) * B / ħ)
          (linearRescaleSchwartz (dilationEquiv hμ) ψ)) := by
    rw [sub_apply, smul_apply, map_sub, map_smul, gaugePhaseSchwartz_momYOp,
      gaugePhaseSchwartz_posXOp, sub_apply, sub_apply, smul_apply, smul_apply]
    have hcoeff : ħ * (e * (1 - r) * B / ħ) + e * r * B = e * B := by
      field_simp [hħ.ne']; ring
    rw [← hcoeff, Complex.ofReal_add, add_smul]; abel
  have hU3 (φ : 𝓢(Plane2D, ℂ)) :
      partialFourierYSchwartz ((momYOp ħ - ((e * B : ℝ) : ℂ) • posXOp) φ) =
        (((2 * Real.pi * ħ : ℝ) : ℂ) • posYOp - ((e * B : ℝ) : ℂ) • posXOp)
          (partialFourierYSchwartz φ) := by
    rw [sub_apply, smul_apply, map_sub, map_smul, partialFourierYSchwartz_momYOp,
      partialFourierYSchwartz_posXOp, sub_apply, smul_apply, smul_apply]
  have hU4 (φ : 𝓢(Plane2D, ℂ)) :
      linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B)))
          ((((2 * Real.pi * ħ : ℝ) : ℂ) • posYOp - ((e * B : ℝ) : ℂ) • posXOp) φ) =
        -((e * B : ℝ) : ℂ) • posXOp
          (linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B))) φ) := by
    rw [sub_apply, smul_apply, smul_apply, map_sub, map_smul, map_smul, shearEquiv_posYOp,
      shearEquiv_posXOp, add_apply, smul_apply, smul_add, smul_smul, ← Complex.ofReal_mul,
      show e * B * (2 * Real.pi * ħ / (e * B)) = 2 * Real.pi * ħ by field_simp [he, hB]]
    module
  have hU5 (φ : 𝓢(Plane2D, ℂ)) :
      (linearRescaleSchwartz (xScaleEquiv hκ)).symm (-((e * B : ℝ) : ℂ) • posXOp φ) =
        -((e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹ : ℝ) : ℂ) •
          posXOp ((linearRescaleSchwartz (xScaleEquiv hκ)).symm φ) := by
    apply (linearRescaleSchwartz (xScaleEquiv hκ)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, xScaleEquiv_posXOp,
      ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    congr 1; push_cast
    have hκc : (posOrOne (Real.sqrt (|e * B| / ħ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    field_simp
  change (linearRescaleSchwartz (xScaleEquiv hκ)).symm
      (linearRescaleSchwartz (shearEquiv (2 * Real.pi * ħ / (e * B)))
        (partialFourierYSchwartz
          (gaugePhaseSchwartz (e * (1 - r) * B / ħ)
            (linearRescaleSchwartz (dilationEquiv hμ) (kinMomYOp r e ħ ϑ B ψ))))) = _
  rw [hU1, hU2, hU3, hU4, hU5]; rfl

/-- **Exact Schwartz-space unitary reduction**: `landauSchwartzEquiv` conjugates
`landauSchwartzOp` into `(ħ * |e * B| / (2 * mass)) • oscXSchwartzOp`. -/
theorem landauSchwartzEquiv_landauSchwartzOp {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    landauSchwartzEquiv r e ħ ϑ B (landauSchwartzOp r mass e ħ ϑ B ψ) =
      ((ħ * |e * B| / (2 * mass) : ℝ) : ℂ) • oscXSchwartzOp (landauSchwartzEquiv r e ħ ϑ B ψ) := by
  have hκ_eq : posOrOne (Real.sqrt (|e * B| / ħ)) = Real.sqrt (|e * B| / ħ) :=
    posOrOne_eq_of_pos (Real.sqrt_pos.mpr (div_pos (abs_pos.mpr (mul_ne_zero he hB)) hħ))
  have hκ_sq : posOrOne (Real.sqrt (|e * B| / ħ)) ^ 2 = |e * B| / ħ := by
    rw [hκ_eq, Real.sq_sqrt (div_nonneg (abs_nonneg _) hħ.le)]
  have hx2 : landauSchwartzEquiv r e ħ ϑ B (kinMomXOp r e ħ ϑ B (kinMomXOp r e ħ ϑ B ψ)) =
      ((ħ * |e * B| : ℝ) : ℂ) •
        (-(partialXOp.comp partialXOp)) (landauSchwartzEquiv r e ħ ϑ B ψ) := by
    rw [landauSchwartzEquiv_kinMomXOp hħ hdisc, landauSchwartzEquiv_kinMomXOp hħ hdisc, map_smul,
      momXOp_def, smul_apply, smul_apply, map_smul, smul_smul, smul_smul, smul_smul,
      neg_apply, ContinuousLinearMap.comp_apply]
    have hcoeff : ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ)) *
        (((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ))) =
        -((ħ * |e * B| : ℝ) : ℂ) := by
      calc ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ)) *
            (((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ)))
          = (((posOrOne (Real.sqrt (|e * B| / ħ))) ^ 2 * ħ ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by
              push_cast; ring
        _ = -((ħ * |e * B| : ℝ) : ℂ) := by
            rw [Complex.I_sq, hκ_sq]; push_cast; field_simp [hħ.ne']
    rw [show ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) *
          ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) *
          (-Complex.I * (ħ : ℂ)) * (-Complex.I * (ħ : ℂ)) =
        ((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ)) *
          (((posOrOne (Real.sqrt (|e * B| / ħ)) : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ))) by ring,
      hcoeff, neg_smul, smul_neg]
  have hy2 : landauSchwartzEquiv r e ħ ϑ B (kinMomYOp r e ħ ϑ B (kinMomYOp r e ħ ϑ B ψ)) =
      ((ħ * |e * B| : ℝ) : ℂ) •
        (posXOp.comp posXOp) (landauSchwartzEquiv r e ħ ϑ B ψ) := by
    rw [landauSchwartzEquiv_kinMomYOp hħ hdisc he hB, landauSchwartzEquiv_kinMomYOp hħ hdisc he hB,
      map_smul, smul_smul, ContinuousLinearMap.comp_apply]
    congr 1
    have hr : -(e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹) *
        -(e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹) = ħ * |e * B| := by
      calc -(e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹) *
            -(e * B * (posOrOne (Real.sqrt (|e * B| / ħ)))⁻¹)
          = (e * B) ^ 2 / (posOrOne (Real.sqrt (|e * B| / ħ)) ^ 2) := by ring
        _ = |e * B| ^ 2 / (|e * B| / ħ) := by rw [sq_abs, hκ_sq]
        _ = ħ * |e * B| := by field_simp [abs_ne_zero.mpr (mul_ne_zero he hB)]
    exact_mod_cast hr
  rw [landauSchwartzOp_def, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, hx2, hy2, ← smul_add, smul_smul,
    ← add_apply, ← oscXSchwartzOp_def]
  congr 1
  have hr : 1 / (2 * mass) * (ħ * |e * B|) = ħ * |e * B| / (2 * mass) := by ring
  exact_mod_cast hr

end LandauReduction

section LandauSpectrum

/-- Landau energy level `E_n = (ħ |e B| / m) (n + 1/2)` from `(3.22)–(3.23)`. -/
noncomputable def landauEnergyLevel (mass e ħ B : ℝ) (n : ℕ) : ℝ :=
  ħ * |e * B| / mass * ((n : ℝ) + 1 / 2)

theorem landauEnergyLevel_def (mass e ħ B : ℝ) (n : ℕ) :
    landauEnergyLevel mass e ħ B n = ħ * |e * B| / mass * ((n : ℝ) + 1 / 2) := rfl

/-- Gauge-invariant agreement `(3.23)` of the deformed Landau energy levels with the undeformed
Landau levels: `E_n(m_*, e_*, ħ, B̄) = E_n(m, e, ħ, B)`. -/
theorem landauEnergyLevel_eq_deformed {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (n : ℕ) :
    landauEnergyLevel (effMass r mass e ħ ϑ B) (effCharge r e ħ ϑ B) ħ (bBar r e ħ ϑ B) n =
      landauEnergyLevel mass e ħ B n := by
  simp only [landauEnergyLevel_def, eff_cyclotron_energy_eq hħ hdisc]

/-- Self-adjoint realization of the noncommutative Landau Hamiltonian on `L²(Plane2D, ℂ)`,
constructed by unitary conjugation of `(ħ |e B| / (2m)) • oscXOperator`. -/
noncomputable def landauHamiltonian (r mass e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  LinearPMap.unitaryConj (landauUnitaryEquiv r e ħ ϑ B).symm
    ((((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) • oscXOperator)

theorem landauHamiltonian_def (r mass e ħ ϑ B : ℝ) :
    landauHamiltonian r mass e ħ ϑ B =
      LinearPMap.unitaryConj (landauUnitaryEquiv r e ħ ϑ B).symm
        ((((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) • oscXOperator) := rfl

/-- `landauHamiltonian r mass e ħ ϑ B` is self-adjoint whenever `mass ≠ 0`, `ħ ≠ 0`, `e ≠ 0`, and
`B ≠ 0`. -/
theorem isSelfAdjoint_landauHamiltonian (r : ℝ) {mass e ħ : ℝ} (ϑ : ℝ) {B : ℝ}
    (hmass : mass ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) (hB : B ≠ 0) :
    IsSelfAdjoint (landauHamiltonian r mass e ħ ϑ B) := by
  have hc : ħ * |e * B| / (2 * mass) ≠ 0 :=
    div_ne_zero (mul_ne_zero hħ (abs_ne_zero.mpr (mul_ne_zero he hB)))
      (mul_ne_zero two_ne_zero hmass)
  have hsa : IsSelfAdjoint ((((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) • oscXOperator) := by
    rw [LinearPMap.isSelfAdjoint_def,
      LinearPMap.adjoint_smul oscXOperator (Complex.ofReal_ne_zero.mpr hc),
      LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_oscXOperator, Complex.conj_ofReal]
  exact LinearPMap.isSelfAdjoint_unitaryConj hsa

/-- Every Schwartz function `ψ : 𝓢(Plane2D, ℂ)` lies in `(landauHamiltonian r mass e ħ ϑ B).domain`.
-/
theorem mem_landauHamiltonian_domain_of_schwartz (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    ψ.toLp 2 (volume : Measure Plane2D) ∈ (landauHamiltonian r mass e ħ ϑ B).domain := by
  rw [landauHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    LinearPMap.smul_domain, landauUnitaryEquiv_toLp]
  exact mem_oscXOperator_domain_of_schwartz _

/-- On every Schwartz function `ψ : 𝓢(Plane2D, ℂ)`, `landauHamiltonian` agrees with
`landauSchwartzOp`. -/
theorem landauHamiltonian_apply_schwartz {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    landauHamiltonian r mass e ħ ϑ B
        ⟨ψ.toLp 2 (volume : Measure Plane2D),
          mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ =
      (landauSchwartzOp r mass e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D) := by
  have happ : landauHamiltonian r mass e ħ ϑ B
        ⟨ψ.toLp 2 (volume : Measure Plane2D),
          mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ =
      (landauUnitaryEquiv r e ħ ϑ B).symm
        (((((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) • oscXOperator)
          ⟨(landauSchwartzEquiv r e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D),
            mem_oscXOperator_domain_of_schwartz _⟩) := by
    change LinearPMap.unitaryConj (landauUnitaryEquiv r e ħ ϑ B).symm
        ((((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) • oscXOperator)
        ⟨ψ.toLp 2 (volume : Measure Plane2D), _⟩ = _
    rw [LinearPMap.unitaryConj_apply]; congr 1
    refine Subtype.ext (by simp only [LinearIsometryEquiv.symm_symm, landauUnitaryEquiv_toLp])
  rw [happ, LinearPMap.smul_apply, oscXOperator_apply_schwartz,
    show (((ħ * |e * B| / (2 * mass) : ℝ) : ℂ)) •
        (oscXSchwartzOp (landauSchwartzEquiv r e ħ ϑ B ψ)).toLp 2 (volume : Measure Plane2D) =
      (((ħ * |e * B| / (2 * mass) : ℝ) : ℂ) •
        oscXSchwartzOp (landauSchwartzEquiv r e ħ ϑ B ψ)).toLp 2
          (volume : Measure Plane2D) from rfl,
    ← landauSchwartzEquiv_landauSchwartzOp hħ hdisc he hB ψ, landauUnitaryEquiv_symm_toLp,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Explicit Schwartz-space Landau eigenfunction `ψ_{n, k}^r = U_r⁻¹ (ψ_n ⊗ ψ_k)` at Landau
level `n : ℕ` and degeneracy index `k : ℕ`. -/
noncomputable def landauEigenfunction (r e ħ ϑ B : ℝ) (n k : ℕ) : 𝓢(Plane2D, ℂ) :=
  (landauSchwartzEquiv r e ħ ϑ B).symm (SchwartzMap.hermitePiSchwartz 2 ![n, k])

theorem landauEigenfunction_def (r e ħ ϑ B : ℝ) (n k : ℕ) :
    landauEigenfunction r e ħ ϑ B n k =
      (landauSchwartzEquiv r e ħ ϑ B).symm (SchwartzMap.hermitePiSchwartz 2 ![n, k]) := rfl

/-- Equivalence identifying `ℕ × ℕ` with `Fin 2 → ℕ`. -/
def finTwoNatEquiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]
  invFun α := (α 0, α 1)
  left_inv _ := rfl
  right_inv α := by ext i; fin_cases i <;> rfl

/-- Reindexing `ℓ²(κ, ℂ)` along an equivalence `e : κ ≃ ι`. -/
noncomputable def lpReindexEquiv {κ ι : Type*} (e : κ ≃ ι) :
    lp (fun _ : κ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun x := ⟨fun i ↦ x (e.symm i), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.symm.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x))⟩
  invFun y := ⟨fun k ↦ y (e k), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y))⟩
  left_inv x := lp.ext (funext fun k ↦ by change x (e.symm (e k)) = x k; simp)
  right_inv y := lp.ext (funext fun i ↦ by change y (e (e.symm i)) = y i; simp)
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' x := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum (p := 2) hpos, lp.norm_rpow_eq_tsum (p := 2) hpos]
    exact e.symm.tsum_eq (fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal)

/-- Complete orthonormal Hilbert basis of Landau eigenfunctions on
`Lp ℂ 2 (volume : Measure Plane2D)`. -/
noncomputable def landauBasis (r e ħ ϑ B : ℝ) :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  HilbertBasis.ofRepr
    (((landauUnitaryEquiv r e ħ ϑ B).trans planeHermiteBasis.repr).trans
      (lpReindexEquiv finTwoNatEquiv).symm)

@[simp]
theorem landauBasis_apply (r e ħ ϑ B : ℝ) (n k : ℕ) :
    landauBasis r e ħ ϑ B (n, k) =
      (landauEigenfunction r e ħ ϑ B n k).toLp 2 (volume : Measure Plane2D) := by
  classical
  have h1 : landauBasis r e ħ ϑ B (n, k) =
      (landauUnitaryEquiv r e ħ ϑ B).symm (planeHermiteBasis (finTwoNatEquiv (n, k))) := by
    apply (landauBasis r e ħ ϑ B).repr.injective
    rw [HilbertBasis.repr_self]
    ext α
    change lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (n, k) (1 : ℂ) α =
      (lpReindexEquiv finTwoNatEquiv).symm
        (planeHermiteBasis.repr ((landauUnitaryEquiv r e ħ ϑ B)
          ((landauUnitaryEquiv r e ħ ϑ B).symm (planeHermiteBasis (finTwoNatEquiv (n, k)))))) α
    rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self]
    change lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (n, k) 1 α =
      lp.single (E := fun _ : Fin 2 → ℕ ↦ ℂ) 2 (finTwoNatEquiv (n, k)) 1 (finTwoNatEquiv α)
    simp only [lp.single_apply, Pi.single_apply, finTwoNatEquiv.injective.eq_iff]
  rw [h1, planeHermiteBasis_apply, landauUnitaryEquiv_symm_toLp]; rfl

/-- `landauEigenfunction r e ħ ϑ B n k` is a Schwartz-space eigenfunction of `landauSchwartzOp`
with eigenvalue `landauEnergyLevel mass e ħ B n`. -/
theorem landauSchwartzOp_eigenfunction {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n k : ℕ) :
    landauSchwartzOp r mass e ħ ϑ B (landauEigenfunction r e ħ ϑ B n k) =
      (landauEnergyLevel mass e ħ B n : ℂ) • landauEigenfunction r e ħ ϑ B n k := by
  apply (landauSchwartzEquiv r e ħ ϑ B).injective
  rw [landauSchwartzEquiv_landauSchwartzOp hħ hdisc he hB,
    landauEigenfunction_def, ContinuousLinearEquiv.apply_symm_apply,
    oscXSchwartzOp_hermitePiSchwartz, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  congr 1; simp only [Matrix.cons_val_zero, landauEnergyLevel_def]
  have hr : (ħ * |e * B| / (2 * mass)) * (2 * (n : ℝ) + 1) =
      ħ * |e * B| / mass * ((n : ℝ) + 1 / 2) := by
    field_simp [hmass]
  exact_mod_cast hr

/-- `landauEigenfunction r e ħ ϑ B n k` is an `L²` eigenvector of `landauHamiltonian` with
eigenvalue `landauEnergyLevel mass e ħ B n`. -/
theorem landauHamiltonian_eigenfunction {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n k : ℕ) :
    landauHamiltonian r mass e ħ ϑ B
        ⟨(landauEigenfunction r e ħ ϑ B n k).toLp 2 (volume : Measure Plane2D),
          mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B
            (landauEigenfunction r e ħ ϑ B n k)⟩ =
      (landauEnergyLevel mass e ħ B n : ℂ) •
        (landauEigenfunction r e ħ ϑ B n k).toLp 2 (volume : Measure Plane2D) := by
  rw [landauHamiltonian_apply_schwartz hħ hdisc he hB,
    landauSchwartzOp_eigenfunction hmass hħ hdisc he hB]; rfl

/-- Dense submodule of `L²(Plane2D, ℂ)` consisting of Schwartz functions. -/
noncomputable def schwartzSubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap

theorem mem_schwartzSubmodule_iff (f : Lp ℂ 2 (volume : Measure Plane2D)) :
    f ∈ schwartzSubmodule ↔ ∃ ψ : 𝓢(Plane2D, ℂ), ψ.toLp 2 (volume : Measure Plane2D) = f :=
  Iff.rfl

theorem dense_schwartzSubmodule :
    Dense (schwartzSubmodule : Set (Lp ℂ 2 (volume : Measure Plane2D))) := by
  change DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D))
  exact denseRange_toLpCLM_plane

/-- Minimal Schwartz-domain realization of `landauSchwartzOp` on `L²(Plane2D, ℂ)`. -/
noncomputable def landauCore (r mass e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure Plane2D) where
  domain := schwartzSubmodule
  toFun :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap.comp
      ((landauSchwartzOp r mass e ħ ϑ B).toLinearMap.comp
        (LinearEquiv.ofInjective
          (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
          (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm.toLinearMap)

@[simp]
theorem landauCore_domain (r mass e ħ ϑ B : ℝ) :
    (landauCore r mass e ħ ϑ B).domain = schwartzSubmodule := rfl

theorem landauCore_apply_schwartz (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    landauCore r mass e ħ ϑ B ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩ =
      (landauSchwartzOp r mass e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D) := by
  change (landauSchwartzOp r mass e ħ ϑ B
      ((LinearEquiv.ofInjective
          (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
          (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm
        ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩)).toLp 2 (volume : Measure Plane2D) = _
  exact congrArg (fun f ↦ (landauSchwartzOp r mass e ħ ϑ B f).toLp 2 (volume : Measure Plane2D))
    ((LinearEquiv.ofInjective
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
      (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm_apply_apply ψ)

/-- `landauCore` is contained in `landauHamiltonian`. -/
theorem landauCore_le_landauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    landauCore r mass e ħ ϑ B ≤ landauHamiltonian r mass e ħ ϑ B := by
  refine ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨ψ, rfl⟩ := (mem_schwartzSubmodule_iff u).mp hu
    exact mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ
  · obtain ⟨ψ, hψ⟩ := (mem_schwartzSubmodule_iff (u : Lp ℂ 2 (volume : Measure Plane2D))).mp u.2
    have hu_eq : u = ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩ := Subtype.ext hψ.symm
    have hv_eq : v = ⟨ψ.toLp 2 (volume : Measure Plane2D),
        mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ :=
      Subtype.ext (huv.symm.trans hψ.symm)
    rw [hu_eq, hv_eq, landauCore_apply_schwartz,
      landauHamiltonian_apply_schwartz hħ hdisc he hB]

private lemma landauBasis_repr_apply_landauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (u : (landauHamiltonian r mass e ħ ϑ B).domain) (α : ℕ × ℕ) :
    (landauBasis r e ħ ϑ B).repr (landauHamiltonian r mass e ħ ϑ B u) α =
      (landauEnergyLevel mass e ħ B α.1 : ℂ) *
        (landauBasis r e ħ ϑ B).repr (u : Lp ℂ 2 (volume : Measure Plane2D)) α := by
  have hHsa := isSelfAdjoint_landauHamiltonian r ϑ hmass hħ.ne' he hB
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have hba : landauBasis r e ħ ϑ B α = (landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 :=
    landauBasis_apply r e ħ ϑ B α.1 α.2
  have hsym := hHsa.isFormalAdjoint
    ⟨landauBasis r e ħ ϑ B α, hba ▸ mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _⟩ u
  have heig := landauHamiltonian_eigenfunction hmass hħ hdisc he hB α.1 α.2
  have hba_sub :
      (⟨landauBasis r e ħ ϑ B α,
          hba ▸ mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _⟩ :
        (landauHamiltonian r mass e ħ ϑ B).domain) =
      ⟨(landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 (volume : Measure Plane2D),
        mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _⟩ := Subtype.ext hba
  have hsub : landauHamiltonian r mass e ħ ϑ B
      ⟨landauBasis r e ħ ϑ B α, hba ▸ mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _⟩ =
      (landauEnergyLevel mass e ħ B α.1 : ℂ) • landauBasis r e ħ ϑ B α := by
    rw [hba_sub, heig, hba]
  change ⟪landauBasis r e ħ ϑ B α, landauHamiltonian r mass e ħ ϑ B u⟫_ℂ = _
  rw [← hsym, hsub, inner_smul_left, Complex.conj_ofReal]

/-- The operator closure of `landauCore` equals `landauHamiltonian`. -/
theorem landauCore_closure_eq_landauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauCore r mass e ħ ϑ B).closure = landauHamiltonian r mass e ħ ϑ B := by
  set T := landauCore r mass e ħ ϑ B
  set H := landauHamiltonian r mass e ħ ϑ B
  have hTH : T ≤ H := landauCore_le_landauHamiltonian hħ hdisc he hB
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_landauHamiltonian r ϑ hmass hħ.ne' he hB
  have hTclos : T.IsClosable := hHsa.isClosed.isClosable.leIsClosable hTH
  refine le_antisymm
    (by simpa only [hHsa.isClosed.closure_eq] using hHsa.isClosed.isClosable.closure_mono hTH) ?_
  have hmem_clo : ∀ u : H.domain, ((u : Lp ℂ 2 (volume : Measure Plane2D)), H u) ∈
      T.closure.graph := by
    intro u
    rw [← hTclos.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe]
    let b := landauBasis r e ħ ϑ B
    let S : Finset (ℕ × ℕ) → T.domain := fun s ↦
      ∑ α ∈ s, b.repr (u : Lp ℂ 2 (volume : Measure Plane2D)) α •
        ⟨(landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 (volume : Measure Plane2D),
          ⟨landauEigenfunction r e ħ ϑ B α.1 α.2, rfl⟩⟩
    have hS_lim :
        Filter.Tendsto (fun s : Finset (ℕ × ℕ) ↦ (S s : Lp ℂ 2 (volume : Measure Plane2D)))
          Filter.atTop (nhds (u : Lp ℂ 2 (volume : Measure Plane2D))) := by
      refine Filter.Tendsto.congr (fun s ↦ ?_)
        (b.hasSum_repr (u : Lp ℂ 2 (volume : Measure Plane2D)))
      dsimp only [S]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [SetLike.val_smul, landauBasis_apply]
    have hTS_lim : Filter.Tendsto (fun s : Finset (ℕ × ℕ) ↦ T (S s)) Filter.atTop (nhds (H u)) := by
      refine Filter.Tendsto.congr (fun s ↦ ?_) (b.hasSum_repr (H u))
      dsimp only [S]
      change _ = T.toFun (∑ α ∈ s, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [LinearMap.map_smul]
      change _ = b.repr (u : Lp ℂ 2 (volume : Measure Plane2D)) α •
        T ⟨(landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 (volume : Measure Plane2D),
          ⟨landauEigenfunction r e ħ ϑ B α.1 α.2, rfl⟩⟩
      rw [landauCore_apply_schwartz, landauSchwartzOp_eigenfunction hmass hħ hdisc he hB,
        show ((landauEnergyLevel mass e ħ B α.1 : ℂ) •
            landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 (volume : Measure Plane2D) =
          (landauEnergyLevel mass e ħ B α.1 : ℂ) •
            (landauEigenfunction r e ħ ϑ B α.1 α.2).toLp 2 (volume : Measure Plane2D) from rfl,
        smul_smul, mul_comm, ← landauBasis_repr_apply_landauHamiltonian hmass hħ hdisc he hB u α,
        ← landauBasis_apply]
    exact mem_closure_of_tendsto (hS_lim.prodMk_nhds hTS_lim)
      (Filter.Eventually.of_forall fun s ↦ T.mem_graph (S s))
  refine ⟨fun u hu ↦ LinearPMap.mem_domain_of_mem_graph (hmem_clo ⟨u, hu⟩), fun u v huv ↦ ?_⟩
  have hv_mem : ((v : Lp ℂ 2 (volume : Measure Plane2D)), H u) ∈ T.closure.graph := by
    rw [← huv]; exact hmem_clo u
  have heq := (T.closure.image_iff v.2).2 hv_mem
  rwa [Subtype.coe_eta] at heq

/-- **Essential self-adjointness of the noncommutative Landau Hamiltonian on `𝓢(Plane2D, ℂ)`.** -/
theorem isEssentiallySelfAdjoint_landauCore {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauCore r mass e ħ ϑ B).IsEssentiallySelfAdjoint := by
  have hTH := landauCore_le_landauHamiltonian (mass := mass) hħ hdisc he hB
  have hHsa := isSelfAdjoint_landauHamiltonian r ϑ hmass hħ.ne' he hB
  refine ⟨dense_schwartzSubmodule, hHsa.isClosed.isClosable.leIsClosable hTH, ?_⟩
  rw [landauCore_closure_eq_landauHamiltonian hmass hħ hdisc he hB]; exact hHsa

/-- `landauHamiltonian` is the unique self-adjoint extension of `landauCore`. -/
theorem hasUniqueSelfAdjointExtension_landauCore {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauCore r mass e ħ ϑ B).HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_landauCore hmass hħ hdisc he hB).hasUniqueSelfAdjointExtension

private lemma exists_gap_of_notMem_landauLevels {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∉ Set.range (fun n : ℕ ↦ ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) :
    ∃ δ > 0, ∀ n : ℕ, δ ≤ ‖z - ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)‖ := by
  by_cases him : z.im ≠ 0
  · refine ⟨|z.im|, abs_pos.mpr him, fun n ↦ ?_⟩
    have him' : (z - ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)).im = z.im := by simp
    rw [← him']; exact Complex.abs_im_le_norm _
  · rw [not_not] at him
    have hre : ∀ n : ℕ, z.re ≠ c * ((n : ℝ) + 1 / 2) := fun n heq ↦
      hz ⟨n, Complex.ext heq.symm (by simp [him])⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((|z.re| + 1) / c)
    have hge_N : ∀ n : ℕ, N ≤ n → 1 ≤ ‖z - ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)‖ := fun n hn ↦ by
      have h1 : |z.re| + 1 < c * ((n : ℝ) + 1 / 2) := by
        have hNc : |z.re| + 1 < c * (N : ℝ) := (div_lt_iff₀ hc).mp hN |>.trans_eq (mul_comm _ _)
        nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hn) hc.le]
      have hcast : z - ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) =
          ((z.re - c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (by linarith [abs_nonneg z.re, le_abs_self z.re])]
      linarith [le_abs_self z.re]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact ⟨1, one_pos, fun n ↦ hge_N n (Nat.zero_le n)⟩
    · let S := (Finset.range N).image fun n : ℕ ↦ ‖z - ((c * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)‖
      have hSne : S.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hNpos, rfl⟩⟩
      have hSpos : 0 < S.min' hSne := by
        rw [Finset.lt_min'_iff]; intro x hx
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
        exact norm_pos_iff.mpr fun h0 ↦
          hre n (sub_eq_zero.mp (by simpa using congrArg Complex.re h0))
      refine ⟨min 1 (S.min' hSne), lt_min one_pos hSpos, fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (min_le_right _ _).trans (Finset.min'_le S _
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
      · exact (min_le_left _ _).trans (hge_N n (le_of_not_gt hn))

/-- Every Landau energy level belongs to the point spectrum of `landauHamiltonian`. -/
theorem landauEnergyLevel_mem_pointSpectrum {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n : ℕ) :
    (landauEnergyLevel mass e ħ B n : ℂ) ∈ (landauHamiltonian r mass e ħ ϑ B).pointSpectrum := by
  rw [LinearPMap.mem_pointSpectrum_iff]
  refine ⟨⟨(landauEigenfunction r e ħ ϑ B n 0).toLp 2 (volume : Measure Plane2D),
      mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _⟩, fun h0 ↦ ?_,
    landauHamiltonian_eigenfunction hmass hħ hdisc he hB n 0⟩
  have hnorm : ‖landauBasis r e ħ ϑ B (n, 0)‖ = 1 :=
    (landauBasis r e ħ ϑ B).orthonormal.norm_eq_one (n, 0)
  have h0' : (landauEigenfunction r e ħ ϑ B n 0).toLp 2 (volume : Measure Plane2D) = 0 := h0
  rw [landauBasis_apply, h0', norm_zero] at hnorm; norm_num at hnorm

/-- **Exact spectrum of the noncommutative Landau Hamiltonian**:
`σ(Ĥ^r) = { (ħ |e B| / m) (n + 1/2) | n : ℕ }`. -/
theorem landauHamiltonian_spectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauHamiltonian r mass e ħ ϑ B).spectrum =
      Set.range (fun n : ℕ ↦ (landauEnergyLevel mass e ħ B n : ℂ)) := by
  set H := landauHamiltonian r mass e ħ ϑ B
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_landauHamiltonian r ϑ hmass.ne' hħ.ne' he hB
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · by_contra hz_not
    have hc : 0 < ħ * |e * B| / mass :=
      div_pos (mul_pos hħ (abs_pos.mpr (mul_ne_zero he hB))) hmass
    obtain ⟨δ, hδ, hgap⟩ := exists_gap_of_notMem_landauLevels hc (by
      simpa only [landauEnergyLevel_def] using hz_not)
    refine (H.mem_spectrum_iff z).mp hz (hHsa.mem_resolventSet_of_norm_le hδ fun x ↦ ?_)
    let b := landauBasis r e ħ ϑ B
    have hcoord (α : ℕ × ℕ) :
        b.repr (z • (x : Lp ℂ 2 (volume : Measure Plane2D)) - H x) α =
          (z - (landauEnergyLevel mass e ħ B α.1 : ℂ)) *
            b.repr (x : Lp ℂ 2 (volume : Measure Plane2D)) α := by
      rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        landauBasis_repr_apply_landauHamiltonian hmass.ne' hħ hdisc he hB x α]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow,
      ← b.repr.norm_map (x : Lp ℂ 2 (volume : Measure Plane2D)),
      ← b.repr.norm_map (z • (x : Lp ℂ 2 (volume : Measure Plane2D)) - H x)]
    have hnorm_x :=
      lp.norm_rpow_eq_tsum (p := 2) hpos (b.repr (x : Lp ℂ 2 (volume : Measure Plane2D)))
    have hnorm_y := lp.norm_rpow_eq_tsum (p := 2) hpos
      (b.repr (z • (x : Lp ℂ 2 (volume : Measure Plane2D)) - H x))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_x hnorm_y
    rw [hnorm_x, hnorm_y, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun α ↦ ?_) ?_ ?_
    · rw [hcoord α, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq₀ hδ.le (norm_nonneg _) |>.mpr (hgap α.1))
        (sq_nonneg _)
    · have hs := ((memℓp_gen_iff hpos).mp
        (lp.memℓp (b.repr (x : Lp ℂ 2 (volume : Measure Plane2D))))).mul_left (δ ^ 2)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    · have hs := (memℓp_gen_iff hpos).mp
        (lp.memℓp (b.repr (z • (x : Lp ℂ 2 (volume : Measure Plane2D)) - H x)))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  · rintro z ⟨n, rfl⟩
    exact LinearPMap.pointSpectrum_subset_spectrum H
      (landauEnergyLevel_mem_pointSpectrum hmass.ne' hħ hdisc he hB n)

/-- The point spectrum of `landauHamiltonian` coincides with the full spectrum. -/
theorem landauHamiltonian_pointSpectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauHamiltonian r mass e ħ ϑ B).pointSpectrum =
      Set.range (fun n : ℕ ↦ (landauEnergyLevel mass e ħ B n : ℂ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← landauHamiltonian_spectrum_eq hmass hħ hdisc he hB]
    exact LinearPMap.pointSpectrum_subset_spectrum _
  · rintro z ⟨n, rfl⟩
    exact landauEnergyLevel_mem_pointSpectrum hmass.ne' hħ hdisc he hB n

/-- The continuous spectrum of `landauHamiltonian` is empty. -/
theorem landauHamiltonian_continuousSpectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    (landauHamiltonian r mass e ħ ϑ B).continuousSpectrum = ∅ := by
  have hHsa := isSelfAdjoint_landauHamiltonian r ϑ hmass.ne' hħ.ne' he hB
  ext z
  rw [hHsa.mem_continuousSpectrum_iff, landauHamiltonian_spectrum_eq hmass hħ hdisc he hB,
    landauHamiltonian_pointSpectrum_eq hmass hħ hdisc he hB]
  simp

/-- Eigenspace of `landauHamiltonian r mass e ħ ϑ B` at the `n`-th Landau level. -/
noncomputable def landauEigenspace (r mass e ħ ϑ B : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  (LinearMap.ker ((landauHamiltonian r mass e ħ ϑ B).smulSub
    (landauEnergyLevel mass e ħ B n : ℂ))).map (landauHamiltonian r mass e ħ ϑ B).domain.subtype

theorem mem_landauEigenspace_iff (r mass e ħ ϑ B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    u ∈ landauEigenspace r mass e ħ ϑ B n ↔
      ∃ hu : u ∈ (landauHamiltonian r mass e ħ ϑ B).domain,
        landauHamiltonian r mass e ħ ϑ B ⟨u, hu⟩ = (landauEnergyLevel mass e ħ B n : ℂ) • u := by
  simp only [landauEigenspace, Submodule.mem_map, LinearMap.mem_ker, LinearPMap.smulSub_apply,
    Submodule.coe_subtype, sub_eq_zero]
  exact ⟨fun ⟨⟨_, hx⟩, hker, heq⟩ ↦ ⟨heq ▸ hx, heq ▸ hker.symm⟩,
    fun ⟨hu, heq⟩ ↦ ⟨⟨u, hu⟩, heq.symm, rfl⟩⟩

private lemma orthonormal_landauEigenspace_seq {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n : ℕ) :
    Orthonormal ℂ (fun k : ℕ ↦
      (⟨(landauEigenfunction r e ħ ϑ B n k).toLp 2 (volume : Measure Plane2D),
        (mem_landauEigenspace_iff r mass e ħ ϑ B n _).mpr
          ⟨mem_landauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _,
            landauHamiltonian_eigenfunction hmass hħ hdisc he hB n k⟩⟩ :
        landauEigenspace r mass e ħ ϑ B n)) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  simp only [Submodule.coe_inner, ← landauBasis_apply]
  have ho := (orthonormal_iff_ite (𝕜 := ℂ)).mp (landauBasis r e ħ ϑ B).orthonormal (n, k₁) (n, k₂)
  simpa [Prod.mk.injEq] using ho

/-- **Infinite degeneracy of every Landau level**: for every `n : ℕ`, the eigenspace at
`landauEnergyLevel mass e ħ B n` is infinite. -/
theorem landauHamiltonian_eigenspace_infinite {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n : ℕ) : Infinite (landauEigenspace r mass e ħ ϑ B n) :=
  Infinite.of_injective _
    (orthonormal_landauEigenspace_seq hmass hħ hdisc he hB n).linearIndependent.injective

/-- **Infinite dimensionality of every Landau level**: for every `n : ℕ`, the eigenspace at
`landauEnergyLevel mass e ħ B n` is not finite-dimensional over `ℂ`. -/
theorem landauHamiltonian_eigenspace_not_finiteDimensional {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0)
    (n : ℕ) : ¬ FiniteDimensional ℂ (landauEigenspace r mass e ħ ϑ B n) := by
  intro hfin
  let N := Module.finrank ℂ (landauEigenspace r mass e ħ ϑ B n) + 1
  have hle := ((orthonormal_landauEigenspace_seq hmass hħ hdisc he hB n).linearIndependent.comp
    (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- Exact gauge and `ϑ` independence of the spectrum of `landauHamiltonian`. -/
theorem landauHamiltonian_spectrum_eq_independent {r₁ r₂ mass e ħ ϑ₁ ϑ₂ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ)
    (hdisc₁ : 0 ≤ ncDisc r₁ e ħ ϑ₁ B) (hdisc₂ : 0 ≤ ncDisc r₂ e ħ ϑ₂ B)
    (he : e ≠ 0) (hB : B ≠ 0) :
    (landauHamiltonian r₁ mass e ħ ϑ₁ B).spectrum =
      (landauHamiltonian r₂ mass e ħ ϑ₂ B).spectrum := by
  rw [landauHamiltonian_spectrum_eq hmass hħ hdisc₁ he hB,
    landauHamiltonian_spectrum_eq hmass hħ hdisc₂ he hB]

/-- Explicit Schwartz-space intertwiner `(landauSchwartzEquiv r) ⬝ (landauSchwartzEquiv r')⁻¹`
across gauges `r` and `r'`. -/
noncomputable def landauSchwartzIntertwiner (r r' e ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) :=
  (landauSchwartzEquiv r e ħ ϑ B).trans (landauSchwartzEquiv r' e ħ ϑ B).symm

/-- Explicit `L²` unitary intertwiner `(landauUnitaryEquiv r) ⬝ (landauUnitaryEquiv r')⁻¹`
across gauges `r` and `r'` as in `(3.32)–(3.34)`. -/
noncomputable def landauUnitaryIntertwiner (r r' e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (landauUnitaryEquiv r e ħ ϑ B).trans (landauUnitaryEquiv r' e ħ ϑ B).symm

@[simp]
theorem landauUnitaryIntertwiner_toLp (r r' e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    landauUnitaryIntertwiner r r' e ħ ϑ B (ψ.toLp 2) =
      (landauSchwartzIntertwiner r r' e ħ ϑ B ψ).toLp 2 := by
  simp only [landauUnitaryIntertwiner, landauSchwartzIntertwiner, LinearIsometryEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, landauUnitaryEquiv_toLp, landauUnitaryEquiv_symm_toLp]

theorem landauSchwartzIntertwiner_op {r r' mass e ħ ϑ B : ℝ} (hħ : 0 < ħ)
    (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hdisc' : 0 ≤ ncDisc r' e ħ ϑ B)
    (he : e ≠ 0) (hB : B ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    landauSchwartzIntertwiner r r' e ħ ϑ B (landauSchwartzOp r mass e ħ ϑ B ψ) =
      landauSchwartzOp r' mass e ħ ϑ B (landauSchwartzIntertwiner r r' e ħ ϑ B ψ) := by
  apply (landauSchwartzEquiv r' e ħ ϑ B).injective
  simp only [landauSchwartzIntertwiner, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [landauSchwartzEquiv_landauSchwartzOp hħ hdisc he hB,
    landauSchwartzEquiv_landauSchwartzOp hħ hdisc' he hB,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma unitaryConj_trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (U₁ : H₁ ≃ₗᵢ[ℂ] H₂) (U₂ : H₂ ≃ₗᵢ[ℂ] H₃) (T : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj (U₁.trans U₂) T =
      LinearPMap.unitaryConj U₂ (LinearPMap.unitaryConj U₁ T) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y; simp [LinearPMap.mem_unitaryConj_domain_iff]
  · simp [LinearPMap.unitaryConj_apply]

private lemma unitaryConj_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj (LinearIsometryEquiv.refl ℂ H) A = A := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext z; rw [LinearPMap.mem_unitaryConj_domain_iff]; rfl
  · rw [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.coe_refl, id_eq]
    exact congrArg A (Subtype.ext rfl)

/-- **Gauge equivalence of the noncommutative Landau Hamiltonians (`(3.32)–(3.35)`)**:
`landauUnitaryIntertwiner r r' e ħ ϑ B` conjugates `landauHamiltonian r` onto
`landauHamiltonian r'`. -/
theorem landauHamiltonian_unitaryConj_eq (r r' mass e ħ ϑ B : ℝ) :
    LinearPMap.unitaryConj (landauUnitaryIntertwiner r r' e ħ ϑ B)
        (landauHamiltonian r mass e ħ ϑ B) =
      landauHamiltonian r' mass e ħ ϑ B := by
  rw [landauHamiltonian_def, landauHamiltonian_def, landauUnitaryIntertwiner, unitaryConj_trans,
    ← unitaryConj_trans (landauUnitaryEquiv r e ħ ϑ B).symm (landauUnitaryEquiv r e ħ ϑ B),
    LinearIsometryEquiv.symm_trans_self, unitaryConj_refl]

/-- Unitary gauge equivalence `(3.32)–(3.35)` stated directly for the operator closures of
`landauCore`. -/
theorem landauCore_closure_unitaryConj_eq {r r' mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ)
    (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hdisc' : 0 ≤ ncDisc r' e ħ ϑ B)
    (he : e ≠ 0) (hB : B ≠ 0) :
    LinearPMap.unitaryConj (landauUnitaryIntertwiner r r' e ħ ϑ B)
        (landauCore r mass e ħ ϑ B).closure =
      (landauCore r' mass e ħ ϑ B).closure := by
  rw [landauCore_closure_eq_landauHamiltonian hmass hħ hdisc he hB,
    landauCore_closure_eq_landauHamiltonian hmass hħ hdisc' he hB,
    landauHamiltonian_unitaryConj_eq]

private lemma unitaryConj_eigen {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {B : H' →ₗ.[ℂ] H'}
    (hconj : LinearPMap.unitaryConj U A = B) (E : ℂ) (u : A.domain)
    (hu : A u = E • (u : H)) :
    ∃ hu' : U (u : H) ∈ B.domain, B ⟨U (u : H), hu'⟩ = E • U (u : H) := by
  have hu_dom : U (u : H) ∈ (LinearPMap.unitaryConj U A).domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_apply_apply]
    exact u.2
  have hu' : U (u : H) ∈ B.domain := hconj ▸ hu_dom
  refine ⟨hu', ?_⟩
  have hcongr : B ⟨U (u : H), hu'⟩ = LinearPMap.unitaryConj U A ⟨U (u : H), hu_dom⟩ := by
    cases hconj
    rfl
  rw [hcongr, LinearPMap.unitaryConj_apply]
  have heq_dom : (⟨U.symm (U (u : H)), LinearPMap.mem_unitaryConj_domain_iff.mp hu_dom⟩ :
      A.domain) = u :=
    Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  rw [heq_dom, hu, map_smul]

/-- Covariant eigenvector intertwining `(3.33)–(3.35)` for `landauHamiltonian`:
if `Ĥ^r u = E u`, then `U u ∈ (Ĥ^{r'}).domain` and `Ĥ^{r'} (U u) = E (U u)` where
`U = landauUnitaryIntertwiner r r' e ħ ϑ B`. -/
theorem landauHamiltonian_unitaryIntertwiner_eigen (r r' mass e ħ ϑ B : ℝ) (E : ℂ)
    (u : (landauHamiltonian r mass e ħ ϑ B).domain)
    (hu : landauHamiltonian r mass e ħ ϑ B u = E • (u : Lp ℂ 2 (volume : Measure Plane2D))) :
    ∃ hu' : landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)) ∈
        (landauHamiltonian r' mass e ħ ϑ B).domain,
      landauHamiltonian r' mass e ħ ϑ B
          ⟨landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)),
            hu'⟩ =
        E • landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)) :=
  unitaryConj_eigen (landauUnitaryIntertwiner r r' e ħ ϑ B)
    (landauHamiltonian_unitaryConj_eq r r' mass e ħ ϑ B) E u hu

/-- Covariant eigenvector intertwining `(3.33)–(3.35)` for the operator closure
`(landauCore r mass e ħ ϑ B).closure`: if `(Ĥ^r)_* u = E u`, then
`U u ∈ ((Ĥ^{r'})_*).domain` and `(Ĥ^{r'})_* (U u) = E (U u)` where
`U = landauUnitaryIntertwiner r r' e ħ ϑ B`. -/
theorem landauCore_closure_unitaryIntertwiner_eigen {r r' mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ)
    (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hdisc' : 0 ≤ ncDisc r' e ħ ϑ B)
    (he : e ≠ 0) (hB : B ≠ 0) (E : ℂ)
    (u : (landauCore r mass e ħ ϑ B).closure.domain)
    (hu : (landauCore r mass e ħ ϑ B).closure u =
      E • (u : Lp ℂ 2 (volume : Measure Plane2D))) :
    ∃ hu' : landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)) ∈
        (landauCore r' mass e ħ ϑ B).closure.domain,
      (landauCore r' mass e ħ ϑ B).closure
          ⟨landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)),
            hu'⟩ =
        E • landauUnitaryIntertwiner r r' e ħ ϑ B (u : Lp ℂ 2 (volume : Measure Plane2D)) :=
  unitaryConj_eigen (landauUnitaryIntertwiner r r' e ħ ϑ B)
    (landauCore_closure_unitaryConj_eq hmass hħ hdisc hdisc' he hB) E u hu

/-- Naive minimal-coupling Landau energy levels obtained from the gauge-dependent commutator `(1.7)`
by replacing `B` with `B * (1 - e * r * (r - 1) * ϑ * B / ħ)`. -/
noncomputable def naiveLandauEnergyLevel (r mass e ħ ϑ B : ℝ) (n : ℕ) : ℝ :=
  ħ * |e * (B * (1 - e * r * (r - 1) * ϑ * B / ħ))| / mass * ((n : ℝ) + 1 / 2)

theorem naiveLandauEnergyLevel_def (r mass e ħ ϑ B : ℝ) (n : ℕ) :
    naiveLandauEnergyLevel r mass e ħ ϑ B n =
      ħ * |e * (B * (1 - e * r * (r - 1) * ϑ * B / ħ))| / mass * ((n : ℝ) + 1 / 2) := rfl

@[simp]
theorem naiveLandauEnergyLevel_one (mass e ħ ϑ B : ℝ) (n : ℕ) :
    naiveLandauEnergyLevel 1 mass e ħ ϑ B n = landauEnergyLevel mass e ħ B n := by
  simp [naiveLandauEnergyLevel_def, landauEnergyLevel_def]

/-- Gauge dependence of the naive prescription: at `r = 1/2` (symmetric gauge) vs `r = 1` (Landau
gauge), the naive Landau energy levels differ whenever `e ≠ 0`, `ϑ ≠ 0`, `B ≠ 0`, `0 < ħ`,
`0 < mass`, and `1 + e * ϑ * B / (4 * ħ) ≠ -1`. -/
theorem naiveLandauEnergyLevel_half_ne_one {mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0)
    (hne : 1 + e * ϑ * B / (4 * ħ) ≠ -1) (n : ℕ) :
    naiveLandauEnergyLevel (1 / 2) mass e ħ ϑ B n ≠
      naiveLandauEnergyLevel 1 mass e ħ ϑ B n := by
  rw [naiveLandauEnergyLevel_one, naiveLandauEnergyLevel_def, landauEnergyLevel_def]
  have h1 : 1 - e * (1 / 2) * (1 / 2 - 1) * ϑ * B / ħ = 1 + e * ϑ * B / (4 * ħ) := by
    field_simp; ring
  rw [h1, show e * (B * (1 + e * ϑ * B / (4 * ħ))) = (e * B) * (1 + e * ϑ * B / (4 * ħ)) by ring,
    abs_mul]
  intro heq
  have hpos : ħ * |e * B| / mass * ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  have habs : |1 + e * ϑ * B / (4 * ħ)| = 1 := by
    have hmul : (ħ * |e * B| / mass * ((n : ℝ) + 1 / 2)) * |1 + e * ϑ * B / (4 * ħ)| =
        (ħ * |e * B| / mass * ((n : ℝ) + 1 / 2)) * 1 := by
      calc (ħ * |e * B| / mass * ((n : ℝ) + 1 / 2)) * |1 + e * ϑ * B / (4 * ħ)|
          = ħ * (|e * B| * |1 + e * ϑ * B / (4 * ħ)|) / mass * ((n : ℝ) + 1 / 2) := by ring
        _ = ħ * |e * B| / mass * ((n : ℝ) + 1 / 2) * 1 := by rw [heq, mul_one]
    exact mul_left_cancel₀ hpos hmul
  rcases abs_eq zero_le_one |>.mp habs with h_one | h_neg_one
  · have hzero : e * ϑ * B / (4 * ħ) = 0 := by linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero he hϑ) hB) (mul_ne_zero (by norm_num) hħ.ne') hzero
  · exact hne h_neg_one

/-- Intended-domain non-vacuity witness showing the noncommutative Landau Hamiltonian is
self-adjoint on `L²(Plane2D, ℂ)`, essentially self-adjoint on `𝓢(Plane2D, ℂ)`, has exact infinitely
degenerate Landau spectrum `{ 3 * (n + 1/2) | n : ℕ }` at `(mass, e, ħ, ϑ, B) = (1, 1, 1, 1, 3)`,
intertwines gauges `r = 1/2` and `r' = 1`, and separates from the naive prescription. -/
theorem exists_nondegenerate_landauSpectrum_witness :
    ∃ r r' mass e ħ ϑ B : ℝ,
      r = 1 / 2 ∧ r' = 1 ∧ 0 < mass ∧ 0 < ħ ∧ e ≠ 0 ∧ ϑ ≠ 0 ∧ B ≠ 0 ∧
        0 < ncDisc r e ħ ϑ B ∧ 0 ≤ ncDisc r' e ħ ϑ B ∧
        IsSelfAdjoint (landauHamiltonian r mass e ħ ϑ B) ∧
        (landauCore r mass e ħ ϑ B).IsEssentiallySelfAdjoint ∧
        (landauHamiltonian r mass e ħ ϑ B).spectrum =
          Set.range (fun n : ℕ ↦ ((3 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) ∧
        (landauHamiltonian r mass e ħ ϑ B).continuousSpectrum = ∅ ∧
        Infinite (landauEigenspace r mass e ħ ϑ B 0) ∧
        LinearPMap.unitaryConj (landauUnitaryIntertwiner r r' e ħ ϑ B)
            (landauHamiltonian r mass e ħ ϑ B) =
          landauHamiltonian r' mass e ħ ϑ B ∧
        naiveLandauEnergyLevel r mass e ħ ϑ B 0 ≠
          naiveLandauEnergyLevel r' mass e ħ ϑ B 0 := by
  have hdisc1 : 0 < ncDisc (1 / 2 : ℝ) 1 1 1 3 := by rw [ncDisc_half]; norm_num
  have hdisc2 : 0 ≤ ncDisc (1 : ℝ) 1 1 1 3 := by rw [ncDisc_one]; norm_num
  have hspec : (landauHamiltonian (1 / 2) 1 1 1 1 3).spectrum =
      Set.range (fun n : ℕ ↦ ((3 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    rw [landauHamiltonian_spectrum_eq one_pos one_pos hdisc1.le one_ne_zero (by norm_num)]
    congr 1; ext n; simp [landauEnergyLevel_def]
  refine ⟨1 / 2, 1, 1, 1, 1, 1, 3, rfl, rfl, one_pos, one_pos, one_ne_zero, one_ne_zero,
    by norm_num, hdisc1, hdisc2,
    isSelfAdjoint_landauHamiltonian (1 / 2) 1 one_ne_zero one_ne_zero one_ne_zero (by norm_num),
    isEssentiallySelfAdjoint_landauCore one_ne_zero one_pos hdisc1.le one_ne_zero (by norm_num),
    hspec,
    landauHamiltonian_continuousSpectrum_eq one_pos one_pos hdisc1.le one_ne_zero (by norm_num),
    landauHamiltonian_eigenspace_infinite one_ne_zero one_pos hdisc1.le one_ne_zero (by norm_num) 0,
    landauHamiltonian_unitaryConj_eq (1 / 2) 1 1 1 1 1 3,
    naiveLandauEnergyLevel_half_ne_one one_pos one_pos one_ne_zero one_ne_zero (by norm_num)
      (by norm_num) 0⟩

end LandauSpectrum

end Papers.arxiv_2211_07192
