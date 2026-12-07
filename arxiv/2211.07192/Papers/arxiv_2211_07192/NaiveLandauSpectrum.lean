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

public import Papers.arxiv_2211_07192.LandauSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Analysis and Gauge Dependence of the Naive Noncommutative Landau Hamiltonian

This module constructs and analyzes the unbounded naive minimal-coupling Landau Hamiltonian
`Ĥ^r_naive = (1 / (2 m)) ((Π̂^r_{naive,x})² + (Π̂^r_{naive,y})²)` of Chowdhury and Chowdhury
(Section 1, `(1.6)–(1.7)`) on `𝓢(Plane2D, ℂ)` and `Lp ℂ 2 (volume : Measure Plane2D)`.

For `0 < ħ` and `naiveLambda r e ħ ϑ B ≠ 0`, a uniform spatial dilation
`naiveDilationSchwartz` / `naiveDilationL2` conjugates `naiveLandauSchwartzOp` onto the
commutative (`ϑ = 0`) Landau Hamiltonian `landauSchwartzOp` with effective magnetic field
`B * (1 - e r (r - 1) ϑ B / ħ)`. This yields self-adjointness on `L²(Plane2D, ℂ)`, essential
self-adjointness on `naiveLandauCore`, exact spectrum
`{ naiveLandauEnergyLevel r mass e ħ ϑ B n | n : ℕ }`, empty continuous spectrum, infinite
degeneracy of every Landau level, and strict spectral gauge dependence between `r = 1/2` and
`r = 1`.

## Main declarations

* `Papers.arxiv_2211_07192.naiveLambda`, `Papers.arxiv_2211_07192.naiveEffMagField`,
  `Papers.arxiv_2211_07192.neZeroOrOne`: commutator scaling factor, effective magnetic field,
  and nonzero real totalization.
* `Papers.arxiv_2211_07192.naiveLandauSchwartzOp`,
  `Papers.arxiv_2211_07192.naiveKinMomXOp_eq`, `Papers.arxiv_2211_07192.naiveKinMomYOp_eq`,
  `Papers.arxiv_2211_07192.naiveDilationSchwartz`, `Papers.arxiv_2211_07192.naiveDilationL2`,
  `Papers.arxiv_2211_07192.naiveDilationSchwartz_naiveLandauSchwartzOp`: Schwartz-space naive
  Landau Hamiltonian and its unitary dilation reduction to `ϑ = 0`.
* `Papers.arxiv_2211_07192.naiveLandauHamiltonian`,
  `Papers.arxiv_2211_07192.isSelfAdjoint_naiveLandauHamiltonian`,
  `Papers.arxiv_2211_07192.naiveLandauCore`,
  `Papers.arxiv_2211_07192.naiveLandauCore_closure_eq_naiveLandauHamiltonian`,
  `Papers.arxiv_2211_07192.isEssentiallySelfAdjoint_naiveLandauCore`,
  `Papers.arxiv_2211_07192.hasUniqueSelfAdjointExtension_naiveLandauCore`: unbounded
  self-adjoint realization on `L²(Plane2D, ℂ)` and essential self-adjointness on `𝓢(Plane2D, ℂ)`.
* `Papers.arxiv_2211_07192.naiveLandauHamiltonian_spectrum_eq`,
  `Papers.arxiv_2211_07192.naiveLandauHamiltonian_pointSpectrum_eq`,
  `Papers.arxiv_2211_07192.naiveLandauHamiltonian_continuousSpectrum_eq`,
  `Papers.arxiv_2211_07192.naiveLandauEigenspace`,
  `Papers.arxiv_2211_07192.naiveLandauHamiltonian_eigenspace_infinite`,
  `Papers.arxiv_2211_07192.naiveLandauHamiltonian_spectrum_half_ne_one`,
  `Papers.arxiv_2211_07192.naiveLandauCore_closure_spectrum_half_ne_one`,
  `Papers.arxiv_2211_07192.exists_nondegenerate_naiveLandau_witness`: spectral resolution,
  infinite degeneracy, gauge dependence between `r = 1/2` and `r = 1`, and non-vacuity witness.

## Source correspondence

From `main.tex` (lines 152–159), `(1.6)–(1.7)`.

## Formalization Notes

None for the naive minimal-coupling operator spectrum and gauge-dependence results formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv SchwartzMap

section DilationReduction

/-- Dimensionless commutator scaling factor `1 - e r (r - 1) ϑ B / ħ` for the naive minimal
coupling prescription. -/
noncomputable def naiveLambda (r e ħ ϑ B : ℝ) : ℝ :=
  1 - e * r * (r - 1) * ϑ * B / ħ

theorem naiveLambda_def (r e ħ ϑ B : ℝ) :
    naiveLambda r e ħ ϑ B = 1 - e * r * (r - 1) * ϑ * B / ħ := rfl

@[simp]
theorem naiveLambda_one (e ħ ϑ B : ℝ) : naiveLambda 1 e ħ ϑ B = 1 := by
  rw [naiveLambda_def]; ring

theorem naiveLambda_half (e ħ ϑ B : ℝ) :
    naiveLambda (1 / 2) e ħ ϑ B = 1 + e * ϑ * B / (4 * ħ) := by
  rw [naiveLambda_def]; ring

/-- Effective magnetic field `B * (1 - e r (r - 1) ϑ B / ħ)` induced by the naive minimal
coupling prescription. -/
noncomputable def naiveEffMagField (r e ħ ϑ B : ℝ) : ℝ :=
  B * naiveLambda r e ħ ϑ B

theorem naiveEffMagField_def (r e ħ ϑ B : ℝ) :
    naiveEffMagField r e ħ ϑ B = B * naiveLambda r e ħ ϑ B := rfl

private lemma landauEnergyLevel_naiveEffMagField (r mass e ħ ϑ B : ℝ) (n : ℕ) :
    landauEnergyLevel mass e ħ (naiveEffMagField r e ħ ϑ B) n =
      naiveLandauEnergyLevel r mass e ħ ϑ B n := rfl

/-- Nonzero real totalization `if x ≠ 0 then x else 1`, preserving both positive and negative
nonzero values. -/
noncomputable def neZeroOrOne (x : ℝ) : ℝ :=
  if x ≠ 0 then x else 1

theorem neZeroOrOne_def (x : ℝ) :
    neZeroOrOne x = if x ≠ 0 then x else 1 := rfl

theorem neZeroOrOne_ne_zero (x : ℝ) : neZeroOrOne x ≠ 0 := by
  rw [neZeroOrOne_def]; split_ifs with h <;> [exact h; exact one_ne_zero]

theorem neZeroOrOne_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : neZeroOrOne x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Naive minimal-coupling Landau Hamiltonian on planar Schwartz space `𝓢(Plane2D, ℂ)`:
`Ĥ^r_naive = (1 / (2 m)) ((Π̂^r_{naive,x})² + (Π̂^r_{naive,y})²)`. -/
noncomputable def naiveLandauSchwartzOp (r mass e ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ((1 / (2 * mass) : ℝ) : ℂ) •
    ((naiveKinMomXOp r e ħ ϑ B).comp (naiveKinMomXOp r e ħ ϑ B) +
      (naiveKinMomYOp r e ħ ϑ B).comp (naiveKinMomYOp r e ħ ϑ B))

theorem naiveLandauSchwartzOp_def (r mass e ħ ϑ B : ℝ) :
    naiveLandauSchwartzOp r mass e ħ ϑ B =
      ((1 / (2 * mass) : ℝ) : ℂ) •
        ((naiveKinMomXOp r e ħ ϑ B).comp (naiveKinMomXOp r e ħ ϑ B) +
          (naiveKinMomYOp r e ħ ϑ B).comp (naiveKinMomYOp r e ħ ϑ B)) := rfl

@[simp]
theorem naiveLandauSchwartzOp_apply (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    naiveLandauSchwartzOp r mass e ħ ϑ B ψ p =
      ((1 / (2 * mass) : ℝ) : ℂ) *
        (naiveKinMomXOp r e ħ ϑ B (naiveKinMomXOp r e ħ ϑ B ψ) p +
          naiveKinMomYOp r e ħ ϑ B (naiveKinMomYOp r e ħ ϑ B ψ) p) := by
  simp only [naiveLandauSchwartzOp_def, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]

/-- Coordinate expansion of `naiveKinMomXOp` in terms of `momXOp` and `posYOp` whenever `ħ ≠ 0`. -/
theorem naiveKinMomXOp_eq {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    naiveKinMomXOp r e ħ ϑ B =
      (naiveLambda r e ħ ϑ B : ℂ) • momXOp ħ + (((1 - r) * e * B : ℝ) : ℂ) • posYOp := by
  rw [naiveKinMomXOp_def, naiveGaugeOpX_def, ncPosYOp_def, smul_smul, smul_add, smul_smul,
    naiveLambda_def]
  have h1r : 1 - e * ((r - 1) * B) * (r * ϑ / ħ) = 1 - e * r * (r - 1) * ϑ * B / ħ := by
    field_simp
  have h1 : (1 : ℂ) - (e : ℂ) * (((r - 1) * B : ℝ) : ℂ) * ((r * ϑ / ħ : ℝ) : ℂ) =
      ((1 - e * r * (r - 1) * ϑ * B / ħ : ℝ) : ℂ) := by
    exact_mod_cast h1r
  have h2 : -((e : ℂ) * (((r - 1) * B : ℝ) : ℂ)) = (((1 - r) * e * B : ℝ) : ℂ) := by
    push_cast; ring
  rw [← h1, ← h2]
  module

/-- Coordinate expansion of `naiveKinMomYOp` in terms of `momYOp` and `posXOp` whenever `ħ ≠ 0`. -/
theorem naiveKinMomYOp_eq {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    naiveKinMomYOp r e ħ ϑ B =
      (naiveLambda r e ħ ϑ B : ℂ) • momYOp ħ - ((r * e * B : ℝ) : ℂ) • posXOp := by
  rw [naiveKinMomYOp_def, naiveGaugeOpY_def, ncPosXOp_def, smul_smul, smul_add, smul_smul,
    naiveLambda_def]
  have h1r : 1 - e * (r * B) * ((r - 1) * ϑ / ħ) = 1 - e * r * (r - 1) * ϑ * B / ħ := by
    field_simp
  have h1 : (1 : ℂ) - (e : ℂ) * ((r * B : ℝ) : ℂ) * (((r - 1) * ϑ / ħ : ℝ) : ℂ) =
      ((1 - e * r * (r - 1) * ϑ * B / ħ : ℝ) : ℂ) := by
    exact_mod_cast h1r
  have h2 : (e : ℂ) * ((r * B : ℝ) : ℂ) = ((r * e * B : ℝ) : ℂ) := by
    push_cast; ring
  rw [← h1, ← h2]
  module

/-- Spatial dilation on `𝓢(Plane2D, ℂ)` by `neZeroOrOne (naiveLambda r e ħ ϑ B)`. -/
noncomputable def naiveDilationSchwartz (r e ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) :=
  linearRescaleSchwartz (dilationEquiv (neZeroOrOne_ne_zero (naiveLambda r e ħ ϑ B)))

theorem naiveDilationSchwartz_def (r e ħ ϑ B : ℝ) :
    naiveDilationSchwartz r e ħ ϑ B =
      linearRescaleSchwartz (dilationEquiv (neZeroOrOne_ne_zero (naiveLambda r e ħ ϑ B))) := rfl

/-- Unitary spatial dilation on `Lp ℂ 2 (volume : Measure Plane2D)` by
`neZeroOrOne (naiveLambda r e ħ ϑ B)`. -/
noncomputable def naiveDilationL2 (r e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  linearRescaleL2 (dilationEquiv (neZeroOrOne_ne_zero (naiveLambda r e ħ ϑ B)))

theorem naiveDilationL2_def (r e ħ ϑ B : ℝ) :
    naiveDilationL2 r e ħ ϑ B =
      linearRescaleL2 (dilationEquiv (neZeroOrOne_ne_zero (naiveLambda r e ħ ϑ B))) := rfl

@[simp]
theorem naiveDilationL2_toLp (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    naiveDilationL2 r e ħ ϑ B (ψ.toLp 2) = (naiveDilationSchwartz r e ħ ϑ B ψ).toLp 2 :=
  linearRescaleL2_toLp _ ψ

@[simp]
theorem naiveDilationL2_symm_toLp (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (naiveDilationL2 r e ħ ϑ B).symm (ψ.toLp 2) =
      ((naiveDilationSchwartz r e ħ ϑ B).symm ψ).toLp 2 :=
  linearRescaleL2_symm_toLp _ ψ

private lemma kinMomXOp_theta_zero {r e ħ B : ℝ} (hħ : 0 < ħ) :
    kinMomXOp r e ħ 0 B = momXOp ħ + (((1 - r) * e * B : ℝ) : ℂ) • posYOp := by
  have hden : ncDenom r e ħ 0 B = 2 * ħ := by
    rw [ncDenom_def, ncDisc_theta_zero, Real.sqrt_sq hħ.le]; ring
  have hmx : ncMomCoeffX r e ħ 0 B = (1 - r) * e * B := by
    rw [ncMomCoeffX_def, hden]; field_simp [hħ.ne']
  have hlam : lambdaBar r e ħ 0 B = 1 := by simp [lambdaBar_def]
  rw [kinMomXOp_eq hħ.ne', hmx, hlam, Complex.ofReal_one, one_smul, add_comm]

private lemma kinMomYOp_theta_zero {r e ħ B : ℝ} (hħ : 0 < ħ) :
    kinMomYOp r e ħ 0 B = momYOp ħ - ((r * e * B : ℝ) : ℂ) • posXOp := by
  have hden : ncDenom r e ħ 0 B = 2 * ħ := by
    rw [ncDenom_def, ncDisc_theta_zero, Real.sqrt_sq hħ.le]; ring
  have hmy : ncMomCoeffY r e ħ 0 B = -(r * e * B) := by
    rw [ncMomCoeffY_def, hden]; field_simp [hħ.ne']
  have hlam : lambdaBar r e ħ 0 B = 1 := by simp [lambdaBar_def]
  rw [kinMomYOp_eq hħ.ne', hmy, hlam, Complex.ofReal_one, one_smul, Complex.ofReal_neg,
    neg_smul, add_comm, sub_eq_add_neg]

private lemma naiveDilationSchwartz_naiveKinMomXOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    naiveDilationSchwartz r e ħ ϑ B (naiveKinMomXOp r e ħ ϑ B ψ) =
      kinMomXOp r e ħ 0 (naiveEffMagField r e ħ ϑ B) (naiveDilationSchwartz r e ħ ϑ B ψ) := by
  set μ := neZeroOrOne (naiveLambda r e ħ ϑ B)
  have hμ : μ ≠ 0 := neZeroOrOne_ne_zero _
  have hμ_eq : μ = naiveLambda r e ħ ϑ B := neZeroOrOne_eq_of_ne_zero hΛ
  rw [naiveDilationSchwartz_def, naiveKinMomXOp_eq hħ.ne', kinMomXOp_theta_zero hħ,
    add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, dilationEquiv_posYOp,
    momXOp_def, smul_apply, map_smul, dilationEquiv_partialXOp, smul_smul, smul_smul,
    add_apply, smul_apply, smul_apply, smul_smul, ← Complex.ofReal_mul, naiveEffMagField_def,
    ← hμ_eq]
  congr 1
  · congr 1
    rw [neZeroOrOne_eq_of_ne_zero hμ]
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    push_cast; field_simp
  · congr 1
    rw [neZeroOrOne_eq_of_ne_zero hμ]
    congr 1; ring

private lemma naiveDilationSchwartz_naiveKinMomYOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    naiveDilationSchwartz r e ħ ϑ B (naiveKinMomYOp r e ħ ϑ B ψ) =
      kinMomYOp r e ħ 0 (naiveEffMagField r e ħ ϑ B) (naiveDilationSchwartz r e ħ ϑ B ψ) := by
  set μ := neZeroOrOne (naiveLambda r e ħ ϑ B)
  have hμ : μ ≠ 0 := neZeroOrOne_ne_zero _
  have hμ_eq : μ = naiveLambda r e ħ ϑ B := neZeroOrOne_eq_of_ne_zero hΛ
  rw [naiveDilationSchwartz_def, naiveKinMomYOp_eq hħ.ne', kinMomYOp_theta_zero hħ,
    sub_apply, smul_apply, smul_apply, map_sub, map_smul, map_smul, dilationEquiv_posXOp,
    momYOp_def, smul_apply, map_smul, dilationEquiv_partialYOp, smul_smul, smul_smul,
    sub_apply, smul_apply, smul_apply, smul_smul, ← Complex.ofReal_mul, naiveEffMagField_def,
    ← hμ_eq]
  congr 1
  · congr 1
    rw [neZeroOrOne_eq_of_ne_zero hμ]
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    push_cast; field_simp
  · congr 1
    rw [neZeroOrOne_eq_of_ne_zero hμ]
    congr 1; ring

/-- **Schwartz-space unitary dilation reduction**: `naiveDilationSchwartz` conjugates
`naiveLandauSchwartzOp` onto the commutative (`ϑ = 0`) Landau Hamiltonian `landauSchwartzOp` with
effective magnetic field `naiveEffMagField r e ħ ϑ B`. -/
theorem naiveDilationSchwartz_naiveLandauSchwartzOp {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    naiveDilationSchwartz r e ħ ϑ B (naiveLandauSchwartzOp r mass e ħ ϑ B ψ) =
      landauSchwartzOp r mass e ħ 0 (naiveEffMagField r e ħ ϑ B)
        (naiveDilationSchwartz r e ħ ϑ B ψ) := by
  rw [naiveLandauSchwartzOp_def, landauSchwartzOp_def, smul_apply, smul_apply,
    add_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul, map_add,
    naiveDilationSchwartz_naiveKinMomXOp hħ hΛ, naiveDilationSchwartz_naiveKinMomXOp hħ hΛ,
    naiveDilationSchwartz_naiveKinMomYOp hħ hΛ, naiveDilationSchwartz_naiveKinMomYOp hħ hΛ]

end DilationReduction

section UnboundedRealization

/-- Self-adjoint realization of the naive minimal-coupling Landau Hamiltonian on
`Lp ℂ 2 (volume : Measure Plane2D)`, obtained by unitary dilation conjugation of the `ϑ = 0`
Landau Hamiltonian with effective magnetic field `naiveEffMagField r e ħ ϑ B`. -/
noncomputable def naiveLandauHamiltonian (r mass e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  LinearPMap.unitaryConj (naiveDilationL2 r e ħ ϑ B).symm
    (landauHamiltonian r mass e ħ 0 (naiveEffMagField r e ħ ϑ B))

theorem naiveLandauHamiltonian_def (r mass e ħ ϑ B : ℝ) :
    naiveLandauHamiltonian r mass e ħ ϑ B =
      LinearPMap.unitaryConj (naiveDilationL2 r e ħ ϑ B).symm
        (landauHamiltonian r mass e ħ 0 (naiveEffMagField r e ħ ϑ B)) := rfl

/-- `naiveLandauHamiltonian r mass e ħ ϑ B` is self-adjoint whenever `mass ≠ 0`, `ħ ≠ 0`, `e ≠ 0`,
`B ≠ 0`, and `naiveLambda r e ħ ϑ B ≠ 0`. -/
theorem isSelfAdjoint_naiveLandauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    IsSelfAdjoint (naiveLandauHamiltonian r mass e ħ ϑ B) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (isSelfAdjoint_landauHamiltonian r 0 hmass hħ he (mul_ne_zero hB hΛ))

/-- Every planar Schwartz function lies in `(naiveLandauHamiltonian r mass e ħ ϑ B).domain`. -/
theorem mem_naiveLandauHamiltonian_domain_of_schwartz (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    ψ.toLp 2 (volume : Measure Plane2D) ∈ (naiveLandauHamiltonian r mass e ħ ϑ B).domain := by
  rw [naiveLandauHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, naiveDilationL2_toLp]
  exact mem_landauHamiltonian_domain_of_schwartz r mass e ħ 0 (naiveEffMagField r e ħ ϑ B) _

/-- On every Schwartz function `ψ : 𝓢(Plane2D, ℂ)`, `naiveLandauHamiltonian` agrees with
`naiveLandauSchwartzOp`. -/
theorem naiveLandauHamiltonian_apply_schwartz {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0) (hΛ : naiveLambda r e ħ ϑ B ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) :
    naiveLandauHamiltonian r mass e ħ ϑ B
        ⟨ψ.toLp 2 (volume : Measure Plane2D),
          mem_naiveLandauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ =
      (naiveLandauSchwartzOp r mass e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D) := by
  have hBeff : naiveEffMagField r e ħ ϑ B ≠ 0 := mul_ne_zero hB hΛ
  have happ : naiveLandauHamiltonian r mass e ħ ϑ B
        ⟨ψ.toLp 2 (volume : Measure Plane2D),
          mem_naiveLandauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ =
      (naiveDilationL2 r e ħ ϑ B).symm
        (landauHamiltonian r mass e ħ 0 (naiveEffMagField r e ħ ϑ B)
          ⟨(naiveDilationSchwartz r e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D),
            mem_landauHamiltonian_domain_of_schwartz r mass e ħ 0
              (naiveEffMagField r e ħ ϑ B) _⟩) := by
    change LinearPMap.unitaryConj (naiveDilationL2 r e ħ ϑ B).symm
        (landauHamiltonian r mass e ħ 0 (naiveEffMagField r e ħ ϑ B))
        ⟨ψ.toLp 2 (volume : Measure Plane2D), _⟩ = _
    rw [LinearPMap.unitaryConj_apply]; congr 1
    refine Subtype.ext (by simp only [LinearIsometryEquiv.symm_symm, naiveDilationL2_toLp])
  rw [happ,
    landauHamiltonian_apply_schwartz hħ (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he hBeff,
    ← naiveDilationSchwartz_naiveLandauSchwartzOp hħ hΛ ψ, naiveDilationL2_symm_toLp,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Minimal Schwartz-domain realization of `naiveLandauSchwartzOp` on `L²(Plane2D, ℂ)`. -/
noncomputable def naiveLandauCore (r mass e ħ ϑ B : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure Plane2D) where
  domain := schwartzSubmodule
  toFun :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap.comp
      ((naiveLandauSchwartzOp r mass e ħ ϑ B).toLinearMap.comp
        (LinearEquiv.ofInjective
          (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
          (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm.toLinearMap)

@[simp]
theorem naiveLandauCore_domain (r mass e ħ ϑ B : ℝ) :
    (naiveLandauCore r mass e ħ ϑ B).domain = schwartzSubmodule := rfl

theorem naiveLandauCore_apply_schwartz (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    naiveLandauCore r mass e ħ ϑ B ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩ =
      (naiveLandauSchwartzOp r mass e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D) := by
  change (naiveLandauSchwartzOp r mass e ħ ϑ B
      ((LinearEquiv.ofInjective
          (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
          (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm
        ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩)).toLp 2 (volume : Measure Plane2D) = _
  exact congrArg
    (fun f ↦ (naiveLandauSchwartzOp r mass e ħ ϑ B f).toLp 2 (volume : Measure Plane2D))
    ((LinearEquiv.ofInjective
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
      (SchwartzMap.injective_toLp 2 (volume : Measure Plane2D))).symm_apply_apply ψ)

/-- `naiveLandauCore` is contained in `naiveLandauHamiltonian`. -/
theorem naiveLandauCore_le_naiveLandauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0) (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    naiveLandauCore r mass e ħ ϑ B ≤ naiveLandauHamiltonian r mass e ħ ϑ B := by
  refine ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨ψ, rfl⟩ := (mem_schwartzSubmodule_iff u).mp hu
    exact mem_naiveLandauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ
  · obtain ⟨ψ, hψ⟩ := (mem_schwartzSubmodule_iff (u : Lp ℂ 2 (volume : Measure Plane2D))).mp u.2
    have hu_eq : u = ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩ := Subtype.ext hψ.symm
    have hv_eq : v = ⟨ψ.toLp 2 (volume : Measure Plane2D),
        mem_naiveLandauHamiltonian_domain_of_schwartz r mass e ħ ϑ B ψ⟩ :=
      Subtype.ext (huv.symm.trans hψ.symm)
    rw [hu_eq, hv_eq, naiveLandauCore_apply_schwartz,
      naiveLandauHamiltonian_apply_schwartz hħ he hB hΛ]

private lemma naiveLandauCore_eq_unitaryConj {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    naiveLandauCore r mass e ħ ϑ B =
      LinearPMap.unitaryConj (naiveDilationL2 r e ħ ϑ B).symm
        (landauCore r mass e ħ 0 (naiveEffMagField r e ħ ϑ B)) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext u
    rw [naiveLandauCore_domain, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm, landauCore_domain, mem_schwartzSubmodule_iff,
      mem_schwartzSubmodule_iff]
    exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨naiveDilationSchwartz r e ħ ϑ B ψ, by rw [← naiveDilationL2_toLp, hψ]⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨(naiveDilationSchwartz r e ħ ϑ B).symm φ,
        by rw [← naiveDilationL2_symm_toLp, hφ, LinearIsometryEquiv.symm_apply_apply]⟩⟩
  · obtain ⟨ψ, rfl⟩ := (mem_schwartzSubmodule_iff x).mp hx₁
    have hdom1 : (⟨ψ.toLp 2 (volume : Measure Plane2D), hx₁⟩ :
        (naiveLandauCore r mass e ħ ϑ B).domain) =
        ⟨ψ.toLp 2 (volume : Measure Plane2D), ⟨ψ, rfl⟩⟩ := Subtype.ext rfl
    have hdom2 : (⟨(naiveDilationL2 r e ħ ϑ B).symm.symm (ψ.toLp 2 (volume : Measure Plane2D)),
        (LinearPMap.mem_unitaryConj_domain_iff
          (U := (naiveDilationL2 r e ħ ϑ B).symm)
          (A := landauCore r mass e ħ 0 (naiveEffMagField r e ħ ϑ B))).mp hx₂⟩ :
        (landauCore r mass e ħ 0 (naiveEffMagField r e ħ ϑ B)).domain) =
        ⟨(naiveDilationSchwartz r e ħ ϑ B ψ).toLp 2 (volume : Measure Plane2D),
          ⟨naiveDilationSchwartz r e ħ ϑ B ψ, rfl⟩⟩ :=
      Subtype.ext (by simp only [LinearIsometryEquiv.symm_symm, naiveDilationL2_toLp])
    rw [hdom1, naiveLandauCore_apply_schwartz, LinearPMap.unitaryConj_apply, hdom2,
      landauCore_apply_schwartz, ← naiveDilationSchwartz_naiveLandauSchwartzOp hħ hΛ ψ,
      naiveDilationL2_symm_toLp, ContinuousLinearEquiv.symm_apply_apply]

/-- The operator closure of `naiveLandauCore` equals `naiveLandauHamiltonian`. -/
theorem naiveLandauCore_closure_eq_naiveLandauHamiltonian {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauCore r mass e ħ ϑ B).closure = naiveLandauHamiltonian r mass e ħ ϑ B := by
  have hBeff : naiveEffMagField r e ħ ϑ B ≠ 0 := mul_ne_zero hB hΛ
  rw [naiveLandauCore_eq_unitaryConj hħ hΛ, LinearPMap.closure_unitaryConj,
    landauCore_closure_eq_landauHamiltonian hmass hħ
      (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he hBeff,
    naiveLandauHamiltonian_def]

/-- **Essential self-adjointness of the naive minimal-coupling Landau Hamiltonian on
`𝓢(Plane2D, ℂ)`.** -/
theorem isEssentiallySelfAdjoint_naiveLandauCore {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauCore r mass e ħ ϑ B).IsEssentiallySelfAdjoint := by
  rw [naiveLandauCore_eq_unitaryConj hħ hΛ, LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff]
  exact isEssentiallySelfAdjoint_landauCore hmass hħ
    (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he (mul_ne_zero hB hΛ)

/-- `naiveLandauHamiltonian` is the unique self-adjoint extension of `naiveLandauCore`. -/
theorem hasUniqueSelfAdjointExtension_naiveLandauCore {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauCore r mass e ħ ϑ B).HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_naiveLandauCore hmass hħ he hB hΛ).hasUniqueSelfAdjointExtension

end UnboundedRealization

section SpectrumAndGaugeDependence

private lemma isResolventAt_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hR : LinearPMap.IsResolventAt A z R) :
    LinearPMap.IsResolventAt (LinearPMap.unitaryConj U A) z
      (U.toLinearIsometry.toContinuousLinearMap.comp
        (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)) where
  mem_domain y := by
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    simpa using hR.mem_domain (U.symm y)
  smul_sub_apply y := by
    set S : H' →L[ℂ] H' := U.toLinearIsometry.toContinuousLinearMap.comp
      (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    have hSy : S y = U (R (U.symm y)) := rfl
    have hmem_y : U.symm (S y) ∈ A.domain := by
      rw [hSy, U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
    have hsub :
        (⟨U.symm (S y), hmem_y⟩ : A.domain) = ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩ :=
      Subtype.ext (show U.symm (S y) = R (U.symm y) by rw [hSy, U.symm_apply_apply])
    rw [LinearPMap.unitaryConj_apply, hsub, hSy, ← U.map_smul, ← U.map_sub, hR.smul_sub_apply,
      U.apply_symm_apply]
  apply_smul_sub x := by
    set u : A.domain := ⟨U.symm (x : H'),
      (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A)).mp x.2⟩
    change U (R (U.symm (z • (x : H') - LinearPMap.unitaryConj U A x))) = (x : H')
    rw [LinearPMap.unitaryConj_apply, U.symm.map_sub, U.symm.map_smul, U.symm_apply_apply]
    change U (R (z • (u : H) - A u)) = (x : H')
    rw [hR.apply_smul_sub u, U.apply_symm_apply]

private lemma unitaryConj_spectrum {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).spectrum = A.spectrum := by
  ext z; simp only [LinearPMap.mem_spectrum_iff, LinearPMap.mem_resolventSet_iff]
  refine not_congr ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨_, isResolventAt_unitaryConj U hR⟩⟩
  have hsymm := isResolventAt_unitaryConj U.symm hR
  rw [LinearPMap.unitaryConj_symm_unitaryConj] at hsymm
  exact ⟨_, hsymm⟩

private lemma unitaryConj_pointSpectrum {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).pointSpectrum = A.pointSpectrum := by
  ext z; simp only [LinearPMap.mem_pointSpectrum_iff]
  refine ⟨fun ⟨x, hx0, hAx⟩ ↦ ?_, fun ⟨x, hx0, hAx⟩ ↦ ?_⟩
  · refine ⟨⟨U.symm (x : H'),
        (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A)).mp x.2⟩,
      fun h ↦ hx0 (U.symm.injective (by simpa using h)), ?_⟩
    have heq := congrArg U.symm hAx
    rwa [LinearPMap.unitaryConj_apply, U.symm_apply_apply, U.symm.map_smul] at heq
  · refine ⟨⟨U (x : H), LinearPMap.map_mem_unitaryConj_domain U A x⟩,
      fun h ↦ hx0 (U.injective (by simpa using h)), ?_⟩
    rw [LinearPMap.unitaryConj_apply_map, hAx, U.map_smul]

/-- **Exact spectrum of the naive minimal-coupling Landau Hamiltonian**:
`σ(Ĥ^r_naive) = { naiveLandauEnergyLevel r mass e ħ ϑ B n | n : ℕ }`. -/
theorem naiveLandauHamiltonian_spectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauHamiltonian r mass e ħ ϑ B).spectrum =
      Set.range (fun n : ℕ ↦ (naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ)) := by
  have hBeff : naiveEffMagField r e ħ ϑ B ≠ 0 := mul_ne_zero hB hΛ
  rw [naiveLandauHamiltonian_def, unitaryConj_spectrum,
    landauHamiltonian_spectrum_eq hmass hħ
      (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he hBeff]
  rfl

/-- The point spectrum of `naiveLandauHamiltonian` coincides with the full spectrum. -/
theorem naiveLandauHamiltonian_pointSpectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauHamiltonian r mass e ħ ϑ B).pointSpectrum =
      Set.range (fun n : ℕ ↦ (naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ)) := by
  have hBeff : naiveEffMagField r e ħ ϑ B ≠ 0 := mul_ne_zero hB hΛ
  rw [naiveLandauHamiltonian_def, unitaryConj_pointSpectrum,
    landauHamiltonian_pointSpectrum_eq hmass hħ
      (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he hBeff]
  rfl

/-- The continuous spectrum of `naiveLandauHamiltonian` is empty. -/
theorem naiveLandauHamiltonian_continuousSpectrum_eq {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) :
    (naiveLandauHamiltonian r mass e ħ ϑ B).continuousSpectrum = ∅ := by
  have hHsa := isSelfAdjoint_naiveLandauHamiltonian hmass.ne' hħ.ne' he hB hΛ
  ext z
  rw [hHsa.mem_continuousSpectrum_iff,
    naiveLandauHamiltonian_spectrum_eq hmass hħ he hB hΛ,
    naiveLandauHamiltonian_pointSpectrum_eq hmass hħ he hB hΛ]
  simp

/-- Eigenspace of `naiveLandauHamiltonian r mass e ħ ϑ B` at the `n`-th naive Landau level. -/
noncomputable def naiveLandauEigenspace (r mass e ħ ϑ B : ℝ) (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  (LinearMap.ker ((naiveLandauHamiltonian r mass e ħ ϑ B).smulSub
    (naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ))).map
    (naiveLandauHamiltonian r mass e ħ ϑ B).domain.subtype

theorem mem_naiveLandauEigenspace_iff (r mass e ħ ϑ B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    u ∈ naiveLandauEigenspace r mass e ħ ϑ B n ↔
      ∃ hu : u ∈ (naiveLandauHamiltonian r mass e ħ ϑ B).domain,
        naiveLandauHamiltonian r mass e ħ ϑ B ⟨u, hu⟩ =
          (naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ) • u := by
  simp only [naiveLandauEigenspace, Submodule.mem_map, LinearMap.mem_ker,
    LinearPMap.smulSub_apply, Submodule.coe_subtype, sub_eq_zero]
  exact ⟨fun ⟨⟨_, hx⟩, hker, heq⟩ ↦ ⟨heq ▸ hx, heq ▸ hker.symm⟩,
    fun ⟨hu, heq⟩ ↦ ⟨⟨u, hu⟩, heq.symm, rfl⟩⟩

private lemma orthonormal_naiveLandauEigenspace_seq {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (n : ℕ) :
    Orthonormal ℂ (fun k : ℕ ↦
      (⟨((naiveDilationSchwartz r e ħ ϑ B).symm
          (landauEigenfunction r e ħ 0 (naiveEffMagField r e ħ ϑ B) n k)).toLp 2
          (volume : Measure Plane2D),
        (mem_naiveLandauEigenspace_iff r mass e ħ ϑ B n _).mpr
          ⟨mem_naiveLandauHamiltonian_domain_of_schwartz r mass e ħ ϑ B _, by
            have hBeff : naiveEffMagField r e ħ ϑ B ≠ 0 := mul_ne_zero hB hΛ
            rw [naiveLandauHamiltonian_apply_schwartz hħ he hB hΛ]
            apply (naiveDilationL2 r e ħ ϑ B).injective
            rw [naiveDilationL2_toLp,
              naiveDilationSchwartz_naiveLandauSchwartzOp hħ hΛ,
              ContinuousLinearEquiv.apply_symm_apply,
              landauSchwartzOp_eigenfunction hmass hħ
                (by rw [ncDisc_theta_zero]; exact sq_nonneg ħ) he hBeff,
              landauEnergyLevel_naiveEffMagField,
              show ((naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ) •
                  landauEigenfunction r e ħ 0 (naiveEffMagField r e ħ ϑ B) n k).toLp 2
                  (volume : Measure Plane2D) =
                (naiveLandauEnergyLevel r mass e ħ ϑ B n : ℂ) •
                  (landauEigenfunction r e ħ 0 (naiveEffMagField r e ħ ϑ B) n k).toLp 2
                  (volume : Measure Plane2D) from rfl,
              map_smul, naiveDilationL2_toLp, ContinuousLinearEquiv.apply_symm_apply]⟩⟩ :
        naiveLandauEigenspace r mass e ħ ϑ B n)) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  simp only [Submodule.coe_inner, ← naiveDilationL2_symm_toLp,
    LinearIsometryEquiv.inner_map_map, ← landauBasis_apply]
  have ho := (orthonormal_iff_ite (𝕜 := ℂ)).mp
    (landauBasis r e ħ 0 (naiveEffMagField r e ħ ϑ B)).orthonormal (n, k₁) (n, k₂)
  simpa [Prod.mk.injEq] using ho

/-- **Infinite degeneracy of every naive Landau level**: for every `n : ℕ`, the eigenspace at
`naiveLandauEnergyLevel r mass e ħ ϑ B n` is infinite. -/
theorem naiveLandauHamiltonian_eigenspace_infinite {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (n : ℕ) :
    Infinite (naiveLandauEigenspace r mass e ħ ϑ B n) :=
  Infinite.of_injective _
    (orthonormal_naiveLandauEigenspace_seq hmass hħ he hB hΛ n).linearIndependent.injective

/-- **Infinite dimensionality of every naive Landau level**: for every `n : ℕ`, the eigenspace at
`naiveLandauEnergyLevel r mass e ħ ϑ B n` is not finite-dimensional over `ℂ`. -/
theorem naiveLandauHamiltonian_eigenspace_not_finiteDimensional {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (he : e ≠ 0) (hB : B ≠ 0)
    (hΛ : naiveLambda r e ħ ϑ B ≠ 0) (n : ℕ) :
    ¬ FiniteDimensional ℂ (naiveLandauEigenspace r mass e ħ ϑ B n) := by
  intro hfin
  let N := Module.finrank ℂ (naiveLandauEigenspace r mass e ħ ϑ B n) + 1
  have hle := ((orthonormal_naiveLandauEigenspace_seq hmass hħ he hB hΛ n).linearIndependent.comp
    (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

private lemma range_halfInt_eq_iff {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : Set.range (fun n : ℕ ↦ ((a₁ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) =
      Set.range (fun n : ℕ ↦ ((a₂ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) :
    a₁ = a₂ := by
  obtain ⟨n, hn⟩ := (heq ▸ ⟨0, rfl⟩ : ((a₁ * (((0 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) ∈
    Set.range (fun n : ℕ ↦ ((a₂ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)))
  obtain ⟨m, hm⟩ := (heq.symm ▸ ⟨0, rfl⟩ : ((a₂ * (((0 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) ∈
    Set.range (fun n : ℕ ↦ ((a₁ * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)))
  have hn' := Complex.ofReal_injective hn
  have hm' := Complex.ofReal_injective hm
  have hle₁ : a₂ ≤ a₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle₂ : a₁ ≤ a₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact le_antisymm hle₂ hle₁

/-- **Operator-level spectral gauge dependence of the naive prescription**: the spectra of
`naiveLandauHamiltonian` at `r = 1/2` (symmetric gauge) and `r = 1` (Landau gauge) differ
whenever `0 < mass`, `0 < ħ`, `e ≠ 0`, `ϑ ≠ 0`, `B ≠ 0`, `1 + e * ϑ * B / (4 * ħ) ≠ 0`, and
`1 + e * ϑ * B / (4 * ħ) ≠ -1`. -/
theorem naiveLandauHamiltonian_spectrum_half_ne_one {mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0)
    (hΛ0 : 1 + e * ϑ * B / (4 * ħ) ≠ 0) (hΛneg : 1 + e * ϑ * B / (4 * ħ) ≠ -1) :
    (naiveLandauHamiltonian (1 / 2) mass e ħ ϑ B).spectrum ≠
      (naiveLandauHamiltonian 1 mass e ħ ϑ B).spectrum := by
  have hΛ_half : naiveLambda (1 / 2) e ħ ϑ B ≠ 0 := by rwa [naiveLambda_half]
  rw [naiveLandauHamiltonian_spectrum_eq hmass hħ he hB hΛ_half,
    naiveLandauHamiltonian_spectrum_eq hmass hħ he hB (by simp)]
  intro heq
  have ha₁ : 0 < ħ * |e * (B * (1 - e * (1 / 2) * (1 / 2 - 1) * ϑ * B / ħ))| / mass := by
    have hfac : 1 - e * (1 / 2) * (1 / 2 - 1) * ϑ * B / ħ ≠ 0 := hΛ_half
    positivity
  have ha₂ : 0 < ħ * |e * (B * (1 - e * 1 * (1 - 1) * ϑ * B / ħ))| / mass := by
    rw [show 1 - e * 1 * (1 - 1) * ϑ * B / ħ = 1 by ring, mul_one]
    positivity
  have ha_eq := range_halfInt_eq_iff ha₁ ha₂ (by
    simpa only [naiveLandauEnergyLevel_def] using heq)
  have h0_eq : naiveLandauEnergyLevel (1 / 2) mass e ħ ϑ B 0 =
      naiveLandauEnergyLevel 1 mass e ħ ϑ B 0 := by
    simp only [naiveLandauEnergyLevel_def, CharP.cast_eq_zero, zero_add]
    exact congrArg (fun a : ℝ ↦ a * (1 / 2)) ha_eq
  exact naiveLandauEnergyLevel_half_ne_one hmass hħ he hϑ hB hΛneg 0 h0_eq

/-- Operator-level spectral gauge dependence stated directly for the closures of the Schwartz
cores `naiveLandauCore` at `r = 1/2` and `r = 1`. -/
theorem naiveLandauCore_closure_spectrum_half_ne_one {mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0)
    (hΛ0 : 1 + e * ϑ * B / (4 * ħ) ≠ 0) (hΛneg : 1 + e * ϑ * B / (4 * ħ) ≠ -1) :
    (naiveLandauCore (1 / 2) mass e ħ ϑ B).closure.spectrum ≠
      (naiveLandauCore 1 mass e ħ ϑ B).closure.spectrum := by
  have hΛ_half : naiveLambda (1 / 2) e ħ ϑ B ≠ 0 := by rwa [naiveLambda_half]
  rw [naiveLandauCore_closure_eq_naiveLandauHamiltonian hmass.ne' hħ he hB hΛ_half,
    naiveLandauCore_closure_eq_naiveLandauHamiltonian hmass.ne' hħ he hB (by simp)]
  exact naiveLandauHamiltonian_spectrum_half_ne_one hmass hħ he hϑ hB hΛ0 hΛneg

/-- Intended-domain non-vacuity witness at `(mass, e, ħ, ϑ, B) = (1, 1, 1, 1, 3)` establishing
essential self-adjointness of `naiveLandauCore` at `r = 1/2` and `r = 1`, exact spectra
`{ (21/4) (n + 1/2) | n : ℕ }` vs `{ 3 (n + 1/2) | n : ℕ }`, and strict inequality of the two
spectra. -/
theorem exists_nondegenerate_naiveLandau_witness :
    ∃ mass e ħ ϑ B : ℝ,
      0 < mass ∧ 0 < ħ ∧ e ≠ 0 ∧ ϑ ≠ 0 ∧ B ≠ 0 ∧
        naiveLambda (1 / 2) e ħ ϑ B ≠ 0 ∧ naiveLambda 1 e ħ ϑ B ≠ 0 ∧
        IsSelfAdjoint (naiveLandauHamiltonian (1 / 2) mass e ħ ϑ B) ∧
        IsSelfAdjoint (naiveLandauHamiltonian 1 mass e ħ ϑ B) ∧
        (naiveLandauCore (1 / 2) mass e ħ ϑ B).IsEssentiallySelfAdjoint ∧
        (naiveLandauCore 1 mass e ħ ϑ B).IsEssentiallySelfAdjoint ∧
        (naiveLandauHamiltonian (1 / 2) mass e ħ ϑ B).spectrum =
          Set.range (fun n : ℕ ↦ (((21 / 4) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) ∧
        (naiveLandauHamiltonian 1 mass e ħ ϑ B).spectrum =
          Set.range (fun n : ℕ ↦ ((3 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) ∧
        (naiveLandauHamiltonian (1 / 2) mass e ħ ϑ B).continuousSpectrum = ∅ ∧
        Infinite (naiveLandauEigenspace (1 / 2) mass e ħ ϑ B 0) ∧
        (naiveLandauHamiltonian (1 / 2) mass e ħ ϑ B).spectrum ≠
          (naiveLandauHamiltonian 1 mass e ħ ϑ B).spectrum := by
  have hΛ_half : naiveLambda (1 / 2) 1 1 1 3 ≠ 0 := by rw [naiveLambda_half]; norm_num
  have hΛ_one : naiveLambda 1 1 1 1 3 ≠ 0 := by simp
  have hspec_half : (naiveLandauHamiltonian (1 / 2) 1 1 1 1 3).spectrum =
      Set.range (fun n : ℕ ↦ (((21 / 4) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    rw [naiveLandauHamiltonian_spectrum_eq one_pos one_pos one_ne_zero (by norm_num) hΛ_half]
    congr 1; ext n; simp only [naiveLandauEnergyLevel_def]; norm_num
  have hspec_one : (naiveLandauHamiltonian 1 1 1 1 1 3).spectrum =
      Set.range (fun n : ℕ ↦ ((3 * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    rw [naiveLandauHamiltonian_spectrum_eq one_pos one_pos one_ne_zero (by norm_num) hΛ_one]
    congr 1; ext n; simp only [naiveLandauEnergyLevel_def]; norm_num
  refine ⟨1, 1, 1, 1, 3, one_pos, one_pos, one_ne_zero, one_ne_zero, by norm_num,
    hΛ_half, hΛ_one,
    isSelfAdjoint_naiveLandauHamiltonian one_ne_zero one_ne_zero one_ne_zero (by norm_num) hΛ_half,
    isSelfAdjoint_naiveLandauHamiltonian one_ne_zero one_ne_zero one_ne_zero (by norm_num) hΛ_one,
    isEssentiallySelfAdjoint_naiveLandauCore one_ne_zero one_pos one_ne_zero (by norm_num) hΛ_half,
    isEssentiallySelfAdjoint_naiveLandauCore one_ne_zero one_pos one_ne_zero (by norm_num) hΛ_one,
    hspec_half, hspec_one,
    naiveLandauHamiltonian_continuousSpectrum_eq one_pos one_pos one_ne_zero (by norm_num) hΛ_half,
    naiveLandauHamiltonian_eigenspace_infinite one_ne_zero one_pos one_ne_zero (by norm_num)
      hΛ_half 0,
    naiveLandauHamiltonian_spectrum_half_ne_one one_pos one_pos one_ne_zero one_ne_zero
      (by norm_num) (by norm_num) (by norm_num)⟩

end SpectrumAndGaugeDependence

end Papers.arxiv_2211_07192
