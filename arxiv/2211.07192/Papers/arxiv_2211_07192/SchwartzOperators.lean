module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v1), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import Papers.arxiv_2211_07192.AlgebraicCoeffs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Noncommutative Landau Operators on Planar Schwartz Space

This module formalizes the planar position, partial derivative, momentum, noncommutative position,
minimal-coupling gauge-field, kinetic momentum, naive minimal-coupling, and deformed Landau
Hamiltonian operators of Chowdhury and Chowdhury (Sections 1, 2, and 3) directly on Mathlib's
planar Schwartz space `𝓢(Plane2D, ℂ)` as continuous `ℂ`-linear operators
`𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)` and on `Lp ℂ 2 (volume : Measure Plane2D)`.

## Main declarations

* `Papers.arxiv_2211_07192.Plane2D`, `Papers.arxiv_2211_07192.eX`,
  `Papers.arxiv_2211_07192.eY`: canonical carrier `EuclideanSpace ℝ (Fin 2)` and standard
  coordinate directions.
* `Papers.arxiv_2211_07192.posXOp`, `Papers.arxiv_2211_07192.posYOp`,
  `Papers.arxiv_2211_07192.partialXOp`, `Papers.arxiv_2211_07192.partialYOp`,
  `Papers.arxiv_2211_07192.momXOp`, `Papers.arxiv_2211_07192.momYOp`,
  `Papers.arxiv_2211_07192.ncPosXOp`, `Papers.arxiv_2211_07192.ncPosYOp`: basic and
  noncommutative phase-space operators `(2.2)–(2.5)`, `(3.1)` and canonical commutation relations
  `(1.1)`.
* `Papers.arxiv_2211_07192.ncGaugeOpX`, `Papers.arxiv_2211_07192.ncGaugeOpY`,
  `Papers.arxiv_2211_07192.kinMomXOp`, `Papers.arxiv_2211_07192.kinMomYOp`: minimal-coupling
  noncommutative `U(1)` gauge fields `(1.2)`, `(2.10)` and kinetic momenta `(1.3)`, `(2.6)–(2.14)`.
* `Papers.arxiv_2211_07192.kinMomXOp_comm_kinMomYOp`,
  `Papers.arxiv_2211_07192.kinMom_comm_counterexample`: repaired `(1.4)` / `(2.8)` commutator
  and counterexample showing `(1.4)` as printed fails on `SchwartzMap.hermitePiSchwartz 2 0`.
* `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp`,
  `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp`,
  `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp_eq_sub_gauge`,
  `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp_eq_sub_gauge`,
  `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp_ne`,
  `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp_ne`,
  `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp_one`,
  `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp_zero`: modified commutators `(2.8)`, `(3.5)`,
  and `(1.5)` with Landau-gauge boundary equalities.
* `Papers.arxiv_2211_07192.ncGaugeOp_curvature_eq`: noncommutative curvature identity `(2.14)`.
* `Papers.arxiv_2211_07192.naiveGaugeOpX`, `Papers.arxiv_2211_07192.naiveGaugeOpY`,
  `Papers.arxiv_2211_07192.naiveKinMomXOp`, `Papers.arxiv_2211_07192.naiveKinMomYOp`,
  `Papers.arxiv_2211_07192.naiveKinMomXOp_comm_naiveKinMomYOp`,
  `Papers.arxiv_2211_07192.naiveKinMom_comm_half_ne_one`: naive minimal prescription
  `(1.6)–(1.7)` and gauge dependence between `r = 1/2` and `r = 1`.
* `Papers.arxiv_2211_07192.commGaugeOpX`, `Papers.arxiv_2211_07192.commGaugeOpY`,
  `Papers.arxiv_2211_07192.deformedMomXOp`, `Papers.arxiv_2211_07192.deformedMomYOp`,
  `Papers.arxiv_2211_07192.landauSchwartzOp`,
  `Papers.arxiv_2211_07192.landauSchwartzOp_eq_deformed`: deformed Landau Hamiltonian
  `(3.11)–(3.19)`.
* `Papers.arxiv_2211_07192.posXOp_inner_symm`, `Papers.arxiv_2211_07192.posYOp_inner_symm`,
  `Papers.arxiv_2211_07192.momXOp_inner_symm`, `Papers.arxiv_2211_07192.momYOp_inner_symm`,
  `Papers.arxiv_2211_07192.ncPosXOp_inner_symm`, `Papers.arxiv_2211_07192.ncPosYOp_inner_symm`,
  `Papers.arxiv_2211_07192.ncGaugeOpX_inner_symm`,
  `Papers.arxiv_2211_07192.ncGaugeOpY_inner_symm`,
  `Papers.arxiv_2211_07192.kinMomXOp_inner_symm`,
  `Papers.arxiv_2211_07192.kinMomYOp_inner_symm`,
  `Papers.arxiv_2211_07192.landauSchwartzOp_inner_symm`: formal symmetry on `L²(Plane2D, ℂ)`.
* `Papers.arxiv_2211_07192.exists_nondegenerate_schwartz_witness`: non-vacuity witness on
  `SchwartzMap.hermitePiSchwartz 2 0`.

## Source correspondence

From `main.tex`:
* `(1.1)`, `(2.2)–(2.5)`, `(3.1)`.
* `(1.2)–(1.5)`, `(2.6)–(2.14)`.
* `(1.6)–(1.7)`.
* `(3.5)`, `(3.11)–(3.19)`.

## Formalization Notes

* Equation `(1.4)` omits the coupling factor `e`,
  printing `i \hbar B \hat{\mathbb{I}}` instead of `i e \hbar B \hat{\mathbb{I}}` as in `(2.8)`.
* Equation `(1.5)` holds under `e \ne 0`, `\vartheta \ne 0`,
  `B \ne 0`, and `r \ne 1` (for `x`) or `r \ne 0` (for `y`); equality holds at `r = 1` (`x`) and
  `r = 0` (`y`).
* Equation `(2.12)` prints `\hat{\Pi}_y^2` instead of
  `\hat{\Pi}_y^1`.
* Equations `(2.3)` and `(2.4)` share the duplicate LaTeX label .
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate InnerProductSpace LineDeriv SchwartzMap

/-- The Euclidean plane `ℝ²` as the canonical domain for planar Schwartz functions and `L²`. -/
abbrev Plane2D := EuclideanSpace ℝ (Fin 2)

/-- Unit coordinate vector in the `x`-direction on `Plane2D`. -/
noncomputable def eX : Plane2D := EuclideanSpace.single 0 1

theorem eX_def : eX = EuclideanSpace.single 0 1 := rfl

@[simp]
theorem eX_apply_zero : eX 0 = 1 := by rw [eX_def]; simp

@[simp]
theorem eX_apply_one : eX 1 = 0 := by rw [eX_def]; simp

/-- Unit coordinate vector in the `y`-direction on `Plane2D`. -/
noncomputable def eY : Plane2D := EuclideanSpace.single 1 1

theorem eY_def : eY = EuclideanSpace.single 1 1 := rfl

@[simp]
theorem eY_apply_zero : eY 0 = 0 := by rw [eY_def]; simp

@[simp]
theorem eY_apply_one : eY 1 = 1 := by rw [eY_def]; simp

section OperatorDefinitions

private theorem hasTemperateGrowth_coord (i : Fin 2) :
    Function.HasTemperateGrowth (fun p : Plane2D ↦ (p i : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj i).hasTemperateGrowth

/-- Quantum mechanical `x`-position operator `(x̂ ψ)(x, y) = x ψ(x, y)` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def posXOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p 0 : ℂ))

theorem posXOp_def : posXOp = SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p 0 : ℂ)) := rfl

@[simp]
theorem posXOp_apply (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    posXOp ψ p = (p 0 : ℂ) * ψ p := by
  rw [posXOp_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord 0), smul_eq_mul]

/-- Quantum mechanical `y`-position operator `(ŷ ψ)(x, y) = y ψ(x, y)` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def posYOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p 1 : ℂ))

theorem posYOp_def : posYOp = SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p 1 : ℂ)) := rfl

@[simp]
theorem posYOp_apply (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    posYOp ψ p = (p 1 : ℂ) * ψ p := by
  rw [posYOp_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord 1), smul_eq_mul]

/-- Partial derivative operator `∂_x` along `eX` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def partialXOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) eX

theorem partialXOp_def : partialXOp = LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) eX := rfl

theorem partialXOp_apply_eq (ψ : 𝓢(Plane2D, ℂ)) : partialXOp ψ = ∂_{eX} ψ := rfl

@[simp]
theorem partialXOp_apply (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) : partialXOp ψ p = ∂_{eX} ψ p := rfl

/-- Partial derivative operator `∂_y` along `eY` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def partialYOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) eY

theorem partialYOp_def : partialYOp = LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) eY := rfl

theorem partialYOp_apply_eq (ψ : 𝓢(Plane2D, ℂ)) : partialYOp ψ = ∂_{eY} ψ := rfl

@[simp]
theorem partialYOp_apply (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) : partialYOp ψ p = ∂_{eY} ψ p := rfl

/-- Quantum mechanical `x`-momentum operator `p̂_x = -i ħ ∂_x` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def momXOp (ħ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (-Complex.I * (ħ : ℂ)) • partialXOp

theorem momXOp_def (ħ : ℝ) : momXOp ħ = (-Complex.I * (ħ : ℂ)) • partialXOp := rfl

@[simp]
theorem momXOp_apply (ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    momXOp ħ ψ p = -(Complex.I * (ħ : ℂ) * ∂_{eX} ψ p) := by
  simp only [momXOp_def, smul_apply, smul_eq_mul, partialXOp_apply, neg_mul]

/-- Quantum mechanical `y`-momentum operator `p̂_y = -i ħ ∂_y` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def momYOp (ħ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (-Complex.I * (ħ : ℂ)) • partialYOp

theorem momYOp_def (ħ : ℝ) : momYOp ħ = (-Complex.I * (ħ : ℂ)) • partialYOp := rfl

@[simp]
theorem momYOp_apply (ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    momYOp ħ ψ p = -(Complex.I * (ħ : ℂ) * ∂_{eY} ψ p) := by
  simp only [momYOp_def, smul_apply, smul_eq_mul, partialYOp_apply, neg_mul]

/-- Noncommutative `x`-position operator `X̂^r = x̂ + ((r - 1) ϑ / ħ) p̂_y` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def ncPosXOp (r ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  posXOp + (((r - 1) * ϑ / ħ : ℝ) : ℂ) • momYOp ħ

theorem ncPosXOp_def (r ħ ϑ : ℝ) :
    ncPosXOp r ħ ϑ = posXOp + (((r - 1) * ϑ / ħ : ℝ) : ℂ) • momYOp ħ := rfl

theorem ncPosXOp_apply (r ħ ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncPosXOp r ħ ϑ ψ p =
      (p 0 : ℂ) * ψ p +
        (((r - 1) * ϑ / ħ : ℝ) : ℂ) * -(Complex.I * (ħ : ℂ) * ∂_{eY} ψ p) := by
  simp only [ncPosXOp_def, add_apply, smul_apply, smul_eq_mul, posXOp_apply, momYOp_apply]

/-- Noncommutative `y`-position operator `Ŷ^r = ŷ + (r ϑ / ħ) p̂_x` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def ncPosYOp (r ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  posYOp + ((r * ϑ / ħ : ℝ) : ℂ) • momXOp ħ

theorem ncPosYOp_def (r ħ ϑ : ℝ) :
    ncPosYOp r ħ ϑ = posYOp + ((r * ϑ / ħ : ℝ) : ℂ) • momXOp ħ := rfl

theorem ncPosYOp_apply (r ħ ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncPosYOp r ħ ϑ ψ p =
      (p 1 : ℂ) * ψ p +
        ((r * ϑ / ħ : ℝ) : ℂ) * -(Complex.I * (ħ : ℂ) * ∂_{eX} ψ p) := by
  simp only [ncPosYOp_def, add_apply, smul_apply, smul_eq_mul, posYOp_apply, momXOp_apply]

/-- Explicit pointwise action `(3.1)` of `ncPosXOp` whenever `ħ ≠ 0`. -/
theorem ncPosXOp_apply_of_ne_zero {r ħ ϑ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncPosXOp r ħ ϑ ψ p =
      (p 0 : ℂ) * ψ p - Complex.I * (((r - 1) * ϑ : ℝ) : ℂ) * partialYOp ψ p := by
  rw [ncPosXOp_apply, partialYOp_apply]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast; field_simp; ring

/-- Explicit pointwise action `(3.1)` of `ncPosYOp` whenever `ħ ≠ 0`. -/
theorem ncPosYOp_apply_of_ne_zero {r ħ ϑ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncPosYOp r ħ ϑ ψ p =
      (p 1 : ℂ) * ψ p - Complex.I * ((r * ϑ : ℝ) : ℂ) * partialXOp ψ p := by
  rw [ncPosYOp_apply, partialXOp_apply]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast; field_simp; ring

end OperatorDefinitions

section CanonicalCommutationRelations

private lemma bracket_add_left (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma bracket_add_right (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma bracket_sub_left (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private lemma bracket_sub_right (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private lemma bracket_smul_left (c : ℂ) (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_sub]

private lemma bracket_smul_right (c : ℂ) (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_sub]

private lemma bracket_swap (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B⁆ = -⁅B, A⁆ := by
  simp only [Ring.lie_def, neg_sub]

private lemma bracket_self_eq_zero (A : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, A⁆ = 0 := by
  simp only [Ring.lie_def, sub_self]

private lemma fderiv_coord (i : Fin 2) (p v : Plane2D) :
    fderiv ℝ (fun q : Plane2D ↦ (q i : ℂ)) p v = (v i : ℂ) := by
  let L : Plane2D →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hfun : (fun q : Plane2D ↦ (q i : ℂ)) = ⇑L := rfl
  rw [hfun, L.fderiv]; rfl

private lemma partial_comp_pos_comm_eq (i : Fin 2) (v : Plane2D) :
    ⁅LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) v,
        SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p i : ℂ))⁆ =
      (v i : ℂ) • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) := by
  ext ψ p
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LineDeriv.lineDerivOpCLM_apply, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_smulLeftCLM (hasTemperateGrowth_coord i)]
  have hfd : (fun q : Plane2D ↦ fderiv ℝ (fun r : Plane2D ↦ (r i : ℂ)) q v) =
      fun _ ↦ (v i : ℂ) := funext fun q ↦ fderiv_coord i q v
  simp [hfd]

/-- Position operators `posXOp` and `posYOp` commute. -/
theorem posXOp_comm_posYOp : ⁅posXOp, posYOp⁆ = 0 := by
  ext ψ p
  simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, posXOp_apply, posYOp_apply, zero_apply]
  ring

/-- Partial derivative operators `partialXOp` and `partialYOp` commute. -/
theorem partialXOp_comm_partialYOp : ⁅partialXOp, partialYOp⁆ = 0 := by
  ext ψ p
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, partialXOp_apply_eq,
    partialXOp_apply_eq, partialYOp_apply_eq, partialYOp_apply_eq, SchwartzMap.lineDerivOp_comm]
  simp

/-- Canonical position-derivative commutator `[∂_x, x̂] = 1`. -/
theorem partialXOp_comm_posXOp : ⁅partialXOp, posXOp⁆ = 1 := by
  rw [partialXOp_def, posXOp_def, partial_comp_pos_comm_eq 0 eX]; simp

/-- Canonical position-derivative commutator `[∂_y, ŷ] = 1`. -/
theorem partialYOp_comm_posYOp : ⁅partialYOp, posYOp⁆ = 1 := by
  rw [partialYOp_def, posYOp_def, partial_comp_pos_comm_eq 1 eY]; simp

/-- Cross position-derivative commutator `[∂_x, ŷ] = 0`. -/
theorem partialXOp_comm_posYOp : ⁅partialXOp, posYOp⁆ = 0 := by
  rw [partialXOp_def, posYOp_def, partial_comp_pos_comm_eq 1 eX]; simp

/-- Cross position-derivative commutator `[∂_y, x̂] = 0`. -/
theorem partialYOp_comm_posXOp : ⁅partialYOp, posXOp⁆ = 0 := by
  rw [partialYOp_def, posXOp_def, partial_comp_pos_comm_eq 0 eY]; simp

/-- Canonical commutator `[x̂, p̂_x] = i ħ 1`. -/
theorem posXOp_comm_momXOp (ħ : ℝ) : ⁅posXOp, momXOp ħ⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [momXOp_def, bracket_smul_right, bracket_swap, partialXOp_comm_posXOp]; simp

/-- Canonical commutator `[ŷ, p̂_y] = i ħ 1`. -/
theorem posYOp_comm_momYOp (ħ : ℝ) : ⁅posYOp, momYOp ħ⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [momYOp_def, bracket_smul_right, bracket_swap, partialYOp_comm_posYOp]; simp

/-- Cross position-momentum commutator `[x̂, p̂_y] = 0`. -/
theorem posXOp_comm_momYOp (ħ : ℝ) : ⁅posXOp, momYOp ħ⁆ = 0 := by
  rw [momYOp_def, bracket_smul_right, bracket_swap, partialYOp_comm_posXOp, neg_zero, smul_zero]

/-- Cross position-momentum commutator `[ŷ, p̂_x] = 0`. -/
theorem posYOp_comm_momXOp (ħ : ℝ) : ⁅posYOp, momXOp ħ⁆ = 0 := by
  rw [momXOp_def, bracket_smul_right, bracket_swap, partialXOp_comm_posYOp, neg_zero, smul_zero]

/-- Commutator `[p̂_x, p̂_y] = 0` from `(2.5)` and `(1.1)`. -/
theorem momXOp_comm_momYOp (ħ : ℝ) : ⁅momXOp ħ, momYOp ħ⁆ = 0 := by
  rw [momXOp_def, momYOp_def, bracket_smul_left, bracket_smul_right,
    partialXOp_comm_partialYOp, smul_zero, smul_zero]

/-- Noncommutative plane position commutator `[X̂^r, Ŷ^r] = i ϑ 1` from `(1.1)` and `(2.5)`. -/
theorem ncPosXOp_comm_ncPosYOp {r ħ ϑ : ℝ} (hħ : ħ ≠ 0) :
    ⁅ncPosXOp r ħ ϑ, ncPosYOp r ħ ϑ⁆ = (Complex.I * (ϑ : ℂ)) • 1 := by
  rw [ncPosXOp_def, ncPosYOp_def]
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [posXOp_comm_posYOp, posXOp_comm_momXOp, bracket_swap (momYOp ħ) posYOp, posYOp_comm_momYOp,
    bracket_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  trans (-(((r - 1) * ϑ / ħ : ℝ) : ℂ) * (Complex.I * (ħ : ℂ)) +
      ((r * ϑ / ħ : ℝ) : ℂ) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
  · simp only [neg_zero, smul_zero, add_zero, zero_add, smul_neg, smul_smul]; module
  · congr 1; push_cast; field_simp; ring

/-- Canonical commutator `[X̂^r, p̂_x] = i ħ 1` from `(1.1)` and `(2.5)`. -/
theorem ncPosXOp_comm_momXOp (r ħ ϑ : ℝ) :
    ⁅ncPosXOp r ħ ϑ, momXOp ħ⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosXOp_def, bracket_add_left, bracket_smul_left, posXOp_comm_momXOp,
    bracket_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp, neg_zero, smul_zero, add_zero]

/-- Canonical commutator `[Ŷ^r, p̂_y] = i ħ 1` from `(1.1)` and `(2.5)`. -/
theorem ncPosYOp_comm_momYOp (r ħ ϑ : ℝ) :
    ⁅ncPosYOp r ħ ϑ, momYOp ħ⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosYOp_def, bracket_add_left, bracket_smul_left, posYOp_comm_momYOp,
    momXOp_comm_momYOp, smul_zero, add_zero]

/-- Vanishing cross commutator `[X̂^r, p̂_y] = 0` from `(1.1)`. -/
theorem ncPosXOp_comm_momYOp (r ħ ϑ : ℝ) : ⁅ncPosXOp r ħ ϑ, momYOp ħ⁆ = 0 := by
  rw [ncPosXOp_def, bracket_add_left, bracket_smul_left, posXOp_comm_momYOp,
    bracket_self_eq_zero, smul_zero, add_zero]

/-- Vanishing cross commutator `[Ŷ^r, p̂_x] = 0` from `(1.1)`. -/
theorem ncPosYOp_comm_momXOp (r ħ ϑ : ℝ) : ⁅ncPosYOp r ħ ϑ, momXOp ħ⁆ = 0 := by
  rw [ncPosYOp_def, bracket_add_left, bracket_smul_left, posYOp_comm_momXOp,
    bracket_self_eq_zero, smul_zero, add_zero]

end CanonicalCommutationRelations

section MinimalCouplingAndConsistency

/-- Noncommutative `U(1)` gauge-field operator `Â^r_x = ncFieldCoeffX · Ŷ^r` from `(1.2)`
and `(2.10)`. -/
noncomputable def ncGaugeOpX (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (ncFieldCoeffX r e ħ ϑ B : ℂ) • ncPosYOp r ħ ϑ

theorem ncGaugeOpX_def (r e ħ ϑ B : ℝ) :
    ncGaugeOpX r e ħ ϑ B = (ncFieldCoeffX r e ħ ϑ B : ℂ) • ncPosYOp r ħ ϑ := rfl

theorem ncGaugeOpX_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncGaugeOpX r e ħ ϑ B ψ p = (ncFieldCoeffX r e ħ ϑ B : ℂ) * ncPosYOp r ħ ϑ ψ p := by
  simp only [ncGaugeOpX_def, smul_apply, smul_eq_mul]

/-- Noncommutative `U(1)` gauge-field operator `Â^r_y = ncFieldCoeffY · X̂^r` from `(1.2)`
and `(2.10)`. -/
noncomputable def ncGaugeOpY (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (ncFieldCoeffY r e ħ ϑ B : ℂ) • ncPosXOp r ħ ϑ

theorem ncGaugeOpY_def (r e ħ ϑ B : ℝ) :
    ncGaugeOpY r e ħ ϑ B = (ncFieldCoeffY r e ħ ϑ B : ℂ) • ncPosXOp r ħ ϑ := rfl

theorem ncGaugeOpY_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    ncGaugeOpY r e ħ ϑ B ψ p = (ncFieldCoeffY r e ħ ϑ B : ℂ) * ncPosXOp r ħ ϑ ψ p := by
  simp only [ncGaugeOpY_def, smul_apply, smul_eq_mul]

/-- Minimally coupled kinetic momentum `Π̂^r_x = p̂_x - e Â^r_x` from `(1.3)` and `(2.9)`. -/
noncomputable def kinMomXOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momXOp ħ - (e : ℂ) • ncGaugeOpX r e ħ ϑ B

theorem kinMomXOp_def (r e ħ ϑ B : ℝ) :
    kinMomXOp r e ħ ϑ B = momXOp ħ - (e : ℂ) • ncGaugeOpX r e ħ ϑ B := rfl

theorem kinMomXOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    kinMomXOp r e ħ ϑ B ψ p = momXOp ħ ψ p - (e : ℂ) * ncGaugeOpX r e ħ ϑ B ψ p := by
  simp only [kinMomXOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Minimally coupled kinetic momentum `Π̂^r_y = p̂_y - e Â^r_y` from `(1.3)` and `(2.9)`. -/
noncomputable def kinMomYOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momYOp ħ - (e : ℂ) • ncGaugeOpY r e ħ ϑ B

theorem kinMomYOp_def (r e ħ ϑ B : ℝ) :
    kinMomYOp r e ħ ϑ B = momYOp ħ - (e : ℂ) • ncGaugeOpY r e ħ ϑ B := rfl

theorem kinMomYOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    kinMomYOp r e ħ ϑ B ψ p = momYOp ħ ψ p - (e : ℂ) * ncGaugeOpY r e ħ ϑ B ψ p := by
  simp only [kinMomYOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Coordinate expansion `(2.6)` of `kinMomXOp` as a combination of `posYOp` and `momXOp`. -/
theorem kinMomXOp_eq {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomXOp r e ħ ϑ B =
      (ncMomCoeffX r e ħ ϑ B : ℂ) • posYOp + (lambdaBar r e ħ ϑ B : ℂ) • momXOp ħ := by
  rw [kinMomXOp_def, ncGaugeOpX_def, ncPosYOp_def, smul_smul, smul_add, smul_smul,
    ← one_add_ncMomCoeffX_mul_eq_lambdaBar hħ, ncMomCoeffX_eq_neg_mul_ncFieldCoeffX]
  push_cast; module

/-- Coordinate expansion `(2.6)` of `kinMomYOp` as a combination of `posXOp` and `momYOp`. -/
theorem kinMomYOp_eq {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomYOp r e ħ ϑ B =
      (ncMomCoeffY r e ħ ϑ B : ℂ) • posXOp + (lambdaBar r e ħ ϑ B : ℂ) • momYOp ħ := by
  rw [kinMomYOp_def, ncGaugeOpY_def, ncPosXOp_def, smul_smul, smul_add, smul_smul,
    ← one_add_ncMomCoeffY_mul_eq_lambdaBar hħ, ncMomCoeffY_eq_neg_mul_ncFieldCoeffY]
  push_cast; module

/-- Pointwise action `(2.6)` / `(3.1)` of `kinMomXOp` whenever `ħ ≠ 0`. -/
theorem kinMomXOp_apply_of_ne_zero {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    kinMomXOp r e ħ ϑ B ψ p =
      (ncMomCoeffX r e ħ ϑ B : ℂ) * ((p 1 : ℂ) * ψ p) -
        Complex.I * (ħ : ℂ) * (lambdaBar r e ħ ϑ B : ℂ) * partialXOp ψ p := by
  rw [kinMomXOp_eq hħ]
  simp only [add_apply, smul_apply, smul_eq_mul, posYOp_apply, momXOp_apply,
    partialXOp_apply]
  ring

/-- Pointwise action `(2.6)` / `(3.1)` of `kinMomYOp` whenever `ħ ≠ 0`. -/
theorem kinMomYOp_apply_of_ne_zero {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0)
    (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    kinMomYOp r e ħ ϑ B ψ p =
      (ncMomCoeffY r e ħ ϑ B : ℂ) * ((p 0 : ℂ) * ψ p) -
        Complex.I * (ħ : ℂ) * (lambdaBar r e ħ ϑ B : ℂ) * partialYOp ψ p := by
  rw [kinMomYOp_eq hħ]
  simp only [add_apply, smul_apply, smul_eq_mul, posXOp_apply, momYOp_apply,
    partialYOp_apply]
  ring

/-- Expansion `(2.7)` of `kinMomXOp` in terms of `momXOp` and `ncPosYOp`. -/
theorem kinMomXOp_eq_momXOp_add {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomXOp r e ħ ϑ B = momXOp ħ + (ncMomCoeffX r e ħ ϑ B : ℂ) • ncPosYOp r ħ ϑ := by
  rw [kinMomXOp_eq hħ, ncPosYOp_def, smul_add, smul_smul,
    ← one_add_ncMomCoeffX_mul_eq_lambdaBar hħ]
  push_cast; module

/-- Expansion `(2.7)` of `kinMomYOp` in terms of `momYOp` and `ncPosXOp`. -/
theorem kinMomYOp_eq_momYOp_sub {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomYOp r e ħ ϑ B = momYOp ħ - (-ncMomCoeffY r e ħ ϑ B : ℂ) • ncPosXOp r ħ ϑ := by
  rw [kinMomYOp_eq hħ, ncPosXOp_def, smul_add, smul_smul,
    ← one_add_ncMomCoeffY_mul_eq_lambdaBar hħ]
  push_cast; module

/-- Gauge-invariant commutator `[Π̂^r_x, Π̂^r_y] = i e ħ B 1` from `(2.8)`, repairing `(1.4)`
which omitted `e`. -/
theorem kinMomXOp_comm_kinMomYOp {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ =
      (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • 1 := by
  rw [kinMomXOp_eq hħ.ne', kinMomYOp_eq hħ.ne']
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [bracket_swap posYOp posXOp, posXOp_comm_posYOp, posYOp_comm_momYOp,
    bracket_swap (momXOp ħ) posXOp, posXOp_comm_momXOp, momXOp_comm_momYOp]
  have hlb := lambdaBar_mul_bBar hħ.ne' hdisc (ncDenom_ne_zero hħ)
  have hreal : (ncMomCoeffX r e ħ ϑ B - ncMomCoeffY r e ħ ϑ B) * lambdaBar r e ħ ϑ B = e * B := by
    rw [ncMomCoeffX_eq_neg_mul_ncFieldCoeffX, ncMomCoeffY_eq_neg_mul_ncFieldCoeffY,
      ncFieldCoeffX_eq_mul_bBar, ncFieldCoeffY_eq_mul_bBar]
    linear_combination e * hlb
  trans (((ncMomCoeffX r e ħ ϑ B - ncMomCoeffY r e ħ ϑ B : ℝ) : ℂ) *
      (lambdaBar r e ħ ϑ B : ℂ) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
  · simp only [neg_zero, smul_zero, add_zero, smul_neg, smul_smul]; push_cast; module
  · congr 1
    calc
      ((ncMomCoeffX r e ħ ϑ B - ncMomCoeffY r e ħ ϑ B : ℝ) : ℂ) *
          (lambdaBar r e ħ ϑ B : ℂ) * (Complex.I * (ħ : ℂ)) =
          Complex.I * (ħ : ℂ) *
            (((ncMomCoeffX r e ħ ϑ B - ncMomCoeffY r e ħ ϑ B) * lambdaBar r e ħ ϑ B : ℝ) : ℂ) := by
            push_cast; ring
      _ = Complex.I * ((e * ħ * B : ℝ) : ℂ) := by rw [hreal]; push_cast; ring

/-- Explicit counterexample showing equation `(1.4)` as printed (`[Π̂^r_x, Π̂^r_y] = i ħ B 1`)
fails for `e = 2, ħ = 1, ϑ = 1, B = 1, r = 1/2` on `SchwartzMap.hermitePiSchwartz 2 0`. -/
theorem kinMom_comm_counterexample :
    let r : ℝ := 1 / 2
    let e : ℝ := 2
    let ħ : ℝ := 1
    let ϑ : ℝ := 1
    let B : ℝ := 1
    0 < ħ ∧ 0 ≤ ncDisc r e ħ ϑ B ∧
      ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ (SchwartzMap.hermitePiSchwartz 2 0) ≠
        (Complex.I * ((ħ * B : ℝ) : ℂ)) • (SchwartzMap.hermitePiSchwartz 2 0) ∧
      ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ ≠
        (Complex.I * ((ħ * B : ℝ) : ℂ)) • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) := by
  intro r e ħ ϑ B
  have hħ : 0 < ħ := one_pos
  have hdisc : 0 ≤ ncDisc r e ħ ϑ B := by rw [ncDisc_half]; norm_num [e, ħ, ϑ, B]
  have hcomm := kinMomXOp_comm_kinMomYOp hħ hdisc
  have hψ := SchwartzMap.hermitePiSchwartz_zero_ne_zero 2
  have hpt :
      ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ (SchwartzMap.hermitePiSchwartz 2 0) ≠
        (Complex.I * ((ħ * B : ℝ) : ℂ)) • (SchwartzMap.hermitePiSchwartz 2 0) := by
    rw [hcomm]
    simp only [smul_apply, one_apply_eq_self, e, ħ, B]
    intro heq
    have hdiff : ((2 * Complex.I - Complex.I : ℂ)) • SchwartzMap.hermitePiSchwartz 2 0 = 0 := by
      rw [sub_smul]
      have heq' : (Complex.I * ↑((2 : ℝ) * 1 * 1)) • SchwartzMap.hermitePiSchwartz 2 0 =
          (Complex.I * ↑((1 : ℝ) * 1)) • SchwartzMap.hermitePiSchwartz 2 0 := heq
      norm_num [mul_comm Complex.I] at heq' ⊢
      exact sub_eq_zero.mpr heq'
    exact hψ ((smul_eq_zero.mp hdiff).resolve_left (by
      rw [show (2 * Complex.I - Complex.I : ℂ) = Complex.I by ring]; exact Complex.I_ne_zero))
  refine ⟨hħ, hdisc, hpt, fun hop ↦ hpt ?_⟩
  simpa using congrArg (fun T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) ↦
    T (SchwartzMap.hermitePiSchwartz 2 0)) hop

private lemma ncPosXOp_comm_kinMomXOp_coeff {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    lambdaBar r e ħ ϑ B - (r - 1) * ϑ / ħ * ncMomCoeffX r e ħ ϑ B =
      1 + 2 * (1 - r) * e * ϑ * B / ncDenom r e ħ ϑ B := by
  have hden := ncDenom_ne_zero (r := r) (e := e) (ϑ := ϑ) (B := B) hħ
  have hħ0 := hħ.ne'
  rw [lambdaBar_eq_ncDenom_div hħ0 hdisc hden, ncMomCoeffX_def]
  have hsq : (ncDenom r e ħ ϑ B - ħ) ^ 2 = ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B := by
    rw [ncDenom_def, add_sub_cancel_left, Real.sq_sqrt hdisc, ncDisc_def]
  field_simp
  linear_combination hsq

private lemma ncPosYOp_comm_kinMomYOp_coeff {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    lambdaBar r e ħ ϑ B - r * ϑ / ħ * ncMomCoeffY r e ħ ϑ B =
      1 + 2 * r * e * ϑ * B / ncDenom r e ħ ϑ B := by
  have hden := ncDenom_ne_zero (r := r) (e := e) (ϑ := ϑ) (B := B) hħ
  have hħ0 := hħ.ne'
  rw [lambdaBar_eq_ncDenom_div hħ0 hdisc hden, ncMomCoeffY_def]
  have hsq : (ncDenom r e ħ ϑ B - ħ) ^ 2 = ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B := by
    rw [ncDenom_def, add_sub_cancel_left, Real.sq_sqrt hdisc, ncDisc_def]
  field_simp
  linear_combination hsq

/-- Modified position-momentum commutator `[X̂^r, Π̂^r_x]` from `(2.8)`. -/
theorem ncPosXOp_comm_kinMomXOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    ⁅ncPosXOp r ħ ϑ, kinMomXOp r e ħ ϑ B⁆ =
      (((1 + 2 * (1 - r) * e * ϑ * B / ncDenom r e ħ ϑ B : ℝ) : ℂ) *
        (Complex.I * (ħ : ℂ))) • 1 := by
  rw [ncPosXOp_def, kinMomXOp_eq hħ.ne']
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [posXOp_comm_posYOp, posXOp_comm_momXOp, bracket_swap (momYOp ħ) posYOp, posYOp_comm_momYOp,
    bracket_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp]
  trans (((-(((r - 1) * ϑ / ħ : ℝ) : ℂ) * (ncMomCoeffX r e ħ ϑ B : ℂ) +
      (lambdaBar r e ħ ϑ B : ℂ)) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [neg_zero, smul_zero, add_zero, smul_neg, smul_smul]; module
  · rw [show (-(((r - 1) * ϑ / ħ : ℝ) : ℂ) * (ncMomCoeffX r e ħ ϑ B : ℂ) +
        (lambdaBar r e ħ ϑ B : ℂ)) =
        ((lambdaBar r e ħ ϑ B - (r - 1) * ϑ / ħ * ncMomCoeffX r e ħ ϑ B : ℝ) : ℂ) by
      push_cast; ring, ncPosXOp_comm_kinMomXOp_coeff hħ hdisc]

/-- Modified position-momentum commutator `[Ŷ^r, Π̂^r_y]` from `(2.8)`. -/
theorem ncPosYOp_comm_kinMomYOp {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    ⁅ncPosYOp r ħ ϑ, kinMomYOp r e ħ ϑ B⁆ =
      (((1 + 2 * r * e * ϑ * B / ncDenom r e ħ ϑ B : ℝ) : ℂ) *
        (Complex.I * (ħ : ℂ))) • 1 := by
  rw [ncPosYOp_def, kinMomYOp_eq hħ.ne']
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [bracket_swap posYOp posXOp, posXOp_comm_posYOp, posYOp_comm_momYOp,
    bracket_swap (momXOp ħ) posXOp, posXOp_comm_momXOp, momXOp_comm_momYOp]
  trans (((-((r * ϑ / ħ : ℝ) : ℂ) * (ncMomCoeffY r e ħ ϑ B : ℂ) +
      (lambdaBar r e ħ ϑ B : ℂ)) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [neg_zero, add_zero, smul_zero, smul_neg, smul_smul]; module
  · rw [show (-((r * ϑ / ħ : ℝ) : ℂ) * (ncMomCoeffY r e ħ ϑ B : ℂ) +
        (lambdaBar r e ħ ϑ B : ℂ)) =
        ((lambdaBar r e ħ ϑ B - r * ϑ / ħ * ncMomCoeffY r e ħ ϑ B : ℝ) : ℂ) by
      push_cast; ring, ncPosYOp_comm_kinMomYOp_coeff hħ hdisc]

/-- Right-hand gauge decomposition `(3.5)` for `[X̂^r, Π̂^r_x]`:
`[X̂^r, Π̂^r_x] = i ħ 1 - e [X̂^r, Â^r_x]`. -/
theorem ncPosXOp_comm_kinMomXOp_eq_sub_gauge (r e ħ ϑ B : ℝ) :
    ⁅ncPosXOp r ħ ϑ, kinMomXOp r e ħ ϑ B⁆ =
      (Complex.I * (ħ : ℂ)) • 1 - (e : ℂ) • ⁅ncPosXOp r ħ ϑ, ncGaugeOpX r e ħ ϑ B⁆ := by
  rw [kinMomXOp_def, bracket_sub_right, bracket_smul_right, ncPosXOp_comm_momXOp]

/-- Right-hand gauge decomposition `(3.5)` for `[Ŷ^r, Π̂^r_y]`:
`[Ŷ^r, Π̂^r_y] = i ħ 1 - e [Ŷ^r, Â^r_y]`. -/
theorem ncPosYOp_comm_kinMomYOp_eq_sub_gauge (r e ħ ϑ B : ℝ) :
    ⁅ncPosYOp r ħ ϑ, kinMomYOp r e ħ ϑ B⁆ =
      (Complex.I * (ħ : ℂ)) • 1 - (e : ℂ) • ⁅ncPosYOp r ħ ϑ, ncGaugeOpY r e ħ ϑ B⁆ := by
  rw [kinMomYOp_def, bracket_sub_right, bracket_smul_right, ncPosYOp_comm_momYOp]

/-- Vanishing cross commutator `[X̂^r, Π̂^r_y] = 0`. -/
theorem ncPosXOp_comm_kinMomYOp {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    ⁅ncPosXOp r ħ ϑ, kinMomYOp r e ħ ϑ B⁆ = 0 := by
  rw [ncPosXOp_def, kinMomYOp_eq hħ]
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [bracket_self_eq_zero, posXOp_comm_momYOp, bracket_swap (momYOp ħ) posXOp,
    posXOp_comm_momYOp, bracket_self_eq_zero]
  simp

/-- Vanishing cross commutator `[Ŷ^r, Π̂^r_x] = 0`. -/
theorem ncPosYOp_comm_kinMomXOp {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    ⁅ncPosYOp r ħ ϑ, kinMomXOp r e ħ ϑ B⁆ = 0 := by
  rw [ncPosYOp_def, kinMomXOp_eq hħ]
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right]
  rw [bracket_self_eq_zero, posYOp_comm_momXOp, bracket_swap (momXOp ħ) posYOp,
    posYOp_comm_momXOp, bracket_self_eq_zero]
  simp

private lemma smul_one_ne_of_coeff_ne {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    c₁ • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) ≠ c₂ • 1 := by
  intro heq
  have hψ := congrArg (fun T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) ↦
    T (SchwartzMap.hermitePiSchwartz 2 0)) heq
  simp only [smul_apply, one_apply_eq_self] at hψ
  have hdiff : (c₁ - c₂) • SchwartzMap.hermitePiSchwartz 2 0 = 0 := by
    rw [sub_smul, hψ, sub_self]
  exact (SchwartzMap.hermitePiSchwartz_zero_ne_zero 2)
    ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc))

private lemma one_add_div_mul_i_hbar_ne {num den ħ : ℝ}
    (hħ : 0 < ħ) (hnum : num ≠ 0) (hden : den ≠ 0) :
    ((1 + num / den : ℝ) : ℂ) * (Complex.I * (ħ : ℂ)) ≠ Complex.I * (ħ : ℂ) := by
  have hħc : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ.ne')
  intro heq
  have h1r : 1 + num / den = 1 :=
    Complex.ofReal_injective (mul_right_cancel₀ hħc (by simpa using heq))
  exact hnum ((div_eq_zero_iff.mp (by linarith)).resolve_right hden)

/-- Strict non-canonical commutator `(1.5)` for `x`: `[X̂^r, Π̂^r_x] ≠ i ħ 1` whenever
`0 < ħ`, `0 ≤ ncDisc`, `e ≠ 0`, `ϑ ≠ 0`, `B ≠ 0`, and `r ≠ 1`. -/
theorem ncPosXOp_comm_kinMomXOp_ne {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B)
    (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0) (hr : r ≠ 1) :
    ⁅ncPosXOp r ħ ϑ, kinMomXOp r e ħ ϑ B⁆ ≠ (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosXOp_comm_kinMomXOp hħ hdisc]
  exact smul_one_ne_of_coeff_ne (one_add_div_mul_i_hbar_ne hħ
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (sub_ne_zero.mpr hr.symm)) he) hϑ) hB)
    (ncDenom_ne_zero hħ))

/-- Strict non-canonical commutator `(1.5)` for `y`: `[Ŷ^r, Π̂^r_y] ≠ i ħ 1` whenever
`0 < ħ`, `0 ≤ ncDisc`, `e ≠ 0`, `ϑ ≠ 0`, `B ≠ 0`, and `r ≠ 0`. -/
theorem ncPosYOp_comm_kinMomYOp_ne {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B)
    (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) :
    ⁅ncPosYOp r ħ ϑ, kinMomYOp r e ħ ϑ B⁆ ≠ (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosYOp_comm_kinMomYOp hħ hdisc]
  exact smul_one_ne_of_coeff_ne (one_add_div_mul_i_hbar_ne hħ
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) he) hϑ) hB)
    (ncDenom_ne_zero hħ))

/-- Boundary equality for `(1.5)` in the `r = 1` Landau gauge: `[X̂^1, Π̂^1_x] = i ħ 1`. -/
theorem ncPosXOp_comm_kinMomXOp_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    ⁅ncPosXOp 1 ħ ϑ, kinMomXOp 1 e ħ ϑ B⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosXOp_comm_kinMomXOp hħ (by rw [ncDisc_one]; exact sq_nonneg ħ)]
  simp

/-- Boundary equality for `(1.5)` in the `r = 0` Landau gauge: `[Ŷ^0, Π̂^0_y] = i ħ 1`. -/
theorem ncPosYOp_comm_kinMomYOp_zero {e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    ⁅ncPosYOp 0 ħ ϑ, kinMomYOp 0 e ħ ϑ B⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [ncPosYOp_comm_kinMomYOp hħ (by rw [ncDisc_zero]; exact sq_nonneg ħ)]
  simp

/-- Noncommutative field-strength consistency equation `(2.14)`:
`[∂_x, Â^r_y] - [∂_y, Â^r_x] - (i e / ħ) [Â^r_x, Â^r_y] = B 1`. -/
theorem ncGaugeOp_curvature_eq {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    ⁅partialXOp, ncGaugeOpY r e ħ ϑ B⁆ - ⁅partialYOp, ncGaugeOpX r e ħ ϑ B⁆ -
        (Complex.I * (e : ℂ) / (ħ : ℂ)) • ⁅ncGaugeOpX r e ħ ϑ B, ncGaugeOpY r e ħ ϑ B⁆ =
      (B : ℂ) • 1 := by
  rw [ncGaugeOpX_def, ncGaugeOpY_def]
  simp only [bracket_smul_left, bracket_smul_right]
  have hpx : ⁅partialXOp, ncPosXOp r ħ ϑ⁆ = 1 := by
    rw [ncPosXOp_def, bracket_add_right, bracket_smul_right, partialXOp_comm_posXOp, momYOp_def,
      bracket_smul_right, partialXOp_comm_partialYOp, smul_zero, smul_zero, add_zero]
  have hpy : ⁅partialYOp, ncPosYOp r ħ ϑ⁆ = 1 := by
    rw [ncPosYOp_def, bracket_add_right, bracket_smul_right, partialYOp_comm_posYOp, momXOp_def,
      bracket_smul_right, bracket_swap partialYOp partialXOp, partialXOp_comm_partialYOp,
      neg_zero, smul_zero, smul_zero, add_zero]
  rw [hpx, hpy, bracket_swap (ncPosYOp r ħ ϑ) (ncPosXOp r ħ ϑ), ncPosXOp_comm_ncPosYOp hħ.ne']
  have hB := magField_eq_mul_bBar hħ.ne' hdisc (ncDenom_ne_zero hħ)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  trans (((ncFieldCoeffY r e ħ ϑ B : ℂ) - (ncFieldCoeffX r e ħ ϑ B : ℂ) +
      (Complex.I * (e : ℂ) / (ħ : ℂ)) * ((ncFieldCoeffX r e ħ ϑ B : ℂ) *
        ((ncFieldCoeffY r e ħ ϑ B : ℂ) * (Complex.I * (ϑ : ℂ))))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [smul_neg, smul_smul]; module
  · congr 1
    rw [ncFieldCoeffX_eq_mul_bBar, ncFieldCoeffY_eq_mul_bBar]
    calc
      ((r * bBar r e ħ ϑ B : ℝ) : ℂ) - ((r - 1) * bBar r e ħ ϑ B : ℝ) +
          Complex.I * (e : ℂ) / (ħ : ℂ) *
            (((r - 1) * bBar r e ħ ϑ B : ℝ) *
              (((r * bBar r e ħ ϑ B : ℝ) : ℂ) * (Complex.I * (ϑ : ℂ)))) =
          (((1 - r * (r - 1) * e * ϑ * bBar r e ħ ϑ B / ħ) * bBar r e ħ ϑ B : ℝ) : ℂ) := by
            push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
      _ = (B : ℂ) := by rw [← hB]

end MinimalCouplingAndConsistency

section GaugeSpecializations

/-- Symmetric gauge `r = 1/2` expression `(2.11)` for `ncGaugeOpX`. -/
theorem ncGaugeOpX_half (e ħ ϑ B : ℝ) :
    ncGaugeOpX (1 / 2) e ħ ϑ B =
      ((-ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) : ℝ) : ℂ) • ncPosYOp (1 / 2) ħ ϑ := by
  rw [ncGaugeOpX_def, ncFieldCoeffX_def, ncDenom_def, ncDisc_half]; congr 2; ring

/-- Symmetric gauge `r = 1/2` expression `(2.11)` for `ncGaugeOpY`. -/
theorem ncGaugeOpY_half (e ħ ϑ B : ℝ) :
    ncGaugeOpY (1 / 2) e ħ ϑ B =
      ((ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) : ℝ) : ℂ) • ncPosXOp (1 / 2) ħ ϑ := by
  rw [ncGaugeOpY_def, ncFieldCoeffY_def, ncDenom_def, ncDisc_half]; congr 2; ring

/-- Landau gauge `r = 1` expression `(2.11)` for `ncGaugeOpX` whenever `0 < ħ`. -/
theorem ncGaugeOpX_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) : ncGaugeOpX 1 e ħ ϑ B = 0 := by
  rw [ncGaugeOpX_def, (ncFieldCoeff_one hħ).1]; simp

/-- Landau gauge `r = 1` expression `(2.11)` for `ncGaugeOpY` whenever `0 < ħ`. -/
theorem ncGaugeOpY_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) : ncGaugeOpY 1 e ħ ϑ B = (B : ℂ) • posXOp := by
  rw [ncGaugeOpY_def, (ncFieldCoeff_one hħ).2, ncPosXOp_def]; simp

/-- Landau gauge `r = 1` noncommutative `x`-position `(2.12)`: `X̂^1 = x̂`. -/
theorem ncPosXOp_one (ħ ϑ : ℝ) : ncPosXOp 1 ħ ϑ = posXOp := by
  rw [ncPosXOp_def]; simp

/-- Landau gauge `r = 1` noncommutative `y`-position `(2.12)`: `Ŷ^1 = ŷ + (ϑ / ħ) p̂_x`. -/
theorem ncPosYOp_one (ħ ϑ : ℝ) : ncPosYOp 1 ħ ϑ = posYOp + ((ϑ / ħ : ℝ) : ℂ) • momXOp ħ := by
  rw [ncPosYOp_def]; simp

/-- Landau gauge `r = 1` kinetic `x`-momentum `(2.12)`: `Π̂^1_x = p̂_x`. -/
theorem kinMomXOp_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) : kinMomXOp 1 e ħ ϑ B = momXOp ħ := by
  rw [kinMomXOp_def, ncGaugeOpX_one hħ]; simp

/-- Landau gauge `r = 1` kinetic `y`-momentum `(2.12)`: `Π̂^1_y = -e B x̂ + p̂_y`. -/
theorem kinMomYOp_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    kinMomYOp 1 e ħ ϑ B = -((e * B : ℝ) : ℂ) • posXOp + momYOp ħ := by
  rw [kinMomYOp_def, ncGaugeOpY_one hħ, smul_smul, sub_eq_neg_add, neg_smul]; push_cast; rfl

/-- Symmetric gauge `r = 1/2` noncommutative `x`-position `(2.13)`. -/
theorem ncPosXOp_half (ħ ϑ : ℝ) :
    ncPosXOp (1 / 2) ħ ϑ = posXOp - ((ϑ / (2 * ħ) : ℝ) : ℂ) • momYOp ħ := by
  rw [ncPosXOp_def, show ((1 / 2 - 1) * ϑ / ħ : ℝ) = -(ϑ / (2 * ħ)) by ring]
  push_cast; rw [neg_smul, sub_eq_add_neg]

/-- Symmetric gauge `r = 1/2` noncommutative `y`-position `(2.13)`. -/
theorem ncPosYOp_half (ħ ϑ : ℝ) :
    ncPosYOp (1 / 2) ħ ϑ = posYOp + ((ϑ / (2 * ħ) : ℝ) : ℂ) • momXOp ħ := by
  rw [ncPosYOp_def, show (1 / 2 * ϑ / ħ : ℝ) = ϑ / (2 * ħ) by ring]

/-- Symmetric gauge `r = 1/2` kinetic `x`-momentum `(2.13)` whenever `ħ ≠ 0`. -/
theorem kinMomXOp_half {e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomXOp (1 / 2) e ħ ϑ B =
      ((e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) : ℝ) : ℂ) • posYOp +
        ((1 + e * ϑ * B / (2 * (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B))) : ℝ) : ℂ) • momXOp ħ := by
  rw [kinMomXOp_eq hħ, ncMomCoeffX_def, lambdaBar_def, ncDenom_def, ncDisc_half]
  rw [show 2 * (1 - 1 / 2 : ℝ) * e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) =
      e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) by ring]
  rw [show 1 + 2 * (1 / 2) * (1 - 1 / 2) * e * ϑ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) =
      1 + e * ϑ * B / (2 * (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B))) by
    simp only [div_eq_mul_inv, mul_inv]; ring]

/-- Symmetric gauge `r = 1/2` kinetic `y`-momentum `(2.13)` whenever `ħ ≠ 0`. -/
theorem kinMomYOp_half {e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    kinMomYOp (1 / 2) e ħ ϑ B =
      ((-e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) : ℝ) : ℂ) • posXOp +
        ((1 + e * ϑ * B / (2 * (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B))) : ℝ) : ℂ) • momYOp ħ := by
  rw [kinMomYOp_eq hħ, ncMomCoeffY_def, lambdaBar_def, ncDenom_def, ncDisc_half]
  rw [show -2 * (1 / 2 : ℝ) * e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) =
      -e * ħ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) by ring]
  rw [show 1 + 2 * (1 / 2) * (1 - 1 / 2) * e * ϑ * B / (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)) =
      1 + e * ϑ * B / (2 * (ħ + Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B))) by
    simp only [div_eq_mul_inv, mul_inv]; ring]

end GaugeSpecializations

section NaiveMinimalPrescription

/-- Naive gauge-field `x`-component `(r - 1) B Ŷ^r` from `(1.6)`. -/
noncomputable def naiveGaugeOpX (r ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (((r - 1) * B : ℝ) : ℂ) • ncPosYOp r ħ ϑ

theorem naiveGaugeOpX_def (r ħ ϑ B : ℝ) :
    naiveGaugeOpX r ħ ϑ B = (((r - 1) * B : ℝ) : ℂ) • ncPosYOp r ħ ϑ := rfl

theorem naiveGaugeOpX_apply (r ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    naiveGaugeOpX r ħ ϑ B ψ p = (((r - 1) * B : ℝ) : ℂ) * ncPosYOp r ħ ϑ ψ p := by
  simp only [naiveGaugeOpX_def, smul_apply, smul_eq_mul]

/-- Naive gauge-field `y`-component `r B X̂^r` from `(1.6)`. -/
noncomputable def naiveGaugeOpY (r ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ((r * B : ℝ) : ℂ) • ncPosXOp r ħ ϑ

theorem naiveGaugeOpY_def (r ħ ϑ B : ℝ) :
    naiveGaugeOpY r ħ ϑ B = ((r * B : ℝ) : ℂ) • ncPosXOp r ħ ϑ := rfl

theorem naiveGaugeOpY_apply (r ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    naiveGaugeOpY r ħ ϑ B ψ p = ((r * B : ℝ) : ℂ) * ncPosXOp r ħ ϑ ψ p := by
  simp only [naiveGaugeOpY_def, smul_apply, smul_eq_mul]

/-- Naive kinetic `x`-momentum `p̂_x - e Â^{r,naive}_x` from `(1.6)`. -/
noncomputable def naiveKinMomXOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momXOp ħ - (e : ℂ) • naiveGaugeOpX r ħ ϑ B

theorem naiveKinMomXOp_def (r e ħ ϑ B : ℝ) :
    naiveKinMomXOp r e ħ ϑ B = momXOp ħ - (e : ℂ) • naiveGaugeOpX r ħ ϑ B := rfl

theorem naiveKinMomXOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    naiveKinMomXOp r e ħ ϑ B ψ p = momXOp ħ ψ p - (e : ℂ) * naiveGaugeOpX r ħ ϑ B ψ p := by
  simp only [naiveKinMomXOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Naive kinetic `y`-momentum `p̂_y - e Â^{r,naive}_y` from `(1.6)`. -/
noncomputable def naiveKinMomYOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momYOp ħ - (e : ℂ) • naiveGaugeOpY r ħ ϑ B

theorem naiveKinMomYOp_def (r e ħ ϑ B : ℝ) :
    naiveKinMomYOp r e ħ ϑ B = momYOp ħ - (e : ℂ) • naiveGaugeOpY r ħ ϑ B := rfl

theorem naiveKinMomYOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    naiveKinMomYOp r e ħ ϑ B ψ p = momYOp ħ ψ p - (e : ℂ) * naiveGaugeOpY r ħ ϑ B ψ p := by
  simp only [naiveKinMomYOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Commutator `(1.7)` for the naive minimal coupling prescription:
`[Π̂^{r,naive}_x, Π̂^{r,naive}_y] = i e ħ B (1 - e r (r - 1) ϑ B / ħ) 1`. -/
theorem naiveKinMomXOp_comm_naiveKinMomYOp {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    ⁅naiveKinMomXOp r e ħ ϑ B, naiveKinMomYOp r e ħ ϑ B⁆ =
      (Complex.I * ((e * ħ * B * (1 - e * r * (r - 1) * ϑ * B / ħ) : ℝ) : ℂ)) • 1 := by
  rw [naiveKinMomXOp_def, naiveKinMomYOp_def, naiveGaugeOpX_def, naiveGaugeOpY_def]
  simp only [bracket_sub_left, bracket_sub_right, bracket_smul_left, bracket_smul_right]
  rw [momXOp_comm_momYOp, bracket_swap (momXOp ħ) (ncPosXOp r ħ ϑ), ncPosXOp_comm_momXOp,
    ncPosYOp_comm_momYOp, bracket_swap (ncPosYOp r ħ ϑ) (ncPosXOp r ħ ϑ),
    ncPosXOp_comm_ncPosYOp hħ]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  trans ((((e : ℂ) * ((r * B : ℝ) : ℂ) * (Complex.I * (ħ : ℂ)) -
      (e : ℂ) * (((r - 1) * B : ℝ) : ℂ) * (Complex.I * (ħ : ℂ)) -
      (e : ℂ) * (((r - 1) * B : ℝ) : ℂ) *
        ((e : ℂ) * ((r * B : ℝ) : ℂ) * (Complex.I * (ϑ : ℂ))))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [zero_sub, smul_neg, smul_smul]; module
  · congr 1; push_cast; field_simp; ring

/-- Gauge dependence of the naive minimal prescription: the commutator at `r = 1/2` differs from
that at `r = 1` whenever `e ≠ 0`, `ħ ≠ 0`, `ϑ ≠ 0`, and `B ≠ 0`. -/
theorem naiveKinMom_comm_half_ne_one {e ħ ϑ B : ℝ}
    (he : e ≠ 0) (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0) :
    ⁅naiveKinMomXOp (1 / 2) e ħ ϑ B, naiveKinMomYOp (1 / 2) e ħ ϑ B⁆ ≠
      ⁅naiveKinMomXOp 1 e ħ ϑ B, naiveKinMomYOp 1 e ħ ϑ B⁆ := by
  rw [naiveKinMomXOp_comm_naiveKinMomYOp hħ, naiveKinMomXOp_comm_naiveKinMomYOp hħ]
  refine smul_one_ne_of_coeff_ne ?_
  intro heq
  have hreal : e * ħ * B * (1 - e * (1 / 2) * (1 / 2 - 1) * ϑ * B / ħ) =
      e * ħ * B * (1 - e * 1 * (1 - 1) * ϑ * B / ħ) :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by simpa using heq))
  have hdiff : e ^ 2 * ϑ * B ^ 2 / 4 = 0 := by
    have hcalc : e * ħ * B * (1 - e * (1 / 2) * (1 / 2 - 1) * ϑ * B / ħ) -
        e * ħ * B * (1 - e * 1 * (1 - 1) * ϑ * B / ħ) = e ^ 2 * ϑ * B ^ 2 / 4 := by
      field_simp; ring
    linarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hϑ) (pow_ne_zero 2 hB))
    (by norm_num) hdiff

end NaiveMinimalPrescription

section DeformedLandauHamiltonian

/-- Commutative-coordinate gauge operator `A^{nc}_x = ncFieldCoeffX · ŷ` from `(3.3)–(3.4)`. -/
noncomputable def commGaugeOpX (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (ncFieldCoeffX r e ħ ϑ B : ℂ) • posYOp

theorem commGaugeOpX_def (r e ħ ϑ B : ℝ) :
    commGaugeOpX r e ħ ϑ B = (ncFieldCoeffX r e ħ ϑ B : ℂ) • posYOp := rfl

theorem commGaugeOpX_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    commGaugeOpX r e ħ ϑ B ψ p = (ncFieldCoeffX r e ħ ϑ B : ℂ) * ((p 1 : ℂ) * ψ p) := by
  simp only [commGaugeOpX_def, smul_apply, smul_eq_mul, posYOp_apply]

/-- Commutative-coordinate gauge operator `A^{nc}_y = ncFieldCoeffY · x̂` from `(3.3)–(3.4)`. -/
noncomputable def commGaugeOpY (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  (ncFieldCoeffY r e ħ ϑ B : ℂ) • posXOp

theorem commGaugeOpY_def (r e ħ ϑ B : ℝ) :
    commGaugeOpY r e ħ ϑ B = (ncFieldCoeffY r e ħ ϑ B : ℂ) • posXOp := rfl

theorem commGaugeOpY_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    commGaugeOpY r e ħ ϑ B ψ p = (ncFieldCoeffY r e ħ ϑ B : ℂ) * ((p 0 : ℂ) * ψ p) := by
  simp only [commGaugeOpY_def, smul_apply, smul_eq_mul, posXOp_apply]

/-- Deformed kinetic `x`-momentum `p̂_x - e_* A^{nc}_x` from `(3.16)` and `(3.19)`. -/
noncomputable def deformedMomXOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momXOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpX r e ħ ϑ B

theorem deformedMomXOp_def (r e ħ ϑ B : ℝ) :
    deformedMomXOp r e ħ ϑ B = momXOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpX r e ħ ϑ B := rfl

theorem deformedMomXOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    deformedMomXOp r e ħ ϑ B ψ p =
      momXOp ħ ψ p - (effCharge r e ħ ϑ B : ℂ) * commGaugeOpX r e ħ ϑ B ψ p := by
  simp only [deformedMomXOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Deformed kinetic `y`-momentum `p̂_y - e_* A^{nc}_y` from `(3.18)` and `(3.19)`. -/
noncomputable def deformedMomYOp (r e ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momYOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpY r e ħ ϑ B

theorem deformedMomYOp_def (r e ħ ϑ B : ℝ) :
    deformedMomYOp r e ħ ϑ B = momYOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpY r e ħ ϑ B := rfl

theorem deformedMomYOp_apply (r e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    deformedMomYOp r e ħ ϑ B ψ p =
      momYOp ħ ψ p - (effCharge r e ħ ϑ B : ℂ) * commGaugeOpY r e ħ ϑ B ψ p := by
  simp only [deformedMomYOp_def, sub_apply, smul_apply, smul_eq_mul]

/-- Noncommutative Landau Hamiltonian `(3.11)`–`(3.12)` on `𝓢(Plane2D, ℂ)`:
`Ĥ^r = (1 / (2m)) (Π̂^r_x ∘ Π̂^r_x + Π̂^r_y ∘ Π̂^r_y)`. -/
noncomputable def landauSchwartzOp (r mass e ħ ϑ B : ℝ) :
    𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ((1 / (2 * mass) : ℝ) : ℂ) •
    ((kinMomXOp r e ħ ϑ B).comp (kinMomXOp r e ħ ϑ B) +
      (kinMomYOp r e ħ ϑ B).comp (kinMomYOp r e ħ ϑ B))

theorem landauSchwartzOp_def (r mass e ħ ϑ B : ℝ) :
    landauSchwartzOp r mass e ħ ϑ B =
      ((1 / (2 * mass) : ℝ) : ℂ) •
        ((kinMomXOp r e ħ ϑ B).comp (kinMomXOp r e ħ ϑ B) +
          (kinMomYOp r e ħ ϑ B).comp (kinMomYOp r e ħ ϑ B)) := rfl

theorem landauSchwartzOp_apply (r mass e ħ ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    landauSchwartzOp r mass e ħ ϑ B ψ p =
      ((1 / (2 * mass) : ℝ) : ℂ) *
        (kinMomXOp r e ħ ϑ B (kinMomXOp r e ħ ϑ B ψ) p +
          kinMomYOp r e ħ ϑ B (kinMomYOp r e ħ ϑ B ψ) p) := by
  simp only [landauSchwartzOp_def, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]

/-- Renormalized factorization `(3.13)`–`(3.15)` of `kinMomXOp`:
`Π̂^r_x = \bar{\Lambda}(r) (p̂_x - e_* A^{nc}_x)`. -/
theorem kinMomXOp_eq_lambdaBar_smul {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    kinMomXOp r e ħ ϑ B =
      (lambdaBar r e ħ ϑ B : ℂ) •
        (momXOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpX r e ħ ϑ B) := by
  rw [kinMomXOp_eq hħ.ne', commGaugeOpX_def, smul_sub, smul_smul, smul_smul, add_comm,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  have hlam : lambdaBar r e ħ ϑ B ≠ 0 := lambdaBar_ne_zero hħ hdisc
  have hr : ncMomCoeffX r e ħ ϑ B =
      -(lambdaBar r e ħ ϑ B * effCharge r e ħ ϑ B * ncFieldCoeffX r e ħ ϑ B) := by
    rw [ncMomCoeffX_eq_neg_mul_ncFieldCoeffX, effCharge_def]; field_simp
  exact_mod_cast hr

/-- Renormalized factorization `(3.13)`–`(3.15)` of `kinMomYOp`:
`Π̂^r_y = \bar{\Lambda}(r) (p̂_y - e_* A^{nc}_y)`. -/
theorem kinMomYOp_eq_lambdaBar_smul {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    kinMomYOp r e ħ ϑ B =
      (lambdaBar r e ħ ϑ B : ℂ) •
        (momYOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpY r e ħ ϑ B) := by
  rw [kinMomYOp_eq hħ.ne', commGaugeOpY_def, smul_sub, smul_smul, smul_smul, add_comm,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  have hlam : lambdaBar r e ħ ϑ B ≠ 0 := lambdaBar_ne_zero hħ hdisc
  have hr : ncMomCoeffY r e ħ ϑ B =
      -(lambdaBar r e ħ ϑ B * effCharge r e ħ ϑ B * ncFieldCoeffY r e ħ ϑ B) := by
    rw [ncMomCoeffY_eq_neg_mul_ncFieldCoeffY, effCharge_def]; field_simp
  exact_mod_cast hr

private lemma mass_coeff_eq_effMass_coeff {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hmass : mass ≠ 0) :
    ((1 / (2 * mass) : ℝ) : ℂ) * (lambdaBar r e ħ ϑ B : ℂ) * (lambdaBar r e ħ ϑ B : ℂ) =
      ((1 / (2 * effMass r mass e ħ ϑ B) : ℝ) : ℂ) := by
  have hlam : lambdaBar r e ħ ϑ B ≠ 0 := lambdaBar_ne_zero hħ hdisc
  have hr : 1 / (2 * mass) * lambdaBar r e ħ ϑ B * lambdaBar r e ħ ϑ B =
      1 / (2 * effMass r mass e ħ ϑ B) := by
    rw [effMass_def]; field_simp [hmass, hlam]
  exact_mod_cast hr

/-- Renormalized `x`-kinetic summand `(3.16)` in `landauSchwartzOp`. -/
theorem kinMomXOp_sq_eq_deformed {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hmass : mass ≠ 0) :
    ((1 / (2 * mass) : ℝ) : ℂ) • (kinMomXOp r e ħ ϑ B).comp (kinMomXOp r e ħ ϑ B) =
      ((1 / (2 * effMass r mass e ħ ϑ B) : ℝ) : ℂ) •
        (deformedMomXOp r e ħ ϑ B).comp (deformedMomXOp r e ħ ϑ B) := by
  rw [kinMomXOp_eq_lambdaBar_smul hħ hdisc, ← deformedMomXOp_def,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, smul_smul,
    mass_coeff_eq_effMass_coeff hħ hdisc hmass]

/-- Renormalized `y`-kinetic summand `(3.18)` in `landauSchwartzOp`. -/
theorem kinMomYOp_sq_eq_deformed {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hmass : mass ≠ 0) :
    ((1 / (2 * mass) : ℝ) : ℂ) • (kinMomYOp r e ħ ϑ B).comp (kinMomYOp r e ħ ϑ B) =
      ((1 / (2 * effMass r mass e ħ ϑ B) : ℝ) : ℂ) •
        (deformedMomYOp r e ħ ϑ B).comp (deformedMomYOp r e ħ ϑ B) := by
  rw [kinMomYOp_eq_lambdaBar_smul hħ hdisc, ← deformedMomYOp_def,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, smul_smul,
    mass_coeff_eq_effMass_coeff hħ hdisc hmass]

/-- Deformed Landau Hamiltonian identity `(3.19)`:
`Ĥ^r = (1 / (2 m_*)) ((p̂_x - e_* A^{nc}_x)^2 + (p̂_y - e_* A^{nc}_y)^2)`. -/
theorem landauSchwartzOp_eq_deformed {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hmass : mass ≠ 0) :
    landauSchwartzOp r mass e ħ ϑ B =
      ((1 / (2 * effMass r mass e ħ ϑ B) : ℝ) : ℂ) •
        ((deformedMomXOp r e ħ ϑ B).comp (deformedMomXOp r e ħ ϑ B) +
          (deformedMomYOp r e ħ ϑ B).comp (deformedMomYOp r e ħ ϑ B)) := by
  rw [landauSchwartzOp_def, smul_add, kinMomXOp_sq_eq_deformed hħ hdisc hmass,
    kinMomYOp_sq_eq_deformed hħ hdisc hmass, ← smul_add]

/-- Commutator of the deformed kinetic momenta `[p̂_x - e_* A^{nc}_x, p̂_y - e_* A^{nc}_y]` equals
`i e_* ħ B̄ 1`. -/
theorem deformedMomXOp_comm_deformedMomYOp (r e ħ ϑ B : ℝ) :
    ⁅deformedMomXOp r e ħ ϑ B, deformedMomYOp r e ħ ϑ B⁆ =
      (Complex.I * ((effCharge r e ħ ϑ B * ħ * bBar r e ħ ϑ B : ℝ) : ℂ)) • 1 := by
  rw [deformedMomXOp_def, deformedMomYOp_def, commGaugeOpX_def, commGaugeOpY_def]
  simp only [bracket_sub_left, bracket_sub_right, bracket_smul_left, bracket_smul_right]
  rw [momXOp_comm_momYOp, bracket_swap (momXOp ħ) posXOp, posXOp_comm_momXOp,
    posYOp_comm_momYOp, bracket_swap posYOp posXOp, posXOp_comm_posYOp]
  trans (((effCharge r e ħ ϑ B : ℂ) * (ncFieldCoeffY r e ħ ϑ B : ℂ) * (Complex.I * (ħ : ℂ)) -
      (effCharge r e ħ ϑ B : ℂ) * (ncFieldCoeffX r e ħ ϑ B : ℂ) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [zero_sub, neg_zero, smul_zero, sub_zero, smul_neg, smul_smul]; module
  · congr 1
    rw [ncFieldCoeffX_eq_mul_bBar, ncFieldCoeffY_eq_mul_bBar]
    push_cast; ring

end DeformedLandauHamiltonian

section FormalSelfAdjointness

private def IsSchwartzSymm (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) : Prop :=
  ∀ f g : 𝓢(Plane2D, ℂ), ⟪(T f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (T g).toLp 2⟫_ℂ

private lemma isSchwartzSymm_add {T₁ T₂ : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h₁ : IsSchwartzSymm T₁) (h₂ : IsSchwartzSymm T₂) : IsSchwartzSymm (T₁ + T₂) := by
  intro f g
  have hadd (u : 𝓢(Plane2D, ℂ)) :
      ((T₁ + T₂) u).toLp 2 (volume : Measure Plane2D) =
        (T₁ u).toLp 2 (volume : Measure Plane2D) + (T₂ u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [hadd f, hadd g, inner_add_left, inner_add_right, h₁ f g, h₂ f g]

private lemma isSchwartzSymm_sub {T₁ T₂ : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h₁ : IsSchwartzSymm T₁) (h₂ : IsSchwartzSymm T₂) : IsSchwartzSymm (T₁ - T₂) := by
  intro f g
  have hsub (u : 𝓢(Plane2D, ℂ)) :
      ((T₁ - T₂) u).toLp 2 (volume : Measure Plane2D) =
        (T₁ u).toLp 2 (volume : Measure Plane2D) - (T₂ u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [hsub f, hsub g, inner_sub_left, inner_sub_right, h₁ f g, h₂ f g]

private lemma isSchwartzSymm_real_smul (c : ℝ) {T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h : IsSchwartzSymm T) : IsSchwartzSymm ((c : ℂ) • T) := by
  intro f g
  have hsmul (u : 𝓢(Plane2D, ℂ)) :
      (((c : ℂ) • T) u).toLp 2 (volume : Measure Plane2D) =
        (c : ℂ) • (T u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [hsmul f, hsmul g, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h f g]

private lemma isSchwartzSymm_comp_self {T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h : IsSchwartzSymm T) : IsSchwartzSymm (T.comp T) := by
  intro f g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h (T f) g, h f (T g)]

private lemma isSchwartzSymm_coord (i : Fin 2) :
    IsSchwartzSymm (SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ (p i : ℂ))) := by
  intro f g
  rw [SchwartzMap.inner_toL2_toL2_eq _ g volume, SchwartzMap.inner_toL2_toL2_eq f _ volume]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [RCLike.inner_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord i),
    smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private lemma isSchwartzSymm_neg_i_lineDerivOp (v : Plane2D) (ħ : ℝ) :
    IsSchwartzSymm ((-Complex.I * (ħ : ℂ)) • LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) v) := by
  intro f g
  rw [SchwartzMap.inner_toL2_toL2_eq _ g volume, SchwartzMap.inner_toL2_toL2_eq f _ volume]
  let fConj : 𝓢(Plane2D, ℂ) := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfConj (p : Plane2D) : fConj p = conj (f p) := rfl
  have hderivConj (p : Plane2D) : conj (∂_{v} f p) = ∂_{v} fConj p := by
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∂_{v} f p) = _
    rw [← SchwartzMap.postcompCLM_apply (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∂_{v} f) p,
      ← TauCeti.lineDerivOp_postcompCLM]
  have hibp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Plane2D)) g fConj v
  have hleft :
      (∫ p : Plane2D,
          ⟪((-Complex.I * (ħ : ℂ)) • LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) v) f p, g p⟫_ℂ) =
        (Complex.I * (ħ : ℂ)) * ∫ p : Plane2D, g p * ∂_{v} fConj p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [RCLike.inner_apply, smul_apply, smul_eq_mul, LineDeriv.lineDerivOpCLM_apply,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, hderivConj p]
    ring
  have hright :
      (∫ p : Plane2D,
          ⟪f p, ((-Complex.I * (ħ : ℂ)) • LineDeriv.lineDerivOpCLM ℂ 𝓢(Plane2D, ℂ) v) g p⟫_ℂ) =
        -(Complex.I * (ħ : ℂ)) * ∫ p : Plane2D, ∂_{v} g p * fConj p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [RCLike.inner_apply, smul_apply, smul_eq_mul, LineDeriv.lineDerivOpCLM_apply,
      hfConj p]
    ring
  rw [hleft, hright, hibp]
  ring

/-- Formal symmetry of `posXOp` on `L²(Plane2D, ℂ)`. -/
theorem posXOp_inner_symm (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(posXOp f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (posXOp g).toLp 2⟫_ℂ :=
  isSchwartzSymm_coord 0 f g

/-- Formal symmetry of `posYOp` on `L²(Plane2D, ℂ)`. -/
theorem posYOp_inner_symm (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(posYOp f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (posYOp g).toLp 2⟫_ℂ :=
  isSchwartzSymm_coord 1 f g

/-- Formal symmetry of `momXOp ħ` on `L²(Plane2D, ℂ)`. -/
theorem momXOp_inner_symm (ħ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(momXOp ħ f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (momXOp ħ g).toLp 2⟫_ℂ :=
  isSchwartzSymm_neg_i_lineDerivOp eX ħ f g

/-- Formal symmetry of `momYOp ħ` on `L²(Plane2D, ℂ)`. -/
theorem momYOp_inner_symm (ħ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(momYOp ħ f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (momYOp ħ g).toLp 2⟫_ℂ :=
  isSchwartzSymm_neg_i_lineDerivOp eY ħ f g

/-- Formal symmetry of `ncPosXOp r ħ ϑ` on `L²(Plane2D, ℂ)`. -/
theorem ncPosXOp_inner_symm (r ħ ϑ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(ncPosXOp r ħ ϑ f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (ncPosXOp r ħ ϑ g).toLp 2⟫_ℂ :=
  isSchwartzSymm_add posXOp_inner_symm
    (isSchwartzSymm_real_smul ((r - 1) * ϑ / ħ) (momYOp_inner_symm ħ)) f g

/-- Formal symmetry of `ncPosYOp r ħ ϑ` on `L²(Plane2D, ℂ)`. -/
theorem ncPosYOp_inner_symm (r ħ ϑ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(ncPosYOp r ħ ϑ f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (ncPosYOp r ħ ϑ g).toLp 2⟫_ℂ :=
  isSchwartzSymm_add posYOp_inner_symm
    (isSchwartzSymm_real_smul (r * ϑ / ħ) (momXOp_inner_symm ħ)) f g

/-- Formal symmetry of `ncGaugeOpX r e ħ ϑ B` on `L²(Plane2D, ℂ)`. -/
theorem ncGaugeOpX_inner_symm (r e ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(ncGaugeOpX r e ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (ncGaugeOpX r e ħ ϑ B g).toLp 2⟫_ℂ :=
  isSchwartzSymm_real_smul (ncFieldCoeffX r e ħ ϑ B) (ncPosYOp_inner_symm r ħ ϑ) f g

/-- Formal symmetry of `ncGaugeOpY r e ħ ϑ B` on `L²(Plane2D, ℂ)`. -/
theorem ncGaugeOpY_inner_symm (r e ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(ncGaugeOpY r e ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (ncGaugeOpY r e ħ ϑ B g).toLp 2⟫_ℂ :=
  isSchwartzSymm_real_smul (ncFieldCoeffY r e ħ ϑ B) (ncPosXOp_inner_symm r ħ ϑ) f g

/-- Formal symmetry of `kinMomXOp r e ħ ϑ B` on `L²(Plane2D, ℂ)`. -/
theorem kinMomXOp_inner_symm (r e ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(kinMomXOp r e ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (kinMomXOp r e ħ ϑ B g).toLp 2⟫_ℂ :=
  isSchwartzSymm_sub (momXOp_inner_symm ħ)
    (isSchwartzSymm_real_smul e (ncGaugeOpX_inner_symm r e ħ ϑ B)) f g

/-- Formal symmetry of `kinMomYOp r e ħ ϑ B` on `L²(Plane2D, ℂ)`. -/
theorem kinMomYOp_inner_symm (r e ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(kinMomYOp r e ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (kinMomYOp r e ħ ϑ B g).toLp 2⟫_ℂ :=
  isSchwartzSymm_sub (momYOp_inner_symm ħ)
    (isSchwartzSymm_real_smul e (ncGaugeOpY_inner_symm r e ħ ϑ B)) f g

/-- Formal symmetry of `landauSchwartzOp r mass e ħ ϑ B` on `L²(Plane2D, ℂ)`. -/
theorem landauSchwartzOp_inner_symm (r mass e ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(landauSchwartzOp r mass e ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (landauSchwartzOp r mass e ħ ϑ B g).toLp 2⟫_ℂ :=
  isSchwartzSymm_real_smul (1 / (2 * mass))
    (isSchwartzSymm_add
      (isSchwartzSymm_comp_self (kinMomXOp_inner_symm r e ħ ϑ B))
      (isSchwartzSymm_comp_self (kinMomYOp_inner_symm r e ħ ϑ B))) f g

end FormalSelfAdjointness

section NonVacuity

/-- Quadratic energy expectation of `landauSchwartzOp` on a Schwartz function `f`. -/
theorem landauSchwartzOp_inner_self_eq (r mass e ħ ϑ B : ℝ) (f : 𝓢(Plane2D, ℂ)) :
    ⟪f.toLp 2, (landauSchwartzOp r mass e ħ ϑ B f).toLp 2⟫_ℂ =
      ((1 / (2 * mass) : ℝ) : ℂ) *
        ((‖(kinMomXOp r e ħ ϑ B f).toLp 2‖ ^ 2 +
          ‖(kinMomYOp r e ħ ϑ B f).toLp 2‖ ^ 2 : ℝ) : ℂ) := by
  have hsmul :
      (landauSchwartzOp r mass e ħ ϑ B f).toLp 2 (volume : Measure Plane2D) =
        ((1 / (2 * mass) : ℝ) : ℂ) •
          ((kinMomXOp r e ħ ϑ B (kinMomXOp r e ħ ϑ B f)).toLp 2 (volume : Measure Plane2D) +
            (kinMomYOp r e ħ ϑ B (kinMomYOp r e ħ ϑ B f)).toLp 2 (volume : Measure Plane2D)) := rfl
  rw [hsmul, inner_smul_right, inner_add_right,
    ← kinMomXOp_inner_symm r e ħ ϑ B f (kinMomXOp r e ħ ϑ B f),
    ← kinMomYOp_inner_symm r e ħ ϑ B f (kinMomYOp r e ħ ϑ B f),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Non-negativity of the real energy expectation `⟪f, Ĥ^r f⟫` whenever `0 < mass`. -/
theorem landauSchwartzOp_inner_self_nonneg {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (f : 𝓢(Plane2D, ℂ)) :
    0 ≤ (⟪f.toLp 2, (landauSchwartzOp r mass e ħ ϑ B f).toLp 2⟫_ℂ).re := by
  rw [landauSchwartzOp_inner_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- Nontrivial action of `[Π̂^r_x, Π̂^r_y]` on `SchwartzMap.hermitePiSchwartz 2 0`. -/
theorem kinMom_comm_hermitePiSchwartz_zero_ne_zero {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 := by
  rw [kinMomXOp_comm_kinMomYOp hħ hdisc]
  simp only [smul_apply, one_apply_eq_self, ne_eq, smul_eq_zero]
  push Not
  exact ⟨mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero he hħ.ne') hB)),
    SchwartzMap.hermitePiSchwartz_zero_ne_zero 2⟩

private lemma kinMom_hermitePiSchwartz_norm_sq_add_pos {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    0 < ‖(kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ ^ 2 +
      ‖(kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun heq0 ↦ ?_
  have hsum0 : ‖(kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ ^ 2 +
      ‖(kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ ^ 2 = 0 := heq0.symm
  have hxnorm : ‖(kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ = 0 := by
    nlinarith [sq_nonneg ‖(kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖,
      sq_nonneg ‖(kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖]
  have hynorm : ‖(kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖ = 0 := by
    nlinarith [sq_nonneg ‖(kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖,
      sq_nonneg ‖(kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2‖]
  have hx0 : kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0) = 0 :=
    SchwartzMap.injective_toLp 2 volume (by
      change (kinMomXOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2 =
        (0 : 𝓢(Plane2D, ℂ)).toLp 2
      have h0 : (0 : 𝓢(Plane2D, ℂ)).toLp 2 (volume : Measure Plane2D) = 0 := rfl
      rw [h0, norm_eq_zero.mp hxnorm])
  have hy0 : kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0) = 0 :=
    SchwartzMap.injective_toLp 2 volume (by
      change (kinMomYOp r e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2 =
        (0 : 𝓢(Plane2D, ℂ)).toLp 2
      have h0 : (0 : 𝓢(Plane2D, ℂ)).toLp 2 (volume : Measure Plane2D) = 0 := rfl
      rw [h0, norm_eq_zero.mp hynorm])
  have hcomm0 :
      ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ (SchwartzMap.hermitePiSchwartz 2 0) = 0 := by
    rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx0, hy0,
      map_zero, map_zero, sub_self]
  exact kinMom_comm_hermitePiSchwartz_zero_ne_zero hħ hdisc he hB hcomm0

/-- Strict positivity of the energy expectation on `SchwartzMap.hermitePiSchwartz 2 0`. -/
theorem landauSchwartzOp_inner_self_pos {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    0 < (⟪(SchwartzMap.hermitePiSchwartz 2 0).toLp 2,
      (landauSchwartzOp r mass e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2⟫_ℂ).re := by
  rw [landauSchwartzOp_inner_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (one_div_pos.mpr (mul_pos two_pos hmass))
    (kinMom_hermitePiSchwartz_norm_sq_add_pos hħ hdisc he hB)

/-- Nontrivial action of `landauSchwartzOp` on `SchwartzMap.hermitePiSchwartz 2 0`. -/
theorem landauSchwartzOp_hermitePiSchwartz_zero_ne_zero {r mass e ħ ϑ B : ℝ}
    (hmass : mass ≠ 0) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (he : e ≠ 0) (hB : B ≠ 0) :
    landauSchwartzOp r mass e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 := by
  intro hzero
  have hre : (⟪(SchwartzMap.hermitePiSchwartz 2 0).toLp 2,
      (landauSchwartzOp r mass e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2⟫_ℂ).re =
      0 := by
    rw [hzero]
    change (⟪(SchwartzMap.hermitePiSchwartz 2 0).toLp 2,
      (0 : Lp ℂ 2 (volume : Measure Plane2D))⟫_ℂ).re = 0
    simp
  rw [landauSchwartzOp_inner_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hm0 : (1 / (2 * mass) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hmass)
  exact (kinMom_hermitePiSchwartz_norm_sq_add_pos hħ hdisc he hB).ne'
    ((mul_eq_zero.mp hre).resolve_left hm0)

/-- Intended-domain non-vacuity witness showing that the symmetric-gauge noncommutative Landau
operators act nontrivially on `SchwartzMap.hermitePiSchwartz 2 0` with strictly positive energy
expectation and non-trivial commutator. -/
theorem exists_nondegenerate_schwartz_witness :
    ∃ r mass e ħ ϑ B : ℝ,
      r = 1 / 2 ∧ 0 < mass ∧ 0 < ħ ∧ e ≠ 0 ∧ ϑ ≠ 0 ∧ B ≠ 0 ∧
        0 < ncDisc r e ħ ϑ B ∧ lambdaBar r e ħ ϑ B ≠ 1 ∧
        ⁅kinMomXOp r e ħ ϑ B, kinMomYOp r e ħ ϑ B⁆ (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 ∧
        landauSchwartzOp r mass e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 ∧
        0 < (⟪(SchwartzMap.hermitePiSchwartz 2 0).toLp 2,
          (landauSchwartzOp r mass e ħ ϑ B (SchwartzMap.hermitePiSchwartz 2 0)).toLp 2⟫_ℂ).re := by
  have hdisc_pos : 0 < ncDisc (1 / 2) 1 1 1 3 := by rw [ncDisc_half]; norm_num
  have hlam_ne : lambdaBar (1 / 2) 1 1 1 3 ≠ 1 := by
    rw [lambdaBar_def, ncDenom_def, ncDisc_half]
    have hsq : Real.sqrt (1 ^ 2 + 1 * 1 * 1 * 3) = 2 := by
      rw [show (1 : ℝ) ^ 2 + 1 * 1 * 1 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hcomm_ne := kinMom_comm_hermitePiSchwartz_zero_ne_zero
    (r := 1 / 2) (e := 1) (ħ := 1) (ϑ := 1) (B := 3)
    one_pos hdisc_pos.le one_ne_zero (by norm_num)
  have hham_ne := landauSchwartzOp_hermitePiSchwartz_zero_ne_zero
    (r := 1 / 2) (mass := 1) (e := 1) (ħ := 1) (ϑ := 1) (B := 3)
    one_ne_zero one_pos hdisc_pos.le one_ne_zero (by norm_num)
  have hpos := landauSchwartzOp_inner_self_pos
    (r := 1 / 2) (mass := 1) (e := 1) (ħ := 1) (ϑ := 1) (B := 3)
    one_pos one_pos hdisc_pos.le one_ne_zero (by norm_num)
  exact ⟨1 / 2, 1, 1, 1, 1, 3, rfl, one_pos, one_pos, one_ne_zero, one_ne_zero,
    by norm_num, hdisc_pos, hlam_ne, hcomm_ne, hham_ne, hpos⟩

end NonVacuity

end Papers.arxiv_2211_07192
