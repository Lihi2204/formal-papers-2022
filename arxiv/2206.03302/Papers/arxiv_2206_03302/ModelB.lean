module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03302.Defs
public import Papers.arxiv_2206_03302.FieldEquations
public import Papers.arxiv_2206_03302.NoetherSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Model B: Normal Coordinates, Field Equations, and Errata

Formalizes the first half of Section 4.2 (`Model B`) of `arXiv:2206.03302v1`: the normal
coordinate transformation `(a, φ, ψ) ↔ (a, Ξ, ψ)` with `Ξ = φ a^{6/(3 + √(3(3 + 2 ω_BD)))}`
(annihilated by `\bar{X}_3`), the reduced point-like Lagrangian `modelBLagrangian`, equivalence of
the repaired Model B field equations with the Section 2 field equations and the vector
Euler–Lagrange equation of `jordanPowerLagrangian`, and Case-1 counterexamples for the literal
`κ`, constraint, `Ξ''`, and `a''` equations. (See `Papers/arxiv_2206_03302/ModelBSolutions.lean`
for `\tilde{I}_1`, the closed-form power-law solution, and acceleration analysis, and
`Papers/arxiv_2206_03302/NoetherSymmetries.lean` for `modelBSq`, `modelBGamma`, `modelBKappa`, and
`modelBKappaLiteral`.)

## Main declarations

* `Papers.arxiv_2206_03302.modelBCoord`, `Papers.arxiv_2206_03302.modelBInvCoord`,
  `Papers.arxiv_2206_03302.modelBLagrangian`: Normal coordinates and reduced Lagrangian.
* `Papers.arxiv_2206_03302.jordanPowerLagrangian_eq_modelBLagrangian`: Exact Lagrangian
  transformation identity.
* `Papers.arxiv_2206_03302.symX3Bar_annihilates_modelBXi`: Invariance of `Ξ = φ a^γ` under
  `\bar{X}_3`.
* `Papers.arxiv_2206_03302.modelBConstraintRepaired`,
  `Papers.arxiv_2206_03302.modelBXiEqRepaired`,
  `Papers.arxiv_2206_03302.modelBAEqRepaired`,
  `Papers.arxiv_2206_03302.modelBPsiEq`: Repaired Model B field equations.
* `Papers.arxiv_2206_03302.modelB_fieldEqs_iff_original`,
  `Papers.arxiv_2206_03302.modelB_eulerLagrange_of_fieldEqs`: Full equivalence with Section 2
  cosmological field equations and the vector Euler–Lagrange equation.
* `Papers.arxiv_2206_03302.erratum_modelB_kappa_literal_false`,
  `Papers.arxiv_2206_03302.erratum_modelBConstraint_literal_false`,
  `Papers.arxiv_2206_03302.erratum_modelBXiEq_literal_false`,
  `Papers.arxiv_2206_03302.erratum_modelBAEq_literal_false`: Case-1 field-equation errata.

## Source correspondence

* `main.tex`, Section 4.2 (`Model B`, lines 576–626):
  - Normal coordinates and Lagrangian (578–594): `modelBCoord`, `modelBInvCoord`,
    `modelBLagrangian`, `jordanPowerLagrangian_eq_modelBLagrangian`,
    `symX3Bar_annihilates_modelBXi`.
  - Field equations and `\label{s11}` (599–626): `modelBConstraintRepaired`,
    `modelBXiEqRepaired`, `modelBAEqRepaired`, `modelBPsiEq`, `modelB_fieldEqs_iff_original`,
    `modelB_eulerLagrange_of_fieldEqs`.

## Formalization Notes

* Section 4.2 (line 580): `κ_lit = √(3(3+2ω))/2 + 3/4` has `/2` instead of `/4` relative to
  line 591 (`erratum_modelB_kappa_literal_false`).
* Section 4.2 (line 603): Constraint has `+ V₀ Ξ^{(3+sq)/2}` instead of `- V₀ Ξ^{(3+sq)/2}`
  (`erratum_modelBConstraint_literal_false`).
* Section 4.2 (line 606): `Ξ''` equation omits the leading minus sign
  (`erratum_modelBXiEq_literal_false`).
* Section 4.2 (lines 613–626): `a''` equation omits the `ψ'` kinetic term, doubles the `V₀`
  coefficient, and has miscalculated `a' Ξ'/Ξ` and `a (Ξ'/Ξ)²` coefficients
  (`erratum_modelBAEq_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open Set
open scoped ContDiff Topology

/-! ### 1. Normal Coordinates and Model B Lagrangian -/

/-- Normal coordinate map `(a, φ, ψ) ↦ (a, φ a^γ, ψ)`. -/
def modelBCoord (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkConfig (q 0) (q 1 * q 0 ^ modelBGamma ωBD) (q 2)

lemma modelBCoord_def (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBCoord ωBD q = mkConfig (q 0) (q 1 * q 0 ^ modelBGamma ωBD) (q 2) := by
  rfl

@[simp]
lemma modelBCoord_zero (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBCoord ωBD q 0 = q 0 := by
  rw [modelBCoord_def, mkConfig_apply]
  rfl

@[simp]
lemma modelBCoord_one (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBCoord ωBD q 1 = q 1 * q 0 ^ modelBGamma ωBD := by
  rw [modelBCoord_def, mkConfig_apply]
  rfl

@[simp]
lemma modelBCoord_two (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBCoord ωBD q 2 = q 2 := by
  rw [modelBCoord_def, mkConfig_apply]
  rfl

/-- Inverse normal coordinate map `(a, Ξ, ψ) ↦ (a, Ξ a^{-γ}, ψ)`. -/
def modelBInvCoord (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkConfig (q 0) (q 1 * q 0 ^ (-modelBGamma ωBD)) (q 2)

lemma modelBInvCoord_def (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBInvCoord ωBD q = mkConfig (q 0) (q 1 * q 0 ^ (-modelBGamma ωBD)) (q 2) := by
  rfl

@[simp]
lemma modelBInvCoord_zero (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBInvCoord ωBD q 0 = q 0 := by
  rw [modelBInvCoord_def, mkConfig_apply]
  rfl

@[simp]
lemma modelBInvCoord_one (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBInvCoord ωBD q 1 = q 1 * q 0 ^ (-modelBGamma ωBD) := by
  rw [modelBInvCoord_def, mkConfig_apply]
  rfl

@[simp]
lemma modelBInvCoord_two (ωBD : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    modelBInvCoord ωBD q 2 = q 2 := by
  rw [modelBInvCoord_def, mkConfig_apply]
  rfl

/-- Right inverse property of `modelBCoord` and `modelBInvCoord` when `q 0 > 0`. -/
theorem modelBCoord_modelBInvCoord (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq0 : 0 < q 0) :
    modelBCoord ωBD (modelBInvCoord ωBD q) = q := by
  ext i
  fin_cases i
  · simp
  · simp only [Fin.isValue, Fin.mk_one, modelBCoord_one, modelBInvCoord_one, modelBInvCoord_zero]
    rw [mul_assoc, ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, mul_one]
  · simp

/-- Left inverse property of `modelBInvCoord` and `modelBCoord` when `q 0 > 0`. -/
theorem modelBInvCoord_modelBCoord (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq0 : 0 < q 0) :
    modelBInvCoord ωBD (modelBCoord ωBD q) = q := by
  ext i
  fin_cases i
  · simp
  · simp only [Fin.isValue, Fin.mk_one, modelBInvCoord_one, modelBCoord_one, modelBCoord_zero]
    rw [mul_assoc, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero, mul_one]
  · simp

/-- `modelBCoord` preserves `positiveConfigDomain`. -/
lemma modelBCoord_mem_positiveConfigDomain (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    modelBCoord ωBD q ∈ positiveConfigDomain := by
  rw [mem_positiveConfigDomain_iff] at hq ⊢
  exact ⟨by simp [hq.1], by simp [mul_pos hq.2 (Real.rpow_pos_of_pos hq.1 _)]⟩

/-- `modelBInvCoord` preserves `positiveConfigDomain`. -/
lemma modelBInvCoord_mem_positiveConfigDomain (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    modelBInvCoord ωBD q ∈ positiveConfigDomain := by
  rw [mem_positiveConfigDomain_iff] at hq ⊢
  exact ⟨by simp [hq.1], by simp [mul_pos hq.2 (Real.rpow_pos_of_pos hq.1 _)]⟩

/-- Reduced Model B point-like Lagrangian in normal coordinates `(a, Ξ, ψ)`. -/
def modelBLagrangian (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.1 0 ^ (2 - modelBGamma ωBD) *
      (modelBSq ωBD * x.2 0 * x.2 1 - (ωBD / 2) * (x.1 0 / x.1 1) * x.2 1 ^ 2) -
    (1 / 2 : ℝ) * F₀ ^ 2 * x.1 1 ^ ((3 + modelBSq ωBD) / 2) * x.2 2 ^ 2 +
    V₀ * x.1 1 ^ ((3 + modelBSq ωBD) / 2)

lemma modelBLagrangian_def (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    modelBLagrangian ωBD F₀ V₀ x =
      x.1 0 ^ (2 - modelBGamma ωBD) *
          (modelBSq ωBD * x.2 0 * x.2 1 - (ωBD / 2) * (x.1 0 / x.1 1) * x.2 1 ^ 2) -
        (1 / 2 : ℝ) * F₀ ^ 2 * x.1 1 ^ ((3 + modelBSq ωBD) / 2) * x.2 2 ^ 2 +
        V₀ * x.1 1 ^ ((3 + modelBSq ωBD) / 2) := by
  rfl

@[simp]
lemma modelBLagrangian_apply (ωBD F₀ V₀ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    modelBLagrangian ωBD F₀ V₀ (q, v) =
      q 0 ^ (2 - modelBGamma ωBD) *
          (modelBSq ωBD * v 0 * v 1 - (ωBD / 2) * (q 0 / q 1) * v 1 ^ 2) -
        (1 / 2 : ℝ) * F₀ ^ 2 * q 1 ^ ((3 + modelBSq ωBD) / 2) * v 2 ^ 2 +
        V₀ * q 1 ^ ((3 + modelBSq ωBD) / 2) := by
  rfl

/-- Exact Lagrangian transformation: pulling back `jordanPowerLagrangian` with
`κ = modelBKappa ωBD` and `λ = 2 κ` along `(a, Ξ, ψ) ↦ (a, Ξ a^{-γ}, ψ)` yields
`modelBLagrangian`. -/
theorem jordanPowerLagrangian_eq_modelBLagrangian (ωBD F₀ V₀ : ℝ)
    (hω : 0 < 3 + 2 * ωBD) {a Ξ ψ a' Ξ' ψ' : ℝ} (ha : 0 < a) (hΞ : 0 < Ξ) :
    jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (2 * modelBKappa ωBD)
        (modelBInvCoord ωBD (mkConfig a Ξ ψ),
          mkConfig a'
            (Ξ' * a ^ (-modelBGamma ωBD) -
              modelBGamma ωBD * Ξ * a ^ (-modelBGamma ωBD - 1) * a')
            ψ') =
      modelBLagrangian ωBD F₀ V₀ (mkConfig a Ξ ψ, mkConfig a' Ξ' ψ') := by
  set sq := modelBSq ωBD
  set γ := modelBGamma ωBD
  set κ := modelBKappa ωBD
  have hsq2 : sq ^ 2 = 3 * (3 + 2 * ωBD) := modelBSq_sq hω.le
  have h3sq : 3 + sq ≠ 0 := three_add_modelBSq_ne_zero ωBD
  have hγ : γ = 6 / (3 + sq) := modelBGamma_def ωBD
  have hκ : κ = sq / 4 + 3 / 4 := modelBKappa_def ωBD
  have h2κ : 2 * κ = (3 + sq) / 2 := by rw [hκ]; ring
  have hγ2κ : (-γ) * (2 * κ) = -3 := by
    rw [hγ, h2κ]
    field_simp [h3sq]
    ring
  have hpow_pot : (Ξ * a ^ (-γ)) ^ (2 * κ) = Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ) := by
    rw [Real.mul_rpow hΞ.le (Real.rpow_pos_of_pos ha _).le, ← Real.rpow_mul ha.le, hγ2κ, h2κ]
  have hpow_coup : (F₀ * (Ξ * a ^ (-γ)) ^ κ) ^ 2 =
      F₀ ^ 2 * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((Ξ * a ^ (-γ)) ^ κ) 2,
      ← Real.rpow_mul (mul_pos hΞ (Real.rpow_pos_of_pos ha _)).le, Nat.cast_ofNat,
      mul_comm κ 2, hpow_pot]
  have ha3_m3 : a ^ 3 * a ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_add ha]
    norm_num
  have ha_step1 : a * a ^ (-γ) = a ^ (1 - γ) := by
    calc a * a ^ (-γ) = a ^ (1 : ℝ) * a ^ (-γ) := by rw [Real.rpow_one]
      _ = a ^ (1 - γ) := by rw [← Real.rpow_add ha, sub_eq_add_neg]
  have ha_step2 : a ^ 2 * a ^ (-γ) = a ^ (2 - γ) := by
    calc a ^ 2 * a ^ (-γ) = a ^ ((2 : ℕ) : ℝ) * a ^ (-γ) := by rw [← Real.rpow_natCast a 2]
      _ = a ^ (2 - γ) := by rw [← Real.rpow_add ha, Nat.cast_ofNat, sub_eq_add_neg]
  have ha_step3 : a ^ 3 * (a ^ (-γ)) ^ 2 / a ^ (-γ) = a ^ (3 - γ) := by
    have hne : a ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    calc a ^ 3 * (a ^ (-γ)) ^ 2 / a ^ (-γ) = a ^ ((3 : ℕ) : ℝ) * a ^ (-γ) := by
          rw [← Real.rpow_natCast a 3]
          field_simp [hne]
      _ = a ^ (3 - γ) := by rw [← Real.rpow_add ha, Nat.cast_ofNat, sub_eq_add_neg]
  have ha_m1_1 : a ^ (-γ - 1) = a ^ (-γ) * a⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg_one]
  have ha_sq2 : a ^ (3 - γ) = a ^ (2 - γ) * a := by
    calc a ^ (3 - γ) = a ^ (2 - γ + 1) := by ring_nf
      _ = a ^ (2 - γ) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
      _ = a ^ (2 - γ) * a := by rw [Real.rpow_one]
  have h1γ_ne : a ^ (1 - γ) = a ^ (2 - γ) * a⁻¹ := by
    calc a ^ (1 - γ) = a ^ (2 - γ + (-1)) := by ring_nf
      _ = a ^ (2 - γ) * a ^ (-1 : ℝ) := Real.rpow_add ha _ _
      _ = a ^ (2 - γ) * a⁻¹ := by rw [Real.rpow_neg_one]
  rw [jordanPowerLagrangian_apply, modelBLagrangian_apply]
  simp only [modelBInvCoord_zero, modelBInvCoord_one, mkConfig_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hpow_coup, hpow_pot]
  have hkin1 : 3 * a * (Ξ * a ^ (-γ)) * a' ^ 2 =
      3 * Ξ * a' ^ 2 * a ^ (1 - γ) := by
    rw [← ha_step1]; ring
  have hkin2 : 3 * a ^ 2 * a' * (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') =
      3 * a' * Ξ' * a ^ (2 - γ) - 3 * γ * Ξ * a' ^ 2 * a ^ (1 - γ) := by
    rw [ha_m1_1]
    calc 3 * a ^ 2 * a' * (Ξ' * a ^ (-γ) - γ * Ξ * (a ^ (-γ) * a⁻¹) * a')
        = 3 * a' * Ξ' * (a ^ 2 * a ^ (-γ)) -
            3 * γ * Ξ * a' ^ 2 * (a * a ^ (-γ)) * (a * a⁻¹) := by ring
      _ = 3 * a' * Ξ' * a ^ (2 - γ) - 3 * γ * Ξ * a' ^ 2 * a ^ (1 - γ) := by
          rw [ha_step2, ha_step1, mul_inv_cancel₀ ha.ne', mul_one]
  have hkin3 : ωBD / (2 * (Ξ * a ^ (-γ))) * a ^ 3 *
      (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') ^ 2 =
      (ωBD / 2) * (a / Ξ) * Ξ' ^ 2 * a ^ (2 - γ) -
        ωBD * γ * a' * Ξ' * a ^ (2 - γ) +
        (ωBD * γ ^ 2 / 2) * Ξ * a' ^ 2 * a ^ (1 - γ) := by
    have hγne : a ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hstep_base :
        a ^ 3 * (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') ^ 2 / (Ξ * a ^ (-γ)) =
          (a ^ 3 * (a ^ (-γ)) ^ 2 / a ^ (-γ)) *
            (Ξ' ^ 2 / Ξ - 2 * γ * a' * Ξ' * a⁻¹ + γ ^ 2 * Ξ * a' ^ 2 * a⁻¹ ^ 2) := by
      rw [ha_m1_1]
      field_simp [hΞ.ne', ha.ne', hγne]
      ring
    rw [show ωBD / (2 * (Ξ * a ^ (-γ))) * a ^ 3 *
          (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') ^ 2 =
        (ωBD / 2) *
          (a ^ 3 * (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') ^ 2 / (Ξ * a ^ (-γ))) by
        field_simp [hΞ.ne', hγne],
      hstep_base, ha_step3, ha_sq2, h1γ_ne]
    field_simp [hΞ.ne', ha.ne']
  have hpot_term : a ^ 3 * (V₀ * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ))) =
      V₀ * Ξ ^ ((3 + sq) / 2) := by
    calc a ^ 3 * (V₀ * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ)))
        = V₀ * Ξ ^ ((3 + sq) / 2) * (a ^ 3 * a ^ (-3 : ℝ)) := by ring
      _ = V₀ * Ξ ^ ((3 + sq) / 2) := by rw [ha3_m3, mul_one]
  have hcoup_term :
      (1 / 2 : ℝ) * a ^ 3 * (F₀ ^ 2 * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ))) * ψ' ^ 2 =
        (1 / 2 : ℝ) * F₀ ^ 2 * Ξ ^ ((3 + sq) / 2) * ψ' ^ 2 := by
    calc (1 / 2 : ℝ) * a ^ 3 * (F₀ ^ 2 * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ))) * ψ' ^ 2
        = (1 / 2 : ℝ) * F₀ ^ 2 * Ξ ^ ((3 + sq) / 2) * ψ' ^ 2 *
            (a ^ 3 * a ^ (-3 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * F₀ ^ 2 * Ξ ^ ((3 + sq) / 2) * ψ' ^ 2 := by rw [ha3_m3, mul_one]
  have hcoeff_a2 : 3 - 3 * γ - ωBD * γ ^ 2 / 2 = 0 := by
    rw [hγ]
    field_simp [h3sq]
    linear_combination 6 * hsq2
  have hcoeff_cross : 3 + ωBD * γ = sq := by
    rw [hγ]
    apply sub_eq_zero.mp
    field_simp [h3sq]
    linear_combination -hsq2
  calc
    3 * a * (Ξ * a ^ (-γ)) * a' ^ 2 +
        3 * a ^ 2 * a' * (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') -
        ωBD / (2 * (Ξ * a ^ (-γ))) * a ^ 3 *
          (Ξ' * a ^ (-γ) - γ * Ξ * a ^ (-γ - 1) * a') ^ 2 -
        (1 / 2 : ℝ) * a ^ 3 * (F₀ ^ 2 * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ))) * ψ' ^ 2 +
        a ^ 3 * (V₀ * (Ξ ^ ((3 + sq) / 2) * a ^ (-3 : ℝ)))
      = (3 - 3 * γ - ωBD * γ ^ 2 / 2) * Ξ * a' ^ 2 * a ^ (1 - γ) +
          a ^ (2 - γ) * ((3 + ωBD * γ) * a' * Ξ' - (ωBD / 2) * (a / Ξ) * Ξ' ^ 2) -
          (1 / 2 : ℝ) * F₀ ^ 2 * Ξ ^ ((3 + sq) / 2) * ψ' ^ 2 +
          V₀ * Ξ ^ ((3 + sq) / 2) := by
        rw [hkin1, hkin2, hkin3, hcoup_term, hpot_term]
        ring
    _ = a ^ (2 - γ) * (sq * a' * Ξ' - (ωBD / 2) * (a / Ξ) * Ξ' ^ 2) -
          (1 / 2 : ℝ) * F₀ ^ 2 * Ξ ^ ((3 + sq) / 2) * ψ' ^ 2 +
          V₀ * Ξ ^ ((3 + sq) / 2) := by
        rw [hcoeff_a2, hcoeff_cross]
        ring

private lemma smul_mkConfig (s a φ ψ : ℝ) :
    s • mkConfig a φ ψ = mkConfig (s * a) (s * φ) (s * ψ) := by
  ext i
  fin_cases i <;> simp [mkConfig_apply]

/-- The repaired symmetry generator `\bar{X}_3` annihilates the normal coordinate
`Ξ(a, φ, ψ) = φ a^γ` on `positiveConfigDomain`. -/
theorem symX3Bar_annihilates_modelBXi (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 * x 0 ^ modelBGamma ωBD) q
      (symX3BarRepaired_q ωBD (0, q)) = 0 := by
  have hq0 : 0 < q 0 := ((mem_positiveConfigDomain_iff q).mp hq).1
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (coordProj 0) q :=
    hasFDerivAt_coord 0 q
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (coordProj 1) q :=
    hasFDerivAt_coord 1 q
  have hrpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ modelBGamma ωBD)
      ((modelBGamma ωBD * q 0 ^ (modelBGamma ωBD - 1)) • coordProj 0) q :=
    ((Real.hasDerivAt_rpow_const (Or.inl hq0.ne')).comp_hasFDerivAt q hc0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 * x 0 ^ modelBGamma ωBD) _ q :=
    (hc1.mul hrpow).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hfd.fderiv, symX3BarRepaired_q_apply, smul_mkConfig]
  simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul, mkConfig_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpow : q 0 ^ modelBGamma ωBD = q 0 ^ (modelBGamma ωBD - 1) * q 0 := by
    rw [← Real.rpow_add_one hq0.ne', sub_add_cancel]
  rw [show (6 : ℝ) / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) = modelBGamma ωBD by
    rw [modelBGamma_def, modelBSq_def], hpow]
  field_simp [hq0.ne']
  ring

/-- Case-1 erratum: the literal coupling exponent `κ_lit = √(3(3+2ω))/2 + 3/4` disagrees with
the reduced Lagrangian exponent `κ = √(3(3+2ω))/4 + 3/4` at `ω_BD = 0`, and fails to cancel the
scale-factor dependence of the potential term in `modelBLagrangian` (`1/8 ≠ 1` at `a = 4, Ξ = 1`).
-/
theorem erratum_modelB_kappa_literal_false :
    modelBKappaLiteral 0 ≠ modelBKappa 0 ∧
      jordanPowerLagrangian 0 1 1 (modelBKappaLiteral 0) (2 * modelBKappaLiteral 0)
          (modelBInvCoord 0 (mkConfig 4 1 0), mkConfig 0 0 0) ≠
        modelBLagrangian 0 1 1 (mkConfig 4 1 0, mkConfig 0 0 0) := by
  have hsq0 : modelBSq 0 = 3 := by
    rw [modelBSq_def, show (3 : ℝ) * (3 + 2 * 0) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hγ0 : modelBGamma 0 = 1 := by
    rw [modelBGamma_def, hsq0]
    norm_num
  have hκlit : modelBKappaLiteral 0 = 9 / 4 := by
    rw [modelBKappaLiteral_def, hsq0]
    norm_num
  have hκrep : modelBKappa 0 = 3 / 2 := by
    rw [modelBKappa_def, hsq0]
    norm_num
  refine ⟨by rw [hκlit, hκrep]; norm_num, ?_⟩
  rw [jordanPowerLagrangian_apply, modelBLagrangian_apply]
  simp only [modelBInvCoord_zero, modelBInvCoord_one, mkConfig_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsq0, hγ0, hκlit]
  have hp1 : ((1 : ℝ) * (4 : ℝ) ^ (-1 : ℝ)) ^ (2 * (9 / 4 : ℝ)) = (1 / 512 : ℝ) := by
    have h4 : (4 : ℝ) ^ (-1 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [one_mul, h4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hp2 : (1 : ℝ) ^ ((3 + 3 : ℝ) / 2) = 1 := by norm_num
  rw [hp1, hp2]
  norm_num


/-! ### 2. Model B Field Equations, Equivalence, Conservation Law, and Errata -/

/-- Literal compiled Model B constraint equation, with `+ V₀ Ξ^{(3+sq)/2}` in place of
`- V₀ Ξ^{(3+sq)/2}`. -/
def modelBConstraintLiteral (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  a t ^ (2 - modelBGamma ωBD) *
      (modelBSq ωBD * deriv a t * deriv Ξ t - (ωBD / 2) * (a t / Ξ t) * deriv Ξ t ^ 2) -
    (1 / 2 : ℝ) * F₀ ^ 2 * Ξ t ^ ((3 + modelBSq ωBD) / 2) * deriv ψ t ^ 2 +
    V₀ * Ξ t ^ ((3 + modelBSq ωBD) / 2) = 0

lemma modelBConstraintLiteral_def (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) :
    modelBConstraintLiteral ωBD F₀ V₀ a Ξ ψ t ↔
      a t ^ (2 - modelBGamma ωBD) *
          (modelBSq ωBD * deriv a t * deriv Ξ t - (ωBD / 2) * (a t / Ξ t) * deriv Ξ t ^ 2) -
        (1 / 2 : ℝ) * F₀ ^ 2 * Ξ t ^ ((3 + modelBSq ωBD) / 2) * deriv ψ t ^ 2 +
        V₀ * Ξ t ^ ((3 + modelBSq ωBD) / 2) = 0 := by
  rfl

/-- Repaired Model B Hamiltonian constraint (`E_H = 0` for `modelBLagrangian`). -/
def modelBConstraintRepaired (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  a t ^ (2 - modelBGamma ωBD) *
      (modelBSq ωBD * deriv a t * deriv Ξ t - (ωBD / 2) * (a t / Ξ t) * deriv Ξ t ^ 2) -
    (1 / 2 : ℝ) * F₀ ^ 2 * Ξ t ^ ((3 + modelBSq ωBD) / 2) * deriv ψ t ^ 2 -
    V₀ * Ξ t ^ ((3 + modelBSq ωBD) / 2) = 0

lemma modelBConstraintRepaired_def (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) :
    modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ↔
      a t ^ (2 - modelBGamma ωBD) *
          (modelBSq ωBD * deriv a t * deriv Ξ t - (ωBD / 2) * (a t / Ξ t) * deriv Ξ t ^ 2) -
        (1 / 2 : ℝ) * F₀ ^ 2 * Ξ t ^ ((3 + modelBSq ωBD) / 2) * deriv ψ t ^ 2 -
        V₀ * Ξ t ^ ((3 + modelBSq ωBD) / 2) = 0 := by
  rfl

/-- Exponent appearing in the `Ξ` equation and the `\tilde{I}_1` conservation law. -/
def modelBXiExponent (ωBD : ℝ) : ℝ :=
  (modelBSq ωBD - 3 + ωBD * (modelBSq ωBD - 2)) / (2 * (3 + 2 * ωBD))

lemma modelBXiExponent_def (ωBD : ℝ) :
    modelBXiExponent ωBD =
      (modelBSq ωBD - 3 + ωBD * (modelBSq ωBD - 2)) / (2 * (3 + 2 * ωBD)) := by
  rfl

/-- Literal compiled `Ξ` second-order equation, missing the minus sign on the right-hand side. -/
def modelBXiEqLiteral (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv Ξ) t = modelBXiExponent ωBD * (deriv Ξ t ^ 2 / Ξ t)

lemma modelBXiEqLiteral_def (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) :
    modelBXiEqLiteral ωBD Ξ t ↔
      deriv (deriv Ξ) t = modelBXiExponent ωBD * (deriv Ξ t ^ 2 / Ξ t) := by
  rfl

/-- Repaired `Ξ` second-order equation (`EL_a(L_B) = 0`):
`Ξ'' = - modelBXiExponent ω_BD * (Ξ'² / Ξ)`. -/
def modelBXiEqRepaired (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv Ξ) t = -modelBXiExponent ωBD * (deriv Ξ t ^ 2 / Ξ t)

lemma modelBXiEqRepaired_def (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) :
    modelBXiEqRepaired ωBD Ξ t ↔
      deriv (deriv Ξ) t = -modelBXiExponent ωBD * (deriv Ξ t ^ 2 / Ξ t) := by
  rfl

/-- Literal compiled `a''` field equation in Model B coordinates, omitting `ψ'` and misstating
the `V₀`, `a' Ξ'/Ξ`, and `a (Ξ'/Ξ)²` coefficients. -/
def modelBAEqLiteral (ωBD V₀ : ℝ) (a Ξ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv a) t =
    V₀ * (Real.sqrt 3 + Real.sqrt (3 + 2 * ωBD)) / Real.sqrt (3 + 2 * ωBD) *
        a t ^ (-2 + modelBGamma ωBD) * Ξ t ^ ((1 + modelBSq ωBD) / 2) -
      2 * modelBSq ωBD / (3 + modelBSq ωBD) * (deriv a t ^ 2 / a t) -
      27 * (Real.sqrt (3 + 2 * ωBD) - Real.sqrt 3 +
          ωBD * (Real.sqrt 3 * (33 + ωBD) + 18 * Real.sqrt (3 + 2 * ωBD))) /
        ((3 + 2 * ωBD) ^ (3 / 2 : ℝ) * (3 + modelBSq ωBD)) *
        deriv a t * (deriv Ξ t / Ξ t) +
      ωBD * (Real.sqrt 3 * (3 + ωBD) + Real.sqrt (3 + 2 * ωBD)) /
        (4 * (3 + 2 * ωBD) ^ (3 / 2 : ℝ)) *
        a t * (deriv Ξ t / Ξ t) ^ 2

lemma modelBAEqLiteral_def (ωBD V₀ : ℝ) (a Ξ : ℝ → ℝ) (t : ℝ) :
    modelBAEqLiteral ωBD V₀ a Ξ t ↔
      deriv (deriv a) t =
        V₀ * (Real.sqrt 3 + Real.sqrt (3 + 2 * ωBD)) / Real.sqrt (3 + 2 * ωBD) *
            a t ^ (-2 + modelBGamma ωBD) * Ξ t ^ ((1 + modelBSq ωBD) / 2) -
          2 * modelBSq ωBD / (3 + modelBSq ωBD) * (deriv a t ^ 2 / a t) -
          27 * (Real.sqrt (3 + 2 * ωBD) - Real.sqrt 3 +
              ωBD * (Real.sqrt 3 * (33 + ωBD) + 18 * Real.sqrt (3 + 2 * ωBD))) /
            ((3 + 2 * ωBD) ^ (3 / 2 : ℝ) * (3 + modelBSq ωBD)) *
            deriv a t * (deriv Ξ t / Ξ t) +
          ωBD * (Real.sqrt 3 * (3 + ωBD) + Real.sqrt (3 + 2 * ωBD)) /
            (4 * (3 + 2 * ωBD) ^ (3 / 2 : ℝ)) *
            a t * (deriv Ξ t / Ξ t) ^ 2 := by
  rfl

/-- Repaired `a''` field equation obtained from `EL_Ξ(L_B) = 0` combined with
`modelBXiEqRepaired`. -/
def modelBAEqRepaired (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv a) t =
    (V₀ - (1 / 2 : ℝ) * F₀ ^ 2 * deriv ψ t ^ 2) * (3 + modelBSq ωBD) / (2 * modelBSq ωBD) *
        a t ^ (-2 + modelBGamma ωBD) * Ξ t ^ ((1 + modelBSq ωBD) / 2) -
      2 * modelBSq ωBD / (3 + modelBSq ωBD) * (deriv a t ^ 2 / a t) +
      3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
        deriv a t * (deriv Ξ t / Ξ t) -
      ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * a t * (deriv Ξ t / Ξ t) ^ 2

lemma modelBAEqRepaired_def (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ) (t : ℝ) :
    modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ↔
      deriv (deriv a) t =
        (V₀ - (1 / 2 : ℝ) * F₀ ^ 2 * deriv ψ t ^ 2) *
            (3 + modelBSq ωBD) / (2 * modelBSq ωBD) *
            a t ^ (-2 + modelBGamma ωBD) * Ξ t ^ ((1 + modelBSq ωBD) / 2) -
          2 * modelBSq ωBD / (3 + modelBSq ωBD) * (deriv a t ^ 2 / a t) +
          3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
            deriv a t * (deriv Ξ t / Ξ t) -
          ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * a t * (deriv Ξ t / Ξ t) ^ 2 := by
  rfl

/-- Model B scalar field equation `EL_ψ(L_B) = 0`:
`ψ'' + ((3 + √(3(3 + 2 ω_BD))) / 2) (Ξ' / Ξ) ψ' = 0`. -/
def modelBPsiEq (ωBD : ℝ) (Ξ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv ψ) t + (3 + modelBSq ωBD) / 2 * (deriv Ξ t / Ξ t) * deriv ψ t = 0

lemma modelBPsiEq_def (ωBD : ℝ) (Ξ ψ : ℝ → ℝ) (t : ℝ) :
    modelBPsiEq ωBD Ξ ψ t ↔
      deriv (deriv ψ) t + (3 + modelBSq ωBD) / 2 * (deriv Ξ t / Ξ t) * deriv ψ t = 0 := by
  rfl

/-- Derivative formula for `x ↦ powerCoupling F₀ κ x ^ 2` on `0 < x`. -/
lemma deriv_powerCoupling_sq {F₀ κ x : ℝ} (hx : 0 < x) :
    deriv (fun u ↦ powerCoupling F₀ κ u ^ 2) x = 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1) := by
  have hev : (fun u ↦ powerCoupling F₀ κ u ^ 2) =ᶠ[𝓝 x] fun u ↦ F₀ ^ 2 * u ^ (2 * κ) := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    rw [powerCoupling_apply, mul_pow, ← Real.rpow_natCast (u ^ κ) 2, ← Real.rpow_mul hu.le,
      Nat.cast_ofNat, mul_comm κ 2]
  have hd : HasDerivAt (fun u ↦ F₀ ^ 2 * u ^ (2 * κ)) (2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) x := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (F₀ ^ 2)).congr_deriv ?_
    ring
  rw [hev.deriv_eq, hd.deriv]

/-- Derivative formula for `powerPotential V₀ lam` on `0 < x`. -/
lemma deriv_powerPotential {V₀ lam x : ℝ} (hx : 0 < x) :
    deriv (powerPotential V₀ lam) x = V₀ * lam * x ^ (lam - 1) := by
  have hfun : powerPotential V₀ lam = fun u ↦ V₀ * u ^ lam := funext (powerPotential_apply V₀ lam)
  rw [hfun]
  have hd : HasDerivAt (fun u ↦ V₀ * u ^ lam) (V₀ * (lam * x ^ (lam - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul V₀
  rw [hd.deriv]
  ring

/-- Derivative formula for the Model B potential `V(φ) = V₀ φ^{(3 + sq)/2}` on `0 < x`. -/
lemma deriv_powerPotential_modelB {V₀ ωBD x : ℝ} (hx : 0 < x) :
    deriv (powerPotential V₀ ((3 + modelBSq ωBD) / 2)) x =
      V₀ * ((3 + modelBSq ωBD) / 2) * x ^ ((3 + modelBSq ωBD) / 2 - 1) :=
  deriv_powerPotential hx

private lemma modelB_invCoord_derivs (ωBD : ℝ) {a Ξ : ℝ → ℝ} {t : ℝ}
    (ha_cd : ContDiffAt ℝ 2 a t) (hΞ_cd : ContDiffAt ℝ 2 Ξ t) (ha_pos : 0 < a t) :
    let γ := modelBGamma ωBD
    let φ := fun s ↦ Ξ s * a s ^ (-γ)
    deriv φ t = a t ^ (-γ) * (deriv Ξ t - γ * Ξ t * (deriv a t / a t)) ∧
      deriv (deriv φ) t = a t ^ (-γ) *
        (deriv (deriv Ξ) t - 2 * γ * deriv Ξ t * (deriv a t / a t) -
          γ * Ξ t * (deriv (deriv a) t / a t) +
          γ * (γ + 1) * Ξ t * (deriv a t / a t) ^ 2) := by
  intro γ φ
  have ha_ev_cd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 a s := ha_cd.eventually (by decide)
  have hΞ_ev_cd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 Ξ s := hΞ_cd.eventually (by decide)
  have ha_ev_pos : ∀ᶠ s in 𝓝 t, 0 < a s := ha_cd.continuousAt.eventually (Ioi_mem_nhds ha_pos)
  have hφ_ev_deriv : ∀ᶠ s in 𝓝 t,
      deriv φ s = a s ^ (-γ) * (deriv Ξ s - γ * Ξ s * (deriv a s / a s)) := by
    filter_upwards [ha_ev_cd, hΞ_ev_cd, ha_ev_pos] with s has hΞs hpos
    have had := has.differentiableAt (by decide)
    have hΞd := hΞs.differentiableAt (by decide)
    have harp : HasDerivAt (fun r ↦ a r ^ (-γ)) ((-γ) * a s ^ (-γ - 1) * deriv a s) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp s had.hasDerivAt
    have hprod : HasDerivAt φ
        (deriv Ξ s * a s ^ (-γ) + Ξ s * (-γ * a s ^ (-γ - 1) * deriv a s)) s :=
      (hΞd.hasDerivAt.mul harp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hprod.deriv, Real.rpow_sub_one hpos.ne']
    field_simp [hpos.ne']
    ring
  have hφ_d := hφ_ev_deriv.self_of_nhds
  have ha1 := ha_cd.differentiableAt (by decide)
  have hΞ1 := hΞ_cd.differentiableAt (by decide)
  have ha2 := ha_cd.differentiableAt_deriv_two
  have hΞ2 := hΞ_cd.differentiableAt_deriv_two
  have harp_t : HasDerivAt (fun s ↦ a s ^ (-γ)) ((-γ) * a t ^ (-γ - 1) * deriv a t) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ha_pos.ne')).comp t ha1.hasDerivAt
  have hinner : HasDerivAt (fun s ↦ deriv Ξ s - γ * Ξ s * (deriv a s / a s))
      (deriv (deriv Ξ) t -
        (γ * deriv Ξ t * (deriv a t / a t) +
          γ * Ξ t * ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2))) t :=
    hΞ2.hasDerivAt.sub
      ((hΞ1.hasDerivAt.const_mul γ).mul (ha2.hasDerivAt.fun_div ha1.hasDerivAt ha_pos.ne'))
  have hprod_t : HasDerivAt (fun s ↦ a s ^ (-γ) * (deriv Ξ s - γ * Ξ s * (deriv a s / a s)))
      ((-γ * a t ^ (-γ - 1) * deriv a t) * (deriv Ξ t - γ * Ξ t * (deriv a t / a t)) +
        a t ^ (-γ) * (deriv (deriv Ξ) t -
          (γ * deriv Ξ t * (deriv a t / a t) +
            γ * Ξ t * ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2)))) t :=
    (harp_t.mul hinner).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hφ_dd : deriv (deriv φ) t = a t ^ (-γ) *
      (deriv (deriv Ξ) t - 2 * γ * deriv Ξ t * (deriv a t / a t) -
        γ * Ξ t * (deriv (deriv a) t / a t) +
        γ * (γ + 1) * Ξ t * (deriv a t / a t) ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hφ_ev_deriv, hprod_t.deriv, Real.rpow_sub_one ha_pos.ne']
    field_simp [ha_pos.ne']
    ring
  exact ⟨hφ_d, hφ_dd⟩

/-- Exact equivalence between the repaired Model B field equations for `(a, Ξ, ψ)` and the
Section 2 field equations for `(a, φ, ψ)` with `φ = Ξ a^{-γ}`, `F(φ) = F₀ φ^κ`,
`V(φ) = V₀ φ^{(3 + sq)/2}` whenever `0 < 3 + 2 * ω_BD` and `F₀ ≠ 0`. -/
theorem modelB_fieldEqs_iff_original (ωBD F₀ V₀ : ℝ) {a Ξ ψ : ℝ → ℝ} {t : ℝ}
    (hω : 0 < 3 + 2 * ωBD) (hF₀ : F₀ ≠ 0)
    (ha_cd : ContDiffAt ℝ 2 a t) (hΞ_cd : ContDiffAt ℝ 2 Ξ t)
    (ha_pos : 0 < a t) (hΞ_pos : 0 < Ξ t) :
    let φ := fun s ↦ Ξ s * a s ^ (-modelBGamma ωBD)
    let F := powerCoupling F₀ (modelBKappa ωBD)
    let V := powerPotential V₀ ((3 + modelBSq ωBD) / 2)
    let F2' := fun y ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * y ^ (2 * modelBKappa ωBD - 1)
    let V' := fun y ↦ V₀ * ((3 + modelBSq ωBD) / 2) * y ^ ((3 + modelBSq ωBD) / 2 - 1)
    (modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBXiEqRepaired ωBD Ξ t ∧
      modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBPsiEq ωBD Ξ ψ t) ↔
    (hamiltonianConstraintEq ωBD F V a φ ψ t ∧
      scaleFactorFieldEq ωBD F V a φ ψ t ∧
      scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ∧
      scalarPsiFieldEq F F2' a φ ψ t) := by
  intro φ F V F2' V'
  set s := modelBSq ωBD
  set γ := modelBGamma ωBD
  set κ := modelBKappa ωBD
  have hs_pos : 0 < s := modelBSq_pos hω
  have hs_sq : s ^ 2 = 3 * (3 + 2 * ωBD) := modelBSq_sq hω.le
  have hs3 : 3 + s ≠ 0 := three_add_modelBSq_ne_zero ωBD
  have hω_eq : ωBD = (s ^ 2 - 9) / 6 := by linarith
  have h32 : 3 + 2 * ωBD = s ^ 2 / 3 := by linarith
  have hγ : γ = 6 / (3 + s) := modelBGamma_def ωBD
  have h2κ : 2 * κ = (3 + s) / 2 := by dsimp only [κ]; rw [modelBKappa_def]; ring
  have ha1 : DifferentiableAt ℝ a t := ha_cd.differentiableAt (by decide)
  have ha2 : DifferentiableAt ℝ (deriv a) t := ha_cd.differentiableAt_deriv_two
  obtain ⟨hφ_d, hφ_dd⟩ := modelB_invCoord_derivs ωBD ha_cd hΞ_cd ha_pos
  have hdH : deriv (hubble a) t = (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 :=
    (hasDerivAt_hubble ha1 ha2 ha_pos.ne').deriv
  set Aγ := a t ^ (-γ)
  set X1 := Ξ t ^ ((1 + s) / 2)
  have hAγ_ne : Aγ ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have hX1_ne : X1 ≠ 0 := (Real.rpow_pos_of_pos hΞ_pos _).ne'
  have ha0 : a t ≠ 0 := ha_pos.ne'
  have hΞ0 : Ξ t ≠ 0 := hΞ_pos.ne'
  have ha_m2 : a t ^ (-2 : ℝ) = (a t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ha_pos.le, ← Real.rpow_natCast (a t) 2, Nat.cast_ofNat]
  have ha_m3 : a t ^ (-3 : ℝ) = (a t ^ 3)⁻¹ := by
    rw [Real.rpow_neg ha_pos.le, ← Real.rpow_natCast (a t) 3, Nat.cast_ofNat]
  have ha_g : a t ^ γ = Aγ⁻¹ := by
    dsimp only [Aγ]
    rw [Real.rpow_neg ha_pos.le, inv_inv]
  have ha_2mγ : a t ^ (2 - γ) = a t ^ 2 * Aγ := by
    rw [sub_eq_add_neg, Real.rpow_add ha_pos, ← Real.rpow_natCast (a t) 2, Nat.cast_ofNat]
  have ha_m2pγ : a t ^ (-2 + γ) = (a t ^ 2)⁻¹ * Aγ⁻¹ := by
    rw [Real.rpow_add ha_pos, ha_m2, ha_g]
  have hΞ_lam : Ξ t ^ ((3 + s) / 2) = X1 * Ξ t := by
    dsimp only [X1]
    rw [← Real.rpow_add_one hΞ0]
    congr 1
    ring
  have hγ_lam : -γ * ((3 + s) / 2) = -3 := by
    rw [hγ]
    field_simp [hs3]
    ring
  have hφ_lam : φ t ^ ((3 + s) / 2) = X1 * Ξ t * (a t ^ 3)⁻¹ := by
    dsimp only [φ]
    rw [Real.mul_rpow hΞ_pos.le (Real.rpow_pos_of_pos ha_pos _).le, ← Real.rpow_mul ha_pos.le,
      hγ_lam, hΞ_lam, ha_m3]
  have hφ_lam1 : φ t ^ ((3 + s) / 2 - 1) = X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹) := by
    dsimp only [φ]
    have hpow_g : -γ * ((3 + s) / 2 - 1) = -3 + γ := by linear_combination hγ_lam
    rw [Real.mul_rpow hΞ_pos.le (Real.rpow_pos_of_pos ha_pos _).le, ← Real.rpow_mul ha_pos.le,
      hpow_g, Real.rpow_add ha_pos, ha_m3, ha_g]
    congr 1
    dsimp only [X1]
    congr 1
    ring
  have hFsq : F (φ t) ^ 2 = F₀ ^ 2 * (X1 * Ξ t * (a t ^ 3)⁻¹) := by
    change powerCoupling F₀ κ (φ t) ^ 2 = _
    have hφ_pos : 0 < φ t := mul_pos hΞ_pos (Real.rpow_pos_of_pos ha_pos _)
    rw [powerCoupling_apply, mul_pow, ← Real.rpow_natCast (φ t ^ κ) 2,
      ← Real.rpow_mul hφ_pos.le, Nat.cast_ofNat, mul_comm κ 2, h2κ, hφ_lam]
  have hVval : V (φ t) = V₀ * (X1 * Ξ t * (a t ^ 3)⁻¹) := by
    change powerPotential V₀ ((3 + s) / 2) (φ t) = _
    rw [powerPotential_apply, hφ_lam]
  have hF2val : F2' (φ t) = (3 + s) / 2 * F₀ ^ 2 * (X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹)) := by
    dsimp only [F2']
    rw [h2κ, hφ_lam1]
  have hV'val : V' (φ t) = V₀ * ((3 + s) / 2) * (X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹)) := by
    dsimp only [V']
    rw [hφ_lam1]
  have hcon :
      modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ↔ hamiltonianConstraintEq ωBD F V a φ ψ t := by
    rw [modelBConstraintRepaired_def, hamiltonianConstraintEq_def, hubble_apply, hφ_d, hFsq,
      hVval]
    change a t ^ (2 - γ) * (s * deriv a t * deriv Ξ t - ωBD / 2 * (a t / Ξ t) * deriv Ξ t ^ 2) -
        1 / 2 * F₀ ^ 2 * Ξ t ^ ((3 + s) / 2) * deriv ψ t ^ 2 -
        V₀ * Ξ t ^ ((3 + s) / 2) = 0 ↔
      -3 * (deriv a t / a t) ^ 2 =
        3 * (deriv a t / a t) * (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t)) / (Ξ t * Aγ)) -
          ωBD / 2 * (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t)) / (Ξ t * Aγ)) ^ 2 -
          1 / 2 * (F₀ ^ 2 * (X1 * Ξ t * (a t ^ 3)⁻¹) / (Ξ t * Aγ)) * deriv ψ t ^ 2 -
          V₀ * (X1 * Ξ t * (a t ^ 3)⁻¹) / (Ξ t * Aγ)
    rw [ha_2mγ, hΞ_lam]
    constructor <;> intro h
    · have hmul := congrArg (fun x ↦ -(a t ^ 3 * Ξ t * Aγ)⁻¹ * x) h
      simp only [mul_zero] at hmul
      linear_combination (norm := (rw [hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs3]; ring)) hmul
    · have hmul := congrArg (fun x ↦ -(a t ^ 3 * Ξ t * Aγ) * x) h
      linear_combination (norm := (rw [hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs3]; ring)) hmul
  have hpsi : modelBPsiEq ωBD Ξ ψ t ↔ scalarPsiFieldEq F F2' a φ ψ t := by
    rw [modelBPsiEq_def, scalarPsiFieldEq_def, hubble_apply, hφ_d, hFsq, hF2val]
    change deriv (deriv ψ) t + (3 + s) / 2 * (deriv Ξ t / Ξ t) * deriv ψ t = 0 ↔
      deriv (deriv ψ) t + 3 * (deriv a t / a t) * deriv ψ t +
        (3 + s) / 2 * F₀ ^ 2 * (X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹)) /
          (F₀ ^ 2 * (X1 * Ξ t * (a t ^ 3)⁻¹)) *
          (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t))) * deriv ψ t = 0
    constructor <;> intro h <;>
      linear_combination
        (norm := (rw [hγ]; field_simp [ha0, hΞ0, hAγ_ne, hX1_ne, hF₀, hs3]; ring)) h
  have ha_iff :
      (modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t) ↔
      (scaleFactorFieldEq ωBD F V a φ ψ t ∧ scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t) := by
    rw [modelBXiEqRepaired_def, modelBXiExponent_def, modelBAEqRepaired_def,
      scaleFactorFieldEq_def, scalarPhiFieldEqRepaired_def, hubble_apply, hdH, hφ_d, hφ_dd,
      hFsq, hVval, hF2val, hV'val, ha_m2pγ]
    change (deriv (deriv Ξ) t =
        -((s - 3 + ωBD * (s - 2)) / (2 * (3 + 2 * ωBD))) * (deriv Ξ t ^ 2 / Ξ t) ∧
      deriv (deriv a) t =
        (V₀ - 1 / 2 * F₀ ^ 2 * deriv ψ t ^ 2) * (3 + s) / (2 * s) *
            ((a t ^ 2)⁻¹ * Aγ⁻¹) * X1 -
          2 * s / (3 + s) * (deriv a t ^ 2 / a t) +
          3 * ωBD * (s + 1) / (s * (3 + s)) * deriv a t * (deriv Ξ t / Ξ t) -
          ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * a t * (deriv Ξ t / Ξ t) ^ 2) ↔
      (-(3 * (Ξ t * Aγ) * (deriv a t / a t) ^ 2 +
          2 * (Ξ t * Aγ) * ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2)) =
        2 * (deriv a t / a t) * (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t))) +
          ωBD / (2 * (Ξ t * Aγ)) * (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t))) ^ 2 +
          1 / 2 * (F₀ ^ 2 * (X1 * Ξ t * (a t ^ 3)⁻¹)) * deriv ψ t ^ 2 +
          Aγ * (deriv (deriv Ξ) t - 2 * γ * deriv Ξ t * (deriv a t / a t) -
            γ * Ξ t * (deriv (deriv a) t / a t) + γ * (γ + 1) * Ξ t * (deriv a t / a t) ^ 2) -
          V₀ * (X1 * Ξ t * (a t ^ 3)⁻¹) ∧
      ωBD * (Aγ * (deriv (deriv Ξ) t - 2 * γ * deriv Ξ t * (deriv a t / a t) -
            γ * Ξ t * (deriv (deriv a) t / a t) + γ * (γ + 1) * Ξ t * (deriv a t / a t) ^ 2) -
          1 / 2 * ((Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t))) ^ 2 / (Ξ t * Aγ)) +
          3 * (deriv a t / a t) * (Aγ * (deriv Ξ t - γ * Ξ t * (deriv a t / a t)))) -
        6 * (deriv a t / a t) ^ 2 * (Ξ t * Aγ) +
        (Ξ t * Aγ) * (-3 * ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2) +
          V₀ * ((3 + s) / 2) * (X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹)) -
          1 / 2 * ((3 + s) / 2 * F₀ ^ 2 * (X1 * ((a t ^ 3)⁻¹ * Aγ⁻¹))) * deriv ψ t ^ 2) = 0)
    constructor
    · rintro ⟨hxi, ha_eq⟩
      refine ⟨?_, ?_⟩
      · linear_combination
          (norm := (rw [h32, hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs_pos.ne', hs3]; ring))
          -(2 * s / (3 + s)) * (Ξ t * Aγ / a t) * ha_eq - Aγ * hxi
      · linear_combination
          (norm := (rw [h32, hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs_pos.ne', hs3]; ring))
          -s * (Ξ t * Aγ / a t) * ha_eq + ωBD * Aγ * hxi
    · rintro ⟨hsf, hphi_eq⟩
      have hxi : deriv (deriv Ξ) t =
          -((s - 3 + ωBD * (s - 2)) / (2 * (3 + 2 * ωBD))) * (deriv Ξ t ^ 2 / Ξ t) := by
        linear_combination
          (norm := (rw [h32, hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs_pos.ne', hs3]; ring))
          (s * Aγ)⁻¹ * (-3 * hsf + γ * hphi_eq)
      refine ⟨hxi, ?_⟩
      linear_combination
        (norm := (rw [h32, hω_eq, hγ]; field_simp [ha0, hΞ0, hAγ_ne, hs_pos.ne', hs3]; ring))
        -(a t / (s * Ξ t * Aγ)) * (hphi_eq - ωBD * Aγ * hxi)
  constructor
  · rintro ⟨hc, hxi, ha_eq, hpsi_eq⟩
    obtain ⟨hsf, hphi_eq⟩ := ha_iff.mp ⟨hxi, ha_eq⟩
    exact ⟨hcon.mp hc, hsf, hphi_eq, hpsi.mp hpsi_eq⟩
  · rintro ⟨hc, hsf, hphi_eq, hpsi_eq⟩
    obtain ⟨hxi, ha_eq⟩ := ha_iff.mpr ⟨hsf, hphi_eq⟩
    exact ⟨hcon.mpr hc, hxi, ha_eq, hpsi.mpr hpsi_eq⟩

/-- Any `C²` positive solution `(a, φ, ψ)` of the Section 2 Model B field equations satisfies
the vector Euler–Lagrange equation for `jordanPowerLagrangian` at `κ = modelBKappa ω_BD` and
`λ = 2 * modelBKappa ω_BD`. -/
theorem modelB_eulerLagrange_of_fieldEqs {ωBD F₀ V₀ : ℝ} {a φ ψ : ℝ → ℝ} {t : ℝ}
    (hF₀ : F₀ ≠ 0) (ha_cd : ContDiffAt ℝ 2 a t) (hφ_cd : ContDiffAt ℝ 2 φ t)
    (hψ_cd : ContDiffAt ℝ 2 ψ t) (ha_pos : 0 < a t) (hφ_pos : 0 < φ t)
    (hsf : scaleFactorFieldEq ωBD (powerCoupling F₀ (modelBKappa ωBD))
      (powerPotential V₀ ((3 + modelBSq ωBD) / 2)) a φ ψ t)
    (hphi : scalarPhiFieldEqRepaired ωBD
      (fun y ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * y ^ (2 * modelBKappa ωBD - 1))
      (fun y ↦ V₀ * ((3 + modelBSq ωBD) / 2) * y ^ ((3 + modelBSq ωBD) / 2 - 1))
      a φ ψ t)
    (hpsi : scalarPsiFieldEq (powerCoupling F₀ (modelBKappa ωBD))
      (fun y ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * y ^ (2 * modelBKappa ωBD - 1))
      a φ ψ t) :
    HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
          (2 * modelBKappa ωBD) (curveOf a φ ψ s, u))
        (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
      (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
        (2 * modelBKappa ωBD) (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)))
        (curveOf a φ ψ t)) t := by
  let κ := modelBKappa ωBD
  let lam := (3 + modelBSq ωBD) / 2
  have h2κ : 2 * κ = lam := by dsimp only [κ, lam]; rw [modelBKappa_def]; ring
  let F := powerCoupling F₀ κ
  let V := powerPotential V₀ lam
  let F2' := fun y ↦ 2 * κ * F₀ ^ 2 * y ^ (2 * κ - 1)
  let V' := fun y ↦ V₀ * lam * y ^ (lam - 1)
  have ha1 : DifferentiableAt ℝ a t := ha_cd.differentiableAt (by decide)
  have ha2 : DifferentiableAt ℝ (deriv a) t := ha_cd.differentiableAt_deriv_two
  have hφ1 : DifferentiableAt ℝ φ t := hφ_cd.differentiableAt (by decide)
  have hφ2 : DifferentiableAt ℝ (deriv φ) t := hφ_cd.differentiableAt_deriv_two
  have hψ2 : DifferentiableAt ℝ (deriv ψ) t := hψ_cd.differentiableAt_deriv_two
  have hF_d : HasDerivAt F (F₀ * κ * φ t ^ (κ - 1)) (φ t) := by
    have hf : F = fun x : ℝ ↦ F₀ * x ^ κ := funext (powerCoupling_apply F₀ κ)
    rw [hf]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hφ_pos.ne')).const_mul F₀).congr_deriv ?_
    ring
  have hV_d : HasDerivAt V (V' (φ t)) (φ t) := by
    have hv : V = fun x : ℝ ↦ V₀ * x ^ lam := funext (powerPotential_apply V₀ lam)
    rw [hv]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hφ_pos.ne')).const_mul V₀).congr_deriv ?_
    dsimp only [V']
    ring
  have hF2' : F2' (φ t) = 2 * F (φ t) * (F₀ * κ * φ t ^ (κ - 1)) := by
    dsimp only [F, F2']
    rw [powerCoupling_apply]
    have hr : φ t ^ κ * φ t ^ (κ - 1) = φ t ^ (2 * κ - 1) := by
      rw [← Real.rpow_add hφ_pos]
      congr 1
      ring
    calc 2 * κ * F₀ ^ 2 * φ t ^ (2 * κ - 1)
        = 2 * κ * F₀ ^ 2 * (φ t ^ κ * φ t ^ (κ - 1)) := by rw [hr]
      _ = 2 * (F₀ * φ t ^ κ) * (F₀ * κ * φ t ^ (κ - 1)) := by ring
  have hF_ne : F (φ t) ≠ 0 := by
    dsimp only [F]
    rw [powerCoupling_apply]
    exact mul_ne_zero hF₀ (Real.rpow_pos_of_pos hφ_pos _).ne'
  rw [h2κ]
  have hL : (fun s ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam
      (curveOf a φ ψ s, u)) (mkConfig (deriv a s) (deriv φ s) (deriv ψ s))) =
      (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u))
        (mkConfig (deriv a s) (deriv φ s) (deriv ψ s))) := by
    funext s
    have hfun : (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (curveOf a φ ψ s, u)) =
        (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u)) :=
      funext fun u ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam (curveOf a φ ψ s, u)
    rw [hfun]
  have hR : fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam
      (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t) =
      fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t) := by
    have hfun : (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) =
        (fun y ↦ jordanLagrangian ωBD F V
          (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) :=
      funext fun y ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))
    rw [hfun]
  rw [hL, hR]
  exact (eulerLagrange_jordanLagrangian_iff ωBD ha1 ha2 hφ1 hφ2 hψ2 ha_pos.ne' hφ_pos.ne'
    hF_ne hF_d hV_d hF2').mpr ⟨hsf, hphi, hpsi⟩

/-! ### 3. Case-1 Field Equation Errata -/

private lemma rpow_deriv_on_Ioi {c r t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ c * s ^ r) t = c * r * t ^ (r - 1) := by
  rw [((Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).const_mul c).deriv]
  ring

private lemma unit_rpow_deriv_at_one (r : ℝ) : deriv (fun s : ℝ ↦ s ^ r) 1 = r := by
  rw [show deriv (fun s : ℝ ↦ s ^ r) 1 = deriv (fun s : ℝ ↦ (1 : ℝ) * s ^ r) 1 by simp,
    rpow_deriv_on_Ioi (by norm_num : (0 : ℝ) < 1), Real.one_rpow]
  ring

private lemma hasDerivAt_sqrt_comp {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (hpos : 0 < g t) :
    HasDerivAt (fun s ↦ Real.sqrt (g s)) (g' / (2 * Real.sqrt (g t))) t := by
  have hfun : (fun s ↦ Real.sqrt (g s)) = fun s ↦ g s ^ (1 / 2 : ℝ) :=
    funext fun s ↦ Real.sqrt_eq_rpow (g s)
  rw [hfun]
  refine ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')).comp t
    hg).congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

private lemma modelBSq_negFiveSixths : modelBSq (-5 / 6) = 2 := by
  rw [modelBSq_def, show (3 : ℝ) * (3 + 2 * (-5 / 6)) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma modelBSq_zero : modelBSq 0 = 3 := by
  rw [modelBSq_def, show (3 : ℝ) * (3 + 2 * 0) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma modelB_omega0_psi_solution_holds {t : ℝ} (ht : t ∈ Ioi (3 / 4 : ℝ)) :
    let a : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2)
    let Ξ : ℝ → ℝ := fun s ↦ s
    let ψ : ℝ → ℝ := fun s ↦ -(3 / 2 : ℝ) * s ^ (-2 : ℝ)
    0 < a t ∧ 0 < Ξ t ∧
      modelBConstraintRepaired 0 1 6 a Ξ ψ t ∧
      modelBXiEqRepaired 0 Ξ t ∧
      modelBAEqRepaired 0 1 6 a Ξ ψ t ∧
      modelBPsiEq 0 Ξ ψ t := by
  intro a Ξ ψ
  set g : ℝ → ℝ := fun s ↦ s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2
  set gp : ℝ → ℝ := fun s ↦ 4 * s ^ 3 + 3 * s ^ (-3 : ℝ)
  have hg_pos : ∀ s ∈ Ioi (3 / 4 : ℝ), 0 < g s := by
    intro s hs
    have hs_gt : (3 / 4 : ℝ) < s := hs
    have hs_pos : 0 < s := by linarith
    have hs2 : (9 / 16 : ℝ) < s ^ 2 := by nlinarith
    have hr2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
      rw [Real.rpow_neg hs_pos.le, ← Real.rpow_natCast s 2, Nat.cast_ofNat]
    have hr2_lt : s ^ (-2 : ℝ) < 16 / 9 := by
      rw [hr2]
      calc (s ^ 2)⁻¹ < (9 / 16 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hs2
        _ = 16 / 9 := by norm_num
    have hs4 : 0 < s ^ 4 := pow_pos hs_pos 4
    dsimp only [g]
    linarith
  have ha_pos : ∀ s ∈ Ioi (3 / 4 : ℝ), 0 < a s := fun s hs ↦ Real.sqrt_pos.mpr (hg_pos s hs)
  have hg_deriv : ∀ s ∈ Ioi (3 / 4 : ℝ), HasDerivAt g (gp s) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 4) (4 * s ^ 3) s := by
      simpa using (hasDerivAt_pow 4 s)
    have h2 : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ (-2 : ℝ)) (-3 * s ^ (-3 : ℝ)) s := by
      refine ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hs_pos.ne')).const_mul
        (3 / 2 : ℝ)).congr_deriv ?_
      norm_num
      ring
    refine ((h1.sub h2).add_const (9 / 2 : ℝ)).congr_deriv ?_
    dsimp only [gp]
    ring
  have ha_ev_deriv : ∀ᶠ s in 𝓝 t, deriv a s = gp s / (2 * a s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_sqrt_comp (hg_deriv s hs) (hg_pos s hs)).deriv
  have ha_d : deriv a t = gp t / (2 * a t) := ha_ev_deriv.self_of_nhds
  have ht_pos : 0 < t := by linarith [mem_Ioi.mp ht]
  have hgp_deriv : HasDerivAt gp (12 * t ^ 2 - 9 * t ^ (-4 : ℝ)) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 4 * r ^ 3) (12 * t ^ 2) t := by
      refine ((hasDerivAt_pow 3 t).const_mul 4).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun r : ℝ ↦ 3 * r ^ (-3 : ℝ)) (-9 * t ^ (-4 : ℝ)) t := by
      refine ((Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl ht_pos.ne')).const_mul
        3).congr_deriv ?_
      norm_num
      ring
    exact (h1.add h2).congr_deriv (by ring)
  have ha_deriv_t : HasDerivAt a (gp t / (2 * a t)) t :=
    hasDerivAt_sqrt_comp (hg_deriv t ht) (hg_pos t ht)
  have ha_dd : deriv (deriv a) t =
      ((12 * t ^ 2 - 9 * t ^ (-4 : ℝ)) * (2 * a t) - gp t * (2 * (gp t / (2 * a t)))) /
        (2 * a t) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq ha_ev_deriv]
    exact (hgp_deriv.fun_div (ha_deriv_t.const_mul 2)
      (mul_ne_zero two_ne_zero (ha_pos t ht).ne')).deriv
  have hψ_ev_d : ∀ᶠ s in 𝓝 t, deriv ψ s = 3 * s ^ (-3 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
    rw [rpow_deriv_on_Ioi hs_pos]
    norm_num
  have hψ_d : deriv ψ t = 3 * t ^ (-3 : ℝ) := hψ_ev_d.self_of_nhds
  have hψ_dd : deriv (deriv ψ) t = -9 * t ^ (-4 : ℝ) := by
    rw [Filter.EventuallyEq.deriv_eq hψ_ev_d, rpow_deriv_on_Ioi ht_pos]
    norm_num
  have hsq0 : modelBSq 0 = 3 := modelBSq_zero
  have hγ0 : modelBGamma 0 = 1 := by rw [modelBGamma_def, hsq0]; norm_num
  have hξ_d : deriv Ξ t = 1 := by change deriv id t = 1; simp
  have hξ_dd : deriv (deriv Ξ) t = 0 := by
    have hfun : deriv Ξ = fun _ ↦ (1 : ℝ) := funext fun s ↦ by change deriv id s = 1; simp
    rw [hfun, deriv_const']
  have ht3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast t 3, Nat.cast_ofNat]
  have ht4 : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast t 4, Nat.cast_ofNat]
  have ha0 : a t ≠ 0 := (ha_pos t ht).ne'
  have ht0 : t ≠ 0 := ht_pos.ne'
  have hpow2 : a t ^ (2 - modelBGamma 0) = a t := by rw [hγ0]; norm_num
  have hpowm1 : a t ^ (-2 + modelBGamma 0) = (a t)⁻¹ := by
    rw [hγ0, show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hξ3 : t ^ ((3 + (3 : ℝ)) / 2) = t ^ 3 := by
    rw [show (3 + 3 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hξ2 : t ^ ((1 + (3 : ℝ)) / 2) = t ^ 2 := by
    rw [show (1 + 3 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨ha_pos t ht, ht_pos, ?_, ?_, ?_, ?_⟩
  · rw [modelBConstraintRepaired_def, hpow2, hsq0, hξ_d, hψ_d, ha_d, hξ3]
    dsimp only [gp]
    rw [ht3]
    field_simp [ha0, ht0]
    ring
  · rw [modelBXiEqRepaired_def, modelBXiExponent_def, hsq0, hξ_dd, hξ_d]
    norm_num
  · rw [modelBAEqRepaired_def, hsq0, hpowm1, hξ2, ha_d, ha_dd, hξ_d, hψ_d]
    rw [ht3, ht4]
    field_simp [ha0, ht0]
    ring
  · rw [modelBPsiEq_def, hsq0, hξ_d, hψ_d, hψ_dd]
    dsimp only [Ξ]
    rw [ht3, ht4]
    field_simp [ht0]
    ring

private lemma modelB_negFiveSixths_powerLaw_holds {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    let ωBD : ℝ := -5 / 6
    let a : ℝ → ℝ := fun s ↦ s ^ (22 / 9 : ℝ)
    let Ξ : ℝ → ℝ := fun s ↦ s ^ (8 / 5 : ℝ)
    let ψ : ℝ → ℝ := fun _ ↦ 0
    0 < a t ∧ 0 < Ξ t ∧
      modelBConstraintRepaired ωBD 1 (80 / 9) a Ξ ψ t ∧
      modelBXiEqRepaired ωBD Ξ t ∧
      modelBAEqRepaired ωBD 1 (80 / 9) a Ξ ψ t ∧
      modelBPsiEq ωBD Ξ ψ t := by
  intro ωBD a Ξ ψ
  have ht_pos : 0 < t := ht
  have hsq : modelBSq ωBD = 2 := modelBSq_negFiveSixths
  have hγ : modelBGamma ωBD = 6 / 5 := by rw [modelBGamma_def, hsq]; norm_num
  have ha_pos : 0 < a t := Real.rpow_pos_of_pos ht_pos _
  have hΞ_pos : 0 < Ξ t := Real.rpow_pos_of_pos ht_pos _
  have ha_ev_d : ∀ᶠ s in 𝓝 t, deriv a s = (22 / 9 : ℝ) * s ^ (13 / 9 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [show deriv a s = deriv (fun u : ℝ ↦ (1 : ℝ) * u ^ (22 / 9 : ℝ)) s by simp [a],
      rpow_deriv_on_Ioi hs]
    norm_num
  have ha_d : deriv a t = (22 / 9 : ℝ) * t ^ (13 / 9 : ℝ) := ha_ev_d.self_of_nhds
  have ha_dd : deriv (deriv a) t = (286 / 81 : ℝ) * t ^ (4 / 9 : ℝ) := by
    rw [Filter.EventuallyEq.deriv_eq ha_ev_d, rpow_deriv_on_Ioi ht_pos]
    norm_num
  have hΞ_ev_d : ∀ᶠ s in 𝓝 t, deriv Ξ s = (8 / 5 : ℝ) * s ^ (3 / 5 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [show deriv Ξ s = deriv (fun u : ℝ ↦ (1 : ℝ) * u ^ (8 / 5 : ℝ)) s by simp [Ξ],
      rpow_deriv_on_Ioi hs]
    norm_num
  have hΞ_d : deriv Ξ t = (8 / 5 : ℝ) * t ^ (3 / 5 : ℝ) := hΞ_ev_d.self_of_nhds
  have hΞ_dd : deriv (deriv Ξ) t = (24 / 25 : ℝ) * t ^ (-2 / 5 : ℝ) := by
    rw [Filter.EventuallyEq.deriv_eq hΞ_ev_d, rpow_deriv_on_Ioi ht_pos]
    norm_num
  have hψ_d : deriv ψ t = 0 := by simp [ψ]
  have hψ_dd : deriv (deriv ψ) t = 0 := by
    have hfun : deriv ψ = fun _ ↦ (0 : ℝ) := funext fun s ↦ by simp [ψ]
    rw [hfun, deriv_const']
  refine ⟨ha_pos, hΞ_pos, ?_, ?_, ?_, ?_⟩
  · rw [modelBConstraintRepaired_def, hsq, hγ, ha_d, hΞ_d, hψ_d]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    dsimp only [a, Ξ]
    have hp1 : (t ^ (22 / 9 : ℝ)) ^ (2 - (6 / 5 : ℝ)) = t ^ (88 / 45 : ℝ) := by
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hp2 : t ^ (22 / 9 : ℝ) / t ^ (8 / 5 : ℝ) = t ^ (38 / 45 : ℝ) := by
      rw [← Real.rpow_sub ht_pos]; norm_num
    have hp3 : (t ^ (8 / 5 : ℝ)) ^ ((3 + (2 : ℝ)) / 2) = t ^ (4 : ℝ) := by
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hp4 : t ^ (88 / 45 : ℝ) * t ^ (13 / 9 : ℝ) * t ^ (3 / 5 : ℝ) = t ^ (4 : ℝ) := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
    have hp5 : t ^ (88 / 45 : ℝ) * t ^ (38 / 45 : ℝ) * (t ^ (3 / 5 : ℝ)) ^ 2 = t ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast (t ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      norm_num
    rw [hp1, hp2, hp3]
    calc
      t ^ (88 / 45 : ℝ) *
            (2 * (22 / 9 * t ^ (13 / 9 : ℝ)) * (8 / 5 * t ^ (3 / 5 : ℝ)) -
              ωBD / 2 * t ^ (38 / 45 : ℝ) * (8 / 5 * t ^ (3 / 5 : ℝ)) ^ 2) -
          80 / 9 * t ^ (4 : ℝ)
        = (2 * (22 / 9) * (8 / 5)) *
              (t ^ (88 / 45 : ℝ) * t ^ (13 / 9 : ℝ) * t ^ (3 / 5 : ℝ)) -
            (ωBD / 2 * (8 / 5) ^ 2) *
              (t ^ (88 / 45 : ℝ) * t ^ (38 / 45 : ℝ) * (t ^ (3 / 5 : ℝ)) ^ 2) -
            80 / 9 * t ^ (4 : ℝ) := by ring
      _ = (2 * (22 / 9) * (8 / 5) - ωBD / 2 * (8 / 5) ^ 2 - 80 / 9) * t ^ (4 : ℝ) := by
            rw [hp4, hp5]; ring
      _ = 0 := by dsimp only [ωBD]; ring
  · rw [modelBXiEqRepaired_def, modelBXiExponent_def, hsq, hΞ_d, hΞ_dd]
    dsimp only [Ξ, ωBD]
    have hp : (8 / 5 * t ^ (3 / 5 : ℝ)) ^ 2 / t ^ (8 / 5 : ℝ) =
        (64 / 25 : ℝ) * t ^ (-2 / 5 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        mul_div_assoc, ← Real.rpow_sub ht_pos]
      norm_num
    rw [hp]
    ring
  · rw [modelBAEqRepaired_def, hsq, hγ, ha_d, ha_dd, hΞ_d, hψ_d]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    dsimp only [a, Ξ, ωBD]
    have hp1 : (t ^ (22 / 9 : ℝ)) ^ (-2 + (6 / 5 : ℝ)) = t ^ (-88 / 45 : ℝ) := by
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hp2 : (t ^ (8 / 5 : ℝ)) ^ ((1 + (2 : ℝ)) / 2) = t ^ (12 / 5 : ℝ) := by
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hp3 : t ^ (-88 / 45 : ℝ) * t ^ (12 / 5 : ℝ) = t ^ (4 / 9 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hp4 : (22 / 9 * t ^ (13 / 9 : ℝ)) ^ 2 / t ^ (22 / 9 : ℝ) =
        (484 / 81 : ℝ) * t ^ (4 / 9 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (13 / 9 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        mul_div_assoc, ← Real.rpow_sub ht_pos]
      norm_num
    have hp5 : t ^ (13 / 9 : ℝ) * (8 / 5 * t ^ (3 / 5 : ℝ) / t ^ (8 / 5 : ℝ)) =
        (8 / 5 : ℝ) * t ^ (4 / 9 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub ht_pos, mul_comm (t ^ (13 / 9 : ℝ)), mul_assoc,
        ← Real.rpow_add ht_pos]
      norm_num
    have hp6 : t ^ (22 / 9 : ℝ) * (8 / 5 * t ^ (3 / 5 : ℝ) / t ^ (8 / 5 : ℝ)) ^ 2 =
        (64 / 25 : ℝ) * t ^ (4 / 9 : ℝ) := by
      rw [mul_div_assoc, mul_pow, ← Real.rpow_sub ht_pos,
        ← Real.rpow_natCast (t ^ (3 / 5 - 8 / 5 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        mul_comm (t ^ (22 / 9 : ℝ)), mul_assoc, ← Real.rpow_add ht_pos]
      norm_num
    rw [hp1, hp2, hp4]
    calc
      (286 / 81 : ℝ) * t ^ (4 / 9 : ℝ)
        = (80 / 9 : ℝ) * (3 + 2) / (2 * 2) * (t ^ (-88 / 45 : ℝ) * t ^ (12 / 5 : ℝ)) -
            2 * 2 / (3 + 2) * ((484 / 81 : ℝ) * t ^ (4 / 9 : ℝ)) +
            3 * (-5 / 6) * (2 + 1) / (2 * (3 + 2)) * (22 / 9) *
              (t ^ (13 / 9 : ℝ) * (8 / 5 * t ^ (3 / 5 : ℝ) / t ^ (8 / 5 : ℝ))) -
            (-5 / 6) * (1 + -5 / 6) / (2 * (3 + 2 * (-5 / 6))) *
              (t ^ (22 / 9 : ℝ) * (8 / 5 * t ^ (3 / 5 : ℝ) / t ^ (8 / 5 : ℝ)) ^ 2) := by
          rw [hp3, hp5, hp6]; ring
      _ = _ := by ring
  · rw [modelBPsiEq_def, hψ_d, hψ_dd]
    ring

/-- Case-1 erratum: the literal compiled Model B constraint equation (`+ V₀ Ξ^{(3+sq)/2}`)
fails at `t = 1` on a genuine positive solution of all four repaired Model B field equations
with `deriv ψ 1 ≠ 0` (`ω_BD = 0, F₀ = 1, V₀ = 6`). -/
theorem erratum_modelBConstraint_literal_false :
    ∃ (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ),
      0 < 3 + 2 * ωBD ∧ 4 + 3 * ωBD ≠ 0 ∧ F₀ ≠ 0 ∧
      (∀ t ∈ Ioi (3 / 4 : ℝ), 0 < a t ∧ 0 < Ξ t) ∧
      (∀ t ∈ Ioi (3 / 4 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBPsiEq ωBD Ξ ψ t) ∧
      ¬ modelBConstraintLiteral ωBD F₀ V₀ a Ξ ψ 1 := by
  refine ⟨0, 1, 6,
    fun s ↦ Real.sqrt (s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2),
    fun s ↦ s,
    fun s ↦ -(3 / 2 : ℝ) * s ^ (-2 : ℝ),
    by norm_num, by norm_num, by norm_num,
    fun t ht ↦
      ⟨(modelB_omega0_psi_solution_holds ht).1, (modelB_omega0_psi_solution_holds ht).2.1⟩,
    fun t ht ↦ (modelB_omega0_psi_solution_holds ht).2.2, ?_⟩
  intro hlit
  have hrep := (modelB_omega0_psi_solution_holds (by norm_num : (1 : ℝ) ∈ Ioi (3 / 4 : ℝ))).2.2.1
  rw [modelBConstraintLiteral_def] at hlit
  rw [modelBConstraintRepaired_def] at hrep
  have hdiff : (12 : ℝ) * (1 : ℝ) ^ ((3 + modelBSq 0) / 2) = 0 := by
    linear_combination hlit - hrep
  norm_num at hdiff

/-- Case-1 erratum: the literal compiled `Ξ''` equation (`\label{s11}`, missing the leading
minus sign) fails at `t = 1` on the exact positive power-law solution at `ω_BD = -5 / 6`. -/
theorem erratum_modelBXiEq_literal_false :
    ∃ (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ),
      0 < 3 + 2 * ωBD ∧ 4 + 3 * ωBD ≠ 0 ∧ F₀ ≠ 0 ∧
      (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < Ξ t) ∧
      (∀ t ∈ Ioi (0 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBPsiEq ωBD Ξ ψ t) ∧
      ¬ modelBXiEqLiteral ωBD Ξ 1 := by
  refine ⟨-5 / 6, 1, 80 / 9,
    fun s ↦ s ^ (22 / 9 : ℝ), fun s ↦ s ^ (8 / 5 : ℝ), fun _ ↦ 0,
    by norm_num, by norm_num, by norm_num,
    fun t ht ↦ ⟨(modelB_negFiveSixths_powerLaw_holds ht).1,
      (modelB_negFiveSixths_powerLaw_holds ht).2.1⟩,
    fun t ht ↦ (modelB_negFiveSixths_powerLaw_holds ht).2.2, ?_⟩
  intro hlit
  have hrep := (modelB_negFiveSixths_powerLaw_holds (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))).2.2.2.1
  rw [modelBXiEqLiteral_def] at hlit
  rw [modelBXiEqRepaired_def] at hrep
  rw [Real.one_rpow, div_one] at hlit hrep
  have hdiff : modelBXiExponent (-5 / 6) * deriv (fun s : ℝ ↦ s ^ (8 / 5 : ℝ)) 1 ^ 2 = 0 := by
    linarith [hlit, hrep]
  have hexp : modelBXiExponent (-5 / 6) = -3 / 8 := by
    rw [modelBXiExponent_def, modelBSq_negFiveSixths]
    norm_num
  rw [hexp, unit_rpow_deriv_at_one] at hdiff
  norm_num at hdiff

/-- Case-1 erratum: the literal compiled `a''` equation fails at `t = 1` both on a smooth
`ψ' ≠ 0` solution (`ω_BD = 0, F₀ = 1, V₀ = 6`, where `ψ'` and `V₀` are misstated) and on the
`ω_BD = -5 / 6` power-law solution (where the `V₀`, `a' Ξ'/Ξ`, and `a (Ξ'/Ξ)²` coefficients are
also miscalculated). -/
theorem erratum_modelBAEq_literal_false :
    (∃ (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ),
      0 < 3 + 2 * ωBD ∧ 4 + 3 * ωBD ≠ 0 ∧ F₀ ≠ 0 ∧
      (∀ t ∈ Ioi (3 / 4 : ℝ), 0 < a t ∧ 0 < Ξ t) ∧
      deriv ψ 1 ≠ 0 ∧
      (∀ t ∈ Ioi (3 / 4 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBPsiEq ωBD Ξ ψ t) ∧
      ¬ modelBAEqLiteral ωBD V₀ a Ξ 1) ∧
    (∃ (ωBD F₀ V₀ : ℝ) (a Ξ ψ : ℝ → ℝ),
      0 < 3 + 2 * ωBD ∧ 4 + 3 * ωBD ≠ 0 ∧ F₀ ≠ 0 ∧
      (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < Ξ t) ∧
      (∀ t ∈ Ioi (0 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
        modelBPsiEq ωBD Ξ ψ t) ∧
      ¬ modelBAEqLiteral ωBD V₀ a Ξ 1) := by
  refine ⟨?_, ?_⟩
  · refine ⟨0, 1, 6,
      fun s ↦ Real.sqrt (s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2),
      fun s ↦ s,
      fun s ↦ -(3 / 2 : ℝ) * s ^ (-2 : ℝ),
      by norm_num, by norm_num, by norm_num,
      fun t ht ↦ ⟨(modelB_omega0_psi_solution_holds ht).1,
        (modelB_omega0_psi_solution_holds ht).2.1⟩,
      ?_, fun t ht ↦ (modelB_omega0_psi_solution_holds ht).2.2, ?_⟩
    · rw [rpow_deriv_on_Ioi (by norm_num : (0 : ℝ) < 1)]
      norm_num
    · intro hlit
      have hrep :=
        (modelB_omega0_psi_solution_holds (by norm_num : (1 : ℝ) ∈ Ioi (3 / 4 : ℝ))).2.2
      have ha1 : Real.sqrt ((1 : ℝ) ^ 4 - 3 / 2 * (1 : ℝ) ^ (-2 : ℝ) + 9 / 2) = 2 := by
        rw [Real.one_rpow, show (1 : ℝ) ^ 4 - 3 / 2 * 1 + 9 / 2 = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hg_deriv : HasDerivAt (fun s : ℝ ↦ s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2)
          (7 : ℝ) 1 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 4) 4 1 := by simpa using (hasDerivAt_pow 4 (1 : ℝ))
        have h2 : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r ^ (-2 : ℝ)) (-3) 1 := by
          refine ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl one_ne_zero)).const_mul
            (3 / 2 : ℝ)).congr_deriv ?_
          norm_num
        exact ((h1.sub h2).add_const (9 / 2 : ℝ)).congr_deriv (by norm_num)
      have ha_d : deriv (fun s : ℝ ↦ Real.sqrt (s ^ 4 - (3 / 2 : ℝ) * s ^ (-2 : ℝ) + 9 / 2)) 1 =
          7 / 4 := by
        rw [(hasDerivAt_sqrt_comp hg_deriv (by rw [Real.one_rpow]; norm_num)).deriv, ha1]
        norm_num
      have hξ_d : deriv (fun s : ℝ ↦ s) 1 = 1 := by change deriv id 1 = 1; simp
      have hψ_d : deriv (fun s : ℝ ↦ -(3 / 2 : ℝ) * s ^ (-2 : ℝ)) 1 = 3 := by
        rw [rpow_deriv_on_Ioi (by norm_num : (0 : ℝ) < 1)]; norm_num
      have hγ0 : modelBGamma 0 = 1 := by rw [modelBGamma_def, modelBSq_zero]; norm_num
      have hr3 : Real.sqrt (3 + 2 * (0 : ℝ)) = Real.sqrt 3 := by norm_num
      have h3r : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [modelBAEqLiteral_def] at hlit
      have hre := hrep.2.2.1
      rw [modelBAEqRepaired_def] at hre
      rw [hre, ha1, ha_d, hξ_d, hψ_d, modelBSq_zero, hγ0, hr3] at hlit
      simp only [zero_mul, mul_zero, zero_div, sub_zero, add_zero, Real.one_rpow] at hlit
      rw [h3r, show (2 : ℝ) ^ (-2 + 1 : ℝ) = 1 / 2 by norm_num] at hlit
      have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [h3ne] at hlit
      linarith
  · refine ⟨-5 / 6, 1, 80 / 9,
      fun s ↦ s ^ (22 / 9 : ℝ), fun s ↦ s ^ (8 / 5 : ℝ), fun _ ↦ 0,
      by norm_num, by norm_num, by norm_num,
      fun t ht ↦ ⟨(modelB_negFiveSixths_powerLaw_holds ht).1,
        (modelB_negFiveSixths_powerLaw_holds ht).2.1⟩,
      fun t ht ↦ (modelB_negFiveSixths_powerLaw_holds ht).2.2, ?_⟩
    intro hlit
    have hrep := (modelB_negFiveSixths_powerLaw_holds
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))).2.2.2.2.1
    rw [modelBAEqLiteral_def] at hlit
    rw [modelBAEqRepaired_def] at hrep
    rw [hrep] at hlit
    have hγ : modelBGamma (-5 / 6) = 6 / 5 := by
      rw [modelBGamma_def, modelBSq_negFiveSixths]; norm_num
    have ha_d : deriv (fun s : ℝ ↦ s ^ (22 / 9 : ℝ)) 1 = 22 / 9 := unit_rpow_deriv_at_one _
    have hΞ_d : deriv (fun s : ℝ ↦ s ^ (8 / 5 : ℝ)) 1 = 8 / 5 := unit_rpow_deriv_at_one _
    have hψ_d : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by simp
    have hr : Real.sqrt (3 + 2 * (-5 / 6 : ℝ)) = 2 / Real.sqrt 3 := by
      rw [show (3 + 2 * (-5 / 6 : ℝ)) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hr32 : (3 + 2 * (-5 / 6 : ℝ)) ^ (3 / 2 : ℝ) = 8 / (3 * Real.sqrt 3) := by
      have h1 : (4 / 3 : ℝ) ^ (3 / 2 : ℝ) = (4 / 3 : ℝ) * Real.sqrt (4 / 3) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [show (3 + 2 * (-5 / 6 : ℝ)) = 4 / 3 by norm_num, h1,
        show (4 / 3 : ℝ) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [modelBSq_negFiveSixths, hγ, ha_d, hΞ_d, hψ_d, hr, hr32, Real.one_rpow] at hlit
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpos : Real.sqrt 3 * (Real.sqrt 3 + 2) ≠ 0 := by positivity
    field_simp [h3ne, hpos] at hlit
    nlinarith [h3sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end Papers.arxiv_2206_03302

end
