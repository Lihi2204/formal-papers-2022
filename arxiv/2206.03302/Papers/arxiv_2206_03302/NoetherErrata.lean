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
public import Papers.arxiv_2206_03302.NoetherFramework
public import Papers.arxiv_2206_03302.NoetherSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 1 Noether-Symmetry Errata (`arXiv:2206.03302v1`)

Establishes Fréchet differentiability and directional-derivative formulas on `positiveConfigDomain`
for the four literal Proposition 1 symmetry vectors (`symX4Literal_q`, `symX3BarLiteral_q`,
`symX4BarLiteral_q`, `symX5Literal_q`) from Section 3 of `arXiv:2206.03302v1`,
and proves explicit Case-1 counterexamples showing that none of them satisfies
`isNoetherSymmetry` for any boundary function `B`. All results hold under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03302.hasFDerivAt_symX4Literal_q`,
  `Papers.arxiv_2206_03302.differentiableAt_symX4Literal_q`,
  `Papers.arxiv_2206_03302.fderiv_symX4Literal_q_apply`: Fréchet derivative API for literal
  `X_4` on `positiveConfigDomain`.
* `Papers.arxiv_2206_03302.hasFDerivAt_symX3BarLiteral_q`,
  `Papers.arxiv_2206_03302.differentiableAt_symX3BarLiteral_q`,
  `Papers.arxiv_2206_03302.fderiv_symX3BarLiteral_q_apply`: Fréchet derivative API for literal
  `\bar{X}_3` on `positiveConfigDomain`.
* `Papers.arxiv_2206_03302.hasFDerivAt_symX4BarLiteral_q`,
  `Papers.arxiv_2206_03302.differentiableAt_symX4BarLiteral_q`,
  `Papers.arxiv_2206_03302.fderiv_symX4BarLiteral_q_apply`: Fréchet derivative API for literal
  `\bar{X}_4` on `positiveConfigDomain`.
* `Papers.arxiv_2206_03302.hasFDerivAt_symX5Literal_q`,
  `Papers.arxiv_2206_03302.differentiableAt_symX5Literal_q`,
  `Papers.arxiv_2206_03302.fderiv_symX5Literal_q_apply`: Global Fréchet derivative API for
  literal `X_5`.
* `Papers.arxiv_2206_03302.erratum_X4Literal_false`,
  `Papers.arxiv_2206_03302.erratum_X3BarLiteral_false`,
  `Papers.arxiv_2206_03302.erratum_X4BarLiteral_false`,
  `Papers.arxiv_2206_03302.erratum_X5Literal_false`: Explicit counterexamples on
  `positiveConfigDomain` refuting the literal Proposition 1 symmetries across all boundary
  functions `B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ`.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec3}`, Proposition 1,
  lines 349–373).

## Formalization Notes

* Proposition 1 (`X_4`, lines 356–358): the `∂_ψ` component prints `2 / F₀²` instead of
  `1 / F₀²` (`erratum_X4Literal_false`, repaired in `symX4Repaired_q`).
* Proposition 1 (`\bar{X}_3`, lines 360–365): the `∂_φ` component prints `6 / √(3(3 + 2 ω_BD))`
  instead of `6 / (3 + √(3(3 + 2 ω_BD)))` (`erratum_X3BarLiteral_false`, repaired in
  `symX3BarRepaired_q`).
* Proposition 1 (`\bar{X}_4`, lines 365–369): omits `6 / (3 + √(3(3 + 2 ω_BD)))` in `∂_φ` and
  prints `8` instead of `24 / (3 + √(3(3 + 2 ω_BD)))` in `∂_ψ` (`erratum_X4BarLiteral_false`,
  repaired in `symX4BarRepaired_q`).
* Proposition 1 (`X_5`, lines 370–373): the `∂_ψ` component prints
  `-(√(3(3 + 2 ω_BD)) + 1) / (4 F₀²) ψ` instead of `(1/2 - κ) ψ` (`erratum_X5Literal_false`,
  repaired in `symX5Repaired_q`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Set Topology

/-! ### 1. Fréchet Derivatives of Literal Proposition 1 Generators -/

private lemma smul_mkConfig_eq_local (s a φ ψ : ℝ) :
    s • mkConfig a φ ψ = mkConfig (s * a) (s * φ) (s * ψ) := by
  ext i
  fin_cases i <;> simp [mkConfig_apply]

/-- Fréchet derivative of `symX4Literal_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX4Literal_q (ωBD F₀ : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX4Literal_q ωBD F₀)
      ((((-(q 2 / 3) • phaseCoordProj 0 - (q 0 / 3) • phaseCoordProj 2).smulRight
          (mkConfig 1 0 0)) +
        ((q 2 • phaseCoordProj 1 + q 1 • phaseCoordProj 2).smulRight (mkConfig 0 1 0))) +
        (((2 / F₀ ^ 2) •
          ((q 0)⁻¹ • phaseCoordProj 0 - ((1 + ωBD) / q 1) • phaseCoordProj 1)).smulRight
          (mkConfig 0 0 1))) (t, q) := by
  have haux := hasFDerivAt_symX4_aux (2 / F₀ ^ 2) ωBD (t := t) hq
  refine haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [symX4Literal_q_apply]

/-- `symX4Literal_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX4Literal_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX4Literal_q ωBD F₀) (t, q) :=
  (hasFDerivAt_symX4Literal_q ωBD F₀ hq).differentiableAt

/-- Directional derivative of `symX4Literal_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem fderiv_symX4Literal_q_apply (ωBD F₀ : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX4Literal_q ωBD F₀) (t, q) w =
      mkConfig (-(w.2 0) / 3 * q 2 - q 0 / 3 * w.2 2)
        (w.2 1 * q 2 + q 1 * w.2 2)
        (2 / F₀ ^ 2 * (w.2 0 / q 0 - (1 + ωBD) * (w.2 1 / q 1))) := by
  rw [(hasFDerivAt_symX4Literal_q ωBD F₀ hq).fderiv, smulRight_mkConfig_apply]
  congr 1
  · simp only [sub_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · simp only [add_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul]
    ring
  · simp only [sub_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring

/-- Fréchet derivative of `symX3BarLiteral_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX3BarLiteral_q (ωBD : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX3BarLiteral_q ωBD)
      ((((q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) • ((beta1 ωBD / q 1) • phaseCoordProj 1 +
          (beta2 ωBD / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((-(6 / Real.sqrt (3 * (3 + 2 * ωBD))) *
            (q 1 ^ (beta1 ωBD + 1) * q 0 ^ (beta2 ωBD - 1))) •
          (((beta1 ωBD + 1) / q 1) • phaseCoordProj 1 +
            ((beta2 ωBD - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (mkConfig 0 0 1)) (t, q) := by
  have haux := hasFDerivAt_symX3Bar_aux (6 / Real.sqrt (3 * (3 + 2 * ωBD)))
    (beta1 ωBD) (beta2 ωBD) (t := t) hq
  refine haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [symX3BarLiteral_q_apply]

/-- `symX3BarLiteral_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX3BarLiteral_q (ωBD : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX3BarLiteral_q ωBD) (t, q) :=
  (hasFDerivAt_symX3BarLiteral_q ωBD hq).differentiableAt

/-- Directional derivative of `symX3BarLiteral_q` at `(t, q)` for
`q ∈ positiveConfigDomain`. -/
theorem fderiv_symX3BarLiteral_q_apply (ωBD : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX3BarLiteral_q ωBD) (t, q) w =
      (q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) •
        mkConfig (beta2 ωBD * (w.2 0 / q 0) + beta1 ωBD * (w.2 1 / q 1))
          (-(6 / Real.sqrt (3 * (3 + 2 * ωBD))) * (q 1 / q 0) *
            ((beta2 ωBD - 1) * (w.2 0 / q 0) + (beta1 ωBD + 1) * (w.2 1 / q 1)))
          0 := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [(hasFDerivAt_symX3BarLiteral_q ωBD hq).fderiv, smulRight_mkConfig_apply,
    smul_mkConfig_eq_local]
  simp only [add_apply, smul_apply, phaseCoordProj_apply, zero_apply, smul_eq_mul, mul_zero]
  rw [Real.rpow_add_one hq1.ne', Real.rpow_sub_one hq0.ne']
  congr 1 <;> ring

/-- Fréchet derivative of `symX4BarLiteral_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX4BarLiteral_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX4BarLiteral_q ωBD F₀)
      (let sq := Real.sqrt (3 * (3 + 2 * ωBD))
      let c₂ := 8 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1))
      let β₁ := beta1 ωBD
      let β₂ := beta2 ωBD
      let γ := -(1 + sq) / 2
      ((-(q 1 ^ β₁ * q 0 ^ β₂) • phaseCoordProj 2 -
          (q 2 * (q 1 ^ β₁ * q 0 ^ β₂)) • ((β₁ / q 1) • phaseCoordProj 1 +
            (β₂ / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((1 * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) • phaseCoordProj 2 +
          (1 * q 2 * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) •
            (((β₁ + 1) / q 1) • phaseCoordProj 1 +
              ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        ((c₂ * (q 1 ^ (β₁ + γ) * q 0 ^ (β₂ - 1))) •
          (((β₁ + γ) / q 1) • phaseCoordProj 1 +
            ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 0 1)) (t, q) := by
  have haux := hasFDerivAt_symX4Bar_aux 1
    (8 * (ωBD + 3 / 2) / (F₀ ^ 2 * (Real.sqrt (3 * (3 + 2 * ωBD)) + 1)))
    (beta1 ωBD) (beta2 ωBD) (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2) (t := t) hq
  refine haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [symX4BarLiteral_q_apply]
  dsimp only
  congr 1
  ext i
  fin_cases i
  · simp [mkConfig_apply]
  · simp [mkConfig_apply]
  · simp [mkConfig_apply, div_div]

/-- `symX4BarLiteral_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX4BarLiteral_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX4BarLiteral_q ωBD F₀) (t, q) :=
  (hasFDerivAt_symX4BarLiteral_q ωBD F₀ hq).differentiableAt

/-- Directional derivative of `symX4BarLiteral_q` at `(t, q)` for
`q ∈ positiveConfigDomain`. -/
theorem fderiv_symX4BarLiteral_q_apply (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX4BarLiteral_q ωBD F₀) (t, q) w =
      let sq := Real.sqrt (3 * (3 + 2 * ωBD))
      let c₂ := 8 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1))
      let β₁ := beta1 ωBD
      let β₂ := beta2 ωBD
      let γ := -(1 + sq) / 2
      (q 1 ^ β₁ * q 0 ^ β₂) •
        mkConfig
          (-(w.2 2) - q 2 * (β₂ * (w.2 0 / q 0) + β₁ * (w.2 1 / q 1)))
          (q 1 / q 0 * (w.2 2 + q 2 * ((β₂ - 1) * (w.2 0 / q 0) +
            (β₁ + 1) * (w.2 1 / q 1))))
          (c₂ / q 0 * q 1 ^ γ * ((β₂ - 1) * (w.2 0 / q 0) + (β₁ + γ) * (w.2 1 / q 1))) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [(hasFDerivAt_symX4BarLiteral_q ωBD F₀ hq).fderiv, smulRight_mkConfig_apply,
    smul_mkConfig_eq_local]
  simp only [sub_apply, add_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul]
  rw [Real.rpow_add_one hq1.ne', Real.rpow_sub_one hq0.ne', Real.rpow_add hq1]
  congr 1 <;> ring

/-- Fréchet derivative of `symX5Literal_q ωBD F₀` at any point `p`. -/
theorem hasFDerivAt_symX5Literal_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (symX5Literal_q ωBD F₀)
      (((-(1 / 3 : ℝ)) • phaseCoordProj 0).smulRight (mkConfig 1 0 0) +
        (phaseCoordProj 1).smulRight (mkConfig 0 1 0) +
        ((-(Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / (4 * F₀ ^ 2)) •
          phaseCoordProj 2).smulRight (mkConfig 0 0 1)) p := by
  have h0 : HasFDerivAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ -(x.2 0) / 3)
      ((-(1 / 3 : ℝ)) • phaseCoordProj 0) p := by
    refine (((hasFDerivAt_phaseCoord 0 p).const_mul (-(1 / 3 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]
  refine (hasFDerivAt_mkConfig h0 (hasFDerivAt_phaseCoord 1 p)
    ((hasFDerivAt_phaseCoord 2 p).const_smul
      (-(Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / (4 * F₀ ^ 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [symX5Literal_q_apply]
  rfl

/-- `symX5Literal_q ωBD F₀` is differentiable everywhere. -/
theorem differentiableAt_symX5Literal_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (symX5Literal_q ωBD F₀) p :=
  (hasFDerivAt_symX5Literal_q ωBD F₀ p).differentiableAt

/-- Directional derivative of `symX5Literal_q ωBD F₀`. -/
@[simp]
theorem fderiv_symX5Literal_q_apply (ωBD F₀ : ℝ) (p w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX5Literal_q ωBD F₀) p w =
      mkConfig (-(w.2 0) / 3) (w.2 1)
        (-(Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / (4 * F₀ ^ 2) * w.2 2) := by
  rw [(hasFDerivAt_symX5Literal_q ωBD F₀ p).fderiv, smulRight_mkConfig_apply]
  congr 1
  · simp only [smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · simp only [phaseCoordProj_apply]
  · simp only [smul_apply, phaseCoordProj_apply, smul_eq_mul]

/-! ### 2. Case-1 Counterexamples for Literal Proposition 1 Generators -/

private lemma timeDepLagrangianVariation_zero_ξ_second_diff_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E × E → ℝ) (η : ℝ × E → E) (B : ℝ × E → ℝ) (t : ℝ) (q v₁ : E)
    (h1 : isNoetherSymmetry L 0 η B t (q, v₁))
    (h2 : isNoetherSymmetry L 0 η B t (q, -v₁))
    (h0 : isNoetherSymmetry L 0 η B t (q, 0)) :
    timeDepLagrangianVariation L 0 η t (q, v₁) +
      timeDepLagrangianVariation L 0 η t (q, -v₁) -
      2 * timeDepLagrangianVariation L 0 η t (q, 0) = 0 := by
  rw [isNoetherSymmetry_def] at h1 h2 h0
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, mul_zero, add_zero] at h1 h2 h0
  rw [h1, h2, h0]
  have hlin : fderiv ℝ B (t, q) (1, v₁) + fderiv ℝ B (t, q) (1, -v₁) -
      2 * fderiv ℝ B (t, q) (1, (0 : E)) =
      fderiv ℝ B (t, q) ((1, v₁) + (1, -v₁) - (2 : ℝ) • (1, (0 : E))) := by
    rw [map_sub, map_add, map_smul, smul_eq_mul]
  have hvec : ((1 : ℝ), v₁) + ((1 : ℝ), -v₁) - (2 : ℝ) • ((1 : ℝ), (0 : E)) = 0 := by
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      norm_num
    · simp
  rw [hlin, hvec, map_zero]

private lemma not_exists_isNoetherSymmetry_zero_ξ_of_second_diff_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E × E → ℝ) (η : ℝ × E → E) (t : ℝ) (q v₁ : E)
    (hne : timeDepLagrangianVariation L 0 η t (q, v₁) +
      timeDepLagrangianVariation L 0 η t (q, -v₁) -
      2 * timeDepLagrangianVariation L 0 η t (q, 0) ≠ 0) :
    ¬ ∃ B : ℝ × E → ℝ, ∀ v : E, isNoetherSymmetry L 0 η B t (q, v) := by
  rintro ⟨B, hB⟩
  exact hne (timeDepLagrangianVariation_zero_ξ_second_diff_eq_zero L η B t q v₁
    (hB v₁) (hB (-v₁)) (hB 0))

private lemma omega0_modelB_params :
    Real.sqrt (3 * (3 + 2 * (0 : ℝ))) = 3 ∧
      beta1 0 = 0 ∧ beta2 0 = -1 ∧ modelBKappa 0 = 3 / 2 ∧ modelBLam 0 = 3 := by
  have hs : Real.sqrt (3 * (3 + 2 * (0 : ℝ))) = 3 := by
    rw [show (3 * (3 + 2 * (0 : ℝ)) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [beta1_apply]
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [zero_add, mul_zero, add_zero]
    field_simp [h3]
    ring
  · rw [beta2_apply, hs]
    norm_num
  · rw [modelBKappa_apply, hs]
    norm_num
  · rw [modelBLam_apply, modelBKappa_apply, hs]
    norm_num

/-- Case-1 erratum (`X_4`): the literal coefficient `2 / F₀²` fails `isNoetherSymmetry` on
`positiveConfigDomain` at `(ω_BD, F₀, V₀) = (1, 1, 1)`, `q = (1, 1, 0)` for every boundary
function `B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem erratum_X4Literal_false :
    let q := mkConfig 1 1 0
    q ∈ positiveConfigDomain ∧
      ¬ ∃ B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian 1 1 1 (1 / 2) 1)
          0 (symX4Literal_q 1 1) B 0 (q, v) := by
  refine ⟨by simp, ?_⟩
  have hq : mkConfig 1 1 0 ∈ positiveConfigDomain := by simp
  refine not_exists_isNoetherSymmetry_zero_ξ_of_second_diff_ne_zero _ _ 0 (mkConfig 1 1 0)
    (mkConfig 1 0 1) ?_
  have hvar (v : EuclideanSpace ℝ (Fin 3)) :
      timeDepLagrangianVariation (fun _ ↦ jordanPowerLagrangian 1 1 1 (1 / 2) 1)
        0 (symX4Literal_q 1 1) 0 (mkConfig 1 1 0, v) = -(v 0 * v 2) + 2 * (v 1 * v 2) := by
    rw [timeDepLagrangianVariation_jordanPower_zero_ξ 1 1 1 (1 / 2) 1 0 hq v,
      fderiv_symX4Literal_q_apply 1 1 hq, symX4Literal_q_apply]
    simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
      mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.one_rpow, div_one, Real.log_one, mul_zero, add_zero, one_pow, mul_one, one_div]
    ring
  rw [hvar, hvar, hvar]
  simp [mkConfig_apply]

/-- Case-1 erratum (`\bar{X}_3`): the literal factor `6 / √(3(3 + 2 ω_BD))` fails
`isNoetherSymmetry` on `positiveConfigDomain` at `(ω_BD, F₀, V₀) = (0, 1, 1)`,
`q = (1, 1, 0)` for every boundary function `B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem erratum_X3BarLiteral_false :
    let q := mkConfig 1 1 0
    q ∈ positiveConfigDomain ∧
      ¬ ∃ B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        isNoetherSymmetry
          (fun _ ↦ jordanPowerLagrangian 0 1 1 (modelBKappa 0) (modelBLam 0))
          0 (symX3BarLiteral_q 0) B 0 (q, v) := by
  refine ⟨by simp, ?_⟩
  have hq : mkConfig 1 1 0 ∈ positiveConfigDomain := by simp
  obtain ⟨hs, hβ1, hβ2, hκ, hlam⟩ := omega0_modelB_params
  refine not_exists_isNoetherSymmetry_zero_ξ_of_second_diff_ne_zero _ _ 0 (mkConfig 1 1 0)
    (mkConfig 1 0 0) ?_
  have hvar (v : EuclideanSpace ℝ (Fin 3)) :
      timeDepLagrangianVariation
        (fun _ ↦ jordanPowerLagrangian 0 1 1 (modelBKappa 0) (modelBLam 0))
        0 (symX3BarLiteral_q 0) 0 (mkConfig 1 1 0, v) =
        3 * v 0 ^ 2 - 3 * (v 0 * v 1) + (3 / 2 : ℝ) * v 2 ^ 2 - 3 := by
    rw [timeDepLagrangianVariation_jordanPower_zero_ξ 0 1 1 (modelBKappa 0) (modelBLam 0) 0 hq v,
      fderiv_symX3BarLiteral_q_apply 0 hq, symX3BarLiteral_q_apply]
    simp_rw [smul_mkConfig_eq_local]
    simp only [hβ1, hβ2, hκ, hlam, hs, jordanPosDerivLM_apply, jordanVelDerivLM_apply,
      powerCoupling_apply, mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.one_rpow]
    ring
  rw [hvar, hvar, hvar]
  simp [mkConfig_apply]

/-- Case-1 erratum (`\bar{X}_4`): the literal generator missing `6 / (3 + s)` in `∂_φ` and
using `8` instead of `24 / (3 + s)` in `∂_ψ` fails `isNoetherSymmetry` on
`positiveConfigDomain` at `(ω_BD, F₀, V₀) = (0, 1, 1)`, `q = (1, 1, 0)` for every boundary
function `B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem erratum_X4BarLiteral_false :
    let q := mkConfig 1 1 0
    q ∈ positiveConfigDomain ∧
      ¬ ∃ B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        isNoetherSymmetry
          (fun _ ↦ jordanPowerLagrangian 0 1 1 (modelBKappa 0) (modelBLam 0))
          0 (symX4BarLiteral_q 0 1) B 0 (q, v) := by
  refine ⟨by simp, ?_⟩
  have hq : mkConfig 1 1 0 ∈ positiveConfigDomain := by simp
  obtain ⟨hs, hβ1, hβ2, hκ, hlam⟩ := omega0_modelB_params
  refine not_exists_isNoetherSymmetry_zero_ξ_of_second_diff_ne_zero _ _ 0 (mkConfig 1 1 0)
    (mkConfig 1 0 1) ?_
  have hvar (v : EuclideanSpace ℝ (Fin 3)) :
      timeDepLagrangianVariation
        (fun _ ↦ jordanPowerLagrangian 0 1 1 (modelBKappa 0) (modelBLam 0))
        0 (symX4BarLiteral_q 0 1) 0 (mkConfig 1 1 0, v) =
        3 * (v 0 * v 2) + 3 * (v 1 * v 2) := by
    rw [timeDepLagrangianVariation_jordanPower_zero_ξ 0 1 1 (modelBKappa 0) (modelBLam 0) 0 hq v,
      fderiv_symX4BarLiteral_q_apply 0 1 hq, symX4BarLiteral_q_apply]
    dsimp only
    simp_rw [smul_mkConfig_eq_local]
    simp only [hβ1, hβ2, hκ, hlam, hs, jordanPosDerivLM_apply, jordanVelDerivLM_apply,
      powerCoupling_apply, mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.one_rpow]
    ring
  rw [hvar, hvar, hvar]
  simp [mkConfig_apply]

/-- Case-1 erratum (`X_5`): the literal `∂_ψ` coefficient
`-(√(3(3 + 2 ω_BD)) + 1) / (4 F₀²) ψ` fails `isNoetherSymmetry` on `positiveConfigDomain` at
`(ω_BD, F₀, V₀, κ) = (0, 1, 1, 0)`, `q = (1, 1, 1)` for every boundary function
`B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ`. -/
theorem erratum_X5Literal_false :
    let q := mkConfig 1 1 1
    q ∈ positiveConfigDomain ∧
      ¬ ∃ B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
        isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian 0 1 1 0 1)
          0 (symX5Literal_q 0 1) B 0 (q, v) := by
  refine ⟨by simp, ?_⟩
  have hq : mkConfig 1 1 1 ∈ positiveConfigDomain := by simp
  obtain ⟨hs, _⟩ := omega0_modelB_params
  refine not_exists_isNoetherSymmetry_zero_ξ_of_second_diff_ne_zero _ _ 0 (mkConfig 1 1 1)
    (mkConfig 0 0 1) ?_
  have hvar (v : EuclideanSpace ℝ (Fin 3)) :
      timeDepLagrangianVariation (fun _ ↦ jordanPowerLagrangian 0 1 1 0 1)
        0 (symX5Literal_q 0 1) 0 (mkConfig 1 1 1, v) = (3 / 2 : ℝ) * v 2 ^ 2 := by
    rw [timeDepLagrangianVariation_jordanPower_zero_ξ 0 1 1 0 1 0 hq v,
      fderiv_symX5Literal_q_apply, symX5Literal_q_apply]
    simp only [hs, jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
      mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.rpow_zero, Real.rpow_one]
    ring
  rw [hvar, hvar, hvar]
  simp [mkConfig_apply]

end Papers.arxiv_2206_03302

end
