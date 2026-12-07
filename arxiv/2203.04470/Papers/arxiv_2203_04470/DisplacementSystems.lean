/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v2),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Composition

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dissipative Systems with Displacement-Dependent Coefficients

This module formalizes dissipative systems with displacement-dependent coefficients:

1. **Operators and generating functions**: `dispDepDissipativeOp`, `spatialAntideriv` (with
   `hasDerivAt_spatialAntideriv`), `dispDepGen`, `dispDepC`, `dispDepNullLagrangian`,
   `dispDepZeroBetaGen`, `dispDepZeroBetaC`, and `dispDepZeroBetaNullLagrangian`, with
   `genNullLagrangian` identifications.
2. **Explicit null equations of motion and general null condition**: `nullEOM_dispDep` and
   `nullEOM_dispDep_of_deriv_beta_eq_zero`, the repaired compatibility characterization
   `partialSnd_dispDepGen_eq_partialFst_iff` restoring the spatial factor `x` multiplying the
   bracket, and `dispDep_nullCondition_forces_const_beta` showing `deriv β₂ x = 0` from two
   distinct times.
3. **Constant-damping family (`β₀ ≠ 0`)**: `partialSnd_dispDepGen_constBeta_eq_partialFst_iff`
   (valid even if `γ₂ x = 0`), `eulerLagrangeOp_dispDepNullLagrangian_eq_zero`,
   `isNullLagrangianOn_dispDepNullLagrangian`, `contDiffOn_dispDepNullLagrangian`,
   `hasDerivAt_dispDepNullLagrangian`, and
   `eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff`.
4. **Three special cases**: `α₂ x = α₀ / x` (`α₀ ≠ -1` on `Ioi 0`), `α₂ x = 0` (`x ≠ 0`), and
   `β₀ = 0` (`γ₂ x = (c₃ / x) * exp (-Iα x)` on `0 ∉ I`).
5. **Discrepancy counterexamples and non-vacuity witnesses**: explicit witnesses refuting the
   printed , , and , plus non-vacuity trajectory
   witnesses for all three special cases.

## Main declarations

* `dispDepDissipativeOp`, `spatialAntideriv`, `hasDerivAt_spatialAntideriv`, `dispDepGen`,
  `dispDepC`, `dispDepNullLagrangian`, `dispDepNullLagrangian_eq_genNullLagrangian`,
  `dispDepZeroBetaGen`, `dispDepZeroBetaC`, `dispDepZeroBetaNullLagrangian`,
  `dispDepZeroBetaNullLagrangian_eq_genNullLagrangian`: core definitions, spatial antiderivative,
  and `genNullLagrangian` identities.
* `nullEOM_dispDep`, `nullEOM_dispDep_of_deriv_beta_eq_zero`,
  `partialSnd_dispDepGen_eq_partialFst_iff`, `dispDep_nullCondition_forces_const_beta`:
  explicit `nullEOM` formulas, repaired , and forced constancy `deriv β₂ x = 0`.
* `partialSnd_dispDepGen_constBeta_eq_partialFst_iff`,
  `eulerLagrangeOp_dispDepNullLagrangian_eq_zero`, `isNullLagrangianOn_dispDepNullLagrangian`,
  `contDiffOn_dispDepNullLagrangian`, `hasDerivAt_dispDepNullLagrangian`,
  `deriv_dispDepNullLagrangian_along_curve`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff`: constant-`β₀` nullity and EOM.
* `dispDepCase1_eq22`, `isNullLagrangianOn_dispDepNullLagrangian_case1`,
  `hasDerivAt_dispDepNullLagrangian_case1`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_case1_eq_zero_iff`:
  first special case (`α₂ x = α₀ / x`).
* `dispDepCase2_eq22`, `isNullLagrangianOn_dispDepNullLagrangian_case2`,
  `hasDerivAt_dispDepNullLagrangian_case2`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_case2_eq_zero_iff`:
  second special case (`α₂ x = 0`).
* `partialSnd_dispDepZeroBetaGen_eq_partialFst_iff`, `deriv_mul_gamma_exp_eq`,
  `dispDepZeroBeta_null_iff_exp_neg`, `isNullLagrangianOn_dispDepZeroBetaNullLagrangian`,
  `hasDerivAt_dispDepZeroBetaNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_dispDepZeroBetaNull_eq_zero_iff`:
  zero-`β₀` specialization.
* `printedEq19_false_witness`, `printedEq21_false_witness`, `printedEq29_not_null_witness`,
  `dispDepNullLagrangian_case1_witness`, `dispDepNullLagrangian_case2_witness`,
  `dispDepZeroBetaNullLagrangian_witness`: discrepancy counterexamples and non-vacuity witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
Section 5.4, lines 886–1029):

*  (lines 890–894): `dispDepDissipativeOp`.
* – (lines 897–918): `spatialAntideriv`, `hasDerivAt_spatialAntideriv`,
  `dispDepGen`, `dispDepC`, `nullEOM_dispDep`, `nullEOM_dispDep_of_deriv_beta_eq_zero`,
  `printedEq19_false_witness`.
*  (lines 921–933): `partialSnd_dispDepGen_eq_partialFst_iff`,
  `dispDep_nullCondition_forces_const_beta`, `printedEq21_false_witness`.
*  (lines 936–940): `partialSnd_dispDepGen_constBeta_eq_partialFst_iff`.
* – (lines 947–958): `dispDepNullLagrangian`,
  `dispDepNullLagrangian_eq_genNullLagrangian`, `isNullLagrangianOn_dispDepNullLagrangian`,
  `hasDerivAt_dispDepNullLagrangian`, `deriv_dispDepNullLagrangian_along_curve`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff`.
*  (first, lines 968–976): `dispDepCase1_eq22`,
  `isNullLagrangianOn_dispDepNullLagrangian_case1`, `hasDerivAt_dispDepNullLagrangian_case1`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_case1_eq_zero_iff`,
  `dispDepNullLagrangian_case1_witness`.
*  (second, lines 981–989): `dispDepCase2_eq22`,
  `isNullLagrangianOn_dispDepNullLagrangian_case2`, `hasDerivAt_dispDepNullLagrangian_case2`,
  `eulerLagrangeOp_compLagrangian_dispDepNull_case2_eq_zero_iff`,
  `dispDepNullLagrangian_case2_witness`.
* – (lines 993–1028;  reused in TeX):
  `dispDepZeroBetaGen`, `dispDepZeroBetaC`, `dispDepZeroBetaNullLagrangian`,
  `dispDepZeroBetaNullLagrangian_eq_genNullLagrangian`,
  `partialSnd_dispDepZeroBetaGen_eq_partialFst_iff`, `deriv_mul_gamma_exp_eq`,
  `dispDepZeroBeta_null_iff_exp_neg`, `isNullLagrangianOn_dispDepZeroBetaNullLagrangian`,
  `hasDerivAt_dispDepZeroBetaNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_dispDepZeroBetaNull_eq_zero_iff`,
  `printedEq29_not_null_witness`, `dispDepZeroBetaNullLagrangian_witness`.

## Formalization Notes

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`, lines
907–1028):

*  (line 908): `I_α(x)` is printed with upper integration limit `t` rather than `x`.
  Evaluating the upper limit literally at `t` makes `B(x, t)` in  independent of `x`
  when `β₂` is constant (`β₂ = 2`), giving `partialFst B = 0 ≠ α₂(x) * B` for `α₂ = 1` across all
  `(x, t)` (`printedEq19_false_witness`); `spatialAntideriv` (`hasDerivAt_spatialAntideriv`) and
  `dispDepGen` use a spatial antiderivative `Iα` of `α₂`.
*  (lines 924–927): the spatial factor `x` multiplying
  `[γ₂'(x) / γ₂(x) - β₂'(x) / β₂(x) + α₂(x) + (1 / 2) β₂'(x) t]` is omitted in print (whereas
   retains the factor `x` upon setting `β₂ = β₀`), witnessed at
  `(α₂, β₂, γ₂ x, x, t) = (0, 2, 1 + 1 / x, 2, 0)` by `printedEq21_false_witness` and restored in
  `partialSnd_dispDepGen_eq_partialFst_iff`.
*  (line 1024): the minus sign in the exponent is omitted in print (`exp(I_α(x))`
  rather than `exp(-I_α(x))`). For `α₂ = 1`, `Iα = id`, `c₃ = 1`, and `B₀ = 1`, substituting
  `(1 / x) * exp x` into  yields `eulerLagrangeOp = -2 * exp 2 ≠ 0` along
  `q = fun _ ↦ 1` at `t = 1` (`printedEq29_not_null_witness`), whereas the negative exponent
  `exp(-Iα x)` characterizes nullity (`dispDepZeroBeta_null_iff_exp_neg`) and yields .
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Core Definitions and `genNullLagrangian` Identifications -/

section CoreDefs

/-- Second-order displacement-dependent dissipative differential operator
`q''(t) + α₂(q t) * q'(t)^2 + β₂(q t) * q'(t) + γ₂(q t) * q(t)`. -/
noncomputable def dispDepDissipativeOp (α₂ β₂ γ₂ : ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 q t + α₂ (q t) * (deriv q t) ^ 2 + β₂ (q t) * deriv q t + γ₂ (q t) * q t

/-- Definitional unfolding of `dispDepDissipativeOp`. -/
theorem dispDepDissipativeOp_def (α₂ β₂ γ₂ q : ℝ → ℝ) :
    dispDepDissipativeOp α₂ β₂ γ₂ q = fun t ↦
      iteratedDeriv 2 q t + α₂ (q t) * (deriv q t) ^ 2 + β₂ (q t) * deriv q t + γ₂ (q t) * q t :=
  (rfl)

@[simp, grind =]
theorem dispDepDissipativeOp_apply (α₂ β₂ γ₂ q : ℝ → ℝ) (t : ℝ) :
    dispDepDissipativeOp α₂ β₂ γ₂ q t =
      iteratedDeriv 2 q t + α₂ (q t) * (deriv q t) ^ 2 + β₂ (q t) * deriv q t + γ₂ (q t) * q t :=
  (rfl)

/-- Anchored spatial antiderivative `x ↦ ∫ u in x₀..x, α₂ u`, representing the repaired indefinite
displacement integral `Iα(x)` with upper integration limit `x`. -/
noncomputable def spatialAntideriv (α₂ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ u in x₀..x, α₂ u

/-- Definitional unfolding of `spatialAntideriv`. -/
theorem spatialAntideriv_def (α₂ : ℝ → ℝ) (x₀ x : ℝ) :
    spatialAntideriv α₂ x₀ x = ∫ u in x₀..x, α₂ u := (rfl)

@[simp, grind =]
theorem spatialAntideriv_apply (α₂ : ℝ → ℝ) (x₀ x : ℝ) :
    spatialAntideriv α₂ x₀ x = ∫ u in x₀..x, α₂ u := (rfl)

/-- Fundamental theorem of calculus for `spatialAntideriv α₂ x₀` on an open convex spatial interval
`I` containing `x₀` when `α₂` is continuous on `I`. -/
theorem hasDerivAt_spatialAntideriv {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {α₂ : ℝ → ℝ} (hα₂ : ContinuousOn α₂ I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (spatialAntideriv α₂ x₀) (α₂ x) x := by
  rw [show spatialAntideriv α₂ x₀ = fun y ↦ ∫ u in x₀..y, α₂ u from rfl]
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hα₂.continuousAt (hI.mem_nhds hx))
  · exact (hα₂.mono (hIc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  · exact hα₂.stronglyMeasurableAtFilter hI x hx

/-- Generating function `B (x, t) = B₀ * exp (Iα x + (β₂ x / 2) * t)`, where `Iα` is a spatial
antiderivative of `α₂`. -/
noncomputable def dispDepGen (B₀ : ℝ) (Iα β₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * Real.exp (Iα p.1 + (β₂ p.1 / 2) * p.2)

/-- Definitional unfolding of `dispDepGen`. -/
theorem dispDepGen_def (B₀ : ℝ) (Iα β₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    dispDepGen B₀ Iα β₂ p = B₀ * Real.exp (Iα p.1 + (β₂ p.1 / 2) * p.2) := (rfl)

@[simp, grind =]
theorem dispDepGen_apply (B₀ : ℝ) (Iα β₂ : ℝ → ℝ) (x t : ℝ) :
    dispDepGen B₀ Iα β₂ (x, t) = B₀ * Real.exp (Iα x + (β₂ x / 2) * t) := (rfl)

/-- Compatible planar coefficient
`C (x, t) = 2 * B₀ * (γ₂ x / β₂ x) * exp (Iα x + (β₂ x / 2) * t)`. Takes the totalized fallback
`0` when `β₂ x = 0`. -/
noncomputable def dispDepC (B₀ : ℝ) (Iα β₂ γ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * B₀ * (γ₂ p.1 / β₂ p.1) * Real.exp (Iα p.1 + (β₂ p.1 / 2) * p.2)

/-- Definitional unfolding of `dispDepC`. -/
theorem dispDepC_def (B₀ : ℝ) (Iα β₂ γ₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    dispDepC B₀ Iα β₂ γ₂ p =
      2 * B₀ * (γ₂ p.1 / β₂ p.1) * Real.exp (Iα p.1 + (β₂ p.1 / 2) * p.2) := (rfl)

@[simp, grind =]
theorem dispDepC_apply (B₀ : ℝ) (Iα β₂ γ₂ : ℝ → ℝ) (x t : ℝ) :
    dispDepC B₀ Iα β₂ γ₂ (x, t) =
      2 * B₀ * (γ₂ x / β₂ x) * Real.exp (Iα x + (β₂ x / 2) * t) := (rfl)

/-- Constant-damping null Lagrangian ansatz
`L (t, x, v) = B₀ * (v + 2 * x * (γ₂ x / β₀)) * exp (Iα x + (β₀ / 2) * t)`.
Takes the totalized fallback when `β₀ = 0`. -/
noncomputable def dispDepNullLagrangian (B₀ β₀ : ℝ) (Iα γ₂ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B₀ * (z.2.2 + 2 * z.2.1 * (γ₂ z.2.1 / β₀)) * Real.exp (Iα z.2.1 + (β₀ / 2) * z.1)

/-- Definitional unfolding of `dispDepNullLagrangian`. -/
theorem dispDepNullLagrangian_def (B₀ β₀ : ℝ) (Iα γ₂ : ℝ → ℝ) :
    dispDepNullLagrangian B₀ β₀ Iα γ₂ = fun z ↦
      B₀ * (z.2.2 + 2 * z.2.1 * (γ₂ z.2.1 / β₀)) * Real.exp (Iα z.2.1 + (β₀ / 2) * z.1) := (rfl)

@[simp, grind =]
theorem dispDepNullLagrangian_apply (B₀ β₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (t x v : ℝ) :
    dispDepNullLagrangian B₀ β₀ Iα γ₂ (t, x, v) =
      B₀ * (v + 2 * x * (γ₂ x / β₀)) * Real.exp (Iα x + (β₀ / 2) * t) := (rfl)

/-- `dispDepNullLagrangian` coincides unconditionally with `genNullLagrangian` generated by
`dispDepGen B₀ Iα (fun _ ↦ β₀)`, `dispDepC B₀ Iα (fun _ ↦ β₀) γ₂`, and zero pure-time gauge. -/
theorem dispDepNullLagrangian_eq_genNullLagrangian (B₀ β₀ : ℝ) (Iα γ₂ : ℝ → ℝ) :
    dispDepNullLagrangian B₀ β₀ Iα γ₂ =
      genNullLagrangian (dispDepGen B₀ Iα (fun _ ↦ β₀))
        (dispDepC B₀ Iα (fun _ ↦ β₀) γ₂) (fun _ ↦ 0) := by
  ext ⟨t, x, v⟩
  rw [dispDepNullLagrangian_apply, genNullLagrangian_apply, dispDepGen_apply, dispDepC_apply]
  ring

@[simp, grind =]
theorem lagMom_dispDepNullLagrangian (B₀ β₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (t x v : ℝ) :
    lagMom (dispDepNullLagrangian B₀ β₀ Iα γ₂) t x v = B₀ * Real.exp (Iα x + (β₀ / 2) * t) := by
  rw [dispDepNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian, dispDepGen_apply]

/-- Zero-damping (`β₀ = 0`) generating function `B (x, t) = B₀ * exp (Iα x)`. -/
noncomputable def dispDepZeroBetaGen (B₀ : ℝ) (Iα : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * Real.exp (Iα p.1)

/-- Definitional unfolding of `dispDepZeroBetaGen`. -/
theorem dispDepZeroBetaGen_def (B₀ : ℝ) (Iα : ℝ → ℝ) (p : ℝ × ℝ) :
    dispDepZeroBetaGen B₀ Iα p = B₀ * Real.exp (Iα p.1) := (rfl)

@[simp, grind =]
theorem dispDepZeroBetaGen_apply (B₀ : ℝ) (Iα : ℝ → ℝ) (x t : ℝ) :
    dispDepZeroBetaGen B₀ Iα (x, t) = B₀ * Real.exp (Iα x) := (rfl)

/-- Zero-damping (`β₀ = 0`) planar coefficient `C (x, t) = B₀ * t * γ₂ x * exp (Iα x)`. -/
noncomputable def dispDepZeroBetaC (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * p.2 * γ₂ p.1 * Real.exp (Iα p.1)

/-- Definitional unfolding of `dispDepZeroBetaC`. -/
theorem dispDepZeroBetaC_def (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    dispDepZeroBetaC B₀ Iα γ₂ p = B₀ * p.2 * γ₂ p.1 * Real.exp (Iα p.1) := (rfl)

@[simp, grind =]
theorem dispDepZeroBetaC_apply (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (x t : ℝ) :
    dispDepZeroBetaC B₀ Iα γ₂ (x, t) = B₀ * t * γ₂ x * Real.exp (Iα x) := (rfl)

/-- Zero-damping (`β₀ = 0`) null Lagrangian ansatz
`L (t, x, v) = B₀ * (v + x * t * γ₂ x) * exp (Iα x)`. -/
noncomputable def dispDepZeroBetaNullLagrangian (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B₀ * (z.2.2 + z.2.1 * z.1 * γ₂ z.2.1) * Real.exp (Iα z.2.1)

/-- Definitional unfolding of `dispDepZeroBetaNullLagrangian`. -/
theorem dispDepZeroBetaNullLagrangian_def (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) :
    dispDepZeroBetaNullLagrangian B₀ Iα γ₂ = fun z ↦
      B₀ * (z.2.2 + z.2.1 * z.1 * γ₂ z.2.1) * Real.exp (Iα z.2.1) := (rfl)

@[simp, grind =]
theorem dispDepZeroBetaNullLagrangian_apply (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (t x v : ℝ) :
    dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (t, x, v) =
      B₀ * (v + x * t * γ₂ x) * Real.exp (Iα x) :=
  (rfl)

/-- `dispDepZeroBetaNullLagrangian` coincides unconditionally with `genNullLagrangian` generated
by `dispDepZeroBetaGen B₀ Iα`, `dispDepZeroBetaC B₀ Iα γ₂`, and zero pure-time gauge. -/
theorem dispDepZeroBetaNullLagrangian_eq_genNullLagrangian (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) :
    dispDepZeroBetaNullLagrangian B₀ Iα γ₂ =
      genNullLagrangian (dispDepZeroBetaGen B₀ Iα) (dispDepZeroBetaC B₀ Iα γ₂) (fun _ ↦ 0) := by
  ext ⟨t, x, v⟩
  rw [dispDepZeroBetaNullLagrangian_apply, genNullLagrangian_apply, dispDepZeroBetaGen_apply,
    dispDepZeroBetaC_apply]
  ring

@[simp, grind =]
theorem lagMom_dispDepZeroBetaNullLagrangian (B₀ : ℝ) (Iα γ₂ : ℝ → ℝ) (t x v : ℝ) :
    lagMom (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) t x v = B₀ * Real.exp (Iα x) := by
  rw [dispDepZeroBetaNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian,
    dispDepZeroBetaGen_apply]

end CoreDefs

/-! ### 2. Explicit Null EOM, General Null Condition, and Constant-`β₂` Forcing -/

section GeneralNullCondition

private lemma hasDerivAt_sndDeriv {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffOn_two_of_hasDerivAt {I : Set ℝ} (hI : IsOpen I) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hf' : ContDiffOn ℝ 1 f' I) :
    ContDiffOn ℝ 2 f I := by
  have h1 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  rw [← h1, contDiffOn_succ_iff_fderiv_of_isOpen hI]
  have hfderiv : ∀ x ∈ I, HasFDerivAt f (f' x • ContinuousLinearMap.id ℝ ℝ) x := fun x hx ↦ by
    convert (hf x hx).hasFDerivAt using 1; ext; simp
  refine ⟨fun x hx ↦ (hfderiv x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by norm_num at h, (hf'.smul contDiffOn_const).congr fun x hx ↦ (hfderiv x hx).fderiv⟩

private lemma partialSnd_dispDepGen (B₀ : ℝ) (Iα β₂ : ℝ → ℝ) (x t : ℝ) :
    partialSnd (dispDepGen B₀ Iα β₂) (x, t) =
      B₀ * (β₂ x / 2) * Real.exp (Iα x + (β₂ x / 2) * t) := by
  rw [partialSnd_def]
  simp_rw [dispDepGen_apply]
  have hlin : HasDerivAt (fun s ↦ Iα x + (β₂ x / 2) * s) (β₂ x / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (β₂ x / 2)).const_add (Iα x)
  rw [(hlin.exp.const_mul B₀).deriv]
  ring

private lemma partialFst_dispDepGen (B₀ : ℝ) {α₂ Iα β₂ : ℝ → ℝ} {x : ℝ} (t : ℝ)
    (hIα : HasDerivAt Iα (α₂ x) x) (hβ₂_diff : DifferentiableAt ℝ β₂ x) :
    partialFst (dispDepGen B₀ Iα β₂) (x, t) =
      dispDepGen B₀ Iα β₂ (x, t) * (α₂ x + (deriv β₂ x / 2) * t) := by
  rw [partialFst_def]
  simp_rw [dispDepGen_apply]
  have hexp : HasDerivAt (fun y ↦ Real.exp (Iα y + (β₂ y / 2) * t))
      (Real.exp (Iα x + (β₂ x / 2) * t) * (α₂ x + (deriv β₂ x / 2) * t)) x :=
    (hIα.fun_add ((hβ₂_diff.hasDerivAt.div_const 2).mul_const t)).exp
  rw [(hexp.const_mul B₀).deriv]
  ring

private lemma partialSnd_dispDepC (B₀ : ℝ) (Iα : ℝ → ℝ) {β₂ : ℝ → ℝ} (γ₂ : ℝ → ℝ) {x : ℝ}
    (t : ℝ) (hβ₂ : β₂ x ≠ 0) :
    partialSnd (dispDepC B₀ Iα β₂ γ₂) (x, t) = dispDepGen B₀ Iα β₂ (x, t) * γ₂ x := by
  rw [partialSnd_def]
  simp_rw [dispDepC_apply]
  have hlin : HasDerivAt (fun s ↦ Iα x + (β₂ x / 2) * s) (β₂ x / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (β₂ x / 2)).const_add (Iα x)
  rw [(hlin.exp.const_mul (2 * B₀ * (γ₂ x / β₂ x))).deriv, dispDepGen_apply]
  field_simp [hβ₂]

/-- Explicit `nullEOM` formula for the displacement-dependent generating pair
`(dispDepGen, dispDepC)`: when `β₂ (q t) ≠ 0`, `HasDerivAt Iα (α₂ (q t)) (q t)`, and `β₂` is
differentiable at `q t`, `nullEOM` equals `dispDepGen B₀ Iα β₂ (q t, t)` times
`dispDepDissipativeOp α₂ β₂ γ₂ q t + (1 / 2) * deriv β₂ (q t) * t * (deriv q t) ^ 2`. -/
theorem nullEOM_dispDep (B₀ : ℝ) {α₂ Iα β₂ : ℝ → ℝ} (γ₂ q : ℝ → ℝ) {t : ℝ}
    (hβ₂ : β₂ (q t) ≠ 0) (hIα : HasDerivAt Iα (α₂ (q t)) (q t))
    (hβ₂_diff : DifferentiableAt ℝ β₂ (q t)) :
    nullEOM (dispDepGen B₀ Iα β₂) (dispDepC B₀ Iα β₂ γ₂) (fun _ ↦ 0) q t =
      dispDepGen B₀ Iα β₂ (q t, t) *
        (dispDepDissipativeOp α₂ β₂ γ₂ q t +
          (1 / 2) * deriv β₂ (q t) * t * (deriv q t) ^ 2) := by
  rw [nullEOM_apply, partialFst_dispDepGen B₀ t hIα hβ₂_diff, partialSnd_dispDepGen,
    partialSnd_dispDepC B₀ Iα γ₂ t hβ₂, deriv_const, dispDepGen_apply, dispDepDissipativeOp_apply]
  ring

/-- When `deriv β₂ (q t) = 0`, `nullEOM_dispDep` reduces cleanly to
`dispDepGen B₀ Iα β₂ (q t, t) * dispDepDissipativeOp α₂ β₂ γ₂ q t`. -/
theorem nullEOM_dispDep_of_deriv_beta_eq_zero (B₀ : ℝ) {α₂ Iα β₂ : ℝ → ℝ} (γ₂ q : ℝ → ℝ) {t : ℝ}
    (hβ₂ : β₂ (q t) ≠ 0) (hIα : HasDerivAt Iα (α₂ (q t)) (q t))
    (hβ₂_diff : DifferentiableAt ℝ β₂ (q t)) (hβ₂_zero : deriv β₂ (q t) = 0) :
    nullEOM (dispDepGen B₀ Iα β₂) (dispDepC B₀ Iα β₂ γ₂) (fun _ ↦ 0) q t =
      dispDepGen B₀ Iα β₂ (q t, t) * dispDepDissipativeOp α₂ β₂ γ₂ q t := by
  rw [nullEOM_dispDep B₀ γ₂ q hβ₂ hIα hβ₂_diff, hβ₂_zero]
  ring

private lemma hasDerivAt_fst_mul_dispDepC (B₀ : ℝ) {α₂ Iα β₂ γ₂ : ℝ → ℝ} {x t : ℝ}
    (hβ₂ : β₂ x ≠ 0) (hIα : HasDerivAt Iα (α₂ x) x)
    (hβ₂_diff : DifferentiableAt ℝ β₂ x) (hγ₂_diff : DifferentiableAt ℝ γ₂ x) :
    HasDerivAt (fun y ↦ y * dispDepC B₀ Iα β₂ γ₂ (y, t))
      (2 * B₀ * Real.exp (Iα x + (β₂ x / 2) * t) *
        (γ₂ x / β₂ x + x * ((deriv γ₂ x * β₂ x - γ₂ x * deriv β₂ x) / β₂ x ^ 2 +
          (γ₂ x / β₂ x) * (α₂ x + (deriv β₂ x / 2) * t)))) x := by
  have hq : HasDerivAt (fun y ↦ γ₂ y / β₂ y)
      ((deriv γ₂ x * β₂ x - γ₂ x * deriv β₂ x) / β₂ x ^ 2) x :=
    hγ₂_diff.hasDerivAt.fun_div hβ₂_diff.hasDerivAt hβ₂
  have hexp : HasDerivAt (fun y ↦ Real.exp (Iα y + (β₂ y / 2) * t))
      (Real.exp (Iα x + (β₂ x / 2) * t) * (α₂ x + (deriv β₂ x / 2) * t)) x :=
    (hIα.fun_add ((hβ₂_diff.hasDerivAt.div_const 2).mul_const t)).exp
  have hC : HasDerivAt (fun y ↦ dispDepC B₀ Iα β₂ γ₂ (y, t))
      (2 * B₀ * (((deriv γ₂ x * β₂ x - γ₂ x * deriv β₂ x) / β₂ x ^ 2) *
          Real.exp (Iα x + (β₂ x / 2) * t) +
        (γ₂ x / β₂ x) * (Real.exp (Iα x + (β₂ x / 2) * t) *
          (α₂ x + (deriv β₂ x / 2) * t)))) x := by
    simpa only [dispDepC_apply, mul_assoc] using (hq.fun_mul hexp).const_mul (2 * B₀)
  refine ((hasDerivAt_id x).fun_mul hC).congr_deriv ?_
  simp only [dispDepC_apply, id_eq, one_mul]; ring

/-- Repaired displacement-dependent null condition (restoring the spatial factor `x` multiplying
the bracket): for `B₀ ≠ 0`, `β₂ x ≠ 0`, `γ₂ x ≠ 0`, `HasDerivAt Iα (α₂ x) x`, and `β₂, γ₂`
differentiable at `x`, the compatibility condition `partialSnd (dispDepGen B₀ Iα β₂) (x, t) =
partialFst (fun p ↦ p.1 * dispDepC B₀ Iα β₂ γ₂ p) (x, t)` holds if and only if
`(1 / 4) * (β₂ x ^ 2 / γ₂ x) =
1 + x * (deriv γ₂ x / γ₂ x - deriv β₂ x / β₂ x + α₂ x + (1 / 2) * deriv β₂ x * t)`. -/
theorem partialSnd_dispDepGen_eq_partialFst_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0)
    {α₂ Iα β₂ γ₂ : ℝ → ℝ} {x t : ℝ} (hβ₂ : β₂ x ≠ 0) (hγ₂ : γ₂ x ≠ 0)
    (hIα : HasDerivAt Iα (α₂ x) x) (hβ₂_diff : DifferentiableAt ℝ β₂ x)
    (hγ₂_diff : DifferentiableAt ℝ γ₂ x) :
    partialSnd (dispDepGen B₀ Iα β₂) (x, t) =
        partialFst (fun p ↦ p.1 * dispDepC B₀ Iα β₂ γ₂ p) (x, t) ↔
      (1 / 4) * (β₂ x ^ 2 / γ₂ x) =
        1 + x * (deriv γ₂ x / γ₂ x - deriv β₂ x / β₂ x + α₂ x + (1 / 2) * deriv β₂ x * t) := by
  have hfst : partialFst (fun p ↦ p.1 * dispDepC B₀ Iα β₂ γ₂ p) (x, t) =
      2 * B₀ * Real.exp (Iα x + (β₂ x / 2) * t) *
        (γ₂ x / β₂ x + x * ((deriv γ₂ x * β₂ x - γ₂ x * deriv β₂ x) / β₂ x ^ 2 +
          (γ₂ x / β₂ x) * (α₂ x + (deriv β₂ x / 2) * t))) := by
    rw [partialFst_def]; exact (hasDerivAt_fst_mul_dispDepC B₀ hβ₂ hIα hβ₂_diff hγ₂_diff).deriv
  rw [partialSnd_dispDepGen, hfst]
  have hexp : Real.exp (Iα x + (β₂ x / 2) * t) ≠ 0 := (Real.exp_pos _).ne'
  let S : ℝ := 2 * B₀ * (γ₂ x / β₂ x) * Real.exp (Iα x + (β₂ x / 2) * t)
  have hS : S ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hB₀) (div_ne_zero hγ₂ hβ₂)) hexp
  have hlhs : S * ((1 / 4) * (β₂ x ^ 2 / γ₂ x)) =
      B₀ * (β₂ x / 2) * Real.exp (Iα x + (β₂ x / 2) * t) := by
    dsimp [S]; field_simp [hB₀, hβ₂, hγ₂, hexp]; ring
  have hrhs : S * (1 + x * (deriv γ₂ x / γ₂ x - deriv β₂ x / β₂ x + α₂ x +
        (1 / 2) * deriv β₂ x * t)) =
      2 * B₀ * Real.exp (Iα x + (β₂ x / 2) * t) *
        (γ₂ x / β₂ x + x * ((deriv γ₂ x * β₂ x - γ₂ x * deriv β₂ x) / β₂ x ^ 2 +
          (γ₂ x / β₂ x) * (α₂ x + (deriv β₂ x / 2) * t))) := by
    dsimp [S]; field_simp [hB₀, hβ₂, hγ₂, hexp]; ring
  rw [← hlhs, ← hrhs]
  exact ⟨fun h ↦ mul_left_cancel₀ hS h, fun h ↦ by rw [h]⟩

/-- Time-elimination rigidity: if the displacement-dependent null condition holds at `(x, t₁)` and
`(x, t₂)` for distinct times `t₁ ≠ t₂` with `x ≠ 0`, `B₀ ≠ 0`, `β₂ x ≠ 0`, `γ₂ x ≠ 0`, and
`Iα, β₂, γ₂` differentiable at `x`, then `deriv β₂ x = 0`. -/
theorem dispDep_nullCondition_forces_const_beta {B₀ : ℝ} (hB₀ : B₀ ≠ 0)
    {Iα β₂ γ₂ : ℝ → ℝ} {x t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (hx : x ≠ 0) (hβ₂ : β₂ x ≠ 0)
    (hγ₂ : γ₂ x ≠ 0) (hIα : DifferentiableAt ℝ Iα x) (hβ₂_diff : DifferentiableAt ℝ β₂ x)
    (hγ₂_diff : DifferentiableAt ℝ γ₂ x)
    (h₁ : partialSnd (dispDepGen B₀ Iα β₂) (x, t₁) =
      partialFst (fun p ↦ p.1 * dispDepC B₀ Iα β₂ γ₂ p) (x, t₁))
    (h₂ : partialSnd (dispDepGen B₀ Iα β₂) (x, t₂) =
      partialFst (fun p ↦ p.1 * dispDepC B₀ Iα β₂ γ₂ p) (x, t₂)) :
    deriv β₂ x = 0 := by
  rw [partialSnd_dispDepGen_eq_partialFst_iff hB₀ hβ₂ hγ₂ hIα.hasDerivAt hβ₂_diff hγ₂_diff]
    at h₁ h₂
  have hdiff : x * ((1 / 2) * deriv β₂ x * (t₁ - t₂)) = 0 := by linarith
  have hmid : (1 / 2) * deriv β₂ x * (t₁ - t₂) = 0 := (mul_eq_zero.mp hdiff).resolve_left hx
  have hleft : (1 / 2 : ℝ) * deriv β₂ x = 0 :=
    (mul_eq_zero.mp hmid).resolve_right (sub_ne_zero.mpr ht)
  exact (mul_eq_zero.mp hleft).resolve_left (by norm_num)

end GeneralNullCondition

/-! ### 3. Constant-`β₀` Family -/

section ConstantBeta

/-- Reduced null condition for constant damping `β₂(x) = β₀ ≠ 0` (valid even at `γ₂ x = 0`):
`partialSnd (dispDepGen B₀ Iα (fun _ ↦ β₀)) (x, t) =
partialFst (fun p ↦ p.1 * dispDepC B₀ Iα (fun _ ↦ β₀) γ₂ p) (x, t)` holds if and only if
`(1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)`. -/
theorem partialSnd_dispDepGen_constBeta_eq_partialFst_iff {B₀ β₀ : ℝ} (hB₀ : B₀ ≠ 0)
    (hβ₀ : β₀ ≠ 0) {α₂ Iα γ₂ : ℝ → ℝ} {x t : ℝ} (hIα : HasDerivAt Iα (α₂ x) x)
    (hγ₂_diff : DifferentiableAt ℝ γ₂ x) :
    partialSnd (dispDepGen B₀ Iα (fun _ ↦ β₀)) (x, t) =
        partialFst (fun p ↦ p.1 * dispDepC B₀ Iα (fun _ ↦ β₀) γ₂ p) (x, t) ↔
      (1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x) := by
  have hfst : partialFst (fun p ↦ p.1 * dispDepC B₀ Iα (fun _ ↦ β₀) γ₂ p) (x, t) =
      2 * B₀ * Real.exp (Iα x + (β₀ / 2) * t) *
        (x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)) / β₀ := by
    rw [partialFst_def]
    have hd := hasDerivAt_fst_mul_dispDepC B₀ (t := t) hβ₀ hIα (differentiableAt_const β₀) hγ₂_diff
    rw [hd.deriv]; simp only [deriv_const']; field_simp [hβ₀]; ring
  rw [partialSnd_dispDepGen, hfst]
  have hexp : Real.exp (Iα x + (β₀ / 2) * t) ≠ 0 := (Real.exp_pos _).ne'
  let S : ℝ := 2 * B₀ * Real.exp (Iα x + (β₀ / 2) * t) / β₀
  have hS : S ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hB₀) hexp) hβ₀
  have hlhs : S * ((1 / 4) * β₀ ^ 2) = B₀ * (β₀ / 2) * Real.exp (Iα x + (β₀ / 2) * t) := by
    dsimp [S]; field_simp [hβ₀]; ring
  have hrhs : S * (x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)) =
      2 * B₀ * Real.exp (Iα x + (β₀ / 2) * t) *
        (x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)) / β₀ := by dsimp [S]; ring
  rw [← hlhs, ← hrhs]
  exact ⟨fun h ↦ mul_left_cancel₀ hS h, fun h ↦ by rw [h]⟩

/-- Pointwise vanishing of `eulerLagrangeOp (dispDepNullLagrangian B₀ β₀ Iα γ₂) q t` when `q`,
`Iα`, and `γ₂` are differentiable at `t` and `q t`, `β₀ ≠ 0`, and the constant-damping
compatibility relation holds at `q t`. -/
theorem eulerLagrangeOp_dispDepNullLagrangian_eq_zero (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {α₂ Iα γ₂ q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t)
    (hIα : HasDerivAt Iα (α₂ (q t)) (q t)) (hγ₂ : DifferentiableAt ℝ γ₂ (q t))
    (heq22 : (1 / 4) * β₀ ^ 2 = q t * deriv γ₂ (q t) + γ₂ (q t) * (1 + α₂ (q t) * q t)) :
    eulerLagrangeOp (dispDepNullLagrangian B₀ β₀ Iα γ₂) q t = 0 := by
  have hexp_t : HasDerivAt (fun s ↦ Real.exp (Iα (q s) + (β₀ / 2) * s))
      (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2)) t := by
    have hcomp : HasDerivAt (fun s ↦ Iα (q s)) (α₂ (q t) * deriv q t) t := by
      simpa [Function.comp_def] using hIα.comp t hq.hasDerivAt
    have hlin : HasDerivAt (fun s ↦ (β₀ / 2) * s) (β₀ / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (β₀ / 2)
    exact (hcomp.fun_add hlin).exp
  have hm : HasDerivAt (fun s ↦ lagMom (dispDepNullLagrangian B₀ β₀ Iα γ₂) s (q s) (deriv q s))
      (B₀ * (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2))) t := by
    simpa only [lagMom_dispDepNullLagrangian] using hexp_t.const_mul B₀
  have hp : lagPosDeriv (dispDepNullLagrangian B₀ β₀ Iα γ₂) t (q t) (deriv q t) =
      B₀ * (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2)) := by
    rw [lagPosDeriv_def]
    have hfac : HasDerivAt (fun y ↦ deriv q t + 2 * y * (γ₂ y / β₀))
        (2 * (γ₂ (q t) + q t * deriv γ₂ (q t)) / β₀) (q t) := by
      have hprod := ((hasDerivAt_id' (q t)).const_mul 2).fun_mul (hγ₂.hasDerivAt.div_const β₀)
      refine (hprod.const_add (deriv q t)).congr_deriv ?_
      ring
    have htot := (hfac.fun_mul (hIα.add_const ((β₀ / 2) * t)).exp).const_mul B₀
    have heq : (fun y ↦ dispDepNullLagrangian B₀ β₀ Iα γ₂ (t, y, deriv q t)) =
        fun y ↦ B₀ * ((deriv q t + 2 * y * (γ₂ y / β₀)) * Real.exp (Iα y + (β₀ / 2) * t)) := by
      ext y; rw [dispDepNullLagrangian_apply]; ring
    rw [heq, htot.deriv]
    have hsum : q t * deriv γ₂ (q t) + γ₂ (q t) + α₂ (q t) * q t * γ₂ (q t) =
        (1 / 4) * β₀ ^ 2 := by linarith
    have hβ : 2 * ((1 / 4) * β₀ ^ 2) / β₀ = β₀ / 2 := by
      rw [show 2 * ((1 / 4) * β₀ ^ 2) / β₀ = (β₀ / 2) * (β₀ / β₀) by ring, div_self hβ₀, mul_one]
    calc B₀ * (2 * (γ₂ (q t) + q t * deriv γ₂ (q t)) / β₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) +
          (deriv q t + 2 * q t * (γ₂ (q t) / β₀)) *
            (Real.exp (Iα (q t) + (β₀ / 2) * t) * α₂ (q t)))
        = B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) *
            (2 * (q t * deriv γ₂ (q t) + γ₂ (q t) + α₂ (q t) * q t * γ₂ (q t)) / β₀ +
              α₂ (q t) * deriv q t) := by ring
      _ = B₀ * (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2)) := by
            rw [hsum, hβ]; ring
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp, sub_self]

/-- Nullity of `dispDepNullLagrangian B₀ β₀ Iα γ₂` on `{z | z.2.1 ∈ I}` for an open spatial set `I`
when `β₀ ≠ 0`, `γ₂` is `C¹` on `I`, `HasDerivAt Iα (α₂ x) x` on `I`, and the constant-damping
compatibility relation holds on `I`. -/
theorem isNullLagrangianOn_dispDepNullLagrangian {I : Set ℝ} (hI : IsOpen I) (B₀ : ℝ)
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) {α₂ Iα γ₂ : ℝ → ℝ} (hγ₂ : ContDiffOn ℝ 1 γ₂ I)
    (hIα : ∀ x ∈ I, HasDerivAt Iα (α₂ x) x)
    (heq22 : ∀ x ∈ I, (1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)) :
    IsNullLagrangianOn (dispDepNullLagrangian B₀ β₀ Iα γ₂) {z | z.2.1 ∈ I} := fun q t hq hmem ↦
  eulerLagrangeOp_dispDepNullLagrangian_eq_zero B₀ hβ₀ (hq.differentiableAt two_ne_zero)
    (hIα (q t) hmem) ((hγ₂.contDiffAt (hI.mem_nhds hmem)).differentiableAt one_ne_zero)
    (heq22 (q t) hmem)

/-- `C^n` regularity of `dispDepNullLagrangian B₀ β₀ Iα γ₂` on `{z | z.2.1 ∈ I}` when `Iα` and
`γ₂` are `C^n` on `I`. -/
theorem contDiffOn_dispDepNullLagrangian {n : WithTop ℕ∞} {I : Set ℝ} (B₀ β₀ : ℝ)
    {Iα γ₂ : ℝ → ℝ} (hIα : ContDiffOn ℝ n Iα I) (hγ₂ : ContDiffOn ℝ n γ₂ I) :
    ContDiffOn ℝ n (dispDepNullLagrangian B₀ β₀ Iα γ₂) {z | z.2.1 ∈ I} := by
  have heq : dispDepNullLagrangian B₀ β₀ Iα γ₂ = fun z : ℝ × ℝ × ℝ ↦
      B₀ * (z.2.2 + 2 * z.2.1 * (γ₂ z.2.1 / β₀)) * Real.exp (Iα z.2.1 + (β₀ / 2) * z.1) := rfl
  rw [heq]
  have hx : ContDiffOn ℝ n (fun z : ℝ × ℝ × ℝ ↦ z.2.1) {z | z.2.1 ∈ I} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  exact (((contDiffOn_const (c := B₀)).mul ((contDiff_snd.comp contDiff_snd).contDiffOn.add
    (((contDiffOn_const (c := (2 : ℝ))).mul hx).mul
      ((hγ₂.comp hx fun _ hz ↦ hz).div_const β₀)))).mul
    ((hIα.comp hx fun _ hz ↦ hz).add ((contDiffOn_const (c := β₀ / 2)).mul contDiffOn_fst)).exp)

/-- Exact time derivative of `dispDepNullLagrangian B₀ β₀ Iα γ₂` along a `C²` curve `q` at `t`
when `β₀ ≠ 0`, `Iα` has derivative `α₂ (q t)` at `q t`, `γ₂` is differentiable at `q t`, and
the constant-damping compatibility relation holds at `q t`: equals `B₀ * exp(...)` times
`dispDepDissipativeOp α₂ (fun _ ↦ β₀) γ₂ q t`. -/
theorem hasDerivAt_dispDepNullLagrangian (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {α₂ Iα γ₂ q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hIα : HasDerivAt Iα (α₂ (q t)) (q t)) (hγ₂ : DifferentiableAt ℝ γ₂ (q t))
    (heq22 : (1 / 4) * β₀ ^ 2 = q t * deriv γ₂ (q t) + γ₂ (q t) * (1 + α₂ (q t) * q t)) :
    HasDerivAt (fun s ↦ dispDepNullLagrangian B₀ β₀ Iα γ₂ (s, q s, deriv q s))
      (B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) *
        dispDepDissipativeOp α₂ (fun _ ↦ β₀) γ₂ q t) t := by
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have hγq : HasDerivAt (fun s ↦ γ₂ (q s)) (deriv γ₂ (q t) * deriv q t) t := by
    simpa [Function.comp_def] using hγ₂.hasDerivAt.comp t hq1
  have hM : HasDerivAt (fun s ↦ deriv q s + 2 * q s * (γ₂ (q s) / β₀))
      (iteratedDeriv 2 q t +
        2 * (deriv q t * (γ₂ (q t) / β₀) + q t * (deriv γ₂ (q t) * deriv q t / β₀))) t :=
    (hasDerivAt_sndDeriv hq).fun_add
      (((hq1.const_mul 2).fun_mul (hγq.div_const β₀)).congr_deriv (by ring))
  have hIαq : HasDerivAt (fun s ↦ Iα (q s)) (α₂ (q t) * deriv q t) t := by
    simpa [Function.comp_def] using hIα.comp t hq1
  have hexp : HasDerivAt (fun s ↦ Real.exp (Iα (q s) + (β₀ / 2) * s))
      (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2)) t := by
    have hlin : HasDerivAt (fun s ↦ (β₀ / 2) * s) (β₀ / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (β₀ / 2)
    exact (hIαq.fun_add hlin).exp
  have heq_fn : (fun s ↦ dispDepNullLagrangian B₀ β₀ Iα γ₂ (s, q s, deriv q s)) =
      fun s ↦ B₀ * ((deriv q s + 2 * q s * (γ₂ (q s) / β₀)) *
        Real.exp (Iα (q s) + (β₀ / 2) * s)) := by
    ext s; rw [dispDepNullLagrangian_apply]; ring
  rw [heq_fn]
  refine ((hM.fun_mul hexp).const_mul B₀).congr_deriv ?_
  rw [dispDepDissipativeOp_apply]
  have hsum : q t * deriv γ₂ (q t) + γ₂ (q t) + α₂ (q t) * q t * γ₂ (q t) =
      (1 / 4) * β₀ ^ 2 := by linarith
  have hβ : 2 * ((1 / 4) * β₀ ^ 2) / β₀ = β₀ / 2 := by
    rw [show 2 * ((1 / 4) * β₀ ^ 2) / β₀ = (β₀ / 2) * (β₀ / β₀) by ring, div_self hβ₀, mul_one]
  calc B₀ * ((iteratedDeriv 2 q t + 2 * (deriv q t * (γ₂ (q t) / β₀) +
          q t * (deriv γ₂ (q t) * deriv q t / β₀))) * Real.exp (Iα (q t) + (β₀ / 2) * t) +
        (deriv q t + 2 * q t * (γ₂ (q t) / β₀)) *
          (Real.exp (Iα (q t) + (β₀ / 2) * t) * (α₂ (q t) * deriv q t + β₀ / 2)))
      = B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) * (iteratedDeriv 2 q t + α₂ (q t) * deriv q t ^ 2 +
          (2 * (q t * deriv γ₂ (q t) + γ₂ (q t) + α₂ (q t) * q t * γ₂ (q t)) / β₀ + β₀ / 2) *
          deriv q t + γ₂ (q t) * q t) := by field_simp [hβ₀]; ring
    _ = B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) *
          (iteratedDeriv 2 q t + α₂ (q t) * deriv q t ^ 2 + β₀ * deriv q t + γ₂ (q t) * q t) := by
        rw [hsum, hβ]; ring

/-- Time-derivative value formula corresponding to `hasDerivAt_dispDepNullLagrangian`. -/
theorem deriv_dispDepNullLagrangian_along_curve (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {α₂ Iα γ₂ q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hIα : HasDerivAt Iα (α₂ (q t)) (q t)) (hγ₂ : DifferentiableAt ℝ γ₂ (q t))
    (heq22 : (1 / 4) * β₀ ^ 2 = q t * deriv γ₂ (q t) + γ₂ (q t) * (1 + α₂ (q t) * q t)) :
    deriv (fun s ↦ dispDepNullLagrangian B₀ β₀ Iα γ₂ (s, q s, deriv q s)) t =
      B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) *
        dispDepDissipativeOp α₂ (fun _ ↦ β₀) γ₂ q t :=
  (hasDerivAt_dispDepNullLagrangian B₀ hβ₀ hq hIα hγ₂ heq22).deriv

/-- Post-composed Euler–Lagrange equivalence for constant damping: on an open set `I`, under
`B₀ ≠ 0`, `β₀ ≠ 0`, `HasDerivAt Iα (α₂ x) x` on `I`, `C¹` regularity of `α₂` and `C²` regularity of
`γ₂` on `I`, the constant-damping compatibility relation on `I`, a `C²` curve `q` with `q t ∈ I`,
and a `C²` outer map `F` with `iteratedDeriv 2 F (...) ≠ 0`,
`eulerLagrangeOp (compLagrangian F (dispDepNullLagrangian B₀ β₀ Iα γ₂)) q t = 0` holds if and only
if `dispDepDissipativeOp α₂ (fun _ ↦ β₀) γ₂ q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff
    {I : Set ℝ} (hI : IsOpen I) {B₀ β₀ : ℝ} (hB₀ : B₀ ≠ 0) (hβ₀ : β₀ ≠ 0)
    {α₂ Iα γ₂ F q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hqt : q t ∈ I)
    (hIα : ∀ x ∈ I, HasDerivAt Iα (α₂ x) x) (hα₂ : ContDiffOn ℝ 1 α₂ I)
    (hγ₂ : ContDiffOn ℝ 2 γ₂ I)
    (heq22 : ∀ x ∈ I, (1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x))
    (hF : ContDiffAt ℝ 2 F (dispDepNullLagrangian B₀ β₀ Iα γ₂ (t, q t, deriv q t)))
    (hF2 : iteratedDeriv 2 F (dispDepNullLagrangian B₀ β₀ Iα γ₂ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (dispDepNullLagrangian B₀ β₀ Iα γ₂)) q t = 0 ↔
      dispDepDissipativeOp α₂ (fun _ ↦ β₀) γ₂ q t = 0 := by
  have hΩ : IsOpen {z : ℝ × ℝ × ℝ | z.2.1 ∈ I} :=
    (continuous_fst.comp continuous_snd).isOpen_preimage I hI
  have hL_at : ContDiffAt ℝ 2 (dispDepNullLagrangian B₀ β₀ Iα γ₂) (t, q t, deriv q t) :=
    (contDiffOn_dispDepNullLagrangian B₀ β₀ (contDiffOn_two_of_hasDerivAt hI hIα hα₂)
      hγ₂).contDiffAt (hΩ.mem_nhds hqt)
  have hmom_ne : lagMom (dispDepNullLagrangian B₀ β₀ Iα γ₂) t (q t) (deriv q t) *
      iteratedDeriv 2 F (dispDepNullLagrangian B₀ β₀ Iα γ₂ (t, q t, deriv q t)) ≠ 0 := by
    rw [lagMom_dispDepNullLagrangian]
    exact mul_ne_zero (mul_ne_zero hB₀ (Real.exp_pos _).ne') hF2
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL_at hF
      (isNullLagrangianOn_dispDepNullLagrangian hI B₀ hβ₀ (hγ₂.of_le one_le_two) hIα heq22)
      hqt hmom_ne,
    deriv_dispDepNullLagrangian_along_curve B₀ hβ₀ hq (hIα (q t) hqt)
      ((hγ₂.contDiffAt (hI.mem_nhds hqt)).differentiableAt two_ne_zero) (heq22 (q t) hqt),
    mul_eq_zero, or_iff_right (mul_ne_zero hB₀ (Real.exp_pos _).ne')]

end ConstantBeta

/-! ### 4. Special Cases 1 and 2 -/

section SpecialCasesOneAndTwo

/-- First special case (`α₂ x = α₀ / x`): for `α₀ ≠ -1` and `x > 0`,
`γ₂ x = (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))` satisfies the constant-damping
compatibility relation. -/
theorem dispDepCase1_eq22 (β₀ : ℝ) {α₀ : ℝ} (hα : α₀ ≠ -1) (c₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    let γ₂ : ℝ → ℝ := fun y ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * y ^ (-(1 + α₀))
    (1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + (α₀ / x) * x) := by
  dsimp only
  have h1α : 1 + α₀ ≠ 0 := fun h ↦ hα (by linarith)
  have hd : HasDerivAt (fun y ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * y ^ (-(1 + α₀)))
      (c₁ * (-(1 + α₀) * x ^ (-(1 + α₀) - 1))) x :=
    ((Real.hasDerivAt_rpow_const (p := -(1 + α₀)) (Or.inl hx.ne')).const_mul c₁).const_add
      ((1 / 4) * (β₀ ^ 2 / (1 + α₀)))
  rw [hd.deriv]
  have hterm : x * (c₁ * (-(1 + α₀) * x ^ (-(1 + α₀) - 1))) =
      -c₁ * (1 + α₀) * x ^ (-(1 + α₀)) := by
    calc x * (c₁ * (-(1 + α₀) * x ^ (-(1 + α₀) - 1)))
        = c₁ * -(1 + α₀) * (x ^ (1 : ℝ) * x ^ (-(1 + α₀) - 1)) := by rw [Real.rpow_one]; ring
      _ = -c₁ * (1 + α₀) * x ^ (-(1 + α₀)) := by rw [← Real.rpow_add hx]; ring_nf
  rw [hterm]; field_simp [hx.ne', h1α]; ring

/-- Nullity of `dispDepNullLagrangian` for the first special case (`α₂ x = α₀ / x`, `α₀ ≠ -1`) on
`{z | 0 < z.2.1}`. -/
theorem isNullLagrangianOn_dispDepNullLagrangian_case1 (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {α₀ : ℝ} (hα : α₀ ≠ -1) (c₁ : ℝ) :
    IsNullLagrangianOn
      (dispDepNullLagrangian B₀ β₀ (fun x ↦ α₀ * Real.log x)
        (fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))))
      {z | 0 < z.2.1} := by
  refine isNullLagrangianOn_dispDepNullLagrangian (α₂ := fun x ↦ α₀ / x) isOpen_Ioi B₀ hβ₀
    ?_ ?_ fun _ hx ↦ dispDepCase1_eq22 β₀ hα c₁ hx
  · refine contDiffOn_const.add (contDiffOn_const.mul fun _ (hx : 0 < _) ↦ ?_)
    exact (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  · intro x (hx : 0 < x)
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul α₀

/-- Exact time derivative along a `C²` curve `q` with `0 < q t` in the first special case
(`α₂ x = α₀ / x`, `α₀ ≠ -1`). -/
theorem hasDerivAt_dispDepNullLagrangian_case1 (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    {α₀ : ℝ} (hα : α₀ ≠ -1) (c₁ : ℝ) {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hqt : 0 < q t) :
    let Iα : ℝ → ℝ := fun x ↦ α₀ * Real.log x
    let γ₂ : ℝ → ℝ := fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))
    HasDerivAt (fun s ↦ dispDepNullLagrangian B₀ β₀ Iα γ₂ (s, q s, deriv q s))
      (B₀ * Real.exp (Iα (q t) + (β₀ / 2) * t) *
        dispDepDissipativeOp (fun x ↦ α₀ / x) (fun _ ↦ β₀) γ₂ q t) t := by
  refine hasDerivAt_dispDepNullLagrangian B₀ hβ₀ hq ?_ ?_ (dispDepCase1_eq22 β₀ hα c₁ hqt)
  · simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hqt.ne').const_mul α₀
  · exact ((Real.hasDerivAt_rpow_const (p := -(1 + α₀)) (Or.inl hqt.ne')).const_mul
      c₁).const_add ((1 / 4) * (β₀ ^ 2 / (1 + α₀))) |>.differentiableAt

/-- Post-composed Euler–Lagrange equivalence for the first special case
(`α₂ x = α₀ / x`, `α₀ ≠ -1`, `0 < q t`). -/
theorem eulerLagrangeOp_compLagrangian_dispDepNull_case1_eq_zero_iff
    {B₀ β₀ : ℝ} (hB₀ : B₀ ≠ 0) (hβ₀ : β₀ ≠ 0) {α₀ : ℝ} (hα : α₀ ≠ -1) (c₁ : ℝ)
    {F q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hqt : 0 < q t)
    (hF : ContDiffAt ℝ 2 F (dispDepNullLagrangian B₀ β₀ (fun x ↦ α₀ * Real.log x)
      (fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))) (t, q t, deriv q t)))
    (hF2 : iteratedDeriv 2 F (dispDepNullLagrangian B₀ β₀ (fun x ↦ α₀ * Real.log x)
      (fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))) (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (dispDepNullLagrangian B₀ β₀ (fun x ↦ α₀ * Real.log x)
      (fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))))) q t = 0 ↔
      dispDepDissipativeOp (fun x ↦ α₀ / x) (fun _ ↦ β₀)
        (fun x ↦ (1 / 4) * (β₀ ^ 2 / (1 + α₀)) + c₁ * x ^ (-(1 + α₀))) q t = 0 := by
  refine eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff isOpen_Ioi hB₀ hβ₀ hq hqt
    ?_ ?_ ?_ (fun _ hx ↦ dispDepCase1_eq22 β₀ hα c₁ hx) hF hF2
  · intro x (hx : 0 < x)
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul α₀
  · exact contDiffOn_const.div contDiffOn_id fun _ (hx : 0 < _) ↦ hx.ne'
  · refine contDiffOn_const.add (contDiffOn_const.mul fun _ (hx : 0 < _) ↦ ?_)
    exact (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt

/-- Second special case (`α₂ = 0`): for `x ≠ 0`, `γ₂ x = c₂ / x + (1 / 4) * β₀ ^ 2` satisfies the
constant-damping compatibility relation. -/
theorem dispDepCase2_eq22 (β₀ c₂ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    let γ₂ : ℝ → ℝ := fun y ↦ c₂ / y + (1 / 4) * β₀ ^ 2
    (1 / 4) * β₀ ^ 2 = x * deriv γ₂ x + γ₂ x * (1 + 0 * x) := by
  dsimp only
  have hd : HasDerivAt (fun y ↦ c₂ / y + (1 / 4) * β₀ ^ 2) (-c₂ / x ^ 2) x := by
    have hdiv := (hasDerivAt_const x c₂).fun_div (hasDerivAt_id' x) hx
    refine (hdiv.add_const ((1 / 4) * β₀ ^ 2)).congr_deriv ?_
    ring
  rw [hd.deriv]; field_simp [hx]; ring

/-- Nullity of `dispDepNullLagrangian` for the second special case (`α₂ = 0`) on
`{z | z.2.1 ≠ 0}`. -/
theorem isNullLagrangianOn_dispDepNullLagrangian_case2 (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    (c₂ : ℝ) :
    IsNullLagrangianOn
      (dispDepNullLagrangian B₀ β₀ (fun _ ↦ 0) (fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2))
      {z | z.2.1 ≠ 0} :=
  isNullLagrangianOn_dispDepNullLagrangian (α₂ := fun _ ↦ 0) isOpen_compl_singleton B₀ hβ₀
    ((contDiffOn_const.div contDiffOn_id fun _ hx ↦ hx).add contDiffOn_const)
    (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ)) fun _ hx ↦ dispDepCase2_eq22 β₀ c₂ hx

/-- Exact time derivative along a `C²` curve `q` with `q t ≠ 0` in the second special case
(`α₂ = 0`). -/
theorem hasDerivAt_dispDepNullLagrangian_case2 (B₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (c₂ : ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hqt : q t ≠ 0) :
    let γ₂ : ℝ → ℝ := fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2
    HasDerivAt (fun s ↦ dispDepNullLagrangian B₀ β₀ (fun _ ↦ 0) γ₂ (s, q s, deriv q s))
      (B₀ * Real.exp ((β₀ / 2) * t) *
        dispDepDissipativeOp (fun _ ↦ 0) (fun _ ↦ β₀) γ₂ q t) t := by
  have hγ : DifferentiableAt ℝ (fun y ↦ c₂ / y + (1 / 4) * β₀ ^ 2) (q t) :=
    (((hasDerivAt_const (q t) c₂).fun_div (hasDerivAt_id' (q t)) hqt).add_const
      ((1 / 4) * β₀ ^ 2)).differentiableAt
  simpa using hasDerivAt_dispDepNullLagrangian B₀ hβ₀ hq (α₂ := fun _ ↦ 0)
    (hasDerivAt_const (q t) (0 : ℝ)) hγ (dispDepCase2_eq22 β₀ c₂ hqt)

/-- Post-composed Euler–Lagrange equivalence for the second special case (`α₂ = 0`, `q t ≠ 0`). -/
theorem eulerLagrangeOp_compLagrangian_dispDepNull_case2_eq_zero_iff
    {B₀ β₀ : ℝ} (hB₀ : B₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (c₂ : ℝ) {F q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hqt : q t ≠ 0)
    (hF : ContDiffAt ℝ 2 F (dispDepNullLagrangian B₀ β₀ (fun _ ↦ 0)
      (fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2) (t, q t, deriv q t)))
    (hF2 : iteratedDeriv 2 F (dispDepNullLagrangian B₀ β₀ (fun _ ↦ 0)
      (fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2) (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (dispDepNullLagrangian B₀ β₀ (fun _ ↦ 0)
      (fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2))) q t = 0 ↔
      dispDepDissipativeOp (fun _ ↦ 0) (fun _ ↦ β₀) (fun x ↦ c₂ / x + (1 / 4) * β₀ ^ 2) q t = 0 :=
  eulerLagrangeOp_compLagrangian_dispDepNull_eq_zero_iff isOpen_compl_singleton hB₀ hβ₀ hq hqt
    (fun _ _ ↦ hasDerivAt_const _ (0 : ℝ)) contDiffOn_const
    ((contDiffOn_const.div contDiffOn_id fun _ hx ↦ hx).add contDiffOn_const)
    (fun _ hx ↦ dispDepCase2_eq22 β₀ c₂ hx) hF hF2

end SpecialCasesOneAndTwo

/-! ### 5. Special Case 3 (`β₀ = 0`) -/

section ZeroBetaCase

/-- Zero-damping compatibility equivalence: for `B₀ ≠ 0`, `t ≠ 0`, and `Iα, γ₂` differentiable at
`x`, `partialSnd (dispDepZeroBetaGen B₀ Iα) (x, t) =
partialFst (fun p ↦ p.1 * dispDepZeroBetaC B₀ Iα γ₂ p) (x, t)` holds if and only if
`deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x = 0`. -/
theorem partialSnd_dispDepZeroBetaGen_eq_partialFst_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0)
    {Iα γ₂ : ℝ → ℝ} {x t : ℝ} (ht : t ≠ 0) (hIα : DifferentiableAt ℝ Iα x)
    (hγ₂ : DifferentiableAt ℝ γ₂ x) :
    partialSnd (dispDepZeroBetaGen B₀ Iα) (x, t) =
        partialFst (fun p ↦ p.1 * dispDepZeroBetaC B₀ Iα γ₂ p) (x, t) ↔
      deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x = 0 := by
  have hsnd : partialSnd (dispDepZeroBetaGen B₀ Iα) (x, t) = 0 := by
    simp [partialSnd_def, dispDepZeroBetaGen_apply]
  have hprod : DifferentiableAt ℝ (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x :=
    (differentiableAt_id.mul hγ₂).mul hIα.exp
  have hfst : partialFst (fun p ↦ p.1 * dispDepZeroBetaC B₀ Iα γ₂ p) (x, t) =
      (B₀ * t) * deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x := by
    rw [partialFst_def]
    have heq : (fun y ↦ y * dispDepZeroBetaC B₀ Iα γ₂ (y, t)) =
        fun y ↦ (B₀ * t) * (y * γ₂ y * Real.exp (Iα y)) := by
      ext y; rw [dispDepZeroBetaC_apply]; ring
    rw [heq]; exact (hprod.hasDerivAt.const_mul (B₀ * t)).deriv
  rw [hsnd, hfst, eq_comm, mul_eq_zero, or_iff_right (mul_ne_zero hB₀ ht)]

/-- Explicit product expansion of `deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x`, matching the
constant-damping compatibility expression specialized to `β₀ = 0`. -/
theorem deriv_mul_gamma_exp_eq {α₂ Iα γ₂ : ℝ → ℝ} {x : ℝ} (hIα : HasDerivAt Iα (α₂ x) x)
    (hγ₂ : DifferentiableAt ℝ γ₂ x) :
    deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x =
      (x * deriv γ₂ x + γ₂ x * (1 + α₂ x * x)) * Real.exp (Iα x) := by
  have h1 : HasDerivAt (fun y ↦ y * γ₂ y) (1 * γ₂ x + x * deriv γ₂ x) x :=
    (hasDerivAt_id x).fun_mul hγ₂.hasDerivAt
  refine ((h1.fun_mul hIα.exp).congr_deriv ?_).deriv
  ring

/-- Repaired zero-damping coefficient characterization: on an open convex subset `I ⊆ {0}ᶜ`, if
`Iα` and `γ₂` are differentiable on `I`, then
`∀ x ∈ I, deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x = 0` holds if and only if
`∃ c₃ : ℝ, ∀ x ∈ I, γ₂ x = (c₃ / x) * Real.exp (-Iα x)`. -/
theorem dispDepZeroBeta_null_iff_exp_neg {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∉ I) {Iα γ₂ : ℝ → ℝ} (hIα : ∀ x ∈ I, DifferentiableAt ℝ Iα x)
    (hγ₂ : ∀ x ∈ I, DifferentiableAt ℝ γ₂ x) :
    (∀ x ∈ I, deriv (fun y ↦ y * γ₂ y * Real.exp (Iα y)) x = 0) ↔
      ∃ c₃ : ℝ, ∀ x ∈ I, γ₂ x = (c₃ / x) * Real.exp (-Iα x) := by
  constructor
  · intro hderiv
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    let g : ℝ → ℝ := fun y ↦ y * γ₂ y * Real.exp (Iα y)
    have hdiff : DifferentiableOn ℝ g I := fun y hy ↦
      ((differentiableAt_id.mul (hγ₂ y hy)).mul (hIα y hy).exp).differentiableWithinAt
    refine ⟨g x₀, fun x hx ↦ ?_⟩
    have hconst : g x = g x₀ :=
      hI.is_const_of_deriv_eq_zero hIc.isPreconnected hdiff hderiv hx hx₀
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    have hexp : Real.exp (Iα x) ≠ 0 := (Real.exp_pos _).ne'
    calc
      γ₂ x = (x * γ₂ x * Real.exp (Iα x)) / x * (Real.exp (Iα x))⁻¹ := by
        field_simp [hx0, hexp]
      _ = (g x₀ / x) * Real.exp (-Iα x) := by
        rw [show x * γ₂ x * Real.exp (Iα x) = g x₀ from hconst, Real.exp_neg]
  · rintro ⟨c₃, hc₃⟩ x hx
    have hev : (fun y ↦ y * γ₂ y * Real.exp (Iα y)) =ᶠ[𝓝 x] fun _ ↦ c₃ := by
      filter_upwards [hI.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
      rw [hc₃ y hy]
      calc y * ((c₃ / y) * Real.exp (-Iα y)) * Real.exp (Iα y)
          = (y * (c₃ / y)) * (Real.exp (-Iα y) * Real.exp (Iα y)) := by ring
        _ = c₃ := by rw [mul_div_cancel₀ _ hy0, ← Real.exp_add]; simp
    exact hev.deriv_eq.trans (deriv_const x c₃)

private lemma dispDepZeroBetaNullLagrangian_eq_of_exp_neg (B₀ c₃ : ℝ) {Iα γ₂ : ℝ → ℝ}
    {s x v : ℝ} (hx0 : x ≠ 0) (hγ₂ : γ₂ x = (c₃ / x) * Real.exp (-Iα x)) :
    dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (s, x, v) =
      B₀ * (v * Real.exp (Iα x) + c₃ * s) := by
  rw [dispDepZeroBetaNullLagrangian_apply, hγ₂]
  calc B₀ * (v + x * s * ((c₃ / x) * Real.exp (-Iα x))) * Real.exp (Iα x)
      = B₀ * (v * Real.exp (Iα x) +
          (x * (c₃ / x)) * s * (Real.exp (-Iα x) * Real.exp (Iα x))) := by ring
    _ = B₀ * (v * Real.exp (Iα x) + c₃ * s) := by
        rw [mul_div_cancel₀ _ hx0, ← Real.exp_add]; simp

/-- Nullity of `dispDepZeroBetaNullLagrangian B₀ Iα γ₂` on `{z | z.2.1 ∈ I}` for an open set `I`
with `0 ∉ I`, `Iα` differentiable on `I`, and `γ₂ x = (c₃ / x) * Real.exp (-Iα x)` on `I`. -/
theorem isNullLagrangianOn_dispDepZeroBetaNullLagrangian {I : Set ℝ} (hI : IsOpen I)
    (h0 : (0 : ℝ) ∉ I) (B₀ c₃ : ℝ) {Iα γ₂ : ℝ → ℝ}
    (hIα : ∀ x ∈ I, DifferentiableAt ℝ Iα x)
    (hγ₂ : ∀ x ∈ I, γ₂ x = (c₃ / x) * Real.exp (-Iα x)) :
    IsNullLagrangianOn (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) {z | z.2.1 ∈ I} := by
  intro q t hq hqt
  have hq1 : DifferentiableAt ℝ q t := hq.differentiableAt two_ne_zero
  have hm : HasDerivAt (fun s ↦ lagMom (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) s (q s) (deriv q s))
      (B₀ * (Real.exp (Iα (q t)) * (deriv Iα (q t) * deriv q t))) t := by
    have hcomp : HasDerivAt (fun s ↦ Iα (q s)) (deriv Iα (q t) * deriv q t) t := by
      simpa [Function.comp_def] using (hIα (q t) hqt).hasDerivAt.comp t hq1.hasDerivAt
    simpa only [lagMom_dispDepZeroBetaNullLagrangian] using hcomp.exp.const_mul B₀
  have hp : lagPosDeriv (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) t (q t) (deriv q t) =
      B₀ * (Real.exp (Iα (q t)) * (deriv Iα (q t) * deriv q t)) := by
    rw [lagPosDeriv_def]
    have hev : (fun y ↦ dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (t, y, deriv q t)) =ᶠ[𝓝 (q t)]
        fun y ↦ B₀ * (deriv q t * Real.exp (Iα y) + c₃ * t) := by
      filter_upwards [hI.mem_nhds hqt] with y hy
      exact dispDepZeroBetaNullLagrangian_eq_of_exp_neg B₀ c₃ (fun h ↦ h0 (h ▸ hy)) (hγ₂ y hy)
    have hd : HasDerivAt (fun y ↦ B₀ * (deriv q t * Real.exp (Iα y) + c₃ * t))
        (B₀ * (deriv q t * (Real.exp (Iα (q t)) * deriv Iα (q t)))) (q t) :=
      (((hIα (q t) hqt).hasDerivAt.exp.const_mul (deriv q t)).add_const (c₃ * t)).const_mul B₀
    rw [hev.deriv_eq, hd.deriv]; ring
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hp, sub_self]

/-- Exact time derivative of `dispDepZeroBetaNullLagrangian B₀ Iα γ₂` along a `C²` curve `q` at
`t` when `γ₂ x = (c₃ / x) * Real.exp (-Iα x)` on an open set `I` with `0 ∉ I`: equals
`B₀ * Real.exp (Iα (q t)) * dispDepDissipativeOp α₂ (fun _ ↦ 0) γ₂ q t`. -/
theorem hasDerivAt_dispDepZeroBetaNullLagrangian {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∉ I)
    (B₀ c₃ : ℝ) {α₂ Iα γ₂ q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hqt : q t ∈ I)
    (hIα : HasDerivAt Iα (α₂ (q t)) (q t))
    (hγ₂ : ∀ x ∈ I, γ₂ x = (c₃ / x) * Real.exp (-Iα x)) :
    HasDerivAt (fun s ↦ dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (s, q s, deriv q s))
      (B₀ * Real.exp (Iα (q t)) * dispDepDissipativeOp α₂ (fun _ ↦ 0) γ₂ q t) t := by
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have hIαq : HasDerivAt (fun s ↦ Iα (q s)) (α₂ (q t) * deriv q t) t := by
    simpa [Function.comp_def] using hIα.comp t hq1
  have hmain : HasDerivAt (fun s ↦ B₀ * (deriv q s * Real.exp (Iα (q s)) + c₃ * s))
      (B₀ * ((iteratedDeriv 2 q t * Real.exp (Iα (q t)) +
        deriv q t * (Real.exp (Iα (q t)) * (α₂ (q t) * deriv q t))) + c₃)) t := by
    have h2 : HasDerivAt (fun s ↦ c₃ * s) c₃ t := by simpa using (hasDerivAt_id t).const_mul c₃
    exact (((hasDerivAt_sndDeriv hq).fun_mul hIαq.exp).fun_add h2).const_mul B₀
  have hev : (fun s ↦ dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (s, q s, deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ B₀ * (deriv q s * Real.exp (Iα (q s)) + c₃ * s) := by
    filter_upwards [hq1.continuousAt.eventually (hI.mem_nhds hqt)] with s hs
    exact dispDepZeroBetaNullLagrangian_eq_of_exp_neg B₀ c₃ (fun h ↦ h0 (h ▸ hs)) (hγ₂ (q s) hs)
  have hc₃_eq : Real.exp (Iα (q t)) * (γ₂ (q t) * q t) = c₃ := by
    rw [hγ₂ (q t) hqt]
    calc Real.exp (Iα (q t)) * ((c₃ / q t) * Real.exp (-Iα (q t)) * q t)
        = (c₃ / q t * q t) * (Real.exp (-Iα (q t)) * Real.exp (Iα (q t))) := by ring
      _ = c₃ := by rw [div_mul_cancel₀ _ fun h ↦ h0 (h ▸ hqt), ← Real.exp_add]; simp
  refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [dispDepDissipativeOp_apply, ← hc₃_eq]; ring

/-- Post-composed Euler–Lagrange equivalence for zero damping (`β₀ = 0`): on an open spatial set
`I` with `0 ∉ I`, under `B₀ ≠ 0`, `HasDerivAt Iα (α₂ x) x` on `I`, `C¹` regularity of `α₂` on `I`,
`γ₂ x = (c₃ / x) * Real.exp (-Iα x)` on `I`, a `C²` curve `q` with `q t ∈ I`, and a `C²` outer map
`F` with `iteratedDeriv 2 F (...) ≠ 0`,
`eulerLagrangeOp (compLagrangian F (dispDepZeroBetaNullLagrangian B₀ Iα γ₂)) q t = 0` holds if and
only if `dispDepDissipativeOp α₂ (fun _ ↦ 0) γ₂ q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_dispDepZeroBetaNull_eq_zero_iff
    {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∉ I) {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (c₃ : ℝ)
    {α₂ Iα γ₂ F q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hqt : q t ∈ I)
    (hIα : ∀ x ∈ I, HasDerivAt Iα (α₂ x) x) (hα₂ : ContDiffOn ℝ 1 α₂ I)
    (hγ₂ : ∀ x ∈ I, γ₂ x = (c₃ / x) * Real.exp (-Iα x))
    (hF : ContDiffAt ℝ 2 F (dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (t, q t, deriv q t)))
    (hF2 : iteratedDeriv 2 F (dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (dispDepZeroBetaNullLagrangian B₀ Iα γ₂)) q t = 0 ↔
      dispDepDissipativeOp α₂ (fun _ ↦ 0) γ₂ q t = 0 := by
  have hIα_cd : ContDiffOn ℝ 2 Iα I := contDiffOn_two_of_hasDerivAt hI hIα hα₂
  have hγ₂_cd : ContDiffOn ℝ 2 γ₂ I :=
    ((contDiffOn_const.div contDiffOn_id fun _ hx h ↦ h0 (h ▸ hx)).mul
      hIα_cd.neg.exp).congr hγ₂
  have hL_cd : ContDiffOn ℝ 2 (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) {z | z.2.1 ∈ I} := by
    have hx : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) {z | z.2.1 ∈ I} :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    exact (((contDiffOn_const (c := B₀)).mul ((contDiff_snd.comp contDiff_snd).contDiffOn.add
      ((hx.mul contDiffOn_fst).mul (hγ₂_cd.comp hx fun _ hz ↦ hz)))).mul
      (hIα_cd.comp hx fun _ hz ↦ hz).exp)
  have hΩ : IsOpen {z : ℝ × ℝ × ℝ | z.2.1 ∈ I} :=
    (continuous_fst.comp continuous_snd).isOpen_preimage I hI
  have hmom_ne : lagMom (dispDepZeroBetaNullLagrangian B₀ Iα γ₂) t (q t) (deriv q t) *
      iteratedDeriv 2 F (dispDepZeroBetaNullLagrangian B₀ Iα γ₂ (t, q t, deriv q t)) ≠ 0 := by
    rw [lagMom_dispDepZeroBetaNullLagrangian]
    exact mul_ne_zero (mul_ne_zero hB₀ (Real.exp_pos _).ne') hF2
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq
      (hL_cd.contDiffAt (hΩ.mem_nhds hqt)) hF
      (isNullLagrangianOn_dispDepZeroBetaNullLagrangian hI h0 B₀ c₃
        (fun x hx ↦ (hIα x hx).differentiableAt) hγ₂) hqt hmom_ne,
    (hasDerivAt_dispDepZeroBetaNullLagrangian hI h0 B₀ c₃ hq hqt (hIα (q t) hqt) hγ₂).deriv,
    mul_eq_zero, or_iff_right (mul_ne_zero hB₀ (Real.exp_pos _).ne')]

end ZeroBetaCase

/-! ### 6. Discrepancy Disproofs and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Discrepancy counterexample for the upper integration limit of `Iα`: evaluating `Iα` at `t`
rather than `x` in `B_printed (x, t) = exp (Iα t + (β₂ x / 2) * t)` with `α₂ = 1` and `β₂ = 2`
makes `B_printed` independent of `x`, so `partialFst B_printed (x, t) = 0 ≠ α₂ x * B_printed (x, t)`
for every `(x, t)`. -/
theorem printedEq19_false_witness :
    let α₂ : ℝ → ℝ := fun _ ↦ 1
    let β₂ : ℝ → ℝ := fun _ ↦ 2
    let Iα : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, α₂ u
    let B_printed : ℝ × ℝ → ℝ := fun p ↦ Real.exp (Iα p.2 + (β₂ p.1 / 2) * p.2)
    ∀ x t : ℝ, partialFst B_printed (x, t) = 0 ∧
      partialFst B_printed (x, t) ≠ α₂ x * B_printed (x, t) := by
  intro α₂ β₂ Iα B_printed x t
  have hfst : partialFst B_printed (x, t) = 0 := by simp [partialFst_def, B_printed, β₂]
  refine ⟨hfst, ?_⟩
  rw [hfst]; simpa [α₂, B_printed] using (Real.exp_pos (Iα t + (β₂ x / 2) * t)).ne

/-- Discrepancy counterexample for omitting the spatial factor `x` in the displacement-dependent
null condition: for `α₂ = 0`, `Iα = 0`, `β₂ = 2`, `γ₂ x = 1 + 1 / x`, and `B₀ = 1` at
`(x, t) = (2, 0)`, the compatibility condition holds and `(1 / 4) * (β₂ 2 ^ 2 / γ₂ 2) = 2 / 3`,
whereas omitting the factor `x` from the bracket gives `5 / 6 ≠ 2 / 3`. -/
theorem printedEq21_false_witness :
    let α₂ : ℝ → ℝ := fun _ ↦ 0
    let Iα : ℝ → ℝ := fun _ ↦ 0
    let β₂ : ℝ → ℝ := fun _ ↦ 2
    let γ₂ : ℝ → ℝ := fun x ↦ 1 + 1 / x
    partialSnd (dispDepGen 1 Iα β₂) (2, 0) =
        partialFst (fun p ↦ p.1 * dispDepC 1 Iα β₂ γ₂ p) (2, 0) ∧
      (1 / 4) * (β₂ 2 ^ 2 / γ₂ 2) = 2 / 3 ∧
      1 + (deriv γ₂ 2 / γ₂ 2 - deriv β₂ 2 / β₂ 2 + α₂ 2 + (1 / 2) * deriv β₂ 2 * 0) = 5 / 6 ∧
      (1 / 4) * (β₂ 2 ^ 2 / γ₂ 2) ≠
        1 + (deriv γ₂ 2 / γ₂ 2 - deriv β₂ 2 / β₂ 2 + α₂ 2 + (1 / 2) * deriv β₂ 2 * 0) := by
  dsimp only
  have hγ_d : HasDerivAt (fun x : ℝ ↦ 1 + 1 / x) (-1 / 4) 2 := by
    have hinv := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_div (hasDerivAt_id (2 : ℝ)) (by norm_num)
    refine (hinv.const_add (1 : ℝ)).congr_deriv ?_; norm_num
  have hcond : partialSnd (dispDepGen 1 (fun _ ↦ 0) (fun _ ↦ 2)) (2, 0) =
      partialFst (fun p ↦ p.1 * dispDepC 1 (fun _ ↦ 0) (fun _ ↦ 2) (fun x ↦ 1 + 1 / x) p)
        (2, 0) := by
    rw [partialSnd_dispDepGen_constBeta_eq_partialFst_iff one_ne_zero (by norm_num)
      (α₂ := fun _ ↦ 0) (hasDerivAt_const (2 : ℝ) (0 : ℝ)) hγ_d.differentiableAt, hγ_d.deriv]
    norm_num
  refine ⟨hcond, by norm_num, ?_, ?_⟩
  · rw [hγ_d.deriv, deriv_const']; norm_num
  · rw [hγ_d.deriv, deriv_const']; norm_num

/-- Discrepancy counterexample for the exponent sign in the zero-damping coefficient: for
`α₂ = 1`, `Iα = id`, `c₃ = 1`, and `B₀ = 1`, substituting `γ₂ x = (1 / x) * Real.exp x` into
`dispDepZeroBetaNullLagrangian` yields a non-null Lagrangian with
`eulerLagrangeOp ... (fun _ ↦ 1) 1 = -2 * Real.exp 2 ≠ 0`. -/
theorem printedEq29_not_null_witness :
    let γ₂ : ℝ → ℝ := fun x ↦ (1 / x) * Real.exp x
    eulerLagrangeOp (dispDepZeroBetaNullLagrangian 1 id γ₂) (fun _ ↦ 1) 1 = -2 * Real.exp 2 ∧
      eulerLagrangeOp (dispDepZeroBetaNullLagrangian 1 id γ₂) (fun _ ↦ 1) 1 ≠ 0 := by
  dsimp only
  let L := dispDepZeroBetaNullLagrangian 1 id (fun x ↦ (1 / x) * Real.exp x)
  have hm : HasDerivAt (fun s ↦ lagMom L s ((fun _ : ℝ ↦ (1 : ℝ)) s)
      (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) 0 1 := by
    have hconst : (fun s ↦ lagMom L s ((fun _ : ℝ ↦ (1 : ℝ)) s)
        (deriv (fun _ : ℝ ↦ (1 : ℝ)) s)) = fun _ ↦ Real.exp 1 := by
      ext s; simp [L, lagMom_dispDepZeroBetaNullLagrangian]
    rw [hconst]; exact hasDerivAt_const (1 : ℝ) (Real.exp 1)
  have hpos : lagPosDeriv L 1 1 (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1) = 2 * Real.exp 2 := by
    rw [lagPosDeriv_def]
    have hev : (fun y ↦ L (1, y, deriv (fun _ : ℝ ↦ (1 : ℝ)) 1)) =ᶠ[𝓝 (1 : ℝ)]
        fun y ↦ Real.exp (2 * y) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
      simp only [L, dispDepZeroBetaNullLagrangian_apply, id_eq, deriv_const', zero_add, one_mul,
        mul_one]
      calc y * ((1 / y) * Real.exp y) * Real.exp y
          = (y * (1 / y)) * (Real.exp y * Real.exp y) := by ring
        _ = Real.exp (y + y) := by rw [mul_one_div_cancel hy.ne', one_mul, ← Real.exp_add]
        _ = Real.exp (2 * y) := by ring_nf
    have hd : HasDerivAt (fun y ↦ Real.exp (2 * y)) (2 * Real.exp 2) 1 := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
      simpa [mul_comm, two_mul] using hlin.exp
    exact hev.deriv_eq.trans hd.deriv
  have hel : eulerLagrangeOp L (fun _ ↦ 1) 1 = -2 * Real.exp 2 := by
    rw [eulerLagrangeOp_eq_of_hasDerivAt hm, hpos]; ring
  exact ⟨hel, hel ▸ mul_ne_zero (by norm_num) (Real.exp_pos 2).ne'⟩

/-- Non-vacuity witness for the first special case (`α₀ = 1`, `β₀ = 2`, `c₁ = 1`, `B₀ = 1` on
`x > 0`): along `q = Real.exp`, the Lagrangian is nonzero at `t = 0` (`= 5 / 2`) while
`eulerLagrangeOp` vanishes for all `t : ℝ`. -/
theorem dispDepNullLagrangian_case1_witness :
    let Iα : ℝ → ℝ := fun x ↦ 1 * Real.log x
    let γ₂ : ℝ → ℝ := fun x ↦ (1 / 4) * ((2 : ℝ) ^ 2 / (1 + 1)) + 1 * x ^ (-(1 + 1 : ℝ))
    dispDepNullLagrangian 1 2 Iα γ₂ (0, Real.exp 0, deriv Real.exp 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (dispDepNullLagrangian 1 2 Iα γ₂) Real.exp t = 0 := by
  dsimp only
  refine ⟨?_, fun t ↦ isNullLagrangianOn_dispDepNullLagrangian_case1 1 (by norm_num) (by norm_num)
    1 Real.exp t Real.contDiff_exp.contDiffAt (Real.exp_pos t)⟩
  simp [dispDepNullLagrangian_apply, Real.deriv_exp]; norm_num

/-- Non-vacuity witness for the second special case (`β₀ = 2`, `c₂ = 1`, `B₀ = 1` on `x ≠ 0`):
along `q = Real.exp`, the Lagrangian is nonzero at `t = 0` (`= 3`) while `eulerLagrangeOp` vanishes
for all `t : ℝ`. -/
theorem dispDepNullLagrangian_case2_witness :
    let γ₂ : ℝ → ℝ := fun x ↦ 1 / x + (1 / 4) * (2 : ℝ) ^ 2
    dispDepNullLagrangian 1 2 (fun _ ↦ 0) γ₂ (0, Real.exp 0, deriv Real.exp 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (dispDepNullLagrangian 1 2 (fun _ ↦ 0) γ₂) Real.exp t = 0 := by
  dsimp only
  refine ⟨?_, fun t ↦ isNullLagrangianOn_dispDepNullLagrangian_case2 1 (by norm_num) 1
    Real.exp t Real.contDiff_exp.contDiffAt (Real.exp_pos t).ne'⟩
  simp [dispDepNullLagrangian_apply, Real.deriv_exp]; norm_num

/-- Non-vacuity witness for the repaired third special case (`α₂ = 1`, `Iα = id`, `c₃ = 1`,
`B₀ = 1`, `γ₂ x = (1 / x) * Real.exp (-x)` on `x > 0`): along `q = Real.exp`, the Lagrangian is
nonzero at `t = 0` (`= Real.exp 1`) while `eulerLagrangeOp` vanishes for all `t : ℝ`. -/
theorem dispDepZeroBetaNullLagrangian_witness :
    let γ₂ : ℝ → ℝ := fun x ↦ (1 / x) * Real.exp (-x)
    dispDepZeroBetaNullLagrangian 1 id γ₂ (0, Real.exp 0, deriv Real.exp 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (dispDepZeroBetaNullLagrangian 1 id γ₂) Real.exp t = 0 := by
  dsimp only
  refine ⟨?_, fun t ↦ isNullLagrangianOn_dispDepZeroBetaNullLagrangian isOpen_Ioi
    (lt_irrefl (0 : ℝ)) 1 1 (fun _ _ ↦ differentiableAt_id) (fun _ _ ↦ rfl)
    Real.exp t Real.contDiff_exp.contDiffAt (Real.exp_pos t)⟩
  simp [dispDepZeroBetaNullLagrangian_apply, Real.deriv_exp, (Real.exp_pos 1).ne']

end ErrataAndWitnesses

end Papers.arxiv_2203_04470

end
