module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Joseph Baader, Philipp Althaus,
   André Bardow, Manuel Dahmen, "Demand Response for Flat Nonlinear MIMO Processes using Dynamic
   Ramping Constraints", arXiv:2205.14598, https://arxiv.org/abs/2205.14598, DOI:
   https://doi.org/10.1016/j.compchemeng.2023.108171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14598.Defs
public import Papers.arxiv_2205_14598.ReactorDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reactor-Separator Flat Backtransformation, Double-Arrhenius Analysis, and Second-Order DRC

Formalization of the flat process reformulation (`supplement.tex` §3.3, `(S14)`–`(S25)`), Equation
`(14)` double-Arrhenius analysis (`ms.tex` §4.3: same-sign uniqueness, opposite-sign two-root
counterexample on `[410, 460]`, and derivative-dominance repair verified on `caseStudySimProcess`),
6-state ODE trajectory reconstruction, Table 1 structural dependencies, rate-limit maps
`(S26)`–`(S27)`, and second-order affine/PWA dynamic ramping constraints `(15)`–`(17)` with ramp
duration bounds (`ms.tex` §4.3–4.4) for Baader et al. (`arXiv:2205.14598v3`), under standard Lean
axioms.

## Main declarations

- **Backtransformation & ODE reconstruction**: `reactorCA1`, `reactorOperatingStrategy`,
  `reactorFB`, `reactorCB1`, `reactorQ2`, `reactorFp`, `reactorPsi`, `reactorQ1`,
  `reactorNuFromQ1`, `reactor_operatingStrategy_solves_ode`,
  `caseStudy_operatingStrategy_nonconstant_solves_ode`, `reactor_table1_structural_dependencies`.
- **Equation `(14)` analysis**: `doubleArrhenius`, `reactorPsi_eq_doubleArrhenius`,
  `doubleArrhenius_unique_of_same_sign`, `doubleArrhenius_two_roots_counterexample`,
  `doubleArrhenius_unique_on_Icc_of_deriv_pos`, `doubleArrhenius_unique_on_Icc_of_deriv_neg`,
  `caseStudy_reactorPsi_deriv_neg_on_tableS4`, `caseStudy_reactorPsi_unique_on_tableS4`.
- **Rate limits `(S26)`–`(S27)`, DRC `(15)`–`(17)`, and ramp bounds**: `reactorThetaT1`,
  `reactorTempFromQ2`, `reactorThetaQ2`, `IsSecondOrderAffinePWADRC`,
  `isSecondOrderAffinePWADRC_iff_isDynamicRamping`, `rampUp_duration_ge_of_deriv_le`,
  `rampDown_duration_ge_of_le_deriv`.

## Source correspondence

- `ms.tex`: Eq. `(14)` (`ll. 604–609`), Table 1 (`ll. 617–639`),
  Eqs. `(15)`–`(17)` (`ll. 670–677`), and §4.4 (`ll. 680–717`).
- `supplement.tex`: Eqs. `(S14)`–`(S30)` (`ll. 366–515`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

/-! ### Explicit algebraic backtransformation maps (`supplement.tex` §3.3, `(S14)`–`(S25)`) -/

/-- Linear operating strategy `c_{A1}(ρ) = a₀ + a₁ ρ` (`(S13)`, `(S17)`). -/
def reactorCA1 (a0 a1 ρ : ℝ) : ℝ := a0 + a1 * ρ
theorem reactorCA1_def (a0 a1 ρ : ℝ) : reactorCA1 a0 a1 ρ = a0 + a1 * ρ := by rfl
theorem hasDerivAt_reactorCA1 (a0 a1 ρ : ℝ) : HasDerivAt (reactorCA1 a0 a1) a1 ρ := by
  rw [show reactorCA1 a0 a1 = fun r ↦ a0 + a1 * r from rfl]
  exact (((hasDerivAt_id' ρ).const_mul a1).const_add a0).congr_deriv (by ring)
/-- Operating strategy `π(ρ) = (cA2Nom, cB2Nom, T2Nom, a₀ + a₁ ρ)` (`(S14)`–`(S17)`). -/
def reactorOperatingStrategy (a0 a1 : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun _ ↦ cA2Nom, fun _ ↦ cB2Nom, fun _ ↦ T2Nom, reactorCA1 a0 a1]
/-- `reactorOperatingStrategy` satisfies `IsNominalStrategy` with `l = 3` constant targets. -/
theorem isNominalStrategy_reactorOperatingStrategy (a0 a1 : ℝ) (d : ℕ) :
    IsNominalStrategy 3 d ![cA2Nom, cB2Nom, T2Nom, a0] (reactorOperatingStrategy a0 a1) := by
  rw [isNominalStrategy_iff]; refine ⟨by norm_num, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k <;> first | rfl | simp at hk
  · fin_cases k <;>
      first | exact contDiff_const | exact contDiff_const.add (contDiff_const.mul contDiff_id)
/-- Bottom stream `F_B(ρ)` solving `ẋ₃ = c'_{A2} = 0` (`(S18)`, `supplement.tex:388`). -/
noncomputable def reactorFB (p : ReactorProcess) (a0 a1 ρ : ℝ) : ℝ :=
  ρ * ((vaporCAv p cA2Nom cB2Nom - cA2Nom) / (reactorCA1 a0 a1 ρ - cA2Nom) - 1)
theorem reactorFB_def (p : ReactorProcess) (a0 a1 ρ : ℝ) : reactorFB p a0 a1 ρ =
    ρ * ((vaporCAv p cA2Nom cB2Nom - cA2Nom) / (reactorCA1 a0 a1 ρ - cA2Nom) - 1) := by rfl
/-- Exact inversion of `ẋ₃ = 0` for `F_B` (`(S18)`). -/
theorem reactorRHS_three_eq_zero_iff_FB {p : ReactorProcess} {a0 a1 ρ : ℝ} {x : Fin 6 → ℝ}
    {u : Fin 4 → ℝ} (hx0 : x 0 = reactorCA1 a0 a1 ρ) (hx3 : x 3 = cA2Nom) (hx4 : x 4 = cB2Nom)
    (hV₂ : p.V₂ ≠ 0) (hcA : reactorCA1 a0 a1 ρ ≠ cA2Nom) :
    reactorRHS p x u ρ 3 = 0 ↔ u 0 = reactorFB p a0 a1 ρ := by
  have hd : reactorCA1 a0 a1 ρ - cA2Nom ≠ 0 := sub_ne_zero.mpr hcA
  rw [show reactorRHS p x u ρ 3 = (u 0 - reactorFB p a0 a1 ρ) *
    ((reactorCA1 a0 a1 ρ - cA2Nom) / p.V₂) by
      rw [reactorRHS_apply_three, hx0, hx3, hx4, reactorFB_def]; field_simp [hd, hV₂]; ring,
    mul_eq_zero, or_iff_left (div_ne_zero hd hV₂), sub_eq_zero]
/-- VLE slope factor `(cB2Nom - c_{Bv}^{\mathrm{nom}}) / (cA2Nom - c_{Av}^{\mathrm{nom}})`. -/
noncomputable def reactorCB1Factor (p : ReactorProcess) : ℝ :=
  (cB2Nom - vaporCBv p cA2Nom cB2Nom) / (cA2Nom - vaporCAv p cA2Nom cB2Nom)
/-- Reactor concentration `c_{B1}(ρ)` solving `ẋ₄ = c'_{B2} = 0` (`(S20)`, `supplement.tex:404`). -/
noncomputable def reactorCB1 (p : ReactorProcess) (a0 a1 ρ : ℝ) : ℝ :=
  (reactorCA1 a0 a1 ρ * cB2Nom - reactorCA1 a0 a1 ρ * vaporCBv p cA2Nom cB2Nom +
    cA2Nom * vaporCBv p cA2Nom cB2Nom - vaporCAv p cA2Nom cB2Nom * cB2Nom) /
    (cA2Nom - vaporCAv p cA2Nom cB2Nom)
theorem reactorCB1_def (p : ReactorProcess) (a0 a1 ρ : ℝ) : reactorCB1 p a0 a1 ρ =
    (reactorCA1 a0 a1 ρ * cB2Nom - reactorCA1 a0 a1 ρ * vaporCBv p cA2Nom cB2Nom +
      cA2Nom * vaporCBv p cA2Nom cB2Nom - vaporCAv p cA2Nom cB2Nom * cB2Nom) /
      (cA2Nom - vaporCAv p cA2Nom cB2Nom) := by rfl
/-- Exact inversion of `ẋ₄ = 0` for `c_{B1}` (`(S19)`–`(S20)`). -/
theorem reactorRHS_four_eq_zero_iff_CB1 {p : ReactorProcess} {a0 a1 ρ : ℝ} {x : Fin 6 → ℝ}
    {u : Fin 4 → ℝ} (hu0 : u 0 = reactorFB p a0 a1 ρ) (hx3 : x 3 = cA2Nom) (hx4 : x 4 = cB2Nom)
    (hV₂ : p.V₂ ≠ 0) (hρ : ρ ≠ 0) (hcA : reactorCA1 a0 a1 ρ ≠ cA2Nom)
    (hcAv : cA2Nom ≠ vaporCAv p cA2Nom cB2Nom) :
    reactorRHS p x u ρ 4 = 0 ↔ x 1 = reactorCB1 p a0 a1 ρ := by
  have hd1 := sub_ne_zero.mpr hcA; have hd2 := sub_ne_zero.mpr hcAv
  have hfac : reactorRHS p x u ρ 4 = (x 1 - reactorCB1 p a0 a1 ρ) *
      (ρ * (vaporCAv p cA2Nom cB2Nom - cA2Nom) / (p.V₂ * (reactorCA1 a0 a1 ρ - cA2Nom))) := by
    rw [reactorRHS_apply_four, hu0, hx3, hx4, reactorFB_def, reactorCB1_def]
    field_simp [hV₂, hd1, hd2]; ring
  rw [hfac, mul_eq_zero, or_iff_left (div_ne_zero
    (mul_ne_zero hρ (sub_ne_zero.mpr hcAv.symm)) (mul_ne_zero hV₂ hd1)), sub_eq_zero]
/-- `reactorCB1 p a0 a1` is affine in `ρ` with constant derivative `a₁ γ_B`. -/
theorem hasDerivAt_reactorCB1 (p : ReactorProcess) (a0 a1 ρ : ℝ) :
    HasDerivAt (reactorCB1 p a0 a1)
      (a1 * (cB2Nom - vaporCBv p cA2Nom cB2Nom) / (cA2Nom - vaporCAv p cA2Nom cB2Nom)) ρ := by
  let m := a1 * (cB2Nom - vaporCBv p cA2Nom cB2Nom) / (cA2Nom - vaporCAv p cA2Nom cB2Nom)
  let b := (a0 * cB2Nom - a0 * vaporCBv p cA2Nom cB2Nom + cA2Nom * vaporCBv p cA2Nom cB2Nom -
    vaporCAv p cA2Nom cB2Nom * cB2Nom) / (cA2Nom - vaporCAv p cA2Nom cB2Nom)
  rw [show reactorCB1 p a0 a1 = fun r ↦ m * r + b by
    ext r; dsimp [m, b]; rw [reactorCB1_def, reactorCA1_def]; ring]
  exact (((hasDerivAt_id' ρ).const_mul m).add_const b).congr_deriv (by ring)
/-- Flash heating `Q₂(ρ, T₁)` solving `ẋ₅ = T'_2 = 0` (`(S21)`, `supplement.tex:410`). -/
noncomputable def reactorQ2 (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  -p.ϱF * p.Cp * (ρ + reactorFB p a0 a1 ρ) * (T1 - T2Nom) + p.ΔHV * ρ
theorem reactorQ2_def (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : reactorQ2 p a0 a1 ρ T1 =
    -p.ϱF * p.Cp * (ρ + reactorFB p a0 a1 ρ) * (T1 - T2Nom) + p.ΔHV * ρ := by rfl
/-- Exact inversion of `ẋ₅ = 0` for `Q₂` (`(S21)`). -/
theorem reactorRHS_five_eq_zero_iff_Q2 {p : ReactorProcess} {a0 a1 ρ : ℝ} {x : Fin 6 → ℝ}
    {u : Fin 4 → ℝ} (hu0 : u 0 = reactorFB p a0 a1 ρ) (hx5 : x 5 = T2Nom)
    (hV₂ : p.V₂ ≠ 0) (hϱF : p.ϱF ≠ 0) (hCp : p.Cp ≠ 0) :
    reactorRHS p x u ρ 5 = 0 ↔ u 3 = reactorQ2 p a0 a1 ρ (x 2) := by
  rw [show reactorRHS p x u ρ 5 = (u 3 - reactorQ2 p a0 a1 ρ (x 2)) / (p.ϱF * p.Cp * p.V₂) by
    rw [reactorRHS_apply_five, hu0, hx5, reactorQ2_def]; field_simp [hϱF, hCp, hV₂]; ring,
    div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero hϱF hCp) hV₂), sub_eq_zero]
/-- Constant denominator `(c_{B0} - cB2Nom) - γ_B (c_{A0} - cA2Nom)` of `(S23)`. -/
noncomputable def reactorFpDenom (p : ReactorProcess) : ℝ :=
  (p.cB0 - cB2Nom) - reactorCB1Factor p * (p.cA0 - cA2Nom)
theorem caseStudySimProcess_fpDenom_ne_zero : reactorFpDenom caseStudySimProcess ≠ 0 := by
  norm_num [reactorFpDenom, reactorCB1Factor, vaporCAv_def, vaporCBv_def,
    flashDenom_def, caseStudySimProcess_def, cA2Nom_def, cB2Nom_def]
/-- Purge stream `F_p(ρ, T₁) = Ψ_{F_p}(ρ, T₁)` solving `ẋ₁ - γ_B ẋ₀ = 0` (`(S23)`). -/
noncomputable def reactorFp (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  (-(ρ * ((p.cB0 - reactorCB1 p a0 a1 ρ) - reactorCB1Factor p * (p.cA0 - reactorCA1 a0 a1 ρ)) +
      reactorFB p a0 a1 ρ * ((cB2Nom - reactorCB1 p a0 a1 ρ) -
        reactorCB1Factor p * (cA2Nom - reactorCA1 a0 a1 ρ)) +
      p.V₁ * ((1 + reactorCB1Factor p) * reactionRate₁ p (reactorCA1 a0 a1 ρ) T1 -
        reactionRate₂ p (reactorCB1 p a0 a1 ρ) T1))) / reactorFpDenom p
theorem reactorFp_def (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : reactorFp p a0 a1 ρ T1 =
    (-(ρ * ((p.cB0 - reactorCB1 p a0 a1 ρ) - reactorCB1Factor p * (p.cA0 - reactorCA1 a0 a1 ρ)) +
        reactorFB p a0 a1 ρ * ((cB2Nom - reactorCB1 p a0 a1 ρ) -
          reactorCB1Factor p * (cA2Nom - reactorCA1 a0 a1 ρ)) +
        p.V₁ * ((1 + reactorCB1Factor p) * reactionRate₁ p (reactorCA1 a0 a1 ρ) T1 -
          reactionRate₂ p (reactorCB1 p a0 a1 ρ) T1))) / reactorFpDenom p := by rfl
/-- Exact inversion of `ẋ₁ - γ_B ẋ₀ = 0` (`c_{B2}^{(2)} = 0` compatibility) for `F_p` (`(S23)`). -/
theorem reactor_cB1_compat_iff_Fp {p : ReactorProcess} {a0 a1 ρ : ℝ} {x : Fin 6 → ℝ}
    {u : Fin 4 → ℝ} (hx0 : x 0 = reactorCA1 a0 a1 ρ) (hx1 : x 1 = reactorCB1 p a0 a1 ρ)
    (hx3 : x 3 = cA2Nom) (hx4 : x 4 = cB2Nom) (hu0 : u 0 = reactorFB p a0 a1 ρ)
    (hV₁ : p.V₁ ≠ 0) (hFpDen : reactorFpDenom p ≠ 0) :
    reactorRHS p x u ρ 1 - reactorCB1Factor p * reactorRHS p x u ρ 0 = 0 ↔
      u 1 = reactorFp p a0 a1 ρ (x 2) := by
  have hfac : reactorRHS p x u ρ 1 - reactorCB1Factor p * reactorRHS p x u ρ 0 =
      (u 1 - reactorFp p a0 a1 ρ (x 2)) * (reactorFpDenom p / p.V₁) := by
    rw [reactorRHS_apply_one, reactorRHS_apply_zero, hx0, hx1, hx3, hx4, hu0, reactorFp_def]
    have hd : reactorFpDenom p = (p.cB0 - cB2Nom) - reactorCB1Factor p * (p.cA0 - cA2Nom) := rfl
    field_simp [hV₁, hFpDen]; rw [hd]; ring
  rw [hfac, mul_eq_zero, or_iff_left (div_ne_zero hFpDen hV₁), sub_eq_zero]
/-- Implicit temperature residual `Ψ(ρ, ρ', T₁)` (`(S22)`, `(S24)`, `supplement.tex:417, 435`). -/
noncomputable def reactorPsi (p : ReactorProcess) (a0 a1 ρ dρ T1 : ℝ) : ℝ :=
  (ρ + reactorFp p a0 a1 ρ T1) / p.V₁ * (p.cA0 - reactorCA1 a0 a1 ρ) +
    (reactorFB p a0 a1 ρ - reactorFp p a0 a1 ρ T1) / p.V₁ * (cA2Nom - reactorCA1 a0 a1 ρ) -
    reactionRate₁ p (reactorCA1 a0 a1 ρ) T1 - a1 * dρ
theorem reactorPsi_def (p : ReactorProcess) (a0 a1 ρ dρ T1 : ℝ) : reactorPsi p a0 a1 ρ dρ T1 =
    (ρ + reactorFp p a0 a1 ρ T1) / p.V₁ * (p.cA0 - reactorCA1 a0 a1 ρ) +
      (reactorFB p a0 a1 ρ - reactorFp p a0 a1 ρ T1) / p.V₁ * (cA2Nom - reactorCA1 a0 a1 ρ) -
      reactionRate₁ p (reactorCA1 a0 a1 ρ) T1 - a1 * dρ := by rfl
/-- Along the substituted state/input expressions, `Ψ(ρ, dρ, T₁) = 0 ↔ ẋ₀ = a₁ dρ` (`(S22)`). -/
theorem reactorPsi_eq_zero_iff_rhs_zero {p : ReactorProcess} {a0 a1 ρ dρ : ℝ} {x : Fin 6 → ℝ}
    {u : Fin 4 → ℝ} (hx0 : x 0 = reactorCA1 a0 a1 ρ) (hx3 : x 3 = cA2Nom)
    (hu0 : u 0 = reactorFB p a0 a1 ρ) (hu1 : u 1 = reactorFp p a0 a1 ρ (x 2)) :
    reactorPsi p a0 a1 ρ dρ (x 2) = 0 ↔ reactorRHS p x u ρ 0 = a1 * dρ := by
  rw [reactorPsi_def, reactorRHS_apply_zero, hx0, hx3, hu0, hu1, sub_eq_zero]
/-! ### Double-Arrhenius decomposition `(14)` and total differential `(S25)` for `Q₁` and `ν` -/
/-- Double-Arrhenius function `b₀ + b₁ exp(-E₁ / (R T)) + b₂ exp(-E₂ / (R T))` (Eq. `(14)`). -/
noncomputable def doubleArrhenius (b0 b1 b2 E1 E2 R T : ℝ) : ℝ :=
  b0 + b1 * Real.exp (-E1 / (R * T)) + b2 * Real.exp (-E2 / (R * T))
theorem doubleArrhenius_def (b0 b1 b2 E1 E2 R T : ℝ) : doubleArrhenius b0 b1 b2 E1 E2 R T =
    b0 + b1 * Real.exp (-E1 / (R * T)) + b2 * Real.exp (-E2 / (R * T)) := by rfl
/-- Constant term `b₀(ρ, ρ')` of `reactorPsi` in Equation `(14)`. -/
noncomputable def reactorPsiB0 (p : ReactorProcess) (a0 a1 ρ dρ : ℝ) : ℝ :=
  (ρ * (p.cA0 - reactorCA1 a0 a1 ρ) + reactorFB p a0 a1 ρ * (cA2Nom - reactorCA1 a0 a1 ρ) -
    (ρ * ((p.cB0 - reactorCB1 p a0 a1 ρ) - reactorCB1Factor p * (p.cA0 - reactorCA1 a0 a1 ρ)) +
      reactorFB p a0 a1 ρ * ((cB2Nom - reactorCB1 p a0 a1 ρ) -
        reactorCB1Factor p * (cA2Nom - reactorCA1 a0 a1 ρ))) /
      reactorFpDenom p * (p.cA0 - cA2Nom)) / p.V₁ - a1 * dρ
/-- First Arrhenius coefficient `b₁(ρ)` of `reactorPsi` in Equation `(14)`. -/
noncomputable def reactorPsiB1 (p : ReactorProcess) (a0 a1 ρ : ℝ) : ℝ :=
  (-((1 + reactorCB1Factor p) * (p.cA0 - cA2Nom) / reactorFpDenom p) - 1) *
    p.k₁ * reactorCA1 a0 a1 ρ
/-- Second Arrhenius coefficient `b₂(ρ)` of `reactorPsi` in Equation `(14)`. -/
noncomputable def reactorPsiB2 (p : ReactorProcess) (a0 a1 ρ : ℝ) : ℝ :=
  ((p.cA0 - cA2Nom) / reactorFpDenom p) * p.k₂ * reactorCB1 p a0 a1 ρ
/-- **Exact double-Arrhenius decomposition of `reactorPsi` (`ms.tex:605`, Equation `(14)`).** -/
theorem reactorPsi_eq_doubleArrhenius (p : ReactorProcess) (a0 a1 ρ dρ T1 : ℝ) (hV₁ : p.V₁ ≠ 0) :
    reactorPsi p a0 a1 ρ dρ T1 =
      doubleArrhenius (reactorPsiB0 p a0 a1 ρ dρ) (reactorPsiB1 p a0 a1 ρ)
        (reactorPsiB2 p a0 a1 ρ) p.E₁ p.E₂ p.R T1 := by
  rw [reactorPsi_def, doubleArrhenius_def, reactorPsiB0, reactorPsiB1,
    reactorPsiB2, reactorFp_def, reactionRate₁_def, reactionRate₂_def]
  field_simp [hV₁]; ring

private lemma reactorPsiB0_eq_affine {p : ReactorProcess} {a0 a1 ρ dρ : ℝ}
    (hFpDen : reactorFpDenom p ≠ 0) (hcAv : cA2Nom ≠ vaporCAv p cA2Nom cB2Nom)
    (hcA : reactorCA1 a0 a1 ρ ≠ cA2Nom) :
    reactorPsiB0 p a0 a1 ρ dρ = ρ * (cA2Nom - vaporCAv p cA2Nom cB2Nom) / p.V₁ - a1 * dρ := by
  have hd1 := sub_ne_zero.mpr hcA; have hd2 := sub_ne_zero.mpr hcAv
  have h1 : (cB2Nom - reactorCB1 p a0 a1 ρ) -
      reactorCB1Factor p * (cA2Nom - reactorCA1 a0 a1 ρ) = 0 := by
    rw [reactorCB1_def, reactorCB1Factor]; field_simp [hd2]; ring
  have h2 : (p.cB0 - reactorCB1 p a0 a1 ρ) -
      reactorCB1Factor p * (p.cA0 - reactorCA1 a0 a1 ρ) = reactorFpDenom p := by
    have hd : reactorFpDenom p = (p.cB0 - cB2Nom) - reactorCB1Factor p * (p.cA0 - cA2Nom) := rfl
    linarith [h1, hd]
  have h3 : reactorFB p a0 a1 ρ * (cA2Nom - reactorCA1 a0 a1 ρ) =
      ρ * (reactorCA1 a0 a1 ρ - vaporCAv p cA2Nom cB2Nom) := by
    rw [reactorFB_def]; field_simp [hd1]; ring
  rw [reactorPsiB0, h1, h2, h3, mul_zero, add_zero, mul_div_cancel_right₀ _ hFpDen]; ring

/-- Partial derivative `∂Ψ/∂T₁` of `reactorPsi` (`supplement.tex:440–447`). -/
noncomputable def reactorPsiDerivT1 (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  (reactorPsiB1 p a0 a1 ρ * p.E₁ * Real.exp (-p.E₁ / (p.R * T1)) +
    reactorPsiB2 p a0 a1 ρ * p.E₂ * Real.exp (-p.E₂ / (p.R * T1))) / (p.R * T1 ^ 2)
/-- Partial derivative `∂Ψ/∂ρ` of `reactorPsi` on `reactorCA1 a0 a1 ρ ≠ cA2Nom`. -/
noncomputable def reactorPsiDerivRho (p : ReactorProcess) (a1 T1 : ℝ) : ℝ :=
  (cA2Nom - vaporCAv p cA2Nom cB2Nom) / p.V₁ +
    (-((1 + reactorCB1Factor p) * (p.cA0 - cA2Nom) / reactorFpDenom p) - 1) *
      p.k₁ * a1 * Real.exp (-p.E₁ / (p.R * T1)) +
    ((p.cA0 - cA2Nom) / reactorFpDenom p) *
      p.k₂ * (a1 * reactorCB1Factor p) * Real.exp (-p.E₂ / (p.R * T1))
/-- Unheated reactor temperature drift in `(S9)` and `(S25)` (`supplement.tex:441–443`). -/
noncomputable def reactorThermalDrift (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  (ρ + reactorFp p a0 a1 ρ T1) / p.V₁ * (p.T₀ - T1) +
    (reactorFB p a0 a1 ρ - reactorFp p a0 a1 ρ T1) / p.V₁ * (T2Nom - T1) -
    p.ΔH₁ / p.Cp * reactionRate₁ p (reactorCA1 a0 a1 ρ) T1 -
    p.ΔH₂ / p.Cp * reactionRate₂ p (reactorCB1 p a0 a1 ρ) T1
/-- Term `Ψ₀(ρ, ρ', T₁)` in total differential Equation `(S25)` (`supplement.tex:445–449`). -/
noncomputable def reactorPsi0 (p : ReactorProcess) (a0 a1 ρ dρ T1 : ℝ) : ℝ :=
  reactorPsiDerivRho p a1 T1 * dρ +
    reactorPsiDerivT1 p a0 a1 ρ T1 * reactorThermalDrift p a0 a1 ρ T1
/-- Coefficient `Ψ_ν = ∂Ψ/∂ρ' = -a₁` of `ν` in Equation `(S25)` (`supplement.tex:447`). -/
def reactorPsiNu (a1 : ℝ) : ℝ := -a1
theorem hasDerivAt_reactorPsi_dρ (p : ReactorProcess) (a0 a1 ρ dρ T1 : ℝ) :
    HasDerivAt (fun w ↦ reactorPsi p a0 a1 ρ w T1) (reactorPsiNu a1) dρ := by
  rw [show (fun w ↦ reactorPsi p a0 a1 ρ w T1) =
    fun w ↦ reactorPsi p a0 a1 ρ 0 T1 - a1 * w by ext w; rw [reactorPsi_def, reactorPsi_def]; ring]
  exact (((hasDerivAt_id' dρ).const_mul a1).const_sub _).congr_deriv (by rw [reactorPsiNu]; ring)
/-- Coefficient `Ψ_{Q₁} = (∂Ψ/∂T₁) / (ϱ_F C_p V₁)` of `Q₁` in `(S25)` (`supplement.tex:447`). -/
noncomputable def reactorPsiQ1 (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  reactorPsiDerivT1 p a0 a1 ρ T1 / (p.ϱF * p.Cp * p.V₁)

/-- Reactor heating `Q₁(ρ, ρ', T₁, ν)` solving Equation `(S25)` (`supplement.tex:445, 451`). -/
noncomputable def reactorQ1 (p : ReactorProcess) (a0 a1 ρ dρ T1 ν : ℝ) : ℝ :=
  (-(reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν)) / reactorPsiQ1 p a0 a1 ρ T1
theorem reactorQ1_def (p : ReactorProcess) (a0 a1 ρ dρ T1 ν : ℝ) : reactorQ1 p a0 a1 ρ dρ T1 ν =
    (-(reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν)) / reactorPsiQ1 p a0 a1 ρ T1 := by rfl
/-- Inverse ramping map `ν(ρ, ρ', T₁, Q₁)` solving Equation `(S25)` (`supplement.tex:452`). -/
noncomputable def reactorNuFromQ1 (p : ReactorProcess) (a0 a1 ρ dρ T1 Q1 : ℝ) : ℝ :=
  (-(reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiQ1 p a0 a1 ρ T1 * Q1)) / reactorPsiNu a1
theorem reactorNuFromQ1_def (p : ReactorProcess) (a0 a1 ρ dρ T1 Q1 : ℝ) :
    reactorNuFromQ1 p a0 a1 ρ dρ T1 Q1 =
      (-(reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiQ1 p a0 a1 ρ T1 * Q1)) / reactorPsiNu a1 := by rfl
/-- Linear inversion of Equation `(S25)` for `Q₁` (`supplement.tex:451`). -/
theorem reactor_S26_eq_zero_iff_Q1 {p : ReactorProcess} {a0 a1 ρ dρ T1 ν Q1 : ℝ}
    (hPsiQ1 : reactorPsiQ1 p a0 a1 ρ T1 ≠ 0) :
    reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν +
        reactorPsiQ1 p a0 a1 ρ T1 * Q1 = 0 ↔ Q1 = reactorQ1 p a0 a1 ρ dρ T1 ν := by
  rw [show reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν + reactorPsiQ1 p a0 a1 ρ T1 * Q1 =
    (Q1 - reactorQ1 p a0 a1 ρ dρ T1 ν) * reactorPsiQ1 p a0 a1 ρ T1 by
      rw [reactorQ1_def]; field_simp [hPsiQ1]; ring,
    mul_eq_zero, or_iff_left hPsiQ1, sub_eq_zero]
/-- Linear inversion of Equation `(S25)` for `ν` (`supplement.tex:452`). -/
theorem reactor_S26_eq_zero_iff_nu {p : ReactorProcess} {a0 a1 ρ dρ T1 ν Q1 : ℝ} (ha1 : a1 ≠ 0) :
    reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν +
        reactorPsiQ1 p a0 a1 ρ T1 * Q1 = 0 ↔ ν = reactorNuFromQ1 p a0 a1 ρ dρ T1 Q1 := by
  have hNu : reactorPsiNu a1 ≠ 0 := neg_ne_zero.mpr ha1
  rw [show reactorPsi0 p a0 a1 ρ dρ T1 + reactorPsiNu a1 * ν + reactorPsiQ1 p a0 a1 ρ T1 * Q1 =
    (ν - reactorNuFromQ1 p a0 a1 ρ dρ T1 Q1) * reactorPsiNu a1 by
      rw [reactorNuFromQ1_def]; field_simp [hNu]; ring,
    mul_eq_zero, or_iff_left hNu, sub_eq_zero]
private lemma hasDerivAt_exp_neg_div {E R T : ℝ} {g : ℝ → ℝ} {dg : ℝ}
    (hg : HasDerivAt g dg T) (hR : R ≠ 0) (hT : g T ≠ 0) :
    HasDerivAt (fun τ ↦ Real.exp (-E / (R * g τ)))
      (Real.exp (-E / (R * g T)) * (E / (R * g T ^ 2)) * dg) T :=
  ((hasDerivAt_const T (-E)).fun_div (hg.const_mul R) (mul_ne_zero hR hT)).exp.congr_deriv
    (by field_simp [hR, hT]; ring)
/-- Derivative of `doubleArrhenius` with respect to temperature `T` for `R ≠ 0` and `T ≠ 0`. -/
theorem hasDerivAt_doubleArrhenius (b0 b1 b2 E1 E2 R T : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (doubleArrhenius b0 b1 b2 E1 E2 R)
      ((b1 * E1 * Real.exp (-E1 / (R * T)) + b2 * E2 * Real.exp (-E2 / (R * T))) /
        (R * T ^ 2)) T :=
  (((hasDerivAt_const T b0).fun_add
      ((hasDerivAt_exp_neg_div (E := E1) (hasDerivAt_id' T) hR hT).const_mul b1)).fun_add
    ((hasDerivAt_exp_neg_div (E := E2) (hasDerivAt_id' T) hR hT).const_mul b2)).congr_deriv
    (by field_simp [hR, hT]; ring)
/-- **Full 6-state ODE trajectory reconstruction along the operating strategy.** -/
theorem reactor_operatingStrategy_solves_ode (p : ReactorProcess) (a0 a1 : ℝ)
    {ρ ν T₁ : ℝ → ℝ} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) (hρ : ContDiff ℝ 2 ρ) (hν : ∀ t ∈ T, iteratedDeriv 2 ρ t = ν t)
    (hT₁ : ContDiff ℝ 1 T₁) (hV₁ : p.V₁ ≠ 0) (hϱF : p.ϱF ≠ 0) (hCp : p.Cp ≠ 0) (hR : p.R ≠ 0)
    (hFpDen : reactorFpDenom p ≠ 0) (hcAv : cA2Nom ≠ vaporCAv p cA2Nom cB2Nom)
    (hcA : ∀ t ∈ T, reactorCA1 a0 a1 (ρ t) ≠ cA2Nom) (hT₁_nz : ∀ t ∈ T, T₁ t ≠ 0)
    (hPsi : ∀ t ∈ T, reactorPsi p a0 a1 (ρ t) (deriv ρ t) (T₁ t) = 0)
    (hdPsi : ∀ t ∈ T, reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) ≠ 0) :
    let x : ℝ → Fin 6 → ℝ := fun t ↦
      ![reactorCA1 a0 a1 (ρ t), reactorCB1 p a0 a1 (ρ t), T₁ t, cA2Nom, cB2Nom, T2Nom]
    let u : ℝ → Fin 4 → ℝ := fun t ↦
      ![reactorFB p a0 a1 (ρ t), reactorFp p a0 a1 (ρ t) (T₁ t),
        reactorQ1 p a0 a1 (ρ t) (deriv ρ t) (T₁ t) (ν t), reactorQ2 p a0 a1 (ρ t) (T₁ t)]
    Dynamics.IsControlledODESolOn (reactorRHS p) x u ρ T := by
  intro x u; rw [Dynamics.isControlledODESolOn_iff]; intro t ht
  have hdρ := (hρ.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
  have hddρ : HasDerivAt (deriv ρ) (ν t) t := by
    have hdiff1 : Differentiable ℝ (deriv ρ) := by
      simpa [iteratedDeriv_one] using hρ.differentiable_iteratedDeriv 1 (by norm_num)
    exact (by rw [← iteratedDeriv_one (f := ρ), ← iteratedDeriv_succ, hν t ht] :
      deriv (deriv ρ) t = ν t) ▸ hdiff1.differentiableAt.hasDerivAt
  have hdT₁ := (hT₁.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
  have hd_cA1 := (hasDerivAt_reactorCA1 a0 a1 (ρ t)).comp t hdρ
  have hd_cB1 : HasDerivAt (fun τ ↦ reactorCB1 p a0 a1 (ρ τ))
      (reactorCB1Factor p * (a1 * deriv ρ t)) t :=
    ((hasDerivAt_reactorCB1 p a0 a1 (ρ t)).comp t hdρ).congr_deriv (by rw [reactorCB1Factor]; ring)
  have hrhs0 : reactorRHS p (x t) (u t) (ρ t) 0 = a1 * deriv ρ t :=
    (reactorPsi_eq_zero_iff_rhs_zero rfl rfl rfl rfl).mp (hPsi t ht)
  have hd3 : reactorCA1 a0 a1 (ρ t) - cA2Nom ≠ 0 := sub_ne_zero.mpr (hcA t ht)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hrhs0 ▸ hd_cA1
  · have hcompat := (reactor_cB1_compat_iff_Fp (a0 := a0) (a1 := a1) (ρ := ρ t)
      (x := x t) (u := u t) rfl rfl rfl rfl rfl hV₁ hFpDen).mpr rfl
    exact (by rw [sub_eq_zero.mp hcompat, hrhs0] :
      reactorRHS p (x t) (u t) (ρ t) 1 = reactorCB1Factor p * (a1 * deriv ρ t)) ▸ hd_cB1
  · let g : ℝ → ℝ := fun τ ↦
      (ρ τ * (cA2Nom - vaporCAv p cA2Nom cB2Nom) / p.V₁ - a1 * deriv ρ τ) +
        reactorPsiB1 p a0 a1 (ρ τ) * Real.exp (-p.E₁ / (p.R * T₁ τ)) +
        reactorPsiB2 p a0 a1 (ρ τ) * Real.exp (-p.E₂ / (p.R * T₁ τ))
    have hopen : IsOpen {τ : ℝ | reactorCA1 a0 a1 (ρ τ) ≠ cA2Nom} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul hρ.continuous))
    have hev : (fun τ ↦ reactorPsi p a0 a1 (ρ τ) (deriv ρ τ) (T₁ τ)) =ᶠ[𝓝 t] g := by
      filter_upwards [hopen.mem_nhds (hcA t ht)] with τ hτ
      rw [reactorPsi_eq_doubleArrhenius p a0 a1 (ρ τ) (deriv ρ τ) (T₁ τ) hV₁,
        doubleArrhenius_def, reactorPsiB0_eq_affine hFpDen hcAv hτ]
    have hd_b0 := (((hdρ.mul_const (cA2Nom - vaporCAv p cA2Nom cB2Nom)).div_const p.V₁).sub
      (hddρ.const_mul a1)).congr_deriv
      (show (deriv ρ t * (cA2Nom - vaporCAv p cA2Nom cB2Nom)) / p.V₁ - a1 * ν t =
        (cA2Nom - vaporCAv p cA2Nom cB2Nom) / p.V₁ * deriv ρ t - a1 * ν t by ring)
    have hd_b1 : HasDerivAt (fun τ ↦ reactorPsiB1 p a0 a1 (ρ τ))
        ((-((1 + reactorCB1Factor p) * (p.cA0 - cA2Nom) / reactorFpDenom p) - 1) *
          p.k₁ * (a1 * deriv ρ t)) t := by
      rw [show (fun τ ↦ reactorPsiB1 p a0 a1 (ρ τ)) = fun τ ↦
        ((-((1 + reactorCB1Factor p) * (p.cA0 - cA2Nom) / reactorFpDenom p) - 1) * p.k₁) *
          reactorCA1 a0 a1 (ρ τ) by ext τ; rw [reactorPsiB1]]
      exact hd_cA1.const_mul _
    have hd_b2 := hd_cB1.const_mul (((p.cA0 - cA2Nom) / reactorFpDenom p) * p.k₂)
    have hdg : HasDerivAt g
        (reactorPsiDerivRho p a1 (T₁ t) * deriv ρ t + reactorPsiNu a1 * ν t +
          reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) * deriv T₁ t) t := by
      refine ((hd_b0.add (hd_b1.mul (hasDerivAt_exp_neg_div hdT₁ hR (hT₁_nz t ht)))).add
        (hd_b2.mul (hasDerivAt_exp_neg_div hdT₁ hR (hT₁_nz t ht)))).congr_deriv ?_
      rw [reactorPsiDerivRho, reactorPsiNu, reactorPsiDerivT1, reactorPsiB1, reactorPsiB2]
      field_simp [hR, hT₁_nz t ht]; ring
    have hw0 := (hasDerivWithinAt_const t T (0 : ℝ)).congr (fun τ hτ ↦ hPsi τ hτ) (hPsi t ht)
    have htot : reactorPsiDerivRho p a1 (T₁ t) * deriv ρ t + reactorPsiNu a1 * ν t +
        reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) * deriv T₁ t = 0 := by
      simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        ((hT t ht).eq (hdg.congr_of_eventuallyEq hev).hasDerivWithinAt hw0)
    have hS26 : reactorPsi0 p a0 a1 (ρ t) (deriv ρ t) (T₁ t) + reactorPsiNu a1 * ν t +
        reactorPsiQ1 p a0 a1 (ρ t) (T₁ t) * (u t 2) = 0 :=
      (reactor_S26_eq_zero_iff_Q1
        (div_ne_zero (hdPsi t ht) (mul_ne_zero (mul_ne_zero hϱF hCp) hV₁))).mpr rfl
    have hrhs2 : reactorRHS p (x t) (u t) (ρ t) 2 =
        reactorThermalDrift p a0 a1 (ρ t) (T₁ t) + u t 2 / (p.ϱF * p.Cp * p.V₁) := by
      simp [x, u, reactorRHS_apply_two, reactorThermalDrift]
    have hdiff_eq : reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) *
        (deriv T₁ t - reactorRHS p (x t) (u t) (ρ t) 2) = 0 := by
      rw [hrhs2]; rw [reactorPsi0, reactorPsiQ1] at hS26
      linarith [htot, show reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) / (p.ϱF * p.Cp * p.V₁) * u t 2 =
        reactorPsiDerivT1 p a0 a1 (ρ t) (T₁ t) * (u t 2 / (p.ϱF * p.Cp * p.V₁)) by ring]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_left (hdPsi t ht))) ▸ hdT₁
  · refine (show reactorRHS p (x t) (u t) (ρ t) 3 = 0 from ?_) ▸ hasDerivAt_const t cA2Nom
    simp only [x, u, Matrix.cons_val, reactorRHS_apply_three, reactorFB_def]
    by_cases hV₂ : p.V₂ = 0 <;> [simp [hV₂]; (field_simp [hd3, hV₂]; ring)]
  · refine (show reactorRHS p (x t) (u t) (ρ t) 4 = 0 from ?_) ▸ hasDerivAt_const t cB2Nom
    simp only [x, u, Matrix.cons_val, reactorRHS_apply_four, reactorFB_def, reactorCB1_def]
    by_cases hV₂ : p.V₂ = 0 <;> [simp [hV₂]; (field_simp [hd3, sub_ne_zero.mpr hcAv, hV₂]; ring)]
  · refine (show reactorRHS p (x t) (u t) (ρ t) 5 = 0 from ?_) ▸ hasDerivAt_const t T2Nom
    simp only [x, u, Matrix.cons_val, reactorRHS_apply_five, reactorQ2_def]
    by_cases hV₂ : p.V₂ = 0 <;> [simp [hV₂]; (field_simp [hϱF, hCp, hV₂]; ring)]

/-! ### Table 1 structural dependencies (`ms.tex` Table 1, `ll. 617–639`) -/

/-- Reconstructed 6-state vector `x(ρ, ρ', ν)` given an implicit temperature map `T1Map(ρ, ρ')`. -/
noncomputable def reactorStateBacktrans (p : ReactorProcess) (a0 a1 : ℝ)
    (T1Map : ℝ → ℝ → ℝ) (ρ dρ _ν : ℝ) : Fin 6 → ℝ :=
  ![reactorCA1 a0 a1 ρ, reactorCB1 p a0 a1 ρ, T1Map ρ dρ, cA2Nom, cB2Nom, T2Nom]
/-- Reconstructed 4-input vector `u(ρ, ρ', ν)` given an implicit temperature map `T1Map(ρ, ρ')`. -/
noncomputable def reactorInputBacktrans (p : ReactorProcess) (a0 a1 : ℝ)
    (T1Map : ℝ → ℝ → ℝ) (ρ dρ ν : ℝ) : Fin 4 → ℝ :=
  ![reactorFB p a0 a1 ρ, reactorFp p a0 a1 ρ (T1Map ρ dρ),
    reactorQ1 p a0 a1 ρ dρ (T1Map ρ dρ) ν, reactorQ2 p a0 a1 ρ (T1Map ρ dρ)]

/-- **Table 1 structural dependencies (`ms.tex` Table 1)**: flash states `(c_{A2}, c_{B2}, T₂)` are
constant; `(c_{A1}, c_{B1}, F_B)` depend only on `ρ`; every state and `(F_p, Q₂)` are independent
of `ν`; and `Q₁` depends affine-linearly on `ν`. -/
theorem reactor_table1_structural_dependencies (p : ReactorProcess) (a0 a1 : ℝ)
    (T1Map : ℝ → ℝ → ℝ) :
    (∀ ρ dρ ν, reactorStateBacktrans p a0 a1 T1Map ρ dρ ν 3 = cA2Nom ∧
      reactorStateBacktrans p a0 a1 T1Map ρ dρ ν 4 = cB2Nom ∧
      reactorStateBacktrans p a0 a1 T1Map ρ dρ ν 5 = T2Nom) ∧
    (∀ ρ dρ₁ dρ₂ ν₁ ν₂,
      reactorStateBacktrans p a0 a1 T1Map ρ dρ₁ ν₁ 0 =
        reactorStateBacktrans p a0 a1 T1Map ρ dρ₂ ν₂ 0 ∧
      reactorStateBacktrans p a0 a1 T1Map ρ dρ₁ ν₁ 1 =
        reactorStateBacktrans p a0 a1 T1Map ρ dρ₂ ν₂ 1 ∧
      reactorInputBacktrans p a0 a1 T1Map ρ dρ₁ ν₁ 0 =
        reactorInputBacktrans p a0 a1 T1Map ρ dρ₂ ν₂ 0) ∧
    (∀ ρ dρ ν₁ ν₂,
      reactorStateBacktrans p a0 a1 T1Map ρ dρ ν₁ = reactorStateBacktrans p a0 a1 T1Map ρ dρ ν₂ ∧
      reactorInputBacktrans p a0 a1 T1Map ρ dρ ν₁ 1 =
        reactorInputBacktrans p a0 a1 T1Map ρ dρ ν₂ 1 ∧
      reactorInputBacktrans p a0 a1 T1Map ρ dρ ν₁ 3 =
        reactorInputBacktrans p a0 a1 T1Map ρ dρ ν₂ 3) ∧
    (∀ ρ dρ ν, reactorInputBacktrans p a0 a1 T1Map ρ dρ ν 2 =
      (-reactorPsi0 p a0 a1 ρ dρ (T1Map ρ dρ) / reactorPsiQ1 p a0 a1 ρ (T1Map ρ dρ)) +
        (a1 / reactorPsiQ1 p a0 a1 ρ (T1Map ρ dρ)) * ν) :=
  ⟨fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩,
    fun _ _ _ ↦ by
      simp only [reactorInputBacktrans, Matrix.cons_val, reactorQ1_def, reactorPsiNu]; ring⟩

/-! ### Equation `(14)` uniqueness, opposite-sign counterexample, and `[410, 460]` repair -/
private lemma strictMonoOn_exp_neg_div {E R : ℝ} (hE : 0 < E) (hR : 0 < R) :
    StrictMonoOn (fun T ↦ Real.exp (-E / (R * T))) (Set.Ioi 0) := fun _ hT₁ _ _ hlt ↦ by
  rw [Set.mem_Ioi] at hT₁; rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hE (mul_pos hR hT₁) (mul_lt_mul_of_pos_left hlt hR)
/-- **Same-sign global uniqueness on `(0, ∞)` (`ms.tex:608`)**: when `E₁, E₂, R > 0` and `(b₁, b₂)`
share the same sign with `b₁ + b₂ ≠ 0`, `doubleArrhenius = 0` has at most one root `T > 0`. -/
theorem doubleArrhenius_unique_of_same_sign {b0 b1 b2 E1 E2 R : ℝ}
    (hE1 : 0 < E1) (hE2 : 0 < E2) (hR : 0 < R)
    (hsign : (0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 < b1 + b2) ∨ (b1 ≤ 0 ∧ b2 ≤ 0 ∧ b1 + b2 < 0))
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hr₁ : doubleArrhenius b0 b1 b2 E1 E2 R T₁ = 0)
    (hr₂ : doubleArrhenius b0 b1 b2 E1 E2 R T₂ = 0) : T₁ = T₂ := by
  have hm1 := strictMonoOn_exp_neg_div hE1 hR; have hm2 := strictMonoOn_exp_neg_div hE2 hR
  rcases hsign with ⟨hb1, hb2, hsum⟩ | ⟨hb1, hb2, hsum⟩
  · refine (show StrictMonoOn (doubleArrhenius b0 b1 b2 E1 E2 R) (Set.Ioi 0) from fun x hx y hy h ↦
      ?_).injOn hT₁ hT₂ (hr₁.trans hr₂.symm)
    have he1 := hm1 hx hy h; have he2 := hm2 hx hy h; rw [doubleArrhenius_def, doubleArrhenius_def]
    rcases eq_or_lt_of_le hb1 with rfl | hb1_pos
    · nlinarith [mul_lt_mul_of_pos_left he2 (show 0 < b2 by linarith)]
    · nlinarith [mul_lt_mul_of_pos_left he1 hb1_pos, mul_le_mul_of_nonneg_left he2.le hb2]
  · refine (show StrictAntiOn (doubleArrhenius b0 b1 b2 E1 E2 R) (Set.Ioi 0) from fun x hx y hy h ↦
      ?_).injOn hT₁ hT₂ (hr₁.trans hr₂.symm)
    have he1 := hm1 hx hy h; have he2 := hm2 hx hy h; rw [doubleArrhenius_def, doubleArrhenius_def]
    rcases eq_or_lt_of_le hb1 with rfl | hb1_neg
    · nlinarith [mul_lt_mul_of_neg_left he2 (show b2 < 0 by linarith)]
    · nlinarith [mul_lt_mul_of_neg_left he1 hb1_neg, mul_le_mul_of_nonpos_left he2.le hb2]
/-- **Opposite-sign two-root counterexample for `caseStudySimProcess` on `[410, 460]`
(`ms.tex:605–608`, `README.md#formalization-notes` Item 1).** -/
theorem doubleArrhenius_two_roots_counterexample :
    ∃ b₀ b₁ b₂ : ℝ, b₁ * b₂ < 0 ∧
      (420 : ℝ) ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max ∧
      (450 : ℝ) ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max ∧ (420 : ℝ) ≠ 450 ∧
      doubleArrhenius b₀ b₁ b₂
        caseStudySimProcess.E₁ caseStudySimProcess.E₂ caseStudySimProcess.R 420 = 0 ∧
      doubleArrhenius b₀ b₁ b₂
        caseStudySimProcess.E₁ caseStudySimProcess.E₂ caseStudySimProcess.R 450 = 0 := by
  let u₁ := Real.exp (-1e4 / (8.314 * 420)); let u₂ := Real.exp (-1e4 / (8.314 * 450))
  have hroot (T : ℝ) : doubleArrhenius (-u₁ ^ 5 * u₂ ^ 5 * (u₂ - u₁)) (u₂ ^ 6 - u₁ ^ 6)
      (-(u₂ ^ 5 - u₁ ^ 5)) caseStudySimProcess.E₁ caseStudySimProcess.E₂ caseStudySimProcess.R T =
      -u₁ ^ 5 * u₂ ^ 5 * (u₂ - u₁) + (u₂ ^ 6 - u₁ ^ 6) * Real.exp (-1e4 / (8.314 * T)) ^ 5 -
        (u₂ ^ 5 - u₁ ^ 5) * Real.exp (-1e4 / (8.314 * T)) ^ 6 := by
    rw [doubleArrhenius_def, caseStudySimProcess_def]; dsimp
    rw [show (-5e4 : ℝ) / (8.314 * T) = (5 : ℕ) * (-1e4 / (8.314 * T)) by ring,
      show (-6e4 : ℝ) / (8.314 * T) = (6 : ℕ) * (-1e4 / (8.314 * T)) by ring,
      Real.exp_nat_mul, Real.exp_nat_mul]; ring
  refine ⟨-u₁ ^ 5 * u₂ ^ 5 * (u₂ - u₁), u₂ ^ 6 - u₁ ^ 6, -(u₂ ^ 5 - u₁ ^ 5), ?_,
    by norm_num [tableS4Bounds_def], by norm_num [tableS4Bounds_def], by norm_num,
    by rw [hroot]; dsimp [u₁, u₂]; ring, by rw [hroot]; dsimp [u₁, u₂]; ring⟩
  have hu_lt : u₁ < u₂ := Real.exp_lt_exp.mpr (by norm_num)
  exact mul_neg_of_pos_of_neg
    (sub_pos.mpr (pow_lt_pow_left₀ hu_lt (Real.exp_pos _).le (by norm_num)))
    (neg_neg_of_pos (sub_pos.mpr (pow_lt_pow_left₀ hu_lt (Real.exp_pos _).le (by norm_num))))
/-- **Sharp positive-derivative uniqueness repair on `[TMin, TMax] ⊆ (0, ∞)`.** -/
theorem doubleArrhenius_unique_on_Icc_of_deriv_pos {b0 b1 b2 E1 E2 R TMin TMax : ℝ}
    (hR : 0 < R) (hTMin : 0 < TMin)
    (hdom : ∀ T ∈ Set.Icc TMin TMax,
      0 < b1 * E1 * Real.exp (-E1 / (R * T)) + b2 * E2 * Real.exp (-E2 / (R * T)))
    {T₁ T₂ : ℝ} (hT₁ : T₁ ∈ Set.Icc TMin TMax) (hT₂ : T₂ ∈ Set.Icc TMin TMax)
    (hr₁ : doubleArrhenius b0 b1 b2 E1 E2 R T₁ = 0)
    (hr₂ : doubleArrhenius b0 b1 b2 E1 E2 R T₂ = 0) : T₁ = T₂ := by
  have hdiff : ∀ T ∈ Set.Icc TMin TMax, HasDerivAt (doubleArrhenius b0 b1 b2 E1 E2 R)
      ((b1 * E1 * Real.exp (-E1 / (R * T)) + b2 * E2 * Real.exp (-E2 / (R * T))) /
        (R * T ^ 2)) T := fun T hT ↦
    hasDerivAt_doubleArrhenius b0 b1 b2 E1 E2 R T hR.ne' (lt_of_lt_of_le hTMin hT.1).ne'
  refine (strictMonoOn_of_deriv_pos (convex_Icc TMin TMax)
    (fun T hT ↦ (hdiff T hT).continuousAt.continuousWithinAt) fun T hT ↦ ?_).injOn
      hT₁ hT₂ (hr₁.trans hr₂.symm)
  have hmem := interior_subset hT; rw [(hdiff T hmem).deriv]
  exact div_pos (hdom T hmem) (mul_pos hR (sq_pos_of_pos (lt_of_lt_of_le hTMin hmem.1)))

/-- **Sharp negative-derivative uniqueness repair on `[TMin, TMax] ⊆ (0, ∞)`.** -/
theorem doubleArrhenius_unique_on_Icc_of_deriv_neg {b0 b1 b2 E1 E2 R TMin TMax : ℝ}
    (hR : 0 < R) (hTMin : 0 < TMin)
    (hdom : ∀ T ∈ Set.Icc TMin TMax,
      b1 * E1 * Real.exp (-E1 / (R * T)) + b2 * E2 * Real.exp (-E2 / (R * T)) < 0)
    {T₁ T₂ : ℝ} (hT₁ : T₁ ∈ Set.Icc TMin TMax) (hT₂ : T₂ ∈ Set.Icc TMin TMax)
    (hr₁ : doubleArrhenius b0 b1 b2 E1 E2 R T₁ = 0)
    (hr₂ : doubleArrhenius b0 b1 b2 E1 E2 R T₂ = 0) : T₁ = T₂ := by
  refine doubleArrhenius_unique_on_Icc_of_deriv_pos (b0 := -b0) (b1 := -b1) (b2 := -b2)
    (E1 := E1) (E2 := E2) hR hTMin (fun T hT ↦ by linarith [hdom T hT]) hT₁ hT₂ ?_ ?_ <;>
    (rw [doubleArrhenius_def] at hr₁ hr₂ ⊢; linarith)

/-- **Verification on `caseStudySimProcess` across Table S4 (`T₁ ∈ [410, 460]`)**: for any linear
strategy `(a0, a1)` and rate `ρ` with `reactorCA1 a0 a1 ρ ∈ [0.40, 0.44]`, `(b₁, b₂)` have opposite
signs (`b₁ < 0 < b₂`) yet satisfy strict derivative dominance (`< 0`) across `[410, 460]`. -/
theorem caseStudy_reactorPsi_deriv_neg_on_tableS4 {a0 a1 ρ : ℝ}
    (hcA1 : reactorCA1 a0 a1 ρ ∈ Set.Icc 0.40 0.44) :
    reactorPsiB1 caseStudySimProcess a0 a1 ρ < 0 ∧
      0 < reactorPsiB2 caseStudySimProcess a0 a1 ρ ∧
      ∀ T ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max,
        reactorPsiB1 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₁ *
            Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * T)) +
          reactorPsiB2 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₂ *
            Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T)) < 0 ∧
        reactorPsiDerivT1 caseStudySimProcess a0 a1 ρ T < 0 := by
  have hb1 : reactorPsiB1 caseStudySimProcess a0 a1 ρ < 0 ∧
      reactorPsiB1 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₁ < -1.7e9 := by
    simp only [reactorPsiB1, reactorFpDenom, reactorCB1Factor, vaporCAv_def,
      vaporCBv_def, flashDenom_def, caseStudySimProcess_def, cA2Nom_def, cB2Nom_def]
    ring_nf; exact ⟨by linarith [hcA1.1, hcA1.2], by linarith [hcA1.1, hcA1.2]⟩
  have hb2 : 0 < reactorPsiB2 caseStudySimProcess a0 a1 ρ ∧
      reactorPsiB2 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₂ < 1.95e10 := by
    simp only [reactorPsiB2, reactorFpDenom, reactorCB1_def, reactorCB1Factor, vaporCAv_def,
      vaporCBv_def, flashDenom_def, caseStudySimProcess_def, cA2Nom_def, cB2Nom_def]
    ring_nf; exact ⟨by linarith [hcA1.1, hcA1.2], by linarith [hcA1.1, hcA1.2]⟩
  have hER : caseStudySimProcess.E₁ = 5e4 ∧ caseStudySimProcess.E₂ = 6e4 ∧
      caseStudySimProcess.R = 8.314 := by simp [caseStudySimProcess_def]
  refine ⟨hb1.1, hb2.1, fun T hT ↦ ?_⟩; rw [tableS4Bounds_def] at hT; dsimp at hT
  have hexp_split : Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * T)) =
      Real.exp (1e4 / (8.314 * T)) *
        Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T)) := by
    rw [← Real.exp_add, hER.1, hER.2.1, hER.2.2]; congr 1
    field_simp [show (8.314 : ℝ) * T ≠ 0 by linarith [hT.1]]; ring
  have hexp_ratio : 11.82 < Real.exp (1e4 / (8.314 * T)) := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he26 : (11.82 : ℝ) < Real.exp 2.6 := by
      rw [show (2.6 : ℝ) = 1 + 1 + 0.6 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.6 : ℝ), Real.add_one_le_exp (0.6 : ℝ)]
    exact lt_of_lt_of_le he26
      (Real.exp_le_exp.mpr ((le_div_iff₀ (by linarith [hT.1])).mpr (by linarith [hT.2])))
  have hdom : reactorPsiB1 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₁ *
      Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * T)) +
      reactorPsiB2 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₂ *
      Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T)) < 0 := by
    rw [hexp_split]
    have hcoef : reactorPsiB1 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₁ *
        Real.exp (1e4 / (8.314 * T)) +
        reactorPsiB2 caseStudySimProcess a0 a1 ρ * caseStudySimProcess.E₂ < 0 := by
      nlinarith [hb1.2, hb2.2, hexp_ratio, Real.exp_pos (1e4 / (8.314 * T))]
    linarith [mul_neg_of_neg_of_pos hcoef
      (Real.exp_pos (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T)))]
  have hT_pos : 0 < T := by linarith [hT.1]
  exact ⟨hdom, by
    rw [reactorPsiDerivT1]; exact div_neg_of_neg_of_pos hdom (by rw [hER.2.2]; positivity)⟩

/-- Uniqueness of `T₁ ∈ [410, 460]` solving `reactorPsi = 0` for `caseStudySimProcess` whenever
`reactorCA1 a0 a1 ρ ∈ [0.40, 0.44]` (including non-constant linear strategies with `a1 ≠ 0`). -/
theorem caseStudy_reactorPsi_unique_on_tableS4 {a0 a1 ρ dρ T₁ T₂ : ℝ}
    (hcA1 : reactorCA1 a0 a1 ρ ∈ Set.Icc 0.40 0.44)
    (hT₁ : T₁ ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max)
    (hT₂ : T₂ ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max)
    (hr₁ : reactorPsi caseStudySimProcess a0 a1 ρ dρ T₁ = 0)
    (hr₂ : reactorPsi caseStudySimProcess a0 a1 ρ dρ T₂ = 0) : T₁ = T₂ := by
  have hV₁ : caseStudySimProcess.V₁ ≠ 0 := by norm_num [caseStudySimProcess_def]
  rw [reactorPsi_eq_doubleArrhenius _ _ _ _ _ _ hV₁] at hr₁ hr₂
  exact doubleArrhenius_unique_on_Icc_of_deriv_neg
    (by norm_num [caseStudySimProcess_def]) (by norm_num [tableS4Bounds_def])
    (fun T hT ↦ ((caseStudy_reactorPsi_deriv_neg_on_tableS4 hcA1).2.2 T hT).1) hT₁ hT₂ hr₁ hr₂

/-- **Non-constant intended-domain instantiation of `reactor_operatingStrategy_solves_ode`** on
`caseStudySimProcess` with `a0 = 0.36, a1 = 0.01 ≠ 0`: there exist `δ > 0` and smooth non-constant
`ρ` (`ρ 0 = 6`, `reactorCA1 0.36 0.01 (ρ t) ∈ [0.40, 0.44]`) reconstructing an exact 6-state ODE
trajectory on `Set.Icc 0 δ`. -/
theorem caseStudy_operatingStrategy_nonconstant_solves_ode :
    ∃ (δ : ℝ) (ρ ν T₁ : ℝ → ℝ), 0 < δ ∧ (0.01 : ℝ) ≠ 0 ∧ (∃ t ∈ Set.Icc 0 δ, ρ t ≠ ρ 0) ∧
      (∀ t ∈ Set.Icc 0 δ, reactorCA1 0.36 0.01 (ρ t) ∈ Set.Icc 0.40 0.44 ∧
        T₁ t ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max) ∧
      Dynamics.IsControlledODESolOn (reactorRHS caseStudySimProcess)
        (fun t ↦ ![reactorCA1 0.36 0.01 (ρ t), reactorCB1 caseStudySimProcess 0.36 0.01 (ρ t),
          T₁ t, cA2Nom, cB2Nom, T2Nom])
        (fun t ↦ ![reactorFB caseStudySimProcess 0.36 0.01 (ρ t),
          reactorFp caseStudySimProcess 0.36 0.01 (ρ t) (T₁ t),
          reactorQ1 caseStudySimProcess 0.36 0.01 (ρ t) (deriv ρ t) (T₁ t) (ν t),
          reactorQ2 caseStudySimProcess 0.36 0.01 (ρ t) (T₁ t)]) ρ (Set.Icc 0 δ) := by
  let p := caseStudySimProcess
  have hc6 : reactorCA1 0.36 0.01 6 ∈ Set.Icc 0.40 0.44 := by norm_num [reactorCA1_def]
  have h410 : (410 : ℝ) ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max := by
    norm_num [tableS4Bounds_def]
  have h450 : (450 : ℝ) ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max := by
    norm_num [tableS4Bounds_def]
  obtain ⟨T₀, hT₀, hPsi6⟩ : ∃ T₀ ∈ Set.Icc tableS4Bounds.T1Min tableS4Bounds.T1Max,
      reactorPsi p 0.36 0.01 6 0 T₀ ≠ 0 := by
    by_contra! hall; exact (by norm_num : (410 : ℝ) ≠ 450)
      (caseStudy_reactorPsi_unique_on_tableS4 hc6 h410 h450 (hall 410 h410) (hall 450 h450))
  have hV₁ : p.V₁ ≠ 0 := by norm_num [p, caseStudySimProcess_def]
  have hFpDen : reactorFpDenom p ≠ 0 := caseStudySimProcess_fpDenom_ne_zero
  have hcAv : cA2Nom ≠ vaporCAv p cA2Nom cB2Nom := by
    norm_num [p, vaporCAv_def, flashDenom_def, caseStudySimProcess_def, cA2Nom_def, cB2Nom_def]
  let lam : ℝ := reactorPsiDerivRho p 0.01 T₀ / 0.01
  let v₀ : ℝ := reactorPsi p 0.36 0.01 6 0 T₀ / 0.01
  have hv₀ : v₀ ≠ 0 := div_ne_zero hPsi6 (by norm_num)
  let ρ : ℝ → ℝ := if lam = 0 then fun t ↦ 6 + v₀ * t
    else fun t ↦ 6 + (v₀ / lam) * (Real.exp (lam * t) - 1)
  have hρ_cd : ContDiff ℝ 2 ρ := by
    dsimp only [ρ]; split_ifs
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · exact contDiff_const.add (contDiff_const.mul
        (((contDiff_const.mul contDiff_id).exp).sub contDiff_const))
  have hρ0 : ρ 0 = 6 := by dsimp only [ρ]; split_ifs <;> simp
  have hdρ : ∀ t, HasDerivAt ρ (v₀ + lam * (ρ t - 6)) t := fun t ↦ by
    dsimp only [ρ]; split_ifs with hlam
    · exact ((hasDerivAt_const t (6 : ℝ)).add
        ((hasDerivAt_id' t).const_mul v₀)).congr_deriv (by simp [hlam])
    · refine ((hasDerivAt_const t (6 : ℝ)).add
        ((((hasDerivAt_id' t).const_mul lam).exp.sub (hasDerivAt_const t (1 : ℝ))).const_mul
          (v₀ / lam))).congr_deriv ?_
      field_simp [hlam]; ring
  have hopen : IsOpen {t : ℝ | reactorCA1 0.36 0.01 (ρ t) ∈ Set.Ioo 0.40 0.44} :=
    isOpen_Ioo.preimage (continuous_const.add (continuous_const.mul hρ_cd.continuous))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp [hρ0, reactorCA1_def]; norm_num)
  have hIcc : ∀ t ∈ Set.Icc 0 (δ / 2), reactorCA1 0.36 0.01 (ρ t) ∈ Set.Icc 0.40 0.44 :=
    fun t ⟨ht0, ht1⟩ ↦ Ioo_subset_Icc_self (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith))
  have hPsi_aff : ∀ r dr : ℝ, reactorCA1 0.36 0.01 r ≠ cA2Nom →
      reactorPsi p 0.36 0.01 r dr T₀ = 0.01 * (v₀ + lam * (r - 6) - dr) := fun r dr hne ↦ by
    have h6 : reactorCA1 0.36 0.01 6 ≠ cA2Nom := by norm_num [reactorCA1_def, cA2Nom_def]
    rw [reactorPsi_eq_doubleArrhenius p 0.36 0.01 r dr T₀ hV₁, doubleArrhenius_def,
      reactorPsiB0_eq_affine hFpDen hcAv hne]
    dsimp only [v₀, lam]
    rw [reactorPsi_eq_doubleArrhenius p 0.36 0.01 6 0 T₀ hV₁, doubleArrhenius_def,
      reactorPsiB0_eq_affine hFpDen hcAv h6, reactorPsiDerivRho, reactorPsiB1, reactorPsiB1,
      reactorPsiB2, reactorPsiB2, reactorCB1_def, reactorCB1_def, reactorCB1Factor,
      reactorCA1_def, reactorCA1_def]
    ring
  have hnonconst : ∃ t ∈ Set.Icc 0 (δ / 2), ρ t ≠ ρ 0 := by
    by_contra! hconst
    have hc0 := (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 (δ / 2)) (ρ 0)).congr
      (fun t ht ↦ hconst t ht) rfl
    have heq : v₀ + lam * (ρ 0 - 6) = 0 := by
      simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((uniqueDiffOn_Icc (half_pos hδ) 0
        ⟨le_rfl, (half_pos hδ).le⟩).eq ((hdρ 0).hasDerivWithinAt) hc0)
    rw [hρ0, sub_self, mul_zero, add_zero] at heq; exact hv₀ heq
  refine ⟨δ / 2, ρ, iteratedDeriv 2 ρ, fun _ ↦ T₀, half_pos hδ, by norm_num, hnonconst,
    fun t ht ↦ ⟨hIcc t ht, hT₀⟩, reactor_operatingStrategy_solves_ode p 0.36 0.01
      (uniqueDiffOn_Icc (half_pos hδ)) hρ_cd (fun _ _ ↦ rfl) contDiff_const hV₁
      (by norm_num [p, caseStudySimProcess_def]) (by norm_num [p, caseStudySimProcess_def])
      (by norm_num [p, caseStudySimProcess_def]) hFpDen hcAv
      (fun t ht ↦ by linarith [(hIcc t ht).2, show cA2Nom = 0.4539 from cA2Nom_def])
      (fun _ _ ↦ by linarith [hT₀.1, show tableS4Bounds.T1Min = 410 by simp [tableS4Bounds_def]])
      (fun t ht ↦ by
        rw [hPsi_aff (ρ t) (deriv ρ t)
          (by linarith [(hIcc t ht).2, show cA2Nom = 0.4539 from cA2Nom_def]),
          (hdρ t).deriv, sub_self, mul_zero])
      (fun t ht ↦ ((caseStudy_reactorPsi_deriv_neg_on_tableS4 (hIcc t ht)).2.2 T₀ hT₀).2.ne)⟩
/-! ### Rate limits `(S26)`–`(S27)`, second-order DRC `(15)`–`(17)`, and ramp duration bounds -/
/-- Analytical `ρ'` rate-limit map `θ_{T₁}(ρ, T₁)` solving `Ψ(ρ, ρ', T₁) = 0` (`(S26)`). -/
noncomputable def reactorThetaT1 (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) : ℝ :=
  reactorPsi p a0 a1 ρ 0 T1 / a1
theorem reactorThetaT1_def (p : ReactorProcess) (a0 a1 ρ T1 : ℝ) :
    reactorThetaT1 p a0 a1 ρ T1 = reactorPsi p a0 a1 ρ 0 T1 / a1 := by rfl
theorem reactorPsi_eq_zero_iff_thetaT1 {p : ReactorProcess} {a0 a1 ρ dρ T1 : ℝ} (ha1 : a1 ≠ 0) :
    reactorPsi p a0 a1 ρ dρ T1 = 0 ↔ dρ = reactorThetaT1 p a0 a1 ρ T1 := by
  rw [show reactorPsi p a0 a1 ρ dρ T1 = (reactorThetaT1 p a0 a1 ρ T1 - dρ) * a1 by
    rw [reactorThetaT1_def, reactorPsi_def, reactorPsi_def]; field_simp [ha1]; ring,
    mul_eq_zero, or_iff_left ha1, sub_eq_zero, eq_comm]
/-- Linear inversion `T₁(Q₂, ρ)` of Equation `(S21)` (`supplement.tex:473`). -/
noncomputable def reactorTempFromQ2 (p : ReactorProcess) (a0 a1 ρ Q2 : ℝ) : ℝ :=
  T2Nom + (p.ΔHV * ρ - Q2) / (p.ϱF * p.Cp * (ρ + reactorFB p a0 a1 ρ))
theorem reactorTempFromQ2_def (p : ReactorProcess) (a0 a1 ρ Q2 : ℝ) :
    reactorTempFromQ2 p a0 a1 ρ Q2 =
      T2Nom + (p.ΔHV * ρ - Q2) / (p.ϱF * p.Cp * (ρ + reactorFB p a0 a1 ρ)) := by rfl
theorem reactorQ2_eq_iff_tempFromQ2 {p : ReactorProcess} {a0 a1 ρ T1 Q2 : ℝ}
    (hϱF : p.ϱF ≠ 0) (hCp : p.Cp ≠ 0) (hFlow : ρ + reactorFB p a0 a1 ρ ≠ 0) :
    reactorQ2 p a0 a1 ρ T1 = Q2 ↔ T1 = reactorTempFromQ2 p a0 a1 ρ Q2 := by
  have hden := mul_ne_zero (mul_ne_zero hϱF hCp) hFlow
  rw [← sub_eq_zero, show reactorQ2 p a0 a1 ρ T1 - Q2 =
    (reactorTempFromQ2 p a0 a1 ρ Q2 - T1) * (p.ϱF * p.Cp * (ρ + reactorFB p a0 a1 ρ)) by
      rw [reactorQ2_def, reactorTempFromQ2_def]; field_simp [hden]; ring,
    mul_eq_zero, or_iff_left hden, sub_eq_zero, eq_comm]
/-- Composite `Q₂`-induced rate limit `θ_{Q₂}(ρ, Q₂) = θ_{T₁}(ρ, T₁(Q₂, ρ))` (`(S27)`). -/
noncomputable def reactorThetaQ2 (p : ReactorProcess) (a0 a1 ρ Q2 : ℝ) : ℝ :=
  reactorThetaT1 p a0 a1 ρ (reactorTempFromQ2 p a0 a1 ρ Q2)
theorem reactorThetaQ2_def (p : ReactorProcess) (a0 a1 ρ Q2 : ℝ) : reactorThetaQ2 p a0 a1 ρ Q2 =
    reactorThetaT1 p a0 a1 ρ (reactorTempFromQ2 p a0 a1 ρ Q2) := by rfl
theorem reactorPsi_and_Q2_iff_thetaQ2 {p : ReactorProcess} {a0 a1 ρ dρ T1 Q2 : ℝ}
    (ha1 : a1 ≠ 0) (hϱF : p.ϱF ≠ 0) (hCp : p.Cp ≠ 0) (hFlow : ρ + reactorFB p a0 a1 ρ ≠ 0) :
    (reactorPsi p a0 a1 ρ dρ T1 = 0 ∧ reactorQ2 p a0 a1 ρ T1 = Q2) ↔
      (T1 = reactorTempFromQ2 p a0 a1 ρ Q2 ∧ dρ = reactorThetaQ2 p a0 a1 ρ Q2) := by
  rw [reactorPsi_eq_zero_iff_thetaT1 ha1, reactorQ2_eq_iff_tempFromQ2 hϱF hCp hFlow,
    reactorThetaQ2_def]
  exact ⟨fun ⟨hd, hT⟩ ↦ ⟨hT, hT ▸ hd⟩, fun ⟨hT, hd⟩ ↦ ⟨hT.symm ▸ hd, hT⟩⟩
/-- **Second-order affine/PWA dynamic ramping constraints `(15)`–`(17)` (`ms.tex:670–677`).** -/
def IsSecondOrderAffinePWADRC (a0Min a1Min a0Max a1Max : ℝ)
    (νPWAMin νPWAMax : ℝ → ℝ → ℝ) (ρ ν : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (DifferentiableAt ℝ ρ t ∧ DifferentiableAt ℝ (deriv ρ) t) ∧
    iteratedDeriv 2 ρ t = ν t ∧
    deriv ρ t ∈ Set.Icc (a0Min + a1Min * ρ t) (a0Max + a1Max * ρ t) ∧
    ν t ∈ Set.Icc (νPWAMin (ρ t) (deriv ρ t)) (νPWAMax (ρ t) (deriv ρ t))
@[simp, grind =] theorem isSecondOrderAffinePWADRC_iff {a0Min a1Min a0Max a1Max : ℝ}
    {νPWAMin νPWAMax : ℝ → ℝ → ℝ} {ρ ν : ℝ → ℝ} {T : Set ℝ} :
    IsSecondOrderAffinePWADRC a0Min a1Min a0Max a1Max νPWAMin νPWAMax ρ ν T ↔
      ∀ t ∈ T, (DifferentiableAt ℝ ρ t ∧ DifferentiableAt ℝ (deriv ρ) t) ∧
        iteratedDeriv 2 ρ t = ν t ∧
        deriv ρ t ∈ Set.Icc (a0Min + a1Min * ρ t) (a0Max + a1Max * ρ t) ∧
        ν t ∈ Set.Icc (νPWAMin (ρ t) (deriv ρ t)) (νPWAMax (ρ t) (deriv ρ t)) := Iff.rfl
/-- Lower bound family `rampMin` of order `δ = 2` corresponding to Equations `(15)`–`(17)`. -/
def secondOrderRampMin (a0Min a1Min : ℝ) (νPWAMin : ℝ → ℝ → ℝ) :
    (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ
  | ⟨0, _⟩, z => a0Min + a1Min * z 0 | ⟨1, _⟩, z => νPWAMin (z 0) (z 1)
/-- Upper bound family `rampMax` of order `δ = 2` corresponding to Equations `(15)`–`(17)`. -/
def secondOrderRampMax (a0Max a1Max : ℝ) (νPWAMax : ℝ → ℝ → ℝ) :
    (k : Fin 2) → (Fin (k.1 + 1) → ℝ) → ℝ
  | ⟨0, _⟩, z => a0Max + a1Max * z 0 | ⟨1, _⟩, z => νPWAMax (z 0) (z 1)
/-- Equivalence between Equations `(15)`–`(17)` and `IsDynamicRamping 2` (`(DRCa)`–`(DRCd)`). -/
theorem isSecondOrderAffinePWADRC_iff_isDynamicRamping {a0Min a1Min a0Max a1Max : ℝ}
    {νPWAMin νPWAMax : ℝ → ℝ → ℝ} {ρ ν : ℝ → ℝ} {T : Set ℝ} :
    IsSecondOrderAffinePWADRC a0Min a1Min a0Max a1Max νPWAMin νPWAMax ρ ν T ↔
      IsDynamicRamping 2 (secondOrderRampMin a0Min a1Min νPWAMin)
        (secondOrderRampMax a0Max a1Max νPWAMax) ρ ν T := by
  rw [isSecondOrderAffinePWADRC_iff, isDynamicRamping_iff]
  refine forall₂_congr fun t _ ↦ and_congr ?_ (and_congr_right fun h2 ↦ ?_)
  · rw [Fin.forall_fin_two]; simp [iteratedDeriv_zero, iteratedDeriv_one]
  · rw [Fin.forall_fin_two]
    simp only [Dynamics.integratorChainState_apply, secondOrderRampMin, secondOrderRampMax,
      Fin.val_zero, Fin.val_one, Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one, h2]
/-- Conservative feasibility transfer from `IsSecondOrderAffinePWADRC` to true `(ρ', ν)` limits. -/
theorem IsSecondOrderAffinePWADRC.trueBounds_of_conservative {a0Min a1Min a0Max a1Max : ℝ}
    {νPWAMin νPWAMax : ℝ → ℝ → ℝ} {dρTrueMin dρTrueMax : ℝ → ℝ}
    {νTrueMin νTrueMax : ℝ → ℝ → ℝ} {Sρ : Set ℝ} {ρ ν : ℝ → ℝ} {T : Set ℝ}
    (hdrc : IsSecondOrderAffinePWADRC a0Min a1Min a0Max a1Max νPWAMin νPWAMax ρ ν T)
    (hρS : ∀ t ∈ T, ρ t ∈ Sρ)
    (hcdρ : IsConservativeBound (fun r ↦ a0Min + a1Min * r) (fun r ↦ a0Max + a1Max * r)
      dρTrueMin dρTrueMax Sρ)
    (hcν : IsConservativeBound (fun p : ℝ × ℝ ↦ νPWAMin p.1 p.2)
      (fun p : ℝ × ℝ ↦ νPWAMax p.1 p.2) (fun p : ℝ × ℝ ↦ νTrueMin p.1 p.2)
      (fun p : ℝ × ℝ ↦ νTrueMax p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Sρ ∧ p.2 ∈ Set.Icc (a0Min + a1Min * p.1) (a0Max + a1Max * p.1)}) :
    ∀ t ∈ T, deriv ρ t ∈ Set.Icc (dρTrueMin (ρ t)) (dρTrueMax (ρ t)) ∧
      ν t ∈ Set.Icc (νTrueMin (ρ t) (deriv ρ t)) (νTrueMax (ρ t) (deriv ρ t)) := fun t ht ↦ by
  obtain ⟨_, _, hdρ, hν⟩ := hdrc t ht
  exact ⟨hcdρ.subset_Icc (hρS t ht) hdρ,
    hcν.subset_Icc (z := (ρ t, deriv ρ t)) ⟨hρS t ht, hdρ⟩ hν⟩
/-- **Minimum ramp-up duration under speed ceiling (`ms.tex` Section 4.4, `ll. 682–685`).** -/
theorem rampUp_duration_ge_of_deriv_le {ρ : ℝ → ℝ} {t₀ tf ρMin ρMax vMax : ℝ}
    (ht : t₀ ≤ tf) (hv : 0 < vMax) (hcont : ContinuousOn ρ (Set.Icc t₀ tf))
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioo t₀ tf))
    (hub : ∀ t ∈ Set.Ioo t₀ tf, deriv ρ t ≤ vMax) (h0 : ρ t₀ = ρMin) (hf : ρ tf = ρMax) :
    (ρMax - ρMin) / vMax ≤ tf - t₀ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [← h0, hf, sub_self, zero_div, sub_self]
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ρ hlt hcont hdiff
    have hle : (ρMax - ρMin) / (tf - t₀) ≤ vMax := by rw [← h0, ← hf, ← hslope]; exact hub c hc
    rw [div_le_iff₀ hv]; nlinarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hle]
/-- **Minimum ramp-down duration under speed floor (`ms.tex` Section 4.4, `ll. 682–685`).** -/
theorem rampDown_duration_ge_of_le_deriv {ρ : ℝ → ℝ} {t₀ tf ρMin ρMax vDown : ℝ}
    (ht : t₀ ≤ tf) (hv : 0 < vDown) (hcont : ContinuousOn ρ (Set.Icc t₀ tf))
    (hdiff : DifferentiableOn ℝ ρ (Set.Ioo t₀ tf))
    (hlb : ∀ t ∈ Set.Ioo t₀ tf, -vDown ≤ deriv ρ t) (h0 : ρ t₀ = ρMax) (hf : ρ tf = ρMin) :
    (ρMax - ρMin) / vDown ≤ tf - t₀ := by
  rw [show (ρMax - ρMin) / vDown = (-ρMin - -ρMax) / vDown by ring]
  refine rampUp_duration_ge_of_deriv_le (ρ := fun t ↦ -ρ t) ht hv hcont.neg hdiff.neg
    (fun t ht_mem ↦ ?_) (by simp [h0]) (by simp [hf])
  have hdn : deriv (fun τ ↦ -ρ τ) t = -deriv ρ t :=
    ((hdiff t ht_mem).differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt.neg.deriv
  linarith [hlb t ht_mem]
end Papers.arxiv_2205_14598
end
