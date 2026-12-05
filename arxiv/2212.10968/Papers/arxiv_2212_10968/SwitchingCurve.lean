module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2212_10968.AffineBeliefs

/-!
# Non-Diffuse Switching Functions, Best-Response Optimality, and Switching Curve Monotonicity

This module formalizes Section VI of Yi Wei and Marcos M. Vasconcelos, *Strategic multi-task
coordination over regular networks of robots with limited computation and communication
capabilities* (`arXiv:2212.10968v1`), in Lean with standard Lean axioms. It develops the
homogeneous affine switching functions `G_1`, `G_2`, and `G = G_1 - G_2` bridged to
`GaussianGameParams.affineBelief`, proves unique root existence for the switching curve `g(y_2)`,
establishes `expectedPayoff` and `GameTheory.IsBestResponseOn` optimality of
`nonDiffuseBestResponse` and the switching-curve threshold policy, and proves strict monotonicity
and the implicit differentiation formula for `g(y_2)`.

## Main declarations

* `Papers.arxiv_2212_10968.GaussianGameParams.homogNoiseScale`, `homogPosteriorVarReal`,
  `homogPosteriorVar`, `homogNoiseScale_eq_affineNoiseScale`,
  `homogPosteriorVarReal_eq_affinePosteriorVarReal`, `homogPosteriorVar_eq_affinePosteriorVar`.
* `Papers.arxiv_2212_10968.GaussianGameParams.switchingFunG1`, `switchingFunG2`,
  `switchingFunG`, `switchingZeroSet`, `switchingFunG1_eq_affineBelief`,
  `switchingFunG_eq_affineBelief_sub`, `switchingFunG1_eq_stdNormalCdf`.
* `Papers.arxiv_2212_10968.GaussianGameParams.hasDerivAt_switchingFunG1_xi`,
  `hasDerivAt_switchingFunG1_y2`, `hasDerivAt_switchingFunG2_xi`, `hasDerivAt_switchingFunG2_y2`,
  `strictAnti_switchingFunG1_xi`, `strictMono_switchingFunG2_xi`, `strictAnti_switchingFunG_xi`,
  `tendsto_switchingFunG1_atBot`, `tendsto_switchingFunG1_atTop`,
  `tendsto_switchingFunG2_atBot`, `tendsto_switchingFunG2_atTop`,
  `existsUnique_switchingFunG_eq_zero`.
* `Papers.arxiv_2212_10968.GaussianGameParams.switchingCurve`, `switchingZeroSet_eq_singleton`,
  `nonDiffuseBestResponse`, `nonDiffuseBestResponse_eq_ite_switchingCurve`,
  `measurable_nonDiffuseBestResponse`, `nonDiffuseBestResponse_eq_affineBestResponse`,
  `expectedPayoff_le_nonDiffuseBestResponse`, `isBestResponseOn_nonDiffuseBestResponse`,
  `expectedPayoff_le_switchingCurve`, `isBestResponseOn_switchingCurve`.
* `Papers.arxiv_2212_10968.GaussianGameParams.partialDerivXiSwitchingFunG`,
  `partialDerivY2SwitchingFunG`, `partialDeriv_xi_switchingFunG_neg`,
  `partialDeriv_y2_switchingFunG_pos`, `strictMono_switchingFunG_y2`,
  `strictMono_switchingCurve`, `monotone_switchingCurve`, `continuous_switchingCurve`,
  `hasDerivAt_switchingCurve`, `deriv_switchingCurve`, `deriv_switchingCurve_pos`,
  `strictMono_switchingCurve_of_isRegularOfDegree`.

## Source correspondence

* Section VI, Equations (41)–(49): `homogNoiseScale`, `homogPosteriorVar`, `switchingFunG1`,
  `switchingFunG2`, `switchingFunG`, `switchingZeroSet`, `hasDerivAt_switchingFunG1_xi`,
  `hasDerivAt_switchingFunG2_xi`, `tendsto_switchingFunG1_atBot`, `tendsto_switchingFunG1_atTop`,
  `tendsto_switchingFunG2_atBot`, `tendsto_switchingFunG2_atTop`,
  `existsUnique_switchingFunG_eq_zero`.
* Section VI, Theorem 2, Equations (50)–(51): `switchingCurve`, `nonDiffuseBestResponse`,
  `nonDiffuseBestResponse_eq_affineBestResponse`, `expectedPayoff_le_nonDiffuseBestResponse`,
  `isBestResponseOn_nonDiffuseBestResponse`, `partialDeriv_xi_switchingFunG_neg`,
  `partialDeriv_y2_switchingFunG_pos`, `strictMono_switchingCurve`, `continuous_switchingCurve`,
  `hasDerivAt_switchingCurve`, `deriv_switchingCurve_pos`,
  `strictMono_switchingCurve_of_isRegularOfDegree`.

## Formalization Notes

* In Equation (51) (`MTGG.tex`, lines 594–596), the second inequality is printed as
  `∂/∂ξ G(ξ, y) > 0`, repeating `∂ξ` instead of `∂y` (cf. the numerator of Equation (50)).
  `GaussianGameParams.partialDeriv_y2_switchingFunG_pos` proves `∂/∂y_2 G(ξ, y_2) > 0`
  when `0 < a 0`, `a 1 < 0`, and `0 < ρ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

namespace GaussianGameParams

/-! ### Section 1: Homogeneous Affine Scale and Non-Diffuse Switching Functions -/

/-- Homogeneous affine noise scale `√((a_1 α_1)^2 + (a_2 α_2)^2)` under a symmetric affine
strategy profile with weight vector `a`. -/
def homogNoiseScale (P : GaussianGameParams) (a : Fin 2 → ℝ) : ℝ :=
  P.affineNoiseScale a

/-- Exact identification of `homogNoiseScale` with `affineNoiseScale`. -/
theorem homogNoiseScale_eq_affineNoiseScale (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogNoiseScale a = P.affineNoiseScale a := (rfl)

theorem homogNoiseScale_def (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogNoiseScale a = √((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2) :=
  P.affineNoiseScale_def a

theorem homogNoiseScale_nonneg (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    0 ≤ P.homogNoiseScale a :=
  P.affineNoiseScale_nonneg a

@[simp]
theorem sq_homogNoiseScale (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogNoiseScale a ^ 2 = (a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2 :=
  P.sq_affineNoiseScale a

theorem homogNoiseScale_pos_of_pos (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) :
    0 < P.homogNoiseScale a :=
  P.affineNoiseScale_pos_of_ne_zero fun h ↦ ha₀.ne' (congrFun h 0)

theorem homogNoiseScale_ne_zero_of_pos (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) :
    P.homogNoiseScale a ≠ 0 :=
  (P.homogNoiseScale_pos_of_pos ha₀).ne'

/-- Variance `((a_1 σ̃_1)^2 + (a_2 σ̃_2)^2) / ((a_1 α_1)^2 + (a_2 α_2)^2)` of the auxiliary
Gaussian random variable `W` under a homogeneous affine strategy profile with weights `a`. -/
def homogPosteriorVarReal (P : GaussianGameParams) (a : Fin 2 → ℝ) : ℝ :=
  P.affinePosteriorVarReal a

/-- Exact identification of `homogPosteriorVarReal` with `affinePosteriorVarReal`. -/
theorem homogPosteriorVarReal_eq_affinePosteriorVarReal (P : GaussianGameParams)
    (a : Fin 2 → ℝ) :
    P.homogPosteriorVarReal a = P.affinePosteriorVarReal a := (rfl)

theorem homogPosteriorVarReal_def (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogPosteriorVarReal a =
      ((a 0 * P.posteriorStdDev 0) ^ 2 + (a 1 * P.posteriorStdDev 1) ^ 2) /
        ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2) :=
  P.affinePosteriorVarReal_def a

theorem homogPosteriorVarReal_nonneg (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    0 ≤ P.homogPosteriorVarReal a :=
  P.affinePosteriorVarReal_nonneg a

/-- Variance of the auxiliary Gaussian random variable `W` under a homogeneous affine strategy
profile, packaged as `ℝ≥0`. -/
def homogPosteriorVar (P : GaussianGameParams) (a : Fin 2 → ℝ) : ℝ≥0 :=
  P.affinePosteriorVar a

/-- Exact identification of `homogPosteriorVar` with `affinePosteriorVar`. -/
theorem homogPosteriorVar_eq_affinePosteriorVar (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogPosteriorVar a = P.affinePosteriorVar a := (rfl)

@[simp]
theorem coe_homogPosteriorVar (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    (P.homogPosteriorVar a : ℝ) = P.homogPosteriorVarReal a := by
  rw [homogPosteriorVar_eq_affinePosteriorVar, coe_affinePosteriorVar,
    homogPosteriorVarReal_eq_affinePosteriorVarReal]

theorem homogPosteriorVar_def (P : GaussianGameParams) (a : Fin 2 → ℝ) :
    P.homogPosteriorVar a = ⟨P.homogPosteriorVarReal a, P.homogPosteriorVarReal_nonneg a⟩ := by
  apply Subtype.ext
  exact coe_homogPosteriorVar P a

/-- First component
`G_1(ξ, y_2) = E[Φ((τ - a_1 d_1 ξ - a_2 d_2 y_2) / √(a_1^2 α_1^2 + a_2^2 α_2^2) - W)]`
of the non-diffuse switching function, defined via `P.affineBelief a τ ![ξ, y₂]`. -/
def switchingFunG1 (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ : ℝ) (ξ y₂ : ℝ) : ℝ :=
  P.affineBelief a τ ![ξ, y₂]

/-- Exact identification of `switchingFunG1` with `affineBelief` evaluated at `![ξ, y₂]`. -/
theorem switchingFunG1_eq_affineBelief (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    P.switchingFunG1 a τ ξ y₂ = P.affineBelief a τ ![ξ, y₂] := (rfl)

theorem switchingFunG1_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    P.switchingFunG1 a τ ξ y₂ =
      ∫ w, stdNormalCdf
        ((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
          P.homogNoiseScale a - w)
        ∂gaussianReal 0 (P.homogPosteriorVar a) := by
  rw [switchingFunG1_eq_affineBelief, P.affineBelief_def, homogNoiseScale_eq_affineNoiseScale,
    homogPosteriorVar_eq_affinePosteriorVar]
  refine integral_congr_ae (ae_of_all _ fun w ↦ congrArg stdNormalCdf ?_)
  rw [P.affineBeliefArg_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed-form expression for `switchingFunG1` in terms of `stdNormalCdf`. -/
theorem switchingFunG1_eq_stdNormalCdf (P : GaussianGameParams) (a : Fin 2 → ℝ)
    (τ ξ y₂ : ℝ) :
    P.switchingFunG1 a τ ξ y₂ =
      stdNormalCdf
        (((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
          P.homogNoiseScale a) / √(1 + (P.homogPosteriorVar a : ℝ))) := by
  rw [switchingFunG1_eq_affineBelief, affineBelief_eq_stdNormalCdf,
    homogNoiseScale_eq_affineNoiseScale, homogPosteriorVar_eq_affinePosteriorVar,
    coe_affinePosteriorVar, P.affineBeliefArg_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

/-- `switchingFunG1` is strictly positive everywhere. -/
theorem switchingFunG1_pos (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    0 < P.switchingFunG1 a τ ξ y₂ :=
  affineBelief_pos P a τ ![ξ, y₂]

/-- `switchingFunG1` is strictly bounded above by `1` everywhere. -/
theorem switchingFunG1_lt_one (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    P.switchingFunG1 a τ ξ y₂ < 1 :=
  affineBelief_lt_one P a τ ![ξ, y₂]

/-- Second component `G_2(ξ, y_2) = 1 / 2 + (ρ / 2) * (d_1 ξ - d_2 y_2)` of the non-diffuse
switching function. -/
def switchingFunG2 (P : GaussianGameParams) (ρ : ℝ) (ξ y₂ : ℝ) : ℝ :=
  1 / 2 + (ρ / 2) * (P.posteriorShrinkage 0 * ξ - P.posteriorShrinkage 1 * y₂)

theorem switchingFunG2_def (P : GaussianGameParams) (ρ ξ y₂ : ℝ) :
    P.switchingFunG2 ρ ξ y₂ =
      1 / 2 + (ρ / 2) * (P.posteriorShrinkage 0 * ξ - P.posteriorShrinkage 1 * y₂) := (rfl)

/-- Non-diffuse switching function `G(ξ, y_2) = G_1(ξ, y_2) - G_2(ξ, y_2)`. -/
def switchingFunG (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ) (ξ y₂ : ℝ) : ℝ :=
  P.switchingFunG1 a τ ξ y₂ - P.switchingFunG2 ρ ξ y₂

theorem switchingFunG_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    P.switchingFunG a τ ρ ξ y₂ = P.switchingFunG1 a τ ξ y₂ - P.switchingFunG2 ρ ξ y₂ := (rfl)

/-- Exact identification of `switchingFunG` in terms of `affineBelief` and the linear threshold
bias. -/
theorem switchingFunG_eq_affineBelief_sub (P : GaussianGameParams) (a : Fin 2 → ℝ)
    (τ ρ ξ y₂ : ℝ) :
    P.switchingFunG a τ ρ ξ y₂ =
      P.affineBelief a τ ![ξ, y₂] - 1 / 2 -
        (ρ / 2) * (P.posteriorShrinkage 0 * ξ - P.posteriorShrinkage 1 * y₂) := by
  rw [switchingFunG_def, switchingFunG1_eq_affineBelief, switchingFunG2_def]
  ring

/-- Zero-level set `{ξ ∈ ℝ | G(ξ, y_2) = 0}` of the non-diffuse switching function for a fixed
second-task observation `y_2`. -/
def switchingZeroSet (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ) (y₂ : ℝ) : Set ℝ :=
  {ξ : ℝ | P.switchingFunG a τ ρ ξ y₂ = 0}

theorem switchingZeroSet_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ y₂ : ℝ) :
    P.switchingZeroSet a τ ρ y₂ = {ξ : ℝ | P.switchingFunG a τ ρ ξ y₂ = 0} := (rfl)

@[simp]
theorem mem_switchingZeroSet_iff (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ y₂ ξ : ℝ) :
    ξ ∈ P.switchingZeroSet a τ ρ y₂ ↔ P.switchingFunG a τ ρ ξ y₂ = 0 := Iff.rfl

/-! ### Section 2: Partial Derivatives, Monotonicity, Limits, and Unique Root Existence -/

/-- Partial derivative of `G_1(ξ, y_2)` with respect to `ξ`. -/
theorem hasDerivAt_switchingFunG1_xi (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    HasDerivAt (fun x ↦ P.switchingFunG1 a τ x y₂)
      ((-a 0 * P.posteriorShrinkage 0 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
        ∫ w, Real.exp
          (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
            P.homogNoiseScale a - w) ^ 2) / 2)
          ∂gaussianReal 0 (P.homogPosteriorVar a)) ξ := by
  let m : ℝ → ℝ := fun x ↦
    (τ - a 0 * P.posteriorShrinkage 0 * x - a 1 * P.posteriorShrinkage 1 * y₂) /
      P.homogNoiseScale a
  rw [show (fun x ↦ P.switchingFunG1 a τ x y₂) =
      fun x ↦ ∫ w, stdNormalCdf (m x - w) ∂gaussianReal 0 (P.homogPosteriorVar a)
    from funext fun x ↦ P.switchingFunG1_def a τ x y₂]
  have hm : HasDerivAt m (-a 0 * P.posteriorShrinkage 0 / P.homogNoiseScale a) ξ :=
    (((((hasDerivAt_id' ξ).const_mul (a 0 * P.posteriorShrinkage 0)).const_sub τ).sub_const
      (a 1 * P.posteriorShrinkage 1 * y₂)).div_const (P.homogNoiseScale a)).congr_deriv (by ring)
  refine ((hasDerivAt_integral_stdNormalCdf_sub (m ξ)
    (P.homogPosteriorVar a)).comp ξ hm).congr_deriv ?_
  dsimp [m]
  rw [homogNoiseScale_def, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  ring

/-- Partial derivative of `G_1(ξ, y_2)` with respect to `y_2`. -/
theorem hasDerivAt_switchingFunG1_y2 (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ξ y₂ : ℝ) :
    HasDerivAt (fun y ↦ P.switchingFunG1 a τ ξ y)
      ((-a 1 * P.posteriorShrinkage 1 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
        ∫ w, Real.exp
          (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
            P.homogNoiseScale a - w) ^ 2) / 2)
          ∂gaussianReal 0 (P.homogPosteriorVar a)) y₂ := by
  let m : ℝ → ℝ := fun y ↦
    (τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y) /
      P.homogNoiseScale a
  rw [show (fun y ↦ P.switchingFunG1 a τ ξ y) =
      fun y ↦ ∫ w, stdNormalCdf (m y - w) ∂gaussianReal 0 (P.homogPosteriorVar a)
    from funext fun y ↦ P.switchingFunG1_def a τ ξ y]
  have hm : HasDerivAt m (-a 1 * P.posteriorShrinkage 1 / P.homogNoiseScale a) y₂ :=
    ((((hasDerivAt_id' y₂).const_mul (a 1 * P.posteriorShrinkage 1)).const_sub
      (τ - a 0 * P.posteriorShrinkage 0 * ξ)).div_const
      (P.homogNoiseScale a)).congr_deriv (by ring)
  refine ((hasDerivAt_integral_stdNormalCdf_sub (m y₂)
    (P.homogPosteriorVar a)).comp y₂ hm).congr_deriv ?_
  dsimp [m]
  rw [homogNoiseScale_def, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  ring

/-- Partial derivative of `G_2(ξ, y_2)` with respect to `ξ`. -/
theorem hasDerivAt_switchingFunG2_xi (P : GaussianGameParams) (ρ ξ y₂ : ℝ) :
    HasDerivAt (fun x ↦ P.switchingFunG2 ρ x y₂) ((ρ / 2) * P.posteriorShrinkage 0) ξ := by
  rw [show (fun x ↦ P.switchingFunG2 ρ x y₂) =
      fun x ↦ 1 / 2 + (ρ / 2) * (P.posteriorShrinkage 0 * x - P.posteriorShrinkage 1 * y₂)
    from funext fun x ↦ P.switchingFunG2_def ρ x y₂]
  have h1 := (((hasDerivAt_id' ξ).const_mul (P.posteriorShrinkage 0)).sub_const
    (P.posteriorShrinkage 1 * y₂)).congr_deriv (by ring)
  exact ((h1.const_mul (ρ / 2)).const_add (1 / 2)).congr_deriv (by ring)

/-- Partial derivative of `G_2(ξ, y_2)` with respect to `y_2`. -/
theorem hasDerivAt_switchingFunG2_y2 (P : GaussianGameParams) (ρ ξ y₂ : ℝ) :
    HasDerivAt (fun y ↦ P.switchingFunG2 ρ ξ y) (-(ρ / 2) * P.posteriorShrinkage 1) y₂ := by
  rw [show (fun y ↦ P.switchingFunG2 ρ ξ y) =
      fun y ↦ 1 / 2 + (ρ / 2) * (P.posteriorShrinkage 0 * ξ - P.posteriorShrinkage 1 * y)
    from funext fun y ↦ P.switchingFunG2_def ρ ξ y]
  have h1 : HasDerivAt (fun y ↦ P.posteriorShrinkage 0 * ξ - P.posteriorShrinkage 1 * y)
      (-P.posteriorShrinkage 1) y₂ :=
    (((hasDerivAt_id' y₂).const_mul (P.posteriorShrinkage 1)).const_sub
      (P.posteriorShrinkage 0 * ξ)).congr_deriv (by ring)
  exact ((h1.const_mul (ρ / 2)).const_add (1 / 2)).congr_deriv (by ring)

/-- When `0 < a 0`, `G_1(ξ, y_2)` is strictly decreasing in `ξ`. -/
theorem strictAnti_switchingFunG1_xi (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ y₂ : ℝ) :
    StrictAnti (fun ξ ↦ P.switchingFunG1 a τ ξ y₂) := by
  intro ξ₁ ξ₂ hξ
  simp only [switchingFunG1_eq_stdNormalCdf]
  apply strictMono_stdNormalCdf
  have hs : 0 < P.homogNoiseScale a := P.homogNoiseScale_pos_of_pos ha₀
  have hv : 0 < √(1 + (P.homogPosteriorVar a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < a 0 * P.posteriorShrinkage 0 * (ξ₂ - ξ₁) :=
    mul_pos (mul_pos ha₀ (P.posteriorShrinkage_pos 0)) (sub_pos.mpr hξ)
  refine div_lt_div_of_pos_right (div_lt_div_of_pos_right ?_ hs) hv
  linarith

/-- When `0 < ρ`, `G_2(ξ, y_2)` is strictly increasing in `ξ`. -/
theorem strictMono_switchingFunG2_xi (P : GaussianGameParams) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    StrictMono (fun ξ ↦ P.switchingFunG2 ρ ξ y₂) := by
  intro ξ₁ ξ₂ hξ
  simp only [switchingFunG2_def]
  have hd : 0 < (ρ / 2) * (P.posteriorShrinkage 0 * (ξ₂ - ξ₁)) :=
    mul_pos (div_pos hρ zero_lt_two) (mul_pos (P.posteriorShrinkage_pos 0) (sub_pos.mpr hξ))
  linarith

/-- When `0 < a 0` and `0 < ρ`, `G(ξ, y_2) = G_1(ξ, y_2) - G_2(ξ, y_2)` is strictly decreasing
in `ξ`. -/
theorem strictAnti_switchingFunG_xi (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    StrictAnti (fun ξ ↦ P.switchingFunG a τ ρ ξ y₂) :=
  fun _ _ hξ ↦ sub_lt_sub (P.strictAnti_switchingFunG1_xi ha₀ τ y₂ hξ)
    (P.strictMono_switchingFunG2_xi hρ y₂ hξ)

/-- As `ξ → -∞`, `G_1(ξ, y_2) → 1` when `0 < a 0`. -/
theorem tendsto_switchingFunG1_atBot (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ y₂ : ℝ) :
    Tendsto (fun ξ ↦ P.switchingFunG1 a τ ξ y₂) atBot (𝓝 1) := by
  simp_rw [switchingFunG1_eq_stdNormalCdf, stdNormalCdf_def]
  refine (tendsto_cdf_atTop (gaussianReal 0 1)).comp ?_
  have hs : 0 < P.homogNoiseScale a := P.homogNoiseScale_pos_of_pos ha₀
  have hv : 0 < √(1 + (P.homogPosteriorVar a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < a 0 * P.posteriorShrinkage 0 := mul_pos ha₀ (P.posteriorShrinkage_pos 0)
  have h1 : Tendsto
      (fun ξ : ℝ ↦ (τ - a 1 * P.posteriorShrinkage 1 * y₂) + -(a 0 * P.posteriorShrinkage 0) * ξ)
      atBot atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_neg_atBot_atTop.const_mul_atTop hd).congr fun ξ ↦ by ring)
  have h2 : Tendsto
      (fun ξ : ℝ ↦ τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂)
      atBot atTop := h1.congr fun ξ ↦ by ring
  exact (h2.atTop_div_const hs).atTop_div_const hv

/-- As `ξ → +∞`, `G_1(ξ, y_2) → 0` when `0 < a 0`. -/
theorem tendsto_switchingFunG1_atTop (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ y₂ : ℝ) :
    Tendsto (fun ξ ↦ P.switchingFunG1 a τ ξ y₂) atTop (𝓝 0) := by
  simp_rw [switchingFunG1_eq_stdNormalCdf, stdNormalCdf_def]
  refine (tendsto_cdf_atBot (gaussianReal 0 1)).comp ?_
  have hs : 0 < P.homogNoiseScale a := P.homogNoiseScale_pos_of_pos ha₀
  have hv : 0 < √(1 + (P.homogPosteriorVar a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < a 0 * P.posteriorShrinkage 0 := mul_pos ha₀ (P.posteriorShrinkage_pos 0)
  have h1 : Tendsto
      (fun ξ : ℝ ↦ (τ - a 1 * P.posteriorShrinkage 1 * y₂) + -(a 0 * P.posteriorShrinkage 0) * ξ)
      atTop atBot :=
    tendsto_atBot_add_const_left _ _
      ((tendsto_neg_atTop_atBot.const_mul_atBot hd).congr fun ξ ↦ by ring)
  have h2 : Tendsto
      (fun ξ : ℝ ↦ τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂)
      atTop atBot := h1.congr fun ξ ↦ by ring
  exact (h2.atBot_div_const hs).atBot_div_const hv

/-- As `ξ → -∞`, `G_2(ξ, y_2) → -∞` when `0 < ρ`. -/
theorem tendsto_switchingFunG2_atBot (P : GaussianGameParams) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    Tendsto (fun ξ ↦ P.switchingFunG2 ρ ξ y₂) atBot atBot := by
  have hd : 0 < (ρ / 2) * P.posteriorShrinkage 0 :=
    mul_pos (div_pos hρ zero_lt_two) (P.posteriorShrinkage_pos 0)
  have h1 := tendsto_atBot_add_const_left _ (1 / 2 - (ρ / 2) * P.posteriorShrinkage 1 * y₂)
    (Tendsto.const_mul_atBot hd tendsto_id)
  refine h1.congr fun ξ ↦ ?_
  rw [switchingFunG2_def]
  simp only [id_eq]
  ring

/-- As `ξ → +∞`, `G_2(ξ, y_2) → +∞` when `0 < ρ`. -/
theorem tendsto_switchingFunG2_atTop (P : GaussianGameParams) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    Tendsto (fun ξ ↦ P.switchingFunG2 ρ ξ y₂) atTop atTop := by
  have hd : 0 < (ρ / 2) * P.posteriorShrinkage 0 :=
    mul_pos (div_pos hρ zero_lt_two) (P.posteriorShrinkage_pos 0)
  have h1 := tendsto_atTop_add_const_left _ (1 / 2 - (ρ / 2) * P.posteriorShrinkage 1 * y₂)
    (Tendsto.const_mul_atTop hd tendsto_id)
  refine h1.congr fun ξ ↦ ?_
  rw [switchingFunG2_def]
  simp only [id_eq]
  ring

@[fun_prop]
theorem continuous_switchingFunG_xi (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ y₂ : ℝ) :
    Continuous (fun ξ ↦ P.switchingFunG a τ ρ ξ y₂) := by
  simp_rw [switchingFunG_def, switchingFunG1_eq_stdNormalCdf, switchingFunG2_def]
  fun_prop

@[fun_prop]
theorem continuous_switchingFunG_y2 (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ : ℝ) :
    Continuous (fun y₂ ↦ P.switchingFunG a τ ρ ξ y₂) := by
  simp_rw [switchingFunG_def, switchingFunG1_eq_stdNormalCdf, switchingFunG2_def]
  fun_prop

/-- When `0 < a 0` and `0 < ρ`, for every `y_2 : ℝ` there exists a unique `ξ : ℝ` such that
`G(ξ, y_2) = 0`. -/
theorem existsUnique_switchingFunG_eq_zero (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ)
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₂ : ℝ) :
    ∃! ξ : ℝ, P.switchingFunG a τ ρ ξ y₂ = 0 := by
  have hd₀ : 0 < P.posteriorShrinkage 0 := P.posteriorShrinkage_pos 0
  have hd₀_ne : P.posteriorShrinkage 0 ≠ 0 := hd₀.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  let ξ_lo : ℝ := (P.posteriorShrinkage 1 * y₂ - 1 / ρ) / P.posteriorShrinkage 0
  let ξ_hi : ℝ := (P.posteriorShrinkage 1 * y₂ + 1 / ρ) / P.posteriorShrinkage 0
  have hlo_lt_hi : ξ_lo < ξ_hi := by
    have h1 : 0 < 1 / ρ := one_div_pos.mpr hρ
    exact div_lt_div_of_pos_right (by linarith) hd₀
  have hG2_lo : P.switchingFunG2 ρ ξ_lo y₂ = 0 := by
    rw [switchingFunG2_def]; dsimp [ξ_lo]; field_simp; ring
  have hG2_hi : P.switchingFunG2 ρ ξ_hi y₂ = 1 := by
    rw [switchingFunG2_def]; dsimp [ξ_hi]; field_simp; ring
  have hG_lo : 0 < P.switchingFunG a τ ρ ξ_lo y₂ := by
    rw [switchingFunG_def, hG2_lo, sub_zero]
    exact P.switchingFunG1_pos a τ ξ_lo y₂
  have hG_hi : P.switchingFunG a τ ρ ξ_hi y₂ < 0 := by
    rw [switchingFunG_def, hG2_hi]
    linarith [P.switchingFunG1_lt_one a τ ξ_hi y₂]
  have hivt := intermediate_value_Icc' hlo_lt_hi.le
    (P.continuous_switchingFunG_xi a τ ρ y₂).continuousOn ⟨hG_hi.le, hG_lo.le⟩
  rcases hivt with ⟨ξ₀, _, hξ₀⟩
  exact ⟨ξ₀, hξ₀, fun ξ hξ ↦ (P.strictAnti_switchingFunG_xi ha₀ τ hρ y₂).injective
    (hξ.trans hξ₀.symm)⟩

/-! ### Section 3: Best-Response Switching Curve and Threshold Policy -/

/-- The best-response switching curve `g(y_2)` defined as the unique solution `ξ` of
`G(ξ, y_2) = 0` when `0 < a 0` and `0 < ρ` (and `0` otherwise). -/
def switchingCurve (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ) (y₂ : ℝ) : ℝ := by
  classical
  exact if h : 0 < a 0 ∧ 0 < ρ then
    (P.existsUnique_switchingFunG_eq_zero a τ ρ h.1 h.2 y₂).choose
  else 0

/-- For `0 < a 0` and `0 < ρ`, `G(g(y_2), y_2) = 0`. -/
@[simp]
theorem switchingFunG_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₂ : ℝ) :
    P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₂) y₂ = 0 := by
  rw [switchingCurve]
  split_ifs with h
  · exact (P.existsUnique_switchingFunG_eq_zero a τ ρ h.1 h.2 y₂).choose_spec.1
  · exact (h ⟨ha₀, hρ⟩).elim

/-- For `0 < a 0` and `0 < ρ`, `G_1(g(y_2), y_2) = G_2(g(y_2), y_2)`. -/
theorem switchingFunG1_switchingCurve_eq_switchingFunG2 (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ} (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₂ : ℝ) :
    P.switchingFunG1 a τ (P.switchingCurve a τ ρ y₂) y₂ =
      P.switchingFunG2 ρ (P.switchingCurve a τ ρ y₂) y₂ :=
  sub_eq_zero.mp (P.switchingFunG_switchingCurve τ ha₀ hρ y₂)

/-- For `0 < a 0` and `0 < ρ`, `G(ξ, y_2) = 0` if and only if `ξ = g(y_2)`. -/
theorem switchingFunG_eq_zero_iff (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (ξ y₂ : ℝ) :
    P.switchingFunG a τ ρ ξ y₂ = 0 ↔ ξ = P.switchingCurve a τ ρ y₂ := by
  constructor
  · intro hξ
    exact (P.strictAnti_switchingFunG_xi ha₀ τ hρ y₂).injective
      (hξ.trans (P.switchingFunG_switchingCurve τ ha₀ hρ y₂).symm)
  · rintro rfl
    exact P.switchingFunG_switchingCurve τ ha₀ hρ y₂

/-- For `0 < a 0` and `0 < ρ`, the zero-level set `switchingZeroSet` is `{g(y_2)}`. -/
theorem switchingZeroSet_eq_singleton (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₂ : ℝ) :
    P.switchingZeroSet a τ ρ y₂ = {P.switchingCurve a τ ρ y₂} := by
  ext ξ
  simp [P.switchingFunG_eq_zero_iff τ ha₀ hρ ξ y₂]

/-- For `0 < a 0` and `0 < ρ`, `0 ≤ G(y_1, y_2)` if and only if `y_1 ≤ g(y_2)`. -/
theorem switchingFunG_nonneg_iff (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₁ y₂ : ℝ) :
    0 ≤ P.switchingFunG a τ ρ y₁ y₂ ↔ y₁ ≤ P.switchingCurve a τ ρ y₂ := by
  rw [← P.switchingFunG_switchingCurve τ ha₀ hρ y₂]
  exact (P.strictAnti_switchingFunG_xi ha₀ τ hρ y₂).le_iff_ge

/-- For `0 < a 0` and `0 < ρ`, `0 < G(y_1, y_2)` if and only if `y_1 < g(y_2)`. -/
theorem switchingFunG_pos_iff (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₁ y₂ : ℝ) :
    0 < P.switchingFunG a τ ρ y₁ y₂ ↔ y₁ < P.switchingCurve a τ ρ y₂ := by
  rw [← P.switchingFunG_switchingCurve τ ha₀ hρ y₂]
  exact (P.strictAnti_switchingFunG_xi ha₀ τ hρ y₂).lt_iff_gt

/-- For `0 < a 0` and `0 < ρ`, `G(y_1, y_2) < 0` if and only if `g(y_2) < y_1`. -/
theorem switchingFunG_neg_iff (P : GaussianGameParams) {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ}
    (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y₁ y₂ : ℝ) :
    P.switchingFunG a τ ρ y₁ y₂ < 0 ↔ P.switchingCurve a τ ρ y₂ < y₁ := by
  rw [← P.switchingFunG_switchingCurve τ ha₀ hρ y₂]
  exact (P.strictAnti_switchingFunG_xi ha₀ τ hρ y₂).lt_iff_gt

/-- Non-diffuse best-response policy against a homogeneous affine strategy profile with weights `a`,
threshold `τ`, and regular graph density `ρ`. -/
def nonDiffuseBestResponse (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ)
    (y : Fin 2 → ℝ) : TaskId :=
  if 0 ≤ P.switchingFunG a τ ρ (y 0) (y 1) then task1 else task2

theorem nonDiffuseBestResponse_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ)
    (y : Fin 2 → ℝ) :
    P.nonDiffuseBestResponse a τ ρ y =
      if 0 ≤ P.switchingFunG a τ ρ (y 0) (y 1) then task1 else task2 := (rfl)

/-- When `0 < a 0` and `0 < ρ`, the non-diffuse best-response policy selects `task1` if
`y_1 ≤ g(y_2)` and `task2` otherwise. -/
theorem nonDiffuseBestResponse_eq_ite_switchingCurve (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (τ : ℝ) {ρ : ℝ} (ha₀ : 0 < a 0) (hρ : 0 < ρ) (y : Fin 2 → ℝ) :
    P.nonDiffuseBestResponse a τ ρ y =
      if y 0 ≤ P.switchingCurve a τ ρ (y 1) then task1 else task2 := by
  rw [nonDiffuseBestResponse_def]
  exact if_congr (P.switchingFunG_nonneg_iff τ ha₀ hρ (y 0) (y 1)) rfl rfl

/-! ### Section 4: Implicit Differentiation and Strict Monotonicity of the Switching Curve -/

/-- Explicit formula for the partial derivative `(∂G / ∂ξ)(ξ, y_2)`. -/
def partialDerivXiSwitchingFunG (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ)
    (ξ y₂ : ℝ) : ℝ :=
  (-a 0 * P.posteriorShrinkage 0 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
    (∫ w, Real.exp
      (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
        P.homogNoiseScale a - w) ^ 2) / 2)
      ∂gaussianReal 0 (P.homogPosteriorVar a)) -
    (ρ / 2) * P.posteriorShrinkage 0

theorem partialDerivXiSwitchingFunG_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    P.partialDerivXiSwitchingFunG a τ ρ ξ y₂ =
      (-a 0 * P.posteriorShrinkage 0 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
        (∫ w, Real.exp
          (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
            P.homogNoiseScale a - w) ^ 2) / 2)
          ∂gaussianReal 0 (P.homogPosteriorVar a)) -
        (ρ / 2) * P.posteriorShrinkage 0 := (rfl)

/-- Explicit formula for the partial derivative `(∂G / ∂y_2)(ξ, y_2)`. -/
def partialDerivY2SwitchingFunG (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ)
    (ξ y₂ : ℝ) : ℝ :=
  (-a 1 * P.posteriorShrinkage 1 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
    (∫ w, Real.exp
      (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
        P.homogNoiseScale a - w) ^ 2) / 2)
      ∂gaussianReal 0 (P.homogPosteriorVar a)) +
    (ρ / 2) * P.posteriorShrinkage 1

theorem partialDerivY2SwitchingFunG_def (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    P.partialDerivY2SwitchingFunG a τ ρ ξ y₂ =
      (-a 1 * P.posteriorShrinkage 1 / √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2))) *
        (∫ w, Real.exp
          (-(((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
            P.homogNoiseScale a - w) ^ 2) / 2)
          ∂gaussianReal 0 (P.homogPosteriorVar a)) +
        (ρ / 2) * P.posteriorShrinkage 1 := (rfl)

/-- `G(ξ, y_2)` has derivative `partialDerivXiSwitchingFunG` with respect to `ξ`. -/
theorem hasDerivAt_switchingFunG_xi (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    HasDerivAt (fun x ↦ P.switchingFunG a τ ρ x y₂)
      (P.partialDerivXiSwitchingFunG a τ ρ ξ y₂) ξ := by
  rw [show (fun x ↦ P.switchingFunG a τ ρ x y₂) =
      fun x ↦ P.switchingFunG1 a τ x y₂ - P.switchingFunG2 ρ x y₂
    from funext fun x ↦ P.switchingFunG_def a τ ρ x y₂, partialDerivXiSwitchingFunG_def]
  exact (P.hasDerivAt_switchingFunG1_xi a τ ξ y₂).sub (P.hasDerivAt_switchingFunG2_xi ρ ξ y₂)

/-- `G(ξ, y_2)` has derivative `partialDerivY2SwitchingFunG` with respect to `y_2`. -/
theorem hasDerivAt_switchingFunG_y2 (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    HasDerivAt (fun y ↦ P.switchingFunG a τ ρ ξ y)
      (P.partialDerivY2SwitchingFunG a τ ρ ξ y₂) y₂ := by
  rw [show (fun y ↦ P.switchingFunG a τ ρ ξ y) =
      fun y ↦ P.switchingFunG1 a τ ξ y - P.switchingFunG2 ρ ξ y
    from funext fun y ↦ P.switchingFunG_def a τ ρ ξ y]
  refine ((P.hasDerivAt_switchingFunG1_y2 a τ ξ y₂).sub
    (P.hasDerivAt_switchingFunG2_y2 ρ ξ y₂)).congr_deriv ?_
  rw [partialDerivY2SwitchingFunG_def]
  ring

theorem deriv_switchingFunG_xi (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    deriv (fun x ↦ P.switchingFunG a τ ρ x y₂) ξ =
      P.partialDerivXiSwitchingFunG a τ ρ ξ y₂ :=
  (P.hasDerivAt_switchingFunG_xi a τ ρ ξ y₂).deriv

theorem deriv_switchingFunG_y2 (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ ξ y₂ : ℝ) :
    deriv (fun y ↦ P.switchingFunG a τ ρ ξ y) y₂ =
      P.partialDerivY2SwitchingFunG a τ ρ ξ y₂ :=
  (P.hasDerivAt_switchingFunG_y2 a τ ρ ξ y₂).deriv

/-- When `0 < a 0` and `0 < ρ`, `(∂G / ∂ξ)(ξ, y_2) < 0` for all `(ξ, y_2)`. -/
theorem partialDeriv_xi_switchingFunG_neg (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ξ y₂ : ℝ) :
    deriv (fun x ↦ P.switchingFunG a τ ρ x y₂) ξ < 0 := by
  rw [deriv_switchingFunG_xi, partialDerivXiSwitchingFunG_def]
  have hd₀ : 0 < P.posteriorShrinkage 0 := P.posteriorShrinkage_pos 0
  have hsq : 0 < (a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos ha₀ (P.hα 0))) (sq_nonneg _)
  have hdenom : 0 < √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) hsq)
  have hint := integral_exp_neg_sq_div_two_gaussianReal_pos
    ((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
      P.homogNoiseScale a) (P.homogPosteriorVar a)
  have hnum : -a 0 * P.posteriorShrinkage 0 < 0 := by
    rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos ha₀ hd₀)
  have hterm1 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hdenom) hint
  have hterm2 : 0 < (ρ / 2) * P.posteriorShrinkage 0 := mul_pos (div_pos hρ zero_lt_two) hd₀
  linarith

/-- When `0 < a 0`, `a 1 < 0`, and `0 < ρ`, `(∂G / ∂y_2)(ξ, y_2) > 0` for all `(ξ, y_2)`. -/
theorem partialDeriv_y2_switchingFunG_pos (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ξ y₂ : ℝ) :
    0 < deriv (fun y ↦ P.switchingFunG a τ ρ ξ y) y₂ := by
  rw [deriv_switchingFunG_y2, partialDerivY2SwitchingFunG_def]
  have hd₁ : 0 < P.posteriorShrinkage 1 := P.posteriorShrinkage_pos 1
  have hsq : 0 < (a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos ha₀ (P.hα 0))) (sq_nonneg _)
  have hdenom : 0 < √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) hsq)
  have hint := integral_exp_neg_sq_div_two_gaussianReal_pos
    ((τ - a 0 * P.posteriorShrinkage 0 * ξ - a 1 * P.posteriorShrinkage 1 * y₂) /
      P.homogNoiseScale a) (P.homogPosteriorVar a)
  have hnum : 0 < -a 1 * P.posteriorShrinkage 1 := mul_pos (neg_pos.mpr ha₁) hd₁
  have hterm1 := mul_pos (div_pos hnum hdenom) hint
  have hterm2 : 0 < (ρ / 2) * P.posteriorShrinkage 1 := mul_pos (div_pos hρ zero_lt_two) hd₁
  linarith

/-- When `0 < a 0`, `a 1 < 0`, and `0 < ρ`, `G(ξ, y_2)` is strictly increasing in `y_2`. -/
theorem strictMono_switchingFunG_y2 (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ξ : ℝ) :
    StrictMono (fun y₂ ↦ P.switchingFunG a τ ρ ξ y₂) := by
  intro y₁ y₂ hy
  dsimp only
  have hd₁ : 0 < P.posteriorShrinkage 1 := P.posteriorShrinkage_pos 1
  have hG1 : P.switchingFunG1 a τ ξ y₁ < P.switchingFunG1 a τ ξ y₂ := by
    simp only [switchingFunG1_eq_stdNormalCdf]
    apply strictMono_stdNormalCdf
    have hs : 0 < P.homogNoiseScale a := P.homogNoiseScale_pos_of_pos ha₀
    have hv : 0 < √(1 + (P.homogPosteriorVar a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hmul : 0 < (-a 1) * P.posteriorShrinkage 1 * (y₂ - y₁) :=
      mul_pos (mul_pos (neg_pos.mpr ha₁) hd₁) (sub_pos.mpr hy)
    refine div_lt_div_of_pos_right (div_lt_div_of_pos_right ?_ hs) hv
    linarith
  have hG2 : P.switchingFunG2 ρ ξ y₂ < P.switchingFunG2 ρ ξ y₁ := by
    simp only [switchingFunG2_def]
    have hmul : 0 < (ρ / 2) * (P.posteriorShrinkage 1 * (y₂ - y₁)) :=
      mul_pos (div_pos hρ zero_lt_two) (mul_pos hd₁ (sub_pos.mpr hy))
    linarith
  rw [switchingFunG_def, switchingFunG_def]
  linarith

/-- If `a 0 > 0`, `a 1 < 0`, and `ρ > 0`, the best-response switching curve `g(y_2)` is strictly
increasing on `ℝ`. -/
theorem strictMono_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono (P.switchingCurve a τ ρ) := by
  intro y₁ y₂ hy
  rw [← P.switchingFunG_pos_iff τ ha₀ hρ (P.switchingCurve a τ ρ y₁) y₂,
    ← P.switchingFunG_switchingCurve τ ha₀ hρ y₁]
  exact P.strictMono_switchingFunG_y2 ha₀ ha₁ τ hρ (P.switchingCurve a τ ρ y₁) hy

/-- If `a 0 > 0`, `a 1 < 0`, and `ρ > 0`, the best-response switching curve `g(y_2)` is monotone
increasing on `ℝ`. -/
theorem monotone_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Monotone (P.switchingCurve a τ ρ) :=
  (P.strictMono_switchingCurve ha₀ ha₁ τ hρ).monotone

/-- When `0 < a 0` and `0 < ρ`, the best-response switching curve `g(y_2)` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (P.switchingCurve a τ ρ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlo : 0 < P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀ - ε) y₀ := by
    rw [P.switchingFunG_pos_iff τ ha₀ hρ]; linarith
  have hhi : P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀ + ε) y₀ < 0 := by
    rw [P.switchingFunG_neg_iff τ ha₀ hρ]; linarith
  have hev_lo : ∀ᶠ y in 𝓝 y₀, 0 < P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀ - ε) y :=
    (P.continuous_switchingFunG_y2 a τ ρ _).tendsto y₀ (Ioi_mem_nhds hlo)
  have hev_hi : ∀ᶠ y in 𝓝 y₀, P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀ + ε) y < 0 :=
    (P.continuous_switchingFunG_y2 a τ ρ _).tendsto y₀ (Iio_mem_nhds hhi)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_lo.and hev_hi)
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  obtain ⟨hy_lo, hy_hi⟩ := hδ hy
  rw [P.switchingFunG_pos_iff τ ha₀ hρ] at hy_lo
  rw [P.switchingFunG_neg_iff τ ha₀ hρ] at hy_hi
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Implicit differentiation formula for the best-response switching curve `g`:
`g'(y_2) = - (∂G / ∂y_2)(g(y_2), y_2) / (∂G / ∂ξ)(g(y_2), y_2)`. -/
theorem hasDerivAt_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₀ : ℝ) :
    HasDerivAt (P.switchingCurve a τ ρ)
      (- deriv (fun y ↦ P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀) y) y₀ /
        deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (P.switchingCurve a τ ρ y₀)) y₀ := by
  let g : ℝ → ℝ := P.switchingCurve a τ ρ
  let I : ℝ → ℝ := fun m ↦ ∫ w, stdNormalCdf (m - w) ∂gaussianReal 0 (P.homogPosteriorVar a)
  let I'_val : ℝ → ℝ := fun m ↦
    (√(2 * π))⁻¹ * ∫ w, Real.exp (-((m - w) ^ 2) / 2) ∂gaussianReal 0 (P.homogPosteriorVar a)
  have hI_deriv : ∀ m, HasDerivAt I (I'_val m) m :=
    fun m ↦ hasDerivAt_integral_stdNormalCdf_sub m (P.homogPosteriorVar a)
  let A : ℝ := -a 0 * P.posteriorShrinkage 0 / P.homogNoiseScale a
  let B : ℝ := -a 1 * P.posteriorShrinkage 1 / P.homogNoiseScale a
  let C : ℝ := τ / P.homogNoiseScale a
  let D : ℝ := (ρ / 2) * P.posteriorShrinkage 0
  let E : ℝ := -(ρ / 2) * P.posteriorShrinkage 1
  let u : ℝ → ℝ := fun y ↦ A * g y + B * y + C
  have hu_eq : ∀ y,
      (τ - a 0 * P.posteriorShrinkage 0 * g y - a 1 * P.posteriorShrinkage 1 * y) /
        P.homogNoiseScale a = u y := fun y ↦ by dsimp [u, A, B, C]; ring
  have hI_eq : ∀ y, I (u y) = P.switchingFunG2 ρ (g y) y := fun y ↦ by
    have h1 := P.switchingFunG1_switchingCurve_eq_switchingFunG2 τ ha₀ hρ y
    rw [P.switchingFunG1_def] at h1
    simpa only [I, g, hu_eq y] using h1
  have hI_sub : ∀ y, I (u y) - I (u y₀) = D * (g y - g y₀) + E * (y - y₀) := fun y ↦ by
    rw [hI_eq y, hI_eq y₀, P.switchingFunG2_def, P.switchingFunG2_def]; dsimp [D, E]; ring
  have hu_sub : ∀ y, u y - u y₀ = A * (g y - g y₀) + B * (y - y₀) := fun y ↦ by dsimp [u]; ring
  have hdslope : ∀ y,
      (D - A * dslope I (u y₀) (u y)) * (g y - g y₀) =
        (B * dslope I (u y₀) (u y) - E) * (y - y₀) := fun y ↦ by
    have h1 : (u y - u y₀) * dslope I (u y₀) (u y) = I (u y) - I (u y₀) :=
      sub_smul_dslope I (u y₀) (u y)
    rw [hu_sub y, hI_sub y] at h1
    linarith
  have hdslope_cont : ContinuousAt (dslope I (u y₀)) (u y₀) :=
    continuousAt_dslope_same.mpr (hI_deriv (u y₀)).differentiableAt
  have hu_cont : Continuous u := by
    have hg_cont : Continuous g := P.continuous_switchingCurve ha₀ τ hρ
    fun_prop
  have hq_tendsto : Tendsto (fun y ↦ dslope I (u y₀) (u y)) (𝓝 y₀) (𝓝 (I'_val (u y₀))) := by
    have h1 : dslope I (u y₀) (u y₀) = I'_val (u y₀) := by
      rw [dslope_same, (hI_deriv (u y₀)).deriv]
    exact h1 ▸ hdslope_cont.tendsto.comp (hu_cont.tendsto y₀)
  have hscale : √(2 * π) * P.homogNoiseScale a =
      √(2 * π * ((a 0 * P.α 0) ^ 2 + (a 1 * P.α 1) ^ 2)) := by
    rw [homogNoiseScale_def, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hA_I' : A * I'_val (u y₀) - D =
      deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (g y₀) := by
    rw [deriv_switchingFunG_xi, partialDerivXiSwitchingFunG_def]
    dsimp [A, D, I'_val]; rw [← hu_eq y₀, ← hscale]; ring
  have hB_I' : B * I'_val (u y₀) - E =
      deriv (fun y ↦ P.switchingFunG a τ ρ (g y₀) y) y₀ := by
    rw [deriv_switchingFunG_y2, partialDerivY2SwitchingFunG_def]
    dsimp [B, E, I'_val]; rw [← hu_eq y₀, ← hscale]; ring
  have hdenom_neg : deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (g y₀) < 0 :=
    P.partialDeriv_xi_switchingFunG_neg ha₀ τ hρ (g y₀) y₀
  have hdenom_pos : 0 < D - A * I'_val (u y₀) := by linarith
  have hquot_tendsto : Tendsto
      (fun y ↦ (B * dslope I (u y₀) (u y) - E) / (D - A * dslope I (u y₀) (u y))) (𝓝 y₀)
      (𝓝 (- deriv (fun y ↦ P.switchingFunG a τ ρ (g y₀) y) y₀ /
        deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (g y₀))) := by
    have hdiv := ((hq_tendsto.const_mul B).sub_const E).div
      ((hq_tendsto.const_mul A).const_sub D) hdenom_pos.ne'
    have htarget : (B * I'_val (u y₀) - E) / (D - A * I'_val (u y₀)) =
        - deriv (fun y ↦ P.switchingFunG a τ ρ (g y₀) y) y₀ /
          deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (g y₀) := by
      rw [← hA_I', ← hB_I', ← neg_sub D (A * I'_val (u y₀)), div_neg, neg_div, neg_neg]
    rwa [htarget] at hdiv
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hquot_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev_pos : ∀ᶠ y in 𝓝[≠] y₀, 0 < D - A * dslope I (u y₀) (u y) :=
    ((hq_tendsto.const_mul A).const_sub D).mono_left nhdsWithin_le_nhds (Ioi_mem_nhds hdenom_pos)
  filter_upwards [hev_pos, self_mem_nhdsWithin] with y hy_pos hy_ne
  dsimp [slope]
  rw [inv_mul_eq_div, div_eq_div_iff hy_pos.ne' (sub_ne_zero.mpr hy_ne)]
  linarith [hdslope y]

/-- Closed-form expression for `deriv (P.switchingCurve a τ ρ) y₀` via implicit differentiation. -/
theorem deriv_switchingCurve (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₀ : ℝ) :
    deriv (P.switchingCurve a τ ρ) y₀ =
      - deriv (fun y ↦ P.switchingFunG a τ ρ (P.switchingCurve a τ ρ y₀) y) y₀ /
        deriv (fun ξ ↦ P.switchingFunG a τ ρ ξ y₀) (P.switchingCurve a τ ρ y₀) :=
  (P.hasDerivAt_switchingCurve ha₀ τ hρ y₀).deriv

/-- When `0 < a 0`, `a 1 < 0`, and `0 < ρ`, the derivative `g'(y_2)` of the best-response
switching curve is strictly positive at every `y_2 : ℝ`. -/
theorem deriv_switchingCurve_pos (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0)
    (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₀ : ℝ) :
    0 < deriv (P.switchingCurve a τ ρ) y₀ := by
  rw [P.deriv_switchingCurve ha₀ τ hρ y₀]
  have hxi := P.partialDeriv_xi_switchingFunG_neg ha₀ τ hρ (P.switchingCurve a τ ρ y₀) y₀
  have hy2 := P.partialDeriv_y2_switchingFunG_pos ha₀ ha₁ τ hρ (P.switchingCurve a τ ρ y₀) y₀
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hy2) hxi

end GaussianGameParams

/-! ### Section 5: Expected-Payoff Optimality Bridges and Regular-Network Corollaries -/

/-- The non-diffuse best-response policy `P.nonDiffuseBestResponse a τ ρ` is measurable. -/
@[fun_prop]
theorem measurable_nonDiffuseBestResponse (P : GaussianGameParams) (a : Fin 2 → ℝ) (τ ρ : ℝ) :
    Measurable (P.nonDiffuseBestResponse a τ ρ) := by
  have hfun : P.nonDiffuseBestResponse a τ ρ = fun y : Fin 2 → ℝ ↦
      if 0 ≤ P.affineBelief a τ y - 1 / 2 -
          (ρ / 2) * (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1)
      then task1 else task2 := by
    funext y
    rw [GaussianGameParams.nonDiffuseBestResponse_def,
      P.switchingFunG_eq_affineBelief_sub a τ ρ (y 0) (y 1)]
    have hy : ![y 0, y 1] = y := by ext t; fin_cases t <;> rfl
    rw [hy]
  rw [hfun]
  refine Measurable.ite (measurableSet_le measurable_const ?_) measurable_const measurable_const
  exact ((measurable_affineBelief P a τ).sub measurable_const).sub
    (measurable_const.mul ((measurable_const.mul (measurable_pi_apply 0)).sub
      (measurable_const.mul (measurable_pi_apply 1))))

/-- On any `K`-regular graph with `0 < K`, `P.nonDiffuseBestResponse a τ (graphDensity N K)`
coincides identically with `affineBestResponse G P i (fun _ ↦ a) (fun _ ↦ τ)`. -/
theorem nonDiffuseBestResponse_eq_affineBestResponse {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) (a : Fin 2 → ℝ) (τ : ℝ) :
    P.nonDiffuseBestResponse a τ (graphDensity N K) =
      affineBestResponse G P i (fun _ ↦ a) (fun _ ↦ τ) := by
  funext y
  rw [GaussianGameParams.nonDiffuseBestResponse_def, affineBestResponse_def,
    P.switchingFunG_eq_affineBelief_sub]
  have hy : ![y 0, y 1] = y := by ext t; fin_cases t <;> rfl
  rw [hy]
  have hiff :
      0 ≤ P.affineBelief a τ y - 1 / 2 -
          (graphDensity N K / 2) *
            (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1) ↔
        condExpectedUtilityTask2 G i (fun _ ↦ P.affineBelief a τ y)
            (fun t ↦ P.posteriorMean t (y t)) ≤
          condExpectedUtilityTask1 G i (fun _ ↦ P.affineBelief a τ y)
            (fun t ↦ P.posteriorMean t (y t)) := by
    rw [bestResponse_regular_homogeneous_iff G hreg hK P i a τ y]
    constructor <;> intro h <;> linarith
  exact if_congr hiff rfl rfl

/-- Exact optimality of `P.nonDiffuseBestResponse a τ (graphDensity N K)` in `expectedPayoff`
against a homogeneous affine strategy profile on a `K`-regular graph with `0 < K` and `a ≠ 0`. -/
theorem expectedPayoff_le_nonDiffuseBestResponse {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) {a : Fin 2 → ℝ} (ha : a ≠ 0) (τ : ℝ)
    {γ_i : Policy} (hγ_i : Measurable γ_i) :
    expectedPayoff G P i γ_i (fun _ ↦ affineStrategy a τ) ≤
      expectedPayoff G P i (P.nonDiffuseBestResponse a τ (graphDensity N K))
        (fun _ ↦ affineStrategy a τ) := by
  rw [nonDiffuseBestResponse_eq_affineBestResponse G hreg hK P i a τ]
  exact expectedPayoff_le_affineBestResponse G P i (fun _ _ ↦ ha) (fun _ ↦ τ) hγ_i

/-- Bridge identifying `P.nonDiffuseBestResponse a τ (graphDensity N K)` as a constrained best
response in `GameTheory.IsBestResponseOn` over measurable policies. -/
theorem isBestResponseOn_nonDiffuseBestResponse {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) {a : Fin 2 → ℝ} (ha : a ≠ 0) (τ : ℝ) :
    GameTheory.IsBestResponseOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
      (fun k Γ' ↦ expectedPayoff G P k (Γ' k) Γ') i
      (fun _ ↦ affineStrategy a τ) (P.nonDiffuseBestResponse a τ (graphDensity N K)) := by
  rw [nonDiffuseBestResponse_eq_affineBestResponse G hreg hK P i a τ]
  exact isBestResponseOn_affineBestResponse G P i (fun _ _ ↦ ha) (fun _ ↦ τ)

private theorem ite_switchingCurve_eq_nonDiffuseBestResponse {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) :
    (fun y : Fin 2 → ℝ ↦
        if y 0 ≤ P.switchingCurve a τ (graphDensity N K) (y 1) then task1 else task2) =
      P.nonDiffuseBestResponse a τ (graphDensity N K) :=
  funext fun y ↦
    (P.nonDiffuseBestResponse_eq_ite_switchingCurve τ ha₀ (graphDensity_pos hN hK) y).symm

/-- Exact optimality in `expectedPayoff` of the switching-curve threshold policy
`y ↦ if y 0 ≤ P.switchingCurve a τ (graphDensity N K) (y 1) then task1 else task2` against a
homogeneous affine strategy profile on a `K`-regular graph when `0 < K` and `0 < a 0`. -/
theorem expectedPayoff_le_switchingCurve {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ)
    {γ_i : Policy} (hγ_i : Measurable γ_i) :
    expectedPayoff G P i γ_i (fun _ ↦ affineStrategy a τ) ≤
      expectedPayoff G P i
        (fun y ↦ if y 0 ≤ P.switchingCurve a τ (graphDensity N K) (y 1) then task1 else task2)
        (fun _ ↦ affineStrategy a τ) := by
  rw [ite_switchingCurve_eq_nonDiffuseBestResponse (Fin.pos i) hK P ha₀ τ]
  exact expectedPayoff_le_nonDiffuseBestResponse G hreg hK P i
    (fun h ↦ ha₀.ne' (congrFun h 0)) τ hγ_i

/-- Bridge identifying the switching-curve threshold policy
`fun y ↦ if y 0 ≤ P.switchingCurve a τ (graphDensity N K) (y 1) then task1 else task2` as a
constrained best response in `GameTheory.IsBestResponseOn` over measurable policies. -/
theorem isBestResponseOn_switchingCurve {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) :
    GameTheory.IsBestResponseOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
      (fun k Γ' ↦ expectedPayoff G P k (Γ' k) Γ') i
      (fun _ ↦ affineStrategy a τ)
      (fun y ↦ if y 0 ≤ P.switchingCurve a τ (graphDensity N K) (y 1) then task1 else task2) := by
  rw [ite_switchingCurve_eq_nonDiffuseBestResponse (Fin.pos i) hK P ha₀ τ]
  exact isBestResponseOn_nonDiffuseBestResponse G hreg hK P i (fun h ↦ ha₀.ne' (congrFun h 0)) τ

/-- Regular-network corollary: on any `K`-regular graph `G` on `N` agents with `0 < N` and
`0 < K`, when `0 < a 0` and `a 1 < 0`, the best-response switching curve at the graph density
`G.degree ⟨0, hN⟩ / N` is strictly increasing on `ℝ`. -/
theorem strictMono_switchingCurve_of_isRegularOfDegree {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hN : 0 < N) (hK : 0 < K)
    (P : GaussianGameParams) {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (ha₁ : a 1 < 0) (τ : ℝ) :
    StrictMono (P.switchingCurve a τ (graphDensity N (G.degree ⟨0, hN⟩))) := by
  rw [hreg ⟨0, hN⟩]
  exact P.strictMono_switchingCurve ha₀ ha₁ τ (graphDensity_pos hN hK)

/-- Connected regular-network corollary: on any connected `K`-regular graph `G` with `1 < N`,
when `0 < a 0` and `a 1 < 0`, the best-response switching curve at density `graphDensity N K` is
strictly increasing on `ℝ`. -/
theorem strictMono_switchingCurve_of_connected_regular {N K : ℕ} (hN : 1 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    (hreg : G.IsRegularOfDegree K) (P : GaussianGameParams) {a : Fin 2 → ℝ}
    (ha₀ : 0 < a 0) (ha₁ : a 1 < 0) (τ : ℝ) :
    StrictMono (P.switchingCurve a τ (graphDensity N K)) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have hK : 0 < K := by
    rw [← hreg ⟨0, hN0⟩]
    exact degree_pos_of_connected hN hG ⟨0, hN0⟩
  exact P.strictMono_switchingCurve ha₀ ha₁ τ (graphDensity_pos hN0 hK)

end Papers.arxiv_2212_10968
