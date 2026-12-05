module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v1), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07029.TwoCluster
public import Papers.arxiv_2212_07029.GeneralModel
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.Real.CardanoCubic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absent or Fixed-Green Holling Lanchester–Kuramoto Model

This module formalizes Section 3 ("Absent or fixed Green") of the supplementary material of
`arXiv:2212.07029v1` under standard Lean axioms, covering the reduced Holling two-population
resource-decision ODE system, its specialisation from the general hybrid Lanchester–Kuramoto
framework and fixed-Green rescaling equivalence, boundary and interior cubic equilibria via
complex and real Cardano formulas, exact $3 \times 3$ Fréchet Jacobian and eigenvalue stability
criteria, nonlinear Poincaré–Lyapunov local exponential stability of the Red-victory equilibrium,
and concrete counterexamples for two typographical discrepancies in the supplementary formulas.

## Main declarations

* **Absent/fixed-Green Holling system and reductions**:
  `absentGreenPop₁RHS`, `absentGreenPop₁RHS_def`, `absentGreenPop₂RHS`, `absentGreenPop₂RHS_def`,
  `absentGreenSyncPop₁RHS`, `absentGreenSyncPop₂RHS`, `generalLanchesterRHS_absentGreen_zero`,
  `generalLanchesterRHS_absentGreen_one`, `absentGreenSyncPop₁RHS_of_sync`,
  `absentGreenSyncPop₂RHS_of_sync`, `fixedGreenEffectiveBeta₁`, `fixedGreenEffectiveBeta₁_def`,
  `fixedGreenEffectiveBeta₁_zero`, `fixedGreenEffectiveBeta₁_mem_Icc`, `absentGreenVecField`,
  `absentGreenVecField_def`, `absentGreenPop₂RHS_fixedGreen_rescaling`, and
  `absentGreenVecField_fixedGreen_rescaling`.
* **Boundary equilibria, interior cubic, and Cardano roots**:
  `absentGreenE₁`, `absentGreenE₂`, `absentGreenVecField_E₁_eq_zero`,
  `absentGreenVecField_E₂_eq_zero`, `absentGreenVecField_E₁_centroidFixedPoint_eq_zero`,
  `absentGreenVecField_E₂_centroidFixedPoint_eq_zero`, `beta₂Tilde`, `deltaFactor`,
  `deltaFactor_mem_Icc`, `deltaFactor_pos`, `deltaFactor_ne_zero`, `absentGreenP₁FromP₂`,
  `absentGreenCubicC₃`, `absentGreenF₁`, `absentGreenCubicC₂`, `absentGreenCubicC₁`,
  `absentGreenCubicC₀`, `absentGreenCubicEval`, `absentGreen_interior_eq_zero_iff_cubic`,
  `absentGreenXi`, `absentGreenF₂`, `absentGreenChi`, `absentGreen_D0_eq_F₂`,
  `absentGreen_D1_eq_neg_chi`, `absentGreen_repaired_F3_bracket_eq_F₂`,
  `absentGreenPrintedF3Bracket`, `printed_F3_bracket_sub_F₂`, `fp₃Complex`, `fp₄Complex`,
  `fp₅Complex`, `absentGreenCubic_complex_factorization`, `absentGreenCubic_eval_fp₃Complex`,
  `absentGreenCubic_eval_fp₄Complex`, `absentGreenCubic_eval_fp₅Complex`,
  `absentGreenCardanoRealRoot`, `absentGreenCubicEval_eq_depressedCubic`,
  `absentGreenCubicEval_cardanoRealRoot`, `absentGreenCubicEval_eq_zero_iff_cardanoRealRoot`,
  `absentGreenCardanoRealRoot_eq_closedForm`, and `printed_F3_missing_delta_discrepancy`.
* **Jacobian, eigenvalues, instability of `E₁`, local exponential stability of `E₂`, and witness**:
  `absentGreenJacobian`, `hasFDerivAt_absentGreenVecField`, `charpoly_absentGreenJacobian_E₁`,
  `charpoly_absentGreenJacobian_E₂`, `isHurwitzStable_absentGreen_E₁_iff`,
  `not_isHurwitzStable_absentGreen_E₁`, `absentGreenExtinctionThreshold`,
  `isHurwitzStable_absentGreen_E₂_iff`, `cos_pos_iff_exists_int_Ioo`,
  `isHurwitzStable_absentGreen_E₂_iff_open_interval`,
  `printed_absentGreen_E₂_period_pi_discrepancy`, `exists_ball_localExpDecay_absentGreen_E₂`, and
  `supplement3_benchmark_witness`.

## Source correspondence

* `supplement.tex` (arXiv:2212.07029v1), Section 3:
  * `\eqref{eq:ecomodel}`–`\eqref{eq:ecomodelapprox}` (lines 316–328): `absentGreenPop₁RHS`,
    `absentGreenPop₂RHS`, `absentGreenSyncPop₁RHS`, `absentGreenSyncPop₂RHS`,
    `fixedGreenEffectiveBeta₁`, `absentGreenVecField`.
  * `\eqref{eq:analyticalFP}`–`\eqref{eq:F3}` and back-substitution (lines 332–360):
    `absentGreenE₁`, `absentGreenE₂`, `beta₂Tilde`, `deltaFactor`, `absentGreenP₁FromP₂`,
    `absentGreenCubicEval`, `absentGreen_interior_eq_zero_iff_cubic`, `absentGreenF₁`,
    `absentGreenF₂`, `absentGreenXi`, `absentGreenChi`, `fp₃Complex`, `fp₄Complex`, `fp₅Complex`,
    `absentGreenCubic_complex_factorization`, `absentGreenCardanoRealRoot`,
    `absentGreenCubicEval_cardanoRealRoot`, `absentGreenCubicEval_eq_zero_iff_cardanoRealRoot`.
  * Jacobian display, `\eqref{eq:ecoeigenvalues}`, stability inequalities, extinction threshold
    $P_D = 10^{-4}$, and parameterisation (lines 373–412): `absentGreenJacobian`,
    `hasFDerivAt_absentGreenVecField`, `charpoly_absentGreenJacobian_E₁`,
    `charpoly_absentGreenJacobian_E₂`, `not_isHurwitzStable_absentGreen_E₁`,
    `absentGreenExtinctionThreshold`, `isHurwitzStable_absentGreen_E₂_iff`,
    `exists_ball_localExpDecay_absentGreen_E₂`, and `supplement3_benchmark_witness`.

## Formalization notes

* In `arXiv:2212.07029v1`, `supplement.tex` Section 3, Eq. `\eqref{eq:F3}` (line 344), the
  bracket inside the radical of $F_3$ prints $(r_2 - \beta_1)$ instead of $(r_2 - \beta_1 \delta)$.
  `printed_F3_bracket_sub_F₂` establishes the exact discrepancy
  $3 \alpha^2 \beta_1^2 r_1^2 r_2 \tau (\delta - 1)$, `absentGreen_repaired_F3_bracket_eq_F₂`
  verifies the repaired identity, and `printed_F3_missing_delta_discrepancy` exhibits the failure
  at the Section 3 benchmark parameters with $\Delta = \pi / 2$.
* In `arXiv:2212.07029v1`, `supplement.tex` Section 3, line 401, the cosine-positivity condition
  for stability of $E_2$ prints closed intervals of period $\pi$,
  $-\frac{\pi}{2} + \pi k \le \psi + \Delta^* \le \frac{\pi}{2} + \pi k$, whereas
  $\cos(\psi + \Delta^*) > 0$ holds on open intervals of period $2\pi$
  (`isHurwitzStable_absentGreen_E₂_iff_open_interval`). The witness theorem
  `printed_absentGreen_E₂_period_pi_discrepancy` exhibits genuine equilibria at $k = 1$
  ($\psi + \Delta^* = \pi$) and at the boundary $k = 0$ ($\psi + \Delta^* = \pi / 2$) where the
  printed inequalities hold while $E_2$ is not Hurwitz stable.
-/

public section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2212_07029

/-! ### 1. Absent/Fixed-Green Reduced Holling 2-Population Model -/

/-- Synchronised Blue ($P_1$) resource right-hand side in the absent/fixed-Green Holling model:
`r₁ * (α * P₂ / (1 + α * P₂)) * P₁ * (1 - P₁) - β₂ * P₁ * P₂ * (sin (-Δ) + 2) / 2 - x₁ * P₁`. -/
noncomputable def absentGreenPop₁RHS (r₁ α β₂ x₁ P₁ P₂ Δ : ℝ) : ℝ :=
  r₁ * (α * P₂ / (1 + α * P₂)) * P₁ * (1 - P₁) -
    β₂ * P₁ * P₂ * (Real.sin (-Δ) + 2) / 2 - x₁ * P₁

/-- Definitional unfolding of `absentGreenPop₁RHS`. -/
theorem absentGreenPop₁RHS_def (r₁ α β₂ x₁ P₁ P₂ Δ : ℝ) :
    absentGreenPop₁RHS r₁ α β₂ x₁ P₁ P₂ Δ =
      r₁ * (α * P₂ / (1 + α * P₂)) * P₁ * (1 - P₁) -
        β₂ * P₁ * P₂ * (Real.sin (-Δ) + 2) / 2 - x₁ * P₁ := by rfl

/-- Synchronised Red ($P_2$) resource right-hand side in the absent/fixed-Green Holling model:
`r₂ * P₂ * (1 - P₂) - (β₁ * P₂ / (1 + τ * β₁ * P₂)) * P₁ * (sin Δ + 2) / 2`. -/
noncomputable def absentGreenPop₂RHS (r₂ β₁ τ P₁ P₂ Δ : ℝ) : ℝ :=
  r₂ * P₂ * (1 - P₂) - (β₁ * P₂ / (1 + τ * β₁ * P₂)) * P₁ * (Real.sin Δ + 2) / 2

/-- Definitional unfolding of `absentGreenPop₂RHS`. -/
theorem absentGreenPop₂RHS_def (r₂ β₁ τ P₁ P₂ Δ : ℝ) :
    absentGreenPop₂RHS r₂ β₁ τ P₁ P₂ Δ =
      r₂ * P₂ * (1 - P₂) - (β₁ * P₂ / (1 + τ * β₁ * P₂)) * P₁ * (Real.sin Δ + 2) / 2 := by rfl

/-- Full synchronisation-feedback Blue ($P_1$) right-hand side of `\eqref{eq:ecomodel}` with
strategic and tactical order parameters `𝒪_{S₁}` and `𝒪_{T₂}`. -/
noncomputable def absentGreenSyncPop₁RHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ α β₂ x₁ : ℝ) (S₁ T₂ : Finset (V₁ ⊕ V₂)) (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  r₁ * (α * P 1 / (1 + α * P 1)) * P 0 * (1 - P 0) * subsetOrderParam S₁ θ -
    β₂ * P 0 * P 1 * subsetOrderParam T₂ θ *
      (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ) + 2) / 2 - x₁ * P 0

/-- Full synchronisation-feedback Red ($P_2$) right-hand side of `\eqref{eq:ecomodel}` with
strategic and tactical order parameters `𝒪_{S₂}` and `𝒪_{T₁}`. -/
noncomputable def absentGreenSyncPop₂RHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₂ β₁ τ : ℝ) (S₂ T₁ : Finset (V₁ ⊕ V₂)) (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  r₂ * P 1 * (1 - P 1) * subsetOrderParam S₂ θ -
    (β₁ * P 1 / (1 + τ * β₁ * P 1)) * P 0 * subsetOrderParam T₁ θ *
      (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) + 2) / 2

/-- Exact specialisation of `generalLanchesterRHS` at `i = 0` to `absentGreenSyncPop₁RHS`. -/
theorem generalLanchesterRHS_absentGreen_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ r₂ α β₁ β₂ τ x₁ : ℝ) (S₁ S₂ T₁ T₂ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    generalLanchesterRHS
        (fun Q i ↦
          if i = 0 then r₁ * (α * Q 1 / (1 + α * Q 1)) * Q 0 * (1 - Q 0)
          else r₂ * Q 1 * (1 - Q 1))
        (fun Q j i ↦
          if j = 0 ∧ i = 1 then β₁ * Q 1 / (1 + τ * β₁ * Q 1)
          else if j = 1 ∧ i = 0 then β₂ * Q 0 else 0)
        (fun Q i ↦ if i = 0 then x₁ * Q 0 else 0)
        (fun x ↦ x) initiativeFn ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 0 =
      absentGreenSyncPop₁RHS r₁ α β₂ x₁ S₁ T₂ P θ := by
  rw [generalLanchesterRHS_def, absentGreenSyncPop₁RHS, Fin.sum_univ_two]
  simp only [initiativeFn_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, zero_ne_one, and_false, false_and, and_self, ↓reduceIte]
  ring

/-- Exact specialisation of `generalLanchesterRHS` at `i = 1` to `absentGreenSyncPop₂RHS`. -/
theorem generalLanchesterRHS_absentGreen_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ r₂ α β₁ β₂ τ x₁ : ℝ) (S₁ S₂ T₁ T₂ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    generalLanchesterRHS
        (fun Q i ↦
          if i = 0 then r₁ * (α * Q 1 / (1 + α * Q 1)) * Q 0 * (1 - Q 0)
          else r₂ * Q 1 * (1 - Q 1))
        (fun Q j i ↦
          if j = 0 ∧ i = 1 then β₁ * Q 1 / (1 + τ * β₁ * Q 1)
          else if j = 1 ∧ i = 0 then β₂ * Q 0 else 0)
        (fun Q i ↦ if i = 0 then x₁ * Q 0 else 0)
        (fun x ↦ x) initiativeFn ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 1 =
      absentGreenSyncPop₂RHS r₂ β₁ τ S₂ T₁ P θ := by
  rw [generalLanchesterRHS_def, absentGreenSyncPop₂RHS, Fin.sum_univ_two]
  simp only [initiativeFn_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, and_false, false_and, and_self, ↓reduceIte]
  ring

/-- Under full strategic and tactical synchronisation (`𝒪_{S₁} = 1`, `𝒪_{T₂} = 1`),
`absentGreenSyncPop₁RHS` reduces to `absentGreenPop₁RHS` at the centroid difference
`Δ = θbar₁ - θbar₂`. -/
theorem absentGreenSyncPop₁RHS_of_sync {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ α β₂ x₁ : ℝ) {S₁ T₂ : Finset (V₁ ⊕ V₂)} (P : Fin 2 → ℝ) {θ : V₁ ⊕ V₂ → ℝ}
    (hS₁ : subsetOrderParam S₁ θ = 1) (hT₂ : subsetOrderParam T₂ θ = 1) :
    absentGreenSyncPop₁RHS r₁ α β₂ x₁ S₁ T₂ P θ =
      absentGreenPop₁RHS r₁ α β₂ x₁ (P 0) (P 1)
        (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
          finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) := by
  rw [absentGreenSyncPop₁RHS, absentGreenPop₁RHS_def, hS₁, hT₂,
    show finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ =
      -(finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) by ring]
  ring

/-- Under full strategic and tactical synchronisation (`𝒪_{S₂} = 1`, `𝒪_{T₁} = 1`),
`absentGreenSyncPop₂RHS` reduces to `absentGreenPop₂RHS` at the centroid difference
`Δ = θbar₁ - θbar₂`. -/
theorem absentGreenSyncPop₂RHS_of_sync {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₂ β₁ τ : ℝ) {S₂ T₁ : Finset (V₁ ⊕ V₂)} (P : Fin 2 → ℝ) {θ : V₁ ⊕ V₂ → ℝ}
    (hS₂ : subsetOrderParam S₂ θ = 1) (hT₁ : subsetOrderParam T₁ θ = 1) :
    absentGreenSyncPop₂RHS r₂ β₁ τ S₂ T₁ P θ =
      absentGreenPop₂RHS r₂ β₁ τ (P 0) (P 1)
        (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
          finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) := by
  rw [absentGreenSyncPop₂RHS, absentGreenPop₂RHS_def, hS₂, hT₁]; ring

/-- Effective Blue tactical agility `β₁* = (β₁ + β₁^{(\min)} P₃) / (1 + P₃)` when the neutral Green
population is held fixed at `P₃`. -/
noncomputable def fixedGreenEffectiveBeta₁ (β₁ β₁Min P₃ : ℝ) : ℝ :=
  (β₁ + β₁Min * P₃) / (1 + P₃)

/-- Definitional unfolding of `fixedGreenEffectiveBeta₁`. -/
theorem fixedGreenEffectiveBeta₁_def (β₁ β₁Min P₃ : ℝ) :
    fixedGreenEffectiveBeta₁ β₁ β₁Min P₃ = (β₁ + β₁Min * P₃) / (1 + P₃) := by rfl

/-- When Green is absent (`P₃ = 0`), `fixedGreenEffectiveBeta₁` recovers the intrinsic agility `β₁`.
-/
@[simp, grind =]
theorem fixedGreenEffectiveBeta₁_zero (β₁ β₁Min : ℝ) :
    fixedGreenEffectiveBeta₁ β₁ β₁Min 0 = β₁ := by
  simp [fixedGreenEffectiveBeta₁]

/-- For nonnegative Green density `P₃ ≥ 0` and `β₁Min ≤ β₁`, the fixed-Green effective agility
interpolates monotonically in `[β₁Min, β₁]`. -/
theorem fixedGreenEffectiveBeta₁_mem_Icc {β₁ β₁Min P₃ : ℝ} (hβ : β₁Min ≤ β₁) (hP₃ : 0 ≤ P₃) :
    fixedGreenEffectiveBeta₁ β₁ β₁Min P₃ ∈ Set.Icc β₁Min β₁ := by
  have hden : 0 < 1 + P₃ := by linarith
  rw [Set.mem_Icc, fixedGreenEffectiveBeta₁_def, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor <;> nlinarith

/-- Three-dimensional centroid-reduced vector field of the absent/fixed-Green Holling
Lanchester–Kuramoto model on `(P₁, P₂, Δ) : Fin 3 → ℝ`. -/
noncomputable def absentGreenVecField (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![absentGreenPop₁RHS r₁ α β₂ x₁ (x 0) (x 1) (x 2),
    absentGreenPop₂RHS r₂ β₁ τ (x 0) (x 1) (x 2),
    centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1))
      (centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1)) (x 2)]

/-- Definitional unfolding of `absentGreenVecField`. -/
theorem absentGreenVecField_def (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ : ℝ) (x : Fin 3 → ℝ) :
    absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ x =
      ![absentGreenPop₁RHS r₁ α β₂ x₁ (x 0) (x 1) (x 2),
        absentGreenPop₂RHS r₂ β₁ τ (x 0) (x 1) (x 2),
        centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1))
          (centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1)) (x 2)] := by rfl

/-- Fixed-Green rescaling for the Red equation: holding Green fixed at `P₃` in the Holling
functional response with `β₁* = (β₁ + β₁Min * P₃) / (1 + P₃)` yields `absentGreenPop₂RHS` at the
rescaled agility `fixedGreenEffectiveBeta₁ β₁ β₁Min P₃`. -/
theorem absentGreenPop₂RHS_fixedGreen_rescaling (r₂ β₁ β₁Min τ P₁ P₂ P₃ Δ : ℝ) :
    r₂ * P₂ * (1 - P₂) -
        (((β₁ + β₁Min * P₃) / (1 + P₃)) * P₂ /
          (1 + τ * ((β₁ + β₁Min * P₃) / (1 + P₃)) * P₂)) * P₁ * (Real.sin Δ + 2) / 2 =
      absentGreenPop₂RHS r₂ (fixedGreenEffectiveBeta₁ β₁ β₁Min P₃) τ P₁ P₂ Δ := by rfl

/-- Fixed-Green rescaling for the full 3D reduced vector field: fixing Green at `P₃` and rescaling
`β₁ ↦ (β₁ + β₁Min * P₃) / (1 + P₃)` produces the exact same absent-Green vector field. -/
theorem absentGreenVecField_fixedGreen_rescaling
    (r₁ r₂ α β₁ β₁Min β₂ τ x₁ μ γ₁ γ₂ φ ψ P₃ : ℝ) (x : Fin 3 → ℝ) :
    ![absentGreenPop₁RHS r₁ α β₂ x₁ (x 0) (x 1) (x 2),
      r₂ * x 1 * (1 - x 1) -
        (((β₁ + β₁Min * P₃) / (1 + P₃)) * x 1 /
          (1 + τ * ((β₁ + β₁Min * P₃) / (1 + P₃)) * x 1)) * x 0 * (Real.sin (x 2) + 2) / 2,
      centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ (x 0) (x 1))
        (centroidSinCoeff γ₁ γ₂ φ ψ (x 0) (x 1)) (x 2)] =
      absentGreenVecField r₁ r₂ α (fixedGreenEffectiveBeta₁ β₁ β₁Min P₃)
        β₂ τ x₁ μ γ₁ γ₂ φ ψ x := by rfl

/-! ### 2. Boundary Equilibria, Interior Cubic, and Cardano Formulas -/

/-- Boundary equilibrium `E₁ = (0, 0, Δ)` (mutual extinction / Blue victory after withdrawal). -/
def absentGreenE₁ (Δ : ℝ) : Fin 3 → ℝ := ![0, 0, Δ]

/-- Boundary equilibrium `E₂ = (0, 1, Δ)` (Red victory). -/
def absentGreenE₂ (Δ : ℝ) : Fin 3 → ℝ := ![0, 1, Δ]

/-- `E₁ = (0, 0, Δ)` is an equilibrium of `absentGreenVecField` whenever `Δ` is a centroid fixed
point at `(P₁, P₂) = (0, 0)`. -/
theorem absentGreenVecField_E₁_eq_zero (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 0) Δ = 0) :
    absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ (absentGreenE₁ Δ) = 0 := by
  ext i; fin_cases i
  · simp [absentGreenVecField, absentGreenPop₁RHS, absentGreenE₁]
  · simp [absentGreenVecField, absentGreenPop₂RHS, absentGreenE₁]
  · simpa [absentGreenVecField, absentGreenE₁] using hΔ

/-- `E₂ = (0, 1, Δ)` is an equilibrium of `absentGreenVecField` whenever `Δ` is a centroid fixed
point at `(P₁, P₂) = (0, 1)`. -/
theorem absentGreenVecField_E₂_eq_zero (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ Δ : ℝ)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) Δ = 0) :
    absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ (absentGreenE₂ Δ) = 0 := by
  ext i; fin_cases i
  · simp [absentGreenVecField, absentGreenPop₁RHS, absentGreenE₂]
  · simp [absentGreenVecField, absentGreenPop₂RHS, absentGreenE₂]
  · simpa [absentGreenVecField, absentGreenE₂] using hΔ

/-- Instantiation of `absentGreenVecField_E₁_eq_zero` at `centroidFixedPoint μ C S`. -/
theorem absentGreenVecField_E₁_centroidFixedPoint_eq_zero
    (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ : ℝ)
    (hμS : μ ≠ centroidSinCoeff γ₁ γ₂ φ ψ 0 0)
    (hK : 0 ≤ centroidDiscriminant μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 0)) :
    absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ
        (absentGreenE₁ (centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 0)
          (centroidSinCoeff γ₁ γ₂ φ ψ 0 0))) = 0 :=
  absentGreenVecField_E₁_eq_zero r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ _
    (centroidODE_centroidFixedPoint hμS hK)

/-- Instantiation of `absentGreenVecField_E₂_eq_zero` at `centroidFixedPoint μ C S`. -/
theorem absentGreenVecField_E₂_centroidFixedPoint_eq_zero
    (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ : ℝ)
    (hμS : μ ≠ centroidSinCoeff γ₁ γ₂ φ ψ 0 1)
    (hK : 0 ≤ centroidDiscriminant μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1)) :
    absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ
        (absentGreenE₂ (centroidFixedPoint μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
          (centroidSinCoeff γ₁ γ₂ φ ψ 0 1))) = 0 :=
  absentGreenVecField_E₂_eq_zero r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ _
    (centroidODE_centroidFixedPoint hμS hK)

/-- Shorthand `β̃₂ = β₂ * (sin (-Δ) + 2) / 2` from Section 3 of the supplement. -/
noncomputable def beta₂Tilde (β₂ Δ : ℝ) : ℝ := β₂ * (Real.sin (-Δ) + 2) / 2

/-- Shorthand `δ = (sin Δ + 2) / 2` from Section 3 of the supplement. -/
noncomputable def deltaFactor (Δ : ℝ) : ℝ := (Real.sin Δ + 2) / 2

/-- The phase initiative factor `deltaFactor Δ` always lies in `[1 / 2, 3 / 2]`. -/
theorem deltaFactor_mem_Icc (Δ : ℝ) : deltaFactor Δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have h1 := Real.neg_one_le_sin Δ
  have h2 := Real.sin_le_one Δ
  rw [Set.mem_Icc, deltaFactor]; constructor <;> linarith

/-- The phase initiative factor `deltaFactor Δ` is strictly positive for all `Δ : ℝ`. -/
theorem deltaFactor_pos (Δ : ℝ) : 0 < deltaFactor Δ := by linarith [(deltaFactor_mem_Icc Δ).1]

/-- The phase initiative factor `deltaFactor Δ` is nonzero for all `Δ : ℝ`. -/
theorem deltaFactor_ne_zero (Δ : ℝ) : deltaFactor Δ ≠ 0 := (deltaFactor_pos Δ).ne'

/-- Back-substitution formula `P₁* = (r₂ / (β₁ * δ)) * (1 - P₂*) * (1 + τ * β₁ * P₂*)` expressing
Blue equilibrium strength in terms of Red equilibrium strength `P₂*`. -/
noncomputable def absentGreenP₁FromP₂ (r₂ β₁ τ δ P₂ : ℝ) : ℝ :=
  (r₂ / (β₁ * δ)) * (1 - P₂) * (1 + τ * β₁ * P₂)

/-- Leading cubic coefficient `c₃ = α * β₁ * r₁ * r₂ * τ` of the interior Red fixed-point cubic. -/
def absentGreenCubicC₃ (r₁ r₂ α β₁ τ : ℝ) : ℝ := α * β₁ * r₁ * r₂ * τ

/-- Auxiliary polynomial `F₁ = α * (β₁ * δ * β̃₂ + (β₁ * τ - 1) * r₁ * r₂)`. -/
def absentGreenF₁ (r₁ r₂ α β₁ τ β₂t δ : ℝ) : ℝ := α * (β₁ * δ * β₂t + (β₁ * τ - 1) * r₁ * r₂)

/-- Quadratic coefficient `c₂ = -F₁` of the interior Red fixed-point cubic. -/
def absentGreenCubicC₂ (r₁ r₂ α β₁ τ β₂t δ : ℝ) : ℝ := -absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ

/-- Linear coefficient `c₁ = -(β₁ * δ * (x₁ * α + β̃₂) + α * r₁ * (r₂ - β₁ * δ))` of the interior
Red fixed-point cubic. -/
def absentGreenCubicC₁ (r₁ r₂ α β₁ x₁ β₂t δ : ℝ) : ℝ :=
  -(β₁ * δ * (x₁ * α + β₂t) + α * r₁ * (r₂ - β₁ * δ))

/-- Constant term `c₀ = -(β₁ * δ * x₁)` of the interior Red fixed-point cubic. -/
def absentGreenCubicC₀ (β₁ x₁ δ : ℝ) : ℝ := -(β₁ * δ * x₁)

/-- Evaluation of the interior Red fixed-point cubic `c₃ * P₂ ^ 3 + c₂ * P₂ ^ 2 + c₁ * P₂ + c₀`. -/
def absentGreenCubicEval (r₁ r₂ α β₁ τ x₁ β₂t δ P₂ : ℝ) : ℝ :=
  absentGreenCubicC₃ r₁ r₂ α β₁ τ * P₂ ^ 3 +
    absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ * P₂ ^ 2 +
    absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ * P₂ +
    absentGreenCubicC₀ β₁ x₁ δ

/-- **Interior equilibrium equivalence**: for nonzero `P₁`, `P₂`, `β₁`, `1 + α * P₂`, and
`1 + τ * β₁ * P₂`, the resource equations `absentGreenPop₁RHS = 0` and `absentGreenPop₂RHS = 0`
hold simultaneously if and only if `P₁` satisfies the back-substitution formula
`absentGreenP₁FromP₂` and `P₂` is a root of `absentGreenCubicEval`. -/
theorem absentGreen_interior_eq_zero_iff_cubic (r₁ r₂ α β₁ β₂ τ x₁ P₁ P₂ Δ : ℝ)
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hα : 1 + α * P₂ ≠ 0) (hτ : 1 + τ * β₁ * P₂ ≠ 0) :
    (absentGreenPop₁RHS r₁ α β₂ x₁ P₁ P₂ Δ = 0 ∧
      absentGreenPop₂RHS r₂ β₁ τ P₁ P₂ Δ = 0) ↔
      (P₁ = absentGreenP₁FromP₂ r₂ β₁ τ (deltaFactor Δ) P₂ ∧
        absentGreenCubicEval r₁ r₂ α β₁ τ x₁ (beta₂Tilde β₂ Δ) (deltaFactor Δ) P₂ = 0) := by
  set β₂t := beta₂Tilde β₂ Δ
  set δ := deltaFactor Δ
  have hδ : δ ≠ 0 := deltaFactor_ne_zero Δ
  have hβ₁δ : β₁ * δ ≠ 0 := mul_ne_zero hβ₁ hδ
  have hpop₂ : absentGreenPop₂RHS r₂ β₁ τ P₁ P₂ Δ = 0 ↔
      P₁ = absentGreenP₁FromP₂ r₂ β₁ τ δ P₂ := by
    rw [absentGreenPop₂RHS_def, absentGreenP₁FromP₂]
    have hδ_eq : (Real.sin Δ + 2) / 2 = δ := rfl
    have hrewrite :
        r₂ * P₂ * (1 - P₂) - β₁ * P₂ / (1 + τ * β₁ * P₂) * P₁ * (Real.sin Δ + 2) / 2 =
          P₂ * (β₁ * δ / (1 + τ * β₁ * P₂)) *
            ((r₂ / (β₁ * δ)) * (1 - P₂) * (1 + τ * β₁ * P₂) - P₁) := by
      have hd : 1 + τ * β₁ * P₂ ≠ 0 := hτ
      generalize 1 + τ * β₁ * P₂ = d at hd ⊢
      rw [show β₁ * P₂ / d * P₁ * (Real.sin Δ + 2) / 2 =
        β₁ * P₂ / d * P₁ * δ by rw [← hδ_eq]; ring]
      field_simp [hβ₁, hδ, hd]
    rw [hrewrite, mul_eq_zero, mul_eq_zero]
    have hcoeff : β₁ * δ / (1 + τ * β₁ * P₂) ≠ 0 := div_ne_zero hβ₁δ hτ
    simp only [hP₂, hcoeff, false_or, sub_eq_zero]; exact eq_comm
  have hpop₁_sub :
      absentGreenPop₁RHS r₁ α β₂ x₁ (absentGreenP₁FromP₂ r₂ β₁ τ δ P₂) P₂ Δ =
        (absentGreenP₁FromP₂ r₂ β₁ τ δ P₂ / ((1 + α * P₂) * (β₁ * δ))) *
          absentGreenCubicEval r₁ r₂ α β₁ τ x₁ β₂t δ P₂ := by
    rw [absentGreenPop₁RHS_def, absentGreenP₁FromP₂, absentGreenCubicEval, absentGreenCubicC₃,
      absentGreenCubicC₂, absentGreenF₁, absentGreenCubicC₁, absentGreenCubicC₀]
    have hβ₂t_eq : β₂ * (Real.sin (-Δ) + 2) / 2 = β₂t := rfl
    rw [show β₂ * ((r₂ / (β₁ * δ)) * (1 - P₂) * (1 + τ * β₁ * P₂)) * P₂ *
        (Real.sin (-Δ) + 2) / 2 =
      ((r₂ / (β₁ * δ)) * (1 - P₂) * (1 + τ * β₁ * P₂)) * P₂ * β₂t by rw [← hβ₂t_eq]; ring]
    field_simp [hβ₁, hδ, hα]; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hP₁_eq := hpop₂.mp h2
    refine ⟨hP₁_eq, ?_⟩
    rw [hP₁_eq, hpop₁_sub, mul_eq_zero] at h1
    exact h1.resolve_left (div_ne_zero (hP₁_eq ▸ hP₁) (mul_ne_zero hα hβ₁δ))
  · rintro ⟨hP₁_eq, hcub⟩
    exact ⟨by rw [hP₁_eq, hpop₁_sub, hcub, mul_zero], hpop₂.mpr hP₁_eq⟩

/-- Auxiliary polynomial `ξ = (2 * α + 3) * β₁ * β̃₂ * τ - 2 * α * β̃₂ + 3 * α * β₁ * τ * x₁`. -/
def absentGreenXi (α β₁ τ x₁ β₂t : ℝ) : ℝ :=
  (2 * α + 3) * β₁ * β₂t * τ - 2 * α * β₂t + 3 * α * β₁ * τ * x₁

/-- Cardano discriminant term `F₂` from `\eqref{eq:F2}` of the supplement. -/
def absentGreenF₂ (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) : ℝ :=
  α * (α * β₁ ^ 2 * δ ^ 2 * β₂t ^ 2 +
    β₁ * δ * absentGreenXi α β₁ τ x₁ β₂t * r₁ * r₂ +
    α * r₁ ^ 2 * r₂ * (-3 * β₁ ^ 2 * δ * τ + (1 + β₁ * τ + β₁ ^ 2 * τ ^ 2) * r₂))

/-- Cardano cubic invariant `χ` from Section 3 of the supplement. -/
def absentGreenChi (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) : ℝ :=
  α ^ 2 * (2 * β₁ ^ 3 * α * δ ^ 3 * β₂t ^ 3 +
    3 * β₁ ^ 2 * δ ^ 2 * β₂t * absentGreenXi α β₁ τ x₁ β₂t * r₁ * r₂ +
    (β₁ * τ - 1) * α * r₁ ^ 3 * r₂ ^ 2 *
      (-9 * β₁ ^ 2 * δ * τ + (2 + 5 * β₁ * τ + 2 * β₁ ^ 2 * τ ^ 2) * r₂) +
    3 * β₁ * δ * r₁ ^ 2 * r₂ *
      (-3 * α * β₁ ^ 2 * δ * τ * β₂t +
        r₂ * (-absentGreenXi α β₁ τ x₁ β₂t +
          β₁ * τ * (absentGreenXi α β₁ τ x₁ β₂t + 3 * α * β₂t + 9 * β₁ * τ * x₁))))

/-- Exact algebraic identity `c₂ ^ 2 - 3 * c₃ * c₁ = F₂`. -/
theorem absentGreen_D0_eq_F₂ (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) :
    absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ ^ 2 -
        3 * absentGreenCubicC₃ r₁ r₂ α β₁ τ * absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ =
      absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ := by
  dsimp only [absentGreenCubicC₂, absentGreenF₁, absentGreenCubicC₃, absentGreenCubicC₁,
    absentGreenF₂, absentGreenXi]; ring

/-- Exact algebraic identity `2 * c₂ ^ 3 - 9 * c₃ * c₂ * c₁ + 27 * c₃ ^ 2 * c₀ = -χ`. -/
theorem absentGreen_D1_eq_neg_chi (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) :
    2 * absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ ^ 3 -
        9 * absentGreenCubicC₃ r₁ r₂ α β₁ τ * absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ *
          absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ +
        27 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 2 * absentGreenCubicC₀ β₁ x₁ δ =
      -absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ := by
  dsimp only [absentGreenCubicC₂, absentGreenF₁, absentGreenCubicC₃, absentGreenCubicC₁,
    absentGreenCubicC₀, absentGreenChi, absentGreenXi]; ring

/-- The repaired inner bracket of `F₃` (with `r₂ - β₁ * δ`) coincides identically with `F₂`. -/
theorem absentGreen_repaired_F3_bracket_eq_F₂ (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) :
    absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ ^ 2 +
        3 * α * β₁ * τ * r₁ * r₂ * (β₁ * δ * (x₁ * α + β₂t) + α * r₁ * (r₂ - β₁ * δ)) =
      absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ := by
  dsimp only [absentGreenF₁, absentGreenF₂, absentGreenXi]; ring

/-- The literal bracket printed inside the square root of `\eqref{eq:F3}` (`supplement.tex`, line
344), where `r₂ - β₁` omits the factor `δ`. -/
def absentGreenPrintedF3Bracket (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) : ℝ :=
  absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ ^ 2 +
    3 * α * β₁ * τ * r₁ * r₂ * (β₁ * δ * (x₁ * α + β₂t) + α * r₁ * (r₂ - β₁))

/-- Exact closed-form discrepancy between the printed `F₃` bracket and `F₂`:
`absentGreenPrintedF3Bracket - F₂ = 3 * α ^ 2 * β₁ ^ 2 * r₁ ^ 2 * r₂ * τ * (δ - 1)`. -/
theorem printed_F3_bracket_sub_F₂ (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) :
    absentGreenPrintedF3Bracket r₁ r₂ α β₁ τ x₁ β₂t δ -
        absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ =
      3 * α ^ 2 * β₁ ^ 2 * r₁ ^ 2 * r₂ * τ * (δ - 1) := by
  dsimp only [absentGreenPrintedF3Bracket, absentGreenF₁, absentGreenF₂, absentGreenXi]; ring

private lemma general_cubic_depressed_eq {K : Type*} [Field K] [CharZero K]
    (c₃ c₂ c₁ c₀ F₁ F₂ χ z : K) (hc₃ : c₃ ≠ 0) (hc₂ : c₂ = -F₁)
    (hD0 : c₂ ^ 2 - 3 * c₃ * c₁ = F₂)
    (hD1 : 2 * c₂ ^ 3 - 9 * c₃ * c₂ * c₁ + 27 * c₃ ^ 2 * c₀ = -χ) :
    c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ =
      c₃ * ((z - F₁ / (3 * c₃)) ^ 3 + (-F₂ / (3 * c₃ ^ 2)) * (z - F₁ / (3 * c₃)) +
        (-χ / (27 * c₃ ^ 3))) := by
  have hχ : χ = -(2 * c₂ ^ 3 - 9 * c₃ * c₂ * c₁ + 27 * c₃ ^ 2 * c₀) := by linear_combination hD1
  have hc₃' : 3 * c₃ ≠ 0 := mul_ne_zero three_ne_zero hc₃
  subst hc₂; rw [← hD0, hχ]; field_simp [hc₃, hc₃']; ring

private lemma cubic_roots_unity_factor (y A B ω ωb : ℂ) (hsum : ω + ωb = -1) (hprod : ω * ωb = 1) :
    (y - (A + B)) * (y - (ωb * A + ω * B)) * (y - (ω * A + ωb * B)) =
      y ^ 3 - 3 * A * B * y - (A ^ 3 + B ^ 3) := by
  have hωb : ωb = -1 - ω := by linear_combination hsum
  subst hωb
  linear_combination ((A ^ 2 - 2 * A * B + B ^ 2) * y - (A ^ 3 - A ^ 2 * B - A * B ^ 2 + B ^ 3)) *
    hprod

private lemma two_rpow_identities :
    ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 ∧
      (2 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ∧
      (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.signedCbrt_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.signedCbrt_pow_three]
  · rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  · rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]

/-- Complex Cardano formula `FP₃` from `\eqref{eq:analyticalFP}` (`supplement.tex`, line 335). -/
noncomputable def fp₃Complex (F₁ F₂ c₃ : ℝ) (F₃ w₂ : ℂ) : ℂ :=
  (2 * (F₁ : ℂ) + 2 * w₂ * ((F₂ : ℂ) / F₃) + w₂ ^ 2 * F₃) / (6 * (c₃ : ℂ))

/-- Complex Cardano formula `FP₄` from `\eqref{eq:analyticalFP}` (`supplement.tex`, line 336). -/
noncomputable def fp₄Complex (F₁ F₂ c₃ : ℝ) (F₃ w₂ : ℂ) : ℂ :=
  (4 * (F₁ : ℂ) -
      2 * w₂ * (1 + Complex.I * (Real.sqrt 3 : ℝ)) * ((F₂ : ℂ) / F₃) -
      w₂ ^ 2 * (1 - Complex.I * (Real.sqrt 3 : ℝ)) * F₃) / (12 * (c₃ : ℂ))

/-- Complex Cardano formula `FP₅` from `\eqref{eq:analyticalFP}` (`supplement.tex`, line 337). -/
noncomputable def fp₅Complex (F₁ F₂ c₃ : ℝ) (F₃ w₂ : ℂ) : ℂ :=
  (4 * (F₁ : ℂ) -
      2 * w₂ * (1 - Complex.I * (Real.sqrt 3 : ℝ)) * ((F₂ : ℂ) / F₃) -
      w₂ ^ 2 * (1 + Complex.I * (Real.sqrt 3 : ℝ)) * F₃) / (12 * (c₃ : ℂ))

/-- **Exact complex Cardano factorization** of the interior equilibrium cubic into its three
closed-form roots `FP₃`, `FP₄`, `FP₅`. -/
theorem absentGreenCubic_complex_factorization (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    {F₃ s w₂ : ℂ} (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) (hF₃ : F₃ ≠ 0)
    (hs : s ^ 2 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 2 -
      4 * (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 3)
    (hF₃_cube : F₃ ^ 3 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) + s)
    (hw₂ : w₂ ^ 3 = 2) (z : ℂ) :
    let c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
    let F₁ := absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ
    let F₂ := absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ
    (c₃ : ℂ) * (z - fp₃Complex F₁ F₂ c₃ F₃ w₂) *
        (z - fp₄Complex F₁ F₂ c₃ F₃ w₂) * (z - fp₅Complex F₁ F₂ c₃ F₃ w₂) =
      (c₃ : ℂ) * z ^ 3 + (absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ : ℂ) * z ^ 2 +
        (absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ : ℂ) * z +
        (absentGreenCubicC₀ β₁ x₁ δ : ℂ) := by
  dsimp only
  set c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
  set c₂ := absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ
  set c₁ := absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ
  set c₀ := absentGreenCubicC₀ β₁ x₁ δ
  set F₁ := absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ
  set F₂ := absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ
  set χ := absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ
  have hc₃C : (c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₃
  have hD0C : (c₂ : ℂ) ^ 2 - 3 * (c₃ : ℂ) * (c₁ : ℂ) = (F₂ : ℂ) := by
    exact_mod_cast absentGreen_D0_eq_F₂ r₁ r₂ α β₁ τ x₁ β₂t δ
  have hD1C :
      2 * (c₂ : ℂ) ^ 3 - 9 * (c₃ : ℂ) * (c₂ : ℂ) * (c₁ : ℂ) + 27 * (c₃ : ℂ) ^ 2 * (c₀ : ℂ) =
        -(χ : ℂ) := by
    exact_mod_cast absentGreen_D1_eq_neg_chi r₁ r₂ α β₁ τ x₁ β₂t δ
  have hr3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set y : ℂ := z - (F₁ : ℂ) / (3 * (c₃ : ℂ))
  set A : ℂ := w₂ * (F₂ : ℂ) / (3 * (c₃ : ℂ) * F₃)
  set B : ℂ := w₂ ^ 2 * F₃ / (6 * (c₃ : ℂ))
  set ω : ℂ := (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
  set ωb : ℂ := (-1 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
  have hω_prod : ω * ωb = 1 := by
    dsimp [ω, ωb]
    linear_combination -(((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq + (1 / 4 : ℂ) * hr3
  have hz3 : z - fp₃Complex F₁ F₂ c₃ F₃ w₂ = y - (A + B) := by
    dsimp only [fp₃Complex, y, A, B]; field_simp [hc₃C, hF₃]; ring
  have hz4 : z - fp₄Complex F₁ F₂ c₃ F₃ w₂ = y - (ωb * A + ω * B) := by
    dsimp only [fp₄Complex, y, A, B, ω, ωb]; field_simp [hc₃C, hF₃]; ring
  have hz5 : z - fp₅Complex F₁ F₂ c₃ F₃ w₂ = y - (ω * A + ωb * B) := by
    dsimp only [fp₅Complex, y, A, B, ω, ωb]; field_simp [hc₃C, hF₃]; ring
  have hAB : 3 * A * B = (F₂ : ℂ) / (3 * (c₃ : ℂ) ^ 2) := by
    dsimp only [A, B]; field_simp [hc₃C, hF₃]; rw [hw₂]; ring
  have hA3B3 : A ^ 3 + B ^ 3 = (χ : ℂ) / (27 * (c₃ : ℂ) ^ 3) := by
    have hF3_6 : 4 * (F₂ : ℂ) ^ 3 + F₃ ^ 6 = 2 * (χ : ℂ) * F₃ ^ 3 := by
      have h1 : (F₃ ^ 3 - (χ : ℂ)) ^ 2 = s ^ 2 := congrArg (· ^ 2) (by linear_combination hF₃_cube)
      linear_combination h1 + hs
    have hw₂6 : (w₂ ^ 2) ^ 3 = 4 := by linear_combination (w₂ ^ 3 + 2) * hw₂
    have hA3 : A ^ 3 = 2 * (F₂ : ℂ) ^ 3 / (27 * (c₃ : ℂ) ^ 3 * F₃ ^ 3) := by
      dsimp only [A]
      rw [div_pow, mul_pow, hw₂, show (3 * (c₃ : ℂ) * F₃) ^ 3 = 27 * (c₃ : ℂ) ^ 3 * F₃ ^ 3 by ring]
    have hB3 : B ^ 3 = 4 * F₃ ^ 3 / (216 * (c₃ : ℂ) ^ 3) := by
      dsimp only [B]
      rw [div_pow, mul_pow, hw₂6, show (6 * (c₃ : ℂ)) ^ 3 = 216 * (c₃ : ℂ) ^ 3 by ring]
    calc A ^ 3 + B ^ 3
      _ = (4 * (F₂ : ℂ) ^ 3 + F₃ ^ 6) / (54 * (c₃ : ℂ) ^ 3 * F₃ ^ 3) := by
          rw [hA3, hB3]; field_simp [hc₃C, hF₃]; ring
      _ = (2 * (χ : ℂ) * F₃ ^ 3) / (54 * (c₃ : ℂ) ^ 3 * F₃ ^ 3) := by rw [hF3_6]
      _ = (χ : ℂ) / (27 * (c₃ : ℂ) ^ 3) := by field_simp [hc₃C, hF₃]; ring
  rw [general_cubic_depressed_eq (c₃ : ℂ) (c₂ : ℂ) (c₁ : ℂ) (c₀ : ℂ) (F₁ : ℂ) (F₂ : ℂ) (χ : ℂ) z
    hc₃C (by exact_mod_cast (rfl : c₂ = -F₁)) hD0C hD1C]
  calc
    (c₃ : ℂ) * (z - fp₃Complex F₁ F₂ c₃ F₃ w₂) *
        (z - fp₄Complex F₁ F₂ c₃ F₃ w₂) * (z - fp₅Complex F₁ F₂ c₃ F₃ w₂)
        = (c₃ : ℂ) * ((y - (A + B)) * (y - (ωb * A + ω * B)) * (y - (ω * A + ωb * B))) := by
          rw [hz3, hz4, hz5]; ring
    _ = (c₃ : ℂ) * (y ^ 3 - 3 * A * B * y - (A ^ 3 + B ^ 3)) := by
          rw [cubic_roots_unity_factor y A B ω ωb (by dsimp [ω, ωb]; ring) hω_prod]
    _ = (c₃ : ℂ) * (y ^ 3 + (-(F₂ : ℂ) / (3 * (c₃ : ℂ) ^ 2)) * y +
          (-(χ : ℂ) / (27 * (c₃ : ℂ) ^ 3))) := by
          rw [hAB, hA3B3]; ring

/-- Complex evaluation of the interior Red fixed-point cubic with real coefficients
`c₃, c₂, c₁, c₀`. -/
noncomputable def absentGreenCubicComplexEval (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) (z : ℂ) : ℂ :=
  (absentGreenCubicC₃ r₁ r₂ α β₁ τ : ℂ) * z ^ 3 +
    (absentGreenCubicC₂ r₁ r₂ α β₁ τ β₂t δ : ℂ) * z ^ 2 +
    (absentGreenCubicC₁ r₁ r₂ α β₁ x₁ β₂t δ : ℂ) * z +
    (absentGreenCubicC₀ β₁ x₁ δ : ℂ)

/-- Evaluating `absentGreenCubicComplexEval` on a real input agrees with `absentGreenCubicEval`. -/
@[simp]
theorem absentGreenCubicComplexEval_ofReal (r₁ r₂ α β₁ τ x₁ β₂t δ P₂ : ℝ) :
    absentGreenCubicComplexEval r₁ r₂ α β₁ τ x₁ β₂t δ (P₂ : ℂ) =
      (absentGreenCubicEval r₁ r₂ α β₁ τ x₁ β₂t δ P₂ : ℂ) := by
  simp [absentGreenCubicComplexEval, absentGreenCubicEval]

private lemma absentGreenCubic_complex_eval_eq_zero_of_factor (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    {F₃ s w₂ z : ℂ} (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) (hF₃ : F₃ ≠ 0)
    (hs : s ^ 2 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 2 -
      4 * (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 3)
    (hF₃_cube : F₃ ^ 3 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) + s) (hw₂ : w₂ ^ 3 = 2)
    (hfac :
      (absentGreenCubicC₃ r₁ r₂ α β₁ τ : ℂ) *
        (z - fp₃Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
          (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) *
        (z - fp₄Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
          (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) *
        (z - fp₅Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
          (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) = 0) :
    absentGreenCubicComplexEval r₁ r₂ α β₁ τ x₁ β₂t δ z = 0 := by
  rw [absentGreenCubicComplexEval,
    ← absentGreenCubic_complex_factorization r₁ r₂ α β₁ τ x₁ β₂t δ hc₃ hF₃ hs hF₃_cube hw₂ z]
  exact hfac

/-- `fp₃Complex` is an exact complex root of the interior equilibrium cubic. -/
theorem absentGreenCubic_eval_fp₃Complex (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    {F₃ s w₂ : ℂ} (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) (hF₃ : F₃ ≠ 0)
    (hs : s ^ 2 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 2 -
      4 * (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 3)
    (hF₃_cube : F₃ ^ 3 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) + s) (hw₂ : w₂ ^ 3 = 2) :
    absentGreenCubicComplexEval r₁ r₂ α β₁ τ x₁ β₂t δ
      (fp₃Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
        (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) = 0 :=
  absentGreenCubic_complex_eval_eq_zero_of_factor r₁ r₂ α β₁ τ x₁ β₂t δ hc₃ hF₃ hs hF₃_cube hw₂
    (by ring)

/-- `fp₄Complex` is an exact complex root of the interior equilibrium cubic. -/
theorem absentGreenCubic_eval_fp₄Complex (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    {F₃ s w₂ : ℂ} (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) (hF₃ : F₃ ≠ 0)
    (hs : s ^ 2 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 2 -
      4 * (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 3)
    (hF₃_cube : F₃ ^ 3 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) + s) (hw₂ : w₂ ^ 3 = 2) :
    absentGreenCubicComplexEval r₁ r₂ α β₁ τ x₁ β₂t δ
      (fp₄Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
        (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) = 0 :=
  absentGreenCubic_complex_eval_eq_zero_of_factor r₁ r₂ α β₁ τ x₁ β₂t δ hc₃ hF₃ hs hF₃_cube hw₂
    (by ring)

/-- `fp₅Complex` is an exact complex root of the interior equilibrium cubic. -/
theorem absentGreenCubic_eval_fp₅Complex (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    {F₃ s w₂ : ℂ} (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) (hF₃ : F₃ ≠ 0)
    (hs : s ^ 2 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 2 -
      4 * (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) ^ 3)
    (hF₃_cube : F₃ ^ 3 = (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ : ℂ) + s) (hw₂ : w₂ ^ 3 = 2) :
    absentGreenCubicComplexEval r₁ r₂ α β₁ τ x₁ β₂t δ
      (fp₅Complex (absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ)
        (absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ) (absentGreenCubicC₃ r₁ r₂ α β₁ τ) F₃ w₂) = 0 :=
  absentGreenCubic_complex_eval_eq_zero_of_factor r₁ r₂ α β₁ τ x₁ β₂t δ hc₃ hF₃ hs hF₃_cube hw₂
    (by ring)

/-- Real Cardano root `F₁ / (3 * c₃) + Real.cardanoRoot (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3))`
of the interior Red fixed-point cubic, routed through `PaperLib.Analysis.Real.CardanoCubic`. -/
noncomputable def absentGreenCardanoRealRoot (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ) : ℝ :=
  let c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
  absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ / (3 * c₃) +
    Real.cardanoRoot
      (-absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ / (3 * c₃ ^ 2))
      (-absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ / (27 * c₃ ^ 3))

/-- Depressed-cubic reduction of `absentGreenCubicEval` under the shift `y = P₂ - F₁ / (3 * c₃)`.
-/
theorem absentGreenCubicEval_eq_depressedCubic (r₁ r₂ α β₁ τ x₁ β₂t δ P₂ : ℝ)
    (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0) :
    let c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
    absentGreenCubicEval r₁ r₂ α β₁ τ x₁ β₂t δ P₂ =
      c₃ * Real.depressedCubic
        (-absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ / (3 * c₃ ^ 2))
        (-absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ / (27 * c₃ ^ 3))
        (P₂ - absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ / (3 * c₃)) := by
  dsimp only
  rw [absentGreenCubicEval, Real.depressedCubic_def]
  exact general_cubic_depressed_eq _ _ _ _ _ _ _ P₂ hc₃ rfl
    (absentGreen_D0_eq_F₂ r₁ r₂ α β₁ τ x₁ β₂t δ)
    (absentGreen_D1_eq_neg_chi r₁ r₂ α β₁ τ x₁ β₂t δ)

private lemma depressedCubicDiscriminant_absentGreen (c₃ F₂ χ : ℝ) (hc₃ : c₃ ≠ 0) :
    Real.depressedCubicDiscriminant (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3)) =
      (4 * F₂ ^ 3 - χ ^ 2) / (27 * c₃ ^ 6) := by
  rw [Real.depressedCubicDiscriminant_def]; field_simp [hc₃]; ring

/-- Whenever `c₃ ≠ 0` and `4 * F₂ ^ 3 ≤ χ ^ 2`, `absentGreenCardanoRealRoot` is an exact real root
of `absentGreenCubicEval`. -/
theorem absentGreenCubicEval_cardanoRealRoot (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0)
    (hdisc : 4 * absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ ^ 3 ≤
      absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ ^ 2) :
    absentGreenCubicEval r₁ r₂ α β₁ τ x₁ β₂t δ
      (absentGreenCardanoRealRoot r₁ r₂ α β₁ τ x₁ β₂t δ) = 0 := by
  rw [absentGreenCubicEval_eq_depressedCubic r₁ r₂ α β₁ τ x₁ β₂t δ _ hc₃]
  have hΔ :
      Real.depressedCubicDiscriminant
        (-absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ / (3 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 2))
        (-absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ /
          (27 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 3)) ≤ 0 := by
    rw [depressedCubicDiscriminant_absentGreen _ _ _ hc₃]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hsub :
      absentGreenCardanoRealRoot r₁ r₂ α β₁ τ x₁ β₂t δ -
          absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ / (3 * absentGreenCubicC₃ r₁ r₂ α β₁ τ) =
        Real.cardanoRoot
          (-absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ / (3 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 2))
          (-absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ /
            (27 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 3)) := by
    dsimp only [absentGreenCardanoRealRoot]; ring
  rw [hsub, Real.depressedCubic_cardanoRoot hΔ, mul_zero]

/-- Whenever `c₃ ≠ 0` and `4 * F₂ ^ 3 < χ ^ 2`, `absentGreenCardanoRealRoot` is the **unique**
real root of `absentGreenCubicEval`. -/
theorem absentGreenCubicEval_eq_zero_iff_cardanoRealRoot (r₁ r₂ α β₁ τ x₁ β₂t δ P₂ : ℝ)
    (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0)
    (hdisc : 4 * absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ ^ 3 <
      absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ ^ 2) :
    absentGreenCubicEval r₁ r₂ α β₁ τ x₁ β₂t δ P₂ = 0 ↔
      P₂ = absentGreenCardanoRealRoot r₁ r₂ α β₁ τ x₁ β₂t δ := by
  rw [absentGreenCubicEval_eq_depressedCubic r₁ r₂ α β₁ τ x₁ β₂t δ P₂ hc₃, mul_eq_zero,
    or_iff_right hc₃]
  have hΔ :
      Real.depressedCubicDiscriminant
        (-absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ / (3 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 2))
        (-absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ /
          (27 * absentGreenCubicC₃ r₁ r₂ α β₁ τ ^ 3)) < 0 := by
    rw [depressedCubicDiscriminant_absentGreen _ _ _ hc₃]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  rw [Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    absentGreenCardanoRealRoot]
  constructor <;> intro h <;> linarith

/-- Equivalence between `absentGreenCardanoRealRoot` and the closed-form `FP₃` formula of
`\eqref{eq:analyticalFP}` (`supplement.tex`, line 335) whenever `c₃ ≠ 0`, `4 * F₂ ^ 3 ≤ χ ^ 2`,
and `F₃ = Real.signedCbrt (χ + √(χ ^ 2 - 4 * F₂ ^ 3)) ≠ 0`. -/
theorem absentGreenCardanoRealRoot_eq_closedForm (r₁ r₂ α β₁ τ x₁ β₂t δ : ℝ)
    (hc₃ : absentGreenCubicC₃ r₁ r₂ α β₁ τ ≠ 0)
    (hdisc : 4 * absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ ^ 3 ≤
      absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ ^ 2)
    (hF₃ : Real.signedCbrt (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ +
      Real.sqrt (absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ ^ 2 -
        4 * absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ ^ 3)) ≠ 0) :
    let c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
    let F₁ := absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ
    let F₂ := absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ
    let χ := absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ
    let F₃ := Real.signedCbrt (χ + Real.sqrt (χ ^ 2 - 4 * F₂ ^ 3))
    absentGreenCardanoRealRoot r₁ r₂ α β₁ τ x₁ β₂t δ =
      (2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃) + (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃) /
        (6 * c₃) := by
  dsimp only
  set c₃ := absentGreenCubicC₃ r₁ r₂ α β₁ τ
  set F₁ := absentGreenF₁ r₁ r₂ α β₁ τ β₂t δ
  set F₂ := absentGreenF₂ r₁ r₂ α β₁ τ x₁ β₂t δ
  set χ := absentGreenChi r₁ r₂ α β₁ τ x₁ β₂t δ
  set s := Real.sqrt (χ ^ 2 - 4 * F₂ ^ 3)
  set F₃ := Real.signedCbrt (χ + s)
  set w₂ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  obtain ⟨hw₂_cube, hw₂_23, hw₂_43⟩ := two_rpow_identities
  have hw₂_eq : Real.signedCbrt 2 = w₂ := Real.signedCbrt_of_nonneg (by norm_num)
  have hw₂_pos : 0 < w₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hs2 : s ^ 2 = χ ^ 2 - 4 * F₂ ^ 3 := Real.sq_sqrt (by linarith)
  have hsqrt_rad :
      Real.sqrt (Real.depressedCubicRadicand (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3))) =
        s / |54 * c₃ ^ 3| := by
    rw [show Real.depressedCubicRadicand (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3)) =
        (χ ^ 2 - 4 * F₂ ^ 3) / (54 * c₃ ^ 3) ^ 2 by
      rw [Real.depressedCubicRadicand_def]; field_simp [hc₃]; ring,
      Real.sqrt_div (by linarith), Real.sqrt_sq_eq_abs]
  have hcard_eq :
      Real.cardanoRoot (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3)) =
        Real.signedCbrt ((χ + s) / (54 * c₃ ^ 3)) +
          Real.signedCbrt ((χ - s) / (54 * c₃ ^ 3)) := by
    rw [Real.cardanoRoot_def, hsqrt_rad]
    rcases lt_or_gt_of_ne hc₃ with hc₃_neg | hc₃_pos
    · rw [abs_of_neg (by linarith [Odd.pow_neg (by decide : Odd 3) hc₃_neg]),
        show -(-χ / (27 * c₃ ^ 3)) / 2 + s / -(54 * c₃ ^ 3) = (χ - s) / (54 * c₃ ^ 3) by
          field_simp [hc₃]; ring,
        show -(-χ / (27 * c₃ ^ 3)) / 2 - s / -(54 * c₃ ^ 3) = (χ + s) / (54 * c₃ ^ 3) by
          field_simp [hc₃]; ring, add_comm]
    · rw [abs_of_pos (by positivity),
        show -(-χ / (27 * c₃ ^ 3)) / 2 + s / (54 * c₃ ^ 3) = (χ + s) / (54 * c₃ ^ 3) by
          field_simp [hc₃]; ring,
        show -(-χ / (27 * c₃ ^ 3)) / 2 - s / (54 * c₃ ^ 3) = (χ - s) / (54 * c₃ ^ 3) by
          field_simp [hc₃]; ring]
  have h54_cbrt : Real.signedCbrt (54 * c₃ ^ 3) = 3 * c₃ * w₂ := by
    rw [show 54 * c₃ ^ 3 = (3 * c₃) ^ 3 * 2 by ring, Real.signedCbrt_mul,
      Real.signedCbrt_cube, hw₂_eq]
  have hminus : Real.signedCbrt (χ - s) = w₂ ^ 2 * F₂ / F₃ := by
    rw [eq_div_iff hF₃, mul_comm, ← Real.signedCbrt_mul,
      show (χ + s) * (χ - s) = χ ^ 2 - s ^ 2 by ring, hs2,
      show χ ^ 2 - (χ ^ 2 - 4 * F₂ ^ 3) = (w₂ ^ 2 * F₂) ^ 3 by
        have h6 : (w₂ ^ 2) ^ 3 = 4 := by
          rw [show (w₂ ^ 2) ^ 3 = (w₂ ^ 3) ^ 2 by ring, hw₂_cube]; norm_num
        calc χ ^ 2 - (χ ^ 2 - 4 * F₂ ^ 3) = 4 * F₂ ^ 3 := by ring
          _ = (w₂ ^ 2) ^ 3 * F₂ ^ 3 := by rw [h6]
          _ = (w₂ ^ 2 * F₂) ^ 3 := by ring,
      Real.signedCbrt_cube]
  change F₁ / (3 * c₃) + Real.cardanoRoot (-F₂ / (3 * c₃ ^ 2)) (-χ / (27 * c₃ ^ 3)) = _
  rw [hcard_eq, Real.signedCbrt_div, Real.signedCbrt_div, h54_cbrt, hminus, hw₂_23, hw₂_43]
  field_simp [hc₃, hF₃, hw₂_pos.ne']
  linear_combination -3 * (F₃ ^ 2) * hw₂_cube

/-- **Supplement Section 3 Eq. `\eqref{eq:F3}` erratum counterexample**: at the Section 3 benchmark
parameters (`α = 20, β₁ = 7.5, τ = 1, r₁ = 3, r₂ = 2.5, x₁ = 0.25, β₂ = 2`) with `Δ = π / 2`
(where `δ = 3 / 2 ≠ 1`), the printed inner bracket of `F₃` disagrees with `F₂` by `759375`, the
repaired real `FP₃` is the unique real root of `absentGreenCubicEval`, and the literal printed
`FP₃` fails to satisfy `absentGreenCubicEval = 0`. -/
theorem printed_F3_missing_delta_discrepancy :
    let β₂t := beta₂Tilde 2 (Real.pi / 2)
    let δ := deltaFactor (Real.pi / 2)
    let c₃ := absentGreenCubicC₃ 3 (5 / 2) 20 (15 / 2) 1
    let F₁ := absentGreenF₁ 3 (5 / 2) 20 (15 / 2) 1 β₂t δ
    let F₂ := absentGreenF₂ 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
    let χ := absentGreenChi 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
    let Bprint := absentGreenPrintedF3Bracket 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
    let F₃Rep := Real.signedCbrt (χ + Real.sqrt (χ ^ 2 - 4 * F₂ ^ 3))
    let F₃Print := Real.signedCbrt (χ + Real.sqrt (χ ^ 2 - 4 * Bprint ^ 3))
    let fp₃Rep := (2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃Rep) +
      (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃Rep) / (6 * c₃)
    let fp₃Print := (2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃Print) +
      (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃Print) / (6 * c₃)
    Bprint - F₂ = 759375 ∧ Bprint ≠ F₂ ∧
      absentGreenCubicEval 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ fp₃Rep = 0 ∧
      absentGreenCubicEval 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ fp₃Print ≠ 0 := by
  dsimp only
  set β₂t := beta₂Tilde 2 (Real.pi / 2)
  set δ := deltaFactor (Real.pi / 2)
  have hδ : δ = 3 / 2 := by simp [δ, deltaFactor, Real.sin_pi_div_two]; norm_num
  have hβ₂t : β₂t = 1 := by simp [β₂t, beta₂Tilde, Real.sin_neg, Real.sin_pi_div_two]; norm_num
  set c₃ := absentGreenCubicC₃ 3 (5 / 2) 20 (15 / 2) 1
  set F₁ := absentGreenF₁ 3 (5 / 2) 20 (15 / 2) 1 β₂t δ
  set F₂ := absentGreenF₂ 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
  set χ := absentGreenChi 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
  set Bprint := absentGreenPrintedF3Bracket 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
  have hc₃_val : c₃ = 1125 := by dsimp [c₃, absentGreenCubicC₃]; norm_num
  have hc₃_ne : absentGreenCubicC₃ 3 (5 / 2) 20 (15 / 2) 1 ≠ 0 := by
    change c₃ ≠ 0; rw [hc₃_val]; norm_num
  have hF₂_val : F₂ = -208125 / 2 := by
    dsimp [F₂, absentGreenF₂, absentGreenXi]; rw [hδ, hβ₂t]; norm_num
  have hχ_val : χ = -32104265625 / 16 := by
    dsimp [χ, absentGreenChi, absentGreenXi]; rw [hδ, hβ₂t]; norm_num
  have hBdiff : Bprint - F₂ = 759375 := by rw [printed_F3_bracket_sub_F₂, hδ]; norm_num
  have hBval : Bprint = 1310625 / 2 := by linarith
  have hdisc_lt : 4 * F₂ ^ 3 < χ ^ 2 := by rw [hF₂_val, hχ_val]; norm_num
  have hBdisc_pos : 0 < χ ^ 2 - 4 * Bprint ^ 3 := by rw [hBval, hχ_val]; norm_num
  set sRep := Real.sqrt (χ ^ 2 - 4 * F₂ ^ 3)
  set sPrint := Real.sqrt (χ ^ 2 - 4 * Bprint ^ 3)
  have hsRep_pos : 0 < sRep := Real.sqrt_pos.mpr (by linarith)
  have hsRep_gt : -χ < sRep := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _)
      (show (-χ) ^ 2 < χ ^ 2 - 4 * F₂ ^ 3 by rw [hF₂_val]; norm_num)
    rwa [Real.sqrt_sq (by rw [hχ_val]; norm_num)] at hlt
  have hsPrint_lt : sPrint < -χ := by
    have hlt := Real.sqrt_lt_sqrt hBdisc_pos.le
      (show χ ^ 2 - 4 * Bprint ^ 3 < (-χ) ^ 2 by rw [hBval]; norm_num)
    rwa [Real.sqrt_sq (by rw [hχ_val]; norm_num)] at hlt
  set F₃Rep := Real.signedCbrt (χ + sRep)
  set F₃Print := Real.signedCbrt (χ + sPrint)
  have hF₃Rep_pos : 0 < F₃Rep := Real.signedCbrt_pos_iff.mpr (by linarith)
  have hF₃Print_neg : F₃Print < 0 := Real.signedCbrt_neg_iff.mpr (by linarith)
  have hrep_eq := absentGreenCardanoRealRoot_eq_closedForm 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
    hc₃_ne hdisc_lt.le hF₃Rep_pos.ne'
  have hrep_zero :
      absentGreenCubicEval 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
        ((2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃Rep) +
          (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃Rep) / (6 * c₃)) = 0 := by
    rw [← hrep_eq]
    exact absentGreenCubicEval_cardanoRealRoot 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
      hc₃_ne hdisc_lt.le
  refine ⟨hBdiff, by linarith, hrep_zero, ?_⟩
  intro hprint_zero
  have heq :
      (2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃Print) +
          (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃Print) / (6 * c₃) =
        (2 * F₁ + (2 : ℝ) ^ ((4 : ℝ) / 3) * (F₂ / F₃Rep) +
          (2 : ℝ) ^ ((2 : ℝ) / 3) * F₃Rep) / (6 * c₃) := by
    rw [← hrep_eq]
    exact (absentGreenCubicEval_eq_zero_iff_cardanoRealRoot 3 (5 / 2) 20 (15 / 2) 1 (1 / 4) β₂t δ
      _ hc₃_ne hdisc_lt).mp hprint_zero
  obtain ⟨hw₂_cube, hw₂_23, hw₂_43⟩ := two_rpow_identities
  set w₂ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hw₂_pos : 0 < w₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hnum : 2 * w₂ * (F₂ / F₃Print) + w₂ ^ 2 * F₃Print =
      2 * w₂ * (F₂ / F₃Rep) + w₂ ^ 2 * F₃Rep := by
    have hmul := (div_left_inj₀ (show (6 * c₃ : ℝ) ≠ 0 by rw [hc₃_val]; norm_num)).mp heq
    rw [hw₂_23, hw₂_43] at hmul; linarith
  have hprod_eq : F₃Print * F₃Rep = w₂ ^ 2 * F₂ := by
    have hcl := congrArg (· * (F₃Print * F₃Rep)) hnum
    field_simp [hF₃Print_neg.ne, hF₃Rep_pos.ne', hw₂_pos.ne'] at hcl
    have h1 : (F₃Print - F₃Rep) * (w₂ * (F₃Print * F₃Rep) - 2 * F₂) = 0 := by
      linear_combination hcl
    have hwprod : w₂ * (F₃Print * F₃Rep) = 2 * F₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by linarith))
    have h2 : w₂ * (F₃Print * F₃Rep - w₂ ^ 2 * F₂) = 0 := by
      linear_combination hwprod - F₂ * hw₂_cube
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hw₂_pos.ne')
  have hcube_eq : (χ + sPrint) * (χ + sRep) = 4 * F₂ ^ 3 := by
    have h3 := congrArg (fun t : ℝ ↦ t ^ 3) hprod_eq
    rw [mul_pow, Real.signedCbrt_pow_three, Real.signedCbrt_pow_three, mul_pow,
      show (w₂ ^ 2) ^ 3 = (w₂ ^ 3) ^ 2 by ring, hw₂_cube] at h3
    linarith
  have h4F₂ : (χ - sRep) * (χ + sRep) = 4 * F₂ ^ 3 := by
    linear_combination -(Real.sq_sqrt (show 0 ≤ χ ^ 2 - 4 * F₂ ^ 3 by linarith))
  have hstrict : (χ - sRep) * (χ + sRep) < (χ + sPrint) * (χ + sRep) :=
    mul_lt_mul_of_pos_right (by linarith [Real.sqrt_nonneg (χ ^ 2 - 4 * Bprint ^ 3)]) (by linarith)
  linarith

/-! ### 3. Exact 3×3 Jacobian, Eigenvalues, Stability Criteria, and Benchmark Witness -/

/-- Exact $3 \times 3$ Jacobian matrix of `absentGreenVecField` at `x = ![P₁, P₂, Δ]`, matching
Section 3 (`supplement.tex`, lines 373–383). -/
noncomputable def absentGreenJacobian (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ : ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let P₁ := x 0
  let P₂ := x 1
  let Δ := x 2
  let C := centroidCosCoeff γ₁ γ₂ φ ψ P₁ P₂
  let S := centroidSinCoeff γ₁ γ₂ φ ψ P₁ P₂
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
        (2 * α * (1 - 2 * P₁) * r₁ * P₂ +
          (α * P₂ + 1) * (β₂ * P₂ * (Real.sin Δ - 2) - 2 * x₁)) / (2 * α * P₂ + 2)
    | 0, 1 =>
        (1 / 2) * P₁ * β₂ * (Real.sin Δ - 2) - α * (P₁ - 1) * P₁ * r₁ / (α * P₂ + 1) ^ 2
    | 0, 2 => (1 / 2) * β₂ * P₁ * P₂ * Real.cos Δ
    | 1, 0 => -(β₁ * P₂ * (Real.sin Δ + 2)) / (2 * β₁ * P₂ * τ + 2)
    | 1, 1 => r₂ * (1 - 2 * P₂) - β₁ * P₁ * (Real.sin Δ + 2) / (2 * (β₁ * P₂ * τ + 1) ^ 2)
    | 1, 2 => -(β₁ * P₁ * P₂ * Real.cos Δ) / (2 * β₁ * P₂ * τ + 2)
    | 2, 0 => γ₂ * Real.sin (ψ + Δ)
    | 2, 1 => γ₁ * Real.sin (Δ - φ)
    | 2, 2 => -S * Real.sin Δ - C * Real.cos Δ

private lemma hasFDerivAt_holling_frac (c : ℝ) {x : Fin 3 → ℝ} (hc : 1 + c * x 1 ≠ 0) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ c * y 1 * (1 + c * y 1)⁻¹)
      ((c / (1 + c * x 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) x := by
  let p₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  have hp₁ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have hden : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 1 + c * y 1) (c • p₁) x := by
    simpa using (hasFDerivAt_const (1 : ℝ) x).fun_add (hp₁.const_mul c)
  have hinv : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 + c * y 1)⁻¹)
      ((-c / (1 + c * x 1) ^ 2) • p₁) x := by
    refine ((hasDerivAt_inv hc).hasFDerivAt.comp x hden).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]; ring
  refine ((hp₁.const_mul c).fun_mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, p₁, ContinuousLinearMap.proj_apply]
  field_simp [hc]; ring

/-- **Exact Fréchet differentiability of `absentGreenVecField`**: whenever `1 + α * x 1 ≠ 0` and
`1 + τ * β₁ * x 1 ≠ 0`, `absentGreenVecField` has Fréchet derivative given by
`absentGreenJacobian ... x`. -/
theorem hasFDerivAt_absentGreenVecField (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ : ℝ)
    {x : Fin 3 → ℝ} (hα : 1 + α * x 1 ≠ 0) (hτ : 1 + τ * β₁ * x 1 ≠ 0) :
    HasFDerivAt (absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ)
      (LinearMap.toContinuousLinearMap
        (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ x).mulVecLin) x := by
  let p₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hp₀ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have hp₂ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p₂ x := p₂.hasFDerivAt
  have hsin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 2)) (Real.cos (x 2) • p₂) x := by
    refine ((Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x hp₂).congr_fderiv ?_
    ext v; simp [p₂, mul_comm]
  have hcos : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 2)) ((-Real.sin (x 2)) • p₂) x := by
    refine ((Real.hasDerivAt_cos (x 2)).hasFDerivAt.comp x hp₂).congr_fderiv ?_
    ext v; simp [p₂, mul_comm]
  let J := absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ x
  let L : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp (LinearMap.toContinuousLinearMap J.mulVecLin)
  have hrow0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ absentGreenPop₁RHS r₁ α β₂ x₁ (y 0) (y 1) (y 2))
      (L 0) x := by
    have hterm1 := ((((hasFDerivAt_holling_frac α hα).const_mul r₁).fun_mul hp₀).fun_mul
      ((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₀))
    have hterm2 := (((hp₀.const_mul β₂).fun_mul hp₁).fun_mul
      (hsin.neg.fun_add (hasFDerivAt_const (2 : ℝ) x))).mul_const (2 : ℝ)⁻¹
    have hfun :
        (fun y : Fin 3 → ℝ ↦ absentGreenPop₁RHS r₁ α β₂ x₁ (y 0) (y 1) (y 2)) =
          fun y ↦ r₁ * (α * y 1 * (1 + α * y 1)⁻¹) * y 0 * (1 - y 0) -
            β₂ * y 0 * y 1 * (-Real.sin (y 2) + 2) * (2 : ℝ)⁻¹ - x₁ * y 0 := by
      funext y; simp only [absentGreenPop₁RHS_def, div_eq_mul_inv, Real.sin_neg]
    rw [hfun]
    refine ((hterm1.fun_sub hterm2).fun_sub (hp₀.const_mul x₁)).congr_fderiv ?_
    ext v
    have hα' : α * x 1 + 1 ≠ 0 := by rwa [add_comm]
    have h2α : 2 * α * x 1 + 2 ≠ 0 := by intro h0; exact hα (by linarith)
    simp only [L, J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, absentGreenJacobian, Matrix.of_apply, sub_apply, add_apply, smul_apply,
      neg_apply, zero_apply, Pi.neg_apply, smul_eq_mul, p₀, p₁, p₂]
    field_simp [hα, hα', h2α]; ring
  have hrow1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ absentGreenPop₂RHS r₂ β₁ τ (y 0) (y 1) (y 2))
      (L 1) x := by
    have hinvτ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 + τ * β₁ * y 1)⁻¹)
        ((-(τ * β₁) / (1 + τ * β₁ * x 1) ^ 2) • p₁) x := by
      have hden : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 1 + τ * β₁ * y 1) ((τ * β₁) • p₁) x := by
        simpa using (hasFDerivAt_const (1 : ℝ) x).fun_add (hp₁.const_mul (τ * β₁))
      refine ((hasDerivAt_inv hτ).hasFDerivAt.comp x hden).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]; ring
    have hfrac : HasFDerivAt (fun y : Fin 3 → ℝ ↦ β₁ * y 1 * (1 + τ * β₁ * y 1)⁻¹)
        ((β₁ / (1 + τ * β₁ * x 1) ^ 2) • p₁) x := by
      refine ((hp₁.const_mul β₁).fun_mul hinvτ).congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hτ]; ring
    have hterm1 := (hp₁.const_mul r₂).fun_mul ((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₁)
    have hterm2 := ((hfrac.fun_mul hp₀).fun_mul
      (hsin.fun_add (hasFDerivAt_const (2 : ℝ) x))).mul_const (2 : ℝ)⁻¹
    have hfun :
        (fun y : Fin 3 → ℝ ↦ absentGreenPop₂RHS r₂ β₁ τ (y 0) (y 1) (y 2)) =
          fun y ↦ r₂ * y 1 * (1 - y 1) -
            β₁ * y 1 * (1 + τ * β₁ * y 1)⁻¹ * y 0 * (Real.sin (y 2) + 2) * (2 : ℝ)⁻¹ := by
      funext y; simp only [absentGreenPop₂RHS_def, div_eq_mul_inv]
    rw [hfun]
    refine (hterm1.fun_sub hterm2).congr_fderiv ?_
    ext v
    simp only [L, J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, absentGreenJacobian, Matrix.of_apply, sub_apply, add_apply, smul_apply,
      zero_apply, smul_eq_mul, p₀, p₁, p₂]
    rw [show 2 * β₁ * x 1 * τ + 2 = 2 * (1 + τ * β₁ * x 1) by ring,
      show β₁ * x 1 * τ + 1 = 1 + τ * β₁ * x 1 by ring]
    have hd : 1 + τ * β₁ * x 1 ≠ 0 := hτ
    generalize 1 + τ * β₁ * x 1 = d at hd ⊢
    field_simp [hd]; ring
  have hrow2 : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦ centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ (y 0) (y 1))
        (centroidSinCoeff γ₁ γ₂ φ ψ (y 0) (y 1)) (y 2)) (L 2) x := by
    have hS : HasFDerivAt (fun y : Fin 3 → ℝ ↦ centroidSinCoeff γ₁ γ₂ φ ψ (y 0) (y 1))
        ((-(γ₁ * Real.sin φ)) • p₁ + (γ₂ * Real.sin ψ) • p₀) x := by
      have h1 := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₁).const_mul γ₁).mul_const (Real.sin φ)
      have h2 := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₀).const_mul γ₂).mul_const (Real.sin ψ)
      rw [show (fun y : Fin 3 → ℝ ↦ centroidSinCoeff γ₁ γ₂ φ ψ (y 0) (y 1)) =
        fun y ↦ γ₁ * (1 - y 1) * Real.sin φ - γ₂ * (1 - y 0) * Real.sin ψ from
        funext fun y ↦ by simp [centroidSinCoeff_def]]
      refine (h1.fun_sub h2).congr_fderiv ?_
      ext v; simp [p₀, p₁]; ring
    have hC : HasFDerivAt (fun y : Fin 3 → ℝ ↦ centroidCosCoeff γ₁ γ₂ φ ψ (y 0) (y 1))
        ((-(γ₁ * Real.cos φ)) • p₁ + (-(γ₂ * Real.cos ψ)) • p₀) x := by
      have h1 := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₁).const_mul γ₁).mul_const (Real.cos φ)
      have h2 := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hp₀).const_mul γ₂).mul_const (Real.cos ψ)
      rw [show (fun y : Fin 3 → ℝ ↦ centroidCosCoeff γ₁ γ₂ φ ψ (y 0) (y 1)) =
        fun y ↦ γ₁ * (1 - y 1) * Real.cos φ + γ₂ * (1 - y 0) * Real.cos ψ from
        funext fun y ↦ by simp [centroidCosCoeff_def]]
      refine (h1.fun_add h2).congr_fderiv ?_
      ext v; simp [p₀, p₁]; ring
    rw [show (fun y : Fin 3 → ℝ ↦ centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ (y 0) (y 1))
          (centroidSinCoeff γ₁ γ₂ φ ψ (y 0) (y 1)) (y 2)) =
        fun y ↦ μ + centroidSinCoeff γ₁ γ₂ φ ψ (y 0) (y 1) * Real.cos (y 2) -
          centroidCosCoeff γ₁ γ₂ φ ψ (y 0) (y 1) * Real.sin (y 2) from
      funext fun y ↦ centroidODE_def _ _ _ _]
    refine (((hasFDerivAt_const μ x).fun_add (hS.fun_mul hcos)).fun_sub
      (hC.fun_mul hsin)).congr_fderiv ?_
    ext v
    simp only [L, J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, absentGreenJacobian, Matrix.of_apply, sub_apply, add_apply, smul_apply,
      zero_apply, smul_eq_mul, p₀, p₁, p₂, Real.sin_add, Real.sin_sub]
    ring
  have hpi : HasFDerivAt (absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ)
      (ContinuousLinearMap.pi L) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [hrow0, hrow1, hrow2]
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> rfl)

/-- Explicit factored characteristic polynomial of `absentGreenJacobian` at `E₁ = (0, 0, Δ)`,
exhibiting the eigenvalues `r₂`, `-x₁`, and `-γ₁ * cos(φ - Δ) - γ₂ * cos(ψ + Δ)`
(`\eqref{eq:ecoeigenvalues}`, line 392). -/
theorem charpoly_absentGreenJacobian_E₁ (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ) :
    (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₁ Δ)).charpoly =
      (X - C r₂) * (X - C (-x₁)) *
        (X - C (-γ₁ * Real.cos (φ - Δ) - γ₂ * Real.cos (ψ + Δ))) := by
  set J := absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₁ Δ)
  have h00 : J 0 0 = -x₁ := by simp [J, absentGreenJacobian, absentGreenE₁]; ring
  have h01 : J 0 1 = 0 := by simp [J, absentGreenJacobian, absentGreenE₁]
  have h02 : J 0 2 = 0 := by simp [J, absentGreenJacobian, absentGreenE₁]
  have h11 : J 1 1 = r₂ := by simp [J, absentGreenJacobian, absentGreenE₁]
  have h12 : J 1 2 = 0 := by simp [J, absentGreenJacobian, absentGreenE₁]
  have h22 : J 2 2 = -γ₁ * Real.cos (φ - Δ) - γ₂ * Real.cos (ψ + Δ) := by
    simp only [J, absentGreenJacobian, absentGreenE₁, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [centroidSinCoeff_def, centroidCosCoeff_def, stress₁_apply, stress₂_apply,
      Real.cos_sub, Real.cos_add]
    ring
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three,
    h00, h01, h02, h11, h12, h22]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, map_add, map_sub, map_mul, map_neg]
  ring

/-- Explicit factored characteristic polynomial of `absentGreenJacobian` at `E₂ = (0, 1, Δ)`,
exhibiting the eigenvalues `-r₂`, `β₂ * (sin Δ - 2) / 2 + α * r₁ / (1 + α) - x₁`, and
`-γ₂ * cos(ψ + Δ)` (`\eqref{eq:ecoeigenvalues}`, line 393). -/
theorem charpoly_absentGreenJacobian_E₂ (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ)
    (hα : 1 + α ≠ 0) :
    (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₂ Δ)).charpoly =
      (X - C (-r₂)) *
        (X - C (β₂ * (Real.sin Δ - 2) / 2 + α * r₁ / (1 + α) - x₁)) *
        (X - C (-γ₂ * Real.cos (ψ + Δ))) := by
  set J := absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₂ Δ)
  have h00 : J 0 0 = β₂ * (Real.sin Δ - 2) / 2 + α * r₁ / (1 + α) - x₁ := by
    simp only [J, absentGreenJacobian, absentGreenE₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show 2 * α * 1 + 2 = 2 * (1 + α) by ring]
    field_simp [hα]; ring
  have h01 : J 0 1 = 0 := by simp [J, absentGreenJacobian, absentGreenE₂]
  have h02 : J 0 2 = 0 := by simp [J, absentGreenJacobian, absentGreenE₂]
  have h11 : J 1 1 = -r₂ := by simp [J, absentGreenJacobian, absentGreenE₂]; ring
  have h12 : J 1 2 = 0 := by simp [J, absentGreenJacobian, absentGreenE₂]
  have h22 : J 2 2 = -γ₂ * Real.cos (ψ + Δ) := by
    simp only [J, absentGreenJacobian, absentGreenE₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [centroidSinCoeff_def, centroidCosCoeff_def, stress₁_apply, stress₂_apply, Real.cos_add]
    ring
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three,
    h00, h01, h02, h11, h12, h22]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, map_add, map_sub, map_mul, map_neg]
  ring

private lemma isHurwitzStable_iff_of_charpoly_eq_prod_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    {l₁ l₂ l₃ : ℝ} (hchar : M.charpoly = (X - C l₁) * (X - C l₂) * (X - C l₃)) :
    M.IsHurwitzStable ↔ l₁ < 0 ∧ l₂ < 0 ∧ l₃ < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  have haeval : ∀ z : ℂ, aeval z M.charpoly = (z - (l₁ : ℂ)) * (z - (l₂ : ℂ)) * (z - (l₃ : ℂ)) :=
    fun z ↦ by rw [hchar]; simp only [map_mul, map_sub, aeval_X, aeval_C]; rfl
  simp_rw [haeval, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨by simpa using h (l₁ : ℂ) (Or.inl (Or.inl rfl)),
      by simpa using h (l₂ : ℂ) (Or.inl (Or.inr rfl)),
      by simpa using h (l₃ : ℂ) (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3⟩ z ((rfl | rfl) | rfl)
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- Full Hurwitz stability equivalence for `E₁ = (0, 0, Δ)`: all three eigenvalues are negative iff
`r₂ < 0`, `0 < x₁`, and `0 < γ₁ * cos(φ - Δ) + γ₂ * cos(ψ + Δ)`. -/
theorem isHurwitzStable_absentGreen_E₁_iff (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ) :
    (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₁ Δ)).IsHurwitzStable ↔
      r₂ < 0 ∧ 0 < x₁ ∧ 0 < γ₁ * Real.cos (φ - Δ) + γ₂ * Real.cos (ψ + Δ) := by
  rw [isHurwitzStable_iff_of_charpoly_eq_prod_three
    (charpoly_absentGreenJacobian_E₁ r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ)]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- **Perpetual instability of `E₁`** (`supplement.tex`, line 404): for every positive Red
recruitment rate `0 < r₂`, `r₂` is an eigenvalue of the Jacobian at `E₁` and `E₁` is never Hurwitz
stable. -/
theorem not_isHurwitzStable_absentGreen_E₁ (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ)
    (hr₂ : 0 < r₂) :
    aeval (r₂ : ℂ)
        (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₁ Δ)).charpoly = 0 ∧
      ¬ (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₁ Δ)).IsHurwitzStable := by
  constructor
  · rw [charpoly_absentGreenJacobian_E₁]
    simp only [map_mul, map_sub, aeval_X, aeval_C]
    change ((r₂ : ℂ) - (r₂ : ℂ)) * _ * _ = 0; ring
  · rw [isHurwitzStable_absentGreen_E₁_iff]; rintro ⟨hneg, _, _⟩; linarith

/-- Functional extinction threshold `P_D = 10^{-4}` below which a population is treated as defeated
in the numerical basin-of-attraction simulations (`supplement.tex`, line 408). -/
noncomputable def absentGreenExtinctionThreshold : ℝ := 1 / 10000

/-- **Hurwitz stability criterion for `E₂ = (0, 1, Δ)`**: for `0 < r₂`, `0 < γ₂`, and `1 + α ≠ 0`,
the Jacobian at `E₂` is Hurwitz stable if and only if
`(α * r₁ / (1 + α) - x₁) / (1 - Real.sin Δ / 2) < β₂` and `0 < Real.cos (ψ + Δ)`. -/
theorem isHurwitzStable_absentGreen_E₂_iff (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ)
    (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂) (hα : 1 + α ≠ 0) :
    (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₂ Δ)).IsHurwitzStable ↔
      (α * r₁ / (1 + α) - x₁) / (1 - Real.sin Δ / 2) < β₂ ∧ 0 < Real.cos (ψ + Δ) := by
  rw [isHurwitzStable_iff_of_charpoly_eq_prod_three
    (charpoly_absentGreenJacobian_E₂ r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ hα)]
  have hden : 0 < 1 - Real.sin Δ / 2 := by linarith [Real.sin_le_one Δ]
  have hl₁ : -r₂ < 0 := by linarith
  have hl₂ : β₂ * (Real.sin Δ - 2) / 2 + α * r₁ / (1 + α) - x₁ < 0 ↔
      (α * r₁ / (1 + α) - x₁) / (1 - Real.sin Δ / 2) < β₂ := by
    rw [div_lt_iff₀ hden]; constructor <;> intro h <;> linarith
  have hl₃ : -γ₂ * Real.cos (ψ + Δ) < 0 ↔ 0 < Real.cos (ψ + Δ) :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  simp only [hl₁, true_and, hl₂, hl₃]

/-- Exact open-interval $2\pi$-periodic characterization of strict cosine positivity:
`0 < Real.cos θ` iff `θ` lies in `(-π / 2 + 2 * π * k, π / 2 + 2 * π * k)` for some `k : ℤ`. -/
theorem cos_pos_iff_exists_int_Ioo (θ : ℝ) :
    0 < Real.cos θ ↔
      ∃ k : ℤ, -Real.pi / 2 + 2 * Real.pi * k < θ ∧ θ < Real.pi / 2 + 2 * Real.pi * k := by
  constructor
  · intro hcos
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
    set u : ℝ := θ - 2 * Real.pi * k
    have hu_ge : -Real.pi ≤ u := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
      dsimp only [u, k] at *; linarith
    have hu_lt : u < Real.pi := by
      have h1 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
      dsimp only [u, k] at *; linarith
    have hcos_u : 0 < Real.cos u := by
      rwa [show θ = u + (k : ℤ) * (2 * Real.pi) by dsimp only [u]; ring,
        Real.cos_add_int_mul_two_pi] at hcos
    have hu_gt : -Real.pi / 2 < u := by
      by_contra hle; push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc (x := u + Real.pi) ⟨by linarith, by linarith⟩
      rw [Real.cos_add_pi] at hnn; linarith
    have hu_lt' : u < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hnn := Real.cos_nonneg_of_mem_Icc (x := Real.pi - u) ⟨by linarith, by linarith⟩
      rw [Real.cos_pi_sub] at hnn; linarith
    exact ⟨k, by dsimp only [u] at hu_gt; linarith, by dsimp only [u] at hu_lt'; linarith⟩
  · rintro ⟨k, hlo, hhi⟩
    set u : ℝ := θ - 2 * Real.pi * k
    rw [show θ = u + (k : ℤ) * (2 * Real.pi) by dsimp only [u]; ring, Real.cos_add_int_mul_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩

/-- Repaired $2\pi$-periodic open-interval Hurwitz stability criterion for `E₂`. -/
theorem isHurwitzStable_absentGreen_E₂_iff_open_interval
    (r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ : ℝ)
    (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂) (hα : 1 + α ≠ 0) :
    (absentGreenJacobian r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ (absentGreenE₂ Δ)).IsHurwitzStable ↔
      (α * r₁ / (1 + α) - x₁) / (1 - Real.sin Δ / 2) < β₂ ∧
        ∃ k : ℤ, -Real.pi / 2 + 2 * Real.pi * k < ψ + Δ ∧
          ψ + Δ < Real.pi / 2 + 2 * Real.pi * k := by
  rw [isHurwitzStable_absentGreen_E₂_iff r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ hr₂ hγ₂ hα,
    cos_pos_iff_exists_int_Ioo]

/-- **Supplement Section 3 line 401 erratum counterexample**: the printed closed-interval
$\pi$-periodic condition `-π / 2 + π * k ≤ ψ + Δ ≤ π / 2 + π * k` fails at both:
1. odd period `k = 1` (`ψ = 0, μ = 0, Δ = π, β₂ = 3`), where `E₂` is a genuine equilibrium and the
   printed inequalities hold strictly, yet `1` is a positive eigenvalue of the Jacobian; and
2. closed boundary `k = 0` (`ψ = 0, μ = 1, Δ = π / 2, β₂ = 6`), where `E₂` is a genuine
   equilibrium and the printed inequality holds at the endpoint, yet `0` is an eigenvalue. -/
theorem printed_absentGreen_E₂_period_pi_discrepancy :
    (absentGreenVecField 3 (5 / 2) 20 (15 / 2) 3 1 (1 / 4) 0 1 1 0 0 (absentGreenE₂ Real.pi) = 0 ∧
      ((20 : ℝ) * 3 / (1 + 20) - 1 / 4) / (1 - Real.sin Real.pi / 2) < 3 ∧
      -Real.pi / 2 + Real.pi * (1 : ℤ) ≤ 0 + Real.pi ∧
      0 + Real.pi ≤ Real.pi / 2 + Real.pi * (1 : ℤ) ∧
      aeval (1 : ℂ) (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 3 1 (1 / 4) 1 1 0 0
        (absentGreenE₂ Real.pi)).charpoly = 0 ∧
      ¬ (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 3 1 (1 / 4) 1 1 0 0
        (absentGreenE₂ Real.pi)).IsHurwitzStable) ∧
    (absentGreenVecField 3 (5 / 2) 20 (15 / 2) 6 1 (1 / 4) 1 1 1 0 0
        (absentGreenE₂ (Real.pi / 2)) = 0 ∧
      ((20 : ℝ) * 3 / (1 + 20) - 1 / 4) / (1 - Real.sin (Real.pi / 2) / 2) < 6 ∧
      -Real.pi / 2 + Real.pi * (0 : ℤ) ≤ 0 + Real.pi / 2 ∧
      0 + Real.pi / 2 ≤ Real.pi / 2 + Real.pi * (0 : ℤ) ∧
      aeval (0 : ℂ) (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 6 1 (1 / 4) 1 1 0 0
        (absentGreenE₂ (Real.pi / 2))).charpoly = 0 ∧
      ¬ (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 6 1 (1 / 4) 1 1 0 0
        (absentGreenE₂ (Real.pi / 2))).IsHurwitzStable) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · refine ⟨absentGreenVecField_E₂_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [centroidODE_def, centroidCosCoeff_def, centroidSinCoeff_def]
    · simp only [Real.sin_pi]; norm_num
    · push_cast; linarith
    · push_cast; linarith
    · rw [charpoly_absentGreenJacobian_E₂ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num)]
      simp only [zero_add, Real.cos_pi, mul_neg, mul_one, neg_neg, map_mul, map_sub, aeval_X,
        aeval_C, map_one]; ring
    · rw [isHurwitzStable_absentGreen_E₂_iff _ _ _ _ _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num)]
      simp only [zero_add, Real.cos_pi]; norm_num
  · refine ⟨absentGreenVecField_E₂_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [centroidODE_def, centroidCosCoeff_def, centroidSinCoeff_def, Real.sin_pi_div_two]
    · simp only [Real.sin_pi_div_two]; norm_num
    · push_cast; linarith
    · push_cast; linarith
    · rw [charpoly_absentGreenJacobian_E₂ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num)]
      simp only [zero_add, Real.cos_pi_div_two, mul_zero, map_mul, map_sub, aeval_X, aeval_C,
        map_zero]; ring
    · rw [isHurwitzStable_absentGreen_E₂_iff _ _ _ _ _ _ _ _ _ _ _ _
        (by norm_num) (by norm_num) (by norm_num)]
      simp only [zero_add, Real.cos_pi_div_two]; norm_num

/-- **Nonlinear Poincaré–Lyapunov local exponential stability of `E₂`**: whenever `E₂ = (0, 1, Δ)`
is a centroid equilibrium satisfying the strict Hurwitz stability inequalities and the Holling
denominators `1 + α` and `1 + τ * β₁` are nonzero, every trajectory starting sufficiently close to
`E₂` remains in the prescribed open `r`-ball and decays exponentially to `E₂`. -/
theorem exists_ball_localExpDecay_absentGreen_E₂
    (r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ Δ r : ℝ)
    (hr : 0 < r) (hr₂ : 0 < r₂) (hγ₂ : 0 < γ₂)
    (hα : 1 + α ≠ 0) (hτ : 1 + τ * β₁ ≠ 0)
    (hΔ : centroidODE μ (centroidCosCoeff γ₁ γ₂ φ ψ 0 1)
      (centroidSinCoeff γ₁ γ₂ φ ψ 0 1) Δ = 0)
    (hβ₂ : (α * r₁ / (1 + α) - x₁) / (1 - Real.sin Δ / 2) < β₂)
    (hcos : 0 < Real.cos (ψ + Δ)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α₀ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ (x t))
            (Set.Ici 0) t) →
        ‖x 0 - absentGreenE₂ Δ‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - absentGreenE₂ Δ‖ < r ∧
          ‖x t - absentGreenE₂ Δ‖ ≤ K * Real.exp (-α₀ * t) * ‖x 0 - absentGreenE₂ Δ‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (absentGreenVecField_E₂_eq_zero r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ Δ hΔ)
    (hasFDerivAt_absentGreenVecField r₁ r₂ α β₁ β₂ τ x₁ μ γ₁ γ₂ φ ψ
      (by simpa [absentGreenE₂] using hα) (by simpa [absentGreenE₂] using hτ))
    ((isHurwitzStable_absentGreen_E₂_iff r₁ r₂ α β₁ β₂ τ x₁ γ₁ γ₂ φ ψ Δ hr₂ hγ₂ hα).mpr
      ⟨hβ₂, hcos⟩)

/-- **Supplement Section 3 benchmark non-vacuity witness**: at the exact nondimensional parameters
`γ₁ = 1, γ₂ = 1, ψ = 0, β₂ = 2, r₁ = 3, r₂ = 2.5, α = 20, τ = 1, x₁ = 0.25, β₁ = 7.5`
(`supplement.tex`, line 410) with `μ = -4 / 5` and `φ = 0`:
* at `E₂ = (0, 1, Δ₂)` with `Δ₂ = centroidFixedPoint (-4 / 5) 1 0 = 2 * arctan (-1 / 2)`
  (`sin Δ₂ = -4 / 5`, `cos Δ₂ = 3 / 5`), `E₂` is an equilibrium, Hurwitz stable, and nonlinearly
  locally exponentially stable inside the ball of radius `1 / 2`;
* at `E₁ = (0, 0, Δ₁)` with `Δ₁ = centroidFixedPoint (-4 / 5) 2 0`, `E₁` is an equilibrium that
  is perpetually unstable (`¬ IsHurwitzStable`). -/
theorem supplement3_benchmark_witness :
    let Δ₂ := centroidFixedPoint (-4 / 5) (centroidCosCoeff 1 1 0 0 0 1)
      (centroidSinCoeff 1 1 0 0 0 1)
    let Δ₁ := centroidFixedPoint (-4 / 5) (centroidCosCoeff 1 1 0 0 0 0)
      (centroidSinCoeff 1 1 0 0 0 0)
    absentGreenVecField 3 (5 / 2) 20 (15 / 2) 2 1 (1 / 4) (-4 / 5) 1 1 0 0
        (absentGreenE₂ Δ₂) = 0 ∧
      (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 2 1 (1 / 4) 1 1 0 0
        (absentGreenE₂ Δ₂)).IsHurwitzStable ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ α₀ > (0 : ℝ),
        ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x
              (absentGreenVecField 3 (5 / 2) 20 (15 / 2) 2 1 (1 / 4) (-4 / 5) 1 1 0 0 (x t))
              (Set.Ici 0) t) →
          ‖x 0 - absentGreenE₂ Δ₂‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - absentGreenE₂ Δ₂‖ < 1 / 2 ∧
            ‖x t - absentGreenE₂ Δ₂‖ ≤ K * Real.exp (-α₀ * t) * ‖x 0 - absentGreenE₂ Δ₂‖) ∧
      absentGreenVecField 3 (5 / 2) 20 (15 / 2) 2 1 (1 / 4) (-4 / 5) 1 1 0 0
        (absentGreenE₁ Δ₁) = 0 ∧
      ¬ (absentGreenJacobian 3 (5 / 2) 20 (15 / 2) 2 1 (1 / 4) 1 1 0 0
        (absentGreenE₁ Δ₁)).IsHurwitzStable := by
  dsimp only
  have hC₂ : centroidCosCoeff 1 1 0 0 0 1 = 1 := by simp [centroidCosCoeff_def]
  have hS₂ : centroidSinCoeff 1 1 0 0 0 1 = 0 := by simp [centroidSinCoeff_def]
  have hC₁ : centroidCosCoeff 1 1 0 0 0 0 = 2 := by simp [centroidCosCoeff_def]; norm_num
  have hS₁ : centroidSinCoeff 1 1 0 0 0 0 = 0 := by simp [centroidSinCoeff_def]
  have hK₂ : centroidDiscriminant (-4 / 5) 1 0 = 9 / 25 := by
    rw [centroidDiscriminant_def]; norm_num
  have hK₁ : 0 ≤ centroidDiscriminant (-4 / 5) 2 0 := by rw [centroidDiscriminant_def]; norm_num
  set Δ₂ := centroidFixedPoint (-4 / 5) (centroidCosCoeff 1 1 0 0 0 1)
    (centroidSinCoeff 1 1 0 0 0 1)
  have hΔ₂_eq : Δ₂ = 2 * Real.arctan (-1 / 2) := by
    dsimp only [Δ₂]; rw [hC₂, hS₂, centroidFixedPoint_def, hK₂,
      show Real.sqrt (9 / 25 : ℝ) = 3 / 5 by
        rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hsin_Δ₂ : Real.sin Δ₂ = -4 / 5 := by
    rw [hΔ₂_eq, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2) * Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2) = 5 / 4 := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    calc
      2 * ((-1 / 2 : ℝ) / Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2)) *
          (1 / Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2))
          = -1 / (Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2) * Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2)) := by ring
      _ = -1 / (5 / 4) := by rw [hsq]
      _ = -4 / 5 := by norm_num
  have hcos_Δ₂ : Real.cos Δ₂ = 3 / 5 := by
    rw [hΔ₂_eq, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (-1 / 2) ^ 2)]
    norm_num
  have hODE₂ : centroidODE (-4 / 5) (centroidCosCoeff 1 1 0 0 0 1)
      (centroidSinCoeff 1 1 0 0 0 1) Δ₂ = 0 :=
    centroidODE_centroidFixedPoint (by rw [hS₂]; norm_num) (by rw [hC₂, hS₂, hK₂]; norm_num)
  have hβ₂_lt : ((20 : ℝ) * 3 / (1 + 20) - 1 / 4) / (1 - Real.sin Δ₂ / 2) < 2 := by
    rw [hsin_Δ₂]; norm_num
  have hcos_pos : 0 < Real.cos (0 + Δ₂) := by rw [zero_add, hcos_Δ₂]; norm_num
  refine ⟨absentGreenVecField_E₂_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ hODE₂,
    (isHurwitzStable_absentGreen_E₂_iff _ _ _ _ _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num)).mpr ⟨hβ₂_lt, hcos_pos⟩,
    exists_ball_localExpDecay_absentGreen_E₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hODE₂ hβ₂_lt hcos_pos,
    absentGreenVecField_E₁_centroidFixedPoint_eq_zero _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hS₁]; norm_num) (by rw [hC₁, hS₁]; exact hK₁),
    (not_isHurwitzStable_absentGreen_E₁ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num)).2⟩

end Papers.arxiv_2212_07029
