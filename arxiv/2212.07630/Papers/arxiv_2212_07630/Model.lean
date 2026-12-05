module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gholam Reza Rokni Lamouki, Mahmoud Soufbaf,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Transform

/-!
# Competitive Lotka–Volterra / Rosenzweig–MacArthur (LV-RM) Model and Nondimensionalization

This module formalizes the dimensional and dimensionless competitive Lotka–Volterra /
Rosenzweig–MacArthur (LV-RM) equations, the population-manifold averaging functionals, the
logistic population-size ODEs, the functional response ratio, and the relative competition
asymmetry coefficients.

## Main declarations

* `Papers.arxiv_2212_07630.DimRates`, `Papers.arxiv_2212_07630.LVRMCoefficients`:
  dimensional parameter vector and dimensionless parameter vector $\varphi$.
* `Papers.arxiv_2212_07630.dimLVRMField`, `Papers.arxiv_2212_07630.lvrmField`,
  `Papers.arxiv_2212_07630.lvrmFieldEuclidean`: dimensional and dimensionless LV-RM vector fields
  on `Fin 3 → ℝ` and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2212_07630.rescaleState`, `Papers.arxiv_2212_07630.toLVRMCoefficients`,
  `Papers.arxiv_2212_07630.isIntegralCurveOn_dimLVRMField_iff`: exact nondimensionalization
  equivalence between the dimensional and dimensionless ODE trajectories.
* `Papers.arxiv_2212_07630.populationSize`, `Papers.arxiv_2212_07630.averagedSuccess`,
  `Papers.arxiv_2212_07630.logisticPopField`: population-manifold averaging functionals and
  logistic population growth equations.
* `Papers.arxiv_2212_07630.functionalResponseRatio`,
  `Papers.arxiv_2212_07630.competitionAsymmetry`: functional response ratio and relative
  competition asymmetry ratios.
* `Papers.arxiv_2212_07630.positiveDenominatorSet`,
  `Papers.arxiv_2212_07630.contDiffOn_lvrmField`: $C^\infty$ regularity of the dimensionless
  vector field on the open positive-denominator domain.

## Source correspondence

- `RO_LV-RM.tex` (`arXiv:2212.07630`, Section 1):
  - Eq. `(eq1)` (L88–94): `dimLVRMField`.
  - Eq. `(eq5)` (L99–105) & L134–136: `populationSize`, `averagedSuccess`,
    `averagedSuccess_nonneg`, `averagedSuccess_eq_zero_of_ae`.
  - Eq. `(eq12)` (L109–115): `logisticPopField`.
  - Eq. `(eq0)` (L121–129): `functionalResponseRatio`, `functionalResponseRatio_eq_ratio`.
  - Eq. `(eq2)` & `(eq4)` (L171–180): `rescaleState`, `toLVRMCoefficients`.
  - Eq. `(eq6)` (L184–190): `lvrmField`, `isIntegralCurveOn_dimLVRMField_iff`.
  - Eq. `(eq17)` (L410–414): `competitionAsymmetry`, `competitionAsymmetry_mul_symm`.

## Formalization Notes

None in this module.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

open Filter MeasureTheory Set
open scoped Pointwise Topology

/-! ### 1. Dimensional and Dimensionless Parameter Records -/

/-- Dimensional parameters of the three-species LV-RM competitive system:
intrinsic growth rate `rho`, carrying capacity `K`, attack rates `gammaY, gammaZ`,
handling times `muY, muZ`, death rates `mY, mZ`, and interference coefficients
`alphaYZ, alphaZY`. -/
@[ext]
structure DimRates where
  /-- Intrinsic growth rate `ρ` of the shared resource. -/
  rho : ℝ
  /-- Carrying capacity `K` of the environment. -/
  K : ℝ
  /-- Attack rate `γ_y` of consumer 1. -/
  gammaY : ℝ
  /-- Attack rate `γ_z` of consumer 2. -/
  gammaZ : ℝ
  /-- Handling time `μ_y` of consumer 1. -/
  muY : ℝ
  /-- Handling time `μ_z` of consumer 2. -/
  muZ : ℝ
  /-- Death rate `m_y` of consumer 1. -/
  mY : ℝ
  /-- Death rate `m_z` of consumer 2. -/
  mZ : ℝ
  /-- Competition effect `α_{yz}` from consumer 2 on consumer 1. -/
  alphaYZ : ℝ
  /-- Competition effect `α_{zy}` from consumer 1 on consumer 2. -/
  alphaZY : ℝ

/-- Strict positivity predicate for dimensional LV-RM parameters. -/
@[expose] def DimRates.IsPositive (p : DimRates) : Prop :=
  0 < p.rho ∧ 0 < p.K ∧ 0 < p.gammaY ∧ 0 < p.gammaZ ∧ 0 < p.muY ∧
    0 < p.muZ ∧ 0 < p.mY ∧ 0 < p.mZ ∧ 0 < p.alphaYZ ∧ 0 < p.alphaZY

/-- Characterization of `DimRates.IsPositive`. -/
@[simp, grind =]
lemma DimRates.isPositive_iff (p : DimRates) :
    p.IsPositive ↔ 0 < p.rho ∧ 0 < p.K ∧ 0 < p.gammaY ∧ 0 < p.gammaZ ∧ 0 < p.muY ∧
      0 < p.muZ ∧ 0 < p.mY ∧ 0 < p.mZ ∧ 0 < p.alphaYZ ∧ 0 < p.alphaZY :=
  Iff.rfl

/-- Dimensionless parameter vector `φ = (a, b, c, d, μ, ν, α, β)` of the normalized LV-RM
system. -/
@[ext]
structure LVRMCoefficients where
  /-- Dimensionless handling parameter `a = γ_y μ_y K`. -/
  a : ℝ
  /-- Dimensionless handling parameter `b = γ_z μ_z K`. -/
  b : ℝ
  /-- Dimensionless attack-to-growth ratio `c = K γ_y / ρ`. -/
  c : ℝ
  /-- Dimensionless attack-to-growth ratio `d = K γ_z / ρ`. -/
  d : ℝ
  /-- Dimensionless death rate `μ = m_y / ρ` of consumer 1. -/
  mu : ℝ
  /-- Dimensionless death rate `ν = m_z / ρ` of consumer 2. -/
  nu : ℝ
  /-- Dimensionless competition coefficient `α = α_{yz} / γ_z`. -/
  alpha : ℝ
  /-- Dimensionless competition coefficient `β = α_{zy} / γ_y`. -/
  beta : ℝ

/-- Strict positivity of all eight dimensionless LV-RM coefficients. -/
@[expose] def LVRMCoefficients.IsPositive (φ : LVRMCoefficients) : Prop :=
  0 < φ.a ∧ 0 < φ.b ∧ 0 < φ.c ∧ 0 < φ.d ∧
    0 < φ.mu ∧ 0 < φ.nu ∧ 0 < φ.alpha ∧ 0 < φ.beta

/-- Characterization of `LVRMCoefficients.IsPositive`. -/
@[simp, grind =]
lemma LVRMCoefficients.isPositive_iff (φ : LVRMCoefficients) :
    φ.IsPositive ↔ 0 < φ.a ∧ 0 < φ.b ∧ 0 < φ.c ∧ 0 < φ.d ∧
      0 < φ.mu ∧ 0 < φ.nu ∧ 0 < φ.alpha ∧ 0 < φ.beta :=
  Iff.rfl

/-- Nonnegativity of the Holling type II saturation constants `a` and `b`. -/
@[expose] def LVRMCoefficients.IsNonnegSaturation (φ : LVRMCoefficients) : Prop :=
  0 ≤ φ.a ∧ 0 ≤ φ.b

/-- Characterization of `LVRMCoefficients.IsNonnegSaturation`. -/
@[simp, grind =]
lemma LVRMCoefficients.isNonnegSaturation_iff (φ : LVRMCoefficients) :
    φ.IsNonnegSaturation ↔ 0 ≤ φ.a ∧ 0 ≤ φ.b :=
  Iff.rfl

/-- Positivity implies nonnegativity of the saturation constants. -/
lemma LVRMCoefficients.IsPositive.isNonnegSaturation {φ : LVRMCoefficients}
    (h : φ.IsPositive) : φ.IsNonnegSaturation :=
  ⟨h.1.le, h.2.1.le⟩

/-- Symmetric consumer condition `a = b`, `c = d`, `μ = ν`. -/
@[expose] def LVRMCoefficients.IsConsumerSymmetric (φ : LVRMCoefficients) : Prop :=
  φ.a = φ.b ∧ φ.c = φ.d ∧ φ.mu = φ.nu

/-- Characterization of `LVRMCoefficients.IsConsumerSymmetric`. -/
@[simp, grind =]
lemma LVRMCoefficients.isConsumerSymmetric_iff (φ : LVRMCoefficients) :
    φ.IsConsumerSymmetric ↔ φ.a = φ.b ∧ φ.c = φ.d ∧ φ.mu = φ.nu :=
  Iff.rfl

/-! ### 2. Dimensional and Dimensionless Vector Fields & Rescaling -/

/-- Reparameterization map from dimensional rates `p` to dimensionless LV-RM coefficients. -/
@[expose] def toLVRMCoefficients (p : DimRates) : LVRMCoefficients where
  a := p.gammaY * p.muY * p.K
  b := p.gammaZ * p.muZ * p.K
  c := p.K * p.gammaY / p.rho
  d := p.K * p.gammaZ / p.rho
  mu := p.mY / p.rho
  nu := p.mZ / p.rho
  alpha := p.alphaYZ / p.gammaZ
  beta := p.alphaZY / p.gammaY

/-- Definitional formula for `toLVRMCoefficients`. -/
lemma toLVRMCoefficients_def (p : DimRates) :
    toLVRMCoefficients p =
      { a := p.gammaY * p.muY * p.K
        b := p.gammaZ * p.muZ * p.K
        c := p.K * p.gammaY / p.rho
        d := p.K * p.gammaZ / p.rho
        mu := p.mY / p.rho
        nu := p.mZ / p.rho
        alpha := p.alphaYZ / p.gammaZ
        beta := p.alphaZY / p.gammaY } :=
  rfl

@[simp, grind =]
lemma toLVRMCoefficients_a (p : DimRates) :
    (toLVRMCoefficients p).a = p.gammaY * p.muY * p.K := rfl

@[simp, grind =]
lemma toLVRMCoefficients_b (p : DimRates) :
    (toLVRMCoefficients p).b = p.gammaZ * p.muZ * p.K := rfl

@[simp, grind =]
lemma toLVRMCoefficients_c (p : DimRates) :
    (toLVRMCoefficients p).c = p.K * p.gammaY / p.rho := rfl

@[simp, grind =]
lemma toLVRMCoefficients_d (p : DimRates) :
    (toLVRMCoefficients p).d = p.K * p.gammaZ / p.rho := rfl

@[simp, grind =]
lemma toLVRMCoefficients_mu (p : DimRates) :
    (toLVRMCoefficients p).mu = p.mY / p.rho := rfl

@[simp, grind =]
lemma toLVRMCoefficients_nu (p : DimRates) :
    (toLVRMCoefficients p).nu = p.mZ / p.rho := rfl

@[simp, grind =]
lemma toLVRMCoefficients_alpha (p : DimRates) :
    (toLVRMCoefficients p).alpha = p.alphaYZ / p.gammaZ := rfl

@[simp, grind =]
lemma toLVRMCoefficients_beta (p : DimRates) :
    (toLVRMCoefficients p).beta = p.alphaZY / p.gammaY := rfl

/-- Strictly positive dimensional parameters map to strictly positive dimensionless
coefficients. -/
lemma DimRates.IsPositive.toLVRMCoefficients_isPositive {p : DimRates}
    (hp : p.IsPositive) : (toLVRMCoefficients p).IsPositive := by
  rcases hp with ⟨hrho, hK, hgY, hgZ, hmuY, hmuZ, hmY, hmZ, haYZ, haZY⟩
  refine ⟨mul_pos (mul_pos hgY hmuY) hK, mul_pos (mul_pos hgZ hmuZ) hK,
    div_pos (mul_pos hK hgY) hrho, div_pos (mul_pos hK hgZ) hrho,
    div_pos hmY hrho, div_pos hmZ hrho, div_pos haYZ hgZ, div_pos haZY hgY⟩

/-- State rescaling `(X, Y, Z) ↦ (X / K, (γ_y / ρ) Y, (γ_z / ρ) Z)`. -/
@[expose] def rescaleState (p : DimRates) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / p.K, (p.gammaY / p.rho) * x 1, (p.gammaZ / p.rho) * x 2]

/-- Definitional formula for `rescaleState`. -/
lemma rescaleState_def (p : DimRates) :
    rescaleState p = fun x ↦
      ![x 0 / p.K, (p.gammaY / p.rho) * x 1, (p.gammaZ / p.rho) * x 2] :=
  rfl

@[simp, grind =]
lemma rescaleState_zero (p : DimRates) (x : Fin 3 → ℝ) :
    rescaleState p x 0 = x 0 / p.K := rfl

@[simp, grind =]
lemma rescaleState_one (p : DimRates) (x : Fin 3 → ℝ) :
    rescaleState p x 1 = (p.gammaY / p.rho) * x 1 := rfl

@[simp, grind =]
lemma rescaleState_two (p : DimRates) (x : Fin 3 → ℝ) :
    rescaleState p x 2 = (p.gammaZ / p.rho) * x 2 := rfl

/-- Linear equivalence version of `rescaleState` when `ρ, K, γ_y, γ_z ≠ 0`. -/
@[expose] def rescaleEquiv (p : DimRates) (hrho : p.rho ≠ 0) (hK : p.K ≠ 0)
    (hgY : p.gammaY ≠ 0) (hgZ : p.gammaZ ≠ 0) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  { toFun := rescaleState p
    invFun := fun y ↦ ![p.K * y 0, (p.rho / p.gammaY) * y 1, (p.rho / p.gammaZ) * y 2]
    map_add' := fun x₁ x₂ ↦ by
      ext i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [add_div, mul_add]
    map_smul' := fun c x ↦ by
      ext i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [mul_div_assoc] <;> ring
    left_inv := fun x ↦ by
      ext i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp <;> field_simp [hrho, hK, hgY, hgZ]
    right_inv := fun y ↦ by
      ext i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp <;> field_simp [hrho, hK, hgY, hgZ]
    continuous_toFun := by
      refine continuous_pi fun i ↦ ?_
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [rescaleState_zero]; fun_prop
      · simp only [rescaleState_one]; fun_prop
      · simp only [rescaleState_two]; fun_prop
    continuous_invFun := by
      refine continuous_pi fun i ↦ ?_
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [Matrix.cons_val_zero]; fun_prop
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
      · simp only [Matrix.cons_val]; fun_prop }

@[simp, grind =]
lemma rescaleEquiv_apply (p : DimRates) (hrho : p.rho ≠ 0) (hK : p.K ≠ 0)
    (hgY : p.gammaY ≠ 0) (hgZ : p.gammaZ ≠ 0) (x : Fin 3 → ℝ) :
    rescaleEquiv p hrho hK hgY hgZ x = rescaleState p x := rfl

/-- Dimensional LV-RM vector field on `Fin 3 → ℝ` (coordinates `(X, Y, Z)`). -/
@[expose] def dimLVRMField (p : DimRates) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (p.rho * (1 - x 0 / p.K)
      - p.gammaY * x 1 / (1 + p.gammaY * p.muY * x 0)
      - p.gammaZ * x 2 / (1 + p.gammaZ * p.muZ * x 0)),
    x 1 * (p.gammaY * x 0 / (1 + p.gammaY * p.muY * x 0) - p.mY - p.alphaYZ * x 2),
    x 2 * (p.gammaZ * x 0 / (1 + p.gammaZ * p.muZ * x 0) - p.mZ - p.alphaZY * x 1)]

/-- Definitional formula for `dimLVRMField`. -/
lemma dimLVRMField_def (p : DimRates) :
    dimLVRMField p = fun x ↦
      ![x 0 * (p.rho * (1 - x 0 / p.K)
          - p.gammaY * x 1 / (1 + p.gammaY * p.muY * x 0)
          - p.gammaZ * x 2 / (1 + p.gammaZ * p.muZ * x 0)),
        x 1 * (p.gammaY * x 0 / (1 + p.gammaY * p.muY * x 0) - p.mY - p.alphaYZ * x 2),
        x 2 * (p.gammaZ * x 0 / (1 + p.gammaZ * p.muZ * x 0) - p.mZ - p.alphaZY * x 1)] :=
  rfl

@[simp, grind =]
lemma dimLVRMField_zero (p : DimRates) (x : Fin 3 → ℝ) :
    dimLVRMField p x 0 =
      x 0 * (p.rho * (1 - x 0 / p.K)
        - p.gammaY * x 1 / (1 + p.gammaY * p.muY * x 0)
        - p.gammaZ * x 2 / (1 + p.gammaZ * p.muZ * x 0)) := rfl

@[simp, grind =]
lemma dimLVRMField_one (p : DimRates) (x : Fin 3 → ℝ) :
    dimLVRMField p x 1 =
      x 1 * (p.gammaY * x 0 / (1 + p.gammaY * p.muY * x 0) - p.mY - p.alphaYZ * x 2) := rfl

@[simp, grind =]
lemma dimLVRMField_two (p : DimRates) (x : Fin 3 → ℝ) :
    dimLVRMField p x 2 =
      x 2 * (p.gammaZ * x 0 / (1 + p.gammaZ * p.muZ * x 0) - p.mZ - p.alphaZY * x 1) := rfl

/-- Dimensionless LV-RM vector field on `Fin 3 → ℝ` (coordinates `(X, Y, Z)`). -/
@[expose] def lvrmField (φ : LVRMCoefficients) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 0) - x 0 * x 1 / (1 + φ.a * x 0) - x 0 * x 2 / (1 + φ.b * x 0),
    φ.c * x 0 * x 1 / (1 + φ.a * x 0) - φ.mu * x 1 - φ.alpha * x 1 * x 2,
    φ.d * x 0 * x 2 / (1 + φ.b * x 0) - φ.nu * x 2 - φ.beta * x 2 * x 1]

/-- Definitional formula for `lvrmField`. -/
lemma lvrmField_def (φ : LVRMCoefficients) :
    lvrmField φ = fun x ↦
      ![x 0 * (1 - x 0) - x 0 * x 1 / (1 + φ.a * x 0) - x 0 * x 2 / (1 + φ.b * x 0),
        φ.c * x 0 * x 1 / (1 + φ.a * x 0) - φ.mu * x 1 - φ.alpha * x 1 * x 2,
        φ.d * x 0 * x 2 / (1 + φ.b * x 0) - φ.nu * x 2 - φ.beta * x 2 * x 1] :=
  rfl

@[simp, grind =]
lemma lvrmField_zero (φ : LVRMCoefficients) (x : Fin 3 → ℝ) :
    lvrmField φ x 0 =
      x 0 * (1 - x 0) - x 0 * x 1 / (1 + φ.a * x 0) - x 0 * x 2 / (1 + φ.b * x 0) := rfl

@[simp, grind =]
lemma lvrmField_one (φ : LVRMCoefficients) (x : Fin 3 → ℝ) :
    lvrmField φ x 1 =
      φ.c * x 0 * x 1 / (1 + φ.a * x 0) - φ.mu * x 1 - φ.alpha * x 1 * x 2 := rfl

@[simp, grind =]
lemma lvrmField_two (φ : LVRMCoefficients) (x : Fin 3 → ℝ) :
    lvrmField φ x 2 =
      φ.d * x 0 * x 2 / (1 + φ.b * x 0) - φ.nu * x 2 - φ.beta * x 2 * x 1 := rfl

/-- Dimensionless LV-RM vector field transported onto `EuclideanSpace ℝ (Fin 3)` via
`WithLp.equiv 2`. -/
@[expose] def lvrmFieldEuclidean (φ : LVRMCoefficients)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (lvrmField φ (WithLp.equiv 2 (Fin 3 → ℝ) x))

/-- Definitional formula for `lvrmFieldEuclidean`. -/
lemma lvrmFieldEuclidean_def (φ : LVRMCoefficients) :
    lvrmFieldEuclidean φ = fun x ↦
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (lvrmField φ (WithLp.equiv 2 (Fin 3 → ℝ) x)) :=
  rfl

@[simp, grind =]
lemma lvrmFieldEuclidean_apply (φ : LVRMCoefficients)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lvrmFieldEuclidean φ x i = lvrmField φ (fun j ↦ x j) i :=
  rfl

/-- Exact algebraic conjugation identity relating `dimLVRMField` and `lvrmField` under
`rescaleState`. -/
theorem rescaleState_dimLVRMField (p : DimRates) (hrho : p.rho ≠ 0) (hK : p.K ≠ 0)
    (hgY : p.gammaY ≠ 0) (hgZ : p.gammaZ ≠ 0) (x : Fin 3 → ℝ) :
    rescaleState p (dimLVRMField p x) =
      p.rho • lvrmField (toLVRMCoefficients p) (rescaleState p x) := by
  ext i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simp only [rescaleState_zero, dimLVRMField_zero, Pi.smul_apply, smul_eq_mul,
      lvrmField_zero, toLVRMCoefficients_a, toLVRMCoefficients_b, rescaleState_one,
      rescaleState_two]
    have ha : 1 + p.gammaY * p.muY * p.K * (x 0 / p.K) = 1 + p.gammaY * p.muY * x 0 := by
      have : p.gammaY * p.muY * p.K * (x 0 / p.K) = p.gammaY * p.muY * x 0 := by
        field_simp [hK]
      rw [this]
    have hb : 1 + p.gammaZ * p.muZ * p.K * (x 0 / p.K) = 1 + p.gammaZ * p.muZ * x 0 := by
      have : p.gammaZ * p.muZ * p.K * (x 0 / p.K) = p.gammaZ * p.muZ * x 0 := by
        field_simp [hK]
      rw [this]
    rw [ha, hb]
    field_simp [hrho, hK]
  · simp only [rescaleState_one, dimLVRMField_one, Pi.smul_apply, smul_eq_mul,
      lvrmField_one, toLVRMCoefficients_c, toLVRMCoefficients_a, toLVRMCoefficients_mu,
      toLVRMCoefficients_alpha, rescaleState_zero, rescaleState_two]
    have ha : 1 + p.gammaY * p.muY * p.K * (x 0 / p.K) = 1 + p.gammaY * p.muY * x 0 := by
      have : p.gammaY * p.muY * p.K * (x 0 / p.K) = p.gammaY * p.muY * x 0 := by
        field_simp [hK]
      rw [this]
    rw [ha]
    field_simp [hrho, hK, hgZ]
  · simp only [rescaleState_two, dimLVRMField_two, Pi.smul_apply, smul_eq_mul,
      lvrmField_two, toLVRMCoefficients_d, toLVRMCoefficients_b, toLVRMCoefficients_nu,
      toLVRMCoefficients_beta, rescaleState_zero, rescaleState_one]
    have hb : 1 + p.gammaZ * p.muZ * p.K * (x 0 / p.K) = 1 + p.gammaZ * p.muZ * x 0 := by
      have : p.gammaZ * p.muZ * p.K * (x 0 / p.K) = p.gammaZ * p.muZ * x 0 := by
        field_simp [hK]
      rw [this]
    rw [hb]
    field_simp [hrho, hK, hgY]

/-- Nondimensionalization equivalence: for `ρ, K, γ_y, γ_z ≠ 0`, a curve `γ` solves the
dimensional LV-RM ODE on `s` if and only if the time- and state-rescaled curve
`t̂ ↦ rescaleState p (γ (t̂ / ρ))` solves the dimensionless LV-RM ODE on `ρ • s`. -/
theorem isIntegralCurveOn_dimLVRMField_iff (p : DimRates) (hrho : p.rho ≠ 0) (hK : p.K ≠ 0)
    (hgY : p.gammaY ≠ 0) (hgZ : p.gammaZ ≠ 0) (γ : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    IsIntegralCurveOn γ (fun _ ↦ dimLVRMField p) s ↔
      IsIntegralCurveOn (fun tHat ↦ rescaleState p (γ (tHat / p.rho)))
        (fun _ ↦ lvrmField (toLVRMCoefficients p)) (p.rho • s) := by
  let L := rescaleEquiv p hrho hK hgY hgZ
  have hcomp :
      IsIntegralCurveOn (L ∘ γ) (fun _ ↦ p.rho • lvrmField (toLVRMCoefficients p)) s ↔
        IsIntegralCurveOn γ (fun _ ↦ dimLVRMField p) s := by
    constructor
    · intro h t ht
      have hL := h t ht
      have hderiv := L.symm.hasFDerivAt.comp_hasDerivWithinAt t hL
      have hfun : (L.symm ∘ L ∘ γ) = γ := by
        ext u i; simp [L.symm_apply_apply]
      have hval : (L.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
            ((p.rho • lvrmField (toLVRMCoefficients p)) (L (γ t))) =
          dimLVRMField p (γ t) := by
        have hres := rescaleState_dimLVRMField p hrho hK hgY hgZ (γ t)
        change L.symm (p.rho • lvrmField (toLVRMCoefficients p) (rescaleState p (γ t))) =
          dimLVRMField p (γ t)
        rw [← hres]
        exact L.symm_apply_apply _
      rw [hfun] at hderiv
      simpa only [Function.comp_apply, hval] using hderiv
    · intro h t ht
      have hγ := h t ht
      have hderiv := L.hasFDerivAt.comp_hasDerivWithinAt t hγ
      have hval : (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (dimLVRMField p (γ t)) =
          (p.rho • lvrmField (toLVRMCoefficients p)) (L (γ t)) :=
        rescaleState_dimLVRMField p hrho hK hgY hgZ (γ t)
      simpa only [Function.comp_apply, hval] using hderiv
  have htime := isIntegralCurveOn_comp_mul_ne_zero (γ := L ∘ γ)
    (v := fun _ ↦ p.rho • lvrmField (toLVRMCoefficients p)) (s := s) (a := p.rho⁻¹)
    (inv_ne_zero hrho)
  have hset : (p.rho⁻¹)⁻¹ • s = p.rho • s := by rw [inv_inv]
  have hrhs : (p.rho⁻¹ • (fun _ : ℝ ↦ p.rho • lvrmField (toLVRMCoefficients p)) ∘
      (· * p.rho⁻¹)) = (fun _ : ℝ ↦ lvrmField (toLVRMCoefficients p)) := by
    ext t x i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← mul_assoc,
      inv_mul_cancel₀ hrho, one_mul]
  have hL_eq : (fun tHat ↦ rescaleState p (γ (tHat / p.rho))) =
      ((L ∘ γ) ∘ (· * p.rho⁻¹)) := by
    ext tHat i; simp [div_eq_mul_inv, L]
  rw [hL_eq, ← hcomp, ← hset, ← hrhs]
  exact htime.symm

/-! ### 3. Regularity on the Positive-Denominator Open Set -/

/-- Open domain `{x : Fin 3 → ℝ | 1 + a * x 0 ≠ 0 ∧ 1 + b * x 0 ≠ 0}` on which the Holling
type II denominators do not vanish. -/
@[expose] def positiveDenominatorSet (φ : LVRMCoefficients) : Set (Fin 3 → ℝ) :=
  {x | 1 + φ.a * x 0 ≠ 0 ∧ 1 + φ.b * x 0 ≠ 0}

/-- Definitional equality for `positiveDenominatorSet`. -/
lemma positiveDenominatorSet_def (φ : LVRMCoefficients) :
    positiveDenominatorSet φ = {x : Fin 3 → ℝ | 1 + φ.a * x 0 ≠ 0 ∧ 1 + φ.b * x 0 ≠ 0} :=
  rfl

@[simp, grind =]
lemma mem_positiveDenominatorSet_iff {φ : LVRMCoefficients} {x : Fin 3 → ℝ} :
    x ∈ positiveDenominatorSet φ ↔ 1 + φ.a * x 0 ≠ 0 ∧ 1 + φ.b * x 0 ≠ 0 :=
  Iff.rfl

/-- `positiveDenominatorSet φ` is open in `Fin 3 → ℝ`. -/
theorem isOpen_positiveDenominatorSet (φ : LVRMCoefficients) :
    IsOpen (positiveDenominatorSet φ) := by
  have ha : Continuous (fun x : Fin 3 → ℝ ↦ 1 + φ.a * x 0) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  have hb : Continuous (fun x : Fin 3 → ℝ ↦ 1 + φ.b * x 0) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  exact (isOpen_ne.preimage ha).inter (isOpen_ne.preimage hb)

/-- The dimensionless vector field `lvrmField φ` is `C^∞` on `positiveDenominatorSet φ`. -/
theorem contDiffOn_lvrmField (φ : LVRMCoefficients) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (lvrmField φ) (positiveDenominatorSet φ) := by
  rw [lvrmField_def]
  rw [contDiffOn_pi]
  intro i
  have h0 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : Fin 3 → ℝ ↦ x 0) (positiveDenominatorSet φ) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).contDiffOn
  have h1 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : Fin 3 → ℝ ↦ x 1) (positiveDenominatorSet φ) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).contDiffOn
  have h2 : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : Fin 3 → ℝ ↦ x 2) (positiveDenominatorSet φ) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).contDiffOn
  have hda : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : Fin 3 → ℝ ↦ 1 + φ.a * x 0)
      (positiveDenominatorSet φ) :=
    contDiffOn_const.add (contDiffOn_const.mul h0)
  have hdb : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : Fin 3 → ℝ ↦ 1 + φ.b * x 0)
      (positiveDenominatorSet φ) :=
    contDiffOn_const.add (contDiffOn_const.mul h0)
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact ((h0.mul (contDiffOn_const.sub h0)).sub
      ((h0.mul h1).div hda fun x hx ↦ hx.1)).sub ((h0.mul h2).div hdb fun x hx ↦ hx.2)
  · exact ((((contDiffOn_const.mul h0).mul h1).div hda fun x hx ↦ hx.1).sub
      (contDiffOn_const.mul h1)).sub ((contDiffOn_const.mul h1).mul h2)
  · exact ((((contDiffOn_const.mul h0).mul h2).div hdb fun x hx ↦ hx.2).sub
      (contDiffOn_const.mul h2)).sub ((contDiffOn_const.mul h2).mul h1)

/-! ### 4. Population-Manifold Averaging, Logistic Population ODE, FRR, and Asymmetry -/

/-- Population size `N(t) = ∫_{Ω(t)} ω` as a real number (finite measure on `Ω`). -/
@[expose] def populationSize {M : Type*} [MeasurableSpace M]
    (ω : Measure M) (Ω : Set M) : ℝ :=
  (ω Ω).toReal

/-- Definitional formula for `populationSize`. -/
lemma populationSize_def {M : Type*} [MeasurableSpace M] (ω : Measure M) (Ω : Set M) :
    populationSize ω Ω = (ω Ω).toReal :=
  rfl

/-- Averaged per-capita success `N(t)⁻¹ ∫_{Ω(t)} ζ dω` over a population manifold. -/
@[expose] def averagedSuccess {M : Type*} [MeasurableSpace M]
    (ω : Measure M) (Ω : Set M) (ζ : M → ℝ) : ℝ :=
  (populationSize ω Ω)⁻¹ * ∫ m in Ω, ζ m ∂ω

/-- Definitional formula for `averagedSuccess`. -/
lemma averagedSuccess_def {M : Type*} [MeasurableSpace M]
    (ω : Measure M) (Ω : Set M) (ζ : M → ℝ) :
    averagedSuccess ω Ω ζ = (populationSize ω Ω)⁻¹ * ∫ m in Ω, ζ m ∂ω :=
  rfl

/-- Nonnegativity of `ζ` almost everywhere on `Ω` guarantees `averagedSuccess ω Ω ζ ≥ 0`. -/
theorem averagedSuccess_nonneg {M : Type*} [MeasurableSpace M]
    (ω : Measure M) (Ω : Set M) (ζ : M → ℝ) (hζ : ∀ᵐ m ∂(ω.restrict Ω), 0 ≤ ζ m) :
    0 ≤ averagedSuccess ω Ω ζ := by
  rw [averagedSuccess_def]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae hζ)

/-- Vanishing of `ζ` almost everywhere on `Ω` forces `averagedSuccess ω Ω ζ = 0`, whereas
vanishing at a single point of nonzero measure need not impose extinction. -/
theorem averagedSuccess_eq_zero_of_ae {M : Type*} [MeasurableSpace M]
    (ω : Measure M) (Ω : Set M) (ζ : M → ℝ) (hζ : ∀ᵐ m ∂(ω.restrict Ω), ζ m = 0) :
    averagedSuccess ω Ω ζ = 0 := by
  rw [averagedSuccess_def, integral_eq_zero_of_ae hζ, mul_zero]

/-- Logistic population-size vector field `r * N * (1 - 1 / (K * S))` driven by averaged
success `S`. -/
@[expose] def logisticPopField (r K S N : ℝ) : ℝ :=
  r * N * (1 - 1 / (K * S))

/-- Definitional formula for `logisticPopField`. -/
lemma logisticPopField_def (r K S N : ℝ) :
    logisticPopField r K S N = r * N * (1 - 1 / (K * S)) :=
  rfl

/-- Functional response ratio `FRR` comparing the two competing consumers' functional responses. -/
@[expose] def functionalResponseRatio (φ : LVRMCoefficients) (xi upsilon pi : ℝ) : ℝ :=
  (φ.c * xi * upsilon / (1 + φ.a * xi)) / (φ.d * xi * pi / (1 + φ.b * xi))

/-- Definitional formula for `functionalResponseRatio`. -/
lemma functionalResponseRatio_def (φ : LVRMCoefficients) (xi upsilon pi : ℝ) :
    functionalResponseRatio φ xi upsilon pi =
      (φ.c * xi * upsilon / (1 + φ.a * xi)) / (φ.d * xi * pi / (1 + φ.b * xi)) :=
  rfl

/-- Reduced form of `functionalResponseRatio` cancelling `Ξ ≠ 0`. -/
theorem functionalResponseRatio_eq_ratio (φ : LVRMCoefficients) {xi upsilon pi : ℝ}
    (hxi : xi ≠ 0) :
    functionalResponseRatio φ xi upsilon pi =
      (φ.c * upsilon * (1 + φ.b * xi)) / (φ.d * pi * (1 + φ.a * xi)) := by
  rw [functionalResponseRatio_def]
  by_cases ha : 1 + φ.a * xi = 0
  · simp [ha]
  by_cases hb : 1 + φ.b * xi = 0
  · simp [hb]
  by_cases hd : φ.d = 0
  · simp [hd]
  by_cases hpi : pi = 0
  · simp [hpi]
  field_simp [hxi, ha, hb, hd, hpi]

/-- Symmetric functional response (`FRR = 1`) when `a = b`, `c = d`, and `Υ = Π`. -/
theorem functionalResponseRatio_eq_one_of_symm {φ : LVRMCoefficients} {xi upsilon : ℝ}
    (hab : φ.a = φ.b) (hcd : φ.c = φ.d) (hxi : xi ≠ 0) (hd : φ.d ≠ 0)
    (hups : upsilon ≠ 0) (hb : 1 + φ.b * xi ≠ 0) :
    functionalResponseRatio φ xi upsilon upsilon = 1 := by
  rw [functionalResponseRatio_eq_ratio φ hxi, hab, hcd]
  field_simp [hd, hups, hb]

/-- Relative competition asymmetry coefficients `(η_{yz}, η_{zy}) = (α / β, β / α)`. -/
@[expose] def competitionAsymmetry (φ : LVRMCoefficients) : ℝ × ℝ :=
  (φ.alpha / φ.beta, φ.beta / φ.alpha)

/-- Definitional formula for `competitionAsymmetry`. -/
lemma competitionAsymmetry_def (φ : LVRMCoefficients) :
    competitionAsymmetry φ = (φ.alpha / φ.beta, φ.beta / φ.alpha) :=
  rfl

@[simp, grind =]
lemma competitionAsymmetry_fst (φ : LVRMCoefficients) :
    (competitionAsymmetry φ).1 = φ.alpha / φ.beta := rfl

@[simp, grind =]
lemma competitionAsymmetry_snd (φ : LVRMCoefficients) :
    (competitionAsymmetry φ).2 = φ.beta / φ.alpha := rfl

/-- Reciprocal identity `η_{yz} * η_{zy} = 1` when `α ≠ 0` and `β ≠ 0`. -/
theorem competitionAsymmetry_mul_symm {φ : LVRMCoefficients} (hα : φ.alpha ≠ 0)
    (hβ : φ.beta ≠ 0) :
    (competitionAsymmetry φ).1 * (competitionAsymmetry φ).2 = 1 := by
  simp only [competitionAsymmetry_fst, competitionAsymmetry_snd]
  field_simp [hα, hβ]

end Papers.arxiv_2212_07630
