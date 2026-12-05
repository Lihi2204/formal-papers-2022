module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Parameters, Vector Fields, and Coordinate Maps for Ethnogenesis Models

Foundational parameter bundles, deterministic vector fields, forward-time ODE solution predicate,
logarithmic/exponential coordinate transformations, and benchmark parameter sets for the two- and
three-variable ethnogenesis models of Piunovskiy and Vasiev (`arXiv:2201.12873v1`).

## Main declarations

* `Papers.arxiv_2201_12873.IsForwardSolution`: forward-time autonomous ODE solution predicate on
  `[0, ∞)`.
* `Papers.arxiv_2201_12873.kolmogorovTwoField`, `Papers.arxiv_2201_12873.linearLVField`,
  `Papers.arxiv_2201_12873.nondimLVField`, `Papers.arxiv_2201_12873.cubicTwoField`,
  `Papers.arxiv_2201_12873.TwoVarParams`, `Papers.arxiv_2201_12873.excitableTwoField`,
  `Papers.arxiv_2201_12873.fig2Params`, `Papers.arxiv_2201_12873.fig3Params`: two-variable
  vector fields and parameter sets.
* `Papers.arxiv_2201_12873.ThreeVarParams`, `Papers.arxiv_2201_12873.ThreeVarParams.IsStandard`,
  `Papers.arxiv_2201_12873.threeVarRate`, `Papers.arxiv_2201_12873.threeVarBracket`,
  `Papers.arxiv_2201_12873.threeVarField`, `Papers.arxiv_2201_12873.expVec`,
  `Papers.arxiv_2201_12873.logVec`, `Papers.arxiv_2201_12873.logThreeVarField`,
  `Papers.arxiv_2201_12873.fig4Params`, `Papers.arxiv_2201_12873.fig5Params`,
  `Papers.arxiv_2201_12873.fig6Params`: three-variable vector fields, logarithmic
  transformation, standing parameter regime, and benchmark parameter sets.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Equations (1)–(4), (6) and Figures 2–3 (lines 83–158): `kolmogorovTwoField`, `linearLVField`,
    `nondimLVField`, `cubicTwoField`, `TwoVarParams`, `excitableTwoField`, `fig2Params`,
    `fig3Params`.
  * Equation (7) and Figures 4–6 (lines 167–238): `ThreeVarParams`, `threeVarBracket`,
    `threeVarField`, `fig4Params`, `fig5Params`, `fig6Params`.
  * Equations (8)–(9) and standing parameter regime (lines 248–261, 290): `expVec`, `logVec`,
    `logThreeVarField`, `ThreeVarParams.IsStandard`.

## Formalization notes

See `Papers/arxiv_2201_12873/README.md` (`## Formalization Notes`) for compiled
typographical discrepancies in `arXiv:2201.12873v1` (notably `v_3(0) = z(0)` instead of
`v_3(0) = \ln z(0)` on line 261).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2201_12873

/-! ### Forward-time autonomous ODE solutions on `[0, ∞)` -/

section ForwardSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsForwardSolution f x₀ x` states that `x : ℝ → E` is continuous on `[0, ∞)`, starts at
`x 0 = x₀`, and has right/within-`[0, ∞)` derivative `f (x t)` at every `t ∈ [0, ∞)`. -/
@[expose] def IsForwardSolution (f : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t

/-- Definitional unfolding of `IsForwardSolution`. -/
theorem isForwardSolution_def (f : E → E) (x₀ : E) (x : ℝ → E) :
    IsForwardSolution f x₀ x =
      (ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t) := rfl

/-- Equational characterization of `IsForwardSolution`. -/
@[grind =]
theorem isForwardSolution_iff {f : E → E} {x₀ : E} {x : ℝ → E} :
    IsForwardSolution f x₀ x ↔
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t := by rfl

/-- Continuity projection on `[0, ∞)` for a forward ODE solution. -/
theorem IsForwardSolution.continuousOn {f : E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsForwardSolution f x₀ x) : ContinuousOn x (Ici 0) := hx.1

/-- Initial-value projection `x 0 = x₀` for a forward ODE solution. -/
theorem IsForwardSolution.eval_zero {f : E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsForwardSolution f x₀ x) : x 0 = x₀ := hx.2.1

/-- Derivative projection on `[0, ∞)` for a forward ODE solution. -/
theorem IsForwardSolution.hasDerivWithinAt {f : E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsForwardSolution f x₀ x) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt x (f (x t)) (Ici 0) t := hx.2.2 t ht

end ForwardSolution

/-! ### Section 2: Two-variable deterministic models -/

/-- General two-variable Kolmogorov population vector field `(x f(x, y), y g(x, y))`
(`Gumilev9.tex`, equation (1)). -/
@[expose] def kolmogorovTwoField (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * f u, u 1 * g u]

@[simp]
theorem kolmogorovTwoField_zero (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) :
    kolmogorovTwoField f g u 0 = u 0 * f u := rfl

@[simp]
theorem kolmogorovTwoField_one (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) :
    kolmogorovTwoField f g u 1 = u 1 * g u := rfl

/-- Generalized linear Lotka–Volterra vector field
`(x (a₀ + a₁ x + c₁ y), y (b₀ + b₁ y + d₁ x))` (`Gumilev9.tex`, equation (2)). -/
@[expose] def linearLVField (a₀ a₁ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * (a₀ + a₁ * u 0 + c₁ * u 1), u 1 * (b₀ + b₁ * u 1 + d₁ * u 0)]

@[simp]
theorem linearLVField_zero (a₀ a₁ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) :
    linearLVField a₀ a₁ c₁ b₀ b₁ d₁ u 0 = u 0 * (a₀ + a₁ * u 0 + c₁ * u 1) := rfl

@[simp]
theorem linearLVField_one (a₀ a₁ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) :
    linearLVField a₀ a₁ c₁ b₀ b₁ d₁ u 1 = u 1 * (b₀ + b₁ * u 1 + d₁ * u 0) := rfl

/-- Nondimensionalized Lotka–Volterra vector field
`(x (1 - x + β₁ y), γ y (1 - y + β₂ x))` (`Gumilev9.tex`, equation (3)). -/
@[expose] def nondimLVField (β₁ β₂ γ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * (1 - u 0 + β₁ * u 1), γ * u 1 * (1 - u 1 + β₂ * u 0)]

@[simp]
theorem nondimLVField_zero (β₁ β₂ γ : ℝ) (u : Fin 2 → ℝ) :
    nondimLVField β₁ β₂ γ u 0 = u 0 * (1 - u 0 + β₁ * u 1) := rfl

@[simp]
theorem nondimLVField_one (β₁ β₂ γ : ℝ) (u : Fin 2 → ℝ) :
    nondimLVField β₁ β₂ γ u 1 = γ * u 1 * (1 - u 1 + β₂ * u 0) := rfl

/-- Dimensional cubic-passionary two-variable vector field
`(x (a₀ + a₁ x + a₂ x² + c₁ y), y (b₀ + b₁ y + d₁ x))` (`Gumilev9.tex`, equation (4)). -/
@[expose] def cubicTwoField (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * (a₀ + a₁ * u 0 + a₂ * u 0 ^ 2 + c₁ * u 1),
    u 1 * (b₀ + b₁ * u 1 + d₁ * u 0)]

@[simp]
theorem cubicTwoField_zero (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) :
    cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁ u 0 =
      u 0 * (a₀ + a₁ * u 0 + a₂ * u 0 ^ 2 + c₁ * u 1) := rfl

@[simp]
theorem cubicTwoField_one (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ) (u : Fin 2 → ℝ) :
    cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁ u 1 = u 1 * (b₀ + b₁ * u 1 + d₁ * u 0) := rfl

/-- Parameter bundle `(α, y₀, β₁, β₂, γ)` for the nondimensionalized excitable two-variable model
(`Gumilev9.tex`, equation (6)). -/
@[ext]
structure TwoVarParams where
  /-- Excitation threshold `α`. -/
  α : ℝ
  /-- Homeostatic non-passionary equilibrium coordinate `y₀`. -/
  y₀ : ℝ
  /-- Impact of non-passionaries `y` on passionaries `x`. -/
  β₁ : ℝ
  /-- Impact of passionaries `x` on non-passionaries `y`. -/
  β₂ : ℝ
  /-- Relative relaxation rate `γ` of `y` with respect to `x`. -/
  γ : ℝ

/-- Standing positivity condition `0 < α ∧ 0 < y₀ ∧ 0 < γ` for `TwoVarParams`
(`Gumilev9.tex`, line 136). -/
@[expose] def TwoVarParams.IsPositiveCore (p : TwoVarParams) : Prop :=
  0 < p.α ∧ 0 < p.y₀ ∧ 0 < p.γ

@[grind =]
theorem TwoVarParams.isPositiveCore_iff {p : TwoVarParams} :
    p.IsPositiveCore ↔ 0 < p.α ∧ 0 < p.y₀ ∧ 0 < p.γ := by rfl

/-- Nondimensionalized excitable two-variable vector field
`(x ((1 - x)(x - α) + β₁ (y - y₀)), γ y (y₀ - y + β₂ x))` (`Gumilev9.tex`, equation (6)). -/
@[expose] def excitableTwoField (p : TwoVarParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 * ((1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀)),
    p.γ * u 1 * (p.y₀ - u 1 + p.β₂ * u 0)]

@[simp]
theorem excitableTwoField_zero (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoField p u 0 = u 0 * ((1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀)) := rfl

@[simp]
theorem excitableTwoField_one (p : TwoVarParams) (u : Fin 2 → ℝ) :
    excitableTwoField p u 1 = p.γ * u 1 * (p.y₀ - u 1 + p.β₂ * u 0) := rfl

/-- Benchmark parameter values from Figure 2 (`Gumilev9.tex`, line 142):
`α = 0.02`, `y₀ = 0.05`, `β₁ = -1/3`, `β₂ = 2.5`, `γ = 0.1`. -/
@[expose] def fig2Params : TwoVarParams where
  α := 2 / 100
  y₀ := 5 / 100
  β₁ := -1 / 3
  β₂ := 5 / 2
  γ := 1 / 10

@[simp] theorem fig2Params_α : fig2Params.α = 2 / 100 := rfl
@[simp] theorem fig2Params_y₀ : fig2Params.y₀ = 5 / 100 := rfl
@[simp] theorem fig2Params_β₁ : fig2Params.β₁ = -1 / 3 := rfl
@[simp] theorem fig2Params_β₂ : fig2Params.β₂ = 5 / 2 := rfl
@[simp] theorem fig2Params_γ : fig2Params.γ = 1 / 10 := rfl

/-- Benchmark parameter values from Figure 3 (`Gumilev9.tex`, line 156):
`α = 0.02`, `y₀ = 1`, `β₁ = 1/3`, `β₂ = -2.5`, `γ = 0.1`. -/
@[expose] def fig3Params : TwoVarParams where
  α := 2 / 100
  y₀ := 1
  β₁ := 1 / 3
  β₂ := -5 / 2
  γ := 1 / 10

@[simp] theorem fig3Params_α : fig3Params.α = 2 / 100 := rfl
@[simp] theorem fig3Params_y₀ : fig3Params.y₀ = 1 := rfl
@[simp] theorem fig3Params_β₁ : fig3Params.β₁ = 1 / 3 := rfl
@[simp] theorem fig3Params_β₂ : fig3Params.β₂ = -5 / 2 := rfl
@[simp] theorem fig3Params_γ : fig3Params.γ = 1 / 10 := rfl

/-! ### Section 3 & Section 4: Three-variable models and logarithmic transformation -/

/-- Parameter bundle for the three-variable ethnogenesis ODE/SDE models (`Gumilev9.tex`,
equations (7), (9), (10), (11), and (12)). -/
@[ext]
structure ThreeVarParams where
  /-- Passionary excitation threshold `α₁`. -/
  α₁ : ℝ
  /-- Subpassionary threshold parameter `α₂`. -/
  α₂ : ℝ
  /-- Reference harmonious population level `y₀`. -/
  y₀ : ℝ
  /-- Reference subpassionary population level `z₀`. -/
  z₀ : ℝ
  /-- Impact `β₁₂` of harmonious individuals `y` on passionaries `x`. -/
  β₁₂ : ℝ
  /-- Impact `β₁₃` of subpassionaries `z` on passionaries `x`. -/
  β₁₃ : ℝ
  /-- Impact `β₂₁` of passionaries `x` on harmonious individuals `y`. -/
  β₂₁ : ℝ
  /-- Impact `β₂₃` of subpassionaries `z` on harmonious individuals `y`. -/
  β₂₃ : ℝ
  /-- Impact `β₃₁` of passionaries `x` on subpassionaries `z`. -/
  β₃₁ : ℝ
  /-- Impact `β₃₂` of harmonious individuals `y` on subpassionaries `z`. -/
  β₃₂ : ℝ
  /-- Rate parameter `γ₁` for passionaries `x`. -/
  γ₁ : ℝ
  /-- Rate parameter `γ₂` for harmonious individuals `y`. -/
  γ₂ : ℝ
  /-- Rate parameter `γ₃` for subpassionaries `z`. -/
  γ₃ : ℝ

/-- Standing parameter assumption of Sections 4–7 (`Gumilev9.tex`, line 290): all model
coefficients are strictly positive except `β₁₂ ≤ 0` and `β₃₂ ≤ 0`. -/
@[expose] def ThreeVarParams.IsStandard (p : ThreeVarParams) : Prop :=
  0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.y₀ ∧ 0 < p.z₀ ∧
    p.β₁₂ ≤ 0 ∧ 0 < p.β₁₃ ∧ 0 < p.β₂₁ ∧ 0 < p.β₂₃ ∧ 0 < p.β₃₁ ∧ p.β₃₂ ≤ 0 ∧
    0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.γ₃

@[grind =]
theorem ThreeVarParams.isStandard_iff {p : ThreeVarParams} :
    p.IsStandard ↔
      0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.y₀ ∧ 0 < p.z₀ ∧
        p.β₁₂ ≤ 0 ∧ 0 < p.β₁₃ ∧ 0 < p.β₂₁ ∧ 0 < p.β₂₃ ∧ 0 < p.β₃₁ ∧ p.β₃₂ ≤ 0 ∧
        0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.γ₃ := by rfl

/-- Per-capita rate vector `![γ₁, γ₂, γ₃]` of `ThreeVarParams`. -/
@[expose] def threeVarRate (p : ThreeVarParams) : Fin 3 → ℝ :=
  ![p.γ₁, p.γ₂, p.γ₃]

@[simp] theorem threeVarRate_zero (p : ThreeVarParams) : threeVarRate p 0 = p.γ₁ := rfl
@[simp] theorem threeVarRate_one (p : ThreeVarParams) : threeVarRate p 1 = p.γ₂ := rfl
@[simp] theorem threeVarRate_two (p : ThreeVarParams) : threeVarRate p 2 = p.γ₃ := rfl

/-- The three square-bracket per-capita growth factors of `Gumilev9.tex`, equation (7):
* coordinate `0`: `(1 - x)(x - α₁) + β₁₂(y - y₀) + β₁₃(z - z₀)`,
* coordinate `1`: `y₀ - y + β₂₁ x + β₂₃(z - z₀)`,
* coordinate `2`: `(z₀ - z)(z - α₂) + β₃₁ x + β₃₂(y - y₀)`. -/
@[expose] def threeVarBracket (p : ThreeVarParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 - u 0) * (u 0 - p.α₁) + p.β₁₂ * (u 1 - p.y₀) + p.β₁₃ * (u 2 - p.z₀),
    p.y₀ - u 1 + p.β₂₁ * u 0 + p.β₂₃ * (u 2 - p.z₀),
    (p.z₀ - u 2) * (u 2 - p.α₂) + p.β₃₁ * u 0 + p.β₃₂ * (u 1 - p.y₀)]

@[simp]
theorem threeVarBracket_zero (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    threeVarBracket p u 0 =
      (1 - u 0) * (u 0 - p.α₁) + p.β₁₂ * (u 1 - p.y₀) + p.β₁₃ * (u 2 - p.z₀) := rfl

@[simp]
theorem threeVarBracket_one (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    threeVarBracket p u 1 =
      p.y₀ - u 1 + p.β₂₁ * u 0 + p.β₂₃ * (u 2 - p.z₀) := rfl

@[simp]
theorem threeVarBracket_two (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    threeVarBracket p u 2 =
      (p.z₀ - u 2) * (u 2 - p.α₂) + p.β₃₁ * u 0 + p.β₃₂ * (u 1 - p.y₀) := rfl

/-- Three-variable deterministic ethnogenesis vector field (`Gumilev9.tex`, equation (7)):
`(γ₁ x B₁(x, y, z), γ₂ y B₂(x, y, z), γ₃ z B₃(x, y, z))`. -/
@[expose] def threeVarField (p : ThreeVarParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ threeVarRate p i * u i * threeVarBracket p u i

theorem threeVarField_apply (p : ThreeVarParams) (u : Fin 3 → ℝ) (i : Fin 3) :
    threeVarField p u i = threeVarRate p i * u i * threeVarBracket p u i := rfl

/-- Coordinatewise exponential map `(v₁, v₂, v₃) ↦ (e^{v₁}, e^{v₂}, e^{v₃})` inverse to (8). -/
@[expose] def expVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ Real.exp (v i)

theorem expVec_apply (v : Fin 3 → ℝ) (i : Fin 3) : expVec v i = Real.exp (v i) := rfl

/-- Coordinatewise logarithmic map `(x, y, z) ↦ (ln x, ln y, ln z)` (`Gumilev9.tex`,
equation (8)). -/
@[expose] def logVec (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ Real.log (u i)

theorem logVec_apply (u : Fin 3 → ℝ) (i : Fin 3) : logVec u i = Real.log (u i) := rfl

/-- Log-transformed three-variable deterministic vector field (`Gumilev9.tex`, equation (9)):
`(γ₁ B₁(e^{v₁}, e^{v₂}, e^{v₃}), γ₂ B₂(e^{v₁}, e^{v₂}, e^{v₃}), γ₃ B₃(e^{v₁}, e^{v₂}, e^{v₃}))`. -/
@[expose] def logThreeVarField (p : ThreeVarParams) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ threeVarRate p i * threeVarBracket p (expVec v) i

theorem logThreeVarField_apply (p : ThreeVarParams) (v : Fin 3 → ℝ) (i : Fin 3) :
    logThreeVarField p v i = threeVarRate p i * threeVarBracket p (expVec v) i := rfl

/-- Primary three-variable benchmark parameter set from Figure 4 (`Gumilev9.tex`, lines 196–199;
also used in Figures 7, 8, 9, 10, and 11):
`α₁ = 0.03`, `α₂ = 0.11`, `y₀ = 0.075`, `z₀ = 0.22`, `β₁₂ = -6`, `β₁₃ = 0.6`,
`β₂₁ = 0.2`, `β₂₃ = 0.1`, `β₃₁ = 0.5`, `β₃₂ = 0`, `γ₁ = 1`, `γ₂ = 0.7`, `γ₃ = 0.2`. -/
@[expose] def fig4Params : ThreeVarParams where
  α₁ := 3 / 100
  α₂ := 11 / 100
  y₀ := 75 / 1000
  z₀ := 22 / 100
  β₁₂ := -6
  β₁₃ := 6 / 10
  β₂₁ := 2 / 10
  β₂₃ := 1 / 10
  β₃₁ := 5 / 10
  β₃₂ := 0
  γ₁ := 1
  γ₂ := 7 / 10
  γ₃ := 2 / 10

@[simp] theorem fig4Params_α₁ : fig4Params.α₁ = 3 / 100 := rfl
@[simp] theorem fig4Params_α₂ : fig4Params.α₂ = 11 / 100 := rfl
@[simp] theorem fig4Params_y₀ : fig4Params.y₀ = 75 / 1000 := rfl
@[simp] theorem fig4Params_z₀ : fig4Params.z₀ = 22 / 100 := rfl
@[simp] theorem fig4Params_β₁₂ : fig4Params.β₁₂ = -6 := rfl
@[simp] theorem fig4Params_β₁₃ : fig4Params.β₁₃ = 6 / 10 := rfl
@[simp] theorem fig4Params_β₂₁ : fig4Params.β₂₁ = 2 / 10 := rfl
@[simp] theorem fig4Params_β₂₃ : fig4Params.β₂₃ = 1 / 10 := rfl
@[simp] theorem fig4Params_β₃₁ : fig4Params.β₃₁ = 5 / 10 := rfl
@[simp] theorem fig4Params_β₃₂ : fig4Params.β₃₂ = 0 := rfl
@[simp] theorem fig4Params_γ₁ : fig4Params.γ₁ = 1 := rfl
@[simp] theorem fig4Params_γ₂ : fig4Params.γ₂ = 7 / 10 := rfl
@[simp] theorem fig4Params_γ₃ : fig4Params.γ₃ = 2 / 10 := rfl

/-- Special-case parameter set from Figure 5 (`Gumilev9.tex`, lines 212–215), setting `z₀ = 0`
while keeping all other parameters of `fig4Params` unchanged. -/
@[expose] def fig5Params : ThreeVarParams :=
  { fig4Params with z₀ := 0 }

@[simp] theorem fig5Params_α₁ : fig5Params.α₁ = 3 / 100 := rfl
@[simp] theorem fig5Params_α₂ : fig5Params.α₂ = 11 / 100 := rfl
@[simp] theorem fig5Params_y₀ : fig5Params.y₀ = 75 / 1000 := rfl
@[simp] theorem fig5Params_z₀ : fig5Params.z₀ = 0 := rfl
@[simp] theorem fig5Params_β₁₂ : fig5Params.β₁₂ = -6 := rfl
@[simp] theorem fig5Params_β₁₃ : fig5Params.β₁₃ = 6 / 10 := rfl
@[simp] theorem fig5Params_β₂₁ : fig5Params.β₂₁ = 2 / 10 := rfl
@[simp] theorem fig5Params_β₂₃ : fig5Params.β₂₃ = 1 / 10 := rfl
@[simp] theorem fig5Params_β₃₁ : fig5Params.β₃₁ = 5 / 10 := rfl
@[simp] theorem fig5Params_β₃₂ : fig5Params.β₃₂ = 0 := rfl
@[simp] theorem fig5Params_γ₁ : fig5Params.γ₁ = 1 := rfl
@[simp] theorem fig5Params_γ₂ : fig5Params.γ₂ = 7 / 10 := rfl
@[simp] theorem fig5Params_γ₃ : fig5Params.γ₃ = 2 / 10 := rfl

/-- Alternative parameter set from Figure 6 (`Gumilev9.tex`, lines 233–236):
`α₁ = 0.03`, `α₂ = 0.1`, `y₀ = 0.075`, `z₀ = 0.6`, `β₁₂ = -0.06`, `β₁₃ = 0.6`,
`β₂₁ = 1.25`, `β₂₃ = -0.075`, `β₃₁ = -0.5`, `β₃₂ = 0`, `γ₁ = 2`, `γ₂ = 20`, `γ₃ = 0.6`. -/
@[expose] def fig6Params : ThreeVarParams where
  α₁ := 3 / 100
  α₂ := 1 / 10
  y₀ := 75 / 1000
  z₀ := 6 / 10
  β₁₂ := -6 / 100
  β₁₃ := 6 / 10
  β₂₁ := 5 / 4
  β₂₃ := -75 / 1000
  β₃₁ := -1 / 2
  β₃₂ := 0
  γ₁ := 2
  γ₂ := 20
  γ₃ := 6 / 10

@[simp] theorem fig6Params_α₁ : fig6Params.α₁ = 3 / 100 := rfl
@[simp] theorem fig6Params_α₂ : fig6Params.α₂ = 1 / 10 := rfl
@[simp] theorem fig6Params_y₀ : fig6Params.y₀ = 75 / 1000 := rfl
@[simp] theorem fig6Params_z₀ : fig6Params.z₀ = 6 / 10 := rfl
@[simp] theorem fig6Params_β₁₂ : fig6Params.β₁₂ = -6 / 100 := rfl
@[simp] theorem fig6Params_β₁₃ : fig6Params.β₁₃ = 6 / 10 := rfl
@[simp] theorem fig6Params_β₂₁ : fig6Params.β₂₁ = 5 / 4 := rfl
@[simp] theorem fig6Params_β₂₃ : fig6Params.β₂₃ = -75 / 1000 := rfl
@[simp] theorem fig6Params_β₃₁ : fig6Params.β₃₁ = -1 / 2 := rfl
@[simp] theorem fig6Params_β₃₂ : fig6Params.β₃₂ = 0 := rfl
@[simp] theorem fig6Params_γ₁ : fig6Params.γ₁ = 2 := rfl
@[simp] theorem fig6Params_γ₂ : fig6Params.γ₂ = 20 := rfl
@[simp] theorem fig6Params_γ₃ : fig6Params.γ₃ = 6 / 10 := rfl

end Papers.arxiv_2201_12873

end
end
