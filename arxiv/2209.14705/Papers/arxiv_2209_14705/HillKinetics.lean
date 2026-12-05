module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2209_14705.BifurcationTheorem
public import Papers.arxiv_2209_14705.Unfolding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Hill and Michaelis–Menten Kinetics: Calculus and Jet Calibration

Formalizes the Hill and Michaelis–Menten rate laws (`\eqref{MM}`), their smoothness, monotonicity,
first and second partial derivatives, and exact first-order jet calibration (`\eqref{posb1}`,
`\eqref{bconst}`, `\eqref{a}`) from Section 8 of Nicola Vassena, *"Structural conditions for
saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (SIAM J. Appl.
Dyn. Syst. 22(3), 1639–1672, 2023), under standard Lean axioms.

## Main declarations
- `hillRate`, `michaelisMentenRate`, `hillFactor`, `hillParamRate`, `hillDrift`,
  `michaelisMentenDrift`: Hill and Michaelis–Menten reaction rate functions and the single-parameter
  CRN vector field parameterized by $\lambda = b^\eta_{m^*}$.
- `hillRate_pos`, `hillRate_contDiffOn`, `hillRate_isChemicalOn`, `hillRate_isMonotoneChemicalOn`,
  `fderiv_hillRate_single`, `secondDeriv_hillRate_diag`, `secondDeriv_hillRate_offdiag`,
  `hillDrift_contDiffOn`, `hasDerivAt_hillParamRate_self`, `hasDerivAt_hillParamRate_ne`,
  `hillParamRate_deriv_ne_zero`: positivity, $C^\infty$ smoothness, chemical monotonicity, and
  exact first, parameter, and second partial derivatives on `posOrthant M`.
- `hillBParam`, `hillBParamArray`, `hillAParam`, `hillSecondDeriv`,
  `HasSaddleNodeBifurcation`: calibrated Hill parameters, symbolic second-derivative tensor, and
  packaged saddle-node bifurcation conclusion.
- `hillBParam_pos_iff`, `hillBParamArray_pos`, `hillAParam_pos`, `hillRate_calibrated_eval`,
  `fderiv_hillRate_calibrated_single`, `spatialJacobian_hillDrift_calibrated`,
  `hillDrift_calibrated_eq_zero`, `fderiv_fderiv_hillDrift_calibrated`: calibration identities
  matching equilibrium rate, spatial Jacobian, and second Fréchet derivative.

## Source correspondence (`VassenSN_revised.tex`, `arXiv:2209.14705`)
- `\eqref{MM}` (L443): `hillRate`, `michaelisMentenRate`.
- `\eqref{posb1}`, `\eqref{bconst}`, `\eqref{a}` (L472–495): `hillBParam`, `hillBParamArray`,
  `hillAParam`, `hillRate_calibrated_eval`, `fderiv_hillRate_calibrated_single`.
- Second-derivative formulas (L1020–1021, L1053–1054): `secondDeriv_hillRate_diag`,
  `secondDeriv_hillRate_offdiag`, `hillSecondDeriv`, `fderiv_fderiv_hillDrift_calibrated`.

## Formalization notes
In `arXiv:2209.14705`, strict inequality in `\eqref{posb1}` (L476) is required for strict
positivity $0 < b^j_m$ in `\eqref{bconst}` (L481), and for general Hill exponents $c^j_m \neq 1$,
the exact parameter calibration is
$b^j_m = (c^j_m (\bar{r}_j / \bar{r}'_{jm}) (s^j_m / \bar{x}_m) - 1) / \bar{x}_m^{c^j_m}$ with
diagonal second derivative
$f''_{jmm} = -(c^j_m + 1) r'_{jm} / x_m + (r'_{jm})^2 / r_j \cdot (1 + 1 / s^j_m)$
(replacing L481 and L1053).
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Metric Set Topology
open scoped ContDiff Matrix

section HillDefinitions

variable {M E : Type*}

/-- Hill reaction rate function
$f(x) = a \prod_{m \in M} \bigl(x_m^{c_m} / (1 + b_m x_m^{c_m})\bigr)^{s_m}$. -/
@[expose]
noncomputable def hillRate [Fintype M] (a : ℝ) (b c s : M → ℝ) (x : M → ℝ) : ℝ :=
  a * ∏ m : M, (x m ^ c m / (1 + b m * x m ^ c m)) ^ s m

/-- Definitional unfolding of `hillRate`. -/
theorem hillRate_def [Fintype M] (a : ℝ) (b c s : M → ℝ) (x : M → ℝ) :
    hillRate a b c s x = a * ∏ m : M, (x m ^ c m / (1 + b m * x m ^ c m)) ^ s m := rfl

/-- Michaelis–Menten reaction rate function (`hillRate` with all exponents $c_m = 1$). -/
noncomputable abbrev michaelisMentenRate [Fintype M] (a : ℝ) (b s : M → ℝ) (x : M → ℝ) : ℝ :=
  hillRate a b (fun _ ↦ 1) s x

/-- Single-factor Hill term $(u^c / (1 + b u^c))^s$ for $u \in \mathbb{R}$. -/
@[expose]
noncomputable def hillFactor (b c s u : ℝ) : ℝ :=
  (u ^ c / (1 + b * u ^ c)) ^ s

/-- Definitional unfolding of `hillFactor`. -/
theorem hillFactor_def (b c s u : ℝ) :
    hillFactor b c s u = (u ^ c / (1 + b * u ^ c)) ^ s := rfl

/-- Parameterized family of Hill rate functions in which the single parameter `lam` replaces
`b η mStar` in reaction `η`. -/
@[expose]
noncomputable def hillParamRate [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b c : E → M → ℝ) (η : E) (mStar : M)
    (j : E) (x : M → ℝ) (lam : ℝ) : ℝ :=
  hillRate (a j) (updateEntry b η mStar lam j) (c j) (Γ.reactantCoeff j) x

/-- Definitional unfolding of `hillParamRate`. -/
theorem hillParamRate_def [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b c : E → M → ℝ) (η : E) (mStar : M)
    (j : E) (x : M → ℝ) (lam : ℝ) :
    hillParamRate Γ a b c η mStar j x lam =
      hillRate (a j) (updateEntry b η mStar lam j) (c j) (Γ.reactantCoeff j) x := rfl

/-- Parameterized Hill CRN vector field $g(x, \lambda) = S f(x, \lambda)$ with bifurcation
parameter $\lambda = b^\eta_{m^*}$. -/
@[expose]
noncomputable def hillDrift [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b c : E → M → ℝ) (η : E) (mStar : M)
    (x : M → ℝ) (lam : ℝ) : M → ℝ :=
  Γ.crnDrift (fun j y ↦ hillParamRate Γ a b c η mStar j y lam) x

/-- Definitional unfolding of `hillDrift`. -/
theorem hillDrift_def [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b c : E → M → ℝ) (η : E) (mStar : M)
    (x : M → ℝ) (lam : ℝ) :
    hillDrift Γ a b c η mStar x lam =
      Γ.crnDrift (fun j y ↦ hillParamRate Γ a b c η mStar j y lam) x := rfl

/-- Michaelis–Menten CRN drift parameterized by $\lambda = b^\eta_{m^*}$. -/
noncomputable abbrev michaelisMentenDrift [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b : E → M → ℝ) (η : E) (mStar : M)
    (x : M → ℝ) (lam : ℝ) : M → ℝ :=
  hillDrift Γ a b (fun _ _ ↦ 1) η mStar x lam

/-- Calibrated Hill saturation parameter
$b = (c (\bar{r} / \bar{r}') (s / \bar{x}) - 1) / \bar{x}^c$. -/
@[expose]
noncomputable def hillBParam (rbar r' xbar c s : ℝ) : ℝ :=
  (c * (rbar / r') * (s / xbar) - 1) / xbar ^ c

/-- Definitional unfolding of `hillBParam`. -/
theorem hillBParam_def (rbar r' xbar c s : ℝ) :
    hillBParam rbar r' xbar c s = (c * (rbar / r') * (s / xbar) - 1) / xbar ^ c := rfl

/-- Full calibrated saturation parameter array `b j m`: equals `hillBParam` on reactant pairs and
`1` on non-reactant pairs so `0 < b j m` holds globally. -/
@[expose]
noncomputable def hillBParamArray (Γ : ChemicalNetwork M E)
    (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ) (j : E) (m : M) : ℝ :=
  by classical
  exact if Γ.IsReactant j m then
    hillBParam (rbar j) (r' j m) (xbar m) (c j m) (Γ.reactantCoeff j m)
  else 1

/-- Definitional unfolding of `hillBParamArray`. -/
theorem hillBParamArray_def (Γ : ChemicalNetwork M E)
    (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ) :
    hillBParamArray Γ rbar r' c xbar = fun j m ↦ by
      classical
      exact if Γ.IsReactant j m then
        hillBParam (rbar j) (r' j m) (xbar m) (c j m) (Γ.reactantCoeff j m)
      else 1 := rfl

/-- Calibrated Hill prefactor
$a = \bar{r} \prod_{m \in M} \bigl(\bar{x}_m^{c_m} / (1 + b_m \bar{x}_m^{c_m})\bigr)^{-s_m}$. -/
@[expose]
noncomputable def hillAParam [Fintype M] (rbar : ℝ) (b c s xbar : M → ℝ) : ℝ :=
  rbar * ∏ m : M, (xbar m ^ c m / (1 + b m * xbar m ^ c m)) ^ (-s m)

/-- Definitional unfolding of `hillAParam`. -/
theorem hillAParam_def [Fintype M] (rbar : ℝ) (b c s xbar : M → ℝ) :
    hillAParam rbar b c s xbar =
      rbar * ∏ m : M, (xbar m ^ c m / (1 + b m * xbar m ^ c m)) ^ (-s m) := rfl

/-- Symbolic Hill second-derivative tensor expressed purely in terms of `(rbar, r', c, xbar)`:
equals `0` whenever `r' j m = 0` or `r' j n = 0`, and matches the exact second partial derivatives
of calibrated `hillRate` on reactant pairs. -/
@[expose]
noncomputable def hillSecondDeriv [DecidableEq M]
    (Γ : ChemicalNetwork M E) (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ)
    (j : E) (m n : M) : ℝ :=
  if m = n then
    -(c j m + 1) * r' j m / xbar m +
      (r' j m) ^ 2 / rbar j * (1 + 1 / Γ.reactantCoeff j m)
  else
    r' j m * r' j n / rbar j

/-- Definitional unfolding of `hillSecondDeriv`. -/
theorem hillSecondDeriv_def [DecidableEq M]
    (Γ : ChemicalNetwork M E) (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ)
    (j : E) (m n : M) :
    hillSecondDeriv Γ rbar r' c xbar j m n =
      if m = n then
        -(c j m + 1) * r' j m / xbar m +
          (r' j m) ^ 2 / rbar j * (1 + 1 / Γ.reactantCoeff j m)
      else
        r' j m * r' j n / rbar j := rfl

/-- Diagonal evaluation of `hillSecondDeriv`. -/
@[simp, grind =] theorem hillSecondDeriv_diag [DecidableEq M]
    (Γ : ChemicalNetwork M E) (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ)
    (j : E) (m : M) :
    hillSecondDeriv Γ rbar r' c xbar j m m =
      -(c j m + 1) * r' j m / xbar m +
        (r' j m) ^ 2 / rbar j * (1 + 1 / Γ.reactantCoeff j m) := by
  simp [hillSecondDeriv_def]

/-- Off-diagonal evaluation of `hillSecondDeriv`. -/
theorem hillSecondDeriv_offdiag [DecidableEq M]
    (Γ : ChemicalNetwork M E) (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ)
    (j : E) {m n : M} (hmn : m ≠ n) :
    hillSecondDeriv Γ rbar r' c xbar j m n = r' j m * r' j n / rbar j := by
  simp [hillSecondDeriv_def, hmn]

/-- Full saddle-node bifurcation conclusion for a $C^\infty$ one-parameter ODE $\dot{x} = g(x,
\lambda)$ on domain $\Omega$ at equilibrium `(x₀, lam₀)` with spectral index `κ` and left/right
eigenvectors `w, v`: matches the conclusion of `saddleNodeBifurcation` for `k = ⊤`. -/
@[expose]
def HasSaddleNodeBifurcation [Fintype M] [DecidableEq M]
    (g : (M → ℝ) → ℝ → (M → ℝ)) (Ω : Set ((M → ℝ) × ℝ))
    (x₀ : M → ℝ) (lam₀ : ℝ) (κ : ℕ) (v w : M → ℝ) : Prop :=
  g x₀ lam₀ = 0 ∧
  IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧
  IsSN2 g x₀ lam₀ w ∧
  IsSN3 g x₀ lam₀ v w ∧
  let turnDir : ℝ :=
    -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
      (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)
  ∃ (δ ε ηb η₀ : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < ηb ∧ η₀ ∈ Ioo 0 ηb ∧
    ball x₀ δ ×ˢ Ioo (lam₀ - ηb) (lam₀ + ηb) ⊆ Ω ∧
    ∃ (xCurve : ℝ → (M → ℝ)) (lamCurve : ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) xCurve (Ioo (-ε) ε) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) lamCurve (Ioo (-ε) ε) ∧
      xCurve 0 = x₀ ∧ lamCurve 0 = lam₀ ∧
      deriv xCurve 0 = v ∧ deriv lamCurve 0 = 0 ∧
      deriv (deriv lamCurve) 0 ≠ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, xCurve s ∈ ball x₀ δ ∧
        lamCurve s ∈ Ioo (lam₀ - ηb) (lam₀ + ηb) ∧ g (xCurve s) (lamCurve s) = 0) ∧
      (∀ x ∈ ball x₀ δ, ∀ lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀),
        g x lam = 0 ↔ ∃ s ∈ Ioo (-ε) ε, x = xCurve s ∧ lam = lamCurve s) ∧
      (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂) ∧
      {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} ∧
      (0 < turnDir →
        0 < deriv (deriv lamCurve) 0 ∧
        (∀ lam ∈ Ioo (lam₀ - ηb) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
        (∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
          lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
          {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
          xCurve s₁ ≠ xCurve s₂ ∧
          ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
            HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
           (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
            HasHyperbolicStableDim g lam (xCurve s₂) κ)))) ∧
      (turnDir < 0 →
        deriv (deriv lamCurve) 0 < 0 ∧
        (∀ lam ∈ Ioo lam₀ (lam₀ + ηb), ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
        (∀ lam ∈ Ioo (lam₀ - η₀) lam₀, ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
          lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
          {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
          xCurve s₁ ≠ xCurve s₂ ∧
          ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
            HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
           (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
            HasHyperbolicStableDim g lam (xCurve s₂) κ))))

/-- Definitional unfolding of `HasSaddleNodeBifurcation`. -/
theorem hasSaddleNodeBifurcation_def [Fintype M] [DecidableEq M]
    (g : (M → ℝ) → ℝ → (M → ℝ)) (Ω : Set ((M → ℝ) × ℝ))
    (x₀ : M → ℝ) (lam₀ : ℝ) (κ : ℕ) (v w : M → ℝ) :
    HasSaddleNodeBifurcation g Ω x₀ lam₀ κ v w =
      (g x₀ lam₀ = 0 ∧
        IsSN1 (spatialJacobian g x₀ lam₀) κ v w ∧
        IsSN2 g x₀ lam₀ w ∧
        IsSN3 g x₀ lam₀ v w ∧
        let turnDir : ℝ :=
          -(w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v) /
            (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀)
        ∃ (δ ε ηb η₀ : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < ηb ∧ η₀ ∈ Ioo 0 ηb ∧
          ball x₀ δ ×ˢ Ioo (lam₀ - ηb) (lam₀ + ηb) ⊆ Ω ∧
          ∃ (xCurve : ℝ → (M → ℝ)) (lamCurve : ℝ → ℝ),
            ContDiffOn ℝ (⊤ : ℕ∞) xCurve (Ioo (-ε) ε) ∧
            ContDiffOn ℝ (⊤ : ℕ∞) lamCurve (Ioo (-ε) ε) ∧
            xCurve 0 = x₀ ∧ lamCurve 0 = lam₀ ∧
            deriv xCurve 0 = v ∧ deriv lamCurve 0 = 0 ∧
            deriv (deriv lamCurve) 0 ≠ 0 ∧
            (∀ s ∈ Ioo (-ε) ε, xCurve s ∈ ball x₀ δ ∧
              lamCurve s ∈ Ioo (lam₀ - ηb) (lam₀ + ηb) ∧ g (xCurve s) (lamCurve s) = 0) ∧
            (∀ x ∈ ball x₀ δ, ∀ lam ∈ Ioo (lam₀ - η₀) (lam₀ + η₀),
              g x lam = 0 ↔ ∃ s ∈ Ioo (-ε) ε, x = xCurve s ∧ lam = lamCurve s) ∧
            (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, xCurve s₁ = xCurve s₂ → s₁ = s₂) ∧
            {x ∈ ball x₀ δ | g x lam₀ = 0} = {x₀} ∧
            (0 < turnDir →
              0 < deriv (deriv lamCurve) 0 ∧
              (∀ lam ∈ Ioo (lam₀ - ηb) lam₀, ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
              (∀ lam ∈ Ioo lam₀ (lam₀ + η₀), ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
                lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
                {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
                xCurve s₁ ≠ xCurve s₂ ∧
                ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
                  HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
                 (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
                  HasHyperbolicStableDim g lam (xCurve s₂) κ)))) ∧
            (turnDir < 0 →
              deriv (deriv lamCurve) 0 < 0 ∧
              (∀ lam ∈ Ioo lam₀ (lam₀ + ηb), ∀ x ∈ ball x₀ δ, g x lam ≠ 0) ∧
              (∀ lam ∈ Ioo (lam₀ - η₀) lam₀, ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
                lamCurve s₁ = lam ∧ lamCurve s₂ = lam ∧
                {x ∈ ball x₀ δ | g x lam = 0} = {xCurve s₁, xCurve s₂} ∧
                xCurve s₁ ≠ xCurve s₂ ∧
                ((HasHyperbolicStableDim g lam (xCurve s₁) κ ∧
                  HasHyperbolicStableDim g lam (xCurve s₂) (κ + 1)) ∨
                 (HasHyperbolicStableDim g lam (xCurve s₁) (κ + 1) ∧
                  HasHyperbolicStableDim g lam (xCurve s₂) κ))))) := rfl

/-- Any $C^\infty$ ODE family satisfying `g x₀ lam₀ = 0`, `(SN1)`, `(SN2)`, and `(SN3)` at
`(x₀, lam₀)` in an open domain `Ω` satisfies `HasSaddleNodeBifurcation`. -/
theorem hasSaddleNodeBifurcation_of_SN [Fintype M] [DecidableEq M]
    {g : (M → ℝ) → ℝ → (M → ℝ)} {Ω : Set ((M → ℝ) × ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ}
    {κ : ℕ} {v w : M → ℝ}
    (hΩ : IsOpen Ω) (hmem : (x₀, lam₀) ∈ Ω)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (M → ℝ) × ℝ ↦ g p.1 p.2) Ω)
    (heq : g x₀ lam₀ = 0) (hSN1 : IsSN1 (spatialJacobian g x₀ lam₀) κ v w)
    (hSN2 : IsSN2 g x₀ lam₀ w) (hSN3 : IsSN3 g x₀ lam₀ v w) :
    HasSaddleNodeBifurcation g Ω x₀ lam₀ κ v w :=
  ⟨heq, hSN1, hSN2, hSN3,
    saddleNodeBifurcation hΩ hmem (le_top : (2 : ℕ∞) ≤ ⊤) hg heq hSN1 hSN2 hSN3⟩

end HillDefinitions

section HillCalculus

variable {M E : Type*}

private lemma hillFactor_pos {b c s u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    0 < hillFactor b c s u := by
  rw [hillFactor_def]
  have hpow : 0 < u ^ c := Real.rpow_pos_of_pos hu c
  have hden : 0 < 1 + b * u ^ c := by positivity
  exact Real.rpow_pos_of_pos (div_pos hpow hden) s

/-- Positivity of `hillRate` on `posOrthant M` for `a > 0` and `b ≥ 0`. -/
theorem hillRate_pos [Fintype M] {a : ℝ} {b c s x : M → ℝ}
    (ha : 0 < a) (hb : ∀ m, 0 ≤ b m) (hx : x ∈ posOrthant M) :
    0 < hillRate a b c s x := by
  rw [hillRate_def]
  exact mul_pos ha (Finset.prod_pos fun m _ ↦ hillFactor_pos (hb m) (hx m))

private lemma hillFactor_contDiffOn {b c s : ℝ} (hb : 0 ≤ b) :
    ContDiffOn ℝ ∞ (hillFactor b c s) (Ioi (0 : ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun u : ℝ ↦ u ^ c) (Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne fun u hu ↦ (mem_Ioi.mp hu).ne'
  have hden : ContDiffOn ℝ ∞ (fun u : ℝ ↦ 1 + b * u ^ c) (Ioi (0 : ℝ)) :=
    contDiffOn_const.add (contDiffOn_const.mul h1)
  have hden_ne : ∀ u ∈ Ioi (0 : ℝ), 1 + b * u ^ c ≠ 0 := fun u hu ↦ by
    have hp : 0 < u ^ c := Real.rpow_pos_of_pos hu c
    linarith [mul_nonneg hb hp.le]
  have hfrac : ContDiffOn ℝ ∞ (fun u : ℝ ↦ u ^ c / (1 + b * u ^ c)) (Ioi (0 : ℝ)) :=
    h1.div hden hden_ne
  have hfrac_ne : ∀ u ∈ Ioi (0 : ℝ), u ^ c / (1 + b * u ^ c) ≠ 0 := fun u hu ↦
    div_ne_zero (Real.rpow_pos_of_pos hu c).ne' (hden_ne u hu)
  exact hfrac.rpow_const_of_ne hfrac_ne

private lemma contDiffOn_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {s : Finset ι} {f : ι → E → ℝ} {t : Set E}
    (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) t) :
    ContDiffOn ℝ n (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness (`C^∞`) of `hillRate` on `posOrthant M` for `b ≥ 0`. -/
theorem hillRate_contDiffOn [Fintype M] (a : ℝ) {b : M → ℝ} (c s : M → ℝ)
    (hb : ∀ m, 0 ≤ b m) : ContDiffOn ℝ ∞ (hillRate a b c s) (posOrthant M) := by
  have hfun : hillRate a b c s = fun x ↦ a * ∏ m : M, hillFactor (b m) (c m) (s m) (x m) := rfl
  rw [hfun]
  refine contDiffOn_const.mul (contDiffOn_finset_prod fun m _ ↦ ?_)
  exact (hillFactor_contDiffOn (hb m)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) m).contDiff.contDiffOn
    fun x hx ↦ hx m

private lemma hasDerivAt_hillFactor (b c s : ℝ) {u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    HasDerivAt (hillFactor b c s)
      ((s * c / (u * (1 + b * u ^ c))) * hillFactor b c s u) u := by
  have hpow_pos : 0 < u ^ c := Real.rpow_pos_of_pos hu c
  have hden_pos : 0 < 1 + b * u ^ c := by positivity
  have hfrac_pos : 0 < u ^ c / (1 + b * u ^ c) := div_pos hpow_pos hden_pos
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * u ^ (c - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + b * t ^ c) (b * (c * u ^ (c - 1))) u := by
    simpa using (hd_pow.const_mul b).const_add 1
  have hd_frac : HasDerivAt (fun t : ℝ ↦ t ^ c / (1 + b * t ^ c))
      ((c * u ^ (c - 1) * (1 + b * u ^ c) - u ^ c * (b * (c * u ^ (c - 1)))) /
        (1 + b * u ^ c) ^ 2) u :=
    hd_pow.div hd_den hden_pos.ne'
  have hd_val : HasDerivAt (hillFactor b c s)
      (((c * u ^ (c - 1) * (1 + b * u ^ c) - u ^ c * (b * (c * u ^ (c - 1)))) /
        (1 + b * u ^ c) ^ 2) * s * (u ^ c / (1 + b * u ^ c)) ^ (s - 1)) u :=
    hd_frac.rpow_const (Or.inl hfrac_pos.ne')
  refine hd_val.congr_deriv ?_
  have hpow_sub : u ^ (c - 1) = u ^ c / u := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  have hf_sub : (u ^ c / (1 + b * u ^ c)) ^ (s - 1) =
      hillFactor b c s u / (u ^ c / (1 + b * u ^ c)) := by
    rw [hillFactor_def, Real.rpow_sub hfrac_pos, Real.rpow_one]
  rw [hpow_sub, hf_sub]
  have hpow_ne : u ^ c ≠ 0 := hpow_pos.ne'
  have hden_ne : 1 + b * u ^ c ≠ 0 := hden_pos.ne'
  have hu_ne : u ≠ 0 := hu.ne'
  field_simp
  ring

private lemma hasDerivAt_deriv_hillFactor (b c s : ℝ) {u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    HasDerivAt (deriv (hillFactor b c s))
      ((-(c + 1) / u + (s + 1) * c / (u * (1 + b * u ^ c))) *
        ((s * c / (u * (1 + b * u ^ c))) * hillFactor b c s u)) u := by
  have hev : deriv (hillFactor b c s) =ᶠ[𝓝 u]
      fun t ↦ (s * c / (t * (1 + b * t ^ c))) * hillFactor b c s t := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_hillFactor b c s hb ht).deriv
  have hpow_pos : 0 < u ^ c := Real.rpow_pos_of_pos hu c
  have hden_pos : 0 < 1 + b * u ^ c := by positivity
  have hprod_pos : 0 < u * (1 + b * u ^ c) := mul_pos hu hden_pos
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * u ^ (c - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + b * t ^ c) (b * (c * u ^ (c - 1))) u := by
    simpa using (hd_pow.const_mul b).const_add 1
  have hd_ud : HasDerivAt (fun t : ℝ ↦ t * (1 + b * t ^ c))
      (1 * (1 + b * u ^ c) + u * (b * (c * u ^ (c - 1)))) u :=
    (hasDerivAt_id u).mul hd_den
  have hd_coef : HasDerivAt (fun t : ℝ ↦ s * c / (t * (1 + b * t ^ c)))
      ((-(s * c * (1 * (1 + b * u ^ c) + u * (b * (c * u ^ (c - 1)))))) /
        (u * (1 + b * u ^ c)) ^ 2) u :=
    ((hasDerivAt_const u (s * c)).div hd_ud hprod_pos.ne').congr_deriv (by ring)
  have hd_f := hasDerivAt_hillFactor b c s hb hu
  refine (hd_coef.mul hd_f).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hpow_sub : u ^ (c - 1) = u ^ c / u := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  rw [hpow_sub]
  have hden_ne : 1 + b * u ^ c ≠ 0 := hden_pos.ne'
  have hu_ne : u ≠ 0 := hu.ne'
  field_simp
  ring

private lemma hasDerivAt_hillRate_coord [Fintype M] [DecidableEq M]
    (a : ℝ) {b c s x : M → ℝ} (hb : ∀ n, 0 ≤ b n) (hx : x ∈ posOrthant M) (m : M) :
    HasDerivAt (fun t : ℝ ↦ hillRate a b c s (Function.update x m t))
      ((s m * c m / (x m * (1 + b m * x m ^ c m))) * hillRate a b c s x) (x m) := by
  let rest : ℝ := a * ∏ n ∈ Finset.univ.erase m, hillFactor (b n) (c n) (s n) (x n)
  have hfun : (fun t : ℝ ↦ hillRate a b c s (Function.update x m t)) =
      fun t ↦ rest * hillFactor (b m) (c m) (s m) t := by
    ext t
    rw [hillRate_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have her : (∏ n ∈ Finset.univ.erase m,
        (Function.update x m t n ^ c n / (1 + b n * Function.update x m t n ^ c n)) ^ s n) =
        ∏ n ∈ Finset.univ.erase m, hillFactor (b n) (c n) (s n) (x n) :=
      Finset.prod_congr rfl fun n hn ↦ by
        simp [hillFactor_def, Function.update_of_ne (Finset.ne_of_mem_erase hn)]
    rw [her, Function.update_self]
    simp only [rest, hillFactor_def]
    ring
  have hval : rest * hillFactor (b m) (c m) (s m) (x m) = hillRate a b c s x := by
    have h0 := congrFun hfun (x m)
    simpa [Function.update_eq_self] using h0.symm
  rw [hfun]
  refine ((hasDerivAt_hillFactor (b m) (c m) (s m) (hb m) (hx m)).const_mul rest).congr_deriv ?_
  rw [← hval]; ring

/-- Exact partial derivative of `hillRate` with respect to species `m` at `x ∈ posOrthant M`. -/
theorem fderiv_hillRate_single [Fintype M] [DecidableEq M]
    (a : ℝ) {b c s x : M → ℝ} (hb : ∀ n, 0 ≤ b n) (hx : x ∈ posOrthant M) (m : M) :
    fderiv ℝ (hillRate a b c s) x (Pi.single m 1) =
      (s m * c m / (x m * (1 + b m * x m ^ c m))) * hillRate a b c s x := by
  have hdiff : DifferentiableAt ℝ (hillRate a b c s) x :=
    ((hillRate_contDiffOn a c s hb).contDiffAt
      ((isOpen_posOrthant M).mem_nhds hx)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update x m t) (Pi.single m (1 : ℝ)) (x m) := by
    have hlin : (fun t : ℝ ↦ Function.update x m t) =
        fun t ↦ x + (t - x m) • Pi.single m (1 : ℝ) := by
      ext t n
      by_cases hn : n = m
      · subst hn; simp
      · simp [Function.update_of_ne hn, Pi.single_eq_of_ne hn]
    rw [hlin]
    simpa using (((hasDerivAt_id (x m)).sub_const (x m)).smul_const
      (Pi.single m (1 : ℝ))).const_add x
  have hcomp := (show HasFDerivAt (hillRate a b c s) (fderiv ℝ (hillRate a b c s) x)
      (Function.update x m (x m)) by simpa [Function.update_eq_self] using
      hdiff.hasFDerivAt).comp_hasDerivAt (x m) hline
  exact (hcomp.unique (hasDerivAt_hillRate_coord a hb hx m)).symm ▸ rfl

/-- `hillRate` is a chemical function on `posOrthant M` whenever `a > 0` and `b ≥ 0`. -/
theorem hillRate_isChemicalOn [Fintype M] (Γ : ChemicalNetwork M E) {j : E}
    {a : ℝ} {b c : M → ℝ} (ha : 0 < a) (hb : ∀ m, 0 ≤ b m) :
    Γ.IsChemicalOn j (posOrthant M) (hillRate a b c (Γ.reactantCoeff j)) := by
  refine ⟨Subset.rfl, hillRate_contDiffOn a c (Γ.reactantCoeff j) hb,
    fun x hx ↦ hillRate_pos ha hb hx, fun x _ y _ hxy ↦ ?_⟩
  rw [hillRate_def, hillRate_def]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases hr : Γ.IsReactant j m
  · rw [hxy m hr]
  · have hs0 : Γ.reactantCoeff j m = 0 := not_not.mp hr
    simp [hs0]

/-- `hillRate` is a monotone chemical function on `posOrthant M` whenever `a > 0`, `b ≥ 0`,
and `c > 0`. -/
theorem hillRate_isMonotoneChemicalOn [Fintype M] [DecidableEq M] (Γ : ChemicalNetwork M E)
    {j : E} {a : ℝ} {b c : M → ℝ} (ha : 0 < a) (hb : ∀ m, 0 ≤ b m) (hc : ∀ m, 0 < c m) :
    Γ.IsMonotoneChemicalOn j (posOrthant M) (hillRate a b c (Γ.reactantCoeff j)) := by
  refine ⟨hillRate_isChemicalOn Γ ha hb, fun x hx m hm ↦ ?_⟩
  rw [fderiv_hillRate_single a hb hx m]
  have hs : 0 < Γ.reactantCoeff j m := Γ.isReactant_iff_pos.mp hm
  have hpow : 0 < x m ^ c m := Real.rpow_pos_of_pos (hx m) (c m)
  have hden : 0 < 1 + b m * x m ^ c m := by linarith [mul_nonneg (hb m) hpow.le]
  have hrate : 0 < hillRate a b c (Γ.reactantCoeff j) x := hillRate_pos ha hb hx
  exact mul_pos (div_pos (mul_pos hs (hc m)) (mul_pos (hx m) hden)) hrate

/-- `hillRate` satisfies `Γ.IsMonotoneChemical j` whenever `a > 0`, `b ≥ 0`, and `c > 0`. -/
theorem hillRate_isMonotoneChemical [Fintype M] [DecidableEq M] (Γ : ChemicalNetwork M E)
    {j : E} {a : ℝ} {b c : M → ℝ} (ha : 0 < a) (hb : ∀ m, 0 ≤ b m) (hc : ∀ m, 0 < c m) :
    Γ.IsMonotoneChemical j (hillRate a b c (Γ.reactantCoeff j)) :=
  hillRate_isMonotoneChemicalOn Γ ha hb hc

/-- Exact diagonal second partial derivative of `hillRate` at `x ∈ posOrthant M` when `s m ≠ 0`:
$f''_{mm}(x) = -(c_m + 1) f'_m(x) / x_m + (f'_m(x))^2 / f(x) \cdot (1 + 1 / s_m)$. -/
theorem secondDeriv_hillRate_diag [Fintype M] [DecidableEq M]
    {a : ℝ} {b c s x : M → ℝ} (ha : 0 < a) (hb : ∀ n, 0 ≤ b n)
    (hx : x ∈ posOrthant M) {m : M} (hs : s m ≠ 0) :
    fderiv ℝ (fderiv ℝ (hillRate a b c s)) x (Pi.single m 1) (Pi.single m 1) =
      -(c m + 1) * fderiv ℝ (hillRate a b c s) x (Pi.single m 1) / x m +
        (fderiv ℝ (hillRate a b c s) x (Pi.single m 1)) ^ 2 / hillRate a b c s x *
          (1 + 1 / s m) := by
  have hc2 : ContDiffAt ℝ 2 (hillRate a b c s) x :=
    ((hillRate_contDiffOn a c s hb).contDiffAt ((isOpen_posOrthant M).mem_nhds hx)).of_le
      (by norm_num)
  have h1 := hc2.hasFDerivAt_fderiv_apply le_rfl (Pi.single m (1 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update x m t) (Pi.single m (1 : ℝ)) (x m) := by
    have hlin : (fun t : ℝ ↦ Function.update x m t) =
        fun t ↦ x + (t - x m) • Pi.single m (1 : ℝ) := by
      ext t n; by_cases hn : n = m <;> simp [hn]
    rw [hlin]
    simpa using (((hasDerivAt_id (x m)).sub_const (x m)).smul_const
      (Pi.single m (1 : ℝ))).const_add x
  have hcomp := (show HasFDerivAt (fun y ↦ fderiv ℝ (hillRate a b c s) y (Pi.single m 1))
      ((fderiv ℝ (fderiv ℝ (hillRate a b c s)) x).flip (Pi.single m 1))
      (Function.update x m (x m)) by simpa [Function.update_eq_self] using h1).comp_hasDerivAt
        (x m) hline
  let rest : ℝ := a * ∏ n ∈ Finset.univ.erase m, hillFactor (b n) (c n) (s n) (x n)
  have hev : (fun t : ℝ ↦ fderiv ℝ (hillRate a b c s) (Function.update x m t) (Pi.single m 1)) =ᶠ[
      𝓝 (x m)] fun t ↦ rest * deriv (hillFactor (b m) (c m) (s m)) t := by
    filter_upwards [isOpen_Ioi.mem_nhds (hx m)] with t ht
    have hxt : Function.update x m t ∈ posOrthant M := fun n ↦ by
      by_cases hn : n = m
      · subst hn; simpa using ht
      · simpa [Function.update_of_ne hn] using hx n
    rw [fderiv_hillRate_single a hb hxt m, Function.update_self,
      (hasDerivAt_hillFactor (b m) (c m) (s m) (hb m) ht).deriv, hillRate_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have her : (∏ n ∈ Finset.univ.erase m,
        (Function.update x m t n ^ c n / (1 + b n * Function.update x m t n ^ c n)) ^ s n) =
        ∏ n ∈ Finset.univ.erase m, hillFactor (b n) (c n) (s n) (x n) :=
      Finset.prod_congr rfl fun n hn ↦ by
        simp [hillFactor_def, Function.update_of_ne (Finset.ne_of_mem_erase hn)]
    rw [her, Function.update_self]
    simp only [rest, hillFactor_def]
    ring
  have hd2 := ((hasDerivAt_deriv_hillFactor (b m) (c m) (s m) (hb m) (hx m)).const_mul
    rest).congr_of_eventuallyEq hev
  have heq : fderiv ℝ (fderiv ℝ (hillRate a b c s)) x (Pi.single m 1) (Pi.single m 1) =
      rest * ((-(c m + 1) / x m + (s m + 1) * c m / (x m * (1 + b m * x m ^ c m))) *
        ((s m * c m / (x m * (1 + b m * x m ^ c m))) * hillFactor (b m) (c m) (s m) (x m))) :=
    hcomp.unique hd2
  have hrate_eq : rest * hillFactor (b m) (c m) (s m) (x m) = hillRate a b c s x := by
    rw [hillRate_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [rest, hillFactor_def]; ring
  have hrate_ne : hillRate a b c s x ≠ 0 := (hillRate_pos ha hb hx).ne'
  have hx_ne : x m ≠ 0 := (hx m).ne'
  have hden_ne : 1 + b m * x m ^ c m ≠ 0 := by
    have hp : 0 < x m ^ c m := Real.rpow_pos_of_pos (hx m) (c m)
    linarith [mul_nonneg (hb m) hp.le]
  rw [heq, fderiv_hillRate_single a hb hx m, ← hrate_eq]
  rw [← hrate_eq] at hrate_ne
  field_simp

/-- Exact off-diagonal second partial derivative of `hillRate` at `x ∈ posOrthant M` for `m ≠ n`:
$f''_{mn}(x) = f'_m(x) f'_n(x) / f(x)$. -/
theorem secondDeriv_hillRate_offdiag [Fintype M] [DecidableEq M]
    {a : ℝ} {b c s x : M → ℝ} (ha : 0 < a) (hb : ∀ k, 0 ≤ b k)
    (hx : x ∈ posOrthant M) {m n : M} (hmn : m ≠ n) :
    fderiv ℝ (fderiv ℝ (hillRate a b c s)) x (Pi.single m 1) (Pi.single n 1) =
      fderiv ℝ (hillRate a b c s) x (Pi.single m 1) *
        fderiv ℝ (hillRate a b c s) x (Pi.single n 1) / hillRate a b c s x := by
  have hc2 : ContDiffAt ℝ 2 (hillRate a b c s) x :=
    ((hillRate_contDiffOn a c s hb).contDiffAt ((isOpen_posOrthant M).mem_nhds hx)).of_le
      (by norm_num)
  have h1 := hc2.hasFDerivAt_fderiv_apply le_rfl (Pi.single n (1 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update x m t) (Pi.single m (1 : ℝ)) (x m) := by
    have hlin : (fun t : ℝ ↦ Function.update x m t) =
        fun t ↦ x + (t - x m) • Pi.single m (1 : ℝ) := by
      ext t k; by_cases hk : k = m <;> simp [hk]
    rw [hlin]
    simpa using (((hasDerivAt_id (x m)).sub_const (x m)).smul_const
      (Pi.single m (1 : ℝ))).const_add x
  have hcomp := (show HasFDerivAt (fun y ↦ fderiv ℝ (hillRate a b c s) y (Pi.single n 1))
      ((fderiv ℝ (fderiv ℝ (hillRate a b c s)) x).flip (Pi.single n 1))
      (Function.update x m (x m)) by simpa [Function.update_eq_self] using h1).comp_hasDerivAt
        (x m) hline
  let coeffN : ℝ := s n * c n / (x n * (1 + b n * x n ^ c n))
  have hev : (fun t : ℝ ↦ fderiv ℝ (hillRate a b c s) (Function.update x m t) (Pi.single n 1)) =ᶠ[
      𝓝 (x m)] fun t ↦ coeffN * hillRate a b c s (Function.update x m t) := by
    filter_upwards [isOpen_Ioi.mem_nhds (hx m)] with t ht
    have hxt : Function.update x m t ∈ posOrthant M := fun k ↦ by
      by_cases hk : k = m
      · subst hk; simpa using ht
      · simpa [Function.update_of_ne hk] using hx k
    rw [fderiv_hillRate_single a hb hxt n, Function.update_of_ne hmn.symm]
  have hd := ((hasDerivAt_hillRate_coord a hb hx m).const_mul coeffN).congr_of_eventuallyEq hev
  have heq : fderiv ℝ (fderiv ℝ (hillRate a b c s)) x (Pi.single m 1) (Pi.single n 1) =
      coeffN * ((s m * c m / (x m * (1 + b m * x m ^ c m))) * hillRate a b c s x) :=
    hcomp.unique hd
  have hrate_ne : hillRate a b c s x ≠ 0 := (hillRate_pos ha hb hx).ne'
  rw [heq, fderiv_hillRate_single a hb hx m, fderiv_hillRate_single a hb hx n]
  dsimp only [coeffN]
  field_simp

/-- Joint smoothness (`C^∞`) of `hillDrift` in `(x, lam)` on `posOrthant M ×ˢ Ioi 0` when all
fixed `b j m ≥ 0`. -/
theorem hillDrift_contDiffOn [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) {b : E → M → ℝ} (c : E → M → ℝ) (η : E) (mStar : M)
    (hb : ∀ j m, 0 ≤ b j m) :
    ContDiffOn ℝ ∞ (fun p : (M → ℝ) × ℝ ↦ hillDrift Γ a b c η mStar p.1 p.2)
      (posOrthant M ×ˢ Ioi (0 : ℝ)) := by
  let Ω : Set ((M → ℝ) × ℝ) := posOrthant M ×ˢ Ioi (0 : ℝ)
  have hrate : ∀ j : E, ContDiffOn ℝ ∞
      (fun p : (M → ℝ) × ℝ ↦ hillParamRate Γ a b c η mStar j p.1 p.2) Ω := fun j ↦ by
    have hfun : (fun p : (M → ℝ) × ℝ ↦ hillParamRate Γ a b c η mStar j p.1 p.2) =
        fun p ↦ a j * ∏ m : M,
          (p.1 m ^ c j m / (1 + updateEntry b η mStar p.2 j m * p.1 m ^ c j m)) ^
            Γ.reactantCoeff j m := rfl
    rw [hfun]
    refine contDiffOn_const.mul (contDiffOn_finset_prod fun m _ ↦ ?_)
    have hxm : ContDiffOn ℝ ∞ (fun p : (M → ℝ) × ℝ ↦ p.1 m) Ω :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M ↦ ℝ) m).comp
        (ContinuousLinearMap.fst ℝ (M → ℝ) ℝ)).contDiff.contDiffOn
    have hpow : ContDiffOn ℝ ∞ (fun p : (M → ℝ) × ℝ ↦ p.1 m ^ c j m) Ω :=
      hxm.rpow_const_of_ne fun p hp ↦ (hp.1 m).ne'
    have hbm : ContDiffOn ℝ ∞ (fun p : (M → ℝ) × ℝ ↦ updateEntry b η mStar p.2 j m) Ω := by
      by_cases hjm : j = η ∧ m = mStar
      · have heq : (fun p : (M → ℝ) × ℝ ↦ updateEntry b η mStar p.2 j m) = fun p ↦ p.2 := by
          ext p; simp [updateEntry_apply, hjm.1, hjm.2]
        rw [heq]; exact contDiffOn_snd
      · have heq : (fun p : (M → ℝ) × ℝ ↦ updateEntry b η mStar p.2 j m) =
            fun _ ↦ b j m := by
          ext p; exact updateEntry_of_ne b η mStar p.2 (not_and_or.mp hjm)
        rw [heq]; exact contDiffOn_const
    have hden_pos : ∀ p ∈ Ω, 0 < 1 + updateEntry b η mStar p.2 j m * p.1 m ^ c j m := fun p hp ↦ by
      have hp_pow : 0 < p.1 m ^ c j m := Real.rpow_pos_of_pos (hp.1 m) (c j m)
      have hb_nn : 0 ≤ updateEntry b η mStar p.2 j m := by
        rw [updateEntry_apply]; split_ifs
        · exact hp.2.le
        · exact hb j m
      linarith [mul_nonneg hb_nn hp_pow.le]
    have hfrac : ContDiffOn ℝ ∞
        (fun p : (M → ℝ) × ℝ ↦ p.1 m ^ c j m /
          (1 + updateEntry b η mStar p.2 j m * p.1 m ^ c j m)) Ω :=
      hpow.div (contDiffOn_const.add (hbm.mul hpow)) fun p hp ↦ (hden_pos p hp).ne'
    exact hfrac.rpow_const_of_ne fun p hp ↦
      div_ne_zero (Real.rpow_pos_of_pos (hp.1 m) (c j m)).ne' (hden_pos p hp).ne'
  rw [contDiffOn_pi]
  intro m
  have hcomp : (fun p : (M → ℝ) × ℝ ↦ hillDrift Γ a b c η mStar p.1 p.2 m) =
      fun p ↦ ∑ j : E, Γ.stoichMatrix m j * hillParamRate Γ a b c η mStar j p.1 p.2 := rfl
  rw [hcomp]
  exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hrate j)

/-- Exact derivative of reaction `η`'s Hill rate with respect to `lam = b η mStar`. -/
theorem hasDerivAt_hillParamRate_self [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) {b : E → M → ℝ} (c : E → M → ℝ)
    (η : E) (mStar : M) {x : M → ℝ} (hx : x ∈ posOrthant M) {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    HasDerivAt (fun lam ↦ hillParamRate Γ a b c η mStar η x lam)
      (-(Γ.reactantCoeff η mStar * x mStar ^ c η mStar /
        (1 + lam₀ * x mStar ^ c η mStar)) *
        hillParamRate Γ a b c η mStar η x lam₀) lam₀ := by
  let rest : ℝ := a η * ∏ m ∈ Finset.univ.erase mStar,
    hillFactor (b η m) (c η m) (Γ.reactantCoeff η m) (x m)
  have hfun : (fun lam ↦ hillParamRate Γ a b c η mStar η x lam) =
      fun lam ↦ rest * (x mStar ^ c η mStar / (1 + lam * x mStar ^ c η mStar)) ^
        Γ.reactantCoeff η mStar := by
    ext lam
    rw [hillParamRate_def, hillRate_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar)]
    have her : (∏ m ∈ Finset.univ.erase mStar,
        (x m ^ c η m / (1 + updateEntry b η mStar lam η m * x m ^ c η m)) ^
          Γ.reactantCoeff η m) =
        ∏ m ∈ Finset.univ.erase mStar,
          hillFactor (b η m) (c η m) (Γ.reactantCoeff η m) (x m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        rw [updateEntry_of_ne b η mStar lam (Or.inr (Finset.ne_of_mem_erase hm)), hillFactor_def]
    rw [her]
    simp only [rest, updateEntry_apply, and_self, ↓reduceIte]
    ring
  have hval : rest * (x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) ^
      Γ.reactantCoeff η mStar = hillParamRate Γ a b c η mStar η x lam₀ :=
    (congrFun hfun lam₀).symm
  rw [hfun]
  have hpow_pos : 0 < x mStar ^ c η mStar := Real.rpow_pos_of_pos (hx mStar) (c η mStar)
  have hden_pos : 0 < 1 + lam₀ * x mStar ^ c η mStar := by
    linarith [mul_nonneg hlam₀ hpow_pos.le]
  have hfrac_pos : 0 < x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar) :=
    div_pos hpow_pos hden_pos
  have hd_den : HasDerivAt (fun lam : ℝ ↦ 1 + lam * x mStar ^ c η mStar)
      (x mStar ^ c η mStar) lam₀ := by
    simpa using ((hasDerivAt_id lam₀).mul_const (x mStar ^ c η mStar)).const_add 1
  have hd_frac : HasDerivAt (fun lam : ℝ ↦ x mStar ^ c η mStar / (1 + lam * x mStar ^ c η mStar))
      (-(x mStar ^ c η mStar * x mStar ^ c η mStar) / (1 + lam₀ * x mStar ^ c η mStar) ^ 2) lam₀ :=
    ((hasDerivAt_const lam₀ (x mStar ^ c η mStar)).div hd_den hden_pos.ne').congr_deriv (by ring)
  have hd_rpow := hd_frac.rpow_const (p := Γ.reactantCoeff η mStar) (Or.inl hfrac_pos.ne')
  refine (hd_rpow.const_mul rest).congr_deriv ?_
  have hrpow_sub : (x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) ^
      (Γ.reactantCoeff η mStar - 1) =
      (x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) ^ Γ.reactantCoeff η mStar /
        (x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) := by
    rw [Real.rpow_sub hfrac_pos, Real.rpow_one]
  rw [hrpow_sub, ← hval]
  have hpow_ne : x mStar ^ c η mStar ≠ 0 := hpow_pos.ne'
  have hden_ne : 1 + lam₀ * x mStar ^ c η mStar ≠ 0 := hden_pos.ne'
  field_simp

/-- For `j ≠ η`, `hillParamRate` is independent of `lam` and has zero `lam`-derivative. -/
theorem hasDerivAt_hillParamRate_ne [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) (b c : E → M → ℝ) (η : E) (mStar : M)
    {j : E} (hj : j ≠ η) (x : M → ℝ) (lam₀ : ℝ) :
    HasDerivAt (fun lam ↦ hillParamRate Γ a b c η mStar j x lam) 0 lam₀ := by
  have hconst : (fun lam ↦ hillParamRate Γ a b c η mStar j x lam) =
      fun _ ↦ hillRate (a j) (b j) (c j) (Γ.reactantCoeff j) x := by
    ext lam
    rw [hillParamRate_def]
    congr 1; ext m
    exact updateEntry_of_ne b η mStar lam (Or.inl hj)
  rw [hconst]
  exact hasDerivAt_const lam₀ _

/-- Exact `lam`-derivative of `hillParamRate` on reaction `η`. -/
theorem deriv_hillParamRate_self [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (a : E → ℝ) {b : E → M → ℝ} (c : E → M → ℝ)
    (η : E) (mStar : M) {x : M → ℝ} (hx : x ∈ posOrthant M)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    deriv (fun lam ↦ hillParamRate Γ a b c η mStar η x lam) lam₀ =
      -(Γ.reactantCoeff η mStar * x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) *
        hillParamRate Γ a b c η mStar η x lam₀ :=
  (hasDerivAt_hillParamRate_self Γ a c η mStar hx hlam₀).deriv

/-- Strict negativity of the `lam`-derivative of `hillParamRate` on reaction `η` when `mStar` is a
reactant of `η`. -/
theorem deriv_hillParamRate_self_lt_zero [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) {a : E → ℝ} {b : E → M → ℝ} (c : E → M → ℝ)
    {η : E} {mStar : M} (hreact : Γ.IsReactant η mStar)
    (ha : 0 < a η) (hb : ∀ m, 0 ≤ b η m) {x : M → ℝ} (hx : x ∈ posOrthant M)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    deriv (fun lam ↦ hillParamRate Γ a b c η mStar η x lam) lam₀ < 0 := by
  rw [deriv_hillParamRate_self Γ a c η mStar hx hlam₀]
  have hs : 0 < Γ.reactantCoeff η mStar := Γ.isReactant_iff_pos.mp hreact
  have hpow : 0 < x mStar ^ c η mStar := Real.rpow_pos_of_pos (hx mStar) (c η mStar)
  have hden : 0 < 1 + lam₀ * x mStar ^ c η mStar := by linarith [mul_nonneg hlam₀ hpow.le]
  have hb' : ∀ m, 0 ≤ updateEntry b η mStar lam₀ η m := fun m ↦ by
    rw [updateEntry_apply]; split_ifs
    · exact hlam₀
    · exact hb m
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos hs hpow) hden))
    (hillRate_pos ha hb' hx)

/-- Nonvanishing of the parameter derivative of reaction `η` when `mStar` is a reactant of `η`. -/
theorem hillParamRate_deriv_ne_zero [Fintype M] [DecidableEq M] [DecidableEq E]
    (Γ : ChemicalNetwork M E) {a : E → ℝ} {b : E → M → ℝ} (c : E → M → ℝ)
    {η : E} {mStar : M} (hreact : Γ.IsReactant η mStar)
    (ha : 0 < a η) (hb : ∀ m, 0 ≤ b η m) {x : M → ℝ} (hx : x ∈ posOrthant M)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    -(Γ.reactantCoeff η mStar * x mStar ^ c η mStar / (1 + lam₀ * x mStar ^ c η mStar)) *
      hillParamRate Γ a b c η mStar η x lam₀ ≠ 0 := by
  have hlt := deriv_hillParamRate_self_lt_zero Γ c hreact ha hb hx hlam₀
  rw [deriv_hillParamRate_self Γ a c η mStar hx hlam₀] at hlt
  exact hlt.ne

end HillCalculus

section HillCalibration

variable {M E : Type*}

/-- Positivity criterion for `hillBParam`: under positive `xbar`, `c`, `s`, `0 < hillBParam` iff
$x / (c s) < \bar{r} / r'$. -/
theorem hillBParam_pos_iff {rbar r' xbar c s : ℝ}
    (hx : 0 < xbar) (hc : 0 < c) (hs : 0 < s) :
    0 < hillBParam rbar r' xbar c s ↔ xbar / (c * s) < rbar / r' := by
  rw [hillBParam_def, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx c), sub_pos]
  have hcs : 0 < c * s := mul_pos hc hs
  have hrew : c * (rbar / r') * (s / xbar) = rbar / r' * (c * s) / xbar := by ring
  rw [hrew, one_lt_div hx, div_lt_iff₀ hcs]

/-- Evaluation of `hillBParamArray` on reactant pairs. -/
theorem hillBParamArray_of_isReactant (Γ : ChemicalNetwork M E)
    (rbar : E → ℝ) (r' c : E → M → ℝ) (xbar : M → ℝ) {j : E} {m : M}
    (hr : Γ.IsReactant j m) :
    hillBParamArray Γ rbar r' c xbar j m =
      hillBParam (rbar j) (r' j m) (xbar m) (c j m) (Γ.reactantCoeff j m) := by
  classical
  dsimp [hillBParamArray]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Global strict positivity of `hillBParamArray` under strict `\eqref{posb1}`. -/
theorem hillBParamArray_pos (Γ : ChemicalNetwork M E)
    {rbar : E → ℝ} {r' c : E → M → ℝ} {xbar : M → ℝ}
    (hc : ∀ j m, 0 < c j m) (hx : xbar ∈ posOrthant M)
    (hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m) :
    ∀ j m, 0 < hillBParamArray Γ rbar r' c xbar j m := fun j m ↦ by
  classical
  dsimp [hillBParamArray]
  split_ifs with hr
  · exact (hillBParam_pos_iff (hx m) (hc j m)
      (Γ.isReactant_iff_pos.mp hr)).mpr (hposb j m hr)
  · exact one_pos

/-- Strict positivity of `hillAParam` when `rbar > 0`, `b ≥ 0`, and `xbar ∈ posOrthant M`. -/
theorem hillAParam_pos [Fintype M] {rbar : ℝ} {b c s xbar : M → ℝ}
    (hr : 0 < rbar) (hb : ∀ m, 0 ≤ b m) (hx : xbar ∈ posOrthant M) :
    0 < hillAParam rbar b c s xbar := by
  rw [hillAParam_def]
  exact mul_pos hr (Finset.prod_pos fun m _ ↦ hillFactor_pos (hb m) (hx m))

/-- Value matching (`\eqref{a}`): `hillRate (hillAParam rbar b c s xbar) b c s xbar = rbar`. -/
theorem hillRate_calibrated_eval [Fintype M] (rbar : ℝ) {b c s xbar : M → ℝ}
    (hb : ∀ m, 0 ≤ b m) (hx : xbar ∈ posOrthant M) :
    hillRate (hillAParam rbar b c s xbar) b c s xbar = rbar := by
  rw [hillRate_def, hillAParam_def, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ m : M, (xbar m ^ c m / (1 + b m * xbar m ^ c m)) ^ (-s m) *
      (xbar m ^ c m / (1 + b m * xbar m ^ c m)) ^ s m) = 1 :=
    Finset.prod_eq_one fun m _ ↦ by
      have hpow : 0 < xbar m ^ c m := Real.rpow_pos_of_pos (hx m) (c m)
      have hden : 0 < 1 + b m * xbar m ^ c m := by linarith [mul_nonneg (hb m) hpow.le]
      rw [← Real.rpow_add (div_pos hpow hden), neg_add_cancel, Real.rpow_zero]
  rw [hprod, mul_one]

/-- First-derivative matching (repaired `\eqref{bconst}`): at `xbar ∈ posOrthant M`, the calibrated
Hill rate function has `m`-th partial derivative equal to `r' j m` for every reactant `m`. -/
theorem fderiv_hillRate_calibrated_single [Fintype M] [DecidableEq M]
    (Γ : ChemicalNetwork M E) {rbar : E → ℝ} {r' c : E → M → ℝ} {xbar : M → ℝ}
    (hrbar : ∀ j, 0 < rbar j) (hr' : ∀ j m, Γ.IsReactant j m → 0 < r' j m)
    (hc : ∀ j m, 0 < c j m) (hx : xbar ∈ posOrthant M)
    (hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m)
    (j : E) {m : M} (hr : Γ.IsReactant j m) :
    let b := hillBParamArray Γ rbar r' c xbar
    let a := fun k ↦ hillAParam (rbar k) (b k) (c k) (Γ.reactantCoeff k) xbar
    fderiv ℝ (hillRate (a j) (b j) (c j) (Γ.reactantCoeff j)) xbar (Pi.single m 1) = r' j m := by
  intro b a
  have hb_pos : ∀ k n, 0 < b k n := hillBParamArray_pos Γ hc hx hposb
  have hb_nn : ∀ n, 0 ≤ b j n := fun n ↦ (hb_pos j n).le
  rw [fderiv_hillRate_single (a j) hb_nn hx m, hillRate_calibrated_eval (rbar j) hb_nn hx]
  have hbm : b j m = hillBParam (rbar j) (r' j m) (xbar m) (c j m) (Γ.reactantCoeff j m) :=
    hillBParamArray_of_isReactant Γ rbar r' c xbar hr
  have hpow_ne : xbar m ^ c j m ≠ 0 := (Real.rpow_pos_of_pos (hx m) (c j m)).ne'
  have h1 : 1 + b j m * xbar m ^ c j m =
      c j m * (rbar j / r' j m) * (Γ.reactantCoeff j m / xbar m) := by
    rw [hbm, hillBParam_def, div_mul_cancel₀ _ hpow_ne]; ring
  rw [h1]
  have hxm_ne : xbar m ≠ 0 := (hx m).ne'
  have hrbar_ne : rbar j ≠ 0 := (hrbar j).ne'
  have hr'_ne : r' j m ≠ 0 := (hr' j m hr).ne'
  have hc_ne : c j m ≠ 0 := (hc j m).ne'
  have hs_ne : Γ.reactantCoeff j m ≠ 0 := hr
  field_simp

/-- The spatial Jacobian of the calibrated `hillDrift` at `(xbar, b η mStar)` equals
`Γ.symbolicJacobian r'`. -/
theorem spatialJacobian_hillDrift_calibrated
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) {rbar : E → ℝ} {r' c : E → M → ℝ} {xbar : M → ℝ}
    (hrbar : ∀ j, 0 < rbar j) (hr' : ∀ j m, Γ.IsReactant j m → 0 < r' j m)
    (hc : ∀ j m, 0 < c j m) (hx : xbar ∈ posOrthant M)
    (hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m)
    (η : E) (mStar : M) :
    let b := hillBParamArray Γ rbar r' c xbar
    let a := fun k ↦ hillAParam (rbar k) (b k) (c k) (Γ.reactantCoeff k) xbar
    spatialJacobian (hillDrift Γ a b c η mStar) xbar (b η mStar) = Γ.symbolicJacobian r' := by
  intro b a
  have hb_pos : ∀ k n, 0 < b k n := hillBParamArray_pos Γ hc hx hposb
  have ha_pos : ∀ k, 0 < a k := fun k ↦ hillAParam_pos (hrbar k) (fun n ↦ (hb_pos k n).le) hx
  have hslice : (fun x ↦ hillDrift Γ a b c η mStar x (b η mStar)) =
      Γ.crnDrift (fun j x ↦ hillRate (a j) (b j) (c j) (Γ.reactantCoeff j) x) := by
    ext x m
    simp only [hillDrift_def, hillParamRate_def, updateEntry_self_eq]
  rw [spatialJacobian_def, hslice,
    Γ.toMatrix_fderiv_crnDrift_eq_symbolicJacobian (isOpen_posOrthant M)
      (fun j ↦ hillRate_isChemicalOn Γ (ha_pos j) (fun n ↦ (hb_pos j n).le)) hx]
  ext m n
  simp only [ChemicalNetwork.symbolicJacobian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
  by_cases hr : Γ.IsReactant j n
  · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr]
    exact fderiv_hillRate_calibrated_single Γ hrbar hr' hc hx hposb j hr
  · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]

/-- Equilibrium identity for calibrated `hillDrift` when `rbar` is an equilibrium flux vector. -/
theorem hillDrift_calibrated_eq_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) {rbar : E → ℝ} {r' c : E → M → ℝ} {xbar : M → ℝ}
    (hrbar : Γ.IsPosEquilibriumRate rbar)
    (hc : ∀ j m, 0 < c j m) (hx : xbar ∈ posOrthant M)
    (hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m)
    (η : E) (mStar : M) :
    let b := hillBParamArray Γ rbar r' c xbar
    let a := fun k ↦ hillAParam (rbar k) (b k) (c k) (Γ.reactantCoeff k) xbar
    hillDrift Γ a b c η mStar xbar (b η mStar) = 0 := by
  intro b a
  have hb_pos : ∀ k n, 0 < b k n := hillBParamArray_pos Γ hc hx hposb
  ext m
  rw [hillDrift_def, ChemicalNetwork.crnDrift_apply]
  have hterm : ∀ j : E, hillParamRate Γ a b c η mStar j xbar (b η mStar) = rbar j := fun j ↦ by
    rw [hillParamRate_def, updateEntry_self_eq]
    exact hillRate_calibrated_eval (rbar j) (fun n ↦ (hb_pos j n).le) hx
  have h0 := congrFun hrbar.2 m
  simpa [hterm, Matrix.mulVec, dotProduct] using h0

/-- Exact identification of the second Fréchet derivative of calibrated `hillDrift` with
`Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c xbar)`. -/
theorem fderiv_fderiv_hillDrift_calibrated
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) {rbar : E → ℝ} {r' c : E → M → ℝ} {xbar : M → ℝ}
    (hrbar : ∀ j, 0 < rbar j) (hr' : ∀ j m, Γ.IsReactant j m → 0 < r' j m)
    (hc : ∀ j m, 0 < c j m) (hx : xbar ∈ posOrthant M)
    (hposb : ∀ j m, Γ.IsReactant j m →
      xbar m / (c j m * Γ.reactantCoeff j m) < rbar j / r' j m)
    (η : E) (mStar : M) (v : M → ℝ) :
    let b := hillBParamArray Γ rbar r' c xbar
    let a := fun k ↦ hillAParam (rbar k) (b k) (c k) (Γ.reactantCoeff k) xbar
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ hillDrift Γ a b c η mStar y (b η mStar)) x) xbar v v =
      Γ.symbolicSecondDerivQuadForm (hillSecondDeriv Γ rbar r' c xbar) v := by
  intro b a
  have hb_pos : ∀ k n, 0 < b k n := hillBParamArray_pos Γ hc hx hposb
  have ha_pos : ∀ k, 0 < a k := fun k ↦ hillAParam_pos (hrbar k) (fun n ↦ (hb_pos k n).le) hx
  have hslice : (fun y ↦ hillDrift Γ a b c η mStar y (b η mStar)) =
      Γ.crnDrift (fun j y ↦ hillRate (a j) (b j) (c j) (Γ.reactantCoeff j) y) := by
    ext y m; simp only [hillDrift_def, hillParamRate_def, updateEntry_self_eq]
  rw [hslice, Γ.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm (isOpen_posOrthant M)
    (fun j ↦ hillRate_isChemicalOn Γ (ha_pos j) (fun n ↦ (hb_pos j n).le)) hx v]
  ext m
  simp only [ChemicalNetwork.symbolicSecondDerivQuadForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) <|
    Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  by_cases hreact : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
  · rw [Γ.activeSecondDeriv_of_isReactant _ hreact.1 hreact.2,
      Γ.activeSecondDeriv_of_isReactant _ hreact.1 hreact.2]
    congr 2
    have hval := hillRate_calibrated_eval (rbar j) (fun n ↦ (hb_pos j n).le) hx (c := c j)
      (s := Γ.reactantCoeff j)
    have hd1 := fderiv_hillRate_calibrated_single Γ hrbar hr' hc hx hposb j hreact.1
    have hd2 := fderiv_hillRate_calibrated_single Γ hrbar hr' hc hx hposb j hreact.2
    by_cases heq : n₁ = n₂
    · subst heq
      rw [secondDeriv_hillRate_diag (ha_pos j) (fun n ↦ (hb_pos j n).le) hx hreact.1,
        hd1, hval]
      simp [hillSecondDeriv]
    · rw [secondDeriv_hillRate_offdiag (ha_pos j) (fun n ↦ (hb_pos j n).le) hx heq,
        hd1, hd2, hval]
      simp [hillSecondDeriv, heq]
  · rw [Γ.activeSecondDeriv_of_not _ hreact, Γ.activeSecondDeriv_of_not _ hreact]

/-- Scaling any positive equilibrium rate vector `rbar` by a sufficiently large constant yields a
positive equilibrium rate vector satisfying strict `\eqref{posb1}` for `c ≡ 1`. -/
theorem exists_scaled_posEquilibriumRate_posb1 [Finite M] [Fintype E]
    (Γ : ChemicalNetwork M E) {rbar : E → ℝ} (hrbar : Γ.IsPosEquilibriumRate rbar)
    {r' : E → M → ℝ} (hr' : ∀ j m, Γ.IsReactant j m → 0 < r' j m) (xbar : M → ℝ) :
    ∃ rbar' : E → ℝ, Γ.IsPosEquilibriumRate rbar' ∧
      ∀ j m, Γ.IsReactant j m →
        xbar m / Γ.reactantCoeff j m < rbar' j / r' j m := by
  have := Fintype.ofFinite M
  let term : E → M → ℝ := fun k n ↦ |xbar n / Γ.reactantCoeff k n * r' k n / rbar k|
  let B : ℝ := 1 + ∑ k : E, ∑ n : M, term k n
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ k : E, ∑ n : M, term k n :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨fun j ↦ B * rbar j, ⟨fun j ↦ mul_pos hB_pos (hrbar.1 j), ?_⟩, fun j m hrm ↦ ?_⟩
  · ext m
    have h0 := congrFun hrbar.2 m
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
    calc ∑ j : E, Γ.stoichMatrix m j * (B * rbar j)
      _ = B * ∑ j : E, Γ.stoichMatrix m j * rbar j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [h0, mul_zero]
  · have hle1 : term j m ≤ ∑ n : M, term j n :=
      Finset.single_le_sum (f := fun n ↦ term j n) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
    have hle2 : (∑ n : M, term j n) ≤ ∑ k : E, ∑ n : M, term k n :=
      Finset.single_le_sum (f := fun k ↦ ∑ n : M, term k n)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hlt : xbar m / Γ.reactantCoeff j m * r' j m / rbar j < B :=
      (le_abs_self _).trans_lt (by linarith [hle1.trans hle2])
    have h1 : xbar m / Γ.reactantCoeff j m * r' j m < B * rbar j :=
      (div_lt_iff₀ (hrbar.1 j)).mp hlt
    exact (lt_div_iff₀ (hr' j m hrm)).mpr (by linarith)

end HillCalibration

end Papers.arxiv_2209_14705
