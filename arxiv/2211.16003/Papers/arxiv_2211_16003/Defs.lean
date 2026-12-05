module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.NormalizedInfinityLaplacian
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.Viscosity.NormalizedPLaplacian.Jet
public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.MeasureTheory.Function.Lp.BallAverage

/-!
# Definitions for Elliptic and Parabolic Double Phase Viscosity Solutions and Mean Value Formulas

Core differential operators, divergence-form flux operators, weight parameters, viscosity solution
notions, and asymptotic mean value formulas for the elliptic double phase equation, constant- and
variable-coefficient $p$-Laplace equations, variable-exponent $p(x)$-Laplace equation, and
normalized parabolic double phase and $p$-Laplace equations on $\mathbb{R}^N$, formalized under
standard Lean axioms using canonical carriers `EllipticPDE.normalizedInfinityLaplacian`,
`TauCeti.PDE.pLaplaceVec`, `TauCeti.ballAverage`, `TauCeti.PDE.symmMinEigenvalue`, and
`TauCeti.PDE.symmMaxEigenvalue`.

## Main declarations

* `Papers.arxiv_2211_16003.ballMax`, `ballMin`, `shiftDiffBallMean`: closed-ball extrema and
  symmetric shift difference averages on `EuclideanSpace ℝ (Fin N)`.
* `Papers.arxiv_2211_16003.alphaParam`, `betaParam`, `doublePhaseWeight`: weight parameters
  $\alpha_p$, $\beta_p$, and $M_u(x)$ with algebraic identities.
* `Papers.arxiv_2211_16003.ellipticDoublePhaseFlux`, `IsEllipticDoublePhaseFluxViscositySolution`,
  `ellipticDoublePhaseOp`, `IsEllipticDoublePhaseViscositySupersolution`,
  `IsEllipticDoublePhaseViscositySubsolution`, `IsEllipticDoublePhaseViscositySolution`,
  `ellipticAMVPRHS`, `SatisfiesEllipticAMVP`.
* `Papers.arxiv_2211_16003.IsPLaplaceFluxViscositySolution`,
  `variableCoeffPLaplaceFlux`, `IsVariableCoeffPLaplaceFluxViscositySolution`,
  `variableExponentPLaplaceFlux`, `IsVariableExponentPLaplaceFluxViscositySolution`,
  `variableExponentPLaplaceOp`, `IsVariableExponentPLaplaceViscositySolution`,
  `variableExponentAMVPRHS`, `SatisfiesVariableExponentAMVP`.
* `Papers.arxiv_2211_16003.spaceTimeCylinder`, `spaceGrad`, `spaceHessian`, `spaceLaplacian`,
  `spaceNormalizedInfLaplacian`, `timeDeriv`,
  `parabolicDoublePhaseRHS`, `IsParabolicDoublePhaseViscositySupersolution`,
  `IsParabolicDoublePhaseViscositySubsolution`, `IsParabolicDoublePhaseViscositySolution`,
  `IsRepairedParabolicDoublePhaseViscositySupersolution`,
  `IsRepairedParabolicDoublePhaseViscositySubsolution`,
  `IsRepairedParabolicDoublePhaseViscositySolution`,
  `IsReducedParabolicDoublePhaseViscositySolution`, `ParabolicLagCondition`, `parabolicAMVPRHS`,
  `SatisfiesParabolicAMVP`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`):
* `\eqref{1-1}`, `\eqref{2-3}`: `ellipticDoublePhaseFlux`,
  `IsEllipticDoublePhaseFluxViscositySolution`.
* `\eqref{1-4}`–`\eqref{1-5}`: `alphaParam`, `betaParam`, `doublePhaseWeight`, `ellipticAMVPRHS`.
* `\eqref{1-6}`–`\eqref{1-8}`: `spaceTimeCylinder`, `ParabolicLagCondition`, `parabolicAMVPRHS`.
* : `SatisfiesEllipticAMVP`.
* : `ellipticDoublePhaseOp`,
  `IsEllipticDoublePhaseViscositySupersolution`, `IsEllipticDoublePhaseViscositySubsolution`,
  `IsEllipticDoublePhaseViscositySolution`.
* , , `\eqref{3-1}`,  (definitions):
  `IsPLaplaceFluxViscositySolution`, `variableCoeffPLaplaceFlux`,
  `IsVariableCoeffPLaplaceFluxViscositySolution`, `variableExponentPLaplaceFlux`,
  `IsVariableExponentPLaplaceFluxViscositySolution`, `variableExponentPLaplaceOp`,
  `IsVariableExponentPLaplaceViscositySolution`, `variableExponentAMVPRHS`,
  `SatisfiesVariableExponentAMVP`.
* : `IsParabolicDoublePhaseViscositySupersolution`,
  `IsParabolicDoublePhaseViscositySubsolution`, `IsParabolicDoublePhaseViscositySolution`,
  and the equal-exponent $(1 + a(x, t))$-repaired variants
  `IsRepairedParabolicDoublePhaseViscositySupersolution`,
  `IsRepairedParabolicDoublePhaseViscositySubsolution`,
  `IsRepairedParabolicDoublePhaseViscositySolution`.
*  (definition): `IsReducedParabolicDoublePhaseViscositySolution`.

## Formalization notes

The literal parabolic Definition 4.1 in `main.tex`
omits the $(1 + a(x, t))$ factor at $\nabla_x \phi(x, t) = 0$ when $p = q$. Both the literal
definition (`IsParabolicDoublePhaseViscositySolution`) and the repaired equal-exponent definition
(`IsRepairedParabolicDoublePhaseViscositySolution`) are provided below.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Laplacian

/-! ### Section 1: Spatial Operators, Ball Averages, and Weight Parameters -/

section SpatialOperators

variable {N : ℕ}

/-- Supremum of $\phi$ on the closed ball $\overline{B_\varepsilon(x)} \subset \mathbb{R}^N$. -/
def ballMax (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  sSup (φ '' Metric.closedBall x ε)

theorem ballMax_def (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (ε : ℝ) :
    ballMax φ x ε = sSup (φ '' Metric.closedBall x ε) := by
  rw [ballMax]

/-- Infimum of $\phi$ on the closed ball $\overline{B_\varepsilon(x)} \subset \mathbb{R}^N$. -/
def ballMin (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  sInf (φ '' Metric.closedBall x ε)

theorem ballMin_def (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (ε : ℝ) :
    ballMin φ x ε = sInf (φ '' Metric.closedBall x ε) := by
  rw [ballMin]

/-- Symmetric shift difference average
$\dashint_{B_\varepsilon(x)} (\phi(y + \varepsilon v) - \phi(y - \varepsilon v))\,dy$. -/
def shiftDiffBallMean (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (ε : ℝ) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⨍ y in Metric.ball x ε, (φ (y + ε • v) - φ (y - ε • v))

theorem shiftDiffBallMean_def (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    shiftDiffBallMean φ x ε v =
      ⨍ y in Metric.ball x ε, (φ (y + ε • v) - φ (y - ε • v)) := by
  rw [shiftDiffBallMean]

/-- Weight parameter $\alpha_p = \frac{p - 2}{N + p}$ in the asymptotic mean value formula. -/
def alphaParam (N : ℕ) (p : ℝ) : ℝ :=
  (p - 2) / ((N : ℝ) + p)

theorem alphaParam_def (N : ℕ) (p : ℝ) :
    alphaParam N p = (p - 2) / ((N : ℝ) + p) := by
  rw [alphaParam]

/-- Weight parameter $\beta_p = \frac{N + 2}{N + p}$ in the asymptotic mean value formula. -/
def betaParam (N : ℕ) (p : ℝ) : ℝ :=
  ((N : ℝ) + 2) / ((N : ℝ) + p)

theorem betaParam_def (N : ℕ) (p : ℝ) :
    betaParam N p = ((N : ℝ) + 2) / ((N : ℝ) + p) := by
  rw [betaParam]

/-- Double-phase coupling weight $M_u(x) = a(x) \frac{N + q}{N + p} \|\nabla u(x)\|^{q - p}$. -/
def doublePhaseWeight (p q a_val : ℝ) (g : EuclideanSpace ℝ (Fin N)) : ℝ :=
  a_val * (((N : ℝ) + q) / ((N : ℝ) + p)) * ‖g‖ ^ (q - p)

theorem doublePhaseWeight_def (p q a_val : ℝ) (g : EuclideanSpace ℝ (Fin N)) :
    doublePhaseWeight p q a_val g =
      a_val * (((N : ℝ) + q) / ((N : ℝ) + p)) * ‖g‖ ^ (q - p) := by
  rw [doublePhaseWeight]

lemma alphaParam_add_betaParam {p : ℝ} (hp : (N : ℝ) + p ≠ 0) :
    alphaParam N p + betaParam N p = 1 := by
  rw [alphaParam_def, betaParam_def]
  field_simp [hp]
  ring

lemma alphaParam_div_betaParam {p : ℝ} (hN : (N : ℝ) + 2 ≠ 0) (hp : (N : ℝ) + p ≠ 0) :
    alphaParam N p / betaParam N p = (p - 2) / ((N : ℝ) + 2) := by
  rw [alphaParam_def, betaParam_def]
  field_simp [hN, hp]

lemma mul_alphaParam {p : ℝ} (hp : (N : ℝ) + p ≠ 0) :
    ((N : ℝ) + p) * alphaParam N p = p - 2 := by
  rw [alphaParam_def]
  field_simp [hp]

lemma mul_betaParam_div {p : ℝ} (hN : (N : ℝ) + 2 ≠ 0) (hp : (N : ℝ) + p ≠ 0) :
    ((N : ℝ) + p) * (betaParam N p / ((N : ℝ) + 2)) = 1 := by
  rw [betaParam_def]
  field_simp [hN, hp]

lemma doublePhaseWeight_nonneg {p q a_val : ℝ} (hp : 1 < p) (hq : p ≤ q) (ha : 0 ≤ a_val)
    (g : EuclideanSpace ℝ (Fin N)) :
    0 ≤ doublePhaseWeight p q a_val g := by
  rw [doublePhaseWeight_def]
  have hNp : (0 : ℝ) < (N : ℝ) + p := by positivity
  have hNq : (0 : ℝ) < (N : ℝ) + q := by linarith
  have hrpow : 0 ≤ ‖g‖ ^ (q - p) := Real.rpow_nonneg (norm_nonneg g) (q - p)
  positivity

lemma one_add_doublePhaseWeight_pos {p q a_val : ℝ} (hp : 1 < p) (hq : p ≤ q) (ha : 0 ≤ a_val)
    (g : EuclideanSpace ℝ (Fin N)) :
    0 < 1 + doublePhaseWeight p q a_val g := by
  linarith [doublePhaseWeight_nonneg hp hq ha g]

end SpatialOperators

/-! ### Section 2: Elliptic Double Phase and $p(x)$-Laplace Definitions -/

section EllipticDefinitions

variable {N : ℕ}

/-- Expanded elliptic double phase operator
$-((p - 2)\Delta_\infty \phi(x) + \Delta \phi(x))
- a(x)\|\nabla \phi(x)\|^{q - p}((q - 2)\Delta_\infty \phi(x) + \Delta \phi(x))
- \|\nabla \phi(x)\|^{q - p} \langle \nabla a(x), \nabla \phi(x) \rangle$. -/
def ellipticDoublePhaseOp (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
    a_val * ‖∇ φ x‖ ^ (q - p) * ((q - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
    ‖∇ φ x‖ ^ (q - p) * ⟪da, ∇ φ x⟫_ℝ

theorem ellipticDoublePhaseOp_def (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ellipticDoublePhaseOp p q a_val da φ x =
      -((p - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
        a_val * ‖∇ φ x‖ ^ (q - p) *
          ((q - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
        ‖∇ φ x‖ ^ (q - p) * ⟪da, ∇ φ x⟫_ℝ := by
  rw [ellipticDoublePhaseOp]

/-- Viscosity supersolution to $-\mathrm{div}(|\nabla u|^{p-2}\nabla u +
a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$. -/
def IsEllipticDoublePhaseViscositySupersolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ ellipticDoublePhaseOp p q (a x) (∇ a x) φ x

theorem isEllipticDoublePhaseViscositySupersolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEllipticDoublePhaseViscositySupersolution Ω p q a u =
      (LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ ellipticDoublePhaseOp p q (a x) (∇ a x) φ x) := by
  rw [IsEllipticDoublePhaseViscositySupersolution]

/-- Viscosity subsolution to $-\mathrm{div}(|\nabla u|^{p-2}\nabla u +
a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$. -/
def IsEllipticDoublePhaseViscositySubsolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      ellipticDoublePhaseOp p q (a x) (∇ a x) φ x ≤ 0

theorem isEllipticDoublePhaseViscositySubsolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEllipticDoublePhaseViscositySubsolution Ω p q a u =
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          ellipticDoublePhaseOp p q (a x) (∇ a x) φ x ≤ 0) := by
  rw [IsEllipticDoublePhaseViscositySubsolution]

/-- Viscosity solution to $-\mathrm{div}(|\nabla u|^{p-2}\nabla u +
a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$. -/
def IsEllipticDoublePhaseViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsEllipticDoublePhaseViscositySupersolution Ω p q a u ∧
    IsEllipticDoublePhaseViscositySubsolution Ω p q a u

theorem isEllipticDoublePhaseViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEllipticDoublePhaseViscositySolution Ω p q a u =
      (IsEllipticDoublePhaseViscositySupersolution Ω p q a u ∧
        IsEllipticDoublePhaseViscositySubsolution Ω p q a u) := by
  rw [IsEllipticDoublePhaseViscositySolution]

/-- Right-hand side of the elliptic double-phase asymptotic mean value expansion at scale
$\varepsilon$ for a test function $\phi$ at $x$. -/
def ellipticAMVPRHS (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  -φ x +
    ((alphaParam N p + doublePhaseWeight p q a_val (∇ φ x) * alphaParam N q) /
      (2 * (1 + doublePhaseWeight p q a_val (∇ φ x)))) *
      (ballMax φ x ε + ballMin φ x ε) +
    ((betaParam N p + doublePhaseWeight p q a_val (∇ φ x) * betaParam N q) /
      (1 + doublePhaseWeight p q a_val (∇ φ x))) *
      TauCeti.ballAverage volume ε φ x +
    (ε * ‖∇ φ x‖ ^ (q - p) /
      (4 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (∇ φ x)))) *
      shiftDiffBallMean φ x ε da

theorem ellipticAMVPRHS_def (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    ellipticAMVPRHS p q a_val da φ x ε =
      -φ x +
        ((alphaParam N p + doublePhaseWeight p q a_val (∇ φ x) * alphaParam N q) /
          (2 * (1 + doublePhaseWeight p q a_val (∇ φ x)))) *
          (ballMax φ x ε + ballMin φ x ε) +
        ((betaParam N p + doublePhaseWeight p q a_val (∇ φ x) * betaParam N q) /
          (1 + doublePhaseWeight p q a_val (∇ φ x))) *
          TauCeti.ballAverage volume ε φ x +
        (ε * ‖∇ φ x‖ ^ (q - p) /
          (4 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (∇ φ x)))) *
          shiftDiffBallMean φ x ε da := by
  rw [ellipticAMVPRHS]

/-- Viscosity sense satisfaction of the elliptic double-phase asymptotic mean value formula in
$\Omega$. -/
def SatisfiesEllipticAMVP (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω →
    TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
    ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        ellipticAMVPRHS p q (a x) (∇ a x) φ x ε + g ε ≤ 0) ∧
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω →
    TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
    ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ ellipticAMVPRHS p q (a x) (∇ a x) φ x ε + g ε)

theorem satisfiesEllipticAMVP_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    SatisfiesEllipticAMVP Ω p q a u =
      ((∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω →
        TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
        ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            ellipticAMVPRHS p q (a x) (∇ a x) φ x ε + g ε ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
        ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            0 ≤ ellipticAMVPRHS p q (a x) (∇ a x) φ x ε + g ε)) := by
  rw [SatisfiesEllipticAMVP]

/-- Expanded $p(x)$-Laplace operator
$-((p(x) - 2)\Delta_\infty \phi(x) + \Delta \phi(x))
- \ln \|\nabla \phi(x)\| \langle \nabla p(x), \nabla \phi(x) \rangle$. -/
def variableExponentPLaplaceOp (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -((p x - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
    Real.log ‖∇ φ x‖ * ⟪∇ p x, ∇ φ x⟫_ℝ

theorem variableExponentPLaplaceOp_def (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    variableExponentPLaplaceOp p φ x =
      -((p x - 2) * EllipticPDE.normalizedInfinityLaplacian φ x + Δ φ x) -
        Real.log ‖∇ φ x‖ * ⟪∇ p x, ∇ φ x⟫_ℝ := by
  rw [variableExponentPLaplaceOp]

/-- Viscosity solution to $-\mathrm{div}(|\nabla u|^{p(x)-2}\nabla u) = 0$ in $\Omega$. -/
def IsVariableExponentPLaplaceViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ variableExponentPLaplaceOp p φ x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      variableExponentPLaplaceOp p φ x ≤ 0)

theorem isVariableExponentPLaplaceViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableExponentPLaplaceViscositySolution Ω p u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ variableExponentPLaplaceOp p φ x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          variableExponentPLaplaceOp p φ x ≤ 0)) := by
  rw [IsVariableExponentPLaplaceViscositySolution]

/-- Right-hand side of the $p(x)$-Laplace asymptotic mean value formula at scale
$\varepsilon$. -/
def variableExponentAMVPRHS (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : ℝ :=
  -φ x +
    (alphaParam N (p x) / 2) * (ballMax φ x ε + ballMin φ x ε) +
    betaParam N (p x) * TauCeti.ballAverage volume ε φ x +
    (ε * Real.log ‖∇ φ x‖ / (4 * ((N : ℝ) + p x))) *
      shiftDiffBallMean φ x ε (∇ p x)

theorem variableExponentAMVPRHS_def (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    variableExponentAMVPRHS p φ x ε =
      -φ x +
        (alphaParam N (p x) / 2) * (ballMax φ x ε + ballMin φ x ε) +
        betaParam N (p x) * TauCeti.ballAverage volume ε φ x +
        (ε * Real.log ‖∇ φ x‖ / (4 * ((N : ℝ) + p x))) *
          shiftDiffBallMean φ x ε (∇ p x) := by
  rw [variableExponentAMVPRHS]

/-- Viscosity sense satisfaction of the $p(x)$-Laplace asymptotic mean value formula in
$\Omega$. -/
def SatisfiesVariableExponentAMVP (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω →
    TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
    ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        variableExponentAMVPRHS p φ x ε + g ε ≤ 0) ∧
  (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 2 φ Ω →
    TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
    ∇ φ x ≠ 0 →
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ variableExponentAMVPRHS p φ x ε + g ε)

theorem satisfiesVariableExponentAMVP_def (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    SatisfiesVariableExponentAMVP Ω p u =
      ((∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω →
        TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
        ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            variableExponentAMVPRHS p φ x ε + g ε ≤ 0) ∧
      (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 2 φ Ω →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
        ∇ φ x ≠ 0 →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            0 ≤ variableExponentAMVPRHS p φ x ε + g ε)) := by
  rw [SatisfiesVariableExponentAMVP]

/-- Double-phase elliptic flux vector field
$|\nabla \phi(y)|^{p-2}\nabla \phi(y) + a(y)|\nabla \phi(y)|^{q-2}\nabla \phi(y)$ on
$\mathbb{R}^N$. -/
def ellipticDoublePhaseFlux (p q : ℝ) (a φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  TauCeti.PDE.pLaplaceVec p (∇ φ y) + a y • TauCeti.PDE.pLaplaceVec q (∇ φ y)

theorem ellipticDoublePhaseFlux_def (p q : ℝ) (a φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ellipticDoublePhaseFlux p q a φ y =
      TauCeti.PDE.pLaplaceVec p (∇ φ y) + a y • TauCeti.PDE.pLaplaceVec q (∇ φ y) := by
  rw [ellipticDoublePhaseFlux]

/-- Divergence-form viscosity solution to
$-\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x)|\nabla u|^{q-2}\nabla u) = 0$ in $\Omega$, defined
directly via the pointwise divergence of the test-function flux. -/
def IsEllipticDoublePhaseFluxViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) (a u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x ≤ 0)

theorem isEllipticDoublePhaseFluxViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p q : ℝ)
    (a u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEllipticDoublePhaseFluxViscositySolution Ω p q a u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          -TauCeti.PDE.pointwiseDiv (ellipticDoublePhaseFlux p q a φ) x ≤ 0)) := by
  rw [IsEllipticDoublePhaseFluxViscositySolution]

/-- Divergence-form viscosity solution to $-\mathrm{div}(|\nabla u|^{p-2}\nabla u) = 0$ in
$\Omega$. -/
def IsPLaplaceFluxViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x ≤ 0)

theorem isPLaplaceFluxViscositySolution_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsPLaplaceFluxViscositySolution Ω p u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          -TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x ≤ 0)) := by
  rw [IsPLaplaceFluxViscositySolution]

/-- Variable-coefficient $p$-Laplace flux vector field
$\tilde{a}(y)|\nabla \phi(y)|^{p-2}\nabla \phi(y)$ on $\mathbb{R}^N$. -/
def variableCoeffPLaplaceFlux (p : ℝ) (aTilde φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  aTilde y • TauCeti.PDE.pLaplaceVec p (∇ φ y)

theorem variableCoeffPLaplaceFlux_def (p : ℝ) (aTilde φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    variableCoeffPLaplaceFlux p aTilde φ y =
      aTilde y • TauCeti.PDE.pLaplaceVec p (∇ φ y) := by
  rw [variableCoeffPLaplaceFlux]

/-- Divergence-form viscosity solution to
$-\mathrm{div}(\tilde{a}(x)|\nabla u|^{p-2}\nabla u) = 0$ in $\Omega$. -/
def IsVariableCoeffPLaplaceFluxViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : ℝ) (aTilde u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x ≤ 0)

theorem isVariableCoeffPLaplaceFluxViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (aTilde u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableCoeffPLaplaceFluxViscositySolution Ω p aTilde u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          -TauCeti.PDE.pointwiseDiv (variableCoeffPLaplaceFlux p aTilde φ) x ≤ 0)) := by
  rw [IsVariableCoeffPLaplaceFluxViscositySolution]

/-- Variable-exponent $p(x)$-Laplace flux vector field $|\nabla \phi(y)|^{p(y)-2}\nabla \phi(y)$ on
$\mathbb{R}^N$. -/
def variableExponentPLaplaceFlux (p φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  TauCeti.PDE.pLaplaceVec (p y) (∇ φ y)

theorem variableExponentPLaplaceFlux_def (p φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    variableExponentPLaplaceFlux p φ y = TauCeti.PDE.pLaplaceVec (p y) (∇ φ y) := by
  rw [variableExponentPLaplaceFlux]

/-- Divergence-form viscosity solution to $-\mathrm{div}(|\nabla u|^{p(x)-2}\nabla u) = 0$ in
$\Omega$. -/
def IsVariableExponentPLaplaceFluxViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
      ∇ φ x ≠ 0 →
      0 ≤ -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x) ∧
  (UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ Ω →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
      ∇ φ x ≠ 0 →
      -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x ≤ 0)

theorem isVariableExponentPLaplaceFluxViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (p u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsVariableExponentPLaplaceFluxViscositySolution Ω p u =
      ((LowerSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          ∇ φ x ≠ 0 →
          0 ≤ -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x) ∧
      (UpperSemicontinuousOn u Ω ∧
        ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ Ω →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          ∇ φ x ≠ 0 →
          -TauCeti.PDE.pointwiseDiv (variableExponentPLaplaceFlux p φ) x ≤ 0)) := by
  rw [IsVariableExponentPLaplaceFluxViscositySolution]

end EllipticDefinitions

/-! ### Section 3: Parabolic Double Phase Definitions -/

section ParabolicDefinitions

variable {N : ℕ}

/-- Space-time cylinder $\Omega_T = \Omega \times (0, T)$. -/
def spaceTimeCylinder (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
  Ω ×ˢ Set.Ioo 0 T

theorem spaceTimeCylinder_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    spaceTimeCylinder Ω T = Ω ×ˢ Set.Ioo 0 T := by
  rw [spaceTimeCylinder]

/-- Spatial slice $y \mapsto \phi(y, t)$. -/
def spaceSlice (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  φ (y, t)

theorem spaceSlice_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    spaceSlice φ t y = φ (y, t) := by
  rw [spaceSlice]

/-- Time slice $s \mapsto \phi(x, s)$. -/
def timeSlice (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (s : ℝ) : ℝ :=
  φ (x, s)

theorem timeSlice_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (s : ℝ) :
    timeSlice φ x s = φ (x, s) := by
  rw [timeSlice]

/-- Spatial gradient $\nabla_x \phi(x, t)$. -/
def spaceGrad (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∇ (spaceSlice φ t) x

theorem spaceGrad_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) :
    spaceGrad φ x t = ∇ (spaceSlice φ t) x := by
  rw [spaceGrad]

/-- Spatial Hessian operator $D^2_x \phi(x, t)$. -/
def spaceHessian (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  TauCeti.hessianOperator (spaceSlice φ t) x

theorem spaceHessian_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceHessian φ x t = TauCeti.hessianOperator (spaceSlice φ t) x := by
  rw [spaceHessian]

/-- Spatial Laplacian $\Delta_x \phi(x, t)$. -/
def spaceLaplacian (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : ℝ :=
  Δ (spaceSlice φ t) x

theorem spaceLaplacian_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceLaplacian φ x t = Δ (spaceSlice φ t) x := by
  rw [spaceLaplacian]

/-- Normalized spatial $\infty$-Laplacian $\Delta_{\infty, x} \phi(x, t)$. -/
def spaceNormalizedInfLaplacian (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  EllipticPDE.normalizedInfinityLaplacian (spaceSlice φ t) x

theorem spaceNormalizedInfLaplacian_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spaceNormalizedInfLaplacian φ x t =
      EllipticPDE.normalizedInfinityLaplacian (spaceSlice φ t) x := by
  rw [spaceNormalizedInfLaplacian]

/-- Partial time derivative $\phi_t(x, t)$. -/
def timeDeriv (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : ℝ :=
  deriv (timeSlice φ x) t

theorem timeDeriv_def (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) :
    timeDeriv φ x t = deriv (timeSlice φ x) t := by
  rw [timeDeriv]

/-- Spatial elliptic operator on the right-hand side of the normalized parabolic double phase
equation when $\nabla_x \phi(x, t) \neq 0$. -/
def parabolicDoublePhaseRHS (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (p - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t +
    a_val * ‖spaceGrad φ x t‖ ^ (q - p) *
      ((q - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t) +
    ‖spaceGrad φ x t‖ ^ (q - p) * ⟪da, spaceGrad φ x t⟫_ℝ

theorem parabolicDoublePhaseRHS_def (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    parabolicDoublePhaseRHS p q a_val da φ x t =
      (p - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t +
        a_val * ‖spaceGrad φ x t‖ ^ (q - p) *
          ((q - 2) * spaceNormalizedInfLaplacian φ x t + spaceLaplacian φ x t) +
        ‖spaceGrad φ x t‖ ^ (q - p) * ⟪da, spaceGrad φ x t⟫_ℝ := by
  rw [parabolicDoublePhaseRHS]

/-- Viscosity supersolution to the normalized parabolic double phase equation in $\Omega_T$. -/
def IsParabolicDoublePhaseViscositySupersolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t
        else
          TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t ≤
            timeDeriv φ x t

theorem isParabolicDoublePhaseViscositySupersolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySupersolution Ω T p q a u =
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t
            else
              TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) +
                  spaceLaplacian φ x t ≤
                timeDeriv φ x t) := by
  rw [IsParabolicDoublePhaseViscositySupersolution]

/-- Viscosity subsolution to the normalized parabolic double phase equation in $\Omega_T$. -/
def IsParabolicDoublePhaseViscositySubsolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t
        else
          timeDeriv φ x t ≤
            TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) + spaceLaplacian φ x t

theorem isParabolicDoublePhaseViscositySubsolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySubsolution Ω T p q a u =
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t
            else
              timeDeriv φ x t ≤
                TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) +
                  spaceLaplacian φ x t) := by
  rw [IsParabolicDoublePhaseViscositySubsolution]

/-- Viscosity solution to the normalized parabolic double phase equation in $\Omega_T$. -/
def IsParabolicDoublePhaseViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsParabolicDoublePhaseViscositySupersolution Ω T p q a u ∧
    IsParabolicDoublePhaseViscositySubsolution Ω T p q a u

theorem isParabolicDoublePhaseViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySolution Ω T p q a u =
      (IsParabolicDoublePhaseViscositySupersolution Ω T p q a u ∧
        IsParabolicDoublePhaseViscositySubsolution Ω T p q a u) := by
  rw [IsParabolicDoublePhaseViscositySolution]

/-- Repaired viscosity supersolution to the normalized parabolic double phase equation in
$\Omega_T$, restoring the $(1 + a(x, t))$ multiplier in the $\nabla_x \phi(x, t) = 0$ branch when
$p = q$. -/
def IsRepairedParabolicDoublePhaseViscositySupersolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t
        else
          (if p = q then 1 + a (x, t) else 1) *
              (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) +
                spaceLaplacian φ x t) ≤
            timeDeriv φ x t

theorem isRepairedParabolicDoublePhaseViscositySupersolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u =
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t
            else
              (if p = q then 1 + a (x, t) else 1) *
                  (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) +
                    spaceLaplacian φ x t) ≤
                timeDeriv φ x t) := by
  rw [IsRepairedParabolicDoublePhaseViscositySupersolution]

/-- Repaired viscosity subsolution to the normalized parabolic double phase equation in $\Omega_T$,
restoring the $(1 + a(x, t))$ multiplier in the $\nabla_x \phi(x, t) = 0$ branch when $p = q$. -/
def IsRepairedParabolicDoublePhaseViscositySubsolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
        if spaceGrad φ x t ≠ 0 then
          timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t
        else
          timeDeriv φ x t ≤
            (if p = q then 1 + a (x, t) else 1) *
              (TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) +
                spaceLaplacian φ x t)

theorem isRepairedParabolicDoublePhaseViscositySubsolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsRepairedParabolicDoublePhaseViscositySubsolution Ω T p q a u =
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
            if spaceGrad φ x t ≠ 0 then
              timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t
            else
              timeDeriv φ x t ≤
                (if p = q then 1 + a (x, t) else 1) *
                  (TauCeti.PDE.symmMaxEigenvalue ((p - 2) • spaceHessian φ x t) +
                    spaceLaplacian φ x t)) := by
  rw [IsRepairedParabolicDoublePhaseViscositySubsolution]

/-- Repaired viscosity solution to the normalized parabolic double phase equation in $\Omega_T$,
valid across the full parameter range $1 < p \le q < \infty$ and $a(x, t) \ge 0$. -/
def IsRepairedParabolicDoublePhaseViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u ∧
    IsRepairedParabolicDoublePhaseViscositySubsolution Ω T p q a u

theorem isRepairedParabolicDoublePhaseViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsRepairedParabolicDoublePhaseViscositySolution Ω T p q a u =
      (IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u ∧
        IsRepairedParabolicDoublePhaseViscositySubsolution Ω T p q a u) := by
  rw [IsRepairedParabolicDoublePhaseViscositySolution]

/-- Reduced test-function characterization of viscosity solutions where test functions with
$\nabla_x \phi(x, t) = 0$ are restricted to those also satisfying $D^2_x \phi(x, t) = 0$. -/
def IsReducedParabolicDoublePhaseViscositySolution (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T p q : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
        (spaceGrad φ x t ≠ 0 →
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t) ∧
        (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → 0 ≤ timeDeriv φ x t)) ∧
    (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
        (spaceGrad φ x t ≠ 0 →
          timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t) ∧
        (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → timeDeriv φ x t ≤ 0))

theorem isReducedParabolicDoublePhaseViscositySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsReducedParabolicDoublePhaseViscositySolution Ω T p q a u =
      (ContinuousOn u (spaceTimeCylinder Ω T) ∧
        (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
            (spaceGrad φ x t ≠ 0 →
              parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t) ∧
            (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → 0 ≤ timeDeriv φ x t)) ∧
        (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
          ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
            ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
            TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
            (spaceGrad φ x t ≠ 0 →
              timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t) ∧
            (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → timeDeriv φ x t ≤ 0))) := by
  rw [IsReducedParabolicDoublePhaseViscositySolution]

/-- Viscosity time-lag condition
$\frac{N + p}{A} + \frac{a(x, t)(N + q)\|\nabla \phi(x, t)\|^{q - p}}{B} = 1$ with $A, B > 0$. -/
def ParabolicLagCondition (p q a_val : ℝ) (g : EuclideanSpace ℝ (Fin N)) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧
    ((N : ℝ) + p) / A + a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p) / B = 1

theorem parabolicLagCondition_def (p q a_val : ℝ) (g : EuclideanSpace ℝ (Fin N)) (A B : ℝ) :
    ParabolicLagCondition p q a_val g A B =
      (0 < A ∧ 0 < B ∧
        ((N : ℝ) + p) / A + a_val * ((N : ℝ) + q) * ‖g‖ ^ (q - p) / B = 1) := by
  rw [ParabolicLagCondition]

/-- Right-hand side of the parabolic double-phase asymptotic mean value expansion at scale
$\varepsilon$ with time lags $\varepsilon^2 / A$ and $\varepsilon^2 / B$. -/
def parabolicAMVPRHS (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t A B ε : ℝ) :
    ℝ :=
  -φ (x, t) +
    (1 / (1 + doublePhaseWeight p q a_val (spaceGrad φ x t))) *
      ((alphaParam N p / 2) *
          (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
        betaParam N p *
          ⨍ s in Set.Icc (t - ε ^ 2 / A) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x) +
    (doublePhaseWeight p q a_val (spaceGrad φ x t) /
      (1 + doublePhaseWeight p q a_val (spaceGrad φ x t))) *
      ((alphaParam N q / 2) *
          (⨍ s in Set.Icc (t - ε ^ 2 / B) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
        betaParam N q *
          ⨍ s in Set.Icc (t - ε ^ 2 / B) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x) +
    (ε * ‖spaceGrad φ x t‖ ^ (q - p) /
      (4 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (spaceGrad φ x t)))) *
      shiftDiffBallMean (spaceSlice φ t) x ε da

theorem parabolicAMVPRHS_def (p q a_val : ℝ) (da : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t A B ε : ℝ) :
    parabolicAMVPRHS p q a_val da φ x t A B ε =
      -φ (x, t) +
        (1 / (1 + doublePhaseWeight p q a_val (spaceGrad φ x t))) *
          ((alphaParam N p / 2) *
              (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
                (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
            betaParam N p *
              ⨍ s in Set.Icc (t - ε ^ 2 / A) t,
                TauCeti.ballAverage volume ε (spaceSlice φ s) x) +
        (doublePhaseWeight p q a_val (spaceGrad φ x t) /
          (1 + doublePhaseWeight p q a_val (spaceGrad φ x t))) *
          ((alphaParam N q / 2) *
              (⨍ s in Set.Icc (t - ε ^ 2 / B) t,
                (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) +
            betaParam N q *
              ⨍ s in Set.Icc (t - ε ^ 2 / B) t,
                TauCeti.ballAverage volume ε (spaceSlice φ s) x) +
        (ε * ‖spaceGrad φ x t‖ ^ (q - p) /
          (4 * ((N : ℝ) + p) * (1 + doublePhaseWeight p q a_val (spaceGrad φ x t)))) *
          shiftDiffBallMean (spaceSlice φ t) x ε da := by
  rw [parabolicAMVPRHS]

/-- Viscosity sense satisfaction of the parabolic double-phase asymptotic mean value formula in
$\Omega_T$. -/
def SatisfiesParabolicAMVP (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
      (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
      ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε ≤ 0) ∧
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
      (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
      ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            0 ≤ parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε)

theorem satisfiesParabolicAMVP_def (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    SatisfiesParabolicAMVP Ω T p q a u =
      ((∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
          (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
          ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
            ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
              ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
                parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε ≤ 0) ∧
      (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
          (spaceGrad φ x t ≠ 0 ∨ (spaceGrad φ x t = 0 ∧ spaceHessian φ x t = 0)) →
          ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
            ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
              ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
                0 ≤ parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε)) := by
  rw [SatisfiesParabolicAMVP]

end ParabolicDefinitions

end Papers.arxiv_2211_16003
