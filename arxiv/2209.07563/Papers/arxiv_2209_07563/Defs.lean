module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v2), https://arxiv.org/abs/2209.07563v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium

/-!
# Core Model Definitions, Equilibria, Reproduction Numbers, and Jacobians

This module formalizes the mathematical objects introduced in Sections 2 and 3 of Pell, Brozak,
Phan, Wu, and Kuang (`arXiv:2209.07563v2`):

1. **Four-dimensional two-strain competition model with cross-immunity delay**: vector fields on
   the canonical state carrier `Fin 4 → ℝ` (`0 ↦ S`, `1 ↦ I₁`, `2 ↦ I₂`, `3 ↦ Rₗ`) in step form
   (`competitionStepField`), constant-delay form (`competitionDelayField`), retarded functional
   form (`competitionRetardedField`), and zero-delay ODE form (`competitionODEField`), together
   with nonnegative/positive orthants, initial-history predicates, and retarded Lyapunov / local
   asymptotic stability predicates.
2. **Reproduction numbers, threshold curves, steady states, and linearized Jacobians**: the basic
   reproduction numbers `basicReprodNum`, coexistence threshold curve `coexistenceThresholdCurve`
   and `strainOneExclusionBound`, the four steady states `diseaseFreeEq` ($E_0$), `strainOneEq`
   ($E_1$), `strainTwoEq` ($E_2$), and `coexistenceEq` ($E_c$), the auxiliary global-stability
   bounds `amgmBoundB`, `strainOneLimsupBoundC`, and `recoveredLimsupBoundD`, the instantaneous
   and delayed Jacobian matrices `competitionInstJacobian` and `competitionDelayJacobian`, and the
   two-dimensional limiting vector field `limitingPlanarField`.
3. **Two-dimensional transient model**: the quasi-steady susceptible level `quasiSteadyS` ($S_M$),
   transient reproduction numbers `transientReprodNum` ($\tilde{R}_1, \tilde{R}_2$), transient
   vector field `transientField` on `ℝ × ℝ` (`(I₂, Rₗ)`), coexistence margin
   `transientCoexistenceMargin`, transient steady states `transientCoexistenceEq` ($U_c$) and
   `transientBoundaryEq` ($U_1$), Jacobian `transientJacobian`, and bifurcation curve
   `transientBifurcationCurve`.

## Main declarations

* State predicates and totals: `Papers.arxiv_2209_07563.nonnegStateSet`,
  `Papers.arxiv_2209_07563.posStateSet`, `Papers.arxiv_2209_07563.IsNonnegHistory`,
  `Papers.arxiv_2209_07563.totalPopulation`.
* Four-dimensional competition vector fields and DDE stability:
  `Papers.arxiv_2209_07563.competitionStepField`,
  `Papers.arxiv_2209_07563.competitionDelayField`,
  `Papers.arxiv_2209_07563.competitionRetardedField`,
  `Papers.arxiv_2209_07563.competitionODEField`,
  `Papers.arxiv_2209_07563.IsEquilibriumPoint`,
  `Papers.arxiv_2209_07563.IsRetardedLyapunovStable`,
  `Papers.arxiv_2209_07563.IsRetardedLocallyAsymptoticallyStable`.
* Reproduction numbers, steady states, and Jacobians of the full model:
  `Papers.arxiv_2209_07563.basicReprodNum`,
  `Papers.arxiv_2209_07563.coexistenceThresholdCurve`,
  `Papers.arxiv_2209_07563.strainOneExclusionBound`,
  `Papers.arxiv_2209_07563.diseaseFreeEq`, `Papers.arxiv_2209_07563.strainOneEq`,
  `Papers.arxiv_2209_07563.strainTwoEq`, `Papers.arxiv_2209_07563.coexistenceI₁`,
  `Papers.arxiv_2209_07563.coexistenceI₂`, `Papers.arxiv_2209_07563.coexistenceEq`,
  `Papers.arxiv_2209_07563.amgmBoundB`, `Papers.arxiv_2209_07563.strainOneLimsupBoundC`,
  `Papers.arxiv_2209_07563.recoveredLimsupBoundD`,
  `Papers.arxiv_2209_07563.competitionInstJacobian`,
  `Papers.arxiv_2209_07563.competitionDelayJacobian`,
  `Papers.arxiv_2209_07563.limitingPlanarField`.
* Transient planar model: `Papers.arxiv_2209_07563.quasiSteadyS`,
  `Papers.arxiv_2209_07563.transientReprodNum`, `Papers.arxiv_2209_07563.transientField`,
  `Papers.arxiv_2209_07563.transientCoexistenceMargin`,
  `Papers.arxiv_2209_07563.transientCoexistenceEq`,
  `Papers.arxiv_2209_07563.transientBoundaryEq`, `Papers.arxiv_2209_07563.transientJacobian`,
  `Papers.arxiv_2209_07563.transientBifurcationCurve`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v2`):
  - Section 2: `\label{eqn: model1}` (L196–204), initial histories (L217–218),
    total population $N$ (L285), basic reproduction numbers $R_i$ (L331–333), steady states
    `\label{eqn: E_0}` (L338), `\label{eqn: E_1}` (L343), `\label{eqn: E_2}` (L348),
    `\label{eqn: E_c}` (L353–354), curve `\label{eqn: R2 curve}` (L370), Jacobians (L380–385,
    L455–460, L560–565), bounds $B, C, D$ (L491), limiting system `\label{eqn: limiting system}`
    (L617–622).
  - Section 3: $S_M$ (L718), transient system `\label{eqn: trans_sys}`
    (L720–726), $\tilde{R}_1, \tilde{R}_2$ (L729), steady states $U_c, U_1$ (L809–816), existence
    margin `\label{eqn: U_c existence}` (L818), transient Jacobians (L828–833, L858–862),
    bifurcation curve `\label{eqn: bif curve trans}` (L985).

## Formalization Notes

In display (6) (`Draft6.tex:354`), the numerator of $I_1^*$ is printed as
$d(R_1 - R_2)$, whereas solving $dS/dt = 0$ and $dR_l/dt = 0$ yields $a(R_1 - R_2)$ (differing
whenever $a \ne d$). `coexistenceI₁` and `coexistenceEq` record the exact steady-state formula; the
discrepancy and a compiling counterexample are proved in `EquilibriaLocalStability.lean` and
documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter Matrix Metric ODE Set Topology

/-! ### 1. State Domains, Initial Histories, and Total Population -/

/-- The closed nonnegative orthant $\{x \in \mathbb{R}^4 : \forall i,\, 0 \le x_i\}$ of the
four-compartment state space $(S, I_1, I_2, R_l)$. -/
def nonnegStateSet : Set (Fin 4 → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegStateSet_def : nonnegStateSet = {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} := by rfl

@[simp, grind =]
theorem mem_nonnegStateSet_iff {x : Fin 4 → ℝ} : x ∈ nonnegStateSet ↔ ∀ i, 0 ≤ x i := by rfl

/-- The open positive orthant $\{x \in \mathbb{R}^4 : \forall i,\, 0 < x_i\}$ corresponding to
strictly positive coexistence states. -/
def posStateSet : Set (Fin 4 → ℝ) := {x | ∀ i, 0 < x i}

theorem posStateSet_def : posStateSet = {x : Fin 4 → ℝ | ∀ i, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posStateSet_iff {x : Fin 4 → ℝ} : x ∈ posStateSet ↔ ∀ i, 0 < x i := by rfl

/-- An initial history $\phi : \mathbb{R} \to \mathbb{R}^4$ on $[-\tau, 0]$ is biologically
admissible if it is continuous and componentwise nonnegative on $[-\tau, 0]$. -/
def IsNonnegHistory (τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ ∀ θ ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ θ i

theorem isNonnegHistory_def (τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    IsNonnegHistory τ φ =
      (ContinuousOn φ (Icc (-τ) 0) ∧ ∀ θ ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ θ i) := by rfl

@[simp, grind =]
theorem isNonnegHistory_iff {τ : ℝ} {φ : ℝ → (Fin 4 → ℝ)} :
    IsNonnegHistory τ φ ↔ ContinuousOn φ (Icc (-τ) 0) ∧ ∀ θ ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ θ i := by
  rfl

/-- The tracked four-compartment population sum $N = S + I_1 + I_2 + R_l$. -/
def totalPopulation (x : Fin 4 → ℝ) : ℝ := x 0 + x 1 + x 2 + x 3

theorem totalPopulation_def (x : Fin 4 → ℝ) :
    totalPopulation x = x 0 + x 1 + x 2 + x 3 := by rfl

@[simp, grind =]
theorem totalPopulation_apply (x : Fin 4 → ℝ) :
    totalPopulation x = x 0 + x 1 + x 2 + x 3 := by rfl

/-! ### 2. Two-Strain Competition Model Vector Fields and Retarded Stability -/

/-- Instantaneous-and-delayed right-hand side $(x, y) \mapsto G(x, y)$ of the four-dimensional
two-strain competition model with cross-immunity delay, where `x` is $(S(t), I_1(t), I_2(t),
R_l(t))$ and `y` is $(S(t-\tau), I_1(t-\tau), I_2(t-\tau), R_l(t-\tau))$. -/
def competitionStepField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a - d * x 0 - β₁ * x 0 * x 1 - β₂ * x 0 * x 2,
    β₁ * x 0 * x 1 - γ₁ * x 1 - d₁ * x 1,
    β₂ * x 0 * x 2 + β₂ * x 3 * x 2 - γ₂ * x 2 - d₂ * x 2,
    γ₁ * y 1 - β₂ * x 3 * x 2 - d * x 3]

theorem competitionStepField_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) :
    competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y =
      ![a - d * x 0 - β₁ * x 0 * x 1 - β₂ * x 0 * x 2,
        β₁ * x 0 * x 1 - γ₁ * x 1 - d₁ * x 1,
        β₂ * x 0 * x 2 + β₂ * x 3 * x 2 - γ₂ * x 2 - d₂ * x 2,
        γ₁ * y 1 - β₂ * x 3 * x 2 - d * x 3] := by rfl

@[simp, grind =]
theorem competitionStepField_zero (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) :
    competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y 0 =
      a - d * x 0 - β₁ * x 0 * x 1 - β₂ * x 0 * x 2 := by rfl

@[simp, grind =]
theorem competitionStepField_one (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) :
    competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y 1 =
      β₁ * x 0 * x 1 - γ₁ * x 1 - d₁ * x 1 := by rfl

@[simp, grind =]
theorem competitionStepField_two (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) :
    competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y 2 =
      β₂ * x 0 * x 2 + β₂ * x 3 * x 2 - γ₂ * x 2 - d₂ * x 2 := by rfl

@[simp, grind =]
theorem competitionStepField_three (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x y : Fin 4 → ℝ) :
    competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y 3 =
      γ₁ * y 1 - β₂ * x 3 * x 2 - d * x 3 := by rfl

/-- Constant-delay vector field `(t, x, y) ↦ competitionStepField ... x y` compatible with
`ODE.IsConstantDelaySolOn` and `ODE.IsGlobalConstantDelaySol`. -/
def competitionDelayField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ x y ↦ competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y

theorem competitionDelayField_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      fun _ x y ↦ competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y := by rfl

@[simp, grind =]
theorem competitionDelayField_apply (a d β₁ β₂ γ₁ γ₂ d₁ d₂ t : ℝ) (x y : Fin 4 → ℝ) :
    competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂ t x y =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y := by rfl

/-- Autonomous retarded functional vector field `φ ↦ competitionStepField ... (φ 0) (φ (-τ))`
compatible with `ODE.IsGlobalRetardedSol`. -/
def competitionRetardedField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ)
    (φ : ℝ → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (φ 0) (φ (-τ))

theorem competitionRetardedField_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ φ =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (φ 0) (φ (-τ)) := by rfl

@[simp, grind =]
theorem competitionRetardedField_apply (a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ φ =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (φ 0) (φ (-τ)) := by rfl

/-- Zero-delay autonomous ODE vector field `x ↦ competitionStepField ... x x` on `Fin 4 → ℝ`,
compatible with `ODE.IsGlobalForwardODESol`, `ODE.IsLyapunovStable`,
`ODE.IsLocallyAsymptoticallyStable`, and `ODE.IsGloballyAsymptoticallyStableIn`. -/
def competitionODEField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x x

theorem competitionODEField_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) :
    competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x x := by rfl

@[simp, grind =]
theorem competitionODEField_apply (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) :
    competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x x := by rfl

/-- A state $x^* \in \mathbb{R}^4$ is a steady state (equilibrium point) of the two-strain
competition model if `competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar xStar = 0`. -/
def IsEquilibriumPoint (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (xStar : Fin 4 → ℝ) : Prop :=
  competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar xStar = 0

theorem isEquilibriumPoint_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (xStar : Fin 4 → ℝ) :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar =
      (competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar xStar = 0) := by rfl

@[simp, grind =]
theorem isEquilibriumPoint_iff {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ} {xStar : Fin 4 → ℝ} :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar ↔
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar xStar = 0 := by rfl

/-- Nonlinear Lyapunov stability of a constant equilibrium $x^*$ for a retarded functional
differential equation $x'(t) = F(x_t)$ with delay $\tau$ in `ODE.historySupNorm τ`. -/
def IsRetardedLyapunovStable (τ : ℝ) (F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ))
    (xStar : Fin 4 → ℝ) : Prop :=
  F (fun _ ↦ xStar) = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
      ContinuousOn φ (Icc (-τ) 0) →
      IsGlobalRetardedSol τ F φ x →
      historySupNorm τ (φ - fun _ ↦ xStar) < δ →
      ∀ t ≥ 0, ‖x t - xStar‖ < ε

theorem isRetardedLyapunovStable_def (τ : ℝ) (F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ))
    (xStar : Fin 4 → ℝ) :
    IsRetardedLyapunovStable τ F xStar =
      (F (fun _ ↦ xStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
          ContinuousOn φ (Icc (-τ) 0) →
          IsGlobalRetardedSol τ F φ x →
          historySupNorm τ (φ - fun _ ↦ xStar) < δ →
          ∀ t ≥ 0, ‖x t - xStar‖ < ε) := by rfl

@[simp, grind =]
theorem isRetardedLyapunovStable_iff {τ : ℝ} {F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ)}
    {xStar : Fin 4 → ℝ} :
    IsRetardedLyapunovStable τ F xStar ↔
      F (fun _ ↦ xStar) = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
          ContinuousOn φ (Icc (-τ) 0) →
          IsGlobalRetardedSol τ F φ x →
          historySupNorm τ (φ - fun _ ↦ xStar) < δ →
          ∀ t ≥ 0, ‖x t - xStar‖ < ε := by rfl

/-- Nonlinear local asymptotic stability of a constant equilibrium $x^*$ for a retarded functional
differential equation $x'(t) = F(x_t)$ with delay $\tau$: Lyapunov stability combined with local
attractivity in `ODE.historySupNorm τ`. -/
def IsRetardedLocallyAsymptoticallyStable (τ : ℝ) (F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ))
    (xStar : Fin 4 → ℝ) : Prop :=
  IsRetardedLyapunovStable τ F xStar ∧
    ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
      ContinuousOn φ (Icc (-τ) 0) →
      IsGlobalRetardedSol τ F φ x →
      historySupNorm τ (φ - fun _ ↦ xStar) < δ →
      Tendsto x atTop (𝓝 xStar)

theorem isRetardedLocallyAsymptoticallyStable_def (τ : ℝ)
    (F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ)) (xStar : Fin 4 → ℝ) :
    IsRetardedLocallyAsymptoticallyStable τ F xStar =
      (IsRetardedLyapunovStable τ F xStar ∧
        ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
          ContinuousOn φ (Icc (-τ) 0) →
          IsGlobalRetardedSol τ F φ x →
          historySupNorm τ (φ - fun _ ↦ xStar) < δ →
          Tendsto x atTop (𝓝 xStar)) := by rfl

@[simp, grind =]
theorem isRetardedLocallyAsymptoticallyStable_iff {τ : ℝ}
    {F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ)} {xStar : Fin 4 → ℝ} :
    IsRetardedLocallyAsymptoticallyStable τ F xStar ↔
      IsRetardedLyapunovStable τ F xStar ∧
        ∃ δ > 0, ∀ φ x : ℝ → (Fin 4 → ℝ),
          ContinuousOn φ (Icc (-τ) 0) →
          IsGlobalRetardedSol τ F φ x →
          historySupNorm τ (φ - fun _ ↦ xStar) < δ →
          Tendsto x atTop (𝓝 xStar) := by rfl

/-! ### 3. Basic Reproduction Numbers, Steady States, Bounds, and Jacobians -/

/-- Basic reproduction number $R_i = \frac{a \beta_i}{d (\mu_i + \gamma_i)}$ of a viral strain. -/
noncomputable def basicReprodNum (a d β γ μ : ℝ) : ℝ := a * β / (d * (μ + γ))

theorem basicReprodNum_def (a d β γ μ : ℝ) :
    basicReprodNum a d β γ μ = a * β / (d * (μ + γ)) := by rfl

@[simp, grind =]
theorem basicReprodNum_apply (a d β γ μ : ℝ) :
    basicReprodNum a d β γ μ = a * β / (d * (μ + γ)) := by rfl

/-- The coexistence threshold curve $f(r_1) = \frac{a \beta_1}{d (\gamma_1 r_1 + d_1)}$ in the
$(R_1, R_2)$ parameter plane. -/
noncomputable def coexistenceThresholdCurve (a d β₁ γ₁ d₁ r₁ : ℝ) : ℝ :=
  a * β₁ / (d * (γ₁ * r₁ + d₁))

theorem coexistenceThresholdCurve_def (a d β₁ γ₁ d₁ r₁ : ℝ) :
    coexistenceThresholdCurve a d β₁ γ₁ d₁ r₁ = a * β₁ / (d * (γ₁ * r₁ + d₁)) := by rfl

@[simp, grind =]
theorem coexistenceThresholdCurve_apply (a d β₁ γ₁ d₁ r₁ : ℝ) :
    coexistenceThresholdCurve a d β₁ γ₁ d₁ r₁ = a * β₁ / (d * (γ₁ * r₁ + d₁)) := by rfl

/-- The strain-1 competitive-exclusion threshold
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} = f(R_1)$ evaluated at $R_1$. -/
noncomputable def strainOneExclusionBound (a d β₁ γ₁ d₁ : ℝ) : ℝ :=
  coexistenceThresholdCurve a d β₁ γ₁ d₁ (basicReprodNum a d β₁ γ₁ d₁)

theorem strainOneExclusionBound_def (a d β₁ γ₁ d₁ : ℝ) :
    strainOneExclusionBound a d β₁ γ₁ d₁ =
      a * β₁ / (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁)) := by rfl

@[simp, grind =]
theorem strainOneExclusionBound_apply (a d β₁ γ₁ d₁ : ℝ) :
    strainOneExclusionBound a d β₁ γ₁ d₁ =
      a * β₁ / (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁)) := by rfl

/-- The disease-free steady state $E_0 = (a / d, 0, 0, 0)$. -/
noncomputable def diseaseFreeEq (a d : ℝ) : Fin 4 → ℝ := ![a / d, 0, 0, 0]

theorem diseaseFreeEq_def (a d : ℝ) : diseaseFreeEq a d = ![a / d, 0, 0, 0] := by rfl

@[simp, grind =] theorem diseaseFreeEq_zero (a d : ℝ) : diseaseFreeEq a d 0 = a / d := by rfl
@[simp, grind =] theorem diseaseFreeEq_one (a d : ℝ) : diseaseFreeEq a d 1 = 0 := by rfl
@[simp, grind =] theorem diseaseFreeEq_two (a d : ℝ) : diseaseFreeEq a d 2 = 0 := by rfl
@[simp, grind =] theorem diseaseFreeEq_three (a d : ℝ) : diseaseFreeEq a d 3 = 0 := by rfl

/-- The strain-1 dominance boundary steady state
$E_1 = \left(\frac{\gamma_1 + d_1}{\beta_1}, \frac{d}{\beta_1}(R_1 - 1), 0,
\frac{\gamma_1}{\beta_1}(R_1 - 1)\right)$. -/
noncomputable def strainOneEq (a d β₁ γ₁ d₁ : ℝ) : Fin 4 → ℝ :=
  ![(γ₁ + d₁) / β₁,
    (d / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1),
    0,
    (γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1)]

theorem strainOneEq_def (a d β₁ γ₁ d₁ : ℝ) :
    strainOneEq a d β₁ γ₁ d₁ =
      ![(γ₁ + d₁) / β₁,
        (d / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1),
        0,
        (γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1)] := by rfl

@[simp, grind =]
theorem strainOneEq_zero (a d β₁ γ₁ d₁ : ℝ) :
    strainOneEq a d β₁ γ₁ d₁ 0 = (γ₁ + d₁) / β₁ := by rfl

@[simp, grind =]
theorem strainOneEq_one (a d β₁ γ₁ d₁ : ℝ) :
    strainOneEq a d β₁ γ₁ d₁ 1 = (d / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by rfl

@[simp, grind =]
theorem strainOneEq_two (a d β₁ γ₁ d₁ : ℝ) : strainOneEq a d β₁ γ₁ d₁ 2 = 0 := by rfl

@[simp, grind =]
theorem strainOneEq_three (a d β₁ γ₁ d₁ : ℝ) :
    strainOneEq a d β₁ γ₁ d₁ 3 = (γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by rfl

/-- The strain-2 dominance boundary steady state
$E_2 = \left(\frac{\gamma_2 + d_2}{\beta_2}, 0, \frac{d}{\beta_2}(R_2 - 1), 0\right)$. -/
noncomputable def strainTwoEq (a d β₂ γ₂ d₂ : ℝ) : Fin 4 → ℝ :=
  ![(γ₂ + d₂) / β₂, 0, (d / β₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1), 0]

theorem strainTwoEq_def (a d β₂ γ₂ d₂ : ℝ) :
    strainTwoEq a d β₂ γ₂ d₂ =
      ![(γ₂ + d₂) / β₂, 0, (d / β₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1), 0] := by rfl

@[simp, grind =]
theorem strainTwoEq_zero (a d β₂ γ₂ d₂ : ℝ) :
    strainTwoEq a d β₂ γ₂ d₂ 0 = (γ₂ + d₂) / β₂ := by rfl

@[simp, grind =]
theorem strainTwoEq_one (a d β₂ γ₂ d₂ : ℝ) : strainTwoEq a d β₂ γ₂ d₂ 1 = 0 := by rfl

@[simp, grind =]
theorem strainTwoEq_two (a d β₂ γ₂ d₂ : ℝ) :
    strainTwoEq a d β₂ γ₂ d₂ 2 = (d / β₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1) := by rfl

@[simp, grind =]
theorem strainTwoEq_three (a d β₂ γ₂ d₂ : ℝ) : strainTwoEq a d β₂ γ₂ d₂ 3 = 0 := by rfl

/-- Exact strain-1 infectious equilibrium coordinate
$I_1^* = \frac{a (R_1 - R_2)}{d_1 \left(\frac{a \beta_1}{d d_1} - R_2\right)}$ of the coexistence
steady state $E_c$. -/
noncomputable def coexistenceI₁ (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) : ℝ :=
  let r₁ := basicReprodNum a d β₁ γ₁ d₁
  let r₂ := basicReprodNum a d β₂ γ₂ d₂
  a * (r₁ - r₂) / (d₁ * (a * β₁ / (d * d₁) - r₂))

theorem coexistenceI₁_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      a * (basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (d₁ * (a * β₁ / (d * d₁) - basicReprodNum a d β₂ γ₂ d₂)) := by rfl

@[simp, grind =]
theorem coexistenceI₁_apply (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      a * (basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (d₁ * (a * β₁ / (d * d₁) - basicReprodNum a d β₂ γ₂ d₂)) := by rfl

/-- Exact strain-2 infectious equilibrium coordinate
$I_2^* = \frac{d (\gamma_1 R_1 + d_1) \left(R_2 - \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}\right)}
{d_1 \beta_2 \left(\frac{a \beta_1}{d_1 d} - R_2\right)}$ of the coexistence steady state $E_c$. -/
noncomputable def coexistenceI₂ (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) : ℝ :=
  let r₁ := basicReprodNum a d β₁ γ₁ d₁
  let r₂ := basicReprodNum a d β₂ γ₂ d₂
  d * (γ₁ * r₁ + d₁) * (r₂ - a * β₁ / (d * (γ₁ * r₁ + d₁))) /
    (d₁ * β₂ * (a * β₁ / (d₁ * d) - r₂))

theorem coexistenceI₂_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) *
          (basicReprodNum a d β₂ γ₂ d₂ -
            a * β₁ / (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁))) /
        (d₁ * β₂ * (a * β₁ / (d₁ * d) - basicReprodNum a d β₂ γ₂ d₂)) := by rfl

@[simp, grind =]
theorem coexistenceI₂_apply (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) *
          (basicReprodNum a d β₂ γ₂ d₂ -
            a * β₁ / (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁))) /
        (d₁ * β₂ * (a * β₁ / (d₁ * d) - basicReprodNum a d β₂ γ₂ d₂)) := by rfl

/-- The interior coexistence steady state
$E_c = \left(\frac{\gamma_1 + d_1}{\beta_1}, I_1^*, I_2^*,
\frac{a}{d} \frac{R_1 - R_2}{R_1 R_2}\right)$. -/
noncomputable def coexistenceEq (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) : Fin 4 → ℝ :=
  let r₁ := basicReprodNum a d β₁ γ₁ d₁
  let r₂ := basicReprodNum a d β₂ γ₂ d₂
  ![(γ₁ + d₁) / β₁,
    coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂,
    coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂,
    (a / d) * ((r₁ - r₂) / (r₁ * r₂))]

theorem coexistenceEq_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      ![(γ₁ + d₁) / β₁,
        coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂,
        coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂,
        (a / d) * ((basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
          (basicReprodNum a d β₁ γ₁ d₁ * basicReprodNum a d β₂ γ₂ d₂))] := by rfl

@[simp, grind =]
theorem coexistenceEq_zero (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0 = (γ₁ + d₁) / β₁ := by rfl

@[simp, grind =]
theorem coexistenceEq_one (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 1 = coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂ := by rfl

@[simp, grind =]
theorem coexistenceEq_two (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 2 = coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂ := by rfl

@[simp, grind =]
theorem coexistenceEq_three (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 3 =
      (a / d) * ((basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (basicReprodNum a d β₁ γ₁ d₁ * basicReprodNum a d β₂ γ₂ d₂)) := by rfl

/-- Arithmetic–geometric mean product bound $B = \left(\frac{a}{2 d}\right)^2$ used in global
stability of $E_1$. -/
noncomputable def amgmBoundB (a d : ℝ) : ℝ := (a / (2 * d)) ^ 2

theorem amgmBoundB_def (a d : ℝ) : amgmBoundB a d = (a / (2 * d)) ^ 2 := by rfl

@[simp, grind =]
theorem amgmBoundB_apply (a d : ℝ) : amgmBoundB a d = (a / (2 * d)) ^ 2 := by rfl

/-- Asymptotic upper bound $C = \frac{\beta_1 B}{\gamma_1 + d_1}$ on $\limsup_{t \to \infty} I_1$
used in global stability of $E_1$. -/
noncomputable def strainOneLimsupBoundC (a d β₁ γ₁ d₁ : ℝ) : ℝ := β₁ * amgmBoundB a d / (γ₁ + d₁)

theorem strainOneLimsupBoundC_def (a d β₁ γ₁ d₁ : ℝ) :
    strainOneLimsupBoundC a d β₁ γ₁ d₁ = β₁ * amgmBoundB a d / (γ₁ + d₁) := by rfl

@[simp, grind =]
theorem strainOneLimsupBoundC_apply (a d β₁ γ₁ d₁ : ℝ) :
    strainOneLimsupBoundC a d β₁ γ₁ d₁ = β₁ * amgmBoundB a d / (γ₁ + d₁) := by rfl

/-- Asymptotic upper bound $D = \frac{\gamma_1 C}{d}$ on $\limsup_{t \to \infty} R_l$ used in
global stability of $E_1$. -/
noncomputable def recoveredLimsupBoundD (a d β₁ γ₁ d₁ : ℝ) : ℝ :=
  γ₁ * strainOneLimsupBoundC a d β₁ γ₁ d₁ / d

theorem recoveredLimsupBoundD_def (a d β₁ γ₁ d₁ : ℝ) :
    recoveredLimsupBoundD a d β₁ γ₁ d₁ = γ₁ * strainOneLimsupBoundC a d β₁ γ₁ d₁ / d := by rfl

@[simp, grind =]
theorem recoveredLimsupBoundD_apply (a d β₁ γ₁ d₁ : ℝ) :
    recoveredLimsupBoundD a d β₁ γ₁ d₁ = γ₁ * strainOneLimsupBoundC a d β₁ γ₁ d₁ / d := by rfl

/-- Instantaneous $4 \times 4$ Jacobian matrix $A(x) = D_x G(x, x)$ of `competitionStepField` at
state $x \in \mathbb{R}^4$, compatible with `ODE.delayCharMatrix` and `ODE.delayCharQuasipoly`. -/
def competitionInstJacobian (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -d - β₁ * x 1 - β₂ * x 2
    | 0, 1 => -β₁ * x 0
    | 0, 2 => -β₂ * x 0
    | 0, 3 => 0
    | 1, 0 => β₁ * x 1
    | 1, 1 => β₁ * x 0 - (γ₁ + d₁)
    | 1, 2 => 0
    | 1, 3 => 0
    | 2, 0 => β₂ * x 2
    | 2, 1 => 0
    | 2, 2 => β₂ * (x 0 + x 3) - (γ₂ + d₂)
    | 2, 3 => β₂ * x 2
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => -β₂ * x 3
    | 3, 3 => -β₂ * x 2 - d

theorem competitionInstJacobian_def (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) :
    competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -d - β₁ * x 1 - β₂ * x 2
        | 0, 1 => -β₁ * x 0
        | 0, 2 => -β₂ * x 0
        | 0, 3 => 0
        | 1, 0 => β₁ * x 1
        | 1, 1 => β₁ * x 0 - (γ₁ + d₁)
        | 1, 2 => 0
        | 1, 3 => 0
        | 2, 0 => β₂ * x 2
        | 2, 1 => 0
        | 2, 2 => β₂ * (x 0 + x 3) - (γ₂ + d₂)
        | 2, 3 => β₂ * x 2
        | 3, 0 => 0
        | 3, 1 => 0
        | 3, 2 => -β₂ * x 3
        | 3, 3 => -β₂ * x 2 - d := by rfl

@[simp, grind =]
theorem competitionInstJacobian_apply (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ)
    (i j : Fin 4) :
    competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x i j =
      match i, j with
      | 0, 0 => -d - β₁ * x 1 - β₂ * x 2
      | 0, 1 => -β₁ * x 0
      | 0, 2 => -β₂ * x 0
      | 0, 3 => 0
      | 1, 0 => β₁ * x 1
      | 1, 1 => β₁ * x 0 - (γ₁ + d₁)
      | 1, 2 => 0
      | 1, 3 => 0
      | 2, 0 => β₂ * x 2
      | 2, 1 => 0
      | 2, 2 => β₂ * (x 0 + x 3) - (γ₂ + d₂)
      | 2, 3 => β₂ * x 2
      | 3, 0 => 0
      | 3, 1 => 0
      | 3, 2 => -β₂ * x 3
      | 3, 3 => -β₂ * x 2 - d := by rfl

/-- Delayed $4 \times 4$ Jacobian matrix $B = D_y G(x, y)$ of `competitionStepField`, carrying only
the $(3, 1)$ entry $\gamma_1$ from $\gamma_1 I_1(t - \tau)$ in the $R_l'$ equation. -/
def competitionDelayJacobian (γ₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 3 ∧ j = 1 then γ₁ else 0

theorem competitionDelayJacobian_def (γ₁ : ℝ) :
    competitionDelayJacobian γ₁ = Matrix.of fun i j ↦ if i = 3 ∧ j = 1 then γ₁ else 0 := by rfl

@[simp, grind =]
theorem competitionDelayJacobian_apply (γ₁ : ℝ) (i j : Fin 4) :
    competitionDelayJacobian γ₁ i j = if i = 3 ∧ j = 1 then γ₁ else 0 := by rfl

/-- Two-dimensional mass-action limiting vector field
$(u, v) \mapsto (a - d u - \beta u v, \beta u v - c v)$ on $\mathbb{R} \times \mathbb{R}$. -/
def limitingPlanarField (a d β c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a - d * p.1 - β * p.1 * p.2, β * p.1 * p.2 - c * p.2)

theorem limitingPlanarField_def (a d β c : ℝ) (p : ℝ × ℝ) :
    limitingPlanarField a d β c p = (a - d * p.1 - β * p.1 * p.2, β * p.1 * p.2 - c * p.2) := by
  rfl

@[simp, grind =]
theorem limitingPlanarField_fst (a d β c : ℝ) (p : ℝ × ℝ) :
    (limitingPlanarField a d β c p).1 = a - d * p.1 - β * p.1 * p.2 := by rfl

@[simp, grind =]
theorem limitingPlanarField_snd (a d β c : ℝ) (p : ℝ × ℝ) :
    (limitingPlanarField a d β c p).2 = β * p.1 * p.2 - c * p.2 := by rfl

/-! ### 4. Two-Dimensional Transient Model Definitions -/

/-- Quasi-steady-state susceptible population $S_M = \frac{\gamma_1 + d_1}{\beta_1}$ when strain 1
is held positive and at equilibrium. -/
noncomputable def quasiSteadyS (β₁ γ₁ d₁ : ℝ) : ℝ := (γ₁ + d₁) / β₁

theorem quasiSteadyS_def (β₁ γ₁ d₁ : ℝ) : quasiSteadyS β₁ γ₁ d₁ = (γ₁ + d₁) / β₁ := by rfl

@[simp, grind =]
theorem quasiSteadyS_apply (β₁ γ₁ d₁ : ℝ) : quasiSteadyS β₁ γ₁ d₁ = (γ₁ + d₁) / β₁ := by rfl

/-- Density-independent transient reproduction number
$\tilde{R}_i = \frac{\beta_i}{\mu_i + \gamma_i}$. -/
noncomputable def transientReprodNum (β γ μ : ℝ) : ℝ := β / (μ + γ)

theorem transientReprodNum_def (β γ μ : ℝ) : transientReprodNum β γ μ = β / (μ + γ) := by rfl

@[simp, grind =]
theorem transientReprodNum_apply (β γ μ : ℝ) : transientReprodNum β γ μ = β / (μ + γ) := by rfl

/-- Autonomous planar vector field of the transient model in coordinates `p = (I₂, Rₗ) : ℝ × ℝ`. -/
noncomputable def transientField (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (β₂ * quasiSteadyS β₁ γ₁ d₁ * p.1 + β₂ * p.2 * p.1 - γ₂ * p.1 - d₂ * p.1,
   γ₁ * i₁₀ - β₂ * p.2 * p.1 - d * p.2)

theorem transientField_def (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) :
    transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ p =
      (β₂ * quasiSteadyS β₁ γ₁ d₁ * p.1 + β₂ * p.2 * p.1 - γ₂ * p.1 - d₂ * p.1,
       γ₁ * i₁₀ - β₂ * p.2 * p.1 - d * p.2) := by rfl

@[simp, grind =]
theorem transientField_fst (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) :
    (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ p).1 =
      β₂ * quasiSteadyS β₁ γ₁ d₁ * p.1 + β₂ * p.2 * p.1 - γ₂ * p.1 - d₂ * p.1 := by rfl

@[simp, grind =]
theorem transientField_snd (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) (p : ℝ × ℝ) :
    (transientField d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ p).2 =
      γ₁ * i₁₀ - β₂ * p.2 * p.1 - d * p.2 := by rfl

/-- Transient coexistence margin
$\beta_1 \gamma_1 I_1(0) - d (d_1 + \gamma_1) \left(\frac{\tilde{R}_1}{\tilde{R}_2} - 1\right)$
governing existence and stability of $U_c$ versus $U_1$. -/
noncomputable def transientCoexistenceMargin (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) : ℝ :=
  β₁ * γ₁ * i₁₀ -
    d * (d₁ + γ₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1)

theorem transientCoexistenceMargin_def (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ =
      β₁ * γ₁ * i₁₀ -
        d * (d₁ + γ₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by rfl

@[simp, grind =]
theorem transientCoexistenceMargin_apply (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    transientCoexistenceMargin d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ =
      β₁ * γ₁ * i₁₀ -
        d * (d₁ + γ₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by rfl

/-- Coexistence steady state $U_c$ of the transient model in `(I₂, Rₗ)` coordinates. -/
noncomputable def transientCoexistenceEq (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) : ℝ × ℝ :=
  let ratio := transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1
  ((β₁ * γ₁ * i₁₀ - d * (d₁ + γ₁) * ratio) / (β₂ * (d₁ + γ₁) * ratio),
   ((d₁ + γ₁) / β₁) * ratio)

theorem transientCoexistenceEq_def (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ =
      let ratio := transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1
      ((β₁ * γ₁ * i₁₀ - d * (d₁ + γ₁) * ratio) / (β₂ * (d₁ + γ₁) * ratio),
       ((d₁ + γ₁) / β₁) * ratio) := by rfl

@[simp, grind =]
theorem transientCoexistenceEq_fst (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀).1 =
      (β₁ * γ₁ * i₁₀ -
          d * (d₁ + γ₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1)) /
        (β₂ * (d₁ + γ₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1)) := by
  rfl

@[simp, grind =]
theorem transientCoexistenceEq_snd (d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀ : ℝ) :
    (transientCoexistenceEq d β₁ β₂ γ₁ γ₂ d₁ d₂ i₁₀).2 =
      ((d₁ + γ₁) / β₁) * (transientReprodNum β₁ γ₁ d₁ / transientReprodNum β₂ γ₂ d₂ - 1) := by rfl

/-- Strain-1-only boundary steady state $U_1 = \left(0, \frac{\gamma_1 I_1(0)}{d}\right)$ of the
transient model. -/
noncomputable def transientBoundaryEq (d γ₁ i₁₀ : ℝ) : ℝ × ℝ := (0, γ₁ * i₁₀ / d)

theorem transientBoundaryEq_def (d γ₁ i₁₀ : ℝ) :
    transientBoundaryEq d γ₁ i₁₀ = (0, γ₁ * i₁₀ / d) := by rfl

@[simp, grind =]
theorem transientBoundaryEq_fst (d γ₁ i₁₀ : ℝ) : (transientBoundaryEq d γ₁ i₁₀).1 = 0 := by rfl

@[simp, grind =]
theorem transientBoundaryEq_snd (d γ₁ i₁₀ : ℝ) :
    (transientBoundaryEq d γ₁ i₁₀).2 = γ₁ * i₁₀ / d := by rfl

/-- Planar $2 \times 2$ Jacobian matrix of `transientField` at `p = (I₂, Rₗ) : ℝ × ℝ`. -/
noncomputable def transientJacobian (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * p.2 - γ₂ - d₂
    | 0, 1 => β₂ * p.1
    | 1, 0 => -β₂ * p.2
    | 1, 1 => -β₂ * p.1 - d

theorem transientJacobian_def (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (p : ℝ × ℝ) :
    transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * p.2 - γ₂ - d₂
        | 0, 1 => β₂ * p.1
        | 1, 0 => -β₂ * p.2
        | 1, 1 => -β₂ * p.1 - d := by rfl

@[simp, grind =]
theorem transientJacobian_apply (d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    transientJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ p i j =
      match i, j with
      | 0, 0 => β₂ * quasiSteadyS β₁ γ₁ d₁ + β₂ * p.2 - γ₂ - d₂
      | 0, 1 => β₂ * p.1
      | 1, 0 => -β₂ * p.2
      | 1, 1 => -β₂ * p.1 - d := by rfl

/-- Transient bifurcation curve
$\tilde{R}_2(\tilde{R}_1) = \frac{\tilde{R}_1}{\frac{\gamma_1 I_1(0)}{d} \tilde{R}_1 + 1}$
separating coexistence ($U_c$ globally stable) from competitive exclusion ($U_1$ globally
stable). -/
noncomputable def transientBifurcationCurve (d γ₁ i₁₀ r₁ : ℝ) : ℝ :=
  r₁ / ((γ₁ * i₁₀ / d) * r₁ + 1)

theorem transientBifurcationCurve_def (d γ₁ i₁₀ r₁ : ℝ) :
    transientBifurcationCurve d γ₁ i₁₀ r₁ = r₁ / ((γ₁ * i₁₀ / d) * r₁ + 1) := by rfl

@[simp, grind =]
theorem transientBifurcationCurve_apply (d γ₁ i₁₀ r₁ : ℝ) :
    transientBifurcationCurve d γ₁ i₁₀ r₁ = r₁ / ((γ₁ * i₁₀ / d) * r₁ + 1) := by rfl

end Papers.arxiv_2209_07563
