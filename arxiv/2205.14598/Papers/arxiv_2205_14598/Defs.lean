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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Control.DifferentialFlatness

/-!
# Shared Carriers and Definitions for Dynamic Ramping of Flat Nonlinear MIMO Processes

Core mathematical objects, scheduling constraint predicates, conservative ramping relations, and
flatness and operating-strategy pullback operators for Baader, Althaus, Bardow, and Dahmen,
*Demand Response for Flat Nonlinear MIMO Processes using Dynamic Ramping Constraints*
(`arXiv:2205.14598v1`), proved under standard Lean axioms.

## Main declarations

- **Simultaneous scheduling problem `(P)` (`ms.tex` Section 2, `(Pa)`–`(Ph)`, `(DRCa)`–`(DRCd)`)**:
  `Papers.«arxiv-2205.14598».EnergyConverter`, `Papers.«arxiv-2205.14598».SchedulingProblem`,
  `Papers.«arxiv-2205.14598».SchedulingTrajectory`, `Papers.«arxiv-2205.14598».IsStaticRamping`,
  `Papers.«arxiv-2205.14598».IsDynamicRamping`, `Papers.«arxiv-2205.14598».IsProcessDemand`,
  `Papers.«arxiv-2205.14598».IsProductStorage`, `Papers.«arxiv-2205.14598».IsEnergyCost`,
  `Papers.«arxiv-2205.14598».IsUnitOperating`, `Papers.«arxiv-2205.14598».IsEnergyBalanced`,
  `Papers.«arxiv-2205.14598».IsTrajectoryBounded`, `Papers.«arxiv-2205.14598».IsSchedulingFeasible`,
  `Papers.«arxiv-2205.14598».IsConservativeBound`, `Papers.«arxiv-2205.14598».IsBoundFeasible`,
  `Papers.«arxiv-2205.14598».rampingCoverage`.
- **Flat MIMO processes & operating-strategy reduction (`ms.tex` Section 3, `(4)`–`(8)`)**:
  `Papers.«arxiv-2205.14598».IsForwardFlatMapOn`, `Papers.«arxiv-2205.14598».IsFlatMIMOProcessOn`,
  `Papers.«arxiv-2205.14598».transformedStateVec`, `Papers.«arxiv-2205.14598».rampingStateVec`,
  `Papers.«arxiv-2205.14598».rampingStateDeriv`, `Papers.«arxiv-2205.14598».IsNominalStrategy`,
  `Papers.«arxiv-2205.14598».operatingStrategyStateJet`,
  `Papers.«arxiv-2205.14598».operatingStrategyJet`, `Papers.«arxiv-2205.14598».reducedStateMap`,
  `Papers.«arxiv-2205.14598».reducedInputMap`, `Papers.«arxiv-2205.14598».drcFeasibleStateSet`.

## Source correspondence

- `ms.tex`: static ramping `(1)` (`l. 159`), high-order dynamic
  ramping `(2)` (`l. 167`), simultaneous scheduling `(Pa)`–`(Ph)` (`ll. 208–230`), generalized
  dynamic ramping `(DRCa)`–`(DRCd)` (`ll. 248–259`), conservative ramping limits (`ll. 263–266`),
  process energy demand `(3)` (`l. 273`), flat MIMO conditions `(4)` and `(5a)`–`(5c)`
  (`ll. 291–321`), transformed state `Ξ` `(6)` (`l. 341`), ramping state `φ` and `φ̇` `(7)`–`(8)`
  (`ll. 350–355`), and operating strategy and reduced maps `ψ₁(φ), ψ₂(φ, ν)` (`ll. 423–463`).
- `supplement.tex`: coverage `(S30)` (`l. 509`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

/-! ### Simultaneous scheduling problem `(P)` and dynamic ramping `(DRCa)`–`(DRCd)` -/

/-- An energy conversion unit $i \in \mathbb{C}$ interacting with `nE` energy forms, with
minimum part-load output `qMin`, maximum output `qMax`, primary conversion curve `effCurve`
($h_{Q_i^{\mathrm{out}}}^{\mathrm{PWA}}$), per-carrier supplied output map `carrierOut` (equal to
`id` on single-output units and encoding heat/electricity cogeneration on CHPs), and
consumption/supply incidence predicates. -/
@[ext]
structure EnergyConverter (nE : ℕ) where
  /-- Minimum part-load output power $Q_i^{\min}$ when operating. -/ qMin : ℝ
  /-- Maximum output power $Q_i^{\max}$. -/ qMax : ℝ
  /-- Primary energy conversion curve $h_{Q_i^{\mathrm{out}}}^{\mathrm{PWA}}$. -/ effCurve : ℝ → ℝ
  /-- Carrier-specific output power supplied to form `e` as a function of primary output `qOut`. -/
  carrierOut : Fin nE → ℝ → ℝ
  /-- Indicator `true` iff unit $i$ belongs to $\mathbb{C}_e^{\mathrm{cons}}$. -/
  consumes : Fin nE → Bool
  /-- Indicator `true` iff unit $i$ belongs to $\mathbb{C}_e^{\mathrm{sup}}$. -/
  supplies : Fin nE → Bool

/-- Nonnegativity and ordering `0 ≤ u.qMin ∧ u.qMin ≤ u.qMax` for an energy converter. -/
def EnergyConverter.IsOrdered {nE : ℕ} (u : EnergyConverter nE) : Prop :=
  0 ≤ u.qMin ∧ u.qMin ≤ u.qMax

theorem EnergyConverter.isOrdered_def {nE : ℕ} (u : EnergyConverter nE) :
    u.IsOrdered = (0 ≤ u.qMin ∧ u.qMin ≤ u.qMax) := by rfl

@[simp, grind =]
theorem EnergyConverter.isOrdered_iff {nE : ℕ} {u : EnergyConverter nE} :
    u.IsOrdered ↔ 0 ≤ u.qMin ∧ u.qMin ≤ u.qMax := Iff.rfl

/-- Simultaneous continuous-time dynamic-ramping scheduling problem `(P)` (`(Pa)`–`(Ph)`) over `nE`
energy forms and `nC` energy conversion units. -/
@[ext]
structure SchedulingProblem (nE nC : ℕ) where
  /-- Initial horizon time $t_0$. -/ t₀ : ℝ
  /-- Final horizon time $t_f$. -/ tf : ℝ
  /-- Nominal production rate $\rho^{\mathrm{nom}}$. -/ ρNom : ℝ
  /-- Order $\delta \ge 1$ of the dynamic ramping constraint. -/ delta : ℕ
  /-- Lower ramping bounds $(\rho^{(k+1)})^{\min}(\rho, \dot{\rho}, \dots, \rho^{(k)})$. -/
  rampMin : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ
  /-- Upper ramping bounds $(\rho^{(k+1)})^{\max}(\rho, \dot{\rho}, \dots, \rho^{(k)})$. -/
  rampMax : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ
  /-- Process energy demand function $Q_{\mathrm{dem}, e}^{\mathrm{process}}$ for each form. -/
  procDem : Fin nE → (Fin (delta + 1) → ℝ) → ℝ
  /-- Time-varying energy price $p_e(t)$ for each energy form $e$. -/ price : Fin nE → ℝ → ℝ
  /-- Inflexible demand $Q_{\mathrm{dem}, e}^{\mathrm{inflexible}}(t)$. -/
  inflexDem : Fin nE → ℝ → ℝ
  /-- Family of `nC` energy conversion units. -/ units : Fin nC → EnergyConverter nE
  /-- Box lower bound on ramping degree of freedom $\nu$. -/ νMin : ℝ
  /-- Box upper bound on ramping degree of freedom $\nu$. -/ νMax : ℝ
  /-- Box lower bounds on process energy demands. -/ qDemProcMin : Fin nE → ℝ
  /-- Box upper bounds on process energy demands. -/ qDemProcMax : Fin nE → ℝ
  /-- Box lower bound on production rate $\rho$. -/ ρMin : ℝ
  /-- Box upper bound on production rate $\rho$. -/ ρMax : ℝ
  /-- Box lower bound on product storage $S$. -/ sMin : ℝ
  /-- Box upper bound on product storage $S$. -/ sMax : ℝ
  /-- Box lower bound on cumulative energy cost $\Phi_{\mathrm{energy}}$. -/ phiMin : ℝ
  /-- Box upper bound on cumulative energy cost $\Phi_{\mathrm{energy}}$. -/ phiMax : ℝ
  /-- Box lower bounds on unit input powers $Q_i^{\mathrm{in}}$. -/ qInMin : Fin nC → ℝ
  /-- Box upper bounds on unit input powers $Q_i^{\mathrm{in}}$. -/ qInMax : Fin nC → ℝ
  /-- Box lower bounds on unit output powers $Q_i^{\mathrm{out}}$. -/ qOutMin : Fin nC → ℝ
  /-- Box upper bounds on unit output powers $Q_i^{\mathrm{out}}$. -/ qOutMax : Fin nC → ℝ
  /-- Box lower bounds on grid power exchanges $\Delta P_e$. -/ deltaPMin : Fin nE → ℝ
  /-- Box upper bounds on grid power exchanges $\Delta P_e$. -/ deltaPMax : Fin nE → ℝ

/-- Closed scheduling horizon $\mathbb{T} = [t_0, t_f]$. -/
def SchedulingProblem.horizon {nE nC : ℕ} (P : SchedulingProblem nE nC) : Set ℝ :=
  Set.Icc P.t₀ P.tf

theorem SchedulingProblem.horizon_def {nE nC : ℕ} (P : SchedulingProblem nE nC) :
    P.horizon = Set.Icc P.t₀ P.tf := by rfl

@[simp, grind =]
theorem SchedulingProblem.mem_horizon_iff {nE nC : ℕ} {P : SchedulingProblem nE nC} {t : ℝ} :
    t ∈ P.horizon ↔ P.t₀ ≤ t ∧ t ≤ P.tf := Iff.rfl

/-- Well-posedness predicate for a scheduling problem: non-degenerate horizon `t₀ < tf`, positive
ramping order `1 ≤ delta`, and ordered unit part-load bounds. -/
def SchedulingProblem.IsWellPosed {nE nC : ℕ} (P : SchedulingProblem nE nC) : Prop :=
  P.t₀ < P.tf ∧ 1 ≤ P.delta ∧ ∀ i : Fin nC, (P.units i).IsOrdered

theorem SchedulingProblem.isWellPosed_def {nE nC : ℕ} (P : SchedulingProblem nE nC) :
    P.IsWellPosed = (P.t₀ < P.tf ∧ 1 ≤ P.delta ∧ ∀ i : Fin nC, (P.units i).IsOrdered) := by rfl

@[simp, grind =]
theorem SchedulingProblem.isWellPosed_iff {nE nC : ℕ} {P : SchedulingProblem nE nC} :
    P.IsWellPosed ↔ P.t₀ < P.tf ∧ 1 ≤ P.delta ∧ ∀ i : Fin nC, (P.units i).IsOrdered := Iff.rfl

/-- Decision-variable trajectory $\boldsymbol{\chi}(t)$ of problem `(P)` over time `t : ℝ`. -/
@[ext]
structure SchedulingTrajectory (nE nC : ℕ) where
  /-- Ramping degree of freedom $\nu(t) = \rho^{(\delta)}(t)$. -/ ν : ℝ → ℝ
  /-- Flexible process demand $Q_{\mathrm{dem}, e}^{\mathrm{process}}(t)$. -/
  qDemProc : Fin nE → ℝ → ℝ
  /-- Variable production rate $\rho(t)$. -/ ρ : ℝ → ℝ
  /-- Product storage level $S(t)$. -/ S : ℝ → ℝ
  /-- Cumulative energy cost $\Phi_{\mathrm{energy}}(t)$. -/ phi : ℝ → ℝ
  /-- Conversion unit input power $Q_i^{\mathrm{in}}(t)$. -/ qIn : Fin nC → ℝ → ℝ
  /-- Conversion unit output power $Q_i^{\mathrm{out}}(t)$. -/ qOut : Fin nC → ℝ → ℝ
  /-- Grid exchange power $\Delta P_e(t)$. -/ deltaP : Fin nE → ℝ → ℝ
  /-- Binary on/off indicator $z_i^{\mathrm{on}}(t) \in \{0, 1\}$. -/ zOn : Fin nC → ℝ → ℝ

/-- **Static ramping constraint** `(1)`: `ρ` is differentiable at `t` with $\dot{\rho}(t) = \nu(t)$
and constant limits $\nu^{\min} \le \nu(t) \le \nu^{\max}$ for all $t \in T$. -/
def IsStaticRamping (νMin νMax : ℝ) (ρ ν : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ ρ t ∧ iteratedDeriv 1 ρ t = ν t ∧ ν t ∈ Set.Icc νMin νMax

theorem isStaticRamping_def (νMin νMax : ℝ) (ρ ν : ℝ → ℝ) (T : Set ℝ) :
    IsStaticRamping νMin νMax ρ ν T =
      (∀ t ∈ T, DifferentiableAt ℝ ρ t ∧ iteratedDeriv 1 ρ t = ν t ∧
        ν t ∈ Set.Icc νMin νMax) := by rfl

@[simp, grind =]
theorem isStaticRamping_iff {νMin νMax : ℝ} {ρ ν : ℝ → ℝ} {T : Set ℝ} :
    IsStaticRamping νMin νMax ρ ν T ↔
      ∀ t ∈ T, DifferentiableAt ℝ ρ t ∧ iteratedDeriv 1 ρ t = ν t ∧
        νMin ≤ ν t ∧ ν t ≤ νMax := Iff.rfl

/-- **High-order dynamic ramping constraints** `(DRCa)`–`(DRCd)`: for each $t \in T$, all lower
derivatives $\rho^{(k)}$ ($k < \delta$) are differentiable at $t$, $\rho^{(\delta)}(t) = \nu(t)$,
and each $\rho^{(k+1)}(t)$ lies between `rampMin k` and `rampMax k` evaluated on
`Dynamics.integratorChainState (k + 1) ρ t = (ρ t, ρ' t, ..., ρ^{(k)} t)`. -/
def IsDynamicRamping (delta : ℕ)
    (rampMin rampMax : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ)
    (ρ ν : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (∀ k : Fin delta, DifferentiableAt ℝ (iteratedDeriv k.1 ρ) t) ∧
    iteratedDeriv delta ρ t = ν t ∧
    ∀ k : Fin delta, iteratedDeriv (k.1 + 1) ρ t ∈
      Set.Icc (rampMin k (Dynamics.integratorChainState (k.1 + 1) ρ t))
        (rampMax k (Dynamics.integratorChainState (k.1 + 1) ρ t))

theorem isDynamicRamping_def (delta : ℕ)
    (rampMin rampMax : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ)
    (ρ ν : ℝ → ℝ) (T : Set ℝ) :
    IsDynamicRamping delta rampMin rampMax ρ ν T =
      (∀ t ∈ T, (∀ k : Fin delta, DifferentiableAt ℝ (iteratedDeriv k.1 ρ) t) ∧
        iteratedDeriv delta ρ t = ν t ∧
        ∀ k : Fin delta, iteratedDeriv (k.1 + 1) ρ t ∈
          Set.Icc (rampMin k (Dynamics.integratorChainState (k.1 + 1) ρ t))
            (rampMax k (Dynamics.integratorChainState (k.1 + 1) ρ t))) := by rfl

@[simp, grind =]
theorem isDynamicRamping_iff {delta : ℕ}
    {rampMin rampMax : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ}
    {ρ ν : ℝ → ℝ} {T : Set ℝ} :
    IsDynamicRamping delta rampMin rampMax ρ ν T ↔
      ∀ t ∈ T, (∀ k : Fin delta, DifferentiableAt ℝ (iteratedDeriv k.1 ρ) t) ∧
        iteratedDeriv delta ρ t = ν t ∧
        ∀ k : Fin delta, iteratedDeriv (k.1 + 1) ρ t ∈
          Set.Icc (rampMin k (Dynamics.integratorChainState (k.1 + 1) ρ t))
            (rampMax k (Dynamics.integratorChainState (k.1 + 1) ρ t)) := Iff.rfl

/-- **Process energy demand constraint** `(Pc)`:
$Q_{\mathrm{dem}, e}^{\mathrm{process}}(t) = Q_{\mathrm{dem}, e}^{\mathrm{process}}
(\rho, \dot{\rho}, \dots, \rho^{(\delta-1)}, \nu)$. -/
def IsProcessDemand {nE : ℕ} (delta : ℕ) (procDem : Fin nE → (Fin (delta + 1) → ℝ) → ℝ)
    (ρ ν : ℝ → ℝ) (qDemProc : Fin nE → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ e : Fin nE,
    qDemProc e t = procDem e (Fin.snoc (Dynamics.integratorChainState delta ρ t) (ν t))

theorem isProcessDemand_def {nE : ℕ} (delta : ℕ)
    (procDem : Fin nE → (Fin (delta + 1) → ℝ) → ℝ)
    (ρ ν : ℝ → ℝ) (qDemProc : Fin nE → ℝ → ℝ) (T : Set ℝ) :
    IsProcessDemand delta procDem ρ ν qDemProc T = (∀ t ∈ T, ∀ e : Fin nE,
      qDemProc e t = procDem e (Fin.snoc (Dynamics.integratorChainState delta ρ t) (ν t))) := by
  rfl

@[simp, grind =]
theorem isProcessDemand_iff {nE delta : ℕ}
    {procDem : Fin nE → (Fin (delta + 1) → ℝ) → ℝ}
    {ρ ν : ℝ → ℝ} {qDemProc : Fin nE → ℝ → ℝ} {T : Set ℝ} :
    IsProcessDemand delta procDem ρ ν qDemProc T ↔ ∀ t ∈ T, ∀ e : Fin nE,
      qDemProc e t = procDem e (Fin.snoc (Dynamics.integratorChainState delta ρ t) (ν t)) :=
  Iff.rfl

/-- **Product storage differential equation** `(Pd)`: $\dot{S}(t) = \rho(t) - \rho^{\mathrm{nom}}$
for all $t \in T$. -/
def IsProductStorage (ρNom : ℝ) (ρ S : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt S (ρ t - ρNom) t

theorem isProductStorage_def (ρNom : ℝ) (ρ S : ℝ → ℝ) (T : Set ℝ) :
    IsProductStorage ρNom ρ S T = (∀ t ∈ T, HasDerivAt S (ρ t - ρNom) t) := by rfl

@[simp, grind =]
theorem isProductStorage_iff {ρNom : ℝ} {ρ S : ℝ → ℝ} {T : Set ℝ} :
    IsProductStorage ρNom ρ S T ↔ ∀ t ∈ T, HasDerivAt S (ρ t - ρNom) t := Iff.rfl

/-- **Energy cost differential equation** `(Pe)`:
$\dot{\Phi}_{\mathrm{energy}}(t) = \sum_{e \in \mathbb{E}} p_e(t)
\left(\sum_{i \in \mathbb{C}_e^{\mathrm{cons}}} Q_i^{\mathrm{in}}(t) + \Delta P_e(t)\right)$. -/
def IsEnergyCost {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (price : Fin nE → ℝ → ℝ) (qIn : Fin nC → ℝ → ℝ)
    (deltaP : Fin nE → ℝ → ℝ) (phi : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt phi
    (∑ e : Fin nE, price e t *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
        deltaP e t)) t

theorem isEnergyCost_def {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (price : Fin nE → ℝ → ℝ) (qIn : Fin nC → ℝ → ℝ)
    (deltaP : Fin nE → ℝ → ℝ) (phi : ℝ → ℝ) (T : Set ℝ) :
    IsEnergyCost units price qIn deltaP phi T =
      (∀ t ∈ T, HasDerivAt phi
        (∑ e : Fin nE, price e t *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
            deltaP e t)) t) := by rfl

@[simp, grind =]
theorem isEnergyCost_iff {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {price : Fin nE → ℝ → ℝ} {qIn : Fin nC → ℝ → ℝ}
    {deltaP : Fin nE → ℝ → ℝ} {phi : ℝ → ℝ} {T : Set ℝ} :
    IsEnergyCost units price qIn deltaP phi T ↔
      ∀ t ∈ T, HasDerivAt phi
        (∑ e : Fin nE, price e t *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
            deltaP e t)) t := Iff.rfl

/-- **Energy conversion and minimum part-load constraints** `(Pf)`–`(Pg)`:
$z_i^{\mathrm{on}}(t) \in \{0, 1\}$, $Q_i^{\mathrm{out}}(t) = h_{Q_i^{\mathrm{out}}}^{\mathrm{PWA}}
(Q_i^{\mathrm{in}}(t))$, and $z_i^{\mathrm{on}}(t) Q_i^{\min} \le Q_i^{\mathrm{out}}(t) \le
z_i^{\mathrm{on}}(t) Q_i^{\max}$. -/
def IsUnitOperating {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (qIn qOut zOn : Fin nC → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ i : Fin nC, ∀ t ∈ T,
    Optimization.IsBinary (zOn i t) ∧ qOut i t = (units i).effCurve (qIn i t) ∧
      zOn i t * (units i).qMin ≤ qOut i t ∧ qOut i t ≤ zOn i t * (units i).qMax

theorem isUnitOperating_def {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (qIn qOut zOn : Fin nC → ℝ → ℝ) (T : Set ℝ) :
    IsUnitOperating units qIn qOut zOn T = (∀ i : Fin nC, ∀ t ∈ T,
      Optimization.IsBinary (zOn i t) ∧ qOut i t = (units i).effCurve (qIn i t) ∧
        zOn i t * (units i).qMin ≤ qOut i t ∧ qOut i t ≤ zOn i t * (units i).qMax) := by rfl

@[simp, grind =]
theorem isUnitOperating_iff {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {qIn qOut zOn : Fin nC → ℝ → ℝ} {T : Set ℝ} :
    IsUnitOperating units qIn qOut zOn T ↔ ∀ i : Fin nC, ∀ t ∈ T,
      Optimization.IsBinary (zOn i t) ∧ qOut i t = (units i).effCurve (qIn i t) ∧
        zOn i t * (units i).qMin ≤ qOut i t ∧ qOut i t ≤ zOn i t * (units i).qMax := Iff.rfl

/-- **Energy balance constraints** `(Ph)`:
$Q_{\mathrm{dem}, e}^{\mathrm{process}}(t) + Q_{\mathrm{dem}, e}^{\mathrm{inflexible}}(t) =
\sum_{i \in \mathbb{C}_e^{\mathrm{sup}}} Q_{i, e}^{\mathrm{out}}(t) + \Delta P_e(t)$. -/
def IsEnergyBalanced {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (inflexDem qDemProc deltaP : Fin nE → ℝ → ℝ) (qOut : Fin nC → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ e : Fin nE, ∀ t ∈ T,
    qDemProc e t + inflexDem e t =
      (∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).supplies e),
        (units i).carrierOut e (qOut i t)) + deltaP e t

theorem isEnergyBalanced_def {nE nC : ℕ} (units : Fin nC → EnergyConverter nE)
    (inflexDem qDemProc deltaP : Fin nE → ℝ → ℝ) (qOut : Fin nC → ℝ → ℝ) (T : Set ℝ) :
    IsEnergyBalanced units inflexDem qDemProc deltaP qOut T = (∀ e : Fin nE, ∀ t ∈ T,
      qDemProc e t + inflexDem e t =
        (∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).supplies e),
          (units i).carrierOut e (qOut i t)) + deltaP e t) := by rfl

@[simp, grind =]
theorem isEnergyBalanced_iff {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {inflexDem qDemProc deltaP : Fin nE → ℝ → ℝ} {qOut : Fin nC → ℝ → ℝ} {T : Set ℝ} :
    IsEnergyBalanced units inflexDem qDemProc deltaP qOut T ↔ ∀ e : Fin nE, ∀ t ∈ T,
      qDemProc e t + inflexDem e t =
        (∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).supplies e),
          (units i).carrierOut e (qOut i t)) + deltaP e t := Iff.rfl

/-- Box constraints $\boldsymbol{\chi}(t) \in [\boldsymbol{\chi}^l, \boldsymbol{\chi}^u]$ across
all continuous trajectory variables on `P.horizon`. -/
def IsTrajectoryBounded {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (traj : SchedulingTrajectory nE nC) : Prop :=
  ∀ t ∈ P.horizon,
    traj.ν t ∈ Set.Icc P.νMin P.νMax ∧ traj.ρ t ∈ Set.Icc P.ρMin P.ρMax ∧
    traj.S t ∈ Set.Icc P.sMin P.sMax ∧ traj.phi t ∈ Set.Icc P.phiMin P.phiMax ∧
    (∀ e : Fin nE, traj.qDemProc e t ∈ Set.Icc (P.qDemProcMin e) (P.qDemProcMax e) ∧
      traj.deltaP e t ∈ Set.Icc (P.deltaPMin e) (P.deltaPMax e)) ∧
    (∀ i : Fin nC, traj.qIn i t ∈ Set.Icc (P.qInMin i) (P.qInMax i) ∧
      traj.qOut i t ∈ Set.Icc (P.qOutMin i) (P.qOutMax i))

theorem isTrajectoryBounded_def {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (traj : SchedulingTrajectory nE nC) :
    IsTrajectoryBounded P traj = (∀ t ∈ P.horizon,
      traj.ν t ∈ Set.Icc P.νMin P.νMax ∧ traj.ρ t ∈ Set.Icc P.ρMin P.ρMax ∧
      traj.S t ∈ Set.Icc P.sMin P.sMax ∧ traj.phi t ∈ Set.Icc P.phiMin P.phiMax ∧
      (∀ e : Fin nE, traj.qDemProc e t ∈ Set.Icc (P.qDemProcMin e) (P.qDemProcMax e) ∧
        traj.deltaP e t ∈ Set.Icc (P.deltaPMin e) (P.deltaPMax e)) ∧
      (∀ i : Fin nC, traj.qIn i t ∈ Set.Icc (P.qInMin i) (P.qInMax i) ∧
        traj.qOut i t ∈ Set.Icc (P.qOutMin i) (P.qOutMax i))) := by rfl

@[simp, grind =]
theorem isTrajectoryBounded_iff {nE nC : ℕ} {P : SchedulingProblem nE nC}
    {traj : SchedulingTrajectory nE nC} :
    IsTrajectoryBounded P traj ↔ ∀ t ∈ P.horizon,
      traj.ν t ∈ Set.Icc P.νMin P.νMax ∧ traj.ρ t ∈ Set.Icc P.ρMin P.ρMax ∧
      traj.S t ∈ Set.Icc P.sMin P.sMax ∧ traj.phi t ∈ Set.Icc P.phiMin P.phiMax ∧
      (∀ e : Fin nE, traj.qDemProc e t ∈ Set.Icc (P.qDemProcMin e) (P.qDemProcMax e) ∧
        traj.deltaP e t ∈ Set.Icc (P.deltaPMin e) (P.deltaPMax e)) ∧
      (∀ i : Fin nC, traj.qIn i t ∈ Set.Icc (P.qInMin i) (P.qInMax i) ∧
        traj.qOut i t ∈ Set.Icc (P.qOutMin i) (P.qOutMax i)) := Iff.rfl

/-- Full feasibility predicate for the continuous-time simultaneous scheduling problem `(P)`
(`(Pb)`–`(Ph)` and variable box bounds). -/
def IsSchedulingFeasible {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (traj : SchedulingTrajectory nE nC) : Prop :=
  IsTrajectoryBounded P traj ∧
    IsDynamicRamping P.delta P.rampMin P.rampMax traj.ρ traj.ν P.horizon ∧
    IsProcessDemand P.delta P.procDem traj.ρ traj.ν traj.qDemProc P.horizon ∧
    IsProductStorage P.ρNom traj.ρ traj.S P.horizon ∧
    IsEnergyCost P.units P.price traj.qIn traj.deltaP traj.phi P.horizon ∧
    IsUnitOperating P.units traj.qIn traj.qOut traj.zOn P.horizon ∧
    IsEnergyBalanced P.units P.inflexDem traj.qDemProc traj.deltaP traj.qOut P.horizon

theorem isSchedulingFeasible_def {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (traj : SchedulingTrajectory nE nC) :
    IsSchedulingFeasible P traj =
      (IsTrajectoryBounded P traj ∧
        IsDynamicRamping P.delta P.rampMin P.rampMax traj.ρ traj.ν P.horizon ∧
        IsProcessDemand P.delta P.procDem traj.ρ traj.ν traj.qDemProc P.horizon ∧
        IsProductStorage P.ρNom traj.ρ traj.S P.horizon ∧
        IsEnergyCost P.units P.price traj.qIn traj.deltaP traj.phi P.horizon ∧
        IsUnitOperating P.units traj.qIn traj.qOut traj.zOn P.horizon ∧
        IsEnergyBalanced P.units P.inflexDem traj.qDemProc traj.deltaP traj.qOut P.horizon) := by
  rfl

@[simp, grind =]
theorem isSchedulingFeasible_iff {nE nC : ℕ} {P : SchedulingProblem nE nC}
    {traj : SchedulingTrajectory nE nC} :
    IsSchedulingFeasible P traj ↔
      IsTrajectoryBounded P traj ∧
        IsDynamicRamping P.delta P.rampMin P.rampMax traj.ρ traj.ν P.horizon ∧
        IsProcessDemand P.delta P.procDem traj.ρ traj.ν traj.qDemProc P.horizon ∧
        IsProductStorage P.ρNom traj.ρ traj.S P.horizon ∧
        IsEnergyCost P.units P.price traj.qIn traj.deltaP traj.phi P.horizon ∧
        IsUnitOperating P.units traj.qIn traj.qOut traj.zOn P.horizon ∧
        IsEnergyBalanced P.units P.inflexDem traj.qDemProc traj.deltaP traj.qOut P.horizon :=
  Iff.rfl

/-- A bound pair `(lo_c, hi_c)` is **conservative** relative to `(lo, hi)` on `S` if
`lo z ≤ lo_c z` and `hi_c z ≤ hi z` for all `z ∈ S` (`ms.tex:263–266`). -/
def IsConservativeBound {α β : Type*} [Preorder β]
    (lo_c hi_c lo hi : α → β) (S : Set α) : Prop :=
  ∀ z ∈ S, lo z ≤ lo_c z ∧ hi_c z ≤ hi z

theorem isConservativeBound_def {α β : Type*} [Preorder β]
    (lo_c hi_c lo hi : α → β) (S : Set α) :
    IsConservativeBound lo_c hi_c lo hi S = (∀ z ∈ S, lo z ≤ lo_c z ∧ hi_c z ≤ hi z) := by rfl

@[simp, grind =]
theorem isConservativeBound_iff {α β : Type*} [Preorder β]
    {lo_c hi_c lo hi : α → β} {S : Set α} :
    IsConservativeBound lo_c hi_c lo hi S ↔ ∀ z ∈ S, lo z ≤ lo_c z ∧ hi_c z ≤ hi z := Iff.rfl

/-- Pointwise interval feasibility `ν z ∈ Set.Icc (lo z) (hi z)` along `S`. -/
def IsBoundFeasible {α β : Type*} [Preorder β] (lo hi ν : α → β) (S : Set α) : Prop :=
  ∀ z ∈ S, ν z ∈ Set.Icc (lo z) (hi z)

theorem isBoundFeasible_def {α β : Type*} [Preorder β] (lo hi ν : α → β) (S : Set α) :
    IsBoundFeasible lo hi ν S = (∀ z ∈ S, ν z ∈ Set.Icc (lo z) (hi z)) := by rfl

@[simp, grind =]
theorem isBoundFeasible_iff {α β : Type*} [Preorder β] {lo hi ν : α → β} {S : Set α} :
    IsBoundFeasible lo hi ν S ↔ ∀ z ∈ S, lo z ≤ ν z ∧ ν z ≤ hi z := Iff.rfl

/-- Any signal `ν` feasible for a conservative bound `(lo_c, hi_c)` is feasible for `(lo, hi)`. -/
theorem IsConservativeBound.feasible {α β : Type*} [Preorder β]
    {lo_c hi_c lo hi ν : α → β} {S : Set α}
    (hc : IsConservativeBound lo_c hi_c lo hi S) (hν : IsBoundFeasible lo_c hi_c ν S) :
    IsBoundFeasible lo hi ν S :=
  fun z hz ↦ ⟨(hc z hz).1.trans (hν z hz).1, (hν z hz).2.trans (hc z hz).2⟩

/-- Transitivity of conservative bounds on `S`. -/
theorem IsConservativeBound.trans {α β : Type*} [Preorder β]
    {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ : α → β} {S : Set α}
    (h₁₂ : IsConservativeBound lo₁ hi₁ lo₂ hi₂ S)
    (h₂₃ : IsConservativeBound lo₂ hi₂ lo₃ hi₃ S) :
    IsConservativeBound lo₁ hi₁ lo₃ hi₃ S :=
  fun z hz ↦ ⟨(h₂₃ z hz).1.trans (h₁₂ z hz).1, (h₁₂ z hz).2.trans (h₂₃ z hz).2⟩

/-- Pointwise interval inclusion induced by `IsConservativeBound`. -/
theorem IsConservativeBound.subset_Icc {α β : Type*} [Preorder β]
    {lo_c hi_c lo hi : α → β} {S : Set α}
    (hc : IsConservativeBound lo_c hi_c lo hi S) {z : α} (hz : z ∈ S) :
    Set.Icc (lo_c z) (hi_c z) ⊆ Set.Icc (lo z) (hi z) :=
  Set.Icc_subset_Icc (hc z hz).1 (hc z hz).2

/-- **Ramping coverage fraction** `(hi_c - lo_c) / (hi - lo)` (`supplement.tex`, Eq. `(S30)`). -/
noncomputable def rampingCoverage (lo_c hi_c lo hi : ℝ) : ℝ :=
  (hi_c - lo_c) / (hi - lo)

theorem rampingCoverage_def (lo_c hi_c lo hi : ℝ) :
    rampingCoverage lo_c hi_c lo hi = (hi_c - lo_c) / (hi - lo) := by rfl

/-! ### Flat nonlinear MIMO processes and operating-strategy pullback (`ms.tex` Section 3) -/

/-- Forward flat-output transformation `(5a)`: along `s`,
`ξ k t = φ (x t) (jet_α u) (jet_κ ρ) k`. -/
def IsForwardFlatMapOn {n m : ℕ} (α κ : ℕ)
    (φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (ρ : ℝ → ℝ) (ξ : Fin m → ℝ → ℝ) (s : Set ℝ) :
    Prop :=
  ∀ t ∈ s, ∀ k : Fin m,
    ξ k t = φ (x t) (fun j ↦ Dynamics.jetVector α (fun τ ↦ u τ j) t)
      (Dynamics.jetVector κ ρ t) k

theorem isForwardFlatMapOn_def {n m : ℕ} (α κ : ℕ)
    (φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (ρ : ℝ → ℝ) (ξ : Fin m → ℝ → ℝ) (s : Set ℝ) :
    IsForwardFlatMapOn α κ φ x u ρ ξ s = (∀ t ∈ s, ∀ k : Fin m,
      ξ k t = φ (x t) (fun j ↦ Dynamics.jetVector α (fun τ ↦ u τ j) t)
        (Dynamics.jetVector κ ρ t) k) := by rfl

@[simp, grind =]
theorem isForwardFlatMapOn_iff {n m α κ : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {ρ : ℝ → ℝ}
    {ξ : Fin m → ℝ → ℝ} {s : Set ℝ} :
    IsForwardFlatMapOn α κ φ x u ρ ξ s ↔ ∀ t ∈ s, ∀ k : Fin m,
      ξ k t = φ (x t) (fun j ↦ Dynamics.jetVector α (fun τ ↦ u τ j) t)
        (Dynamics.jetVector κ ρ t) k := Iff.rfl

/-- Differentially flat nonlinear MIMO process `(5a)`–`(5c)` on jet domain `D`: `(ψ₁, ψ₂)` is a
flat backtransformation of orders `(β, ζ)` (`ψ₁` on `(ξ, ..., ξ^{(β-1)}, ρ, ..., ρ^{(ζ-1)})` and
`ψ₂` on `(ξ, ..., ξ^{(β)}, ρ, ..., ρ^{(ζ)})`), reconstructed trajectories recover `ξ` under `(5a)`,
and `∂f/∂u` is differentiable with full column rank `m` on `D`. -/
def IsFlatMIMOProcessOn {n m α κ β ζ : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))) : Prop :=
  Dynamics.IsFlatBacktransformationOn β ζ f ψ₁ ψ₂ D ∧
    (∀ (ξ : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) (s : Set ℝ),
      (∀ k, ContDiff ℝ (β + α : ℕ) (ξ k)) →
      ContDiff ℝ (max ζ κ + α : ℕ) ρ →
      (∀ t ∈ s, (fun k ↦ Dynamics.jetVector β (ξ k) t, Dynamics.jetVector ζ ρ t) ∈ D) →
      IsForwardFlatMapOn α κ φ
        (fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (ξ k) t)
          (Dynamics.integratorChainState ζ ρ t))
        (fun t ↦ ψ₂ (fun k ↦ Dynamics.jetVector β (ξ k) t) (Dynamics.jetVector ζ ρ t))
        ρ ξ s) ∧
    (∀ Y R, (Y, R) ∈ D →
      let x₀ := ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R)
      let u₀ := ψ₂ Y R
      DifferentiableAt ℝ (fun u ↦ f x₀ u (R 0)) u₀ ∧
        Module.finrank ℝ
          (LinearMap.range (fderiv ℝ (fun u ↦ f x₀ u (R 0)) u₀).toLinearMap) = m)

theorem isFlatMIMOProcessOn_def {n m α κ β ζ : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin m → Fin (α + 1) → ℝ) → (Fin (κ + 1) → ℝ) → Fin m → ℝ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))) :
    IsFlatMIMOProcessOn f φ ψ₁ ψ₂ D =
      (Dynamics.IsFlatBacktransformationOn β ζ f ψ₁ ψ₂ D ∧
        (∀ (ξ : Fin m → ℝ → ℝ) (ρ : ℝ → ℝ) (s : Set ℝ),
          (∀ k, ContDiff ℝ (β + α : ℕ) (ξ k)) → ContDiff ℝ (max ζ κ + α : ℕ) ρ →
          (∀ t ∈ s, (fun k ↦ Dynamics.jetVector β (ξ k) t, Dynamics.jetVector ζ ρ t) ∈ D) →
          IsForwardFlatMapOn α κ φ
            (fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (ξ k) t)
              (Dynamics.integratorChainState ζ ρ t))
            (fun t ↦ ψ₂ (fun k ↦ Dynamics.jetVector β (ξ k) t) (Dynamics.jetVector ζ ρ t))
            ρ ξ s) ∧
        (∀ Y R, (Y, R) ∈ D →
          let x₀ := ψ₁ (fun k ↦ Fin.init (Y k)) (Fin.init R)
          let u₀ := ψ₂ Y R
          DifferentiableAt ℝ (fun u ↦ f x₀ u (R 0)) u₀ ∧
            Module.finrank ℝ
              (LinearMap.range (fderiv ℝ (fun u ↦ f x₀ u (R 0)) u₀).toLinearMap) = m)) := by rfl

/-- Transformed state vector `Ξ` (`eq:DRMIMO_Xi`, `ms.tex:341`) collecting the `m` integrator
chains of orders `β k`. -/
noncomputable def transformedStateVec {m : ℕ} (β : Fin m → ℕ) (ξ : Fin m → ℝ → ℝ)
    (t : ℝ) (k : Fin m) : Fin (β k) → ℝ :=
  Dynamics.mimoIntegratorState β ξ t k

theorem transformedStateVec_def {m : ℕ} (β : Fin m → ℕ) (ξ : Fin m → ℝ → ℝ)
    (t : ℝ) (k : Fin m) :
    transformedStateVec β ξ t k = Dynamics.mimoIntegratorState β ξ t k := by rfl

@[simp, grind =]
theorem transformedStateVec_apply {m : ℕ} (β : Fin m → ℕ) (ξ : Fin m → ℝ → ℝ)
    (t : ℝ) (k : Fin m) (i : Fin (β k)) :
    transformedStateVec β ξ t k i = iteratedDeriv i.1 (ξ k) t := by
  simp [transformedStateVec_def]

/-- Ramping state vector `φ = (ρ, ρ', ..., ρ^{(δ-1)})^T` (`ms.tex:350`, Eq. `(7)`). -/
noncomputable def rampingStateVec (δ : ℕ) (ρ : ℝ → ℝ) (t : ℝ) : Fin δ → ℝ :=
  Dynamics.integratorChainState δ ρ t

theorem rampingStateVec_def (δ : ℕ) (ρ : ℝ → ℝ) (t : ℝ) :
    rampingStateVec δ ρ t = Dynamics.integratorChainState δ ρ t := by rfl

@[simp, grind =]
theorem rampingStateVec_apply (δ : ℕ) (ρ : ℝ → ℝ) (t : ℝ) (i : Fin δ) :
    rampingStateVec δ ρ t i = iteratedDeriv i.1 ρ t := by simp [rampingStateVec_def]

/-- Time derivative `φ' = (ρ', ρ'', ..., ρ^{(δ-1)}, ν)^T` (`ms.tex:354`, Eq. `(8)`) for positive
ramping order `d + 1`. -/
noncomputable def rampingStateDeriv (d : ℕ) (ρ : ℝ → ℝ) (ν : ℝ) (t : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (Fin.tail (rampingStateVec (d + 1) ρ t)) ν

theorem rampingStateDeriv_def (d : ℕ) (ρ : ℝ → ℝ) (ν : ℝ) (t : ℝ) :
    rampingStateDeriv d ρ ν t = Fin.snoc (Fin.tail (rampingStateVec (d + 1) ρ t)) ν := by rfl

@[simp, grind =]
theorem rampingStateDeriv_castSucc (d : ℕ) (ρ : ℝ → ℝ) (ν : ℝ) (t : ℝ) (i : Fin d) :
    rampingStateDeriv d ρ ν t i.castSucc = iteratedDeriv (i.1 + 1) ρ t := by
  simp [rampingStateDeriv_def, Fin.tail]

@[simp, grind =]
theorem rampingStateDeriv_last (d : ℕ) (ρ : ℝ → ℝ) (ν : ℝ) (t : ℝ) :
    rampingStateDeriv d ρ ν t (Fin.last d) = ν := by
  rw [rampingStateDeriv_def, Fin.snoc_last]

/-- Specification-constrained operating strategy (`ms.tex:429–448`): the first `l ≤ m` flat output
components are held constant at `ξNom k`, while all `π k : ℝ → ℝ` are globally `C^d`. -/
def IsNominalStrategy {m : ℕ} (l d : ℕ) (ξNom : Fin m → ℝ) (π : Fin m → ℝ → ℝ) : Prop :=
  l ≤ m ∧ (∀ k : Fin m, k.1 < l → π k = fun _ ↦ ξNom k) ∧
    (∀ k : Fin m, ContDiff ℝ (d : ℕ) (π k))

theorem isNominalStrategy_def {m : ℕ} (l d : ℕ) (ξNom : Fin m → ℝ) (π : Fin m → ℝ → ℝ) :
    IsNominalStrategy l d ξNom π =
      (l ≤ m ∧ (∀ k : Fin m, k.1 < l → π k = fun _ ↦ ξNom k) ∧
        (∀ k : Fin m, ContDiff ℝ (d : ℕ) (π k))) := by rfl

@[simp, grind =]
theorem isNominalStrategy_iff {m l d : ℕ} {ξNom : Fin m → ℝ} {π : Fin m → ℝ → ℝ} :
    IsNominalStrategy l d ξNom π ↔
      l ≤ m ∧ (∀ k : Fin m, k.1 < l → π k = fun _ ↦ ξNom k) ∧
        (∀ k : Fin m, ContDiff ℝ (d : ℕ) (π k)) := Iff.rfl

/-- State-order Faà di Bruno jet `(ξ_k, ..., ξ_k^{(β-1)})` evaluated exclusively from the ramping
state vector `φ : Fin (max β ζ) → ℝ` (`ms.tex:445–457`). -/
noncomputable def operatingStrategyStateJet {m : ℕ} (β ζ : ℕ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) (k : Fin m) (i : Fin β) : ℝ :=
  let h0 : 0 < max β ζ := lt_of_le_of_lt (Nat.zero_le i.1) (lt_of_lt_of_le i.2 (le_max_left β ζ))
  Dynamics.faaDiBrunoJet i.1 (Dynamics.jetVector i.1 (π k) (φ ⟨0, h0⟩))
    (fun j ↦ φ ⟨j.1, lt_of_lt_of_le j.2 (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩)

theorem operatingStrategyStateJet_def {m : ℕ} (β ζ : ℕ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) :
    operatingStrategyStateJet β ζ π φ = fun k i ↦
      let h0 : 0 < max β ζ :=
        lt_of_le_of_lt (Nat.zero_le i.1) (lt_of_lt_of_le i.2 (le_max_left β ζ))
      Dynamics.faaDiBrunoJet i.1 (Dynamics.jetVector i.1 (π k) (φ ⟨0, h0⟩))
        (fun j ↦ φ ⟨j.1, lt_of_lt_of_le j.2 (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩) := by rfl

@[simp, grind =]
theorem operatingStrategyStateJet_apply {m : ℕ} (β ζ : ℕ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) (k : Fin m) (i : Fin β) :
    operatingStrategyStateJet β ζ π φ k i =
      Dynamics.faaDiBrunoJet i.1
        (Dynamics.jetVector i.1 (π k)
          (φ ⟨0, lt_of_le_of_lt (Nat.zero_le i.1) (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩))
        (fun j ↦ φ ⟨j.1, lt_of_lt_of_le j.2 (lt_of_lt_of_le i.2 (le_max_left β ζ))⟩) := by rfl

/-- Full `γ`-jet `(ξ_k, ..., ξ_k^{(γ)})` of `π ∘ ρ` assembled from a `δ`-jet `r` (`γ ≤ δ`) via
`Dynamics.faaDiBrunoJet`. -/
noncomputable def operatingStrategyJet {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ)
    (π : Fin m → ℝ → ℝ) (r : Fin (δ + 1) → ℝ) (k : Fin m) (i : Fin (γ + 1)) : ℝ :=
  Dynamics.faaDiBrunoJet i.1 (Dynamics.jetVector i.1 (π k) (r 0))
    (Dynamics.jetTrunc (Nat.le_trans (Nat.le_of_lt_succ i.2) hγδ) r)

theorem operatingStrategyJet_def {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ)
    (π : Fin m → ℝ → ℝ) (r : Fin (δ + 1) → ℝ) :
    operatingStrategyJet γ δ hγδ π r = fun k i ↦
      Dynamics.faaDiBrunoJet i.1 (Dynamics.jetVector i.1 (π k) (r 0))
        (Dynamics.jetTrunc (Nat.le_trans (Nat.le_of_lt_succ i.2) hγδ) r) := by rfl

@[simp, grind =]
theorem operatingStrategyJet_apply {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ)
    (π : Fin m → ℝ → ℝ) (r : Fin (δ + 1) → ℝ) (k : Fin m) (i : Fin (γ + 1)) :
    operatingStrategyJet γ δ hγδ π r k i =
      Dynamics.faaDiBrunoJet i.1 (Dynamics.jetVector i.1 (π k) (r 0))
        (Dynamics.jetTrunc (Nat.le_trans (Nat.le_of_lt_succ i.2) hγδ) r) := by rfl

/-- **Reduced state map** `x = ψ₁(φ)` (`ms.tex:457`), depending solely on the ramping state vector
`φ : Fin (max β ζ) → ℝ` (and independent of `ν`). -/
noncomputable def reducedStateMap {n m : ℕ} (β ζ : ℕ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) : Fin n → ℝ :=
  ψ₁ (operatingStrategyStateJet β ζ π φ)
    (fun j ↦ φ ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩)

theorem reducedStateMap_def {n m : ℕ} (β ζ : ℕ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) :
    reducedStateMap β ζ ψ₁ π φ =
      ψ₁ (operatingStrategyStateJet β ζ π φ)
        (fun j ↦ φ ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩) := by rfl

/-- **Reduced input map** `u = ψ₂(φ, ν)` (`ms.tex:457`), evaluating `ψ₂` on the ramping state
vector `φ : Fin (max β ζ) → ℝ` and ramping degree of freedom `ν : ℝ`. -/
noncomputable def reducedInputMap {m : ℕ} (β ζ : ℕ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) (ν : ℝ) : Fin m → ℝ :=
  ψ₂ (operatingStrategyJet β (max β ζ) (le_max_left β ζ) π (Fin.snoc φ ν))
    (Dynamics.jetTrunc (le_max_right β ζ) (Fin.snoc φ ν))

theorem reducedInputMap_def {m : ℕ} (β ζ : ℕ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (π : Fin m → ℝ → ℝ) (φ : Fin (max β ζ) → ℝ) (ν : ℝ) :
    reducedInputMap β ζ ψ₂ π φ ν =
      ψ₂ (operatingStrategyJet β (max β ζ) (le_max_left β ζ) π (Fin.snoc φ ν))
        (Dynamics.jetTrunc (le_max_right β ζ) (Fin.snoc φ ν)) := by rfl

/-- State-space feasible region `{φ : Fin δ → ℝ | ∀ γ, φ γ ∈ [zLo γ φ, zHi γ φ]}` encoding the
intermediate dynamic ramping constraints `(DRCb)`–`(DRCc)` (`ms.tex:251–256`). -/
def drcFeasibleStateSet (δ : ℕ) (zLo zHi : Fin δ → (Fin δ → ℝ) → ℝ) : Set (Fin δ → ℝ) :=
  {φ | ∀ γ : Fin δ, φ γ ∈ Set.Icc (zLo γ φ) (zHi γ φ)}

theorem drcFeasibleStateSet_def (δ : ℕ) (zLo zHi : Fin δ → (Fin δ → ℝ) → ℝ) :
    drcFeasibleStateSet δ zLo zHi = {φ | ∀ γ : Fin δ, φ γ ∈ Set.Icc (zLo γ φ) (zHi γ φ)} := by rfl

@[simp, grind =]
theorem mem_drcFeasibleStateSet_iff {δ : ℕ} {zLo zHi : Fin δ → (Fin δ → ℝ) → ℝ}
    {φ : Fin δ → ℝ} :
    φ ∈ drcFeasibleStateSet δ zLo zHi ↔ ∀ γ : Fin δ, φ γ ∈ Set.Icc (zLo γ φ) (zHi γ φ) :=
  Iff.rfl

end Papers.arxiv_2205_14598

end
