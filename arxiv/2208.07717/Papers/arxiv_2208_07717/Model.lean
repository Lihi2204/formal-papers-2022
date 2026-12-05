module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.FractionalCalculus.MatignonStability
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Integer-Order and Caputo Fractional-Order SIHUR Epidemic Models

Formalizes the mathematical model formulations of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`, Sections 2 and 4):

- Epidemiological parameter bundle `SIHURParams` and derived composite exit rates
  `k₁ = γ₁ + γ₂ + θ₁ + δ₁ + μ`, `k₂ = τ + θ₂ + δ₂ + μ`, and `k₃ = θ₃ + δ₃ + μ`, together with
  biological parameter positivity conditions and concrete parameter witnesses.
- Canonical five-compartment state space `SIHURState = EuclideanSpace ℝ (Fin 5)` for
  $P(t) = (S(t), I(t), H(t), U(t), R(t))$, total population $N(P) = S + I + H + U + R$,
  force of infection $\varphi(P) = \beta (I + q H + m U) / N(P)$, disease-free equilibrium
  $D_0 = (\Lambda / \mu, 0, 0, 0, 0)$, and closed feasible region
  $\Upsilon = \{P \in \mathbb{R}_+^5 : N(P) \le \Lambda / \mu\}$.
- Integer-order SIHUR ordinary differential equation system (`sihurField`, `IsSIHURSolution`) and
  equilibrium characterization at $D_0$.
- Caputo fractional-order derivative ${}_0^C D_t^\alpha f(t)$, one-parameter Mittag–Leffler
  function $E_\alpha(z)$, and the Caputo fractional-order SIHUR system
  (`IsFractionalSIHURSolution`), including componentwise system equivalence, order-one reduction and
  left limit $\alpha \to 1^-$, equilibrium invariance at $D_0$, local Lipschitz continuity of
  `sihurField` on $\{P : N(P) > 0\}$, and canonical `ODE.IsCaputoSolutionOn` bridge and
  uniqueness theorems.

## Main declarations

- `Papers.«arxiv-2208.07717».SIHURParams`, `Papers.«arxiv-2208-07717».SIHURParams.k₁`,
  `Papers.«arxiv-2208-07717».SIHURParams.k₂`, `Papers.«arxiv-2208-07717».SIHURParams.k₃`,
  `Papers.«arxiv-2208-07717».SIHURParams.IsBiological`: model parameters, composite exit rates,
  and biological positivity predicate.
- `Papers.«arxiv-2208-07717».SIHURState`, `Papers.«arxiv-2208-07717».mkState`,
  `Papers.«arxiv-2208-07717».totalPop`, `Papers.«arxiv-2208-07717».forceOfInfection`,
  `Papers.«arxiv-2208-07717».dfe`, `Papers.«arxiv-2208-07717».feasibleRegion`: canonical state
  carriers and epidemiological observables.
- `Papers.«arxiv-2208-07717».sihurField`, `Papers.«arxiv-2208-07717».IsSIHURSolution`,
  `Papers.«arxiv-2208-07717».sihurField_dfe`,
  `Papers.«arxiv-2208-07717».eq_dfe_of_sihurField_eq_zero_of_infected_zero`: integer-order SIHUR
  vector field, trajectory predicate, and disease-free equilibrium characterization.
- `Papers.«arxiv-2208-07717».caputoDerivative`, `Papers.«arxiv-2208-07717».caputoDerivative_apply`,
  `Papers.«arxiv-2208-07717».tendsto_caputoDerivative_nhdsLT_one`,
  `Papers.«arxiv-2208-07717».mittagLefflerFunc`,
  `Papers.«arxiv-2208-07717».IsFractionalSIHURSolution`,
  `Papers.«arxiv-2208-07717».isFractionalSIHURSolution_iff_components`,
  `Papers.«arxiv-2208-07717».isFractionalSIHURSolution_one_iff`,
  `Papers.«arxiv-2208-07717».isFractionalSIHURSolution_const_dfe`,
  `Papers.«arxiv-2208-07717».isFractionalSIHURSolution_of_isCaputoSolutionOn`,
  `Papers.«arxiv-2208-07717».locallyLipschitzOn_sihurField`,
  `Papers.«arxiv-2208-07717».eqOn_of_isCaputoSolutionOn`: Caputo derivative, Mittag–Leffler
  function, fractional-order SIHUR model, and canonical Volterra–Caputo bridge and uniqueness.

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`):
  - Section `\label{sec100}`, Figure `\label{f100}`, Equations `\label{E099}`:
    `SIHURParams`, `SIHURState`, `totalPop`, `forceOfInfection`, `sihurField`, `IsSIHURSolution`.
  - Section `\label{sec103}`: `feasibleRegion`, `dfe_mem_feasibleRegion`,
    `isCompact_feasibleRegion`.
  - Section `\label{sec104}`, Subsection `\label{sec105}`, Equation `\label{E109}`:
    `caputoDerivative`, `caputoDerivative_apply`, `tendsto_caputoDerivative_nhdsLT_one`,
    `mittagLefflerFunc`.
  - Subsection `\label{sec106}`, Equations `\label{E100}`–`\label{E104}`:
    `IsFractionalSIHURSolution`, `isFractionalSIHURSolution_iff_components`,
    `isFractionalSIHURSolution_one_iff`, `isFractionalSIHURSolution_of_isCaputoSolutionOn`,
    `locallyLipschitzOn_sihurField`, `eqOn_of_isCaputoSolutionOn`.
  - Section `\label{sec107}` (DFEP $D_0$): `dfe`, `sihurField_dfe`,
    `eq_dfe_of_sihurField_eq_zero_of_infected_zero`, `isFractionalSIHURSolution_const_dfe`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Epidemiological Parameters and Composite Exit Rates -/

/-- Epidemiological parameters of the integer-order and fractional-order SIHUR COVID-19 model
(`arXiv:2208.07717v1`, Section `\ref{sec100}`). -/
@[ext]
structure SIHURParams where
  /-- Recruitment / birth rate `Λ`. -/
  Λ : ℝ
  /-- Natural mortality rate `μ`. -/
  μ : ℝ
  /-- Recovery rate `θ₁` of symptomatic infected individuals `I`. -/
  θ₁ : ℝ
  /-- Recovery rate `θ₂` of hospitalized patients `H`. -/
  θ₂ : ℝ
  /-- Recovery rate `θ₃` of ICU patients `U`. -/
  θ₃ : ℝ
  /-- COVID-19 mortality rate `δ₁` in class `I`. -/
  δ₁ : ℝ
  /-- COVID-19 mortality rate `δ₂` in class `H`. -/
  δ₂ : ℝ
  /-- COVID-19 mortality rate `δ₃` in class `U`. -/
  δ₃ : ℝ
  /-- Baseline disease transmission rate `β`. -/
  β : ℝ
  /-- Hospitalization progression rate `γ₁` from `I` to `H`. -/
  γ₁ : ℝ
  /-- Direct ICU admission rate `γ₂` from `I` to `U`. -/
  γ₂ : ℝ
  /-- ICU transfer rate `τ` from `H` to `U`. -/
  τ : ℝ
  /-- Relative infectiousness multiplier `q` of hospitalized patients `H` via healthcare workers. -/
  q : ℝ
  /-- Relative infectiousness multiplier `m` of ICU patients `U` via healthcare workers. -/
  m : ℝ

namespace SIHURParams

/-- Composite outflow rate `k₁ = γ₁ + γ₂ + θ₁ + δ₁ + μ` from the infected class `I`. -/
def k₁ (p : SIHURParams) : ℝ := p.γ₁ + p.γ₂ + p.θ₁ + p.δ₁ + p.μ

/-- Definitional unfolding of `SIHURParams.k₁`. -/
lemma k₁_def (p : SIHURParams) : p.k₁ = p.γ₁ + p.γ₂ + p.θ₁ + p.δ₁ + p.μ := rfl

/-- Composite outflow rate `k₂ = τ + θ₂ + δ₂ + μ` from the hospitalized class `H`. -/
def k₂ (p : SIHURParams) : ℝ := p.τ + p.θ₂ + p.δ₂ + p.μ

/-- Definitional unfolding of `SIHURParams.k₂`. -/
lemma k₂_def (p : SIHURParams) : p.k₂ = p.τ + p.θ₂ + p.δ₂ + p.μ := rfl

/-- Composite outflow rate `k₃ = θ₃ + δ₃ + μ` from the ICU class `U`. -/
def k₃ (p : SIHURParams) : ℝ := p.θ₃ + p.δ₃ + p.μ

/-- Definitional unfolding of `SIHURParams.k₃`. -/
lemma k₃_def (p : SIHURParams) : p.k₃ = p.θ₃ + p.δ₃ + p.μ := rfl

/-- Standard biological positivity and nonnegativity conditions on `SIHURParams`:
recruitment `Λ > 0`, natural death `μ > 0`, transmission `β > 0`, and all progression, recovery,
disease-mortality, and relative-infectiousness parameters nonnegative. -/
structure IsBiological (p : SIHURParams) : Prop where
  /-- Positive recruitment rate `Λ > 0`. -/
  hΛ : 0 < p.Λ
  /-- Positive natural death rate `μ > 0`. -/
  hμ : 0 < p.μ
  /-- Positive transmission rate `β > 0`. -/
  hβ : 0 < p.β
  /-- Nonnegative recovery rate `θ₁ ≥ 0`. -/
  hθ₁ : 0 ≤ p.θ₁
  /-- Nonnegative recovery rate `θ₂ ≥ 0`. -/
  hθ₂ : 0 ≤ p.θ₂
  /-- Nonnegative recovery rate `θ₃ ≥ 0`. -/
  hθ₃ : 0 ≤ p.θ₃
  /-- Nonnegative COVID-19 death rate `δ₁ ≥ 0`. -/
  hδ₁ : 0 ≤ p.δ₁
  /-- Nonnegative COVID-19 death rate `δ₂ ≥ 0`. -/
  hδ₂ : 0 ≤ p.δ₂
  /-- Nonnegative COVID-19 death rate `δ₃ ≥ 0`. -/
  hδ₃ : 0 ≤ p.δ₃
  /-- Nonnegative hospitalization rate `γ₁ ≥ 0`. -/
  hγ₁ : 0 ≤ p.γ₁
  /-- Nonnegative direct ICU rate `γ₂ ≥ 0`. -/
  hγ₂ : 0 ≤ p.γ₂
  /-- Nonnegative hospital-to-ICU transfer rate `τ ≥ 0`. -/
  hτ : 0 ≤ p.τ
  /-- Nonnegative hospitalized infectiousness multiplier `q ≥ 0`. -/
  hq : 0 ≤ p.q
  /-- Nonnegative ICU infectiousness multiplier `m ≥ 0`. -/
  hm : 0 ≤ p.m

/-- Under `p.IsBiological`, the composite outflow rate `k₁` is strictly positive. -/
theorem IsBiological.k₁_pos {p : SIHURParams} (hp : p.IsBiological) : 0 < p.k₁ := by
  have := hp.hγ₁; have := hp.hγ₂; have := hp.hθ₁; have := hp.hδ₁; have := hp.hμ
  unfold k₁; linarith

/-- Under `p.IsBiological`, the composite outflow rate `k₂` is strictly positive. -/
theorem IsBiological.k₂_pos {p : SIHURParams} (hp : p.IsBiological) : 0 < p.k₂ := by
  have := hp.hτ; have := hp.hθ₂; have := hp.hδ₂; have := hp.hμ
  unfold k₂; linarith

/-- Under `p.IsBiological`, the composite outflow rate `k₃` is strictly positive. -/
theorem IsBiological.k₃_pos {p : SIHURParams} (hp : p.IsBiological) : 0 < p.k₃ := by
  have := hp.hθ₃; have := hp.hδ₃; have := hp.hμ
  unfold k₃; linarith

/-- Concrete non-degenerate biological parameter witness for `SIHURParams`. -/
noncomputable def sampleBiologicalParams : SIHURParams where
  Λ := 100
  μ := 1 / 100
  θ₁ := 1 / 10
  θ₂ := 1 / 5
  θ₃ := 1 / 10
  δ₁ := 1 / 100
  δ₂ := 1 / 20
  δ₃ := 1 / 10
  β := 1 / 10
  γ₁ := 1 / 20
  γ₂ := 1 / 50
  τ := 1 / 25
  q := 1 / 5
  m := 1 / 2

/-- Definitional unfolding of `SIHURParams.sampleBiologicalParams`. -/
lemma sampleBiologicalParams_def :
    sampleBiologicalParams =
      { Λ := 100, μ := 1 / 100, θ₁ := 1 / 10, θ₂ := 1 / 5, θ₃ := 1 / 10,
        δ₁ := 1 / 100, δ₂ := 1 / 20, δ₃ := 1 / 10, β := 1 / 10, γ₁ := 1 / 20,
        γ₂ := 1 / 50, τ := 1 / 25, q := 1 / 5, m := 1 / 2 } := rfl

/-- Proof that `sampleBiologicalParams` satisfies `SIHURParams.IsBiological`. -/
theorem sampleBiologicalParams_isBiological : sampleBiologicalParams.IsBiological where
  hΛ := by norm_num [sampleBiologicalParams]
  hμ := by norm_num [sampleBiologicalParams]
  hβ := by norm_num [sampleBiologicalParams]
  hθ₁ := by norm_num [sampleBiologicalParams]
  hθ₂ := by norm_num [sampleBiologicalParams]
  hθ₃ := by norm_num [sampleBiologicalParams]
  hδ₁ := by norm_num [sampleBiologicalParams]
  hδ₂ := by norm_num [sampleBiologicalParams]
  hδ₃ := by norm_num [sampleBiologicalParams]
  hγ₁ := by norm_num [sampleBiologicalParams]
  hγ₂ := by norm_num [sampleBiologicalParams]
  hτ := by norm_num [sampleBiologicalParams]
  hq := by norm_num [sampleBiologicalParams]
  hm := by norm_num [sampleBiologicalParams]

end SIHURParams

/-! ### 2. Five-Compartment State Space, Observables, Feasible Region, and DFEP -/

/-- Canonical five-compartment Euclidean state space `ℝ⁵` for `P = (S, I, H, U, R)`. -/
abbrev SIHURState := EuclideanSpace ℝ (Fin 5)

/-- Construct a `SIHURState` from its five compartment values `(S, I, H, U, R)`. -/
noncomputable def mkState (S I H U R : ℝ) : SIHURState :=
  WithLp.toLp 2 ![S, I, H, U, R]

/-- Definitional unfolding of `mkState`. -/
lemma mkState_def (S I H U R : ℝ) : mkState S I H U R = WithLp.toLp 2 ![S, I, H, U, R] := rfl

@[simp] lemma mkState_apply (S I H U R : ℝ) (i : Fin 5) :
    mkState S I H U R i = ![S, I, H, U, R] i := rfl

/-- Susceptible population compartment `S`. -/
def susceptible (P : SIHURState) : ℝ := P 0

/-- Definitional unfolding of `susceptible`. -/
lemma susceptible_def (P : SIHURState) : susceptible P = P 0 := rfl

/-- Symptomatic infected population compartment `I`. -/
def infected (P : SIHURState) : ℝ := P 1

/-- Definitional unfolding of `infected`. -/
lemma infected_def (P : SIHURState) : infected P = P 1 := rfl

/-- Hospitalized population compartment `H`. -/
def hospitalized (P : SIHURState) : ℝ := P 2

/-- Definitional unfolding of `hospitalized`. -/
lemma hospitalized_def (P : SIHURState) : hospitalized P = P 2 := rfl

/-- Intensive-care (ICU) population compartment `U`. -/
def icu (P : SIHURState) : ℝ := P 3

/-- Definitional unfolding of `icu`. -/
lemma icu_def (P : SIHURState) : icu P = P 3 := rfl

/-- Recovered/removed population compartment `R`. -/
def recovered (P : SIHURState) : ℝ := P 4

/-- Definitional unfolding of `recovered`. -/
lemma recovered_def (P : SIHURState) : recovered P = P 4 := rfl

@[simp] lemma susceptible_zero : susceptible 0 = 0 := rfl
@[simp] lemma infected_zero : infected 0 = 0 := rfl
@[simp] lemma hospitalized_zero : hospitalized 0 = 0 := rfl
@[simp] lemma icu_zero : icu 0 = 0 := rfl
@[simp] lemma recovered_zero : recovered 0 = 0 := rfl

@[simp] lemma susceptible_mkState (S I H U R : ℝ) : susceptible (mkState S I H U R) = S := rfl
@[simp] lemma infected_mkState (S I H U R : ℝ) : infected (mkState S I H U R) = I := rfl
@[simp] lemma hospitalized_mkState (S I H U R : ℝ) : hospitalized (mkState S I H U R) = H := rfl
@[simp] lemma icu_mkState (S I H U R : ℝ) : icu (mkState S I H U R) = U := rfl
@[simp] lemma recovered_mkState (S I H U R : ℝ) : recovered (mkState S I H U R) = R := rfl

/-- Extensionality for `SIHURState` in terms of the five compartment coordinates. -/
theorem sihurState_ext {P Q : SIHURState}
    (hS : susceptible P = susceptible Q) (hI : infected P = infected Q)
    (hH : hospitalized P = hospitalized Q) (hU : icu P = icu Q)
    (hR : recovered P = recovered Q) : P = Q := by
  ext i
  fin_cases i
  · exact hS
  · exact hI
  · exact hH
  · exact hU
  · exact hR

/-- Total human population `N(P) = S + I + H + U + R`. -/
def totalPop (P : SIHURState) : ℝ :=
  susceptible P + infected P + hospitalized P + icu P + recovered P

/-- Definitional unfolding of `totalPop`. -/
lemma totalPop_def (P : SIHURState) :
    totalPop P = susceptible P + infected P + hospitalized P + icu P + recovered P := rfl

/-- `totalPop P` equals the Finset sum `∑ i : Fin 5, P i`. -/
theorem totalPop_eq_sum (P : SIHURState) : totalPop P = ∑ i : Fin 5, P i := by
  simp only [totalPop, susceptible, infected, hospitalized, icu, recovered, Fin.sum_univ_five]

@[simp] lemma totalPop_mkState (S I H U R : ℝ) :
    totalPop (mkState S I H U R) = S + I + H + U + R := rfl

/-- Nonnegativity of `totalPop P` when `P ∈ ODE.nonnegOrthant (Fin 5)`. -/
theorem totalPop_nonneg {P : SIHURState} (hP : P ∈ ODE.nonnegOrthant (Fin 5)) :
    0 ≤ totalPop P := by
  have h0 := hP 0; have h1 := hP 1; have h2 := hP 2; have h3 := hP 3; have h4 := hP 4
  unfold totalPop susceptible infected hospitalized icu recovered; linarith

/-- Force of infection `φ(P) = β (I + q H + m U) / N(P)`. -/
noncomputable def forceOfInfection (p : SIHURParams) (P : SIHURState) : ℝ :=
  p.β * (infected P + p.q * hospitalized P + p.m * icu P) / totalPop P

/-- Definitional unfolding of `forceOfInfection`. -/
lemma forceOfInfection_def (p : SIHURParams) (P : SIHURState) :
    forceOfInfection p P = p.β * (infected P + p.q * hospitalized P + p.m * icu P) / totalPop P :=
  rfl

/-- Disease-free equilibrium point `D₀ = (Λ / μ, 0, 0, 0, 0)` (`arXiv:2208.07717v1`,
Section `\ref{sec107}`). -/
noncomputable def dfe (p : SIHURParams) : SIHURState :=
  mkState (p.Λ / p.μ) 0 0 0 0

/-- Definitional unfolding of `dfe`. -/
lemma dfe_def (p : SIHURParams) : dfe p = mkState (p.Λ / p.μ) 0 0 0 0 := rfl

@[simp] lemma susceptible_dfe (p : SIHURParams) : susceptible (dfe p) = p.Λ / p.μ := rfl
@[simp] lemma infected_dfe (p : SIHURParams) : infected (dfe p) = 0 := rfl
@[simp] lemma hospitalized_dfe (p : SIHURParams) : hospitalized (dfe p) = 0 := rfl
@[simp] lemma icu_dfe (p : SIHURParams) : icu (dfe p) = 0 := rfl
@[simp] lemma recovered_dfe (p : SIHURParams) : recovered (dfe p) = 0 := rfl

@[simp] lemma totalPop_dfe (p : SIHURParams) : totalPop (dfe p) = p.Λ / p.μ := by
  simp [dfe]

@[simp] lemma forceOfInfection_dfe (p : SIHURParams) : forceOfInfection p (dfe p) = 0 := by
  simp [forceOfInfection]

/-- Biologically feasible invariant region
`Υ = {(S, I, H, U, R) ∈ ℝ₊⁵ : S + I + H + U + R ≤ Λ / μ}` (`arXiv:2208.07717v1`,
Section `\ref{sec103}`). -/
def feasibleRegion (p : SIHURParams) : Set SIHURState :=
  {P ∈ ODE.nonnegOrthant (Fin 5) | totalPop P ≤ p.Λ / p.μ}

/-- Membership characterization for `feasibleRegion p`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {p : SIHURParams} {P : SIHURState} :
    P ∈ feasibleRegion p ↔ P ∈ ODE.nonnegOrthant (Fin 5) ∧ totalPop P ≤ p.Λ / p.μ := Iff.rfl

/-- The disease-free equilibrium `dfe p` belongs to `feasibleRegion p` when `Λ ≥ 0` and `μ > 0`. -/
theorem dfe_mem_feasibleRegion {p : SIHURParams} (hΛ : 0 ≤ p.Λ) (hμ : 0 < p.μ) :
    dfe p ∈ feasibleRegion p := by
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i
  · exact div_nonneg hΛ hμ.le
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- `feasibleRegion p` is compact in `SIHURState`. -/
theorem isCompact_feasibleRegion (p : SIHURParams) : IsCompact (feasibleRegion p) := by
  let B : ℝ := max 0 (p.Λ / p.μ)
  have hB : 0 ≤ B := le_max_left 0 _
  have hbdd : Bornology.IsBounded (feasibleRegion p) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨5 * B, fun P hP ↦ ?_⟩
    have hcoord (i : Fin 5) : ‖P i‖ ≤ B := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hP.1 i)]
      have hsum : P i ≤ totalPop P := by
        rw [totalPop_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ hP.1 j) (Finset.mem_univ i)
      exact (hsum.trans hP.2).trans (le_max_right 0 _)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 5, P i ^ 2 ≤ ∑ _ : Fin 5, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hcoord i
          rw [Real.norm_eq_abs, abs_of_nonneg (hP.1 i)] at hi
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (hP.1 i), abs_of_nonneg hB])
      _ = 5 * B ^ 2 := by simp
      _ ≤ (5 * B) ^ 2 := by nlinarith
  have hcl : IsClosed (feasibleRegion p) := by
    have htot : Continuous totalPop := by
      unfold totalPop susceptible infected hospitalized icu recovered
      exact ((((EuclideanSpace.proj (0 : Fin 5)).continuous.add
        (EuclideanSpace.proj (1 : Fin 5)).continuous).add
        (EuclideanSpace.proj (2 : Fin 5)).continuous).add
        (EuclideanSpace.proj (3 : Fin 5)).continuous).add
        (EuclideanSpace.proj (4 : Fin 5)).continuous
    exact (ODE.isClosed_nonnegOrthant (Fin 5)).inter (isClosed_le htot continuous_const)
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

/-! ### 3. Integer-Order SIHUR Vector Field and Solutions -/

/-- Right-hand side vector field of the integer-order SIHUR system (`\eqref{E099}`). -/
noncomputable def sihurField (p : SIHURParams) (P : SIHURState) : SIHURState :=
  let φ := forceOfInfection p P
  mkState
    (p.Λ - φ * susceptible P - p.μ * susceptible P)
    (φ * susceptible P - p.k₁ * infected P)
    (p.γ₁ * infected P - p.k₂ * hospitalized P)
    (p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P)
    (p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P)

/-- Definitional unfolding of `sihurField`. -/
lemma sihurField_def (p : SIHURParams) (P : SIHURState) :
    sihurField p P =
      mkState
        (p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P)
        (forceOfInfection p P * susceptible P - p.k₁ * infected P)
        (p.γ₁ * infected P - p.k₂ * hospitalized P)
        (p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P)
        (p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P) :=
  rfl

@[simp] lemma susceptible_sihurField (p : SIHURParams) (P : SIHURState) :
    susceptible (sihurField p P) =
      p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P := rfl

@[simp] lemma infected_sihurField (p : SIHURParams) (P : SIHURState) :
    infected (sihurField p P) = forceOfInfection p P * susceptible P - p.k₁ * infected P := rfl

@[simp] lemma hospitalized_sihurField (p : SIHURParams) (P : SIHURState) :
    hospitalized (sihurField p P) = p.γ₁ * infected P - p.k₂ * hospitalized P := rfl

@[simp] lemma icu_sihurField (p : SIHURParams) (P : SIHURState) :
    icu (sihurField p P) = p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P := rfl

@[simp] lemma recovered_sihurField (p : SIHURParams) (P : SIHURState) :
    recovered (sihurField p P) =
      p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P := rfl

/-- A curve `P : ℝ → SIHURState` is an integer-order SIHUR trajectory on `[0, ∞)` if it solves
`P'(t) = sihurField p (P t)` for all `t ≥ 0`. -/
def IsSIHURSolution (p : SIHURParams) (P : ℝ → SIHURState) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt P (sihurField p (P t)) t

/-- Definitional equivalence for `IsSIHURSolution`. -/
@[simp, grind =]
theorem isSIHURSolution_iff {p : SIHURParams} {P : ℝ → SIHURState} :
    IsSIHURSolution p P ↔ ∀ t ≥ (0 : ℝ), HasDerivAt P (sihurField p (P t)) t := Iff.rfl

/-- The disease-free equilibrium `dfe p` is an equilibrium point of `sihurField p` whenever
`μ ≠ 0`. -/
theorem sihurField_dfe {p : SIHURParams} (hμ : p.μ ≠ 0) : sihurField p (dfe p) = 0 := by
  apply sihurState_ext
  · simp [mul_div_cancel₀ p.Λ hμ]
  · simp
  · simp
  · simp
  · simp

/-- Uniqueness of the disease-free equilibrium: any equilibrium `P` of `sihurField p` with `I = 0`
and positive composite exit rates (`k₂ ≠ 0`, `k₃ ≠ 0`, `μ ≠ 0`) equals `dfe p`. -/
theorem eq_dfe_of_sihurField_eq_zero_of_infected_zero {p : SIHURParams} {P : SIHURState}
    (heq : sihurField p P = 0) (hI : infected P = 0)
    (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) (hμ : p.μ ≠ 0) : P = dfe p := by
  have hS0 : susceptible (sihurField p P) = 0 := by rw [heq]; rfl
  have hH0 : hospitalized (sihurField p P) = 0 := by rw [heq]; rfl
  have hU0 : icu (sihurField p P) = 0 := by rw [heq]; rfl
  have hR0 : recovered (sihurField p P) = 0 := by rw [heq]; rfl
  simp only [hospitalized_sihurField, hI, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hH0
  have hH : hospitalized P = 0 := hH0.resolve_left hk₂
  simp only [icu_sihurField, hI, hH, mul_zero, add_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hU0
  have hU : icu P = 0 := hU0.resolve_left hk₃
  simp only [recovered_sihurField, hI, hH, hU, mul_zero, add_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hR0
  have hR : recovered P = 0 := hR0.resolve_left hμ
  have hφ : forceOfInfection p P = 0 := by simp [forceOfInfection, hI, hH, hU]
  simp only [susceptible_sihurField, hφ, zero_mul, sub_zero, sub_eq_zero] at hS0
  have hS : susceptible P = p.Λ / p.μ := (eq_div_iff hμ).mpr (by linarith)
  exact sihurState_ext hS hI hH hU hR

/-! ### 4. Caputo Fractional Derivative, Mittag–Leffler Function, and Fractional SIHUR System -/

/-- Left-sided Caputo fractional derivative `${}_0^C D_t^\alpha f(t)` of order `α > 0` anchored at
`0` (`arXiv:2208.07717v1`, Equation `\eqref{E109}`), with ceiling order `ν = ⌈α⌉₊`. -/
noncomputable def caputoDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ f t else caputoDerivOrder ⌈α⌉₊ α 0 f t

/-- At non-integer orders `α ≠ ⌈α⌉₊`, `caputoDerivative α f t` equals
`MeasureTheory.caputoDerivOrder ⌈α⌉₊ α 0 f t`. -/
theorem caputoDerivative_eq_caputoDerivOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : α ≠ (⌈α⌉₊ : ℝ)) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α f t = caputoDerivOrder ⌈α⌉₊ α 0 f t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- For `0 < α < 1`, `caputoDerivative α f t` reduces to `MeasureTheory.caputoDeriv α 0 f t`. -/
theorem caputoDerivative_eq_caputoDeriv_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α f t = caputoDeriv α 0 f t := by
  have hceil : ⌈α⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by simpa using hα0, by simpa using hα1.le⟩
  have hne : α ≠ (⌈α⌉₊ : ℝ) := by rw [hceil, Nat.cast_one]; exact hα1.ne
  rw [caputoDerivative_eq_caputoDerivOrder hne, hceil, caputoDerivOrder_one]

/-- At `α = 1`, `caputoDerivative 1 f t` equals the ordinary derivative `deriv f t`. -/
@[simp]
theorem caputoDerivative_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : caputoDerivative 1 f t = deriv f t := by
  have hceil : ⌈(1 : ℝ)⌉₊ = 1 := Nat.ceil_one
  simp [caputoDerivative, hceil, iteratedDeriv_one]

/-- For every order `α > 0`, the Caputo derivative of a constant function vanishes identically. -/
@[simp]
theorem caputoDerivative_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (c : E) (t : ℝ) : caputoDerivative α (fun _ ↦ c) t = 0 := by
  have hm : 1 ≤ ⌈α⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα).ne'
  unfold caputoDerivative
  split_ifs
  · rw [iteratedDeriv_const, ite_eq_right_iff.mpr (by omega)]
  · exact caputoDerivOrder_const hm α 0 c t

/-- One-parameter Mittag–Leffler function `E_α(z) = ∑_{k=0}^∞ z^k / Γ(k α + 1)`
(`arXiv:2208.07717v1`, Section `\ref{sec105}`), backed by `Complex.mittagLefflerOne`. -/
noncomputable def mittagLefflerFunc (α : ℝ) (z : ℂ) : ℂ :=
  Complex.mittagLefflerOne α z

/-- Series expansion `E_α(z) = ∑' k : ℕ, z ^ k / Complex.Gamma (k * α + 1)` of
`mittagLefflerFunc`. -/
theorem mittagLefflerFunc_eq_tsum (α : ℝ) (z : ℂ) :
    mittagLefflerFunc α z = ∑' k : ℕ, z ^ k / Complex.Gamma ((k : ℂ) * α + 1) := by
  rw [mittagLefflerFunc, Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
  congr 1; ext k; ring_nf

/-- Real specialization `Real.mittagLefflerOne α x` satisfies `E_1(x) = Real.exp x`. -/
private lemma real_mittagLefflerOne_one (x : ℝ) : Real.mittagLefflerOne 1 x = Real.exp x :=
  Real.mittagLefflerOne_one x

/-- A curve `P : ℝ → SIHURState` solves the Caputo fractional-order SIHUR system of order `α`
(`arXiv:2208.07717v1`, Equations `\eqref{E100}`–`\eqref{E104}`) if
`caputoDerivative α P t = sihurField p (P t)` for all `t > 0`. -/
def IsFractionalSIHURSolution (p : SIHURParams) (α : ℝ) (P : ℝ → SIHURState) : Prop :=
  ∀ t > (0 : ℝ), caputoDerivative α P t = sihurField p (P t)

/-- For differentiable curves on `[0, ∞)`, the order-`1` fractional SIHUR system coincides with the
integer-order SIHUR system `\eqref{E099}` on `(0, ∞)`. -/
theorem isFractionalSIHURSolution_one_iff {p : SIHURParams} {P : ℝ → SIHURState}
    (hdiff : ∀ t > (0 : ℝ), DifferentiableAt ℝ P t) :
    IsFractionalSIHURSolution p 1 P ↔ ∀ t > (0 : ℝ), HasDerivAt P (sihurField p (P t)) t := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have h1 := h t ht
    rw [caputoDerivative_one] at h1
    exact h1 ▸ (hdiff t ht).hasDerivAt
  · rw [caputoDerivative_one, (h t ht).deriv]

/-- For every order `α > 0`, the constant trajectory `t ↦ dfe p` is a stationary solution of the
Caputo fractional-order SIHUR system whenever `μ ≠ 0`. -/
theorem isFractionalSIHURSolution_const_dfe {p : SIHURParams} {α : ℝ} (hα : 0 < α) (hμ : p.μ ≠ 0) :
    IsFractionalSIHURSolution p α (fun _ ↦ dfe p) := fun t _ ↦ by
  rw [caputoDerivative_const hα, sihurField_dfe hμ]

/-- For `0 < α < 1`, the `i`-th coordinate of `caputoDerivative α P t` equals the scalar
Caputo fractional derivative of `s ↦ P s i`. -/
theorem caputoDerivative_apply {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P : ℝ → SIHURState} {t : ℝ} (_ht : 0 < t)
    (hdiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ P s)
    (hint : RiemannLiouvilleIntegrable (1 - α) 0 (deriv P) t) (i : Fin 5) :
    (caputoDerivative α P t) i = caputoDerivative α (fun s ↦ P s i) t := by
  rw [caputoDerivative_eq_caputoDeriv_of_Ioo hα0 hα1,
    caputoDerivative_eq_caputoDeriv_of_Ioo hα0 hα1]
  exact ContinuousLinearMap.comp_caputoDeriv (EuclideanSpace.proj i) hdiff hint

/-- Componentwise characterization of `IsFractionalSIHURSolution p α P` for `0 < α < 1`
(`arXiv:2208.07717v1`, Equations `\eqref{E100}`–`\eqref{E104}`). -/
theorem isFractionalSIHURSolution_iff_components {p : SIHURParams} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {P : ℝ → SIHURState}
    (hdiff : ∀ t > (0 : ℝ), DifferentiableAt ℝ P t)
    (hint : ∀ t > (0 : ℝ), RiemannLiouvilleIntegrable (1 - α) 0 (deriv P) t) :
    IsFractionalSIHURSolution p α P ↔
      (∀ t > (0 : ℝ), caputoDerivative α (fun s ↦ susceptible (P s)) t =
        p.Λ - forceOfInfection p (P t) * susceptible (P t) - p.μ * susceptible (P t)) ∧
      (∀ t > (0 : ℝ), caputoDerivative α (fun s ↦ infected (P s)) t =
        forceOfInfection p (P t) * susceptible (P t) - p.k₁ * infected (P t)) ∧
      (∀ t > (0 : ℝ), caputoDerivative α (fun s ↦ hospitalized (P s)) t =
        p.γ₁ * infected (P t) - p.k₂ * hospitalized (P t)) ∧
      (∀ t > (0 : ℝ), caputoDerivative α (fun s ↦ icu (P s)) t =
        p.γ₂ * infected (P t) + p.τ * hospitalized (P t) - p.k₃ * icu (P t)) ∧
      (∀ t > (0 : ℝ), caputoDerivative α (fun s ↦ recovered (P s)) t =
        p.θ₁ * infected (P t) + p.θ₂ * hospitalized (P t) + p.θ₃ * icu (P t) -
          p.μ * recovered (P t)) := by
  have hcomp (t : ℝ) (ht : 0 < t) (i : Fin 5) :
      (caputoDerivative α P t) i = caputoDerivative α (fun s ↦ P s i) t :=
    caputoDerivative_apply hα0 hα1 ht (fun s hs ↦ hdiff s hs.1) (hint t ht) i
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩, fun ⟨hS, hI, hH, hU, hR⟩ t ht ↦ ?_⟩
  · have ht' : caputoDerivative α (fun s ↦ susceptible (P s)) t =
        susceptible (sihurField p (P t)) :=
      (hcomp t ht 0).symm.trans (congrArg susceptible (h t ht))
    rwa [susceptible_sihurField] at ht'
  · have ht' : caputoDerivative α (fun s ↦ infected (P s)) t =
        infected (sihurField p (P t)) :=
      (hcomp t ht 1).symm.trans (congrArg infected (h t ht))
    rwa [infected_sihurField] at ht'
  · have ht' : caputoDerivative α (fun s ↦ hospitalized (P s)) t =
        hospitalized (sihurField p (P t)) :=
      (hcomp t ht 2).symm.trans (congrArg hospitalized (h t ht))
    rwa [hospitalized_sihurField] at ht'
  · have ht' : caputoDerivative α (fun s ↦ icu (P s)) t =
        icu (sihurField p (P t)) :=
      (hcomp t ht 3).symm.trans (congrArg icu (h t ht))
    rwa [icu_sihurField] at ht'
  · have ht' : caputoDerivative α (fun s ↦ recovered (P s)) t =
        recovered (sihurField p (P t)) :=
      (hcomp t ht 4).symm.trans (congrArg recovered (h t ht))
    rwa [recovered_sihurField] at ht'
  · apply sihurState_ext
    · rw [susceptible_sihurField]; exact (hcomp t ht 0).trans (hS t ht)
    · rw [infected_sihurField]; exact (hcomp t ht 1).trans (hI t ht)
    · rw [hospitalized_sihurField]; exact (hcomp t ht 2).trans (hH t ht)
    · rw [icu_sihurField]; exact (hcomp t ht 3).trans (hU t ht)
    · rw [recovered_sihurField]; exact (hcomp t ht 4).trans (hR t ht)

/-- Order-`1` left limit of the Caputo fractional derivative on a real Banach space: for `t > 0`
and `deriv f` continuous on `[0, t]`, `caputoDerivative α f t → deriv f t` as `α → 1⁻`. -/
theorem tendsto_caputoDerivative_nhdsLT_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 < t) {f : ℝ → E} (hf : ContinuousOn (deriv f) (Icc 0 t)) :
    Tendsto (fun α ↦ caputoDerivative α f t) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f t)) := by
  refine (tendsto_caputoDeriv_nhdsLT_one ht hf).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  exact (caputoDerivative_eq_caputoDeriv_of_Ioo hα.1 hα.2 f t).symm

/-- Every canonical `ODE.IsCaputoSolutionOn` trajectory of `sihurField p` on `[0, ∞)` of order
`0 < α < 1` satisfies `IsFractionalSIHURSolution p α P`. -/
theorem isFractionalSIHURSolution_of_isCaputoSolutionOn {p : SIHURParams} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {Ω : Set SIHURState} {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hsol : ODE.IsCaputoSolutionOn α 0 (Ici 0) Ω (sihurField p) P₀ P) :
    IsFractionalSIHURSolution p α P := fun t ht ↦ by
  rw [caputoDerivative_eq_caputoDeriv_of_Ioo hα0 hα1, hsol.caputoDeriv_eq t ht.le ht]

/-- The integer-order SIHUR vector field `sihurField p` is locally Lipschitz on the positive
total-population half-space `{P : SIHURState | 0 < totalPop P}`. -/
theorem locallyLipschitzOn_sihurField (p : SIHURParams) :
    LocallyLipschitzOn {P : SIHURState | 0 < totalPop P} (sihurField p) := by
  let Ω : Set SIHURState := {P : SIHURState | 0 < totalPop P}
  have hlin : IsLinearMap ℝ totalPop :=
    { map_add := fun P Q ↦ by
        simp only [totalPop, susceptible, infected, hospitalized, icu, recovered, PiLp.add_apply]
        ring
      map_smul := fun c P ↦ by
        simp only [totalPop, susceptible, infected, hospitalized, icu, recovered, PiLp.smul_apply,
          smul_eq_mul]
        ring }
  have hconv : Convex ℝ Ω := convex_halfSpace_gt hlin 0
  have hcoord (i : Fin 5) : ContDiff ℝ 1 (fun P : SIHURState ↦ P i) := by
    exact ContinuousLinearMap.contDiff (EuclideanSpace.proj i : SIHURState →L[ℝ] ℝ)
  have hS : ContDiff ℝ 1 susceptible := hcoord 0
  have hI : ContDiff ℝ 1 infected := hcoord 1
  have hH : ContDiff ℝ 1 hospitalized := hcoord 2
  have hU : ContDiff ℝ 1 icu := hcoord 3
  have hR : ContDiff ℝ 1 recovered := hcoord 4
  have hN : ContDiff ℝ 1 totalPop := (((hS.add hI).add hH).add hU).add hR
  have hnum : ContDiff ℝ 1 (fun P ↦ p.β * (infected P + p.q * hospitalized P + p.m * icu P)) :=
    contDiff_const.mul ((hI.add (contDiff_const.mul hH)).add (contDiff_const.mul hU))
  have hφ : ContDiffOn ℝ 1 (forceOfInfection p) Ω :=
    hnum.contDiffOn.div hN.contDiffOn fun P hP ↦ ne_of_gt hP
  have hf₀ : ContDiffOn ℝ 1
      (fun P ↦ p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P) Ω :=
    (contDiff_const.contDiffOn.sub (hφ.mul hS.contDiffOn)).sub (contDiff_const.mul hS).contDiffOn
  have hf₁ : ContDiffOn ℝ 1
      (fun P ↦ forceOfInfection p P * susceptible P - p.k₁ * infected P) Ω :=
    (hφ.mul hS.contDiffOn).sub (contDiff_const.mul hI).contDiffOn
  have hf₂ : ContDiff ℝ 1 (fun P ↦ p.γ₁ * infected P - p.k₂ * hospitalized P) :=
    (contDiff_const.mul hI).sub (contDiff_const.mul hH)
  have hf₃ : ContDiff ℝ 1
      (fun P ↦ p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P) :=
    ((contDiff_const.mul hI).add (contDiff_const.mul hH)).sub (contDiff_const.mul hU)
  have hf₄ : ContDiff ℝ 1
      (fun P ↦ p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P) :=
    (((contDiff_const.mul hI).add (contDiff_const.mul hH)).add (contDiff_const.mul hU)).sub
      (contDiff_const.mul hR)
  let L : (Fin 5 → ℝ) →L[ℝ] SIHURState :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap
  let g : SIHURState → (Fin 5 → ℝ) := fun P ↦
    ![p.Λ - forceOfInfection p P * susceptible P - p.μ * susceptible P,
      forceOfInfection p P * susceptible P - p.k₁ * infected P,
      p.γ₁ * infected P - p.k₂ * hospitalized P,
      p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P,
      p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P]
  have hg : ContDiffOn ℝ 1 g Ω := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [g] using hf₀
    · simpa [g] using hf₁
    · simpa [g] using hf₂.contDiffOn
    · simpa [g] using hf₃.contDiffOn
    · simpa [g] using hf₄.contDiffOn
  have hsihur : ContDiffOn ℝ 1 (sihurField p) Ω := L.contDiff.comp_contDiffOn hg
  exact hsihur.locallyLipschitzOn hconv

/-- Uniqueness of canonical Caputo solutions to the SIHUR fractional system in the positive
total-population half-space `{X : SIHURState | 0 < totalPop X}` for `0 < α < 1`. -/
theorem eqOn_of_isCaputoSolutionOn {p : SIHURParams} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P₀ : SIHURState} {P Q : ℝ → SIHURState}
    (hP : ODE.IsCaputoSolutionOn α 0 (Ici 0) {X : SIHURState | 0 < totalPop X}
      (sihurField p) P₀ P)
    (hQ : ODE.IsCaputoSolutionOn α 0 (Ici 0) {X : SIHURState | 0 < totalPop X}
      (sihurField p) P₀ Q) :
    EqOn P Q (Ici 0) :=
  hP.eqOn hα0 hα1 (locallyLipschitzOn_sihurField p) hQ self_mem_Ici Subset.rfl

end Papers.arxiv_2208_07717
