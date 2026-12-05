module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08736.Defs
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# ODE Predicates, Control Reformulation, Planning Solutions, and Section 7 Conditions

This module defines the Carathéodory ODE predicates, the regret functional and optimal control
problem (`sys:control`), classical and minimal-regret planning solutions, and the Section 7
uniqueness conditions `(U1)–(U3)` from `PPMarkovMFG_a_arxiv.tex`
(`arXiv:2204.08736`).

## Main declarations

- `Papers.«arxiv-2204.08736».FiniteStateMFG.IsKolmogorovSolution`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsBellmanSolution`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsLinearKolmogorovSolution`
- `Papers.«arxiv-2204.08736».FiniteStateMFG.regretFunctional`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsReachable`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsAdmissibleControlTuple`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsOptimalControlTuple`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsBoundedOptimalControlTuple`
- `Papers.«arxiv-2204.08736».FiniteStateMFG.IsClassicalSolution`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsClassicalSolutionWith`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.classicalSolutionSet`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsMinimalRegretSolution`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.minimalRegretSolutionSet`
- `Papers.«arxiv-2204.08736».FiniteStateMFG.IsStateIndependentQ`,
  `Papers.«arxiv-2204.08736».FiniteStateMFG.IsSeparablePayoff`,
  `Papers.«arxiv-2204.08736».IsLasryLionsMonotone`,
  `Papers.«arxiv-2204.08736».IsStrictLasryLionsMonotone`,
  `Papers.«arxiv-2204.08736».hamiltonian0`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736`):
- Definition `\ref{def:planning_classical}`, `\ref{cond:reacability}`:
  `FiniteStateMFG.IsClassicalSolution`, `FiniteStateMFG.classicalSolutionSet`,
  `FiniteStateMFG.IsReachable`
- `\eqref{functional:J_control}`–`\eqref{sys:control}`, `\eqref{eq:Kolmogorov_linear_nu}`:
  `FiniteStateMFG.regretFunctional`, `FiniteStateMFG.IsLinearKolmogorovSolution`,
  `FiniteStateMFG.IsAdmissibleControlTuple`, `FiniteStateMFG.IsOptimalControlTuple`
- Definition `\ref{def:planning_generalized}`:
  `FiniteStateMFG.IsBoundedOptimalControlTuple`, `FiniteStateMFG.IsMinimalRegretSolution`,
  `FiniteStateMFG.minimalRegretSolutionSet`
- Section `\ref{sect:uniqueness}` `(U1)–(U3)`: `FiniteStateMFG.IsStateIndependentQ`,
  `FiniteStateMFG.IsSeparablePayoff`, `IsLasryLionsMonotone`, `IsStrictLasryLionsMonotone`,
  `hamiltonian0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. ODEs, Planning Solutions, Control Reformulation, and Regret (`§3`, `§5`, `§6`) -/

namespace FiniteStateMFG

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U]

/-- Forward Kolmogorov Carathéodory ODE `dm/dt = m(t) 𝒬(t, m(t), ν(t))`, `m(0) = m₀` on
`[0, T]`. -/
def IsKolmogorovSolution (G : FiniteStateMFG T U d) (m₀ : Convexity.StdSimplex ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) 0 T ∧
    m 0 = m₀ ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      HasDerivAt (fun s ↦ (⇑(m s).weights : Fin d → ℝ))
        ((⇑(m t).weights) ᵥ* G.relaxedQ t (m t) (ν t)) t

@[simp]
theorem isKolmogorovSolution_iff (G : FiniteStateMFG T U d)
    {m₀ : Convexity.StdSimplex ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} :
    G.IsKolmogorovSolution m₀ ν m ↔
      AbsolutelyContinuousOnInterval (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) 0 T ∧
        m 0 = m₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ (⇑(m s).weights : Fin d → ℝ))
            ((⇑(m t).weights) ᵥ* G.relaxedQ t (m t) (ν t)) t := Iff.rfl

/-- Backward Bellman ODE `dφ/dt = -H(t, m(t), φ(t))` on `[0, T]`. -/
def IsBellmanSolution (G : FiniteStateMFG T U d)
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ : ℝ → Fin d → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 T ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t

@[simp]
theorem isBellmanSolution_iff (G : FiniteStateMFG T U d)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ : ℝ → Fin d → ℝ} :
    G.IsBellmanSolution m φ ↔
      AbsolutelyContinuousOnInterval φ 0 T ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t := Iff.rfl

/-- Linear forward Kolmogorov ODE `dμ/dt = μ(t) 𝒬(t, m(t), ν(t))`, `μ(0) = μ₀` on `[0, T]` for
the representative player's state distribution (`\eqref{eq:Kolmogorov_linear_nu}`). -/
def IsLinearKolmogorovSolution (G : FiniteStateMFG T U d)
    (μ₀ : Convexity.StdSimplex ℝ (Fin d)) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (ν : ℝ → Fin d → ProbabilityMeasure U) (μ : ℝ → Fin d → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval μ 0 T ∧
    μ 0 = ⇑μ₀.weights ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      HasDerivAt μ (μ t ᵥ* G.relaxedQ t (m t) (ν t)) t

@[simp]
theorem isLinearKolmogorovSolution_iff (G : FiniteStateMFG T U d)
    {μ₀ : Convexity.StdSimplex ℝ (Fin d)} {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} {μ : ℝ → Fin d → ℝ} :
    G.IsLinearKolmogorovSolution μ₀ m ν μ ↔
      AbsolutelyContinuousOnInterval μ 0 T ∧
        μ 0 = ⇑μ₀.weights ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          HasDerivAt μ (μ t ᵥ* G.relaxedQ t (m t) (ν t)) t := Iff.rfl

/-- Weighted regret objective
`J(m, φ, μ, ν) = μ₀·φ(0) - μ(T)·φ(T) - ∫_0^T μ(t)·g(t,m(t),ν(t)) dt`
(`\eqref{functional:J_control}`). -/
def regretFunctional (G : FiniteStateMFG T U d) (T_end : ℝ)
    (μ₀ : Convexity.StdSimplex ℝ (Fin d)) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (φ μ : ℝ → Fin d → ℝ) (ν : ℝ → Fin d → ProbabilityMeasure U) : ℝ :=
  (⇑μ₀.weights) ⬝ᵥ φ 0 - μ T_end ⬝ᵥ φ T_end -
    ∫ t in (0 : ℝ)..T_end, μ t ⬝ᵥ G.relaxedG t (m t) (ν t)

theorem regretFunctional_def (G : FiniteStateMFG T U d) (T_end : ℝ)
    (μ₀ : Convexity.StdSimplex ℝ (Fin d)) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (φ μ : ℝ → Fin d → ℝ) (ν : ℝ → Fin d → ProbabilityMeasure U) :
    G.regretFunctional T_end μ₀ m φ μ ν =
      (⇑μ₀.weights) ⬝ᵥ φ 0 - μ T_end ⬝ᵥ φ T_end -
        ∫ t in (0 : ℝ)..T_end, μ t ⬝ᵥ G.relaxedG t (m t) (ν t) := by
  rw [regretFunctional]

section Solutions

variable [Nonempty U] [BorelSpace U]

/-- Reachability condition `(C4)`: there exists a randomized feedback strategy steering `m₀` to
`m_T` along the Kolmogorov ODE. -/
def IsReachable (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) : Prop :=
  ∃ (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)),
    G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT

@[simp]
theorem isReachable_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) :
    G.IsReachable hT m₀ mT ↔
      ∃ (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)),
        G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT := Iff.rfl

/-- Admissible 4-tuple `(m, φ, μ, η)` satisfying the mixed ODE/boundary constraints
`\eqref{sys:control}`. -/
def IsAdmissibleControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) : Prop :=
  G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
    G.IsBellmanSolution m φ ∧ G.IsLinearKolmogorovSolution μ₀ m η.kernel μ

@[simp]
theorem isAdmissibleControlTuple_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) :
    G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ↔
      G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
        G.IsBellmanSolution m φ ∧ G.IsLinearKolmogorovSolution μ₀ m η.kernel μ := Iff.rfl

/-- Unconstrained optimal 4-tuple minimizing `J` subject to `\eqref{sys:control}`
(Theorem `\ref{th:equivalent}`). -/
def IsOptimalControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) : Prop :=
  G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ∧
    ∀ (m' : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ' μ' : ℝ → Fin d → ℝ)
      (η' : YoungStrategy T hT U d),
      G.IsAdmissibleControlTuple hT m₀ mT μ₀ m' φ' μ' η' →
      G.regretFunctional T μ₀ m φ μ η.kernel ≤ G.regretFunctional T μ₀ m' φ' μ' η'.kernel

/-- Optimal 4-tuple minimizing `J` subject to `\eqref{sys:control}` and `‖φ(T)‖ ≤ α`
(Definition `\ref{def:planning_generalized}`(i)). -/
def IsBoundedOptimalControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (α : ℝ)
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) : Prop :=
  G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ∧ ‖φ T‖ ≤ α ∧
    ∀ (m' : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ' μ' : ℝ → Fin d → ℝ)
      (η' : YoungStrategy T hT U d),
      G.IsAdmissibleControlTuple hT m₀ mT μ₀ m' φ' μ' η' →
      ‖φ' T‖ ≤ α →
      G.regretFunctional T μ₀ m φ μ η.kernel ≤ G.regretFunctional T μ₀ m' φ' μ' η'.kernel

/-- Classical solution of the planning problem (Definition `\ref{def:planning_classical}`):
`η` admits `(m, φ)` solving the Kolmogorov and Bellman ODEs with boundary conditions `m(0)=m₀`,
`m(T)=m_T` and a.e. `ArgMax` optimality. -/
def IsClassicalSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) : Prop :=
  ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ : ℝ → Fin d → ℝ),
    G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
      G.IsBellmanSolution m φ ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), G.IsOptimalControl t (m t) (φ t) (η.kernel t)

/-- Classical solution of the planning problem together with an explicit witness pair `(m, φ)`
("`m` and `φ` correspond to `η`", Section 3 / Proposition `\ref{prop:uniqueness}`). -/
def IsClassicalSolutionWith (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d))
    (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (φ : ℝ → Fin d → ℝ) : Prop :=
  G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
    G.IsBellmanSolution m φ ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), G.IsOptimalControl t (m t) (φ t) (η.kernel t)

@[simp]
theorem isClassicalSolution_iff_exists_with (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    G.IsClassicalSolution hT m₀ mT η ↔
      ∃ m φ, G.IsClassicalSolutionWith hT m₀ mT η m φ := Iff.rfl

/-- The set `𝐂` of classical solutions of the planning problem. -/
def classicalSolutionSet (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) : Set (YoungStrategy T hT U d) :=
  { η | G.IsClassicalSolution hT m₀ mT η }

@[simp]
theorem mem_classicalSolutionSet_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    η ∈ G.classicalSolutionSet hT m₀ mT ↔ G.IsClassicalSolution hT m₀ mT η := Iff.rfl

/-- `μ₀`-minimal regret solution of the planning problem
(Definition `\ref{def:planning_generalized}`): limit of strategies solving the `α_n`-bounded
regret optimal control problem as `α_n ↑ +∞`. -/
def IsMinimalRegretSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (γ : YoungStrategy T hT U d) : Prop :=
  ∃ (α : ℕ → ℝ) (m : ℕ → ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℕ → ℝ → Fin d → ℝ)
    (η : ℕ → YoungStrategy T hT U d),
    (∀ n, G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ (α n) (m n) (φ n) (μ n) (η n)) ∧
      StrictMono α ∧ Filter.Tendsto α Filter.atTop Filter.atTop ∧
      Filter.Tendsto η Filter.atTop (𝓝 γ)

/-- The set `μ₀-𝐌𝐑` of `μ₀`-minimal regret solutions of the planning problem. -/
def minimalRegretSolutionSet (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) : Set (YoungStrategy T hT U d) :=
  { γ | G.IsMinimalRegretSolution hT m₀ mT μ₀ γ }

@[simp]
theorem mem_minimalRegretSolutionSet_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (γ : YoungStrategy T hT U d) :
    γ ∈ G.minimalRegretSolutionSet hT m₀ mT μ₀ ↔
      G.IsMinimalRegretSolution hT m₀ mT μ₀ γ := Iff.rfl

end Solutions

/-! ### 2. Section 7 Uniqueness Conditions `(U1)–(U3)` -/

/-- Condition `(U1)`: transition rates `Q(t, m, u)` do not depend on `m ∈ Σ^d` for `t ∈ [0, T]`. -/
def IsStateIndependentQ (G : FiniteStateMFG T U d) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
    G.Q t m₁ u = G.Q t m₂ u

/-- Condition `(U2)`: running payoff decomposes separably as `g(t, m, u) = g⁰(t, u) + g¹(t, m)`
on `[0, T] × Σ^d × U`. -/
def IsSeparablePayoff (G : FiniteStateMFG T U d)
    (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
    G.g t m u = g₀ t u + g₁ t m

end FiniteStateMFG

section UniquenessConditions

/-- Nonstrict Lasry–Lions monotonicity `\eqref{cond:uni:inequalities:nonstrict_Lasry_lions}` for
`g¹` on `[0, T] × Σ^d`. -/
def IsLasryLionsMonotone {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d),
    (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) ≤ 0

/-- Strict Lasry–Lions monotonicity `(U3)(i)` `\eqref{cond:uni:monotonicity}` for `g¹` on
`[0, T] × Σ^d`. -/
def IsStrictLasryLionsMonotone {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), m₁ ≠ m₂ →
    (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) < 0

/-- Reduced Hamiltonian `H⁰_i(t, φ) = max_{u ∈ U} [∑_j Q_{ij}(t, u) φ_j + g⁰_i(t, u)]` appearing
in condition `(U3)(ii)`. -/
def hamiltonian0 {U : Type*} {d : ℕ} (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ)
    (g₀ : ℝ → U → Fin d → ℝ) (t : ℝ) (i : Fin d) (φ : Fin d → ℝ) : ℝ :=
  sSup (Set.range fun u : U ↦ (∑ j : Fin d, Q₀ t u i j * φ j) + g₀ t u i)

theorem hamiltonian0_def {U : Type*} {d : ℕ} (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ)
    (g₀ : ℝ → U → Fin d → ℝ) (t : ℝ) (i : Fin d) (φ : Fin d → ℝ) :
    hamiltonian0 Q₀ g₀ t i φ =
      sSup (Set.range fun u : U ↦ (∑ j : Fin d, Q₀ t u i j * φ j) + g₀ t u i) := by
  rw [hamiltonian0]

end UniquenessConditions

end

end Papers.arxiv_2204_08736
