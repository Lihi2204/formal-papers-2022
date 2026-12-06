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
problem (Eq. (22)), classical and minimal-regret planning solutions, and the Section 7
uniqueness conditions `(U1)–(U3)` from `PPMarkovMFG_a_arxiv.tex`
(`arXiv:2204.08736v1`).

## Main declarations

- `Papers.arxiv_2204_08736.FiniteStateMFG.IsKolmogorovSolution`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsBellmanSolution`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsLinearKolmogorovSolution`
- `Papers.arxiv_2204_08736.FiniteStateMFG.regretFunctional`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsReachable`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsAdmissibleControlTuple`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsOptimalControlTuple`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsBoundedOptimalControlTuple`
- `Papers.arxiv_2204_08736.FiniteStateMFG.IsClassicalSolution`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsClassicalSolutionWith`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.classicalSolutionSet`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsMinimalRegretSolution`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.minimalRegretSolutionSet`
- `Papers.arxiv_2204_08736.FiniteStateMFG.IsStateIndependentQ`,
  `Papers.arxiv_2204_08736.FiniteStateMFG.IsSeparablePayoff`,
  `Papers.arxiv_2204_08736.IsLasryLionsMonotone`,
  `Papers.arxiv_2204_08736.IsStrictLasryLionsMonotone`,
  `Papers.arxiv_2204_08736.hamiltonian0`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`):
- `Definition 3.2`, `(C4)` (`PPMarkovMFG_a_arxiv.tex:322-350`):
  `FiniteStateMFG.IsClassicalSolution`, `FiniteStateMFG.classicalSolutionSet`,
  `FiniteStateMFG.IsReachable`
- `Eqs. (21)–(22)`, `Eq. (19)` (`PPMarkovMFG_a_arxiv.tex:443-472`):
  `FiniteStateMFG.regretFunctional`, `FiniteStateMFG.IsLinearKolmogorovSolution`,
  `FiniteStateMFG.IsAdmissibleControlTuple`, `FiniteStateMFG.IsOptimalControlTuple`
- `Definition 6.1` (`PPMarkovMFG_a_arxiv.tex:565-573`):
  `FiniteStateMFG.IsBoundedOptimalControlTuple`, `FiniteStateMFG.IsMinimalRegretSolution`,
  `FiniteStateMFG.minimalRegretSolutionSet`
- `Section 7` `(U1)–(U3)` (`PPMarkovMFG_a_arxiv.tex:662-679`): `FiniteStateMFG.IsStateIndependentQ`,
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
@[nolint defsWithUnderscore]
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
            ((⇑(m t).weights) ᵥ* G.relaxedQ t (m t) (ν t)) t := by
  show G.IsKolmogorovSolution m₀ ν m ↔ _; rw [IsKolmogorovSolution]

/-- Backward Bellman ODE `dφ/dt = -H(t, m(t), φ(t))` on `[0, T]`. -/
@[nolint defsWithUnderscore]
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
          HasDerivAt φ (-G.hamiltonian t (m t) (φ t)) t := by
  show G.IsBellmanSolution m φ ↔ _; rw [IsBellmanSolution]

/-- Linear forward Kolmogorov ODE `dμ/dt = μ(t) 𝒬(t, m(t), ν(t))`, `μ(0) = μ₀` on `[0, T]` for
the representative player's state distribution (`Eq. (19)`). -/
@[nolint defsWithUnderscore]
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
          HasDerivAt μ (μ t ᵥ* G.relaxedQ t (m t) (ν t)) t := by
  show G.IsLinearKolmogorovSolution μ₀ m ν μ ↔ _; rw [IsLinearKolmogorovSolution]

/-- Weighted regret objective
`J(m, φ, μ, ν) = μ₀·φ(0) - μ(T)·φ(T) - ∫_0^T μ(t)·g(t,m(t),ν(t)) dt`
(`Eq. (21)`). -/
@[nolint defsWithUnderscore]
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
@[nolint defsWithUnderscore]
def IsReachable (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) : Prop :=
  ∃ (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)),
    G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT

@[simp]
theorem isReachable_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) :
    G.IsReachable hT m₀ mT ↔
      ∃ (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)),
        G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT := by
  show G.IsReachable hT m₀ mT ↔ _; rw [IsReachable]

/-- Admissible 4-tuple `(m, φ, μ, η)` satisfying the mixed ODE/boundary constraints
(`Eq. (22)`). -/
@[nolint defsWithUnderscore]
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
        G.IsBellmanSolution m φ ∧ G.IsLinearKolmogorovSolution μ₀ m η.kernel μ := by
  show G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ↔ _; rw [IsAdmissibleControlTuple]

/-- Unconstrained optimal 4-tuple minimizing `J` subject to `Eq. (22)`
(Theorem 5.1, `PPMarkovMFG_a_arxiv.tex:454-473`). -/
@[nolint defsWithUnderscore]
def IsOptimalControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) : Prop :=
  G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ∧
    ∀ (m' : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ' μ' : ℝ → Fin d → ℝ)
      (η' : YoungStrategy T hT U d),
      G.IsAdmissibleControlTuple hT m₀ mT μ₀ m' φ' μ' η' →
      G.regretFunctional T μ₀ m φ μ η.kernel ≤ G.regretFunctional T μ₀ m' φ' μ' η'.kernel

theorem isOptimalControlTuple_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) :
    G.IsOptimalControlTuple hT m₀ mT μ₀ m φ μ η ↔
      G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ∧
        ∀ (m' : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ' μ' : ℝ → Fin d → ℝ)
          (η' : YoungStrategy T hT U d),
          G.IsAdmissibleControlTuple hT m₀ mT μ₀ m' φ' μ' η' →
          G.regretFunctional T μ₀ m φ μ η.kernel ≤
            G.regretFunctional T μ₀ m' φ' μ' η'.kernel := by
  show G.IsOptimalControlTuple hT m₀ mT μ₀ m φ μ η ↔ _; rw [IsOptimalControlTuple]

/-- Optimal 4-tuple minimizing `J` subject to `Eq. (22)` and `‖φ(T)‖ ≤ α`
(Definition 6.1(i), `PPMarkovMFG_a_arxiv.tex:568`), fixing Lean's canonical `Pi.norm` (`ℓ^∞`)
for `‖φ(T)‖`. -/
@[nolint defsWithUnderscore]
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

theorem isBoundedOptimalControlTuple_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (α : ℝ)
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
    (η : YoungStrategy T hT U d) :
    G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ α m φ μ η ↔
      G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η ∧ ‖φ T‖ ≤ α ∧
        ∀ (m' : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ' μ' : ℝ → Fin d → ℝ)
          (η' : YoungStrategy T hT U d),
          G.IsAdmissibleControlTuple hT m₀ mT μ₀ m' φ' μ' η' →
          ‖φ' T‖ ≤ α →
          G.regretFunctional T μ₀ m φ μ η.kernel ≤
            G.regretFunctional T μ₀ m' φ' μ' η'.kernel := by
  show G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ α m φ μ η ↔ _
  rw [IsBoundedOptimalControlTuple]

/-- Classical solution of the planning problem (Definition 3.2, `PPMarkovMFG_a_arxiv.tex:322-340`):
`η` admits `(m, φ)` solving the Kolmogorov and Bellman ODEs with boundary conditions `m(0)=m₀`,
`m(T)=m_T` and Lebesgue-a.e. `ArgMax` optimality on `(0, T]` (matching Carathéodory ODEs,
Young-measure disintegration `η.kernel`, and Theorem 5.1). -/
@[nolint defsWithUnderscore]
def IsClassicalSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) : Prop :=
  ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ : ℝ → Fin d → ℝ),
    G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
      G.IsBellmanSolution m φ ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), G.IsOptimalControl t (m t) (φ t) (η.kernel t)

theorem isClassicalSolution_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    G.IsClassicalSolution hT m₀ mT η ↔
      ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ : ℝ → Fin d → ℝ),
        G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
          G.IsBellmanSolution m φ ∧
          ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
            G.IsOptimalControl t (m t) (φ t) (η.kernel t) := by
  show G.IsClassicalSolution hT m₀ mT η ↔ _; rw [IsClassicalSolution]

/-- Classical solution of the planning problem together with an explicit witness pair `(m, φ)`
("`m` and `φ` correspond to `η`", Section 3 / Proposition 7.1), with
Lebesgue-a.e. `ArgMax` optimality on `(0, T]`. -/
@[nolint defsWithUnderscore]
def IsClassicalSolutionWith (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d))
    (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (φ : ℝ → Fin d → ℝ) : Prop :=
  G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
    G.IsBellmanSolution m φ ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), G.IsOptimalControl t (m t) (φ t) (η.kernel t)

theorem isClassicalSolutionWith_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d))
    (η : YoungStrategy T hT U d) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
    (φ : ℝ → Fin d → ℝ) :
    G.IsClassicalSolutionWith hT m₀ mT η m φ ↔
      G.IsKolmogorovSolution m₀ η.kernel m ∧ m T = mT ∧
        G.IsBellmanSolution m φ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
          G.IsOptimalControl t (m t) (φ t) (η.kernel t) := by
  show G.IsClassicalSolutionWith hT m₀ mT η m φ ↔ _; rw [IsClassicalSolutionWith]

@[simp]
theorem isClassicalSolution_iff_exists_with (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    G.IsClassicalSolution hT m₀ mT η ↔
      ∃ m φ, G.IsClassicalSolutionWith hT m₀ mT η m φ := by
  show G.IsClassicalSolution hT m₀ mT η ↔ _
  simp only [IsClassicalSolution, IsClassicalSolutionWith]

/-- The set `𝐂` of classical solutions of the planning problem. -/
@[nolint defsWithUnderscore]
def classicalSolutionSet (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) : Set (YoungStrategy T hT U d) :=
  { η | G.IsClassicalSolution hT m₀ mT η }

@[simp]
theorem mem_classicalSolutionSet_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    η ∈ G.classicalSolutionSet hT m₀ mT ↔ G.IsClassicalSolution hT m₀ mT η := by
  show η ∈ G.classicalSolutionSet hT m₀ mT ↔ _; rw [classicalSolutionSet]; rfl

/-- `μ₀`-minimal regret solution of the planning problem
(Definition 6.1, `PPMarkovMFG_a_arxiv.tex:565-573`): limit of strategies solving the `α_n`-bounded
regret optimal control problem as `α_n ↑ +∞`. -/
@[nolint defsWithUnderscore]
def IsMinimalRegretSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (γ : YoungStrategy T hT U d) : Prop :=
  ∃ (α : ℕ → ℝ) (m : ℕ → ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℕ → ℝ → Fin d → ℝ)
    (η : ℕ → YoungStrategy T hT U d),
    (∀ n, G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ (α n) (m n) (φ n) (μ n) (η n)) ∧
      StrictMono α ∧ Filter.Tendsto α Filter.atTop Filter.atTop ∧
      Filter.Tendsto η Filter.atTop (𝓝 γ)

theorem isMinimalRegretSolution_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (γ : YoungStrategy T hT U d) :
    G.IsMinimalRegretSolution hT m₀ mT μ₀ γ ↔
      ∃ (α : ℕ → ℝ) (m : ℕ → ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℕ → ℝ → Fin d → ℝ)
        (η : ℕ → YoungStrategy T hT U d),
        (∀ n, G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ (α n) (m n) (φ n) (μ n) (η n)) ∧
          StrictMono α ∧ Filter.Tendsto α Filter.atTop Filter.atTop ∧
          Filter.Tendsto η Filter.atTop (𝓝 γ) := by
  show G.IsMinimalRegretSolution hT m₀ mT μ₀ γ ↔ _; rw [IsMinimalRegretSolution]

/-- The set `μ₀-𝐌𝐑` of `μ₀`-minimal regret solutions of the planning problem. -/
@[nolint defsWithUnderscore]
def minimalRegretSolutionSet (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) : Set (YoungStrategy T hT U d) :=
  { γ | G.IsMinimalRegretSolution hT m₀ mT μ₀ γ }

@[simp]
theorem mem_minimalRegretSolutionSet_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (γ : YoungStrategy T hT U d) :
    γ ∈ G.minimalRegretSolutionSet hT m₀ mT μ₀ ↔
      G.IsMinimalRegretSolution hT m₀ mT μ₀ γ := by
  show γ ∈ G.minimalRegretSolutionSet hT m₀ mT μ₀ ↔ _; rw [minimalRegretSolutionSet]; rfl

end Solutions

/-! ### 2. Section 7 Uniqueness Conditions `(U1)–(U3)` -/

/-- Condition `(U1)`: transition rates `Q(t, m, u)` do not depend on `m ∈ Σ^d` for `t ∈ [0, T]`. -/
@[nolint defsWithUnderscore]
def IsStateIndependentQ (G : FiniteStateMFG T U d) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
    G.Q t m₁ u = G.Q t m₂ u

theorem isStateIndependentQ_iff (G : FiniteStateMFG T U d) :
    G.IsStateIndependentQ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
        G.Q t m₁ u = G.Q t m₂ u := by
  show G.IsStateIndependentQ ↔ _; rw [IsStateIndependentQ]

/-- Condition `(U2)`: running payoff decomposes separably as `g(t, m, u) = g⁰(t, u) + g¹(t, m)`
on `[0, T] × Σ^d × U`. -/
@[nolint defsWithUnderscore]
def IsSeparablePayoff (G : FiniteStateMFG T U d)
    (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
    G.g t m u = g₀ t u + g₁ t m

theorem isSeparablePayoff_iff (G : FiniteStateMFG T U d)
    (g₀ : ℝ → U → Fin d → ℝ) (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) :
    G.IsSeparablePayoff g₀ g₁ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
        G.g t m u = g₀ t u + g₁ t m := by
  show G.IsSeparablePayoff g₀ g₁ ↔ _; rw [IsSeparablePayoff]

end FiniteStateMFG

section UniquenessConditions

/-- Nonstrict Lasry–Lions monotonicity (`Eq. (29)`) for `g¹` on `[0, T] × Σ^d`. -/
@[nolint defsWithUnderscore]
def IsLasryLionsMonotone {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d),
    (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) ≤ 0

theorem isLasryLionsMonotone_iff {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) :
    IsLasryLionsMonotone T g₁ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d),
        (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) ≤ 0 := by
  rw [IsLasryLionsMonotone]

/-- Strict Lasry–Lions monotonicity `(U3)(i)` (`Eq. (28)`) for `g¹` on `[0, T] × Σ^d`. -/
@[nolint defsWithUnderscore]
def IsStrictLasryLionsMonotone {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), m₁ ≠ m₂ →
    (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) < 0

theorem isStrictLasryLionsMonotone_iff {d : ℕ} (T : ℝ)
    (g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ) :
    IsStrictLasryLionsMonotone T g₁ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d), m₁ ≠ m₂ →
        (⇑m₁.weights - ⇑m₂.weights) ⬝ᵥ (g₁ t m₁ - g₁ t m₂) < 0 := by
  rw [IsStrictLasryLionsMonotone]

/-- Reduced Hamiltonian `H⁰_i(t, φ) = max_{u ∈ U} [∑_j Q_{ij}(t, u) φ_j + g⁰_i(t, u)]` appearing
in condition `(U3)(ii)`. -/
@[nolint defsWithUnderscore]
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
