module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Prey-Predator
   models on graphs", arXiv:2210.04507, https://arxiv.org/abs/2210.04507. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04507.GraphCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousOn

import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Invariant-Rectangle Bounds, Solution Predicates, and Parabolic Comparison Principles

This module formalizes under standard Lean axioms the invariant-rectangle bound constants
`(M₁, M₂)` and `(M₃, M₄)`, solution predicates for the whole-graph and subgraph Neumann
Lotka-Volterra prey-predator systems, and abstract finite-state parabolic comparison,
global existence/uniqueness, and positivity-propagation lemmas.

## Main declarations

- **Invariant-rectangle bounds**: `wholePreyBound`, `wholePredBound`, `neumannPreyBound`,
  `neumannPredBound`, together with `_def`, `_pos`, `le_*`, and `div_le_*` API lemmas.
- **Solution predicates**: `IsWholeGraphSolution`, `IsNeumannSolution`, and
  `IsNeumannInteriorSolution`, along with `IsNeumannSolution.toInterior`,
  `isNeumannSolution_of_interior_of_compat`, and
  `normalDeriv_init_eq_zero_of_isNeumannSolution`.
- **Abstract finite-state parabolic theory**: `AbstractParabolicSol`,
  `abstractParabolic_bounds`, `abstractParabolic_existsUnique_and_bounds`, and
  `scalar_pos_of_reflTransGen`.

## Source correspondence

- Yuanyang Hu and Chengxia Lei, *Prey-Predator models on graphs*, `arXiv:2210.04507`:
  - Introduction and Section 2: coupled upper/lower solution rectangle bounds `(M₁, M₂)` and
    `(M₃, M₄)`, global existence, uniqueness, and positivity propagation on finite graphs and
    subgraphs (`\ref{thm20221014}` and `\ref{thm20221014-1}`).

## Formalization Notes

- For the subgraph Neumann problem (`\eqref{n}`), the homogeneous boundary condition
  `(∂u / ∂_Ω n)(z, t) = 0` for `t > 0` and `z ∈ ∂Ω` uniquely determines `u(z, t)` as the
  harmonic boundary extension of `u(·, t)|_Ω`. Consequently, global continuity up to `t = 0` on
  all of `barΩ` (`IsNeumannSolution`) holds if and only if `(u₀, v₀)` satisfies the Neumann
  compatibility condition `normalDeriv G Ω w μ u₀ z = 0` and `normalDeriv G Ω w μ v₀ z = 0` on
  `∂Ω`, while arbitrary nonnegative initial data admit a unique interior-continuous solution
  (`IsNeumannInteriorSolution`).
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

open scoped Topology NNReal

/-! ### Invariant-Rectangle Bound Constants -/

section Bounds

variable {V : Type*}

/-- Upper bound `M₁ = max (max_V u₀) (a₁ / b₁)` for the whole-graph prey population. -/
noncomputable def wholePreyBound (a₁ b₁ : ℝ) (u₀ : V → ℝ) : ℝ :=
  sSup (insert (a₁ / b₁) (Set.range u₀))

/-- Unfolding formula for `wholePreyBound`. -/
theorem wholePreyBound_def (a₁ b₁ : ℝ) (u₀ : V → ℝ) :
    wholePreyBound a₁ b₁ u₀ = sSup (insert (a₁ / b₁) (Set.range u₀)) := rfl

private lemma bddAbove_insert_range {α : Type*} [Finite α] (r : ℝ) (f : α → ℝ) :
    BddAbove (insert r (Set.range f)) :=
  (Set.finite_range f).bddAbove.insert r

/-- Every initial prey value is bounded above by `wholePreyBound`. -/
theorem le_wholePreyBound [Finite V] (a₁ b₁ : ℝ) (u₀ : V → ℝ) (x : V) :
    u₀ x ≤ wholePreyBound a₁ b₁ u₀ :=
  le_csSup (bddAbove_insert_range (a₁ / b₁) u₀) (Set.mem_insert_of_mem _ ⟨x, rfl⟩)

/-- Carrying-capacity ratio `a₁ / b₁` is bounded above by `wholePreyBound`. -/
theorem div_le_wholePreyBound [Finite V] (a₁ b₁ : ℝ) (u₀ : V → ℝ) :
    a₁ / b₁ ≤ wholePreyBound a₁ b₁ u₀ :=
  le_csSup (bddAbove_insert_range (a₁ / b₁) u₀) (Set.mem_insert _ _)

/-- Upper-bound characterization for `wholePreyBound`. -/
theorem wholePreyBound_le {a₁ b₁ C : ℝ} {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, u₀ x ≤ C) (hdiv : a₁ / b₁ ≤ C) :
    wholePreyBound a₁ b₁ u₀ ≤ C := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro y (rfl | ⟨x, rfl⟩)
  · exact hdiv
  · exact hu₀ x

/-- Positivity of `wholePreyBound` when `a₁ > 0` and `b₁ > 0`. -/
theorem wholePreyBound_pos [Finite V] {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (u₀ : V → ℝ) :
    0 < wholePreyBound a₁ b₁ u₀ :=
  lt_of_lt_of_le (div_pos ha₁ hb₁) (div_le_wholePreyBound a₁ b₁ u₀)

/-- Upper bound `M₂ = max ((a₂ + b₂ * M₁) / c₂) (max_V v₀)` for the whole-graph predator. -/
noncomputable def wholePredBound (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : V → ℝ) : ℝ :=
  sSup (insert ((a₂ + b₂ * wholePreyBound a₁ b₁ u₀) / c₂) (Set.range v₀))

/-- Unfolding formula for `wholePredBound`. -/
theorem wholePredBound_def (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : V → ℝ) :
    wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ =
      sSup (insert ((a₂ + b₂ * wholePreyBound a₁ b₁ u₀) / c₂) (Set.range v₀)) := rfl

/-- Every initial predator value is bounded above by `wholePredBound`. -/
theorem le_wholePredBound [Finite V] (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : V → ℝ) (x : V) :
    v₀ x ≤ wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ :=
  le_csSup (bddAbove_insert_range _ v₀) (Set.mem_insert_of_mem _ ⟨x, rfl⟩)

/-- Predator equilibrium ratio `(a₂ + b₂ * M₁) / c₂` is bounded above by `wholePredBound`. -/
theorem div_le_wholePredBound [Finite V] (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : V → ℝ) :
    (a₂ + b₂ * wholePreyBound a₁ b₁ u₀) / c₂ ≤ wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ :=
  le_csSup (bddAbove_insert_range _ v₀) (Set.mem_insert _ _)

/-- Upper-bound characterization for `wholePredBound`. -/
theorem wholePredBound_le {a₁ a₂ b₁ b₂ c₂ C : ℝ} {u₀ v₀ : V → ℝ}
    (hv₀ : ∀ x : V, v₀ x ≤ C)
    (hdiv : (a₂ + b₂ * wholePreyBound a₁ b₁ u₀) / c₂ ≤ C) :
    wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ ≤ C := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro y (rfl | ⟨x, rfl⟩)
  · exact hdiv
  · exact hv₀ x

/-- Positivity of `wholePredBound` for positive parameters. -/
theorem wholePredBound_pos [Finite V] {a₁ a₂ b₁ b₂ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂)
    (u₀ v₀ : V → ℝ) :
    0 < wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ := by
  have hM₁ : 0 < wholePreyBound a₁ b₁ u₀ := wholePreyBound_pos ha₁ hb₁ u₀
  have hdiv : 0 < (a₂ + b₂ * wholePreyBound a₁ b₁ u₀) / c₂ := by positivity
  exact lt_of_lt_of_le hdiv (div_le_wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)

variable {G : SimpleGraph V} {Ω : Set V}

/-- Upper bound `M₃ = max (max_{barΩ} u₀) (a₁ / b₁)` for the Neumann prey population. -/
noncomputable def neumannPreyBound (a₁ b₁ : ℝ) (u₀ : closureVertices G Ω → ℝ) : ℝ :=
  sSup (insert (a₁ / b₁) (Set.range u₀))

/-- Unfolding formula for `neumannPreyBound`. -/
theorem neumannPreyBound_def (a₁ b₁ : ℝ) (u₀ : closureVertices G Ω → ℝ) :
    neumannPreyBound a₁ b₁ u₀ = sSup (insert (a₁ / b₁) (Set.range u₀)) := rfl

/-- Every initial Neumann prey value on `barΩ` is bounded above by `neumannPreyBound`. -/
theorem le_neumannPreyBound [Finite V] (a₁ b₁ : ℝ) (u₀ : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) :
    u₀ x ≤ neumannPreyBound a₁ b₁ u₀ :=
  le_csSup (bddAbove_insert_range (a₁ / b₁) u₀) (Set.mem_insert_of_mem _ ⟨x, rfl⟩)

/-- Carrying-capacity ratio `a₁ / b₁` is bounded above by `neumannPreyBound`. -/
theorem div_le_neumannPreyBound [Finite V] (a₁ b₁ : ℝ) (u₀ : closureVertices G Ω → ℝ) :
    a₁ / b₁ ≤ neumannPreyBound a₁ b₁ u₀ :=
  le_csSup (bddAbove_insert_range (a₁ / b₁) u₀) (Set.mem_insert _ _)

/-- Upper-bound characterization for `neumannPreyBound`. -/
theorem neumannPreyBound_le {a₁ b₁ C : ℝ} {u₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, u₀ x ≤ C) (hdiv : a₁ / b₁ ≤ C) :
    neumannPreyBound a₁ b₁ u₀ ≤ C :=
  wholePreyBound_le hu₀ hdiv

/-- Positivity of `neumannPreyBound` when `a₁ > 0` and `b₁ > 0`. -/
theorem neumannPreyBound_pos [Finite V] {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (u₀ : closureVertices G Ω → ℝ) :
    0 < neumannPreyBound a₁ b₁ u₀ :=
  wholePreyBound_pos ha₁ hb₁ u₀

/-- Upper bound `M₄ = max ((a₂ + b₂ * M₃) / c₂) (max_{barΩ} v₀)` for the Neumann predator. -/
noncomputable def neumannPredBound (a₁ a₂ b₁ b₂ c₂ : ℝ)
    (u₀ v₀ : closureVertices G Ω → ℝ) : ℝ :=
  sSup (insert ((a₂ + b₂ * neumannPreyBound a₁ b₁ u₀) / c₂) (Set.range v₀))

/-- Unfolding formula for `neumannPredBound`. -/
theorem neumannPredBound_def (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : closureVertices G Ω → ℝ) :
    neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ =
      sSup (insert ((a₂ + b₂ * neumannPreyBound a₁ b₁ u₀) / c₂) (Set.range v₀)) := rfl

/-- Every initial Neumann predator value on `barΩ` is bounded above by `neumannPredBound`. -/
theorem le_neumannPredBound [Finite V] (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : closureVertices G Ω → ℝ)
    (x : closureVertices G Ω) :
    v₀ x ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ :=
  le_csSup (bddAbove_insert_range _ v₀) (Set.mem_insert_of_mem _ ⟨x, rfl⟩)

/-- Predator equilibrium ratio `(a₂ + b₂ * M₃) / c₂` is bounded above by `neumannPredBound`. -/
theorem div_le_neumannPredBound [Finite V] (a₁ a₂ b₁ b₂ c₂ : ℝ) (u₀ v₀ : closureVertices G Ω → ℝ) :
    (a₂ + b₂ * neumannPreyBound a₁ b₁ u₀) / c₂ ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ :=
  le_csSup (bddAbove_insert_range _ v₀) (Set.mem_insert _ _)

/-- Upper-bound characterization for `neumannPredBound`. -/
theorem neumannPredBound_le {a₁ a₂ b₁ b₂ c₂ C : ℝ} {u₀ v₀ : closureVertices G Ω → ℝ}
    (hv₀ : ∀ x : closureVertices G Ω, v₀ x ≤ C)
    (hdiv : (a₂ + b₂ * neumannPreyBound a₁ b₁ u₀) / c₂ ≤ C) :
    neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ ≤ C :=
  wholePredBound_le hv₀ hdiv

/-- Positivity of `neumannPredBound` for positive parameters. -/
theorem neumannPredBound_pos [Finite V] {a₁ a₂ b₁ b₂ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂)
    (u₀ v₀ : closureVertices G Ω → ℝ) :
    0 < neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ :=
  wholePredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀

end Bounds

/-! ### Parabolic Solution Predicates -/

section Solutions

variable {V : Type*} [Finite V]

/-- Solution predicate for the whole-graph diffusive Lotka-Volterra prey-predator system on
`V × [0, ∞)` with initial data `(u₀, v₀)`. -/
structure IsWholeGraphSolution (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u₀ v₀ : V → ℝ) (u₁ u₂ : ℝ → V → ℝ) : Prop where
  /-- Continuity of the prey trajectory in time on `[0, ∞)` at every vertex. -/
  continuousOn_prey : ∀ x : V, ContinuousOn (fun t ↦ u₁ t x) (Set.Ici 0)
  /-- Continuity of the predator trajectory in time on `[0, ∞)` at every vertex. -/
  continuousOn_pred : ∀ x : V, ContinuousOn (fun t ↦ u₂ t x) (Set.Ici 0)
  /-- Prey reaction-diffusion differential equation for `t > 0` and `x ∈ V`. -/
  hasDerivAt_prey : ∀ t > 0, ∀ x : V, HasDerivAt (fun s ↦ u₁ s x)
    (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) t
  /-- Predator reaction-diffusion differential equation for `t > 0` and `x ∈ V`. -/
  hasDerivAt_pred : ∀ t > 0, ∀ x : V, HasDerivAt (fun s ↦ u₂ s x)
    (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)) t
  /-- Prey initial condition at `t = 0`. -/
  init_prey : ∀ x : V, u₁ 0 x = u₀ x
  /-- Predator initial condition at `t = 0`. -/
  init_pred : ∀ x : V, u₂ 0 x = v₀ x

/-- Solution predicate for the subgraph Neumann diffusive Lotka-Volterra system on
`closureVertices G Ω × [0, ∞)` requiring continuity up to `t = 0` on all of `barΩ`. -/
structure IsNeumannSolution (G : SimpleGraph V) (Ω : Set V) (w : V → V → ℝ) (μ : V → ℝ)
    (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u₀ v₀ : closureVertices G Ω → ℝ)
    (u₃ u₄ : ℝ → closureVertices G Ω → ℝ) : Prop where
  /-- Continuity of the prey trajectory in time on `[0, ∞)` at every vertex of `barΩ`. -/
  continuousOn_prey : ∀ x : closureVertices G Ω, ContinuousOn (fun t ↦ u₃ t x) (Set.Ici 0)
  /-- Continuity of the predator trajectory in time on `[0, ∞)` at every vertex of `barΩ`. -/
  continuousOn_pred : ∀ x : closureVertices G Ω, ContinuousOn (fun t ↦ u₄ t x) (Set.Ici 0)
  /-- Prey reaction-diffusion equation on the interior `Ω` for `t > 0`. -/
  hasDerivAt_prey : ∀ t > 0, ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    HasDerivAt (fun s ↦ u₃ s x)
      (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x +
        u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) t
  /-- Predator reaction-diffusion equation on the interior `Ω` for `t > 0`. -/
  hasDerivAt_pred : ∀ t > 0, ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    HasDerivAt (fun s ↦ u₄ s x)
      (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x +
        u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) t
  /-- Prey initial condition on `barΩ` at `t = 0`. -/
  init_prey : ∀ x : closureVertices G Ω, u₃ 0 x = u₀ x
  /-- Predator initial condition on `barΩ` at `t = 0`. -/
  init_pred : ∀ x : closureVertices G Ω, u₄ 0 x = v₀ x
  /-- Homogeneous Neumann boundary condition for the prey on `∂Ω` for `t > 0`. -/
  neumann_prey : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
    normalDeriv G Ω w μ (u₃ t) z = 0
  /-- Homogeneous Neumann boundary condition for the predator on `∂Ω` for `t > 0`. -/
  neumann_pred : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
    normalDeriv G Ω w μ (u₄ t) z = 0

/-- Interior-continuous solution predicate for the subgraph Neumann diffusive Lotka-Volterra
system, requiring continuity up to `t = 0` on `Ω` and allowing arbitrary initial data on `∂Ω`. -/
structure IsNeumannInteriorSolution (G : SimpleGraph V) (Ω : Set V) (w : V → V → ℝ)
    (μ : V → ℝ) (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u₀ v₀ : closureVertices G Ω → ℝ)
    (u₃ u₄ : ℝ → closureVertices G Ω → ℝ) : Prop where
  /-- Continuity of the prey trajectory in time on `[0, ∞)` at every interior vertex `x ∈ Ω`. -/
  continuousOn_prey : ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    ContinuousOn (fun t ↦ u₃ t x) (Set.Ici 0)
  /-- Continuity of the predator trajectory in time on `[0, ∞)` at every interior vertex `x ∈ Ω`. -/
  continuousOn_pred : ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    ContinuousOn (fun t ↦ u₄ t x) (Set.Ici 0)
  /-- Prey reaction-diffusion equation on the interior `Ω` for `t > 0`. -/
  hasDerivAt_prey : ∀ t > 0, ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    HasDerivAt (fun s ↦ u₃ s x)
      (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x +
        u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) t
  /-- Predator reaction-diffusion equation on the interior `Ω` for `t > 0`. -/
  hasDerivAt_pred : ∀ t > 0, ∀ x : closureVertices G Ω, x.1 ∈ Ω →
    HasDerivAt (fun s ↦ u₄ s x)
      (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x +
        u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) t
  /-- Prey initial condition on `barΩ` at `t = 0`. -/
  init_prey : ∀ x : closureVertices G Ω, u₃ 0 x = u₀ x
  /-- Predator initial condition on `barΩ` at `t = 0`. -/
  init_pred : ∀ x : closureVertices G Ω, u₄ 0 x = v₀ x
  /-- Homogeneous Neumann boundary condition for the prey on `∂Ω` for `t > 0`. -/
  neumann_prey : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
    normalDeriv G Ω w μ (u₃ t) z = 0
  /-- Homogeneous Neumann boundary condition for the predator on `∂Ω` for `t > 0`. -/
  neumann_pred : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
    normalDeriv G Ω w μ (u₄ t) z = 0

/-- Every globally continuous Neumann solution restricts to an interior-continuous Neumann
solution. -/
theorem IsNeumannSolution.toInterior {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ}
    {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u₀ v₀ : closureVertices G Ω → ℝ}
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (h : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄ where
  continuousOn_prey x _ := h.continuousOn_prey x
  continuousOn_pred x _ := h.continuousOn_pred x
  hasDerivAt_prey := h.hasDerivAt_prey
  hasDerivAt_pred := h.hasDerivAt_pred
  init_prey := h.init_prey
  init_pred := h.init_pred
  neumann_prey := h.neumann_prey
  neumann_pred := h.neumann_pred

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_boundaryExtension {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {u : ℝ → Ω → ℝ} {s : Set ℝ}
    (hu : ∀ y : Ω, ContinuousOn (fun t ↦ u t y) s) (x : closureVertices G Ω) :
    ContinuousOn (fun t ↦ boundaryExtension G Ω w (u t) x) s := by
  by_cases hx : x.1 ∈ Ω
  · have heq : (fun t ↦ boundaryExtension G Ω w (u t) x) = fun t ↦ u t ⟨x.1, hx⟩ := by
      ext t; exact boundaryExtension_interior G Ω w (u t) x hx
    rw [heq]; exact hu ⟨x.1, hx⟩
  · classical
    obtain ⟨_⟩ := nonempty_fintype V
    have heq : (fun t ↦ boundaryExtension G Ω w (u t) x) =
        fun t ↦ (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1)⁻¹ *
          ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1 * u t y := by
      ext t; exact boundaryExtension_boundary_eq_sum G Ω w (u t) x hx
    rw [heq]
    exact ContinuousOn.mul continuousOn_const
      (continuousOn_sum_finset _ fun y _ ↦ ContinuousOn.mul continuousOn_const (hu y))

private lemma continuousOn_boundary_of_interior {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hμ : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0)
    {u₀ : closureVertices G Ω → ℝ} {u : ℝ → closureVertices G Ω → ℝ}
    (hcont : ∀ x : closureVertices G Ω, x.1 ∈ Ω → ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hinit : ∀ x : closureVertices G Ω, u 0 x = u₀ x)
    (hneu : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ (u t) z = 0)
    (hcompat : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u₀ z = 0)
    (x : closureVertices G Ω) :
    ContinuousOn (fun t ↦ u t x) (Set.Ici 0) := by
  have heq : Set.EqOn (fun t ↦ u t x)
      (fun t ↦ boundaryExtension G Ω w (fun y : Ω ↦ u t ⟨y.1, Or.inl y.2⟩) x)
      (Set.Ici 0) := by
    intro t ht
    have hut : u t = boundaryExtension G Ω w (fun y : Ω ↦ u t ⟨y.1, Or.inl y.2⟩) := by
      rw [← eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ (u t)]
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · intro z hz; rw [funext hinit]; exact hcompat z hz
      · exact hneu t ht_pos
    exact congrFun hut x
  exact ContinuousOn.congr
    (continuousOn_boundaryExtension (fun y ↦ hcont ⟨y.1, Or.inl y.2⟩ y.2) x) heq

/-- An interior-continuous Neumann solution whose initial data `(u₀, v₀)` have vanishing outward
normal derivatives on `∂Ω` is continuous up to `t = 0` on all of `barΩ`. -/
theorem isNeumannSolution_of_interior_of_compat {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    {u₀ v₀ : closureVertices G Ω → ℝ} {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hμ : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0)
    (hcompat_prey : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u₀ z = 0)
    (hcompat_pred : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ v₀ z = 0)
    (h : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄ where
  continuousOn_prey :=
    continuousOn_boundary_of_interior hw hμ h.continuousOn_prey h.init_prey h.neumann_prey
      hcompat_prey
  continuousOn_pred :=
    continuousOn_boundary_of_interior hw hμ h.continuousOn_pred h.init_pred h.neumann_pred
      hcompat_pred
  hasDerivAt_prey := h.hasDerivAt_prey
  hasDerivAt_pred := h.hasDerivAt_pred
  init_prey := h.init_prey
  init_pred := h.init_pred
  neumann_prey := h.neumann_prey
  neumann_pred := h.neumann_pred

private lemma normalDeriv_init_eq_zero_aux {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} {u₀ : closureVertices G Ω → ℝ}
    {u : ℝ → closureVertices G Ω → ℝ}
    (hcont : ∀ x : closureVertices G Ω, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hinit : ∀ x : closureVertices G Ω, u 0 x = u₀ x)
    (hneu : ∀ t > 0, ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ (u t) z = 0)
    (z : closureVertices G Ω) (hz : z.1 ∈ vertexBoundary G Ω) :
    normalDeriv G Ω w μ u₀ z = 0 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  have hcont_nd : ContinuousOn (fun t ↦ normalDeriv G Ω w μ (u t) z) (Set.Ici 0) := by
    have heq : (fun t ↦ normalDeriv G Ω w μ (u t) z) =
        fun t ↦ ∑ y ∈ Finset.univ.filter (fun y : closureVertices G Ω ↦ y.1 ∈ Ω ∧ G.Adj z.1 y.1),
          (u t z - u t y) * (w z.1 y.1 / μ z.1) := by
      ext t; exact normalDeriv_eq_sum G Ω w μ (u t) z
    rw [heq]
    exact continuousOn_sum_finset _ fun y _ ↦ ((hcont z).sub (hcont y)).mul continuousOn_const
  have hcwa : ContinuousWithinAt (fun t ↦ normalDeriv G Ω w μ (u t) z) (Set.Ioi 0) 0 :=
    (hcont_nd 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hev : ∀ t ∈ Set.Ioi (0 : ℝ), normalDeriv G Ω w μ (u t) z = 0 :=
    fun t ht ↦ hneu t ht z hz
  have hval : normalDeriv G Ω w μ (u 0) z = 0 :=
    tendsto_nhds_unique (hcwa.tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin hev))
      tendsto_const_nhds
  rwa [funext hinit] at hval

/-- Any globally continuous Neumann solution necessarily has compatible initial data with
vanishing outward normal derivatives on `∂Ω`. -/
theorem normalDeriv_init_eq_zero_of_isNeumannSolution {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    {u₀ v₀ : closureVertices G Ω → ℝ} {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (h : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄)
    (z : closureVertices G Ω) (hz : z.1 ∈ vertexBoundary G Ω) :
    normalDeriv G Ω w μ u₀ z = 0 ∧ normalDeriv G Ω w μ v₀ z = 0 :=
  ⟨normalDeriv_init_eq_zero_aux h.continuousOn_prey h.init_prey h.neumann_prey z hz,
   normalDeriv_init_eq_zero_aux h.continuousOn_pred h.init_pred h.neumann_pred z hz⟩

end Solutions

/-! ### Abstract Clamped ODE, Extremum Principle, and Positivity Propagation -/

section AbstractParabolic

/-- Auxiliary clamp onto `[0, M]` used to construct globally Lipschitz modified reactions. -/
noncomputable def clampBound (M r : ℝ) : ℝ := max 0 (min M r)

lemma zero_le_clampBound (M r : ℝ) : 0 ≤ clampBound M r :=
  le_max_left 0 (min M r)

lemma clampBound_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : clampBound M r ≤ M :=
  max_le hM (min_le_left M r)

lemma clampBound_eq_self {M r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    clampBound M r = r := by
  rw [clampBound, min_eq_right hrM, max_eq_right hr0]

private lemma abs_min_sub_min_le (M r₁ r₂ : ℝ) :
    |min M r₁ - min M r₂| ≤ |r₁ - r₂| := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, add_min, le_min_iff]
    exact ⟨(min_le_left M r₁).trans (le_add_of_nonneg_of_le (abs_nonneg _) le_rfl),
      (min_le_right M r₁).trans (by linarith [le_abs_self (r₁ - r₂)])⟩
  · rw [sub_le_iff_le_add, add_min, le_min_iff]
    exact ⟨(min_le_left M r₂).trans (le_add_of_nonneg_of_le (abs_nonneg _) le_rfl),
      (min_le_right M r₂).trans (by linarith [neg_le_abs (r₁ - r₂)])⟩

private lemma abs_max_sub_max_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine max_le (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left 0 b)) ?_
    have hb : b ≤ max 0 b := le_max_right 0 b
    linarith [le_abs_self (a - b)]
  · rw [sub_le_iff_le_add]
    refine max_le (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_left 0 a)) ?_
    have ha : a ≤ max 0 a := le_max_right 0 a
    linarith [neg_le_abs (a - b)]

private lemma abs_clampBound_sub_le (M r₁ r₂ : ℝ) :
    |clampBound M r₁ - clampBound M r₂| ≤ |r₁ - r₂| :=
  (abs_max_sub_max_le _ _).trans (abs_min_sub_min_le M r₁ r₂)

private lemma linearMap_lipschitz {S : Type*} [Fintype S] (L : (S → ℝ) →ₗ[ℝ] (S → ℝ)) :
    ∃ K : ℝ≥0, LipschitzWith K L := by
  classical
  refine ⟨Finset.univ.sup (fun x : S ↦ ∑ y : S, ‖L (Pi.single y (1 : ℝ)) x‖₊), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  have huv : u - v = ∑ y : S, (u - v) y • Pi.single y (1 : ℝ) := by
    ext z; simp [Finset.sum_apply, Pi.single_apply]
  have hLuv : L (u - v) x = ∑ y : S, (u - v) y * L (Pi.single y (1 : ℝ)) x := by
    conv_lhs => rw [huv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hLuv]
  calc
    ‖∑ y : S, (u - v) y * L (Pi.single y (1 : ℝ)) x‖
      ≤ ∑ y : S, ‖(u - v) y * L (Pi.single y (1 : ℝ)) x‖ := norm_sum_le _ _
    _ = ∑ y : S, ‖(u - v) y‖ * ‖L (Pi.single y (1 : ℝ)) x‖ := by
        refine Finset.sum_congr rfl fun y _ ↦ norm_mul _ _
    _ ≤ ∑ y : S, ‖u - v‖ * ‖L (Pi.single y (1 : ℝ)) x‖ := by
        refine Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm (u - v) y) (norm_nonneg _)
    _ = (∑ y : S, ‖L (Pi.single y (1 : ℝ)) x‖) * ‖u - v‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ ((Finset.univ.sup (fun x' : S ↦ ∑ y : S, ‖L (Pi.single y (1 : ℝ)) x'‖₊) : ℝ≥0) : ℝ) *
          ‖u - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : (∑ y : S, ‖L (Pi.single y (1 : ℝ)) x‖₊) ≤
            Finset.univ.sup (fun x' : S ↦ ∑ y : S, ‖L (Pi.single y (1 : ℝ)) x'‖₊) :=
          Finset.le_sup (f := fun x' : S ↦ ∑ y : S, ‖L (Pi.single y (1 : ℝ)) x'‖₊)
            (Finset.mem_univ x)
        have hcoe : ((∑ y : S, ‖L (Pi.single y (1 : ℝ)) x‖₊ : ℝ≥0) : ℝ) ≤
            ((Finset.univ.sup (fun x' : S ↦ ∑ y : S, ‖L (Pi.single y (1 : ℝ)) x'‖₊) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr hle
        simpa [NNReal.coe_sum, coe_nnNorm] using hcoe

private noncomputable def clampedReactionPrey (a₁ b₁ c₁ M₁ M₂ u v : ℝ) : ℝ :=
  clampBound M₁ u * (a₁ - b₁ * clampBound M₁ u - c₁ * clampBound M₂ v)

private noncomputable def clampedReactionPred (a₂ b₂ c₂ M₁ M₂ u v : ℝ) : ℝ :=
  clampBound M₂ v * (a₂ + b₂ * clampBound M₁ u - c₂ * clampBound M₂ v)

private noncomputable def clampedField {S : Type*} (L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ : ℝ) (p : (S → ℝ) × (S → ℝ)) : (S → ℝ) × (S → ℝ) :=
  (fun x ↦ d₁ * L₁ p.1 x + clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (p.1 x) (p.2 x),
   fun x ↦ d₂ * L₂ p.2 x + clampedReactionPred a₂ b₂ c₂ M₁ M₂ (p.1 x) (p.2 x))

private lemma abs_clampedReactionPrey_sub_le {a₁ b₁ c₁ M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (u₁ u₂ v₁ v₂ : ℝ) :
    |clampedReactionPrey a₁ b₁ c₁ M₁ M₂ u₁ v₁ - clampedReactionPrey a₁ b₁ c₁ M₁ M₂ u₂ v₂| ≤
      (|a₁| + 2 * |b₁| * M₁ + |c₁| * M₂) * |u₁ - u₂| + (|c₁| * M₁) * |v₁ - v₂| := by
  set tu₁ := clampBound M₁ u₁
  set tu₂ := clampBound M₁ u₂
  set tv₁ := clampBound M₂ v₁
  set tv₂ := clampBound M₂ v₂
  have htu₁_nn : 0 ≤ tu₁ := zero_le_clampBound M₁ u₁
  have htu₂_nn : 0 ≤ tu₂ := zero_le_clampBound M₁ u₂
  have htv₁_nn : 0 ≤ tv₁ := zero_le_clampBound M₂ v₁
  have htu₁_le : tu₁ ≤ M₁ := clampBound_le hM₁ u₁
  have htu₂_le : tu₂ ≤ M₁ := clampBound_le hM₁ u₂
  have htv₁_le : tv₁ ≤ M₂ := clampBound_le hM₂ v₁
  have hdu : |tu₁ - tu₂| ≤ |u₁ - u₂| := abs_clampBound_sub_le M₁ u₁ u₂
  have hdv : |tv₁ - tv₂| ≤ |v₁ - v₂| := abs_clampBound_sub_le M₂ v₁ v₂
  have hdiff : clampedReactionPrey a₁ b₁ c₁ M₁ M₂ u₁ v₁ -
      clampedReactionPrey a₁ b₁ c₁ M₁ M₂ u₂ v₂ =
      (tu₁ - tu₂) * (a₁ - b₁ * tu₁ - c₁ * tv₁) +
        tu₂ * (-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂)) := by
    simp only [clampedReactionPrey, tu₁, tu₂, tv₁, tv₂]; ring
  have hterm1 : |a₁ - b₁ * tu₁ - c₁ * tv₁| ≤ |a₁| + |b₁| * M₁ + |c₁| * M₂ := by
    calc |a₁ - b₁ * tu₁ - c₁ * tv₁|
      _ ≤ |a₁ - b₁ * tu₁| + |c₁ * tv₁| := abs_sub _ _
      _ ≤ (|a₁| + |b₁ * tu₁|) + |c₁ * tv₁| := add_le_add (abs_sub _ _) le_rfl
      _ = |a₁| + |b₁| * |tu₁| + |c₁| * |tv₁| := by rw [abs_mul, abs_mul]
      _ ≤ |a₁| + |b₁| * M₁ + |c₁| * M₂ := by
        rw [abs_of_nonneg htu₁_nn, abs_of_nonneg htv₁_nn]
        gcongr
  have hterm2 : |-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂)| ≤
      |b₁| * |u₁ - u₂| + |c₁| * |v₁ - v₂| := by
    calc |-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂)|
      _ ≤ |-b₁ * (tu₁ - tu₂)| + |c₁ * (tv₁ - tv₂)| := abs_sub _ _
      _ = |b₁| * |tu₁ - tu₂| + |c₁| * |tv₁ - tv₂| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |b₁| * |u₁ - u₂| + |c₁| * |v₁ - v₂| := by gcongr
  rw [hdiff]
  calc |(tu₁ - tu₂) * (a₁ - b₁ * tu₁ - c₁ * tv₁) +
        tu₂ * (-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂))|
    _ ≤ |(tu₁ - tu₂) * (a₁ - b₁ * tu₁ - c₁ * tv₁)| +
        |tu₂ * (-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂))| := abs_add_le _ _
    _ = |tu₁ - tu₂| * |a₁ - b₁ * tu₁ - c₁ * tv₁| +
        |tu₂| * |-b₁ * (tu₁ - tu₂) - c₁ * (tv₁ - tv₂)| := by rw [abs_mul, abs_mul]
    _ ≤ |u₁ - u₂| * (|a₁| + |b₁| * M₁ + |c₁| * M₂) +
        M₁ * (|b₁| * |u₁ - u₂| + |c₁| * |v₁ - v₂|) := by
      rw [abs_of_nonneg htu₂_nn]
      gcongr
    _ = (|a₁| + 2 * |b₁| * M₁ + |c₁| * M₂) * |u₁ - u₂| + (|c₁| * M₁) * |v₁ - v₂| := by ring

private lemma abs_clampedReactionPred_sub_le {a₂ b₂ c₂ M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (u₁ u₂ v₁ v₂ : ℝ) :
    |clampedReactionPred a₂ b₂ c₂ M₁ M₂ u₁ v₁ - clampedReactionPred a₂ b₂ c₂ M₁ M₂ u₂ v₂| ≤
      (|b₂| * M₂) * |u₁ - u₂| + (|a₂| + |b₂| * M₁ + 2 * |c₂| * M₂) * |v₁ - v₂| := by
  set tu₁ := clampBound M₁ u₁
  set tu₂ := clampBound M₁ u₂
  set tv₁ := clampBound M₂ v₁
  set tv₂ := clampBound M₂ v₂
  have htu₁_nn : 0 ≤ tu₁ := zero_le_clampBound M₁ u₁
  have htv₁_nn : 0 ≤ tv₁ := zero_le_clampBound M₂ v₁
  have htv₂_nn : 0 ≤ tv₂ := zero_le_clampBound M₂ v₂
  have htu₁_le : tu₁ ≤ M₁ := clampBound_le hM₁ u₁
  have htv₁_le : tv₁ ≤ M₂ := clampBound_le hM₂ v₁
  have htv₂_le : tv₂ ≤ M₂ := clampBound_le hM₂ v₂
  have hdu : |tu₁ - tu₂| ≤ |u₁ - u₂| := abs_clampBound_sub_le M₁ u₁ u₂
  have hdv : |tv₁ - tv₂| ≤ |v₁ - v₂| := abs_clampBound_sub_le M₂ v₁ v₂
  have hdiff : clampedReactionPred a₂ b₂ c₂ M₁ M₂ u₁ v₁ -
      clampedReactionPred a₂ b₂ c₂ M₁ M₂ u₂ v₂ =
      (tv₁ - tv₂) * (a₂ + b₂ * tu₁ - c₂ * tv₁) +
        tv₂ * (b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂)) := by
    simp only [clampedReactionPred, tu₁, tu₂, tv₁, tv₂]; ring
  have hterm1 : |a₂ + b₂ * tu₁ - c₂ * tv₁| ≤ |a₂| + |b₂| * M₁ + |c₂| * M₂ := by
    calc |a₂ + b₂ * tu₁ - c₂ * tv₁|
      _ ≤ |a₂ + b₂ * tu₁| + |c₂ * tv₁| := abs_sub _ _
      _ ≤ (|a₂| + |b₂ * tu₁|) + |c₂ * tv₁| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a₂| + |b₂| * |tu₁| + |c₂| * |tv₁| := by rw [abs_mul, abs_mul]
      _ ≤ |a₂| + |b₂| * M₁ + |c₂| * M₂ := by
        rw [abs_of_nonneg htu₁_nn, abs_of_nonneg htv₁_nn]
        gcongr
  have hterm2 : |b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂)| ≤
      |b₂| * |u₁ - u₂| + |c₂| * |v₁ - v₂| := by
    calc |b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂)|
      _ ≤ |b₂ * (tu₁ - tu₂)| + |c₂ * (tv₁ - tv₂)| := abs_sub _ _
      _ = |b₂| * |tu₁ - tu₂| + |c₂| * |tv₁ - tv₂| := by rw [abs_mul, abs_mul]
      _ ≤ |b₂| * |u₁ - u₂| + |c₂| * |v₁ - v₂| := by gcongr
  rw [hdiff]
  calc |(tv₁ - tv₂) * (a₂ + b₂ * tu₁ - c₂ * tv₁) +
        tv₂ * (b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂))|
    _ ≤ |(tv₁ - tv₂) * (a₂ + b₂ * tu₁ - c₂ * tv₁)| +
        |tv₂ * (b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂))| := abs_add_le _ _
    _ = |tv₁ - tv₂| * |a₂ + b₂ * tu₁ - c₂ * tv₁| +
        |tv₂| * |b₂ * (tu₁ - tu₂) - c₂ * (tv₁ - tv₂)| := by rw [abs_mul, abs_mul]
    _ ≤ |v₁ - v₂| * (|a₂| + |b₂| * M₁ + |c₂| * M₂) +
        M₂ * (|b₂| * |u₁ - u₂| + |c₂| * |v₁ - v₂|) := by
      rw [abs_of_nonneg htv₂_nn]
      gcongr
    _ = (|b₂| * M₂) * |u₁ - u₂| + (|a₂| + |b₂| * M₁ + 2 * |c₂| * M₂) * |v₁ - v₂| := by ring

private lemma clampedField_lipschitz {S : Type*} [Fintype S]
    (L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂) := by
  obtain ⟨K₁, hK₁⟩ := linearMap_lipschitz L₁
  obtain ⟨K₂, hK₂⟩ := linearMap_lipschitz L₂
  set C₁ : ℝ := |d₁| * K₁ + |a₁| + 2 * |b₁| * M₁ + |c₁| * M₂ + |c₁| * M₁
  set C₂ : ℝ := |d₂| * K₂ + |a₂| + |b₂| * M₂ + |b₂| * M₁ + 2 * |c₂| * M₂
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨Real.toNNReal (max C₁ C₂), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Real.coe_toNNReal _ (le_max_of_le_left hC₁),
    max_le_iff]
  have hpq₁ : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hpq₂ : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  have hL₁ : ‖L₁ p.1 - L₁ q.1‖ ≤ (K₁ : ℝ) * ‖p - q‖ :=
    (hK₁.dist_le_mul p.1 q.1).trans (mul_le_mul_of_nonneg_left hpq₁ K₁.coe_nonneg)
  have hL₂ : ‖L₂ p.2 - L₂ q.2‖ ≤ (K₂ : ℝ) * ‖p - q‖ :=
    (hK₂.dist_le_mul p.2 q.2).trans (mul_le_mul_of_nonneg_left hpq₂ K₂.coe_nonneg)
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have hxL : |L₁ p.1 x - L₁ q.1 x| ≤ (K₁ : ℝ) * ‖p - q‖ :=
      (norm_le_pi_norm (L₁ p.1 - L₁ q.1) x).trans hL₁
    have hxu : |p.1 x - q.1 x| ≤ ‖p - q‖ := (norm_le_pi_norm (p.1 - q.1) x).trans hpq₁
    have hxv : |p.2 x - q.2 x| ≤ ‖p - q‖ := (norm_le_pi_norm (p.2 - q.2) x).trans hpq₂
    have hr := abs_clampedReactionPrey_sub_le (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) hM₁ hM₂
      (p.1 x) (q.1 x) (p.2 x) (q.2 x)
    calc ‖(clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ p).1 x -
          (clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ q).1 x‖
      _ = |(d₁ * L₁ p.1 x - d₁ * L₁ q.1 x) +
            (clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (p.1 x) (p.2 x) -
             clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (q.1 x) (q.2 x))| := by
          simp only [clampedField, Real.norm_eq_abs]; ring_nf
      _ ≤ |d₁| * |L₁ p.1 x - L₁ q.1 x| +
            |clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (p.1 x) (p.2 x) -
             clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (q.1 x) (q.2 x)| := by
          rw [← mul_sub, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |d₁| * ((K₁ : ℝ) * ‖p - q‖) +
            ((|a₁| + 2 * |b₁| * M₁ + |c₁| * M₂) * ‖p - q‖ + (|c₁| * M₁) * ‖p - q‖) :=
          add_le_add (by gcongr) (hr.trans (by gcongr))
      _ = C₁ * ‖p - q‖ := by simp only [C₁]; ring
      _ ≤ max C₁ C₂ * ‖p - q‖ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have hxL : |L₂ p.2 x - L₂ q.2 x| ≤ (K₂ : ℝ) * ‖p - q‖ :=
      (norm_le_pi_norm (L₂ p.2 - L₂ q.2) x).trans hL₂
    have hxu : |p.1 x - q.1 x| ≤ ‖p - q‖ := (norm_le_pi_norm (p.1 - q.1) x).trans hpq₁
    have hxv : |p.2 x - q.2 x| ≤ ‖p - q‖ := (norm_le_pi_norm (p.2 - q.2) x).trans hpq₂
    have hr := abs_clampedReactionPred_sub_le (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) hM₁ hM₂
      (p.1 x) (q.1 x) (p.2 x) (q.2 x)
    calc ‖(clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ p).2 x -
          (clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ q).2 x‖
      _ = |(d₂ * L₂ p.2 x - d₂ * L₂ q.2 x) +
            (clampedReactionPred a₂ b₂ c₂ M₁ M₂ (p.1 x) (p.2 x) -
             clampedReactionPred a₂ b₂ c₂ M₁ M₂ (q.1 x) (q.2 x))| := by
          simp only [clampedField, Real.norm_eq_abs]; ring_nf
      _ ≤ |d₂| * |L₂ p.2 x - L₂ q.2 x| +
            |clampedReactionPred a₂ b₂ c₂ M₁ M₂ (p.1 x) (p.2 x) -
             clampedReactionPred a₂ b₂ c₂ M₁ M₂ (q.1 x) (q.2 x)| := by
          rw [← mul_sub, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |d₂| * ((K₂ : ℝ) * ‖p - q‖) +
            ((|b₂| * M₂) * ‖p - q‖ + (|a₂| + |b₂| * M₁ + 2 * |c₂| * M₂) * ‖p - q‖) :=
          add_le_add (by gcongr) (hr.trans (by gcongr))
      _ = C₂ * ‖p - q‖ := by simp only [C₂]; ring
      _ ≤ max C₁ C₂ * ‖p - q‖ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _)

private lemma deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {f' t₀ T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hmin : ∀ s ∈ Set.Icc 0 T, f t₀ ≤ f s) (hderiv : HasDerivAt f f' t₀) :
    f' ≤ 0 := by
  have htend := hderiv.tendsto_slope_zero
  have hseq : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop
      (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.neg
    · have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      simp [hn_pos.ne']
  have hlim := htend.comp hseq
  refine le_of_tendsto hlim ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht₀_pos
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn1 : (1 : ℝ) / ((n : ℝ) + 1) < t₀ := by
    refine lt_of_le_of_lt ?_ hN
    gcongr
  set h : ℝ := -(1 / ((n : ℝ) + 1))
  have hh_neg : h < 0 := neg_lt_zero.mpr (one_div_pos.mpr hn_pos)
  have hmem : t₀ + h ∈ Set.Icc 0 T := ⟨by linarith, by linarith⟩
  have hle : f t₀ ≤ f (t₀ + h) := hmin (t₀ + h) hmem
  simp only [Function.comp_def, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh_neg.le) (sub_nonneg.mpr hle)

private lemma deriv_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {f' t₀ T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hmax : ∀ s ∈ Set.Icc 0 T, f s ≤ f t₀) (hderiv : HasDerivAt f f' t₀) :
    0 ≤ f' := by
  have hmin : ∀ s ∈ Set.Icc 0 T, (-f) t₀ ≤ (-f) s := fun s hs ↦ neg_le_neg (hmax s hs)
  have h := deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀_le hmin hderiv.neg
  linarith

private lemma exists_min_on_prod_Icc {S : Type*} [Finite S] [Nonempty S]
    (g : S → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ x : S, ContinuousOn (g x) (Set.Icc 0 T)) :
    ∃ x₀ : S, ∃ t₀ ∈ Set.Icc 0 T, ∀ y : S, ∀ s ∈ Set.Icc 0 T, g x₀ t₀ ≤ g y s := by
  classical
  have hfin := Fintype.ofFinite S
  choose t_min ht_mem ht_le using fun x : S ↦
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) (hg x)
  obtain ⟨x₀, _, hx₀⟩ := Finset.univ.exists_min_image (fun x : S ↦ g x (t_min x))
    Finset.univ_nonempty
  refine ⟨x₀, t_min x₀, ht_mem x₀, fun y s hs ↦ ?_⟩
  exact le_trans (hx₀ y (Finset.mem_univ y)) (ht_le y hs)

private lemma exists_max_on_prod_Icc {S : Type*} [Finite S] [Nonempty S]
    (g : S → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ x : S, ContinuousOn (g x) (Set.Icc 0 T)) :
    ∃ x₀ : S, ∃ t₀ ∈ Set.Icc 0 T, ∀ y : S, ∀ s ∈ Set.Icc 0 T, g y s ≤ g x₀ t₀ := by
  obtain ⟨x₀, t₀, ht₀, hmin⟩ := exists_min_on_prod_Icc (fun x t ↦ -g x t) hT
    fun x ↦ (hg x).neg
  exact ⟨x₀, t₀, ht₀, fun y s hs ↦ neg_le_neg_iff.mp (hmin y s hs)⟩

/-- Abstract finite-state reaction-diffusion Lotka-Volterra solution predicate. -/
structure AbstractParabolicSol {S : Type*}
    (L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (u₀ v₀ : S → ℝ) (u v : ℝ → S → ℝ) : Prop where
  /-- Continuity of the prey trajectory in time on `[0, ∞)` at every state. -/
  continuousOn_prey : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0)
  /-- Continuity of the predator trajectory in time on `[0, ∞)` at every state. -/
  continuousOn_pred : ∀ x : S, ContinuousOn (fun t ↦ v t x) (Set.Ici 0)
  /-- Prey differential equation for `t > 0`. -/
  hasDerivAt_prey : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x)
    (d₁ * L₁ (u t) x + u t x * (a₁ - b₁ * u t x - c₁ * v t x)) t
  /-- Predator differential equation for `t > 0`. -/
  hasDerivAt_pred : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ v s x)
    (d₂ * L₂ (v t) x + v t x * (a₂ + b₂ * u t x - c₂ * v t x)) t
  /-- Prey initial condition at `t = 0`. -/
  init_prey : ∀ x : S, u 0 x = u₀ x
  /-- Predator initial condition at `t = 0`. -/
  init_pred : ∀ x : S, v 0 x = v₀ x

private lemma single_nonneg_of_parabolic_ineq {S : Type*} [Finite S] [Nonempty S]
    {L : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmin : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L f x)
    {d C T : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hT : 0 ≤ T)
    {R : ℝ → S → ℝ} {u₀ : S → ℝ} (hu₀ : ∀ x : S, 0 ≤ u₀ x)
    {u : ℝ → S → ℝ}
    (hcu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hdu : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x) (d * L (u t) x + R t x) t)
    (hiu : ∀ x : S, u 0 x = u₀ x)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ x : S, u t x < 0 → C * u t x ≤ R t x) :
    ∀ x : S, ∀ s ∈ Set.Icc 0 T, 0 ≤ u s x := by
  set lam : ℝ := C + 1
  have hlam : 0 < lam := by positivity
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hcont : ∀ x : S, ContinuousOn (fun t ↦ Real.exp (-lam * t) * u t x) (Set.Icc 0 T) :=
    fun x ↦ ContinuousOn.mul (by fun_prop) ((hcu x).mono hsub)
  obtain ⟨x₀, t₀, ht₀, hmin_pt⟩ := exists_min_on_prod_Icc
    (fun x t ↦ Real.exp (-lam * t) * u t x) hT hcont
  by_contra hnot
  push Not at hnot
  obtain ⟨y, sy, hsy, hy_neg⟩ := hnot
  have hmin_neg : Real.exp (-lam * t₀) * u t₀ x₀ < 0 :=
    lt_of_le_of_lt (hmin_pt y sy hsy) (mul_neg_of_pos_of_neg (Real.exp_pos _) hy_neg)
  have hut₀_neg : u t₀ x₀ < 0 := by
    by_contra hge; push Not at hge
    exact absurd (mul_nonneg (Real.exp_pos _).le hge) (not_le_of_gt hmin_neg)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
    · have h0 : 0 ≤ Real.exp (-lam * 0) * u 0 x₀ := by
        rw [hiu x₀]; exact mul_nonneg (Real.exp_pos _).le (hu₀ x₀)
      linarith
    · exact hpos
  have hmin_spatial : ∀ z : S, u t₀ x₀ ≤ u t₀ z := fun z ↦
    le_of_mul_le_mul_left (hmin_pt z t₀ ht₀) (Real.exp_pos (-lam * t₀))
  have hL_nn : 0 ≤ L (u t₀) x₀ := hmin (u t₀) x₀ hmin_spatial
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * t₀)) t₀ := by
    simpa [mul_comm] using ((hasDerivAt_id t₀).const_mul (-lam)).exp
  have hprod_deriv : HasDerivAt (fun t ↦ Real.exp (-lam * t) * u t x₀)
      ((-lam * Real.exp (-lam * t₀)) * u t₀ x₀ +
        Real.exp (-lam * t₀) * (d * L (u t₀) x₀ + R t₀ x₀)) t₀ :=
    hexp_deriv.mul (hdu t₀ ht₀_pos x₀)
  have hderiv_le : (-lam * Real.exp (-lam * t₀)) * u t₀ x₀ +
      Real.exp (-lam * t₀) * (d * L (u t₀) x₀ + R t₀ x₀) ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos ht₀.2 (fun s hs ↦ hmin_pt x₀ s hs) hprod_deriv
  have hR_le : C * u t₀ x₀ ≤ R t₀ x₀ := hR t₀ ht₀ x₀ hut₀_neg
  have hpos_rhs : 0 < (-lam * Real.exp (-lam * t₀)) * u t₀ x₀ +
      Real.exp (-lam * t₀) * (d * L (u t₀) x₀ + R t₀ x₀) := by
    have h1 : 0 < -u t₀ x₀ := neg_pos.mpr hut₀_neg
    have h2 : Real.exp (-lam * t₀) * (-u t₀ x₀) ≤
        (-lam * Real.exp (-lam * t₀)) * u t₀ x₀ +
          Real.exp (-lam * t₀) * (d * L (u t₀) x₀ + R t₀ x₀) := by
      have hdL : 0 ≤ Real.exp (-lam * t₀) * (d * L (u t₀) x₀) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg hd.le hL_nn)
      have hCR : Real.exp (-lam * t₀) * (C * u t₀ x₀) ≤
          Real.exp (-lam * t₀) * R t₀ x₀ :=
        mul_le_mul_of_nonneg_left hR_le (Real.exp_pos _).le
      have hid : (-lam * Real.exp (-lam * t₀)) * u t₀ x₀ +
          Real.exp (-lam * t₀) * (C * u t₀ x₀) =
          Real.exp (-lam * t₀) * (-u t₀ x₀) := by
        simp only [lam]; ring
      linarith
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) h1) h2
  linarith

private lemma single_upper_of_parabolic_ineq {S : Type*} [Finite S] [Nonempty S]
    {L : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmax : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L f x ≤ 0)
    {d M T : ℝ} (hd : 0 < d) (hT : 0 ≤ T)
    {R : ℝ → S → ℝ} {u₀ : S → ℝ} (hu₀ : ∀ x : S, u₀ x ≤ M)
    {u : ℝ → S → ℝ}
    (hcu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hdu : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x) (d * L (u t) x + R t x) t)
    (hiu : ∀ x : S, u 0 x = u₀ x)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ x : S, M < u t x → R t x ≤ 0) :
    ∀ x : S, ∀ s ∈ Set.Icc 0 T, u s x ≤ M := by
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hcont : ∀ x : S, ContinuousOn (fun t ↦ Real.exp (-t) * (u t x - M)) (Set.Icc 0 T) :=
    fun x ↦ ContinuousOn.mul (by fun_prop) (((hcu x).mono hsub).sub continuousOn_const)
  obtain ⟨x₀, t₀, ht₀, hmax_pt⟩ := exists_max_on_prod_Icc
    (fun x t ↦ Real.exp (-t) * (u t x - M)) hT hcont
  by_contra hnot
  push Not at hnot
  obtain ⟨y, sy, hsy, hy_gt⟩ := hnot
  have hmax_pos : 0 < Real.exp (-t₀) * (u t₀ x₀ - M) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr hy_gt)) (hmax_pt y sy hsy)
  have hut₀_gt : M < u t₀ x₀ := by
    by_contra hle; push Not at hle
    exact absurd (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle))
      (not_le_of_gt hmax_pos)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
    · have h0 : Real.exp (-0) * (u 0 x₀ - M) ≤ 0 := by
        rw [hiu x₀]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hu₀ x₀))
      linarith
    · exact hpos
  have hmax_spatial : ∀ z : S, u t₀ z ≤ u t₀ x₀ := by
    intro z
    have hz := le_of_mul_le_mul_left (hmax_pt z t₀ ht₀) (Real.exp_pos (-t₀))
    linarith
  have hL_np : L (u t₀) x₀ ≤ 0 := hmax (u t₀) x₀ hmax_spatial
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t₀)) t₀ := by
    simpa using (hasDerivAt_id t₀).neg.exp
  have hsub_deriv : HasDerivAt (fun t ↦ u t x₀ - M) (d * L (u t₀) x₀ + R t₀ x₀) t₀ :=
    (hdu t₀ ht₀_pos x₀).sub_const M
  have hprod_deriv : HasDerivAt (fun t ↦ Real.exp (-t) * (u t x₀ - M))
      (-Real.exp (-t₀) * (u t₀ x₀ - M) +
        Real.exp (-t₀) * (d * L (u t₀) x₀ + R t₀ x₀)) t₀ :=
    hexp_deriv.mul hsub_deriv
  have hderiv_ge : 0 ≤ -Real.exp (-t₀) * (u t₀ x₀ - M) +
      Real.exp (-t₀) * (d * L (u t₀) x₀ + R t₀ x₀) :=
    deriv_nonneg_of_isMaxOn_Icc ht₀_pos ht₀.2 (fun s hs ↦ hmax_pt x₀ s hs) hprod_deriv
  have hR_np : R t₀ x₀ ≤ 0 := hR t₀ ht₀ x₀ hut₀_gt
  have hneg_rhs : -Real.exp (-t₀) * (u t₀ x₀ - M) +
      Real.exp (-t₀) * (d * L (u t₀) x₀ + R t₀ x₀) < 0 := by
    have h1 : -Real.exp (-t₀) * (u t₀ x₀ - M) < 0 := by nlinarith
    have h2 : Real.exp (-t₀) * (d * L (u t₀) x₀ + R t₀ x₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith)
    linarith
  linarith

private lemma nonneg_of_parabolic_ineq {S : Type*} [Finite S]
    {L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmin₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₁ f x)
    (hmin₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₂ f x)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {R₁ R₂ : ℝ → ℝ → ℝ}
    {u₀ v₀ : S → ℝ} (hu₀ : ∀ x : S, 0 ≤ u₀ x) (hv₀ : ∀ x : S, 0 ≤ v₀ x)
    {u v : ℝ → S → ℝ}
    (hcu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hcv : ∀ x : S, ContinuousOn (fun t ↦ v t x) (Set.Ici 0))
    (hdu : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x) (d₁ * L₁ (u t) x + R₁ (u t x) (v t x)) t)
    (hdv : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ v s x) (d₂ * L₂ (v t) x + R₂ (u t x) (v t x)) t)
    (hiu : ∀ x : S, u 0 x = u₀ x) (hiv : ∀ x : S, v 0 x = v₀ x)
    (hR : ∀ M : ℝ, 0 ≤ M → ∃ C ≥ 0, ∀ p q : ℝ, |p| ≤ M → |q| ≤ M →
      (p < 0 → C * p ≤ R₁ p q) ∧ (q < 0 → C * q ≤ R₂ p q)) :
    ∀ t ≥ 0, ∀ x : S, 0 ≤ u t x ∧ 0 ≤ v t x := by
  intro T hT
  rcases isEmpty_or_nonempty S with hS | hS
  · intro x; exact False.elim (IsEmpty.false x)
  have hsub : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  obtain ⟨xM₁, tM₁, _, hxM₁⟩ := exists_max_on_prod_Icc (fun x t ↦ |u t x|) hT
    fun x ↦ (hcu x).abs.mono hsub
  obtain ⟨xM₂, tM₂, _, hxM₂⟩ := exists_max_on_prod_Icc (fun x t ↦ |v t x|) hT
    fun x ↦ (hcv x).abs.mono hsub
  set M : ℝ := max |u tM₁ xM₁| |v tM₂ xM₂|
  have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  obtain ⟨C, hC_nn, hC⟩ := hR M hM_nn
  have hu_nn := single_nonneg_of_parabolic_ineq hmin₁ hd₁ hC_nn hT hu₀ hcu hdu hiu
    (fun t ht x hlt ↦ (hC _ _ (le_trans (hxM₁ x t ht) (le_max_left _ _))
      (le_trans (hxM₂ x t ht) (le_max_right _ _))).1 hlt)
  have hv_nn := single_nonneg_of_parabolic_ineq hmin₂ hd₂ hC_nn hT hv₀ hcv hdv hiv
    (fun t ht x hlt ↦ (hC _ _ (le_trans (hxM₁ x t ht) (le_max_left _ _))
      (le_trans (hxM₂ x t ht) (le_max_right _ _))).2 hlt)
  exact fun x ↦ ⟨hu_nn x T (Set.right_mem_Icc.mpr hT),
    hv_nn x T (Set.right_mem_Icc.mpr hT)⟩

private lemma upper_of_parabolic_ineq {S : Type*} [Finite S]
    {L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmax₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₁ f x ≤ 0)
    (hmax₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₂ f x ≤ 0)
    {d₁ d₂ M₁ M₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {R₁ R₂ : ℝ → ℝ → ℝ}
    {u₀ v₀ : S → ℝ} (hu₀_le : ∀ x : S, u₀ x ≤ M₁) (hv₀_le : ∀ x : S, v₀ x ≤ M₂)
    {u v : ℝ → S → ℝ}
    (hcu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hcv : ∀ x : S, ContinuousOn (fun t ↦ v t x) (Set.Ici 0))
    (hu_nn : ∀ t ≥ 0, ∀ x : S, 0 ≤ u t x)
    (hv_nn : ∀ t ≥ 0, ∀ x : S, 0 ≤ v t x)
    (hdu : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x) (d₁ * L₁ (u t) x + R₁ (u t x) (v t x)) t)
    (hdv : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ v s x) (d₂ * L₂ (v t) x + R₂ (u t x) (v t x)) t)
    (hiu : ∀ x : S, u 0 x = u₀ x) (hiv : ∀ x : S, v 0 x = v₀ x)
    (hR₁ : ∀ p q : ℝ, M₁ < p → 0 ≤ q → R₁ p q ≤ 0)
    (hR₂ : ∀ p q : ℝ, 0 ≤ p → p ≤ M₁ → M₂ < q → R₂ p q ≤ 0) :
    ∀ t ≥ 0, ∀ x : S, u t x ≤ M₁ ∧ v t x ≤ M₂ := by
  intro T hT
  rcases isEmpty_or_nonempty S with hS | hS
  · intro x; exact False.elim (IsEmpty.false x)
  have hu_up := single_upper_of_parabolic_ineq hmax₁ hd₁ hT hu₀_le hcu hdu hiu
    (fun t ht x hgt ↦ hR₁ _ _ hgt (hv_nn t ht.1 x))
  have hv_up := single_upper_of_parabolic_ineq hmax₂ hd₂ hT hv₀_le hcv hdv hiv
    (fun t ht x hgt ↦ hR₂ _ _ (hu_nn t ht.1 x) (hu_up x t ht) hgt)
  exact fun x ↦ ⟨hu_up x T (Set.right_mem_Icc.mpr hT),
    hv_up x T (Set.right_mem_Icc.mpr hT)⟩

/-- Invariant-rectangle bounds for any solution of `AbstractParabolicSol`. -/
theorem abstractParabolic_bounds {S : Type*} [Finite S]
    {L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmin₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₁ f x)
    (hmin₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₂ f x)
    (hmax₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₁ f x ≤ 0)
    (hmax₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₂ f x ≤ 0)
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hM₁_div : a₁ / b₁ ≤ M₁) (hM₂_div : (a₂ + b₂ * M₁) / c₂ ≤ M₂)
    {u₀ v₀ : S → ℝ}
    (hu₀_nn : ∀ x : S, 0 ≤ u₀ x) (hv₀_nn : ∀ x : S, 0 ≤ v₀ x)
    (hu₀_le : ∀ x : S, u₀ x ≤ M₁) (hv₀_le : ∀ x : S, v₀ x ≤ M₂)
    {u v : ℝ → S → ℝ}
    (hsol : AbstractParabolicSol L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u v) :
    ∀ t ≥ 0, ∀ x : S, (0 ≤ u t x ∧ u t x ≤ M₁) ∧ (0 ≤ v t x ∧ v t x ≤ M₂) := by
  have hnn := nonneg_of_parabolic_ineq hmin₁ hmin₂ hd₁ hd₂
    (R₁ := fun p q ↦ p * (a₁ - b₁ * p - c₁ * q))
    (R₂ := fun p q ↦ q * (a₂ + b₂ * p - c₂ * q))
    hu₀_nn hv₀_nn hsol.continuousOn_prey hsol.continuousOn_pred
    hsol.hasDerivAt_prey hsol.hasDerivAt_pred hsol.init_prey hsol.init_pred
    (fun M hM ↦ ⟨max (|a₁| + |b₁| * M + |c₁| * M) (|a₂| + |b₂| * M + |c₂| * M),
      by positivity, fun p q hp hq ↦ ⟨fun hp_neg ↦ ?_, fun hq_neg ↦ ?_⟩⟩)
  · have hup := upper_of_parabolic_ineq hmax₁ hmax₂ hd₁ hd₂
      (R₁ := fun p q ↦ p * (a₁ - b₁ * p - c₁ * q))
      (R₂ := fun p q ↦ q * (a₂ + b₂ * p - c₂ * q))
      hu₀_le hv₀_le hsol.continuousOn_prey hsol.continuousOn_pred
      (fun t ht x ↦ (hnn t ht x).1) (fun t ht x ↦ (hnn t ht x).2)
      hsol.hasDerivAt_prey hsol.hasDerivAt_pred hsol.init_prey hsol.init_pred
      (fun p q hp hq ↦ ?_) (fun p q hp0 hp1 hq ↦ ?_)
    · exact fun t ht x ↦ ⟨⟨(hnn t ht x).1, (hup t ht x).1⟩, ⟨(hnn t ht x).2, (hup t ht x).2⟩⟩
    · have h1 : a₁ - b₁ * p - c₁ * q ≤ 0 := by
        have hab : a₁ ≤ M₁ * b₁ := (div_le_iff₀ hb₁).mp hM₁_div
        have hc : 0 ≤ c₁ * q := mul_nonneg hc₁.le hq
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_trans hM₁_pos.le hp.le) h1
    · have h2 : a₂ + b₂ * p - c₂ * q ≤ 0 := by
        have hab : a₂ + b₂ * M₁ ≤ M₂ * c₂ := (div_le_iff₀ hc₂).mp hM₂_div
        have hb : b₂ * p ≤ b₂ * M₁ := mul_le_mul_of_nonneg_left hp1 hb₂.le
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_trans hM₂_pos.le hq.le) h2
  · have hbd : a₁ - b₁ * p - c₁ * q ≤
        max (|a₁| + |b₁| * M + |c₁| * M) (|a₂| + |b₂| * M + |c₂| * M) := by
      have h1 : a₁ - b₁ * p - c₁ * q ≤ |a₁| + |b₁| * M + |c₁| * M := by
        have ha : a₁ ≤ |a₁| := le_abs_self a₁
        have hb : -b₁ * p ≤ |b₁| * M := by
          calc -b₁ * p ≤ |-b₁ * p| := le_abs_self _
            _ = |b₁| * |p| := by rw [abs_mul, abs_neg]
            _ ≤ |b₁| * M := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        have hc : -c₁ * q ≤ |c₁| * M := by
          calc -c₁ * q ≤ |-c₁ * q| := le_abs_self _
            _ = |c₁| * |q| := by rw [abs_mul, abs_neg]
            _ ≤ |c₁| * M := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        linarith
      exact le_trans h1 (le_max_left _ _)
    have hmul := mul_le_mul_of_nonpos_left hbd hp_neg.le
    linarith [mul_comm p (max (|a₁| + |b₁| * M + |c₁| * M) (|a₂| + |b₂| * M + |c₂| * M))]
  · have hbd : a₂ + b₂ * p - c₂ * q ≤
        max (|a₁| + |b₁| * M + |c₁| * M) (|a₂| + |b₂| * M + |c₂| * M) := by
      have h2 : a₂ + b₂ * p - c₂ * q ≤ |a₂| + |b₂| * M + |c₂| * M := by
        have ha : a₂ ≤ |a₂| := le_abs_self a₂
        have hb : b₂ * p ≤ |b₂| * M := by
          calc b₂ * p ≤ |b₂ * p| := le_abs_self _
            _ = |b₂| * |p| := abs_mul _ _
            _ ≤ |b₂| * M := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        have hc : -c₂ * q ≤ |c₂| * M := by
          calc -c₂ * q ≤ |-c₂ * q| := le_abs_self _
            _ = |c₂| * |q| := by rw [abs_mul, abs_neg]
            _ ≤ |c₂| * M := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        linarith
      exact le_trans h2 (le_max_right _ _)
    have hmul := mul_le_mul_of_nonpos_left hbd hq_neg.le
    linarith [mul_comm q (max (|a₁| + |b₁| * M + |c₁| * M) (|a₂| + |b₂| * M + |c₂| * M))]

/-- Global existence, invariant-rectangle bounds, and uniqueness for `AbstractParabolicSol`. -/
theorem abstractParabolic_existsUnique_and_bounds {S : Type*} [Finite S]
    {L₁ L₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ)}
    (hmin₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₁ f x)
    (hmin₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f x ≤ f y) → 0 ≤ L₂ f x)
    (hmax₁ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₁ f x ≤ 0)
    (hmax₂ : ∀ (f : S → ℝ) (x : S), (∀ y : S, f y ≤ f x) → L₂ f x ≤ 0)
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hM₁_div : a₁ / b₁ ≤ M₁) (hM₂_div : (a₂ + b₂ * M₁) / c₂ ≤ M₂)
    {u₀ v₀ : S → ℝ}
    (hu₀_nn : ∀ x : S, 0 ≤ u₀ x) (hv₀_nn : ∀ x : S, 0 ≤ v₀ x)
    (hu₀_le : ∀ x : S, u₀ x ≤ M₁) (hv₀_le : ∀ x : S, v₀ x ≤ M₂) :
    ∃ u v : ℝ → S → ℝ,
      AbstractParabolicSol L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u v ∧
        (∀ t ≥ 0, ∀ x : S, (0 ≤ u t x ∧ u t x ≤ M₁) ∧ (0 ≤ v t x ∧ v t x ≤ M₂)) ∧
        (∀ u' v' : ℝ → S → ℝ,
          AbstractParabolicSol L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u' v' →
          ∀ t ≥ 0, ∀ x : S, u t x = u' t x ∧ v t x = v' t x) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  set F := clampedField L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂
  obtain ⟨K, hLip⟩ := clampedField_lipschitz L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ M₁ M₂
    hM₁_pos.le hM₂_pos.le
  set γ := ODE.globalSolution F hLip (u₀, v₀)
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply F hLip (u₀, v₀)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t :=
    ODE.hasDerivAt_globalSolution F hLip (u₀, v₀)
  have hγ_zero : γ 0 = (u₀, v₀) := ODE.globalSolution_zero F hLip (u₀, v₀)
  set u : ℝ → S → ℝ := fun t x ↦ (γ t).1 x
  set v : ℝ → S → ℝ := fun t x ↦ (γ t).2 x
  have hcu : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0) := fun x ↦
    ((continuous_apply x).comp (continuous_fst.comp hγ_cont)).continuousOn
  have hcv : ∀ x : S, ContinuousOn (fun t ↦ v t x) (Set.Ici 0) := fun x ↦
    ((continuous_apply x).comp (continuous_snd.comp hγ_cont)).continuousOn
  have hdu : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x)
      (d₁ * L₁ (u t) x + clampedReactionPrey a₁ b₁ c₁ M₁ M₂ (u t x) (v t x)) t :=
    fun t _ x ↦ hasDerivAt_pi.mp (hγ_deriv t).fst x
  have hdv : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ v s x)
      (d₂ * L₂ (v t) x + clampedReactionPred a₂ b₂ c₂ M₁ M₂ (u t x) (v t x)) t :=
    fun t _ x ↦ hasDerivAt_pi.mp (hγ_deriv t).snd x
  have hiu : ∀ x : S, u 0 x = u₀ x := fun x ↦ congrFun (congrArg Prod.fst hγ_zero) x
  have hiv : ∀ x : S, v 0 x = v₀ x := fun x ↦ congrFun (congrArg Prod.snd hγ_zero) x
  have hγ_nn := nonneg_of_parabolic_ineq hmin₁ hmin₂ hd₁ hd₂
    (R₁ := clampedReactionPrey a₁ b₁ c₁ M₁ M₂)
    (R₂ := clampedReactionPred a₂ b₂ c₂ M₁ M₂)
    hu₀_nn hv₀_nn hcu hcv hdu hdv hiu hiv
    (fun _ _ ↦ ⟨0, le_rfl, fun p q _ _ ↦
      ⟨fun hp ↦ by simp only [clampedReactionPrey, clampBound, min_eq_right (le_trans hp.le
          hM₁_pos.le), max_eq_left hp.le, zero_mul, le_rfl],
       fun hq ↦ by simp only [clampedReactionPred, clampBound, min_eq_right (le_trans hq.le
          hM₂_pos.le), max_eq_left hq.le, zero_mul, le_rfl]⟩⟩)
  have hγ_up := upper_of_parabolic_ineq hmax₁ hmax₂ hd₁ hd₂
    (R₁ := clampedReactionPrey a₁ b₁ c₁ M₁ M₂)
    (R₂ := clampedReactionPred a₂ b₂ c₂ M₁ M₂)
    hu₀_le hv₀_le hcu hcv (fun t ht x ↦ (hγ_nn t ht x).1) (fun t ht x ↦ (hγ_nn t ht x).2)
    hdu hdv hiu hiv
    (fun p q hp _ ↦ by
      have hcp : clampBound M₁ p = M₁ := by
        rw [clampBound, min_eq_left hp.le, max_eq_right hM₁_pos.le]
      have hcq : 0 ≤ clampBound M₂ q := zero_le_clampBound M₂ q
      have hab : a₁ ≤ M₁ * b₁ := (div_le_iff₀ hb₁).mp hM₁_div
      have hc : 0 ≤ c₁ * clampBound M₂ q := mul_nonneg hc₁.le hcq
      simp only [clampedReactionPrey, hcp]
      nlinarith)
    (fun p q hp0 hp1 hq ↦ by
      have hcp : clampBound M₁ p = p := clampBound_eq_self (M := M₁) (r := p) hp0 hp1
      have hcq : clampBound M₂ q = M₂ := by
        rw [clampBound, min_eq_left hq.le, max_eq_right hM₂_pos.le]
      have hab : a₂ + b₂ * M₁ ≤ M₂ * c₂ := (div_le_iff₀ hc₂).mp hM₂_div
      have hb : b₂ * p ≤ b₂ * M₁ := mul_le_mul_of_nonneg_left hp1 hb₂.le
      simp only [clampedReactionPred, hcp, hcq]
      nlinarith)
  have hbounds : ∀ t ≥ 0, ∀ x : S, (0 ≤ u t x ∧ u t x ≤ M₁) ∧ (0 ≤ v t x ∧ v t x ≤ M₂) :=
    fun t ht x ↦ ⟨⟨(hγ_nn t ht x).1, (hγ_up t ht x).1⟩, ⟨(hγ_nn t ht x).2, (hγ_up t ht x).2⟩⟩
  have hsol : AbstractParabolicSol L₁ L₂ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u v :=
    { continuousOn_prey := hcu
      continuousOn_pred := hcv
      hasDerivAt_prey := fun t ht x ↦ by
        have h1 : clampBound M₁ (u t x) = u t x :=
          clampBound_eq_self (hbounds t ht.le x).1.1 (hbounds t ht.le x).1.2
        have h2 : clampBound M₂ (v t x) = v t x :=
          clampBound_eq_self (hbounds t ht.le x).2.1 (hbounds t ht.le x).2.2
        have hd := hdu t ht x
        simp only [clampedReactionPrey, h1, h2] at hd
        exact hd
      hasDerivAt_pred := fun t ht x ↦ by
        have h1 : clampBound M₁ (u t x) = u t x :=
          clampBound_eq_self (hbounds t ht.le x).1.1 (hbounds t ht.le x).1.2
        have h2 : clampBound M₂ (v t x) = v t x :=
          clampBound_eq_self (hbounds t ht.le x).2.1 (hbounds t ht.le x).2.2
        have hd := hdv t ht x
        simp only [clampedReactionPred, h1, h2] at hd
        exact hd
      init_prey := hiu
      init_pred := hiv }
  refine ⟨u, v, hsol, hbounds, fun u' v' hsol' t ht ↦ ?_⟩
  have hbounds' := abstractParabolic_bounds hmin₁ hmin₂ hmax₁ hmax₂ hd₁ hd₂ hb₁ hb₂ hc₁ hc₂
    hM₁_pos hM₂_pos hM₁_div hM₂_div hu₀_nn hv₀_nn hu₀_le hv₀_le hsol'
  have hγ'_deriv : ∀ s > 0, HasDerivAt (fun r ↦ (u' r, v' r)) (F (u' s, v' s)) s := by
    intro s hs
    refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun x ↦ ?_) (hasDerivAt_pi.mpr fun x ↦ ?_)
    · have h1 : clampBound M₁ (u' s x) = u' s x :=
        clampBound_eq_self (hbounds' s hs.le x).1.1 (hbounds' s hs.le x).1.2
      have h2 : clampBound M₂ (v' s x) = v' s x :=
        clampBound_eq_self (hbounds' s hs.le x).2.1 (hbounds' s hs.le x).2.2
      simp only [clampedReactionPrey, h1, h2]
      exact hsol'.hasDerivAt_prey s hs x
    · have h1 : clampBound M₁ (u' s x) = u' s x :=
        clampBound_eq_self (hbounds' s hs.le x).1.1 (hbounds' s hs.le x).1.2
      have h2 : clampBound M₂ (v' s x) = v' s x :=
        clampBound_eq_self (hbounds' s hs.le x).2.1 (hbounds' s hs.le x).2.2
      simp only [clampedReactionPred, h1, h2]
      exact hsol'.hasDerivAt_pred s hs x
  have heq_t : (u t, v t) = (u' t, v' t) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · ext x <;> dsimp only
      · rw [hsol.init_prey, hsol'.init_prey]
      · rw [hsol.init_pred, hsol'.init_pred]
    · have hcont₁ : ContinuousOn (fun r ↦ (u r, v r)) (Set.Ici 0) :=
        (continuousOn_pi.mpr hsol.continuousOn_prey).prodMk
          (continuousOn_pi.mpr hsol.continuousOn_pred)
      have hcont₂ : ContinuousOn (fun r ↦ (u' r, v' r)) (Set.Ici 0) :=
        (continuousOn_pi.mpr hsol'.continuousOn_prey).prodMk
          (continuousOn_pi.mpr hsol'.continuousOn_pred)
      have hdist_le : ∀ ε ∈ Set.Ioo 0 t,
          dist (u t, v t) (u' t, v' t) ≤
            dist (u ε, v ε) (u' ε, v' ε) * Real.exp (K * (t - ε)) := by
        intro ε hε
        have hsub : Set.Icc ε t ⊆ Set.Ici 0 := fun s hs ↦ le_trans hε.1.le hs.1
        exact dist_le_of_trajectories_ODE (v := fun _ ↦ F) (fun _ ↦ hLip)
          (hcont₁.mono hsub) (fun s hs ↦ (hγ_deriv s).hasDerivWithinAt)
          (hcont₂.mono hsub) (fun s hs ↦ (hγ'_deriv s (lt_of_lt_of_le hε.1 hs.1)).hasDerivWithinAt)
          (le_refl _) t (Set.right_mem_Icc.mpr hε.2.le)
      have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo 0 t) := by
        rw [closure_Ioo ht_pos.ne]; exact Set.left_mem_Icc.mpr ht_pos.le
      have : Filter.NeBot (𝓝[Set.Ioo 0 t] 0) := mem_closure_iff_nhdsWithin_neBot.mp h0_mem
      have htend₁ : Filter.Tendsto (fun ε ↦ (u ε, v ε)) (𝓝[Set.Ioo 0 t] 0) (𝓝 (u₀, v₀)) := by
        have h0 : (u 0, v 0) = (u₀, v₀) := by
          ext x <;> dsimp only <;> [exact hsol.init_prey x; exact hsol.init_pred x]
        rw [← h0]
        exact (hcont₁ 0 Set.self_mem_Ici).tendsto.mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ hx.1.le)
      have htend₂ : Filter.Tendsto (fun ε ↦ (u' ε, v' ε)) (𝓝[Set.Ioo 0 t] 0) (𝓝 (u₀, v₀)) := by
        have h0 : (u' 0, v' 0) = (u₀, v₀) := by
          ext x <;> dsimp only <;> [exact hsol'.init_prey x; exact hsol'.init_pred x]
        rw [← h0]
        exact (hcont₂ 0 Set.self_mem_Ici).tendsto.mono_left
          (nhdsWithin_mono 0 fun _ hx ↦ hx.1.le)
      have htend_rhs : Filter.Tendsto
          (fun ε ↦ dist (u ε, v ε) (u' ε, v' ε) * Real.exp (K * (t - ε)))
          (𝓝[Set.Ioo 0 t] 0) (𝓝 0) := by
        have hexp : Filter.Tendsto (fun ε ↦ Real.exp (K * (t - ε)))
            (𝓝[Set.Ioo 0 t] 0) (𝓝 (Real.exp (K * (t - 0)))) :=
          (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using (htend₁.dist htend₂).mul hexp
      have hle0 : dist (u t, v t) (u' t, v' t) ≤ 0 :=
        ge_of_tendsto htend_rhs (Filter.eventually_of_mem self_mem_nhdsWithin hdist_le)
      exact dist_le_zero.mp hle0
  intro x
  exact ⟨congrFun (congrArg Prod.fst heq_t) x, congrFun (congrArg Prod.snd heq_t) x⟩

private lemma monotoneOn_exp_mul_of_deriv_ge {u u' : ℝ → ℝ} {K : ℝ}
    (hcont : ContinuousOn u (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt u (u' t) t)
    (hineq : ∀ t > 0, -K * u t ≤ u' t) :
    MonotoneOn (fun t ↦ Real.exp (K * t) * u t) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (ContinuousOn.mul (by fun_prop) hcont) ?_ ?_
  · rw [interior_Ici]
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (K * s)) (K * Real.exp (K * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul K).exp
    exact (hexp.mul (hderiv t ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (K * s)) (K * Real.exp (K * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul K).exp
    have hprod : HasDerivAt (fun s ↦ Real.exp (K * s) * u s)
        (Real.exp (K * t) * (u' t + K * u t)) t := by
      convert hexp.mul (hderiv t ht) using 1
      ring
    rw [hprod.deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hineq t ht])

private lemma scalar_pos_of_init_pos {u u' : ℝ → ℝ} {K : ℝ}
    (hcont : ContinuousOn u (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt u (u' t) t)
    (hineq : ∀ t > 0, -K * u t ≤ u' t)
    (hinit : 0 < u 0) :
    ∀ t > 0, 0 < u t := by
  have hmono := monotoneOn_exp_mul_of_deriv_ge hcont hderiv hineq
  intro t ht
  have hle : Real.exp (K * 0) * u 0 ≤ Real.exp (K * t) * u t :=
    hmono Set.self_mem_Ici ht.le ht.le
  have hpos : 0 < Real.exp (K * t) * u t := by
    have h0 : 0 < Real.exp (K * 0) * u 0 := mul_pos (Real.exp_pos _) hinit
    linarith
  exact pos_of_mul_pos_right hpos (Real.exp_pos _).le

private lemma scalar_pos_step {u u' : ℝ → ℝ} {K : ℝ}
    (hnn : ∀ t ≥ 0, 0 ≤ u t)
    (hcont : ContinuousOn u (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt u (u' t) t)
    (hineq : ∀ t > 0, -K * u t ≤ u' t)
    (hstep : ∀ s > 0, u s = 0 → 0 < u' s) :
    ∀ t > 0, 0 < u t := by
  have hmono := monotoneOn_exp_mul_of_deriv_ge hcont hderiv hineq
  intro t ht
  by_contra hnot
  have hut0 : u t = 0 := le_antisymm (not_lt.mp hnot) (hnn t ht.le)
  have hzero_on : ∀ s ∈ Set.Ioo 0 t, u s = 0 := by
    intro s hs
    have hle : Real.exp (K * s) * u s ≤ Real.exp (K * t) * u t :=
      hmono hs.1.le ht.le hs.2.le
    rw [hut0, mul_zero] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hnn s hs.1.le)
  have ht2_pos : 0 < t / 2 := half_pos ht
  have hev : u =ᶠ[𝓝 (t / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht2_pos (half_lt_self ht)) hzero_on
  have hd0 : HasDerivAt u 0 (t / 2) := (hasDerivAt_const (t / 2) (0 : ℝ)).congr_of_eventuallyEq hev
  have hu'0 : u' (t / 2) = 0 := (hderiv (t / 2) ht2_pos).unique hd0
  have hu'_pos : 0 < u' (t / 2) :=
    hstep (t / 2) ht2_pos (hzero_on (t / 2) ⟨ht2_pos, half_lt_self ht⟩)
  linarith

/-- Positivity propagation along `Relation.ReflTransGen R` for nonnegative solutions satisfying
a linear lower bound `-K * u t x ≤ u' t x` and strictly positive cross-vertex coupling. -/
theorem scalar_pos_of_reflTransGen {S : Type*} {R : S → S → Prop}
    {u : ℝ → S → ℝ} {u' : ℝ → S → ℝ} {K : ℝ}
    (hnn : ∀ t ≥ 0, ∀ x : S, 0 ≤ u t x)
    (hcont : ∀ x : S, ContinuousOn (fun t ↦ u t x) (Set.Ici 0))
    (hderiv : ∀ t > 0, ∀ x : S, HasDerivAt (fun s ↦ u s x) (u' t x) t)
    (hineq : ∀ t > 0, ∀ x : S, -K * u t x ≤ u' t x)
    (hstep : ∀ x y : S, R x y → (∀ s > 0, 0 < u s x) → ∀ s > 0, u s y = 0 → 0 < u' s y)
    {x₀ y : S} (hreach : Relation.ReflTransGen R x₀ y) (hx₀ : 0 < u 0 x₀) :
    ∀ t > 0, 0 < u t y := by
  induction hreach with
  | refl =>
    exact scalar_pos_of_init_pos (hcont x₀) (fun t ht ↦ hderiv t ht x₀)
      (fun t ht ↦ hineq t ht x₀) hx₀
  | @tail a b _ hab ih =>
    exact scalar_pos_step (fun t ht ↦ hnn t ht b) (hcont b) (fun t ht ↦ hderiv t ht b)
      (fun t ht ↦ hineq t ht b) (hstep a b hab ih)

end AbstractParabolic

end Papers.arxiv_2210_04507
