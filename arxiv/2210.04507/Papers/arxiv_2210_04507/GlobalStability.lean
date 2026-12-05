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

public import Papers.arxiv_2210_04507.LyapunovAlgebra
public import Papers.arxiv_2210_04507.ParabolicSystems
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Tactic

/-!
# Global Asymptotic Stability of the Constant Coexistence Equilibrium

This module formalizes under standard Lean axioms the existence and uniqueness of the positive
constant steady state `(e, g)` for the elliptic equilibrium systems (`\eqref{p-1}` and
`\eqref{n-1}`) and the global uniform asymptotic stability of `(e, g)` for both the whole-graph
(`\eqref{p}`) and subgraph Neumann (`\eqref{n}`) diffusive Lotka-Volterra prey-predator systems in
the coexistence regime `a₁ / c₁ > a₂ / c₂`.

## Main declarations

- **Constant equilibria (`\eqref{p-1}` and `\eqref{n-1}`)**:
  `wholeGraphConstantEquilibrium_steadyState`, `wholeGraphConstantEquilibrium_unique`,
  `neumannConstantEquilibrium_steadyState`, and `neumannConstantEquilibrium_unique`.
- **Whole-graph Lyapunov functional and stability (`\ref{11}`)**: `wholeGraphLyapunov`,
  `wholeGraphLyapunov_ge`, and `wholeGraphParabolic_tendsto_eq`.
- **Subgraph Neumann Lyapunov functionals and stability (`\ref{22}`)**:
  `neumannInteriorLyapunov`, `neumannLyapunov`, `neumannParabolic_tendsto_eq_interior`, and
  `neumannParabolic_tendsto_eq_compatible`.
- **Intended-domain joint satisfiability**: `intendedDomain_coexistence_witness`, exhibiting a
  non-degenerate finite connected weighted graph and subgraph with nonempty vertex boundary
  satisfying all hypotheses of the existence, positivity, and global stability theorems.

## Source correspondence

- Yuanyang Hu and Chengxia Lei, *Prey-Predator models on graphs*, `arXiv:2210.04507`:
  - Introduction: positive constant equilibrium `(e, g)` of `\eqref{p-1}` and `\eqref{n-1}` under
    `a₁ / c₁ > a₂ / c₂` (`\eqref{H1}`, `\eqref{e}`).
  - Section 3: Volterra Lyapunov energy dissipation and global uniform convergence
    `(u₁, u₂) → (e, g)` on `V` (`\ref{11}`) and `(u₃, u₄) → (e, g)` on `barΩ` (`\ref{22}`).

## Formalization Notes

- In the proof of Theorem `\ref{22}` (Section 3), the source defines
  `\tilde{L}(t) = \int_{\bar{\Omega}} E(u_3, u_4) d\mu` and
  `\tilde{F}(t) = \int_{\bar{\Omega}} (u_3 - e)^2 d\mu` and substitutes the interior parabolic PDE
  across all of `\bar{\Omega} = \Omega \cup \partial\Omega`, whereas system `\eqref{n}` holds on
  `\Omega` and enforces `(∂u_j / ∂_Ω n) = 0` on `\partial\Omega`. Integrating the Volterra energy
  and squared deviation over `\Omega` (`neumannInteriorLyapunov`) yields the exact dissipation
  inequality via discrete Green's identity on `\Omega`, establishing convergence on `\Omega`, and
  harmonic boundary extension then propagates convergence to all of `\bar{\Omega}`.
- See `NeumannCounterexamples.lean` for compiling counterexamples to the uncompatibilized Neumann
  solvability, boundary-supported nonvanishing, and boundary PDE substitution claims.
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

/-! ### Constant Equilibria (`\eqref{p-1}` and `\eqref{n-1}`) -/

section ConstantEquilibria

variable {V : Type*} [Finite V]

/-- Existence and positivity of the constant coexistence steady state `(eqPrey, eqPred)` solving
`\eqref{p-1}` under `a₁ / c₁ > a₂ / c₂`. -/
theorem wholeGraphConstantEquilibrium_steadyState {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁) :
    0 < eqPrey a₁ a₂ b₁ b₂ c₁ c₂ ∧ 0 < eqPred a₁ a₂ b₁ b₂ c₁ c₂ ∧
      ∀ x : V,
        -d₁ * graphLaplacian G w μ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) x =
          eqPrey a₁ a₂ b₁ b₂ c₁ c₂ *
            (a₁ - b₁ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₁ * eqPred a₁ a₂ b₁ b₂ c₁ c₂) ∧
        -d₂ * graphLaplacian G w μ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) x =
          eqPred a₁ a₂ b₁ b₂ c₁ c₂ *
            (a₂ + b₂ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₂ * eqPred a₁ a₂ b₁ b₂ c₁ c₂) := by
  refine ⟨eqPrey_pos hb₁ hb₂ hc₁ hc₂ hcoex, eqPred_pos ha₁ ha₂ hb₁ hb₂ hc₁ hc₂, fun x ↦ ?_⟩
  rw [graphLaplacian_const, graphLaplacian_const, mul_zero, mul_zero,
    eqPrey_eqPred_reaction_prey hb₁ hb₂ hc₁ hc₂, eqPrey_eqPred_reaction_pred hb₁ hb₂ hc₁ hc₂,
    mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Uniqueness of `(eqPrey, eqPred)` among positive constant steady states of `\eqref{p-1}`. -/
theorem wholeGraphConstantEquilibrium_unique {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u v : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu : 0 < u) (hv : 0 < v) (x₀ : V)
    (h₁ : -d₁ * graphLaplacian G w μ (fun _ ↦ u) x₀ = u * (a₁ - b₁ * u - c₁ * v))
    (h₂ : -d₂ * graphLaplacian G w μ (fun _ ↦ v) x₀ = v * (a₂ + b₂ * u - c₂ * v)) :
    u = eqPrey a₁ a₂ b₁ b₂ c₁ c₂ ∧ v = eqPred a₁ a₂ b₁ b₂ c₁ c₂ := by
  rw [graphLaplacian_const, mul_zero] at h₁ h₂
  exact eqPrey_eqPred_unique_of_pos hb₁ hb₂ hc₁ hc₂ hu hv h₁.symm h₂.symm

/-- Existence and positivity of the constant coexistence steady state `(eqPrey, eqPred)` solving
`\eqref{n-1}` under `a₁ / c₁ > a₂ / c₂`. -/
theorem neumannConstantEquilibrium_steadyState {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁) :
    0 < eqPrey a₁ a₂ b₁ b₂ c₁ c₂ ∧ 0 < eqPred a₁ a₂ b₁ b₂ c₁ c₂ ∧
      (∀ x : closureVertices G Ω, x.1 ∈ Ω →
        -d₁ * subgraphLaplacian G Ω w μ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) x =
          eqPrey a₁ a₂ b₁ b₂ c₁ c₂ *
            (a₁ - b₁ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₁ * eqPred a₁ a₂ b₁ b₂ c₁ c₂) ∧
        -d₂ * subgraphLaplacian G Ω w μ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) x =
          eqPred a₁ a₂ b₁ b₂ c₁ c₂ *
            (a₂ + b₂ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₂ * eqPred a₁ a₂ b₁ b₂ c₁ c₂)) ∧
      (∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
        normalDeriv G Ω w μ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) z = 0 ∧
        normalDeriv G Ω w μ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) z = 0) := by
  refine ⟨eqPrey_pos hb₁ hb₂ hc₁ hc₂ hcoex, eqPred_pos ha₁ ha₂ hb₁ hb₂ hc₁ hc₂,
    fun x _ ↦ ?_, fun z _ ↦ ⟨normalDeriv_const G Ω w μ _ z, normalDeriv_const G Ω w μ _ z⟩⟩
  rw [subgraphLaplacian_const, subgraphLaplacian_const, mul_zero, mul_zero,
    eqPrey_eqPred_reaction_prey hb₁ hb₂ hc₁ hc₂, eqPrey_eqPred_reaction_pred hb₁ hb₂ hc₁ hc₂,
    mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Uniqueness of `(eqPrey, eqPred)` among positive constant steady states of `\eqref{n-1}`. -/
theorem neumannConstantEquilibrium_unique {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u v : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu : 0 < u) (hv : 0 < v) (x₀ : closureVertices G Ω)
    (h₁ : -d₁ * subgraphLaplacian G Ω w μ (fun _ ↦ u) x₀ = u * (a₁ - b₁ * u - c₁ * v))
    (h₂ : -d₂ * subgraphLaplacian G Ω w μ (fun _ ↦ v) x₀ = v * (a₂ + b₂ * u - c₂ * v)) :
    u = eqPrey a₁ a₂ b₁ b₂ c₁ c₂ ∧ v = eqPred a₁ a₂ b₁ b₂ c₁ c₂ := by
  rw [subgraphLaplacian_const, mul_zero] at h₁ h₂
  exact eqPrey_eqPred_unique_of_pos hb₁ hb₂ hc₁ hc₂ hu hv h₁.symm h₂.symm

end ConstantEquilibria

/-! ### Whole-Graph Global Stability (`\ref{11}`) -/

section WholeGraphStability

variable {V : Type*} [Finite V]

/-- Volterra Lyapunov functional `L(t) = ∫_V E(u₁(x), u₂(x)) dμ` on a finite weighted graph. -/
noncomputable def wholeGraphLyapunov (μ : V → ℝ) (b₂ c₁ e g : ℝ) (u₁ u₂ : V → ℝ) : ℝ :=
  graphIntegral μ (fun x ↦ volterraEnergy b₂ c₁ e g (u₁ x) (u₂ x))

/-- Unfolding formula for `wholeGraphLyapunov`. -/
theorem wholeGraphLyapunov_def (μ : V → ℝ) (b₂ c₁ e g : ℝ) (u₁ u₂ : V → ℝ) :
    wholeGraphLyapunov μ b₂ c₁ e g u₁ u₂ =
      graphIntegral μ (fun x ↦ volterraEnergy b₂ c₁ e g (u₁ x) (u₂ x)) := rfl

/-- Global lower bound `L(e, g) ≤ L(u₁, u₂)` for positive states on `V`. -/
theorem wholeGraphLyapunov_ge (μ : V → ℝ) (b₂ c₁ e g : ℝ) (u₁ u₂ : V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (he : 0 < e) (hg : 0 < g)
    (hu₁ : ∀ x, 0 < u₁ x) (hu₂ : ∀ x, 0 < u₂ x) :
    wholeGraphLyapunov μ b₂ c₁ e g (fun _ ↦ e) (fun _ ↦ g) ≤
      wholeGraphLyapunov μ b₂ c₁ e g u₁ u₂ :=
  graphIntegral_mono μ _ _ hμ fun x ↦ volterraEnergy_ge_eq hb₂ hc₁ he hg (hu₁ x) (hu₂ x)

private lemma hasDerivAt_graphIntegral {μ : V → ℝ} {f f' : ℝ → V → ℝ} {t : ℝ}
    (hf : ∀ x : V, HasDerivAt (fun s ↦ f s x) (f' t x) t) :
    HasDerivAt (fun s ↦ graphIntegral μ (f s)) (graphIntegral μ (f' t)) t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have heq : (fun s ↦ graphIntegral μ (f s)) = fun s ↦ ∑ x : V, μ x * f s x :=
    funext fun s ↦ graphIntegral_def μ (f s)
  rw [heq, graphIntegral_def]
  exact HasDerivAt.fun_sum fun x _ ↦ (hf x).const_mul (μ x)

private lemma tendstoUniformly_of_forall_tendsto {α : Type*} [Finite α]
    {f : ℝ → α → ℝ} {c : ℝ}
    (h : ∀ x : α, Filter.Tendsto (fun t ↦ f t x) Filter.atTop (nhds c)) :
    TendstoUniformly f (fun _ ↦ c) Filter.atTop := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hev : ∀ x : α, ∀ᶠ t in Filter.atTop, dist c (f t x) < ε := by
    intro x
    have hx := (Metric.tendsto_nhds.mp (h x)) ε hε
    exact hx.mono fun t ht ↦ by simpa [dist_comm] using ht
  exact (Filter.eventually_all.mpr hev).mono fun t ht x ↦ ht x

private lemma tendsto_pointwise_of_graphIntegral_sq_tendsto {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {u : ℝ → V → ℝ} {c : ℝ}
    (htend : Filter.Tendsto (fun t ↦ graphIntegral μ (fun x ↦ (u t x - c) ^ 2))
      Filter.atTop (nhds 0)) (x₀ : V) :
    Filter.Tendsto (fun t ↦ u t x₀) Filter.atTop (nhds c) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsq : Filter.Tendsto (fun t ↦ (u t x₀ - c) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend.const_mul (μ x₀)⁻¹) (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    rw [graphIntegral_def]
    have hle : μ x₀ * (u t x₀ - c) ^ 2 ≤ ∑ x : V, μ x * (u t x - c) ^ 2 :=
      Finset.single_le_sum (f := fun x : V ↦ μ x * (u t x - c) ^ 2)
        (fun x _ ↦ mul_nonneg (hμ x).le (sq_nonneg _)) (Finset.mem_univ x₀)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hμ x₀).le)
    have hcancel : (μ x₀)⁻¹ * (μ x₀ * (u t x₀ - c) ^ 2) = (u t x₀ - c) ^ 2 := by
      have hx := (hμ x₀).ne'
      field_simp
    linarith
  rw [Metric.tendsto_nhds] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε ^ 2) (sq_pos_of_pos hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht
  rw [Real.dist_eq]
  have habs : |u t x₀ - c| ^ 2 < ε ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (u t x₀ - c)]

/-- Global uniform asymptotic stability of the positive constant equilibrium `(e, g)` for
the whole-graph diffusive Lotka-Volterra prey-predator system (`\ref{11}`). -/
theorem wholeGraphParabolic_tendsto_eq {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : G.Connected)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hw_symm : ∀ x y, G.Adj x y → w x y = w y x)
    (hμ : ∀ x, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : V, u₀ x₀ ≠ 0) (hv₀_ne : ∃ y₀ : V, v₀ y₀ ≠ 0)
    {u₁ u₂ : ℝ → V → ℝ}
    (hsol : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂) :
    (∀ x : V, Filter.Tendsto (fun t ↦ u₁ t x) Filter.atTop (nhds (eqPrey a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      (∀ x : V, Filter.Tendsto (fun t ↦ u₂ t x) Filter.atTop (nhds (eqPred a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      TendstoUniformly u₁ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop ∧
      TendstoUniformly u₂ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop := by
  have hw_nn : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y h ↦ (hw_pos x y h).le
  have hbounds := wholeGraphParabolic_bounds hw_nn hμ
    hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hsol
  have hpos := wholeGraphParabolic_pos hconn hw_pos hμ
    hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hu₀_ne hv₀_ne hsol
  set e := eqPrey a₁ a₂ b₁ b₂ c₁ c₂
  set g := eqPred a₁ a₂ b₁ b₂ c₁ c₂
  have he_pos : 0 < e := eqPrey_pos hb₁ hb₂ hc₁ hc₂ hcoex
  have hg_pos : 0 < g := eqPred_pos ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have he_eq : a₁ - b₁ * e - c₁ * g = 0 := eqPrey_eqPred_reaction_prey hb₁ hb₂ hc₁ hc₂
  have hg_eq : a₂ + b₂ * e - c₂ * g = 0 := eqPrey_eqPred_reaction_pred hb₁ hb₂ hc₁ hc₂
  set M₁ := wholePreyBound a₁ b₁ u₀
  set M₂ := wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  have hM₁_pos : 0 < M₁ := wholePreyBound_pos ha₁ hb₁ u₀
  have hM₂_pos : 0 < M₂ := wholePredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀
  set L : ℝ → ℝ := fun t ↦ wholeGraphLyapunov μ b₂ c₁ e g (u₁ t) (u₂ t)
  set F₁ : ℝ → ℝ := fun t ↦ graphIntegral μ (fun x ↦ (u₁ t x - e) ^ 2)
  set F₂ : ℝ → ℝ := fun t ↦ graphIntegral μ (fun x ↦ (u₂ t x - g) ^ 2)
  let L' : ℝ → ℝ := fun t ↦ graphIntegral μ (fun x ↦
    b₂ * (1 - e / u₁ t x) *
      (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
    c₁ * (1 - g / u₂ t x) *
      (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)))
  have hLd_pos : ∀ t > 0, HasDerivAt L (L' t) t := by
    intro t ht_pos
    dsimp only [L, L', wholeGraphLyapunov]
    refine hasDerivAt_graphIntegral
      (f := fun s x ↦ volterraEnergy b₂ c₁ e g (u₁ s x) (u₂ s x))
      (f' := fun s x ↦
        b₂ * (1 - e / u₁ s x) *
          (d₁ * graphLaplacian G w μ (u₁ s) x + u₁ s x * (a₁ - b₁ * u₁ s x - c₁ * u₂ s x)) +
        c₁ * (1 - g / u₂ s x) *
          (d₂ * graphLaplacian G w μ (u₂ s) x + u₂ s x * (a₂ + b₂ * u₁ s x - c₂ * u₂ s x)))
      fun x ↦ hasDerivAt_volterraEnergy (hsol.hasDerivAt_prey t ht_pos x)
        (hsol.hasDerivAt_pred t ht_pos x) (hpos t ht_pos x).1 (hpos t ht_pos x).2
        hb₂ hc₁ he_pos hg_pos
  have hLd : ∀ t > 1, HasDerivAt L (L' t) t := fun t ht ↦ hLd_pos t (lt_trans zero_lt_one ht)
  have hLc : ContinuousOn L (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hLd_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hLdiss : ∀ t > 1, L' t ≤ -(b₁ * b₂) * F₁ t - (c₁ * c₂) * F₂ t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hsplit : L' t =
        (d₁ * b₂) * graphIntegral μ (fun x ↦ (1 - e / u₁ t x) * graphLaplacian G w μ (u₁ t) x) +
        (d₂ * c₁) * graphIntegral μ (fun x ↦ (1 - g / u₂ t x) * graphLaplacian G w μ (u₂ t) x) +
        graphIntegral μ (fun x ↦
          b₂ * (1 - e / u₁ t x) * (u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
          c₁ * (1 - g / u₂ t x) * (u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) := by
      dsimp only [L']
      have hfun : (fun x ↦
          b₂ * (1 - e / u₁ t x) *
            (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
          c₁ * (1 - g / u₂ t x) *
            (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) =
          ((d₁ * b₂) • fun x ↦ (1 - e / u₁ t x) * graphLaplacian G w μ (u₁ t) x) +
          (((d₂ * c₁) • fun x ↦ (1 - g / u₂ t x) * graphLaplacian G w μ (u₂ t) x) +
          fun x ↦
            b₂ * (1 - e / u₁ t x) * (u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
            c₁ * (1 - g / u₂ t x) * (u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, graphIntegral_add, graphIntegral_add, graphIntegral_smul, graphIntegral_smul]
      ring
    have hdiff₁ :
        graphIntegral μ (fun x ↦ (1 - e / u₁ t x) * graphLaplacian G w μ (u₁ t) x) ≤ 0 := by
      refine le_trans (graphIntegral_one_sub_div_mul_graphLaplacian_le G w μ (u₁ t) e M₁
        hw_symm hw_nn hμ (fun x ↦ (hpos t ht_pos x).1) (fun x ↦ (hbounds t ht_pos.le x).1.2)
        he_pos hM₁_pos) ?_
      have hgrad : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ (u₁ t) x ^ 2) :=
        graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hgrad
    have hdiff₂ :
        graphIntegral μ (fun x ↦ (1 - g / u₂ t x) * graphLaplacian G w μ (u₂ t) x) ≤ 0 := by
      refine le_trans (graphIntegral_one_sub_div_mul_graphLaplacian_le G w μ (u₂ t) g M₂
        hw_symm hw_nn hμ (fun x ↦ (hpos t ht_pos x).2) (fun x ↦ (hbounds t ht_pos.le x).2.2)
        hg_pos hM₂_pos) ?_
      have hgrad : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ (u₂ t) x ^ 2) :=
        graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hgrad
    have hreact :
        graphIntegral μ (fun x ↦
          b₂ * (1 - e / u₁ t x) * (u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
          c₁ * (1 - g / u₂ t x) * (u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) =
        -(b₁ * b₂) * F₁ t - (c₁ * c₂) * F₂ t := by
      have hfun : (fun x ↦
          b₂ * (1 - e / u₁ t x) * (u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) +
          c₁ * (1 - g / u₂ t x) * (u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) =
          (-(b₁ * b₂) • fun x ↦ (u₁ t x - e) ^ 2) +
          (-(c₁ * c₂) • fun x ↦ (u₂ t x - g) ^ 2) := by
        ext x
        rw [lotkaVolterra_reaction_dissipation he_eq hg_eq
          (hpos t ht_pos x).1.ne' (hpos t ht_pos x).2.ne']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, graphIntegral_add, graphIntegral_smul, graphIntegral_smul]
      dsimp only [F₁, F₂]; ring
    have hd1_le : (d₁ * b₂) *
        graphIntegral μ (fun x ↦ (1 - e / u₁ t x) * graphLaplacian G w μ (u₁ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff₁
    have hd2_le : (d₂ * c₁) *
        graphIntegral μ (fun x ↦ (1 - g / u₂ t x) * graphLaplacian G w μ (u₂ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff₂
    linarith
  have hF₁_nn : ∀ t ≥ 1, 0 ≤ F₁ t :=
    fun t _ ↦ graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ sq_nonneg _)
  have hF₂_nn : ∀ t ≥ 1, 0 ≤ F₂ t :=
    fun t _ ↦ graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ sq_nonneg _)
  have hLb : ∀ t ≥ 1, wholeGraphLyapunov μ b₂ c₁ e g (fun _ ↦ e) (fun _ ↦ g) ≤ L t :=
    fun t ht ↦ wholeGraphLyapunov_ge μ b₂ c₁ e g (u₁ t) (u₂ t)
      (fun x ↦ (hμ x).le) hb₂ hc₁ he_pos hg_pos
      (fun x ↦ (hpos t (lt_of_lt_of_le zero_lt_one ht) x).1)
      (fun x ↦ (hpos t (lt_of_lt_of_le zero_lt_one ht) x).2)
  set C₁ : ℝ := 2 * (M₁ + e) * M₁ * (a₁ + b₁ * M₁ + c₁ * M₂)
  set B₁ : ℝ := 1 + C₁ * graphIntegral μ (fun _ ↦ 1)
  have hB₁_pos : 0 < B₁ := by
    have hC₁ : 0 ≤ C₁ := by positivity
    have hmu1 : 0 ≤ graphIntegral μ (fun _ ↦ (1 : ℝ)) :=
      graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ zero_le_one)
    positivity
  let F₁' : ℝ → ℝ := fun t ↦ graphIntegral μ (fun x ↦
    2 * (u₁ t x - e) *
      (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)))
  have hF₁d_pos : ∀ t > 0, HasDerivAt F₁ (F₁' t) t := by
    intro t ht_pos
    dsimp only [F₁, F₁']
    refine hasDerivAt_graphIntegral (f := fun s x ↦ (u₁ s x - e) ^ 2)
      (f' := fun s x ↦ 2 * (u₁ s x - e) *
        (d₁ * graphLaplacian G w μ (u₁ s) x + u₁ s x * (a₁ - b₁ * u₁ s x - c₁ * u₂ s x)))
      fun x ↦ ?_
    have hsub : HasDerivAt (fun s ↦ u₁ s x - e)
        (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) t :=
      (hsol.hasDerivAt_prey t ht_pos x).sub_const e
    have hsq := hsub.pow 2
    rw [show ((2 : ℕ) : ℝ) * (u₁ t x - e) ^ (2 - 1) *
        (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) =
        2 * (u₁ t x - e) *
          (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x))
      from by norm_num] at hsq
    exact hsq
  have hF₁d : ∀ t > 1, HasDerivAt F₁ (F₁' t) t :=
    fun t ht ↦ hF₁d_pos t (lt_trans zero_lt_one ht)
  have hF₁c : ContinuousOn F₁ (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hF₁d_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hF₁b : ∀ t > 1, F₁' t ≤ B₁ := by
    intro t ht
    have ht_nn : 0 ≤ t := by linarith
    have hsplit : F₁' t =
        (2 * d₁) * graphIntegral μ (fun x ↦ (u₁ t x - e) * graphLaplacian G w μ (u₁ t) x) +
        graphIntegral μ (fun x ↦ 2 * (u₁ t x - e) * u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) := by
      dsimp only [F₁']
      have hfun : (fun x ↦ 2 * (u₁ t x - e) *
            (d₁ * graphLaplacian G w μ (u₁ t) x + u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x))) =
          ((2 * d₁) • fun x ↦ (u₁ t x - e) * graphLaplacian G w μ (u₁ t) x) +
          fun x ↦ 2 * (u₁ t x - e) * u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, graphIntegral_add, graphIntegral_smul]
    have hdiff : graphIntegral μ (fun x ↦ (u₁ t x - e) * graphLaplacian G w μ (u₁ t) x) ≤ 0 := by
      rw [graphIntegral_mul_graphLaplacian_eq_neg G w μ hw_symm (fun x ↦ (hμ x).ne')]
      have hcarre : carreDuChamp G w μ (fun x ↦ u₁ t x - e) (u₁ t) =
          carreDuChamp G w μ (u₁ t) (u₁ t) := by
        ext x
        rw [show (fun y ↦ u₁ t y - e) = u₁ t - fun _ ↦ e from rfl,
          carreDuChamp_sub_left, carreDuChamp_const_left, sub_zero]
      rw [hcarre]
      exact neg_nonpos.mpr (graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) fun x ↦
        carreDuChamp_self_nonneg G w μ (u₁ t) x (hw_nn x) (hμ x).le)
    have hreact :
        graphIntegral μ (fun x ↦ 2 * (u₁ t x - e) * u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)) ≤
          C₁ * graphIntegral μ (fun _ ↦ 1) := by
      rw [← graphIntegral_smul]
      refine graphIntegral_mono μ _ _ (fun x ↦ (hμ x).le) fun x ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hu1_nn : 0 ≤ u₁ t x := (hbounds t ht_nn x).1.1
      have hu1_le : u₁ t x ≤ M₁ := (hbounds t ht_nn x).1.2
      have hu2_nn : 0 ≤ u₂ t x := (hbounds t ht_nn x).2.1
      have hu2_le : u₂ t x ≤ M₂ := (hbounds t ht_nn x).2.2
      have hdiff_le : u₁ t x - e ≤ M₁ + e := by linarith
      have hfac_le : a₁ - b₁ * u₁ t x - c₁ * u₂ t x ≤ a₁ + b₁ * M₁ + c₁ * M₂ := by
        nlinarith
      calc 2 * (u₁ t x - e) * u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)
        _ ≤ |2 * (u₁ t x - e) * u₁ t x * (a₁ - b₁ * u₁ t x - c₁ * u₂ t x)| := le_abs_self _
        _ = 2 * |u₁ t x - e| * |u₁ t x| * |a₁ - b₁ * u₁ t x - c₁ * u₂ t x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (M₁ + e) * M₁ * (a₁ + b₁ * M₁ + c₁ * M₂) := by
            have ha1 : |u₁ t x - e| ≤ M₁ + e := abs_le.mpr ⟨by linarith, by linarith⟩
            have ha2 : |u₁ t x| ≤ M₁ := by rwa [abs_of_nonneg hu1_nn]
            have ha3 : |a₁ - b₁ * u₁ t x - c₁ * u₂ t x| ≤ a₁ + b₁ * M₁ + c₁ * M₂ :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            gcongr
    have hd_nonpos : (2 * d₁) *
        graphIntegral μ (fun x ↦ (u₁ t x - e) * graphLaplacian G w μ (u₁ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    simp only [B₁]; linarith
  have hF₁_tendsto : Filter.Tendsto F₁ Filter.atTop (nhds 0) :=
    tendsto_zero_of_lyapunov_dissipation hB₁_pos (mul_pos hb₁ hb₂) hF₁c hLc hF₁d hLd
      hF₁_nn hF₁b hLb fun t ht ↦ by
        have hd := hLdiss t ht
        have h2 : 0 ≤ c₁ * c₂ * F₂ t := mul_nonneg (by positivity) (hF₂_nn t ht.le)
        linarith
  set C₂ : ℝ := 2 * (M₂ + g) * M₂ * (a₂ + b₂ * M₁ + c₂ * M₂)
  set B₂ : ℝ := 1 + C₂ * graphIntegral μ (fun _ ↦ 1)
  have hB₂_pos : 0 < B₂ := by
    have hC₂ : 0 ≤ C₂ := by positivity
    have hmu1 : 0 ≤ graphIntegral μ (fun _ ↦ (1 : ℝ)) :=
      graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) (fun _ ↦ zero_le_one)
    positivity
  let F₂' : ℝ → ℝ := fun t ↦ graphIntegral μ (fun x ↦
    2 * (u₂ t x - g) *
      (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)))
  have hF₂d_pos : ∀ t > 0, HasDerivAt F₂ (F₂' t) t := by
    intro t ht_pos
    dsimp only [F₂, F₂']
    refine hasDerivAt_graphIntegral (f := fun s x ↦ (u₂ s x - g) ^ 2)
      (f' := fun s x ↦ 2 * (u₂ s x - g) *
        (d₂ * graphLaplacian G w μ (u₂ s) x + u₂ s x * (a₂ + b₂ * u₁ s x - c₂ * u₂ s x)))
      fun x ↦ ?_
    have hsub : HasDerivAt (fun s ↦ u₂ s x - g)
        (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)) t :=
      (hsol.hasDerivAt_pred t ht_pos x).sub_const g
    have hsq := hsub.pow 2
    rw [show ((2 : ℕ) : ℝ) * (u₂ t x - g) ^ (2 - 1) *
        (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)) =
        2 * (u₂ t x - g) *
          (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))
      from by norm_num] at hsq
    exact hsq
  have hF₂d : ∀ t > 1, HasDerivAt F₂ (F₂' t) t :=
    fun t ht ↦ hF₂d_pos t (lt_trans zero_lt_one ht)
  have hF₂c : ContinuousOn F₂ (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hF₂d_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hF₂b : ∀ t > 1, F₂' t ≤ B₂ := by
    intro t ht
    have ht_nn : 0 ≤ t := by linarith
    have hsplit : F₂' t =
        (2 * d₂) * graphIntegral μ (fun x ↦ (u₂ t x - g) * graphLaplacian G w μ (u₂ t) x) +
        graphIntegral μ (fun x ↦ 2 * (u₂ t x - g) * u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)) := by
      dsimp only [F₂']
      have hfun : (fun x ↦ 2 * (u₂ t x - g) *
            (d₂ * graphLaplacian G w μ (u₂ t) x + u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x))) =
          ((2 * d₂) • fun x ↦ (u₂ t x - g) * graphLaplacian G w μ (u₂ t) x) +
          fun x ↦ 2 * (u₂ t x - g) * u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, graphIntegral_add, graphIntegral_smul]
    have hdiff : graphIntegral μ (fun x ↦ (u₂ t x - g) * graphLaplacian G w μ (u₂ t) x) ≤ 0 := by
      rw [graphIntegral_mul_graphLaplacian_eq_neg G w μ hw_symm (fun x ↦ (hμ x).ne')]
      have hcarre : carreDuChamp G w μ (fun x ↦ u₂ t x - g) (u₂ t) =
          carreDuChamp G w μ (u₂ t) (u₂ t) := by
        ext x
        rw [show (fun y ↦ u₂ t y - g) = u₂ t - fun _ ↦ g from rfl,
          carreDuChamp_sub_left, carreDuChamp_const_left, sub_zero]
      rw [hcarre]
      exact neg_nonpos.mpr (graphIntegral_nonneg μ _ (fun x ↦ (hμ x).le) fun x ↦
        carreDuChamp_self_nonneg G w μ (u₂ t) x (hw_nn x) (hμ x).le)
    have hreact :
        graphIntegral μ (fun x ↦ 2 * (u₂ t x - g) * u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)) ≤
          C₂ * graphIntegral μ (fun _ ↦ 1) := by
      rw [← graphIntegral_smul]
      refine graphIntegral_mono μ _ _ (fun x ↦ (hμ x).le) fun x ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hu1_nn : 0 ≤ u₁ t x := (hbounds t ht_nn x).1.1
      have hu1_le : u₁ t x ≤ M₁ := (hbounds t ht_nn x).1.2
      have hu2_nn : 0 ≤ u₂ t x := (hbounds t ht_nn x).2.1
      have hu2_le : u₂ t x ≤ M₂ := (hbounds t ht_nn x).2.2
      calc 2 * (u₂ t x - g) * u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)
        _ ≤ |2 * (u₂ t x - g) * u₂ t x * (a₂ + b₂ * u₁ t x - c₂ * u₂ t x)| := le_abs_self _
        _ = 2 * |u₂ t x - g| * |u₂ t x| * |a₂ + b₂ * u₁ t x - c₂ * u₂ t x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (M₂ + g) * M₂ * (a₂ + b₂ * M₁ + c₂ * M₂) := by
            have ha1 : |u₂ t x - g| ≤ M₂ + g := abs_le.mpr ⟨by linarith, by linarith⟩
            have ha2 : |u₂ t x| ≤ M₂ := by rwa [abs_of_nonneg hu2_nn]
            have ha3 : |a₂ + b₂ * u₁ t x - c₂ * u₂ t x| ≤ a₂ + b₂ * M₁ + c₂ * M₂ :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            gcongr
    have hd_nonpos : (2 * d₂) *
        graphIntegral μ (fun x ↦ (u₂ t x - g) * graphLaplacian G w μ (u₂ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    simp only [B₂]; linarith
  have hF₂_tendsto : Filter.Tendsto F₂ Filter.atTop (nhds 0) :=
    tendsto_zero_of_lyapunov_dissipation hB₂_pos (mul_pos hc₁ hc₂) hF₂c hLc hF₂d hLd
      hF₂_nn hF₂b hLb fun t ht ↦ by
        have hd := hLdiss t ht
        have h1 : 0 ≤ b₁ * b₂ * F₁ t := mul_nonneg (by positivity) (hF₁_nn t ht.le)
        linarith
  have hu₁_pt : ∀ x : V, Filter.Tendsto (fun t ↦ u₁ t x) Filter.atTop (nhds e) :=
    tendsto_pointwise_of_graphIntegral_sq_tendsto hμ hF₁_tendsto
  have hu₂_pt : ∀ x : V, Filter.Tendsto (fun t ↦ u₂ t x) Filter.atTop (nhds g) :=
    tendsto_pointwise_of_graphIntegral_sq_tendsto hμ hF₂_tendsto
  exact ⟨hu₁_pt, hu₂_pt, tendstoUniformly_of_forall_tendsto hu₁_pt,
    tendstoUniformly_of_forall_tendsto hu₂_pt⟩

end WholeGraphStability

/-! ### Subgraph Neumann Global Stability (`\ref{22}`) -/

section NeumannStability

variable {V : Type*} [Finite V]

/-- Interior Volterra Lyapunov functional `∫_Ω E(u₃(x), u₄(x)) dμ` on a subgraph `Ω`. -/
noncomputable def neumannInteriorLyapunov (G : SimpleGraph V) (Ω : Set V) (μ : V → ℝ)
    (b₂ c₁ e g : ℝ) (u₃ u₄ : closureVertices G Ω → ℝ) : ℝ :=
  interiorIntegral G Ω μ (fun x ↦ volterraEnergy b₂ c₁ e g (u₃ x) (u₄ x))

/-- Closure Volterra Lyapunov functional `∫_{barΩ} E(u₃(x), u₄(x)) dμ` on `barΩ`. -/
noncomputable def neumannLyapunov (G : SimpleGraph V) (Ω : Set V) (μ : V → ℝ)
    (b₂ c₁ e g : ℝ) (u₃ u₄ : closureVertices G Ω → ℝ) : ℝ :=
  closureIntegral G Ω μ (fun x ↦ volterraEnergy b₂ c₁ e g (u₃ x) (u₄ x))

private lemma hasDerivAt_interiorIntegral {G : SimpleGraph V} {Ω : Set V} {μ : V → ℝ}
    {f f' : ℝ → closureVertices G Ω → ℝ} {t : ℝ}
    (hf : ∀ x : closureVertices G Ω, x.1 ∈ Ω → HasDerivAt (fun s ↦ f s x) (f' t x) t) :
    HasDerivAt (fun s ↦ interiorIntegral G Ω μ (f s)) (interiorIntegral G Ω μ (f' t)) t := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have heq : (fun s ↦ interiorIntegral G Ω μ (f s)) =
      fun s ↦ ∑ x : Ω, μ x.1 * f s ⟨x.1, Or.inl x.2⟩ :=
    funext fun s ↦ interiorIntegral_eq_sum G Ω μ (f s)
  rw [heq, interiorIntegral_eq_sum]
  exact HasDerivAt.fun_sum fun x _ ↦ (hf ⟨x.1, Or.inl x.2⟩ x.2).const_mul (μ x.1)

private lemma tendsto_pointwise_of_interiorIntegral_sq_tendsto {G : SimpleGraph V} {Ω : Set V}
    {μ : V → ℝ} (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    {u : ℝ → closureVertices G Ω → ℝ} {c : ℝ}
    (htend : Filter.Tendsto (fun t ↦ interiorIntegral G Ω μ (fun x ↦ (u t x - c) ^ 2))
      Filter.atTop (nhds 0)) (y : Ω) :
    Filter.Tendsto (fun t ↦ u t ⟨y.1, Or.inl y.2⟩) Filter.atTop (nhds c) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  set x₀ : closureVertices G Ω := ⟨y.1, Or.inl y.2⟩
  have hsq : Filter.Tendsto (fun t ↦ (u t x₀ - c) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend.const_mul (μ x₀.1)⁻¹) (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    rw [interiorIntegral_eq_sum]
    have hle : μ x₀.1 * (u t x₀ - c) ^ 2 ≤
        ∑ x : Ω, μ x.1 * (u t ⟨x.1, Or.inl x.2⟩ - c) ^ 2 :=
      Finset.single_le_sum (f := fun x : Ω ↦ μ x.1 * (u t ⟨x.1, Or.inl x.2⟩ - c) ^ 2)
        (fun x _ ↦ mul_nonneg (hμ x.1 (subset_closureVertices G Ω x.2)).le (sq_nonneg _))
        (Finset.mem_univ y)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hμ x₀.1 x₀.2).le)
    have hcancel : (μ x₀.1)⁻¹ * (μ x₀.1 * (u t x₀ - c) ^ 2) = (u t x₀ - c) ^ 2 := by
      have hx := (hμ x₀.1 x₀.2).ne'
      field_simp
    linarith
  rw [Metric.tendsto_nhds] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε ^ 2) (sq_pos_of_pos hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht
  rw [Real.dist_eq]
  have habs : |u t x₀ - c| ^ 2 < ε ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (u t x₀ - c)]

private lemma boundaryExtension_const {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (c : ℝ) :
    boundaryExtension G Ω w (fun _ : Ω ↦ c) = fun _ ↦ c := by
  ext x
  by_cases hx : x.1 ∈ Ω
  · exact boundaryExtension_interior G Ω w (fun _ ↦ c) x hx
  · classical
    have : Fintype V := Fintype.ofFinite V
    have hx_bd : x.1 ∈ vertexBoundary G Ω := x.2.resolve_left hx
    rw [boundaryExtension_boundary_eq_sum G Ω w (fun _ ↦ c) x hx]
    set S := Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1)
    rcases hx_bd.2 with ⟨y₀, hy₀, hadj₀⟩
    have hW : 0 < ∑ y ∈ S, w x.1 y.1 :=
      Finset.sum_pos' (fun y hy ↦ (hw x.1 y.1 (Finset.mem_filter.mp hy).2).le)
        ⟨⟨y₀, hy₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩, hw x.1 y₀ hadj₀⟩
    have hW0 : (∑ y ∈ S, w x.1 y.1) ≠ 0 := hW.ne'
    have hsum : ∑ y ∈ S, w x.1 y.1 * c = (∑ y ∈ S, w x.1 y.1) * c := by rw [Finset.sum_mul]
    rw [hsum]
    field_simp

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_boundaryExtension_const {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {f : ℝ → Ω → ℝ} {c : ℝ}
    (hf : ∀ y : Ω, Filter.Tendsto (fun t ↦ f t y) Filter.atTop (nhds c))
    (x : closureVertices G Ω) :
    Filter.Tendsto (fun t ↦ boundaryExtension G Ω w (f t) x) Filter.atTop (nhds c) := by
  by_cases hx : x.1 ∈ Ω
  · have heq : (fun t ↦ boundaryExtension G Ω w (f t) x) = fun t ↦ f t ⟨x.1, hx⟩ :=
      funext fun t ↦ boundaryExtension_interior G Ω w (f t) x hx
    rw [heq]; exact hf ⟨x.1, hx⟩
  · classical
    have : Fintype V := Fintype.ofFinite V
    have heq : (fun t ↦ boundaryExtension G Ω w (f t) x) =
        fun t ↦ (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1)⁻¹ *
          ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1 * f t y :=
      funext fun t ↦ boundaryExtension_boundary_eq_sum G Ω w (f t) x hx
    have hlim_const :
        (∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1)⁻¹ *
          ∑ y ∈ Finset.univ.filter (fun y : Ω ↦ G.Adj x.1 y.1), w x.1 y.1 * c = c := by
      have hbc := congrFun (boundaryExtension_const hw c) x
      rwa [boundaryExtension_boundary_eq_sum G Ω w (fun _ ↦ c) x hx] at hbc
    rw [heq, ← hlim_const]
    exact tendsto_const_nhds.mul
      (tendsto_finset_sum_aux _ fun y _ ↦ tendsto_const_nhds.mul (hf y))

/-- Global uniform asymptotic stability of `(e, g)` on `barΩ` for interior-continuous Neumann
solutions (`\ref{22}`). -/
theorem neumannParabolic_tendsto_eq_interior
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : (closureGraph G Ω).Connected)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hw_symm : ∀ x y, G.Adj x y → w x y = w y x)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : Ω, u₀ ⟨x₀.1, Or.inl x₀.2⟩ ≠ 0)
    (hv₀_ne : ∃ y₀ : Ω, v₀ ⟨y₀.1, Or.inl y₀.2⟩ ≠ 0)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    (∀ x : closureVertices G Ω,
      Filter.Tendsto (fun t ↦ u₃ t x) Filter.atTop (nhds (eqPrey a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      (∀ x : closureVertices G Ω,
        Filter.Tendsto (fun t ↦ u₄ t x) Filter.atTop (nhds (eqPred a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      TendstoUniformly u₃ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop ∧
      TendstoUniformly u₄ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop := by
  have hw_nn : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y h ↦ (hw_pos x y h).le
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  have hμ_nn : ∀ x ∈ closureVertices G Ω, 0 ≤ μ x := fun x hx ↦ (hμ x hx).le
  have hbounds := neumannParabolic_bounds_interior hw_pos hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
    hu₀ hv₀ hsol
  have hpos := neumannParabolic_pos_interior hconn hw_pos hμ
    hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hu₀_ne hv₀_ne hsol
  set e := eqPrey a₁ a₂ b₁ b₂ c₁ c₂
  set g := eqPred a₁ a₂ b₁ b₂ c₁ c₂
  have he_pos : 0 < e := eqPrey_pos hb₁ hb₂ hc₁ hc₂ hcoex
  have hg_pos : 0 < g := eqPred_pos ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have he_eq : a₁ - b₁ * e - c₁ * g = 0 := eqPrey_eqPred_reaction_prey hb₁ hb₂ hc₁ hc₂
  have hg_eq : a₂ + b₂ * e - c₂ * g = 0 := eqPrey_eqPred_reaction_pred hb₁ hb₂ hc₁ hc₂
  set M₃ := neumannPreyBound a₁ b₁ u₀
  set M₄ := neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  have hM₃_pos : 0 < M₃ := neumannPreyBound_pos ha₁ hb₁ u₀
  have hM₄_pos : 0 < M₄ := neumannPredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀
  set L : ℝ → ℝ := fun t ↦ neumannInteriorLyapunov G Ω μ b₂ c₁ e g (u₃ t) (u₄ t)
  set F₁ : ℝ → ℝ := fun t ↦ interiorIntegral G Ω μ (fun x ↦ (u₃ t x - e) ^ 2)
  set F₂ : ℝ → ℝ := fun t ↦ interiorIntegral G Ω μ (fun x ↦ (u₄ t x - g) ^ 2)
  let L' : ℝ → ℝ := fun t ↦ interiorIntegral G Ω μ (fun x ↦
    b₂ * (1 - e / u₃ t x) *
      (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
    c₁ * (1 - g / u₄ t x) *
      (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)))
  have hLd_pos : ∀ t > 0, HasDerivAt L (L' t) t := by
    intro t ht_pos
    dsimp only [L, L', neumannInteriorLyapunov]
    refine hasDerivAt_interiorIntegral
      (f := fun s x ↦ volterraEnergy b₂ c₁ e g (u₃ s x) (u₄ s x))
      (f' := fun s x ↦
        b₂ * (1 - e / u₃ s x) *
          (d₁ * subgraphLaplacian G Ω w μ (u₃ s) x +
            u₃ s x * (a₁ - b₁ * u₃ s x - c₁ * u₄ s x)) +
        c₁ * (1 - g / u₄ s x) *
          (d₂ * subgraphLaplacian G Ω w μ (u₄ s) x +
            u₄ s x * (a₂ + b₂ * u₃ s x - c₂ * u₄ s x)))
      fun x hx ↦ hasDerivAt_volterraEnergy (hsol.hasDerivAt_prey t ht_pos x hx)
        (hsol.hasDerivAt_pred t ht_pos x hx) (hpos t ht_pos x).1 (hpos t ht_pos x).2
        hb₂ hc₁ he_pos hg_pos
  have hLd : ∀ t > 1, HasDerivAt L (L' t) t := fun t ht ↦ hLd_pos t (lt_trans zero_lt_one ht)
  have hLc : ContinuousOn L (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hLd_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hLdiss : ∀ t > 1, L' t ≤ -(b₁ * b₂) * F₁ t - (c₁ * c₂) * F₂ t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hsplit : L' t =
        (d₁ * b₂) *
          interiorIntegral G Ω μ (fun x ↦ (1 - e / u₃ t x) * subgraphLaplacian G Ω w μ (u₃ t) x) +
        (d₂ * c₁) *
          interiorIntegral G Ω μ (fun x ↦ (1 - g / u₄ t x) * subgraphLaplacian G Ω w μ (u₄ t) x) +
        interiorIntegral G Ω μ (fun x ↦
          b₂ * (1 - e / u₃ t x) * (u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
          c₁ * (1 - g / u₄ t x) * (u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) := by
      dsimp only [L']
      have hfun : (fun x ↦
          b₂ * (1 - e / u₃ t x) *
            (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
          c₁ * (1 - g / u₄ t x) *
            (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) =
          ((d₁ * b₂) • fun x ↦ (1 - e / u₃ t x) * subgraphLaplacian G Ω w μ (u₃ t) x) +
          (((d₂ * c₁) • fun x ↦ (1 - g / u₄ t x) * subgraphLaplacian G Ω w μ (u₄ t) x) +
          fun x ↦
            b₂ * (1 - e / u₃ t x) * (u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
            c₁ * (1 - g / u₄ t x) * (u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, interiorIntegral_add, interiorIntegral_add,
        interiorIntegral_smul, interiorIntegral_smul]
      ring
    have hdiff₁ :
        interiorIntegral G Ω μ
          (fun x ↦ (1 - e / u₃ t x) * subgraphLaplacian G Ω w μ (u₃ t) x) ≤ 0 := by
      refine le_trans (interiorIntegral_one_sub_div_mul_subgraphLaplacian_le G Ω w μ (u₃ t) e M₃
        hw_symm hw_nn hμ (fun x ↦ (hpos t ht_pos x).1) (fun x ↦ (hbounds t ht_pos.le x).1.2)
        he_pos hM₃_pos (hsol.neumann_prey t ht_pos)) ?_
      have hgrad : 0 ≤ closureIntegral G Ω μ (fun x ↦
          gradNorm (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) (u₃ t) x ^ 2) := by
        rw [closureIntegral_eq_graphIntegral]
        exact graphIntegral_nonneg (fun a : closureVertices G Ω ↦ μ a.1) _
          (fun (x : closureVertices G Ω) ↦ hμ_nn x.1 x.2) (fun _ ↦ sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hgrad
    have hdiff₂ :
        interiorIntegral G Ω μ
          (fun x ↦ (1 - g / u₄ t x) * subgraphLaplacian G Ω w μ (u₄ t) x) ≤ 0 := by
      refine le_trans (interiorIntegral_one_sub_div_mul_subgraphLaplacian_le G Ω w μ (u₄ t) g M₄
        hw_symm hw_nn hμ (fun x ↦ (hpos t ht_pos x).2) (fun x ↦ (hbounds t ht_pos.le x).2.2)
        hg_pos hM₄_pos (hsol.neumann_pred t ht_pos)) ?_
      have hgrad : 0 ≤ closureIntegral G Ω μ (fun x ↦
          gradNorm (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) (u₄ t) x ^ 2) := by
        rw [closureIntegral_eq_graphIntegral]
        exact graphIntegral_nonneg (fun a : closureVertices G Ω ↦ μ a.1) _
          (fun (x : closureVertices G Ω) ↦ hμ_nn x.1 x.2) (fun _ ↦ sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hgrad
    have hreact :
        interiorIntegral G Ω μ (fun x ↦
          b₂ * (1 - e / u₃ t x) * (u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
          c₁ * (1 - g / u₄ t x) * (u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) =
        -(b₁ * b₂) * F₁ t - (c₁ * c₂) * F₂ t := by
      have hfun : (fun x ↦
          b₂ * (1 - e / u₃ t x) * (u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) +
          c₁ * (1 - g / u₄ t x) * (u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) =
          (-(b₁ * b₂) • fun x ↦ (u₃ t x - e) ^ 2) +
          (-(c₁ * c₂) • fun x ↦ (u₄ t x - g) ^ 2) := by
        ext x
        rw [lotkaVolterra_reaction_dissipation he_eq hg_eq
          (hpos t ht_pos x).1.ne' (hpos t ht_pos x).2.ne']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, interiorIntegral_add, interiorIntegral_smul, interiorIntegral_smul]
      dsimp only [F₁, F₂]; ring
    have hd1_le : (d₁ * b₂) * interiorIntegral G Ω μ
        (fun x ↦ (1 - e / u₃ t x) * subgraphLaplacian G Ω w μ (u₃ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff₁
    have hd2_le : (d₂ * c₁) * interiorIntegral G Ω μ
        (fun x ↦ (1 - g / u₄ t x) * subgraphLaplacian G Ω w μ (u₄ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff₂
    linarith
  have hF₁_nn : ∀ t ≥ 1, 0 ≤ F₁ t := fun t _ ↦
    interiorIntegral_nonneg G Ω μ _ hμ_nn fun _ _ ↦ sq_nonneg _
  have hF₂_nn : ∀ t ≥ 1, 0 ≤ F₂ t := fun t _ ↦
    interiorIntegral_nonneg G Ω μ _ hμ_nn fun _ _ ↦ sq_nonneg _
  have hLb : ∀ t ≥ 1, neumannInteriorLyapunov G Ω μ b₂ c₁ e g (fun _ ↦ e) (fun _ ↦ g) ≤ L t :=
    fun t ht ↦ interiorIntegral_mono G Ω μ _ _ hμ_nn fun x _ ↦
      volterraEnergy_ge_eq hb₂ hc₁ he_pos hg_pos
        (hpos t (lt_of_lt_of_le zero_lt_one ht) x).1
        (hpos t (lt_of_lt_of_le zero_lt_one ht) x).2
  set C₁ : ℝ := 2 * (M₃ + e) * M₃ * (a₁ + b₁ * M₃ + c₁ * M₄)
  set B₁ : ℝ := 1 + C₁ * interiorIntegral G Ω μ (fun _ ↦ 1)
  have hB₁_pos : 0 < B₁ := by
    have hC₁ : 0 ≤ C₁ := by positivity
    have hmu1 : 0 ≤ interiorIntegral G Ω μ (fun _ ↦ (1 : ℝ)) :=
      interiorIntegral_nonneg G Ω μ _ hμ_nn fun _ _ ↦ zero_le_one
    positivity
  let F₁' : ℝ → ℝ := fun t ↦ interiorIntegral G Ω μ (fun x ↦
    2 * (u₃ t x - e) *
      (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)))
  have hF₁d_pos : ∀ t > 0, HasDerivAt F₁ (F₁' t) t := by
    intro t ht_pos
    dsimp only [F₁, F₁']
    refine hasDerivAt_interiorIntegral (f := fun s x ↦ (u₃ s x - e) ^ 2)
      (f' := fun s x ↦ 2 * (u₃ s x - e) *
        (d₁ * subgraphLaplacian G Ω w μ (u₃ s) x + u₃ s x * (a₁ - b₁ * u₃ s x - c₁ * u₄ s x)))
      fun x hx ↦ ?_
    have hsub : HasDerivAt (fun s ↦ u₃ s x - e)
        (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) t :=
      (hsol.hasDerivAt_prey t ht_pos x hx).sub_const e
    have hsq := hsub.pow 2
    rw [show ((2 : ℕ) : ℝ) * (u₃ t x - e) ^ (2 - 1) *
        (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) =
        2 * (u₃ t x - e) *
          (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x))
      from by norm_num] at hsq
    exact hsq
  have hF₁d : ∀ t > 1, HasDerivAt F₁ (F₁' t) t :=
    fun t ht ↦ hF₁d_pos t (lt_trans zero_lt_one ht)
  have hF₁c : ContinuousOn F₁ (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hF₁d_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hF₁b : ∀ t > 1, F₁' t ≤ B₁ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hsplit : F₁' t =
        (2 * d₁) *
          interiorIntegral G Ω μ (fun x ↦ (u₃ t x - e) * subgraphLaplacian G Ω w μ (u₃ t) x) +
        interiorIntegral G Ω μ
          (fun x ↦ 2 * (u₃ t x - e) * u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) := by
      dsimp only [F₁']
      have hfun : (fun x ↦ 2 * (u₃ t x - e) *
            (d₁ * subgraphLaplacian G Ω w μ (u₃ t) x + u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x))) =
          ((2 * d₁) • fun x ↦ (u₃ t x - e) * subgraphLaplacian G Ω w μ (u₃ t) x) +
          fun x ↦ 2 * (u₃ t x - e) * u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, interiorIntegral_add, interiorIntegral_smul]
    have hdiff :
        interiorIntegral G Ω μ (fun x ↦ (u₃ t x - e) * subgraphLaplacian G Ω w μ (u₃ t) x) ≤ 0 := by
      rw [interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero G Ω w μ hw_symm
        (fun x hx ↦ (hμ x hx).ne') _ _ (hsol.neumann_prey t ht_pos),
        closureIntegral_eq_graphIntegral]
      have hcarre :
          carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1)
            (fun x ↦ u₃ t x - e) (u₃ t) =
          carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) (u₃ t) (u₃ t) := by
        ext x
        rw [show (fun y ↦ u₃ t y - e) = u₃ t - fun _ ↦ e from rfl,
          carreDuChamp_sub_left, carreDuChamp_const_left, sub_zero]
      rw [hcarre]
      exact neg_nonpos.mpr (graphIntegral_nonneg (fun a ↦ μ a.1) _
        (fun x ↦ hμ_nn x.1 x.2) fun x ↦
          carreDuChamp_self_nonneg (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1)
            (u₃ t) x (fun y h ↦ hw_nn x.1 y.1 h.1) (hμ_nn x.1 x.2))
    have hreact :
        interiorIntegral G Ω μ
          (fun x ↦ 2 * (u₃ t x - e) * u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)) ≤
          C₁ * interiorIntegral G Ω μ (fun _ ↦ 1) := by
      rw [← interiorIntegral_smul]
      refine interiorIntegral_mono G Ω μ _ _ hμ_nn fun x _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hu3_nn : 0 ≤ u₃ t x := (hbounds t ht_pos.le x).1.1
      have hu3_le : u₃ t x ≤ M₃ := (hbounds t ht_pos.le x).1.2
      have hu4_nn : 0 ≤ u₄ t x := (hbounds t ht_pos.le x).2.1
      have hu4_le : u₄ t x ≤ M₄ := (hbounds t ht_pos.le x).2.2
      calc 2 * (u₃ t x - e) * u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)
        _ ≤ |2 * (u₃ t x - e) * u₃ t x * (a₁ - b₁ * u₃ t x - c₁ * u₄ t x)| := le_abs_self _
        _ = 2 * |u₃ t x - e| * |u₃ t x| * |a₁ - b₁ * u₃ t x - c₁ * u₄ t x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ C₁ := by
            have ha1 : |u₃ t x - e| ≤ M₃ + e := abs_le.mpr ⟨by linarith, by linarith⟩
            have ha2 : |u₃ t x| ≤ M₃ := by rwa [abs_of_nonneg hu3_nn]
            have ha3 : |a₁ - b₁ * u₃ t x - c₁ * u₄ t x| ≤ a₁ + b₁ * M₃ + c₁ * M₄ :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            simp only [C₁]; gcongr
    have hd_nonpos : (2 * d₁) *
        interiorIntegral G Ω μ (fun x ↦ (u₃ t x - e) * subgraphLaplacian G Ω w μ (u₃ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    simp only [B₁]; linarith
  have hF₁_tendsto : Filter.Tendsto F₁ Filter.atTop (nhds 0) :=
    tendsto_zero_of_lyapunov_dissipation hB₁_pos (mul_pos hb₁ hb₂) hF₁c hLc hF₁d hLd
      hF₁_nn hF₁b hLb fun t ht ↦ by
        have hd := hLdiss t ht
        have h2 : 0 ≤ c₁ * c₂ * F₂ t := mul_nonneg (by positivity) (hF₂_nn t ht.le)
        linarith
  set C₂ : ℝ := 2 * (M₄ + g) * M₄ * (a₂ + b₂ * M₃ + c₂ * M₄)
  set B₂ : ℝ := 1 + C₂ * interiorIntegral G Ω μ (fun _ ↦ 1)
  have hB₂_pos : 0 < B₂ := by
    have hC₂ : 0 ≤ C₂ := by positivity
    have hmu1 : 0 ≤ interiorIntegral G Ω μ (fun _ ↦ (1 : ℝ)) :=
      interiorIntegral_nonneg G Ω μ _ hμ_nn fun _ _ ↦ zero_le_one
    positivity
  let F₂' : ℝ → ℝ := fun t ↦ interiorIntegral G Ω μ (fun x ↦
    2 * (u₄ t x - g) *
      (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)))
  have hF₂d_pos : ∀ t > 0, HasDerivAt F₂ (F₂' t) t := by
    intro t ht_pos
    dsimp only [F₂, F₂']
    refine hasDerivAt_interiorIntegral (f := fun s x ↦ (u₄ s x - g) ^ 2)
      (f' := fun s x ↦ 2 * (u₄ s x - g) *
        (d₂ * subgraphLaplacian G Ω w μ (u₄ s) x + u₄ s x * (a₂ + b₂ * u₃ s x - c₂ * u₄ s x)))
      fun x hx ↦ ?_
    have hsub : HasDerivAt (fun s ↦ u₄ s x - g)
        (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) t :=
      (hsol.hasDerivAt_pred t ht_pos x hx).sub_const g
    have hsq := hsub.pow 2
    rw [show ((2 : ℕ) : ℝ) * (u₄ t x - g) ^ (2 - 1) *
        (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) =
        2 * (u₄ t x - g) *
          (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))
      from by norm_num] at hsq
    exact hsq
  have hF₂d : ∀ t > 1, HasDerivAt F₂ (F₂' t) t :=
    fun t ht ↦ hF₂d_pos t (lt_trans zero_lt_one ht)
  have hF₂c : ContinuousOn F₂ (Set.Ici 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (hF₂d_pos t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
  have hF₂b : ∀ t > 1, F₂' t ≤ B₂ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hsplit : F₂' t =
        (2 * d₂) *
          interiorIntegral G Ω μ (fun x ↦ (u₄ t x - g) * subgraphLaplacian G Ω w μ (u₄ t) x) +
        interiorIntegral G Ω μ
          (fun x ↦ 2 * (u₄ t x - g) * u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) := by
      dsimp only [F₂']
      have hfun : (fun x ↦ 2 * (u₄ t x - g) *
            (d₂ * subgraphLaplacian G Ω w μ (u₄ t) x + u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x))) =
          ((2 * d₂) • fun x ↦ (u₄ t x - g) * subgraphLaplacian G Ω w μ (u₄ t) x) +
          fun x ↦ 2 * (u₄ t x - g) * u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x) := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, interiorIntegral_add, interiorIntegral_smul]
    have hdiff :
        interiorIntegral G Ω μ (fun x ↦ (u₄ t x - g) * subgraphLaplacian G Ω w μ (u₄ t) x) ≤ 0 := by
      rw [interiorIntegral_mul_subgraphLaplacian_eq_of_normalDeriv_zero G Ω w μ hw_symm
        (fun x hx ↦ (hμ x hx).ne') _ _ (hsol.neumann_pred t ht_pos),
        closureIntegral_eq_graphIntegral]
      have hcarre :
          carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1)
            (fun x ↦ u₄ t x - g) (u₄ t) =
          carreDuChamp (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1) (u₄ t) (u₄ t) := by
        ext x
        rw [show (fun y ↦ u₄ t y - g) = u₄ t - fun _ ↦ g from rfl,
          carreDuChamp_sub_left, carreDuChamp_const_left, sub_zero]
      rw [hcarre]
      exact neg_nonpos.mpr (graphIntegral_nonneg (fun a ↦ μ a.1) _
        (fun x ↦ hμ_nn x.1 x.2) fun x ↦
          carreDuChamp_self_nonneg (closureGraph G Ω) (fun a b ↦ w a.1 b.1) (fun a ↦ μ a.1)
            (u₄ t) x (fun y h ↦ hw_nn x.1 y.1 h.1) (hμ_nn x.1 x.2))
    have hreact :
        interiorIntegral G Ω μ
          (fun x ↦ 2 * (u₄ t x - g) * u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)) ≤
          C₂ * interiorIntegral G Ω μ (fun _ ↦ 1) := by
      rw [← interiorIntegral_smul]
      refine interiorIntegral_mono G Ω μ _ _ hμ_nn fun x _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hu3_nn : 0 ≤ u₃ t x := (hbounds t ht_pos.le x).1.1
      have hu3_le : u₃ t x ≤ M₃ := (hbounds t ht_pos.le x).1.2
      have hu4_nn : 0 ≤ u₄ t x := (hbounds t ht_pos.le x).2.1
      have hu4_le : u₄ t x ≤ M₄ := (hbounds t ht_pos.le x).2.2
      calc 2 * (u₄ t x - g) * u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)
        _ ≤ |2 * (u₄ t x - g) * u₄ t x * (a₂ + b₂ * u₃ t x - c₂ * u₄ t x)| := le_abs_self _
        _ = 2 * |u₄ t x - g| * |u₄ t x| * |a₂ + b₂ * u₃ t x - c₂ * u₄ t x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ C₂ := by
            have ha1 : |u₄ t x - g| ≤ M₄ + g := abs_le.mpr ⟨by linarith, by linarith⟩
            have ha2 : |u₄ t x| ≤ M₄ := by rwa [abs_of_nonneg hu4_nn]
            have ha3 : |a₂ + b₂ * u₃ t x - c₂ * u₄ t x| ≤ a₂ + b₂ * M₃ + c₂ * M₄ :=
              abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            simp only [C₂]; gcongr
    have hd_nonpos : (2 * d₂) *
        interiorIntegral G Ω μ (fun x ↦ (u₄ t x - g) * subgraphLaplacian G Ω w μ (u₄ t) x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    simp only [B₂]; linarith
  have hF₂_tendsto : Filter.Tendsto F₂ Filter.atTop (nhds 0) :=
    tendsto_zero_of_lyapunov_dissipation hB₂_pos (mul_pos hc₁ hc₂) hF₂c hLc hF₂d hLd
      hF₂_nn hF₂b hLb fun t ht ↦ by
        have hd := hLdiss t ht
        have h1 : 0 ≤ b₁ * b₂ * F₁ t := mul_nonneg (by positivity) (hF₁_nn t ht.le)
        linarith
  have hu₃_int_pt :
      ∀ y : Ω, Filter.Tendsto (fun t ↦ u₃ t ⟨y.1, Or.inl y.2⟩) Filter.atTop (nhds e) :=
    tendsto_pointwise_of_interiorIntegral_sq_tendsto hμ hF₁_tendsto
  have hu₄_int_pt :
      ∀ y : Ω, Filter.Tendsto (fun t ↦ u₄ t ⟨y.1, Or.inl y.2⟩) Filter.atTop (nhds g) :=
    tendsto_pointwise_of_interiorIntegral_sq_tendsto hμ hF₂_tendsto
  have hu₃_pt :
      ∀ x : closureVertices G Ω, Filter.Tendsto (fun t ↦ u₃ t x) Filter.atTop (nhds e) := by
    intro x
    have hev :
        (fun t ↦ boundaryExtension G Ω w (fun y : Ω ↦ u₃ t ⟨y.1, Or.inl y.2⟩) x) =ᶠ[Filter.atTop]
          fun t ↦ u₃ t x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw_pos hμ_bd (u₃ t)).mp
        (hsol.neumann_prey t ht)
      exact (congrFun hext x).symm
    exact (tendsto_boundaryExtension_const hw_pos hu₃_int_pt x).congr' hev
  have hu₄_pt :
      ∀ x : closureVertices G Ω, Filter.Tendsto (fun t ↦ u₄ t x) Filter.atTop (nhds g) := by
    intro x
    have hev :
        (fun t ↦ boundaryExtension G Ω w (fun y : Ω ↦ u₄ t ⟨y.1, Or.inl y.2⟩) x) =ᶠ[Filter.atTop]
          fun t ↦ u₄ t x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw_pos hμ_bd (u₄ t)).mp
        (hsol.neumann_pred t ht)
      exact (congrFun hext x).symm
    exact (tendsto_boundaryExtension_const hw_pos hu₄_int_pt x).congr' hev
  exact ⟨hu₃_pt, hu₄_pt, tendstoUniformly_of_forall_tendsto hu₃_pt,
    tendstoUniformly_of_forall_tendsto hu₄_pt⟩

/-- Global uniform asymptotic stability of `(e, g)` on `barΩ` for globally continuous Neumann
solutions (`\ref{22}`). -/
theorem neumannParabolic_tendsto_eq_compatible
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : (closureGraph G Ω).Connected)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (hw_symm : ∀ x y, G.Adj x y → w x y = w y x)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : closureVertices G Ω, u₀ x₀ ≠ 0)
    (hv₀_ne : ∃ y₀ : closureVertices G Ω, v₀ y₀ ≠ 0)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    (∀ x : closureVertices G Ω,
      Filter.Tendsto (fun t ↦ u₃ t x) Filter.atTop (nhds (eqPrey a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      (∀ x : closureVertices G Ω,
        Filter.Tendsto (fun t ↦ u₄ t x) Filter.atTop (nhds (eqPred a₁ a₂ b₁ b₂ c₁ c₂))) ∧
      TendstoUniformly u₃ (fun _ ↦ eqPrey a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop ∧
      TendstoUniformly u₄ (fun _ ↦ eqPred a₁ a₂ b₁ b₂ c₁ c₂) Filter.atTop := by
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  have hu₀_int : ∃ x₀ : Ω, u₀ ⟨x₀.1, Or.inl x₀.2⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have hcompat : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
        normalDeriv G Ω w μ u₀ z = 0 :=
      fun z hz ↦ (normalDeriv_init_eq_zero_of_isNeumannSolution hsol z hz).1
    have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw_pos hμ_bd u₀).mp hcompat
    obtain ⟨x₀, hx₀⟩ := hu₀_ne
    apply hx₀
    rw [hext, show (fun y : Ω ↦ u₀ ⟨y.1, Or.inl y.2⟩) = 0 from funext hall]
    exact congrFun ((boundaryExtensionLinearMap G Ω w).map_zero) x₀
  have hv₀_int : ∃ y₀ : Ω, v₀ ⟨y₀.1, Or.inl y₀.2⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have hcompat : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
        normalDeriv G Ω w μ v₀ z = 0 :=
      fun z hz ↦ (normalDeriv_init_eq_zero_of_isNeumannSolution hsol z hz).2
    have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw_pos hμ_bd v₀).mp hcompat
    obtain ⟨y₀, hy₀⟩ := hv₀_ne
    apply hy₀
    rw [hext, show (fun y : Ω ↦ v₀ ⟨y.1, Or.inl y.2⟩) = 0 from funext hall]
    exact congrFun ((boundaryExtensionLinearMap G Ω w).map_zero) y₀
  exact neumannParabolic_tendsto_eq_interior hconn hw_pos hw_symm hμ hd₁ hd₂
    ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hcoex hu₀ hv₀ hu₀_int hv₀_int hsol.toInterior

end NeumannStability

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma path3Closure_connected :
    (closureGraph (SimpleGraph.pathGraph 3) ({0, 1} : Set (Fin 3))).Connected := by
  let G := SimpleGraph.pathGraph 3
  let Ω : Set (Fin 3) := {0, 1}
  have h0_mem : (0 : Fin 3) ∈ Ω := by simp [Ω]
  have h1_mem : (1 : Fin 3) ∈ Ω := by simp [Ω]
  have h01G : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have h12G : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have h2mem : (2 : Fin 3) ∈ closureVertices G Ω :=
    Or.inr ⟨by simp [Ω], ⟨1, h1_mem, SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩⟩
  let v0 : closureVertices G Ω := ⟨0, Or.inl h0_mem⟩
  let v1 : closureVertices G Ω := ⟨1, Or.inl h1_mem⟩
  let v2 : closureVertices G Ω := ⟨2, h2mem⟩
  have h01 : (closureGraph G Ω).Adj v0 v1 := ⟨h01G, Or.inl h0_mem⟩
  have h12 : (closureGraph G Ω).Adj v1 v2 := ⟨h12G, Or.inl h1_mem⟩
  have : Nonempty (closureVertices G Ω) := ⟨v0⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Joint non-vacuity witness on `SimpleGraph.pathGraph 3` with interior `Ω = {0, 1}`, nonempty
boundary `∂Ω = {2}`, positive symmetric weights, positive measure, coexistence parameters
`a₁ / c₁ = 2 > 1 = a₂ / c₂`, and non-constant compatible initial data: both the whole-graph
and subgraph Neumann systems admit unique positive global solutions converging uniformly to
`(eqPrey, eqPred)`. -/
theorem intendedDomain_coexistence_witness :
    let G := SimpleGraph.pathGraph 3
    let Ω : Set (Fin 3) := {0, 1}
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let u₀ : Fin 3 → ℝ := fun x ↦ if x = 0 then 2 else 1
    let v₀ : Fin 3 → ℝ := fun _ ↦ 1
    let u₀_bar : closureVertices G Ω → ℝ := fun x ↦ u₀ x.1
    let v₀_bar : closureVertices G Ω → ℝ := fun x ↦ v₀ x.1
    (∃ u₁ u₂ : ℝ → Fin 3 → ℝ,
      IsWholeGraphSolution G w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₁ u₂ ∧
        (∀ t > 0, ∀ x : Fin 3, 0 < u₁ t x ∧ 0 < u₂ t x) ∧
        TendstoUniformly u₁ (fun _ ↦ eqPrey 2 1 1 1 1 1) Filter.atTop ∧
        TendstoUniformly u₂ (fun _ ↦ eqPred 2 1 1 1 1 1) Filter.atTop) ∧
    (∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
      IsNeumannSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀_bar v₀_bar u₃ u₄ ∧
        (∀ t > 0, ∀ x : closureVertices G Ω, 0 < u₃ t x ∧ 0 < u₄ t x) ∧
        TendstoUniformly u₃ (fun _ ↦ eqPrey 2 1 1 1 1 1) Filter.atTop ∧
        TendstoUniformly u₄ (fun _ ↦ eqPred 2 1 1 1 1 1) Filter.atTop) := by
  intro G Ω w μ u₀ v₀ u₀_bar v₀_bar
  classical
  have hconnG : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hconnC : (closureGraph G Ω).Connected := path3Closure_connected
  have hw_pos : ∀ x y, G.Adj x y → 0 < w x y := fun _ _ _ ↦ zero_lt_one
  have hw_symm : ∀ x y, G.Adj x y → w x y = w y x := fun _ _ _ ↦ rfl
  have hμ : ∀ x, 0 < μ x := fun _ ↦ zero_lt_one
  have hcoex : (1 : ℝ) / 1 < 2 / 1 := by norm_num
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun _ ↦ zero_le_one
  have hu₀_ne : ∃ x₀ : Fin 3, u₀ x₀ ≠ 0 := ⟨0, by simp [u₀]⟩
  have hv₀_ne : ∃ y₀ : Fin 3, v₀ y₀ ≠ 0 := ⟨0, one_ne_zero⟩
  obtain ⟨u₁, u₂, hsol₁, _, _⟩ := wholeGraphParabolic_existsUnique_and_bounds
    (fun x y h ↦ (hw_pos x y h).le) hμ
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hu₀_nn hv₀_nn
  have hpos₁ := wholeGraphParabolic_pos hconnG hw_pos hμ
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hu₀_nn hv₀_nn hu₀_ne hv₀_ne hsol₁
  obtain ⟨_, _, hunif₁, hunif₂⟩ := wholeGraphParabolic_tendsto_eq hconnG
    hw_pos hw_symm hμ
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hcoex hu₀_nn hv₀_nn hu₀_ne hv₀_ne hsol₁
  have hcompat_u : ∀ z : closureVertices G Ω,
      z.1 ∈ vertexBoundary G Ω → normalDeriv G Ω w μ u₀_bar z = 0 := by
    intro z hz
    have hz2 : z.1 = 2 := by
      rcases hz with ⟨hz_not, _, _, _⟩
      rcases z with ⟨z, _⟩
      fin_cases z
      · exfalso; apply hz_not; simp [Ω]
      · exfalso; apply hz_not; simp [Ω]
      · rfl
    have : Fintype Ω := Fintype.ofFinite Ω
    rw [normalDeriv_eq_sum_interior]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hadj : G.Adj z.1 y.1 := (Finset.mem_filter.mp hy).2
    rw [hz2] at hadj
    have hy1 : y.1 = 1 := by
      rcases y with ⟨y, hy⟩
      fin_cases y <;> simp_all [G, SimpleGraph.pathGraph_adj]
    simp [u₀_bar, u₀, hz2, hy1]
  have hcompat_v : ∀ z : closureVertices G Ω,
      z.1 ∈ vertexBoundary G Ω → normalDeriv G Ω w μ v₀_bar z = 0 := by
    intro z _
    have : Fintype Ω := Fintype.ofFinite Ω
    rw [normalDeriv_eq_sum_interior]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [v₀_bar, v₀]
  obtain ⟨u₃, u₄, hsol₃, _, _⟩ := neumannParabolic_existsUnique_compatible
    hw_pos (fun x _ ↦ hμ x)
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (fun x ↦ hu₀_nn x.1) (fun x ↦ hv₀_nn x.1) hcompat_u hcompat_v
  have hpos₃ := neumannParabolic_pos_compatible hconnC hw_pos (fun x _ ↦ hμ x)
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (fun x ↦ hu₀_nn x.1) (fun x ↦ hv₀_nn x.1)
    ⟨⟨0, Or.inl (by simp [Ω])⟩, by simp [u₀]⟩
    ⟨⟨0, Or.inl (by simp [Ω])⟩, by simp [v₀]⟩
    hsol₃
  obtain ⟨_, _, hunif₃, hunif₄⟩ := neumannParabolic_tendsto_eq_compatible hconnC
    hw_pos hw_symm (fun x _ ↦ hμ x)
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hcoex (fun x ↦ hu₀_nn x.1) (fun x ↦ hv₀_nn x.1)
    ⟨⟨0, Or.inl (by simp [Ω])⟩, by simp [u₀]⟩
    ⟨⟨0, Or.inl (by simp [Ω])⟩, by simp [v₀]⟩
    hsol₃
  exact ⟨⟨u₁, u₂, hsol₁, hpos₁, hunif₁, hunif₂⟩, ⟨u₃, u₄, hsol₃, hpos₃, hunif₃, hunif₄⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2210_04507
