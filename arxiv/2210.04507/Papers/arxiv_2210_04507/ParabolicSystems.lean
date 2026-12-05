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

public import Papers.arxiv_2210_04507.ParabolicBounds

import Mathlib.Tactic

/-!
# Global Existence, Bounds, and Positivity for Graph Prey-Predator Systems

This module formalizes under standard Lean axioms global-in-time existence, uniqueness on
`[0, ∞)`, invariant-rectangle bounds, and strict positivity for `t > 0` of solutions to the
diffusive Lotka-Volterra prey-predator systems on finite weighted graphs and subgraphs with
homogeneous Neumann boundary conditions.

## Main declarations

- **Whole-graph parabolic system**: `wholeGraphParabolic_bounds`,
  `wholeGraphParabolic_existsUnique_and_bounds`, `wholeGraphParabolic_unique`, and
  `wholeGraphParabolic_pos`.
- **Subgraph Neumann parabolic system**: `neumannParabolic_bounds_interior`,
  `neumannParabolic_bounds`, `neumannParabolic_existsUnique_interior`,
  `neumannParabolic_unique_interior`, `neumannParabolic_existsUnique_compatible`,
  `neumannParabolic_unique_compatible`, `neumannParabolic_pos_interior`, and
  `neumannParabolic_pos_compatible`.

## Source correspondence

- Yuanyang Hu and Chengxia Lei, *Prey-Predator models on graphs*, `arXiv:2210.04507`:
  - Introduction and Section 2: whole-graph diffusive Lotka-Volterra system (`\eqref{p}`), bounds
    `(M₁, M₂)`, global existence, uniqueness, and strict positivity for `t > 0`
    (`\ref{thm20221014}`).
  - Introduction and Section 2: subgraph Neumann diffusive Lotka-Volterra system (`\eqref{n}`),
    bounds `(M₃, M₄)`, global existence, uniqueness, and strict positivity for `t > 0`
    (`\ref{thm20221014-1}`).

## Formalization Notes

- For the subgraph Neumann problem (`\eqref{n}`), the homogeneous boundary condition
  `(∂u / ∂_Ω n)(z, t) = 0` for `t > 0` and `z ∈ ∂Ω` uniquely determines `u(z, t)` as the
  harmonic boundary extension of `u(·, t)|_Ω`. Consequently:
  1. Continuity up to `t = 0` on all of `barΩ = Ω ∪ ∂Ω` (`IsNeumannSolution`) holds if and
     only if the initial data `(u₀, v₀)` satisfy the Neumann compatibility condition
     `normalDeriv G Ω w μ u₀ z = 0` and `normalDeriv G Ω w μ v₀ z = 0` on `∂Ω`; for general
     nonnegative initial data violating this compatibility condition, existence and uniqueness
     hold in the interior-continuous sense (`IsNeumannInteriorSolution`), with a jump at `t = 0⁺`
     on `∂Ω`.
  2. Strict positivity for `t > 0` on `barΩ` requires `u₀|_Ω ≢ 0` and `v₀|_Ω ≢ 0` (which is
     equivalent to `u₀ ≢ 0` and `v₀ ≢ 0` on `barΩ` when `(u₀, v₀)` satisfies Neumann compatibility
     on `∂Ω`, whereas an initial datum supported solely on `∂Ω` produces `u(x, t) = 0` for all
     `x ∈ barΩ` and `t > 0`).
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

/-! ### Whole-Graph Parabolic System (`\ref{thm20221014}`) -/

section WholeGraphParabolic

variable {V : Type*} [Finite V]

private noncomputable def graphLaplacianLinearMap
    (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := graphLaplacian G w μ
  map_add' u v := funext fun x ↦ graphLaplacian_add G w μ u v x
  map_smul' c u := funext fun x ↦ graphLaplacian_smul G w μ c u x

private lemma IsWholeGraphSolution.toAbstract
    {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u₀ v₀ : V → ℝ} {u₁ u₂ : ℝ → V → ℝ}
    (h : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂) :
    AbstractParabolicSol (graphLaplacianLinearMap G w μ) (graphLaplacianLinearMap G w μ)
      d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂ where
  continuousOn_prey := h.continuousOn_prey
  continuousOn_pred := h.continuousOn_pred
  hasDerivAt_prey := h.hasDerivAt_prey
  hasDerivAt_pred := h.hasDerivAt_pred
  init_prey := h.init_prey
  init_pred := h.init_pred

private lemma IsWholeGraphSolution.ofAbstract
    {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u₀ v₀ : V → ℝ} {u₁ u₂ : ℝ → V → ℝ}
    (h : AbstractParabolicSol (graphLaplacianLinearMap G w μ) (graphLaplacianLinearMap G w μ)
      d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂) :
    IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂ where
  continuousOn_prey := h.continuousOn_prey
  continuousOn_pred := h.continuousOn_pred
  hasDerivAt_prey := h.hasDerivAt_prey
  hasDerivAt_pred := h.hasDerivAt_pred
  init_prey := h.init_prey
  init_pred := h.init_pred

/-- Invariant-rectangle bounds `0 ≤ u₁(x, t) ≤ M₁` and `0 ≤ u₂(x, t) ≤ M₂` for any nonnegative
solution of the whole-graph prey-predator system. -/
theorem wholeGraphParabolic_bounds {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hμ : ∀ x, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x)
    {u₁ u₂ : ℝ → V → ℝ}
    (hsol : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂) :
    ∀ t ≥ 0, ∀ x : V,
      (0 ≤ u₁ t x ∧ u₁ t x ≤ wholePreyBound a₁ b₁ u₀) ∧
        (0 ≤ u₂ t x ∧ u₂ t x ≤ wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀) :=
  abstractParabolic_bounds
    (fun f x hmin ↦ graphLaplacian_nonneg_of_isMin G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmin)
    (fun f x hmin ↦ graphLaplacian_nonneg_of_isMin G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmin)
    (fun f x hmax ↦ graphLaplacian_nonpos_of_isMax G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmax)
    (fun f x hmax ↦ graphLaplacian_nonpos_of_isMax G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmax)
    hd₁ hd₂ hb₁ hb₂ hc₁ hc₂
    (wholePreyBound_pos ha₁ hb₁ u₀) (wholePredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀)
    (div_le_wholePreyBound a₁ b₁ u₀) (div_le_wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
    hu₀ hv₀ (le_wholePreyBound a₁ b₁ u₀) (le_wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
    hsol.toAbstract

/-- Global existence, invariant-rectangle bounds, and uniqueness on `[0, ∞)` for the
whole-graph diffusive Lotka-Volterra prey-predator system. -/
theorem wholeGraphParabolic_existsUnique_and_bounds
    {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hμ : ∀ x, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x) :
    ∃ u₁ u₂ : ℝ → V → ℝ,
      IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂ ∧
        (∀ t ≥ 0, ∀ x : V,
          (0 ≤ u₁ t x ∧ u₁ t x ≤ wholePreyBound a₁ b₁ u₀) ∧
            (0 ≤ u₂ t x ∧ u₂ t x ≤ wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)) ∧
        (∀ u₁' u₂' : ℝ → V → ℝ,
          IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁' u₂' →
          ∀ t ≥ 0, ∀ x : V, u₁ t x = u₁' t x ∧ u₂ t x = u₂' t x) := by
  obtain ⟨u₁, u₂, hsol, hbounds, huniq⟩ := abstractParabolic_existsUnique_and_bounds
    (L₁ := graphLaplacianLinearMap G w μ) (L₂ := graphLaplacianLinearMap G w μ)
    (fun f x hmin ↦ graphLaplacian_nonneg_of_isMin G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmin)
    (fun f x hmin ↦ graphLaplacian_nonneg_of_isMin G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmin)
    (fun f x hmax ↦ graphLaplacian_nonpos_of_isMax G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmax)
    (fun f x hmax ↦ graphLaplacian_nonpos_of_isMax G w μ f x
      (fun y h ↦ hw y x ((G.adj_comm x y).mp h)) (hμ x).le hmax)
    hd₁ hd₂ hb₁ hb₂ hc₁ hc₂
    (wholePreyBound_pos ha₁ hb₁ u₀) (wholePredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀)
    (div_le_wholePreyBound a₁ b₁ u₀) (div_le_wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
    hu₀ hv₀ (le_wholePreyBound a₁ b₁ u₀) (le_wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
  exact ⟨u₁, u₂, IsWholeGraphSolution.ofAbstract hsol, hbounds,
    fun u₁' u₂' hsol' t ht x ↦ huniq u₁' u₂' hsol'.toAbstract t ht x⟩

/-- Uniqueness on `[0, ∞)` for the whole-graph diffusive Lotka-Volterra system. -/
theorem wholeGraphParabolic_unique {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hμ : ∀ x, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x)
    {u₁ u₂ u₁' u₂' : ℝ → V → ℝ}
    (hsol : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂)
    (hsol' : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁' u₂') :
    ∀ t ≥ 0, ∀ x : V, u₁ t x = u₁' t x ∧ u₂ t x = u₂' t x := by
  obtain ⟨u, v, _, _, huniq⟩ := wholeGraphParabolic_existsUnique_and_bounds hw hμ hd₁ hd₂
    ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀
  intro t ht x
  obtain ⟨h1, h2⟩ := huniq u₁ u₂ hsol t ht x
  obtain ⟨h1', h2'⟩ := huniq u₁' u₂' hsol' t ht x
  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩

omit [Finite V] in
private lemma reflTransGen_adj_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (x y : V) : Relation.ReflTransGen G.Adj x y := by
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact .refl
  | cons hadj _ ih => exact .head hadj ih

private lemma graphLaplacian_lower_bound {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hμ : ∀ x, 0 < μ x)
    {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (x : V) [Fintype (G.neighborSet x)] :
    -((μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x) * f x ≤ graphLaplacian G w μ f x := by
  rw [graphLaplacian_def]
  have hsum : -(∑ y ∈ G.neighborFinset x, w y x) * f x ≤
      ∑ y ∈ G.neighborFinset x, w y x * (f y - f x) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hwy : 0 ≤ w y x := hw y x ((G.adj_comm x y).mp ((G.mem_neighborFinset x y).mp hy))
    have hfy : 0 ≤ w y x * f y := mul_nonneg hwy (hf y)
    linarith [show w y x * (f y - f x) = w y x * f y - w y x * f x from by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (hμ x).le)
  linarith [show (μ x)⁻¹ * (-(∑ y ∈ G.neighborFinset x, w y x) * f x) =
    -((μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x) * f x from by ring]

private lemma graphLaplacian_pos_of_adj_pos {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x, 0 < μ x)
    {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) {a b : V} (hab : G.Adj a b)
    (ha : 0 < f a) (hb : f b = 0) :
    0 < graphLaplacian G w μ f b := by
  classical
  have hfin := Fintype.ofFinite V
  rw [graphLaplacian_def]
  refine mul_pos (inv_pos.mpr (hμ b)) ?_
  refine Finset.sum_pos' (fun y hy ↦ ?_)
    ⟨a, (G.mem_neighborFinset b a).mpr ((G.adj_comm a b).mp hab), ?_⟩
  · have hwy : 0 ≤ w y b := (hw y b ((G.adj_comm b y).mp ((G.mem_neighborFinset b y).mp hy))).le
    rw [hb, sub_zero]
    exact mul_nonneg hwy (hf y)
  · rw [hb, sub_zero]
    exact mul_pos (hw a b hab) ha

/-- Strict positivity for `t > 0` on a finite connected graph when initial prey and predator
profiles are nonnegative and not identically zero. -/
theorem wholeGraphParabolic_pos {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : G.Connected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : V → ℝ} (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : V, u₀ x₀ ≠ 0) (hv₀_ne : ∃ y₀ : V, v₀ y₀ ≠ 0)
    {u₁ u₂ : ℝ → V → ℝ}
    (hsol : IsWholeGraphSolution G w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₁ u₂) :
    ∀ t > 0, ∀ x : V, 0 < u₁ t x ∧ 0 < u₂ t x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hconn.nonempty
  have hw_nn : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y h ↦ (hw x y h).le
  have hbounds := wholeGraphParabolic_bounds hw_nn hμ
    hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hsol
  set M₁ := wholePreyBound a₁ b₁ u₀
  set M₂ := wholePredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  set Dsup : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : V ↦ (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x)
  have hDsup_le : ∀ x : V, (μ x)⁻¹ * ∑ y ∈ G.neighborFinset x, w y x ≤ Dsup :=
    fun x ↦ Finset.le_sup' (fun z : V ↦ (μ z)⁻¹ * ∑ y ∈ G.neighborFinset z, w y z)
      (Finset.mem_univ x)
  have hDsup_nn : 0 ≤ Dsup := by
    obtain ⟨x₀, _⟩ := hu₀_ne
    exact le_trans (mul_nonneg (inv_nonneg.mpr (hμ x₀).le)
      (Finset.sum_nonneg fun y hy ↦
        hw_nn y x₀ ((G.adj_comm x₀ y).mp ((G.mem_neighborFinset x₀ y).mp hy)))) (hDsup_le x₀)
  set K₁ : ℝ := d₁ * Dsup + |a₁| + b₁ * M₁ + c₁ * M₂
  set K₂ : ℝ := d₂ * Dsup + |a₂| + c₂ * M₂
  obtain ⟨x₀, hx₀_ne⟩ := hu₀_ne
  obtain ⟨y₀, hy₀_ne⟩ := hv₀_ne
  have hx₀_pos : 0 < u₁ 0 x₀ := by
    rw [hsol.init_prey]; exact lt_of_le_of_ne (hu₀ x₀) hx₀_ne.symm
  have hy₀_pos : 0 < u₂ 0 y₀ := by
    rw [hsol.init_pred]; exact lt_of_le_of_ne (hv₀ y₀) hy₀_ne.symm
  have hu₁_pos : ∀ x : V, ∀ t > 0, 0 < u₁ t x := fun x ↦
    scalar_pos_of_reflTransGen (K := K₁) (fun t ht y ↦ (hbounds t ht y).1.1)
      hsol.continuousOn_prey hsol.hasDerivAt_prey
      (fun t ht y ↦ by
        have hunn : 0 ≤ u₁ t y := (hbounds t ht.le y).1.1
        have hule : u₁ t y ≤ M₁ := (hbounds t ht.le y).1.2
        have hvle : u₂ t y ≤ M₂ := (hbounds t ht.le y).2.2
        have hlap := graphLaplacian_lower_bound hw_nn hμ (fun z ↦ (hbounds t ht.le z).1.1) y
        have hlap' : -Dsup * u₁ t y ≤ graphLaplacian G w μ (u₁ t) y :=
          le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hDsup_le y)) hunn) hlap
        have hreact : -(|a₁| + b₁ * M₁ + c₁ * M₂) ≤
            a₁ - b₁ * u₁ t y - c₁ * u₂ t y := by
          have ha : -|a₁| ≤ a₁ := neg_abs_le a₁
          have hb : b₁ * u₁ t y ≤ b₁ * M₁ := mul_le_mul_of_nonneg_left hule hb₁.le
          have hc : c₁ * u₂ t y ≤ c₁ * M₂ := mul_le_mul_of_nonneg_left hvle hc₁.le
          linarith
        have hreact' : -(|a₁| + b₁ * M₁ + c₁ * M₂) * u₁ t y ≤
            u₁ t y * (a₁ - b₁ * u₁ t y - c₁ * u₂ t y) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hreact hunn
        have hd_lap : -(d₁ * Dsup) * u₁ t y ≤ d₁ * graphLaplacian G w μ (u₁ t) y := by
          have := mul_le_mul_of_nonneg_left hlap' hd₁.le
          linarith
        dsimp only [K₁]; linarith)
      (fun a b hab ha_pos s hs hb_zero ↦ by
        have hlap_pos := graphLaplacian_pos_of_adj_pos hw hμ
          (fun z ↦ (hbounds s hs.le z).1.1) hab (ha_pos s hs) hb_zero
        rw [hb_zero, zero_mul, add_zero]
        exact mul_pos hd₁ hlap_pos)
      (reflTransGen_adj_of_connected hconn x₀ x) hx₀_pos
  have hu₂_pos : ∀ x : V, ∀ t > 0, 0 < u₂ t x := fun x ↦
    scalar_pos_of_reflTransGen (K := K₂) (fun t ht y ↦ (hbounds t ht y).2.1)
      hsol.continuousOn_pred hsol.hasDerivAt_pred
      (fun t ht y ↦ by
        have hunn : 0 ≤ u₁ t y := (hbounds t ht.le y).1.1
        have hvnn : 0 ≤ u₂ t y := (hbounds t ht.le y).2.1
        have hvle : u₂ t y ≤ M₂ := (hbounds t ht.le y).2.2
        have hlap := graphLaplacian_lower_bound hw_nn hμ (fun z ↦ (hbounds t ht.le z).2.1) y
        have hlap' : -Dsup * u₂ t y ≤ graphLaplacian G w μ (u₂ t) y :=
          le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hDsup_le y)) hvnn) hlap
        have hreact : -(|a₂| + c₂ * M₂) ≤ a₂ + b₂ * u₁ t y - c₂ * u₂ t y := by
          have ha : -|a₂| ≤ a₂ := neg_abs_le a₂
          have hb : 0 ≤ b₂ * u₁ t y := mul_nonneg hb₂.le hunn
          have hc : c₂ * u₂ t y ≤ c₂ * M₂ := mul_le_mul_of_nonneg_left hvle hc₂.le
          linarith
        have hreact' : -(|a₂| + c₂ * M₂) * u₂ t y ≤
            u₂ t y * (a₂ + b₂ * u₁ t y - c₂ * u₂ t y) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hreact hvnn
        have hd_lap : -(d₂ * Dsup) * u₂ t y ≤ d₂ * graphLaplacian G w μ (u₂ t) y := by
          have := mul_le_mul_of_nonneg_left hlap' hd₂.le
          linarith
        dsimp only [K₂]; linarith)
      (fun a b hab ha_pos s hs hb_zero ↦ by
        have hlap_pos := graphLaplacian_pos_of_adj_pos hw hμ
          (fun z ↦ (hbounds s hs.le z).2.1) hab (ha_pos s hs) hb_zero
        rw [hb_zero, zero_mul, add_zero]
        exact mul_pos hd₂ hlap_pos)
      (reflTransGen_adj_of_connected hconn y₀ x) hy₀_pos
  exact fun t ht x ↦ ⟨hu₁_pos x t ht, hu₂_pos x t ht⟩

end WholeGraphParabolic

/-! ### Subgraph Neumann Parabolic System (`\ref{thm20221014-1}`) -/

section NeumannParabolic

variable {V : Type*} [Finite V]

private noncomputable def neumannInteriorLaplacian
    (G : SimpleGraph V) (Ω : Set V) (w : V → V → ℝ) (μ : V → ℝ) :
    (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f x := subgraphLaplacian G Ω w μ (boundaryExtension G Ω w f)
    ⟨x.1, subset_closureVertices G Ω x.2⟩
  map_add' f g := funext fun x ↦ by
    have hlin : boundaryExtension G Ω w (f + g) =
        boundaryExtension G Ω w f + boundaryExtension G Ω w g :=
      (boundaryExtensionLinearMap G Ω w).map_add f g
    rw [hlin, subgraphLaplacian_add]
    rfl
  map_smul' c f := funext fun x ↦ by
    have hlin : boundaryExtension G Ω w (c • f) = c • boundaryExtension G Ω w f :=
      (boundaryExtensionLinearMap G Ω w).map_smul c f
    rw [hlin, subgraphLaplacian_smul, RingHom.id_apply]
    rfl

private lemma neumannInteriorLaplacian_apply (G : SimpleGraph V) (Ω : Set V)
    (w : V → V → ℝ) (μ : V → ℝ) (f : Ω → ℝ) (x : Ω) :
    neumannInteriorLaplacian G Ω w μ f x =
      subgraphLaplacian G Ω w μ (boundaryExtension G Ω w f) ⟨x.1, Or.inl x.2⟩ := rfl

private lemma IsNeumannInteriorSolution.toInteriorAbstract
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0)
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u₀ v₀ : closureVertices G Ω → ℝ}
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (h : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    AbstractParabolicSol (neumannInteriorLaplacian G Ω w μ) (neumannInteriorLaplacian G Ω w μ)
      d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂
      (fun x : Ω ↦ u₀ ⟨x.1, Or.inl x.2⟩) (fun x : Ω ↦ v₀ ⟨x.1, Or.inl x.2⟩)
      (fun t (x : Ω) ↦ u₃ t ⟨x.1, Or.inl x.2⟩) (fun t (x : Ω) ↦ u₄ t ⟨x.1, Or.inl x.2⟩) where
  continuousOn_prey x := h.continuousOn_prey ⟨x.1, Or.inl x.2⟩ x.2
  continuousOn_pred x := h.continuousOn_pred ⟨x.1, Or.inl x.2⟩ x.2
  hasDerivAt_prey t ht x := by
    have hext : u₃ t = boundaryExtension G Ω w (fun y : Ω ↦ u₃ t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ (u₃ t)).mp (h.neumann_prey t ht)
    have hlap : neumannInteriorLaplacian G Ω w μ (fun y : Ω ↦ u₃ t ⟨y.1, Or.inl y.2⟩) x =
        subgraphLaplacian G Ω w μ (u₃ t) ⟨x.1, Or.inl x.2⟩ := by
      rw [neumannInteriorLaplacian_apply, ← hext]
    rw [hlap]
    exact h.hasDerivAt_prey t ht ⟨x.1, Or.inl x.2⟩ x.2
  hasDerivAt_pred t ht x := by
    have hext : u₄ t = boundaryExtension G Ω w (fun y : Ω ↦ u₄ t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ (u₄ t)).mp (h.neumann_pred t ht)
    have hlap : neumannInteriorLaplacian G Ω w μ (fun y : Ω ↦ u₄ t ⟨y.1, Or.inl y.2⟩) x =
        subgraphLaplacian G Ω w μ (u₄ t) ⟨x.1, Or.inl x.2⟩ := by
      rw [neumannInteriorLaplacian_apply, ← hext]
    rw [hlap]
    exact h.hasDerivAt_pred t ht ⟨x.1, Or.inl x.2⟩ x.2
  init_prey x := h.init_prey ⟨x.1, Or.inl x.2⟩
  init_pred x := h.init_pred ⟨x.1, Or.inl x.2⟩

/-- Invariant-rectangle bounds `0 ≤ u₃(x, t) ≤ M₃` and `0 ≤ u₄(x, t) ≤ M₄` on `barΩ` for any
interior-continuous Neumann solution with nonnegative initial data on `barΩ`. -/
theorem neumannParabolic_bounds_interior
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    ∀ t ≥ 0, ∀ x : closureVertices G Ω,
      (0 ≤ u₃ t x ∧ u₃ t x ≤ neumannPreyBound a₁ b₁ u₀) ∧
        (0 ≤ u₄ t x ∧ u₄ t x ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀) := by
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  have hμ_int : ∀ x ∈ Ω, 0 ≤ μ x :=
    fun x hx ↦ (hμ x (subset_closureVertices G Ω hx)).le
  set M₃ := neumannPreyBound a₁ b₁ u₀
  set M₄ := neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  have hM₃_pos : 0 < M₃ := neumannPreyBound_pos ha₁ hb₁ u₀
  have hM₄_pos : 0 < M₄ := neumannPredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀
  have hint := abstractParabolic_bounds
    (fun f x hmin ↦ subgraphLaplacian_boundaryExtension_nonneg_of_isMin G Ω w μ f hw hμ_int x hmin)
    (fun f x hmin ↦ subgraphLaplacian_boundaryExtension_nonneg_of_isMin G Ω w μ f hw hμ_int x hmin)
    (fun f x hmax ↦ subgraphLaplacian_boundaryExtension_nonpos_of_isMax G Ω w μ f hw hμ_int x hmax)
    (fun f x hmax ↦ subgraphLaplacian_boundaryExtension_nonpos_of_isMax G Ω w μ f hw hμ_int x hmax)
    hd₁ hd₂ hb₁ hb₂ hc₁ hc₂ hM₃_pos hM₄_pos
    (div_le_neumannPreyBound a₁ b₁ u₀) (div_le_neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
    (fun x : Ω ↦ hu₀ ⟨x.1, Or.inl x.2⟩) (fun x : Ω ↦ hv₀ ⟨x.1, Or.inl x.2⟩)
    (fun x : Ω ↦ le_neumannPreyBound a₁ b₁ u₀ ⟨x.1, Or.inl x.2⟩)
    (fun x : Ω ↦ le_neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ ⟨x.1, Or.inl x.2⟩)
    (hsol.toInteriorAbstract hw hμ_bd)
  intro t ht x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hsol.init_prey x, hsol.init_pred x]
    exact ⟨⟨hu₀ x, le_neumannPreyBound a₁ b₁ u₀ x⟩,
      ⟨hv₀ x, le_neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ x⟩⟩
  · have hext₃ : u₃ t = boundaryExtension G Ω w (fun y : Ω ↦ u₃ t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₃ t)).mp
        (hsol.neumann_prey t ht_pos)
    have hext₄ : u₄ t = boundaryExtension G Ω w (fun y : Ω ↦ u₄ t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₄ t)).mp
        (hsol.neumann_pred t ht_pos)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hext₃]
      exact le_boundaryExtension_of_forall_le G Ω w _ 0 hw
        (fun y ↦ (hint t ht y).1.1) x
    · rw [hext₃]
      exact boundaryExtension_le_of_forall_le G Ω w _ M₃ hw
        (fun y ↦ (hint t ht y).1.2) x
    · rw [hext₄]
      exact le_boundaryExtension_of_forall_le G Ω w _ 0 hw
        (fun y ↦ (hint t ht y).2.1) x
    · rw [hext₄]
      exact boundaryExtension_le_of_forall_le G Ω w _ M₄ hw
        (fun y ↦ (hint t ht y).2.2) x

/-- Invariant-rectangle bounds `0 ≤ u₃(x, t) ≤ M₃` and `0 ≤ u₄(x, t) ≤ M₄` on `barΩ` for any
globally continuous Neumann solution. -/
theorem neumannParabolic_bounds
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    ∀ t ≥ 0, ∀ x : closureVertices G Ω,
      (0 ≤ u₃ t x ∧ u₃ t x ≤ neumannPreyBound a₁ b₁ u₀) ∧
        (0 ≤ u₄ t x ∧ u₄ t x ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀) :=
  neumannParabolic_bounds_interior hw hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hsol.toInterior

/-- Global existence, invariant-rectangle bounds, and uniqueness on `[0, ∞)` of the
interior-continuous Neumann solution for arbitrary nonnegative initial data on `barΩ`. -/
theorem neumannParabolic_existsUnique_interior
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x) :
    ∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
      IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄ ∧
        (∀ t ≥ 0, ∀ x : closureVertices G Ω,
          (0 ≤ u₃ t x ∧ u₃ t x ≤ neumannPreyBound a₁ b₁ u₀) ∧
            (0 ≤ u₄ t x ∧ u₄ t x ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)) ∧
        (∀ u₃' u₄' : ℝ → closureVertices G Ω → ℝ,
          IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃' u₄' →
          ∀ t ≥ 0, ∀ x : closureVertices G Ω, u₃ t x = u₃' t x ∧ u₄ t x = u₄' t x) := by
  classical
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  have hμ_int : ∀ x ∈ Ω, 0 ≤ μ x :=
    fun x hx ↦ (hμ x (subset_closureVertices G Ω hx)).le
  set M₃ := neumannPreyBound a₁ b₁ u₀
  set M₄ := neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  obtain ⟨uInt, vInt, hsol_int, _, huniq_int⟩ := abstractParabolic_existsUnique_and_bounds
    (L₁ := neumannInteriorLaplacian G Ω w μ) (L₂ := neumannInteriorLaplacian G Ω w μ)
    (fun f x hmin ↦ subgraphLaplacian_boundaryExtension_nonneg_of_isMin G Ω w μ f hw hμ_int x hmin)
    (fun f x hmin ↦ subgraphLaplacian_boundaryExtension_nonneg_of_isMin G Ω w μ f hw hμ_int x hmin)
    (fun f x hmax ↦ subgraphLaplacian_boundaryExtension_nonpos_of_isMax G Ω w μ f hw hμ_int x hmax)
    (fun f x hmax ↦ subgraphLaplacian_boundaryExtension_nonpos_of_isMax G Ω w μ f hw hμ_int x hmax)
    hd₁ hd₂ hb₁ hb₂ hc₁ hc₂
    (neumannPreyBound_pos ha₁ hb₁ u₀) (neumannPredBound_pos ha₁ ha₂ hb₁ hb₂ hc₂ u₀ v₀)
    (div_le_neumannPreyBound a₁ b₁ u₀) (div_le_neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)
    (fun x : Ω ↦ hu₀ ⟨x.1, Or.inl x.2⟩) (fun x : Ω ↦ hv₀ ⟨x.1, Or.inl x.2⟩)
    (fun x : Ω ↦ le_neumannPreyBound a₁ b₁ u₀ ⟨x.1, Or.inl x.2⟩)
    (fun x : Ω ↦ le_neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀ ⟨x.1, Or.inl x.2⟩)
  let u₃ : ℝ → closureVertices G Ω → ℝ :=
    fun t ↦ if t = 0 then u₀ else boundaryExtension G Ω w (uInt t)
  let u₄ : ℝ → closureVertices G Ω → ℝ :=
    fun t ↦ if t = 0 then v₀ else boundaryExtension G Ω w (vInt t)
  have hu₃_int : ∀ t (x : closureVertices G Ω) (hx : x.1 ∈ Ω), u₃ t x = uInt t ⟨x.1, hx⟩ := by
    intro t x hx
    dsimp only [u₃]
    split_ifs with ht
    · subst ht; exact (hsol_int.init_prey ⟨x.1, hx⟩).symm
    · exact boundaryExtension_interior G Ω w (uInt t) x hx
  have hu₄_int : ∀ t (x : closureVertices G Ω) (hx : x.1 ∈ Ω), u₄ t x = vInt t ⟨x.1, hx⟩ := by
    intro t x hx
    dsimp only [u₄]
    split_ifs with ht
    · subst ht; exact (hsol_int.init_pred ⟨x.1, hx⟩).symm
    · exact boundaryExtension_interior G Ω w (vInt t) x hx
  have hu₃_t : ∀ {t : ℝ}, 0 < t → u₃ t = boundaryExtension G Ω w (uInt t) := by
    intro t ht; dsimp only [u₃]; split_ifs <;> first | exact absurd ‹_› ht.ne' | rfl
  have hu₄_t : ∀ {t : ℝ}, 0 < t → u₄ t = boundaryExtension G Ω w (vInt t) := by
    intro t ht; dsimp only [u₄]; split_ifs <;> first | exact absurd ‹_› ht.ne' | rfl
  have hsol : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄ :=
    { continuousOn_prey := fun x hx ↦ by
        have heq : (fun t ↦ u₃ t x) = fun t ↦ uInt t ⟨x.1, hx⟩ :=
          funext fun t ↦ hu₃_int t x hx
        rw [heq]; exact hsol_int.continuousOn_prey ⟨x.1, hx⟩
      continuousOn_pred := fun x hx ↦ by
        have heq : (fun t ↦ u₄ t x) = fun t ↦ vInt t ⟨x.1, hx⟩ :=
          funext fun t ↦ hu₄_int t x hx
        rw [heq]; exact hsol_int.continuousOn_pred ⟨x.1, hx⟩
      hasDerivAt_prey := fun t ht x hx ↦ by
        have heq_fn : (fun s ↦ u₃ s x) = fun s ↦ uInt s ⟨x.1, hx⟩ :=
          funext fun s ↦ hu₃_int s x hx
        have hlap : subgraphLaplacian G Ω w μ (u₃ t) x =
            neumannInteriorLaplacian G Ω w μ (uInt t) ⟨x.1, hx⟩ := by
          rw [hu₃_t ht, neumannInteriorLaplacian_apply]
        rw [heq_fn, hlap, hu₃_int t x hx, hu₄_int t x hx]
        exact hsol_int.hasDerivAt_prey t ht ⟨x.1, hx⟩
      hasDerivAt_pred := fun t ht x hx ↦ by
        have heq_fn : (fun s ↦ u₄ s x) = fun s ↦ vInt s ⟨x.1, hx⟩ :=
          funext fun s ↦ hu₄_int s x hx
        have hlap : subgraphLaplacian G Ω w μ (u₄ t) x =
            neumannInteriorLaplacian G Ω w μ (vInt t) ⟨x.1, hx⟩ := by
          rw [hu₄_t ht, neumannInteriorLaplacian_apply]
        rw [heq_fn, hlap, hu₃_int t x hx, hu₄_int t x hx]
        exact hsol_int.hasDerivAt_pred t ht ⟨x.1, hx⟩
      init_prey := fun x ↦ by dsimp only [u₃]; simp
      init_pred := fun x ↦ by dsimp only [u₄]; simp
      neumann_prey := fun t ht z hz ↦ by
        rw [hu₃_t ht]
        exact normalDeriv_boundaryExtension G Ω w μ (uInt t) hw z hz
      neumann_pred := fun t ht z hz ↦ by
        rw [hu₄_t ht]
        exact normalDeriv_boundaryExtension G Ω w μ (vInt t) hw z hz }
  refine ⟨u₃, u₄, hsol,
    neumannParabolic_bounds_interior hw hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀ hsol,
    fun u₃' u₄' hsol' t ht x ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hsol.init_prey x, hsol'.init_prey x, hsol.init_pred x, hsol'.init_pred x]
    exact ⟨rfl, rfl⟩
  · have h_agree_int := huniq_int
      (fun s (y : Ω) ↦ u₃' s ⟨y.1, Or.inl y.2⟩)
      (fun s (y : Ω) ↦ u₄' s ⟨y.1, Or.inl y.2⟩)
      (hsol'.toInteriorAbstract hw hμ_bd) t ht
    have hext₃' : u₃' t = boundaryExtension G Ω w (fun y : Ω ↦ u₃' t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₃' t)).mp
        (hsol'.neumann_prey t ht_pos)
    have hext₄' : u₄' t = boundaryExtension G Ω w (fun y : Ω ↦ u₄' t ⟨y.1, Or.inl y.2⟩) :=
      (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₄' t)).mp
        (hsol'.neumann_pred t ht_pos)
    have hfun₃ : uInt t = fun y : Ω ↦ u₃' t ⟨y.1, Or.inl y.2⟩ :=
      funext fun y ↦ (h_agree_int y).1
    have hfun₄ : vInt t = fun y : Ω ↦ u₄' t ⟨y.1, Or.inl y.2⟩ :=
      funext fun y ↦ (h_agree_int y).2
    rw [hu₃_t ht_pos, hext₃', hfun₃, hu₄_t ht_pos, hext₄', hfun₄]
    exact ⟨rfl, rfl⟩

/-- Uniqueness on `[0, ∞)` of interior-continuous Neumann solutions. -/
theorem neumannParabolic_unique_interior
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    {u₃ u₄ u₃' u₄' : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄)
    (hsol' : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃' u₄') :
    ∀ t ≥ 0, ∀ x : closureVertices G Ω, u₃ t x = u₃' t x ∧ u₄ t x = u₄' t x := by
  obtain ⟨u, v, _, _, huniq⟩ := neumannParabolic_existsUnique_interior hw hμ hd₁ hd₂
    ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀
  intro t ht x
  obtain ⟨h1, h2⟩ := huniq u₃ u₄ hsol t ht x
  obtain ⟨h1', h2'⟩ := huniq u₃' u₄' hsol' t ht x
  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩

/-- Global existence, invariant-rectangle bounds, and uniqueness on `[0, ∞)` of globally
continuous Neumann solutions under boundary compatibility of `(u₀, v₀)` on `∂Ω`. -/
theorem neumannParabolic_existsUnique_compatible
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    (hcompat_prey : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u₀ z = 0)
    (hcompat_pred : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ v₀ z = 0) :
    ∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
      IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄ ∧
        (∀ t ≥ 0, ∀ x : closureVertices G Ω,
          (0 ≤ u₃ t x ∧ u₃ t x ≤ neumannPreyBound a₁ b₁ u₀) ∧
            (0 ≤ u₄ t x ∧ u₄ t x ≤ neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀)) ∧
        (∀ u₃' u₄' : ℝ → closureVertices G Ω → ℝ,
          IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃' u₄' →
          ∀ t ≥ 0, ∀ x : closureVertices G Ω, u₃ t x = u₃' t x ∧ u₄ t x = u₄' t x) := by
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  obtain ⟨u₃, u₄, hsol, hbounds, huniq⟩ := neumannParabolic_existsUnique_interior hw hμ
    hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀
  exact ⟨u₃, u₄,
    isNeumannSolution_of_interior_of_compat hw hμ_bd hcompat_prey hcompat_pred hsol,
    hbounds, fun u₃' u₄' hsol' t ht x ↦ huniq u₃' u₄' hsol'.toInterior t ht x⟩

/-- Uniqueness on `[0, ∞)` of globally continuous Neumann solutions. -/
theorem neumannParabolic_unique_compatible
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    {u₃ u₄ u₃' u₄' : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄)
    (hsol' : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃' u₄') :
    ∀ t ≥ 0, ∀ x : closureVertices G Ω, u₃ t x = u₃' t x ∧ u₄ t x = u₄' t x :=
  neumannParabolic_unique_interior hw hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀
    hsol.toInterior hsol'.toInterior

private lemma subgraphLaplacian_lower_bound {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    {f : closureVertices G Ω → ℝ} (hf : ∀ y, 0 ≤ f y) (x : closureVertices G Ω)
    [Fintype ((closureGraph G Ω).neighborSet x)] :
    -((μ x.1)⁻¹ * ∑ y ∈ (closureGraph G Ω).neighborFinset x, w y.1 x.1) * f x ≤
      subgraphLaplacian G Ω w μ f x :=
  graphLaplacian_lower_bound (G := closureGraph G Ω) (w := fun a b ↦ w a.1 b.1)
    (μ := fun a ↦ μ a.1) (fun a b h ↦ hw a.1 b.1 h.1) (fun a ↦ hμ a.1 a.2) hf x

private lemma boundaryExtension_pos_at_boundary_of_adj {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} (hw : ∀ x y, G.Adj x y → 0 < w x y)
    {f : Ω → ℝ} (hf : ∀ y : Ω, 0 ≤ f y)
    {a : Ω} (ha : 0 < f a) {z : V} (hz : z ∈ vertexBoundary G Ω) (haz : G.Adj a.1 z) :
    0 < boundaryExtension G Ω w f ⟨z, Or.inr hz⟩ := by
  classical
  have hfin := Fintype.ofFinite V
  rw [boundaryExtension_boundary_eq_sum G Ω w f ⟨z, Or.inr hz⟩ hz.1]
  set S := Finset.univ.filter (fun y : Ω ↦ G.Adj z y.1)
  have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, (G.adj_comm a.1 z).mp haz⟩
  have hW : 0 < ∑ y ∈ S, w z y.1 :=
    Finset.sum_pos' (fun y hy ↦ (hw z y.1 (Finset.mem_filter.mp hy).2).le)
      ⟨a, ha_mem, hw z a.1 ((G.adj_comm a.1 z).mp haz)⟩
  have hnum : 0 < ∑ y ∈ S, w z y.1 * f y :=
    Finset.sum_pos' (fun y hy ↦ mul_nonneg (hw z y.1 (Finset.mem_filter.mp hy).2).le (hf y))
      ⟨a, ha_mem, mul_pos (hw z a.1 ((G.adj_comm a.1 z).mp haz)) ha⟩
  exact mul_pos (inv_pos.mpr hW) hnum

private lemma subgraphLaplacian_pos_of_effective_adj {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    {f : closureVertices G Ω → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hext : f = boundaryExtension G Ω w (fun y : Ω ↦ f ⟨y.1, Or.inl y.2⟩))
    {a b : Ω}
    (hadj : G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1)
    (ha : 0 < f ⟨a.1, Or.inl a.2⟩) (hb : f ⟨b.1, Or.inl b.2⟩ = 0) :
    0 < subgraphLaplacian G Ω w μ f ⟨b.1, Or.inl b.2⟩ := by
  rcases hadj with hab | ⟨z, hz, haz, hzb⟩
  · exact graphLaplacian_pos_of_adj_pos (G := closureGraph G Ω) (w := fun p q ↦ w p.1 q.1)
      (μ := fun p ↦ μ p.1) (fun p q h ↦ hw p.1 q.1 h.1) (fun p ↦ hμ p.1 p.2) hf
      ⟨hab, Or.inl a.2⟩ ha hb
  · have hz_pos : 0 < f ⟨z, Or.inr hz⟩ := by
      rw [hext]
      exact boundaryExtension_pos_at_boundary_of_adj hw (fun y : Ω ↦ hf ⟨y.1, Or.inl y.2⟩)
        ha hz haz
    exact graphLaplacian_pos_of_adj_pos (G := closureGraph G Ω) (w := fun p q ↦ w p.1 q.1)
      (μ := fun p ↦ μ p.1) (fun p q h ↦ hw p.1 q.1 h.1) (fun p ↦ hμ p.1 p.2) hf
      ⟨hzb, Or.inr b.2⟩ hz_pos hb

/-- Strict positivity for `t > 0` on all of `barΩ` when `closureGraph G Ω` is connected and the
initial data `(u₀, v₀)` are nonnegative on `barΩ` and not identically zero on `Ω`. -/
theorem neumannParabolic_pos_interior
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : (closureGraph G Ω).Connected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : Ω, u₀ ⟨x₀.1, Or.inl x₀.2⟩ ≠ 0)
    (hv₀_ne : ∃ y₀ : Ω, v₀ ⟨y₀.1, Or.inl y₀.2⟩ ≠ 0)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannInteriorSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    ∀ t > 0, ∀ x : closureVertices G Ω, 0 < u₃ t x ∧ 0 < u₄ t x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (closureVertices G Ω) := Fintype.ofFinite _
  have : Nonempty (closureVertices G Ω) := hconn.nonempty
  have hw_nn : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y h ↦ (hw x y h).le
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  have hbounds := neumannParabolic_bounds_interior hw hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
    hu₀ hv₀ hsol
  set M₃ := neumannPreyBound a₁ b₁ u₀
  set M₄ := neumannPredBound a₁ a₂ b₁ b₂ c₂ u₀ v₀
  set Dsup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : closureVertices G Ω ↦
    (μ x.1)⁻¹ * ∑ y ∈ (closureGraph G Ω).neighborFinset x, w y.1 x.1)
  have hDsup_le : ∀ x : closureVertices G Ω,
      (μ x.1)⁻¹ * ∑ y ∈ (closureGraph G Ω).neighborFinset x, w y.1 x.1 ≤ Dsup :=
    fun x ↦ Finset.le_sup'
      (f := fun z : closureVertices G Ω ↦
        (μ z.1)⁻¹ * ∑ y ∈ (closureGraph G Ω).neighborFinset z, w y.1 z.1)
      (Finset.mem_univ x)
  set K₃ : ℝ := d₁ * Dsup + |a₁| + b₁ * M₃ + c₁ * M₄
  set K₄ : ℝ := d₂ * Dsup + |a₂| + c₂ * M₄
  obtain ⟨x₀, hx₀_ne⟩ := hu₀_ne
  obtain ⟨y₀, hy₀_ne⟩ := hv₀_ne
  have hx₀_pos : 0 < u₃ 0 ⟨x₀.1, Or.inl x₀.2⟩ := by
    rw [hsol.init_prey]; exact lt_of_le_of_ne (hu₀ _) hx₀_ne.symm
  have hy₀_pos : 0 < u₄ 0 ⟨y₀.1, Or.inl y₀.2⟩ := by
    rw [hsol.init_pred]; exact lt_of_le_of_ne (hv₀ _) hy₀_ne.symm
  have hu₃_int_pos : ∀ x : Ω, ∀ t > 0, 0 < u₃ t ⟨x.1, Or.inl x.2⟩ := fun x ↦
    scalar_pos_of_reflTransGen (R := fun a b : Ω ↦
        G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1)
      (K := K₃)
      (fun t ht y ↦ (hbounds t ht ⟨y.1, Or.inl y.2⟩).1.1)
      (fun y ↦ hsol.continuousOn_prey ⟨y.1, Or.inl y.2⟩ y.2)
      (fun t ht y ↦ hsol.hasDerivAt_prey t ht ⟨y.1, Or.inl y.2⟩ y.2)
      (fun t ht y ↦ by
        set y' : closureVertices G Ω := ⟨y.1, Or.inl y.2⟩
        have hunn : 0 ≤ u₃ t y' := (hbounds t ht.le y').1.1
        have hule : u₃ t y' ≤ M₃ := (hbounds t ht.le y').1.2
        have hvle : u₄ t y' ≤ M₄ := (hbounds t ht.le y').2.2
        have hlap := subgraphLaplacian_lower_bound hw_nn hμ (fun z ↦ (hbounds t ht.le z).1.1) y'
        have hlap' : -Dsup * u₃ t y' ≤ subgraphLaplacian G Ω w μ (u₃ t) y' :=
          le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hDsup_le y')) hunn) hlap
        have hreact : -(|a₁| + b₁ * M₃ + c₁ * M₄) ≤ a₁ - b₁ * u₃ t y' - c₁ * u₄ t y' := by
          have ha : -|a₁| ≤ a₁ := neg_abs_le a₁
          have hb : b₁ * u₃ t y' ≤ b₁ * M₃ := mul_le_mul_of_nonneg_left hule hb₁.le
          have hc : c₁ * u₄ t y' ≤ c₁ * M₄ := mul_le_mul_of_nonneg_left hvle hc₁.le
          linarith
        have hreact' : -(|a₁| + b₁ * M₃ + c₁ * M₄) * u₃ t y' ≤
            u₃ t y' * (a₁ - b₁ * u₃ t y' - c₁ * u₄ t y') := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hreact hunn
        have hd_lap : -(d₁ * Dsup) * u₃ t y' ≤ d₁ * subgraphLaplacian G Ω w μ (u₃ t) y' := by
          have := mul_le_mul_of_nonneg_left hlap' hd₁.le
          linarith
        dsimp only [K₃]; linarith)
      (fun a b hadj ha_pos s hs hb_zero ↦ by
        have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₃ s)).mp
          (hsol.neumann_prey s hs)
        have hlap_pos := subgraphLaplacian_pos_of_effective_adj hw hμ
          (fun z ↦ (hbounds s hs.le z).1.1) hext hadj (ha_pos s hs) hb_zero
        rw [hb_zero, zero_mul, add_zero]
        exact mul_pos hd₁ hlap_pos)
      (reflTransGen_interiorAdj_of_closure_connected G Ω hconn x₀ x) hx₀_pos
  have hu₄_int_pos : ∀ x : Ω, ∀ t > 0, 0 < u₄ t ⟨x.1, Or.inl x.2⟩ := fun x ↦
    scalar_pos_of_reflTransGen (R := fun a b : Ω ↦
        G.Adj a.1 b.1 ∨ ∃ z ∈ vertexBoundary G Ω, G.Adj a.1 z ∧ G.Adj z b.1)
      (K := K₄)
      (fun t ht y ↦ (hbounds t ht ⟨y.1, Or.inl y.2⟩).2.1)
      (fun y ↦ hsol.continuousOn_pred ⟨y.1, Or.inl y.2⟩ y.2)
      (fun t ht y ↦ hsol.hasDerivAt_pred t ht ⟨y.1, Or.inl y.2⟩ y.2)
      (fun t ht y ↦ by
        set y' : closureVertices G Ω := ⟨y.1, Or.inl y.2⟩
        have hunn : 0 ≤ u₃ t y' := (hbounds t ht.le y').1.1
        have hvnn : 0 ≤ u₄ t y' := (hbounds t ht.le y').2.1
        have hvle : u₄ t y' ≤ M₄ := (hbounds t ht.le y').2.2
        have hlap := subgraphLaplacian_lower_bound hw_nn hμ (fun z ↦ (hbounds t ht.le z).2.1) y'
        have hlap' : -Dsup * u₄ t y' ≤ subgraphLaplacian G Ω w μ (u₄ t) y' :=
          le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hDsup_le y')) hvnn) hlap
        have hreact : -(|a₂| + c₂ * M₄) ≤ a₂ + b₂ * u₃ t y' - c₂ * u₄ t y' := by
          have ha : -|a₂| ≤ a₂ := neg_abs_le a₂
          have hb : 0 ≤ b₂ * u₃ t y' := mul_nonneg hb₂.le hunn
          have hc : c₂ * u₄ t y' ≤ c₂ * M₄ := mul_le_mul_of_nonneg_left hvle hc₂.le
          linarith
        have hreact' : -(|a₂| + c₂ * M₄) * u₄ t y' ≤
            u₄ t y' * (a₂ + b₂ * u₃ t y' - c₂ * u₄ t y') := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hreact hvnn
        have hd_lap : -(d₂ * Dsup) * u₄ t y' ≤ d₂ * subgraphLaplacian G Ω w μ (u₄ t) y' := by
          have := mul_le_mul_of_nonneg_left hlap' hd₂.le
          linarith
        dsimp only [K₄]; linarith)
      (fun a b hadj ha_pos s hs hb_zero ↦ by
        have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₄ s)).mp
          (hsol.neumann_pred s hs)
        have hlap_pos := subgraphLaplacian_pos_of_effective_adj hw hμ
          (fun z ↦ (hbounds s hs.le z).2.1) hext hadj (ha_pos s hs) hb_zero
        rw [hb_zero, zero_mul, add_zero]
        exact mul_pos hd₂ hlap_pos)
      (reflTransGen_interiorAdj_of_closure_connected G Ω hconn y₀ x) hy₀_pos
  intro t ht x
  have hext₃ : u₃ t = boundaryExtension G Ω w (fun y : Ω ↦ u₃ t ⟨y.1, Or.inl y.2⟩) :=
    (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₃ t)).mp (hsol.neumann_prey t ht)
  have hext₄ : u₄ t = boundaryExtension G Ω w (fun y : Ω ↦ u₄ t ⟨y.1, Or.inl y.2⟩) :=
    (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ_bd (u₄ t)).mp (hsol.neumann_pred t ht)
  refine ⟨?_, ?_⟩
  · rw [hext₃]
    exact lt_boundaryExtension_of_forall_lt G Ω w _ 0 hw (fun y ↦ hu₃_int_pos y t ht) x
  · rw [hext₄]
    exact lt_boundaryExtension_of_forall_lt G Ω w _ 0 hw (fun y ↦ hu₄_int_pos y t ht) x

private lemma exists_interior_ne_zero_of_compat {G : SimpleGraph V} {Ω : Set V}
    {w : V → V → ℝ} {μ : V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0)
    {u₀ : closureVertices G Ω → ℝ}
    (hcompat : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u₀ z = 0)
    (hne : ∃ x₀ : closureVertices G Ω, u₀ x₀ ≠ 0) :
    ∃ x₀ : Ω, u₀ ⟨x₀.1, Or.inl x₀.2⟩ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hext := (eq_boundaryExtension_iff_normalDeriv_zero G Ω w μ hw hμ u₀).mp hcompat
  have hzero : (fun y : Ω ↦ u₀ ⟨y.1, Or.inl y.2⟩) = 0 := funext hall
  obtain ⟨x₀, hx₀⟩ := hne
  apply hx₀
  rw [hext, hzero]
  exact congrFun ((boundaryExtensionLinearMap G Ω w).map_zero) x₀

/-- Strict positivity for `t > 0` on all of `barΩ` for globally continuous Neumann solutions
whose initial data `(u₀, v₀)` are nonnegative and not identically zero on `barΩ`. -/
theorem neumannParabolic_pos_compatible
    {G : SimpleGraph V} {Ω : Set V} {w : V → V → ℝ} {μ : V → ℝ}
    {d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hconn : (closureGraph G Ω).Connected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hμ : ∀ x ∈ closureVertices G Ω, 0 < μ x)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u₀ v₀ : closureVertices G Ω → ℝ}
    (hu₀ : ∀ x : closureVertices G Ω, 0 ≤ u₀ x) (hv₀ : ∀ x : closureVertices G Ω, 0 ≤ v₀ x)
    (hu₀_ne : ∃ x₀ : closureVertices G Ω, u₀ x₀ ≠ 0)
    (hv₀_ne : ∃ y₀ : closureVertices G Ω, v₀ y₀ ≠ 0)
    {u₃ u₄ : ℝ → closureVertices G Ω → ℝ}
    (hsol : IsNeumannSolution G Ω w μ d₁ d₂ a₁ a₂ b₁ b₂ c₁ c₂ u₀ v₀ u₃ u₄) :
    ∀ t > 0, ∀ x : closureVertices G Ω, 0 < u₃ t x ∧ 0 < u₄ t x := by
  have hμ_bd : ∀ z ∈ vertexBoundary G Ω, μ z ≠ 0 :=
    fun z hz ↦ (hμ z (vertexBoundary_subset_closureVertices G Ω hz)).ne'
  exact neumannParabolic_pos_interior hconn hw hμ hd₁ hd₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hu₀ hv₀
    (exists_interior_ne_zero_of_compat hw hμ_bd
      (fun z hz ↦ (normalDeriv_init_eq_zero_of_isNeumannSolution hsol z hz).1) hu₀_ne)
    (exists_interior_ne_zero_of_compat hw hμ_bd
      (fun z hz ↦ (normalDeriv_init_eq_zero_of_isNeumannSolution hsol z hz).2) hv₀_ne)
    hsol.toInterior

end NeumannParabolic

end Papers.arxiv_2210_04507
