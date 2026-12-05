module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hillel Sanhedrai, Shlomo Havlin, "External
   field and critical exponents in controlling dynamics on complex networks", arXiv:2208.03187
   (v1), https://arxiv.org/abs/2208.03187, DOI: https://doi.org/10.1088/1367-2630/acb45a.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barzel–Barabási Network Dynamics and Mean-Field Control Reduction

This module formalizes the network connectivity moments, the Barzel–Barabási nonlinear network
dynamics with pinned node control, the neighbor-weighted order parameter, and the mean-field
dynamic and steady-state equations.

## Main declarations

* `Papers.arxiv_2208_03187.meanDegree`, `secondDegreeMoment`, `avgNeighborDegree`, `connectivity`:
  degree moments $\langle k \rangle$, $\langle k^2 \rangle$, $\kappa = \langle k^2 \rangle /
  \langle k \rangle$, and effective connectivity $\mathcal{S} = \omega \kappa$.
* `Papers.arxiv_2208_03187.barzelBarabasiRhs`: right-hand side of the Barzel–Barabási ODE
  $\dot{x}_i = M_0(x_i) + \omega \sum_j A_{ij} M_1(x_i) M_2(x_j)$.
* `Papers.arxiv_2208_03187.orderParam`: degree-weighted order parameter $\bar{\mathbf{x}}$ over
  the unforced (dynamic) vertex set $\mathcal{D} = V \setminus \mathcal{F}$.
* `Papers.arxiv_2208_03187.degree_weighted_forced_rhs_exact`: exact algebraic reduction of the
  degree-weighted dynamics on $\mathcal{D}$ under homogeneous free-node states.
* `Papers.arxiv_2208_03187.meanFieldForcedRhs`, `steadyStateConnectivity`,
  `freeSteadyStateConnectivity`: mean-field dynamic ODE and steady-state connectivity relations.

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 2 ("Controlling system dynamics"),
  Eqs. , , , , ,
  and Section 5 ("Transient critical exponents"), Eq. .

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Finset SimpleGraph

public section

section NetworkMoments

variable {V : Type*} [Fintype V]

/-- Mean degree $\langle k \rangle = \frac{1}{N} \sum_{i \in V} k_i$ of a finite simple graph. -/
noncomputable def meanDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ i : V, (G.degree i : ℝ)) / Fintype.card V

/-- Second moment of the degree distribution
$\langle k^2 \rangle = \frac{1}{N} \sum_{i \in V} k_i^2$. -/
noncomputable def secondDegreeMoment (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ i : V, (G.degree i : ℝ) ^ 2) / Fintype.card V

/-- Average degree of a random neighbor $\kappa = \langle k^2 \rangle / \langle k \rangle$. -/
noncomputable def avgNeighborDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  secondDegreeMoment G / meanDegree G

/-- Effective network connectivity $\mathcal{S} = \omega \kappa$ for interaction weight $\omega$. -/
noncomputable def connectivity (G : SimpleGraph V) [DecidableRel G.Adj] (ω : ℝ) : ℝ :=
  ω * avgNeighborDegree G

lemma meanDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    meanDegree G = (∑ i : V, (G.degree i : ℝ)) / Fintype.card V := by
  unfold meanDegree; rfl

lemma secondDegreeMoment_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondDegreeMoment G = (∑ i : V, (G.degree i : ℝ) ^ 2) / Fintype.card V := by
  unfold secondDegreeMoment; rfl

lemma avgNeighborDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgNeighborDegree G = secondDegreeMoment G / meanDegree G := by
  unfold avgNeighborDegree; rfl

lemma connectivity_def (G : SimpleGraph V) [DecidableRel G.Adj] (ω : ℝ) :
    connectivity G ω = ω * avgNeighborDegree G := by
  unfold connectivity; rfl

/-- Clearing the cardinality denominator in `meanDegree`. -/
theorem meanDegree_mul_card (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 0 < Fintype.card V) :
    meanDegree G * Fintype.card V = ∑ i : V, (G.degree i : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  rw [meanDegree_def, div_mul_cancel₀ _ hcard]

/-- Equivalent ratio expression $\kappa = (\sum_i k_i^2) / (\sum_i k_i)$ when the vertex set is
nonempty. -/
theorem avgNeighborDegree_eq_sum_sq_div_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 0 < Fintype.card V) :
    avgNeighborDegree G = (∑ i : V, (G.degree i : ℝ) ^ 2) / (∑ i : V, (G.degree i : ℝ)) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  rw [avgNeighborDegree_def, secondDegreeMoment_def, meanDegree_def,
    div_div_div_cancel_right₀ hcard]

end NetworkMoments

section ForcedPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-hand side of the Barzel–Barabási equation
$\dot{x}_i = M_0(x_i) + \omega \sum_{j} A_{ij} M_1(x_i) M_2(x_j)$ on a simple graph `G`. -/
noncomputable def barzelBarabasiRhs (G : SimpleGraph V) [DecidableRel G.Adj]
    (M₀ M₁ M₂ : ℝ → ℝ) (ω : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  M₀ (x i) + ω * ∑ j ∈ G.neighborFinset i, M₁ (x i) * M₂ (x j)

/-- Fraction $\rho = |\mathcal{F}| / N$ of externally controlled nodes. -/
noncomputable def forcingFraction (F : Finset V) : ℝ :=
  (F.card : ℝ) / Fintype.card V

/-- Free neighbors of node $j$ inside $\mathcal{D} = V \setminus \mathcal{F}$. -/
def freeNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (j : V) : Finset V :=
  G.neighborFinset j \ F

/-- Forced neighbors of node $j$ inside $\mathcal{F}$. -/
def forcedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (j : V) : Finset V :=
  G.neighborFinset j ∩ F

/-- Average internal free-to-free degree
$\langle k_{\mathcal{D}\to\mathcal{D}} \rangle =
\frac{1}{|\mathcal{D}|} \sum_{j \in \mathcal{D}} k_j^{\mathcal{D}\to\mathcal{D}}$. -/
noncomputable def meanFreeToFreeDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) : ℝ :=
  (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) / (univ \ F).card

/-- Order parameter $\bar{\mathbf{x}}$ defined as the $k^{\mathcal{D}\to\mathcal{D}}$-weighted
average of activities $x_j$ over free nodes $j \in \mathcal{D} = V \setminus \mathcal{F}$. -/
noncomputable def orderParam (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (x : V → ℝ) : ℝ :=
  (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * x j) /
    (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ))

/-- Literal formula matching Eq. :
$\bar{\mathbf{x}} = \frac{1}{|\mathcal{D}| \langle k_{\mathcal{D}\to\mathcal{D}} \rangle}
\sum_{j \in \mathcal{D}} k_j^{\mathcal{D}\to\mathcal{D}} x_j$. -/
theorem orderParam_eq_div_card_mul_meanFreeDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (x : V → ℝ) (hD : (univ \ F).Nonempty) :
    orderParam G F x =
      (1 / (((univ \ F).card : ℝ) * meanFreeToFreeDegree G F)) *
        ∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * x j := by
  have hcard : ((univ \ F).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  rw [orderParam, meanFreeToFreeDegree, mul_div_cancel₀ _ hcard, one_div, inv_mul_eq_div]

/-- Mean degree within $\mathcal{D}$ of a node reached by following a link within $\mathcal{D}$,
$\kappa_{\mathcal{D}\to\mathcal{D}}$. -/
noncomputable def freeToFreeAvgNeighborDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) : ℝ :=
  (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) ^ 2) /
    (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ))

/-- Mean degree within $\mathcal{F}$ of a node reached by following a link within $\mathcal{D}$,
$\kappa_{\mathcal{D}\to\mathcal{F}}$. -/
noncomputable def freeToForcedAvgNeighborDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) : ℝ :=
  (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * ((forcedNeighbors G F j).card : ℝ)) /
    (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ))

/-- Every neighbor of $j$ lies either in $\mathcal{D}$ or in $\mathcal{F}$, so
$k_j^{\mathcal{D}\to\mathcal{D}} + k_j^{\mathcal{D}\to\mathcal{F}} = k_j$. -/
theorem free_plus_forced_degree (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (j : V) :
    (freeNeighbors G F j).card + (forcedNeighbors G F j).card = G.degree j := by
  rw [freeNeighbors, forcedNeighbors, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma barzelBarabasiRhs_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (M₀ M₁ M₂ : ℝ → ℝ) (ω : ℝ) (x : V → ℝ) (i : V) :
    barzelBarabasiRhs G M₀ M₁ M₂ ω x i =
      M₀ (x i) + ω * ∑ j ∈ G.neighborFinset i, M₁ (x i) * M₂ (x j) := by
  unfold barzelBarabasiRhs; rfl

lemma freeNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (j : V) :
    freeNeighbors G F j = G.neighborFinset j \ F := by
  unfold freeNeighbors; rfl

lemma forcedNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (j : V) :
    forcedNeighbors G F j = G.neighborFinset j ∩ F := by
  unfold forcedNeighbors; rfl

omit [DecidableEq V] in
lemma forcingFraction_def (F : Finset V) :
    forcingFraction F = (F.card : ℝ) / Fintype.card V := by
  unfold forcingFraction; rfl

lemma meanFreeToFreeDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    meanFreeToFreeDegree G F =
      (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) / (univ \ F).card := by
  unfold meanFreeToFreeDegree; rfl

lemma orderParam_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (x : V → ℝ) :
    orderParam G F x =
      (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * x j) /
        (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) := by
  unfold orderParam; rfl

lemma freeToFreeAvgNeighborDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    freeToFreeAvgNeighborDegree G F =
      (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) ^ 2) /
        (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) := by
  unfold freeToFreeAvgNeighborDegree; rfl

lemma freeToForcedAvgNeighborDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    freeToForcedAvgNeighborDegree G F =
      (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * ((forcedNeighbors G F j).card : ℝ)) /
        (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) := by
  unfold freeToForcedAvgNeighborDegree; rfl

/-- When all free nodes share a common activity $x_0$ and at least one link lies inside
$\mathcal{D}$, the order parameter $\bar{\mathbf{x}}$ equals $x_0$. -/
theorem orderParam_const (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (x : V → ℝ)
    (x₀ : ℝ) (hx : ∀ j ∈ univ \ F, x j = x₀)
    (hden : ∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) ≠ 0) :
    orderParam G F x = x₀ := by
  unfold orderParam
  have hsum :
      ∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ) * x j =
        (∑ j ∈ univ \ F, ((freeNeighbors G F j).card : ℝ)) * x₀ := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hx j hj]
  rw [hsum, mul_div_cancel_left₀ _ hden]

/-- Exact algebraic reduction of the $k^{\mathcal{D}\to\mathcal{D}}$-weighted average of the
Barzel–Barabási dynamics over $\mathcal{D}$ when $x_i = x_0$ on $\mathcal{D}$ and $x_i = \Delta$
on $\mathcal{F}$. -/
theorem degree_weighted_forced_rhs_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (M₀ M₁ M₂ : ℝ → ℝ) (ω x₀ Δ : ℝ) (x : V → ℝ)
    (hxD : ∀ i ∈ univ \ F, x i = x₀) (hxF : ∀ i ∈ F, x i = Δ)
    (hden : ∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) ≠ 0) :
    (∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) * barzelBarabasiRhs G M₀ M₁ M₂ ω x i) /
        (∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ)) =
      M₀ x₀ + ω * M₁ x₀ *
        (freeToFreeAvgNeighborDegree G F * M₂ x₀ +
          freeToForcedAvgNeighborDegree G F * M₂ Δ) := by
  have hpoint : ∀ i ∈ univ \ F,
      barzelBarabasiRhs G M₀ M₁ M₂ ω x i =
        M₀ x₀ + ω * M₁ x₀ *
          (((freeNeighbors G F i).card : ℝ) * M₂ x₀ +
            ((forcedNeighbors G F i).card : ℝ) * M₂ Δ) := by
    intro i hi
    unfold barzelBarabasiRhs
    rw [hxD i hi]
    have hsplit :
        ∑ j ∈ G.neighborFinset i, M₁ x₀ * M₂ (x j) =
          (∑ j ∈ freeNeighbors G F i, M₁ x₀ * M₂ (x j)) +
            (∑ j ∈ forcedNeighbors G F i, M₁ x₀ * M₂ (x j)) := by
      rw [freeNeighbors, forcedNeighbors, ← sum_union (disjoint_sdiff_inter _ _),
        sdiff_union_inter]
    have hfree :
        ∑ j ∈ freeNeighbors G F i, M₁ x₀ * M₂ (x j) =
          ((freeNeighbors G F i).card : ℝ) * (M₁ x₀ * M₂ x₀) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjD : j ∈ univ \ F := mem_sdiff.mpr ⟨mem_univ j, (mem_sdiff.mp hj).2⟩
      rw [hxD j hjD]
    have hforced :
        ∑ j ∈ forcedNeighbors G F i, M₁ x₀ * M₂ (x j) =
          ((forcedNeighbors G F i).card : ℝ) * (M₁ x₀ * M₂ Δ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [hxF j (mem_inter.mp hj).2]
    rw [hsplit, hfree, hforced]
    ring
  have hnum :
      ∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) * barzelBarabasiRhs G M₀ M₁ M₂ ω x i =
        (∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ)) * M₀ x₀ +
          ω * M₁ x₀ *
            ((∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) ^ 2) * M₂ x₀ +
              (∑ i ∈ univ \ F,
                ((freeNeighbors G F i).card : ℝ) * ((forcedNeighbors G F i).card : ℝ)) * M₂ Δ) := by
    calc
      ∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) * barzelBarabasiRhs G M₀ M₁ M₂ ω x i
          = ∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) *
              (M₀ x₀ + ω * M₁ x₀ *
                (((freeNeighbors G F i).card : ℝ) * M₂ x₀ +
                  ((forcedNeighbors G F i).card : ℝ) * M₂ Δ)) :=
            sum_congr rfl fun i hi ↦ by rw [hpoint i hi]
      _ = ∑ i ∈ univ \ F,
            (((freeNeighbors G F i).card : ℝ) * M₀ x₀ +
              ω * M₁ x₀ * (((freeNeighbors G F i).card : ℝ) ^ 2 * M₂ x₀ +
                ((freeNeighbors G F i).card : ℝ) * ((forcedNeighbors G F i).card : ℝ) * M₂ Δ)) :=
            sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) * M₀ x₀) +
            ω * M₁ x₀ *
              ((∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) ^ 2 * M₂ x₀) +
                (∑ i ∈ univ \ F,
                  ((freeNeighbors G F i).card : ℝ) *
                    ((forcedNeighbors G F i).card : ℝ) * M₂ Δ)) := by
            rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
      _ = (∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ)) * M₀ x₀ +
            ω * M₁ x₀ *
              ((∑ i ∈ univ \ F, ((freeNeighbors G F i).card : ℝ) ^ 2) * M₂ x₀ +
                (∑ i ∈ univ \ F,
                  ((freeNeighbors G F i).card : ℝ) *
                    ((forcedNeighbors G F i).card : ℝ)) * M₂ Δ) := by
            rw [← sum_mul, ← sum_mul, ← sum_mul]
  rw [hnum, freeToFreeAvgNeighborDegree, freeToForcedAvgNeighborDegree]
  field_simp [hden]

end ForcedPartition

section MeanFieldEquations

/-- Mean-field dynamical ODE right-hand side for the order parameter $\bar{\mathbf{x}}$ under
connectivity $\mathcal{S}$, forced fraction $\rho$, and forcing value $\Delta$
(Eq. ). -/
noncomputable def meanFieldForcedRhs (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) : ℝ :=
  M₀ x + S * M₁ x * ((1 - ρ) * M₂ x + ρ * M₂ Δ)

/-- Mean-field steady-state connectivity curve $\mathcal{S}(\bar{\mathbf{x}}, \rho)$ solving
`meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ x = 0` (Eq. ). -/
noncomputable def steadyStateConnectivity (M₀ M₁ M₂ : ℝ → ℝ) (ρ Δ x : ℝ) : ℝ :=
  -M₀ x / ((1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ)

/-- Unforced ($\rho = 0$) steady-state connectivity curve $\mathcal{S}_0(\bar{\mathbf{x}}) =
-M_0(\bar{\mathbf{x}}) / (M_1(\bar{\mathbf{x}}) M_2(\bar{\mathbf{x}}))$. -/
noncomputable def freeSteadyStateConnectivity (M₀ M₁ M₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -M₀ x / (M₁ x * M₂ x)

lemma meanFieldForcedRhs_def (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ) :
    meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ x =
      M₀ x + S * M₁ x * ((1 - ρ) * M₂ x + ρ * M₂ Δ) := by
  unfold meanFieldForcedRhs; rfl

lemma steadyStateConnectivity_def (M₀ M₁ M₂ : ℝ → ℝ) (ρ Δ x : ℝ) :
    steadyStateConnectivity M₀ M₁ M₂ ρ Δ x =
      -M₀ x / ((1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) := by
  unfold steadyStateConnectivity; rfl

lemma freeSteadyStateConnectivity_def (M₀ M₁ M₂ : ℝ → ℝ) (x : ℝ) :
    freeSteadyStateConnectivity M₀ M₁ M₂ x = -M₀ x / (M₁ x * M₂ x) := by
  unfold freeSteadyStateConnectivity; rfl

/-- At $\rho = 0$, the forced steady-state connectivity reduces to the free steady-state
connectivity. -/
@[simp]
theorem steadyStateConnectivity_zero (M₀ M₁ M₂ : ℝ → ℝ) (Δ x : ℝ) :
    steadyStateConnectivity M₀ M₁ M₂ 0 Δ x = freeSteadyStateConnectivity M₀ M₁ M₂ x := by
  rw [steadyStateConnectivity_def, freeSteadyStateConnectivity_def]
  ring_nf

/-- Equivalence between steady state `meanFieldForcedRhs = 0` and
`S = steadyStateConnectivity` whenever the interaction denominator is nonzero. -/
theorem meanFieldForcedRhs_eq_zero_iff (M₀ M₁ M₂ : ℝ → ℝ) (S ρ Δ x : ℝ)
    (hden : (1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ ≠ 0) :
    meanFieldForcedRhs M₀ M₁ M₂ S ρ Δ x = 0 ↔
      S = steadyStateConnectivity M₀ M₁ M₂ ρ Δ x := by
  rw [meanFieldForcedRhs_def, steadyStateConnectivity_def]
  have hfac :
      S * M₁ x * ((1 - ρ) * M₂ x + ρ * M₂ Δ) =
        S * ((1 - ρ) * M₁ x * M₂ x + ρ * M₁ x * M₂ Δ) := by ring
  rw [hfac, eq_div_iff hden]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Non-vacuity benchmark: on the complete graph $K_4$ with 1 forced node ($\rho = 1/4$),
$\langle k \rangle = 3$, $\langle k^2 \rangle = 9$, $\kappa = 3$,
$\kappa_{\mathcal{D}\to\mathcal{D}} = 2$, and $\kappa_{\mathcal{D}\to\mathcal{F}} = 1$. -/
theorem completeGraph4_moments :
    meanDegree (⊤ : SimpleGraph (Fin 4)) = 3 ∧
      avgNeighborDegree (⊤ : SimpleGraph (Fin 4)) = 3 ∧
      forcingFraction ({0} : Finset (Fin 4)) = 1 / 4 ∧
      freeToFreeAvgNeighborDegree (⊤ : SimpleGraph (Fin 4)) ({0} : Finset (Fin 4)) = 2 ∧
      freeToForcedAvgNeighborDegree (⊤ : SimpleGraph (Fin 4)) ({0} : Finset (Fin 4)) = 1 := by
  have hdeg : ∀ i : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree i = 3 := by decide
  have hcardD : (univ \ ({0} : Finset (Fin 4))).card = 3 := by decide
  have hfree : ∀ j ∈ (univ \ ({0} : Finset (Fin 4))),
      (freeNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card = 2 := by decide
  have hforced : ∀ j ∈ (univ \ ({0} : Finset (Fin 4))),
      (forcedNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [meanDegree, hdeg]
  · simp [avgNeighborDegree, secondDegreeMoment, meanDegree, hdeg]
    norm_num
  · simp [forcingFraction]
  · unfold freeToFreeAvgNeighborDegree
    have hnum : ∑ j ∈ univ \ ({0} : Finset (Fin 4)),
        ((freeNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card : ℝ) ^ 2 = 12 := by
      rw [sum_congr rfl fun j hj ↦ by rw [hfree j hj]]
      simp [hcardD]
      norm_num
    have hden : ∑ j ∈ univ \ ({0} : Finset (Fin 4)),
        ((freeNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card : ℝ) = 6 := by
      rw [sum_congr rfl fun j hj ↦ by rw [hfree j hj]]
      simp [hcardD]
      norm_num
    rw [hnum, hden]
    norm_num
  · unfold freeToForcedAvgNeighborDegree
    have hnum : ∑ j ∈ univ \ ({0} : Finset (Fin 4)),
        ((freeNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card : ℝ) *
          ((forcedNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card : ℝ) = 6 := by
      rw [sum_congr rfl fun j hj ↦ by rw [hfree j hj, hforced j hj]]
      simp [hcardD]
      norm_num
    have hden : ∑ j ∈ univ \ ({0} : Finset (Fin 4)),
        ((freeNeighbors (⊤ : SimpleGraph (Fin 4)) {0} j).card : ℝ) = 6 := by
      rw [sum_congr rfl fun j hj ↦ by rw [hfree j hj]]
      simp [hcardD]
      norm_num
    rw [hnum, hden]
    norm_num

end MeanFieldEquations

end

end Papers.arxiv_2208_03187
