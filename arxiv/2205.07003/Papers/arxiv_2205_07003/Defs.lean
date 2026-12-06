/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.Strong

/-!
# Stochastic Aggregative Games and Distributed Operator Extrapolation: Definitions

Canonical carriers, payoff pseudo-gradient operators, Nash equilibrium and variational inequality
characterizations, time-varying doubly stochastic graph conditions, Bregman divergence, and the
distributed mirror descent algorithm with operator extrapolation for `arXiv:2205.07003`.

## Main declarations

- Carriers & aggregation: `StrategySpace`, `JointStrategy`, `jointStrategySet`,
  `jointStrategySet_nonempty`, `convex_jointStrategySet`, `isCompact_jointStrategySet`,
  `strategyAggregate`, `rivalAggregate`, `localAggOperator`, `continuousOn_localAggOperator`,
  `continuous_localAggOperator`, `pseudoGradComponent`, `pseudoGrad`, `continuousOn_pseudoGrad`,
  `continuous_pseudoGrad`.
- Equilibria & variational inequalities: `IsAggregativeNashEquilibrium`,
  `isAggregativeNashEquilibrium_iff`,
  `isAggregativeNashEquilibrium_iff_isVariationalInequalitySol`,
  `exists_aggregativeNashEquilibrium`,
  `existsUnique_aggregativeNashEquilibrium_of_stronglyMonotone`.
- Structural assumptions & constants: `IsStronglyConnectedUnion`, `IsValidGraphSequence`,
  `IsValidPayoffGame`, `playerBound`, `totalStrategyBound`, `nedicTheta`, `nedicBeta`,
  `consensusConstant`, `gradBound`, `IsLipschitzGame`, `IsStronglyMonotoneGame`.
- Bregman divergence & algorithm: `bregmanDiv`, `jointBregmanDiv`, `algConsensus`,
  `algStrategyUpdate`, `algAverageUpdate`, `AlgTrajectory`, `sum_v_eq_strategyAggregate`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 2.1 (`Automatica_OE_AggregativeGame_0301.tex:288-314`): `StrategySpace`,
    `JointStrategy`, `strategyAggregate`, `rivalAggregate`, `IsAggregativeNashEquilibrium`.
  - Section 2.2 (`Automatica_OE_AggregativeGame_0301.tex:315-380`, Assumption 1, Eq. (3)--(6)):
    `IsValidGraphSequence`, `IsValidPayoffGame`, `localAggOperator`,
    `continuousOn_localAggOperator`, `continuous_localAggOperator`, `pseudoGradComponent`,
    `pseudoGrad`, `continuousOn_pseudoGrad`,
    `continuous_pseudoGrad`, `isAggregativeNashEquilibrium_iff_isVariationalInequalitySol`,
    `exists_aggregativeNashEquilibrium`,
    `existsUnique_aggregativeNashEquilibrium_of_stronglyMonotone`, `playerBound`,
    `totalStrategyBound`, `consensusConstant`, `IsLipschitzGame`.
  - Section 3.1 (`Automatica_OE_AggregativeGame_0301.tex:407-455`, Eqs. (7)--(10)): `bregmanDiv`,
    `algConsensus`, `algStrategyUpdate`, `algAverageUpdate`, `AlgTrajectory`.
  - Section 3.2 (`Automatica_OE_AggregativeGame_0301.tex:473-534`, Eqs. (13), (20)):
    `jointBregmanDiv`, `IsStronglyMonotoneGame`, `gradBound`.
  - Section 4.3 (`Automatica_OE_AggregativeGame_0301.tex:887`, Eq. (47)):
    `sum_v_eq_strategyAggregate`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. Strategy Spaces, Aggregation Maps, and Pseudo-Gradient Operators -/

section CarriersAndOperators

/-- Local Euclidean strategy space $\mathbb{R}^m$ for each player. -/
abbrev StrategySpace (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Joint strategy profile space $(\mathbb{R}^m)^N$ equipped with the Euclidean $L^2$ product
inner product and norm. -/
abbrev JointStrategy (N m : ℕ) := PiLp 2 (fun _ : Fin N ↦ StrategySpace m)

/-- Cartesian product strategy set $X = \prod_{i=1}^N X_i \subseteq (\mathbb{R}^m)^N$. -/
def jointStrategySet {N m : ℕ} (X : Fin N → Set (StrategySpace m)) : Set (JointStrategy N m) :=
  {x | ∀ i, x i ∈ X i}

theorem jointStrategySet_def {N m : ℕ} (X : Fin N → Set (StrategySpace m)) :
    jointStrategySet X = {x | ∀ i, x i ∈ X i} := by
  unfold jointStrategySet; rfl

@[simp, grind =]
theorem mem_jointStrategySet {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {x : JointStrategy N m} :
    x ∈ jointStrategySet X ↔ ∀ i, x i ∈ X i := by
  unfold jointStrategySet; rfl

/-- Nonemptiness of $X = \prod_{i=1}^N X_i$ when each $X_i$ is nonempty. -/
theorem jointStrategySet_nonempty {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    (hne : ∀ i, (X i).Nonempty) :
    (jointStrategySet X).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ (hne i).some), fun i ↦ (hne i).some_mem⟩

/-- Convexity of $X = \prod_{i=1}^N X_i$ when each $X_i$ is convex. -/
theorem convex_jointStrategySet {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    (hconv : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (jointStrategySet X) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hconv i (hx i) (hy i) ha hb hab

/-- Compactness of $X = \prod_{i=1}^N X_i$ when each $X_i$ is compact. -/
theorem isCompact_jointStrategySet {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    (hcomp : ∀ i, IsCompact (X i)) :
    IsCompact (jointStrategySet X) := by
  have hpi : IsCompact (Set.univ.pi X) := isCompact_univ_pi hcomp
  have heq : jointStrategySet X =
      (WithLp.equiv 2 (Fin N → StrategySpace m)).symm '' (Set.univ.pi X) := by
    ext x
    simp only [mem_jointStrategySet, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [heq]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ StrategySpace m))

/-- Aggregate strategy $\sigma(\mathbf{x}) = \sum_{j=1}^N x_j \in \mathbb{R}^m$. -/
def strategyAggregate {N m : ℕ} (x : JointStrategy N m) : StrategySpace m :=
  ∑ j : Fin N, x j

theorem strategyAggregate_def {N m : ℕ} (x : JointStrategy N m) :
    strategyAggregate x = ∑ j : Fin N, x j := by
  unfold strategyAggregate; rfl

/-- Rival aggregate strategy $\sigma(\mathbf{x}_{-i}) = \sum_{j \neq i} x_j \in \mathbb{R}^m$. -/
def rivalAggregate {N m : ℕ} (x : JointStrategy N m) (i : Fin N) : StrategySpace m :=
  ∑ j ∈ Finset.univ.erase i, x j

theorem rivalAggregate_def {N m : ℕ} (x : JointStrategy N m) (i : Fin N) :
    rivalAggregate x i = ∑ j ∈ Finset.univ.erase i, x j := by
  unfold rivalAggregate; rfl

/-- Decomposition $\sigma(\mathbf{x}) = x_i + \sigma(\mathbf{x}_{-i})$. -/
theorem strategyAggregate_eq_add_rivalAggregate {N m : ℕ} (x : JointStrategy N m) (i : Fin N) :
    strategyAggregate x = x i + rivalAggregate x i := by
  rw [strategyAggregate_def, rivalAggregate_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)]

/-- Updating player $i$'s coordinate to $y$ shifts the aggregate to $y + \sigma(\mathbf{x}_{-i})$.
-/
theorem strategyAggregate_update {N m : ℕ} (x : JointStrategy N m) (i : Fin N)
    (y : StrategySpace m) :
    (∑ j : Fin N, Function.update x.ofLp i y j) = y + rivalAggregate x i := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Function.update x.ofLp i y j)
      (Finset.mem_univ i),
    Function.update_self, rivalAggregate_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Player $i$'s local operator $F_i(x_i, z) = \nabla_{x_i} f_i(x_i, z) + \nabla_\sigma f_i(x_i, z)$
(`Eq. (3)`). -/
noncomputable def localAggOperator {m : ℕ} (f : StrategySpace m → StrategySpace m → ℝ)
    (xi z : StrategySpace m) : StrategySpace m :=
  gradient (fun u ↦ f u z) xi + gradient (fun σ ↦ f xi σ) z

theorem localAggOperator_def {m : ℕ} (f : StrategySpace m → StrategySpace m → ℝ)
    (xi z : StrategySpace m) :
    localAggOperator f xi z = gradient (fun u ↦ f u z) xi + gradient (fun σ ↦ f xi σ) z := by
  unfold localAggOperator; rfl

/-- Continuity of the local operator $(x_i, z) \mapsto F_i(x_i, z)$ at $p$ when $f_i$ is $C^1$
at $p$. -/
theorem continuousAt_localAggOperator {m : ℕ} {f : StrategySpace m → StrategySpace m → ℝ}
    {p : StrategySpace m × StrategySpace m}
    (hf : ContDiffAt ℝ 1 (fun q : StrategySpace m × StrategySpace m ↦ f q.1 q.2) p) :
    ContinuousAt (fun q : StrategySpace m × StrategySpace m ↦ localAggOperator f q.1 q.2) p := by
  let F : StrategySpace m × StrategySpace m → ℝ := fun q ↦ f q.1 q.2
  let g₁ : StrategySpace m × StrategySpace m → StrategySpace m := fun q ↦
    (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
      ((fderiv ℝ F q).comp ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod 0))
  let g₂ : StrategySpace m × StrategySpace m → StrategySpace m := fun q ↦
    (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
      ((fderiv ℝ F q).comp
        ((0 : StrategySpace m →L[ℝ] StrategySpace m).prod
          (ContinuousLinearMap.id ℝ (StrategySpace m))))
  have hg₁ : ContinuousAt g₁ p :=
    (InnerProductSpace.toDual ℝ (StrategySpace m)).symm.continuous.continuousAt.comp
      (((ContinuousLinearMap.compL ℝ (StrategySpace m) (StrategySpace m × StrategySpace m) ℝ).flip
        ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod 0)).continuous.continuousAt.comp
        (hf.continuousAt_fderiv one_ne_zero))
  have hg₂ : ContinuousAt g₂ p :=
    (InnerProductSpace.toDual ℝ (StrategySpace m)).symm.continuous.continuousAt.comp
      (((ContinuousLinearMap.compL ℝ (StrategySpace m) (StrategySpace m × StrategySpace m) ℝ).flip
        ((0 : StrategySpace m →L[ℝ] StrategySpace m).prod
          (ContinuousLinearMap.id ℝ (StrategySpace m)))).continuous.continuousAt.comp
        (hf.continuousAt_fderiv one_ne_zero))
  have hev : (fun q : StrategySpace m × StrategySpace m ↦ localAggOperator f q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ g₁ q + g₂ q := by
    filter_upwards [hf.eventually (by simp)] with q hq
    have hq_diff : DifferentiableAt ℝ F q := hq.differentiableAt_one
    have hc1 : fderiv ℝ (fun u ↦ f u q.2) q.1 =
        (fderiv ℝ F q).comp ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod 0) := by
      have h1 : (fun u ↦ f u q.2) = F ∘ (fun u ↦ (u, q.2)) := rfl
      have h2 : HasFDerivAt (fun u ↦ (u, q.2))
          ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod 0) q.1 :=
        (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1)
      rw [h1, fderiv_comp q.1 hq_diff h2.differentiableAt, h2.fderiv]
    have hc2 : fderiv ℝ (fun σ ↦ f q.1 σ) q.2 =
        (fderiv ℝ F q).comp
          ((0 : StrategySpace m →L[ℝ] StrategySpace m).prod
            (ContinuousLinearMap.id ℝ (StrategySpace m))) := by
      have h1 : (fun σ ↦ f q.1 σ) = F ∘ (fun σ ↦ (q.1, σ)) := rfl
      have h2 : HasFDerivAt (fun σ ↦ (q.1, σ))
          ((0 : StrategySpace m →L[ℝ] StrategySpace m).prod
            (ContinuousLinearMap.id ℝ (StrategySpace m))) q.2 :=
        (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
      rw [h1, fderiv_comp q.2 hq_diff h2.differentiableAt, h2.fderiv]
    simp only [localAggOperator_def, gradient, hc1, hc2, g₁, g₂]
  exact (hg₁.add hg₂).congr hev.symm

/-- Continuity of the local operator $(x_i, z) \mapsto F_i(x_i, z)$ on $S$ when $f_i$ is $C^1$
at every point of $S$. -/
theorem continuousOn_localAggOperator {m : ℕ} {f : StrategySpace m → StrategySpace m → ℝ}
    {S : Set (StrategySpace m × StrategySpace m)}
    (hf : ∀ p ∈ S, ContDiffAt ℝ 1 (fun q : StrategySpace m × StrategySpace m ↦ f q.1 q.2) p) :
    ContinuousOn (fun p : StrategySpace m × StrategySpace m ↦ localAggOperator f p.1 p.2) S :=
  fun p hp ↦ (continuousAt_localAggOperator (hf p hp)).continuousWithinAt

/-- Continuity of the local operator $(x_i, z) \mapsto F_i(x_i, z)$ when $f_i$ is $C^1$. -/
theorem continuous_localAggOperator {m : ℕ} {f : StrategySpace m → StrategySpace m → ℝ}
    (hf : ContDiff ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ f p.1 p.2)) :
    Continuous (fun p : StrategySpace m × StrategySpace m ↦ localAggOperator f p.1 p.2) :=
  continuousOn_univ.mp (continuousOn_localAggOperator fun _ _ ↦ hf.contDiffAt)

/-- Player $i$'s pseudo-gradient component $\phi_i(\mathbf{x}) = F_i(x_i, \sigma(\mathbf{x}))$. -/
noncomputable def pseudoGradComponent {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : JointStrategy N m) (i : Fin N) :
    StrategySpace m :=
  localAggOperator (f i) (x i) (strategyAggregate x)

theorem pseudoGradComponent_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : JointStrategy N m) (i : Fin N) :
    pseudoGradComponent f x i = localAggOperator (f i) (x i) (strategyAggregate x) := by
  unfold pseudoGradComponent; rfl

/-- Joint pseudo-gradient mapping $\phi(\mathbf{x}) = (\phi_i(\mathbf{x}))_{i=1}^N$. -/
noncomputable def pseudoGrad {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : JointStrategy N m) :
    JointStrategy N m :=
  WithLp.toLp 2 (fun i ↦ pseudoGradComponent f x i)

theorem pseudoGrad_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : JointStrategy N m) :
    pseudoGrad f x = WithLp.toLp 2 (fun i ↦ pseudoGradComponent f x i) := by
  unfold pseudoGrad; rfl

@[simp, grind =]
theorem pseudoGrad_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : JointStrategy N m) (i : Fin N) :
    pseudoGrad f x i = pseudoGradComponent f x i := by
  unfold pseudoGrad; rfl

/-- Continuity of the joint pseudo-gradient $\phi(\mathbf{x})$ on $X$ when each cost function
$f_i$ is $C^1$ on $X_i \times \mathbb{R}^m$ (`Automatica_OE_AggregativeGame_0301.tex:357`). -/
theorem continuousOn_pseudoGrad {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hf : ∀ i, ∀ p ∈ X i ×ˢ (Set.univ : Set (StrategySpace m)),
      ContDiffAt ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ f i p.1 p.2) p) :
    ContinuousOn (pseudoGrad f) (jointStrategySet X) := by
  have hagg : Continuous (fun x : JointStrategy N m ↦ strategyAggregate x) := by
    simp only [strategyAggregate_def]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h1 : (fun x : JointStrategy N m ↦ ∑ j ∈ insert a s, x j) =
          fun x ↦ x a + ∑ j ∈ s, x j := funext fun x ↦ Finset.sum_insert ha
      rw [h1]
      exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) a).add ih
  have hfun : pseudoGrad f =
      WithLp.toLp 2 ∘ (fun x i ↦ pseudoGradComponent f x i) := by
    ext x i
    simp [pseudoGrad_apply]
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ StrategySpace m)).comp_continuousOn ?_
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hmap : Continuous (fun x : JointStrategy N m ↦ (x i, strategyAggregate x)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) i).prodMk hagg
  intro x hx
  have hcomp :
      ContinuousAt
        ((fun p : StrategySpace m × StrategySpace m ↦ localAggOperator (f i) p.1 p.2) ∘
          (fun y : JointStrategy N m ↦ (y i, strategyAggregate y))) x :=
    ContinuousAt.comp
      (continuousAt_localAggOperator
        (hf i (x i, strategyAggregate x) ⟨hx i, Set.mem_univ _⟩))
      hmap.continuousAt
  simpa only [pseudoGradComponent_def, Function.comp_def] using hcomp.continuousWithinAt

/-- Continuity of the joint pseudo-gradient $\phi(\mathbf{x})$ when each cost function $f_i$ is
globally $C^1$ (`Automatica_OE_AggregativeGame_0301.tex:357`). -/
theorem continuous_pseudoGrad {N m : ℕ} {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ f i p.1 p.2)) :
    Continuous (pseudoGrad f) := by
  have h := continuousOn_pseudoGrad (X := fun _ ↦ Set.univ) (fun i _ _ ↦ (hf i).contDiffAt)
  rw [show jointStrategySet (fun _ : Fin N ↦ (Set.univ : Set (StrategySpace m))) = Set.univ from by
    ext x; simp] at h
  exact continuousOn_univ.mp h

end CarriersAndOperators

/-! ### 2. Structural Assumptions and Equilibrium Characterizations -/

section AssumptionsAndEquilibria

/-- Union-graph strong connectivity over $B$ consecutive steps $\{W_{k+1}, \dots, W_{k+B}\}$
(Assumption 1(c), `Automatica_OE_AggregativeGame_0301.tex:322-324`): every player $i$ has a
directed information path to every player $j$ using edges with positive weights in
$\bigcup_{l=1}^B \mathcal{E}_{k+l}$. -/
def IsStronglyConnectedUnion {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (B : ℕ) (k : ℕ) : Prop :=
  ∀ i j : Fin N, ∃ (p : ℕ) (u : Fin (p + 1) → Fin N),
    u 0 = i ∧ u (Fin.last p) = j ∧
      ∀ r : Fin p, ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) (u r.succ) (u r.castSucc)

theorem isStronglyConnectedUnion_iff {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (B k : ℕ) :
    IsStronglyConnectedUnion W B k ↔
      ∀ i j : Fin N, ∃ (p : ℕ) (u : Fin (p + 1) → Fin N),
        u 0 = i ∧ u (Fin.last p) = j ∧
          ∀ r : Fin p, ∃ l ∈ Finset.Icc 1 B, 0 < W (k + l) (u r.succ) (u r.castSucc) := by
  unfold IsStronglyConnectedUnion; rfl

/-- Time-varying doubly stochastic communication graph sequence conditions (Assumption 1,
`Automatica_OE_AggregativeGame_0301.tex:319-324`). -/
structure IsValidGraphSequence {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (B : ℕ) :
    Prop where
  /-- Positive number of players $N \ge 1$. -/
  one_le_N : 1 ≤ N
  /-- Uniform positive lower bound parameter $\eta > 0$. -/
  eta_pos : 0 < η
  /-- Upper bound $\eta < 1$. -/
  eta_lt_one : η < 1
  /-- Positive connectivity window $B \ge 1$. -/
  one_le_B : 1 ≤ B
  /-- Each weight matrix $W_k$ is doubly stochastic. -/
  doublyStochastic : ∀ k, W k ∈ doublyStochastic ℝ (Fin N)
  /-- Positive edge weight lower bound $w_{ij,k} > 0 \implies w_{ij,k} \ge \eta$. -/
  pos_weight_ge : ∀ k i j, 0 < W k i j → η ≤ W k i j
  /-- Every $B$-step union graph is strongly connected. -/
  union_stronglyConnected : ∀ k, IsStronglyConnectedUnion W B k

/-- Convexity, compactness, and $C^1$ smoothness conditions on strategy sets and expected cost
functions (Assumption 2, `Automatica_OE_AggregativeGame_0301.tex:341-347`). -/
structure IsValidPayoffGame {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) : Prop where
  /-- Each strategy set $X_i$ is nonempty. -/
  nonempty : ∀ i, (X i).Nonempty
  /-- Each strategy set $X_i$ is compact. -/
  compact : ∀ i, IsCompact (X i)
  /-- Each strategy set $X_i$ is convex. -/
  convex_set : ∀ i, Convex ℝ (X i)
  /-- Each player's unilateral cost $x_i \mapsto f_i(x_i, x_i + \sigma(\mathbf{x}_{-i}))$ is convex
  on $X_i$ for every fixed rival strategy profile $\mathbf{x}_{-i} \in X_{-i}$. -/
  convex_cost : ∀ i (xMinus : Fin N → StrategySpace m), (∀ j, j ≠ i → xMinus j ∈ X j) →
    ConvexOn ℝ (X i) (fun xi ↦ f i xi (xi + ∑ j ∈ Finset.univ.erase i, xMinus j))
  /-- Each cost function $(x_i, \sigma) \mapsto f_i(x_i, \sigma)$ is continuously differentiable
  on $X_i \times \mathbb{R}^m$. -/
  contDiff_cost : ∀ i, ∀ p ∈ X i ×ˢ (Set.univ : Set (StrategySpace m)),
    ContDiffAt ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ f i p.1 p.2) p

/-- Nash equilibrium of the aggregative cost-minimization game (Eq. (1),
`Automatica_OE_AggregativeGame_0301.tex:294-308`), formulated directly via
`GameTheory.IsNashEquilibriumOn` on negated costs. -/
def IsAggregativeNashEquilibrium {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (xStar : JointStrategy N m) : Prop :=
  GameTheory.IsNashEquilibriumOn X (fun i (x : Fin N → StrategySpace m) ↦ -f i (x i) (∑ j, x j))
    xStar.ofLp

theorem isAggregativeNashEquilibrium_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (xStar : JointStrategy N m) :
    IsAggregativeNashEquilibrium X f xStar =
      GameTheory.IsNashEquilibriumOn X
        (fun i (x : Fin N → StrategySpace m) ↦ -f i (x i) (∑ j, x j)) xStar.ofLp := by
  unfold IsAggregativeNashEquilibrium; rfl

/-- Characterization of `IsAggregativeNashEquilibrium` in terms of unilateral strategy deviations
(Eq. (1), `Automatica_OE_AggregativeGame_0301.tex:305-308`). -/
theorem isAggregativeNashEquilibrium_iff {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {xStar : JointStrategy N m} :
    IsAggregativeNashEquilibrium X f xStar ↔
      (∀ i, xStar i ∈ X i) ∧
        ∀ i, ∀ y ∈ X i,
          f i (xStar i) (strategyAggregate xStar) ≤ f i y (y + rivalAggregate xStar i) := by
  rw [isAggregativeNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall₂_congr fun y _ ↦ ?_
  rw [Function.update_self, strategyAggregate_update, strategyAggregate_def, neg_le_neg_iff]

private lemma hasGradientAt_unilateral_cost {m : ℕ}
    {f : StrategySpace m → StrategySpace m → ℝ} {xi r : StrategySpace m}
    (hf : ContDiffAt ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ f p.1 p.2) (xi, xi + r)) :
    HasGradientAt (fun u ↦ f u (u + r)) (localAggOperator f xi (xi + r)) xi := by
  set F : StrategySpace m × StrategySpace m → ℝ := fun p ↦ f p.1 p.2
  have hdiff : HasFDerivAt F (fderiv ℝ F (xi, xi + r)) (xi, xi + r) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hid1 : HasFDerivAt (fun u : StrategySpace m ↦ u)
      (ContinuousLinearMap.id ℝ (StrategySpace m)) xi := hasFDerivAt_id (𝕜 := ℝ) xi
  have hid2 : HasFDerivAt (fun σ : StrategySpace m ↦ σ)
      (ContinuousLinearMap.id ℝ (StrategySpace m)) (xi + r) := hasFDerivAt_id (𝕜 := ℝ) (xi + r)
  have hc1 : HasFDerivAt (fun _ : StrategySpace m ↦ xi + r)
      (0 : StrategySpace m →L[ℝ] StrategySpace m) xi := hasFDerivAt_const (𝕜 := ℝ) (xi + r) xi
  have hc2 : HasFDerivAt (fun _ : StrategySpace m ↦ xi)
      (0 : StrategySpace m →L[ℝ] StrategySpace m) (xi + r) := hasFDerivAt_const (𝕜 := ℝ) xi (xi + r)
  have h1F : HasFDerivAt (fun u ↦ f u (xi + r))
      ((fderiv ℝ F (xi, xi + r)).comp ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod 0)) xi :=
    HasFDerivAt.comp (g := F) xi hdiff (hid1.prodMk hc1)
  have h2F : HasFDerivAt (fun σ ↦ f xi σ)
      ((fderiv ℝ F (xi, xi + r)).comp
        ((0 : StrategySpace m →L[ℝ] StrategySpace m).prod
          (ContinuousLinearMap.id ℝ (StrategySpace m)))) (xi + r) :=
    HasFDerivAt.comp (g := F) (xi + r) hdiff (hc2.prodMk hid2)
  have h1 : HasGradientAt (fun u ↦ f u (xi + r)) (gradient (fun u ↦ f u (xi + r)) xi) xi :=
    h1F.differentiableAt.hasGradientAt
  have h2 : HasGradientAt (fun σ ↦ f xi σ) (gradient (fun σ ↦ f xi σ) (xi + r)) (xi + r) :=
    h2F.differentiableAt.hasGradientAt
  have hcomp : HasFDerivAt (fun u ↦ f u (u + r))
      ((fderiv ℝ F (xi, xi + r)).comp
        ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod
          (ContinuousLinearMap.id ℝ (StrategySpace m)))) xi :=
    HasFDerivAt.comp (g := F) xi hdiff (hid1.prodMk (hid1.add_const r))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  have h1' : fderiv ℝ (fun u ↦ f u (xi + r)) xi v = fderiv ℝ F (xi, xi + r) (v, 0) := by
    rw [h1F.fderiv]
    rfl
  have h2' : fderiv ℝ (fun σ ↦ f xi σ) (xi + r) v = fderiv ℝ F (xi, xi + r) (0, v) := by
    rw [h2F.fderiv]
    rfl
  have hg1 : inner ℝ (gradient (fun u ↦ f u (xi + r)) xi) v =
      fderiv ℝ (fun u ↦ f u (xi + r)) xi v := by
    rw [← InnerProductSpace.toDual_apply_apply, h1.hasFDerivAt.fderiv]
  have hg2 : inner ℝ (gradient (fun σ ↦ f xi σ) (xi + r)) v =
      fderiv ℝ (fun σ ↦ f xi σ) (xi + r) v := by
    rw [← InnerProductSpace.toDual_apply_apply, h2.hasFDerivAt.fderiv]
  have hdecomp :
      fderiv ℝ F (xi, xi + r) (v, v) =
        fderiv ℝ F (xi, xi + r) (v, 0) + fderiv ℝ F (xi, xi + r) (0, v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [localAggOperator_def, map_add, add_apply,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    hg1, hg2, h1', h2', ← hdecomp]
  rfl

private lemma isMinOn_iff_inner_gradient_nonneg {m : ℕ} {S : Set (StrategySpace m)}
    {g : StrategySpace m → ℝ} {grad : StrategySpace m} {xStar : StrategySpace m}
    (hg_conv : ConvexOn ℝ S g) (hxStar : xStar ∈ S) (hg_grad : HasGradientAt g grad xStar) :
    IsMinOn g S xStar ↔ ∀ y ∈ S, 0 ≤ inner ℝ grad (y - xStar) := by
  constructor
  · intro hmin y hy
    let φ : ℝ → ℝ := fun t ↦ g (xStar + t • (y - xStar))
    have hline : HasDerivAt φ (inner ℝ grad (y - xStar)) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
      have hF : HasFDerivAt g ((InnerProductSpace.toDual ℝ (StrategySpace m)) grad)
          (xStar + (0 : ℝ) • (y - xStar)) := by
        simpa using hg_grad.hasFDerivAt
      have hc := hF.comp_hasDerivAt (0 : ℝ) hseg
      have hval : ((InnerProductSpace.toDual ℝ (StrategySpace m)) grad) (y - xStar) =
          inner ℝ grad (y - xStar) :=
        InnerProductSpace.toDual_apply_apply
      exact congrArg (fun r ↦ HasDerivAt φ r 0) hval ▸ hc
    have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (inner ℝ grad (y - xStar))) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope φ 0 t := by
      refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hmem : xStar + t • (y - xStar) ∈ S :=
        hg_conv.1.add_smul_sub_mem hxStar hy (Ioo_subset_Icc_self ht)
      have hle : g xStar ≤ g (xStar + t • (y - xStar)) := hmin hmem
      simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
      exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
    exact ge_of_tendsto hslope hnonneg
  · intro hvi y hy
    change g xStar ≤ g y
    have htan := (strongConvexOn_zero.mpr hg_conv).add_add_le_of_hasFDerivWithinAt hxStar hy
      hg_grad.hasFDerivAt.hasFDerivWithinAt
    have h0 := hvi y hy
    simp only [InnerProductSpace.toDual_apply_apply] at htan
    linarith

/-- Equivalence between Nash equilibria of the aggregative game and solutions to the variational
inequality $\mathrm{VI}(X, \phi)$ (Eq. (4), `Automatica_OE_AggregativeGame_0301.tex:358-361`;
Facchinei and Pang 2003, Proposition 1.4.2). -/
theorem isAggregativeNashEquilibrium_iff_isVariationalInequalitySol {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)} {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hgame : IsValidPayoffGame X f) {xStar : JointStrategy N m} :
    IsAggregativeNashEquilibrium X f xStar ↔
      GameTheory.IsVariationalInequalitySol (jointStrategySet X) (pseudoGrad f) xStar := by
  rw [isAggregativeNashEquilibrium_iff, GameTheory.isVariationalInequalitySol_iff,
    mem_jointStrategySet]
  refine and_congr_right fun hxStar ↦ ?_
  have hcoord : ∀ i, (∀ y ∈ X i, f i (xStar i) (strategyAggregate xStar) ≤
      f i y (y + rivalAggregate xStar i)) ↔
      ∀ y ∈ X i, 0 ≤ inner ℝ (pseudoGradComponent f xStar i) (y - xStar i) := by
    intro i
    let g : StrategySpace m → ℝ := fun u ↦ f i u (u + rivalAggregate xStar i)
    have hg_conv : ConvexOn ℝ (X i) g :=
      hgame.convex_cost i xStar.ofLp fun j _ ↦ hxStar j
    have hg_grad : HasGradientAt g (pseudoGradComponent f xStar i) (xStar i) := by
      rw [pseudoGradComponent_def, strategyAggregate_eq_add_rivalAggregate xStar i]
      exact hasGradientAt_unilateral_cost
        (hgame.contDiff_cost i (xStar i, xStar i + rivalAggregate xStar i)
          ⟨hxStar i, Set.mem_univ _⟩)
    have hmin_iff := isMinOn_iff_inner_gradient_nonneg hg_conv (hxStar i) hg_grad
    rw [strategyAggregate_eq_add_rivalAggregate xStar i]
    exact hmin_iff
  constructor
  · intro hne y hy
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact (hcoord i).mp (hne i) (y i) (hy i)
  · intro hvi i
    rw [hcoord i]
    intro y hy
    let yProf : JointStrategy N m := WithLp.toLp 2 (Function.update xStar.ofLp i y)
    have hyProf : yProf ∈ jointStrategySet X := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [yProf, hy]
      · simp [yProf, Function.update_of_ne hji, hxStar j]
    have h1 := hvi yProf hyProf
    rw [PiLp.inner_apply] at h1
    have hsum : ∑ j : Fin N, inner ℝ (pseudoGrad f xStar j) ((yProf - xStar) j) =
        inner ℝ (pseudoGradComponent f xStar i) (y - xStar i) := by
      rw [Finset.sum_eq_single i]
      · simp [yProf]
      · intro j _ hji
        simp [yProf, Function.update_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith

/-- Existence of an aggregative Nash equilibrium under Assumption 2 (`IsValidPayoffGame`) via the
Hartman–Stampacchia theorem (Facchinei and Pang 2003, Corollary 2.2.5;
`Automatica_OE_AggregativeGame_0301.tex:362`). -/
theorem exists_aggregativeNashEquilibrium {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)} {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hgame : IsValidPayoffGame X f) :
    ∃ xStar, IsAggregativeNashEquilibrium X f xStar := by
  have hne : (jointStrategySet X).Nonempty := jointStrategySet_nonempty hgame.nonempty
  have hcomp : IsCompact (jointStrategySet X) := isCompact_jointStrategySet hgame.compact
  have hconv : Convex ℝ (jointStrategySet X) := convex_jointStrategySet hgame.convex_set
  have hcont : ContinuousOn (pseudoGrad f) (jointStrategySet X) :=
    continuousOn_pseudoGrad hgame.contDiff_cost
  obtain ⟨xStar, hxVi⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hcont
  exact ⟨xStar, (isAggregativeNashEquilibrium_iff_isVariationalInequalitySol hgame).mpr hxVi⟩

/-- Lipschitz continuity conditions on $\phi$ and $F_i(x_i, \cdot)$ (Assumption 3). -/
structure IsLipschitzGame {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (L : ℝ) (Lf : Fin N → ℝ) (R : ℝ) :
    Prop where
  /-- Nonnegative Lipschitz constant $L$ for $\phi$. -/
  L_nonneg : 0 ≤ L
  /-- Nonnegative local Lipschitz constants $L_{f_i}$ for $F_i(x_i, \cdot)$. -/
  Lf_nonneg : ∀ i, 0 ≤ Lf i
  /-- Global Lipschitz continuity of $\phi$ on $X$. -/
  pseudoGrad_lipschitz : ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X,
    ‖pseudoGrad f x - pseudoGrad f y‖ ≤ L * ‖x - y‖
  /-- Uniform Lipschitz continuity of $F_i(x_i, \cdot)$ on the ball of radius $R$. -/
  localAgg_lipschitz : ∀ i, ∀ xi ∈ X i, ∀ z₁ z₂ : StrategySpace m,
    ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
      ‖localAggOperator (f i) xi z₁ - localAggOperator (f i) xi z₂‖ ≤ Lf i * ‖z₁ - z₂‖

/-- Existence and uniqueness of a Nash equilibrium when $\phi$ is strongly monotone on the
nonempty compact convex joint strategy set $X$ (Facchinei and Pang 2003, Corollary 2.2.5;
`Automatica_OE_AggregativeGame_0301.tex:362`). -/
theorem existsUnique_aggregativeNashEquilibrium_of_stronglyMonotone {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)} {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {μ : ℝ} (hgame : IsValidPayoffGame X f) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μ (pseudoGrad f)) :
    ∃! xStar, IsAggregativeNashEquilibrium X f xStar := by
  obtain ⟨xStar, hxNe⟩ := exists_aggregativeNashEquilibrium hgame
  have hxVi := (isAggregativeNashEquilibrium_iff_isVariationalInequalitySol hgame).mp hxNe
  refine ⟨xStar, hxNe, fun y hy ↦ ?_⟩
  have hyVi := (isAggregativeNashEquilibrium_iff_isVariationalInequalitySol hgame).mp hy
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (hstrong.isStrictlyMonotoneOperatorOn hμ) hyVi hxVi

end AssumptionsAndEquilibria

/-! ### 3. Problem Constants and Algorithm 1 Recursion -/

section ConstantsAndAlgorithm

/-- Strategy norm bound $M_i = \sup_{x_i \in X_i} \|x_i\|$ (Eq. (5),
`Automatica_OE_AggregativeGame_0301.tex:370`). -/
noncomputable def playerBound {m : ℕ} (Xi : Set (StrategySpace m)) : ℝ :=
  sSup ((fun x ↦ ‖x‖) '' Xi)

/-- Total strategy norm bound $M_H = \sum_{i=1}^N M_i$ (Eq. (5),
`Automatica_OE_AggregativeGame_0301.tex:370`). -/
noncomputable def totalStrategyBound {N m : ℕ} (X : Fin N → Set (StrategySpace m)) : ℝ :=
  ∑ i : Fin N, playerBound (X i)

theorem totalStrategyBound_def {N m : ℕ} (X : Fin N → Set (StrategySpace m)) :
    totalStrategyBound X = ∑ i : Fin N, playerBound (X i) := by
  unfold totalStrategyBound; rfl

/-- Every point $x_i \in X_i$ in a compact set has $\|x_i\| \le M_i$. -/
theorem norm_le_playerBound {m : ℕ} {Xi : Set (StrategySpace m)} (hcomp : IsCompact Xi)
    {x : StrategySpace m} (hx : x ∈ Xi) :
    ‖x‖ ≤ playerBound Xi := by
  apply le_csSup
  · exact (hcomp.image continuous_norm).bddAbove
  · exact ⟨x, hx, rfl⟩

/-- Nonnegativity of $M_i$ on a nonempty compact strategy set $X_i$. -/
theorem playerBound_nonneg {m : ℕ} {Xi : Set (StrategySpace m)} (hne : Xi.Nonempty)
    (hcomp : IsCompact Xi) :
    0 ≤ playerBound Xi := by
  obtain ⟨x, hx⟩ := hne
  exact (norm_nonneg x).trans (norm_le_playerBound hcomp hx)

/-- Nonnegativity of $M_H$ under `IsValidPayoffGame`. -/
theorem totalStrategyBound_nonneg {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} (hgame : IsValidPayoffGame X f) :
    0 ≤ totalStrategyBound X :=
  Finset.sum_nonneg fun i _ ↦ playerBound_nonneg (hgame.nonempty i) (hgame.compact i)

/-- Every joint profile $\mathbf{x} \in X$ satisfies $\|\sigma(\mathbf{x})\| \le M_H$. -/
theorem norm_strategyAggregate_le {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} (hgame : IsValidPayoffGame X f)
    {x : JointStrategy N m} (hx : x ∈ jointStrategySet X) :
    ‖strategyAggregate x‖ ≤ totalStrategyBound X := by
  rw [strategyAggregate_def]
  calc ‖∑ j : Fin N, x j‖
      ≤ ∑ i : Fin N, ‖x i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, playerBound (X i) :=
        Finset.sum_le_sum fun i _ ↦ norm_le_playerBound (hgame.compact i) (hx i)
    _ = totalStrategyBound X := by unfold totalStrategyBound; rfl

/-- Nedić–Ozdaglar prefactor $\theta = (1 - \eta / (4 N^2))^{-2}$ (Eq. (2),
`Automatica_OE_AggregativeGame_0301.tex:332`). -/
noncomputable def nedicTheta (N : ℕ) (η : ℝ) : ℝ :=
  (1 - η / (4 * (N : ℝ) ^ 2)) ^ (-2 : ℤ)

theorem nedicTheta_def (N : ℕ) (η : ℝ) :
    nedicTheta N η = (1 - η / (4 * (N : ℝ) ^ 2)) ^ (-2 : ℤ) := by
  unfold nedicTheta; rfl

/-- Nedić–Ozdaglar geometric decay base $\beta = (1 - \eta / (4 N^2))^{1/B}$ (Eq. (2),
`Automatica_OE_AggregativeGame_0301.tex:332`). -/
noncomputable def nedicBeta (N : ℕ) (η : ℝ) (B : ℕ) : ℝ :=
  (1 - η / (4 * (N : ℝ) ^ 2)) ^ ((1 : ℝ) / (B : ℝ))

theorem nedicBeta_def (N : ℕ) (η : ℝ) (B : ℕ) :
    nedicBeta N η B = (1 - η / (4 * (N : ℝ) ^ 2)) ^ ((1 : ℝ) / (B : ℝ)) := by
  unfold nedicBeta; rfl

/-- Consensus error bound constant $\tilde{C} = \theta M_H + \frac{2 \theta M_H}{1 - \beta}$
(Eq. (6), `Automatica_OE_AggregativeGame_0301.tex:371`). -/
noncomputable def consensusConstant (N : ℕ) (η : ℝ) (B : ℕ) (MH : ℝ) : ℝ :=
  nedicTheta N η * MH + 2 * nedicTheta N η * MH / (1 - nedicBeta N η B)

theorem consensusConstant_def (N : ℕ) (η : ℝ) (B : ℕ) (MH : ℝ) :
    consensusConstant N η B MH =
      nedicTheta N η * MH + 2 * nedicTheta N η * MH / (1 - nedicBeta N η B) := by
  unfold consensusConstant; rfl

/-- Gradient bound constant
$C_i = N \tilde{C} L_{f_i} + \sup_{\mathbf{x} \in X} \|\phi_i(\mathbf{x})\|$ (Eq. (20),
`Automatica_OE_AggregativeGame_0301.tex:532`). -/
noncomputable def gradBound {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (η : ℝ) (B : ℕ) (Lf : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (N : ℝ) * consensusConstant N η B (totalStrategyBound X) * Lf i +
    sSup ((fun x ↦ ‖pseudoGradComponent f x i‖) '' jointStrategySet X)

theorem gradBound_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (η : ℝ) (B : ℕ) (Lf : Fin N → ℝ)
    (i : Fin N) :
    gradBound X f η B Lf i =
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X) * Lf i +
        sSup ((fun x ↦ ‖pseudoGradComponent f x i‖) '' jointStrategySet X) := by
  unfold gradBound; rfl

/-- Bregman divergence $D(x, y) = h(y) - h(x) - Dh(x)(y - x)$ (Eq. (7),
`Automatica_OE_AggregativeGame_0301.tex:417-419`), matching `bregmanDivergence h y x` in
`PaperLib.Optimization.FirstOrder.BregmanProximal`. -/
noncomputable def bregmanDiv {m : ℕ} (h : StrategySpace m → ℝ) (x y : StrategySpace m) : ℝ :=
  bregmanDivergence h y x

theorem bregmanDiv_def {m : ℕ} (h : StrategySpace m → ℝ) (x y : StrategySpace m) :
    bregmanDiv h x y = bregmanDivergence h y x := by
  unfold bregmanDiv; rfl

@[simp, grind =]
theorem bregmanDiv_self {m : ℕ} (h : StrategySpace m → ℝ) (x : StrategySpace m) :
    bregmanDiv h x x = 0 :=
  bregmanDivergence_self h x

/-- Joint Bregman divergence $\widehat{D}(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^N D(x_i, y_i)$
(Eq. (13), `Automatica_OE_AggregativeGame_0301.tex:476-478`). -/
noncomputable def jointBregmanDiv {N m : ℕ} (h : StrategySpace m → ℝ)
    (x y : JointStrategy N m) : ℝ :=
  ∑ i : Fin N, bregmanDiv h (x i) (y i)

theorem jointBregmanDiv_def {N m : ℕ} (h : StrategySpace m → ℝ) (x y : JointStrategy N m) :
    jointBregmanDiv h x y = ∑ i : Fin N, bregmanDiv h (x i) (y i) := by
  unfold jointBregmanDiv; rfl

@[simp, grind =]
theorem jointBregmanDiv_self {N m : ℕ} (h : StrategySpace m → ℝ) (x : JointStrategy N m) :
    jointBregmanDiv h x x = 0 := by
  simp [jointBregmanDiv_def]

/-- Strong monotonicity of the pseudo-gradient with respect to the Bregman divergence
(Assumption 5, `Automatica_OE_AggregativeGame_0301.tex:481-484`):
$\langle \phi(\mathbf{x}), \mathbf{x} - \mathbf{x}^* \rangle \ge 2 \mu \widehat{D}(\mathbf{x},
\mathbf{x}^*)$ for all $\mathbf{x} \in X$. -/
structure IsStronglyMonotoneGame {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (h : StrategySpace m → ℝ)
    (xStar : JointStrategy N m) (μ : ℝ) : Prop where
  /-- Positive strong monotonicity modulus $\mu > 0$. -/
  mu_pos : 0 < μ
  /-- Bregman strong monotonicity inequality on $X$. -/
  monotone_ineq : ∀ x ∈ jointStrategySet X,
    2 * μ * jointBregmanDiv h x xStar ≤ inner ℝ (pseudoGrad f x) (x - xStar)

/-- Consensus step (Eq. (8), `Automatica_OE_AggregativeGame_0301.tex:441-443`):
$\hat{v}_{i,k+1} = \sum_{j=1}^N w_{ij,k} v_{j,k}$. -/
def algConsensus {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → StrategySpace m)
    (i : Fin N) : StrategySpace m :=
  ∑ j : Fin N, W i j • v j

theorem algConsensus_def {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → StrategySpace m)
    (i : Fin N) :
    algConsensus W v i = ∑ j : Fin N, W i j • v j := by
  unfold algConsensus; rfl

/-- Mirror descent strategy update with operator extrapolation (Eq. (9),
`Automatica_OE_AggregativeGame_0301.tex:447-449`):
$x_{i,k+1} = \mathrm{argmin}_{x_i \in X_i} (\alpha_k \langle (1+\lambda_k) q_{i,k} -
\lambda_k q_{i,k-1}, x_i \rangle + D(x_{i,k}, x_i))$. -/
noncomputable def algStrategyUpdate {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (h : StrategySpace m → ℝ) (α lam : ℝ) (qCurr qPrev : Fin N → StrategySpace m)
    (xCurr : JointStrategy N m) : JointStrategy N m :=
  WithLp.toLp 2 (fun i ↦
    Optimization.bregmanProx (X i) h (innerSL ℝ ((1 + lam) • qCurr i - lam • qPrev i))
      α⁻¹ (xCurr i))

theorem algStrategyUpdate_apply {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (h : StrategySpace m → ℝ) (α lam : ℝ) (qCurr qPrev : Fin N → StrategySpace m)
    (xCurr : JointStrategy N m) (i : Fin N) :
    algStrategyUpdate X h α lam qCurr qPrev xCurr i =
      Optimization.bregmanProx (X i) h (innerSL ℝ ((1 + lam) • qCurr i - lam • qPrev i))
        α⁻¹ (xCurr i) := by
  unfold algStrategyUpdate; rfl

/-- Dynamic average tracking update (Eq. (10), `Automatica_OE_AggregativeGame_0301.tex:452`):
$v_{i,k+1} = \hat{v}_{i,k+1} + x_{i,k+1} - x_{i,k}$. -/
def algAverageUpdate {N m : ℕ} (vHat xNext xCurr : Fin N → StrategySpace m) (i : Fin N) :
    StrategySpace m :=
  vHat i + xNext i - xCurr i

theorem algAverageUpdate_def {N m : ℕ} (vHat xNext xCurr : Fin N → StrategySpace m) (i : Fin N) :
    algAverageUpdate vHat xNext xCurr i = vHat i + xNext i - xCurr i := by
  unfold algAverageUpdate; rfl

/-- Deterministic realization of Algorithm 1 driven by weight matrices $W_k$,
step sizes $\alpha_k$, extrapolation weights $\lambda_k$, and sampled gradient vectors $q_{i,k}$
for stages $k \ge 1$ (with the $k=1$ initializations $x_{i,0} = x_{i,1}$, $\hat{v}_{i,1} =
\hat{v}_{i,2}$, and $q_{i,0} = q_{i,1}$). -/
structure AlgTrajectory {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (h : StrategySpace m → ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (α lam : ℕ → ℝ)
    (qSample : ℕ → Fin N → StrategySpace m) (x : ℕ → JointStrategy N m)
    (v vHat : ℕ → Fin N → StrategySpace m) : Prop where
  /-- Initial strategies satisfy $x_{i,1} \in X_i$. -/
  init_mem : x 1 ∈ jointStrategySet X
  /-- Initial auxiliary strategy state $x_{i,0} = x_{i,1}$. -/
  init_x : x 0 = x 1
  /-- Initial auxiliary consensus state $\hat{v}_{i,1} = \hat{v}_{i,2}$. -/
  init_vHat : vHat 1 = vHat 2
  /-- Initial aggregate estimates satisfy $v_{i,1} = x_{i,1}$. -/
  init_v : ∀ i, v 1 i = x 1 i
  /-- Initial extrapolated gradient history $q_{i,0} = q_{i,1}$. -/
  init_q : qSample 0 = qSample 1
  /-- Consensus update (Eq. (8)) for all $k \ge 1$. -/
  consensus_step : ∀ k ≥ 1, vHat (k + 1) = algConsensus (W k) (v k)
  /-- Mirror-descent operator-extrapolation strategy update (Eq. (9)) for all $k \ge 1$. -/
  strategy_step : ∀ k ≥ 1,
    x (k + 1) = algStrategyUpdate X h (α k) (lam k) (qSample k) (qSample (k - 1)) (x k)
  /-- Dynamic average tracking update (Eq. (10)) for all $k \ge 1$. -/
  average_step : ∀ k ≥ 1, v (k + 1) = algAverageUpdate (vHat (k + 1)) (x (k + 1)).ofLp (x k).ofLp

/-- Average-tracking conservation invariant (Eq. (47),
`Automatica_OE_AggregativeGame_0301.tex:887`): for doubly stochastic matrices $W_k$,
$\sum_{i=1}^N v_{i,k} = \sum_{i=1}^N x_{i,k} = \sigma(\mathbf{x}_k)$ for all $k \ge 1$. -/
theorem sum_v_eq_strategyAggregate {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {h : StrategySpace m → ℝ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hds : ∀ k, W k ∈ doublyStochastic ℝ (Fin N)) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin N, v k i = strategyAggregate (x k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [halg.init_v, strategyAggregate_def]
  | succ k hk ih =>
    have hcons_sum : ∑ i : Fin N, vHat (k + 1) i = ∑ j : Fin N, v k j := by
      rw [halg.consensus_step k hk]
      simp only [algConsensus_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic (hds k) j, one_smul]
    rw [halg.average_step k hk]
    simp only [algAverageUpdate_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hcons_sum, ih, strategyAggregate_def, strategyAggregate_def]
    abel

end ConstantsAndAlgorithm

end Papers.arxiv_2205_07003
