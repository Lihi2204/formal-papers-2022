module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen,
   "Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
   arXiv:2205.06979, https://arxiv.org/abs/2205.06979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Standing Assumptions, Variational Inequality Reformulation, and Tikhonov Trajectory

Formalization of Section II (Standing Assumptions and Proposition 1) and Section III's Lemma 2 and
Lemma 3 (together with its Appendix proof) of Ma, Lei, Yi, and Chen,
"Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
arXiv:2205.06979, under standard Lean axioms.

## Main declarations

- **Strategy and profile carriers**: `StrategySpace`, `ProfileSpace`, `avgVec`, `repVec`,
  `replacePlayer`, Kronecker consensus identities `repVec_avgVec_eq_kronIdMap`,
  `sub_repVec_avgVec_eq_kronIdMap`, and $L^2$ norm bounds `norm_repVec_sq`,
  `norm_repVec_avgVec_le`, `norm_sub_repVec_avgVec_le`.
- **Aggregative game and social cost**: `IsNashEquilibrium`, `isNashEquilibrium_iff_sum_erase`,
  `nashEqSet`, `partialGrad1`, `partialGrad2`, `stackPartialGrad1`, `stackPartialGrad2`,
  `gameMapXY`, `gameMapF`, `socialCost`, `socialGradXY`, `socialGradG`, and
  `hasGradientAt_socialCost`.
- **Standing assumptions**: `GameRegularity`, `GameMonotonicity`, `SocialCostAssumptions`,
  `supportGraph`, `consensusFactor`, `GraphAssumptions`, `StepsizeAssumptions`, `stepsizeGamma`,
  and `stepsizeEta`.
- **Variational inequality and Tikhonov trajectory**: `hasGradientAt_playerObj`,
  `isNashEquilibrium_iff_isVariationalInequalitySol`, `isVariationalInequalitySol_univ_iff_eq_zero`,
  `isNashEquilibrium_iff_eq_zero`, `isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG`,
  `lipschitz_gameMapF_add_smul_socialGradG`, `lipschitz_gameMapXY_add_smul_socialGradXY`,
  `existsUnique_tikhonovPt`, `tikhonovPt`, `tikhonovPt_eq_zero`, `isClosed_nashEqSet`,
  `convex_nashEqSet`, `existsUnique_optimalNE`, `optimalNE`, `optimalNE_mem`,
  `optimalNE_isMinOn`, `tendsto_tikhonovPt`, and `norm_tikhonovPt_sub_le`.

## Source correspondence

Anchored to `equilibrium0407.tex`:
- Problem `(P_a)` and `(P_b)` (`equilibrium0407.tex:281, 288`): `IsNashEquilibrium`,
  `isNashEquilibrium_iff_sum_erase`, `nashEqSet`, `socialCost`.
- Assumption 1 (`equilibrium0407.tex:337`): `GameRegularity`.
- Eq. (1) (`equilibrium0407.tex:346`): `partialGrad1`, `partialGrad2`, `stackPartialGrad1`,
  `stackPartialGrad2`, `gameMapXY`, `gameMapF`.
- Proposition 1 (`equilibrium0407.tex:362`): `isNashEquilibrium_iff_isVariationalInequalitySol`,
  `isVariationalInequalitySol_univ_iff_eq_zero`, `isNashEquilibrium_iff_eq_zero`.
- Assumption 2 (`equilibrium0407.tex:367`): `GameMonotonicity`.
- Assumption 3 (`equilibrium0407.tex:400`): `SocialCostAssumptions`, `socialGradXY`, `socialGradG`,
  `hasGradientAt_socialCost`, `isStronglyMonotoneOperatorOn_socialGradG`.
- Assumption 4 (`equilibrium0407.tex:426`): `supportGraph`, `consensusFactor`, `GraphAssumptions`.
- Assumption 5 (`equilibrium0407.tex:463`): `StepsizeAssumptions`, `stepsizeGamma`, `stepsizeEta`.
- Lemma 2 (`equilibrium0407.tex:497`):
  `isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG`,
  `lipschitz_gameMapF_add_smul_socialGradG`, `lipschitz_gameMapXY_add_smul_socialGradXY`,
  `existsUnique_tikhonovPt`, `tikhonovPt`, `tikhonovPt_eq_zero`.
- Lemma 3 (`equilibrium0407.tex:508`, Appendix proof): `tendsto_tikhonovPt`,
  `norm_tikhonovPt_sub_le`.

## Formalization Notes

In `equilibrium0407.tex`, Assumption 4 (Section II, lines 426–430) requires only that the
communication graph be undirected and connected and that $W$ be nonnegative and doubly stochastic,
without requiring self-loops or symmetric weights; for instance, the 2-vertex bipartite swap matrix
`bipartiteSwapMatrix = !![0, 1; 1, 0]` satisfies those conditions while having contraction factor
`consensusFactor 1 bipartiteSwapMatrix = 1` rather than `< 1`. Accordingly, `GraphAssumptions`
includes the explicit operator-norm contraction field `contraction : consensusFactor m W < 1`.
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2205_06979

/-! ### 1. Strategy Spaces, Aggregate Averages, and Kronecker Consensus Identities -/

section Carriers

/-- Strategy space $\mathbb{R}^m$ for each individual player, realized as
`EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
abbrev StrategySpace (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Joint strategy profile space $\mathbb{R}^{mN}$ for $N$ players, realized as the $\ell^2$ direct
sum `PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
abbrev ProfileSpace (N m : ℕ) := PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)

/-- Aggregate average $\bar{x} = \frac{1}{N} \sum_{i=1}^N x_i$ of a strategy profile
`x : ProfileSpace N m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def avgVec {N m : ℕ} (x : ProfileSpace N m) : StrategySpace m :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, x i

/-- Definitional unfolding of `avgVec`. -/
theorem avgVec_def {N m : ℕ} (x : ProfileSpace N m) :
    avgVec x = (N : ℝ)⁻¹ • ∑ i : Fin N, x i := rfl

@[simp] theorem avgVec_zero {N m : ℕ} : avgVec (0 : ProfileSpace N m) = 0 := by
  simp [avgVec]

@[simp] theorem avgVec_add {N m : ℕ} (x y : ProfileSpace N m) :
    avgVec (x + y) = avgVec x + avgVec y := by
  simp [avgVec, Finset.sum_add_distrib, smul_add]

@[simp] theorem avgVec_neg {N m : ℕ} (x : ProfileSpace N m) : avgVec (-x) = -avgVec x := by
  simp [avgVec, Finset.sum_neg_distrib]

@[simp] theorem avgVec_sub {N m : ℕ} (x y : ProfileSpace N m) :
    avgVec (x - y) = avgVec x - avgVec y := by
  simp [avgVec, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem avgVec_smul {N m : ℕ} (c : ℝ) (x : ProfileSpace N m) :
    avgVec (c • x) = c • avgVec x := by
  simp only [avgVec, PiLp.smul_apply, ← Finset.smul_sum, smul_comm c]

/-- Stacked replication $\mathbf{1}_N \otimes z$ of a single strategy vector `z` across all $N$
player coordinates. -/
@[expose, nolint defsWithUnderscore]
def repVec {N m : ℕ} (z : StrategySpace m) : ProfileSpace N m :=
  WithLp.toLp 2 fun _ : Fin N ↦ z

/-- Definitional unfolding of `repVec`. -/
theorem repVec_def {N m : ℕ} (z : StrategySpace m) :
    repVec (N := N) z = WithLp.toLp 2 fun _ : Fin N ↦ z := rfl

@[simp, grind =] theorem repVec_apply {N m : ℕ} (z : StrategySpace m) (i : Fin N) :
    repVec (N := N) z i = z := rfl

@[simp] theorem repVec_zero {N m : ℕ} : repVec (N := N) (0 : StrategySpace m) = 0 := rfl

@[simp] theorem repVec_add {N m : ℕ} (z₁ z₂ : StrategySpace m) :
    repVec (N := N) (z₁ + z₂) = repVec z₁ + repVec z₂ := rfl

@[simp] theorem repVec_neg {N m : ℕ} (z : StrategySpace m) :
    repVec (N := N) (-z) = -repVec z := rfl

@[simp] theorem repVec_sub {N m : ℕ} (z₁ z₂ : StrategySpace m) :
    repVec (N := N) (z₁ - z₂) = repVec z₁ - repVec z₂ := rfl

@[simp] theorem repVec_smul {N m : ℕ} (c : ℝ) (z : StrategySpace m) :
    repVec (N := N) (c • z) = c • repVec z := rfl

@[simp] theorem avgVec_repVec {N m : ℕ} [NeZero N] (z : StrategySpace m) :
    avgVec (repVec (N := N) z) = z := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [avgVec_def, repVec_apply, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Unilateral player replacement $(u, x_{-i})$ replacing player `i`'s strategy in `x` with `u`. -/
@[expose, nolint defsWithUnderscore]
def replacePlayer {N m : ℕ} (x : ProfileSpace N m) (i : Fin N)
    (u : StrategySpace m) : ProfileSpace N m := by
  classical
  exact WithLp.toLp 2 (Function.update (WithLp.ofLp x) i u)

/-- Definitional unfolding of `replacePlayer`. -/
theorem replacePlayer_def {N m : ℕ} (x : ProfileSpace N m) (i : Fin N) (u : StrategySpace m) :
    replacePlayer x i u = by
      classical
      exact WithLp.toLp 2 (Function.update (WithLp.ofLp x) i u) := rfl

@[simp, grind =] theorem replacePlayer_self {N m : ℕ} (x : ProfileSpace N m) (i : Fin N)
    (u : StrategySpace m) : replacePlayer x i u i = u := by
  classical
  simp [replacePlayer]

@[simp, grind =] theorem replacePlayer_of_ne {N m : ℕ} (x : ProfileSpace N m) {i j : Fin N}
    (hij : j ≠ i) (u : StrategySpace m) : replacePlayer x i u j = x j := by
  classical
  simp [replacePlayer, hij]

@[simp] theorem replacePlayer_eq_self {N m : ℕ} (x : ProfileSpace N m) (i : Fin N) :
    replacePlayer x i (x i) = x := by
  ext j k; by_cases hji : j = i <;> simp [hji]

theorem avgVec_replacePlayer_eq_erase {N m : ℕ} (x : ProfileSpace N m) (i : Fin N)
    (u : StrategySpace m) :
    avgVec (replacePlayer x i u) =
      (N : ℝ)⁻¹ • u + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j := by
  rw [avgVec_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), replacePlayer_self]
  have hsum : ∑ j ∈ Finset.univ.erase i, replacePlayer x i u j =
      ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_congr rfl fun j hj ↦ replacePlayer_of_ne x (Finset.ne_of_mem_erase hj) u
  rw [hsum, smul_add]

theorem avgVec_eq_add_erase {N m : ℕ} (x : ProfileSpace N m) (i : Fin N) :
    avgVec x = (N : ℝ)⁻¹ • x i + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j := by
  simpa only [replacePlayer_eq_self] using avgVec_replacePlayer_eq_erase x i (x i)

theorem avgVec_replacePlayer_eq_filter {N m : ℕ} (x : ProfileSpace N m) (i : Fin N)
    (u : StrategySpace m) :
    avgVec (replacePlayer x i u) =
      (N : ℝ)⁻¹ • u + (N : ℝ)⁻¹ • ∑ j : Fin N with j ≠ i, x j := by
  rw [avgVec_replacePlayer_eq_erase, ← Finset.filter_ne' Finset.univ i]

theorem avgVec_replacePlayer_eq_add {N m : ℕ} (x : ProfileSpace N m) (i : Fin N)
    (u : StrategySpace m) :
    avgVec (replacePlayer x i u) = avgVec x + (N : ℝ)⁻¹ • (u - x i) := by
  rw [avgVec_replacePlayer_eq_erase, avgVec_eq_add_erase x i, smul_sub]; abel

/-- Kronecker representation of consensus averaging:
$\mathbf{1}_N \otimes \bar{x} = \left(\frac{\mathbf{1}_N \mathbf{1}_N^T}{N} \otimes I_m\right)
\mathbf{x}$. -/
theorem repVec_avgVec_eq_kronIdMap {N m : ℕ} (x : ProfileSpace N m) :
    repVec (N := N) (avgVec x) =
      Matrix.kronIdMap (E := StrategySpace m) (Matrix.completeConsensus (Fin N)) x := by
  ext i
  simp [repVec, avgVec, Matrix.kronIdMap_apply, Matrix.completeConsensus_apply, Finset.smul_sum]

/-- Kronecker representation of consensus disagreement:
$\mathbf{x} - \mathbf{1}_N \otimes \bar{x} =
\left(\left(I_N - \frac{\mathbf{1}_N \mathbf{1}_N^T}{N}\right) \otimes I_m\right) \mathbf{x}$. -/
theorem sub_repVec_avgVec_eq_kronIdMap {N m : ℕ} (x : ProfileSpace N m) :
    x - repVec (avgVec x) =
      Matrix.kronIdMap (E := StrategySpace m) (Matrix.consensusProjMatrix (Fin N)) x := by
  rw [show Matrix.consensusProjMatrix (Fin N) = 1 - Matrix.completeConsensus (Fin N) by
    rw [Matrix.completeConsensus_eq_one_sub_consensusProjMatrix]; abel]
  rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply,
    repVec_avgVec_eq_kronIdMap]

/-- Squared Euclidean norm of a replicated vector:
$\|\mathbf{1}_N \otimes z\|^2 = N \|z\|^2$. -/
theorem norm_repVec_sq {N m : ℕ} (z : StrategySpace m) :
    ‖repVec (N := N) z‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [repVec]

/-- Orthogonality of disagreement $x - \mathbf{1}_N \otimes \bar{x}$ and consensus
$\mathbf{1}_N \otimes \bar{x}$. -/
theorem inner_sub_repVec_avgVec_repVec {N m : ℕ} (x : ProfileSpace N m) (z : StrategySpace m) :
    inner ℝ (x - repVec (avgVec x)) (repVec z) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp [PiLp.inner_apply]
  · have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, repVec_apply, inner_sub_left, Finset.sum_sub_distrib,
      ← sum_inner, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, avgVec_def,
      real_inner_smul_left, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]

/-- Pythagorean decomposition of the profile norm into consensus and disagreement components. -/
theorem norm_sub_repVec_avgVec_sq_add_norm_repVec_avgVec_sq {N m : ℕ} (x : ProfileSpace N m) :
    ‖x - repVec (avgVec x)‖ ^ 2 + ‖repVec (N := N) (avgVec x)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsplit : x = (x - repVec (avgVec x)) + repVec (avgVec x) := by abel
  conv_rhs => rw [hsplit]
  rw [norm_add_sq_real, inner_sub_repVec_avgVec_repVec, mul_zero, add_zero]

/-- The consensus averaging projection `x ↦ repVec (avgVec x)` is non-expansive. -/
theorem norm_repVec_avgVec_le {N m : ℕ} (x : ProfileSpace N m) :
    ‖repVec (N := N) (avgVec x)‖ ≤ ‖x‖ := by
  have hsq : ‖repVec (N := N) (avgVec x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sub_repVec_avgVec_sq_add_norm_repVec_avgVec_sq x,
      sq_nonneg ‖x - repVec (avgVec x)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- The consensus centering projection `x ↦ x - repVec (avgVec x)` is non-expansive. -/
theorem norm_sub_repVec_avgVec_le {N m : ℕ} (x : ProfileSpace N m) :
    ‖x - repVec (avgVec x)‖ ≤ ‖x‖ := by
  have hsq : ‖x - repVec (avgVec x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sub_repVec_avgVec_sq_add_norm_repVec_avgVec_sq x,
      sq_nonneg ‖repVec (N := N) (avgVec x)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Continuous linear map realizing `avgVec` on `ProfileSpace N m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def avgVecCLM (N m : ℕ) : ProfileSpace N m →L[ℝ] StrategySpace m :=
  LinearMap.mkContinuous
    { toFun := avgVec
      map_add' := avgVec_add
      map_smul' := avgVec_smul }
    1 fun x ↦ by
      rw [one_mul]
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp [avgVec]
      · have hle : ‖repVec (N := N) (avgVec x)‖ ≤ ‖x‖ := norm_repVec_avgVec_le x
        have hsq : ‖avgVec x‖ ^ 2 ≤ (N : ℝ) * ‖avgVec x‖ ^ 2 := by
          have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
          nlinarith [sq_nonneg ‖avgVec x‖]
        rw [← norm_repVec_sq] at hsq
        exact le_of_sq_le_sq (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hle 2)) (norm_nonneg x)

@[simp] theorem avgVecCLM_apply {N m : ℕ} (x : ProfileSpace N m) :
    avgVecCLM N m x = avgVec x := rfl

/-- Continuous linear map realizing `repVec` on `StrategySpace m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def repVecCLM (N m : ℕ) : StrategySpace m →L[ℝ] ProfileSpace N m :=
  LinearMap.mkContinuous
    { toFun := repVec
      map_add' := repVec_add
      map_smul' := repVec_smul }
    (Real.sqrt N) fun z ↦ by
      have hsq : ‖repVec (N := N) z‖ ^ 2 = (Real.sqrt N * ‖z‖) ^ 2 := by
        rw [norm_repVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact le_of_sq_le_sq hsq.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

@[simp] theorem repVecCLM_apply {N m : ℕ} (z : StrategySpace m) :
    repVecCLM N m z = repVec z := rfl

end Carriers

/-! ### 2. Aggregative Game, Partial Gradients, Pseudogradient, and Social Cost -/

section GameAndSocialCost

/-- A strategy profile `x` is a Nash equilibrium of the aggregative game with private cost
functions `f` if no player `i` can decrease `f i (x i) (avgVec x)` via a unilateral deviation
`u : StrategySpace m`. -/
@[expose, nolint defsWithUnderscore]
def IsNashEquilibrium {N m : ℕ} (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x : ProfileSpace N m) : Prop :=
  ∀ (i : Fin N) (u : StrategySpace m), f i (x i) (avgVec x) ≤ f i u (avgVec (replacePlayer x i u))

/-- Definitional unfolding of `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    IsNashEquilibrium f x =
      (∀ (i : Fin N) (u : StrategySpace m),
        f i (x i) (avgVec x) ≤ f i u (avgVec (replacePlayer x i u))) := rfl

/-- Equivalence of `IsNashEquilibrium` with the explicit sum-excluding-`i` formulation. -/
theorem isNashEquilibrium_iff_sum_erase {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    IsNashEquilibrium f x ↔
      ∀ (i : Fin N) (u : StrategySpace m),
        f i (x i) ((N : ℝ)⁻¹ • x i + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j) ≤
          f i u ((N : ℝ)⁻¹ • u + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j) := by
  refine forall₂_congr fun i u ↦ ?_
  rw [← avgVec_eq_add_erase x i, ← avgVec_replacePlayer_eq_erase x i u]

/-- The set $X^*$ of Nash equilibria of the aggregative game `f`. -/
@[expose, nolint defsWithUnderscore]
def nashEqSet {N m : ℕ} (f : Fin N → StrategySpace m → StrategySpace m → ℝ) :
    Set (ProfileSpace N m) :=
  {x | IsNashEquilibrium f x}

/-- Definitional unfolding of `nashEqSet`. -/
theorem nashEqSet_def {N m : ℕ} (f : Fin N → StrategySpace m → StrategySpace m → ℝ) :
    nashEqSet f = {x | IsNashEquilibrium f x} := rfl

@[simp, grind =] theorem mem_nashEqSet_iff {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {x : ProfileSpace N m} :
    x ∈ nashEqSet f ↔ IsNashEquilibrium f x := Iff.rfl

/-- Partial Riesz gradient $\nabla_1 \varphi(u, v) = \nabla_{u} \varphi(\cdot, v)(u)$ of a function
`φ : StrategySpace m → StrategySpace m → ℝ` in its first argument. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialGrad1 {m : ℕ} (φ : StrategySpace m → StrategySpace m → ℝ)
    (u v : StrategySpace m) : StrategySpace m :=
  gradient (fun w ↦ φ w v) u

/-- Definitional unfolding of `partialGrad1`. -/
theorem partialGrad1_def {m : ℕ} (φ : StrategySpace m → StrategySpace m → ℝ)
    (u v : StrategySpace m) :
    partialGrad1 φ u v = gradient (fun w ↦ φ w v) u := rfl

/-- Partial Riesz gradient $\nabla_2 \varphi(u, v) = \nabla_{v} \varphi(u, \cdot)(v)$ of a function
`φ : StrategySpace m → StrategySpace m → ℝ` in its second argument. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialGrad2 {m : ℕ} (φ : StrategySpace m → StrategySpace m → ℝ)
    (u v : StrategySpace m) : StrategySpace m :=
  gradient (fun w ↦ φ u w) v

/-- Definitional unfolding of `partialGrad2`. -/
theorem partialGrad2_def {m : ℕ} (φ : StrategySpace m → StrategySpace m → ℝ)
    (u v : StrategySpace m) :
    partialGrad2 φ u v = gradient (fun w ↦ φ u w) v := rfl

/-- Stacked first-argument partial gradient $\nabla_1 f(\mathbf{x}, \mathbf{y})$ evaluated
coordinatewise at `(x i, y i)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stackPartialGrad1 {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    ProfileSpace N m :=
  WithLp.toLp 2 fun i ↦ partialGrad1 (f i) (x i) (y i)

/-- Definitional unfolding of `stackPartialGrad1`. -/
theorem stackPartialGrad1_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    stackPartialGrad1 f x y = WithLp.toLp 2 fun i ↦ partialGrad1 (f i) (x i) (y i) := rfl

@[simp, grind =] theorem stackPartialGrad1_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) (i : Fin N) :
    stackPartialGrad1 f x y i = partialGrad1 (f i) (x i) (y i) := rfl

/-- Stacked second-argument partial gradient $\nabla_2 f(\mathbf{x}, \mathbf{y})$ evaluated
coordinatewise at `(x i, y i)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stackPartialGrad2 {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    ProfileSpace N m :=
  WithLp.toLp 2 fun i ↦ partialGrad2 (f i) (x i) (y i)

/-- Definitional unfolding of `stackPartialGrad2`. -/
theorem stackPartialGrad2_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    stackPartialGrad2 f x y = WithLp.toLp 2 fun i ↦ partialGrad2 (f i) (x i) (y i) := rfl

@[simp, grind =] theorem stackPartialGrad2_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) (i : Fin N) :
    stackPartialGrad2 f x y i = partialGrad2 (f i) (x i) (y i) := rfl

/-- Extended two-argument game gradient mapping
$\nabla_1 f(\mathbf{x}, \mathbf{y}) + \frac{1}{N} \nabla_2 f(\mathbf{x}, \mathbf{y})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gameMapXY {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    ProfileSpace N m :=
  stackPartialGrad1 f x y + (N : ℝ)⁻¹ • stackPartialGrad2 f x y

/-- Definitional unfolding of `gameMapXY`. -/
theorem gameMapXY_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    gameMapXY f x y = stackPartialGrad1 f x y + (N : ℝ)⁻¹ • stackPartialGrad2 f x y := rfl

@[simp, grind =] theorem gameMapXY_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) (i : Fin N) :
    gameMapXY f x y i =
      partialGrad1 (f i) (x i) (y i) + (N : ℝ)⁻¹ • partialGrad2 (f i) (x i) (y i) := rfl

/-- Game pseudogradient operator
$F(\mathbf{x}) = \nabla_1 f(\mathbf{x}, \mathbf{1}_N \otimes \bar{x}) +
\frac{1}{N} \nabla_2 f(\mathbf{x}, \mathbf{1}_N \otimes \bar{x})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gameMapF {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    ProfileSpace N m :=
  gameMapXY f x (repVec (avgVec x))

/-- Definitional unfolding of `gameMapF`. -/
theorem gameMapF_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    gameMapF f x = gameMapXY f x (repVec (avgVec x)) := rfl

@[simp, grind =] theorem gameMapF_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) (i : Fin N) :
    gameMapF f x i =
      partialGrad1 (f i) (x i) (avgVec x) + (N : ℝ)⁻¹ • partialGrad2 (f i) (x i) (avgVec x) := rfl

/-- Total social cost $g(\mathbf{x}) = \sum_{i=1}^N g_i(x_i, \bar{x})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def socialCost {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) : ℝ :=
  ∑ i : Fin N, g i (x i) (avgVec x)

/-- Definitional unfolding of `socialCost`. -/
theorem socialCost_def {N m : ℕ} (g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x : ProfileSpace N m) :
    socialCost g x = ∑ i : Fin N, g i (x i) (avgVec x) := rfl

/-- Extended two-argument social gradient mapping
$\nabla_1 g(\mathbf{x}, \mathbf{y}) +
\left(\frac{\mathbf{1}_N \mathbf{1}_N^T}{N} \otimes I_m\right)
\nabla_2 g(\mathbf{x}, \mathbf{y})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def socialGradXY {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    ProfileSpace N m :=
  stackPartialGrad1 g x y + repVec (avgVec (stackPartialGrad2 g x y))

/-- Definitional unfolding of `socialGradXY`. -/
theorem socialGradXY_def {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    socialGradXY g x y = stackPartialGrad1 g x y + repVec (avgVec (stackPartialGrad2 g x y)) := rfl

theorem socialGradXY_eq_kronIdMap {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) :
    socialGradXY g x y = stackPartialGrad1 g x y +
      Matrix.kronIdMap (E := StrategySpace m) (Matrix.completeConsensus (Fin N))
        (stackPartialGrad2 g x y) := by
  rw [socialGradXY_def, repVec_avgVec_eq_kronIdMap]

@[simp, grind =] theorem socialGradXY_apply {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x y : ProfileSpace N m) (i : Fin N) :
    socialGradXY g x y i =
      partialGrad1 (g i) (x i) (y i) +
        (N : ℝ)⁻¹ • ∑ j : Fin N, partialGrad2 (g j) (x j) (y j) := rfl

/-- Exact gradient map of `socialCost g`:
$\nabla g(\mathbf{x}) = \nabla_1 g(\mathbf{x}, \mathbf{1}_N \otimes \bar{x}) +
\left(\frac{\mathbf{1}_N \mathbf{1}_N^T}{N} \otimes I_m\right)
\nabla_2 g(\mathbf{x}, \mathbf{1}_N \otimes \bar{x})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def socialGradG {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    ProfileSpace N m :=
  socialGradXY g x (repVec (avgVec x))

/-- Definitional unfolding of `socialGradG`. -/
theorem socialGradG_def {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) :
    socialGradG g x = socialGradXY g x (repVec (avgVec x)) := rfl

@[simp, grind =] theorem socialGradG_apply {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (x : ProfileSpace N m) (i : Fin N) :
    socialGradG g x i =
      partialGrad1 (g i) (x i) (avgVec x) +
        (N : ℝ)⁻¹ • ∑ j : Fin N, partialGrad2 (g j) (x j) (avgVec x) := rfl

end GameAndSocialCost

/-! ### 3. Calculus Helpers for Partial and Joint Gradients -/

private lemma hasFDerivAt_uncurry_partialGrad {m : ℕ}
    {φ : StrategySpace m → StrategySpace m → ℝ} {u v : StrategySpace m}
    (hdiff : DifferentiableAt ℝ (Function.uncurry φ) (u, v)) :
    HasFDerivAt (Function.uncurry φ)
      ((InnerProductSpace.toDual ℝ (StrategySpace m) (partialGrad1 φ u v)).comp
          (ContinuousLinearMap.fst ℝ (StrategySpace m) (StrategySpace m)) +
        (InnerProductSpace.toDual ℝ (StrategySpace m) (partialGrad2 φ u v)).comp
          (ContinuousLinearMap.snd ℝ (StrategySpace m) (StrategySpace m)))
      (u, v) := by
  have hp1 : HasFDerivAt (fun e : StrategySpace m ↦ (e, v))
      (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m)) u :=
    hasFDerivAt_prodMk_left u v
  have hp2 : HasFDerivAt (fun f : StrategySpace m ↦ (u, f))
      (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m)) v :=
    hasFDerivAt_prodMk_right u v
  have h1 : HasFDerivAt (fun w ↦ φ w v)
      ((fderiv ℝ (Function.uncurry φ) (u, v)).comp
        (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m))) u :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hdiff.hasFDerivAt.comp u hp1
  have h2 : HasFDerivAt (fun w ↦ φ u w)
      ((fderiv ℝ (Function.uncurry φ) (u, v)).comp
        (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m))) v :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hdiff.hasFDerivAt.comp v hp2
  have hg1 : partialGrad1 φ u v =
      (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
        ((fderiv ℝ (Function.uncurry φ) (u, v)).comp
          (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m))) := by
    rw [partialGrad1_def, gradient, h1.fderiv]
  have hg2 : partialGrad2 φ u v =
      (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
        ((fderiv ℝ (Function.uncurry φ) (u, v)).comp
          (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m))) := by
    rw [partialGrad2_def, gradient, h2.fderiv]
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext p
  · simp [hg1]
  · simp [hg2]

private lemma continuous_partialGrad1 {m : ℕ}
    {φ : StrategySpace m → StrategySpace m → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : StrategySpace m × StrategySpace m ↦ partialGrad1 φ p.1 p.2) := by
  have hfd : Continuous (fderiv ℝ (Function.uncurry φ)) := hcd.continuous_fderiv one_ne_zero
  have heq : (fun p : StrategySpace m × StrategySpace m ↦ partialGrad1 φ p.1 p.2) =
      fun p ↦ (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m))) := by
    ext1 p
    have hp1 : HasFDerivAt (fun e : StrategySpace m ↦ (e, p.2))
        (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m)) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    have h1 : HasFDerivAt (fun w ↦ φ w p.2)
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inl ℝ (StrategySpace m) (StrategySpace m))) p.1 :=
      by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (hcd.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hp1
    rw [partialGrad1_def, gradient, h1.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (StrategySpace m)).symm.continuous.comp
    (hfd.clm_comp continuous_const)

private lemma continuous_partialGrad2 {m : ℕ}
    {φ : StrategySpace m → StrategySpace m → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : StrategySpace m × StrategySpace m ↦ partialGrad2 φ p.1 p.2) := by
  have hfd : Continuous (fderiv ℝ (Function.uncurry φ)) := hcd.continuous_fderiv one_ne_zero
  have heq : (fun p : StrategySpace m × StrategySpace m ↦ partialGrad2 φ p.1 p.2) =
      fun p ↦ (InnerProductSpace.toDual ℝ (StrategySpace m)).symm
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m))) := by
    ext1 p
    have hp2 : HasFDerivAt (fun f : StrategySpace m ↦ (p.1, f))
        (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m)) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have h2 : HasFDerivAt (fun w ↦ φ p.1 w)
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inr ℝ (StrategySpace m) (StrategySpace m))) p.2 :=
      by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (hcd.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hp2
    rw [partialGrad2_def, gradient, h2.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (StrategySpace m)).symm.continuous.comp
    (hfd.clm_comp continuous_const)

private lemma continuous_gameMapF_of_contDiff {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hcd : ∀ i, ContDiff ℝ 1 (Function.uncurry (f i))) :
    Continuous (gameMapF f) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hpair : Continuous (fun x : ProfileSpace N m ↦ (x i, avgVec x)) :=
    (PiLp.continuous_apply 2 _ i).prodMk (avgVecCLM N m).continuous
  exact ((continuous_partialGrad1 (hcd i)).comp hpair).add
    (((continuous_partialGrad2 (hcd i)).comp hpair).const_smul (N : ℝ)⁻¹)

/-- Fréchet gradient identity for the total social cost `socialCost g`: at every profile `x`,
`socialCost g` has Riesz gradient `socialGradG g x`. -/
theorem hasGradientAt_socialCost {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hcd : ∀ i : Fin N, ContDiff ℝ 1 (Function.uncurry (g i))) (x : ProfileSpace N m) :
    HasGradientAt (socialCost g) (socialGradG g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm (i : Fin N) : HasFDerivAt (fun z : ProfileSpace N m ↦ g i (z i) (avgVec z))
      ((InnerProductSpace.toDual ℝ (StrategySpace m)
          (partialGrad1 (g i) (x i) (avgVec x))).comp (PiLp.proj 2 _ i) +
        (InnerProductSpace.toDual ℝ (StrategySpace m)
          (partialGrad2 (g i) (x i) (avgVec x))).comp (avgVecCLM N m)) x := by
    have hdiff := (hcd i).differentiable one_ne_zero (x i, avgVec x)
    have hphi := hasFDerivAt_uncurry_partialGrad hdiff
    have hpair : HasFDerivAt (fun z : ProfileSpace N m ↦ (z i, avgVec z))
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ StrategySpace m) i).prod (avgVecCLM N m)) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ StrategySpace m) i).hasFDerivAt.prodMk
        (avgVecCLM N m).hasFDerivAt
    refine (hphi.comp x hpair).congr_fderiv ?_
    ext h; simp
  have hsum : HasFDerivAt (fun z : ProfileSpace N m ↦ ∑ i : Fin N, g i (z i) (avgVec z))
      (∑ i : Fin N,
        ((InnerProductSpace.toDual ℝ (StrategySpace m)
            (partialGrad1 (g i) (x i) (avgVec x))).comp (PiLp.proj 2 _ i) +
          (InnerProductSpace.toDual ℝ (StrategySpace m)
            (partialGrad2 (g i) (x i) (avgVec x))).comp (avgVecCLM N m))) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine (show HasFDerivAt (socialCost g) _ x from hsum).congr_fderiv ?_
  ext h
  rcases Nat.eq_zero_or_pos N with rfl | _
  · simp [PiLp.inner_apply]
  · simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, avgVecCLM_apply, InnerProductSpace.toDual_apply_apply]
    rw [Finset.sum_add_distrib, ← sum_inner]
    conv_rhs =>
      rw [PiLp.inner_apply]
      arg 2; ext i; rw [socialGradG_apply, inner_add_left]
    rw [Finset.sum_add_distrib]
    congr 1
    calc inner ℝ (∑ i : Fin N, partialGrad2 (g i) (x i) (avgVec x)) (avgVec h)
        = (N : ℝ)⁻¹ * inner ℝ (∑ i : Fin N, partialGrad2 (g i) (x i) (avgVec x))
            (∑ j : Fin N, h j) := by
          rw [avgVec_def (x := h), real_inner_smul_right]
      _ = (N : ℝ)⁻¹ * ∑ j : Fin N,
            inner ℝ (∑ i : Fin N, partialGrad2 (g i) (x i) (avgVec x)) (h j) := by
          rw [inner_sum]
      _ = ∑ j : Fin N, (N : ℝ)⁻¹ *
            inner ℝ (∑ i : Fin N, partialGrad2 (g i) (x i) (avgVec x)) (h j) := by
          rw [Finset.mul_sum]
      _ = ∑ j : Fin N,
            inner ℝ ((N : ℝ)⁻¹ • ∑ i : Fin N, partialGrad2 (g i) (x i) (avgVec x)) (h j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left]

/-- Global equality `gradient (socialCost g) = socialGradG g` under $C^1$ regularity of each
`g i`. -/
theorem gradient_socialCost_eq {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hcd : ∀ i : Fin N, ContDiff ℝ 1 (Function.uncurry (g i))) :
    gradient (socialCost g) = socialGradG g :=
  gradient_eq (hasGradientAt_socialCost hcd)

/-! ### 4. Standing Assumptions -/

section Assumptions

/-- Standing regularity assumptions on the aggregative game cost functions `f`: positive player
count $N \ge 1$, convexity of each player's unilateral objective $u \mapsto f_i(u, \bar{x}(u,
x_{-i}))$, and continuous differentiability of each $f_i$ on $\mathbb{R}^{2m}$. -/
structure GameRegularity {N m : ℕ} (f : Fin N → StrategySpace m → StrategySpace m → ℝ) :
    Prop where
  pos_N : 0 < N
  player_convex : ∀ (i : Fin N) (x : ProfileSpace N m),
    ConvexOn ℝ Set.univ (fun u ↦ f i u (avgVec (replacePlayer x i u)))
  contDiff : ∀ i : Fin N, ContDiff ℝ 1 (Function.uncurry (f i))

theorem GameRegularity.neZero {N m : ℕ} {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hf : GameRegularity f) : NeZero N := ⟨hf.pos_N.ne'⟩

/-- Standing monotonicity and Lipschitz assumptions on the game operator `gameMapF f` and its
two-argument extension `gameMapXY f`, together with nonemptiness of `nashEqSet f`. -/
structure GameMonotonicity {N m : ℕ} (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (L_F : ℝ) : Prop where
  L_F_nonneg : 0 ≤ L_F
  monotone : GameTheory.IsMonotoneOperatorOn Set.univ (gameMapF f)
  lipschitz_F : ∀ x x', ‖gameMapF f x - gameMapF f x'‖ ≤ L_F * ‖x - x'‖
  lipschitz_XY : ∀ x y x' y',
    ‖gameMapXY f x y - gameMapXY f x' y'‖ ≤ L_F * (‖x - x'‖ + ‖y - y'‖)
  nashEqSet_nonempty : (nashEqSet f).Nonempty

theorem GameMonotonicity.continuous_F {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F : ℝ}
    (hf : GameMonotonicity f L_F) : Continuous (gameMapF f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L_F, hf.L_F_nonneg⟩) fun x x' ↦ by
    change ‖gameMapF f x - gameMapF f x'‖ ≤ L_F * ‖x - x'‖
    exact hf.lipschitz_F x x').continuous

/-- Standing strong convexity and Lipschitz gradient assumptions on the social cost functions
`g`. -/
structure SocialCostAssumptions {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ) (μ_g L_1 L_2 : ℝ) : Prop where
  mu_g_pos : 0 < μ_g
  L_1_nonneg : 0 ≤ L_1
  L_2_nonneg : 0 ≤ L_2
  contDiff : ∀ i : Fin N, ContDiff ℝ 1 (Function.uncurry (g i))
  strongConvex : StrongConvexOn Set.univ μ_g (socialCost g)
  lipschitz_G : ∀ x x', ‖socialGradG g x - socialGradG g x'‖ ≤ L_1 * ‖x - x'‖
  lipschitz_XY : ∀ x y x' y',
    ‖socialGradXY g x y - socialGradXY g x' y'‖ ≤ L_1 * (‖x - x'‖ + ‖y - y'‖)
  lipschitz_grad2 : ∀ x y x' y',
    ‖stackPartialGrad2 g x y - stackPartialGrad2 g x' y'‖ ≤ L_2 * (‖x - x'‖ + ‖y - y'‖)

theorem SocialCostAssumptions.continuous_G {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ} {μ_g L_1 L_2 : ℝ}
    (hg : SocialCostAssumptions g μ_g L_1 L_2) : Continuous (socialGradG g) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L_1, hg.L_1_nonneg⟩) fun x x' ↦ by
    change ‖socialGradG g x - socialGradG g x'‖ ≤ L_1 * ‖x - x'‖
    exact hg.lipschitz_G x x').continuous

theorem SocialCostAssumptions.differentiable {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ} {μ_g L_1 L_2 : ℝ}
    (hg : SocialCostAssumptions g μ_g L_1 L_2) : Differentiable ℝ (socialCost g) :=
  fun x ↦ (hasGradientAt_socialCost hg.contDiff x).differentiableAt

theorem SocialCostAssumptions.continuous {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ} {μ_g L_1 L_2 : ℝ}
    (hg : SocialCostAssumptions g μ_g L_1 L_2) : Continuous (socialCost g) :=
  hg.differentiable.continuous

/-- The social cost gradient `socialGradG g` is `μ_g`-strongly monotone on `Set.univ` under
`SocialCostAssumptions`. -/
theorem isStronglyMonotoneOperatorOn_socialGradG {N m : ℕ}
    {g : Fin N → StrategySpace m → StrategySpace m → ℝ} {μ_g L_1 L_2 : ℝ}
    (hg : SocialCostAssumptions g μ_g L_1 L_2) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ_g (socialGradG g) :=
  GameTheory.isStronglyMonotoneOperatorOn_grad_of_strongConvexOn hg.strongConvex
    fun z _ ↦ hasGradientAt_socialCost hg.contDiff z

/-- Undirected simple graph induced by positive off-diagonal entries of a weight matrix `W`. -/
@[expose, nolint defsWithUnderscore]
def supportGraph {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ 0 < W i j ∧ 0 < W j i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem supportGraph_adj {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (supportGraph W).Adj i j ↔ i ≠ j ∧ 0 < W i j ∧ 0 < W j i := Iff.rfl

/-- Consensus contraction factor
$\rho = \left\|\left(W - \frac{\mathbf{1}_N \mathbf{1}_N^T}{N}\right) \otimes I_m\right\|$
of a weight matrix `W` on `ProfileSpace N m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def consensusFactor {N : ℕ} (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ‖Matrix.kronIdCLM (E := StrategySpace m) (W - Matrix.completeConsensus (Fin N))‖

/-- Definitional unfolding of `consensusFactor`. -/
theorem consensusFactor_def {N : ℕ} (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    consensusFactor m W =
      ‖Matrix.kronIdCLM (E := StrategySpace m) (W - Matrix.completeConsensus (Fin N))‖ := rfl

theorem consensusFactor_nonneg {N : ℕ} (m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ consensusFactor m W := norm_nonneg _

/-- Standing communication graph assumptions: undirected support, connectivity, double
stochasticity, and strict consensus contraction `consensusFactor m W < 1`. -/
structure GraphAssumptions (N m : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) : Prop where
  undirected : ∀ i j, 0 < W i j ↔ 0 < W j i
  connected : (supportGraph W).Connected
  doublyStochastic : W ∈ doublyStochastic ℝ (Fin N)
  contraction : ‖Matrix.kronIdCLM (E := StrategySpace m)
    (W - Matrix.completeConsensus (Fin N))‖ < 1

theorem GraphAssumptions.consensusFactor_lt_one {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) : consensusFactor m W < 1 := hW.contraction

theorem GraphAssumptions.pos_N {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) : 0 < N := by
  have hcard : 0 < Fintype.card (Fin N) := Fintype.card_pos_iff.mpr hW.connected.nonempty
  simpa using hcard

theorem GraphAssumptions.neZero {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) : NeZero N := ⟨hW.pos_N.ne'⟩

theorem GraphAssumptions.nonneg {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) (i j : Fin N) : 0 ≤ W i j :=
  nonneg_of_mem_doublyStochastic hW.doublyStochastic

theorem GraphAssumptions.rowSum_eq_one {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) (i : Fin N) : ∑ j : Fin N, W i j = 1 :=
  sum_row_of_mem_doublyStochastic hW.doublyStochastic i

theorem GraphAssumptions.colSum_eq_one {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : GraphAssumptions N m W) (j : Fin N) : ∑ i : Fin N, W i j = 1 :=
  sum_col_of_mem_doublyStochastic hW.doublyStochastic j

/-- Double stochasticity preserves the profile average under `Matrix.kronIdMap`. -/
theorem avgVec_kronIdMap_of_mem_doublyStochastic {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin N)) (v : ProfileSpace N m) :
    avgVec (Matrix.kronIdMap (E := StrategySpace m) W v) = avgVec v := by
  simp only [avgVec_def, Matrix.kronIdMap_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Consensus contraction estimate
$\|(W \otimes I_m)\mathbf{v} - \mathbf{1}_N \otimes \bar{v}\| \le
\rho \|\mathbf{v} - \mathbf{1}_N \otimes \bar{v}\|$. -/
theorem norm_kronIdMap_sub_repVec_avgVec_le {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin N)) (v : ProfileSpace N m) :
    ‖Matrix.kronIdMap (E := StrategySpace m) W v - repVec (avgVec v)‖ ≤
      consensusFactor m W * ‖v - repVec (avgVec v)‖ := by
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.completeConsensus (Fin N)
  have hWJ : W * J = J := by
    rcases Nat.eq_zero_or_pos N with rfl | _
    · ext i; exact isEmptyElim i
    · ext i j
      simp only [J, Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul,
        sum_row_of_mem_doublyStochastic hW i, one_mul]
  have hJJ : J * J = J := by
    rcases Nat.eq_zero_or_pos N with rfl | _
    · ext i; exact isEmptyElim i
    · exact Matrix.completeConsensus_mul_self
  have hmul : (W - J) * (1 - J) = W - J := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, Matrix.mul_one, hWJ, hJJ]
    abel
  have hdiff : Matrix.kronIdMap (E := StrategySpace m) W v - repVec (avgVec v) =
      Matrix.kronIdCLM (E := StrategySpace m) (W - J) (v - repVec (avgVec v)) := by
    rw [Matrix.kronIdCLM_apply, repVec_avgVec_eq_kronIdMap]
    calc Matrix.kronIdMap (E := StrategySpace m) W v - Matrix.kronIdMap J v
        = Matrix.kronIdMap (E := StrategySpace m) (W - J) v := by rw [Matrix.kronIdMap_sub]; rfl
      _ = Matrix.kronIdMap (E := StrategySpace m) ((W - J) * (1 - J)) v := by rw [hmul]
      _ = Matrix.kronIdMap (E := StrategySpace m) (W - J)
            (Matrix.kronIdMap (E := StrategySpace m) (1 - J) v) := by
          rw [Matrix.kronIdMap_mul]; rfl
      _ = Matrix.kronIdMap (E := StrategySpace m) (W - J) (v - Matrix.kronIdMap J v) := by
          congr 1
          rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_id]
          rfl
  rw [hdiff]
  exact (Matrix.kronIdCLM (E := StrategySpace m) (W - J)).le_opNorm (v - repVec (avgVec v))

/-- Primal step-size sequence $\gamma_k = \gamma_0 (k + 1)^{-a}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stepsizeGamma (γ₀ a : ℝ) (k : ℕ) : ℝ := γ₀ / ((k : ℝ) + 1) ^ a

/-- Definitional unfolding of `stepsizeGamma`. -/
theorem stepsizeGamma_def (γ₀ a : ℝ) (k : ℕ) :
    stepsizeGamma γ₀ a k = γ₀ / ((k : ℝ) + 1) ^ a := rfl

/-- Regularization parameter sequence $\eta_k = \eta_0 (k + 1)^{-b}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stepsizeEta (η₀ b : ℝ) (k : ℕ) : ℝ := η₀ / ((k : ℝ) + 1) ^ b

/-- Definitional unfolding of `stepsizeEta`. -/
theorem stepsizeEta_def (η₀ b : ℝ) (k : ℕ) :
    stepsizeEta η₀ b k = η₀ / ((k : ℝ) + 1) ^ b := rfl

/-- Standing step-size parameter assumptions: $\gamma_0, \eta_0 > 0$ and $0 < b < a < 1$ with
$a + b < 1$. -/
structure StepsizeAssumptions (γ₀ η₀ a b : ℝ) : Prop where
  gamma0_pos : 0 < γ₀
  eta0_pos : 0 < η₀
  b_pos : 0 < b
  b_lt_a : b < a
  a_lt_one : a < 1
  add_lt_one : a + b < 1

theorem StepsizeAssumptions.a_pos {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) : 0 < a :=
  h.b_pos.trans h.b_lt_a

theorem StepsizeAssumptions.b_lt_one {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) :
    b < 1 := h.b_lt_a.trans h.a_lt_one

@[simp] theorem stepsizeGamma_zero (γ₀ a : ℝ) : stepsizeGamma γ₀ a 0 = γ₀ := by
  simp [stepsizeGamma]

@[simp] theorem stepsizeEta_zero (η₀ b : ℝ) : stepsizeEta η₀ b 0 = η₀ := by
  simp [stepsizeEta]

theorem stepsizeGamma_pos {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) (k : ℕ) :
    0 < stepsizeGamma γ₀ a k := div_pos h.gamma0_pos (Real.rpow_pos_of_pos (by positivity) a)

theorem stepsizeEta_pos {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) (k : ℕ) :
    0 < stepsizeEta η₀ b k := div_pos h.eta0_pos (Real.rpow_pos_of_pos (by positivity) b)

theorem antitone_stepsizeGamma {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) :
    Antitone (stepsizeGamma γ₀ a) := fun _ _ hij ↦
  div_le_div_of_nonneg_left h.gamma0_pos.le (Real.rpow_pos_of_pos (by positivity) a)
    (Real.rpow_le_rpow (by positivity) (by gcongr) h.a_pos.le)

theorem antitone_stepsizeEta {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) :
    Antitone (stepsizeEta η₀ b) := fun _ _ hij ↦
  div_le_div_of_nonneg_left h.eta0_pos.le (Real.rpow_pos_of_pos (by positivity) b)
    (Real.rpow_le_rpow (by positivity) (by gcongr) h.b_pos.le)

private lemma tendsto_const_div_nat_add_one_rpow (c p : ℝ) (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 1) ^ p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

theorem tendsto_stepsizeGamma {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) :
    Tendsto (stepsizeGamma γ₀ a) atTop (𝓝 0) :=
  tendsto_const_div_nat_add_one_rpow γ₀ a h.a_pos

theorem tendsto_stepsizeEta {γ₀ η₀ a b : ℝ} (h : StepsizeAssumptions γ₀ η₀ a b) :
    Tendsto (stepsizeEta η₀ b) atTop (𝓝 0) :=
  tendsto_const_div_nat_add_one_rpow η₀ b h.b_pos

end Assumptions

/-! ### 5. Variational Inequality Equivalence and Regularized Monotonicity -/

section VIAndLemma2

/-- Chain rule for player `i`'s unilateral objective
`u ↦ f i u (avgVec (replacePlayer x i u))` at `x i`, yielding gradient `gameMapF f x i`. -/
theorem hasGradientAt_playerObj {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {x : ProfileSpace N m} {i : Fin N}
    (hdiff : DifferentiableAt ℝ (Function.uncurry (f i)) (x i, avgVec x)) :
    HasGradientAt (fun u ↦ f i u (avgVec (replacePlayer x i u))) (gameMapF f x i) (x i) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hphi0 : HasFDerivAt (Function.uncurry (f i))
      ((InnerProductSpace.toDual ℝ (StrategySpace m)
          (partialGrad1 (f i) (x i) (avgVec x))).comp
          (ContinuousLinearMap.fst ℝ (StrategySpace m) (StrategySpace m)) +
        (InnerProductSpace.toDual ℝ (StrategySpace m)
          (partialGrad2 (f i) (x i) (avgVec x))).comp
          (ContinuousLinearMap.snd ℝ (StrategySpace m) (StrategySpace m)))
      (x i, avgVec x + (N : ℝ)⁻¹ • (x i - x i)) := by
    simpa only [sub_self, smul_zero, add_zero] using hasFDerivAt_uncurry_partialGrad hdiff
  rw [show (fun u ↦ f i u (avgVec (replacePlayer x i u))) =
      (Function.uncurry (f i)) ∘ (fun u ↦ (u, avgVec x + (N : ℝ)⁻¹ • (u - x i))) by
    ext1 u; simp [avgVec_replacePlayer_eq_add]]
  have hpair : HasFDerivAt (fun u : StrategySpace m ↦ (u, avgVec x + (N : ℝ)⁻¹ • (u - x i)))
      ((ContinuousLinearMap.id ℝ (StrategySpace m)).prod
        ((N : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (StrategySpace m))) (x i) :=
    (hasFDerivAt_id (x i)).prodMk
      ((((hasFDerivAt_id (x i)).sub_const (x i)).const_smul (N : ℝ)⁻¹).const_add (avgVec x))
  refine (hphi0.comp (x i) hpair).congr_fderiv ?_
  ext h
  simp [gameMapF_apply]

/-- Variational inequality characterization of Nash equilibria: under `GameRegularity f`, `x` is
a Nash equilibrium if and only if `x` solves $VI(\mathbb{R}^{mN}, F)$. -/
theorem isNashEquilibrium_iff_isVariationalInequalitySol {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hf : GameRegularity f) {x : ProfileSpace N m} :
    IsNashEquilibrium f x ↔ GameTheory.IsVariationalInequalitySol Set.univ (gameMapF f) x := by
  let S : Fin N → Set (StrategySpace m) := fun _ ↦ Set.univ
  have hS : GameTheory.piLpStrategySet S = Set.univ := by ext z; simp [S]
  rw [← hS, GameTheory.isVariationalInequalitySol_piLpStrategySet_iff, isNashEquilibrium_def]
  refine forall_congr' fun i ↦ ?_
  have hgrad : HasGradientAt (fun u ↦ f i u (avgVec (replacePlayer x i u)))
      (gameMapF f x i) (x i) :=
    hasGradientAt_playerObj ((hf.contDiff i).differentiable one_ne_zero (x i, avgVec x))
  have hmin := (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
    (hf.player_convex i x) (Set.mem_univ (x i))
    (g := fun _ ↦ gameMapF f x i) hgrad).symm
  rw [GameTheory.isVariationalInequalitySol_iff] at hmin
  simp only [S, Set.mem_univ, true_and]
  simpa [IsMinOn, IsMinFilter] using hmin.symm

/-- Unconstrained Stampacchia variational inequality equivalence: on the full inner product space
`Set.univ`, `x` solves `VI(Set.univ, G)` if and only if `G x = 0`. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E → E} {x : E} :
    GameTheory.IsVariationalInequalitySol Set.univ G x ↔ G x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hx ↦ ⟨Set.mem_univ x, fun y _ ↦ by simp [hx]⟩⟩
  have htest := hvi (x - G x) (Set.mem_univ _)
  rw [show (x - G x) - x = -G x by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at htest
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (G x)]) (norm_nonneg (G x)))

/-- Under `GameRegularity f`, `x` is a Nash equilibrium if and only if `gameMapF f x = 0`. -/
theorem isNashEquilibrium_iff_eq_zero {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    (hf : GameRegularity f) {x : ProfileSpace N m} :
    IsNashEquilibrium f x ↔ gameMapF f x = 0 :=
  (isNashEquilibrium_iff_isVariationalInequalitySol hf).trans
    isVariationalInequalitySol_univ_iff_eq_zero

/-- Strong monotonicity of the Tikhonov-regularized game map `F + η • ∇g`: under
`GameMonotonicity f L_F` and `SocialCostAssumptions g μ_g L_1 L_2`, `x ↦ gameMapF f x +
η • socialGradG g x` is `(η * μ_g)`-strongly monotone for every `0 ≤ η`. -/
theorem isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 ≤ η) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (η * μ_g)
      (fun x ↦ gameMapF f x + η • socialGradG g x) := by
  intro x _ y _
  have hF := hf.monotone x (Set.mem_univ x) y (Set.mem_univ y)
  have hG := isStronglyMonotoneOperatorOn_socialGradG hg x (Set.mem_univ x) y (Set.mem_univ y)
  rw [show (gameMapF f x + η • socialGradG g x) - (gameMapF f y + η • socialGradG g y) =
      (gameMapF f x - gameMapF f y) + η • (socialGradG g x - socialGradG g y) by
      rw [smul_sub]; abel, inner_add_left, real_inner_smul_left]
  nlinarith

/-- Global Lipschitz bound for `x ↦ gameMapF f x + η • socialGradG g x` with constant
`L_F + η * L_1`. -/
theorem lipschitz_gameMapF_add_smul_socialGradG {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 ≤ η)
    (x x' : ProfileSpace N m) :
    ‖(gameMapF f x + η • socialGradG g x) - (gameMapF f x' + η • socialGradG g x')‖ ≤
      (L_F + η * L_1) * ‖x - x'‖ := by
  rw [show (gameMapF f x + η • socialGradG g x) - (gameMapF f x' + η • socialGradG g x') =
      (gameMapF f x - gameMapF f x') + η • (socialGradG g x - socialGradG g x') by
      rw [smul_sub]; abel]
  calc ‖(gameMapF f x - gameMapF f x') + η • (socialGradG g x - socialGradG g x')‖
      ≤ ‖gameMapF f x - gameMapF f x'‖ + ‖η • (socialGradG g x - socialGradG g x')‖ :=
        norm_add_le _ _
    _ = ‖gameMapF f x - gameMapF f x'‖ + η * ‖socialGradG g x - socialGradG g x'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη]
    _ ≤ L_F * ‖x - x'‖ + η * (L_1 * ‖x - x'‖) :=
        add_le_add (hf.lipschitz_F x x') (mul_le_mul_of_nonneg_left (hg.lipschitz_G x x') hη)
    _ = (L_F + η * L_1) * ‖x - x'‖ := by ring

/-- Two-argument Lipschitz bound for `gameMapXY f x y + η • socialGradXY g x y` with constant
`L_F + η * L_1` in `‖x - x'‖ + ‖y - y'‖`. -/
theorem lipschitz_gameMapXY_add_smul_socialGradXY {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 ≤ η)
    (x y x' y' : ProfileSpace N m) :
    ‖(gameMapXY f x y + η • socialGradXY g x y) -
        (gameMapXY f x' y' + η • socialGradXY g x' y')‖ ≤
      (L_F + η * L_1) * (‖x - x'‖ + ‖y - y'‖) := by
  rw [show (gameMapXY f x y + η • socialGradXY g x y) -
      (gameMapXY f x' y' + η • socialGradXY g x' y') =
      (gameMapXY f x y - gameMapXY f x' y') + η • (socialGradXY g x y - socialGradXY g x' y') by
      rw [smul_sub]; abel]
  calc ‖(gameMapXY f x y - gameMapXY f x' y') + η • (socialGradXY g x y - socialGradXY g x' y')‖
      ≤ ‖gameMapXY f x y - gameMapXY f x' y'‖ +
          ‖η • (socialGradXY g x y - socialGradXY g x' y')‖ := norm_add_le _ _
    _ = ‖gameMapXY f x y - gameMapXY f x' y'‖ +
          η * ‖socialGradXY g x y - socialGradXY g x' y'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη]
    _ ≤ L_F * (‖x - x'‖ + ‖y - y'‖) + η * (L_1 * (‖x - x'‖ + ‖y - y'‖)) :=
        add_le_add (hf.lipschitz_XY x y x' y')
          (mul_le_mul_of_nonneg_left (hg.lipschitz_XY x y x' y') hη)
    _ = (L_F + η * L_1) * (‖x - x'‖ + ‖y - y'‖) := by ring

end VIAndLemma2

/-! ### 6. Tikhonov Trajectory and Optimal Nash Equilibrium -/

section TikhonovAndOptimalNE

/-- Unique existence of the Tikhonov-regularized variational inequality solution for any
$\eta > 0$. -/
theorem existsUnique_tikhonovPt {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    ∃! x : ProfileSpace N m,
      GameTheory.IsVariationalInequalitySol Set.univ
        (fun z ↦ gameMapF f z + η • socialGradG g z) x := by
  have hα : 0 < η * μ_g := mul_pos hη hg.mu_g_pos
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    ⟨0, Set.mem_univ _⟩ isComplete_univ convex_univ hα (le_max_left _ (L_F + η * L_1))
    (isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG hf hg hη.le)
    fun x _ y _ ↦ (lipschitz_gameMapF_add_smul_socialGradG hf hg hη.le x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Unique solution $\mathbf{x}_\eta^*$ of the regularized variational inequality
$VI(\mathbb{R}^{mN}, F + \eta \nabla g)$ when `η > 0` (defaulting to `0` otherwise). -/
@[expose, nolint defsWithUnderscore]
noncomputable def tikhonovPt {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ) (η : ℝ) : ProfileSpace N m := by
  classical
  exact if h : ∃ x : ProfileSpace N m,
      GameTheory.IsVariationalInequalitySol Set.univ
        (fun z ↦ gameMapF f z + η • socialGradG g z) x
    then h.choose else 0

/-- Definitional unfolding of `tikhonovPt`. -/
theorem tikhonovPt_def {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ) (η : ℝ) :
    tikhonovPt f g η = by
      classical
      exact if h : ∃ x : ProfileSpace N m,
          GameTheory.IsVariationalInequalitySol Set.univ
            (fun z ↦ gameMapF f z + η • socialGradG g z) x
        then h.choose else 0 := rfl

theorem tikhonovPt_isVariationalInequalitySol {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    GameTheory.IsVariationalInequalitySol Set.univ
      (fun z ↦ gameMapF f z + η • socialGradG g z) (tikhonovPt f g η) := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_tikhonovPt hf hg hη
  have hex : ∃ x : ProfileSpace N m,
      GameTheory.IsVariationalInequalitySol Set.univ
        (fun z ↦ gameMapF f z + η • socialGradG g z) x := ⟨x, hx⟩
  simp only [tikhonovPt_def, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem eq_tikhonovPt_of_isVariationalInequalitySol {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η)
    {x : ProfileSpace N m}
    (hx : GameTheory.IsVariationalInequalitySol Set.univ
      (fun z ↦ gameMapF f z + η • socialGradG g z) x) :
    x = tikhonovPt f g η := by
  obtain ⟨_, _, huniq⟩ := existsUnique_tikhonovPt hf hg hη
  exact (huniq x hx).trans (huniq _ (tikhonovPt_isVariationalInequalitySol hf hg hη)).symm

/-- First-order optimality equation $F(\mathbf{x}_\eta^*) + \eta \nabla g(\mathbf{x}_\eta^*) = 0$
for the Tikhonov point. -/
theorem tikhonovPt_eq_zero {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    gameMapF f (tikhonovPt f g η) + η • socialGradG g (tikhonovPt f g η) = 0 := by
  rw [← isVariationalInequalitySol_univ_iff_eq_zero
    (G := fun z ↦ gameMapF f z + η • socialGradG g z)]
  exact tikhonovPt_isVariationalInequalitySol hf hg hη

/-- Uniqueness characterization of `tikhonovPt` by the zero equation. -/
theorem eq_tikhonovPt_of_eq_zero {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hf : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η)
    {x : ProfileSpace N m} (hx : gameMapF f x + η • socialGradG g x = 0) :
    x = tikhonovPt f g η :=
  eq_tikhonovPt_of_isVariationalInequalitySol hf hg hη
    (isVariationalInequalitySol_univ_iff_eq_zero.mpr hx)

/-- Closedness of the Nash equilibrium set `nashEqSet f` under `GameRegularity`. -/
theorem isClosed_nashEqSet {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} (hf : GameRegularity f) :
    IsClosed (nashEqSet f) := by
  have heq : nashEqSet f = GameTheory.viSolSet Set.univ (gameMapF f) := by
    ext x; exact isNashEquilibrium_iff_isVariationalInequalitySol hf
  rw [heq]
  exact GameTheory.isClosed_viSolSet isClosed_univ
    (continuous_gameMapF_of_contDiff hf.contDiff).continuousOn

/-- Convexity of the Nash equilibrium set `nashEqSet f` under `GameRegularity` and
`GameMonotonicity` via Minty's variational inequality equivalence. -/
theorem convex_nashEqSet {N m : ℕ}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F : ℝ}
    (hf : GameRegularity f) (hm : GameMonotonicity f L_F) :
    Convex ℝ (nashEqSet f) := by
  have heq : nashEqSet f = ⋂ y : ProfileSpace N m,
      {x : ProfileSpace N m | 0 ≤ inner ℝ (gameMapF f y) (y - x)} := by
    ext x
    rw [mem_nashEqSet_iff, isNashEquilibrium_iff_isVariationalInequalitySol hf,
      GameTheory.isVariationalInequalitySol_iff_minty convex_univ hm.monotone
        hm.continuous_F.continuousOn]
    simp
  rw [heq]
  refine convex_iInter fun y x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_
  have hcomb : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    calc y - (a • x₁ + b • x₂)
        = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (y - x₁) + b • (y - x₂) := by module
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)

/-- Unique existence of the optimal Nash equilibrium minimizing `socialCost g` on `nashEqSet f`. -/
theorem existsUnique_optimalNE {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) :
    ∃! x : ProfileSpace N m, x ∈ nashEqSet f ∧ IsMinOn (socialCost g) (nashEqSet f) x := by
  have hstrong : StrongConvexOn (nashEqSet f) μ_g (socialCost g) :=
    ⟨convex_nashEqSet hreg hm, fun x _ y _ a b ha hb hab ↦
      hg.strongConvex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  exact GameTheory.existsUnique_isMinOn_of_complete_strongConvexOn hm.nashEqSet_nonempty
    (isClosed_nashEqSet hreg).isComplete hg.mu_g_pos hstrong
    (fun z _ ↦ hasGradientAt_socialCost hg.contDiff z) (fun y₁ _ y₂ _ ↦ hg.lipschitz_G y₁ y₂)

/-- The unique optimal Nash equilibrium $\mathbf{x}^*$ minimizing `socialCost g` over
`nashEqSet f`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def optimalNE {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ) : ProfileSpace N m := by
  classical
  exact if h : ∃ x : ProfileSpace N m, x ∈ nashEqSet f ∧ IsMinOn (socialCost g) (nashEqSet f) x
    then h.choose else 0

/-- Definitional unfolding of `optimalNE`. -/
theorem optimalNE_def {N m : ℕ} (f g : Fin N → StrategySpace m → StrategySpace m → ℝ) :
    optimalNE f g = by
      classical
      exact if h : ∃ x : ProfileSpace N m,
          x ∈ nashEqSet f ∧ IsMinOn (socialCost g) (nashEqSet f) x
        then h.choose else 0 := rfl

theorem optimalNE_mem {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) : optimalNE f g ∈ nashEqSet f := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_optimalNE hreg hm hg
  have hex : ∃ x : ProfileSpace N m,
      x ∈ nashEqSet f ∧ IsMinOn (socialCost g) (nashEqSet f) x := ⟨x, hx⟩
  simp only [optimalNE_def, hex, ↓reduceDIte]
  exact hex.choose_spec.1

theorem optimalNE_isMinOn {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) :
    IsMinOn (socialCost g) (nashEqSet f) (optimalNE f g) := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_optimalNE hreg hm hg
  have hex : ∃ x : ProfileSpace N m,
      x ∈ nashEqSet f ∧ IsMinOn (socialCost g) (nashEqSet f) x := ⟨x, hx⟩
  simp only [optimalNE_def, hex, ↓reduceDIte]
  exact hex.choose_spec.2

theorem eq_optimalNE_of_isMinOn {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) {x : ProfileSpace N m}
    (hx_mem : x ∈ nashEqSet f) (hx_min : IsMinOn (socialCost g) (nashEqSet f) x) :
    x = optimalNE f g := by
  obtain ⟨_, _, huniq⟩ := existsUnique_optimalNE hreg hm hg
  exact (huniq x ⟨hx_mem, hx_min⟩).trans
    (huniq _ ⟨optimalNE_mem hreg hm hg, optimalNE_isMinOn hreg hm hg⟩).symm

private lemma inner_socialGradG_optimalNE_sub_tikhonovPt_nonneg {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    0 ≤ inner ℝ (socialGradG g (tikhonovPt f g η)) (optimalNE f g - tikhonovPt f g η) := by
  set xStar := optimalNE f g
  set xEta := tikhonovPt f g η
  have hFStar : gameMapF f xStar = 0 :=
    (isNashEquilibrium_iff_eq_zero hreg).mp (optimalNE_mem hreg hm hg)
  have hFEta : gameMapF f xEta + η • socialGradG g xEta = 0 := tikhonovPt_eq_zero hm hg hη
  have hmono := hm.monotone xStar (Set.mem_univ xStar) xEta (Set.mem_univ xEta)
  have hsub : gameMapF f xStar - gameMapF f xEta = η • socialGradG g xEta := by
    rw [hFStar, zero_sub, eq_neg_of_add_eq_zero_left hFEta, neg_neg]
  rw [hsub, real_inner_smul_left] at hmono
  exact (mul_nonneg_iff_of_pos_left hη).mp hmono

theorem socialCost_tikhonovPt_le_optimalNE {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    socialCost g (tikhonovPt f g η) +
        (μ_g / 2) * ‖optimalNE f g - tikhonovPt f g η‖ ^ 2 ≤
      socialCost g (optimalNE f g) := by
  set xStar := optimalNE f g
  set xEta := tikhonovPt f g η
  have hsc := hg.strongConvex.add_add_le_of_hasFDerivWithinAt (Set.mem_univ xEta)
    (Set.mem_univ xStar) (hasGradientAt_socialCost hg.contDiff xEta).hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at hsc
  linarith [inner_socialGradG_optimalNE_sub_tikhonovPt_nonneg hreg hm hg hη]

theorem norm_tikhonovPt_sub_optimalNE_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 η : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) (hη : 0 < η) :
    ‖tikhonovPt f g η - optimalNE f g‖ ≤ ‖socialGradG g (optimalNE f g)‖ / μ_g := by
  set xStar := optimalNE f g
  set xEta := tikhonovPt f g η
  rcases eq_or_ne xEta xStar with heq | hne
  · rw [heq, sub_self, norm_zero]; exact div_nonneg (norm_nonneg _) hg.mu_g_pos.le
  · have h1 := socialCost_tikhonovPt_le_optimalNE hreg hm hg hη
    have h2 := hg.strongConvex.add_add_le_of_hasFDerivWithinAt (Set.mem_univ xStar)
      (Set.mem_univ xEta)
      (hasGradientAt_socialCost hg.contDiff xStar).hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply] at h2
    rw [norm_sub_rev xStar xEta] at h1
    have hsum : μ_g * ‖xEta - xStar‖ ^ 2 ≤ inner ℝ (socialGradG g xStar) (xStar - xEta) := by
      rw [show xStar - xEta = -(xEta - xStar) by abel, inner_neg_right]; linarith
    have hcs : inner ℝ (socialGradG g xStar) (xStar - xEta) ≤
        ‖socialGradG g xStar‖ * ‖xEta - xStar‖ := by
      rw [norm_sub_rev xEta xStar]; exact real_inner_le_norm _ _
    have hmul : μ_g * ‖xEta - xStar‖ * ‖xEta - xStar‖ ≤
        ‖socialGradG g xStar‖ * ‖xEta - xStar‖ := by
      simpa only [sq, mul_assoc] using hsum.trans hcs
    exact (le_div_iff₀ hg.mu_g_pos).mpr
      (by linarith [le_of_mul_le_mul_right hmul (norm_sub_pos_iff.mpr hne)])

/-- Convergence of the Tikhonov trajectory: for any positive sequence $\eta_k \to 0$,
$\mathbf{x}_{\eta_k}^* \to \mathbf{x}^*$ as $k \to \infty$. -/
theorem tendsto_tikhonovPt {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hη_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k ↦ tikhonovPt f g (η k)) atTop (𝓝 (optimalNE f g)) := by
  let xStar := optimalNE f g
  let R := ‖socialGradG g xStar‖ / μ_g
  have hmem : ∀ᶠ k in atTop, tikhonovPt f g (η k) ∈ Metric.closedBall xStar R :=
    Filter.Eventually.of_forall fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_tikhonovPt_sub_optimalNE_le hreg hm hg (hη k)
  refine (isCompact_closedBall xStar R).tendsto_nhds_of_unique_mapClusterPt hmem
    fun xHat _ hcl ↦ ?_
  let l : Filter ℕ := atTop ⊓ Filter.comap (fun k ↦ tikhonovPt f g (η k)) (𝓝 xHat)
  have hne_map : (Filter.map (fun k ↦ tikhonovPt f g (η k)) l).NeBot := by
    rw [show Filter.map (fun k ↦ tikhonovPt f g (η k)) l =
        Filter.map (fun k ↦ tikhonovPt f g (η k)) atTop ⊓ 𝓝 xHat from
      Filter.push_pull _ atTop (𝓝 xHat), inf_comm]
    exact hcl.neBot
  have : l.NeBot := hne_map.of_map
  have hx_tendsto : Tendsto (fun k ↦ tikhonovPt f g (η k)) l (𝓝 xHat) :=
    tendsto_comap.mono_left inf_le_right
  have hF_eq : gameMapF f xHat = 0 := by
    have hsum_tendsto := (hm.continuous_F.continuousAt.tendsto.comp hx_tendsto).add
      ((hη_lim.mono_left inf_le_left).smul
        (hg.continuous_G.continuousAt.tendsto.comp hx_tendsto))
    have hzero_tendsto :
        Tendsto (fun k ↦ gameMapF f (tikhonovPt f g (η k)) +
          η k • socialGradG g (tikhonovPt f g (η k))) l (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦
        (tikhonovPt_eq_zero hm hg (hη k)).symm)
    simpa only [zero_smul, add_zero] using tendsto_nhds_unique hsum_tendsto hzero_tendsto
  have hg_le : socialCost g xHat ≤ socialCost g xStar := by
    refine le_of_tendsto (hg.continuous.continuousAt.tendsto.comp hx_tendsto)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsc := socialCost_tikhonovPt_le_optimalNE hreg hm hg (hη k)
    have hnn : 0 ≤ (μ_g / 2) * ‖optimalNE f g - tikhonovPt f g (η k)‖ ^ 2 :=
      mul_nonneg (div_nonneg hg.mu_g_pos.le zero_le_two) (sq_nonneg _)
    change socialCost g (tikhonovPt f g (η k)) ≤ socialCost g xStar
    linarith
  refine eq_optimalNE_of_isMinOn hreg hm hg ((isNashEquilibrium_iff_eq_zero hreg).mpr hF_eq) ?_
  intro y hy
  exact hg_le.trans ((isMinOn_iff.mp (optimalNE_isMinOn hreg hm hg)) y hy)

/-- Stepwise Tikhonov trajectory drift bound: for any positive sequence $\eta_k \to 0$, there
exists $C > 0$ such that
$\|\mathbf{x}_{\eta_k}^* - \mathbf{x}_{\eta_{k-1}}^*\| \le
\frac{C}{\mu_g} \left|1 - \frac{\eta_{k-1}}{\eta_k}\right|$ for all $k \ge 1$. -/
theorem norm_tikhonovPt_sub_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hη_lim : Tendsto η atTop (𝓝 0)) :
    ∃ C > 0, ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤
        (C / μ_g) * |1 - η (k - 1) / η k| := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_tikhonovPt hreg hm hg hη hη_lim)).subset_closedBall 0
  let C : ℝ := L_1 * max R 0 + ‖socialGradG g 0‖ + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ L_1 * max R 0 + ‖socialGradG g 0‖ :=
      add_nonneg (mul_nonneg hg.L_1_nonneg (le_max_right R 0)) (norm_nonneg _)
    linarith
  refine ⟨C, hC_pos, fun k _ ↦ ?_⟩
  have hdafermos := GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone
    (mul_pos (hη k) hg.mu_g_pos) (tikhonovPt_isVariationalInequalitySol hm hg (hη k))
    (tikhonovPt_isVariationalInequalitySol hm hg (hη (k - 1)))
    (isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG hm hg (hη k).le)
  have hdiff :
      (gameMapF f (tikhonovPt f g (η (k - 1))) + η k • socialGradG g (tikhonovPt f g (η (k - 1)))) -
        (gameMapF f (tikhonovPt f g (η (k - 1))) +
          η (k - 1) • socialGradG g (tikhonovPt f g (η (k - 1)))) =
      (η k - η (k - 1)) • socialGradG g (tikhonovPt f g (η (k - 1))) := by
    rw [sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs] at hdafermos
  have hnorm_x : ‖tikhonovPt f g (η (k - 1))‖ ≤ max R 0 := by
    have hmem : tikhonovPt f g (η (k - 1)) ∈ Metric.closedBall (0 : ProfileSpace N m) R :=
      hR ⟨k - 1, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hgrad_bd : ‖socialGradG g (tikhonovPt f g (η (k - 1)))‖ ≤ C := by
    have htri : ‖socialGradG g (tikhonovPt f g (η (k - 1)))‖ ≤
        ‖socialGradG g (tikhonovPt f g (η (k - 1))) - socialGradG g 0‖ + ‖socialGradG g 0‖ := by
      calc ‖socialGradG g (tikhonovPt f g (η (k - 1)))‖
          = ‖(socialGradG g (tikhonovPt f g (η (k - 1))) - socialGradG g 0) +
              socialGradG g 0‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have hlip := hg.lipschitz_G (tikhonovPt f g (η (k - 1))) 0
    rw [sub_zero] at hlip
    have hmul : L_1 * ‖tikhonovPt f g (η (k - 1))‖ ≤ L_1 * max R 0 :=
      mul_le_mul_of_nonneg_left hnorm_x hg.L_1_nonneg
    dsimp only [C]
    linarith
  have habs : |η k - η (k - 1)| / (η k * μ_g) = |1 - η (k - 1) / η k| / μ_g := by
    have hηk : η k ≠ 0 := (hη k).ne'
    have h1 : 1 - η (k - 1) / η k = (η k - η (k - 1)) / η k := by field_simp [hηk]
    rw [h1, abs_div, abs_of_pos (hη k)]
    field_simp [hηk, hg.mu_g_pos.ne']
  calc ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖
      ≤ (|η k - η (k - 1)| * ‖socialGradG g (tikhonovPt f g (η (k - 1)))‖) / (η k * μ_g) :=
        hdafermos
    _ = ‖socialGradG g (tikhonovPt f g (η (k - 1)))‖ * (|η k - η (k - 1)| / (η k * μ_g)) := by
        ring
    _ = (‖socialGradG g (tikhonovPt f g (η (k - 1)))‖ / μ_g) * |1 - η (k - 1) / η k| := by
        rw [habs]; ring
    _ ≤ (C / μ_g) * |1 - η (k - 1) / η k| :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hgrad_bd hg.mu_g_pos.le) (abs_nonneg _)

end TikhonovAndOptimalNE

end Papers.arxiv_2205_06979
