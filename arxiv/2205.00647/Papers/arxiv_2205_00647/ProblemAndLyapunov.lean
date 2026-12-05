module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.FastMix
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Optimization.NonsmoothOptimization.StrongQuasiconvex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Lyapunov Function, and Graph Distances

Foundational definitions and deterministic identities for the distributed convex optimization
problem and Lyapunov analysis in Verma–Vasconcelos–Mitra–Touri (`arXiv:2205.00647`):

1. **Distributed convex optimization problem (`sec:problem`)**: aggregate objective
   `totalObj f w = ∑ i, f i w`, optimal set `optSet f`, subgradients via
   `Optimization.hilbertSubdiff`, uniform subgradient bounds `BoundedSubgradients`, and
   diminishing step-size schedules `DiminishingStepSize` (bridging to
   `ProbabilityTheory.IsRobbinsMonroStepSize`).
2. **Quadratic consensus Lyapunov function (`eq:Lyapunov`)**: empirical average `meanState`,
   consensus projection `centerState`, and Lyapunov variance `lyapunovV X = ∑ i, ‖X i - x̄‖ ^ 2`,
   together with Frobenius norm equivalence, triangle inequality on `√(lyapunovV)`, and
   non-expansiveness under `Optimization.gossipAction` by `doublyStochastic` matrices.
3. **Graph distances (`def:distances`, `prop:rel_d`)**: global max-distance `globalMaxDist X`,
   adjacent max-distance `graphMaxDist G X`, and the diameter comparison
   `globalMaxDist X / G.diam ≤ graphMaxDist G X ≤ globalMaxDist X`.
4. **Gossip matrices & Lyapunov decrease (`eq:matrix_form_1`, `lemma:DecreaseLyapunov`)**:
   elementary gossip matrices `gossipMatrix i j`, their double stochasticity, symmetry, and
   idempotence, the exact Lyapunov drop identity
   `lyapunovV (gossipAction A X) = lyapunovV X - ∑ i < j, (Aᵀ * A) i j * ‖X i - X j‖ ^ 2`,
   and Frobenius norm non-expansiveness.
5. **Contracting averaging matrices & subgradient dynamics (`asmpn:doublystochastic`,
   `eq:update_mat_1`)**: `IsContractingWith`, `IsContracting`, and `IsSubgradDynamics`.

## Main declarations

* `totalObj`, `optSet`, `BoundedSubgradients`, `totalSubgradBound`, `DiminishingStepSize`:
  problem formulation and standing assumptions.
* `meanState`, `centerState`, `lyapunovV`, `lyapunovV_eq_norm_sub_centerState_sq`,
  `sqrt_lyapunovV_add_le`: empirical mean and consensus Lyapunov function.
* `globalMaxDist`, `graphMaxDist`, `graphMaxDist_le_globalMaxDist`,
  `globalMaxDist_le_diam_mul_graphMaxDist`, `globalMaxDist_div_diam_le_graphMaxDist`:
  edge vs. global max-distance estimates.
* `stdBasis`, `gossipMatrix`, `gossipMatrix_mem_doublyStochastic`, `gossipMatrix_isSymm`,
  `gossipMatrix_mul_self`, `lyapunovV_gossipAction_eq`,
  `norm_gossipAction_le_of_doublyStochastic`: gossip matrices and Lyapunov/norm bounds.
* `IsContractingWith`, `IsContracting`, `IsSubgradDynamics`: contracting matrices and
  state-dependent subgradient update dynamics.

## Source correspondence

*  (`arxiv-version.tex:198-206`): `totalObj`, `optSet`.
*  (`arxiv-version.tex:210-216`): `Optimization.hilbertSubdiff`.
*  (`arxiv-version.tex:220-225`): `(optSet f).Nonempty`.
*  (`arxiv-version.tex:227-230`): `BoundedSubgradients`.
*  (`arxiv-version.tex:254-256`): `IsSubgradDynamics`.
*  (`arxiv-version.tex:282-287`): `DiminishingStepSize`.
*  (`arxiv-version.tex:319`): `gossipMatrix`.
*  (`arxiv-version.tex:408-411`): `meanState`, `lyapunovV`.
*  (`arxiv-version.tex:440-446`): `IsContracting`,
  `IsContractingWith`.
*  (`arxiv-version.tex:749-760`): `globalMaxDist`, `graphMaxDist`.
*  (`arxiv-version.tex:764-769`): `graphMaxDist_le_globalMaxDist`,
  `globalMaxDist_div_diam_le_graphMaxDist`.
*  (`arxiv-version.tex:790-795`): `lyapunovV_gossipAction_eq`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix Optimization PaperLib.Optimization Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2205_00647

/-! ### 1. Distributed Convex Optimization Problem and Assumptions -/

section ProblemSetup

variable {n : ℕ} {E : Type*}

/-- Aggregate objective function `F(w) = ∑ i, f i w` for the distributed optimization problem. -/
def totalObj (f : Fin n → E → ℝ) (w : E) : ℝ :=
  ∑ i : Fin n, f i w

/-- Definitional expansion of `totalObj`. -/
theorem totalObj_def (f : Fin n → E → ℝ) :
    totalObj f = fun w ↦ ∑ i : Fin n, f i w := by rfl

/-- Evaluation formula for `totalObj`. -/
@[simp, grind =]
theorem totalObj_apply (f : Fin n → E → ℝ) (w : E) :
    totalObj f w = ∑ i : Fin n, f i w := by rfl

/-- The sum of convex local objective functions is convex on `Set.univ`. -/
theorem convexOn_totalObj [AddCommMonoid E] [Module ℝ E] {f : Fin n → E → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (totalObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalObj_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2 (mem_univ _) (mem_univ _) ha hb hab

/-- The set of global minimizers `𝒲* = argmin_{w} F(w)`. -/
def optSet (f : Fin n → E → ℝ) : Set E :=
  {w : E | IsMinOn (totalObj f) Set.univ w}

/-- Definitional expansion of `optSet`. -/
theorem optSet_def (f : Fin n → E → ℝ) :
    optSet f = {w : E | IsMinOn (totalObj f) Set.univ w} := by rfl

/-- Characterization of membership in `optSet f`. -/
@[simp, grind =]
theorem mem_optSet_iff {f : Fin n → E → ℝ} {w : E} :
    w ∈ optSet f ↔ ∀ v : E, totalObj f w ≤ totalObj f v := by
  simp [optSet_def, isMinOn_univ_iff]

/-- Uniform subgradient norm bound: for each `i`, every `g ∈ ∂f_i(w)` satisfies `‖g‖ ≤ L i`. -/
def BoundedSubgradients [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Fin n → E → ℝ) (L : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ w : E, ∀ g ∈ hilbertSubdiff (f i) w, ‖g‖ ≤ L i

/-- Definitional expansion of `BoundedSubgradients`. -/
theorem boundedSubgradients_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Fin n → E → ℝ) (L : Fin n → ℝ) :
    BoundedSubgradients f L =
      (∀ i : Fin n, ∀ w : E, ∀ g ∈ hilbertSubdiff (f i) w, ‖g‖ ≤ L i) := by rfl

/-- Characterization of `BoundedSubgradients`. -/
@[simp, grind =]
theorem boundedSubgradients_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Fin n → E → ℝ} {L : Fin n → ℝ} :
    BoundedSubgradients f L ↔
      ∀ i : Fin n, ∀ w : E, ∀ g ∈ hilbertSubdiff (f i) w, ‖g‖ ≤ L i := by rfl

/-- For finite convex local objectives on a finite-dimensional inner product space, every local
subgradient bound `L i` is nonnegative. -/
theorem BoundedSubgradients.nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L) (i : Fin n) :
    0 ≤ L i := by
  obtain ⟨g, hg⟩ := ConvexOn.nonempty_hilbertSubdiff (hf i) (0 : E)
  exact (norm_nonneg g).trans (hL i 0 g hg)

/-- Aggregate subgradient bound `L = ∑ i, L i`. -/
def totalSubgradBound (L : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, L i

/-- Definitional expansion of `totalSubgradBound`. -/
theorem totalSubgradBound_def (L : Fin n → ℝ) :
    totalSubgradBound L = ∑ i : Fin n, L i := by rfl

/-- When `0 ≤ L i` for all `i`, each `L i` is at most `totalSubgradBound L`. -/
theorem le_totalSubgradBound {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) (i : Fin n) :
    L i ≤ totalSubgradBound L := by
  rw [totalSubgradBound_def]
  exact Finset.single_le_sum (fun j _ ↦ hL j) (Finset.mem_univ i)

/-- When `0 ≤ L i` for all `i`, `∑ i, L i ^ 2 ≤ totalSubgradBound L ^ 2`. -/
theorem sum_sq_le_totalSubgradBound_sq {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    ∑ i : Fin n, L i ^ 2 ≤ totalSubgradBound L ^ 2 := by
  rw [totalSubgradBound_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc L i ^ 2 = L i * L i := sq (L i)
    _ ≤ L i * ∑ j : Fin n, L j := by
        refine mul_le_mul_of_nonneg_left ?_ (hL i)
        exact Finset.single_le_sum (fun j _ ↦ hL j) (Finset.mem_univ i)

/-- Diminishing step-size assumption: `α t > 0`, `α` is non-increasing, `∑ α = ∞`, and
`∑ α^2 < ∞`. -/
def DiminishingStepSize (α : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, 0 < α t) ∧ Antitone α ∧ ¬ Summable α ∧ Summable (fun t : ℕ ↦ α t ^ 2)

/-- Definitional expansion of `DiminishingStepSize`. -/
theorem diminishingStepSize_def (α : ℕ → ℝ) :
    DiminishingStepSize α =
      ((∀ t : ℕ, 0 < α t) ∧ Antitone α ∧ ¬ Summable α ∧ Summable (fun t : ℕ ↦ α t ^ 2)) := by
  rfl

/-- Characterization of `DiminishingStepSize`. -/
@[simp, grind =]
theorem diminishingStepSize_iff {α : ℕ → ℝ} :
    DiminishingStepSize α ↔
      (∀ t : ℕ, 0 < α t) ∧ Antitone α ∧ ¬ Summable α ∧ Summable (fun t : ℕ ↦ α t ^ 2) := by
  rfl

/-- A diminishing step-size sequence satisfies `ProbabilityTheory.IsRobbinsMonroStepSize`. -/
theorem DiminishingStepSize.isRobbinsMonroStepSize {α : ℕ → ℝ} (hα : DiminishingStepSize α) :
    ProbabilityTheory.IsRobbinsMonroStepSize α :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr ⟨fun t ↦ (hα.1 t).le, hα.2.2.1, hα.2.2.2⟩

/-- Shifted diminishing step-size sequences `t ↦ α (t + k)` remain `DiminishingStepSize`. -/
theorem DiminishingStepSize.shift {α : ℕ → ℝ} (hα : DiminishingStepSize α) (k : ℕ) :
    DiminishingStepSize (fun t ↦ α (t + k)) := by
  refine ⟨fun t ↦ hα.1 (t + k), fun a b hab ↦ hα.2.1 (Nat.add_le_add_right hab k), ?_, ?_⟩
  · exact (hα.isRobbinsMonroStepSize.shift k).not_summable
  · exact (hα.isRobbinsMonroStepSize.shift k).summable_sq

end ProblemSetup

/-! ### 2. Empirical Mean and Quadratic Consensus Lyapunov Function -/

section LyapunovFunction

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Empirical mean of agent estimates `x̄ = (1 / n) ∑ i, x_i`. -/
noncomputable def meanState (X : PiLp 2 (fun _ : Fin n ↦ E)) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, X i

/-- Definitional expansion of `meanState`. -/
theorem meanState_def (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    meanState X = (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by rfl

/-- Consensus projection placing `meanState X` at every agent index. -/
noncomputable def centerState (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    PiLp 2 (fun _ : Fin n ↦ E) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ meanState X)

/-- Definitional expansion of `centerState`. -/
theorem centerState_def (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    centerState X = WithLp.toLp 2 (fun _ : Fin n ↦ meanState X) := by rfl

/-- Coordinate evaluation of `centerState`. -/
@[simp, grind =]
theorem centerState_apply (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) :
    centerState X i = meanState X := by rfl

theorem meanState_add (X Y : PiLp 2 (fun _ : Fin n ↦ E)) :
    meanState (X + Y) = meanState X + meanState Y := by
  simp only [meanState_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

theorem meanState_sub (X Y : PiLp 2 (fun _ : Fin n ↦ E)) :
    meanState (X - Y) = meanState X - meanState Y := by
  simp only [meanState_def, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

theorem meanState_smul (c : ℝ) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    meanState (c • X) = c • meanState X := by
  simp only [meanState_def, PiLp.smul_apply, ← Finset.smul_sum, smul_comm c]

theorem meanState_const (x : E) [NeZero n] :
    meanState (WithLp.toLp 2 (fun _ : Fin n ↦ x)) = x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [meanState_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ n x, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Doubly stochastic matrices preserve the total sum of agent estimates. -/
theorem sum_gossipAction_of_doublyStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ∑ i : Fin n, gossipAction A X i = ∑ j : Fin n, X j := by
  simp only [gossipAction_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hA j, one_smul]

/-- Doubly stochastic matrices preserve the empirical mean `meanState`. -/
theorem meanState_gossipAction_of_doublyStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    meanState (gossipAction A X) = meanState X := by
  rw [meanState_def, sum_gossipAction_of_doublyStochastic hA, meanState_def]

/-- Doubly stochastic matrices commute with consensus centering `centerState`. -/
theorem centerState_gossipAction_of_doublyStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    centerState (gossipAction A X) = gossipAction A (centerState X) := by
  ext i
  simp only [centerState_apply, meanState_gossipAction_of_doublyStochastic hA, gossipAction_apply]
  rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hA i, one_smul]

/-- Quadratic consensus Lyapunov function `V(X) = ∑ i, ‖X_i - x̄‖ ^ 2`. -/
noncomputable def lyapunovV (X : PiLp 2 (fun _ : Fin n ↦ E)) : ℝ :=
  ∑ i : Fin n, ‖X i - meanState X‖ ^ 2

/-- Definitional expansion of `lyapunovV`. -/
theorem lyapunovV_def (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV X = ∑ i : Fin n, ‖X i - meanState X‖ ^ 2 := by rfl

/-- `lyapunovV X` equals the squared Frobenius norm `‖X - centerState X‖ ^ 2`. -/
theorem lyapunovV_eq_norm_sub_centerState_sq (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV X = ‖X - centerState X‖ ^ 2 := by
  rw [lyapunovV_def, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, centerState_apply]

/-- Nonnegativity of `lyapunovV`. -/
theorem lyapunovV_nonneg (X : PiLp 2 (fun _ : Fin n ↦ E)) : 0 ≤ lyapunovV X := by
  rw [lyapunovV_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Consensus characterization: `lyapunovV X = 0` iff all agent estimates equal `meanState X`. -/
theorem lyapunovV_eq_zero_iff (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV X = 0 ↔ ∀ i : Fin n, X i = meanState X := by
  rw [lyapunovV_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Orthogonality of deviations from `meanState`: `V(X) ≤ ‖X‖ ^ 2`. -/
theorem lyapunovV_le_norm_sq (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV X ≤ ‖X‖ ^ 2 := by
  rw [lyapunovV_def, PiLp.norm_sq_eq_of_L2]
  have hid : ∑ i : Fin n, ‖X i - meanState X‖ ^ 2 + (n : ℝ) * ‖meanState X‖ ^ 2 =
      ∑ i : Fin n, ‖X i‖ ^ 2 := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hsum : ∑ i : Fin n, (X i - meanState X) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ n, meanState_def, smul_smul, mul_inv_cancel₀ hn0, one_smul,
          sub_self]
      have hexp : ∀ i : Fin n,
          ‖X i‖ ^ 2 = ‖X i - meanState X‖ ^ 2 + 2 * ⟪X i - meanState X, meanState X⟫_ℝ +
            ‖meanState X‖ ^ 2 := fun i ↦ by
        have hxi : X i = (X i - meanState X) + meanState X := (sub_add_cancel _ _).symm
        conv_lhs => rw [hxi, norm_add_sq_real]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnonneg : 0 ≤ (n : ℝ) * ‖meanState X‖ ^ 2 := by positivity
  linarith

/-- Triangle inequality for `√(lyapunovV)`: `√(V(X + Y)) ≤ √(V(X)) + √(V(Y))`. -/
theorem sqrt_lyapunovV_add_le (X Y : PiLp 2 (fun _ : Fin n ↦ E)) :
    Real.sqrt (lyapunovV (X + Y)) ≤ Real.sqrt (lyapunovV X) + Real.sqrt (lyapunovV Y) := by
  rw [lyapunovV_eq_norm_sub_centerState_sq, lyapunovV_eq_norm_sub_centerState_sq,
    lyapunovV_eq_norm_sub_centerState_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsplit : (X + Y) - centerState (X + Y) = (X - centerState X) + (Y - centerState Y) := by
    ext i
    simp [meanState_add]
    abel
  rw [hsplit]
  exact norm_add_le _ _

/-- Bound on individual agent deviation from the mean by `√(lyapunovV X)`. -/
theorem norm_sub_meanState_le_sqrt_lyapunovV (X : PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) :
    ‖X i - meanState X‖ ≤ Real.sqrt (lyapunovV X) := by
  rw [← Real.sqrt_sq (norm_nonneg (X i - meanState X)), lyapunovV_def]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖X j - meanState X‖) (Finset.mem_univ i)

/-- Bound on the sum of agent deviations from the mean via Cauchy–Schwarz:
`∑ i, ‖X i - meanState X‖ ≤ √n * √(lyapunovV X)`. -/
theorem sum_norm_sub_meanState_le_sqrt_mul_sqrt_lyapunovV (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ∑ i : Fin n, ‖X i - meanState X‖ ≤ Real.sqrt n * Real.sqrt (lyapunovV X) := by
  have hsq : (∑ i : Fin n, ‖X i - meanState X‖) ^ 2 ≤ (n : ℝ) * lyapunovV X := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ ‖X i - meanState X‖)
    simpa [Finset.card_univ, Fintype.card_fin, lyapunovV_def] using hcs
  calc ∑ i : Fin n, ‖X i - meanState X‖
      ≤ Real.sqrt ((∑ i : Fin n, ‖X i - meanState X‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm.le
    _ ≤ Real.sqrt ((n : ℝ) * lyapunovV X) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt n * Real.sqrt (lyapunovV X) := Real.sqrt_mul (Nat.cast_nonneg n) _

end LyapunovFunction

/-! ### 3. Global and Adjacent Max-Distances (`def:distances`, `prop:rel_d`) -/

section GraphDistances

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Maximum Euclidean disagreement between any pair of nodes: `d(X) = max_{i,j} ‖x_i - x_j‖`. -/
noncomputable def globalMaxDist (X : PiLp 2 (fun _ : Fin n ↦ E)) : ℝ :=
  ⨆ p : Fin n × Fin n, ‖X p.1 - X p.2‖

/-- Definitional expansion of `globalMaxDist`. -/
theorem globalMaxDist_def (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    globalMaxDist X = ⨆ p : Fin n × Fin n, ‖X p.1 - X p.2‖ := by rfl

theorem globalMaxDist_nonneg (X : PiLp 2 (fun _ : Fin n ↦ E)) : 0 ≤ globalMaxDist X := by
  rw [globalMaxDist_def]
  by_cases hn : n = 0
  · subst hn; simp
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) (i₀, i₀) (norm_nonneg _)

theorem norm_sub_le_globalMaxDist (X : PiLp 2 (fun _ : Fin n ↦ E)) (i j : Fin n) :
    ‖X i - X j‖ ≤ globalMaxDist X := by
  rw [globalMaxDist_def]
  exact le_ciSup (Finite.bddAbove_range (fun p : Fin n × Fin n ↦ ‖X p.1 - X p.2‖)) (i, j)

theorem exists_eq_globalMaxDist [NeZero n] (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ∃ i j : Fin n, ‖X i - X j‖ = globalMaxDist X := by
  rw [globalMaxDist_def]
  obtain ⟨⟨i, j⟩, hij⟩ := exists_eq_ciSup_of_finite (f := fun p : Fin n × Fin n ↦ ‖X p.1 - X p.2‖)
  exact ⟨i, j, hij⟩

/-- Maximum Euclidean disagreement across graph edges: `d_G(X) = max_{{i,j} ∈ E} ‖x_i - x_j‖`. -/
noncomputable def graphMaxDist (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) : ℝ :=
  ⨆ e : {p : Fin n × Fin n // G.Adj p.1 p.2}, ‖X e.1.1 - X e.1.2‖

/-- Definitional expansion of `graphMaxDist`. -/
theorem graphMaxDist_def (G : SimpleGraph (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    graphMaxDist G X = ⨆ e : {p : Fin n × Fin n // G.Adj p.1 p.2}, ‖X e.1.1 - X e.1.2‖ := by
  rfl

theorem norm_sub_le_graphMaxDist {G : SimpleGraph (Fin n)} (X : PiLp 2 (fun _ : Fin n ↦ E))
    {i j : Fin n} (hadj : G.Adj i j) :
    ‖X i - X j‖ ≤ graphMaxDist G X := by
  rw [graphMaxDist_def]
  exact le_ciSup
    (Finite.bddAbove_range (fun e : {p : Fin n × Fin n // G.Adj p.1 p.2} ↦ ‖X e.1.1 - X e.1.2‖))
    ⟨(i, j), hadj⟩

theorem graphMaxDist_nonneg {G : SimpleGraph (Fin n)} (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    0 ≤ graphMaxDist G X := by
  by_cases h : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2}
  · obtain ⟨e⟩ := h
    exact (norm_nonneg _).trans (norm_sub_le_graphMaxDist X e.2)
  · have hemp : IsEmpty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨fun p ↦ h ⟨p⟩⟩
    rw [graphMaxDist_def,
      @Real.iSup_of_isEmpty _ hemp (fun e ↦ ‖X e.1.1 - X e.1.2‖)]

/-- Upper bound in : `d_G(X) ≤ d(X)`. -/
theorem graphMaxDist_le_globalMaxDist (G : SimpleGraph (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    graphMaxDist G X ≤ globalMaxDist X := by
  by_cases h : Nonempty {p : Fin n × Fin n // G.Adj p.1 p.2}
  · rw [graphMaxDist_def]
    exact ciSup_le fun e ↦ norm_sub_le_globalMaxDist X e.1.1 e.1.2
  · have hemp : IsEmpty {p : Fin n × Fin n // G.Adj p.1 p.2} := ⟨fun p ↦ h ⟨p⟩⟩
    rw [graphMaxDist_def,
      @Real.iSup_of_isEmpty _ hemp (fun e ↦ ‖X e.1.1 - X e.1.2‖)]
    exact globalMaxDist_nonneg X

private lemma norm_sub_le_walk_length_mul_graphMaxDist {G : SimpleGraph (Fin n)}
    (X : PiLp 2 (fun _ : Fin n ↦ E)) {u v : Fin n} (p : G.Walk u v) :
    ‖X u - X v‖ ≤ (p.length : ℝ) * graphMaxDist G X := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hadj_le : ‖X a - X b‖ ≤ graphMaxDist G X := norm_sub_le_graphMaxDist X hadj
    have htri : ‖X a - X c‖ ≤ ‖X a - X b‖ + ‖X b - X c‖ := by
      rw [show X a - X c = (X a - X b) + (X b - X c) by abel]
      exact norm_add_le _ _
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- For any connected graph on `Fin n` with `1 < n`, its diameter satisfies `1 ≤ G.diam`. -/
theorem one_le_diam_of_connected {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n) :
    1 ≤ G.diam := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact Nat.pos_of_ne_zero (@SimpleGraph.connected_iff_diam_ne_zero _ G _ hnt |>.mp hconn)

/-- Diameter bound for connected graphs on `Fin n`: `G.diam ≤ n - 1`. -/
theorem diam_le_sub_one_of_connected {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    [NeZero n] : G.diam ≤ n - 1 := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam (α := Fin n)
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hlt : p.length < n := by simpa using hp_path.length_lt
  have hle : G.diam ≤ p.length := by rw [← huv, hp_len]
  omega

/-- Diameter comparison in : `d(X) ≤ diam(G) * d_G(X)`. -/
theorem globalMaxDist_le_diam_mul_graphMaxDist {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    [NeZero n] (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    globalMaxDist X ≤ (G.diam : ℝ) * graphMaxDist G X := by
  obtain ⟨i, j, hij⟩ := exists_eq_globalMaxDist X
  obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist i j
  have hdist_le : G.dist i j ≤ G.diam :=
    G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)
  have hwalk := norm_sub_le_walk_length_mul_graphMaxDist X p
  rw [hij, hp_len] at hwalk
  have hcast : (G.dist i j : ℝ) ≤ (G.diam : ℝ) := Nat.cast_le.mpr hdist_le
  exact hwalk.trans (mul_le_mul_of_nonneg_right hcast (graphMaxDist_nonneg X))

/-- Lower bound in : `d(X) / diam(G) ≤ d_G(X)` for connected graphs with
`1 < n`. -/
theorem globalMaxDist_div_diam_le_graphMaxDist {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    globalMaxDist X / (G.diam : ℝ) ≤ graphMaxDist G X := by
  have hne : NeZero n := ⟨by omega⟩
  have hdiam_pos : (0 : ℝ) < (G.diam : ℝ) :=
    Nat.cast_pos.mpr (one_le_diam_of_connected hconn hn)
  exact (div_le_iff₀ hdiam_pos).mpr
    ((@globalMaxDist_le_diam_mul_graphMaxDist _ _ _ G hconn hne X).trans_eq (mul_comm _ _))

end GraphDistances

/-! ### 4. Gossip Matrices and Lyapunov Decrease (`lemma:DecreaseLyapunov`) -/

section GossipMatricesAndLyapunov

variable {n : ℕ}

/-- Standard basis vector `b_i` of `ℝ^n`. -/
def stdBasis (i : Fin n) : Fin n → ℝ :=
  fun k ↦ if k = i then 1 else 0

/-- Definitional expansion of `stdBasis`. -/
theorem stdBasis_def (i : Fin n) : stdBasis i = fun k ↦ if k = i then 1 else 0 := by rfl

/-- Coordinate evaluation of `stdBasis`. -/
@[simp, grind =]
theorem stdBasis_apply (i k : Fin n) : stdBasis i k = if k = i then 1 else 0 := by rfl

/-- Elementary pairwise gossip averaging matrix `B({i,j}) = I - (1/2) (b_i - b_j)(b_i - b_j)^T`. -/
noncomputable def gossipMatrix (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / 2 : ℝ) • Matrix.of fun a b ↦
    (stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b)

/-- Definitional expansion of `gossipMatrix`. -/
theorem gossipMatrix_def (i j : Fin n) :
    gossipMatrix i j =
      1 - (1 / 2 : ℝ) •
        Matrix.of fun a b ↦ (stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b) := by
  rfl

/-- Entry formula for `gossipMatrix i j`. -/
theorem gossipMatrix_apply (i j a b : Fin n) :
    gossipMatrix i j a b =
      (if a = b then 1 else 0) -
        (1 / 2 : ℝ) * ((stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b)) := by
  rw [gossipMatrix_def]
  simp [Matrix.one_apply]

theorem gossipMatrix_symm_idx (i j : Fin n) : gossipMatrix i j = gossipMatrix j i := by
  ext a b
  simp only [gossipMatrix_apply]
  ring

theorem gossipMatrix_self (i : Fin n) : gossipMatrix i i = 1 := by
  ext a b
  simp [gossipMatrix_apply, Matrix.one_apply]

theorem gossipMatrix_isSymm (i j : Fin n) : (gossipMatrix i j).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, gossipMatrix_apply]
  by_cases hab : a = b
  · subst hab; ring
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    ring

theorem gossipMatrix_apply_of_ne {i j : Fin n} (hij : i ≠ j) :
    gossipMatrix i j i j = 1 / 2 := by
  simp [gossipMatrix_apply, hij, hij.symm]

theorem gossipMatrix_apply_diag_of_ne {i j : Fin n} (hij : i ≠ j) :
    gossipMatrix i j i i = 1 / 2 := by
  simp [gossipMatrix_apply, hij]
  norm_num

theorem gossipMatrix_apply_of_not_mem {i j a b : Fin n} (ha : a ≠ i ∧ a ≠ j) :
    gossipMatrix i j a b = if a = b then 1 else 0 := by
  simp [gossipMatrix_apply, ha.1, ha.2]

private lemma stdBasis_nonneg (i k : Fin n) : 0 ≤ stdBasis i k := by
  by_cases h : k = i <;> simp [h]

private lemma stdBasis_le_one (i k : Fin n) : stdBasis i k ≤ 1 := by
  by_cases h : k = i <;> simp [h]

private lemma stdBasis_mul_eq_zero {i a b : Fin n} (hab : a ≠ b) :
    stdBasis i a * stdBasis i b = 0 := by
  by_cases hai : a = i
  · have hbi : b ≠ i := fun h ↦ hab (hai.trans h.symm)
    simp [hai, hbi]
  · simp [hai]

/-- Every elementary gossip matrix `gossipMatrix i j` is doubly stochastic. -/
theorem gossipMatrix_mem_doublyStochastic (i j : Fin n) :
    gossipMatrix i j ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [gossipMatrix_apply]
    by_cases hab : a = b
    · subst hab
      have hbd : |stdBasis i a - stdBasis j a| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [stdBasis_nonneg i a, stdBasis_le_one i a,
          stdBasis_nonneg j a, stdBasis_le_one j a]
      have hsq : (stdBasis i a - stdBasis j a) * (stdBasis i a - stdBasis j a) ≤ 1 := by
        rw [← sq]
        nlinarith [abs_le.mp hbd]
      simp only [↓reduceIte]
      linarith
    · simp only [hab, ↓reduceIte, zero_sub]
      have h1 : stdBasis i a * stdBasis i b = 0 := stdBasis_mul_eq_zero hab
      have h2 : stdBasis j a * stdBasis j b = 0 := stdBasis_mul_eq_zero hab
      have hprod : (stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b) =
          -(stdBasis i a * stdBasis j b + stdBasis j a * stdBasis i b) := by
        linarith [show (stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b) =
          stdBasis i a * stdBasis i b - stdBasis i a * stdBasis j b -
            stdBasis j a * stdBasis i b + stdBasis j a * stdBasis j b by ring]
      rw [hprod]
      have hnn : 0 ≤ stdBasis i a * stdBasis j b + stdBasis j a * stdBasis i b :=
        add_nonneg (mul_nonneg (stdBasis_nonneg i a) (stdBasis_nonneg j b))
          (mul_nonneg (stdBasis_nonneg j a) (stdBasis_nonneg i b))
      linarith
  · have hsum : ∑ b : Fin n, (stdBasis i b - stdBasis j b) = 0 := by
      simp [Finset.sum_sub_distrib, stdBasis_apply]
    simp_rw [gossipMatrix_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp
  · have hsum : ∑ a : Fin n, (stdBasis i a - stdBasis j a) = 0 := by
      simp [Finset.sum_sub_distrib, stdBasis_apply]
    simp_rw [gossipMatrix_apply, Finset.sum_sub_distrib]
    have hcomm : ∑ a : Fin n,
        (1 / 2 : ℝ) * ((stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b)) =
        (1 / 2 : ℝ) * (stdBasis i b - stdBasis j b) *
          ∑ a : Fin n, (stdBasis i a - stdBasis j a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hcomm, hsum, mul_zero, sub_zero]
    simp

/-- Every elementary gossip matrix is idempotent: `(gossipMatrix i j) * (gossipMatrix i j) =
gossipMatrix i j`. -/
theorem gossipMatrix_mul_self (i j : Fin n) :
    gossipMatrix i j * gossipMatrix i j = gossipMatrix i j := by
  by_cases hij : i = j
  · subst hij; simp [gossipMatrix_self]
  · ext a b
    rw [Matrix.mul_apply]
    have hdot : ∑ k : Fin n, (stdBasis i k - stdBasis j k) * (stdBasis i k - stdBasis j k) = 2 := by
      have h1 : ∀ k : Fin n,
          (stdBasis i k - stdBasis j k) * (stdBasis i k - stdBasis j k) =
            (if k = i then 1 else 0) + (if k = j then 1 else 0) := fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [hki, hkj]
      rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', Finset.mem_univ]
      norm_num
    simp_rw [gossipMatrix_apply]
    have hexpand : ∀ k : Fin n,
        ((if a = k then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * ((stdBasis i a - stdBasis j a) * (stdBasis i k - stdBasis j k))) *
        ((if k = b then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * ((stdBasis i k - stdBasis j k) * (stdBasis i b - stdBasis j b))) =
        (if a = k then (1 : ℝ) else 0) * (if k = b then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * ((if a = k then 1 else 0) *
            ((stdBasis i k - stdBasis j k) * (stdBasis i b - stdBasis j b))) -
          (1 / 2 : ℝ) * ((if k = b then 1 else 0) *
            ((stdBasis i a - stdBasis j a) * (stdBasis i k - stdBasis j k))) +
          (1 / 4 : ℝ) * ((stdBasis i a - stdBasis j a) * (stdBasis i b - stdBasis j b)) *
            ((stdBasis i k - stdBasis j k) * (stdBasis i k - stdBasis j k)) := fun k ↦ by
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdot]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring

/-- For any doubly stochastic matrix `A`, `Aᵀ * A` is symmetric and doubly stochastic. -/
theorem transpose_mul_self_mem_doublyStochastic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    Aᵀ * A ∈ doublyStochastic ℝ (Fin n) :=
  (doublyStochastic ℝ (Fin n)).mul_mem (transpose_mem_doublyStochastic_iff.mpr hA) hA

/-- For any doubly stochastic matrix `A` and indices `i ≠ j`, `(Aᵀ * A) i j ≤ 1 / 2`. -/
theorem transpose_mul_self_apply_le_half {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (Aᵀ * A) i j ≤ 1 / 2 := by
  rw [Matrix.mul_apply]
  have hprod : ∀ l : Fin n, Aᵀ i l * A l j ≤ (A l i + A l j) / 4 := fun l ↦ by
    have hi0 : 0 ≤ A l i := nonneg_of_mem_doublyStochastic hA
    have hj0 : 0 ≤ A l j := nonneg_of_mem_doublyStochastic hA
    have hsum_le : A l i + A l j ≤ 1 := by
      have hsub : A l i + A l j = ∑ k ∈ ({i, j} : Finset (Fin n)), A l k := by
        rw [Finset.sum_pair hij]
      rw [hsub, ← sum_row_of_mem_doublyStochastic hA l]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hA
    have hquad : 4 * (A l i * A l j) ≤ (A l i + A l j) ^ 2 := by
      nlinarith [sq_nonneg (A l i - A l j)]
    have hquad2 : (A l i + A l j) ^ 2 ≤ A l i + A l j := by nlinarith
    simp only [Matrix.transpose_apply]
    linarith
  calc ∑ l : Fin n, Aᵀ i l * A l j
      ≤ ∑ l : Fin n, (A l i + A l j) / 4 := Finset.sum_le_sum fun l _ ↦ hprod l
    _ = ((∑ l : Fin n, A l i) + (∑ l : Fin n, A l j)) / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (1 + 1) / 4 := by
        rw [sum_col_of_mem_doublyStochastic hA i, sum_col_of_mem_doublyStochastic hA j]
    _ = 1 / 2 := by norm_num

private lemma norm_sum_sq_eq_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin n → E) :
    ‖∑ a : Fin n, u a‖ ^ 2 = ∑ a : Fin n, ∑ b : Fin n, ⟪u a, u b⟫_ℝ := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]

/-- **Exact Lyapunov Decrease Identity**: for any doubly
stochastic matrix `A ∈ doublyStochastic ℝ (Fin n)` and state matrix `X`,
`V(A X) = V(X) - ∑ i < j, (Aᵀ A)_{ij} ‖x_i - x_j‖ ^ 2`. -/
theorem lyapunovV_gossipAction_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV (gossipAction A X) =
      lyapunovV X - ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (Aᵀ * A) i j * ‖X i - X j‖ ^ 2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hC_ds : C ∈ doublyStochastic ℝ (Fin n) := transpose_mul_self_mem_doublyStochastic hA
  have hC_symm : ∀ a b : Fin n, C a b = C b a := fun a b ↦ by
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hmean : meanState (gossipAction A X) = meanState X :=
    meanState_gossipAction_of_doublyStochastic hA X
  let Y : Fin n → E := fun i ↦ X i - meanState X
  have hAY : ∀ i : Fin n,
      gossipAction A X i - meanState (gossipAction A X) = ∑ j : Fin n, A i j • Y j := by
    intro i
    rw [hmean, gossipAction_apply]
    calc (∑ j : Fin n, A i j • X j) - meanState X
        = (∑ j : Fin n, A i j • X j) - (∑ j : Fin n, A i j) • meanState X := by
            rw [sum_row_of_mem_doublyStochastic hA i, one_smul]
      _ = ∑ j : Fin n, A i j • (X j - meanState X) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hnorm_AY : lyapunovV (gossipAction A X) =
      ∑ a : Fin n, ∑ b : Fin n, C a b * ⟪Y a, Y b⟫_ℝ := by
    rw [lyapunovV_def]
    simp_rw [hAY, norm_sum_sq_eq_sum_inner]
    have hrearr : ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ⟪A i a • Y a, A i b • Y b⟫_ℝ =
        ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, (Aᵀ a i * A i b) * ⟪Y a, Y b⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
      ring
    rw [hrearr]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← Matrix.mul_apply]
  have hdiff : lyapunovV X - lyapunovV (gossipAction A X) =
      ∑ a : Fin n, ∑ b : Fin n, (1 / 2 : ℝ) * C a b * ‖X a - X b‖ ^ 2 := by
    rw [hnorm_AY, lyapunovV_def]
    have hV1 : ∑ a : Fin n, ‖Y a‖ ^ 2 = ∑ a : Fin n, ∑ b : Fin n, C a b * ‖Y a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hC_ds a, one_mul]
    have hV2 : ∑ a : Fin n, ‖Y a‖ ^ 2 = ∑ a : Fin n, ∑ b : Fin n, C a b * ‖Y b‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hC_ds b, one_mul]
    have hXY : ∀ a b : Fin n, ‖X a - X b‖ ^ 2 = ‖Y a‖ ^ 2 + ‖Y b‖ ^ 2 - 2 * ⟪Y a, Y b⟫_ℝ := by
      intro a b
      rw [show X a - X b = Y a - Y b by dsimp [Y]; abel, norm_sub_sq_real]
      ring
    simp_rw [hXY]
    calc ∑ a : Fin n, ‖Y a‖ ^ 2 - ∑ a : Fin n, ∑ b : Fin n, C a b * ⟪Y a, Y b⟫_ℝ
        = (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, C a b * ‖Y a‖ ^ 2) +
            (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, C a b * ‖Y b‖ ^ 2) -
            ∑ a : Fin n, ∑ b : Fin n, C a b * ⟪Y a, Y b⟫_ℝ := by
            rw [← hV1, ← hV2]; ring
      _ = ∑ a : Fin n, ∑ b : Fin n,
            (1 / 2 : ℝ) * C a b * (‖Y a‖ ^ 2 + ‖Y b‖ ^ 2 - 2 * ⟪Y a, Y b⟫_ℝ) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hpair : ∑ a : Fin n, ∑ b : Fin n, (1 / 2 : ℝ) * C a b * ‖X a - X b‖ ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, C i j * ‖X i - X j‖ ^ 2 := by
    let g : Fin n → Fin n → ℝ := fun a b ↦ (1 / 2 : ℝ) * C a b * ‖X a - X b‖ ^ 2
    have hsplit : ∀ a : Fin n,
        ∑ b : Fin n, g a b = (∑ b ∈ Finset.Iio a, g a b) + (∑ b ∈ Finset.Ioi a, g a b) := by
      intro a
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert a (Finset.Iio a ∪ Finset.Ioi a) := by
        ext b
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy b a with hlt | heq | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl heq
        · exact Or.inr (Or.inr hgt)
      have ha_not : a ∉ Finset.Iio a ∪ Finset.Ioi a := by simp
      have hdisj : Disjoint (Finset.Iio a) (Finset.Ioi a) :=
        Finset.disjoint_left.mpr fun b hb1 hb2 ↦
          lt_asymm (Finset.mem_Iio.mp hb1) (Finset.mem_Ioi.mp hb2)
      rw [huniv, Finset.sum_insert ha_not, Finset.sum_union hdisj]
      have hg0 : g a a = 0 := by simp [g]
      rw [hg0, zero_add]
    have hIio : ∀ a : Fin n, Finset.Iio a = Finset.univ.filter (fun b ↦ b < a) := fun a ↦ by
      ext b; simp
    have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j ↦ i < j) := fun i ↦ by
      ext j; simp
    have hswap : ∑ a : Fin n, ∑ b ∈ Finset.Iio a, g a b =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j := by
      calc ∑ a : Fin n, ∑ b ∈ Finset.Iio a, g a b
          = ∑ a : Fin n, ∑ b : Fin n, (if b < a then g a b else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hIio a, Finset.sum_filter]
        _ = ∑ b : Fin n, ∑ a : Fin n, (if b < a then g a b else 0) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hIoi i, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [g, hC_symm j i, norm_sub_rev]
    calc ∑ a : Fin n, ∑ b : Fin n, g a b
        = ∑ a : Fin n, ((∑ b ∈ Finset.Iio a, g a b) + (∑ b ∈ Finset.Ioi a, g a b)) :=
            Finset.sum_congr rfl fun a _ ↦ hsplit a
      _ = (∑ a : Fin n, ∑ b ∈ Finset.Iio a, g a b) +
            (∑ a : Fin n, ∑ b ∈ Finset.Ioi a, g a b) := Finset.sum_add_distrib
      _ = (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j) +
            (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j) := by rw [hswap]
      _ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (g i j + g i j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, C i j * ‖X i - X j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [g]; ring
  linarith

/-- Non-expansiveness of `lyapunovV` under any doubly stochastic averaging matrix `A`. -/
theorem lyapunovV_gossipAction_le_of_doublyStochastic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV (gossipAction A X) ≤ lyapunovV X := by
  rw [lyapunovV_gossipAction_eq hA]
  have hC : Aᵀ * A ∈ doublyStochastic ℝ (Fin n) := transpose_mul_self_mem_doublyStochastic hA
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (Aᵀ * A) i j * ‖X i - X j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hC) (sq_nonneg _)
  linarith

/-- Orthogonal variance-mean identity `lyapunovV X + n * ‖meanState X‖ ^ 2 = ‖X‖ ^ 2`. -/
theorem lyapunovV_add_mul_norm_meanState_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    lyapunovV X + (n : ℝ) * ‖meanState X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [lyapunovV_def, PiLp.norm_sq_eq_of_L2]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : ∑ i : Fin n, (X i - meanState X) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ n, meanState_def, smul_smul, mul_inv_cancel₀ hn0, one_smul,
        sub_self]
    have hexp : ∀ i : Fin n,
        ‖X i‖ ^ 2 = ‖X i - meanState X‖ ^ 2 + 2 * ⟪X i - meanState X, meanState X⟫_ℝ +
          ‖meanState X‖ ^ 2 := fun i ↦ by
      have hxi : X i = (X i - meanState X) + meanState X := (sub_add_cancel _ _).symm
      conv_lhs => rw [hxi, norm_add_sq_real]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Any doubly stochastic averaging matrix `A` is non-expansive in the `L²` Frobenius norm:
`‖gossipAction A X‖ ≤ ‖X‖`. -/
theorem norm_gossipAction_le_of_doublyStochastic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ‖gossipAction A X‖ ≤ ‖X‖ := by
  have hsq : ‖gossipAction A X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← lyapunovV_add_mul_norm_meanState_sq (gossipAction A X),
      ← lyapunovV_add_mul_norm_meanState_sq X, meanState_gossipAction_of_doublyStochastic hA]
    linarith [lyapunovV_gossipAction_le_of_doublyStochastic hA X]
  nlinarith [norm_nonneg (gossipAction A X), norm_nonneg X]

end GossipMatricesAndLyapunov

/-! ### 5. Contracting Averaging Matrices and Distributed Subgradient Dynamics -/

section DynamicsAndContracting

open MeasureTheory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Quantitative contraction property with explicit factor
`lam ∈ [0, 1)`: `𝔼[V(A(t, X(t)) X(t)) | ℱ_t] ≤ lam * V(X(t))` a.s. for all `t`. -/
def IsContractingWith (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (lam : ℝ) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧
    ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ lam * lyapunovV (X t ω)

/-- Definitional expansion of `IsContractingWith`. -/
theorem isContractingWith_def (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (lam : ℝ) :
    IsContractingWith A X ℱ μ lam =
      (0 ≤ lam ∧ lam < 1 ∧
        ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
          fun ω ↦ lam * lyapunovV (X t ω)) := by
  rfl

/-- Characterization of `IsContractingWith`. -/
@[simp, grind =]
theorem isContractingWith_iff {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {lam : ℝ} :
    IsContractingWith A X ℱ μ lam ↔
      0 ≤ lam ∧ lam < 1 ∧
        ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
          fun ω ↦ lam * lyapunovV (X t ω) := by
  rfl

/-- Contracting averaging matrix: there exists `λ ∈ (0, 1)`
such that `𝔼[V(A(t, X(t)) X(t)) | ℱ_t] ≤ λ * V(X(t))` a.s. for all `t`. -/
def IsContracting (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ lam * lyapunovV (X t ω)

/-- Definitional expansion of `IsContracting`. -/
theorem isContracting_def (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsContracting A X ℱ μ =
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
          fun ω ↦ lam * lyapunovV (X t ω)) := by
  rfl

/-- Characterization of `IsContracting`. -/
@[simp, grind =]
theorem isContracting_iff {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsContracting A X ℱ μ ↔
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∀ t : ℕ, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
          fun ω ↦ lam * lyapunovV (X t ω) := by
  rfl

/-- Any contraction factor `lam ∈ [0, 1)` yields `IsContracting` (taking `max lam (1 / 2)` in
`(0, 1)` when `lam = 0`, such as `n = 2` with `δ = 1 / 2`). -/
theorem IsContractingWith.isContracting {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {lam : ℝ}
    (h : IsContractingWith A X ℱ μ lam) : IsContracting A X ℱ μ := by
  refine ⟨max lam (1 / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt h.2.1 (by norm_num)⟩, fun t ↦ ?_⟩
  filter_upwards [h.2.2 t] with ω hω
  exact hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (lyapunovV_nonneg _))

/-- Distributed state-dependent subgradient dynamics:
`W(t + 1) = A(t) X(t)` and `X(t + 1) = W(t + 1) - α(t + 1) G(t + 1)` with doubly stochastic
`ℱ_{t+1}`-measurable averaging matrices `A(t)` and subgradients `G_i(t + 1) ∈ ∂f_i(W_i(t + 1))`. -/
def IsSubgradDynamics (f : Fin n → E → ℝ) (α : ℕ → ℝ)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) : Prop :=
  StronglyAdapted ℱ X ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (A t)) ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (G (t + 1))) ∧
    (∀ t ω, A t ω ∈ doublyStochastic ℝ (Fin n)) ∧
    (∀ t ω, W (t + 1) ω = gossipAction (A t ω) (X t ω)) ∧
    (∀ t ω, X (t + 1) ω = W (t + 1) ω - α (t + 1) • G (t + 1) ω) ∧
    (∀ t ω i, G (t + 1) ω i ∈ hilbertSubdiff (f i) (W (t + 1) ω i))

/-- Definitional expansion of `IsSubgradDynamics`. -/
theorem isSubgradDynamics_def (f : Fin n → E → ℝ) (α : ℕ → ℝ)
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)) (ℱ : Filtration ℕ mΩ) :
    IsSubgradDynamics f α A W X G ℱ =
      (StronglyAdapted ℱ X ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (A t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (G (t + 1))) ∧
        (∀ t ω, A t ω ∈ doublyStochastic ℝ (Fin n)) ∧
        (∀ t ω, W (t + 1) ω = gossipAction (A t ω) (X t ω)) ∧
        (∀ t ω, X (t + 1) ω = W (t + 1) ω - α (t + 1) • G (t + 1) ω) ∧
        (∀ t ω i, G (t + 1) ω i ∈ hilbertSubdiff (f i) (W (t + 1) ω i))) := by
  rfl

/-- Characterization of `IsSubgradDynamics`. -/
@[simp, grind =]
theorem isSubgradDynamics_iff {f : Fin n → E → ℝ} {α : ℕ → ℝ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} :
    IsSubgradDynamics f α A W X G ℱ ↔
      StronglyAdapted ℱ X ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (A t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (G (t + 1))) ∧
        (∀ t ω, A t ω ∈ doublyStochastic ℝ (Fin n)) ∧
        (∀ t ω, W (t + 1) ω = gossipAction (A t ω) (X t ω)) ∧
        (∀ t ω, X (t + 1) ω = W (t + 1) ω - α (t + 1) • G (t + 1) ω) ∧
        (∀ t ω i, G (t + 1) ω i ∈ hilbertSubdiff (f i) (W (t + 1) ω i)) := by
  rfl

end DynamicsAndContracting

end Papers.arxiv_2205_00647
