module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.GraphLaplacian
public import Papers.arxiv_2212_02922.SampledSystems
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Multiagent Feedback, Disagreement Coordinates, and Sampled Recurrence

This module formalizes the multiagent stacked Kronecker closed-loop formulation, existence and
uniqueness of switching-topology sampled-and-hold consensus solutions, agreement / disagreement
coordinate decomposition (Lemma 5), exact sample-instant recurrence, and inter-sample continuous
convergence bound from Section 3 (`problem.tex`, lines 1–86) of Ufuk
Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent Systems under Nonuniform
Sampling and Changing Topology* (`arXiv:2212.02922v1`), proved under standard Lean axioms.

## Main declarations

- **Stacked multiagent states and distributed sampled feedback**:
  `stackAgents`, `unstackAgents`, `distributedConsensusInput`,
  `sum_weight_smul_sub_eq_neg_outLaplacian`, `IsSwitchingConsensusSolution`,
  `isSwitchingConsensusSolution_iff_stacked`, `SolvesAsymptoticConsensus`,
  `solvesAsymptoticConsensus_of_not_two_le`, `switchingConsensusMatrix`,
  `switchingConsensusMatrix_def`, `switchingConsensusMatrix_zero`, `switchingConsensusSolution`,
  `switchingConsensusSolution_def`, `switchingConsensusSolution_apply_of_mem_Icc`,
  `switchingConsensusSolution_at_zero`, `isSwitchingConsensusSolution_switchingConsensusSolution`,
  `isSwitchingConsensusSolution_eq_switchingConsensusSolution`.
- **Agreement/disagreement decomposition and Lemma 5**:
  `agreementState`, `disagreementState`, `reducedLaplacian`, `inv_mul_outLaplacian_mul_block`,
  `tendsto_disagreementState_zero_iff_consensus`,
  `solvesAsymptoticConsensus_iff_forall_disagreementState_tendsto_zero`,
  `hasDerivWithinAt_agreementState`, `isSampledHoldSolution_disagreementState`,
  `tendsto_disagreementState_continuous_of_samples`.

## Source correspondence

- `problem.tex` (`arXiv:2212.02922v1`), Section 3:
  - Continuous-time agent dynamics, distributed sampled feedback, stacked Kronecker
    closed-loop ODE, and piecewise sampled-and-hold solution existence/uniqueness (lines 3–19):
    `stackAgents`, `unstackAgents`, `distributedConsensusInput`,
    `sum_weight_smul_sub_eq_neg_outLaplacian`, `IsSwitchingConsensusSolution`,
    `isSwitchingConsensusSolution_iff_stacked`, `SolvesAsymptoticConsensus`,
    `switchingConsensusMatrix`, `switchingConsensusSolution`,
    `isSwitchingConsensusSolution_switchingConsensusSolution`,
    `isSwitchingConsensusSolution_eq_switchingConsensusSolution`.
  - Block similarity reduction of the Laplacian, agreement/disagreement coordinate
    transformation `z(t) = (M⁻¹ ⊗ I_n) x(t)`, agreement and reduced disagreement ODEs,
    Lemma 5, and exact sample recurrence (lines 21–86): `agreementState`, `disagreementState`,
    `reducedLaplacian`, `inv_mul_outLaplacian_mul_block`,
    `tendsto_disagreementState_zero_iff_consensus`,
    `solvesAsymptoticConsensus_iff_forall_disagreementState_tendsto_zero`,
    `hasDerivWithinAt_agreementState`, `isSampledHoldSolution_disagreementState`,
    `tendsto_disagreementState_continuous_of_samples`.
-/

@[expose] public section

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

/-! ### 1. Multiagent States, Distributed Feedback, and Stacked Kronecker Dynamics -/

section StackedDynamics

/-- Stacks an `N`-tuple of `n`-dimensional agent state vectors `x : Fin N → Fin n → ℝ` into a
single vector in `Fin (N * n) → ℝ` via `finProdFinEquiv`. -/
def stackAgents {N n : ℕ} (x : Fin N → Fin n → ℝ) : Fin (N * n) → ℝ :=
  fun p ↦ x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Definitional expansion of `stackAgents`. -/
theorem stackAgents_def {N n : ℕ} (x : Fin N → Fin n → ℝ) :
    stackAgents x = fun p ↦ x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

@[simp, grind =]
theorem stackAgents_apply {N n : ℕ} (x : Fin N → Fin n → ℝ) (p : Fin (N * n)) :
    stackAgents x p = x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

@[grind =]
theorem stackAgents_finProdFinEquiv {N n : ℕ} (x : Fin N → Fin n → ℝ) (i : Fin N) (j : Fin n) :
    stackAgents x (finProdFinEquiv (i, j)) = x i j := by
  simp

/-- Unstacks a combined state vector `v : Fin (N * n) → ℝ` into `N` individual `n`-dimensional
agent state vectors. -/
def unstackAgents {N n : ℕ} (v : Fin (N * n) → ℝ) : Fin N → Fin n → ℝ :=
  fun i j ↦ v (finProdFinEquiv (i, j))

/-- Definitional expansion of `unstackAgents`. -/
theorem unstackAgents_def {N n : ℕ} (v : Fin (N * n) → ℝ) :
    unstackAgents v = fun i j ↦ v (finProdFinEquiv (i, j)) := rfl

@[simp, grind =]
theorem unstackAgents_apply {N n : ℕ} (v : Fin (N * n) → ℝ) (i : Fin N) (j : Fin n) :
    unstackAgents v i j = v (finProdFinEquiv (i, j)) := rfl

@[simp, grind =]
theorem unstackAgents_stackAgents {N n : ℕ} (x : Fin N → Fin n → ℝ) :
    unstackAgents (stackAgents x) = x := by
  ext i j; simp

@[simp, grind =]
theorem stackAgents_unstackAgents {N n : ℕ} (v : Fin (N * n) → ℝ) :
    stackAgents (unstackAgents v) = v := by
  ext p; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p; simp

@[simp]
theorem stackAgents_zero {N n : ℕ} : stackAgents (0 : Fin N → Fin n → ℝ) = 0 := rfl

theorem stackAgents_add {N n : ℕ} (x y : Fin N → Fin n → ℝ) :
    stackAgents (x + y) = stackAgents x + stackAgents y := rfl

theorem stackAgents_sub {N n : ℕ} (x y : Fin N → Fin n → ℝ) :
    stackAgents (x - y) = stackAgents x - stackAgents y := rfl

theorem stackAgents_smul {N n : ℕ} (c : ℝ) (x : Fin N → Fin n → ℝ) :
    stackAgents (c • x) = c • stackAgents x := rfl

private noncomputable def stackAgentsCLM (N n : ℕ) :
    (Fin N → Fin n → ℝ) →L[ℝ] (Fin (N * n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := stackAgents, map_add' := stackAgents_add, map_smul' := stackAgents_smul }

private noncomputable def unstackAgentsCLM (N n : ℕ) :
    (Fin (N * n) → ℝ) →L[ℝ] (Fin N → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := unstackAgents, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Distributed local state feedback input
`u_i = K ∑_j w_{ij} (x_sample j - x_sample i)` (`problem.tex` line 11). -/
def distributedConsensusInput {N n m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_sample : Fin N → Fin n → ℝ) (i : Fin N) : Fin m → ℝ :=
  K *ᵥ ∑ j : Fin N, W i j • (x_sample j - x_sample i)

/-- Definitional expansion of `distributedConsensusInput`. -/
theorem distributedConsensusInput_def {N n m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_sample : Fin N → Fin n → ℝ) (i : Fin N) :
    distributedConsensusInput W K x_sample i =
      K *ᵥ ∑ j : Fin N, W i j • (x_sample j - x_sample i) := rfl

@[simp, grind =]
theorem distributedConsensusInput_apply {N n m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_sample : Fin N → Fin n → ℝ) (i : Fin N) :
    distributedConsensusInput W K x_sample i =
      K *ᵥ ∑ j : Fin N, W i j • (x_sample j - x_sample i) := rfl

/-- When `W` has nonnegative entries, `distributedConsensusInput` sums only over incoming
neighbors `j ∈ neighborFinset W i`. -/
theorem distributedConsensusInput_eq_sum_neighborFinset {N n m : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsNonnegWeightMatrix)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_sample : Fin N → Fin n → ℝ) (i : Fin N) :
    distributedConsensusInput W K x_sample i =
      K *ᵥ ∑ j ∈ neighborFinset W i, W i j • (x_sample j - x_sample i) := by
  rw [distributedConsensusInput_def]
  congr 1; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset, not_lt] at hj
  rw [le_antisymm hj (hW.apply_nonneg i j), zero_smul]

/-- Identity rewriting the weighted neighbor difference sum as `-∑ j, W.outLaplacian i j • x j`. -/
theorem sum_weight_smul_sub_eq_neg_outLaplacian {N n : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x_sample : Fin N → Fin n → ℝ) (i : Fin N) :
    ∑ j : Fin N, W i j • (x_sample j - x_sample i) =
      -∑ j : Fin N, W.outLaplacian i j • x_sample j := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
    Matrix.outLaplacian_def, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.outWeight_def,
    mul_sub, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
  ring

private theorem kronecker_reindex_mulVec_stackAgents {N n : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (y : Fin N → Fin n → ℝ) :
    ((M ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv) *ᵥ stackAgents y =
      stackAgents fun i ↦ ∑ j : Fin N, M i j • (C *ᵥ y j) := by
  ext p
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    stackAgents_finProdFinEquiv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [kroneckerMap_apply, Equiv.symm_apply_apply, stackAgents_finProdFinEquiv]; ring

/-- A multiagent trajectory `x : ℝ → Fin N → Fin n → ℝ` solves the continuous-time agent ODEs
(`problem.tex` line 4) under the sampled-data distributed feedback law (`problem.tex` line 11)
and switching topology `W : ℕ → Matrix (Fin N) (Fin N) ℝ` if it is continuous on `Set.Ici (t 0)` and
each agent satisfies `x_i'(s) = A x_i(s) + B u_i(s)` within every sampling interval
`Set.Ico (t k) (t (k + 1))`. -/
def IsSwitchingConsensusSolution {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) (x : ℝ → Fin N → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (t 0)) ∧
    ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i)
        (A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i)
        (Set.Ico (t k) (t (k + 1))) s

/-- Definitional expansion of `IsSwitchingConsensusSolution`. -/
theorem isSwitchingConsensusSolution_def {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) (x : ℝ → Fin N → Fin n → ℝ) :
    IsSwitchingConsensusSolution A B K W t x =
      (ContinuousOn x (Set.Ici (t 0)) ∧
        ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ x s i)
            (A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i)
            (Set.Ico (t k) (t (k + 1))) s) := rfl

@[simp, grind =]
theorem isSwitchingConsensusSolution_iff {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) (x : ℝ → Fin N → Fin n → ℝ) :
    IsSwitchingConsensusSolution A B K W t x ↔
      ContinuousOn x (Set.Ici (t 0)) ∧
        ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ x s i)
            (A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i)
            (Set.Ico (t k) (t (k + 1))) s := Iff.rfl

private theorem sum_triple_assoc {N n m : ℕ} (w : Fin N → ℝ) (B : Fin n → Fin m → ℝ)
    (K : Fin m → Fin n → ℝ) (x : Fin N → Fin n → ℝ) (a : Fin n) :
    (∑ j : Fin N, w j * ∑ b : Fin n, (∑ c : Fin m, B a c * K c b) * x j b) =
      ∑ c : Fin m, B a c * ∑ b : Fin n, K c b * ∑ j : Fin N, w j * x j b := by
  calc (∑ j : Fin N, w j * ∑ b : Fin n, (∑ c : Fin m, B a c * K c b) * x j b)
      = ∑ j : Fin N, ∑ b : Fin n, ∑ c : Fin m, w j * (B a c * K c b * x j b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ p : (Fin N × Fin n) × Fin m, w p.1.1 * (B a p.2 * K p.2 p.1.2 * x p.1.1 p.1.2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    _ = ∑ c : Fin m, ∑ b : Fin n, ∑ j : Fin N, B a c * (K c b * (w j * x j b)) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ c : Fin m, B a c * ∑ b : Fin n, K c b * ∑ j : Fin N, w j * x j b := by
        simp only [Finset.mul_sum]

/-- Equivalence between agent-wise dynamics (`problem.tex` lines 4–11) and the stacked Kronecker
closed-loop system (`problem.tex` line 17). -/
theorem isSwitchingConsensusSolution_iff_stacked {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) (x : ℝ → Fin N → Fin n → ℝ) :
    IsSwitchingConsensusSolution A B K W t x ↔
      ContinuousOn (fun s ↦ stackAgents (x s)) (Set.Ici (t 0)) ∧
        ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
          HasDerivWithinAt (fun s ↦ stackAgents (x s))
            ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
                stackAgents (x s) -
              (((W k).outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
                stackAgents (x (t k)))
            (Set.Ico (t k) (t (k + 1))) s := by
  have hrhs : ∀ (k : ℕ) (s : ℝ),
      ((((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
          stackAgents (x s) -
        (((W k).outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
          stackAgents (x (t k))) =
        stackAgents fun i ↦ A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i := by
    intro k s
    rw [kronecker_reindex_mulVec_stackAgents, kronecker_reindex_mulVec_stackAgents,
      ← stackAgents_sub]
    congr 1; ext i : 1
    have h1 : (∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j • (A *ᵥ x s j)) = A *ᵥ x s i := by
      simp [Matrix.one_apply]
    have h2 :
        (∑ j : Fin N, (W k).outLaplacian i j • ((B * K) *ᵥ x (t k) j)) =
          -(B *ᵥ distributedConsensusInput (W k) K (x (t k)) i) := by
      rw [distributedConsensusInput_def, sum_weight_smul_sub_eq_neg_outLaplacian, mulVec_neg,
        mulVec_neg, neg_neg]
      ext a
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mul_apply]
      exact sum_triple_assoc ((W k).outLaplacian i) B K (x (t k)) a
    dsimp only [Pi.sub_apply]
    rw [h1, h2, sub_neg_eq_add]
  refine ⟨fun ⟨hcont, hderiv⟩ ↦ ⟨(stackAgentsCLM N n).continuous.comp_continuousOn hcont, ?_⟩,
    fun ⟨hcont, hderiv⟩ ↦ ⟨?_, ?_⟩⟩
  · intro k s hs
    rw [hrhs k s]
    refine (hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin (N * n)) (E' := fun _ ↦ ℝ)).mpr fun p ↦ ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simpa only [stackAgents_finProdFinEquiv] using
      ((hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin n) (E' := fun _ ↦ ℝ)).mp (hderiv k s hs i)) j
  · have hcomp := (unstackAgentsCLM N n).continuous.comp_continuousOn hcont
    have heq : (⇑(unstackAgentsCLM N n) ∘ fun s ↦ stackAgents (x s)) = x := by
      funext s; exact unstackAgents_stackAgents (x s)
    rwa [heq] at hcomp
  · intro k s hs i
    have hd := hderiv k s hs
    rw [hrhs k s] at hd
    refine (hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin n) (E' := fun _ ↦ ℝ)).mpr fun j ↦ ?_
    have hcoord :=
      ((hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin (N * n)) (E' := fun _ ↦ ℝ)).mp hd)
        (finProdFinEquiv (i, j))
    simpa only [stackAgents_finProdFinEquiv] using hcoord

/-- Asymptotic consensus property (`problem.tex` line 7): every solution of the switching
sampled-data closed-loop system satisfies `x_i(s) - x_j(s) → 0` as `s → ∞` for all agents
`i, j`. -/
def SolvesAsymptoticConsensus {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ x, IsSwitchingConsensusSolution A B K W t x →
    ∀ i j : Fin N, Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0)

/-- Definitional expansion of `SolvesAsymptoticConsensus`. -/
theorem solvesAsymptoticConsensus_def {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) :
    SolvesAsymptoticConsensus A B K W t =
      (∀ x, IsSwitchingConsensusSolution A B K W t x →
        ∀ i j : Fin N, Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem solvesAsymptoticConsensus_iff {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) :
    SolvesAsymptoticConsensus A B K W t ↔
      ∀ x, IsSwitchingConsensusSolution A B K W t x →
        ∀ i j : Fin N, Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0) := Iff.rfl

/-- Consensus holds vacuously when there are fewer than `2` agents (`¬ 2 ≤ N`). -/
theorem solvesAsymptoticConsensus_of_not_two_le {N n m : ℕ} (hcard : ¬ 2 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) :
    SolvesAsymptoticConsensus A B K W t := by
  intro x _ i j
  have hsub : Subsingleton (Fin N) := Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
  rw [Subsingleton.elim i j]
  simp

private noncomputable def mulVecRightMatrixCLM {m : ℕ} (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ w, map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ w,
      map_smul' := fun c M ↦ smul_mulVec c M w }

private theorem interval_ode_eq_sampledClosedLoopMatrix {m : ℕ}
    (A₀ K₀ : Matrix (Fin m) (Fin m) ℝ) {a b : ℝ} (hab : a ≤ b)
    {ξ : ℝ → Fin m → ℝ} (hcont : ContinuousOn ξ (Set.Icc a b))
    (hξ : ∀ s ∈ Set.Ico a b,
      HasDerivWithinAt ξ (A₀ *ᵥ ξ s + K₀ *ᵥ ξ a) (Set.Ico a b) s)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ξ s = sampledClosedLoopMatrix A₀ 1 K₀ (s - a) *ᵥ ξ a := by
  have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt ξ (A₀ *ᵥ ξ u + 1 *ᵥ (K₀ *ᵥ ξ a)) u := fun u hu ↦ by
    have hd := (hξ u ⟨hu.1.le, hu.2⟩).hasDerivAt (Ico_mem_nhds hu.1 hu.2)
    rwa [one_mulVec]
  have hstep := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
    hab hcont hderiv s hs
  rw [sampledClosedLoopMatrix_def, add_mulVec, ← mulVec_mulVec]
  exact hstep

private theorem hasDerivAt_mulVec_const {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (w : Fin d → ℝ) :
    HasDerivAt (fun u ↦ M u *ᵥ w) (M' *ᵥ w) s :=
  (mulVecRightMatrixCLM w).hasFDerivAt.comp_hasDerivAt s hM

private theorem hasDerivAt_sampledClosedLoopMatrix_one {d : ℕ}
    (A₀ K₀ : Matrix (Fin d) (Fin d) ℝ) (u : ℝ) :
    HasDerivAt (sampledClosedLoopMatrix A₀ 1 K₀)
      (A₀ * sampledClosedLoopMatrix A₀ 1 K₀ u + K₀) u := by
  let mulR : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * K₀, map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ K₀,
        map_smul' := fun c M ↦ Matrix.smul_mul c M K₀ }
  have hF : HasDerivAt (discretizedStateMatrix A₀) (A₀ * discretizedStateMatrix A₀ u) u :=
    Dynamics.hasDerivAt_zohStateMat A₀ u
  have hG : HasDerivAt (discretizedInputMatrix A₀ 1) (discretizedStateMatrix A₀ u * 1) u :=
    Dynamics.hasDerivAt_zohInputMat A₀ 1 u
  have hGK :
      HasDerivAt (fun v : ℝ ↦ discretizedInputMatrix A₀ 1 v * K₀)
        (discretizedStateMatrix A₀ u * 1 * K₀) u :=
    mulR.hasFDerivAt.comp_hasDerivAt u hG
  have hsum :
      HasDerivAt (sampledClosedLoopMatrix A₀ 1 K₀)
        (A₀ * discretizedStateMatrix A₀ u + discretizedStateMatrix A₀ u * 1 * K₀) u :=
    hF.add hGK
  have hderiv_eq :
      A₀ * discretizedStateMatrix A₀ u + discretizedStateMatrix A₀ u * 1 * K₀ =
        A₀ * sampledClosedLoopMatrix A₀ 1 K₀ u + K₀ := by
    rw [← Dynamics.mul_zohInputMat_add A₀ 1 u, Matrix.add_mul, Matrix.one_mul, ← add_assoc,
      Matrix.mul_assoc, ← Matrix.mul_add]
    rfl
  rwa [hderiv_eq] at hsum

/-- Closed-loop discretized transition matrix for the stacked multiagent system under
topology `W` over sampling step `h`. -/
noncomputable def switchingConsensusMatrix {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
  sampledClosedLoopMatrix
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) 1
    (-((W.outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)) h

/-- Definitional expansion of `switchingConsensusMatrix`. -/
theorem switchingConsensusMatrix_def {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    switchingConsensusMatrix A B K W h =
      sampledClosedLoopMatrix
        (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) 1
        (-((W.outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)) h := rfl

@[simp, grind =]
theorem switchingConsensusMatrix_zero {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    switchingConsensusMatrix A B K W 0 = 1 := by
  simp [switchingConsensusMatrix_def]

/-- Explicit constructive switching-topology sampled-and-hold consensus trajectory on `[t 0, ∞)`
starting from `x₀` at `t 0`. -/
noncomputable def switchingConsensusSolution {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ)
    (x₀ : Fin N → Fin n → ℝ) (s : ℝ) : Fin N → Fin n → ℝ := by
  classical
  exact if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then
    unstackAgents
      (switchingConsensusMatrix A B K (W (Classical.choose h)) (s - t (Classical.choose h)) *ᵥ
        discreteTrajectory
          (fun j ↦ switchingConsensusMatrix A B K (W j) (samplingStep t j))
          (stackAgents x₀) (Classical.choose h))
  else x₀

/-- Definitional expansion of `switchingConsensusSolution`. -/
theorem switchingConsensusSolution_def {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ → ℝ) (x₀ : Fin N → Fin n → ℝ) :
    switchingConsensusSolution A B K W t x₀ = fun s ↦ by
      classical
      exact if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then
        unstackAgents
          (switchingConsensusMatrix A B K (W (Classical.choose h))
            (s - t (Classical.choose h)) *ᵥ
            discreteTrajectory
              (fun j ↦ switchingConsensusMatrix A B K (W j) (samplingStep t j))
              (stackAgents x₀) (Classical.choose h))
      else x₀ := rfl

/-- Evaluation of `switchingConsensusSolution` on any sampling interval `[t k, t (k + 1)]`. -/
theorem switchingConsensusSolution_apply_of_mem_Icc {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) {t : ℕ → ℝ} {hbar : ℝ}
    (ht : IsSamplingSequence t hbar) (x₀ : Fin N → Fin n → ℝ)
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    switchingConsensusSolution A B K W t x₀ s =
      unstackAgents
        (switchingConsensusMatrix A B K (W k) (s - t k) *ᵥ
          discreteTrajectory
            (fun j ↦ switchingConsensusMatrix A B K (W j) (samplingStep t j))
            (stackAgents x₀) k) := by
  classical
  have hex : ∃ j : ℕ, s ∈ Set.Icc (t j) (t (j + 1)) := ⟨k, hs⟩
  simp only [switchingConsensusSolution, dite_eq_left_of_eq_true (eq_true hex)]
  set k' := Classical.choose hex
  have hk' : s ∈ Set.Icc (t k') (t (k' + 1)) := Classical.choose_spec hex
  have hmono : StrictMono t := strictMono_of_isSamplingSequence ht
  rcases Nat.lt_trichotomy k' k with hlt | rfl | hgt
  · have htk : t (k' + 1) ≤ t k := hmono.monotone (Nat.succ_le_of_lt hlt)
    have hseq1 : s = t k := le_antisymm (hk'.2.trans htk) hs.1
    have hseq2 : s = t (k' + 1) := le_antisymm hk'.2 (htk.trans hs.1)
    obtain rfl : k = k' + 1 := hmono.injective (hseq1.symm.trans hseq2)
    rw [hseq2]; simp [samplingStep_apply]
  · rfl
  · have htk : t (k + 1) ≤ t k' := hmono.monotone (Nat.succ_le_of_lt hgt)
    have hseq1 : s = t k' := le_antisymm (hs.2.trans htk) hk'.1
    have hseq2 : s = t (k + 1) := le_antisymm hs.2 (htk.trans hk'.1)
    have hkeq : k' = k + 1 := hmono.injective (hseq1.symm.trans hseq2)
    rw [hkeq, hseq2]; simp [samplingStep_apply]

/-- Initial value of `switchingConsensusSolution` at `t 0`. -/
theorem switchingConsensusSolution_at_zero {N n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) {t : ℕ → ℝ} {hbar : ℝ}
    (ht : IsSamplingSequence t hbar) (x₀ : Fin N → Fin n → ℝ) :
    switchingConsensusSolution A B K W t x₀ (t 0) = x₀ := by
  have h0 : t 0 ∈ Set.Icc (t 0) (t 1) :=
    ⟨le_rfl, le_of_isSamplingSequence ht (Nat.zero_le 1)⟩
  rw [switchingConsensusSolution_apply_of_mem_Icc A B K W ht x₀ h0]
  simp

/-- Existence of a switching-topology sampled-and-hold consensus solution for every initial
state `x₀`. -/
theorem isSwitchingConsensusSolution_switchingConsensusSolution {N n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (x₀ : Fin N → Fin n → ℝ) :
    IsSwitchingConsensusSolution A B K W t (switchingConsensusSolution A B K W t x₀) := by
  rw [isSwitchingConsensusSolution_iff_stacked]
  let A_cl : Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv
  let K_cl : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ := fun k ↦
    -(((W k).outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)
  let F : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    fun j ↦ switchingConsensusMatrix A B K (W j) (samplingStep t j)
  let φ : ℕ → ℝ → Fin (N * n) → ℝ := fun k s ↦
    switchingConsensusMatrix A B K (W k) (s - t k) *ᵥ discreteTrajectory F (stackAgents x₀) k
  have hφ_cont : ∀ k, Continuous (φ k) := fun k ↦
    (mulVecRightMatrixCLM (discreteTrajectory F (stackAgents x₀) k)).continuous.comp
      ((continuous_sampledClosedLoopMatrix A_cl 1 (K_cl k)).comp
        (continuous_id.sub continuous_const))
  have hφ_eq : ∀ k, ∀ s ∈ Set.Icc (t k) (t (k + 1)),
      stackAgents (switchingConsensusSolution A B K W t x₀ s) = φ k s := fun k s hs ↦ by
    rw [switchingConsensusSolution_apply_of_mem_Icc A B K W ht x₀ hs, stackAgents_unstackAgents]
  have hcont_Icc : ∀ k,
      ContinuousOn (fun s ↦ stackAgents (switchingConsensusSolution A B K W t x₀ s))
        (Set.Icc (t k) (t (k + 1))) :=
    fun k ↦ (hφ_cont k).continuousOn.congr (hφ_eq k)
  have hnhds_succ : ∀ k,
      Set.Icc (t k) (t (k + 1)) ∪ Set.Icc (t (k + 1)) (t (k + 2)) ∈ 𝓝 (t (k + 1)) := fun k ↦ by
    have hk1 : t k < t (k + 1) := (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self k)
    have hk2 : t (k + 1) < t (k + 2) :=
      (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self (k + 1))
    refine Filter.mem_of_superset (Icc_mem_nhds hk1 hk2) fun u hu ↦ ?_
    rcases le_total u (t (k + 1)) with hle | hge
    · exact Or.inl ⟨hu.1, hle⟩
    · exact Or.inr ⟨hge, hu.2⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs0 : 0 ≤ s := by simpa [ht.1] using hs
    obtain ⟨k, hsk⟩ := exists_mem_Icc_of_isSamplingSequence ht hs0
    rcases eq_or_lt_of_le hsk.1 with rfl | hlt1
    · cases k with
      | zero =>
        have hnhds : Set.Icc (t 0) (t 1) ∈ 𝓝[Set.Ici (t 0)] (t 0) := by
          have ht01 : t 0 < t 1 := (strictMono_of_isSamplingSequence ht) Nat.zero_lt_one
          exact Filter.mem_of_superset
            (inter_mem_nhdsWithin (Set.Ici (t 0)) (Iio_mem_nhds ht01))
            fun u hu ↦ ⟨hu.1, hu.2.le⟩
        exact (hcont_Icc 0 (t 0) hsk).mono_of_mem_nhdsWithin hnhds
      | succ k =>
        have hunion :=
          (hcont_Icc k (t (k + 1))
            (Set.right_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ k)))).union
            (hcont_Icc (k + 1) (t (k + 1)) hsk)
        exact (hunion.continuousAt (hnhds_succ k)).continuousWithinAt
    · rcases eq_or_lt_of_le hsk.2 with rfl | hlt2
      · have hunion :=
          (hcont_Icc k (t (k + 1)) hsk).union
            (hcont_Icc (k + 1) (t (k + 1))
              (Set.left_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ (k + 1)))))
        exact (hunion.continuousAt (hnhds_succ k)).continuousWithinAt
      · exact ((hcont_Icc k s hsk).continuousAt (Icc_mem_nhds hlt1 hlt2)).continuousWithinAt
  · intro k s hs
    have hderivφ :
        HasDerivAt (φ k) (A_cl *ᵥ φ k s + K_cl k *ᵥ φ k (t k)) s := by
      have hcomp := (hasDerivAt_sampledClosedLoopMatrix_one A_cl (K_cl k) (id s - t k)).scomp s
        ((hasDerivAt_id s).sub_const (t k))
      have h1 :
          HasDerivAt (fun u : ℝ ↦ switchingConsensusMatrix A B K (W k) (u - t k))
            (A_cl * switchingConsensusMatrix A B K (W k) (s - t k) + K_cl k) s := by
        simpa [switchingConsensusMatrix_def, A_cl, K_cl, Function.comp_def] using hcomp
      have h2 := hasDerivAt_mulVec_const h1 (discreteTrajectory F (stackAgents x₀) k)
      have hval :
          (A_cl * switchingConsensusMatrix A B K (W k) (s - t k) + K_cl k) *ᵥ
              discreteTrajectory F (stackAgents x₀) k =
            A_cl *ᵥ φ k s + K_cl k *ᵥ φ k (t k) := by
        simp [φ, add_mulVec, mulVec_mulVec]
      rwa [hval] at h2
    have htk_mem : t k ∈ Set.Icc (t k) (t (k + 1)) :=
      Set.left_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ k))
    have hs_Icc : s ∈ Set.Icc (t k) (t (k + 1)) := Set.Ico_subset_Icc_self hs
    have hderiv_sol :
        HasDerivWithinAt (fun u ↦ stackAgents (switchingConsensusSolution A B K W t x₀ u))
          (A_cl *ᵥ φ k s + K_cl k *ᵥ φ k (t k)) (Set.Ico (t k) (t (k + 1))) s :=
      hderivφ.hasDerivWithinAt.congr
        (fun u hu ↦ hφ_eq k u (Set.Ico_subset_Icc_self hu)) (hφ_eq k s hs_Icc)
    rw [← hφ_eq k s hs_Icc, ← hφ_eq k (t k) htk_mem] at hderiv_sol
    simpa [A_cl, K_cl, sub_eq_add_neg, neg_mulVec] using hderiv_sol

/-- Uniqueness of switching-topology sampled-and-hold consensus solutions on `[t 0, ∞)`. -/
theorem isSwitchingConsensusSolution_eq_switchingConsensusSolution {N n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {x : ℝ → Fin N → Fin n → ℝ} (hx : IsSwitchingConsensusSolution A B K W t x)
    {s : ℝ} (hs : s ∈ Set.Ici (t 0)) :
    x s = switchingConsensusSolution A B K W t (x (t 0)) s := by
  let A_cl : Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv
  let K_cl : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ := fun k ↦
    -(((W k).outLaplacian ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)
  let F : ℕ → Matrix (Fin (N * n)) (Fin (N * n)) ℝ :=
    fun j ↦ switchingConsensusMatrix A B K (W j) (samplingStep t j)
  let y : ℝ → Fin (N * n) → ℝ := fun u ↦ stackAgents (x u)
  have hstk := (isSwitchingConsensusSolution_iff_stacked A B K W t x).mp hx
  have hstep : ∀ (k : ℕ) {u : ℝ}, u ∈ Set.Icc (t k) (t (k + 1)) →
      y u = switchingConsensusMatrix A B K (W k) (u - t k) *ᵥ y (t k) := fun k u hu ↦ by
    have hcont : ContinuousOn y (Set.Icc (t k) (t (k + 1))) :=
      hstk.1.mono fun _ hv ↦ (le_of_isSamplingSequence ht (Nat.zero_le k)).trans hv.1
    have hrew : ∀ v ∈ Set.Ico (t k) (t (k + 1)),
        HasDerivWithinAt y (A_cl *ᵥ y v + K_cl k *ᵥ y (t k))
          (Set.Ico (t k) (t (k + 1))) v := fun v hv ↦ by
      have h1 := hstk.2 k v hv
      rwa [sub_eq_add_neg, ← neg_mulVec] at h1
    rw [switchingConsensusMatrix_def]
    exact interval_ode_eq_sampledClosedLoopMatrix A_cl (K_cl k)
      (le_of_isSamplingSequence ht (Nat.le_succ k)) hcont hrew hu
  have hsample : ∀ k : ℕ, y (t k) = discreteTrajectory F (y (t 0)) k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep k (Set.right_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ k))),
        discreteTrajectory_succ, ih]
      rfl
  have hs0 : 0 ≤ s := by simpa [ht.1] using hs
  obtain ⟨k, hsk⟩ := exists_mem_Icc_of_isSamplingSequence ht hs0
  rw [switchingConsensusSolution_apply_of_mem_Icc A B K W ht (x (t 0)) hsk]
  change x s = unstackAgents (switchingConsensusMatrix A B K (W k) (s - t k) *ᵥ
    discreteTrajectory F (y (t 0)) k)
  rw [← hsample k, ← hstep k hsk, unstackAgents_stackAgents]

end StackedDynamics

/-! ### 2. Agreement/Disagreement Decomposition and Lemma 5 -/

section DisagreementDecomposition

/-- Scalar-mode (agreement) coordinate `z₁ = ∑_j (M⁻¹)_{0,j} x_j` under the transformation
`M = [1, \bar{M}]` (`problem.tex` lines 21–28). -/
noncomputable def agreementState {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) : Fin n → ℝ :=
  ∑ j : Fin (r + 1), M⁻¹ 0 j • x j

/-- Definitional expansion of `agreementState`. -/
theorem agreementState_def {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) :
    agreementState M x = ∑ j : Fin (r + 1), M⁻¹ 0 j • x j := rfl

@[simp, grind =]
theorem agreementState_apply {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) (c : Fin n) :
    agreementState M x c = ∑ j : Fin (r + 1), M⁻¹ 0 j * x j c := by
  simp [agreementState_def, Finset.sum_apply]

/-- Stacked disagreement state `ξ = [z₂ᵀ, ..., z_{r+1}ᵀ]ᵀ` where `z_i = ∑_j (M⁻¹)_{i,j} x_j`
(`problem.tex` lines 21–28). -/
noncomputable def disagreementState {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) : Fin (r * n) → ℝ :=
  stackAgents fun a : Fin r ↦ ∑ j : Fin (r + 1), M⁻¹ a.succ j • x j

/-- Definitional expansion of `disagreementState`. -/
theorem disagreementState_def {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) :
    disagreementState M x =
      stackAgents fun a : Fin r ↦ ∑ j : Fin (r + 1), M⁻¹ a.succ j • x j := rfl

@[simp, grind =]
theorem disagreementState_apply {r n : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (x : Fin (r + 1) → Fin n → ℝ) (p : Fin (r * n)) :
    disagreementState M x p =
      (∑ j : Fin (r + 1), M⁻¹ (finProdFinEquiv.symm p).1.succ j • x j)
        (finProdFinEquiv.symm p).2 := rfl

/-- Reduced `(N - 1) × (N - 1)` Laplacian `\bar{L} = (M⁻¹ L M)_{1.., 1..}` (`problem.tex`
line 22). -/
noncomputable def reducedLaplacian {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (M⁻¹ * W.outLaplacian * M).submatrix Fin.succ Fin.succ

/-- Definitional expansion of `reducedLaplacian`. -/
theorem reducedLaplacian_def {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    reducedLaplacian M W = (M⁻¹ * W.outLaplacian * M).submatrix Fin.succ Fin.succ := rfl

@[simp, grind =]
theorem reducedLaplacian_apply {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (a b : Fin r) :
    reducedLaplacian M W a b = (M⁻¹ * W.outLaplacian * M) a.succ b.succ := rfl

/-- Block upper-triangular similarity reduction of the graph Laplacian (`problem.tex` line 22):
when `M = [1, \bar{M}]` has constant first column `1`, `M⁻¹ * W.outLaplacian * M` has zero first
column and bottom-right block `reducedLaplacian M W`. -/
theorem inv_mul_outLaplacian_mul_block {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM0 : ∀ i, M i 0 = 1)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    (∀ i : Fin (r + 1), (M⁻¹ * W.outLaplacian * M) i 0 = 0) ∧
      (M⁻¹ * W.outLaplacian * M).submatrix Fin.succ Fin.succ = reducedLaplacian M W := by
  refine ⟨fun i ↦ ?_, rfl⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hL1 : (W.outLaplacian * M) j 0 = 0 := by
    simpa [Matrix.mul_apply, mulVec, dotProduct, hM0] using
      congrFun (W.outLaplacian_mulVec_const 1) j
  rw [hL1, mul_zero]

private theorem mul_inv_sum_smul_eq {r n : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det)
    (x : Fin (r + 1) → Fin n → ℝ) (i : Fin (r + 1)) :
    ∑ k : Fin (r + 1), M i k • ∑ j : Fin (r + 1), M⁻¹ k j • x j = x i := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (r + 1),
      (∑ k : Fin (r + 1), M i k * (M⁻¹ k j * x j c)) = (M * M⁻¹) i j * x j c := fun j ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hinner, hMM, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ]
  simp only [↓reduceIte]

private theorem agent_eq_agreement_add_disagreement {r n : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    (x : Fin (r + 1) → Fin n → ℝ) (i : Fin (r + 1)) :
    x i = agreementState M x +
      ∑ a : Fin r, M i a.succ • unstackAgents (disagreementState M x) a := by
  rw [← mul_inv_sum_smul_eq hM x i, Fin.sum_univ_succ, hM0 i, one_smul]
  ext c; simp [agreementState_apply, disagreementState_apply, unstackAgents_apply]

private theorem sum_inv_succ_eq_zero {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    (a : Fin r) :
    ∑ j : Fin (r + 1), M⁻¹ a.succ j = 0 := by
  have h0 := congrFun (congrFun (Matrix.nonsing_inv_mul M hM) a.succ) 0
  simp only [Matrix.mul_apply, hM0, mul_one, Matrix.one_apply_ne (Fin.succ_ne_zero a)] at h0
  exact h0

private theorem disagreementState_eq_sub_zero {r n : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    (x : Fin (r + 1) → Fin n → ℝ) :
    disagreementState M x =
      stackAgents fun a : Fin r ↦ ∑ j : Fin (r + 1), M⁻¹ a.succ j • (x j - x 0) := by
  rw [disagreementState_def]; congr 1; ext a c
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_inv_succ_eq_zero hM hM0 a, zero_mul, sub_zero]

/-- **Lemma 5** (`problem.tex` lines 30–54): under any invertible coordinate matrix
`M = [1, \bar{M}]`, the disagreement state `ξ(s)` converges to `0` as `s → ∞` if and only if
`x_i(s) - x_j(s) → 0` for all agents `i, j`. -/
theorem tendsto_disagreementState_zero_iff_consensus {r n : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    (x : ℝ → Fin (r + 1) → Fin n → ℝ) :
    Tendsto (fun s ↦ disagreementState M (x s)) atTop (𝓝 0) ↔
      ∀ i j : Fin (r + 1), Tendsto (fun s ↦ x s i - x s j) atTop (𝓝 0) := by
  refine ⟨fun hξ i j ↦ ?_, fun hdiff ↦ ?_⟩
  · have hsum_cont : ∀ s : Finset (Fin r),
        Continuous fun ξ : Fin (r * n) → ℝ ↦
          ∑ a ∈ s, (M i a.succ - M j a.succ) • unstackAgents ξ a := fun s ↦
      Finset.induction_on s continuous_const fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const (y := M i a.succ - M j a.succ)).smul
          ((continuous_apply a).comp (unstackAgentsCLM r n).continuous)).add ih
    have hlin := hsum_cont Finset.univ
    have h0 :
        (∑ a : Fin r, (M i a.succ - M j a.succ) • unstackAgents (0 : Fin (r * n) → ℝ) a) = 0 := by
      ext c; simp [unstackAgents_def, Finset.sum_apply]
    have heq : (fun s ↦ x s i - x s j) = fun s ↦
        ∑ a : Fin r, (M i a.succ - M j a.succ) • unstackAgents (disagreementState M (x s)) a := by
      ext s c
      rw [agent_eq_agreement_add_disagreement hM hM0 (x s) i,
        agent_eq_agreement_add_disagreement hM hM0 (x s) j]
      simp only [Pi.sub_apply, Pi.add_apply, add_sub_add_left_eq_sub, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, sub_mul]
    rw [heq, ← h0]
    exact (hlin.tendsto 0).comp hξ
  · have heq : (fun s ↦ disagreementState M (x s)) = fun s ↦
        stackAgentsCLM r n fun a : Fin r ↦ ∑ j : Fin (r + 1), M⁻¹ a.succ j • (x s j - x s 0) :=
      funext fun s ↦ disagreementState_eq_sub_zero hM hM0 (x s)
    have h0 : (0 : Fin (r * n) → ℝ) = stackAgentsCLM r n 0 := rfl
    rw [heq, h0]
    refine ((stackAgentsCLM r n).continuous.tendsto 0).comp ?_
    rw [tendsto_pi_nhds]; intro a
    simp only [Pi.zero_apply]
    have hsum_tendsto : ∀ s : Finset (Fin (r + 1)),
        Tendsto (fun n' : ℝ ↦ ∑ j ∈ s, M⁻¹ a.succ j • (x n' j - x n' 0)) atTop (𝓝 0) := fun s ↦
      Finset.induction_on s (by simp) fun j s hj ih ↦ by
        simp_rw [Finset.sum_insert hj]
        simpa using ((hdiff j 0).const_smul (M⁻¹ a.succ j)).add ih
    exact hsum_tendsto Finset.univ

/-- **System-level Lemma 5** (`problem.tex` lines 30–33): under any invertible coordinate
matrix `M = [1, \bar{M}]` and sampling sequence `t`, the distributed feedback law solves the
asymptotic consensus problem if and only if the disagreement state `ξ(s)` of the switching
sampled-and-hold solution converges to `0` as `s → ∞` for every initial state `x₀`. -/
theorem solvesAsymptoticConsensus_iff_forall_disagreementState_tendsto_zero {r n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) :
    SolvesAsymptoticConsensus A B K W t ↔
      ∀ x₀ : Fin (r + 1) → Fin n → ℝ,
        Tendsto (fun s ↦ disagreementState M (switchingConsensusSolution A B K W t x₀ s))
          atTop (𝓝 0) := by
  refine ⟨fun hcons x₀ ↦ ?_, fun hξ x hx ↦ ?_⟩
  · exact (tendsto_disagreementState_zero_iff_consensus hM hM0 _).mpr
      (hcons _ (isSwitchingConsensusSolution_switchingConsensusSolution A B K W ht x₀))
  · refine (tendsto_disagreementState_zero_iff_consensus hM hM0 x).mp ?_
    refine (hξ (x (t 0))).congr' ?_
    filter_upwards [eventually_ge_atTop (t 0)] with s hs
    exact congrArg (disagreementState M)
      (isSwitchingConsensusSolution_eq_switchingConsensusSolution ht hx hs).symm

private noncomputable def oneKroneckerCLM (r n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin (r * n)) (Fin (r * n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ X).reindex finProdFinEquiv finProdFinEquiv
      map_add' := fun X Y ↦ by ext p q; simp [kroneckerMap_apply, mul_add]
      map_smul' := fun c X ↦ by ext p q; simp [kroneckerMap_apply, mul_left_comm] }

private theorem exp_smul_one_kronecker_reindex (r : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    discretizedStateMatrix
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) h =
      ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ discretizedStateMatrix A h).reindex
        finProdFinEquiv finProdFinEquiv := by
  have hpow : ∀ m : ℕ,
      (h • (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv)) ^ m =
        oneKroneckerCLM r n ((h • A) ^ m) := by
    intro m; induction m with
    | zero =>
      ext p q
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp [oneKroneckerCLM, Matrix.one_apply, Prod.ext_iff]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      ext p q
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [oneKroneckerCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i
        (fun x _ hxi ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun hix ↦ absurd hix hxi.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · simp [hij]
  rw [discretizedStateMatrix_def, discretizedStateMatrix_def,
    NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  simp_rw [hpow, ← (oneKroneckerCLM r n).map_smul]
  exact ((oneKroneckerCLM r n).map_tsum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • A))).symm

private theorem sampledClosedLoopMatrix_kron_eq {r n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Lbar : Matrix (Fin r) (Fin r) ℝ) (h : ℝ) :
    sampledClosedLoopMatrix
        (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) 1
        (-((Lbar ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)) h =
      (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ discretizedStateMatrix A h -
        Lbar ⊗ₖ (discretizedInputMatrix A B h * K)).reindex finProdFinEquiv finProdFinEquiv) := by
  have hint :
      (∫ τ in (0 : ℝ)..h,
          NormedSpace.exp
            (τ • (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv))) =
        oneKroneckerCLM r n (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) := by
    have heq :
        (fun τ : ℝ ↦
          NormedSpace.exp
            (τ • (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex
              finProdFinEquiv finProdFinEquiv))) =
          fun τ ↦ oneKroneckerCLM r n (NormedSpace.exp (τ • A)) :=
      funext fun τ ↦ exp_smul_one_kronecker_reindex r A τ
    rw [heq]
    exact (oneKroneckerCLM r n).intervalIntegral_comp_comm
      ((continuous_discretizedStateMatrix A).intervalIntegrable 0 h)
  rw [sampledClosedLoopMatrix_def, exp_smul_one_kronecker_reindex, discretizedInputMatrix_def,
    hint, Matrix.mul_one]
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [oneKroneckerCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.add_apply, Matrix.mul_apply, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.neg_apply, Matrix.sub_apply,
    discretizedInputMatrix_def]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_neg, Finset.sum_neg_distrib, ← Matrix.mul_apply, Matrix.mul_assoc]
  rw [Finset.sum_eq_single i
    (fun x _ hxi ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun hix ↦ absurd hix hxi.symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ← sub_eq_add_neg]
  congr 1
  simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous-time agreement-mode dynamics (`problem.tex` line 25): when `x` is a switching
consensus solution and `M = [1, \bar{M}]` is invertible, `z₁(s) = agreementState M (x s)`
satisfies `z₁'(s) = A z₁(s) - (\ell_k^T ⊗ BK) ξ(t_k)` on `[t_k, t_{k+1})`, where `\ell_k^T` is
the top-right row `(M⁻¹ * (W k).outLaplacian * M) 0 b.succ`. -/
theorem hasDerivWithinAt_agreementState {r n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {t : ℕ → ℝ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    {x : ℝ → Fin (r + 1) → Fin n → ℝ} (hx : IsSwitchingConsensusSolution A B K W t x)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    HasDerivWithinAt (fun s ↦ agreementState M (x s))
      (A *ᵥ agreementState M (x s) -
        ∑ b : Fin r, (M⁻¹ * (W k).outLaplacian * M) 0 b.succ •
          ((B * K) *ᵥ unstackAgents (disagreementState M (x (t k))) b))
      (Set.Ico (t k) (t (k + 1))) s := by
  have hval :
      agreementState M
          (fun i ↦ A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i) =
        A *ᵥ agreementState M (x s) -
          ∑ b : Fin r, (M⁻¹ * (W k).outLaplacian * M) 0 b.succ •
            ((B * K) *ᵥ unstackAgents (disagreementState M (x (t k))) b) := by
    rw [agreementState_def]
    simp only [smul_add, Finset.sum_add_distrib]
    have hA :
        (∑ j : Fin (r + 1), M⁻¹ 0 j • (A *ᵥ x s j)) = A *ᵥ agreementState M (x s) := by
      simp only [agreementState_def, mulVec_sum, mulVec_smul]
    have hcol0 : (M⁻¹ * (W k).outLaplacian * M) 0 0 = 0 :=
      (inv_mul_outLaplacian_mul_block hM0 (W k)).1 0
    have hBK :
        (∑ j : Fin (r + 1), M⁻¹ 0 j •
            (B *ᵥ distributedConsensusInput (W k) K (x (t k)) j)) =
          -(∑ b : Fin r, (M⁻¹ * (W k).outLaplacian * M) 0 b.succ •
            ((B * K) *ᵥ unstackAgents (disagreementState M (x (t k))) b)) := by
      have hstep1 :
          (∑ j : Fin (r + 1), M⁻¹ 0 j •
              (B *ᵥ distributedConsensusInput (W k) K (x (t k)) j)) =
            -(∑ j : Fin (r + 1), M⁻¹ 0 j •
              ∑ l : Fin (r + 1), (W k).outLaplacian j l • ((B * K) *ᵥ x (t k) l)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [distributedConsensusInput_def, sum_weight_smul_sub_eq_neg_outLaplacian, mulVec_neg,
          mulVec_neg, smul_neg]
        congr 1; ext c
        simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mul_apply]
        exact congrArg (M⁻¹ 0 j * ·)
          (sum_triple_assoc ((W k).outLaplacian j) B K (x (t k)) c).symm
      rw [hstep1]; congr 1; ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hrew :
          (∑ j : Fin (r + 1), M⁻¹ 0 j *
              ∑ l : Fin (r + 1), (W k).outLaplacian j l * ((B * K) *ᵥ x (t k) l) c) =
            ∑ q : Fin (r + 1), (M⁻¹ * (W k).outLaplacian * M) 0 q *
              ((B * K) *ᵥ ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c := by
        have hsub_l : ∀ l : Fin (r + 1),
            ((B * K) *ᵥ x (t k) l) c =
              ((B * K) *ᵥ ∑ q : Fin (r + 1), M l q • ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c :=
          fun l ↦ by rw [mul_inv_sum_smul_eq hM (x (t k)) l]
        let v : Fin (r + 1) → ℝ := fun q ↦
          ((B * K) *ᵥ ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c
        calc (∑ j : Fin (r + 1), M⁻¹ 0 j *
                ∑ l : Fin (r + 1), (W k).outLaplacian j l * ((B * K) *ᵥ x (t k) l) c)
            = ∑ j : Fin (r + 1), ∑ l : Fin (r + 1), ∑ q : Fin (r + 1),
                M⁻¹ 0 j * ((W k).outLaplacian j l * (M l q * v q)) := by
              simp_rw [hsub_l, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, Finset.mul_sum]
              rfl
          _ = ∑ p : (Fin (r + 1) × Fin (r + 1)) × Fin (r + 1),
                M⁻¹ 0 p.1.1 * ((W k).outLaplacian p.1.1 p.1.2 * (M p.1.2 p.2 * v p.2)) := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          _ = ∑ q : Fin (r + 1), (M⁻¹ * (W k).outLaplacian * M) 0 q * v q := by
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Fintype.sum_prod_type_right]
              simp only [Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew, Fin.sum_univ_succ, hcol0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrFun (congrArg _ ?_) c)
      ext d
      simp only [unstackAgents_apply, disagreementState_apply, Equiv.symm_apply_apply]
    rw [hA, hBK, sub_eq_add_neg]
  rw [← hval]
  refine (hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin n) (E' := fun _ ↦ ℝ)).mpr fun c ↦ ?_
  have hsum := HasDerivWithinAt.sum (𝕜 := ℝ) (F := ℝ) (s := Set.Ico (t k) (t (k + 1))) (x := s)
    (u := Finset.univ) (A := fun (j : Fin (r + 1)) (u : ℝ) ↦ M⁻¹ 0 j * x u j c)
    (A' := fun j : Fin (r + 1) ↦
      M⁻¹ 0 j * (A *ᵥ x s j + B *ᵥ distributedConsensusInput (W k) K (x (t k)) j) c)
    fun j _ ↦ ((hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin n) (E' := fun _ ↦ ℝ)).mp
      (hx.2 k s hs j) c).const_mul (M⁻¹ 0 j)
  convert hsum using 1
  · ext u; simp only [agreementState_apply, Finset.sum_apply]
  · simp only [agreementState_apply]

/-- Reduced disagreement dynamics (`problem.tex` line 26) and exact discrete-time sample
recurrence (`problem.tex` line 85): whenever `x` is a switching consensus solution and
`M = [1, \bar{M}]` is invertible, `ξ(s) = disagreementState M (x s)` is continuous on
`[t 0, ∞)`, satisfies `ξ'(s) = (I_r ⊗ A) ξ(s) - (\bar{L}_k ⊗ BK) ξ(t_k)` on each
`[t_k, t_{k+1})`, and advances at sampling instants via
`ξ(t_{k+1}) = (I_r ⊗ F(h_k) - \bar{L}_k ⊗ G(h_k) K) ξ(t_k)`. -/
theorem isSampledHoldSolution_disagreementState {r n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {t : ℕ → ℝ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    {x : ℝ → Fin (r + 1) → Fin n → ℝ} (hx : IsSwitchingConsensusSolution A B K W t x) :
    ContinuousOn (fun s ↦ disagreementState M (x s)) (Set.Ici (t 0)) ∧
      (∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
        HasDerivWithinAt (fun s ↦ disagreementState M (x s))
          ((((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
              disagreementState M (x s) -
            ((reducedLaplacian M (W k) ⊗ₖ (B * K)).reindex
                finProdFinEquiv finProdFinEquiv) *ᵥ
              disagreementState M (x (t k)))
          (Set.Ico (t k) (t (k + 1))) s) ∧
      ((∀ j : ℕ, t j ≤ t (j + 1)) → ∀ k : ℕ,
        disagreementState M (x (t (k + 1))) =
          (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ discretizedStateMatrix A (samplingStep t k) -
            reducedLaplacian M (W k) ⊗ₖ
              (discretizedInputMatrix A B (samplingStep t k) * K)).reindex
                finProdFinEquiv finProdFinEquiv) *ᵥ
            disagreementState M (x (t k))) := by
  let projCLM : (Fin (r + 1) → Fin n → ℝ) →L[ℝ] (Fin (r * n) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := disagreementState M
        map_add' := fun _ _ ↦ by ext p; simp [disagreementState_apply, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext p; simp [disagreementState_apply, Finset.mul_sum, mul_left_comm] }
  have hcont : ContinuousOn (fun s ↦ disagreementState M (x s)) (Set.Ici (t 0)) :=
    projCLM.continuous.comp_continuousOn hx.1
  have hode : ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
      HasDerivWithinAt (fun s ↦ disagreementState M (x s))
        ((((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
            disagreementState M (x s) -
          ((reducedLaplacian M (W k) ⊗ₖ (B * K)).reindex
              finProdFinEquiv finProdFinEquiv) *ᵥ
            disagreementState M (x (t k)))
        (Set.Ico (t k) (t (k + 1))) s := by
    intro k s hs
    have hval :
        disagreementState M
            (fun i ↦ A *ᵥ x s i + B *ᵥ distributedConsensusInput (W k) K (x (t k)) i) =
          ((((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
              disagreementState M (x s) -
            ((reducedLaplacian M (W k) ⊗ₖ (B * K)).reindex
                finProdFinEquiv finProdFinEquiv) *ᵥ
              disagreementState M (x (t k))) := by
      rw [disagreementState_def, disagreementState_def, disagreementState_def,
        kronecker_reindex_mulVec_stackAgents, kronecker_reindex_mulVec_stackAgents,
        ← stackAgents_sub]
      congr 1; ext a : 1
      have hA :
          (∑ j : Fin (r + 1), M⁻¹ a.succ j • (A *ᵥ x s j)) =
            ∑ b : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) a b •
              (A *ᵥ ∑ j : Fin (r + 1), M⁻¹ b.succ j • x s j) := by
        simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, mulVec_sum, mulVec_smul]
      have hcol0 : (M⁻¹ * (W k).outLaplacian * M) a.succ 0 = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hL1 : ((W k).outLaplacian * M) j 0 = 0 := by
          simpa [Matrix.mul_apply, mulVec, dotProduct, hM0] using
            congrFun ((W k).outLaplacian_mulVec_const 1) j
        rw [hL1, mul_zero]
      have hBK :
          (∑ j : Fin (r + 1), M⁻¹ a.succ j •
              (B *ᵥ distributedConsensusInput (W k) K (x (t k)) j)) =
            -(∑ b : Fin r, reducedLaplacian M (W k) a b •
              ((B * K) *ᵥ ∑ j : Fin (r + 1), M⁻¹ b.succ j • x (t k) j)) := by
        have hstep1 :
            (∑ j : Fin (r + 1), M⁻¹ a.succ j •
                (B *ᵥ distributedConsensusInput (W k) K (x (t k)) j)) =
              -(∑ j : Fin (r + 1), M⁻¹ a.succ j •
                ∑ l : Fin (r + 1), (W k).outLaplacian j l • ((B * K) *ᵥ x (t k) l)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [distributedConsensusInput_def, sum_weight_smul_sub_eq_neg_outLaplacian, mulVec_neg,
            mulVec_neg, smul_neg]
          congr 1; ext c
          simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mul_apply]
          exact congrArg (M⁻¹ a.succ j * ·)
            (sum_triple_assoc ((W k).outLaplacian j) B K (x (t k)) c).symm
        rw [hstep1]; congr 1; ext c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hrew :
            (∑ j : Fin (r + 1), M⁻¹ a.succ j *
                ∑ l : Fin (r + 1), (W k).outLaplacian j l * ((B * K) *ᵥ x (t k) l) c) =
              ∑ q : Fin (r + 1), (M⁻¹ * (W k).outLaplacian * M) a.succ q *
                ((B * K) *ᵥ ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c := by
          have hsub_l : ∀ l : Fin (r + 1),
              ((B * K) *ᵥ x (t k) l) c =
                ((B * K) *ᵥ ∑ q : Fin (r + 1), M l q • ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c :=
            fun l ↦ by rw [mul_inv_sum_smul_eq hM (x (t k)) l]
          let v : Fin (r + 1) → ℝ := fun q ↦
            ((B * K) *ᵥ ∑ m : Fin (r + 1), M⁻¹ q m • x (t k) m) c
          calc (∑ j : Fin (r + 1), M⁻¹ a.succ j *
                  ∑ l : Fin (r + 1), (W k).outLaplacian j l * ((B * K) *ᵥ x (t k) l) c)
              = ∑ j : Fin (r + 1), ∑ l : Fin (r + 1), ∑ q : Fin (r + 1),
                  M⁻¹ a.succ j * ((W k).outLaplacian j l * (M l q * v q)) := by
                simp_rw [hsub_l, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
                  smul_eq_mul, Finset.mul_sum]
                rfl
            _ = ∑ p : (Fin (r + 1) × Fin (r + 1)) × Fin (r + 1),
                  M⁻¹ a.succ p.1.1 * ((W k).outLaplacian p.1.1 p.1.2 * (M p.1.2 p.2 * v p.2)) := by
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            _ = ∑ q : Fin (r + 1), (M⁻¹ * (W k).outLaplacian * M) a.succ q * v q := by
                rw [Fintype.sum_prod_type_right]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [Fintype.sum_prod_type_right]
                simp only [Matrix.mul_apply, Finset.sum_mul]
                exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, Fin.sum_univ_succ, hcol0, zero_mul, zero_add]; rfl
      dsimp only [Pi.sub_apply]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [hA, hBK, sub_eq_add_neg]
    rw [← hval]
    refine (hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin (r * n)) (E' := fun _ ↦ ℝ)).mpr fun p ↦ ?_
    obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective p
    have hsum := HasDerivWithinAt.sum (𝕜 := ℝ) (F := ℝ) (s := Set.Ico (t k) (t (k + 1))) (x := s)
      (u := Finset.univ) (A := fun (j : Fin (r + 1)) (u : ℝ) ↦ M⁻¹ a.succ j * x u j c)
      (A' := fun j : Fin (r + 1) ↦
        M⁻¹ a.succ j * (A *ᵥ x s j + B *ᵥ distributedConsensusInput (W k) K (x (t k)) j) c)
      fun j _ ↦ ((hasDerivWithinAt_pi (𝕜 := ℝ) (ι := Fin n) (E' := fun _ ↦ ℝ)).mp
        (hx.2 k s hs j) c).const_mul (M⁻¹ a.succ j)
    convert hsum using 1
    · ext u
      simp only [disagreementState_apply, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    · simp only [disagreementState_apply, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
  refine ⟨hcont, hode, fun ht k ↦ ?_⟩
  have ht0 : t 0 ≤ t k := by
    clear hode hx hcont
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (ht k)
  have hcont_Icc :
      ContinuousOn (fun u ↦ disagreementState M (x u)) (Set.Icc (t k) (t (k + 1))) :=
    hcont.mono fun _ hu ↦ ht0.trans hu.1
  have hrew : ∀ s ∈ Set.Ico (t k) (t (k + 1)),
      HasDerivWithinAt (fun u ↦ disagreementState M (x u))
        ((((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) *ᵥ
            disagreementState M (x s) +
          (-((reducedLaplacian M (W k) ⊗ₖ (B * K)).reindex finProdFinEquiv finProdFinEquiv)) *ᵥ
            disagreementState M (x (t k)))
        (Set.Ico (t k) (t (k + 1))) s := fun s hs ↦ by
    have h1 := hode k s hs; rwa [sub_eq_add_neg, ← neg_mulVec] at h1
  rw [interval_ode_eq_sampledClosedLoopMatrix _ _ (ht k) hcont_Icc hrew
      (Set.right_mem_Icc.mpr (ht k)),
    sampledClosedLoopMatrix_kron_eq, samplingStep_apply]

/-- Reindexing a square matrix along an equivalence preserves the `L²` operator norm. -/
theorem l2_opNorm_reindex_equiv {ι₁ ι₂ 𝕜 : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜] (e : ι₁ ≃ ι₂) (Z : Matrix ι₁ ι₁ 𝕜) :
    ‖Z.reindex e e‖ = ‖Z‖ := by
  let U : EuclideanSpace 𝕜 ι₂ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι₁ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e.symm
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hcomp : Matrix.toEuclideanLin (Z.reindex e e) x =
        U.symm (Matrix.toEuclideanLin Z (U x)) := by
      ext j
      simp only [U, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        toLpLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
      have hsc := e.sum_comp fun k : ι₂ ↦ Z (e.symm j) (e.symm k) * x.ofLp k
      simpa only [e.symm_apply_apply] using hsc.symm
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [hcomp, U.symm.norm_map]
    exact ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Z)).le_opNorm (U x)).trans_eq
      (by rw [U.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hcomp : Matrix.toEuclideanLin Z y =
        U (Matrix.toEuclideanLin (Z.reindex e e) (U.symm y)) := by
      ext i
      simp only [U, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        toLpLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
      have hsc := e.sum_comp fun k : ι₂ ↦ Z i (e.symm k) * y.ofLp (e.symm k)
      simpa only [e.symm_apply_apply] using hsc
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [hcomp, U.norm_map]
    exact ((LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (Z.reindex e e))).le_opNorm (U.symm y)).trans_eq
      (by rw [U.symm.norm_map])

private theorem l2_opNorm_kronecker_sub_reindex_le {r n : ℕ} [NeZero r]
    (L : Matrix (Fin r) (Fin r) ℝ) (F X : Matrix (Fin n) (Fin n) ℝ) :
    ‖((1 ⊗ₖ F - L ⊗ₖ X).reindex finProdFinEquiv finProdFinEquiv)‖ ≤
      ‖F‖ + (r : ℝ) * ‖L‖ * ‖X‖ := by
  rw [l2_opNorm_reindex_equiv]
  refine (l2_opNorm_block_le (1 ⊗ₖ F - L ⊗ₖ X)).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  have hblk : ∀ p q : Fin r,
      ‖blockEntry (1 ⊗ₖ F - L ⊗ₖ X) p q‖ ≤ (if p = q then ‖F‖ else 0) + ‖L‖ * ‖X‖ := by
    intro p q
    have heq : blockEntry (1 ⊗ₖ F - L ⊗ₖ X) p q = (if p = q then F else 0) - L p q • X := by
      ext a b
      by_cases hpq : p = q <;> simp [blockEntry_apply, kroneckerMap_apply, hpq]
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add (by split_ifs <;> simp) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_l2_opNorm L p q) (norm_nonneg X)
  have hrow : ∑ q : Fin r, ‖blockEntry (1 ⊗ₖ F - L ⊗ₖ X) i q‖ ≤ ‖F‖ + (r : ℝ) * ‖L‖ * ‖X‖ :=
    (Finset.sum_le_sum fun q _ ↦ hblk i q).trans_eq
      (by simp [Finset.sum_add_distrib, Finset.sum_ite_eq, mul_assoc])
  have hcol : ∑ p : Fin r, ‖blockEntry (1 ⊗ₖ F - L ⊗ₖ X) p i‖ ≤ ‖F‖ + (r : ℝ) * ‖L‖ * ‖X‖ :=
    (Finset.sum_le_sum fun p _ ↦ hblk p i).trans_eq
      (by simp [Finset.sum_add_distrib, Finset.sum_ite_eq', mul_assoc])
  exact max_le hrow hcol

/-- Continuous-time inter-sample convergence of the disagreement state `ξ(s)` from discrete
convergence `ξ(t_k) → 0` when `‖reducedLaplacian M (W k)‖` is uniformly bounded. -/
theorem tendsto_disagreementState_continuous_of_samples {r n m : ℕ} [NeZero r]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {t : ℕ → ℝ} {hbar : ℝ}
    (ht : IsSamplingSequence t hbar)
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    {C_L : ℝ} (hCL : ∀ k : ℕ, ‖reducedLaplacian M (W k)‖ ≤ C_L)
    {x : ℝ → Fin (r + 1) → Fin n → ℝ} (hx : IsSwitchingConsensusSolution A B K W t x)
    (hsamples : Tendsto (fun k ↦ disagreementState M (x (t k))) atTop (𝓝 0)) :
    Tendsto (fun s ↦ disagreementState M (x s)) atTop (𝓝 0) := by
  classical
  let A_kron : Matrix (Fin (r * n)) (Fin (r * n)) ℝ :=
    (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv)
  let phiMat : ℕ → ℝ → Matrix (Fin (r * n)) (Fin (r * n)) ℝ := fun k τ ↦
    (((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ discretizedStateMatrix A τ -
      reducedLaplacian M (W k) ⊗ₖ (discretizedInputMatrix A B τ * K)).reindex
        finProdFinEquiv finProdFinEquiv)
  obtain ⟨M_F, _, hMF⟩ :=
    exists_opNorm_sampledClosedLoopMatrix_le A (0 : Matrix (Fin n) (Fin 1) ℝ) 0 hbar
  obtain ⟨M_G, _, hMG⟩ := exists_opNorm_sampledClosedLoopMatrix_le A B K hbar
  let M_tot : ℝ := M_F + (r : ℝ) * max C_L 0 * (M_F + M_G)
  have hphi_bound : ∀ k : ℕ, ∀ τ ∈ Set.Icc 0 hbar, ‖phiMat k τ‖ ≤ M_tot := fun k τ hτ ↦ by
    have hF_le : ‖discretizedStateMatrix A τ‖ ≤ M_F := by
      simpa [sampledClosedLoopMatrix_def] using hMF τ hτ
    have hGK_le : ‖discretizedInputMatrix A B τ * K‖ ≤ M_F + M_G := by
      calc ‖discretizedInputMatrix A B τ * K‖
          = ‖(discretizedStateMatrix A τ + discretizedInputMatrix A B τ * K) -
              discretizedStateMatrix A τ‖ := by congr 1; abel
        _ ≤ ‖discretizedStateMatrix A τ + discretizedInputMatrix A B τ * K‖ +
              ‖discretizedStateMatrix A τ‖ := norm_sub_le _ _
        _ ≤ M_G + M_F := add_le_add (hMG τ hτ) hF_le
        _ = M_F + M_G := add_comm _ _
    refine (l2_opNorm_kronecker_sub_reindex_le _ _ _).trans (add_le_add hF_le ?_)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hCL k).trans (le_max_left C_L 0)) (Nat.cast_nonneg r))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hGK_le (by positivity))
  let idx : ℝ → ℕ := fun s ↦
    if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then Classical.choose h else 0
  have hidx : ∀ s ≥ 0, s ∈ Set.Icc (t (idx s)) (t (idx s + 1)) := fun s hs ↦ by
    have hex := exists_mem_Icc_of_isSamplingSequence ht hs
    have hid : idx s = Classical.choose hex := by
      simp only [idx, dite_eq_left_of_eq_true (eq_true hex)]
    rw [hid]; exact Classical.choose_spec hex
  let ν : (Fin (r * n) → ℝ) → ℝ := fun v ↦ ‖WithLp.toLp 2 v‖
  have hν : Matrix.IsVectorNorm ℝ ν := Matrix.isVectorNorm_lp ℝ 2
  rw [tendsto_zero_iff_vectorNorm_tendsto_zero hν]
  have hsamples_norm := (tendsto_zero_iff_vectorNorm_tendsto_zero hν).mp hsamples
  have hbound_tendsto :
      Tendsto (fun s ↦ M_tot * ν (disagreementState M (x (t (idx s))))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (hsamples_norm.comp (tendsto_index_atTop_of_isSamplingSequence ht hidx))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Eventually.of_forall fun _ ↦ hν.nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs0
  have hsk := hidx s hs0
  have ht0_le : t 0 ≤ t (idx s) := le_of_isSamplingSequence ht (Nat.zero_le (idx s))
  have hk_le := le_of_isSamplingSequence ht (Nat.le_succ (idx s))
  have hh_mem : s - t (idx s) ∈ Set.Icc 0 hbar := by
    refine ⟨sub_nonneg.mpr hsk.1, ?_⟩
    have hlt := samplingStep_lt ht (idx s)
    rw [samplingStep_apply] at hlt
    linarith [hsk.2]
  have hsol_d := isSampledHoldSolution_disagreementState hM hM0 hx
  have hcont_Icc :
      ContinuousOn (fun v ↦ disagreementState M (x v))
        (Set.Icc (t (idx s)) (t (idx s + 1))) :=
    hsol_d.1.mono fun _ hv ↦ ht0_le.trans hv.1
  have hode := hsol_d.2.1 (idx s)
  have hrew : ∀ u ∈ Set.Ico (t (idx s)) (t (idx s + 1)),
      HasDerivWithinAt (fun v ↦ disagreementState M (x v))
        (A_kron *ᵥ disagreementState M (x u) +
          (-((reducedLaplacian M (W (idx s)) ⊗ₖ (B * K)).reindex
              finProdFinEquiv finProdFinEquiv)) *ᵥ
            disagreementState M (x (t (idx s))))
        (Set.Ico (t (idx s)) (t (idx s + 1))) u := fun u hu ↦ by
    have h1 := hode u hu; rwa [sub_eq_add_neg, ← neg_mulVec] at h1
  rw [interval_ode_eq_sampledClosedLoopMatrix _ _ hk_le hcont_Icc hrew hsk,
    sampledClosedLoopMatrix_kron_eq]
  calc ν (phiMat (idx s) (s - t (idx s)) *ᵥ disagreementState M (x (t (idx s))))
      ≤ ‖phiMat (idx s) (s - t (idx s))‖ * ν (disagreementState M (x (t (idx s)))) := by
        simpa [ν] using (phiMat (idx s) (s - t (idx s))).l2_opNorm_mulVec
          (WithLp.toLp 2 (disagreementState M (x (t (idx s)))))
    _ ≤ M_tot * ν (disagreementState M (x (t (idx s)))) :=
        mul_le_mul_of_nonneg_right (hphi_bound (idx s) _ hh_mem) (hν.nonneg _)

end DisagreementDecomposition

end Papers.arxiv_2212_02922
end
