module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "The uniform measure for quantum
   walk on hypercube: A quantum Bernoulli noises approach", arXiv:2211.07948 (arXiv:2211.07948v1),
   https://arxiv.org/abs/2211.07948, DOI: https://doi.org/10.1063/5.0070451. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.QuantumBernoulli.FiniteHorizon
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2211_07948.CoinSystem
public import Papers.arxiv_2211_07948.Hypercube

/-!
# Quantum Walk Model on Power-Set Hypercubes

Formalization under standard Lean axioms of Subsection 3.3 (*Definition of the quantum walk model*,
lines 395–521 of `main.tex`) of Ce Wang, *The uniform measure for
quantum walk on hypercube: A quantum Bernoulli noises approach*, `arXiv:2211.07948v1`.

Given any inhomogeneous Bernoulli parameter sequence `p : ℕ → ℝ` with `0 < p m < 1` and horizon
`n : ℕ`, the `2 ^ (n + 1)`-dimensional finite-horizon position subspace
`ProbabilityTheory.bernoulliSubspace p hp n` of `Lp ℂ 2 (bernoulliNoiseMeasure p hp)` carries the
canonical chaos orthonormal basis `ProbabilityTheory.bernoulliSubspaceBasis p hp n` indexed by
vertices `↥((Finset.Iic n).powerset)` of `powersetHypercubeGraph n`. We prove the shift-operator
characterization of hypercube adjacency, establish the vertex-toggle action of the restricted shift
operators `ProbabilityTheory.bernoulliSubspaceShift`, define the discrete-time quantum walk
evolution operator `quantumWalkEvolution` on the Hilbert tensor product
`↥(bernoulliSubspace p hp n) ⊗[ℂ] K`, prove its unitarity for any coin operator system on a
finite-dimensional coin space `K`, and develop the time-`t` walk states `quantumWalkState` and
vertex detection probabilities `walkPositionProb` together with concrete intended-domain benchmarks
on `coordProjCoin`.

Although Subsection 3.3 states a standing dimension lower bound $\dim \mathcal{K} \ge n + 1$ for
the finite-dimensional coin space $\mathcal{K}$, none of the definitions or proofs in
Subsection 3.3 use that lower bound; our theorems hold for any finite-dimensional complex Hilbert
space `K` (and for arbitrary inner product spaces where completeness/finite-dimensionality is not
needed).

## Main declarations

* `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_iff_existsUnique_bernoulliShift`,
  `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_iff_existsUnique_bernoulliSubspaceShift`:
  two vertices `σ, τ` in `powersetHypercubeGraph n` are adjacent if and only if there exists a
  unique coordinate `k` in `{0, …, n}` whose Bernoulli shift `∂_k^* + ∂_k` maps `Z_σ` to `Z_τ`.
* `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle`,
  `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_bernoulliSubspaceBasis_of_mem`,
  `Papers.«arxiv-2211.07948».bernoulliSubspaceShift_bernoulliSubspaceBasis_of_notMem`,
  `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_of_bernoulliSubspaceShift_eq`:
  explicit deletion/insertion shift formulas on `bernoulliSubspaceBasis` and adjacency of shifted
  vertices.
* `Papers.«arxiv-2211.07948».quantumWalkEvolution`,
  `Papers.«arxiv-2211.07948».star_quantumWalkEvolution`,
  `Papers.«arxiv-2211.07948».quantumWalkEvolution_mem_unitary`,
  `Papers.«arxiv-2211.07948».quantumWalkEvolution_pow_mem_unitary`:
  the evolution operator `W_C = ∑ k, (∂_k^* + ∂_k) ⊗ C_k` on
  `↥(bernoulliSubspace p hp n) ⊗[ℂ] K` and its unitarity when `C` is a coin operator system.
* `Papers.«arxiv-2211.07948».quantumWalkState`,
  `Papers.«arxiv-2211.07948».norm_quantumWalkState`,
  `Papers.«arxiv-2211.07948».walkPositionProb`,
  `Papers.«arxiv-2211.07948».walkPositionProb_nonneg`,
  `Papers.«arxiv-2211.07948».sum_walkPositionProb`,
  `Papers.«arxiv-2211.07948».sum_walkPositionProb_eq_one`:
  time-`t` walk states `Φ_t = W_C^t Φ_0`, norm preservation, vertex probabilities `P_t(σ | Φ_0)`,
  and probability normalization.
* `Papers.«arxiv-2211.07948».quantumWalkEvolution_coordProjCoin_mem_unitary`,
  `Papers.«arxiv-2211.07948».walkPositionProb_coordProjCoin_zero`,
  `Papers.«arxiv-2211.07948».walkPositionProb_coordProjCoin_one`:
  intended-domain non-vacuity and deterministic edge-shift benchmarks on `coordProjCoin`.

## Source correspondence

* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.3 (lines 395–521):
  * Position space $\mathfrak{h}_n$ and invariance (lines 403–415):
    `ProbabilityTheory.bernoulliSubspace`, `ProbabilityTheory.bernoulliSubspaceBasis`,
    `ProbabilityTheory.finrank_bernoulliSubspace`, `ProbabilityTheory.isClosed_bernoulliSubspace`,
    `ProbabilityTheory.bernoulliAnnihil_mem_bernoulliSubspace`,
    `ProbabilityTheory.bernoulliCreate_mem_bernoulliSubspace`,
    `ProbabilityTheory.bernoulliSubspaceShift`, `ProbabilityTheory.bernoulliSubspaceShift_eq_add`.
  * Shift-adjacency characterization (Theorem 3.6, lines 417–441):
    `powersetHypercubeGraph_adj_iff_existsUnique_bernoulliShift`,
    `powersetHypercubeGraph_adj_iff_existsUnique_bernoulliSubspaceShift`.
  * Shift action remark (Remark 3.1, lines 443–456):
    `bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle`,
    `bernoulliSubspaceShift_bernoulliSubspaceBasis_of_mem`,
    `bernoulliSubspaceShift_bernoulliSubspaceBasis_of_notMem`,
    `powersetHypercubeGraph_adj_of_bernoulliSubspaceShift_eq`.
  * Unitary evolution operator (Theorem 3.7, Eq. (3.12), lines 462–485):
    `quantumWalkEvolution`, `quantumWalkEvolution_def`, `quantumWalkEvolution_tmul`,
    `star_quantumWalkEvolution`, `quantumWalkEvolution_mem_unitary`,
    `quantumWalkEvolution_pow_mem_unitary`.
  * Quantum walk model and vertex probability (Definition 3.4, lines 492–510):
    `quantumWalkState`, `quantumWalkState_def`, `quantumWalkState_zero`, `quantumWalkState_succ`,
    `norm_quantumWalkState`, `walkPositionProb`, `walkPositionProb_def`, `walkPositionProb_nonneg`,
    `sum_walkPositionProb`, `sum_walkPositionProb_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_07948

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped TensorProduct ENNReal Function

/-- Every finite-dimensional complex inner product space is complete. Scoped to
`Papers.«arxiv-2211.07948»` at low priority so existing `CompleteSpace` instances resolve first
while abstract finite-dimensional coin spaces `K` and finite-horizon tensor spaces
`↥(bernoulliSubspace p hp n) ⊗[ℂ] K` synthesize completeness automatically from
`[FiniteDimensional ℂ K]`. -/
scoped instance (priority := 100) instCompleteSpaceOfFiniteDimensionalComplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-! ### Shift characterization of hypercube adjacency -/

section ShiftAdjacency

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

private lemma bernoulliShift_bernoulliChaosLp_eq_iff (k : ℕ) (σ τ : Finset ℕ) :
    bernoulliShift p hp k (bernoulliChaosLp p hp σ) = bernoulliChaosLp p hp τ ↔
      (k ∈ σ ∧ σ \ {k} = τ) ∨ (k ∉ σ ∧ σ ∪ {k} = τ) := by
  rw [bernoulliShift_bernoulliChaosLp, (injective_bernoulliChaosLp p hp).eq_iff]
  by_cases hk : k ∈ σ
  · simp only [hk, not_true_eq_false, true_and, false_and, or_false]
    constructor <;> intro h <;> rw [← h] <;> ext x <;>
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_sdiff]
    · by_cases hxk : x = k
      · subst hxk; simp [hk]
      · tauto
    · by_cases hxk : x = k
      · subst hxk; simp [hk]
      · tauto
  · simp only [hk, not_false_eq_true, false_and, true_and, false_or]
    constructor <;> intro h <;> rw [← h] <;> ext x <;>
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_union]
    · by_cases hxk : x = k
      · subst hxk; simp [hk]
      · tauto
    · by_cases hxk : x = k
      · subst hxk; simp [hk]
      · tauto

/-- Two vertices `σ` and `τ` in `powersetHypercubeGraph n` are adjacent if and only if there exists
a unique coordinate `k ∈ Finset.Iic n` whose Bernoulli shift operator
`bernoulliShift p hp k = bernoulliCreate p hp k + bernoulliAnnihil p hp k` maps
`bernoulliChaosLp p hp σ` to `bernoulliChaosLp p hp τ`. -/
theorem powersetHypercubeGraph_adj_iff_existsUnique_bernoulliShift
    (σ τ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).Adj σ τ ↔
      ∃! k : ℕ, k ∈ Finset.Iic n ∧
        bernoulliShift p hp k (bernoulliChaosLp p hp (σ : Finset ℕ)) =
          bernoulliChaosLp p hp (τ : Finset ℕ) := by
  rw [powersetHypercubeGraph_adj_iff_existsUnique]
  simp_rw [bernoulliShift_bernoulliChaosLp_eq_iff p hp _ (σ : Finset ℕ) (τ : Finset ℕ)]

/-- On the finite-horizon basis `bernoulliSubspaceBasis p hp n`, the restricted shift operator
`bernoulliSubspaceShift p hp n k` acts by toggling coordinate `k` via `powersetToggle`. -/
theorem bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle
    (k : Fin (n + 1)) (σ : ↥((Finset.Iic n).powerset)) :
    bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
      bernoulliSubspaceBasis p hp n (powersetToggle σ k) := by
  rw [bernoulliSubspaceShift_bernoulliSubspaceBasis]
  congr 1
  exact Subtype.ext (coe_powersetToggle_eq_symmDiff σ k).symm

/-- Two vertices `σ` and `τ` in `powersetHypercubeGraph n` are adjacent if and only if there exists
a unique coordinate `k : Fin (n + 1)` whose restricted shift operator
`bernoulliSubspaceShift p hp n k` maps `bernoulliSubspaceBasis p hp n σ` to
`bernoulliSubspaceBasis p hp n τ`. -/
theorem powersetHypercubeGraph_adj_iff_existsUnique_bernoulliSubspaceShift
    (σ τ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).Adj σ τ ↔
      ∃! k : Fin (n + 1),
        bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
          bernoulliSubspaceBasis p hp n τ := by
  have hinj : Function.Injective (bernoulliSubspaceBasis p hp n) := fun a b h ↦
    (bernoulliSubspaceBasis p hp n).toBasis.injective (by simpa using h)
  simp_rw [bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle, hinj.eq_iff]
  rw [powersetHypercubeGraph_adj_iff_exists_powersetToggle]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk, fun j hj ↦ powersetToggle_right_injective σ (hj.trans hk.symm)⟩,
    fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩

/-- When `(k : ℕ) ∈ σ`, `bernoulliSubspaceShift p hp n k` maps `bernoulliSubspaceBasis p hp n σ`
to the basis vector of the adjacent deletion vertex `σ \ {↑k}`. -/
theorem bernoulliSubspaceShift_bernoulliSubspaceBasis_of_mem
    {k : Fin (n + 1)} {σ : ↥((Finset.Iic n).powerset)} (hk : (k : ℕ) ∈ (σ : Finset ℕ)) :
    bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
      bernoulliSubspaceBasis p hp n
        ⟨(σ : Finset ℕ) \ {(k : ℕ)},
          Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.2))⟩ := by
  rw [bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle]
  congr 1
  exact Subtype.ext (coe_powersetToggle_of_mem σ hk)

/-- When `(k : ℕ) ∉ σ`, `bernoulliSubspaceShift p hp n k` maps `bernoulliSubspaceBasis p hp n σ`
to the basis vector of the adjacent insertion vertex `σ ∪ {↑k}`. -/
theorem bernoulliSubspaceShift_bernoulliSubspaceBasis_of_notMem
    {k : Fin (n + 1)} {σ : ↥((Finset.Iic n).powerset)} (hk : (k : ℕ) ∉ (σ : Finset ℕ)) :
    bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
      bernoulliSubspaceBasis p hp n
        ⟨(σ : Finset ℕ) ∪ {(k : ℕ)},
          Finset.mem_powerset.mpr
            (Finset.union_subset (Finset.mem_powerset.mp σ.2)
              (Finset.singleton_subset_iff.mpr
                (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt))))⟩ := by
  rw [bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle]
  congr 1
  exact Subtype.ext (coe_powersetToggle_of_notMem σ hk)

/-- Whenever `bernoulliSubspaceShift p hp n k` maps `bernoulliSubspaceBasis p hp n σ` to
`bernoulliSubspaceBasis p hp n τ`, the vertices `σ` and `τ` are adjacent in
`powersetHypercubeGraph n`. -/
theorem powersetHypercubeGraph_adj_of_bernoulliSubspaceShift_eq
    {k : Fin (n + 1)} {σ τ : ↥((Finset.Iic n).powerset)}
    (h : bernoulliSubspaceShift p hp n k (bernoulliSubspaceBasis p hp n σ) =
      bernoulliSubspaceBasis p hp n τ) :
    (powersetHypercubeGraph n).Adj σ τ := by
  rw [bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle] at h
  exact (bernoulliSubspaceBasis p hp n).toBasis.injective h ▸
    powersetHypercubeGraph_adj_powersetToggle σ k

end ShiftAdjacency

/-! ### Quantum walk evolution operator, unitarity, states, and position probabilities -/

section WalkEvolutionAndModel

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

section GeneralCoinSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The quantum walk evolution operator `W_C = ∑ k : Fin (n + 1), (∂_k^* + ∂_k) ⊗ C_k` on the
tensor state space `↥(bernoulliSubspace p hp n) ⊗[ℂ] K` associated to an operator family
`C : Fin (n + 1) → K →L[ℂ] K`. -/
def quantumWalkEvolution (C : Fin (n + 1) → K →L[ℂ] K) :
    (↥(bernoulliSubspace p hp n) ⊗[ℂ] K) →L[ℂ] (↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :=
  ∑ k : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n k) (C k)

/-- Definitional expansion of `quantumWalkEvolution`. -/
theorem quantumWalkEvolution_def (C : Fin (n + 1) → K →L[ℂ] K) :
    quantumWalkEvolution p hp n C =
      ∑ k : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n k) (C k) := by
  rfl

/-- Action of `quantumWalkEvolution p hp n C` on a pure tensor `x ⊗ₜ[ℂ] v`. -/
@[simp, grind =]
theorem quantumWalkEvolution_tmul (C : Fin (n + 1) → K →L[ℂ] K)
    (x : ↥(bernoulliSubspace p hp n)) (v : K) :
    quantumWalkEvolution p hp n C (x ⊗ₜ[ℂ] v) =
      ∑ k : Fin (n + 1), (bernoulliSubspaceShift p hp n k x) ⊗ₜ[ℂ] (C k v) := by
  rw [quantumWalkEvolution_def, sum_apply]
  rfl

/-- The time-`t` quantum walk state `Φ_t = W_C ^ t Φ₀` starting from initial state `Φ₀`. -/
def quantumWalkState (C : Fin (n + 1) → K →L[ℂ] K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) :
    ↥(bernoulliSubspace p hp n) ⊗[ℂ] K :=
  ((quantumWalkEvolution p hp n C) ^ t) Φ₀

/-- Definitional expansion of `quantumWalkState`. -/
theorem quantumWalkState_def (C : Fin (n + 1) → K →L[ℂ] K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) :
    quantumWalkState p hp n C Φ₀ t = ((quantumWalkEvolution p hp n C) ^ t) Φ₀ := by
  rfl

/-- At `t = 0`, `quantumWalkState` equals the initial state `Φ₀`. -/
@[simp, grind =]
theorem quantumWalkState_zero (C : Fin (n + 1) → K →L[ℂ] K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :
    quantumWalkState p hp n C Φ₀ 0 = Φ₀ := by
  simp [quantumWalkState_def]

/-- Discrete-time evolution recursion `Φ_{t + 1} = W_C Φ_t`. -/
@[simp, grind =]
theorem quantumWalkState_succ (C : Fin (n + 1) → K →L[ℂ] K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) :
    quantumWalkState p hp n C Φ₀ (t + 1) =
      quantumWalkEvolution p hp n C (quantumWalkState p hp n C Φ₀ t) := by
  rw [quantumWalkState_def, quantumWalkState_def, pow_succ', mul_apply_eq_comp]

/-- The probability `P_t(σ | Φ₀) = ∑ j, ‖⟪Z_σ ⊗ e_j, Φ_t⟫‖ ^ 2` of finding the quantum walker at
vertex `σ : ↥((Finset.Iic n).powerset)` at discrete time `t : ℕ`, given initial state `Φ₀` and a
finite orthonormal basis `e` of the coin space `K`. -/
def walkPositionProb (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) : ℝ :=
  ∑ j : ι,
    ‖inner ℂ (bernoulliSubspaceBasis p hp n σ ⊗ₜ[ℂ] e j) (quantumWalkState p hp n C Φ₀ t)‖ ^ 2

/-- Definitional expansion of `walkPositionProb`. -/
theorem walkPositionProb_def (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProb p hp n C e Φ₀ t σ =
      ∑ j : ι, ‖inner ℂ (bernoulliSubspaceBasis p hp n σ ⊗ₜ[ℂ] e j)
        (quantumWalkState p hp n C Φ₀ t)‖ ^ 2 := by
  rfl

/-- Every vertex detection probability `walkPositionProb p hp n C e Φ₀ t σ` is nonnegative. -/
theorem walkPositionProb_nonneg (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    0 ≤ walkPositionProb p hp n C e Φ₀ t σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Summing `walkPositionProb p hp n C e Φ₀ t σ` over all vertices `σ` of
`↥((Finset.Iic n).powerset)` yields `‖quantumWalkState p hp n C Φ₀ t‖ ^ 2`. -/
theorem sum_walkPositionProb (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) :
    (∑ σ : ↥((Finset.Iic n).powerset), walkPositionProb p hp n C e Φ₀ t σ) =
      ‖quantumWalkState p hp n C Φ₀ t‖ ^ 2 := by
  rw [← ((bernoulliSubspaceBasis p hp n).tensorProduct e).sum_sq_norm_inner_right
    (quantumWalkState p hp n C Φ₀ t), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [walkPositionProb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.tensorProduct_apply]

private lemma sum_mapL_shift_mul_eq_one
    {A B : Fin (n + 1) → K →L[ℂ] K}
    (horth : ∀ j k : Fin (n + 1), j ≠ k → A j * B k = 0)
    (hsum : ∑ j : Fin (n + 1), A j * B j = 1) :
    (∑ j : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n j) (A j)) *
        (∑ k : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n k) (B k)) = 1 := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x v ↦ ?_)
  change ((∑ j : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n j) (A j)) *
      (∑ k : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n k) (B k)))
      (x ⊗ₜ[ℂ] v) = (1 : (↥(bernoulliSubspace p hp n) ⊗[ℂ] K) →L[ℂ] _) (x ⊗ₜ[ℂ] v)
  rw [mul_apply_eq_comp, one_apply_eq_self, sum_apply, sum_apply]
  simp_rw [map_sum, TensorProduct.mapL_tmul]
  have hrow : ∀ j : Fin (n + 1),
      (∑ k : Fin (n + 1),
        (bernoulliSubspaceShift p hp n j (bernoulliSubspaceShift p hp n k x)) ⊗ₜ[ℂ]
          (A j (B k v))) = x ⊗ₜ[ℂ] ((A j * B j) v) := fun j ↦ by
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
    · have hzero : A j (B k v) = 0 := by
        rw [← mul_apply_eq_comp, horth j k hkj.symm, zero_apply]
      rw [hzero, TensorProduct.tmul_zero]
    · have hx : bernoulliSubspaceShift p hp n j (bernoulliSubspaceShift p hp n j x) = x := by
        rw [← mul_apply_eq_comp, bernoulliSubspaceShift_mul_self, one_apply_eq_self]
      rw [hx, mul_apply_eq_comp]
  simp_rw [hrow, ← TensorProduct.tmul_sum, ← sum_apply, hsum, one_apply_eq_self]

end GeneralCoinSpace

section FiniteDimensionalCoinSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Adjoint of `quantumWalkEvolution p hp n C` on `↥(bernoulliSubspace p hp n) ⊗[ℂ] K`. -/
@[simp, grind =]
theorem star_quantumWalkEvolution (C : Fin (n + 1) → K →L[ℂ] K) :
    star (quantumWalkEvolution p hp n C) =
      ∑ k : Fin (n + 1), TensorProduct.mapL (bernoulliSubspaceShift p hp n k) (star (C k)) := by
  rw [quantumWalkEvolution_def, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
    adjoint_bernoulliSubspaceShift, ← ContinuousLinearMap.star_eq_adjoint]

/-- When `K` is finite-dimensional over `ℂ` and `C` is a coin operator system on `K`, the quantum
walk evolution operator `quantumWalkEvolution p hp n C` is unitary on
`↥(bernoulliSubspace p hp n) ⊗[ℂ] K`. -/
theorem quantumWalkEvolution_mem_unitary {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) :
    quantumWalkEvolution p hp n C ∈
      unitary ((↥(bernoulliSubspace p hp n) ⊗[ℂ] K) →L[ℂ]
        (↥(bernoulliSubspace p hp n) ⊗[ℂ] K)) := by
  rw [Unitary.mem_iff, star_quantumWalkEvolution, quantumWalkEvolution_def]
  exact ⟨sum_mapL_shift_mul_eq_one p hp n (fun _ _ h ↦ hC.star_mul_eq_zero h)
      (sum_star_mul_self_of_isCoinOperatorSystem hC),
    sum_mapL_shift_mul_eq_one p hp n (fun _ _ h ↦ hC.mul_star_eq_zero h)
      (sum_mul_star_self_of_isCoinOperatorSystem hC)⟩

/-- Every natural-number power `(quantumWalkEvolution p hp n C) ^ t` of the quantum walk evolution
operator of a coin operator system `C` is unitary. -/
theorem quantumWalkEvolution_pow_mem_unitary {C : Fin (n + 1) → K →L[ℂ] K}
    (hC : isCoinOperatorSystem C) (t : ℕ) :
    (quantumWalkEvolution p hp n C) ^ t ∈
      unitary ((↥(bernoulliSubspace p hp n) ⊗[ℂ] K) →L[ℂ]
        (↥(bernoulliSubspace p hp n) ⊗[ℂ] K)) :=
  Submonoid.pow_mem _ (quantumWalkEvolution_mem_unitary p hp n hC) t

/-- Time evolution under a coin operator system `C` preserves the norm of any initial state
`Φ₀`. -/
theorem norm_quantumWalkState {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (t : ℕ) :
    ‖quantumWalkState p hp n C Φ₀ t‖ = ‖Φ₀‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (quantumWalkEvolution_pow_mem_unitary p hp n hC t) Φ₀

end FiniteDimensionalCoinSpace

/-- When `C` is a coin operator system on `K` and `Φ₀` is a unit vector, the vertex probabilities
`walkPositionProb p hp n C e Φ₀ t` sum to `1` at every time `t : ℕ`. -/
theorem sum_walkPositionProb_eq_one
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1) (t : ℕ) :
    (∑ σ : ↥((Finset.Iic n).powerset), walkPositionProb p hp n C e Φ₀ t σ) = 1 := by
  have : FiniteDimensional ℂ K := Module.Finite.of_basis e.toBasis
  rw [sum_walkPositionProb, norm_quantumWalkState p hp n hC Φ₀ t, hΦ₀, one_pow]

end WalkEvolutionAndModel

/-! ### Intended-domain non-vacuity and benchmark evaluations on `coordProjCoin` -/

section Benchmarks

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

/-- Concrete non-vacuity witness: on `EuclideanSpace ℂ (Fin (n + 1))`, the coordinate-projection
coin operator system `coordProjCoin n` induces a unitary quantum walk evolution operator on
`↥(bernoulliSubspace p hp n) ⊗[ℂ] EuclideanSpace ℂ (Fin (n + 1))` for every parameter sequence `p`
and horizon `n`. -/
theorem quantumWalkEvolution_coordProjCoin_mem_unitary :
    quantumWalkEvolution p hp n (coordProjCoin n) ∈
      unitary ((↥(bernoulliSubspace p hp n) ⊗[ℂ] EuclideanSpace ℂ (Fin (n + 1))) →L[ℂ]
        (↥(bernoulliSubspace p hp n) ⊗[ℂ] EuclideanSpace ℂ (Fin (n + 1)))) :=
  quantumWalkEvolution_mem_unitary p hp n (isCoinOperatorSystem_coordProjCoin n)

/-- At `t = 0`, a walker initialized in the localized pure state `Z_{σ₀} ⊗ |k⟩` has detection
probability `1` at `σ₀` and `0` at every other vertex `σ ≠ σ₀`. -/
theorem walkPositionProb_coordProjCoin_zero
    (σ₀ σ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    walkPositionProb p hp n (coordProjCoin n) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)
        (bernoulliSubspaceBasis p hp n σ₀ ⊗ₜ[ℂ] EuclideanSpace.single k (1 : ℂ)) 0 σ =
      if σ = σ₀ then 1 else 0 := by
  classical
  rw [walkPositionProb_def, quantumWalkState_zero, ← EuclideanSpace.basisFun_apply]
  simp_rw [TensorProduct.inner_tmul, OrthonormalBasis.inner_eq_ite]
  by_cases hσσ₀ : σ = σ₀
  · subst hσσ₀
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp [hσσ₀]

/-- At `t = 1`, evolving `Z_{σ₀} ⊗ |k⟩` under `coordProjCoin n` deterministically shifts the
walker along edge `k` to `powersetToggle σ₀ k`, giving probability `1` at the toggled neighbor and
`0` elsewhere. -/
theorem walkPositionProb_coordProjCoin_one
    (σ₀ σ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    walkPositionProb p hp n (coordProjCoin n) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)
        (bernoulliSubspaceBasis p hp n σ₀ ⊗ₜ[ℂ] EuclideanSpace.single k (1 : ℂ)) 1 σ =
      if σ = powersetToggle σ₀ k then 1 else 0 := by
  have hstep :
      quantumWalkState p hp n (coordProjCoin n)
          (bernoulliSubspaceBasis p hp n σ₀ ⊗ₜ[ℂ] EuclideanSpace.single k (1 : ℂ)) 1 =
        bernoulliSubspaceBasis p hp n (powersetToggle σ₀ k) ⊗ₜ[ℂ]
          EuclideanSpace.single k (1 : ℂ) := by
    rw [quantumWalkState_succ, quantumWalkState_zero, quantumWalkEvolution_tmul]
    refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    · simp [coordProjCoin_apply, hjk]
    · rw [bernoulliSubspaceShift_bernoulliSubspaceBasis_eq_powersetToggle]
      simp [coordProjCoin_apply]
  rw [walkPositionProb_def, hstep, ← walkPositionProb_coordProjCoin_zero p hp n
    (powersetToggle σ₀ k) σ k, walkPositionProb_def, quantumWalkState_zero]

end Benchmarks

end Papers.arxiv_2211_07948

end
