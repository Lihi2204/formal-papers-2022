module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.FrobeniusNumber
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Period

/-!
# Preliminaries for the Fundamental Theorem of Finite Markov Chains

This module formalizes the foundational definitions, bridges, and preliminary propositions from
Section 2 of Somenath Biswas, *"Various proofs of the Fundamental Theorem of Markov Chains"*
(`arXiv:2204.00784v1`), under standard Lean axioms.

## Main declarations

* **Positive and rank-one stationary matrices**:
  * `Papers.«arxiv-2204.00784».IsPositiveMatrix`, `Papers.«arxiv-2204.00784».IsPositiveMatrix.pow`,
    `Papers.«arxiv-2204.00784».IsPositiveMatrix.mul_of_isStochasticMatrix`,
    `Papers.«arxiv-2204.00784».isPositiveMatrix_mul_of_isStochasticMatrix`,
    `Papers.«arxiv-2204.00784».isStochasticMatrix_mul_of_isPositiveMatrix`.
  * `Papers.«arxiv-2204.00784».stationaryMatrix`,
    `Papers.«arxiv-2204.00784».isStochasticMatrix_stationaryMatrix`,
    `Papers.«arxiv-2204.00784».vecMul_stationaryMatrix`,
    `Papers.«arxiv-2204.00784».tendsto_pow_stationaryMatrix_iff_forall_entry`,
    `Papers.«arxiv-2204.00784».tendsto_tvDistVec_pow_row_iff_forall_entry`,
    `Papers.«arxiv-2204.00784».tendsto_vecMul_pow_of_tendsto_stationaryMatrix`.
* **Discrete-time time-homogeneous finite Markov chains**:
  * `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain`,
    `Papers.«arxiv-2204.00784».chainDist`,
    `Papers.«arxiv-2204.00784».isProbDist_chainDist`,
    `Papers.«arxiv-2204.00784».chainDist_eq_vecMul_pow`.
  * Conditional probability identities (`ProbabilityTheory.cond`):
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.cond_step_eq_apply`,
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.cond_step_eq_cond_last`,
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.cond_add_eq_pow_apply`.
  * Path-law equivalence with `TauCeti.Probability.markovChainLaw`:
    `Papers.«arxiv-2204.00784».isTimeHomogeneousMarkovChain_markovChainLaw`,
    `Papers.«arxiv-2204.00784».chainDist_markovChainLaw_zero`,
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.map_eq_markovChainLaw`.
* **Transition digraph, walks, irreducibility, aperiodicity, and ergodicity**:
  * `Papers.«arxiv-2204.00784».transitionDigraph`,
    `Papers.«arxiv-2204.00784».TransitionWalk`,
    `Papers.«arxiv-2204.00784».exists_transitionWalk_iff_pow_pos`,
    `Papers.«arxiv-2204.00784».pow_apply_pos_of_transitionWalk`,
    `Papers.«arxiv-2204.00784».cond_pos_of_transitionWalk`.
  * `Papers.«arxiv-2204.00784».returnWalkLengths`,
    `Papers.«arxiv-2204.00784».IsGraphIrreducible`,
    `Papers.«arxiv-2204.00784».IsGraphAperiodic`,
    `Papers.«arxiv-2204.00784».IsErgodic`, and equivalences with `Matrix.IsIrreducible`,
    `Matrix.IsAperiodic`, and `Matrix.IsPrimitive`.
* **Eventual positivity, positive-to-ergodic reduction, and necessity counterexamples**:
  * `Papers.«arxiv-2204.00784».add_mem_returnWalkLengths`,
    `Papers.«arxiv-2204.00784».eventually_mem_of_nonlattice_add_closed`,
    `Papers.«arxiv-2204.00784».exists_pos_pow_forall_ge_of_isErgodic`,
    `Papers.«arxiv-2204.00784».exists_pos_pow_ge_one_forall_ge_of_isErgodic`,
    `Papers.«arxiv-2204.00784».fundamental_theorem_of_positive_case`,
    `Papers.«arxiv-2204.00784».tendsto_chainDist_of_positive_case`.
  * Positive non-vacuity and reducible/periodic counterexamples on `Fin 2`:
    `Papers.«arxiv-2204.00784».isPositiveMatrix_flipChainFinTwo`,
    `Papers.«arxiv-2204.00784».isErgodic_flipChainFinTwo`,
    `Papers.«arxiv-2204.00784».not_isGraphIrreducible_one_fin_two`,
    `Papers.«arxiv-2204.00784».not_exists_limit_dist_one_fin_two`,
    `Papers.«arxiv-2204.00784».isGraphIrreducible_swapMatrixFinTwo`,
    `Papers.«arxiv-2204.00784».not_isGraphAperiodic_swapMatrixFinTwo`,
    `Papers.«arxiv-2204.00784».existsUnique_stationary_swapMatrixFinTwo`,
    `Papers.«arxiv-2204.00784».not_tendsto_swapMatrixFinTwo_from_zero`.

## Source correspondence

* `markov-thm-5.tex`, Section 2 ("Preliminaries", lines 174–290):
  * Positive and stochastic matrices, $\Pi$ (`stationaryMatrix`), row/entrywise convergence:
    lines 198–202, 312–328, 806–810, 1190–1196.
  * Discrete-time time-homogeneous finite Markov chains, Markov property, time-homogeneity, and
    $k$-step transition probabilities: lines 179–197.
  * Transition digraph $G(P)$, directed walks, Fact 3 (`\label{path-prob}`), return walk lengths
    $A_{ii}$, irreducibility, aperiodicity, and ergodicity: lines 205–210, 251–262.
  * Necessity of irreducibility and aperiodicity: lines 222–237.
  * Fact 4 (`eventually_mem_of_nonlattice_add_closed`), Claim 2 (`\label{positive-P}`), and
    reduction of the fundamental theorem to positive transition matrices: lines 240–290.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Positive matrices, stationary matrices, and convergence equivalences -/

section PositiveAndStationaryMatrices

/-- A real square matrix $A$ on state space $\Omega$ is *positive* ($A > 0$) if every entry
$A(i, j)$ is strictly positive. -/
def IsPositiveMatrix {Ω : Type*} (A : Matrix Ω Ω ℝ) : Prop :=
  ∀ i j : Ω, 0 < A i j

/-- Definitional unfolding of `IsPositiveMatrix`. -/
lemma isPositiveMatrix_def {Ω : Type*} (A : Matrix Ω Ω ℝ) :
    IsPositiveMatrix A = ∀ i j : Ω, 0 < A i j :=
  rfl

/-- Pointwise positivity characterization of `IsPositiveMatrix`. -/
@[simp, grind =]
lemma isPositiveMatrix_iff {Ω : Type*} {A : Matrix Ω Ω ℝ} :
    IsPositiveMatrix A ↔ ∀ i j : Ω, 0 < A i j :=
  Iff.rfl

/-- Every entry of a positive matrix is nonnegative. -/
lemma IsPositiveMatrix.nonneg {Ω : Type*} {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A)
    (i j : Ω) : 0 ≤ A i j :=
  (hA i j).le

/-- On a nonempty finite state space, the product of two positive matrices is positive. -/
lemma IsPositiveMatrix.mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] {A B : Matrix Ω Ω ℝ}
    (hA : IsPositiveMatrix A) (hB : IsPositiveMatrix B) :
    IsPositiveMatrix (A * B) := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hA i k) (hB k j)) Finset.univ_nonempty

/-- Every positive integer power $A^k$ ($k \ge 1$) of a positive matrix on a nonempty finite state
space is positive. -/
lemma IsPositiveMatrix.pow {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) {k : ℕ} (hk : 1 ≤ k) :
    IsPositiveMatrix (A ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]
    exact ih.mul hA

/-- Left-multiplying a positive matrix by a row-stochastic matrix yields a positive matrix. -/
lemma IsPositiveMatrix.mul_of_isStochasticMatrix {Ω : Type*} [Fintype Ω]
    {A P : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) (hP : IsStochasticMatrix P) :
    IsPositiveMatrix (P * A) := fun i j ↦ by
  obtain ⟨k, hk⟩ := IsProbDist.exists_pos ⟨fun k ↦ hP.nonneg i k, hP.row_sum i⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hP.nonneg i l) (hA.nonneg l j))
    ⟨k, Finset.mem_univ k, mul_pos hk (hA k j)⟩

/-- Left-multiplying a positive matrix by a row-stochastic matrix yields a positive matrix
(standalone argument order). -/
lemma isPositiveMatrix_mul_of_isStochasticMatrix {Ω : Type*} [Fintype Ω]
    {P A : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hA : IsPositiveMatrix A) :
    IsPositiveMatrix (P * A) :=
  hA.mul_of_isStochasticMatrix hP

/-- Multiplying a row-stochastic matrix by a positive row-stochastic matrix yields a matrix that is
both row-stochastic and positive. -/
lemma isStochasticMatrix_mul_of_isPositiveMatrix {Ω : Type*} [Fintype Ω]
    {P A : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hA : IsStochasticMatrix A)
    (hApos : IsPositiveMatrix A) :
    IsStochasticMatrix (P * A) ∧ IsPositiveMatrix (P * A) :=
  ⟨hP.mul hA, hApos.mul_of_isStochasticMatrix hP⟩

/-- Left-multiplying a probability distribution $\sigma$ by a positive matrix $A$ yields a strictly
positive vector. -/
lemma vecMul_pos_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] {A : Matrix Ω Ω ℝ}
    {σ : Ω → ℝ} (hA : IsPositiveMatrix A) (hσ : IsProbDist σ) (j : Ω) :
    0 < (σ ᵥ* A) j := by
  obtain ⟨i, hi⟩ := hσ.exists_pos
  rw [Matrix.vecMul, dotProduct]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hσ.nonneg k) (hA.nonneg k j))
    ⟨i, Finset.mem_univ i, mul_pos hi (hA i j)⟩

/-- The square matrix $\Pi$ on state space $\Omega$ whose every row equals the vector $\pi$. -/
def stationaryMatrix {Ω : Type*} (π : Ω → ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun _ j ↦ π j

/-- Definitional unfolding of `stationaryMatrix`. -/
lemma stationaryMatrix_def {Ω : Type*} (π : Ω → ℝ) :
    stationaryMatrix π = Matrix.of fun _ j ↦ π j :=
  rfl

/-- Entrywise evaluation of `stationaryMatrix`: the $(i, j)$-entry of $\Pi$ is $\pi(j)$. -/
@[simp, grind =]
lemma stationaryMatrix_apply {Ω : Type*} (π : Ω → ℝ) (i j : Ω) :
    stationaryMatrix π i j = π j :=
  rfl

/-- Row evaluation of `stationaryMatrix`: every row of $\Pi$ equals $\pi$. -/
@[simp, grind =]
lemma stationaryMatrix_row {Ω : Type*} (π : Ω → ℝ) (i : Ω) :
    stationaryMatrix π i = π :=
  rfl

/-- Whenever $\pi$ is a probability distribution on a finite state space $\Omega$,
`stationaryMatrix π` is row-stochastic. -/
lemma isStochasticMatrix_stationaryMatrix {Ω : Type*} [Fintype Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) :
    IsStochasticMatrix (stationaryMatrix π) :=
  ⟨fun _ j ↦ hπ.nonneg j, fun _ ↦ hπ.sum_eq_one⟩

/-- Multiplying any row vector $\sigma$ whose coordinates sum to $1$ on the right by
`stationaryMatrix π` produces $\pi$. -/
lemma vecMul_stationaryMatrix {Ω : Type*} [Fintype Ω] {σ π : Ω → ℝ}
    (hσ : ∑ i : Ω, σ i = 1) :
    σ ᵥ* stationaryMatrix π = π := by
  ext j
  simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hσ]

/-- Multiplying any matrix $M$ whose rows sum to $1$ on the right by `stationaryMatrix π` yields
`stationaryMatrix π`. -/
lemma mul_stationaryMatrix_of_row_sum {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℝ}
    (hM : ∀ i : Ω, ∑ j : Ω, M i j = 1) (π : Ω → ℝ) :
    M * stationaryMatrix π = stationaryMatrix π := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.sum_mul, hM i]

/-- Multiplying any row-stochastic matrix $M$ on the right by `stationaryMatrix π` yields
`stationaryMatrix π`. -/
lemma IsStochasticMatrix.mul_stationaryMatrix {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℝ}
    (hM : IsStochasticMatrix M) (π : Ω → ℝ) :
    M * stationaryMatrix π = stationaryMatrix π :=
  mul_stationaryMatrix_of_row_sum hM.row_sum π

/-- Multiplying `stationaryMatrix π` on the right by a matrix $M$ for which $\pi$ is stationary
yields `stationaryMatrix π`. -/
lemma stationaryMatrix_mul_of_isStationaryMeasure {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℝ}
    {π : Ω → ℝ} (hπ : IsStationaryMeasure M π) :
    stationaryMatrix π * M = stationaryMatrix π := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun hπ j

/-- Entrywise characterization of matrix convergence on `Matrix Ω Ω ℝ`. -/
lemma tendsto_matrix_iff_forall_entry {ι Ω : Type*} {l : Filter ι}
    {F : ι → Matrix Ω Ω ℝ} {M : Matrix Ω Ω ℝ} :
    Tendsto F l (𝓝 M) ↔ ∀ i j : Ω, Tendsto (fun n ↦ F n i j) l (𝓝 (M i j)) := by
  refine ⟨fun h i j ↦ (continuous_id.matrix_elem i j).tendsto M |>.comp h, fun h ↦ ?_⟩
  exact (continuous_matrix fun i j ↦ continuous_apply j |>.comp (continuous_apply i)).tendsto M
    |>.comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (h i))

/-- Matrix powers $P^n$ converge to `stationaryMatrix π` on a finite state space if and only if
every entry $(P^n)(i, j)$ converges to $\pi(j)$. -/
theorem tendsto_pow_stationaryMatrix_iff_forall_entry {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ↔
      ∀ i j : Ω, Tendsto (fun n : ℕ ↦ (P ^ n) i j) atTop (𝓝 (π j)) :=
  tendsto_matrix_iff_forall_entry

/-- Every row of $P^n$ converges to $\pi$ in total-variation distance if and only if every entry
$(P^n)(i, j)$ converges to $\pi(j)$. -/
theorem tendsto_tvDistVec_pow_row_iff_forall_entry {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    (∀ x : Ω, Tendsto (fun n : ℕ ↦ tvDistVec ((P ^ n) x) π) atTop (𝓝 0)) ↔
      ∀ i j : Ω, Tendsto (fun n : ℕ ↦ (P ^ n) i j) atTop (𝓝 (π j)) := by
  refine ⟨fun htv i j ↦ ?_, fun hentry x ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ ↦ 2 * tvDistVec ((P ^ n) i) π) atTop (𝓝 0) := by
      simpa using (htv i).const_mul 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h2
    have hsingle : |(P ^ n) i j - π j| ≤ ∑ y : Ω, |(P ^ n) i y - π y| :=
      Finset.single_le_sum (f := fun y : Ω ↦ |(P ^ n) i y - π y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    rw [Real.norm_eq_abs, tvDistVec_apply]
    linarith
  · have hsum : Tendsto (fun n : ℕ ↦ ∑ y : Ω, |(P ^ n) x y - π y|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun y _ ↦
        ((hentry x y).sub (tendsto_const_nhds (x := π y))).abs
    simpa [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)

/-- If $P^n \to \Pi$ and $\sigma$ is an initial probability distribution, then the propagated
distribution $\sigma P^n$ converges to $\pi$ both coordinatewise and in total-variation distance. -/
theorem tendsto_vecMul_pow_of_tendsto_stationaryMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π σ : Ω → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)))
    (hσ : IsProbDist σ) :
    Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
      Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0) := by
  have hvec : Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) := by
    have hm : Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 (σ ᵥ* stationaryMatrix π)) :=
      (continuous_const.matrix_vecMul continuous_id).tendsto (stationaryMatrix π) |>.comp hlim
    rwa [vecMul_stationaryMatrix hσ.sum_eq_one] at hm
  refine ⟨hvec, ?_⟩
  have hcoord := tendsto_pi_nhds.mp hvec
  have hsum : Tendsto (fun n : ℕ ↦ ∑ j : Ω, |(σ ᵥ* P ^ n) j - π j|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      ((hcoord j).sub (tendsto_const_nhds (x := π j))).abs
  simpa [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)

end PositiveAndStationaryMatrices

/-! ### 2. Discrete-time time-homogeneous finite Markov chains -/

section TimeHomogeneousMarkovChains

/-- A discrete-time sequence of random variables $(X_n)_{n \ge 0}$ on a probability space
$(\Omega_0, \mu)$ taking values in a finite state space $\Omega$ is a *time-homogeneous Markov
chain* with transition matrix $P$ if $P$ is row-stochastic, each $X_n$ is measurable, and finite
cylinder probabilities factor through $P$ at each step. -/
structure IsTimeHomogeneousMarkovChain {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (X : ℕ → Ω₀ → Ω) (P : Matrix Ω Ω ℝ) : Prop where
  /-- The transition matrix $P$ is row-stochastic. -/
  isStochastic : IsStochasticMatrix P
  /-- Every state variable $X_n$ is measurable. -/
  measurable_step : ∀ n : ℕ, Measurable (X n)
  /-- Cylinder chain rule: the probability of extending a prefix $(i_0, \dots, i_n)$ by $i_{n+1}$
  multiplies by $P(i_n, i_{n+1})$. -/
  cylinder_succ : ∀ (n : ℕ) (i : Fin (n + 2) → Ω),
    μ.real {ω | ∀ k : Fin (n + 2), X k ω = i k} =
      μ.real {ω | ∀ k : Fin (n + 1), X k.castSucc ω = i k.castSucc} *
        P (i (Fin.last n).castSucc) (i (Fin.last (n + 1)))

/-- Definitional unfolding of `IsTimeHomogeneousMarkovChain`. -/
lemma isTimeHomogeneousMarkovChain_def {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (X : ℕ → Ω₀ → Ω) (P : Matrix Ω Ω ℝ) :
    IsTimeHomogeneousMarkovChain μ X P ↔
      IsStochasticMatrix P ∧ (∀ n : ℕ, Measurable (X n)) ∧
        ∀ (n : ℕ) (i : Fin (n + 2) → Ω),
          μ.real {ω | ∀ k : Fin (n + 2), X k ω = i k} =
            μ.real {ω | ∀ k : Fin (n + 1), X k.castSucc ω = i k.castSucc} *
              P (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence characterization of `IsTimeHomogeneousMarkovChain`. -/
@[simp, grind =]
lemma isTimeHomogeneousMarkovChain_iff {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (X : ℕ → Ω₀ → Ω) (P : Matrix Ω Ω ℝ) :
    IsTimeHomogeneousMarkovChain μ X P ↔
      IsStochasticMatrix P ∧ (∀ n : ℕ, Measurable (X n)) ∧
        ∀ (n : ℕ) (i : Fin (n + 2) → Ω),
          μ.real {ω | ∀ k : Fin (n + 2), X k ω = i k} =
            μ.real {ω | ∀ k : Fin (n + 1), X k.castSucc ω = i k.castSucc} *
              P (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) :=
  isTimeHomogeneousMarkovChain_def μ X P

/-- The marginal distribution vector of a process $X$ under $\mu$ at step $n$, assigning
$\mu_{\mathbb{R}}\{\omega \mid X_n(\omega) = j\}$ to each state $j \in \Omega$. -/
noncomputable def chainDist {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → Ω) (n : ℕ) : Ω → ℝ :=
  fun j ↦ μ.real {ω | X n ω = j}

/-- Definitional unfolding of `chainDist`. -/
lemma chainDist_def {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → Ω) (n : ℕ) :
    chainDist μ X n = fun j ↦ μ.real {ω | X n ω = j} :=
  rfl

/-- Statewise evaluation of `chainDist`. -/
@[simp, grind =]
lemma chainDist_apply {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → Ω) (n : ℕ) (j : Ω) :
    chainDist μ X n j = μ.real {ω | X n ω = j} :=
  rfl

private lemma measurableSet_cylinder {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {X : ℕ → Ω₀ → Ω} (hX : ∀ n, Measurable (X n))
    (m : ℕ) (i : Fin m → Ω) :
    MeasurableSet {ω | ∀ k : Fin m, X k ω = i k} := by
  have h : {ω | ∀ k : Fin m, X k ω = i k} = ⋂ k : Fin m, X k ⁻¹' {i k} := by
    ext ω; simp
  rw [h]
  exact MeasurableSet.iInter fun k ↦ (hX k) (measurableSet_singleton (i k))

private lemma measureReal_partition_state {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure Ω₀} [IsFiniteMeasure μ]
    {E : Set Ω₀} (hE : MeasurableSet E) {Y : Ω₀ → ι} (hY : Measurable Y) :
    μ.real E = ∑ x : ι, μ.real (E ∩ {ω | Y ω = x}) := by
  have hdisj : Pairwise (Disjoint on fun x : ι ↦ E ∩ {ω : Ω₀ | Y ω = x}) := fun x₁ x₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ x : ι, MeasurableSet (E ∩ {ω : Ω₀ | Y ω = x}) := fun x ↦
    hE.inter (hY (measurableSet_singleton x))
  have hunion : (⋃ x : ι, E ∩ {ω : Ω₀ | Y ω = x}) = E := by ext ω; simp
  rw [← measureReal_iUnion_fintype hdisj hmeas, hunion]

/-- If $X_n$ is measurable on a probability space $(\Omega_0, \mu)$, then `chainDist μ X n` is a
probability distribution on $\Omega$. -/
theorem isProbDist_chainDist {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ℕ → Ω₀ → Ω} {n : ℕ} (hX : Measurable (X n)) :
    IsProbDist (chainDist μ X n) := by
  refine ⟨fun j ↦ measureReal_nonneg, ?_⟩
  have hpart := measureReal_partition_state (μ := μ) MeasurableSet.univ hX
  simp only [Set.univ_inter] at hpart
  simp_rw [chainDist_apply, ← hpart]
  simp [Measure.real]

/-- Product formula for finite cylinder probabilities of a time-homogeneous Markov chain:
$\mu_{\mathbb{R}}\{\omega \mid \forall k \le n,\ X_k(\omega) = i_k\}
= \mu_{\mathbb{R}}\{X_0 = i_0\} \prod_{k < n} P(i_k, i_{k+1})$. -/
theorem IsTimeHomogeneousMarkovChain.cylinder_eq_mul_prod {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (n : ℕ) (i : Fin (n + 1) → Ω) :
    μ.real {ω | ∀ k : Fin (n + 1), X k ω = i k} =
      chainDist μ X 0 (i 0) * ∏ k : Fin n, P (i k.castSucc) (i k.succ) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, mul_one, chainDist_apply]
    congr 1; ext ω
    exact ⟨fun hω ↦ hω 0, fun hω k ↦ by rw [Fin.eq_zero k]; exact hω⟩
  | succ n ih =>
    have hcyl := h.cylinder_succ n i
    have hset : {ω | ∀ k : Fin (n + 1), X k.castSucc ω = i k.castSucc} =
        {ω | ∀ k : Fin (n + 1), X k ω = Fin.init i k} := by
      ext ω; simp [Fin.init, Fin.val_castSucc]
    rw [hcyl, hset, ih (Fin.init i), Fin.prod_univ_castSucc]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    simp only [Fin.init, Fin.castSucc_zero, hsucc, Fin.succ_castSucc]
    ring

/-- Multi-step cylinder-to-state transition identity: intersecting a length-$(t + 1)$ prefix
cylinder with $\{X_{t + k} = j\}$ multiplies its probability by $(P^k)(u_t, j)$. -/
theorem IsTimeHomogeneousMarkovChain.prefix_inter_add_eq_mul_pow {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω}
    {P : Matrix Ω Ω ℝ} (h : IsTimeHomogeneousMarkovChain μ X P) (t k : ℕ)
    (u : Fin (t + 1) → Ω) (j : Ω) :
    μ.real ({ω | ∀ m : Fin (t + 1), X m ω = u m} ∩ {ω | X (t + k) ω = j}) =
      μ.real {ω | ∀ m : Fin (t + 1), X m ω = u m} * (P ^ k) (u (Fin.last t)) j := by
  induction k generalizing t j with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Matrix.one_apply]
    split_ifs with hlast
    · subst hlast
      rw [mul_one]
      congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hω; exact hω (Fin.last t)
    · rw [mul_zero]
      have hempty : ({ω | ∀ m : Fin (t + 1), X m ω = u m} ∩ {ω | X t ω = j}) = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hω ht_eq
        exact hlast ((hω (Fin.last t)).symm.trans ht_eq)
      rw [hempty, measureReal_empty]
  | succ k ih =>
    have hmeasE : MeasurableSet ({ω | ∀ m : Fin (t + 1), X m ω = u m} ∩
        {ω | X (t + (k + 1)) ω = j}) :=
      (measurableSet_cylinder h.measurable_step (t + 1) u).inter
        (h.measurable_step (t + (k + 1)) (measurableSet_singleton j))
    rw [measureReal_partition_state hmeasE (h.measurable_step (t + 1))]
    have hterm (x : Ω) :
        μ.real (({ω | ∀ m : Fin (t + 1), X m ω = u m} ∩ {ω | X (t + (k + 1)) ω = j}) ∩
          {ω | X (t + 1) ω = x}) =
          μ.real {ω | ∀ m : Fin (t + 1), X m ω = u m} *
            (P (u (Fin.last t)) x * (P ^ k) x j) := by
      let u' : Fin (t + 2) → Ω := Fin.snoc (α := fun _ ↦ Ω) u x
      have hadd_idx : t + (k + 1) = (t + 1) + k := by omega
      have hset : ({ω | ∀ m : Fin (t + 1), X m ω = u m} ∩ {ω | X (t + (k + 1)) ω = j}) ∩
          {ω | X (t + 1) ω = x} =
          {ω | ∀ m : Fin (t + 2), X m ω = u' m} ∩
            {ω | X ((t + 1) + k) ω = j} := by
        ext ω
        simp only [u', hadd_idx, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨⟨hpre, hend⟩, hx⟩ ↦ ⟨fun m ↦ ?_, hend⟩,
          fun ⟨hsnoc, hend⟩ ↦ ⟨⟨fun m ↦ ?_, hend⟩, ?_⟩⟩
        · refine Fin.lastCases ?_ (fun r ↦ ?_) m
          · simpa using hx
          · simpa [Fin.val_castSucc] using hpre r
        · simpa [Fin.val_castSucc] using hsnoc m.castSucc
        · simpa using hsnoc (Fin.last (t + 1))
      have hcyl : μ.real {ω | ∀ m : Fin (t + 2), X m ω = u' m} =
          μ.real {ω | ∀ m : Fin (t + 1), X m ω = u m} * P (u (Fin.last t)) x := by
        have hc := h.cylinder_succ t u'
        have hpre_eq : {ω | ∀ m : Fin (t + 1), X m.castSucc ω = u' m.castSucc} =
            {ω | ∀ m : Fin (t + 1), X m ω = u m} := by
          ext ω; simp [u', Fin.val_castSucc]
        simpa [u', hpre_eq] using hc
      have hlast' : u' (Fin.last (t + 1)) = x := Fin.snoc_last (α := fun _ ↦ Ω) x u
      rw [hset, ih (t + 1) u' j, hlast', hcyl, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [pow_succ', Matrix.mul_apply]

/-- Joint two-time probability formula: for a time-homogeneous Markov chain, the joint probability
that $X_t = i$ and $X_{t + k} = j$ equals $\mu_{\mathbb{R}}\{X_t = i\} \cdot (P^k)(i, j)$. -/
theorem IsTimeHomogeneousMarkovChain.joint_add_eq_mul_pow {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (t k : ℕ) (i j : Ω) :
    μ.real ({ω | X t ω = i} ∩ {ω | X (t + k) ω = j}) =
      chainDist μ X t i * (P ^ k) i j := by
  have hAt : MeasurableSet {ω | X t ω = i} :=
    h.measurable_step t (measurableSet_singleton i)
  have hAj : MeasurableSet ({ω | X t ω = i} ∩ {ω | X (t + k) ω = j}) :=
    hAt.inter (h.measurable_step (t + k) (measurableSet_singleton j))
  have hprefixMeas : Measurable (fun ω (m : Fin t) ↦ X m ω) :=
    measurable_pi_iff.mpr fun m ↦ h.measurable_step m
  have hpartPrefix : ∀ A : Set Ω₀, MeasurableSet A →
      μ.real A = ∑ u : Fin t → Ω, μ.real ({ω | ∀ m : Fin t, X m ω = u m} ∩ A) := by
    intro A hA
    rw [measureReal_partition_state (μ := μ) hA hprefixMeas]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Set.inter_comm]
    congr 2; ext ω; simp [funext_iff]
  rw [hpartPrefix _ hAj, chainDist_apply, hpartPrefix _ hAt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let u' : Fin (t + 1) → Ω := Fin.snoc (α := fun _ ↦ Ω) u i
  have hset1 : {ω | ∀ m : Fin t, X m ω = u m} ∩ {ω | X t ω = i} =
      {ω | ∀ m : Fin (t + 1), X m ω = u' m} := by
    ext ω
    simp only [u', Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hu, hi⟩ m ↦ Fin.lastCases (by simpa using hi)
      (fun r ↦ by simpa [Fin.val_castSucc] using hu r) m,
      fun hsnoc ↦ ⟨fun r ↦ by simpa [Fin.val_castSucc] using hsnoc r.castSucc,
        by simpa using hsnoc (Fin.last t)⟩⟩
  have hset2 : {ω | ∀ m : Fin t, X m ω = u m} ∩ ({ω | X t ω = i} ∩ {ω | X (t + k) ω = j}) =
      {ω | ∀ m : Fin (t + 1), X m ω = u' m} ∩ {ω | X (t + k) ω = j} := by
    rw [← Set.inter_assoc, hset1]
  have hlast' : u' (Fin.last t) = i := Fin.snoc_last (α := fun _ ↦ Ω) i u
  rw [hset2, hset1, h.prefix_inter_add_eq_mul_pow t k u' j, hlast']

/-- Marginal evolution law: the distribution of a time-homogeneous Markov chain at step $n$ is
`chainDist μ X 0 ᵥ* P ^ n`. -/
theorem chainDist_eq_vecMul_pow {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ} (h : IsTimeHomogeneousMarkovChain μ X P) (n : ℕ) :
    chainDist μ X n = chainDist μ X 0 ᵥ* P ^ n := by
  ext j
  rw [chainDist_apply, Matrix.vecMul, dotProduct]
  have hpart := measureReal_partition_state (μ := μ)
    (E := {ω | X n ω = j}) (h.measurable_step n (measurableSet_singleton j))
    (h.measurable_step 0)
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.inter_comm]
  simpa using h.joint_add_eq_mul_pow 0 n i j

/-- One-step conditional probability given a full history prefix: whenever
$\mu\{\omega \mid \forall k \le n,\ X_k(\omega) = i_k\} \ne 0$, the conditional probability that
$X_{n+1} = j$ equals $P(i_n, j)$. -/
theorem IsTimeHomogeneousMarkovChain.cond_step_eq_apply {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (n : ℕ) (i : Fin (n + 1) → Ω) (j : Ω)
    (hpos : μ {ω | ∀ k : Fin (n + 1), X k ω = i k} ≠ 0) :
    (μ[|{ω | ∀ k : Fin (n + 1), X k ω = i k}]).real {ω | X (n + 1) ω = j} =
      P (i (Fin.last n)) j := by
  set B : Set Ω₀ := {ω | ∀ k : Fin (n + 1), X k ω = i k}
  have hBmeas : MeasurableSet B := measurableSet_cylinder h.measurable_step (n + 1) i
  have hBreal_ne : μ.real B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ B)).mpr hpos
  let i' : Fin (n + 2) → Ω := Fin.snoc (α := fun _ ↦ Ω) i j
  have hinter : {ω | X (n + 1) ω = j} ∩ B = {ω | ∀ k : Fin (n + 2), X k ω = i' k} := by
    ext ω
    simp only [B, i', Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hj, hi⟩ k ↦ Fin.lastCases (by simpa using hj)
      (fun r ↦ by simpa [Fin.val_castSucc] using hi r) k,
      fun hsnoc ↦ ⟨by simpa using hsnoc (Fin.last (n + 1)),
        fun r ↦ by simpa [Fin.val_castSucc] using hsnoc r.castSucc⟩⟩
  have hcyl : μ.real {ω | ∀ k : Fin (n + 2), X k ω = i' k} =
      μ.real B * P (i (Fin.last n)) j := by
    have hc := h.cylinder_succ n i'
    have hpre_eq : {ω | ∀ k : Fin (n + 1), X k.castSucc ω = i' k.castSucc} = B := by
      ext ω; simp [B, i', Fin.val_castSucc]
    simpa [i', hpre_eq] using hc
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, measureReal_restrict_apply' hBmeas,
    hinter, hcyl, ENNReal.toReal_inv, ← Measure.real, inv_mul_cancel_left₀ hBreal_ne]

/-- $k$-step conditional transition probability formula: whenever $\mu\{X_t = i\} \ne 0$, the
conditional probability that $X_{t + k} = j$ given $X_t = i$ equals $(P^k)(i, j)$. -/
theorem IsTimeHomogeneousMarkovChain.cond_add_eq_pow_apply {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (t k : ℕ) (i j : Ω)
    (hpos : μ {ω | X t ω = i} ≠ 0) :
    (μ[|{ω | X t ω = i}]).real {ω | X (t + k) ω = j} = (P ^ k) i j := by
  set B : Set Ω₀ := {ω | X t ω = i}
  have hBmeas : MeasurableSet B := h.measurable_step t (measurableSet_singleton i)
  have hBreal_ne : μ.real B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ B)).mpr hpos
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, measureReal_restrict_apply' hBmeas,
    Set.inter_comm, h.joint_add_eq_mul_pow t k i j, chainDist_apply, ENNReal.toReal_inv,
    ← Measure.real, inv_mul_cancel_left₀ hBreal_ne]

/-- One-step time-homogeneous conditional transition probability: whenever $\mu\{X_n = i\} \ne 0$,
$\mu[X_{n+1} = j \mid X_n = i] = P(i, j)$. -/
theorem IsTimeHomogeneousMarkovChain.cond_one_step_eq_apply {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (n : ℕ) (i j : Ω)
    (hpos : μ {ω | X n ω = i} ≠ 0) :
    (μ[|{ω | X n ω = i}]).real {ω | X (n + 1) ω = j} = P i j := by
  classical
  simpa using h.cond_add_eq_pow_apply n 1 i j hpos

/-- Markov property in conditional-probability form: whenever the prefix event
$\{X_0 = i_0, \dots, X_n = i_n\}$ has nonzero measure, conditioning on the entire history gives
the same next-step probability as conditioning solely on $X_n = i_n$. -/
theorem IsTimeHomogeneousMarkovChain.cond_step_eq_cond_last {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) (n : ℕ) (i : Fin (n + 1) → Ω) (j : Ω)
    (hpos : μ {ω | ∀ k : Fin (n + 1), X k ω = i k} ≠ 0) :
    (μ[|{ω | ∀ k : Fin (n + 1), X k ω = i k}]).real {ω | X (n + 1) ω = j} =
      (μ[|{ω | X n ω = i (Fin.last n)}]).real {ω | X (n + 1) ω = j} := by
  have hsub : {ω | ∀ k : Fin (n + 1), X k ω = i k} ⊆ {ω | X n ω = i (Fin.last n)} :=
    fun ω hω ↦ hω (Fin.last n)
  have hlast_ne : μ {ω | X n ω = i (Fin.last n)} ≠ 0 :=
    fun h0 ↦ hpos (measure_mono_null hsub h0)
  rw [h.cond_step_eq_apply n i j hpos, h.cond_one_step_eq_apply n (i (Fin.last n)) j hlast_ne]

/-- Canonical path-space realization: for any row-stochastic matrix $P$ and initial probability
distribution $\sigma$, the coordinate process on $\mathbb{N} \to \Omega$ under
`TauCeti.Probability.markovChainLaw` is a time-homogeneous Markov chain with transition matrix $P$.
-/
theorem isTimeHomogeneousMarkovChain_markovChainLaw {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Matrix Ω Ω ℝ} {σ : Ω → ℝ}
    (hP : IsStochasticMatrix P) (hσ : IsProbDist σ) :
    IsTimeHomogeneousMarkovChain
      (TauCeti.Probability.markovChainLaw hσ.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))
      (fun n (ω : ℕ → Ω) ↦ ω n) P := by
  set ν := hσ.toPMF.toMeasure
  set κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  set μ := TauCeti.Probability.markovChainLaw ν κ
  have hcoord : ∀ n : ℕ, Measurable (fun ω : ℕ → Ω ↦ ω n) := measurable_pi_apply
  have hmass (m : ℕ) (w : Fin (m + 1) → Ω) :
      μ.real {ω : ℕ → Ω | ∀ k : Fin (m + 1), ω k = w k} =
        σ (w 0) * ∏ k : Fin m, P (w k.castSucc) (w k.succ) := by
    have hpref := Measure.markovChainLaw_prefixLaw_singleton ν κ m w
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun k ↦ (hcoord k).aemeasurable) w] at hpref
    have hν : ν {w 0} = ENNReal.ofReal (σ (w 0)) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hσ.toPMF_apply]
    have hκ (k : Fin m) :
        κ (w k.castSucc) {w k.succ} = ENNReal.ofReal (P (w k.castSucc) (w k.succ)) := by
      rw [Matrix.rowStochastic.toKernel_apply_singleton,
        ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply hP]
    rw [Measure.real, hpref, hν]
    simp_rw [hκ]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hP.nonneg _ _),
      ← ENNReal.ofReal_mul (hσ.nonneg (w 0)),
      ENNReal.toReal_ofReal (mul_nonneg (hσ.nonneg _)
        (Finset.prod_nonneg fun k _ ↦ hP.nonneg _ _))]
  refine ⟨hP, hcoord, fun n i ↦ ?_⟩
  have hset : {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k.castSucc = i k.castSucc} =
      {ω : ℕ → Ω | ∀ k : Fin (n + 1), ω k = Fin.init i k} := by
    ext ω; simp [Fin.init, Fin.val_castSucc]
  rw [hmass (n + 1) i, hset, hmass n (Fin.init i), Fin.prod_univ_castSucc]
  have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
  simp only [Fin.init, Fin.castSucc_zero, hsucc, Fin.succ_castSucc]
  ring

/-- The canonical realization under `TauCeti.Probability.markovChainLaw` has initial marginal
distribution `chainDist ... 0 = σ`. -/
@[simp, grind =]
theorem chainDist_markovChainLaw_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P : Matrix Ω Ω ℝ} {σ : Ω → ℝ}
    (hP : IsStochasticMatrix P) (hσ : IsProbDist σ) :
    chainDist
      (TauCeti.Probability.markovChainLaw hσ.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))
      (fun n (ω : ℕ → Ω) ↦ ω n) 0 = σ := by
  ext j
  have heval := TauCeti.Probability.markovChainLaw_map_eval_zero hσ.toPMF.toMeasure
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
  have happ := congrArg (fun m : Measure Ω ↦ m {j}) heval
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton j)] at happ
  change ((TauCeti.Probability.markovChainLaw hσ.toPMF.toMeasure
    (Matrix.rowStochastic.toKernel hP.toRowStochastic) {ω | ω 0 = j})).toReal = σ j
  rw [show {ω : ℕ → Ω | ω 0 = j} = (fun ω : ℕ → Ω ↦ ω 0) ⁻¹' {j} from rfl, happ,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), hσ.toPMF_apply,
    ENNReal.toReal_ofReal (hσ.nonneg j)]

/-- Conversely, every `IsTimeHomogeneousMarkovChain` induces the canonical path-space measure
`TauCeti.Probability.markovChainLaw` from `μ.map (X 0)` and the matrix transition kernel. -/
theorem IsTimeHomogeneousMarkovChain.map_eq_markovChainLaw {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (h : IsTimeHomogeneousMarkovChain μ X P) :
    μ.map (fun ω n ↦ X n ω) =
      TauCeti.Probability.markovChainLaw (μ.map (X 0))
        (Matrix.rowStochastic.toKernel h.isStochastic.toRowStochastic) := by
  set ν := μ.map (X 0)
  set κ := Matrix.rowStochastic.toKernel h.isStochastic.toRowStochastic
  have hXae : ∀ n, AEMeasurable (X n) μ := fun n ↦ (h.measurable_step n).aemeasurable
  refine ((TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton ν κ hXae).mpr
    fun n w ↦ ?_).map_eq
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hXae w]
  have hreal := h.cylinder_eq_mul_prod n w
  have hlt : μ {ω | ∀ k : Fin (n + 1), X k ω = w k} ≠ ∞ := measure_ne_top μ _
  have hc0 : 0 ≤ chainDist μ X 0 (w 0) := measureReal_nonneg
  rw [← ofReal_measureReal hlt, hreal, ENNReal.ofReal_mul hc0,
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ h.isStochastic.nonneg _ _)]
  congr 1
  · rw [chainDist_apply, ofReal_measureReal (measure_ne_top μ _),
      Measure.map_apply (h.measurable_step 0) (measurableSet_singleton (w 0))]
    rfl
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
      IsStochasticMatrix.coe_toRowStochastic_apply h.isStochastic]

end TimeHomogeneousMarkovChains

/-! ### 3. Transition digraph, directed walks, irreducibility, aperiodicity, and ergodicity -/

section TransitionDigraphAndErgodicity

universe u

/-- The underlying transition digraph $G(P)$ of a real square matrix $P$, with a directed edge from
state $i$ to state $j$ if and only if $P(i, j) > 0$. -/
def transitionDigraph {Ω : Type*} (P : Matrix Ω Ω ℝ) : Digraph Ω where
  Adj i j := 0 < P i j

/-- Definitional unfolding of `transitionDigraph`. -/
lemma transitionDigraph_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    transitionDigraph P = { Adj := fun i j ↦ 0 < P i j } :=
  rfl

/-- Adjacency in `transitionDigraph P` holds iff $P(i, j) > 0$. -/
@[simp, grind =]
lemma transitionDigraph_adj {Ω : Type*} (P : Matrix Ω Ω ℝ) (i j : Ω) :
    (transitionDigraph P).Adj i j ↔ 0 < P i j :=
  Iff.rfl

/-- Directed walks in the transition digraph $G(P)$: a sequence of positive-probability steps
$P(u_0, u_1) > 0, \dots, P(u_{m-1}, u_m) > 0$ from $u$ to $v$. -/
inductive TransitionWalk {Ω : Type u} (P : Matrix Ω Ω ℝ) : Ω → Ω → Type u
  /-- The trivial zero-step walk at vertex $u$. -/
  | nil {u : Ω} : TransitionWalk P u u
  /-- Prepending a positive-probability edge $u \to v$ ($P(u, v) > 0$) to a walk from $v$ to $w$. -/
  | cons {u v w : Ω} (h : 0 < P u v) (rest : TransitionWalk P v w) : TransitionWalk P u w

/-- Number of edges in a `TransitionWalk`. -/
def TransitionWalk.length {Ω : Type*} {P : Matrix Ω Ω ℝ} :
    ∀ {u v : Ω}, TransitionWalk P u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ rest => rest.length + 1

/-- Length of the trivial walk `TransitionWalk.nil` is $0$. -/
@[simp, grind =]
lemma TransitionWalk.length_nil {Ω : Type*} {P : Matrix Ω Ω ℝ} {u : Ω} :
    (TransitionWalk.nil (P := P) (u := u)).length = 0 :=
  rfl

/-- Length of `TransitionWalk.cons h rest` is `rest.length + 1`. -/
@[simp, grind =]
lemma TransitionWalk.length_cons {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v w : Ω}
    (h : 0 < P u v) (rest : TransitionWalk P v w) :
    (TransitionWalk.cons h rest).length = rest.length + 1 :=
  rfl

/-- Concatenation of two directed walks in $G(P)$. -/
def TransitionWalk.append {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v w : Ω} :
    TransitionWalk P u v → TransitionWalk P v w → TransitionWalk P u w
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

/-- Concatenating `TransitionWalk.nil` on the left is the identity. -/
@[simp, grind =]
lemma TransitionWalk.nil_append {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v : Ω}
    (q : TransitionWalk P u v) :
    (TransitionWalk.nil (P := P)).append q = q :=
  rfl

/-- Concatenating `TransitionWalk.cons` on the left prepends the first edge. -/
@[simp, grind =]
lemma TransitionWalk.cons_append {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v w z : Ω}
    (h : 0 < P u v) (p : TransitionWalk P v w) (q : TransitionWalk P w z) :
    (TransitionWalk.cons h p).append q = TransitionWalk.cons h (p.append q) :=
  rfl

/-- Length of concatenated walks equals the sum of their lengths. -/
@[simp, grind =]
lemma TransitionWalk.length_append {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v w : Ω}
    (p : TransitionWalk P u v) (q : TransitionWalk P v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Nat.add_right_comm]

/-- A zero-length walk forces its start and end states to coincide. -/
lemma TransitionWalk.eq_of_length_eq_zero {Ω : Type*} {P : Matrix Ω Ω ℝ} {u v : Ω}
    (w : TransitionWalk P u v) (hw : w.length = 0) : u = v := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at hw

/-- For an entrywise nonnegative matrix $P$ on a finite state space and any $m \ge 1$, there exists
a directed walk from $u$ to $v$ of length $m$ if and only if $(P^m)(u, v) > 0$. -/
theorem exists_transitionWalk_iff_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : ∀ i j, 0 ≤ P i j) {u v : Ω} {m : ℕ} (_hm : 1 ≤ m) :
    (∃ w : TransitionWalk P u v, w.length = m) ↔ 0 < (P ^ m) u v := by
  clear _hm
  induction m generalizing u v with
  | zero =>
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hpos ↦ ?_⟩
    · cases w with
      | nil => simp
      | cons _ _ => simp at hw
    · by_cases huv : u = v
      · subst huv; exact ⟨.nil, rfl⟩
      · simp [pow_zero, huv] at hpos
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hpos ↦ ?_⟩
    · cases w with
      | nil => simp at hw
      | @cons _ x _ hux rest =>
        simp only [TransitionWalk.length_cons, Nat.add_right_cancel_iff] at hw
        have hrest : 0 < (P ^ m) x v := (ih (u := x) (v := v)).mp ⟨rest, hw⟩
        exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hP u y) (Matrix.pow_apply_nonneg hP m y v))
          ⟨x, Finset.mem_univ x, mul_pos hux hrest⟩
    · obtain ⟨x, _, hxpos⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun y _ ↦ mul_nonneg (hP u y) (Matrix.pow_apply_nonneg hP m y v))).mp hpos
      have hux : 0 < P u x := by
        by_contra! hle
        have h0 : P u x = 0 := le_antisymm hle (hP u x)
        simp [h0] at hxpos
      have hxv : 0 < (P ^ m) x v := by
        by_contra! hle
        have h0 : (P ^ m) x v = 0 := le_antisymm hle (Matrix.pow_apply_nonneg hP m x v)
        simp [h0] at hxpos
      obtain ⟨rest, hrest⟩ := (ih (u := x) (v := v)).mpr hxv
      exact ⟨.cons hux rest, by simp [hrest]⟩

/-- Every directed walk $w$ of positive length in $G(P)$ for an entrywise nonnegative matrix $P$
yields a strictly positive entry $(P^{|w|})(u, v) > 0$. -/
theorem pow_apply_pos_of_transitionWalk {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : ∀ i j, 0 ≤ P i j) {u v : Ω} (w : TransitionWalk P u v)
    (hw : 1 ≤ w.length) :
    0 < (P ^ w.length) u v :=
  (exists_transitionWalk_iff_pow_pos hP hw).mp ⟨w, rfl⟩

/-- Path-positivity in conditional-probability form: for any time-homogeneous Markov chain $(X_n)$
with transition matrix $P$, any directed walk $w$ from $u$ to $v$ of length $|w| \ge 1$ in $G(P)$,
and any time $n \ge 0$ with $\mu\{X_n = u\} \ne 0$, the conditional probability
$\mu[X_{n + |w|} = v \mid X_n = u]$ is strictly positive. -/
theorem cond_pos_of_transitionWalk {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ} (h : IsTimeHomogeneousMarkovChain μ X P)
    {u v : Ω} (w : TransitionWalk P u v) (hw : 1 ≤ w.length) (n : ℕ)
    (hpos : μ {ω | X n ω = u} ≠ 0) :
    0 < (μ[|{ω | X n ω = u}]).real {ω | X (n + w.length) ω = v} := by
  classical
  rw [h.cond_add_eq_pow_apply n w.length u v hpos]
  exact pow_apply_pos_of_transitionWalk h.isStochastic.nonneg w hw

/-- The set $A_{ss}$ of positive lengths of directed walks in $G(P)$ starting at $s$ and ending
back at $s$. -/
def returnWalkLengths {Ω : Type*} (P : Matrix Ω Ω ℝ) (s : Ω) : Set ℕ :=
  {k : ℕ | ∃ w : TransitionWalk P s s, 1 ≤ w.length ∧ w.length = k}

/-- Definitional unfolding of `returnWalkLengths`. -/
lemma returnWalkLengths_def {Ω : Type*} (P : Matrix Ω Ω ℝ) (s : Ω) :
    returnWalkLengths P s =
      {k : ℕ | ∃ w : TransitionWalk P s s, 1 ≤ w.length ∧ w.length = k} :=
  rfl

/-- Membership characterization for `returnWalkLengths`. -/
@[simp, grind =]
lemma mem_returnWalkLengths_iff {Ω : Type*} {P : Matrix Ω Ω ℝ} {s : Ω} {k : ℕ} :
    k ∈ returnWalkLengths P s ↔ ∃ w : TransitionWalk P s s, 1 ≤ w.length ∧ w.length = k :=
  Iff.rfl

/-- Every element of `returnWalkLengths P s` is strictly positive. -/
lemma pos_of_mem_returnWalkLengths {Ω : Type*} {P : Matrix Ω Ω ℝ} {s : Ω} {k : ℕ}
    (hk : k ∈ returnWalkLengths P s) : 0 < k := by
  obtain ⟨_, h1, rfl⟩ := hk
  omega

/-- For an entrywise nonnegative matrix $P$ on a finite state space, `returnWalkLengths P s`
coincides with $\{k \ge 1 \mid (P^k)(s, s) > 0\}$. -/
theorem mem_returnWalkLengths_iff_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : ∀ i j, 0 ≤ P i j) (s : Ω) (k : ℕ) :
    k ∈ returnWalkLengths P s ↔ 1 ≤ k ∧ 0 < (P ^ k) s s := by
  rw [mem_returnWalkLengths_iff]
  refine ⟨fun ⟨w, hw1, hwk⟩ ↦ ⟨hwk ▸ hw1, hwk ▸ pow_apply_pos_of_transitionWalk hP w hw1⟩,
    fun ⟨hk1, hpos⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (exists_transitionWalk_iff_pow_pos hP hk1).mpr hpos
  exact ⟨w, hk1, rfl⟩

/-- Graph-theoretic irreducibility: $P$ has nonnegative entries and $G(P)$ is strongly connected
via non-trivial directed walks between every ordered pair of states. -/
def IsGraphIrreducible {Ω : Type*} (P : Matrix Ω Ω ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i j : Ω, ∃ w : TransitionWalk P i j, 1 ≤ w.length

/-- Definitional unfolding of `IsGraphIrreducible`. -/
lemma isGraphIrreducible_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    IsGraphIrreducible P =
      ((∀ i j, 0 ≤ P i j) ∧ ∀ i j : Ω, ∃ w : TransitionWalk P i j, 1 ≤ w.length) :=
  rfl

/-- Equivalence characterization of `IsGraphIrreducible`. -/
@[simp, grind =]
lemma isGraphIrreducible_iff {Ω : Type*} {P : Matrix Ω Ω ℝ} :
    IsGraphIrreducible P ↔
      (∀ i j, 0 ≤ P i j) ∧ ∀ i j : Ω, ∃ w : TransitionWalk P i j, 1 ≤ w.length :=
  Iff.rfl

/-- Graph-theoretic aperiodicity: for every state $s \in \Omega$, the greatest common divisor of
the lengths of all positive-length closed walks at $s$ in $G(P)$ equals $1$. -/
def IsGraphAperiodic {Ω : Type*} (P : Matrix Ω Ω ℝ) : Prop :=
  ∀ s : Ω, Nat.setGcd (returnWalkLengths P s) = 1

/-- Definitional unfolding of `IsGraphAperiodic`. -/
lemma isGraphAperiodic_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    IsGraphAperiodic P = ∀ s : Ω, Nat.setGcd (returnWalkLengths P s) = 1 :=
  rfl

/-- Equivalence characterization of `IsGraphAperiodic`. -/
@[simp, grind =]
lemma isGraphAperiodic_iff {Ω : Type*} {P : Matrix Ω Ω ℝ} :
    IsGraphAperiodic P ↔ ∀ s : Ω, Nat.setGcd (returnWalkLengths P s) = 1 :=
  Iff.rfl

/-- A matrix (or its associated finite Markov chain) is *ergodic* if it is both graph-irreducible
and graph-aperiodic. -/
def IsErgodic {Ω : Type*} (P : Matrix Ω Ω ℝ) : Prop :=
  IsGraphIrreducible P ∧ IsGraphAperiodic P

/-- Definitional unfolding of `IsErgodic`. -/
lemma isErgodic_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    IsErgodic P = (IsGraphIrreducible P ∧ IsGraphAperiodic P) :=
  rfl

/-- Equivalence characterization of `IsErgodic`. -/
@[simp, grind =]
lemma isErgodic_iff {Ω : Type*} {P : Matrix Ω Ω ℝ} :
    IsErgodic P ↔ IsGraphIrreducible P ∧ IsGraphAperiodic P :=
  Iff.rfl

private noncomputable def transitionWalkToQuiverPath {Ω : Type*} {P : Matrix Ω Ω ℝ} :
    ∀ {u v : Ω}, TransitionWalk P u v → @Quiver.Path Ω P.toQuiver u v
  | _, _, .nil => @Quiver.Path.nil Ω P.toQuiver _
  | _, _, .cons h rest =>
    @Quiver.Path.comp Ω P.toQuiver _ _ _
      (@Quiver.Hom.toPath Ω P.toQuiver _ _ (PLift.up h))
      (transitionWalkToQuiverPath rest)

private lemma length_transitionWalkToQuiverPath {Ω : Type*} {P : Matrix Ω Ω ℝ}
    {u v : Ω} (w : TransitionWalk P u v) :
    @Quiver.Path.length Ω P.toQuiver _ _ (transitionWalkToQuiverPath w) = w.length := by
  induction w with
  | nil => rfl
  | cons h rest ih =>
    let _ : Quiver Ω := P.toQuiver
    change ((Quiver.Hom.toPath (PLift.up h)).comp (transitionWalkToQuiverPath rest)).length =
      rest.length + 1
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, ih, Nat.add_comm]

private noncomputable def quiverPathToTransitionWalk {Ω : Type*} {P : Matrix Ω Ω ℝ} {u : Ω} :
    ∀ {v : Ω}, @Quiver.Path Ω P.toQuiver u v → TransitionWalk P u v := by
  let _ : Quiver Ω := P.toQuiver
  intro v p
  induction p with
  | nil => exact .nil
  | cons p e ih => exact ih.append (.cons e.down .nil)

private lemma length_quiverPathToTransitionWalk {Ω : Type*} {P : Matrix Ω Ω ℝ}
    {u v : Ω} (p : @Quiver.Path Ω P.toQuiver u v) :
    (quiverPathToTransitionWalk p).length = @Quiver.Path.length Ω P.toQuiver u v p := by
  let _ : Quiver Ω := P.toQuiver
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((quiverPathToTransitionWalk p).append (.cons e.down .nil)).length = p.length + 1
    rw [TransitionWalk.length_append, ih]
    rfl

/-- Equivalence between `IsGraphIrreducible P` and Mathlib's `Matrix.IsIrreducible P`. -/
theorem isGraphIrreducible_iff_isIrreducible {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    IsGraphIrreducible P ↔ P.IsIrreducible := by
  let _ : Quiver Ω := P.toQuiver
  refine ⟨fun ⟨hnn, hwalk⟩ ↦ ⟨hnn, fun i j ↦ ?_⟩, fun ⟨hnn, hconn⟩ ↦ ⟨hnn, fun i j ↦ ?_⟩⟩
  · obtain ⟨w, hw1⟩ := hwalk i j
    refine ⟨transitionWalkToQuiverPath w, ?_⟩
    have hlen := length_transitionWalkToQuiverPath w
    omega
  · obtain ⟨p, hp⟩ := hconn i j
    refine ⟨quiverPathToTransitionWalk p, ?_⟩
    have hlen := length_quiverPathToTransitionWalk p
    omega

/-- For a row-stochastic matrix $P$ on a finite state space, `IsGraphIrreducible P` is equivalent
to the existence of a directed walk between every pair of states. -/
theorem isGraphIrreducible_iff_forall_nonempty_walk {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    IsGraphIrreducible P ↔ ∀ i j : Ω, Nonempty (TransitionWalk P i j) := by
  refine ⟨fun ⟨_, hwalk⟩ i j ↦ let ⟨w, _⟩ := hwalk i j; ⟨w⟩,
    fun hconn ↦ ⟨hP.nonneg, fun i j ↦ ?_⟩⟩
  obtain ⟨k, hik⟩ := IsProbDist.exists_pos ⟨fun k ↦ hP.nonneg i k, hP.row_sum i⟩
  obtain ⟨w⟩ := hconn k j
  exact ⟨.cons hik w, by simp⟩

/-- Return walk lengths are closed under addition by walk concatenation. -/
theorem add_mem_returnWalkLengths {Ω : Type*} {P : Matrix Ω Ω ℝ} {i : Ω} {a b : ℕ}
    (ha : a ∈ returnWalkLengths P i) (hb : b ∈ returnWalkLengths P i) :
    a + b ∈ returnWalkLengths P i := by
  obtain ⟨w₁, hw₁, rfl⟩ := ha
  obtain ⟨w₂, _, rfl⟩ := hb
  exact ⟨w₁.append w₂, by rw [TransitionWalk.length_append]; omega,
    TransitionWalk.length_append w₁ w₂⟩

/-- Equivalence between `IsGraphAperiodic P` and `Matrix.IsAperiodic P` for any entrywise
nonnegative matrix $P$ on a finite state space. -/
theorem isGraphAperiodic_iff_isAperiodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    IsGraphAperiodic P ↔ P.IsAperiodic := by
  refine ⟨fun hAp s ↦ ?_, fun hAp s ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Nat.eventually_mem_of_setGcd_eq_one (fun _ ha _ hb ↦ add_mem_returnWalkLengths ha hb)
        (hAp s))
    refine ⟨max N 1, fun k hk ↦ ?_⟩
    exact ((mem_returnWalkLengths_iff_pow_pos hP s k).mp (hN k (le_of_max_le_left hk))).2
  · obtain ⟨N, hN⟩ := hAp s
    set k := max N 1
    have hk1 : k ∈ returnWalkLengths P s :=
      (mem_returnWalkLengths_iff_pow_pos hP s k).mpr
        ⟨le_max_right N 1, hN k (le_max_left N 1)⟩
    have hk2 : k + 1 ∈ returnWalkLengths P s :=
      (mem_returnWalkLengths_iff_pow_pos hP s (k + 1)).mpr
        ⟨by omega, hN (k + 1) (by omega)⟩
    have hd1 : Nat.setGcd (returnWalkLengths P s) ∣ k := Nat.setGcd_dvd_of_mem hk1
    have hd2 : Nat.setGcd (returnWalkLengths P s) ∣ k + 1 := Nat.setGcd_dvd_of_mem hk2
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hd1).mp hd2)

/-- Specialization of `isGraphAperiodic_iff_isAperiodic` to irreducible matrices. -/
theorem isGraphAperiodic_iff_isAperiodic_of_isIrreducible {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hIrr : P.IsIrreducible) :
    IsGraphAperiodic P ↔ P.IsAperiodic :=
  isGraphAperiodic_iff_isAperiodic hIrr.nonneg

/-- Equivalence between `IsErgodic P` and Mathlib's `Matrix.IsPrimitive P` on a finite state space.
-/
theorem isErgodic_iff_isPrimitive {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) :
    IsErgodic P ↔ P.IsPrimitive := by
  rw [isErgodic_iff, isGraphIrreducible_iff_isIrreducible,
    Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic]
  exact and_congr_right fun hIrr ↦ isGraphAperiodic_iff_isAperiodic hIrr.nonneg

/-- Every positive matrix is ergodic. -/
theorem IsPositiveMatrix.isErgodic {Ω : Type*} {P : Matrix Ω Ω ℝ} (hP : IsPositiveMatrix P) :
    IsErgodic P := by
  refine ⟨⟨hP.nonneg, fun i j ↦ ⟨.cons (hP i j) .nil, by simp⟩⟩, fun s ↦ ?_⟩
  have h1 : 1 ∈ returnWalkLengths P s := ⟨.cons (hP s s) .nil, le_rfl, rfl⟩
  exact Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem h1)

end TransitionDigraphAndErgodicity

/-! ### 4. Eventual positivity, positive-to-ergodic reduction, and necessity counterexamples -/

section EventualPositivityAndReduction

/-- Number-theoretic Frobenius / semigroup threshold: any nonlattice ($\gcd(A) = 1$) additively
closed set $A \subseteq \mathbb{N}$ contains all sufficiently large natural numbers. -/
theorem eventually_mem_of_nonlattice_add_closed (A : Set ℕ)
    (hgcd : Nat.setGcd A = 1) (hadd : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ A :=
  eventually_atTop.mp (Nat.eventually_mem_of_setGcd_eq_one hadd hgcd)

/-- Eventual strict positivity of powers of an ergodic transition matrix: applying
`eventually_mem_of_nonlattice_add_closed` to `returnWalkLengths P i` yields thresholds $N_i$, and
concatenating with a directed walk of length $l_{ij}$ from $i$ to $j$ shows that
$K = \max_{i, j} (N_i + l_{ij})$ ensures $P^l$ is positive for all $l \ge K$. -/
theorem exists_pos_pow_forall_ge_of_isErgodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hErg : IsErgodic P) :
    ∃ k : ℕ, ∀ l ≥ k, IsPositiveMatrix (P ^ l) := by
  obtain ⟨⟨hnn, hwalk⟩, hAp⟩ := hErg
  have hret (i : Ω) : ∃ N : ℕ, ∀ n ≥ N, n ∈ returnWalkLengths P i :=
    eventually_mem_of_nonlattice_add_closed (returnWalkLengths P i) (hAp i)
      (fun _ ha _ hb ↦ add_mem_returnWalkLengths ha hb)
  choose N hN using hret
  choose w hw1 using hwalk
  set K : ℕ := Finset.univ.sup fun p : Ω × Ω ↦ N p.1 + (w p.1 p.2).length
  refine ⟨K, fun l hl i j ↦ ?_⟩
  have hij_le : N i + (w i j).length ≤ l :=
    (Finset.le_sup (f := fun p : Ω × Ω ↦ N p.1 + (w p.1 p.2).length)
      (Finset.mem_univ (i, j))).trans hl
  obtain ⟨w_loop, _, hloop_len⟩ := hN i (l - (w i j).length) (by omega)
  have hcomb_len : (w_loop.append (w i j)).length = l := by
    rw [TransitionWalk.length_append, hloop_len]
    omega
  have hl_pos : 1 ≤ (w_loop.append (w i j)).length := by
    rw [TransitionWalk.length_append]
    have := hw1 i j
    omega
  rw [← hcomb_len]
  exact pow_apply_pos_of_transitionWalk hnn (w_loop.append (w i j)) hl_pos

/-- Strengthened form of `exists_pos_pow_forall_ge_of_isErgodic` with a positive exponent $k \ge 1$
(useful when applying positive-matrix theorems to $P^k$). -/
theorem exists_pos_pow_ge_one_forall_ge_of_isErgodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hErg : IsErgodic P) :
    ∃ k ≥ 1, ∀ l ≥ k, IsPositiveMatrix (P ^ l) := by
  obtain ⟨k, hk⟩ := exists_pos_pow_forall_ge_of_isErgodic hErg
  exact ⟨max k 1, le_max_right k 1, fun l hl ↦ hk l ((le_max_left k 1).trans hl)⟩

/-- General reduction from positive stochastic matrices to arbitrary matrices with a positive power
$P^k$ ($k \ge 1$): if $P^k$ admits a stationary probability distribution $\pi > 0$ such that
$(P^k)^m \to \Pi$ as $m \to \infty$, then $\pi$ is also the unique stationary distribution of $P$,
$P^n \to \Pi$ as $n \to \infty$, and $\sigma P^n \to \pi$ for every initial distribution
$\sigma$. -/
theorem fundamental_theorem_of_positive_case {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) {k : ℕ} (hk : 1 ≤ k) {π : Ω → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat_k : IsStationaryMeasure (P ^ k) π)
    (hπ_pos : ∀ i : Ω, 0 < π i)
    (hlim_k : Tendsto (fun m : ℕ ↦ (P ^ k) ^ m) atTop (𝓝 (stationaryMatrix π))) :
    (∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π') ∧
      IsStationaryMeasure P π ∧
      (∀ i : Ω, 0 < π i) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ → Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π)) := by
  have hk0 : 0 < k := hk
  -- First show any stationary probability distribution of P^k must equal π.
  have huniq_k : ∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure (P ^ k) π' → π' = π := by
    intro π' hπ'_prob hπ'_stat
    have hconv := (tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_k hπ'_prob).1
    have hconst : (fun m : ℕ ↦ π' ᵥ* (P ^ k) ^ m) = fun _ ↦ π' := by
      funext m
      exact hπ'_stat.pow m
    rw [hconst] at hconv
    exact tendsto_nhds_unique tendsto_const_nhds hconv
  -- Show π ᵥ* P is a stationary probability distribution of P^k, hence π ᵥ* P = π.
  have hπP_prob : IsProbDist (π ᵥ* P) := hP.vecMul_isProbDist hπ_prob
  have hπP_stat_k : IsStationaryMeasure (P ^ k) (π ᵥ* P) := by
    rw [isStationaryMeasure_iff, Matrix.vecMul_vecMul, ← pow_succ', pow_succ,
      ← Matrix.vecMul_vecMul, (isStationaryMeasure_iff (P ^ k) π).mp hπ_stat_k]
  have hπ_stat : IsStationaryMeasure P π := huniq_k (π ᵥ* P) hπP_prob hπP_stat_k
  -- Every stationary probability distribution of P is stationary for P^k, hence equals π.
  have huniq_P : ∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π' :=
    ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨h1, h2⟩ ↦ huniq_k π' h1 (h2.pow k)⟩
  -- Deduce P^n → stationaryMatrix π via Euclidean division n = k * (n / k) + (n % k).
  have hrem_lim (r : ℕ) :
      Tendsto (fun m : ℕ ↦ P ^ (k * m + r)) atTop (𝓝 (stationaryMatrix π)) := by
    have hmul : Tendsto (fun m : ℕ ↦ (P ^ k) ^ m * P ^ r) atTop
        (𝓝 (stationaryMatrix π * P ^ r)) :=
      (continuous_id.matrix_mul continuous_const).tendsto (stationaryMatrix π) |>.comp hlim_k
    rw [stationaryMatrix_mul_of_isStationaryMeasure (hπ_stat.pow r)] at hmul
    exact hmul.congr fun m ↦ by rw [← pow_mul, ← pow_add]
  have hlim_P : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) := by
    rw [tendsto_pow_stationaryMatrix_iff_forall_entry]
    intro i j
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrem_ij (r : Fin k) :
        ∃ M : ℕ, ∀ m ≥ M, dist ((P ^ (k * m + r.val)) i j) (π j) < ε :=
      Metric.tendsto_atTop.mp (tendsto_matrix_iff_forall_entry.mp (hrem_lim r.val) i j) ε hε
    choose M hM using hrem_ij
    set Mmax : ℕ := Finset.univ.sup M
    refine ⟨k * Mmax, fun n hn ↦ ?_⟩
    let r : Fin k := ⟨n % k, Nat.mod_lt n hk0⟩
    have hq_ge : M r ≤ n / k := by
      have h1 : M r ≤ Mmax := Finset.le_sup (f := M) (Finset.mem_univ r)
      have h2 : Mmax ≤ n / k := (Nat.le_div_iff_mul_le hk0).mpr (by rwa [Nat.mul_comm])
      exact h1.trans h2
    have hdiv : k * (n / k) + r.val = n := Nat.div_add_mod n k
    simpa [hdiv] using hM r (n / k) hq_ge
  exact ⟨huniq_P, hπ_stat, hπ_pos, hlim_P,
    fun σ hσ ↦ (tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_P hσ).1⟩

/-- Markov-chain corollary of `fundamental_theorem_of_positive_case`: for any
`IsTimeHomogeneousMarkovChain μ X P` under the hypotheses of
`fundamental_theorem_of_positive_case`, the marginal distribution `chainDist μ X n` converges to
$\pi$ as $n \to \infty$. -/
theorem tendsto_chainDist_of_positive_case {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain μ X P) {k : ℕ} (hk : 1 ≤ k) {π : Ω → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat_k : IsStationaryMeasure (P ^ k) π)
    (hπ_pos : ∀ i : Ω, 0 < π i)
    (hlim_k : Tendsto (fun m : ℕ ↦ (P ^ k) ^ m) atTop (𝓝 (stationaryMatrix π))) :
    Tendsto (fun n : ℕ ↦ chainDist μ X n) atTop (𝓝 π) := by
  have hconv := (fundamental_theorem_of_positive_case hMC.isStochastic hk hπ_prob hπ_stat_k
    hπ_pos hlim_k).2.2.2.2 (chainDist μ X 0) (isProbDist_chainDist (hMC.measurable_step 0))
  exact hconv.congr fun n ↦ (chainDist_eq_vecMul_pow hMC n).symm

end EventualPositivityAndReduction

/-! ### 5. Necessity counterexamples and non-vacuity witnesses on `Fin 2` -/

section NecessityCounterexamples

/-- Positive non-vacuity witness on `Fin 2`: `Matrix.flipChainFinTwo` is a positive, ergodic
row-stochastic matrix. -/
theorem isPositiveMatrix_flipChainFinTwo : IsPositiveMatrix Matrix.flipChainFinTwo := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipChainFinTwo_apply]

/-- `Matrix.flipChainFinTwo` is ergodic (`IsErgodic`). -/
theorem isErgodic_flipChainFinTwo : IsErgodic Matrix.flipChainFinTwo :=
  isPositiveMatrix_flipChainFinTwo.isErgodic

/-- Necessity of irreducibility: the 2-component identity matrix on `Fin 2` is not
graph-irreducible. -/
theorem not_isGraphIrreducible_one_fin_two :
    ¬ IsGraphIrreducible (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isGraphIrreducible_iff_isIrreducible]
  intro hIrr
  obtain ⟨k, _, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (hIrr.nonneg)).mp hIrr 0 1
  rw [one_pow, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hpos
  exact lt_irrefl 0 hpos

/-- Necessity of irreducibility for initial-distribution-independent convergence: for the
2-component identity chain on `Fin 2`, there is no limiting distribution $\pi$ to which every
initial distribution $\sigma$ converges. -/
theorem not_exists_limit_dist_one_fin_two :
    ¬ ∃ π : Fin 2 → ℝ, ∀ σ : Fin 2 → ℝ, IsProbDist σ →
      Tendsto (fun n : ℕ ↦ σ ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ n) atTop (𝓝 π) := by
  rintro ⟨π, hπ⟩
  have h0 : Tendsto (fun _ : ℕ ↦ (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) atTop (𝓝 π) := by
    simpa [one_pow, Matrix.vecMul_one] using hπ (Pi.single 0 1) (isProbDist_pi_single 0)
  have h1 : Tendsto (fun _ : ℕ ↦ (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) atTop (𝓝 π) := by
    simpa [one_pow, Matrix.vecMul_one] using hπ (Pi.single 1 1) (isProbDist_pi_single 1)
  have heq : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) = Pi.single (1 : Fin 2) (1 : ℝ) :=
    (tendsto_nhds_unique tendsto_const_nhds h0).trans
      (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have h00 := congr_fun heq 0
  simp at h00

/-- The bipartite 2-state swap chain `ProbabilityTheory.swapMatrixFinTwo` is graph-irreducible. -/
theorem isGraphIrreducible_swapMatrixFinTwo :
    IsGraphIrreducible swapMatrixFinTwo :=
  (isGraphIrreducible_iff_isIrreducible swapMatrixFinTwo).mpr Matrix.isIrreducible_swapMatrixFinTwo

/-- The bipartite 2-state swap chain `ProbabilityTheory.swapMatrixFinTwo` is not graph-aperiodic.
-/
theorem not_isGraphAperiodic_swapMatrixFinTwo :
    ¬ IsGraphAperiodic swapMatrixFinTwo := by
  rw [isGraphAperiodic_iff_isAperiodic isStochasticMatrix_swapMatrixFinTwo.nonneg]
  exact Matrix.not_isAperiodic_swapMatrixFinTwo

/-- The bipartite 2-state swap chain `ProbabilityTheory.swapMatrixFinTwo` admits a unique
stationary probability distribution, namely $(1/2, 1/2)$. -/
theorem existsUnique_stationary_swapMatrixFinTwo :
    ∃! π : Fin 2 → ℝ, IsProbDist π ∧ IsStationaryMeasure swapMatrixFinTwo π := by
  refine ⟨fun _ ↦ 1 / 2,
    ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, isStationaryMeasure_swapMatrixFinTwo⟩,
    fun π ⟨hprob, hstat⟩ ↦ ?_⟩
  have heq := Matrix.isUnichain_swapMatrixFinTwo.eq_stationary hprob hstat
  rwa [Matrix.stationary_swapMatrixFinTwo] at heq

/-- Necessity of aperiodicity: starting from `![1, 0]` on `Fin 2`, the bipartite swap chain
`ProbabilityTheory.swapMatrixFinTwo` alternates between states $0$ and $1$ and fails to converge to
its unique stationary distribution $(1/2, 1/2)$. -/
theorem not_tendsto_swapMatrixFinTwo_from_zero :
    ¬ Tendsto (fun n : ℕ ↦ (![1, 0] : Fin 2 → ℝ) ᵥ* swapMatrixFinTwo ^ n) atTop
      (𝓝 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  intro hlim
  have hcoord0 : Tendsto (fun n : ℕ ↦ ((![1, 0] : Fin 2 → ℝ) ᵥ* swapMatrixFinTwo ^ n) 0) atTop
      (𝓝 (1 / 2 : ℝ)) :=
    (tendsto_pi_nhds.mp hlim) 0
  have hsq : swapMatrixFinTwo ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply,
        Matrix.one_apply]
  have heven : ∀ m : ℕ, ((![1, 0] : Fin 2 → ℝ) ᵥ* swapMatrixFinTwo ^ (2 * m)) 0 = 1 := by
    intro m
    rw [pow_mul, hsq, one_pow, Matrix.vecMul_one]
    rfl
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hsub := hcoord0.comp hmul2
  simp only [Function.comp_def, heven] at hsub
  have h1 : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hsub
  norm_num at h1

end NecessityCounterexamples

end Papers.arxiv_2204_00784
