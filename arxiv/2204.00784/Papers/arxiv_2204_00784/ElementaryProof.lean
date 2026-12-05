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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2204_00784.Preliminaries

/-!
# Elementary Column-Contraction Proof and Mixing-Time Bounds

This module formalizes Section 3 ("A simple and elementary proof") of Somenath Biswas,
*"Various proofs of the Fundamental Theorem of Markov Chains"* (`arXiv:2204.00784v1`), in Lean with
standard axioms.

Following Markov's 1906 column-averaging argument (as presented via Panconesi and Gilat), we study
the column minima $m^{(i)}$, column maxima $M^{(i)}$, and column oscillations
$\Delta^{(i)} = M^{(i)} - m^{(i)}$ of powers $P^i$ of a positive row-stochastic matrix $P$, derive
both the two-sided contraction rate $(1 - 2 p_{\min})$ and Yogesh Dahiya's one-sided simplification,
establish convergence of $P^n$ to a rank-one positive stationary matrix $P^\infty = \Pi$, deduce the
full Fundamental Theorem of Markov Chains for arbitrary finite ergodic chains, and prove the
resulting quantitative mixing-time bounds together with the $n$-dimensional hypercube antipodal
transition-probability witness showing why the $p_{\min}$-based bound fails to certify rapid mixing
on exponentially large state spaces.

## Main declarations

* **Column extrema, oscillation, and minimum matrix entry**:
  * `Papers.«arxiv-2204.00784».colMin`, `Papers.«arxiv-2204.00784».colMax`,
    `Papers.«arxiv-2204.00784».colOsc`, `Papers.«arxiv-2204.00784».maxColOsc`,
    `Papers.«arxiv-2204.00784».minEntry`.
  * Basic extrema and $p_{\min}$ bounds:
    `Papers.«arxiv-2204.00784».colMin_le_pow_apply`,
    `Papers.«arxiv-2204.00784».pow_apply_le_colMax`,
    `Papers.«arxiv-2204.00784».colOsc_nonneg`,
    `Papers.«arxiv-2204.00784».colOsc_le_one_of_isStochasticMatrix`,
    `Papers.«arxiv-2204.00784».colMin_pos_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».colMax_lt_one_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».minEntry_pos_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».two_mul_minEntry_le_one`,
    `Papers.«arxiv-2204.00784».one_sub_two_mul_minEntry_mem_Ioo`.
* **Monotonicity, contraction, Dahiya's simplification, and column limits**:
  * `Papers.«arxiv-2204.00784».colMin_le_succ`,
    `Papers.«arxiv-2204.00784».monotone_colMin`,
    `Papers.«arxiv-2204.00784».colMax_succ_le`,
    `Papers.«arxiv-2204.00784».antitone_colMax`.
  * `Papers.«arxiv-2204.00784».colMin_succ_ge_add_minEntry_mul_colOsc`,
    `Papers.«arxiv-2204.00784».colMax_succ_le_sub_minEntry_mul_colOsc`,
    `Papers.«arxiv-2204.00784».colOsc_succ_le_one_sub_two_mul_minEntry`,
    `Papers.«arxiv-2204.00784».colOsc_le_one_sub_two_mul_minEntry_pow`,
    `Papers.«arxiv-2204.00784».maxColOsc_le_one_sub_two_mul_minEntry_pow`.
  * `Papers.«arxiv-2204.00784».colOsc_succ_le_one_sub_minEntry`,
    `Papers.«arxiv-2204.00784».colOsc_le_one_sub_minEntry_pow`,
    `Papers.«arxiv-2204.00784».tendsto_colOsc_zero_of_colMin_succ_ge`,
    `Papers.«arxiv-2204.00784».tendsto_colOsc_zero`,
    `Papers.«arxiv-2204.00784».exists_tendsto_col_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».exists_oscillating_zero_diff_not_tendsto`.
* **Limiting matrix $P^\infty$, propagated distributions $\sigma^{(i)}$, and Theorem 1**:
  * `Papers.«arxiv-2204.00784».distIter`,
    `Papers.«arxiv-2204.00784».distIter_eq_vecMul_pow`,
    `Papers.«arxiv-2204.00784».exists_stationary_limit_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».stationary_lt_one_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».proposition_matrix_P_infinity`,
    `Papers.«arxiv-2204.00784».fundamental_theorem_elementary`,
    `Papers.«arxiv-2204.00784».tendsto_chainDist_elementary`.
* **Mixing-time bounds and hypercube random walk witness**:
  * `Papers.«arxiv-2204.00784».stdMixingTime`,
    `Papers.«arxiv-2204.00784».abs_pow_apply_sub_stationary_le_colOsc`,
    `Papers.«arxiv-2204.00784».maxTvDist_le_half_card_mul_maxColOsc`,
    `Papers.«arxiv-2204.00784».maxTvDist_le_card_mul_maxColOsc`,
    `Papers.«arxiv-2204.00784».maxTvDist_le_of_log_bound`,
    `Papers.«arxiv-2204.00784».mixingTime_le_of_isPositiveMatrix`,
    `Papers.«arxiv-2204.00784».positivityExponent`,
    `Papers.«arxiv-2204.00784».one_le_positivityExponent`,
    `Papers.«arxiv-2204.00784».isPositiveMatrix_pow_positivityExponent`,
    `Papers.«arxiv-2204.00784».mixingTime_le_of_isErgodic`.
  * `Papers.«arxiv-2204.00784».hypercubeWalkMatrix`,
    `Papers.«arxiv-2204.00784».isStochasticMatrix_hypercubeWalkMatrix`,
    `Papers.«arxiv-2204.00784».hypercubeWalkMatrix_pow_antipodal`,
    `Papers.«arxiv-2204.00784».lazyChain_hypercubeWalkMatrix_pow_antipodal`,
    `Papers.«arxiv-2204.00784».isErgodic_lazyChain_hypercubeWalkMatrix`,
    `Papers.«arxiv-2204.00784».positivityExponent_lazyChain_hypercubeWalkMatrix`,
    `Papers.«arxiv-2204.00784».minEntry_lazyChain_hypercubeWalkMatrix_pow_le`.

## Source correspondence

* `markov-thm-5.tex`, Section 3 (lines 292–597):
  * Proposition 5 (`\label{matrix-P-infinity}`, lines 314–328, 445–497):
    `distIter`, `exists_stationary_limit_of_isPositiveMatrix`,
    `stationary_lt_one_of_isPositiveMatrix`, `proposition_matrix_P_infinity`.
  * Claim 6 (`\label{P-infinity}`, lines 333–341, 360–422):
    * Part (a): `colMin_le_succ`, `monotone_colMin`.
    * Part (b): `colMax_succ_le`, `antitone_colMax`.
    * Equation (1) (`\label{min-entry}`, line 389): `colMin_succ_ge_add_minEntry_mul_colOsc`.
    * Equation (2) (`\label{max-entry}`, line 405): `colMax_succ_le_sub_minEntry_mul_colOsc`.
    * Two-sided contraction & Equation (3) (`\label{exp-rate}`, lines 413–419):
      `colOsc_succ_le_one_sub_two_mul_minEntry`, `colOsc_le_one_sub_two_mul_minEntry_pow`,
      `one_sub_two_mul_minEntry_mem_Ioo`.
    * Part (c): `tendsto_colOsc_zero`.
  * Corollary 7 (`\label{pi-k}`, lines 343–356):
    `exists_tendsto_col_of_isPositiveMatrix`, `exists_oscillating_zero_diff_not_tendsto`.
  * Yogesh Dahiya's simplification (lines 501–516):
    `colOsc_succ_le_one_sub_minEntry`, `colOsc_le_one_sub_minEntry_pow`,
    `tendsto_colOsc_zero_of_colMin_succ_ge`.
  * Theorem 1 via Section 3 (lines 214–220, 288–290, 496):
    `fundamental_theorem_elementary`, `tendsto_chainDist_elementary`.
  * Subsection 3.2 mixing-time analysis and Equation (4) (`\label{mix-time}`, lines 517–563):
    `stdMixingTime`, `abs_pow_apply_sub_stationary_le_colOsc`,
    `maxTvDist_le_half_card_mul_maxColOsc`, `maxTvDist_le_card_mul_maxColOsc`,
    `maxTvDist_le_of_log_bound`, `mixingTime_le_of_isPositiveMatrix`,
    `positivityExponent`, `mixingTime_le_of_isErgodic`.
  * Subsection 3.2 $n$-dimensional hypercube random walk witness (lines 569–596 & Footnote 5):
    `hypercubeWalkMatrix`, `isStochasticMatrix_hypercubeWalkMatrix`,
    `hypercubeWalkMatrix_pow_antipodal`, `lazyChain_hypercubeWalkMatrix_pow_antipodal`,
    `positivityExponent_lazyChain_hypercubeWalkMatrix`,
    `minEntry_lazyChain_hypercubeWalkMatrix_pow_le`.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Column extrema, oscillation, and minimum matrix entry -/

section ColumnExtremaAndMinEntry

/-- Minimum entry $m^{(i)}_k = \min_{r \in \Omega} (P^i)(r, k)$ of column $k$ of the $i$-th matrix
power $P^i$ on a nonempty finite state space $\Omega$. -/
noncomputable def colMin {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun r : Ω ↦ (P ^ i) r k)

/-- Definitional unfolding of `colMin`. -/
lemma colMin_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) :
    colMin P i k = Finset.univ.inf' Finset.univ_nonempty (fun r : Ω ↦ (P ^ i) r k) :=
  rfl

/-- Maximum entry $M^{(i)}_k = \max_{r \in \Omega} (P^i)(r, k)$ of column $k$ of the $i$-th matrix
power $P^i$ on a nonempty finite state space $\Omega$. -/
noncomputable def colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun r : Ω ↦ (P ^ i) r k)

/-- Definitional unfolding of `colMax`. -/
lemma colMax_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) :
    colMax P i k = Finset.univ.sup' Finset.univ_nonempty (fun r : Ω ↦ (P ^ i) r k) :=
  rfl

/-- Oscillation $\Delta^{(i)}_k = M^{(i)}_k - m^{(i)}_k$ of column $k$ of $P^i$ on a nonempty
finite state space $\Omega$. -/
noncomputable def colOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) : ℝ :=
  colMax P i k - colMin P i k

/-- Definitional unfolding of `colOsc`. -/
lemma colOsc_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) (k : Ω) :
    colOsc P i k = colMax P i k - colMin P i k :=
  rfl

/-- Worst-case column oscillation $\max_{k \in \Omega} \Delta^{(i)}_k$ across all columns of $P^i$
on a nonempty finite state space $\Omega$. -/
noncomputable def maxColOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Ω ↦ colOsc P i k)

/-- Definitional unfolding of `maxColOsc`. -/
lemma maxColOsc_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    [DecidableEq Ω] (i : ℕ) :
    maxColOsc P i = Finset.univ.sup' Finset.univ_nonempty (fun k : Ω ↦ colOsc P i k) :=
  rfl

/-- Global minimum entry $p_{\min} = \min_{(r, s) \in \Omega \times \Omega} P(r, s)$ of a square
matrix $P$ on a nonempty finite state space $\Omega$. -/
noncomputable def minEntry {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Ω × Ω ↦ P p.1 p.2)

/-- Definitional unfolding of `minEntry`. -/
lemma minEntry_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) :
    minEntry P = Finset.univ.inf' Finset.univ_nonempty (fun p : Ω × Ω ↦ P p.1 p.2) :=
  rfl

/-- `colMin P i k` bounds every entry in column $k$ of $P^i$ from below. -/
lemma colMin_le_pow_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (r k : Ω) :
    colMin P i k ≤ (P ^ i) r k :=
  Finset.inf'_le (fun s : Ω ↦ (P ^ i) s k) (Finset.mem_univ r)

/-- Universal lower-bound characterization of `colMin P i k`. -/
lemma le_colMin_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {i : ℕ} {k : Ω} {c : ℝ} :
    c ≤ colMin P i k ↔ ∀ r : Ω, c ≤ (P ^ i) r k := by
  simp [colMin_def]

/-- Attainment of `colMin P i k` at some row $r \in \Omega$. -/
lemma exists_pow_apply_eq_colMin {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (k : Ω) :
    ∃ r : Ω, (P ^ i) r k = colMin P i k := by
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : Ω ↦ (P ^ i) s k)
  exact ⟨r, hr.symm⟩

/-- `colMax P i k` bounds every entry in column $k$ of $P^i$ from above. -/
lemma pow_apply_le_colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (r k : Ω) :
    (P ^ i) r k ≤ colMax P i k :=
  Finset.le_sup' (fun s : Ω ↦ (P ^ i) s k) (Finset.mem_univ r)

/-- Universal upper-bound characterization of `colMax P i k`. -/
lemma colMax_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {i : ℕ} {k : Ω} {c : ℝ} :
    colMax P i k ≤ c ↔ ∀ r : Ω, (P ^ i) r k ≤ c := by
  simp [colMax_def]

/-- Attainment of `colMax P i k` at some row $r \in \Omega$. -/
lemma exists_pow_apply_eq_colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (k : Ω) :
    ∃ r : Ω, (P ^ i) r k = colMax P i k := by
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s : Ω ↦ (P ^ i) s k)
  exact ⟨r, hr.symm⟩

/-- In every column $k$, the minimum entry is at most the maximum entry. -/
lemma colMin_le_colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (k : Ω) :
    colMin P i k ≤ colMax P i k :=
  let ⟨r⟩ := ‹Nonempty Ω›
  (colMin_le_pow_apply P i r k).trans (pow_apply_le_colMax P i r k)

/-- Every column oscillation $\Delta^{(i)}_k = M^{(i)}_k - m^{(i)}_k$ is nonnegative. -/
lemma colOsc_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (k : Ω) :
    0 ≤ colOsc P i k :=
  sub_nonneg.mpr (colMin_le_colMax P i k)

/-- Every column oscillation $\Delta^{(i)}_k$ is bounded above by `maxColOsc P i`. -/
lemma colOsc_le_maxColOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) (k : Ω) :
    colOsc P i k ≤ maxColOsc P i :=
  Finset.le_sup' (fun j : Ω ↦ colOsc P i j) (Finset.mem_univ k)

/-- Universal upper-bound characterization of `maxColOsc P i`. -/
lemma maxColOsc_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {i : ℕ} {c : ℝ} :
    maxColOsc P i ≤ c ↔ ∀ k : Ω, colOsc P i k ≤ c := by
  simp [maxColOsc_def]

/-- `maxColOsc P i` is nonnegative. -/
lemma maxColOsc_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (i : ℕ) :
    0 ≤ maxColOsc P i :=
  let ⟨k⟩ := ‹Nonempty Ω›
  (colOsc_nonneg P i k).trans (colOsc_le_maxColOsc P i k)

/-- For a row-stochastic matrix $P$, every entry $(P^i)(r, k)$ lies in $[0, 1]$. -/
lemma pow_apply_le_one_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (r k : Ω) :
    (P ^ i) r k ≤ 1 := by
  have hPi := hP.pow i
  rw [← hPi.row_sum r]
  exact Finset.single_le_sum (fun j _ ↦ hPi.nonneg r j) (Finset.mem_univ k)

/-- For a row-stochastic matrix $P$, `colMin P i k` is nonnegative. -/
lemma colMin_nonneg_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    0 ≤ colMin P i k :=
  le_colMin_iff.mpr fun r ↦ (hP.pow i).nonneg r k

/-- For a row-stochastic matrix $P$, `colMax P i k ≤ 1`. -/
lemma colMax_le_one_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMax P i k ≤ 1 :=
  colMax_le_iff.mpr fun r ↦ pow_apply_le_one_of_isStochasticMatrix hP i r k

/-- For a row-stochastic matrix $P$, `colMin P i k ≤ 1`. -/
lemma colMin_le_one_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMin P i k ≤ 1 :=
  (colMin_le_colMax P i k).trans (colMax_le_one_of_isStochasticMatrix hP i k)

/-- For a row-stochastic matrix $P$, every column oscillation satisfies $\Delta^{(i)}_k \le 1$. -/
lemma colOsc_le_one_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colOsc P i k ≤ 1 := by
  rw [colOsc_def]
  linarith [colMin_nonneg_of_isStochasticMatrix hP i k,
    colMax_le_one_of_isStochasticMatrix hP i k]

/-- For a positive matrix $P$ and every $i \ge 1$, the column minimum $m^{(i)}_k$ is strictly
positive. -/
theorem colMin_pos_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hPos : IsPositiveMatrix P) {i : ℕ} (hi : 1 ≤ i) (k : Ω) :
    0 < colMin P i k := by
  obtain ⟨r, hr⟩ := exists_pow_apply_eq_colMin P i k
  rw [← hr]
  exact isPositiveMatrix_iff.mp (hPos.pow hi) r k

/-- On a state space with at least two states, for any positive row-stochastic matrix $P$ and any
$i \ge 1$, the column maximum $M^{(i)}_k$ is strictly less than $1$. -/
theorem colMax_lt_one_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nontrivial Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    {i : ℕ} (hi : 1 ≤ i) (k : Ω) :
    colMax P i k < 1 := by
  obtain ⟨r, hr⟩ := exists_pow_apply_eq_colMax P i k
  obtain ⟨j, hjk⟩ := exists_ne k
  have hPi := hP.pow i
  have hPos_i := hPos.pow hi
  have hpair : (P ^ i) r k + (P ^ i) r j ≤ ∑ l : Ω, (P ^ i) r l := by
    simpa [hjk.symm] using
      Finset.sum_le_sum_of_subset_of_nonneg (s := {k, j}) (t := Finset.univ)
        (Finset.subset_univ _) (fun l _ _ ↦ hPi.nonneg r l)
  rw [← hr, ← hPi.row_sum r]
  linarith [isPositiveMatrix_iff.mp hPos_i r j]

/-- `minEntry P` bounds every entry $P(r, s)$ from below. -/
lemma minEntry_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (r s : Ω) :
    minEntry P ≤ P r s :=
  Finset.inf'_le (fun p : Ω × Ω ↦ P p.1 p.2) (Finset.mem_univ (r, s))

/-- Universal lower-bound characterization of `minEntry P`. -/
lemma le_minEntry_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ} {c : ℝ} :
    c ≤ minEntry P ↔ ∀ r s : Ω, c ≤ P r s := by
  simp [minEntry_def, Prod.forall]

/-- For a row-stochastic matrix $P$, `0 ≤ minEntry P`. -/
lemma minEntry_nonneg_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    0 ≤ minEntry P :=
  le_minEntry_iff.mpr hP.nonneg

/-- For a positive matrix $P$, `0 < minEntry P`. -/
theorem minEntry_pos_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hPos : IsPositiveMatrix P) :
    0 < minEntry P := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun p : Ω × Ω ↦ P p.1 p.2)
  rw [minEntry_def, hp]
  exact isPositiveMatrix_iff.mp hPos p.1 p.2

/-- Summing `minEntry P ≤ P r s` across a row of a row-stochastic matrix gives
$|\Omega| \cdot p_{\min} \le 1$. -/
theorem card_mul_minEntry_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    (Fintype.card Ω : ℝ) * minEntry P ≤ 1 := by
  obtain ⟨r⟩ := ‹Nonempty Ω›
  have hsum : ∑ _s : Ω, minEntry P ≤ ∑ s : Ω, P r s :=
    Finset.sum_le_sum fun s _ ↦ minEntry_le P r s
  simpa [hP.row_sum r] using hsum

/-- For any row-stochastic matrix $P$ on a nonempty finite state space, $p_{\min} \le 1$. -/
lemma minEntry_le_one_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    minEntry P ≤ 1 := by
  have hcard : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  nlinarith [card_mul_minEntry_le_one hP, minEntry_nonneg_of_isStochasticMatrix hP]

/-- On a state space with at least two states, any row-stochastic matrix $P$ satisfies
$2 p_{\min} \le 1$ (equivalently $0 \le 1 - 2 p_{\min}$). -/
theorem two_mul_minEntry_le_one {Ω : Type*} [Fintype Ω] [Nontrivial Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    2 * minEntry P ≤ 1 := by
  have hcard : (2 : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Ω)
  nlinarith [card_mul_minEntry_le_one hP, minEntry_nonneg_of_isStochasticMatrix hP]

/-- On a finite state space with $|\Omega| \ge 3$, any positive row-stochastic matrix $P$ satisfies
$0 < 1 - 2 p_{\min} < 1$. -/
theorem one_sub_two_mul_minEntry_mem_Ioo {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hcard : 3 ≤ Fintype.card Ω) (hP : IsStochasticMatrix P)
    (hPos : IsPositiveMatrix P) :
    0 < 1 - 2 * minEntry P ∧ 1 - 2 * minEntry P < 1 := by
  have hp : 0 < minEntry P := minEntry_pos_of_isPositiveMatrix hPos
  have hcardR : (3 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
  have h3 : 3 * minEntry P ≤ 1 := by
    nlinarith [card_mul_minEntry_le_one hP]
  exact ⟨by linarith, by linarith⟩

end ColumnExtremaAndMinEntry

/-! ### 2. Column monotonicity, contraction rates, Dahiya's simplification, and column limits -/

section ContractionAndColumnLimits

/-- Column minima are non-decreasing from step $i$ to step $i + 1$ for any row-stochastic matrix
$P$: $m^{(i)}_k \le m^{(i+1)}_k$. -/
theorem colMin_le_succ {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMin P i k ≤ colMin P (i + 1) k := by
  refine le_colMin_iff.mpr fun r ↦ ?_
  rw [pow_succ', Matrix.mul_apply]
  calc
    colMin P i k = (∑ s : Ω, P r s) * colMin P i k := by rw [hP.row_sum r, one_mul]
    _ = ∑ s : Ω, P r s * colMin P i k := Finset.sum_mul ..
    _ ≤ ∑ s : Ω, P r s * (P ^ i) s k :=
      Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (colMin_le_pow_apply P i s k) (hP.nonneg r s)

/-- For any row-stochastic matrix $P$, the sequence $i \mapsto m^{(i)}_k$ is `Monotone`. -/
theorem monotone_colMin {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (k : Ω) :
    Monotone (fun i : ℕ ↦ colMin P i k) :=
  monotone_nat_of_le_succ fun i ↦ colMin_le_succ hP i k

/-- Column maxima are non-increasing from step $i$ to step $i + 1$ for any row-stochastic matrix
$P$: $M^{(i+1)}_k \le M^{(i)}_k$. -/
theorem colMax_succ_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMax P (i + 1) k ≤ colMax P i k := by
  refine colMax_le_iff.mpr fun r ↦ ?_
  rw [pow_succ', Matrix.mul_apply]
  calc
    ∑ s : Ω, P r s * (P ^ i) s k ≤ ∑ s : Ω, P r s * colMax P i k :=
      Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (pow_apply_le_colMax P i s k) (hP.nonneg r s)
    _ = (∑ s : Ω, P r s) * colMax P i k := (Finset.sum_mul ..).symm
    _ = colMax P i k := by rw [hP.row_sum r, one_mul]

/-- For any row-stochastic matrix $P$, the sequence $i \mapsto M^{(i)}_k$ is `Antitone`. -/
theorem antitone_colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (k : Ω) :
    Antitone (fun i : ℕ ↦ colMax P i k) :=
  antitone_nat_of_succ_le fun i ↦ colMax_succ_le hP i k

/-- Quantitative lower step bound on column minima: for any row-stochastic matrix $P$,
$m^{(i)}_k + p_{\min} \Delta^{(i)}_k \le m^{(i+1)}_k$. -/
theorem colMin_succ_ge_add_minEntry_mul_colOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMin P i k + minEntry P * colOsc P i k ≤ colMin P (i + 1) k := by
  obtain ⟨s, hs⟩ := exists_pow_apply_eq_colMax P i k
  refine le_colMin_iff.mpr fun r ↦ ?_
  rw [pow_succ', Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), hs]
  have herase_sum : ∑ l ∈ Finset.univ.erase s, P r l = 1 - P r s := by
    have h := Finset.add_sum_erase Finset.univ (fun l ↦ P r l) (Finset.mem_univ s)
    linarith [hP.row_sum r]
  have herase_le :
      (1 - P r s) * colMin P i k ≤ ∑ l ∈ Finset.univ.erase s, P r l * (P ^ i) l k := by
    rw [← herase_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (colMin_le_pow_apply P i l k) (hP.nonneg r l)
  calc
    colMin P i k + minEntry P * colOsc P i k
      ≤ colMin P i k + P r s * colOsc P i k :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right (minEntry_le P r s) (colOsc_nonneg P i k)) _
    _ = P r s * colMax P i k + (1 - P r s) * colMin P i k := by
        rw [colOsc_def]; ring
    _ ≤ P r s * colMax P i k + ∑ l ∈ Finset.univ.erase s, P r l * (P ^ i) l k :=
        add_le_add_right herase_le _

/-- Quantitative upper step bound on column maxima: for any row-stochastic matrix $P$,
$M^{(i+1)}_k \le M^{(i)}_k - p_{\min} \Delta^{(i)}_k$. -/
theorem colMax_succ_le_sub_minEntry_mul_colOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colMax P (i + 1) k ≤ colMax P i k - minEntry P * colOsc P i k := by
  obtain ⟨t, ht⟩ := exists_pow_apply_eq_colMin P i k
  refine colMax_le_iff.mpr fun r ↦ ?_
  rw [pow_succ', Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ht]
  have herase_sum : ∑ l ∈ Finset.univ.erase t, P r l = 1 - P r t := by
    have h := Finset.add_sum_erase Finset.univ (fun l ↦ P r l) (Finset.mem_univ t)
    linarith [hP.row_sum r]
  have herase_le :
      ∑ l ∈ Finset.univ.erase t, P r l * (P ^ i) l k ≤ (1 - P r t) * colMax P i k := by
    rw [← herase_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (pow_apply_le_colMax P i l k) (hP.nonneg r l)
  calc
    P r t * colMin P i k + ∑ l ∈ Finset.univ.erase t, P r l * (P ^ i) l k
      ≤ P r t * colMin P i k + (1 - P r t) * colMax P i k :=
        add_le_add_right herase_le _
    _ = colMax P i k - P r t * colOsc P i k := by
        rw [colOsc_def]; ring
    _ ≤ colMax P i k - minEntry P * colOsc P i k :=
        sub_le_sub_left
          (mul_le_mul_of_nonneg_right (minEntry_le P r t) (colOsc_nonneg P i k)) _

/-- Two-sided one-step contraction of column oscillation: for any row-stochastic matrix $P$,
$\Delta^{(i+1)}_k \le (1 - 2 p_{\min}) \Delta^{(i)}_k$. -/
theorem colOsc_succ_le_one_sub_two_mul_minEntry {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colOsc P (i + 1) k ≤ (1 - 2 * minEntry P) * colOsc P i k := by
  have hmin := colMin_succ_ge_add_minEntry_mul_colOsc hP i k
  have hmax := colMax_succ_le_sub_minEntry_mul_colOsc hP i k
  rw [colOsc_def, colOsc_def] at *
  linarith

/-- Exponential decay of column oscillation on any state space with at least two states: for a
row-stochastic matrix $P$ and every $n \ge 1$, $\Delta^{(n)}_k \le (1 - 2 p_{\min})^{n - 1}$. -/
theorem colOsc_le_one_sub_two_mul_minEntry_pow {Ω : Type*} [Fintype Ω] [Nontrivial Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) {n : ℕ} (hn : 1 ≤ n)
    (k : Ω) :
    colOsc P n k ≤ (1 - 2 * minEntry P) ^ (n - 1) := by
  have hbase_nn : 0 ≤ 1 - 2 * minEntry P := by linarith [two_mul_minEntry_le_one hP]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  simp only [Nat.add_sub_cancel_left]
  induction m with
  | zero => simpa using colOsc_le_one_of_isStochasticMatrix hP 1 k
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ']
    exact (colOsc_succ_le_one_sub_two_mul_minEntry hP (1 + m) k).trans
      (mul_le_mul_of_nonneg_left ih hbase_nn)

/-- Worst-case column oscillation satisfies $\max_k \Delta^{(n)}_k \le (1 - 2 p_{\min})^{n - 1}$
for every $n \ge 1$ on any state space with at least two states. -/
theorem maxColOsc_le_one_sub_two_mul_minEntry_pow {Ω : Type*} [Fintype Ω] [Nontrivial Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) {n : ℕ} (hn : 1 ≤ n) :
    maxColOsc P n ≤ (1 - 2 * minEntry P) ^ (n - 1) :=
  maxColOsc_le_iff.mpr fun k ↦ colOsc_le_one_sub_two_mul_minEntry_pow hP hn k

/-- Yogesh Dahiya's one-sided contraction of column oscillation: combining
$M^{(i+1)}_k \le M^{(i)}_k$ with $m^{(i+1)}_k \ge m^{(i)}_k + p_{\min} \Delta^{(i)}_k$ yields
$\Delta^{(i+1)}_k \le (1 - p_{\min}) \Delta^{(i)}_k$ on every nonempty finite state space. -/
theorem colOsc_succ_le_one_sub_minEntry {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (i : ℕ) (k : Ω) :
    colOsc P (i + 1) k ≤ (1 - minEntry P) * colOsc P i k := by
  have hmin := colMin_succ_ge_add_minEntry_mul_colOsc hP i k
  have hmax := colMax_succ_le hP i k
  rw [colOsc_def, colOsc_def] at *
  linarith

/-- Yogesh Dahiya's one-sided exponential bound: for any row-stochastic matrix $P$ on any nonempty
finite state space and every $n \ge 1$, $\Delta^{(n)}_k \le (1 - p_{\min})^{n - 1}$. -/
theorem colOsc_le_one_sub_minEntry_pow {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) {n : ℕ} (hn : 1 ≤ n) (k : Ω) :
    colOsc P n k ≤ (1 - minEntry P) ^ (n - 1) := by
  have hbase_nn : 0 ≤ 1 - minEntry P := by linarith [minEntry_le_one_of_isStochasticMatrix hP]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  simp only [Nat.add_sub_cancel_left]
  induction m with
  | zero => simpa using colOsc_le_one_of_isStochasticMatrix hP 1 k
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ']
    exact (colOsc_succ_le_one_sub_minEntry hP (1 + m) k).trans
      (mul_le_mul_of_nonneg_left ih hbase_nn)

/-- Yogesh Dahiya's limit-squeeze proof that $\Delta^{(i)}_k \to 0$: monotonicity and boundedness
of $i \mapsto m^{(i)}_k$ give a finite limit $L$, so
$p_{\min} \Delta^{(i)}_k \le m^{(i+1)}_k - m^{(i)}_k$ and $p_{\min} > 0$ force
$\Delta^{(i)}_k \to 0$ without invoking any upper bound on $M^{(i+1)}_k$. -/
theorem tendsto_colOsc_zero_of_colMin_succ_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hpmin : 0 < minEntry P) (k : Ω) :
    Tendsto (fun i : ℕ ↦ colOsc P i k) atTop (𝓝 0) := by
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ colMin P i k) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact colMin_le_one_of_isStochasticMatrix hP i k⟩
  have hlim : Tendsto (fun i : ℕ ↦ colMin P i k) atTop (𝓝 (⨆ i : ℕ, colMin P i k)) :=
    tendsto_atTop_ciSup (monotone_colMin hP k) hbdd
  have hshift : Tendsto (fun i : ℕ ↦ i + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun i hi ↦ by omega⟩
  have hdiff : Tendsto (fun i : ℕ ↦ colMin P (i + 1) k - colMin P i k) atTop (𝓝 0) := by
    simpa using (hlim.comp hshift).sub hlim
  have hdiv :
      Tendsto (fun i : ℕ ↦ (colMin P (i + 1) k - colMin P i k) / minEntry P) atTop (𝓝 0) := by
    simpa using hdiff.div_const (minEntry P)
  refine squeeze_zero (fun i ↦ colOsc_nonneg P i k) (fun i ↦ ?_) hdiv
  rw [le_div_iff₀ hpmin]
  linarith [colMin_succ_ge_add_minEntry_mul_colOsc hP i k]

/-- For any positive row-stochastic matrix $P$ on a nonempty finite state space, the column
oscillation $\Delta^{(i)}_k = M^{(i)}_k - m^{(i)}_k$ converges to $0$ as $i \to \infty$. -/
theorem tendsto_colOsc_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P) (k : Ω) :
    Tendsto (fun i : ℕ ↦ colOsc P i k) atTop (𝓝 0) := by
  by_cases hnt : Nontrivial Ω
  · have hp : 0 < minEntry P := minEntry_pos_of_isPositiveMatrix hPos
    have hr0 : 0 ≤ 1 - 2 * minEntry P := by linarith [two_mul_minEntry_le_one hP]
    have hr1 : 1 - 2 * minEntry P < 1 := by linarith
    have hpow : Tendsto (fun m : ℕ ↦ (1 - 2 * minEntry P) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hsucc : Tendsto (fun m : ℕ ↦ colOsc P (m + 1) k) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ colOsc_nonneg P (m + 1) k)
        (fun m ↦ by
          simpa using colOsc_le_one_sub_two_mul_minEntry_pow hP (Nat.le_add_left 1 m) k)
        hpow
    exact (tendsto_add_atTop_iff_nat 1).mp hsucc
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : (fun i : ℕ ↦ colOsc P i k) = fun _ ↦ 0 := by
      funext i
      obtain ⟨r₁, hr₁⟩ := exists_pow_apply_eq_colMin P i k
      obtain ⟨r₂, hr₂⟩ := exists_pow_apply_eq_colMax P i k
      rw [colOsc_def, ← hr₁, ← hr₂, Subsingleton.elim r₁ r₂, sub_self]
    rw [hzero]
    exact tendsto_const_nhds

/-- Columnwise convergence for positive row-stochastic matrices: for every column $k \in \Omega$,
there exists $\pi_k \in \mathbb{R}$ such that $(P^i)(r, k) \to \pi_k$ as $i \to \infty$ for every
row $r \in \Omega$. -/
theorem exists_tendsto_col_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (k : Ω) :
    ∃ πk : ℝ, ∀ r : Ω, Tendsto (fun i : ℕ ↦ (P ^ i) r k) atTop (𝓝 πk) := by
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ colMin P i k) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact colMin_le_one_of_isStochasticMatrix hP i k⟩
  set πk : ℝ := ⨆ i : ℕ, colMin P i k
  have hmin : Tendsto (fun i : ℕ ↦ colMin P i k) atTop (𝓝 πk) :=
    tendsto_atTop_ciSup (monotone_colMin hP k) hbdd
  have hosc : Tendsto (fun i : ℕ ↦ colOsc P i k) atTop (𝓝 0) :=
    tendsto_colOsc_zero hP hPos k
  have hmax : Tendsto (fun i : ℕ ↦ colMax P i k) atTop (𝓝 πk) := by
    have hsum : Tendsto (fun i : ℕ ↦ colMin P i k + colOsc P i k) atTop (𝓝 (πk + 0)) :=
      hmin.add hosc
    rw [add_zero] at hsum
    exact hsum.congr fun i ↦ by rw [colOsc_def]; ring
  exact ⟨πk, fun r ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
      (fun i ↦ colMin_le_pow_apply P i r k) (fun i ↦ pow_apply_le_colMax P i r k)⟩

/-- Panconesi's sharpness observation: vanishing oscillation $M_i - m_i \to 0$ of bounded sequences
$m_i \le M_i$ does not by itself imply convergence without monotonicity, witnessed by
$m_i = M_i = (-1)^i$. -/
theorem exists_oscillating_zero_diff_not_tendsto :
    ∃ m M : ℕ → ℝ, (∀ i, m i ≤ M i) ∧
      Tendsto (fun i : ℕ ↦ M i - m i) atTop (𝓝 0) ∧
      ¬ ∃ L : ℝ, Tendsto m atTop (𝓝 L) := by
  refine ⟨fun i ↦ (-1 : ℝ) ^ i, fun i ↦ (-1 : ℝ) ^ i, fun _ ↦ le_rfl,
    by simp, ?_⟩
  rintro ⟨L, hL⟩
  have heven : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hodd : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have he1 : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) = fun _ ↦ 1 := by
    funext k; rw [pow_mul]; norm_num
  have ho1 : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) = fun _ ↦ -1 := by
    funext k; rw [pow_add, pow_mul]; norm_num
  rw [he1] at heven
  rw [ho1] at hodd
  have h1 : (1 : ℝ) = -1 :=
    (tendsto_nhds_unique tendsto_const_nhds heven).trans
      (tendsto_nhds_unique tendsto_const_nhds hodd).symm
  norm_num at h1

end ContractionAndColumnLimits

/-! ### 3. Propagated distributions, limiting matrix $P^\infty$, and Theorem 1 -/

section LimitingMatrixAndFundamentalTheorem

/-- Recursively propagated distribution sequence starting from $\sigma$: `distIter P σ 0 = σ` and
`distIter P σ (i + 1) = distIter P σ i ᵥ* P` (so `distIter P σ (i - 1)` for $i \ge 1$ represents
the $1$-indexed sequence $\sigma^{(1)} = \sigma$, $\sigma^{(i+1)} = \sigma^{(i)} P$). -/
def distIter {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (σ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => σ
  | i + 1 => distIter P σ i ᵥ* P

/-- Base evaluation `distIter P σ 0 = σ`. -/
@[simp, grind =]
lemma distIter_zero {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (σ : Ω → ℝ) :
    distIter P σ 0 = σ :=
  rfl

/-- One-step recursion `distIter P σ (i + 1) = distIter P σ i ᵥ* P`. -/
@[simp, grind =]
lemma distIter_succ {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (σ : Ω → ℝ) (i : ℕ) :
    distIter P σ (i + 1) = distIter P σ i ᵥ* P :=
  rfl

/-- Closed-form matrix-power identity `distIter P σ m = σ ᵥ* P ^ m` for all $m \in \mathbb{N}$. -/
theorem distIter_eq_vecMul_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (σ : Ω → ℝ) (m : ℕ) :
    distIter P σ m = σ ᵥ* P ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [distIter_succ, ih, Matrix.vecMul_vecMul, pow_succ]

/-- Existence and convergence to $P^\infty = \Pi$ for any positive row-stochastic matrix $P$ on a
nonempty finite state space: there exists a strictly positive probability distribution $\pi$ such
that $P^n \to \Pi$, $\pi P = \pi$, and both `distIter P σ i` and the $1$-indexed sequence
$\sigma^{(i)} = \mathrm{distIter}\,P\,\sigma\,(i - 1)$ converge to $\pi$ for every initial
probability distribution $\sigma$. -/
theorem exists_stationary_limit_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P) :
    ∃ π : Ω → ℝ,
      (∀ i : Ω, 0 < π i) ∧
      (∑ i : Ω, π i = 1) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      IsStationaryMeasure P π ∧
      (∀ σ : Ω → ℝ, IsProbDist σ → Tendsto (fun i : ℕ ↦ distIter P σ i) atTop (𝓝 π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun i : ℕ ↦ distIter P σ (i - 1)) atTop (𝓝 π)) := by
  choose π hπ_entry using fun k : Ω ↦ exists_tendsto_col_of_isPositiveMatrix hP hPos k
  obtain ⟨r₀⟩ := ‹Nonempty Ω›
  have hlim_P : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) :=
    (tendsto_pow_stationaryMatrix_iff_forall_entry P π).mpr fun i j ↦ hπ_entry j i
  have hπ_pos : ∀ k : Ω, 0 < π k := fun k ↦ by
    have hpos1 : 0 < colMin P 1 k := colMin_pos_of_isPositiveMatrix hPos le_rfl k
    have hge : ∀ᶠ n : ℕ in atTop, colMin P 1 k ≤ (P ^ n) r₀ k :=
      eventually_atTop.mpr ⟨1, fun n hn ↦
        (monotone_colMin hP k hn).trans (colMin_le_pow_apply P n r₀ k)⟩
    exact lt_of_lt_of_le hpos1 (ge_of_tendsto (hπ_entry k r₀) hge)
  have hπ_sum : ∑ k : Ω, π k = 1 := by
    have hrow_lim : Tendsto (fun n : ℕ ↦ ∑ k : Ω, (P ^ n) r₀ k) atTop (𝓝 (∑ k : Ω, π k)) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ hπ_entry k r₀
    have hrow_const : (fun n : ℕ ↦ ∑ k : Ω, (P ^ n) r₀ k) = fun _ ↦ 1 :=
      funext fun n ↦ (hP.pow n).row_sum r₀
    rw [hrow_const] at hrow_lim
    exact tendsto_nhds_unique hrow_lim tendsto_const_nhds
  have hπ_stat : IsStationaryMeasure P π := by
    have hmul1 : Tendsto (fun n : ℕ ↦ P ^ n * P) atTop (𝓝 (stationaryMatrix π * P)) :=
      (continuous_id.matrix_mul continuous_const).tendsto (stationaryMatrix π) |>.comp hlim_P
    have hshift : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hmul2 : Tendsto (fun n : ℕ ↦ P ^ n * P) atTop (𝓝 (stationaryMatrix π)) :=
      (hlim_P.comp hshift).congr fun n ↦ (pow_succ P n).symm
    have hmat_eq : stationaryMatrix π * P = stationaryMatrix π :=
      tendsto_nhds_unique hmul1 hmul2
    rw [isStationaryMeasure_iff]
    ext j
    have heval := congr_fun (congr_fun hmat_eq r₀) j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using heval
  have hiter0 : ∀ σ : Ω → ℝ, IsProbDist σ →
      Tendsto (fun i : ℕ ↦ distIter P σ i) atTop (𝓝 π) := fun σ hσ ↦
    ((tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_P hσ).1).congr fun i ↦
      (distIter_eq_vecMul_pow P σ i).symm
  have hiter1 : ∀ σ : Ω → ℝ, IsProbDist σ →
      Tendsto (fun i : ℕ ↦ distIter P σ (i - 1)) atTop (𝓝 π) := fun σ hσ ↦ by
    have hsub : Tendsto (fun i : ℕ ↦ i - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun i hi ↦ by omega⟩
    exact (hiter0 σ hσ).comp hsub
  exact ⟨π, hπ_pos, hπ_sum, hlim_P, hπ_stat, hiter0, hiter1⟩

/-- On a state space with at least two states, any stationary probability distribution $\pi$ of a
positive row-stochastic matrix $P$ satisfies $\pi(i) < 1$ for every $i \in \Omega$. -/
theorem stationary_lt_one_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [Nontrivial Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hPos : IsPositiveMatrix P) (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (i : Ω) :
    π i < 1 := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  have hpos_j : 0 < π j := by
    rw [← (isStationaryMeasure_iff P π).mp hπ_stat]
    exact vecMul_pos_of_isPositiveMatrix hPos hπ_prob j
  have hpair : π i + π j ≤ ∑ k : Ω, π k := by
    simpa [hji.symm] using
      Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.univ)
        (Finset.subset_univ _) (fun k _ _ ↦ hπ_prob.nonneg k)
  linarith [hπ_prob.sum_eq_one]

/-- Full $P^\infty$ limit statement on a finite state space with at least two states: for any
positive row-stochastic matrix $P$, there exists $\pi : \Omega \to \mathbb{R}$ with
$0 < \pi(i) < 1$ for every $i$ and $\sum_i \pi(i) = 1$ such that $P^n \to \Pi$, $\pi$ is stationary
for $P$, and the propagated distributions $\sigma^{(i)}$ converge to $\pi$ for every initial
probability distribution $\sigma$. -/
theorem proposition_matrix_P_infinity {Ω : Type*} [Fintype Ω] [Nontrivial Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P) :
    ∃ π : Ω → ℝ,
      (∀ i : Ω, 0 < π i ∧ π i < 1) ∧
      (∑ i : Ω, π i = 1) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      IsStationaryMeasure P π ∧
      (∀ σ : Ω → ℝ, IsProbDist σ → Tendsto (fun i : ℕ ↦ distIter P σ i) atTop (𝓝 π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun i : ℕ ↦ distIter P σ (i - 1)) atTop (𝓝 π)) := by
  obtain ⟨π, hpos, hsum, hlim, hstat, hit0, hit1⟩ :=
    exists_stationary_limit_of_isPositiveMatrix hP hPos
  have hprob : IsProbDist π := isProbDist_iff.mpr ⟨fun i ↦ (hpos i).le, hsum⟩
  exact ⟨π, fun i ↦ ⟨hpos i, stationary_lt_one_of_isPositiveMatrix hPos hprob hstat i⟩,
    hsum, hlim, hstat, hit0, hit1⟩

/-- Elementary column-contraction proof of the Fundamental Theorem of Markov Chains: every ergodic
row-stochastic matrix $P$ on a nonempty finite state space admits a unique stationary probability
distribution $\pi$, every coordinate $\pi(i)$ is strictly positive, $P^n \to \Pi$, and
$\sigma P^n \to \pi$ for every initial probability distribution $\sigma$. -/
theorem fundamental_theorem_elementary {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) :
    ∃ π : Ω → ℝ,
      IsProbDist π ∧
      IsStationaryMeasure P π ∧
      (∀ i : Ω, 0 < π i) ∧
      (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ → Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π)) := by
  obtain ⟨k, hk1, hkPos⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  obtain ⟨π, hπ_pos, hπ_sum, hlim_k, hπ_stat_k, _, _⟩ :=
    exists_stationary_limit_of_isPositiveMatrix (hP.pow k) (hkPos k le_rfl)
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr ⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩
  obtain ⟨⟨π₀, _, huniq₀⟩, hπ_stat, _, hlim_P, hconv⟩ :=
    fundamental_theorem_of_positive_case hP hk1 hπ_prob hπ_stat_k hπ_pos hlim_k
  have hπ_eq : π = π₀ := huniq₀ π ⟨hπ_prob, hπ_stat⟩
  exact ⟨π, hπ_prob, hπ_stat, hπ_pos,
    fun π' h1 h2 ↦ (huniq₀ π' ⟨h1, h2⟩).trans hπ_eq.symm, hlim_P, hconv⟩

/-- Process-level Fundamental Theorem of Markov Chains via the elementary column-contraction proof:
for any discrete-time time-homogeneous Markov chain $(X_n)_{n \ge 0}$ on a nonempty finite state
space $\Omega$ whose transition matrix $P$ is ergodic, there exists a unique stationary probability
distribution $\pi$ with $\pi > 0$ and the marginal distributions `chainDist μ X n` converge to
$\pi$ as $n \to \infty$. -/
theorem tendsto_chainDist_elementary {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain μ X P) (hErg : IsErgodic P) :
    ∃ π : Ω → ℝ,
      IsProbDist π ∧
      IsStationaryMeasure P π ∧
      (∀ i : Ω, 0 < π i) ∧
      (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ chainDist μ X n) atTop (𝓝 π) := by
  classical
  obtain ⟨k, hk1, hkPos⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  obtain ⟨π, hπ_pos, hπ_sum, hlim_k, hπ_stat_k, _, _⟩ :=
    exists_stationary_limit_of_isPositiveMatrix (hMC.isStochastic.pow k) (hkPos k le_rfl)
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr ⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩
  obtain ⟨⟨π₀, _, huniq₀⟩, hπ_stat, _, _, _⟩ :=
    fundamental_theorem_of_positive_case hMC.isStochastic hk1 hπ_prob hπ_stat_k hπ_pos hlim_k
  have hπ_eq : π = π₀ := huniq₀ π ⟨hπ_prob, hπ_stat⟩
  have hchain := tendsto_chainDist_of_positive_case hMC hk1 hπ_prob hπ_stat_k hπ_pos hlim_k
  exact ⟨π, hπ_prob, hπ_stat, hπ_pos,
    fun π' h1 h2 ↦ (huniq₀ π' ⟨h1, h2⟩).trans hπ_eq.symm, hchain⟩

end LimitingMatrixAndFundamentalTheorem

/-! ### 4. Mixing-time bounds via column oscillation -/

section MixingTimeBounds

/-- Standard mixing time $t_{\mathrm{mix}} = t_{\mathrm{mix}}(1/4)$ of a transition matrix $P$ with
respect to $\pi$. -/
noncomputable def stdMixingTime {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℕ :=
  P.mixingTime π (1 / 4)

/-- Definitional unfolding of `stdMixingTime`. -/
lemma stdMixingTime_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    stdMixingTime P π = P.mixingTime π (1 / 4) :=
  rfl

/-- Every coordinate $\pi(j)$ of a stationary probability distribution is bounded below by the
column minimum $m^{(t)}_j$ of $P^t$. -/
lemma colMin_le_stationary {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (t : ℕ) (j : Ω) :
    colMin P t j ≤ π j := by
  have hstat_t : π ᵥ* P ^ t = π := (isStationaryMeasure_iff (P ^ t) π).mp (hπ_stat.pow t)
  have hj : ∑ r : Ω, π r * (P ^ t) r j = π j := by
    simpa [Matrix.vecMul, dotProduct] using congr_fun hstat_t j
  calc
    colMin P t j = (∑ r : Ω, π r) * colMin P t j := by rw [hπ_prob.sum_eq_one, one_mul]
    _ = ∑ r : Ω, π r * colMin P t j := Finset.sum_mul ..
    _ ≤ ∑ r : Ω, π r * (P ^ t) r j :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (colMin_le_pow_apply P t r j) (hπ_prob.nonneg r)
    _ = π j := hj

/-- Every coordinate $\pi(j)$ of a stationary probability distribution is bounded above by the
column maximum $M^{(t)}_j$ of $P^t$. -/
lemma stationary_le_colMax {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (t : ℕ) (j : Ω) :
    π j ≤ colMax P t j := by
  have hstat_t : π ᵥ* P ^ t = π := (isStationaryMeasure_iff (P ^ t) π).mp (hπ_stat.pow t)
  have hj : π j = ∑ r : Ω, π r * (P ^ t) r j := by
    simpa [Matrix.vecMul, dotProduct] using (congr_fun hstat_t j).symm
  calc
    π j = ∑ r : Ω, π r * (P ^ t) r j := hj
    _ ≤ ∑ r : Ω, π r * colMax P t j :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (pow_apply_le_colMax P t r j) (hπ_prob.nonneg r)
    _ = (∑ r : Ω, π r) * colMax P t j := (Finset.sum_mul ..).symm
    _ = colMax P t j := by rw [hπ_prob.sum_eq_one, one_mul]

/-- Entrywise deviation from stationarity is bounded by column oscillation:
$|(P^t)(i, j) - \pi(j)| \le \Delta^{(t)}_j$. -/
theorem abs_pow_apply_sub_stationary_le_colOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (t : ℕ) (i j : Ω) :
    |(P ^ t) i j - π j| ≤ colOsc P t j := by
  rw [colOsc_def, abs_sub_le_iff]
  exact ⟨by linarith [pow_apply_le_colMax P t i j, colMin_le_stationary hπ_prob hπ_stat t j],
    by linarith [stationary_le_colMax hπ_prob hπ_stat t j, colMin_le_pow_apply P t i j]⟩

/-- Sharp total-variation bound via worst-case column oscillation:
$d(t) \le \frac{|\Omega|}{2} \max_{j \in \Omega} \Delta^{(t)}_j$. -/
theorem maxTvDist_le_half_card_mul_maxColOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (t : ℕ) :
    P.maxTvDist π t ≤ (Fintype.card Ω : ℝ) / 2 * maxColOsc P t := by
  rw [Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [tvDistVec_apply]
  have hsum : ∑ j : Ω, |(P ^ t) x j - π j| ≤ ∑ _j : Ω, maxColOsc P t :=
    Finset.sum_le_sum fun j _ ↦
      (abs_pow_apply_sub_stationary_le_colOsc hπ_prob hπ_stat t x j).trans
        (colOsc_le_maxColOsc P t j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

/-- Total-variation bound $d(t) \le |\Omega| \max_{j \in \Omega} \Delta^{(t)}_j$. -/
theorem maxTvDist_le_card_mul_maxColOsc {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (t : ℕ) :
    P.maxTvDist π t ≤ (Fintype.card Ω : ℝ) * maxColOsc P t := by
  refine (maxTvDist_le_half_card_mul_maxColOsc hπ_prob hπ_stat t).trans ?_
  have hcard : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  nlinarith [maxColOsc_nonneg P t]

/-- Explicit logarithmic mixing threshold for a positive row-stochastic matrix $P$: whenever
$\frac{1}{2 p_{\min}} \ln\frac{|\Omega|}{\varepsilon} + 1 \le t$ with $\varepsilon > 0$, one has
$d(t) \le \varepsilon$. -/
theorem maxTvDist_le_of_log_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : 1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε) + 1 ≤ (t : ℝ)) :
    P.maxTvDist π t ≤ ε := by
  by_cases hnt : Nontrivial Ω
  · by_cases hε1 : 1 ≤ ε
    · rw [Matrix.maxTvDist_eq_sup']
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      have hrow_prob : IsProbDist ((P ^ t) x) :=
        isProbDist_iff.mpr ⟨fun y ↦ (hP.pow t).nonneg x y, (hP.pow t).row_sum x⟩
      exact (tvDistVec_le_one hrow_prob hπ_prob).trans hε1
    · push Not at hε1
      have hcard_ge2 : 2 ≤ Fintype.card Ω := Fintype.one_lt_card
      have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by positivity
      have hratio_gt1 : 1 < (Fintype.card Ω : ℝ) / ε := by
        rw [one_lt_div hε]
        have h2 : (2 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_ge2
        linarith
      have hlog_pos : 0 < Real.log ((Fintype.card Ω : ℝ) / ε) := Real.log_pos hratio_gt1
      have hp_pos : 0 < minEntry P := minEntry_pos_of_isPositiveMatrix hPos
      have h2p_pos : 0 < 2 * minEntry P := by positivity
      have ht_gt1 : (1 : ℝ) < (t : ℝ) := by
        have hterm_pos : 0 < 1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε) :=
          mul_pos (div_pos one_pos h2p_pos) hlog_pos
        linarith
      have ht_ge2 : 2 ≤ t := by
        have hlt : 1 < t := by exact_mod_cast ht_gt1
        omega
      have ht1 : 1 ≤ t := by omega
      have h2p_le1 : 2 * minEntry P ≤ 1 := two_mul_minEntry_le_one hP
      have hpow_le : (1 - 2 * minEntry P) ^ (t - 1) ≤ ε / (Fintype.card Ω : ℝ) := by
        rcases eq_or_lt_of_le h2p_le1 with h2p_eq | h2p_lt
        · have hsub0 : 1 - 2 * minEntry P = 0 := by linarith
          have hne0 : t - 1 ≠ 0 := by omega
          rw [hsub0, zero_pow hne0]
          positivity
        · have hbase_nn : 0 ≤ 1 - 2 * minEntry P := by linarith
          have hexp_step : 1 - 2 * minEntry P ≤ Real.exp (-(2 * minEntry P)) := by
            linarith [Real.add_one_le_exp (-(2 * minEntry P))]
          have hpow_exp :
              (1 - 2 * minEntry P) ^ (t - 1) ≤
                Real.exp (-(2 * minEntry P * ((t - 1 : ℕ) : ℝ))) := by
            calc
              (1 - 2 * minEntry P) ^ (t - 1)
                ≤ (Real.exp (-(2 * minEntry P))) ^ (t - 1) :=
                  pow_le_pow_left₀ hbase_nn hexp_step (t - 1)
              _ = Real.exp ((t - 1 : ℕ) * -(2 * minEntry P)) :=
                  (Real.exp_nat_mul (-(2 * minEntry P)) (t - 1)).symm
              _ = Real.exp (-(2 * minEntry P * ((t - 1 : ℕ) : ℝ))) := by ring_nf
          have hcast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) ht1
          have hmul_log :
              Real.log ((Fintype.card Ω : ℝ) / ε) ≤ 2 * minEntry P * ((t - 1 : ℕ) : ℝ) := by
            rw [hcast_sub]
            have ht' :
                Real.log ((Fintype.card Ω : ℝ) / ε) / (2 * minEntry P) ≤ (t : ℝ) - 1 := by
              linarith [show 1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε) =
                Real.log ((Fintype.card Ω : ℝ) / ε) / (2 * minEntry P) by ring]
            rwa [div_le_iff₀ h2p_pos, mul_comm] at ht'
          have hexp_le :
              Real.exp (-(2 * minEntry P * ((t - 1 : ℕ) : ℝ))) ≤
                Real.exp (-Real.log ((Fintype.card Ω : ℝ) / ε)) :=
            Real.exp_le_exp.mpr (neg_le_neg hmul_log)
          have hexp_val :
              Real.exp (-Real.log ((Fintype.card Ω : ℝ) / ε)) = ε / (Fintype.card Ω : ℝ) := by
            rw [ ← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hcard_pos hε)), inv_div]
          exact hpow_exp.trans (hexp_le.trans_eq hexp_val)
      calc
        P.maxTvDist π t
          ≤ (Fintype.card Ω : ℝ) * maxColOsc P t :=
            maxTvDist_le_card_mul_maxColOsc hπ_prob hπ_stat t
        _ ≤ (Fintype.card Ω : ℝ) * (1 - 2 * minEntry P) ^ (t - 1) :=
            mul_le_mul_of_nonneg_left
              (maxColOsc_le_one_sub_two_mul_minEntry_pow hP ht1) hcard_pos.le
        _ ≤ (Fintype.card Ω : ℝ) * (ε / (Fintype.card Ω : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le hcard_pos.le
        _ = ε := mul_div_cancel₀ ε hcard_pos.ne'
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have heq : (P ^ t) x = π := by
      ext y
      have h1 : ∑ z : Ω, (P ^ t) x z = 1 := (hP.pow t).row_sum x
      have h2 : ∑ z : Ω, π z = 1 := hπ_prob.sum_eq_one
      rw [Fintype.sum_subsingleton _ y] at h1 h2
      exact h1.trans h2.symm
    rw [heq, tvDistVec_self]
    exact hε.le

/-- Mixing-time bound for a positive row-stochastic matrix $P$:
$t_{\mathrm{mix}}(\varepsilon) \le \lceil \frac{1}{2 p_{\min}} \ln\frac{|\Omega|}{\varepsilon}
\rceil + 1$ for every $\varepsilon > 0$. -/
theorem mixingTime_le_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ε : ℝ} (hε : 0 < ε) :
    P.mixingTime π ε ≤
      Nat.ceil (1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε)) + 1 := by
  set T : ℕ := Nat.ceil (1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε)) + 1
  refine Matrix.mixingTime_le_of_le (maxTvDist_le_of_log_bound hP hPos hπ_prob hπ_stat hε ?_)
  push_cast [T]
  linarith [Nat.le_ceil (1 / (2 * minEntry P) * Real.log ((Fintype.card Ω : ℝ) / ε))]

/-- Standard mixing-time bound ($t_{\mathrm{mix}} = t_{\mathrm{mix}}(1/4)$) for a positive
row-stochastic matrix $P$. -/
theorem stdMixingTime_le_of_isPositiveMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsStochasticMatrix P) (hPos : IsPositiveMatrix P)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    stdMixingTime P π ≤
      Nat.ceil (1 / (2 * minEntry P) * Real.log (4 * (Fintype.card Ω : ℝ))) + 1 := by
  rw [stdMixingTime_def, show 4 * (Fintype.card Ω : ℝ) = (Fintype.card Ω : ℝ) / (1 / 4 : ℝ) by ring]
  exact mixingTime_le_of_isPositiveMatrix hP hPos hπ_prob hπ_stat (by norm_num)

/-- Positivity exponent $m = \min\{k \ge 1 : Q^k > 0\}$ of a square matrix $Q$. -/
noncomputable def positivityExponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Matrix Ω Ω ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsPositiveMatrix (Q ^ k)}

/-- Definitional unfolding of `positivityExponent`. -/
lemma positivityExponent_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Matrix Ω Ω ℝ) :
    positivityExponent Q = sInf {k : ℕ | 1 ≤ k ∧ IsPositiveMatrix (Q ^ k)} :=
  rfl

/-- Attainment of `positivityExponent Q` for any ergodic matrix $Q$: both
$1 \le \mathrm{positivityExponent}\,Q$ and $Q^{\mathrm{positivityExponent}\,Q} > 0$ hold. -/
theorem positivityExponent_mem_of_isErgodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} (hErg : IsErgodic Q) :
    1 ≤ positivityExponent Q ∧ IsPositiveMatrix (Q ^ positivityExponent Q) := by
  obtain ⟨k, hk1, hkPos⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  have hne : {m : ℕ | 1 ≤ m ∧ IsPositiveMatrix (Q ^ m)}.Nonempty :=
    ⟨k, hk1, hkPos k le_rfl⟩
  exact Nat.sInf_mem hne

/-- For any ergodic matrix $Q$, $1 \le \mathrm{positivityExponent}\,Q$. -/
theorem one_le_positivityExponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} (hErg : IsErgodic Q) :
    1 ≤ positivityExponent Q :=
  (positivityExponent_mem_of_isErgodic hErg).1

/-- For any ergodic matrix $Q$, the power $Q^{\mathrm{positivityExponent}\,Q}$ is a positive
matrix. -/
theorem isPositiveMatrix_pow_positivityExponent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} (hErg : IsErgodic Q) :
    IsPositiveMatrix (Q ^ positivityExponent Q) :=
  (positivityExponent_mem_of_isErgodic hErg).2

/-- Minimality of `positivityExponent Q`: whenever $k \ge 1$ and $Q^k$ is positive,
`positivityExponent Q ≤ k`. -/
lemma positivityExponent_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : Matrix Ω Ω ℝ} {k : ℕ} (hk : 1 ≤ k) (hPos : IsPositiveMatrix (Q ^ k)) :
    positivityExponent Q ≤ k :=
  Nat.sInf_le ⟨hk, hPos⟩

/-- Explicit quantitative mixing-time bound for an arbitrary ergodic row-stochastic matrix $Q$
on a nonempty finite state space: letting $m = \min\{k \ge 1 : Q^k > 0\}$ and
$p_{\min} = \min_{r, s} (Q^m)(r, s)$, for every $\varepsilon > 0$ one has
$t_{\mathrm{mix}}(\varepsilon) \le m \bigl(\lceil \frac{1}{2 p_{\min}}
\ln\frac{|\Omega|}{\varepsilon} \rceil + 1\bigr)$. -/
theorem mixingTime_le_of_isErgodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hQ : IsStochasticMatrix Q) (hErg : IsErgodic Q)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure Q π) {ε : ℝ} (hε : 0 < ε) :
    Q.mixingTime π ε ≤
      positivityExponent Q *
        (Nat.ceil
          (1 / (2 * minEntry (Q ^ positivityExponent Q)) *
            Real.log ((Fintype.card Ω : ℝ) / ε)) + 1) := by
  set m : ℕ := positivityExponent Q
  set K : ℕ :=
    Nat.ceil (1 / (2 * minEntry (Q ^ m)) * Real.log ((Fintype.card Ω : ℝ) / ε)) + 1
  have hQm_stoch : IsStochasticMatrix (Q ^ m) := hQ.pow m
  have hQm_pos : IsPositiveMatrix (Q ^ m) := isPositiveMatrix_pow_positivityExponent hErg
  have hπ_stat_m : IsStationaryMeasure (Q ^ m) π := hπ_stat.pow m
  have hKm_le : (Q ^ m).maxTvDist π K ≤ ε := by
    refine maxTvDist_le_of_log_bound hQm_stoch hQm_pos hπ_prob hπ_stat_m hε ?_
    push_cast [K]
    linarith [Nat.le_ceil (1 / (2 * minEntry (Q ^ m)) * Real.log ((Fintype.card Ω : ℝ) / ε))]
  have hdist_eq : Q.maxTvDist π (m * K) = (Q ^ m).maxTvDist π K := by
    rw [Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup', pow_mul]
  refine Matrix.mixingTime_le_of_le ?_
  rwa [hdist_eq]

/-- Standard mixing-time bound ($t_{\mathrm{mix}} = t_{\mathrm{mix}}(1/4)$) for a general ergodic
row-stochastic matrix $Q$. -/
theorem stdMixingTime_le_of_isErgodic {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hQ : IsStochasticMatrix Q) (hErg : IsErgodic Q)
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure Q π) :
    stdMixingTime Q π ≤
      positivityExponent Q *
        (Nat.ceil
          (1 / (2 * minEntry (Q ^ positivityExponent Q)) *
            Real.log (4 * (Fintype.card Ω : ℝ))) + 1) := by
  rw [stdMixingTime_def, show 4 * (Fintype.card Ω : ℝ) = (Fintype.card Ω : ℝ) / (1 / 4 : ℝ) by ring]
  exact mixingTime_le_of_isErgodic hQ hErg hπ_prob hπ_stat (by norm_num)

end MixingTimeBounds

/-! ### 5. Hypercube random walk antipodal probability and mixing-rate witness -/

section HypercubeRandomWalk

/-- Flip coordinate $i \in \mathrm{Fin}\,n$ of a boolean hypercube vertex
$u : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def flipBit {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update u i (!u i)

/-- Standard nearest-neighbor random walk transition matrix on the $n$-dimensional hypercube
$\{0, 1\}^n \simeq (\mathrm{Fin}\,n \to \mathrm{Bool})$, assigning transition probability $1/n$
between vertices at Hamming distance $1$ and $0$ otherwise. -/
noncomputable def hypercubeWalkMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun u v ↦ if hammingDist u v = 1 then (1 : ℝ) / (n : ℝ) else 0

/-- Definitional unfolding of `hypercubeWalkMatrix`. -/
lemma hypercubeWalkMatrix_def (n : ℕ) :
    hypercubeWalkMatrix n =
      Matrix.of fun u v ↦ if hammingDist u v = 1 then (1 : ℝ) / (n : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `hypercubeWalkMatrix`. -/
@[simp, grind =]
lemma hypercubeWalkMatrix_apply (n : ℕ) (u v : Fin n → Bool) :
    hypercubeWalkMatrix n u v = if hammingDist u v = 1 then (1 : ℝ) / (n : ℝ) else 0 :=
  rfl

private lemma flipBit_self {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    flipBit u i i = !u i :=
  Function.update_self ..

private lemma flipBit_of_ne {n : ℕ} (u : Fin n → Bool) {i j : Fin n} (hji : j ≠ i) :
    flipBit u i j = u j :=
  Function.update_of_ne hji _ u

private lemma flipBit_injective {n : ℕ} (u : Fin n → Bool) :
    Function.Injective (flipBit u) := by
  intro i j hij
  by_contra hne
  have hi := congr_fun hij i
  rw [flipBit_self, flipBit_of_ne u hne] at hi
  cases u i <;> simp at hi

private lemma diff_filter_flipBit_singleton {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ u j ≠ flipBit u i j) = {i} := by
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  by_cases hji : j = i
  · subst hji
    rw [flipBit_self]
    cases u j <;> simp
  · rw [flipBit_of_ne u hji]
    simp [hji]

private lemma hammingDist_flipBit {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    hammingDist u (flipBit u i) = 1 := by
  change (Finset.univ.filter (fun j : Fin n ↦ u j ≠ flipBit u i j)).card = 1
  rw [diff_filter_flipBit_singleton, Finset.card_singleton]

private lemma eq_flipBit_of_hammingDist_eq_one {n : ℕ} {u w : Fin n → Bool}
    (h : hammingDist u w = 1) :
    ∃ i : Fin n, flipBit u i = w := by
  change (Finset.univ.filter (fun j : Fin n ↦ u j ≠ w j)).card = 1 at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j ↦ ?_⟩
  have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ u k ≠ w k) ↔ j = i := by
    rw [hi, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_cases hji : j = i
  · subst hji
    have hne : u j ≠ w j := hmem.mpr rfl
    rw [flipBit_self]
    cases hu : u j <;> cases hw : w j <;> simp_all
  · have heq : u j = w j := not_ne_iff.mp (mt hmem.mp hji)
    rw [flipBit_of_ne u hji, heq]

private lemma filter_hammingDist_eq_one_eq_image_flipBit {n : ℕ} (u : Fin n → Bool) :
    Finset.univ.filter (fun w : Fin n → Bool ↦ hammingDist u w = 1) =
      Finset.univ.image (flipBit u) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨eq_flipBit_of_hammingDist_eq_one,
    fun ⟨i, hi⟩ ↦ hi ▸ hammingDist_flipBit u i⟩

private lemma sum_hypercubeWalkMatrix_mul {n : ℕ} (u : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    ∑ w : Fin n → Bool, hypercubeWalkMatrix n u w * f w =
      ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * f (flipBit u i) := by
  simp_rw [hypercubeWalkMatrix_apply, ite_mul, zero_mul, ← Finset.sum_filter,
    filter_hammingDist_eq_one_eq_image_flipBit]
  exact Finset.sum_image fun i _ j _ hij ↦ flipBit_injective u hij

/-- For every dimension $n \ge 1$, the $n$-dimensional hypercube walk matrix is row-stochastic. -/
theorem isStochasticMatrix_hypercubeWalkMatrix {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (hypercubeWalkMatrix n) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [hypercubeWalkMatrix_apply]
    split_ifs <;> positivity
  · have hsum := sum_hypercubeWalkMatrix_mul u (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [hsum, mul_one_div_cancel hn0]

private lemma hammingDist_flipBit_of_ne {n : ℕ} {u v : Fin n → Bool} {i : Fin n}
    (hne : u i ≠ v i) :
    hammingDist (flipBit u i) v + 1 = hammingDist u v := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ flipBit u i j ≠ v j)) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hne⟩
    · rw [flipBit_of_ne u hji]
      simp [hji]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ flipBit u i j ≠ v j) := by
    rw [Finset.mem_filter, flipBit_self]
    cases hu : u i <;> cases hv : v i <;> simp_all
  change (Finset.univ.filter (fun j : Fin n ↦ flipBit u i j ≠ v j)).card + 1 =
    (Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j)).card
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma hammingDist_flipBit_of_eq {n : ℕ} {u v : Fin n → Bool} {i : Fin n}
    (heq : u i = v i) :
    hammingDist (flipBit u i) v = hammingDist u v + 1 := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ flipBit u i j ≠ v j) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j)) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji
      rw [flipBit_self, heq]
      cases v j <;> simp
    · rw [flipBit_of_ne u hji]
      simp [hji]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j) := by
    simp [heq]
  change (Finset.univ.filter (fun j : Fin n ↦ flipBit u i j ≠ v j)).card =
    (Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j)).card + 1
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Zero-transition vanishing below Hamming distance: if $k < d_H(u, v)$, then the $k$-step
hypercube transition probability `(hypercubeWalkMatrix n ^ k) u v` is $0$. -/
theorem hypercubeWalkMatrix_pow_eq_zero_of_lt_hammingDist {n : ℕ} {k : ℕ}
    {u v : Fin n → Bool} (hlt : k < hammingDist u v) :
    (hypercubeWalkMatrix n ^ k) u v = 0 := by
  induction k generalizing u with
  | zero =>
    have hne : u ≠ v := hammingDist_pos.mp hlt
    simp [pow_zero, hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_hypercubeWalkMatrix_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have htri : hammingDist u v ≤ hammingDist u (flipBit u i) + hammingDist (flipBit u i) v :=
      hammingDist_triangle u (flipBit u i) v
    rw [hammingDist_flipBit] at htri
    rw [ih (by omega), mul_zero]

/-- Exact shortest-path transition probability on the $n$-dimensional hypercube: for any two
vertices $u, v$ at Hamming distance $k = d_H(u, v)$, the $k$-step transition probability equals
$k! / n^k$. -/
theorem hypercubeWalkMatrix_pow_hammingDist {n : ℕ} {k : ℕ} {u v : Fin n → Bool}
    (hd : hammingDist u v = k) :
    (hypercubeWalkMatrix n ^ k) u v = (Nat.factorial k : ℝ) / (n : ℝ) ^ k := by
  induction k generalizing u with
  | zero =>
    have huv : u = v := hammingDist_eq_zero.mp hd
    subst huv
    simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_hypercubeWalkMatrix_mul]
    set D : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ u i ≠ v i)
    have hcardD : D.card = k + 1 := hd
    rw [← Finset.sum_add_sum_compl D]
    have hsum_compl :
        ∑ i ∈ Dᶜ, ((1 : ℝ) / (n : ℝ)) * (hypercubeWalkMatrix n ^ k) (flipBit u i) v = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have heq : u i = v i := by
        simpa [D] using Finset.mem_compl.mp hi
      have hdist : hammingDist (flipBit u i) v = k + 2 := by
        rw [hammingDist_flipBit_of_eq heq, hd]
      rw [hypercubeWalkMatrix_pow_eq_zero_of_lt_hammingDist (by omega), mul_zero]
    have hsum_D :
        ∑ i ∈ D, ((1 : ℝ) / (n : ℝ)) * (hypercubeWalkMatrix n ^ k) (flipBit u i) v =
          ((k + 1 : ℕ) : ℝ) * (((1 : ℝ) / (n : ℝ)) * ((Nat.factorial k : ℝ) / (n : ℝ) ^ k)) := by
      have hcongr :
          ∀ i ∈ D, ((1 : ℝ) / (n : ℝ)) * (hypercubeWalkMatrix n ^ k) (flipBit u i) v =
            ((1 : ℝ) / (n : ℝ)) * ((Nat.factorial k : ℝ) / (n : ℝ) ^ k) := by
        intro i hi
        have hne : u i ≠ v i := (Finset.mem_filter.mp hi).2
        have hdist : hammingDist (flipBit u i) v = k := by
          have := hammingDist_flipBit_of_ne hne
          omega
        rw [ih hdist]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcardD, nsmul_eq_mul]
    rw [hsum_D, hsum_compl, add_zero, Nat.factorial_succ, pow_succ']
    push_cast
    ring

/-- Antipodal $n$-step transition probability on the $n$-dimensional hypercube: starting at the
all-`false` vertex $[0, \dots, 0]$, the probability of reaching the antipodal all-`true` vertex
$[1, \dots, 1]$ in $n$ steps of `hypercubeWalkMatrix n` equals $n! / n^n$. -/
theorem hypercubeWalkMatrix_pow_antipodal (n : ℕ) :
    (hypercubeWalkMatrix n ^ n) (fun _ ↦ false) (fun _ ↦ true) =
      (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by
  refine hypercubeWalkMatrix_pow_hammingDist ?_
  change (Finset.univ.filter (fun _ : Fin n ↦ false ≠ true)).card = n
  simp

private lemma lazyChain_hypercubeWalkMatrix_pow_eq_sum (n m : ℕ) :
    ((hypercubeWalkMatrix n).lazyChain ^ m) =
      (1 / 2 : ℝ) ^ m •
        ∑ k ∈ Finset.range (m + 1), m.choose k • hypercubeWalkMatrix n ^ k := by
  have hcomm : Commute (hypercubeWalkMatrix n) (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) :=
    Commute.one_right _
  rw [Matrix.lazyChain_def, smul_pow, add_comm, hcomm.add_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, Matrix.mul_one, ← Nat.cast_comm, nsmul_eq_mul]

/-- Antipodal $n$-step transition probability for the $\frac{1}{2}$-lazy hypercube walk
`(hypercubeWalkMatrix n).lazyChain`: moving from $[0, \dots, 0]$ to $[1, \dots, 1]$ in $n$ steps
has probability $n! / (2^n n^n)$ (reduced by an additional factor of $2^n$). -/
theorem lazyChain_hypercubeWalkMatrix_pow_antipodal (n : ℕ) :
    ((hypercubeWalkMatrix n).lazyChain ^ n) (fun _ ↦ false) (fun _ ↦ true) =
      (Nat.factorial n : ℝ) / ((2 : ℝ) ^ n * (n : ℝ) ^ n) := by
  rw [lazyChain_hypercubeWalkMatrix_pow_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsingle :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k • hypercubeWalkMatrix n ^ k) (fun _ ↦ false) (fun _ ↦ true) =
        (hypercubeWalkMatrix n ^ n) (fun _ ↦ false) (fun _ ↦ true) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hklt : k < hammingDist (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true) := by
        have hk_le : k < n := by
          have := Finset.mem_range.mp hk
          omega
        change k < (Finset.univ.filter (fun _ : Fin n ↦ false ≠ true)).card
        simpa using hk_le
      rw [Matrix.smul_apply, hypercubeWalkMatrix_pow_eq_zero_of_lt_hammingDist hklt, nsmul_zero]
    · intro hn_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_mem
  rw [hsingle, hypercubeWalkMatrix_pow_antipodal, one_div_pow]
  ring

private lemma lazyChain_hypercubeWalkMatrix_pow_pos_of_hammingDist_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (u v : Fin n → Bool), hammingDist u v ≤ m →
      0 < ((hypercubeWalkMatrix n).lazyChain ^ m) u v
  | 0, u, v, hle => by
    have huv : u = v := hammingDist_eq_zero.mp (Nat.le_zero.mp hle)
    subst huv
    simp
  | m + 1, u, v, hle => by
    have hnn_P : ∀ x y : Fin n → Bool, 0 ≤ hypercubeWalkMatrix n x y :=
      (isStochasticMatrix_hypercubeWalkMatrix hn).nonneg
    have hnn_Q : ∀ x y : Fin n → Bool, 0 ≤ (hypercubeWalkMatrix n).lazyChain x y :=
      (Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_hypercubeWalkMatrix hn)).nonneg
    rw [pow_succ', Matrix.mul_apply]
    by_cases huv : u = v
    · subst huv
      have hstay : 0 < (hypercubeWalkMatrix n).lazyChain u u := by
        rw [Matrix.lazyChain_apply]
        split_ifs with hself
        · linarith [hnn_P u u]
        · exact absurd rfl hself
      have hrest : 0 < ((hypercubeWalkMatrix n).lazyChain ^ m) u u :=
        lazyChain_hypercubeWalkMatrix_pow_pos_of_hammingDist_le hn m u u (by simp)
      exact Finset.sum_pos'
        (fun w _ ↦ mul_nonneg (hnn_Q u w) (Matrix.pow_apply_nonneg hnn_Q m w u))
        ⟨u, Finset.mem_univ u, mul_pos hstay hrest⟩
    · have hd_pos : 0 < hammingDist u v := hammingDist_pos.mpr huv
      obtain ⟨i, hi⟩ := Finset.Nonempty.exists_mem (Finset.card_pos.mp hd_pos)
      have hne : u i ≠ v i := (Finset.mem_filter.mp hi).2
      have hstep : 0 < (hypercubeWalkMatrix n).lazyChain u (flipBit u i) := by
        rw [Matrix.lazyChain_apply, hypercubeWalkMatrix_apply]
        have hhd1 : hammingDist u (flipBit u i) = 1 := hammingDist_flipBit u i
        have h1n : 0 < (1 : ℝ) / (n : ℝ) := by positivity
        split_ifs <;> linarith
      have hd_next : hammingDist (flipBit u i) v ≤ m := by
        have := hammingDist_flipBit_of_ne hne
        omega
      have hrest : 0 < ((hypercubeWalkMatrix n).lazyChain ^ m) (flipBit u i) v :=
        lazyChain_hypercubeWalkMatrix_pow_pos_of_hammingDist_le hn m (flipBit u i) v hd_next
      exact Finset.sum_pos'
        (fun w _ ↦ mul_nonneg (hnn_Q u w) (Matrix.pow_apply_nonneg hnn_Q m w v))
        ⟨flipBit u i, Finset.mem_univ _, mul_pos hstep hrest⟩

/-- For every $n \ge 1$, the $n$-th power of the lazy hypercube walk matrix
`(hypercubeWalkMatrix n).lazyChain ^ n` is strictly positive, since every pair of vertices has
Hamming distance at most $n$. -/
theorem isPositiveMatrix_lazyChain_hypercubeWalkMatrix_pow {n : ℕ} (hn : 1 ≤ n) :
    IsPositiveMatrix ((hypercubeWalkMatrix n).lazyChain ^ n) := by
  rw [isPositiveMatrix_iff]
  intro u v
  exact lazyChain_hypercubeWalkMatrix_pow_pos_of_hammingDist_le hn n u v
    (by simpa using (hammingDist_le_card_fintype (x := u) (y := v)))

/-- For every $n \ge 1$, the lazy hypercube random walk `(hypercubeWalkMatrix n).lazyChain` is
ergodic. -/
theorem isErgodic_lazyChain_hypercubeWalkMatrix {n : ℕ} (hn : 1 ≤ n) :
    IsErgodic (hypercubeWalkMatrix n).lazyChain := by
  rw [isErgodic_iff_isPrimitive]
  exact ⟨(Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_hypercubeWalkMatrix hn)).nonneg,
    n, hn, fun u v ↦
      isPositiveMatrix_iff.mp (isPositiveMatrix_lazyChain_hypercubeWalkMatrix_pow hn) u v⟩

/-- For every $n \ge 1$, the positivity exponent $m = \min\{k \ge 1 : Q^k > 0\}$ of the lazy
$n$-dimensional hypercube walk equals $n$ (linear in the description length $n$, whereas the state
space has size $2^n$). -/
theorem positivityExponent_lazyChain_hypercubeWalkMatrix {n : ℕ} (hn : 1 ≤ n) :
    positivityExponent (hypercubeWalkMatrix n).lazyChain = n := by
  refine le_antisymm
    (positivityExponent_le hn (isPositiveMatrix_lazyChain_hypercubeWalkMatrix_pow hn)) ?_
  by_contra! hlt
  set m := positivityExponent (hypercubeWalkMatrix n).lazyChain
  have hm_pos : IsPositiveMatrix ((hypercubeWalkMatrix n).lazyChain ^ m) :=
    isPositiveMatrix_pow_positivityExponent (isErgodic_lazyChain_hypercubeWalkMatrix hn)
  have hanti_pos :
      0 < ((hypercubeWalkMatrix n).lazyChain ^ m) (fun _ ↦ false) (fun _ ↦ true) :=
    isPositiveMatrix_iff.mp hm_pos (fun _ ↦ false) (fun _ ↦ true)
  have hanti_zero :
      ((hypercubeWalkMatrix n).lazyChain ^ m) (fun _ ↦ false) (fun _ ↦ true) = 0 := by
    rw [lazyChain_hypercubeWalkMatrix_pow_eq_sum, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    suffices hsum :
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k • hypercubeWalkMatrix n ^ k) (fun _ ↦ false) (fun _ ↦ true) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < hammingDist (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true) := by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      change k < (Finset.univ.filter (fun _ : Fin n ↦ false ≠ true)).card
      simpa using lt_of_le_of_lt hk_le hlt
    rw [Matrix.smul_apply, hypercubeWalkMatrix_pow_eq_zero_of_lt_hammingDist hklt, nsmul_zero]
  linarith

/-- Inverse-exponential bottleneck for $p_{\min}$ on the lazy $n$-dimensional hypercube walk:
the minimum entry of `(hypercubeWalkMatrix n).lazyChain ^ n` is at most $n! / (2^n n^n)$ (and the
antipodal entry of `hypercubeWalkMatrix n ^ n` itself is $n! / n^n$). -/
theorem minEntry_lazyChain_hypercubeWalkMatrix_pow_le (n : ℕ) :
    minEntry ((hypercubeWalkMatrix n).lazyChain ^ n) ≤
      (Nat.factorial n : ℝ) / ((2 : ℝ) ^ n * (n : ℝ) ^ n) := by
  rw [← lazyChain_hypercubeWalkMatrix_pow_antipodal n]
  exact minEntry_le ((hypercubeWalkMatrix n).lazyChain ^ n) (fun _ ↦ false) (fun _ ↦ true)

end HypercubeRandomWalk

end Papers.arxiv_2204_00784
