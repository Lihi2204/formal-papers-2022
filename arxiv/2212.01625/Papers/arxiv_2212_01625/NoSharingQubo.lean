module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Colucci, Stan van der Linde, Frank
   Phillipson, "Power network optimization: a quantum approach", arXiv:2212.01625 (v1),
   https://arxiv.org/abs/2212.01625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01625.GraphPartitioning
import Mathlib.Tactic

/-!
# QUBO Formulation and Exact CQM–BQM Equivalence Without Electricity Sharing

This module formalizes the balancing constraint penalty, the full QUBO Hamiltonian, the binary
variable count (Section 4.1, Eqs. (18)–(19) and line 274), and the exact CQM–BQM optimality
equivalence (Section 5.1, lines 387–392) for the graph partitioning model without electricity
sharing from Colucci, van der Linde, and Phillipson (`arXiv:2212.01625v1`,
`main_v1.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_01625.balancePenaltyTerm`,
  `Papers.arxiv_2212_01625.balancePenalty`,
  `Papers.arxiv_2212_01625.clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter`,
  `Papers.arxiv_2212_01625.isBalanced_iff_exists_forall_balancePenaltyTerm_le_quarter`,
  `Papers.arxiv_2212_01625.exists_balancePenalty_le_of_isBalanced`,
  `Papers.arxiv_2212_01625.quarter_lt_balancePenalty_of_not_isBalanced`,
  `Papers.arxiv_2212_01625.le_balancePenalty_of_not_isBalanced`:
  per-cluster and total balancing penalties $P_{\mathrm{bc}}(\bm{v}, \bm{x}; K)$, the
  $\frac{1}{4}$-threshold feasibility characterization, and the exact infeasible penalty lower
  bound $\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$.
* `Papers.arxiv_2212_01625.quboHamiltonianNoSharing`,
  `Papers.arxiv_2212_01625.quboHamiltonianNoSharing_of_isOneHot`,
  `Papers.arxiv_2212_01625.quboHamiltonianNoSharing_nonneg`,
  `Papers.arxiv_2212_01625.noSharing_qubo_var_card`:
  full QUBO Hamiltonian without electricity sharing and its exact variable count $P(|V| + K)$.
* `Papers.arxiv_2212_01625.exists_cqm_optimal_noSharing`,
  `Papers.arxiv_2212_01625.exists_bqm_minimizer_noSharing`,
  `Papers.arxiv_2212_01625.bqm_minimizer_cqm_optimal_of_bounds`,
  `Papers.arxiv_2212_01625.exists_qubo_params_cqm_eq_bqm`:
  existence of CQM and BQM global minimizers and exact CQM–BQM optimality equivalence under
  explicit hyperparameter separation bounds and constructive existence of valid $(K,
  \lambda_{\mathrm{oh}}, \lambda_{\mathrm{bc}})$.

## Source correspondence

* Section 4.1, Eq. (18):
  `Papers.arxiv_2212_01625.balancePenaltyTerm`,
  `Papers.arxiv_2212_01625.balancePenalty`,
  `Papers.arxiv_2212_01625.clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter`,
  `Papers.arxiv_2212_01625.isBalanced_iff_exists_forall_balancePenaltyTerm_le_quarter`.
* Section 4.1, Eq. (19) (, line 274):
  `Papers.arxiv_2212_01625.quboHamiltonianNoSharing`,
  `Papers.arxiv_2212_01625.noSharing_qubo_var_card`.
* Section 5.1 (lines 387–392) and Eq. (19):
  `Papers.arxiv_2212_01625.exists_cqm_optimal_noSharing`,
  `Papers.arxiv_2212_01625.bqm_minimizer_cqm_optimal_of_bounds`,
  `Papers.arxiv_2212_01625.exists_qubo_params_cqm_eq_bqm`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment

/-! ### 1. Balancing constraint penalty without electricity sharing -/

/-- The per-cluster balancing constraint penalty term in Eq. (18) for cluster $p \in
\mathrm{Fin}\,P$ and $K$-bit slack vector $\bm{x} : \mathrm{Fin}\,K \to \mathbb{R}$:
$\left(\frac{2^K - 1/2}{-c}\left(-c + \sum_{n \in V} v_{n,p}(w_n - k)\right) -
\sum_{a=0}^{K-1} 2^a x_a\right)^2$, where $c = \mathrm{balanceLowerBound}(w, k)$. -/
def balancePenaltyTerm {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (x : Fin K → ℝ) : ℝ :=
  (((2 : ℝ) ^ K - 1 / 2) / (-balanceLowerBound w k) *
      (-balanceLowerBound w k + ∑ n : V, v n p * (w n - k)) -
    binaryAncillaVal x) ^ 2

theorem balancePenaltyTerm_def {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (x : Fin K → ℝ) :
    balancePenaltyTerm w k v p x =
      (((2 : ℝ) ^ K - 1 / 2) / (-balanceLowerBound w k) *
          (-balanceLowerBound w k + ∑ n : V, v n p * (w n - k)) -
        binaryAncillaVal x) ^ 2 := by rfl

/-- Every per-cluster balancing penalty term is nonnegative. -/
theorem balancePenaltyTerm_nonneg {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (x : Fin K → ℝ) :
    0 ≤ balancePenaltyTerm w k v p x :=
  sq_nonneg _

/-- Expresses `balancePenaltyTerm` via `ineqScale 0 (balanceLowerBound w k) K` and
`clusterExcess w k v p`. -/
theorem balancePenaltyTerm_eq_ineqScale {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (x : Fin K → ℝ) :
    balancePenaltyTerm w k v p x =
      (ineqScale 0 (balanceLowerBound w k) K *
          (clusterExcess w k v p - balanceLowerBound w k) -
        binaryAncillaVal x) ^ 2 := by
  rw [balancePenaltyTerm_def, ineqScale_def, zero_sub, clusterExcess_eq_sum_mul_sub]
  ring

/-- Identifies `balancePenaltyTerm w k v p x` with the general linear-inequality penalty
`ineqPenalty` applied to weights `fun n ↦ w n - k`, upper threshold `0`, and lower bound
`balanceLowerBound w k`. -/
theorem balancePenaltyTerm_eq_ineqPenalty {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (p : Fin P) (x : Fin K → ℝ) :
    balancePenaltyTerm w k v p x =
      ineqPenalty (fun n ↦ w n - k) 0 (balanceLowerBound w k) (fun n ↦ v n p) x := by
  rw [balancePenaltyTerm_eq_ineqScale, ineqPenalty_def, clusterExcess_eq_dotProduct]

/-- The total balancing constraint penalty $P_{\mathrm{bc}}(\bm{v}, \bm{x}; K)$ in Eq. (18),
summed over all clusters $p \in \mathrm{Fin}\,P$. -/
def balancePenalty {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, balancePenaltyTerm w k v p (fun a ↦ x a p)

theorem balancePenalty_def {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    balancePenalty w k v x =
      ∑ p : Fin P, balancePenaltyTerm w k v p (fun a ↦ x a p) := by rfl

/-- The total balancing penalty `balancePenalty w k v x` is always nonnegative. -/
theorem balancePenalty_nonneg {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    0 ≤ balancePenalty w k v x :=
  Finset.sum_nonneg fun p _ ↦ balancePenaltyTerm_nonneg w k v p (fun a ↦ x a p)

/-- Expresses `balancePenalty w k v x` as a sum of `ineqPenalty` terms across clusters. -/
theorem balancePenalty_eq_sum_ineqPenalty {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    balancePenalty w k v x =
      ∑ p : Fin P,
        ineqPenalty (fun n ↦ w n - k) 0 (balanceLowerBound w k) (fun n ↦ v n p)
          (fun a ↦ x a p) := by
  rw [balancePenalty_def]
  exact Finset.sum_congr rfl fun p _ ↦ balancePenaltyTerm_eq_ineqPenalty w k v p (fun a ↦ x a p)

/-- Single-cluster $\frac{1}{4}$-threshold equivalence: when `balanceLowerBound w k < 0` and
$\bm{v}$ is binary, cluster $p$ satisfies `clusterExcess w k v p ≤ 0` if and only if there exists
a binary slack vector $\bm{x}_p \in \{0, 1\}^K$ with `balancePenaltyTerm w k v p x_p ≤ 1 / 4`. -/
theorem clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (p : Fin P) :
    clusterExcess w k v p ≤ 0 ↔
      ∃ x_p : Fin K → ℝ, IsBinaryVec x_p ∧ balancePenaltyTerm w k v p x_p ≤ 1 / 4 := by
  have hcol : IsBinaryVec (fun n ↦ v n p) := (isBinaryAssignment_iff_forall_col v).mp hv p
  have hlb : ∀ y : V → ℝ, IsBinaryVec y →
      balanceLowerBound w k ≤ (fun n ↦ w n - k) ⬝ᵥ y := by
    intro y hy
    rw [balanceLowerBound_eq_tightLowerBound]
    exact tightLowerBound_le_dotProduct (fun n ↦ w n - k) hy
  have hmem : clusterExcess w k v p ≤ 0 ↔
      (fun n ↦ v n p) ∈ feasibleSet (fun n ↦ w n - k) 0 := by
    rw [mem_feasibleSet_iff, and_iff_right hcol, clusterExcess_eq_dotProduct]
  rw [hmem, mem_feasibleSet_iff_exists_ineqPenalty_le_quarter
    (K := K) (fun n ↦ w n - k) 0 (balanceLowerBound w k) hc hlb hcol]
  simp_rw [balancePenaltyTerm_eq_ineqPenalty]

/-- Whenever a binary cluster $p$ violates the balancing constraint (`0 < clusterExcess w k v p`),
every binary slack vector $\bm{x}_p \in \{0, 1\}^K$ incurs penalty strictly greater than
$\frac{1}{4}$. -/
theorem quarter_lt_balancePenaltyTerm_of_clusterExcess_pos
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    {p : Fin P} (hp : 0 < clusterExcess w k v p) {x_p : Fin K → ℝ} (hx_p : IsBinaryVec x_p) :
    1 / 4 < balancePenaltyTerm w k v p x_p := by
  have hnot : ¬ clusterExcess w k v p ≤ 0 := not_le.mpr hp
  rw [clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter
    (K := K) w k hc hv p] at hnot
  push Not at hnot
  exact hnot x_p hx_p

/-- Global $\frac{1}{4}$-threshold feasibility equivalence: when `balanceLowerBound w k < 0` and
$\bm{v}$ is binary, `IsBalanced w k v` holds if and only if there exists a binary slack matrix
$\bm{x} \in \{0, 1\}^{K \times P}$ making every cluster penalty term at most $\frac{1}{4}$. -/
theorem isBalanced_iff_exists_forall_balancePenaltyTerm_le_quarter
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) :
    IsBalanced w k v ↔
      ∃ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) ∧
        ∀ p : Fin P, balancePenaltyTerm w k v p (fun a ↦ x a p) ≤ 1 / 4 := by
  classical
  rw [isBalanced_iff]
  constructor
  · intro hbal
    have hchoice : ∀ p : Fin P,
        ∃ x_p : Fin K → ℝ, IsBinaryVec x_p ∧ balancePenaltyTerm w k v p x_p ≤ 1 / 4 :=
      fun p ↦ (clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter
        w k hc hv p).mp (hbal p)
    refine ⟨fun a p ↦ (hchoice p).choose a, fun a p ↦ ?_, fun p ↦ (hchoice p).choose_spec.2⟩
    exact (isBinaryVec_iff _).mp (hchoice p).choose_spec.1 a
  · rintro ⟨x, hx, hterm⟩ p
    exact (clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter w k hc hv p).mpr
      ⟨fun a ↦ x a p, (isBinaryVec_iff _).mpr (fun a ↦ hx a p), hterm p⟩

/-- If a binary assignment $\bm{v}$ satisfies `IsBalanced w k v`, there exists a binary slack
matrix $\bm{x} \in \{0, 1\}^{K \times P}$ with total balancing penalty at most $\frac{P}{4}$. -/
theorem exists_balancePenalty_le_of_isBalanced
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hbal : IsBalanced w k v) :
    ∃ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) ∧
      balancePenalty w k v x ≤ (P : ℝ) / 4 := by
  obtain ⟨x, hx, hterm⟩ :=
    (isBalanced_iff_exists_forall_balancePenaltyTerm_le_quarter w k hc hv).mp hbal
  refine ⟨x, hx, ?_⟩
  rw [balancePenalty_def]
  calc
    (∑ p : Fin P, balancePenaltyTerm w k v p (fun a ↦ x a p))
      ≤ ∑ _p : Fin P, (1 / 4 : ℝ) := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (P : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- If a binary assignment $\bm{v}$ violates `IsBalanced w k v`, then every binary slack matrix
$\bm{x} \in \{0, 1\}^{K \times P}$ incurs total balancing penalty strictly above $\frac{1}{4}$. -/
theorem quarter_lt_balancePenalty_of_not_isBalanced
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hnot : ¬ IsBalanced w k v) {x : Fin K → Fin P → ℝ} (hx : ∀ a p, IsBinary (x a p)) :
    1 / 4 < balancePenalty w k v x := by
  rw [isBalanced_iff] at hnot
  push Not at hnot
  obtain ⟨p₀, hp₀⟩ := hnot
  have hterm : 1 / 4 < balancePenaltyTerm w k v p₀ (fun a ↦ x a p₀) :=
    quarter_lt_balancePenaltyTerm_of_clusterExcess_pos w k hc hv hp₀
      ((isBinaryVec_iff _).mpr fun a ↦ hx a p₀)
  have hsingle :
      balancePenaltyTerm w k v p₀ (fun a ↦ x a p₀) ≤ balancePenalty w k v x := by
    rw [balancePenalty_def]
    exact Finset.single_le_sum (fun p _ ↦ balancePenaltyTerm_nonneg w k v p (fun a ↦ x a p))
      (Finset.mem_univ p₀)
  linarith

/-- Exact single-cluster infeasible penalty lower bound: if `0 < clusterExcess w k v p₀` for a
binary assignment $\bm{v}$, then for every binary slack vector $\bm{x}_{p₀} \in \{0, 1\}^K$,
`balancePenaltyTerm` is bounded below by
$\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$ with
$\alpha_K = \mathrm{ineqScale}\,0\,(\mathrm{balanceLowerBound}\,w\,k)\,K$ and
$\varepsilon = \mathrm{clusterExcess}\,w\,k\,v\,p_0$. -/
theorem le_balancePenaltyTerm_of_clusterExcess_pos
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    {p₀ : Fin P} (hp₀ : 0 < clusterExcess w k v p₀)
    {x_p : Fin K → ℝ} (hx_p : IsBinaryVec x_p) :
    1 / 4 + ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀ +
        (ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀) ^ 2 ≤
      balancePenaltyTerm w k v p₀ x_p := by
  have hcol : IsBinaryVec (fun n ↦ v n p₀) := (isBinaryAssignment_iff_forall_col v).mp hv p₀
  have hnot_mem : (fun n ↦ v n p₀) ∉ feasibleSet (fun n ↦ w n - k) 0 := by
    intro hmem
    rw [mem_feasibleSet_iff, ← clusterExcess_eq_dotProduct] at hmem
    linarith [hmem.2]
  have hineq := le_ineqPenalty_of_not_mem_feasibleSet (K := K)
    (fun n ↦ w n - k) 0 (balanceLowerBound w k) hc hcol hnot_mem hx_p
  rw [← balancePenaltyTerm_eq_ineqPenalty, ← clusterExcess_eq_dotProduct] at hineq
  simpa only [sub_zero] using hineq

/-- Total infeasible balancing penalty lower bound: if `0 < clusterExcess w k v p₀` for a binary
assignment $\bm{v}$, then for every binary slack matrix $\bm{x} \in \{0, 1\}^{K \times P}$,
`balancePenalty w k v x` is at least
$\frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$ where
$\varepsilon = \mathrm{clusterExcess}\,w\,k\,v\,p_0$. -/
theorem le_balancePenalty_of_not_isBalanced
    {V : Type*} [Fintype V] {P K : ℕ} (w : V → ℝ) (k : ℝ)
    (hc : balanceLowerBound w k < 0) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    {p₀ : Fin P} (hp₀ : 0 < clusterExcess w k v p₀)
    {x : Fin K → Fin P → ℝ} (hx : ∀ a p, IsBinary (x a p)) :
    1 / 4 + ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀ +
        (ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀) ^ 2 ≤
      balancePenalty w k v x := by
  have hterm := le_balancePenaltyTerm_of_clusterExcess_pos w k hc hv hp₀
    ((isBinaryVec_iff _).mpr fun a ↦ hx a p₀)
  have hsingle :
      balancePenaltyTerm w k v p₀ (fun a ↦ x a p₀) ≤ balancePenalty w k v x := by
    rw [balancePenalty_def]
    exact Finset.single_le_sum (fun p _ ↦ balancePenaltyTerm_nonneg w k v p (fun a ↦ x a p))
      (Finset.mem_univ p₀)
  exact le_trans hterm hsingle

/-! ### 2. Total QUBO Hamiltonian without electricity sharing and variable count -/

/-- The total QUBO Hamiltonian without electricity sharing from Section 4.1, Eq. (19):
$H(\bm{v}) + \lambda_{\mathrm{oh}} P_{\mathrm{oh}}(\bm{v}) +
\lambda_{\mathrm{bc}} P_{\mathrm{bc}}(\bm{v}, \bm{x}; K)$. -/
def quboHamiltonianNoSharing {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (α β k lam_oh lam_bc : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) : ℝ :=
  partitionObjective G α β v +
    lam_oh * oneHotPenalty v +
    lam_bc * balancePenalty w k v x

theorem quboHamiltonianNoSharing_def {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (α β k lam_oh lam_bc : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x =
      partitionObjective G α β v +
        lam_oh * oneHotPenalty v +
        lam_bc * balancePenalty w k v x := by rfl

/-- When $\bm{v}$ satisfies `IsOneHot v`, the one-hot penalty vanishes from
`quboHamiltonianNoSharing`. -/
theorem quboHamiltonianNoSharing_of_isOneHot {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (α β k lam_oh lam_bc : ℝ)
    {v : V → Fin P → ℝ} (hoh : IsOneHot v) (x : Fin K → Fin P → ℝ) :
    quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x =
      partitionObjective G α β v + lam_bc * balancePenalty w k v x := by
  rw [quboHamiltonianNoSharing_def, (oneHotPenalty_eq_zero_iff v).mpr hoh]
  ring

/-- When $\alpha, \beta, \lambda_{\mathrm{bc}} \ge 0$ and $\bm{v}$ is binary and one-hot,
`quboHamiltonianNoSharing` is nonnegative. -/
theorem quboHamiltonianNoSharing_nonneg {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {α β k lam_oh lam_bc : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hbc : 0 ≤ lam_bc)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (x : Fin K → Fin P → ℝ) :
    0 ≤ quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x := by
  rw [quboHamiltonianNoSharing_of_isOneHot G w α β k lam_oh lam_bc hoh x]
  exact add_nonneg (partitionObjective_nonneg G hα hβ hv hoh)
    (mul_nonneg hbc (balancePenalty_nonneg w k v x))

/-- On any binary one-hot balanced assignment $\bm{v}$, there exists a binary slack matrix
$\bm{x}$ for which `quboHamiltonianNoSharing` is at most
`partitionObjective G α β v + lam_bc * (P / 4)`. -/
theorem exists_quboHamiltonianNoSharing_le_of_isBalanced {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {α β k lam_oh lam_bc : ℝ} (hbc : 0 ≤ lam_bc)
    (hc : balanceLowerBound w k < 0)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (hbal : IsBalanced w k v) :
    ∃ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) ∧
      quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x ≤
        partitionObjective G α β v + lam_bc * ((P : ℝ) / 4) := by
  obtain ⟨x, hx, hpen⟩ := exists_balancePenalty_le_of_isBalanced w k hc hv hbal
  refine ⟨x, hx, ?_⟩
  rw [quboHamiltonianNoSharing_of_isOneHot G w α β k lam_oh lam_bc hoh x]
  linarith [mul_le_mul_of_nonneg_left hpen hbc]

/-- Whenever a binary assignment $\bm{v}$ violates `IsOneHot`, `quboHamiltonianNoSharing` is at
least $\lambda_{\mathrm{oh}} - \beta P |E|$ for nonnegative parameters. -/
theorem lam_oh_sub_card_le_quboHamiltonianNoSharing_of_not_isOneHot
    {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    {α β k lam_oh lam_bc : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hoh_nonneg : 0 ≤ lam_oh) (hbc_nonneg : 0 ≤ lam_bc)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hnot : ¬ IsOneHot v)
    (x : Fin K → Fin P → ℝ) :
    lam_oh - β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) ≤
      quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x := by
  rw [quboHamiltonianNoSharing_def]
  have hobj := neg_mul_card_le_partitionObjective G hα hβ hv
  have hpen1 : 1 ≤ oneHotPenalty v := one_le_oneHotPenalty_of_not_isOneHot hv hnot
  have hoh_term : lam_oh ≤ lam_oh * oneHotPenalty v := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpen1 hoh_nonneg
  have hbc_term : 0 ≤ lam_bc * balancePenalty w k v x :=
    mul_nonneg hbc_nonneg (balancePenalty_nonneg w k v x)
  linarith

/-- Total binary variable count in the QUBO formulation without electricity sharing (Section 4.1,
line 274): the combined decision and ancilla space $(V \times \mathrm{Fin}\,P) \oplus
(\mathrm{Fin}\,K \times \mathrm{Fin}\,P)$ has cardinality $P(|V| + K)$. -/
theorem noSharing_qubo_var_card (V : Type*) [Fintype V] (P K : ℕ) :
    Fintype.card ((V × Fin P) ⊕ (Fin K × Fin P)) = P * (Fintype.card V + K) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### 3. Exact CQM–BQM optimality equivalence (Section 5.1) -/

/-- Existence of a CQM global minimizer: whenever the CQM feasible set
$\{\bm{v} \mid \mathrm{IsBinaryAssignment}\,\bm{v} \land \mathrm{IsOneHot}\,\bm{v} \land
\mathrm{IsBalanced}\,w\,k\,\bm{v}\}$ is nonempty on a finite vertex set $V$, there exists a
feasible assignment `v_opt` minimizing `partitionObjective G α β`. -/
theorem exists_cqm_optimal_noSharing {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (α β k : ℝ)
    (hne : {v : V → Fin P → ℝ | IsBinaryAssignment v ∧ IsOneHot v ∧ IsBalanced w k v}.Nonempty) :
    ∃ v_opt : V → Fin P → ℝ,
      IsBinaryAssignment v_opt ∧ IsOneHot v_opt ∧ IsBalanced w k v_opt ∧
      ∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → IsBalanced w k v →
        partitionObjective G α β v_opt ≤ partitionObjective G α β v := by
  classical
  have hfin :
      {v : V → Fin P → ℝ | IsBinaryAssignment v ∧ IsOneHot v ∧ IsBalanced w k v}.Finite :=
    finite_isBinaryAssignment.subset fun _ hv ↦ hv.1
  obtain ⟨v_opt, hv_mem, hv_min⟩ := Finset.exists_min_image hfin.toFinset
    (partitionObjective G α β) (hfin.toFinset_nonempty.mpr hne)
  obtain ⟨hv_bin, hv_oh, hv_bal⟩ := hfin.mem_toFinset.mp hv_mem
  exact ⟨v_opt, hv_bin, hv_oh, hv_bal, fun v hv hoh hbal ↦
    hv_min v (hfin.mem_toFinset.mpr ⟨hv, hoh, hbal⟩)⟩

/-- Unconditional existence of a global BQM minimizer $(\bm{v}^*, \bm{x}^*)$ for
`quboHamiltonianNoSharing` over all binary $(\bm{v}, \bm{x}) \in \{0, 1\}^{V \times P} \times
\{0, 1\}^{K \times P}$. -/
theorem exists_bqm_minimizer_noSharing {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (α β k lam_oh lam_bc : ℝ) :
    ∃ (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ),
      IsBinaryAssignment v ∧ (∀ a p, IsBinary (x a p)) ∧
      ∀ (v' : V → Fin P → ℝ) (x' : Fin K → Fin P → ℝ),
        IsBinaryAssignment v' → (∀ a p, IsBinary (x' a p)) →
        quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x ≤
          quboHamiltonianNoSharing G w α β k lam_oh lam_bc v' x' := by
  classical
  have hfin_v : {v : V → Fin P → ℝ | IsBinaryAssignment v}.Finite :=
    finite_isBinaryAssignment
  have hfin_x : {x : Fin K → Fin P → ℝ | ∀ a p, IsBinary (x a p)}.Finite := by
    simpa only [isBinaryAssignment_iff] using finite_isBinaryAssignment (V := Fin K) (P := P)
  have hfin :
      ({v : V → Fin P → ℝ | IsBinaryAssignment v} ×ˢ
        {x : Fin K → Fin P → ℝ | ∀ a p, IsBinary (x a p)}).Finite :=
    hfin_v.prod hfin_x
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨(0, 0), isBinaryAssignment_zero, fun _ _ ↦ isBinary_zero⟩
  obtain ⟨⟨v, x⟩, hmem, hmin⟩ := Finset.exists_min_image hfin.toFinset
    (fun vx ↦ quboHamiltonianNoSharing G w α β k lam_oh lam_bc vx.1 vx.2) hne
  obtain ⟨hv, hx⟩ := hfin.mem_toFinset.mp hmem
  exact ⟨v, x, hv, hx, fun v' x' hv' hx' ↦ hmin (v', x') (hfin.mem_toFinset.mpr ⟨hv', hx'⟩)⟩

/-- Exact CQM–BQM optimality equivalence under explicit hyperparameter separation bounds
(Section 5.1 and Eq. (19)): given a CQM-optimal assignment `v_opt`, nonnegative objective weights
`α, β ≥ 0`, `balanceLowerBound w k < 0`, a sufficiently large one-hot multiplier `lam_oh`, a
positive balancing multiplier `lam_bc > 0` below the CQM optimality gap, and precision `K` whose
infeasible penalty exceeds the CQM optimum plus `lam_bc * (P / 4)`:
1. A global BQM minimizer `(v*, x*)` of `quboHamiltonianNoSharing` exists.
2. Every global BQM minimizer `(v, x)` satisfies `IsOneHot v`, `IsBalanced w k v`, and achieves
   the exact CQM-optimal objective value
   `partitionObjective G α β v = partitionObjective G α β v_opt`.
-/
theorem bqm_minimizer_cqm_optimal_of_bounds {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (α β k lam_oh lam_bc : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : balanceLowerBound w k < 0)
    {v_opt : V → Fin P → ℝ} (hv_opt : IsBinaryAssignment v_opt)
    (hoh_opt : IsOneHot v_opt) (hbal_opt : IsBalanced w k v_opt)
    (hmin_opt : ∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → IsBalanced w k v →
      partitionObjective G α β v_opt ≤ partitionObjective G α β v)
    (hoh_bound : partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) +
      β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) < lam_oh)
    (hbc_pos : 0 < lam_bc)
    (hfeas_gap : ∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → IsBalanced w k v →
      partitionObjective G α β v_opt < partitionObjective G α β v →
      lam_bc * ((P : ℝ) / 4) < partitionObjective G α β v - partitionObjective G α β v_opt)
    (hinfeas_gap : ∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → ¬ IsBalanced w k v →
      ∀ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) →
      partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) <
        partitionObjective G α β v + lam_bc * balancePenalty w k v x) :
    (∃ (vStar : V → Fin P → ℝ) (xStar : Fin K → Fin P → ℝ),
      IsBinaryAssignment vStar ∧ (∀ a p, IsBinary (xStar a p)) ∧
      ∀ (v' : V → Fin P → ℝ) (x' : Fin K → Fin P → ℝ),
        IsBinaryAssignment v' → (∀ a p, IsBinary (x' a p)) →
        quboHamiltonianNoSharing G w α β k lam_oh lam_bc vStar xStar ≤
          quboHamiltonianNoSharing G w α β k lam_oh lam_bc v' x') ∧
    (∀ (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ),
      IsBinaryAssignment v → (∀ a p, IsBinary (x a p)) →
      (∀ (v' : V → Fin P → ℝ) (x' : Fin K → Fin P → ℝ),
        IsBinaryAssignment v' → (∀ a p, IsBinary (x' a p)) →
        quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x ≤
          quboHamiltonianNoSharing G w α β k lam_oh lam_bc v' x') →
      IsOneHot v ∧ IsBalanced w k v ∧
        partitionObjective G α β v = partitionObjective G α β v_opt) := by
  refine ⟨exists_bqm_minimizer_noSharing G w α β k lam_oh lam_bc, fun v x hv hx hmin ↦ ?_⟩
  obtain ⟨x_opt, hx_opt, hopt_le⟩ := exists_quboHamiltonianNoSharing_le_of_isBalanced
    G w (le_of_lt hbc_pos) hc hv_opt hoh_opt hbal_opt (lam_oh := lam_oh)
  have hupper : quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x ≤
      partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) :=
    le_trans (hmin v_opt x_opt hv_opt hx_opt) hopt_le
  have hobj_opt_nonneg : 0 ≤ partitionObjective G α β v_opt :=
    partitionObjective_nonneg G hα hβ hv_opt hoh_opt
  have hlam_oh_nonneg : 0 ≤ lam_oh := by
    have h1 : 0 ≤ lam_bc * ((P : ℝ) / 4) := mul_nonneg (le_of_lt hbc_pos) (by positivity)
    have h2 : 0 ≤ β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) := mul_nonneg hβ (by positivity)
    linarith
  have hoh : IsOneHot v := by
    by_contra hnot_oh
    have hlb := lam_oh_sub_card_le_quboHamiltonianNoSharing_of_not_isOneHot
      (k := k) G w hα hβ hlam_oh_nonneg (le_of_lt hbc_pos) hv hnot_oh x
    linarith
  have hbal : IsBalanced w k v := by
    by_contra hnot_bal
    have hgap := hinfeas_gap v hv hoh hnot_bal x hx
    rw [quboHamiltonianNoSharing_of_isOneHot G w α β k lam_oh lam_bc hoh x] at hupper
    linarith
  have hobj_eq : partitionObjective G α β v = partitionObjective G α β v_opt := by
    have hle : partitionObjective G α β v_opt ≤ partitionObjective G α β v :=
      hmin_opt v hv hoh hbal
    by_contra hne
    have hlt : partitionObjective G α β v_opt < partitionObjective G α β v :=
      lt_of_le_of_ne hle (Ne.symm hne)
    have hgap := hfeas_gap v hv hoh hbal hlt
    rw [quboHamiltonianNoSharing_of_isOneHot G w α β k lam_oh lam_bc hoh x] at hupper
    have hbc_nonneg : 0 ≤ lam_bc * balancePenalty w k v x :=
      mul_nonneg (le_of_lt hbc_pos) (balancePenalty_nonneg w k v x)
    linarith
  exact ⟨hoh, hbal, hobj_eq⟩

private lemma nat_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

/-- Unconditional constructive existence of QUBO hyperparameters `(K, lam_oh, lam_bc)` yielding
exact CQM–BQM optimality equivalence (Section 5.1): assuming only finite `G`, `α ≥ 0`, `β ≥ 0`,
`balanceLowerBound w k < 0`, and nonemptiness of the CQM feasible set, there exist `K : ℕ` and
strictly positive `lam_oh, lam_bc > 0` such that a global BQM minimizer `(v*, x*)` exists and
every global BQM minimizer `(v, x)` is CQM-feasible (`IsBinaryAssignment v ∧ IsOneHot v ∧
IsBalanced w k v`) and attains the exact CQM minimum. -/
theorem exists_qubo_params_cqm_eq_bqm {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (α β k : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : balanceLowerBound w k < 0)
    (hne : ∃ v₀ : V → Fin P → ℝ, IsBinaryAssignment v₀ ∧ IsOneHot v₀ ∧ IsBalanced w k v₀) :
    ∃ (K : ℕ) (lam_oh lam_bc : ℝ), 0 < lam_oh ∧ 0 < lam_bc ∧
      (∃ (vStar : V → Fin P → ℝ) (xStar : Fin K → Fin P → ℝ),
        IsBinaryAssignment vStar ∧ (∀ a p, IsBinary (xStar a p)) ∧
        ∀ (v' : V → Fin P → ℝ) (x' : Fin K → Fin P → ℝ),
          IsBinaryAssignment v' → (∀ a p, IsBinary (x' a p)) →
          quboHamiltonianNoSharing G w α β k lam_oh lam_bc vStar xStar ≤
            quboHamiltonianNoSharing G w α β k lam_oh lam_bc v' x') ∧
      (∀ (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ),
        IsBinaryAssignment v → (∀ a p, IsBinary (x a p)) →
        (∀ (v' : V → Fin P → ℝ) (x' : Fin K → Fin P → ℝ),
          IsBinaryAssignment v' → (∀ a p, IsBinary (x' a p)) →
          quboHamiltonianNoSharing G w α β k lam_oh lam_bc v x ≤
            quboHamiltonianNoSharing G w α β k lam_oh lam_bc v' x') →
        IsBinaryAssignment v ∧ IsOneHot v ∧ IsBalanced w k v ∧
          ∀ v' : V → Fin P → ℝ, IsBinaryAssignment v' → IsOneHot v' → IsBalanced w k v' →
            partitionObjective G α β v ≤ partitionObjective G α β v') := by
  classical
  obtain ⟨v_opt, hv_opt, hoh_opt, hbal_opt, hmin_opt⟩ :=
    exists_cqm_optimal_noSharing G w α β k hne
  have hobj_opt_nonneg : 0 ≤ partitionObjective G α β v_opt :=
    partitionObjective_nonneg G hα hβ hv_opt hoh_opt
  have ⟨lam_bc, hbc_pos, hfeas_gap⟩ : ∃ lam_bc : ℝ, 0 < lam_bc ∧
      (∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → IsBalanced w k v →
        partitionObjective G α β v_opt < partitionObjective G α β v →
        lam_bc * ((P : ℝ) / 4) <
          partitionObjective G α β v - partitionObjective G α β v_opt) := by
    let S_above : Set (V → Fin P → ℝ) :=
      {v | IsBinaryAssignment v ∧ IsOneHot v ∧ IsBalanced w k v ∧
        partitionObjective G α β v_opt < partitionObjective G α β v}
    have hfin_above : S_above.Finite := finite_isBinaryAssignment.subset fun _ hv ↦ hv.1
    by_cases h_ab : hfin_above.toFinset.Nonempty
    · obtain ⟨v_gap, hv_gap_mem, hv_gap_min⟩ := Finset.exists_min_image hfin_above.toFinset
        (fun v ↦ partitionObjective G α β v - partitionObjective G α β v_opt) h_ab
      have hv_gap_S : v_gap ∈ S_above := hfin_above.mem_toFinset.mp hv_gap_mem
      have hδ_pos : 0 < partitionObjective G α β v_gap - partitionObjective G α β v_opt :=
        sub_pos.mpr hv_gap_S.2.2.2
      have hden_pos : (0 : ℝ) < (P : ℝ) / 4 + 1 := by positivity
      refine ⟨(partitionObjective G α β v_gap - partitionObjective G α β v_opt) /
        ((P : ℝ) / 4 + 1), div_pos hδ_pos hden_pos, fun v hv hoh hbal hlt ↦ ?_⟩
      have hv_min := hv_gap_min v (hfin_above.mem_toFinset.mpr ⟨hv, hoh, hbal, hlt⟩)
      have hlam_pos : 0 < (partitionObjective G α β v_gap - partitionObjective G α β v_opt) /
          ((P : ℝ) / 4 + 1) := div_pos hδ_pos hden_pos
      have hlt_step :
          ((partitionObjective G α β v_gap - partitionObjective G α β v_opt) /
            ((P : ℝ) / 4 + 1)) * ((P : ℝ) / 4) <
            ((partitionObjective G α β v_gap - partitionObjective G α β v_opt) /
              ((P : ℝ) / 4 + 1)) * ((P : ℝ) / 4 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hlam_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hlt_step
      exact lt_of_lt_of_le hlt_step hv_min
    · refine ⟨1, one_pos, fun v hv hoh hbal hlt ↦ False.elim (h_ab ?_)⟩
      exact ⟨v, hfin_above.mem_toFinset.mpr ⟨hv, hoh, hbal, hlt⟩⟩
  have ⟨K, hinfeas_gap⟩ : ∃ K : ℕ,
      ∀ v : V → Fin P → ℝ, IsBinaryAssignment v → IsOneHot v → ¬ IsBalanced w k v →
        ∀ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) →
        partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) <
          partitionObjective G α β v + lam_bc * balancePenalty w k v x := by
    let S_exc : Set ((V → Fin P → ℝ) × Fin P) :=
      {vp | IsBinaryAssignment vp.1 ∧ 0 < clusterExcess w k vp.1 vp.2}
    have hfin_exc : S_exc.Finite :=
      (finite_isBinaryAssignment.prod Set.finite_univ).subset fun _ hvp ↦ ⟨hvp.1, trivial⟩
    by_cases h_ex : hfin_exc.toFinset.Nonempty
    · obtain ⟨vp_min, hvp_mem, hvp_min⟩ := Finset.exists_min_image hfin_exc.toFinset
        (fun vp ↦ clusterExcess w k vp.1 vp.2) h_ex
      have hvp_S : vp_min ∈ S_exc := hfin_exc.mem_toFinset.mp hvp_mem
      have hε_pos : 0 < clusterExcess w k vp_min.1 vp_min.2 := hvp_S.2
      have hneg_c_pos : 0 < -balanceLowerBound w k := neg_pos.mpr hc
      set ε_min := clusterExcess w k vp_min.1 vp_min.2
      set B : ℝ :=
        ((partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4)) * (-balanceLowerBound w k)) /
          (lam_bc * ε_min) + 1 / 2
      obtain ⟨K, hKB⟩ := exists_nat_gt B
      have h2K : B < (2 : ℝ) ^ K := lt_trans hKB (nat_lt_two_pow K)
      have hscale_gt :
          (partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4)) / (lam_bc * ε_min) <
            ineqScale 0 (balanceLowerBound w k) K := by
        rw [ineqScale_def, zero_sub]
        have hsub :
            ((partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4)) *
              (-balanceLowerBound w k)) / (lam_bc * ε_min) < (2 : ℝ) ^ K - 1 / 2 := by
          dsimp [B] at h2K
          linarith
        have hdiv := div_lt_div_of_pos_right hsub hneg_c_pos
        have hcancel :
            (((partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4)) *
                (-balanceLowerBound w k)) / (lam_bc * ε_min)) / (-balanceLowerBound w k) =
              (partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4)) / (lam_bc * ε_min) := by
          rw [div_div, mul_comm (lam_bc * ε_min) (-balanceLowerBound w k), ← div_div,
            mul_div_cancel_right₀ _ (ne_of_gt hneg_c_pos)]
        rwa [hcancel] at hdiv
      have hmul_gt :
          partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) <
            lam_bc * (ineqScale 0 (balanceLowerBound w k) K * ε_min) := by
        have hle_mul := (div_lt_iff₀ (mul_pos hbc_pos hε_pos)).mp hscale_gt
        linarith
      refine ⟨K, fun v hv hoh hnot_bal x hx ↦ ?_⟩
      rw [isBalanced_iff] at hnot_bal
      push Not at hnot_bal
      obtain ⟨p₀, hp₀⟩ := hnot_bal
      have hε_le : ε_min ≤ clusterExcess w k v p₀ :=
        hvp_min (v, p₀) (hfin_exc.mem_toFinset.mpr ⟨hv, hp₀⟩)
      have hα_pos : 0 < ineqScale 0 (balanceLowerBound w k) K := ineqScale_pos hc K
      have hpen := le_balancePenalty_of_not_isBalanced w k hc hv hp₀ hx
      have hlin_le : ineqScale 0 (balanceLowerBound w k) K * ε_min ≤ balancePenalty w k v x := by
        have hmul1 : ineqScale 0 (balanceLowerBound w k) K * ε_min ≤
            ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀ :=
          mul_le_mul_of_nonneg_left hε_le (le_of_lt hα_pos)
        have hsq : 0 ≤ (ineqScale 0 (balanceLowerBound w k) K * clusterExcess w k v p₀) ^ 2 :=
          sq_nonneg _
        linarith
      have hobj_nonneg : 0 ≤ partitionObjective G α β v :=
        partitionObjective_nonneg G hα hβ hv hoh
      have hlam_pen : lam_bc * (ineqScale 0 (balanceLowerBound w k) K * ε_min) ≤
          lam_bc * balancePenalty w k v x :=
        mul_le_mul_of_nonneg_left hlin_le (le_of_lt hbc_pos)
      linarith
    · refine ⟨1, fun v hv _ hnot_bal _ _ ↦ False.elim ?_⟩
      rw [isBalanced_iff] at hnot_bal
      push Not at hnot_bal
      obtain ⟨p₀, hp₀⟩ := hnot_bal
      exact h_ex ⟨(v, p₀), hfin_exc.mem_toFinset.mpr ⟨hv, hp₀⟩⟩
  set lam_oh : ℝ :=
    partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) +
      β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) + 1
  have hoh_bound :
      partitionObjective G α β v_opt + lam_bc * ((P : ℝ) / 4) +
        β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) < lam_oh := by
    dsimp [lam_oh]
    linarith
  have hoh_pos : 0 < lam_oh := by
    have h1 : 0 ≤ lam_bc * ((P : ℝ) / 4) := mul_nonneg (le_of_lt hbc_pos) (by positivity)
    have h2 : 0 ≤ β * ((P : ℝ) * (G.edgeFinset.card : ℝ)) := mul_nonneg hβ (by positivity)
    linarith
  obtain ⟨hex, hmin⟩ := bqm_minimizer_cqm_optimal_of_bounds G w α β k lam_oh lam_bc
    hα hβ hc hv_opt hoh_opt hbal_opt hmin_opt hoh_bound hbc_pos hfeas_gap hinfeas_gap
  refine ⟨K, lam_oh, lam_bc, hoh_pos, hbc_pos, hex, fun v x hv hx hmin_vx ↦ ?_⟩
  obtain ⟨hoh_v, hbal_v, heq_v⟩ := hmin v x hv hx hmin_vx
  refine ⟨hv, hoh_v, hbal_v, fun v' hv' hoh' hbal' ↦ ?_⟩
  rw [heq_v]
  exact hmin_opt v' hv' hoh' hbal'

end Papers.arxiv_2212_01625

end
