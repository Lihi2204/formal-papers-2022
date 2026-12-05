module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Dominic Liao-McPherson, Andrea Zanelli, and John Lygeros, "Inexact GMRES Policy
Iteration for Large-Scale Markov Decision Processes", arXiv:2211.04299 (v1),
https://arxiv.org/abs/2211.04299v1. Original paper copyright (c) 2022 Matilde Gargiani, Dominic
Liao-McPherson, Andrea Zanelli, and John Lygeros, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2211_04299.DynamicProgramming

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Inexact Policy Iteration, Iterative Solver Instantiation, and Eigenvalue Clustering

General Inexact Policy Iteration (IPI) framework, generic iterative linear-solver stopping-rule
instantiation (including adaptive-horizon Value Iteration / Optimistic Policy Iteration
equivalence), and complex-plane eigenvalue clustering of $P^\pi$ and $I - \gamma P^\pi$
(`arXiv:2211.04299v1`, Section 2.2 and Section 3–3.1):

- **Inexact Policy Iteration (`IsInexactPIStep`, `IsInexactPISeq`)**: formalizes the outer step and
  sequence predicates via the $\ell_\infty$ linear-system stopping condition
  $\|g^{\pi_k} - (I - \gamma P^{\pi_k}) V_{k+1}\|_\infty \le
    \alpha_k \|g^{\pi_k} - (I - \gamma P^{\pi_k}) V_k\|_\infty$,
  proves exact equivalence with the semismooth Newton stopping rule
  $\|r(V_k) + J^{\pi_k}(V_{k+1} - V_k)\|_\infty \le \alpha_k \|r(V_k)\|_\infty$, and identifies the
  $\alpha_k = 0$ specialization with exact Policy Iteration.
- **Generic Iterative Solver Instantiation (`innerStopIndex`, `inexactPISeqOfSolver`)**: formalizes
  Algorithm 1 for an arbitrary iterative linear solver, and proves that
  deploying Value Iteration as inner solver (`viInexactPIStep`) recovers Optimistic Policy Iteration
  (`opiStep`) with an adaptive stopping-rule horizon.
- **Eigenvalue Clustering (`spectrum_complex_policyJacobianMatrix_subset_closedBall`)**: proves
  Lemma 1 showing that for every policy $\pi$, all complex eigenvalues of $P^\pi$ lie in
  $\overline{B}(0, 1) \subseteq \mathbb{C}$ and all complex eigenvalues of $I - \gamma P^\pi$ lie
  in $\overline{B}(1, \gamma) \subseteq \mathbb{C}$, attains the boundary eigenvalue $1 - \gamma$ on
  any nonempty state space, and exhibits a `Fin 2` MDP whose Newtonian matrix $I - \gamma P^\pi$ is
  non-symmetric.

## Main declarations

- `Papers.arxiv_2211_04299.IsInexactPIStep`, `Papers.arxiv_2211_04299.IsInexactPISeq`,
  `Papers.arxiv_2211_04299.isInexactPIStep_iff_bellmanResidual`,
  `Papers.arxiv_2211_04299.isInexactPIStep_zero_iff_eq_policyCost`.
- `Papers.arxiv_2211_04299.innerStopIndex`, `Papers.arxiv_2211_04299.inexactPIStepOfSolver`,
  `Papers.arxiv_2211_04299.inexactPISeqOfSolver`, `Papers.arxiv_2211_04299.viStopIndex`,
  `Papers.arxiv_2211_04299.viInexactPIStep`,
  `Papers.arxiv_2211_04299.viInexactPIStep_greedyPolicy_eq_opiStep`,
  `Papers.arxiv_2211_04299.viInexactPISeq`.
- `Papers.arxiv_2211_04299.hasEigenvalue_policyMatrix_mem_closedBall`,
  `Papers.arxiv_2211_04299.spectrum_complex_policyMatrix_subset_closedBall`,
  `Papers.arxiv_2211_04299.hasEigenvalue_policyJacobianMatrix_mem_closedBall`,
  `Papers.arxiv_2211_04299.spectrum_complex_policyJacobianMatrix_subset_closedBall`,
  `Papers.arxiv_2211_04299.iUnion_spectrum_complex_policyJacobianMatrix_subset_closedBall`,
  `Papers.arxiv_2211_04299.one_sub_mem_spectrum_and_norm_sub_one_eq`,
  `Papers.arxiv_2211_04299.exists_policyJacobianMatrix_not_isSymm_fin2`.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{eq: stopping_rule}`, and Lemma 1 in `\label{sec:iGMRES-PI}`,
lines 196–205, 281–339):
- `\label{eq: stopping_rule}` and `\label{eq:IPI_newtonian_ls}` (lines 196–205, 283–296):
  `IsInexactPIStep`, `isInexactPIStep_iff_mulVec`, `isInexactPIStep_iff_bellmanResidual`,
  `isInexactPIStep_zero_iff_eq_policyCost`, `IsInexactPISeq`.
- `\label{alg:inexact_pi}` and VI inner-solver OPI connection (lines 297–318):
  `innerStopIndex`, `inexactPIStepOfSolver`, `inexactPISeqOfSolver`,
  `isInexactPISeq_inexactPISeqOfSolver`, `viStopIndex`, `viInexactPIStep`,
  `viInexactPIStep_greedyPolicy_eq_opiStep`, `viInexactPISeq`, `isInexactPISeq_viInexactPISeq`.
- Lemma 1 and non-symmetry of $I - \gamma P^\pi$ (`\label{sec:iGMRES-PI}`, lines 332–339):
  `hasEigenvalue_policyMatrix_mem_closedBall`, `spectrum_complex_policyMatrix_subset_closedBall`,
  `hasEigenvalue_policyJacobianMatrix_mem_closedBall`,
  `spectrum_complex_policyJacobianMatrix_subset_closedBall`,
  `iUnion_spectrum_complex_policyJacobianMatrix_subset_closedBall`,
  `one_sub_mem_spectrum_and_norm_sub_one_eq`, `exists_policyJacobianMatrix_not_isSymm_fin2`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open scoped BigOperators Matrix

/-! ### 1. Inexact Policy Iteration Step and Sequence Predicates -/

section InexactPIPredicates
variable {S A : Type*} [Fintype S]

/-- Single outer step of Inexact Policy Iteration from $V_k$ to $V_{k+1}$ with greedy policy
$\pi_k$ and forcing parameter $\alpha \in \mathbb{R}$: $\pi_k$ is greedy at $V_k$ and $V_{k+1}$
satisfies the $\ell_\infty$ linear-system stopping rule
$\|g^{\pi_k} - J^{\pi_k} V_{k+1}\|_\infty \le \alpha \|g^{\pi_k} - J^{\pi_k} V_k\|_\infty$. -/
def IsInexactPIStep (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ α : ℝ)
    (V_k : S → ℝ) (π_k : S → A) (V_next : S → ℝ) : Prop :=
  IsGreedyPolicy P g adm γ V_k π_k ∧
    ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_next‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖

/-- Definitional unfolding of `IsInexactPIStep`. -/
lemma isInexactPIStep_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ α : ℝ)
    (V_k : S → ℝ) (π_k : S → A) (V_next : S → ℝ) :
    IsInexactPIStep P g adm γ α V_k π_k V_next =
      (IsGreedyPolicy P g adm γ V_k π_k ∧
        ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_next‖ ≤
          α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖) := (rfl)

@[simp, grind =]
lemma isInexactPIStep_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ α : ℝ}
    {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ} :
    IsInexactPIStep P g adm γ α V_k π_k V_next ↔
      IsGreedyPolicy P g adm γ V_k π_k ∧
        ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_next‖ ≤
          α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖ := Iff.rfl

lemma IsInexactPIStep.isGreedyPolicy {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (h : IsInexactPIStep P g adm γ α V_k π_k V_next) :
    IsGreedyPolicy P g adm γ V_k π_k := h.1

lemma IsInexactPIStep.mem_policySet {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (h : IsInexactPIStep P g adm γ α V_k π_k V_next) :
    π_k ∈ policySet adm := h.1.mem_policySet

lemma IsInexactPIStep.norm_residual_le {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (h : IsInexactPIStep P g adm γ α V_k π_k V_next) :
    ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_next‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖ := h.2

/-- Monotonicity of `IsInexactPIStep` in the forcing parameter $\alpha \le \alpha'$. -/
theorem IsInexactPIStep.mono {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α α' : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (h : IsInexactPIStep P g adm γ α V_k π_k V_next) (hα : α ≤ α') :
    IsInexactPIStep P g adm γ α' V_k π_k V_next :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))⟩

/-- Matrix-vector characterization of `IsInexactPIStep` in terms of `policyJacobianMatrix`. -/
theorem isInexactPIStep_iff_mulVec [DecidableEq S] {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ} :
    IsInexactPIStep P g adm γ α V_k π_k V_next ↔
      IsGreedyPolicy P g adm γ V_k π_k ∧
        ‖policyCostVec g π_k - policyJacobianMatrix P γ π_k *ᵥ V_next‖ ≤
          α * ‖policyCostVec g π_k - policyJacobianMatrix P γ π_k *ᵥ V_k‖ := by
  simp only [isInexactPIStep_iff, policyJacobianCLM_apply_eq_mulVec]

/-- Exact equivalence between the simplified policy-evaluation stopping rule and the inexact
semismooth Newton stopping rule $\|r(V_k) + J^{\pi_k}(V_{k+1} - V_k)\|_\infty \le
\alpha \|r(V_k)\|_\infty$. -/
theorem isInexactPIStep_iff_bellmanResidual {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ} :
    IsInexactPIStep P g adm γ α V_k π_k V_next ↔
      IsGreedyPolicy P g adm γ V_k π_k ∧
        ‖bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)‖ ≤
          α * ‖bellmanResidual P g adm γ V_k‖ := by
  refine ⟨fun ⟨hπ, hle⟩ ↦ ⟨hπ, ?_⟩, fun ⟨hπ, hle⟩ ↦ ⟨hπ, ?_⟩⟩
  · rw [bellmanResidual_add_policyJacobianCLM_sub hπ V_next, norm_sub_rev,
      bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ,
      ← norm_policyCostVec_sub_policyJacobianCLM_eq]
    exact hle
  · rw [bellmanResidual_add_policyJacobianCLM_sub hπ V_next, norm_sub_rev,
      bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ,
      ← norm_policyCostVec_sub_policyJacobianCLM_eq] at hle
    exact hle

/-- Semismooth Newton residual inequality extracted directly from `IsInexactPIStep`. -/
theorem IsInexactPIStep.norm_bellmanResidual_add_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ} {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ}
    (h : IsInexactPIStep P g adm γ α V_k π_k V_next) :
    ‖bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V_next - V_k)‖ ≤
      α * ‖bellmanResidual P g adm γ V_k‖ :=
  (isInexactPIStep_iff_bellmanResidual.mp h).2

/-- Operator form of the policy evaluation equation $J^\pi V^\pi = g^\pi$ when $\|\gamma\| < 1$. -/
theorem policyJacobianCLM_policyCost (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    policyJacobianCLM P γ π (policyCost P g γ π) = policyCostVec g π := by
  classical
  rw [policyJacobianCLM_apply_eq_mulVec, policyJacobianMatrix_mulVec_policyCost P g hγ π]

/-- Operator characterization of $V^\pi$ as the unique solution to $J^\pi V = g^\pi$ when
$\|\gamma\| < 1$. -/
theorem policyJacobianCLM_eq_iff_policyCost (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ : ‖γ‖ < 1) (π : S → A) {V : S → ℝ} :
    policyJacobianCLM P γ π V = policyCostVec g π ↔ V = policyCost P g γ π := by
  classical
  rw [policyJacobianCLM_apply_eq_mulVec, policyJacobianMatrix_mulVec_eq_iff_policyCost P g hγ π]

/-- Exact policy evaluation $V_{k+1} = V^{\pi_k}$ satisfies `IsInexactPIStep` with $\alpha = 0$. -/
theorem isInexactPIStep_zero_policyCost {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ : ‖γ‖ < 1) {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    IsInexactPIStep P g adm γ 0 V_k π_k (policyCost P g γ π_k) := by
  refine ⟨hπ, ?_⟩
  rw [policyJacobianCLM_policyCost P g hγ π_k, sub_self, norm_zero, zero_mul]

/-- Exact policy evaluation $V_{k+1} = V^{\pi_k}$ satisfies `IsInexactPIStep` for every
$\alpha \ge 0$. -/
theorem isInexactPIStep_policyCost {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 ≤ α) {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    IsInexactPIStep P g adm γ α V_k π_k (policyCost P g γ π_k) :=
  (isInexactPIStep_zero_policyCost hγ hπ).mono hα

/-- With zero forcing parameter $\alpha = 0$, `IsInexactPIStep` is equivalent to exact policy
evaluation $V_{k+1} = V^{\pi_k}$ together with greediness of $\pi_k$. -/
theorem isInexactPIStep_zero_iff_eq_policyCost {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {V_k : S → ℝ} {π_k : S → A} {V_next : S → ℝ} :
    IsInexactPIStep P g adm γ 0 V_k π_k V_next ↔
      IsGreedyPolicy P g adm γ V_k π_k ∧ V_next = policyCost P g γ π_k := by
  refine ⟨fun ⟨hπ, hle⟩ ↦ ⟨hπ, ?_⟩, fun ⟨hπ, heq⟩ ↦ heq ▸ isInexactPIStep_zero_policyCost hγ hπ⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, eq_comm,
    policyJacobianCLM_eq_iff_policyCost P g hγ π_k] at hle
  exact hle

/-- Predicate characterizing an Inexact Policy Iteration trajectory
$(V_k, \pi_k)_{k \in \mathbb{N}}$ with forcing sequence $(\alpha_k)_{k \in \mathbb{N}}$. -/
def IsInexactPISeq (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (α : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A) : Prop :=
  ∀ k, IsInexactPIStep P g adm γ (α k) (V k) (π k) (V (k + 1))

/-- Definitional unfolding of `IsInexactPISeq`. -/
lemma isInexactPISeq_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (α : ℕ → ℝ) (V : ℕ → S → ℝ) (π : ℕ → S → A) :
    IsInexactPISeq P g adm γ α V π =
      ∀ k, IsInexactPIStep P g adm γ (α k) (V k) (π k) (V (k + 1)) := (rfl)

@[simp, grind =]
lemma isInexactPISeq_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ}
    {α : ℕ → ℝ} {V : ℕ → S → ℝ} {π : ℕ → S → A} :
    IsInexactPISeq P g adm γ α V π ↔
      ∀ k, IsInexactPIStep P g adm γ (α k) (V k) (π k) (V (k + 1)) := Iff.rfl

/-- Pointwise monotonicity of `IsInexactPISeq` in the forcing sequence. -/
theorem IsInexactPISeq.mono {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ}
    {α α' : ℕ → ℝ} {V : ℕ → S → ℝ} {π : ℕ → S → A}
    (h : IsInexactPISeq P g adm γ α V π) (hα : ∀ k, α k ≤ α' k) :
    IsInexactPISeq P g adm γ α' V π := fun k ↦ (h k).mono (hα k)

/-- Every exact policy iteration sequence `IsExactPISeq` induces an `IsInexactPISeq` with zero
forcing sequence $\alpha_k = 0$ on $V_k = V^{\pi_k}$. -/
theorem IsExactPISeq.isInexactPISeq_zero {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ : ‖γ‖ < 1) {π : ℕ → S → A} (hπ : IsExactPISeq P g adm γ π) :
    IsInexactPISeq P g adm γ (fun _ ↦ 0) (fun k ↦ policyCost P g γ (π k)) (fun k ↦ π (k + 1)) :=
  fun k ↦ isInexactPIStep_zero_policyCost hγ ((isExactPISeq_iff.mp hπ).2 k)

end InexactPIPredicates

/-! ### 2. Generic Iterative Linear Solver Instantiation and VI = Adaptive OPI -/

section GenericSolverFramework
variable {S A : Type*} [Fintype S]

/-- First inner iteration index $i \in \mathbb{N}$ at which an iterative linear solver `solver`
satisfies the $\ell_\infty$ policy-evaluation stopping rule for $\pi_k$ starting at $V_k$. -/
def innerStopIndex (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ)
    (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (π_k : S → A) (V_k : S → ℝ) : ℕ :=
  sInf {i : ℕ | ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k i)‖ ≤
    α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖}

/-- Definitional unfolding of `innerStopIndex`. -/
lemma innerStopIndex_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ)
    (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (π_k : S → A) (V_k : S → ℝ) :
    innerStopIndex P g γ α solver π_k V_k =
      sInf {i : ℕ | ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k i)‖ ≤
        α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖} := (rfl)

/-- If the stopping threshold is eventually met by `solver`, `innerStopIndex` satisfies it. -/
theorem innerStopIndex_spec {P : S → A → PMF S} {g : S → A → ℝ} {γ α : ℝ}
    {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)} {π_k : S → A} {V_k : S → ℝ}
    (hex : ∃ i : ℕ, ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k i)‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖) :
    ‖policyCostVec g π_k -
        policyJacobianCLM P γ π_k (solver π_k V_k (innerStopIndex P g γ α solver π_k V_k))‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖ := by
  obtain ⟨i, hi⟩ := hex
  exact Nat.sInf_mem (s := {j : ℕ |
    ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k j)‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖}) ⟨i, hi⟩

/-- Upper bound on `innerStopIndex` from any witness index `i` satisfying the stopping rule. -/
theorem innerStopIndex_le {P : S → A → PMF S} {g : S → A → ℝ} {γ α : ℝ}
    {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)} {π_k : S → A} {V_k : S → ℝ} {i : ℕ}
    (hi : ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k i)‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖) :
    innerStopIndex P g γ α solver π_k V_k ≤ i :=
  csInf_le (OrderBot.bddBelow _) hi

/-- Minimality of `innerStopIndex`: every strictly prior iterate violates the stopping rule. -/
theorem lt_of_lt_innerStopIndex {P : S → A → PMF S} {g : S → A → ℝ} {γ α : ℝ}
    {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)} {π_k : S → A} {V_k : S → ℝ} {j : ℕ}
    (hj : j < innerStopIndex P g γ α solver π_k V_k) :
    α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖ <
      ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k j)‖ := by
  by_contra hle
  push Not at hle
  exact hj.not_ge (innerStopIndex_le hle)

/-- When `solver` starts at $V_k$ (`solver π_k V_k 0 = V_k`) and $r(V_k) = 0$ for greedy $\pi_k$,
the inner loop terminates in zero iterations (`innerStopIndex = 0`). -/
theorem innerStopIndex_eq_zero_of_bellmanResidual_eq_zero {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ}
    {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)} {π_k : S → A} {V_k : S → ℝ}
    (h0 : solver π_k V_k 0 = V_k) (hπ : IsGreedyPolicy P g adm γ V_k π_k)
    (hr : bellmanResidual P g adm γ V_k = 0) :
    innerStopIndex P g γ α solver π_k V_k = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply innerStopIndex_le
  rw [h0, norm_policyCostVec_sub_policyJacobianCLM_eq,
    ← bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ, hr, norm_zero, mul_zero]

/-- Outer Inexact Policy Iteration update produced by halting `solver` at `innerStopIndex`. -/
def inexactPIStepOfSolver (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ)
    (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (π_k : S → A) (V_k : S → ℝ) : S → ℝ :=
  solver π_k V_k (innerStopIndex P g γ α solver π_k V_k)

/-- Definitional unfolding of `inexactPIStepOfSolver`. -/
lemma inexactPIStepOfSolver_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ)
    (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (π_k : S → A) (V_k : S → ℝ) :
    inexactPIStepOfSolver P g γ α solver π_k V_k =
      solver π_k V_k (innerStopIndex P g γ α solver π_k V_k) := (rfl)

/-- Whenever `solver` eventually meets the stopping threshold and $\pi_k$ is greedy at $V_k$,
`inexactPIStepOfSolver` satisfies `IsInexactPIStep`. -/
theorem isInexactPIStep_inexactPIStepOfSolver {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ} {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)}
    {π_k : S → A} {V_k : S → ℝ} (hπ : IsGreedyPolicy P g adm γ V_k π_k)
    (hex : ∃ i : ℕ, ‖policyCostVec g π_k - policyJacobianCLM P γ π_k (solver π_k V_k i)‖ ≤
      α * ‖policyCostVec g π_k - policyJacobianCLM P γ π_k V_k‖) :
    IsInexactPIStep P g adm γ α V_k π_k (inexactPIStepOfSolver P g γ α solver π_k V_k) :=
  ⟨hπ, innerStopIndex_spec hex⟩

/-- Trajectory $(V_k)_{k \in \mathbb{N}}$ generated by Inexact Policy Iteration with greedy policy
selector `sel`, inner linear solver `solver`, forcing sequence `α`, and initial vector `V₀`. -/
def inexactPISeqOfSolver (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ))
    (V₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => V₀
  | k + 1 =>
      let V_k := inexactPISeqOfSolver P g γ α sel solver V₀ k
      inexactPIStepOfSolver P g γ (α k) solver (sel V_k) V_k

@[simp, grind =]
lemma inexactPISeqOfSolver_zero (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (V₀ : S → ℝ) :
    inexactPISeqOfSolver P g γ α sel solver V₀ 0 = V₀ := (rfl)

@[simp, grind =]
lemma inexactPISeqOfSolver_succ (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (V₀ : S → ℝ) (k : ℕ) :
    inexactPISeqOfSolver P g γ α sel solver V₀ (k + 1) =
      inexactPIStepOfSolver P g γ (α k) solver
        (sel (inexactPISeqOfSolver P g γ α sel solver V₀ k))
        (inexactPISeqOfSolver P g γ α sel solver V₀ k) := (rfl)

/-- Recursive specification of `inexactPISeqOfSolver`. -/
lemma inexactPISeqOfSolver_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)) (V₀ : S → ℝ) :
    inexactPISeqOfSolver P g γ α sel solver V₀ 0 = V₀ ∧
      ∀ k, inexactPISeqOfSolver P g γ α sel solver V₀ (k + 1) =
        inexactPIStepOfSolver P g γ (α k) solver
          (sel (inexactPISeqOfSolver P g γ α sel solver V₀ k))
          (inexactPISeqOfSolver P g γ α sel solver V₀ k) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- If `sel` extracts a greedy policy at every vector and `solver` meets each forcing threshold
`α k`, then `inexactPISeqOfSolver` generates a valid `IsInexactPISeq` trajectory. -/
theorem isInexactPISeq_inexactPISeqOfSolver {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {α : ℕ → ℝ} {sel : (S → ℝ) → (S → A)}
    {solver : (S → A) → (S → ℝ) → ℕ → (S → ℝ)} (V₀ : S → ℝ)
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V))
    (hex : ∀ k (V : S → ℝ), ∃ i : ℕ,
      ‖policyCostVec g (sel V) - policyJacobianCLM P γ (sel V) (solver (sel V) V i)‖ ≤
        α k * ‖policyCostVec g (sel V) - policyJacobianCLM P γ (sel V) V‖) :
    let V := inexactPISeqOfSolver P g γ α sel solver V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) :=
  fun k ↦ isInexactPIStep_inexactPIStepOfSolver (hsel _) (hex k _)

/-! #### Value Iteration as Inner Linear Solver (Adaptive-Horizon OPI) -/

/-- Algebraic identity $T^\pi W - W = g^\pi - J^\pi W$ relating the policy Bellman increment to
the policy linear-system residual. -/
theorem policyBellmanOp_sub_self_eq_sub_policyJacobianCLM (P : S → A → PMF S) (g : S → A → ℝ)
    (γ : ℝ) (π : S → A) (W : S → ℝ) :
    policyBellmanOp P g γ π W - W = policyCostVec g π - policyJacobianCLM P γ π W := by
  rw [policyBellmanOp_eq_add_smul_mulVec, policyJacobianCLM_apply]
  abel

/-- Geometric contraction of the policy linear-system residual along inner Value Iteration steps:
$\|g^\pi - J^\pi ((T^\pi)^i V)\|_\infty \le \|\gamma\|^i \|g^\pi - J^\pi V\|_\infty$. -/
theorem norm_policyCostVec_sub_policyJacobianCLM_iterate_le (P : S → A → PMF S) (g : S → A → ℝ)
    (γ : ℝ) (π : S → A) (V : S → ℝ) (i : ℕ) :
    ‖policyCostVec g π - policyJacobianCLM P γ π ((policyBellmanOp P g γ π)^[i] V)‖ ≤
      ‖γ‖ ^ i * ‖policyCostVec g π - policyJacobianCLM P γ π V‖ := by
  simp_rw [← policyBellmanOp_sub_self_eq_sub_policyJacobianCLM]
  induction i with
  | zero => simp
  | succ i ih =>
    let W := (policyBellmanOp P g γ π)^[i] V
    have hstep :
        ‖policyBellmanOp P g γ π (policyBellmanOp P g γ π W) - policyBellmanOp P g γ π W‖ ≤
          ‖γ‖ * ‖policyBellmanOp P g γ π W - W‖ :=
      norm_policyBellmanOp_sub_le_norm P g γ π (policyBellmanOp P g γ π W) W
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg γ))

/-- Finite-step termination of Value Iteration as inner policy-evaluation solver for every
$\|\gamma\| < 1$ and $\alpha > 0$. -/
theorem exists_iterate_policyBellmanOp_norm_residual_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 < α) (π : S → A) (V : S → ℝ) :
    ∃ i : ℕ, ‖policyCostVec g π - policyJacobianCLM P γ π ((policyBellmanOp P g γ π)^[i] V)‖ ≤
      α * ‖policyCostVec g π - policyJacobianCLM P γ π V‖ := by
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg γ) hγ).eventually
    (gt_mem_nhds hα)).exists
  exact ⟨i, (norm_policyCostVec_sub_policyJacobianCLM_iterate_le P g γ π V i).trans
    (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))⟩

/-- Adaptive inner stopping horizon for Value Iteration as inner linear solver. -/
def viStopIndex (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A) (V_k : S → ℝ) : ℕ :=
  innerStopIndex P g γ α (fun π V i ↦ (policyBellmanOp P g γ π)^[i] V) π_k V_k

/-- Definitional unfolding of `viStopIndex`. -/
lemma viStopIndex_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) :
    viStopIndex P g γ α π_k V_k =
      innerStopIndex P g γ α (fun π V i ↦ (policyBellmanOp P g γ π)^[i] V) π_k V_k := (rfl)

/-- Single outer step of Inexact Policy Iteration using Value Iteration as inner solver. -/
def viInexactPIStep (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) : S → ℝ :=
  inexactPIStepOfSolver P g γ α (fun π V i ↦ (policyBellmanOp P g γ π)^[i] V) π_k V_k

/-- Definitional unfolding of `viInexactPIStep`. -/
lemma viInexactPIStep_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) :
    viInexactPIStep P g γ α π_k V_k =
      (policyBellmanOp P g γ π_k)^[viStopIndex P g γ α π_k V_k] V_k := (rfl)

/-- Deploying Value Iteration as inner solver with `greedyPolicy` coincides identically with
Optimistic Policy Iteration (`opiStep`) whose inner horizon $W$ is determined by `viStopIndex`. -/
theorem viInexactPIStep_greedyPolicy_eq_opiStep (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) (hadm : ∀ s, (adm s).Nonempty) (γ α : ℝ) (V_k : S → ℝ) :
    viInexactPIStep P g γ α (greedyPolicy P g adm hadm γ V_k) V_k =
      opiStep P g adm hadm γ (viStopIndex P g γ α (greedyPolicy P g adm hadm γ V_k) V_k) V_k := by
  rw [viInexactPIStep_def, opiStep_def]

/-- Every `viInexactPIStep` with $\|\gamma\| < 1$ and $\alpha > 0$ satisfies `IsInexactPIStep`. -/
theorem isInexactPIStep_viInexactPIStep {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 < α) {π_k : S → A} {V_k : S → ℝ}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    IsInexactPIStep P g adm γ α V_k π_k (viInexactPIStep P g γ α π_k V_k) :=
  isInexactPIStep_inexactPIStepOfSolver hπ
    (exists_iterate_policyBellmanOp_norm_residual_le P g hγ hα π_k V_k)

/-- Trajectory generated by Inexact Policy Iteration with Value Iteration as inner solver. -/
def viInexactPISeq (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) : ℕ → S → ℝ :=
  inexactPISeqOfSolver P g γ α sel (fun π V i ↦ (policyBellmanOp P g γ π)^[i] V) V₀

/-- Definitional unfolding of `viInexactPISeq`. -/
lemma viInexactPISeq_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) :
    viInexactPISeq P g γ α sel V₀ =
      inexactPISeqOfSolver P g γ α sel (fun π V i ↦ (policyBellmanOp P g γ π)^[i] V) V₀ := (rfl)

/-- When $\|\gamma\| < 1$, $\alpha_k > 0$, and `sel` selects greedy policies, `viInexactPISeq`
satisfies `IsInexactPISeq`. -/
theorem isInexactPISeq_viInexactPISeq {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ : ‖γ‖ < 1) {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) (V₀ : S → ℝ) :
    let V := viInexactPISeq P g γ α sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) :=
  isInexactPISeq_inexactPISeqOfSolver V₀ hsel fun k V ↦
    exists_iterate_policyBellmanOp_norm_residual_le P g hγ (hα k) (sel V) V

end GenericSolverFramework

/-! ### 3. Complex Eigenvalue Clustering of $I - \gamma P^\pi$ and Non-Symmetry -/

section EigenvalueClustering
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Every complex eigenvalue of the row-stochastic transition matrix $P^\pi$ lies in the closed
unit disk $\overline{B}(0, 1) \subseteq \mathbb{C}$. -/
theorem hasEigenvalue_policyMatrix_mem_closedBall (P : S → A → PMF S) (π : S → A) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((policyMatrix P π).map Complex.ofReal)) μ) :
    μ ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨s, hs⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have hdiag : ‖((policyMatrix P π).map Complex.ofReal) s s‖ = policyMatrix P π s s := by
    rw [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (policyMatrix_nonneg P π s s)]
  have hoff : ∑ s' ∈ Finset.univ.erase s, ‖((policyMatrix P π).map Complex.ofReal) s s'‖ =
      ∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s' :=
    Finset.sum_congr rfl fun s' _ ↦ by
      rw [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (policyMatrix_nonneg P π s s')]
  calc
    ‖μ‖ = ‖(μ - ((policyMatrix P π).map Complex.ofReal) s s) +
            ((policyMatrix P π).map Complex.ofReal) s s‖ := by rw [sub_add_cancel]
    _ ≤ ‖μ - ((policyMatrix P π).map Complex.ofReal) s s‖ +
          ‖((policyMatrix P π).map Complex.ofReal) s s‖ := norm_add_le _ _
    _ ≤ (∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s') + policyMatrix P π s s :=
          add_le_add (hoff ▸ hs) hdiag.le
    _ = ∑ s' : S, policyMatrix P π s s' := Finset.sum_erase_add _ _ (Finset.mem_univ s)
    _ = 1 := sum_policyMatrix_eq_one P π s

/-- The complex spectrum of $P^\pi$ is contained in $\overline{B}(0, 1) \subseteq \mathbb{C}$. -/
theorem spectrum_complex_policyMatrix_subset_closedBall (P : S → A → PMF S) (π : S → A) :
    spectrum ℂ ((policyMatrix P π).map Complex.ofReal) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact hasEigenvalue_policyMatrix_mem_closedBall P π hμ

/-- General complex eigenvalue disk bound for $I - \gamma P^\pi$: for arbitrary $\gamma \in
\mathbb{R}$, every complex eigenvalue lies in $\overline{B}(1, \|\gamma\|) \subseteq \mathbb{C}$. -/
theorem hasEigenvalue_policyJacobianMatrix_mem_closedBall_norm (P : S → A → PMF S) (γ : ℝ)
    (π : S → A) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((policyJacobianMatrix P γ π).map Complex.ofReal)) μ) :
    μ ∈ Metric.closedBall (1 : ℂ) ‖γ‖ := by
  obtain ⟨s, hs⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hs ⊢
  have hdiag_eq : ((policyJacobianMatrix P γ π).map Complex.ofReal) s s =
      1 - (γ : ℂ) * (policyMatrix P π s s : ℂ) := by
    simp [policyJacobianMatrix_apply, policyMatrix_apply]
  have hoff : ∑ s' ∈ Finset.univ.erase s,
      ‖((policyJacobianMatrix P γ π).map Complex.ofReal) s s'‖ =
        ‖γ‖ * ∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
    simp only [Matrix.map_apply, policyJacobianMatrix_apply, hne, ↓reduceIte, zero_sub,
      ← policyMatrix_apply, Complex.ofReal_neg, Complex.ofReal_mul, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (policyMatrix_nonneg P π s s')]
  have hsplit : μ - 1 =
      (μ - ((policyJacobianMatrix P γ π).map Complex.ofReal) s s) -
        (γ : ℂ) * (policyMatrix P π s s : ℂ) := by
    rw [hdiag_eq]
    ring
  calc
    ‖μ - 1‖ ≤ ‖μ - ((policyJacobianMatrix P γ π).map Complex.ofReal) s s‖ +
        ‖(γ : ℂ) * (policyMatrix P π s s : ℂ)‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    _ ≤ ‖γ‖ * (∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s') +
        ‖γ‖ * policyMatrix P π s s := by
      refine add_le_add (hoff ▸ hs) ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (policyMatrix_nonneg P π s s)]
    _ = ‖γ‖ * ((∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s') + policyMatrix P π s s) := by
      ring
    _ = ‖γ‖ * ∑ s' : S, policyMatrix P π s s' := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    _ = ‖γ‖ := by rw [sum_policyMatrix_eq_one, mul_one]

/-- Complex eigenvalue clustering for $I - \gamma P^\pi$: for $\gamma \ge 0$ and any policy $\pi$,
every complex eigenvalue of $I - \gamma P^\pi$ lies in $\overline{B}(1, \gamma) \subseteq
\mathbb{C}$. -/
theorem hasEigenvalue_policyJacobianMatrix_mem_closedBall (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (π : S → A) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((policyJacobianMatrix P γ π).map Complex.ofReal)) μ) :
    μ ∈ Metric.closedBall (1 : ℂ) γ := by
  simpa only [Real.norm_of_nonneg hγ₀] using
    hasEigenvalue_policyJacobianMatrix_mem_closedBall_norm P γ π hμ

/-- Spectral form of complex eigenvalue clustering: for $\gamma \ge 0$ and any policy $\pi$,
$\mathrm{spectrum}_{\mathbb{C}}(I - \gamma P^\pi) \subseteq \overline{B}(1, \gamma)$. -/
theorem spectrum_complex_policyJacobianMatrix_subset_closedBall (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (π : S → A) :
    spectrum ℂ ((policyJacobianMatrix P γ π).map Complex.ofReal) ⊆
      Metric.closedBall (1 : ℂ) γ := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact hasEigenvalue_policyJacobianMatrix_mem_closedBall P hγ₀ π hμ

/-- Uniform complex eigenvalue clustering over all admissible policies $\pi \in \Pi$. -/
theorem iUnion_spectrum_complex_policyJacobianMatrix_subset_closedBall (P : S → A → PMF S)
    (adm : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    (⋃ π ∈ policySet adm, spectrum ℂ ((policyJacobianMatrix P γ π).map Complex.ofReal)) ⊆
      Metric.closedBall (1 : ℂ) γ :=
  Set.iUnion₂_subset fun π _ ↦ spectrum_complex_policyJacobianMatrix_subset_closedBall P hγ₀ π

/-- On any nonempty state space, $1 - \gamma$ is an eigenvalue in the complex spectrum of
$I - \gamma P^\pi$ (associated with the all-ones eigenvector). -/
theorem one_sub_mem_spectrum_complex_policyJacobianMatrix [Nonempty S] (P : S → A → PMF S)
    (γ : ℝ) (π : S → A) :
    (1 - (γ : ℂ)) ∈ spectrum ℂ ((policyJacobianMatrix P γ π).map Complex.ofReal) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun _ : S ↦ (1 : ℂ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext s
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ s' : S, (policyJacobianMatrix P γ π s s' : ℂ) =
        ((∑ s' : S, policyJacobianMatrix P γ π s s' : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum]
    have hrow : ∑ s' : S, policyJacobianMatrix P γ π s s' = 1 - γ := by
      simp_rw [policyJacobianMatrix_apply, ← policyMatrix_apply, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_policyMatrix_eq_one, mul_one]
      simp
    simp [hrow]
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    intro h0
    exact one_ne_zero (congr_fun h0 s₀)

/-- Sharpness of the disk radius $\gamma$ for $I - \gamma P^\pi$: when `S` is nonempty and
$\gamma \ge 0$, $1 - \gamma$ belongs to the complex spectrum of $I - \gamma P^\pi$ and lies on the
boundary sphere at distance exactly $\gamma$ from $1$. -/
theorem one_sub_mem_spectrum_and_norm_sub_one_eq [Nonempty S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (π : S → A) :
    (1 - (γ : ℂ)) ∈ spectrum ℂ ((policyJacobianMatrix P γ π).map Complex.ofReal) ∧
      ‖(1 - (γ : ℂ)) - 1‖ = γ := by
  refine ⟨one_sub_mem_spectrum_complex_policyJacobianMatrix P γ π, ?_⟩
  rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hγ₀]

/-- Concrete `Fin 2` witness confirming that $I - \gamma P^\pi$ need not be symmetric even on a
two-state Markov decision process with $\gamma \in (0, 1)$. -/
theorem exists_policyJacobianMatrix_not_isSymm_fin2 :
    ∃ (P : Fin 2 → Unit → PMF (Fin 2)) (γ : ℝ) (π : Fin 2 → Unit),
      0 < γ ∧ γ < 1 ∧ ¬ (policyJacobianMatrix P γ π).IsSymm := by
  refine ⟨fun _ _ ↦ PMF.pure 0, 1 / 2, fun _ ↦ (), by norm_num, by norm_num, ?_⟩
  intro hsymm
  have h10 := congr_fun (congr_fun hsymm 0) 1
  simp [Matrix.transpose_apply, policyJacobianMatrix_apply] at h10

end EigenvalueClustering

end Papers.arxiv_2211_04299

end
end
