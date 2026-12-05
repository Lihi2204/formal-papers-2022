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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2211_04299.BellmanOps

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dynamic Programming Algorithms and Exact Semismooth Newton Equivalence

Value iteration, linear-system policy evaluation via the policy Jacobian $J^\pi = I - \gamma P^\pi$,
exact policy iteration (including global $\gamma$-contraction and finite-iteration termination),
optimistic policy iteration, and the exact equivalence between policy iteration and the semismooth
Newton linear system on the Bellman residual (`arXiv:2211.04299v1`, Section 2.1).

## Main declarations

- `Papers.arxiv_2211_04299.norm_iterate_policyBellmanOp_sub_policyCost_le`,
  `Papers.arxiv_2211_04299.tendsto_iterate_policyBellmanOp`,
  `Papers.arxiv_2211_04299.norm_iterate_bellmanOp_sub_optCost_le`,
  `Papers.arxiv_2211_04299.tendsto_iterate_bellmanOp`: value iteration convergence bounds.
- `Papers.arxiv_2211_04299.policyJacobianMatrix`,
  `Papers.arxiv_2211_04299.policyJacobianCLM`,
  `Papers.arxiv_2211_04299.isUnit_policyJacobianMatrix`,
  `Papers.arxiv_2211_04299.policyCost_eq_inv_policyJacobianMatrix_mulVec`: linear-system policy
  evaluation $(I - \gamma P^\pi) V = g^\pi$.
- `Papers.arxiv_2211_04299.IsExactPISeq`, `Papers.arxiv_2211_04299.exactPISeq`,
  `Papers.arxiv_2211_04299.opiStep`: exact and optimistic policy iteration.
- `Papers.arxiv_2211_04299.bellmanResidual`, `Papers.arxiv_2211_04299.policyResidual`,
  `Papers.arxiv_2211_04299.newtonianLinearSystem_iff_policyCost`,
  `Papers.arxiv_2211_04299.newtonPI_step_eq_policyCost`: Bellman residual root characterization
  and exact semismooth Newton equivalence.

## Source correspondence

Corresponds to `ifacconf.tex` (Section 2.1, lines 122–184):
- `\label{eq: VI_policyevaluation}`, exact PI, and OPI
  (lines 122–159, 184): `norm_iterate_policyBellmanOp_sub_policyCost_le`,
  `tendsto_iterate_policyBellmanOp`, `norm_iterate_bellmanOp_sub_optCost_le`,
  `tendsto_iterate_bellmanOp`, `policyJacobianMatrix`, `isUnit_policyJacobianMatrix`,
  `policyCost_eq_inv_policyJacobianMatrix_mulVec`, `policyJacobianCLM`, `IsExactPISeq`,
  `exactPISeq`, `IsExactPISeq.policyCost_antitone`,
  `IsExactPISeq.norm_policyCost_sub_optCost_le`, `IsExactPISeq.tendsto_policyCost`,
  `IsExactPISeq.policyCost_eq_optCost_of_ncard_le`, `opiStep`, `opiStep_one_eq_bellmanOp`,
  `tendsto_opiStep_atTop`.
- `\label{eq:Bellman_res}`, `\label{eq:Newtonian_linearsystem}`
  (lines 160–183): `bellmanResidual`, `bellmanResidual_eq_zero_iff`, `bellmanResidual_optCost`,
  `policyResidual`, `norm_policyCostVec_sub_policyJacobianCLM_eq`,
  `norm_policyCostVec_sub_policyJacobianMatrix_mulVec_eq`,
  `bellmanResidual_eq_policyResidual_of_isGreedyPolicy`,
  `bellmanResidual_add_policyJacobianCLM_sub`, `newtonianLinearSystem_iff_policyCost`,
  `newtonPI_step_eq_policyCost`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open scoped Matrix

/-! ### 1. Value Iteration -/

section ValueIteration
variable {S A : Type*} [Fintype S]

private lemma norm_iterate_sub_le_of_isFixedPt {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hli : ∀ V W, ‖T V - T W‖ ≤ γ * ‖V - W‖) {Vstar : S → ℝ} (hfix : T Vstar = Vstar)
    (V₀ : S → ℝ) (k : ℕ) : ‖T^[k] V₀ - Vstar‖ ≤ γ ^ k * ‖V₀ - Vstar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [Function.iterate_succ_apply', ← hfix]
    rw [pow_succ', mul_assoc]
    exact (hli (T^[k] V₀) Vstar).trans (mul_le_mul_of_nonneg_left ih hγ₀)

/-- Global $\gamma$-contraction error bound for policy evaluation value iteration:
$\|(T^\pi)^k V_0 - V^\pi\|_\infty \le \gamma^k \|V_0 - V^\pi\|_\infty$. -/
theorem norm_iterate_policyBellmanOp_sub_policyCost_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (V₀ : S → ℝ) (k : ℕ) :
    ‖(policyBellmanOp P g γ π)^[k] V₀ - policyCost P g γ π‖ ≤
      γ ^ k * ‖V₀ - policyCost P g γ π‖ :=
  norm_iterate_sub_le_of_isFixedPt hγ₀ (norm_policyBellmanOp_sub_le P g hγ₀ π)
    (policyBellmanOp_policyCost P g (by rwa [Real.norm_of_nonneg hγ₀]) π) V₀ k

/-- Global convergence of policy evaluation value iteration: $(T^\pi)^k V_0 \to V^\pi$ as
$k \to \infty$ for every initial vector $V_0 \in \mathbb{R}^S$. -/
theorem tendsto_iterate_policyBellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) (V₀ : S → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (policyBellmanOp P g γ π)^[k] V₀)
      Filter.atTop (nhds (policyCost P g γ π)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_iterate_policyBellmanOp_sub_policyCost_le P g hγ₀ hγ₁ π V₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const
    ‖V₀ - policyCost P g γ π‖

/-- Global $\gamma$-contraction error bound for optimal-cost value iteration:
$\|T^k V_0 - V^*\|_\infty \le \gamma^k \|V_0 - V^*\|_\infty$. -/
theorem norm_iterate_bellmanOp_sub_optCost_le (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (V₀ : S → ℝ) (k : ℕ) :
    ‖(bellmanOp P g adm γ)^[k] V₀ - optCost P g adm γ‖ ≤ γ ^ k * ‖V₀ - optCost P g adm γ‖ :=
  norm_iterate_sub_le_of_isFixedPt hγ₀ (norm_bellmanOp_sub_le P g hadm hγ₀)
    (bellmanOp_optCost P g hadm hγ₀ hγ₁) V₀ k

/-- Global convergence of optimal-cost value iteration: $T^k V_0 \to V^*$ as $k \to \infty$ for
every initial vector $V_0 \in \mathbb{R}^S$. -/
theorem tendsto_iterate_bellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V₀ : S → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (bellmanOp P g adm γ)^[k] V₀)
      Filter.atTop (nhds (optCost P g adm γ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_iterate_bellmanOp_sub_optCost_le P g hadm hγ₀ hγ₁ V₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const
    ‖V₀ - optCost P g adm γ‖

end ValueIteration

/-! ### 2. Policy Jacobian and Linear-System Policy Evaluation -/

section PolicyJacobianMatrixBasic
variable {S A : Type*} [DecidableEq S]

/-- Policy evaluation and Clarke Jacobian matrix
$J^\pi = I - \gamma P^\pi \in \mathbb{R}^{S \times S}$. -/
def policyJacobianMatrix (P : S → A → PMF S) (γ : ℝ) (π : S → A) : Matrix S S ℝ :=
  1 - γ • policyMatrix P π

/-- Definitional unfolding of `policyJacobianMatrix`. -/
lemma policyJacobianMatrix_def (P : S → A → PMF S) (γ : ℝ) (π : S → A) :
    policyJacobianMatrix P γ π = 1 - γ • policyMatrix P π := (rfl)

lemma policyJacobianMatrix_apply (P : S → A → PMF S) (γ : ℝ) (π : S → A) (s s' : S) :
    policyJacobianMatrix P γ π s s' = (if s = s' then 1 else 0) - γ * (P s (π s) s').toReal := by
  simp [policyJacobianMatrix_def, Matrix.one_apply]

end PolicyJacobianMatrixBasic

section PolicyJacobianOperators
variable {S A : Type*} [Fintype S]

/-- Continuous linear operator $J^\pi = \mathrm{id} - \gamma P^\pi :
(S \to \mathbb{R}) \toL[\mathbb{R}] (S \to \mathbb{R})$. -/
def policyJacobianCLM (P : S → A → PMF S) (γ : ℝ) (π : S → A) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.id ℝ (S → ℝ) -
    γ • (Matrix.mulVecLin (policyMatrix P π)).toContinuousLinearMap

/-- Definitional unfolding of `policyJacobianCLM`. -/
lemma policyJacobianCLM_def (P : S → A → PMF S) (γ : ℝ) (π : S → A) :
    policyJacobianCLM P γ π =
      ContinuousLinearMap.id ℝ (S → ℝ) -
        γ • (Matrix.mulVecLin (policyMatrix P π)).toContinuousLinearMap := (rfl)

@[simp, grind =]
lemma policyJacobianCLM_apply (P : S → A → PMF S) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    policyJacobianCLM P γ π V = V - γ • (policyMatrix P π *ᵥ V) := (rfl)

/-- Applying `policyJacobianCLM` coincides with left multiplication by `policyJacobianMatrix`. -/
theorem policyJacobianCLM_apply_eq_mulVec [DecidableEq S] (P : S → A → PMF S) (γ : ℝ) (π : S → A)
    (V : S → ℝ) :
    policyJacobianCLM P γ π V = policyJacobianMatrix P γ π *ᵥ V := by
  rw [policyJacobianMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    policyJacobianCLM_apply]

section DecidablePolicyJacobian
variable [DecidableEq S]

/-- Standard-basis matrix representation of `policyJacobianCLM` is `policyJacobianMatrix`. -/
@[simp, grind =]
theorem toMatrix'_policyJacobianCLM (P : S → A → PMF S) (γ : ℝ) (π : S → A) :
    LinearMap.toMatrix' (policyJacobianCLM P γ π : (S → ℝ) →ₗ[ℝ] (S → ℝ)) =
      policyJacobianMatrix P γ π := by
  ext s s'
  rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    policyJacobianCLM_apply_eq_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Nonsingularity of $I - \gamma P^\pi$ when $\|\gamma\| < 1$. -/
theorem isUnit_policyJacobianMatrix (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) :
    IsUnit (policyJacobianMatrix P γ π) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro V W hVW
  have hsub : (policyJacobianMatrix P γ π) *ᵥ (V - W) = 0 := by
    rw [Matrix.mulVec_sub, hVW, sub_self]
  rw [← policyJacobianCLM_apply_eq_mulVec, policyJacobianCLM_apply, sub_eq_zero] at hsub
  have hnorm : ‖V - W‖ ≤ ‖γ‖ * ‖V - W‖ := by
    calc
      ‖V - W‖ = ‖γ • (policyMatrix P π *ᵥ (V - W))‖ := by rw [← hsub]
      _ = ‖γ‖ * ‖policyMatrix P π *ᵥ (V - W)‖ := norm_smul γ _
      _ ≤ ‖γ‖ * ‖V - W‖ :=
        mul_le_mul_of_nonneg_left (norm_policyMatrix_mulVec_le P π (V - W)) (norm_nonneg γ)
  have hzero : ‖V - W‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖V - W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [mul_lt_of_lt_one_left hpos hγ]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- When $\|\gamma\| < 1$, the determinant of `policyJacobianMatrix P γ π` is a unit in `ℝ`. -/
theorem isUnit_det_policyJacobianMatrix (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) :
    IsUnit (policyJacobianMatrix P γ π).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_policyJacobianMatrix P hγ π)

/-- Linear-system policy evaluation equation $(I - \gamma P^\pi) V^\pi = g^\pi$ when
$\|\gamma\| < 1$. -/
theorem policyJacobianMatrix_mulVec_policyCost (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ : ‖γ‖ < 1) (π : S → A) :
    policyJacobianMatrix P γ π *ᵥ policyCost P g γ π = policyCostVec g π := by
  have hfix := policyBellmanOp_policyCost P g hγ π
  rw [policyBellmanOp_eq_add_smul_mulVec] at hfix
  rw [← policyJacobianCLM_apply_eq_mulVec, policyJacobianCLM_apply]
  conv_lhs => enter [1]; rw [← hfix]
  exact add_sub_cancel_right _ _

/-- Exact policy evaluation formula $V^\pi = (I - \gamma P^\pi)^{-1} g^\pi$ when
$\|\gamma\| < 1$. -/
theorem policyCost_eq_inv_policyJacobianMatrix_mulVec (P : S → A → PMF S) (g : S → A → ℝ)
    {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) :
    policyCost P g γ π = (policyJacobianMatrix P γ π)⁻¹ *ᵥ policyCostVec g π := by
  rw [← policyJacobianMatrix_mulVec_policyCost P g hγ π, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_policyJacobianMatrix P hγ π), Matrix.one_mulVec]

/-- Characterization of $V^\pi$ as the unique solution of $(I - \gamma P^\pi) V = g^\pi$ when
$\|\gamma\| < 1$. -/
theorem policyJacobianMatrix_mulVec_eq_iff_policyCost (P : S → A → PMF S) (g : S → A → ℝ)
    {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) {V : S → ℝ} :
    policyJacobianMatrix P γ π *ᵥ V = policyCostVec g π ↔ V = policyCost P g γ π := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, policyJacobianMatrix_mulVec_policyCost P g hγ π]⟩
  rw [policyCost_eq_inv_policyJacobianMatrix_mulVec P g hγ π, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_policyJacobianMatrix P hγ π), Matrix.one_mulVec]

end DecidablePolicyJacobian
end PolicyJacobianOperators

/-! ### 3. Exact Policy Iteration -/

section ExactPolicyIteration
variable {S A : Type*} [Fintype S]

/-- Predicate characterizing an exact policy iteration sequence $\{\pi_k\}_{k \in \mathbb{N}}$:
$\pi_0 \in \Pi$ and each $\pi_{k+1}$ is greedy with respect to $V^{\pi_k}$. -/
def IsExactPISeq (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (π : ℕ → S → A) : Prop :=
  π 0 ∈ policySet adm ∧ ∀ k, IsGreedyPolicy P g adm γ (policyCost P g γ (π k)) (π (k + 1))

/-- Definitional unfolding of `IsExactPISeq`. -/
lemma isExactPISeq_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (π : ℕ → S → A) :
    IsExactPISeq P g adm γ π =
      (π 0 ∈ policySet adm ∧
        ∀ k, IsGreedyPolicy P g adm γ (policyCost P g γ (π k)) (π (k + 1))) := (rfl)

@[simp, grind =]
lemma isExactPISeq_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ}
    {π : ℕ → S → A} :
    IsExactPISeq P g adm γ π ↔
      π 0 ∈ policySet adm ∧ ∀ k, IsGreedyPolicy P g adm γ (policyCost P g γ (π k)) (π (k + 1)) :=
  Iff.rfl

/-- Canonical exact policy iteration sequence starting at $\pi_0$, updating at iteration $k$ via
`greedyPolicy` applied to $V^{\pi_k}$. -/
def exactPISeq (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (π₀ : S → A) : ℕ → S → A
  | 0 => π₀
  | k + 1 => greedyPolicy P g adm hadm γ (policyCost P g γ (exactPISeq P g adm hadm γ π₀ k))

@[simp, grind =]
lemma exactPISeq_zero (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (π₀ : S → A) :
    exactPISeq P g adm hadm γ π₀ 0 = π₀ := (rfl)

@[simp, grind =]
lemma exactPISeq_succ (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (π₀ : S → A) (k : ℕ) :
    exactPISeq P g adm hadm γ π₀ (k + 1) =
      greedyPolicy P g adm hadm γ (policyCost P g γ (exactPISeq P g adm hadm γ π₀ k)) := (rfl)

/-- Recursive specification of `exactPISeq`. -/
lemma exactPISeq_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (π₀ : S → A) :
    exactPISeq P g adm hadm γ π₀ 0 = π₀ ∧
      ∀ k, exactPISeq P g adm hadm γ π₀ (k + 1) =
        greedyPolicy P g adm hadm γ (policyCost P g γ (exactPISeq P g adm hadm γ π₀ k)) :=
  ⟨exactPISeq_zero P g adm hadm γ π₀, exactPISeq_succ P g adm hadm γ π₀⟩

/-- When $\pi_0 \in \Pi$, `exactPISeq P g adm hadm γ π₀` satisfies `IsExactPISeq`. -/
theorem isExactPISeq_exactPISeq (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) {π₀ : S → A} (hπ₀ : π₀ ∈ policySet adm) :
    IsExactPISeq P g adm γ (exactPISeq P g adm hadm γ π₀) :=
  ⟨hπ₀, fun k ↦ isGreedyPolicy_greedyPolicy P g adm hadm γ
    (policyCost P g γ (exactPISeq P g adm hadm γ π₀ k))⟩

/-- Every policy in an `IsExactPISeq` sequence is admissible. -/
theorem IsExactPISeq.mem_policySet {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} {π : ℕ → S → A} (hπ : IsExactPISeq P g adm γ π) (k : ℕ) :
    π k ∈ policySet adm := by
  cases k with
  | zero => exact hπ.1
  | succ k => exact (hπ.2 k).mem_policySet

private lemma IsExactPISeq.policyCost_succ_le_bellmanOp {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ℕ → S → A}
    (hπ : IsExactPISeq P g adm γ π) (k : ℕ) :
    policyCost P g γ (π (k + 1)) ≤ bellmanOp P g adm γ (policyCost P g γ (π k)) ∧
      bellmanOp P g adm γ (policyCost P g γ (π k)) ≤ policyCost P g γ (π k) := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have hgreed := (isGreedyPolicy_iff_policyBellmanOp_eq.mp (hπ.2 k)).2
  have hstep : bellmanOp P g adm γ (policyCost P g γ (π k)) ≤ policyCost P g γ (π k) :=
    (bellmanOp_le_policyBellmanOp P g adm γ (hπ.mem_policySet k) _).trans_eq
      (policyBellmanOp_policyCost P g hγ (π k))
  refine ⟨policyCost_le_of_policyBellmanOp_le P g hγ₀ hγ₁ (π (k + 1)) ?_, hstep⟩
  rw [← hgreed]
  exact policyBellmanOp_mono P g hγ₀ (π (k + 1)) (hgreed.trans_le hstep)

/-- Exact policy iteration generates a nonincreasing sequence of cost vectors $V^{\pi_{k+1}} \le
V^{\pi_k}$. -/
theorem IsExactPISeq.policyCost_antitone {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ℕ → S → A} (hπ : IsExactPISeq P g adm γ π) :
    Antitone (fun k ↦ policyCost P g γ (π k)) :=
  antitone_nat_of_succ_le fun k ↦
    let ⟨h1, h2⟩ := hπ.policyCost_succ_le_bellmanOp hγ₀ hγ₁ k
    h1.trans h2

/-- Global $\gamma$-linear convergence rate of exact policy iteration:
$\|V^{\pi_k} - V^*\|_\infty \le \gamma^k \|V^{\pi_0} - V^*\|_\infty$. -/
theorem IsExactPISeq.norm_policyCost_sub_optCost_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ℕ → S → A}
    (hπ : IsExactPISeq P g adm γ π) (k : ℕ) :
    ‖policyCost P g γ (π k) - optCost P g adm γ‖ ≤
      γ ^ k * ‖policyCost P g γ (π 0) - optCost P g adm γ‖ := by
  have hadm : ∀ s, (adm s).Nonempty := fun s ↦ ⟨π 0 s, mem_policySet_iff.mp hπ.1 s⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have honestep : ‖policyCost P g γ (π (k + 1)) - optCost P g adm γ‖ ≤
        γ * ‖policyCost P g γ (π k) - optCost P g adm γ‖ := by
      have hbound : ‖bellmanOp P g adm γ (policyCost P g γ (π k)) - optCost P g adm γ‖ ≤
          γ * ‖policyCost P g γ (π k) - optCost P g adm γ‖ := by
        conv_lhs => rw [← bellmanOp_optCost P g hadm hγ₀ hγ₁]
        exact norm_bellmanOp_sub_le P g hadm hγ₀ _ _
      have hrhs_nn : 0 ≤ γ * ‖policyCost P g γ (π k) - optCost P g adm γ‖ :=
        mul_nonneg hγ₀ (norm_nonneg _)
      refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
      have hlo := optCost_le_policyCost P g adm γ (hπ.mem_policySet (k + 1)) s
      have hhi := (hπ.policyCost_succ_le_bellmanOp hγ₀ hγ₁ k).1 s
      have hs := (norm_le_pi_norm
        (bellmanOp P g adm γ (policyCost P g γ (π k)) - optCost P g adm γ) s).trans hbound
      rw [Pi.sub_apply, Real.norm_eq_abs] at hs ⊢
      exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hs).2]⟩
    rw [pow_succ', mul_assoc]
    exact honestep.trans (mul_le_mul_of_nonneg_left ih hγ₀)

/-- Global convergence $V^{\pi_k} \to V^*$ as $k \to \infty$ for any exact PI sequence. -/
theorem IsExactPISeq.tendsto_policyCost {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ℕ → S → A} (hπ : IsExactPISeq P g adm γ π) :
    Filter.Tendsto (fun k ↦ policyCost P g γ (π k)) Filter.atTop (nhds (optCost P g adm γ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (hπ.norm_policyCost_sub_optCost_le hγ₀ hγ₁) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const
    ‖policyCost P g γ (π 0) - optCost P g adm γ‖

/-- Finite-iteration termination of exact policy iteration: because `policySet adm` is finite and
$k \mapsto V^{\pi_k}$ is antitone, $V^{\pi_k} = V^*$ for every $k \ge |\Pi|$. -/
theorem IsExactPISeq.policyCost_eq_optCost_of_ncard_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ℕ → S → A}
    (hπ : IsExactPISeq P g adm γ π) {k : ℕ} (hk : (policySet adm).ncard ≤ k) :
    policyCost P g γ (π k) = optCost P g adm γ := by
  have hadm : ∀ s, (adm s).Nonempty := fun s ↦ ⟨π 0 s, mem_policySet_iff.mp hπ.1 s⟩
  let img := (fun d ↦ policyCost P g γ d) '' policySet adm
  have himg_fin : img.Finite := (finite_policySet adm).image _
  have hcard : img.ncard < (Set.univ : Set (Fin (k + 1))).ncard := by
    rw [Set.ncard_univ, Nat.card_fin]
    exact (Set.ncard_image_le (finite_policySet adm)).trans_lt (Nat.lt_succ_of_le hk)
  obtain ⟨i, -, j, -, hij, heq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard
    (f := fun m : Fin (k + 1) ↦ policyCost P g γ (π m.1))
    (fun m _ ↦ ⟨π m.1, hπ.mem_policySet m.1, rfl⟩) himg_fin
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  have hanti := hπ.policyCost_antitone hγ₀ hγ₁
  have hsucc : policyCost P g γ (π (i.1 + 1)) = policyCost P g γ (π i.1) :=
    le_antisymm (hanti (Nat.le_succ i.1))
      (heq ▸ hanti (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
  obtain ⟨h1, h2⟩ := hπ.policyCost_succ_le_bellmanOp hγ₀ hγ₁ i.1
  have hfix : bellmanOp P g adm γ (policyCost P g γ (π i.1)) = policyCost P g γ (π i.1) :=
    le_antisymm h2 (hsucc ▸ h1)
  have hi_opt : policyCost P g γ (π i.1) = optCost P g adm γ :=
    optCost_unique P g hadm hγ₀ hγ₁ hfix
  exact le_antisymm
    ((hanti (Nat.le_of_lt_succ i.2)).trans_eq hi_opt)
    (optCost_le_policyCost P g adm γ (hπ.mem_policySet k))

end ExactPolicyIteration

/-! ### 4. Optimistic Policy Iteration -/

section OptimisticPolicyIteration
variable {S A : Type*} [Fintype S]

/-- Single outer step of Optimistic Policy Iteration (OPI) with $W \in \mathbb{N}$ inner value
iteration steps, mapping $V \mapsto (T^{\mathrm{GreedyPolicy}(V)})^W V$. -/
def opiStep (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (W : ℕ) (V : S → ℝ) : S → ℝ :=
  (policyBellmanOp P g γ (greedyPolicy P g adm hadm γ V))^[W] V

/-- Definitional unfolding of `opiStep`. -/
lemma opiStep_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (W : ℕ) (V : S → ℝ) :
    opiStep P g adm hadm γ W V = (policyBellmanOp P g γ (greedyPolicy P g adm hadm γ V))^[W] V :=
  (rfl)

@[simp, grind =]
lemma opiStep_zero (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    opiStep P g adm hadm γ 0 V = V := (rfl)

/-- When $W = 1$, OPI reduces to one step of value iteration: $\mathrm{opiStep}(1, V) = T V$. -/
@[simp, grind =]
theorem opiStep_one_eq_bellmanOp (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    opiStep P g adm hadm γ 1 V = bellmanOp P g adm γ V :=
  policyBellmanOp_greedyPolicy_eq P g adm hadm γ V

/-- As the inner horizon $W \to \infty$, OPI converges to the exact policy evaluation step of PI:
$\mathrm{opiStep}(W, V) \to V^{\mathrm{GreedyPolicy}(V)}$. -/
theorem tendsto_opiStep_atTop (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V : S → ℝ) :
    Filter.Tendsto (fun W : ℕ ↦ opiStep P g adm hadm γ W V)
      Filter.atTop (nhds (policyCost P g γ (greedyPolicy P g adm hadm γ V))) :=
  tendsto_iterate_policyBellmanOp P g hγ₀ hγ₁ (greedyPolicy P g adm hadm γ V) V

end OptimisticPolicyIteration

/-! ### 5. Bellman Residual and Exact Semismooth Newton Equivalence -/

section BellmanResidualAndSSN
variable {S A : Type*} [Fintype S]

/-- Bellman residual function $r(V) = V - T V$. -/
def bellmanResidual (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) : S → ℝ :=
  V - bellmanOp P g adm γ V

/-- Definitional unfolding of `bellmanResidual`. -/
lemma bellmanResidual_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) :
    bellmanResidual P g adm γ V = V - bellmanOp P g adm γ V := (rfl)

@[simp, grind =]
lemma bellmanResidual_apply (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) (s : S) :
    bellmanResidual P g adm γ V s = V s - bellmanOp P g adm γ V s := (rfl)

/-- Solving the optimal Bellman equation corresponds to finding the unique root of the Bellman
residual: $r(V) = 0 \iff V = V^*$. -/
theorem bellmanResidual_eq_zero_iff (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : S → ℝ} :
    bellmanResidual P g adm γ V = 0 ↔ V = optCost P g adm γ := by
  rw [bellmanResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ optCost_unique P g hadm hγ₀ hγ₁ h.symm,
    fun h ↦ h ▸ (bellmanOp_optCost P g hadm hγ₀ hγ₁).symm⟩

/-- The optimal cost vector $V^*$ is a root of the Bellman residual: $r(V^*) = 0$. -/
theorem bellmanResidual_optCost (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanResidual P g adm γ (optCost P g adm γ) = 0 :=
  (bellmanResidual_eq_zero_iff P g hadm hγ₀ hγ₁).mpr rfl

/-- Policy Bellman residual selection function $r_\pi(V) = V - T^\pi V$. -/
def policyResidual (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    S → ℝ :=
  V - policyBellmanOp P g γ π V

/-- Definitional unfolding of `policyResidual`. -/
lemma policyResidual_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    policyResidual P g γ π V = V - policyBellmanOp P g γ π V := (rfl)

@[simp, grind =]
lemma policyResidual_apply (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ)
    (s : S) :
    policyResidual P g γ π V s = V s - policyBellmanOp P g γ π V s := (rfl)

/-- Affine form $r_\pi(V) = (I - \gamma P^\pi) V - g^\pi$ of `policyResidual`. -/
theorem policyResidual_eq_policyJacobianCLM_sub (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ)
    (π : S → A) (V : S → ℝ) :
    policyResidual P g γ π V = policyJacobianCLM P γ π V - policyCostVec g π := by
  rw [policyResidual_def, policyBellmanOp_eq_add_smul_mulVec, policyJacobianCLM_apply]
  abel

/-- Norm symmetry $\|g^\pi - J^\pi V\|_\infty = \|r_\pi(V)\|_\infty$. -/
theorem norm_policyCostVec_sub_policyJacobianCLM_eq (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ)
    (π : S → A) (V : S → ℝ) :
    ‖policyCostVec g π - policyJacobianCLM P γ π V‖ = ‖policyResidual P g γ π V‖ := by
  rw [policyResidual_eq_policyJacobianCLM_sub, norm_sub_rev]

/-- Matrix-vector affine form $r_\pi(V) = (I - \gamma P^\pi) V - g^\pi$ of `policyResidual`. -/
theorem policyResidual_eq_policyJacobianMatrix_mulVec_sub [DecidableEq S] (P : S → A → PMF S)
    (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    policyResidual P g γ π V = policyJacobianMatrix P γ π *ᵥ V - policyCostVec g π := by
  rw [policyResidual_eq_policyJacobianCLM_sub, policyJacobianCLM_apply_eq_mulVec]

/-- Matrix-vector norm symmetry $\|g^\pi - (I - \gamma P^\pi) V\|_\infty = \|r_\pi(V)\|_\infty$. -/
theorem norm_policyCostVec_sub_policyJacobianMatrix_mulVec_eq [DecidableEq S] (P : S → A → PMF S)
    (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    ‖policyCostVec g π - policyJacobianMatrix P γ π *ᵥ V‖ = ‖policyResidual P g γ π V‖ := by
  rw [policyResidual_eq_policyJacobianMatrix_mulVec_sub, norm_sub_rev]

/-- At any greedy policy $\pi$ for $V$, the Bellman residual coincides with the affine selection
residual $r(V) = r_\pi(V)$. -/
theorem bellmanResidual_eq_policyResidual_of_isGreedyPolicy {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V : S → ℝ} {π : S → A}
    (hπ : IsGreedyPolicy P g adm γ V π) :
    bellmanResidual P g adm γ V = policyResidual P g γ π V := by
  rw [bellmanResidual_def, policyResidual_def, (isGreedyPolicy_iff_policyBellmanOp_eq.mp hπ).2]

/-- Operator Newtonian linearization identity: for any policy $\pi_k$ greedy at $V_k$,
$r(V_k) + J^{\pi_k}(V - V_k) = J^{\pi_k} V - g^{\pi_k}$. -/
theorem bellmanResidual_add_policyJacobianCLM_sub {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) (V : S → ℝ) :
    bellmanResidual P g adm γ V_k + policyJacobianCLM P γ π_k (V - V_k) =
      policyJacobianCLM P γ π_k V - policyCostVec g π_k := by
  rw [bellmanResidual_eq_policyResidual_of_isGreedyPolicy hπ,
    policyResidual_eq_policyJacobianCLM_sub, map_sub]
  abel

section DecidableSSN
variable [DecidableEq S]

/-- Matrix-vector Newtonian linearization identity: for any policy $\pi_k$ greedy at $V_k$,
$r(V_k) + (I - \gamma P^{\pi_k})(V - V_k) = (I - \gamma P^{\pi_k}) V - g^{\pi_k}$. -/
theorem bellmanResidual_add_policyJacobianMatrix_mulVec_sub {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) (V : S → ℝ) :
    bellmanResidual P g adm γ V_k + policyJacobianMatrix P γ π_k *ᵥ (V - V_k) =
      policyJacobianMatrix P γ π_k *ᵥ V - policyCostVec g π_k := by
  rw [← policyJacobianCLM_apply_eq_mulVec, ← policyJacobianCLM_apply_eq_mulVec]
  exact bellmanResidual_add_policyJacobianCLM_sub hπ V

/-- Equivalence between the Newtonian linear system $r(V_k) + J_k(V - V_k) = 0$ and exact policy
evaluation $V = V^{\pi_k}$ when $\pi_k$ is greedy at $V_k$ and $\|\gamma\| < 1$. -/
theorem newtonianLinearSystem_iff_policyCost {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) {V : S → ℝ} :
    bellmanResidual P g adm γ V_k + policyJacobianMatrix P γ π_k *ᵥ (V - V_k) = 0 ↔
      V = policyCost P g γ π_k := by
  rw [bellmanResidual_add_policyJacobianMatrix_mulVec_sub hπ V, sub_eq_zero,
    policyJacobianMatrix_mulVec_eq_iff_policyCost P g hγ π_k]

/-- Exact semismooth Newton step identity: when $\pi_k$ is greedy at $V_k$ and $\|\gamma\| < 1$,
the Newton update $V_k - J_k^{-1} r(V_k)$ equals the exact policy evaluation vector $V^{\pi_k}$. -/
theorem newtonPI_step_eq_policyCost {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ : ‖γ‖ < 1) {V_k : S → ℝ} {π_k : S → A}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    V_k - (policyJacobianMatrix P γ π_k)⁻¹ *ᵥ bellmanResidual P g adm γ V_k =
      policyCost P g γ π_k := by
  refine (newtonianLinearSystem_iff_policyCost hγ hπ).mp ?_
  rw [sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_policyJacobianMatrix P hγ π_k), Matrix.one_mulVec,
    add_neg_cancel]

end DecidableSSN
end BellmanResidualAndSSN

end Papers.arxiv_2211_04299

end
end
