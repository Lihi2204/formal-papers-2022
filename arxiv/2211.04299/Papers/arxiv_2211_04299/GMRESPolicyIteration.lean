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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Papers.arxiv_2211_04299.InexactPI

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Full and Restarted GMRES Policy Iteration

Coupling of unrestarted and restarted Generalized Minimal Residual solvers (`Matrix.gmresIterate`
and `Matrix.restartedGmresIterate`) to the Newtonian policy evaluation system
$(I - \gamma P^\pi) V = g^\pi$ in Inexact Policy Iteration (`arXiv:2211.04299v1`, Section 2.2
and Section 3.1):

- **Unrestarted iGMRES Policy Iteration (`policyGmresIterate`, `iGMRESPolicyStep`,
  `iGMRESPolicySeq`)**: couples `Matrix.gmresIterate` to $J^\pi V = g^\pi$, establishing affine
  Krylov $\ell_2$-minimal-residual optimality (`isLeast_l2Norm_residual_policyGmresIterate`),
  exact convergence in at most $|S|$ inner iterations
  (`policyGmresIterate_eq_policyCost_of_card_le`, `gmresStopIndex_le_card`), exact PI recovery at
  $\alpha = 0$, and outer `IsInexactPISeq` validity for all $\|\gamma\| < 1$ and $\alpha_k \ge 0$.
- **Restarted $\mathrm{GMRES}(W)$ Policy Iteration (`policyRestartedGmresIterate`,
  `restartedGMRESPolicyStep`, `restartedGMRESPolicySeq`)**: couples `Matrix.restartedGmresIterate`
  to $J^\pi V = g^\pi$ and establishes `IsInexactPISeq` validity across four structural regimes:
  1. Full-window regime $|S| \le W$ (`isInexactPISeq_restartedGMRESPolicySeq_of_card_le`);
  2. Elman positive-definite symmetric-part regime $\frac{1}{2}(J^\pi + (J^\pi)^\top) \succ 0$
     (`isInexactPIStep_restartedGMRESPolicyStep_of_posDef_symmPart`);
  3. Sub-doubly-stochastic and symmetric transition regimes $\|P^\pi\|_{2 \to 2} \le 1$
     (`isInexactPISeq_restartedGMRESPolicySeq_of_sum_col_le_one`,
     `isInexactPISeq_restartedGMRESPolicySeq_of_isSymm`);
  4. Unconditional small-discount regime $\|\gamma\| \sqrt{|S|} < 1$
     (`isInexactPISeq_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one`).

## Main declarations

- `Papers.arxiv_2211_04299.policyGmresIterate`,
  `Papers.arxiv_2211_04299.isLeast_l2Norm_residual_policyGmresIterate`,
  `Papers.arxiv_2211_04299.policyGmresIterate_eq_policyCost_of_card_le`,
  `Papers.arxiv_2211_04299.gmresStopIndex`, `Papers.arxiv_2211_04299.iGMRESPolicyStep`,
  `Papers.arxiv_2211_04299.iGMRESPolicySeq`,
  `Papers.arxiv_2211_04299.isInexactPISeq_iGMRESPolicySeq`.
- `Papers.arxiv_2211_04299.policyRestartedGmresIterate`,
  `Papers.arxiv_2211_04299.restartedGmresStopIndex`,
  `Papers.arxiv_2211_04299.restartedGMRESPolicyStep`,
  `Papers.arxiv_2211_04299.restartedGMRESPolicySeq`,
  `Papers.arxiv_2211_04299.isInexactPISeq_restartedGMRESPolicySeq_of_card_le`,
  `Papers.arxiv_2211_04299.isInexactPIStep_restartedGMRESPolicyStep_of_posDef_symmPart`,
  `Papers.arxiv_2211_04299.isInexactPIStep_restartedGMRESPolicyStep_of_l2_opNorm_sub_one_lt_one`,
  `Papers.arxiv_2211_04299.isInexactPISeq_restartedGMRESPolicySeq_of_sum_col_le_one`,
  `Papers.arxiv_2211_04299.isInexactPISeq_restartedGMRESPolicySeq_of_isSymm`,
  `Papers.arxiv_2211_04299.isInexactPISeq_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one`.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec: GMRES}` and
`\label{sec:iGMRES-PI}`,
lines 209–240, 343–428):
- Unrestarted Krylov least-squares formulation and iGMRES-PI: `policyGmresIterate`,
  `isLeast_l2Norm_residual_policyGmresIterate`, `policyGmresIterate_eq_policyCost_of_card_le`,
  `gmresStopIndex`, `gmresStopIndex_le_card`, `iGMRESPolicyStep`, `iGMRESPolicySeq`,
  `isInexactPISeq_iGMRESPolicySeq`.
- Restarted $\mathrm{GMRES}(W)$ inner loop and outer termination theorems:
  `policyRestartedGmresIterate`, `restartedGmresStopIndex`, `restartedGMRESPolicyStep`,
  `restartedGMRESPolicySeq`, and the restarted termination theorems. (In Algorithm 2
  lines 413–419, after a $W$-step restart the pseudocode resets $[Q]_{\cdot 1}$ using the
  updated residual $g^{\pi_k} - J^{\pi_k} V_{k+1}$ while keeping the initial base vector $V_k$
  and $\Phi$ in the displayed update line; `policyRestartedGmresIterate` uses
  `Matrix.restartedGmresIterate`, which updates both the cycle base iterate and residual at
  every multiple of $W$.)

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open scoped BigOperators Matrix

/-! ### Full and Restarted GMRES Policy Iteration -/

section EuclideanNormBounds
variable {S : Type*} [Fintype S]

private lemma norm_ofLp_le_norm (v : EuclideanSpace ℝ S) : ‖v.ofLp‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun s ↦ ?_
  have hsq : ‖v.ofLp s‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun i ↦ v.ofLp i ^ 2) (fun i _ ↦ sq_nonneg (v.ofLp i))
        (Finset.mem_univ s)
  rw [← Real.sqrt_sq (norm_nonneg (v.ofLp s)), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_toLp_le_sqrt_card_mul_norm (V : S → ℝ) :
    ‖WithLp.toLp 2 V‖ ≤ Real.sqrt (Fintype.card S) * ‖V‖ := by
  have hsq : ‖WithLp.toLp 2 V‖ ^ 2 ≤ (Real.sqrt (Fintype.card S) * ‖V‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : S, (WithLp.toLp 2 V).ofLp i ^ 2 ≤ ∑ _i : S, ‖V‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi : |V i| ≤ |‖V‖| := by
            rw [abs_of_nonneg (norm_nonneg V), ← Real.norm_eq_abs]
            exact norm_le_pi_norm V i
          exact sq_le_sq.mpr hi
      _ = (Fintype.card S : ℝ) * ‖V‖ ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg V))]
  exact Real.sqrt_le_sqrt hsq

end EuclideanNormBounds

section GMRESPolicyIteration
open scoped Matrix.Norms.L2Operator
variable {S A : Type*} [Fintype S] [DecidableEq S]

private lemma ofLp_sub_toEuclideanLin (M : Matrix S S ℝ) (b : S → ℝ) (x : EuclideanSpace ℝ S) :
    (WithLp.toLp 2 b - M.toEuclideanLin x).ofLp = b - M *ᵥ x.ofLp := by
  rfl

/-! #### Unrestarted iGMRES Policy Iteration -/

/-- $i$-th unrestarted GMRES policy-evaluation iterate for $(I - \gamma P^\pi) V = g^\pi$ starting
from $V_0 \in \mathbb{R}^S$. -/
def policyGmresIterate (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V₀ : S → ℝ)
    (i : ℕ) : S → ℝ :=
  ((policyJacobianMatrix P γ π).gmresIterate
    (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) i).ofLp

/-- Definitional unfolding of `policyGmresIterate`. -/
lemma policyGmresIterate_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A)
    (V₀ : S → ℝ) (i : ℕ) :
    policyGmresIterate P g γ π V₀ i =
      ((policyJacobianMatrix P γ π).gmresIterate
        (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) i).ofLp := (rfl)

@[simp, grind =]
lemma policyGmresIterate_zero (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A)
    (V₀ : S → ℝ) :
    policyGmresIterate P g γ π V₀ 0 = V₀ := by
  simp [policyGmresIterate_def]

/-- Affine Krylov least-squares optimality of `policyGmresIterate`: when $\|\gamma\| < 1$, the
$i$-th GMRES iterate minimizes $\|g^\pi - (I - \gamma P^\pi) x\|_2$ over the affine Krylov space
$V_0 + \mathcal{K}_i(I - \gamma P^\pi, g^\pi - (I - \gamma P^\pi) V_0)$. -/
theorem isLeast_l2Norm_residual_policyGmresIterate (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ : ‖γ‖ < 1) (π : S → A) (V₀ : S → ℝ) (i : ℕ) :
    let A := policyJacobianMatrix P γ π
    let b := WithLp.toLp 2 (policyCostVec g π)
    let x₀ := WithLp.toLp 2 V₀
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ S,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ i ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (WithLp.toLp 2 (policyGmresIterate P g γ π V₀ i))‖ :=
  Matrix.isLeast_norm_sub_gmresIterate (isUnit_policyJacobianMatrix P hγ π)
    (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) i

/-- Exact convergence of GMRES policy evaluation in at most $|S|$ steps: for $i \ge |S|$ and
$\|\gamma\| < 1$, the residual $g^\pi - J^\pi x_i$ vanishes identically. -/
theorem policyJacobianCLM_policyGmresIterate_eq_of_card_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) (V₀ : S → ℝ) {i : ℕ} (hi : Fintype.card S ≤ i) :
    policyJacobianCLM P γ π (policyGmresIterate P g γ π V₀ i) = policyCostVec g π := by
  have hzero := Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le
    (isUnit_policyJacobianMatrix P hγ π)
    (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) hi
  have hofLp : policyCostVec g π -
      policyJacobianMatrix P γ π *ᵥ policyGmresIterate P g γ π V₀ i = 0 :=
    congrArg WithLp.ofLp hzero
  rw [policyJacobianCLM_apply_eq_mulVec]
  exact (sub_eq_zero.mp hofLp).symm

/-- For every $i \ge |S|$ and $\|\gamma\| < 1$, `policyGmresIterate` equals the exact policy cost
vector $V^\pi$. -/
theorem policyGmresIterate_eq_policyCost_of_card_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) (V₀ : S → ℝ) {i : ℕ} (hi : Fintype.card S ≤ i) :
    policyGmresIterate P g γ π V₀ i = policyCost P g γ π :=
  (policyJacobianCLM_eq_iff_policyCost P g hγ π).mp
    (policyJacobianCLM_policyGmresIterate_eq_of_card_le P g hγ π V₀ hi)

/-- Unrestarted GMRES policy evaluation meets the $\ell_\infty$ stopping rule in at most $|S|$
steps for every $\alpha \ge 0$ and $\|\gamma\| < 1$. -/
theorem exists_policyGmresIterate_norm_residual_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 ≤ α) (π : S → A) (V₀ : S → ℝ) :
    ∃ i : ℕ, ‖policyCostVec g π - policyJacobianCLM P γ π (policyGmresIterate P g γ π V₀ i)‖ ≤
      α * ‖policyCostVec g π - policyJacobianCLM P γ π V₀‖ := by
  refine ⟨Fintype.card S, ?_⟩
  rw [policyJacobianCLM_policyGmresIterate_eq_of_card_le P g hγ π V₀ le_rfl, sub_self, norm_zero]
  exact mul_nonneg hα (norm_nonneg _)

/-- Inner GMRES stopping iteration index for unrestarted iGMRES-PI. -/
def gmresStopIndex (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) : ℕ :=
  innerStopIndex P g γ α (policyGmresIterate P g γ) π_k V_k

/-- Definitional unfolding of `gmresStopIndex`. -/
lemma gmresStopIndex_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) :
    gmresStopIndex P g γ α π_k V_k =
      innerStopIndex P g γ α (policyGmresIterate P g γ) π_k V_k := (rfl)

/-- Unrestarted GMRES requires at most $|S|$ inner iterations to satisfy the stopping rule for
every $\alpha \ge 0$ and $\|\gamma\| < 1$. -/
theorem gmresStopIndex_le_card (P : S → A → PMF S) (g : S → A → ℝ) {γ α : ℝ} (hγ : ‖γ‖ < 1)
    (hα : 0 ≤ α) (π_k : S → A) (V_k : S → ℝ) :
    gmresStopIndex P g γ α π_k V_k ≤ Fintype.card S := by
  apply innerStopIndex_le
  rw [policyJacobianCLM_policyGmresIterate_eq_of_card_le P g hγ π_k V_k le_rfl, sub_self,
    norm_zero]
  exact mul_nonneg hα (norm_nonneg _)

/-- Single outer step of unrestarted Inexact GMRES Policy Iteration (iGMRES-PI). -/
def iGMRESPolicyStep (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) : S → ℝ :=
  inexactPIStepOfSolver P g γ α (policyGmresIterate P g γ) π_k V_k

/-- Definitional unfolding of `iGMRESPolicyStep`. -/
lemma iGMRESPolicyStep_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (π_k : S → A)
    (V_k : S → ℝ) :
    iGMRESPolicyStep P g γ α π_k V_k =
      policyGmresIterate P g γ π_k V_k (gmresStopIndex P g γ α π_k V_k) := by
  rw [iGMRESPolicyStep, inexactPIStepOfSolver_def, gmresStopIndex_def]

/-- Unrestarted `iGMRESPolicyStep` satisfies `IsInexactPIStep` for every $\alpha \ge 0$ and
$\|\gamma\| < 1$. -/
theorem isInexactPIStep_iGMRESPolicyStep {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 ≤ α) {π_k : S → A} {V_k : S → ℝ}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    IsInexactPIStep P g adm γ α V_k π_k (iGMRESPolicyStep P g γ α π_k V_k) :=
  isInexactPIStep_inexactPIStepOfSolver hπ
    (exists_policyGmresIterate_norm_residual_le P g hγ hα π_k V_k)

/-- At $\alpha = 0$, unrestarted `iGMRESPolicyStep` recovers exact policy evaluation
$V^{\pi_k}$. -/
theorem iGMRESPolicyStep_zero_eq_policyCost {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {π_k : S → A} {V_k : S → ℝ}
    (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    iGMRESPolicyStep P g γ 0 π_k V_k = policyCost P g γ π_k :=
  ((isInexactPIStep_zero_iff_eq_policyCost hγ).mp
    (isInexactPIStep_iGMRESPolicyStep hγ le_rfl hπ)).2

/-- Trajectory $(V_k)_{k \in \mathbb{N}}$ of unrestarted Inexact GMRES Policy Iteration
(iGMRES-PI) with greedy policy selector `sel` and forcing sequence `α`. -/
def iGMRESPolicySeq (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) : ℕ → S → ℝ :=
  inexactPISeqOfSolver P g γ α sel (policyGmresIterate P g γ) V₀

/-- Definitional unfolding of `iGMRESPolicySeq`. -/
lemma iGMRESPolicySeq_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) :
    iGMRESPolicySeq P g γ α sel V₀ =
      inexactPISeqOfSolver P g γ α sel (policyGmresIterate P g γ) V₀ := (rfl)

/-- Every trajectory of `iGMRESPolicySeq` with $\|\gamma\| < 1$, $\alpha_k \ge 0$, and greedy
policy selector `sel` satisfies `IsInexactPISeq`. -/
theorem isInexactPISeq_iGMRESPolicySeq {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} (hγ : ‖γ‖ < 1) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) (V₀ : S → ℝ) :
    let V := iGMRESPolicySeq P g γ α sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) :=
  isInexactPISeq_inexactPISeqOfSolver V₀ hsel fun k V ↦
    exists_policyGmresIterate_norm_residual_le P g hγ (hα k) (sel V) V

/-! #### Restarted $\mathrm{GMRES}(W)$ Policy Iteration -/

/-- $i$-th restarted $\mathrm{GMRES}(W)$ policy-evaluation iterate for $(I - \gamma P^\pi) V =
g^\pi$ starting from $V_0 \in \mathbb{R}^S$. -/
def policyRestartedGmresIterate (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (W : ℕ) (π : S → A)
    (V₀ : S → ℝ) (i : ℕ) : S → ℝ :=
  ((policyJacobianMatrix P γ π).restartedGmresIterate
    (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i).ofLp

/-- Definitional unfolding of `policyRestartedGmresIterate`. -/
lemma policyRestartedGmresIterate_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (W : ℕ)
    (π : S → A) (V₀ : S → ℝ) (i : ℕ) :
    policyRestartedGmresIterate P g γ W π V₀ i =
      ((policyJacobianMatrix P γ π).restartedGmresIterate
        (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i).ofLp := (rfl)

@[simp, grind =]
lemma policyRestartedGmresIterate_zero (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (W : ℕ)
    (π : S → A) (V₀ : S → ℝ) :
    policyRestartedGmresIterate P g γ W π V₀ 0 = V₀ := by
  simp [policyRestartedGmresIterate_def]

/-- Through the end of the first restart window ($i \le W$), `policyRestartedGmresIterate` agrees
with unrestarted `policyGmresIterate`. -/
theorem policyRestartedGmresIterate_eq_policyGmresIterate_of_le (P : S → A → PMF S)
    (g : S → A → ℝ) (γ : ℝ) {W i : ℕ} (hi : i ≤ W) (π : S → A) (V₀ : S → ℝ) :
    policyRestartedGmresIterate P g γ W π V₀ i = policyGmresIterate P g γ π V₀ i :=
  congrArg WithLp.ofLp <| Matrix.restartedGmresIterate_eq_gmresIterate_of_le
    (policyJacobianMatrix P γ π) (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) hi

/-- Inner stopping index for restarted $\mathrm{GMRES}(W)$ policy evaluation. -/
def restartedGmresStopIndex (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (W : ℕ) (π_k : S → A)
    (V_k : S → ℝ) : ℕ :=
  innerStopIndex P g γ α (policyRestartedGmresIterate P g γ W) π_k V_k

/-- Definitional unfolding of `restartedGmresStopIndex`. -/
lemma restartedGmresStopIndex_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (W : ℕ)
    (π_k : S → A) (V_k : S → ℝ) :
    restartedGmresStopIndex P g γ α W π_k V_k =
      innerStopIndex P g γ α (policyRestartedGmresIterate P g γ W) π_k V_k := (rfl)

/-- Single outer step of restarted $\mathrm{GMRES}(W)$ Policy Iteration. -/
def restartedGMRESPolicyStep (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (W : ℕ)
    (π_k : S → A) (V_k : S → ℝ) : S → ℝ :=
  inexactPIStepOfSolver P g γ α (policyRestartedGmresIterate P g γ W) π_k V_k

/-- Definitional unfolding of `restartedGMRESPolicyStep`. -/
lemma restartedGMRESPolicyStep_def (P : S → A → PMF S) (g : S → A → ℝ) (γ α : ℝ) (W : ℕ)
    (π_k : S → A) (V_k : S → ℝ) :
    restartedGMRESPolicyStep P g γ α W π_k V_k =
      policyRestartedGmresIterate P g γ W π_k V_k (restartedGmresStopIndex P g γ α W π_k V_k) := by
  rw [restartedGMRESPolicyStep, inexactPIStepOfSolver_def, restartedGmresStopIndex_def]

/-- Trajectory $(V_k)_{k \in \mathbb{N}}$ of restarted $\mathrm{GMRES}(W)$ Policy Iteration. -/
def restartedGMRESPolicySeq (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ) (W : ℕ)
    (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) : ℕ → S → ℝ :=
  inexactPISeqOfSolver P g γ α sel (policyRestartedGmresIterate P g γ W) V₀

/-- Definitional unfolding of `restartedGMRESPolicySeq`. -/
lemma restartedGMRESPolicySeq_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (α : ℕ → ℝ)
    (W : ℕ) (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) :
    restartedGMRESPolicySeq P g γ α W sel V₀ =
      inexactPISeqOfSolver P g γ α sel (policyRestartedGmresIterate P g γ W) V₀ := (rfl)

private lemma restartedGMRESPolicySeq_succ (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ)
    (α : ℕ → ℝ) (W : ℕ) (sel : (S → ℝ) → (S → A)) (V₀ : S → ℝ) (k : ℕ) :
    restartedGMRESPolicySeq P g γ α W sel V₀ (k + 1) =
      restartedGMRESPolicyStep P g γ (α k) W
        (sel (restartedGMRESPolicySeq P g γ α W sel V₀ k))
        (restartedGMRESPolicySeq P g γ α W sel V₀ k) := by
  rw [restartedGMRESPolicySeq_def, inexactPISeqOfSolver_succ]
  rfl

/-- When $|S| \le W$, restarted $\mathrm{GMRES}(W)$ terminates in at most $|S|$ inner steps for
every $\alpha \ge 0$ and $\|\gamma\| < 1$. -/
theorem restartedGmresStopIndex_le_card_of_card_le (P : S → A → PMF S) (g : S → A → ℝ)
    {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 ≤ α) {W : ℕ} (hW : Fintype.card S ≤ W) (π_k : S → A)
    (V_k : S → ℝ) :
    restartedGmresStopIndex P g γ α W π_k V_k ≤ Fintype.card S := by
  apply innerStopIndex_le
  rw [policyRestartedGmresIterate_eq_policyGmresIterate_of_le P g γ hW π_k V_k,
    policyJacobianCLM_policyGmresIterate_eq_of_card_le P g hγ π_k V_k le_rfl, sub_self, norm_zero]
  exact mul_nonneg hα (norm_nonneg _)

/-- When $|S| \le W$, `restartedGMRESPolicyStep` satisfies `IsInexactPIStep` for every
$\alpha \ge 0$ and $\|\gamma\| < 1$. -/
theorem isInexactPIStep_restartedGMRESPolicyStep_of_card_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ α : ℝ} (hγ : ‖γ‖ < 1) (hα : 0 ≤ α) {W : ℕ} (hW : Fintype.card S ≤ W)
    {π_k : S → A} {V_k : S → ℝ} (hπ : IsGreedyPolicy P g adm γ V_k π_k) :
    IsInexactPIStep P g adm γ α V_k π_k (restartedGMRESPolicyStep P g γ α W π_k V_k) := by
  refine isInexactPIStep_inexactPIStepOfSolver hπ ⟨Fintype.card S, ?_⟩
  rw [policyRestartedGmresIterate_eq_policyGmresIterate_of_le P g γ hW π_k V_k,
    policyJacobianCLM_policyGmresIterate_eq_of_card_le P g hγ π_k V_k le_rfl, sub_self, norm_zero]
  exact mul_nonneg hα (norm_nonneg _)

private lemma isInexactPISeq_restartedGMRESPolicySeq_of_step {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ} {α : ℕ → ℝ} {W : ℕ}
    {sel : (S → ℝ) → (S → A)} (V₀ : S → ℝ)
    (hstep : ∀ k (W_k : S → ℝ),
      IsInexactPIStep P g adm γ (α k) W_k (sel W_k)
        (restartedGMRESPolicyStep P g γ (α k) W (sel W_k) W_k)) :
    let V := restartedGMRESPolicySeq P g γ α W sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) := by
  intro V
  rw [isInexactPISeq_iff]
  intro k
  dsimp only [V]
  rw [restartedGMRESPolicySeq_succ]
  exact hstep k _

/-- When $|S| \le W$, `restartedGMRESPolicySeq` satisfies `IsInexactPISeq` for every
$\alpha_k \ge 0$ and $\|\gamma\| < 1$. -/
theorem isInexactPISeq_restartedGMRESPolicySeq_of_card_le {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {W : ℕ}
    (hW : Fintype.card S ≤ W) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) (V₀ : S → ℝ) :
    let V := restartedGMRESPolicySeq P g γ α W sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) :=
  isInexactPISeq_restartedGMRESPolicySeq_of_step V₀ fun k W_k ↦
    isInexactPIStep_restartedGMRESPolicyStep_of_card_le hγ (hα k) hW (hsel W_k)

private lemma norm_residual_restartedGmres_le_of_l2_contraction {P : S → A → PMF S}
    {g : S → A → ℝ} {γ : ℝ} {W : ℕ} {π : S → A} {V₀ : S → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hl2 : ∀ i : ℕ, ‖WithLp.toLp 2 (policyCostVec g π) -
        (policyJacobianMatrix P γ π).toEuclideanLin
          ((policyJacobianMatrix P γ π).restartedGmresIterate
            (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i)‖ ≤
      q ^ i * ‖WithLp.toLp 2 (policyCostVec g π) -
        (policyJacobianMatrix P γ π).toEuclideanLin (WithLp.toLp 2 V₀)‖)
    (i : ℕ) :
    ‖policyCostVec g π - policyJacobianCLM P γ π (policyRestartedGmresIterate P g γ W π V₀ i)‖ ≤
      (q ^ i * Real.sqrt (Fintype.card S)) *
        ‖policyCostVec g π - policyJacobianCLM P γ π V₀‖ := by
  rw [policyJacobianCLM_apply_eq_mulVec, policyJacobianCLM_apply_eq_mulVec,
    policyRestartedGmresIterate_def]
  calc
    ‖policyCostVec g π -
        policyJacobianMatrix P γ π *ᵥ
          ((policyJacobianMatrix P γ π).restartedGmresIterate
            (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i).ofLp‖
      = ‖(WithLp.toLp 2 (policyCostVec g π) -
          (policyJacobianMatrix P γ π).toEuclideanLin
            ((policyJacobianMatrix P γ π).restartedGmresIterate
              (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i)).ofLp‖ := rfl
    _ ≤ ‖WithLp.toLp 2 (policyCostVec g π) -
          (policyJacobianMatrix P γ π).toEuclideanLin
            ((policyJacobianMatrix P γ π).restartedGmresIterate
              (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i)‖ := norm_ofLp_le_norm _
    _ ≤ q ^ i * ‖WithLp.toLp 2 (policyCostVec g π) -
          (policyJacobianMatrix P γ π).toEuclideanLin (WithLp.toLp 2 V₀)‖ := hl2 i
    _ = q ^ i * ‖WithLp.toLp 2 (policyCostVec g π - policyJacobianMatrix P γ π *ᵥ V₀)‖ := rfl
    _ ≤ q ^ i * (Real.sqrt (Fintype.card S) *
          ‖policyCostVec g π - policyJacobianMatrix P γ π *ᵥ V₀‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_card_mul_norm _) (pow_nonneg hq0 i)
    _ = (q ^ i * Real.sqrt (Fintype.card S)) *
          ‖policyCostVec g π - policyJacobianMatrix P γ π *ᵥ V₀‖ := by ring

private lemma exists_norm_residual_restartedGmres_le_of_l2_contraction {P : S → A → PMF S}
    {g : S → A → ℝ} {γ α : ℝ} (hα : 0 < α) {W : ℕ} {π : S → A} {V₀ : S → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hl2 : ∀ i : ℕ, ‖WithLp.toLp 2 (policyCostVec g π) -
        (policyJacobianMatrix P γ π).toEuclideanLin
          ((policyJacobianMatrix P γ π).restartedGmresIterate
            (WithLp.toLp 2 (policyCostVec g π)) (WithLp.toLp 2 V₀) W i)‖ ≤
      q ^ i * ‖WithLp.toLp 2 (policyCostVec g π) -
        (policyJacobianMatrix P γ π).toEuclideanLin (WithLp.toLp 2 V₀)‖) :
    ∃ i : ℕ, ‖policyCostVec g π -
        policyJacobianCLM P γ π (policyRestartedGmresIterate P g γ W π V₀ i)‖ ≤
      α * ‖policyCostVec g π - policyJacobianCLM P γ π V₀‖ := by
  have htend : Filter.Tendsto (fun i : ℕ ↦ q ^ i * Real.sqrt (Fintype.card S))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      (Real.sqrt (Fintype.card S))
  obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds hα)).exists
  exact ⟨i, (norm_residual_restartedGmres_le_of_l2_contraction hq0 hl2 i).trans
    (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))⟩

/-- Elman accretive termination for restarted $\mathrm{GMRES}(W)$-PI ($W \ge 1$): whenever the
symmetric part $\frac{1}{2}(J^{\pi_k} + (J^{\pi_k})^\top)$ is positive definite and $\alpha > 0$,
`restartedGMRESPolicyStep` satisfies `IsInexactPIStep`. -/
theorem isInexactPIStep_restartedGMRESPolicyStep_of_posDef_symmPart {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ α : ℝ} (hα : 0 < α) {W : ℕ} (hW : 1 ≤ W)
    {π_k : S → A} {V_k : S → ℝ} (hπ : IsGreedyPolicy P g adm γ V_k π_k)
    (hH : ((1 / 2 : ℝ) • (policyJacobianMatrix P γ π_k +
      (policyJacobianMatrix P γ π_k)ᵀ)).PosDef) :
    IsInexactPIStep P g adm γ α V_k π_k (restartedGMRESPolicyStep P g γ α W π_k V_k) := by
  refine isInexactPIStep_inexactPIStepOfSolver hπ ?_
  by_cases hne : Nonempty S
  · let A := policyJacobianMatrix P γ π_k
    let ν := hH.isHermitian.isSymm.minEigenvalue
    have hν : 0 < ν := hH.isSymm_minEigenvalue_pos
    have hν_le : ν ≤ ‖A‖ :=
      (Matrix.le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge
        (Matrix.isUnit_of_posDef_symmPart hH) hν
        (fun v ↦ Matrix.symmPart_minEigenvalue_mul_norm_sq_le hH.isHermitian.isSymm v)
        0 0 0).1
    have hA_pos : 0 < ‖A‖ := hν.trans_le hν_le
    have hq1 : Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact sub_lt_self 1 (by positivity)
    exact exists_norm_residual_restartedGmres_le_of_l2_contraction hα (Real.sqrt_nonneg _) hq1
      (Matrix.norm_sub_restartedGmresIterate_le_of_posDef_symmPart hH _ _ hW)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    refine ⟨0, ?_⟩
    rw [Subsingleton.elim (policyCostVec g π_k - policyJacobianCLM P γ π_k _) 0,
      Subsingleton.elim (policyCostVec g π_k - policyJacobianCLM P γ π_k V_k) 0,
      norm_zero, mul_zero]

/-- Identity-perturbation termination for restarted $\mathrm{GMRES}(W)$-PI ($W \ge 1$): whenever
$\|J^{\pi_k} - I\|_{2 \to 2} < 1$ and $\alpha > 0$, `restartedGMRESPolicyStep` satisfies
`IsInexactPIStep`. -/
theorem isInexactPIStep_restartedGMRESPolicyStep_of_l2_opNorm_sub_one_lt_one {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ α : ℝ} (hα : 0 < α) {W : ℕ} (hW : 1 ≤ W)
    {π_k : S → A} {V_k : S → ℝ} (hπ : IsGreedyPolicy P g adm γ V_k π_k)
    (hpert : ‖policyJacobianMatrix P γ π_k - 1‖ < 1) :
    IsInexactPIStep P g adm γ α V_k π_k (restartedGMRESPolicyStep P g γ α W π_k V_k) := by
  let δ := ‖policyJacobianMatrix P γ π_k - 1‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hq0 : 0 ≤ 2 * Real.sqrt δ / (1 + δ) := by positivity
  have hq1 : 2 * Real.sqrt δ / (1 + δ) < 1 := Matrix.two_mul_sqrt_div_one_add_lt_one hδ0 hpert
  exact isInexactPIStep_inexactPIStepOfSolver hπ
    (exists_norm_residual_restartedGmres_le_of_l2_contraction hα hq0 hq1
      (Matrix.norm_sub_restartedGmresIterate_le_of_l2_opNorm_sub_one_le hpert le_rfl _ _ hW))

/-- Schur $\ell_2$-contraction bound for sub-doubly-stochastic policy transition matrices: if
every column sum of $P^\pi$ is at most $1$, then $\|P^\pi\|_{2 \to 2} \le 1$. -/
theorem l2_opNorm_policyMatrix_le_one_of_sum_col_le_one (P : S → A → PMF S) (π : S → A)
    (hcol : ∀ s' : S, ∑ s : S, policyMatrix P π s s' ≤ 1) :
    ‖policyMatrix P π‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖(policyMatrix P π).toEuclideanLin x‖ ≤ ‖x‖
  have hsq : ‖(policyMatrix P π).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ s : S, ((policyMatrix P π).toEuclideanLin x).ofLp s ^ 2 ≤
        ∑ s' : S, policyMatrix P π s s' * x.ofLp s' ^ 2 := fun s ↦ by
      change (∑ s' : S, policyMatrix P π s s' * x.ofLp s') ^ 2 ≤ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun s' ↦ Real.sqrt (policyMatrix P π s s'))
        (fun s' ↦ Real.sqrt (policyMatrix P π s s') * x.ofLp s')
      have hlhs : (∑ s' : S, Real.sqrt (policyMatrix P π s s') *
          (Real.sqrt (policyMatrix P π s s') * x.ofLp s')) =
            ∑ s' : S, policyMatrix P π s s' * x.ofLp s' :=
        Finset.sum_congr rfl fun s' _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (policyMatrix_nonneg P π s s')]
      have hrhs1 : ∑ s' : S, Real.sqrt (policyMatrix P π s s') ^ 2 = 1 := by
        calc
          ∑ s' : S, Real.sqrt (policyMatrix P π s s') ^ 2
              = ∑ s' : S, policyMatrix P π s s' :=
                Finset.sum_congr rfl fun s' _ ↦ Real.sq_sqrt (policyMatrix_nonneg P π s s')
          _ = 1 := sum_policyMatrix_eq_one P π s
      have hrhs2 : ∑ s' : S, (Real.sqrt (policyMatrix P π s s') * x.ofLp s') ^ 2 =
          ∑ s' : S, policyMatrix P π s s' * x.ofLp s' ^ 2 :=
        Finset.sum_congr rfl fun s' _ ↦ by
          rw [mul_pow, Real.sq_sqrt (policyMatrix_nonneg P π s s')]
      rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
      exact hcs
    calc
      ∑ s : S, ((policyMatrix P π).toEuclideanLin x).ofLp s ^ 2
          ≤ ∑ s : S, ∑ s' : S, policyMatrix P π s s' * x.ofLp s' ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ hrow s
      _ = ∑ s' : S, (∑ s : S, policyMatrix P π s s') * x.ofLp s' ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ s' : S, 1 * x.ofLp s' ^ 2 :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_right (hcol s') (sq_nonneg (x.ofLp s'))
      _ = ∑ s' : S, x.ofLp s' ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- Universal $\ell_2$ operator-norm bound $\|P^\pi\|_{2 \to 2} \le \sqrt{|S|}$ valid for every
Markov decision process and stationary policy $\pi$. -/
theorem l2_opNorm_policyMatrix_le_sqrt_card (P : S → A → PMF S) (π : S → A) :
    ‖policyMatrix P π‖ ≤ Real.sqrt (Fintype.card S) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  change ‖(policyMatrix P π).toEuclideanLin x‖ ≤ Real.sqrt (Fintype.card S) * ‖x‖
  have hsq : ‖(policyMatrix P π).toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (Fintype.card S) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ s : S, ((policyMatrix P π).toEuclideanLin x).ofLp s ^ 2 ≤
        ∑ s' : S, x.ofLp s' ^ 2 := fun s ↦ by
      change (∑ s' : S, policyMatrix P π s s' * x.ofLp s') ^ 2 ≤ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun s' ↦ Real.sqrt (policyMatrix P π s s'))
        (fun s' ↦ Real.sqrt (policyMatrix P π s s') * x.ofLp s')
      have hlhs : (∑ s' : S, Real.sqrt (policyMatrix P π s s') *
          (Real.sqrt (policyMatrix P π s s') * x.ofLp s')) =
            ∑ s' : S, policyMatrix P π s s' * x.ofLp s' :=
        Finset.sum_congr rfl fun s' _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (policyMatrix_nonneg P π s s')]
      have hrhs1 : ∑ s' : S, Real.sqrt (policyMatrix P π s s') ^ 2 = 1 := by
        calc
          ∑ s' : S, Real.sqrt (policyMatrix P π s s') ^ 2
              = ∑ s' : S, policyMatrix P π s s' :=
                Finset.sum_congr rfl fun s' _ ↦ Real.sq_sqrt (policyMatrix_nonneg P π s s')
          _ = 1 := sum_policyMatrix_eq_one P π s
      have hrhs2 : ∑ s' : S, (Real.sqrt (policyMatrix P π s s') * x.ofLp s') ^ 2 ≤
          ∑ s' : S, x.ofLp s' ^ 2 :=
        Finset.sum_le_sum fun s' _ ↦ by
          rw [mul_pow, Real.sq_sqrt (policyMatrix_nonneg P π s s')]
          exact mul_le_of_le_one_left (sq_nonneg _) (policyMatrix_le_one P π s s')
      rw [hlhs, hrhs1, one_mul] at hcs
      exact hcs.trans hrhs2
    calc
      ∑ s : S, ((policyMatrix P π).toEuclideanLin x).ofLp s ^ 2
          ≤ ∑ _s : S, ∑ s' : S, x.ofLp s' ^ 2 := Finset.sum_le_sum fun s _ ↦ hrow s
      _ = (Fintype.card S : ℝ) * ∑ s' : S, x.ofLp s' ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))]
  exact Real.sqrt_le_sqrt hsq

/-- Restarted $\mathrm{GMRES}(W)$-PI ($W \ge 1$) produces a valid `IsInexactPISeq` for every
$\|\gamma\| < 1$ and $\alpha_k > 0$ whenever the selected greedy policies have column sums at most
$1$ (including all doubly-stochastic MDPs). -/
theorem isInexactPISeq_restartedGMRESPolicySeq_of_sum_col_le_one {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {α : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) {W : ℕ} (hW : 1 ≤ W) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V))
    (hcol : ∀ V (s' : S), ∑ s : S, policyMatrix P (sel V) s s' ≤ 1) (V₀ : S → ℝ) :
    let V := restartedGMRESPolicySeq P g γ α W sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) := by
  refine isInexactPISeq_restartedGMRESPolicySeq_of_step V₀ fun k W_k ↦
    isInexactPIStep_restartedGMRESPolicyStep_of_l2_opNorm_sub_one_lt_one (hα k) hW (hsel W_k) ?_
  rw [policyJacobianMatrix_def, sub_sub_cancel_left, norm_neg, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg γ)
    (l2_opNorm_policyMatrix_le_one_of_sum_col_le_one P (sel W_k) (hcol W_k))).trans_lt hγ

/-- Restarted $\mathrm{GMRES}(W)$-PI ($W \ge 1$) produces a valid `IsInexactPISeq` for every
$\|\gamma\| < 1$ and $\alpha_k > 0$ whenever the selected policy transition matrices are
symmetric. -/
theorem isInexactPISeq_restartedGMRESPolicySeq_of_isSymm {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ < 1) {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) {W : ℕ}
    (hW : 1 ≤ W) {sel : (S → ℝ) → (S → A)} (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V))
    (hsymm : ∀ V, (policyMatrix P (sel V)).IsSymm) (V₀ : S → ℝ) :
    let V := restartedGMRESPolicySeq P g γ α W sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) :=
  isInexactPISeq_restartedGMRESPolicySeq_of_sum_col_le_one hγ hα hW hsel
    (fun V s' ↦ by
      have heq : ∑ s : S, policyMatrix P (sel V) s s' = ∑ s : S, policyMatrix P (sel V) s' s :=
        Finset.sum_congr rfl fun s _ ↦ by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hsymm V).symm s) s'
      rw [heq, sum_policyMatrix_eq_one]) V₀

/-- Restarted $\mathrm{GMRES}(W)$-PI ($W \ge 1$) produces a valid `IsInexactPISeq` on every finite
MDP without structural transition restrictions whenever $\|\gamma\| \sqrt{|S|} < 1$ and
$\alpha_k > 0$. -/
theorem isInexactPISeq_restartedGMRESPolicySeq_of_mul_sqrt_card_lt_one {P : S → A → PMF S}
    {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ} (hγ : ‖γ‖ * Real.sqrt (Fintype.card S) < 1)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) {W : ℕ} (hW : 1 ≤ W) {sel : (S → ℝ) → (S → A)}
    (hsel : ∀ V, IsGreedyPolicy P g adm γ V (sel V)) (V₀ : S → ℝ) :
    let V := restartedGMRESPolicySeq P g γ α W sel V₀
    IsInexactPISeq P g adm γ α V (fun k ↦ sel (V k)) := by
  refine isInexactPISeq_restartedGMRESPolicySeq_of_step V₀ fun k W_k ↦
    isInexactPIStep_restartedGMRESPolicyStep_of_l2_opNorm_sub_one_lt_one (hα k) hW (hsel W_k) ?_
  rw [policyJacobianMatrix_def, sub_sub_cancel_left, norm_neg, norm_smul]
  exact (mul_le_mul_of_nonneg_left (l2_opNorm_policyMatrix_le_sqrt_card P (sel W_k))
    (norm_nonneg γ)).trans_lt hγ

end GMRESPolicyIteration

end Papers.arxiv_2211_04299

end
end
