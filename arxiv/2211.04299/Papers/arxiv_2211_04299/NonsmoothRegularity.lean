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

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2211_04299.DynamicProgramming

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Nonsmooth Regularity of the Bellman Residual

Lipschitz regularity, inverse Jacobian norm bounds, and nonsmooth variational structure of the
Bellman residual for finite-state infinite-horizon discounted Markov decision processes
(`arXiv:2211.04299v1`, Section 3.2):

- **Lipschitz Continuity (`Papers.arxiv_2211_04299.norm_bellmanResidual_sub_le`,
  `Papers.arxiv_2211_04299.lipschitzWith_bellmanResidual`)**: row-wise $\ell_\infty$ matrix norm
  formula and bound $\|I - \gamma P^\pi\|_\infty \le 1 + \gamma$, operator norm bound
  $\|J^\pi\| \le 1 + \gamma$, and global $(1 + \gamma)$-Lipschitz continuity of `bellmanResidual`.
- **Inverse Norm Bound (`Papers.arxiv_2211_04299.inv_policyJacobianMatrix_eq_tsum`,
  `Papers.arxiv_2211_04299.linfty_opNorm_inv_policyJacobianMatrix_le`)**: Neumann geometric
  series $(I - \gamma P^\pi)^{-1} = \sum_{k=0}^\infty (\gamma P^\pi)^k$ and sharp inverse
  $\ell_\infty$ operator norm bound $\|(I - \gamma P^\pi)^{-1}\|_\infty \le (1 - \gamma)^{-1}$.
- **Nonsmooth Variational Structure (`Papers.arxiv_2211_04299.greedyRegion`,
  `Papers.arxiv_2211_04299.IsNonSpuriousGreedyPolicy`,
  `Papers.arxiv_2211_04299.exists_isNonSpuriousGreedyPolicy`,
  `Papers.arxiv_2211_04299.nonSpuriousGreedyPolicy`,
  `Papers.arxiv_2211_04299.IsNonSpuriousGreedyPolicy.mem_bouligandJacobian`,
  `Papers.arxiv_2211_04299.IsNonSpuriousGreedyPolicy.mem_clarkeJacobian`,
  `Papers.arxiv_2211_04299.hasMaximalRankClarkeJacobian_bellmanResidual`,
  `Papers.arxiv_2211_04299.isStronglySemismoothWrtAt_bellmanResidual`)**: closed convex
  polyhedral active regions, Baire-category existence and selection of non-spurious greedy
  policies, Bouligand and Clarke generalized Jacobian membership $J^\pi \in \partial_B r(V)
  \subseteq \partial_C r(V)$, global CD-regularity, and global strong semismoothness.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec:TA}`, lines 431–484,
503):
- `\label{lm:lipschitz_const}` (lines 435–454): `sum_norm_policyJacobianMatrix_row`,
  `linfty_opNorm_policyJacobianMatrix_le_norm`, `linfty_opNorm_policyJacobianMatrix_le`,
  `norm_policyJacobianCLM_le_norm`, `norm_policyJacobianCLM_le`, `norm_policyResidual_sub_le`,
  `norm_bellmanResidual_sub_le`, `lipschitzWith_bellmanResidual`, `continuous_bellmanResidual`.
- `\label{lm:inverse_bound}` (lines 455–473): `summable_pow_smul_policyMatrix`,
  `inv_policyJacobianMatrix_eq_tsum`, `linfty_opNorm_inv_policyJacobianMatrix_le_norm`,
  `linfty_opNorm_inv_policyJacobianMatrix_le`, `linfty_opNorm_inv_policyJacobianMatrix_eq`,
  `norm_inv_policyJacobianMatrix_mulVec_le`, `norm_le_div_one_sub_mul_norm_policyJacobianCLM`,
  `norm_sub_le_of_norm_policyJacobianCLM`.
- Nonsmooth variational properties (lines 475–484, 503): `greedyRegion`,
  `IsNonSpuriousGreedyPolicy`, `exists_isNonSpuriousGreedyPolicy`, `nonSpuriousGreedyPolicy`,
  `IsNonSpuriousGreedyPolicy.mem_bouligandJacobian`, `IsNonSpuriousGreedyPolicy.mem_clarkeJacobian`,
  `clarkeJacobian_bellmanResidual_subset_convexHull`,
  `hasMaximalRankClarkeJacobian_bellmanResidual`, `isStronglySemismoothWrtAt_bellmanResidual`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open Filter Set
open scoped BigOperators ENNReal NNReal Topology Matrix Matrix.Norms.Operator

/-! ### 1. Lipschitz Constant of the Bellman Residual (Lemma 2) -/

section LipschitzBellmanResidual
variable {S A : Type*} [Fintype S]

/-- Exact row absolute-sum formula for $I - \gamma P^\pi$ when $\gamma \in [0, 1]$:
$\sum_{s' \in S} |[I - \gamma P^\pi]_{s s'}| = \gamma (1 - p_{ss}(\pi(s))) +
(1 - \gamma p_{ss}(\pi(s)))$. -/
theorem sum_norm_policyJacobianMatrix_row [DecidableEq S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → A) (s : S) :
    ∑ s' : S, ‖policyJacobianMatrix P γ π s s'‖ =
      γ * (1 - policyMatrix P π s s) + (1 - γ * policyMatrix P π s s) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have hp_le : policyMatrix P π s s ≤ 1 := policyMatrix_le_one P π s s
  have hdiag_nn : 0 ≤ 1 - γ * policyMatrix P π s s := by nlinarith
  have hdiag : ‖policyJacobianMatrix P γ π s s‖ = 1 - γ * policyMatrix P π s s := by
    simp only [policyJacobianMatrix_apply, ↓reduceIte, ← policyMatrix_apply]
    exact Real.norm_of_nonneg hdiag_nn
  have hoff : ∑ s' ∈ Finset.univ.erase s, ‖policyJacobianMatrix P γ π s s'‖ =
      γ * (1 - policyMatrix P π s s) := by
    have herase : ∑ s' ∈ Finset.univ.erase s, policyMatrix P π s s' =
        1 - policyMatrix P π s s := by
      linarith [Finset.sum_erase_add Finset.univ (fun s' ↦ policyMatrix P π s s')
        (Finset.mem_univ s), sum_policyMatrix_eq_one P π s]
    rw [← herase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
    simp only [policyJacobianMatrix_apply, hne, ↓reduceIte, zero_sub, ← policyMatrix_apply,
      norm_neg]
    exact Real.norm_of_nonneg (mul_nonneg hγ₀ (policyMatrix_nonneg P π s s'))
  rw [hoff, hdiag]

private lemma norm_one_matrix_le_one [DecidableEq S] : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖(1 : Matrix S S ℝ) i j‖₊) ≤ 1 :=
    Finset.sup_le fun i _ ↦ (by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi : _ = (1 : ℝ≥0)).le
  exact_mod_cast hsup

/-- General $\ell_\infty$ matrix norm bound $\|I - \gamma P^\pi\|_\infty \le 1 + \|\gamma\|$. -/
theorem linfty_opNorm_policyJacobianMatrix_le_norm [DecidableEq S] (P : S → A → PMF S) (γ : ℝ)
    (π : S → A) :
    ‖policyJacobianMatrix P γ π‖ ≤ 1 + ‖γ‖ := by
  rw [policyJacobianMatrix_def]
  refine (norm_sub_le _ _).trans (add_le_add norm_one_matrix_le_one ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg γ) (linfty_opNorm_policyMatrix_le_one P π)

/-- Induced $\ell_\infty$ matrix norm bound $\|I - \gamma P^\pi\|_\infty \le 1 + \gamma$ for
$\gamma \ge 0$. -/
theorem linfty_opNorm_policyJacobianMatrix_le [DecidableEq S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (π : S → A) :
    ‖policyJacobianMatrix P γ π‖ ≤ 1 + γ := by
  simpa only [Real.norm_of_nonneg hγ₀] using linfty_opNorm_policyJacobianMatrix_le_norm P γ π

/-- Operator-norm bound $\|J^\pi\| \le 1 + \|\gamma\|$ on `(S → ℝ) →L[ℝ] (S → ℝ)`. -/
theorem norm_policyJacobianCLM_le_norm (P : S → A → PMF S) (γ : ℝ) (π : S → A) :
    ‖policyJacobianCLM P γ π‖ ≤ 1 + ‖γ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V ↦ ?_
  rw [policyJacobianCLM_apply]
  calc
    ‖V - γ • (policyMatrix P π *ᵥ V)‖
      ≤ ‖V‖ + ‖γ • (policyMatrix P π *ᵥ V)‖ := norm_sub_le _ _
    _ = ‖V‖ + ‖γ‖ * ‖policyMatrix P π *ᵥ V‖ := by rw [norm_smul]
    _ ≤ ‖V‖ + ‖γ‖ * ‖V‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_policyMatrix_mulVec_le P π V)
          (norm_nonneg γ))
    _ = (1 + ‖γ‖) * ‖V‖ := by ring

/-- Operator-norm bound $\|J^\pi\| \le 1 + \gamma$ for $\gamma \ge 0$. -/
theorem norm_policyJacobianCLM_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → A) :
    ‖policyJacobianCLM P γ π‖ ≤ 1 + γ := by
  simpa only [Real.norm_of_nonneg hγ₀] using norm_policyJacobianCLM_le_norm P γ π

/-- Global $(1 + \gamma)$-Lipschitz bound for each affine selection residual $r_\pi$. -/
theorem norm_policyResidual_sub_le (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : S → A) (V₁ V₂ : S → ℝ) :
    ‖policyResidual P g γ π V₁ - policyResidual P g γ π V₂‖ ≤ (1 + γ) * ‖V₁ - V₂‖ := by
  rw [policyResidual_eq_policyJacobianCLM_sub, policyResidual_eq_policyJacobianCLM_sub,
    sub_sub_sub_cancel_right, ← map_sub]
  exact ((policyJacobianCLM P γ π).le_opNorm (V₁ - V₂)).trans
    (mul_le_mul_of_nonneg_right (norm_policyJacobianCLM_le P hγ₀ π) (norm_nonneg _))

/-- Global $(1 + \gamma)$-Lipschitz bound for the Bellman residual function:
$\|r(V_1) - r(V_2)\|_\infty \le (1 + \gamma) \|V_1 - V_2\|_\infty$ for all $V_1, V_2 \in
\mathbb{R}^S$. -/
theorem norm_bellmanResidual_sub_le (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (V₁ V₂ : S → ℝ) :
    ‖bellmanResidual P g adm γ V₁ - bellmanResidual P g adm γ V₂‖ ≤ (1 + γ) * ‖V₁ - V₂‖ := by
  rw [bellmanResidual_def, bellmanResidual_def]
  calc
    ‖(V₁ - bellmanOp P g adm γ V₁) - (V₂ - bellmanOp P g adm γ V₂)‖
      = ‖(V₁ - V₂) - (bellmanOp P g adm γ V₁ - bellmanOp P g adm γ V₂)‖ := by abel_nf
    _ ≤ ‖V₁ - V₂‖ + ‖bellmanOp P g adm γ V₁ - bellmanOp P g adm γ V₂‖ := norm_sub_le _ _
    _ ≤ ‖V₁ - V₂‖ + γ * ‖V₁ - V₂‖ := add_le_add le_rfl (norm_bellmanOp_sub_le P g hadm hγ₀ V₁ V₂)
    _ = (1 + γ) * ‖V₁ - V₂‖ := by ring

/-- `LipschitzWith` packaging of `norm_bellmanResidual_sub_le` with constant $1 + \gamma$. -/
theorem lipschitzWith_bellmanResidual (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) (bellmanResidual P g adm γ) := by
  refine LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_
  change dist (bellmanResidual P g adm γ V₁) (bellmanResidual P g adm γ V₂) ≤
    (1 + γ) * dist V₁ V₂
  simpa only [dist_eq_norm] using norm_bellmanResidual_sub_le P g hadm hγ₀ V₁ V₂

/-- Continuity of `bellmanResidual P g adm γ` when all allowed action sets are nonempty and
$\gamma \ge 0$. -/
theorem continuous_bellmanResidual (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Continuous (bellmanResidual P g adm γ) :=
  (lipschitzWith_bellmanResidual P g hadm hγ₀).continuous

end LipschitzBellmanResidual

/-! ### 2. Neumann Series and Inverse $\ell_\infty$-Norm Bound (Lemma 3) -/

section InverseNormBound
variable {S A : Type*} [Fintype S]

section MatrixInverseBound
variable [DecidableEq S]

private lemma norm_smul_policyMatrix_lt_one (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    ‖γ • policyMatrix P π‖ < 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg γ) (linfty_opNorm_policyMatrix_le_one P π)).trans_lt hγ

/-- Summability of the Neumann series $\sum_{k=0}^\infty (\gamma P^\pi)^k$ in `Matrix S S ℝ` when
$\|\gamma\| < 1$. -/
theorem summable_pow_smul_policyMatrix (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) :
    Summable (fun k : ℕ ↦ (γ • policyMatrix P π) ^ k) :=
  summable_geometric_of_norm_lt_one (norm_smul_policyMatrix_lt_one P hγ π)

/-- Neumann geometric series identity $(I - \gamma P^\pi)^{-1} = \sum_{k=0}^\infty (\gamma P^\pi)^k$
for $\|\gamma\| < 1$. -/
theorem inv_policyJacobianMatrix_eq_tsum (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A) :
    (policyJacobianMatrix P γ π)⁻¹ = ∑' k : ℕ, (γ • policyMatrix P π) ^ k := by
  rw [policyJacobianMatrix_def]
  exact Matrix.inv_eq_right_inv (Units.oneSub (γ • policyMatrix P π)
    (norm_smul_policyMatrix_lt_one P hγ π)).val_inv

/-- General inverse $\ell_\infty$ operator-norm bound
$\|(I - \gamma P^\pi)^{-1}\|_\infty \le (1 - \|\gamma\|)^{-1}$ for $\|\gamma\| < 1$. -/
theorem linfty_opNorm_inv_policyJacobianMatrix_le_norm (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    ‖(policyJacobianMatrix P γ π)⁻¹‖ ≤ 1 / (1 - ‖γ‖) := by
  rw [inv_policyJacobianMatrix_eq_tsum P hγ π]
  have hterm : ∀ k : ℕ, ‖(γ • policyMatrix P π) ^ k‖ ≤ ‖γ‖ ^ k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact norm_one_matrix_le_one
    | succ k ih =>
      rw [pow_succ', pow_succ']
      calc
        ‖(γ • policyMatrix P π) * (γ • policyMatrix P π) ^ k‖
          ≤ ‖γ • policyMatrix P π‖ * ‖(γ • policyMatrix P π) ^ k‖ := norm_mul_le _ _
        _ ≤ ‖γ‖ * ‖γ‖ ^ k := by
            refine mul_le_mul ?_ ih (norm_nonneg _) (norm_nonneg γ)
            rw [norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg γ) (linfty_opNorm_policyMatrix_le_one P π)
  have hsum_geom : Summable (fun k : ℕ ↦ ‖γ‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg γ) hγ
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(γ • policyMatrix P π) ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_geom
  calc
    ‖∑' k : ℕ, (γ • policyMatrix P π) ^ k‖
      ≤ ∑' k : ℕ, ‖(γ • policyMatrix P π) ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖γ‖ ^ k := hsum_norm.tsum_le_tsum hterm hsum_geom
    _ = (1 - ‖γ‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg γ) hγ
    _ = 1 / (1 - ‖γ‖) := (one_div _).symm

/-- Induced $\ell_\infty$ operator-norm bound
$\|(I - \gamma P^\pi)^{-1}\|_\infty \le \frac{1}{1 - \gamma}$ for $\gamma \in [0, 1)$. -/
theorem linfty_opNorm_inv_policyJacobianMatrix_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → A) :
    ‖(policyJacobianMatrix P γ π)⁻¹‖ ≤ 1 / (1 - γ) := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  simpa only [Real.norm_of_nonneg hγ₀] using
    linfty_opNorm_inv_policyJacobianMatrix_le_norm P hγ π

/-- Sharpness of $\frac{1}{1 - \gamma}$: on any nonempty state space with $\gamma \in [0, 1)$,
$\|(I - \gamma P^\pi)^{-1}\|_\infty = \frac{1}{1 - \gamma}$. -/
theorem linfty_opNorm_inv_policyJacobianMatrix_eq [Nonempty S] (P : S → A → PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) :
    ‖(policyJacobianMatrix P γ π)⁻¹‖ = 1 / (1 - γ) := by
  apply le_antisymm (linfty_opNorm_inv_policyJacobianMatrix_le P hγ₀ hγ₁ π)
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  let ones : S → ℝ := Function.const S 1
  have hones_norm : ‖ones‖ = 1 := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ by simp [ones]) ?_
    exact (by simp [ones] : (1 : ℝ) ≤ ‖ones s₀‖).trans (norm_le_pi_norm ones s₀)
  have hJ_ones : policyJacobianMatrix P γ π *ᵥ ones = Function.const S (1 - γ) := by
    rw [← policyJacobianCLM_apply_eq_mulVec, policyJacobianCLM_apply, policyMatrix_mulVec_const]
    ext s
    simp [ones, sub_eq_add_neg]
  have hinv_ones :
      (policyJacobianMatrix P γ π)⁻¹ *ᵥ Function.const S (1 - γ) = ones := by
    rw [← hJ_ones, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_policyJacobianMatrix P hγ π), Matrix.one_mulVec]
  have hconst_norm : ‖Function.const S (1 - γ)‖ = 1 - γ := by
    have heq : Function.const S (1 - γ) = (1 - γ) • ones := by ext; simp [ones]
    rw [heq, norm_smul, Real.norm_of_nonneg hpos.le, hones_norm, mul_one]
  have hmul := Matrix.linfty_opNorm_mulVec (policyJacobianMatrix P γ π)⁻¹
    (Function.const S (1 - γ))
  rw [hinv_ones, hones_norm, hconst_norm] at hmul
  exact (div_le_iff₀ hpos).mpr hmul

/-- Vector $\ell_\infty$ bound $\|(I - \gamma P^\pi)^{-1} w\|_\infty \le
\frac{1}{1 - \gamma} \|w\|_\infty$ for $\gamma \in [0, 1)$. -/
theorem norm_inv_policyJacobianMatrix_mulVec_le (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → A) (w : S → ℝ) :
    ‖(policyJacobianMatrix P γ π)⁻¹ *ᵥ w‖ ≤ (1 / (1 - γ)) * ‖w‖ :=
  (Matrix.linfty_opNorm_mulVec _ w).trans
    (mul_le_mul_of_nonneg_right (linfty_opNorm_inv_policyJacobianMatrix_le P hγ₀ hγ₁ π)
      (norm_nonneg w))

end MatrixInverseBound

/-- Operator-level inverse stability bound: for $\|\gamma\| < 1$ and any $v \in \mathbb{R}^S$,
$\|v\|_\infty \le \frac{1}{1 - \|\gamma\|} \|J^\pi v\|_\infty$. -/
theorem norm_le_div_one_sub_mul_norm_policyJacobianCLM (P : S → A → PMF S) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) (v : S → ℝ) :
    ‖v‖ ≤ (1 / (1 - ‖γ‖)) * ‖policyJacobianCLM P γ π v‖ := by
  classical
  have hv : v = (policyJacobianMatrix P γ π)⁻¹ *ᵥ (policyJacobianCLM P γ π v) := by
    rw [policyJacobianCLM_apply_eq_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_policyJacobianMatrix P hγ π), Matrix.one_mulVec]
  conv_lhs => rw [hv]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (linfty_opNorm_inv_policyJacobianMatrix_le_norm P hγ π)
      (norm_nonneg _))

/-- Operator-level coercivity bound $(1 - \gamma) \|v\|_\infty \le \|J^\pi v\|_\infty$ and
inverse bound $\|v\|_\infty \le \frac{1}{1 - \gamma} \|J^\pi v\|_\infty$ for $\gamma \in [0, 1)$. -/
theorem norm_sub_le_of_norm_policyJacobianCLM (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → A) (v : S → ℝ) :
    ‖v‖ ≤ (1 / (1 - γ)) * ‖policyJacobianCLM P γ π v‖ := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  simpa only [Real.norm_of_nonneg hγ₀] using
    norm_le_div_one_sub_mul_norm_policyJacobianCLM P hγ π v

end InverseNormBound

/-! ### 3. Non-Spurious Greedy Policies, Clarke Jacobian, CD-Regularity, and Semismoothness -/

section NonsmoothRegularity
variable {S A : Type*} [Fintype S]

/-- Active polyhedral region $\{V \in \mathbb{R}^S \mid \text{`π` is greedy at `V`}\}$ associated
with a stationary policy $\pi$. -/
def greedyRegion (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ) (π : S → A) :
    Set (S → ℝ) :=
  {V | IsGreedyPolicy P g adm γ V π}

/-- Definitional unfolding of `greedyRegion`. -/
lemma greedyRegion_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (π : S → A) :
    greedyRegion P g adm γ π = {V | IsGreedyPolicy P g adm γ V π} := (rfl)

@[simp, grind =]
lemma mem_greedyRegion_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ}
    {π : S → A} {V : S → ℝ} :
    V ∈ greedyRegion P g adm γ π ↔ IsGreedyPolicy P g adm γ V π := Iff.rfl

/-- For every admissible policy $\pi \in \Pi$, `greedyRegion` coincides with the set of vectors
where `bellmanResidual` agrees with `policyResidual` for $\pi$. -/
theorem greedyRegion_eq_setOf_bellmanResidual_eq (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) (γ : ℝ) {π : S → A} (hπ : π ∈ policySet adm) :
    greedyRegion P g adm γ π =
      {W : S → ℝ | bellmanResidual P g adm γ W = policyResidual P g γ π W} := by
  ext W
  simp only [mem_greedyRegion_iff, Set.mem_ofPred_eq, isGreedyPolicy_iff_policyBellmanOp_eq, hπ,
    true_and, bellmanResidual_def, policyResidual_def]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext s
  have hs := congr_fun h s
  simp only [Pi.sub_apply] at hs
  linarith

/-- For every policy $\pi$, `greedyRegion P g adm γ π` is closed in `S → ℝ`. -/
theorem isClosed_greedyRegion (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (π : S → A) :
    IsClosed (greedyRegion P g adm γ π) := by
  have heq : greedyRegion P g adm γ π =
      {V | π ∈ policySet adm} ∩
        ⋂ s : S, ⋂ a ∈ adm s,
          {V | actionBellmanVal P g γ V s (π s) ≤ actionBellmanVal P g γ V s a} := by
    ext V
    simp [greedyRegion_def, isGreedyPolicy_iff]
  rw [heq]
  refine isClosed_const.inter (isClosed_iInter fun s ↦ isClosed_biInter fun a _ ↦ ?_)
  have hcont : ∀ b : A, Continuous (fun V : S → ℝ ↦ actionBellmanVal P g γ V s b) := fun b ↦ by
    simp_rw [actionBellmanVal_def]
    fun_prop
  exact isClosed_le (hcont (π s)) (hcont a)

/-- For every policy $\pi$, `greedyRegion P g adm γ π` is convex in `S → ℝ`. -/
theorem convex_greedyRegion (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (π : S → A) :
    Convex ℝ (greedyRegion P g adm γ π) := by
  intro V₁ hV₁ V₂ hV₂ c₁ c₂ hc₁ hc₂ hsum
  simp only [mem_greedyRegion_iff, isGreedyPolicy_iff] at hV₁ hV₂ ⊢
  refine ⟨hV₁.1, fun s a ha ↦ ?_⟩
  have haff : ∀ b : A, actionBellmanVal P g γ (c₁ • V₁ + c₂ • V₂) s b =
      c₁ * actionBellmanVal P g γ V₁ s b + c₂ * actionBellmanVal P g γ V₂ s b := fun b ↦ by
    simp only [actionBellmanVal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (∑ s' : S, (P s b s').toReal * (c₁ * V₁ s' + c₂ * V₂ s')) =
        c₁ * (∑ s' : S, (P s b s').toReal * V₁ s') +
          c₂ * (∑ s' : S, (P s b s').toReal * V₂ s') := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hlin]
    linear_combination (-(g s b)) * hsum
  rw [haff (π s), haff a]
  exact add_le_add (mul_le_mul_of_nonneg_left (hV₁.2 s a ha) hc₁)
    (mul_le_mul_of_nonneg_left (hV₂.2 s a ha) hc₂)

/-- The active regions `greedyRegion P g adm γ π` across $\pi \in \Pi$ cover all of `S → ℝ`
whenever every state has a nonempty allowed action set. -/
theorem biUnion_greedyRegion_eq_univ (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) :
    (⋃ π ∈ policySet adm, greedyRegion P g adm γ π) = Set.univ := by
  ext V
  simp only [mem_iUnion, exists_prop, mem_univ, iff_true, mem_greedyRegion_iff]
  exact ⟨greedyPolicy P g adm hadm γ V, greedyPolicy_mem_policySet P g adm hadm γ V,
    isGreedyPolicy_greedyPolicy P g adm hadm γ V⟩

/-- Non-spurious greedy policy at $V \in \mathbb{R}^S$ (Gargiani et al. 2022, Definition 3.2):
$\pi$ is greedy with respect to $V$ and the set $\{W \in \mathbb{R}^S \mid r(W) = r_\pi(W)\}$ has
nonempty interior. -/
def IsNonSpuriousGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) (π : S → A) : Prop :=
  IsGreedyPolicy P g adm γ V π ∧
    (interior {W : S → ℝ | bellmanResidual P g adm γ W = policyResidual P g γ π W}).Nonempty

/-- Definitional unfolding of `IsNonSpuriousGreedyPolicy`. -/
lemma isNonSpuriousGreedyPolicy_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (γ : ℝ) (V : S → ℝ) (π : S → A) :
    IsNonSpuriousGreedyPolicy P g adm γ V π =
      (IsGreedyPolicy P g adm γ V π ∧
        (interior {W : S → ℝ | bellmanResidual P g adm γ W = policyResidual P g γ π W}).Nonempty) :=
  (rfl)

@[simp, grind =]
lemma isNonSpuriousGreedyPolicy_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} {V : S → ℝ} {π : S → A} :
    IsNonSpuriousGreedyPolicy P g adm γ V π ↔
      IsGreedyPolicy P g adm γ V π ∧
        (interior {W : S → ℝ | bellmanResidual P g adm γ W = policyResidual P g γ π W}).Nonempty :=
  Iff.rfl

/-- Every `IsNonSpuriousGreedyPolicy` is greedy (`IsGreedyPolicy`). -/
lemma IsNonSpuriousGreedyPolicy.isGreedyPolicy {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V : S → ℝ} {π : S → A}
    (h : IsNonSpuriousGreedyPolicy P g adm γ V π) :
    IsGreedyPolicy P g adm γ V π := h.1

/-- Existence of a non-spurious greedy policy at every cost vector $V \in \mathbb{R}^S$ when all
allowed action sets are nonempty: because `policySet adm` is finite and `S → ℝ` is a Baire space,
the closed active regions with nonempty interior cover `S → ℝ`. -/
theorem exists_isNonSpuriousGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    ∃ π, IsNonSpuriousGreedyPolicy P g adm γ V π := by
  let S_bad : Set (S → A) := {π ∈ policySet adm | interior (greedyRegion P g adm γ π) = ∅}
  have hbad_fin : S_bad.Finite := (finite_policySet adm).subset fun _ h ↦ h.1
  have hbad_closed : ∀ π ∈ S_bad, IsClosed (greedyRegion P g adm γ π) :=
    fun π _ ↦ isClosed_greedyRegion P g adm γ π
  have hbad_nwd : ∀ π ∈ S_bad, IsNowhereDense (greedyRegion P g adm γ π) := fun π hπ ↦ by
    change interior (closure (greedyRegion P g adm γ π)) = ∅
    rw [(isClosed_greedyRegion P g adm γ π).closure_eq]
    exact hπ.2
  have hint_bad : interior (⋃ π ∈ S_bad, greedyRegion P g adm γ π) = ∅ :=
    interior_biUnion_of_isClosed hbad_closed hbad_fin.countable hbad_nwd
  let U_good : Set (S → ℝ) :=
    ⋃ π ∈ {π ∈ policySet adm | (interior (greedyRegion P g adm γ π)).Nonempty},
      greedyRegion P g adm γ π
  have hgood_fin : {π ∈ policySet adm | (interior (greedyRegion P g adm γ π)).Nonempty}.Finite :=
    (finite_policySet adm).subset fun _ h ↦ h.1
  have hgood_closed : IsClosed U_good :=
    hgood_fin.isClosed_biUnion fun π _ ↦ isClosed_greedyRegion P g adm γ π
  have hU_eq_univ : U_good = Set.univ := by
    apply eq_univ_of_forall fun W ↦ ?_
    by_contra hW
    have hopen : IsOpen U_goodᶜ := hgood_closed.isOpen_compl
    have hsub : U_goodᶜ ⊆ ⋃ π ∈ S_bad, greedyRegion P g adm γ π := by
      intro Z hZ
      obtain ⟨π, hπ_adm, hπ_Z⟩ :=
        mem_iUnion₂.1 (biUnion_greedyRegion_eq_univ P g hadm γ ▸ mem_univ Z)
      refine mem_iUnion₂.2 ⟨π, ⟨hπ_adm, ?_⟩, hπ_Z⟩
      exact Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        hZ (mem_iUnion₂.2 ⟨π, ⟨hπ_adm, hne⟩, hπ_Z⟩)
    have hmem_int : W ∈ interior (⋃ π ∈ S_bad, greedyRegion P g adm γ π) :=
      interior_maximal hsub hopen hW
    rw [hint_bad] at hmem_int
    exact hmem_int
  have hV_good : V ∈ U_good := hU_eq_univ ▸ mem_univ V
  obtain ⟨π, ⟨hπ_adm, hπ_int⟩, hπ_V⟩ := mem_iUnion₂.1 hV_good
  rw [greedyRegion_eq_setOf_bellmanResidual_eq P g adm γ hπ_adm] at hπ_int
  exact ⟨π, hπ_V, hπ_int⟩

/-- Canonical selector extracting a non-spurious greedy policy at every $V \in \mathbb{R}^S$. -/
def nonSpuriousGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) : S → A :=
  (exists_isNonSpuriousGreedyPolicy P g hadm γ V).choose

/-- Definitional unfolding of `nonSpuriousGreedyPolicy`. -/
lemma nonSpuriousGreedyPolicy_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    nonSpuriousGreedyPolicy P g adm hadm γ V =
      (exists_isNonSpuriousGreedyPolicy P g hadm γ V).choose := (rfl)

/-- `nonSpuriousGreedyPolicy` always satisfies `IsNonSpuriousGreedyPolicy`. -/
theorem isNonSpuriousGreedyPolicy_nonSpuriousGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    IsNonSpuriousGreedyPolicy P g adm γ V (nonSpuriousGreedyPolicy P g adm hadm γ V) :=
  (exists_isNonSpuriousGreedyPolicy P g hadm γ V).choose_spec

/-- `nonSpuriousGreedyPolicy` always satisfies `IsGreedyPolicy`. -/
theorem isGreedyPolicy_nonSpuriousGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ)
    (adm : S → Finset A) (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    IsGreedyPolicy P g adm γ V (nonSpuriousGreedyPolicy P g adm hadm γ V) :=
  (isNonSpuriousGreedyPolicy_nonSpuriousGreedyPolicy P g adm hadm γ V).isGreedyPolicy

/-- If $\pi$ is a non-spurious greedy policy at $V$, then $J^\pi = I - \gamma P^\pi$ belongs to
the Bouligand limiting Jacobian `VariationalAnalysis.bouligandJacobian` of `bellmanResidual` at
$V$. -/
theorem IsNonSpuriousGreedyPolicy.mem_bouligandJacobian {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V : S → ℝ} {π : S → A}
    (h : IsNonSpuriousGreedyPolicy P g adm γ V π) :
    policyJacobianCLM P γ π ∈
      VariationalAnalysis.bouligandJacobian (bellmanResidual P g adm γ) V := by
  obtain ⟨hπ, W₀, hW₀⟩ := h
  rw [← greedyRegion_eq_setOf_bellmanResidual_eq P g adm γ hπ.mem_policySet] at hW₀
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let u : ℕ → S → ℝ := fun n ↦ (1 - t n) • V + t n • W₀
  have ht0 : ∀ n, 0 < t n := fun n ↦ by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  have hu_int : ∀ n, u n ∈ interior (greedyRegion P g adm γ π) := fun n ↦
    (convex_greedyRegion P g adm γ π).combo_self_interior_mem_interior hπ hW₀
      (sub_nonneg.mpr (ht1 n)) (ht0 n) (sub_add_cancel _ _)
  have hu_fderiv : ∀ n, HasFDerivAt (bellmanResidual P g adm γ) (policyJacobianCLM P γ π) (u n) :=
    fun n ↦ by
      have haff : HasFDerivAt (policyResidual P g γ π) (policyJacobianCLM P γ π) (u n) := by
        have heq : policyResidual P g γ π = fun W ↦ policyJacobianCLM P γ π W - policyCostVec g π :=
          funext (policyResidual_eq_policyJacobianCLM_sub P g γ π)
        rw [heq]
        exact ((policyJacobianCLM P γ π).hasFDerivAt).sub_const (policyCostVec g π)
      refine haff.congr_of_eventuallyEq ?_
      refine Filter.mem_of_superset (isOpen_interior.mem_nhds (hu_int n)) fun W hW ↦ ?_
      exact bellmanResidual_eq_policyResidual_of_isGreedyPolicy (interior_subset hW)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_lim : Tendsto u atTop (𝓝 V) := by
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul_const V).add
      (ht_lim.smul_const W₀)
    simpa [u] using hlim
  refine ⟨u, hu_lim, fun n ↦ (hu_fderiv n).differentiableAt, ?_⟩
  exact tendsto_const_nhds.congr fun n ↦ ((hu_fderiv n).fderiv).symm

/-- If $\pi$ is a non-spurious greedy policy at $V$, then $J^\pi = I - \gamma P^\pi$ belongs to
Clarke's generalized Jacobian `VariationalAnalysis.clarkeJacobian` of `bellmanResidual` at $V$. -/
theorem IsNonSpuriousGreedyPolicy.mem_clarkeJacobian {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V : S → ℝ} {π : S → A}
    (h : IsNonSpuriousGreedyPolicy P g adm γ V π) :
    policyJacobianCLM P γ π ∈
      VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) V :=
  VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ V h.mem_bouligandJacobian

/-- Inclusion of Clarke's generalized Jacobian of `bellmanResidual` at $V$ in the convex hull of
active greedy policy Jacobians $\{J^\pi \mid \text{`π` is greedy at `V`}\}$. -/
theorem clarkeJacobian_bellmanResidual_subset_convexHull (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) V ⊆
      convexHull ℝ {T : (S → ℝ) →L[ℝ] (S → ℝ) |
        ∃ π, IsGreedyPolicy P g adm γ V π ∧ policyJacobianCLM P γ π = T} := by
  have : Finite (policySet adm) := (finite_policySet adm).to_subtype
  have hcov : (⋃ i : policySet adm, greedyRegion P g adm γ i.1) = Set.univ := by
    ext W
    simp only [mem_iUnion, mem_univ, iff_true, mem_greedyRegion_iff]
    exact ⟨⟨greedyPolicy P g adm hadm γ W, greedyPolicy_mem_policySet P g adm hadm γ W⟩,
      isGreedyPolicy_greedyPolicy P g adm hadm γ W⟩
  refine (Optimization.clarkeJacobian_subset_piecewiseAffine
    (fun i : policySet adm ↦ isClosed_greedyRegion P g adm γ i.1) hcov
    (fun i : policySet adm ↦ policyJacobianCLM P γ i.1)
    (fun i : policySet adm ↦ -policyCostVec g i.1)
    (fun i W hW ↦ by
      rw [bellmanResidual_eq_policyResidual_of_isGreedyPolicy hW,
        policyResidual_eq_policyJacobianCLM_sub, sub_eq_add_neg]) V).trans ?_
  refine convexHull_mono ?_
  rintro T ⟨i, hi, rfl⟩
  exact ⟨i.1, hi, rfl⟩

/-- Global CD-regularity of `bellmanResidual` when $\|\gamma\| < 1$: every operator in
`VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ) V` is bijective (nonsingular). -/
theorem hasMaximalRankClarkeJacobian_bellmanResidual (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ : ‖γ‖ < 1) (V : S → ℝ) :
    VariationalAnalysis.HasMaximalRankClarkeJacobian (bellmanResidual P g adm γ) V := by
  have hsub := clarkeJacobian_bellmanResidual_subset_convexHull P g hadm γ V
  have hC_sub : convexHull ℝ {T : (S → ℝ) →L[ℝ] (S → ℝ) |
      ∃ π, IsGreedyPolicy P g adm γ V π ∧ policyJacobianCLM P γ π = T} ⊆
      {M : (S → ℝ) →L[ℝ] (S → ℝ) | ‖ContinuousLinearMap.id ℝ (S → ℝ) - M‖ ≤ ‖γ‖} := by
    refine convexHull_min ?_ ?_
    · rintro T ⟨π, -, rfl⟩
      rw [Set.mem_ofPred_eq, policyJacobianCLM_def, sub_sub_cancel, norm_smul]
      refine mul_le_of_le_one_right (norm_nonneg γ) ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      exact norm_policyMatrix_mulVec_le P π v
    · intro M₁ hM₁ M₂ hM₂ a b ha hb hab
      rw [Set.mem_ofPred_eq] at hM₁ hM₂ ⊢
      have heq : ContinuousLinearMap.id ℝ (S → ℝ) - (a • M₁ + b • M₂) =
          a • (ContinuousLinearMap.id ℝ (S → ℝ) - M₁) +
            b • (ContinuousLinearMap.id ℝ (S → ℝ) - M₂) := by
        calc
          ContinuousLinearMap.id ℝ (S → ℝ) - (a • M₁ + b • M₂)
            = (a + b) • ContinuousLinearMap.id ℝ (S → ℝ) - (a • M₁ + b • M₂) := by
                rw [hab, one_smul]
          _ = a • (ContinuousLinearMap.id ℝ (S → ℝ) - M₁) +
                b • (ContinuousLinearMap.id ℝ (S → ℝ) - M₂) := by
                rw [add_smul, smul_sub, smul_sub]
                abel
      rw [heq]
      calc
        ‖a • (ContinuousLinearMap.id ℝ (S → ℝ) - M₁) +
            b • (ContinuousLinearMap.id ℝ (S → ℝ) - M₂)‖
          ≤ ‖a • (ContinuousLinearMap.id ℝ (S → ℝ) - M₁)‖ +
              ‖b • (ContinuousLinearMap.id ℝ (S → ℝ) - M₂)‖ := norm_add_le _ _
        _ = a * ‖ContinuousLinearMap.id ℝ (S → ℝ) - M₁‖ +
              b * ‖ContinuousLinearMap.id ℝ (S → ℝ) - M₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * ‖γ‖ + b * ‖γ‖ := add_le_add (mul_le_mul_of_nonneg_left hM₁ ha)
              (mul_le_mul_of_nonneg_left hM₂ hb)
        _ = ‖γ‖ := by linear_combination ‖γ‖ * hab
  rw [VariationalAnalysis.hasMaximalRankClarkeJacobian_iff_forall_injective rfl]
  intro M hM u w huw
  have hpert : ‖ContinuousLinearMap.id ℝ (S → ℝ) - M‖ ≤ ‖γ‖ := hC_sub (hsub hM)
  have h0 : M (u - w) = 0 := by rw [map_sub, huw, sub_self]
  have hle : ‖u - w‖ ≤ ‖γ‖ * ‖u - w‖ := by
    calc
      ‖u - w‖ = ‖(ContinuousLinearMap.id ℝ (S → ℝ) - M) (u - w)‖ := by simp [h0]
      _ ≤ ‖ContinuousLinearMap.id ℝ (S → ℝ) - M‖ * ‖u - w‖ :=
        (ContinuousLinearMap.id ℝ (S → ℝ) - M).le_opNorm (u - w)
      _ ≤ ‖γ‖ * ‖u - w‖ := mul_le_mul_of_nonneg_right hpert (norm_nonneg _)
  have hpos : 0 < 1 - ‖γ‖ := sub_pos.mpr hγ
  have hnorm0 : ‖u - w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - w)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Global strong semismoothness of `bellmanResidual` at every cost vector $V \in \mathbb{R}^S$
with respect to Clarke's generalized Jacobian when $\gamma \ge 0$ and all allowed action sets are
nonempty. -/
theorem isStronglySemismoothWrtAt_bellmanResidual (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (V : S → ℝ) :
    Optimization.IsStronglySemismoothWrtAt (bellmanResidual P g adm γ)
      (VariationalAnalysis.clarkeJacobian (bellmanResidual P g adm γ)) V := by
  have : Finite (policySet adm) := (finite_policySet adm).to_subtype
  have hcov : (⋃ i : policySet adm, greedyRegion P g adm γ i.1) = Set.univ := by
    ext W
    simp only [mem_iUnion, mem_univ, iff_true, mem_greedyRegion_iff]
    exact ⟨⟨greedyPolicy P g adm hadm γ W, greedyPolicy_mem_policySet P g adm hadm γ W⟩,
      isGreedyPolicy_greedyPolicy P g adm hadm γ W⟩
  exact Optimization.isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    (continuous_bellmanResidual P g hadm hγ₀)
    (fun i : policySet adm ↦ isClosed_greedyRegion P g adm γ i.1)
    (fun i : policySet adm ↦ convex_greedyRegion P g adm γ i.1)
    hcov (fun i : policySet adm ↦ policyJacobianCLM P γ i.1)
    (fun i : policySet adm ↦ -policyCostVec g i.1)
    (fun i W hW ↦ by
      rw [bellmanResidual_eq_policyResidual_of_isGreedyPolicy hW,
        policyResidual_eq_policyJacobianCLM_sub, sub_eq_add_neg])
    V

end NonsmoothRegularity

end Papers.arxiv_2211_04299

end
end
