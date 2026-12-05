module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PlanarDetPerturbation
public import Papers.arxiv_2211_10857.LocalDifferentiability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Monoid

/-!
# Adapted Contraction Ball, Subsolution Intersection, and Taylor Remainder Bounds

Formalization of Lemma `\ref{map}` (i)–(ii), (iv), Proposition `\ref{le2}`, and
Lemma `\ref{lemain}` from Section 4 of *Restarted Nonnegativity Preserving Tensor Splitting
Methods via Relaxed Anderson Acceleration for Solving Multilinear Systems* (`arXiv:2211.10857`):

- Adapted $\mathbf{x}^*$-weighted $\ell_\infty$ norm `Matrix.weightedInfNorm xStar` (reused from
  `PaperLib.Analysis.Matrix.PlanarDetPerturbation`) and norm equivalence with the standard
  norm on $\mathbb{R}^n$ (`weightedInfNorm_equiv_piNorm`).
- Strict contractivity of $\nabla g_{\mathcal{E}}(\mathbf{x}^*)$ in `Matrix.weightedInfNorm xStar`
  (`tsmStepJacMat_at_sol_contraction`) and existence of a closed ball $\mathbb{U}_\delta$ on
  which $g_{\mathcal{E}}$ is a self-mapping $c$-contraction ($c \in [0, 1)$) and
  $\nabla f_{\mathcal{E}}$ is $\gamma$-Lipschitz (`exists_adapted_contraction_ball`,
  Lemma `\ref{map}` (i), (ii), (iv)).
- Nonemptiness of $(\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap
  (\mathbb{U}_\delta \setminus \{\mathbf{x}^*\})$ where
  $\mathbb{I} = \{\mathbf{x} \in \mathbb{R}_{++}^n \mid \mathbf{0} < \mathcal{A}\mathbf{x}^{l-1}
  \le \mathbf{b}\}$ (`exists_subsolution_in_ball_ne_sol`, Proposition `\ref{le2}`).
- Quadratic Taylor remainder bound $\|f_{\mathcal{E}}(\mathbf{x}) -
  Df_{\mathcal{E}}(\mathbf{x}^*)(\mathbf{x} - \mathbf{x}^*)\|_{\mathbf{x}^*,\infty} \le
  \frac{\gamma}{2} \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}^2$ and bi-Lipschitz
  residual bounds $(1 - c)\|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty} \le
  \|f_{\mathcal{E}}(\mathbf{x})\|_{\mathbf{x}^*,\infty} \le
  (1 + c)\|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}$
  (`tsmResidual_taylor_remainder_le`, `tsmResidual_bilipschitz_bounds`, Lemma `\ref{lemain}`).

## Source correspondence

- Lemma `\label{map}` (i), (ii), (iv) (`anderson.tex`, Section 4):
  `Matrix.weightedInfNorm`, `tsmStepJacMat_at_sol_contraction`, `exists_adapted_contraction_ball`.
- Proposition `\label{le2}` (`anderson.tex`, Section 4):
  `exists_subsolution_in_ball_ne_sol`.
- Lemma `\label{lemain}` (`anderson.tex`, Section 4):
  `tsmResidual_taylor_remainder_le`, `tsmResidual_bilipschitz_bounds`.
  (Note: Lemma `\ref{map}` (i)–(ii) is formalized in the $\mathbf{x}^*$-weighted $\ell_\infty$ norm
  `Matrix.weightedInfNorm xStar`; see `README.md#formalization-notes` and `Examples.lean`.)
-/

@[expose] public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix Topology
open Filter Hypermatrix
open Matrix (weightedInfNorm weightedInfNorm_def weightedInfNorm_nonneg weightedInfNorm_le_iff
  abs_div_le_weightedInfNorm abs_le_weightedInfNorm_mul weightedInfNorm_zero weightedInfNorm_neg
  weightedInfNorm_smul weightedInfNorm_add_le weightedInfNorm_eq_zero_iff)

/-! ### 1. Adapted x*-weighted norm and Jacobian spectral contraction -/

section WeightedNorm

/-- Bridge between `Matrix.weightedInfNorm xStar v` and the standard sup norm on
$\mathrm{Fin}\,n \to \mathbb{R}$ applied to $i \mapsto v_i / x_i^*$. -/
private lemma weightedInfNorm_eq_piNorm {n : ℕ} (xStar v : Fin n → ℝ) :
    weightedInfNorm xStar v = ‖fun i : Fin n ↦ v i / xStar i‖ := by
  rw [weightedInfNorm_def, Pi.norm_def]

/-- Coordinate scaling linear equivalence $\Phi_{\mathbf{x}^*}(v)_i = v_i / x_i^*$. -/
noncomputable def weightScaleEquiv {n : ℕ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ posOrthant (Fin n)) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := v i / xStar i
  invFun w i := w i * xStar i
  map_add' u v := funext fun i ↦ add_div (u i) (v i) (xStar i)
  map_smul' c v := funext fun i ↦ by simp [mul_div_assoc]
  left_inv v := funext fun i ↦ div_mul_cancel₀ (v i) (hxStar i).ne'
  right_inv w := funext fun i ↦ mul_div_cancel_right₀ (w i) (hxStar i).ne'

/-- Reverse-triangle inequality for `Matrix.weightedInfNorm`. -/
lemma weightedInfNorm_sub_weightedInfNorm_le {n : ℕ} (xStar u v : Fin n → ℝ) :
    weightedInfNorm xStar u - weightedInfNorm xStar v ≤ weightedInfNorm xStar (u - v) := by
  have heq : (fun i : Fin n ↦ (u - v) i / xStar i) =
      (fun i : Fin n ↦ u i / xStar i) - (fun i : Fin n ↦ v i / xStar i) :=
    funext fun i ↦ sub_div (u i) (v i) (xStar i)
  rw [weightedInfNorm_eq_piNorm, weightedInfNorm_eq_piNorm, weightedInfNorm_eq_piNorm, heq]
  exact norm_sub_norm_le _ _

/-- Symmetry `Matrix.weightedInfNorm xStar (u - v) = Matrix.weightedInfNorm xStar (v - u)`. -/
lemma weightedInfNorm_sub_comm {n : ℕ} (xStar u v : Fin n → ℝ) :
    weightedInfNorm xStar (u - v) = weightedInfNorm xStar (v - u) := by
  have heq : (fun i : Fin n ↦ (u - v) i / xStar i) =
      -((fun i : Fin n ↦ (v - u) i / xStar i)) :=
    funext fun i ↦ by simp only [Pi.sub_apply, Pi.neg_apply]; ring
  rw [weightedInfNorm_eq_piNorm, weightedInfNorm_eq_piNorm, heq, norm_neg]

/-- Two-sided norm equivalence between `Matrix.weightedInfNorm xStar` and the standard sup norm on
$\mathrm{Fin}\,n \to \mathbb{R}$ when `[NeZero n]` and $\mathbf{x}^* \in \mathbb{R}_{++}^n$. -/
theorem weightedInfNorm_equiv_piNorm {n : ℕ} [NeZero n] {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ posOrthant (Fin n)) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ v : Fin n → ℝ,
        C₁ * ‖v‖ ≤ weightedInfNorm xStar v ∧ weightedInfNorm xStar v ≤ C₂ * ‖v‖ := by
  let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty xStar
  let xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty xStar
  have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hxStar i
  have hxmax_pos : 0 < xmax := lt_of_lt_of_le hxmin_pos
    (le_trans (Finset.inf'_le (f := xStar) (Finset.mem_univ (0 : Fin n)))
      (Finset.le_sup' (f := xStar) (Finset.mem_univ (0 : Fin n))))
  refine ⟨xmax⁻¹, xmin⁻¹, inv_pos.mpr hxmax_pos, inv_pos.mpr hxmin_pos, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hxmax_pos,
      pi_norm_le_iff_of_nonneg (mul_nonneg hxmax_pos.le (weightedInfNorm_nonneg xStar v))]
    intro i
    have hi : |v i| / xStar i ≤ weightedInfNorm xStar v := by
      simpa [Real.norm_eq_abs, abs_div, abs_of_pos (hxStar i)] using
        abs_div_le_weightedInfNorm xStar v i
    have hx_le : xStar i ≤ xmax := Finset.le_sup' xStar (Finset.mem_univ i)
    calc ‖v i‖ = (|v i| / xStar i) * xStar i := by
          rw [Real.norm_eq_abs, div_mul_cancel₀ _ (hxStar i).ne']
      _ ≤ weightedInfNorm xStar v * xmax :=
          mul_le_mul hi hx_le (hxStar i).le (weightedInfNorm_nonneg xStar v)
      _ = xmax * weightedInfNorm xStar v := mul_comm _ _
  · rw [weightedInfNorm_eq_piNorm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hmin_le : xmin ≤ xStar i := Finset.inf'_le xStar (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hxStar i), div_le_iff₀ (hxStar i)]
    calc |v i| ≤ ‖v‖ := norm_le_pi_norm v i
      _ = (xmin⁻¹ * ‖v‖) * xmin := by rw [mul_comm, mul_inv_cancel_left₀ hxmin_pos.ne']
      _ ≤ (xmin⁻¹ * ‖v‖) * xStar i :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)

/-- Induced operator norm bound in `Matrix.weightedInfNorm xStar`: if
$M \in \mathbb{R}^{n \times n}$ satisfies $\sum_j |M_{ij}| x_j^* \le q x_i^*$ for all $i$
($q \ge 0$), then $\|M *ᵥ v\|_{\mathbf{x}^*,\infty} \le q \|v\|_{\mathbf{x}^*,\infty}$ for all
$v$. -/
theorem weightedInfNorm_mulVec_le {n : ℕ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ posOrthant (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hrow : ∀ i : Fin n, (∑ j : Fin n, |M i j| * xStar j) ≤ q * xStar i) (v : Fin n → ℝ) :
    weightedInfNorm xStar (M *ᵥ v) ≤ q * weightedInfNorm xStar v := by
  rw [weightedInfNorm_eq_piNorm,
    pi_norm_le_iff_of_nonneg (mul_nonneg hq (weightedInfNorm_nonneg xStar v))]
  intro i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hxStar i), div_le_iff₀ (hxStar i)]
  have hvi : ∀ j : Fin n, |v j| ≤ weightedInfNorm xStar v * xStar j :=
    abs_le_weightedInfNorm_mul hxStar v
  calc |(M *ᵥ v) i|
      ≤ ∑ j : Fin n, |M i j| * |v j| := by
        simpa [Matrix.mulVec, dotProduct, abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j : Fin n ↦ M i j * v j) Finset.univ
    _ ≤ ∑ j : Fin n, |M i j| * (weightedInfNorm xStar v * xStar j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvi j) (abs_nonneg _)
    _ = weightedInfNorm xStar v * ∑ j : Fin n, |M i j| * xStar j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ weightedInfNorm xStar v * (q * xStar i) :=
        mul_le_mul_of_nonneg_left (hrow i) (weightedInfNorm_nonneg xStar v)
    _ = (q * weightedInfNorm xStar v) * xStar i := by ring

/-- At the positive solution $\mathbf{x}^* \in \mathbb{R}_{++}^n$ of
$\mathcal{A}(\mathbf{x}^*)^{m+1} = \mathbf{b}$, the Jacobian
$J^* = \nabla g_{\mathcal{E}}(\mathbf{x}^*)$ is entrywise nonnegative
and satisfies $(J^* *ᵥ \mathbf{x}^*)_i < x_i^*$ for every $i$, so its `weightedInfNorm xStar`
operator contraction factor is strictly less than $1$. -/
theorem tsmStepJacMat_at_sol_contraction {m n : ℕ} [NeZero n]
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b) :
    ∃ q₀ : ℝ, 0 ≤ q₀ ∧ q₀ < 1 ∧
      ∀ i : Fin n,
        (∑ j : Fin n, |tsmStepJacMat E F b xStar i j| * xStar j) ≤ q₀ * xStar i := by
  have hfix : tsmStep E F b xStar = xStar :=
    (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le) (fun i ↦ (hxStar i).le)).mpr hsol
  have hJ_eq : tsmStepJacMat E F b xStar =
      Matrix.diagonal (fun i : Fin n ↦ (xStar i ^ m)⁻¹) *
        contractMat (semiSymmetrize (mode1Mul (majorizationMatrix E)⁻¹ F)) xStar := by
    rw [tsmStepJacMat_def, hfix, hsplit.1.2.inv_contractMat_eq hxStar, Matrix.mul_assoc,
      ← contractMat_mode1Mul, mode1Mul_semiSymmetrize]
  have hJ_nonneg : ∀ i j : Fin n, 0 ≤ tsmStepJacMat E F b xStar i j := by
    intro i j
    rw [hJ_eq, Matrix.diagonal_mul]
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (hxStar i).le _)) ?_
    simp only [contractMat_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg ((IsNonneg.semiSymmetrize hsplit.2.2) _)
        (Finset.prod_nonneg fun s _ ↦ (hxStar (t s)).le)
  have hJx_eq : tsmStepJacMat E F b xStar *ᵥ xStar =
      xStar - (fun i : Fin n ↦ (xStar i ^ m)⁻¹ * ((majorizationMatrix E)⁻¹ *ᵥ b) i) := by
    rw [hJ_eq, ← Matrix.mulVec_mulVec, contractMat_mulVec, contract_semiSymmetrize,
      contract_mode1Mul]
    have hFx : contract F xStar = majorizationMatrix E *ᵥ powVec (m + 1) xStar - b := by
      have hEx : contract E xStar = majorizationMatrix E *ᵥ powVec (m + 1) xStar := by
        calc contract E xStar =
              contract (mode1Mul (majorizationMatrix E) (unitTensor (m + 2) (Fin n))) xStar :=
                congrFun (congrArg contract hsplit.1.2.1) xStar
          _ = majorizationMatrix E *ᵥ powVec (m + 1) xStar :=
              contract_mode1Mul_unitTensor _ xStar
      have hAsub : contract A xStar = contract E xStar - contract F xStar := by
        rw [hsplit.1.1, contract_sub]
      rw [hsol, hEx] at hAsub
      ext i
      have hi := congrFun hAsub i
      simp only [Pi.sub_apply] at hi ⊢
      linarith
    rw [hFx, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hsplit.1.2.2),
      Matrix.one_mulVec]
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, powVec_apply, mul_sub]
    have hpow : (xStar i ^ m)⁻¹ * xStar i ^ (m + 1) = xStar i := by
      rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (hxStar i).ne'), one_mul]
    rw [hpow]
  have hinv_unit : IsUnit (majorizationMatrix E)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff).mpr hsplit.1.2.2
  have hMb_pos : (majorizationMatrix E)⁻¹ *ᵥ b ∈ posOrthant (Fin n) :=
    mulVec_mem_posOrthant_of_isUnit_of_nonneg hinv_unit hsplit.2.1 hb
  let q₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n ↦ (tsmStepJacMat E F b xStar *ᵥ xStar) i / xStar i)
  have hq₀_nonneg : 0 ≤ q₀ := by
    refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin n ↦
      (tsmStepJacMat E F b xStar *ᵥ xStar) i / xStar i) (Finset.mem_univ (0 : Fin n)))
    refine div_nonneg ?_ (hxStar 0).le
    change 0 ≤ ∑ j : Fin n, tsmStepJacMat E F b xStar 0 j * xStar j
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hJ_nonneg 0 j) (hxStar j).le
  have hq₀_lt : q₀ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro i _
    rw [div_lt_one (hxStar i), congrFun hJx_eq i, Pi.sub_apply]
    have hpos_term : 0 < (xStar i ^ m)⁻¹ * ((majorizationMatrix E)⁻¹ *ᵥ b) i :=
      mul_pos (inv_pos.mpr (pow_pos (hxStar i) m)) (hMb_pos i)
    linarith
  refine ⟨q₀, hq₀_nonneg, hq₀_lt, fun i ↦ ?_⟩
  have habs_eq : (∑ j : Fin n, |tsmStepJacMat E F b xStar i j| * xStar j) =
      (tsmStepJacMat E F b xStar *ᵥ xStar) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hJ_nonneg i j)]
  rw [habs_eq]
  have hle : (tsmStepJacMat E F b xStar *ᵥ xStar) i / xStar i ≤ q₀ :=
    Finset.le_sup' (f := fun j : Fin n ↦
      (tsmStepJacMat E F b xStar *ᵥ xStar) j / xStar j) (Finset.mem_univ i)
  exact (div_le_iff₀ (hxStar i)).mp hle

end WeightedNorm

/-! ### 2. Lemma `\ref{map}` (i), (ii), (iv), Proposition `\ref{le2}`, and Lemma `\ref{lemain}` -/

section LocalContractionAndTaylor

/-- Closed ball
$\mathbb{U}_\delta = \{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty} \le
\delta\}$ in the $\mathbf{x}^*$-weighted norm. -/
noncomputable def weightedClosedBall {n : ℕ} (xStar : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  { x | weightedInfNorm xStar (x - xStar) ≤ δ }

/-- Definitional unfolding of `weightedClosedBall`. -/
lemma weightedClosedBall_def {n : ℕ} (xStar : Fin n → ℝ) (δ : ℝ) :
    weightedClosedBall xStar δ = { x | weightedInfNorm xStar (x - xStar) ≤ δ } :=
  rfl

/-- Membership characterization for `weightedClosedBall`. -/
@[simp, grind =]
lemma mem_weightedClosedBall {n : ℕ} {xStar : Fin n → ℝ} {δ : ℝ} {x : Fin n → ℝ} :
    x ∈ weightedClosedBall xStar δ ↔ weightedInfNorm xStar (x - xStar) ≤ δ :=
  Iff.rfl

/-- Every point in `weightedClosedBall xStar δ` with `δ < 1` lies in `posOrthant (Fin n)`. -/
theorem weightedClosedBall_subset_posOrthant {n : ℕ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ posOrthant (Fin n)) {δ : ℝ} (hδ : δ < 1) :
    weightedClosedBall xStar δ ⊆ posOrthant (Fin n) := by
  intro x hx i
  have hi : |x i - xStar i| / xStar i ≤ δ := by
    have h1 : |x i - xStar i| / xStar i ≤ weightedInfNorm xStar (x - xStar) := by
      simpa [abs_div, abs_of_pos (hxStar i)] using abs_div_le_weightedInfNorm xStar (x - xStar) i
    exact h1.trans hx
  have habs : |x i - xStar i| ≤ δ * xStar i := (div_le_iff₀ (hxStar i)).mp hi
  have hlow : xStar i - δ * xStar i ≤ x i := by linarith [(abs_le.mp habs).1]
  nlinarith [hxStar i]

/-- **Lemma `\ref{map}` (i), (ii), and (iv)**: Around the positive solution $\mathbf{x}^*$,
there exist $\delta \in (0, 1)$, $c \in [0, 1)$, and $\gamma > 0$ such that on
$\mathbb{U}_\delta = \{\mathbf{x} \mid \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}
\le \delta\} \subseteq \mathbb{R}_{++}^n$:
1. $g_{\mathcal{E}}(\mathbb{U}_\delta) \subseteq \mathbb{U}_\delta$;
2. $\|g_{\mathcal{E}}(\mathbf{x}) - g_{\mathcal{E}}(\mathbf{y})\|_{\mathbf{x}^*,\infty} \le
   c \|\mathbf{x} - \mathbf{y}\|_{\mathbf{x}^*,\infty}$
   for all $\mathbf{x}, \mathbf{y} \in \mathbb{U}_\delta$;
3. $\|Df_{\mathcal{E}}(\mathbf{x})v - Df_{\mathcal{E}}(\mathbf{y})v\|_{\mathbf{x}^*,\infty} \le
   \gamma \|\mathbf{x} - \mathbf{y}\|_{\mathbf{x}^*,\infty} \|v\|_{\mathbf{x}^*,\infty}$ for all
   $\mathbf{x}, \mathbf{y} \in \mathbb{U}_\delta$ and $v \in \mathbb{R}^n$. -/
theorem exists_adapted_contraction_ball {m n : ℕ} [NeZero n]
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b) :
    ∃ (δ c γ : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 ≤ c ∧ c < 1 ∧ 0 < γ ∧
      (∀ x ∈ weightedClosedBall xStar δ, tsmStep E F b x ∈ weightedClosedBall xStar δ) ∧
      (∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
        weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
          c * weightedInfNorm xStar (x - y)) ∧
      (∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ, ∀ v : Fin n → ℝ,
        weightedInfNorm xStar
          (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
          γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v) := by
  obtain ⟨q₀, hq₀_nn, hq₀_lt, hrow₀⟩ := tsmStepJacMat_at_sol_contraction hsplit hb hxStar hsol
  let c : ℝ := (q₀ + 1) / 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
  have hc_lt : c < 1 := by dsimp only [c]; linarith
  have hq₀_lt_c : q₀ < c := by dsimp only [c]; linarith
  have hjac_entry_cont : ∀ i j : Fin n,
      ContinuousOn (fun x ↦ tsmStepJacMat E F b x i j) (posOrthant (Fin n)) := by
    have hg_cont : ContinuousOn (tsmStep E F b) (posOrthant (Fin n)) :=
      (contDiffOn_tsmStep_posOrthant hsplit hb).continuousOn
    intro i j
    have heq : Set.EqOn (fun x ↦ tsmStepJacMat E F b x i j)
        (fun x ↦ (tsmStep E F b x i ^ m)⁻¹ *
          ∑ l : Fin n, (majorizationMatrix E)⁻¹ i l *
            contractMat (semiSymmetrize F) x l j)
        (posOrthant (Fin n)) := fun x hx ↦ by
      dsimp only
      rw [tsmStepJacMat_def,
        hsplit.1.2.inv_contractMat_eq (tsmStep_mem_posOrthant hsplit hb (fun s ↦ (hx s).le)),
        Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.inv₀ (((continuous_apply i).comp_continuousOn hg_cont).pow m) ?_
      intro x hx
      exact pow_ne_zero m (tsmStep_mem_posOrthant hsplit hb (fun l ↦ (hx l).le) i).ne'
    · refine continuousOn_finsetSum _ fun l _ ↦ ContinuousOn.mul continuousOn_const ?_
      simp only [contractMat_apply]
      refine continuousOn_finsetSum _ fun t _ ↦ ContinuousOn.mul continuousOn_const ?_
      exact continuousOn_finsetProd _ fun s _ ↦ (continuous_apply (t s)).continuousOn
  have hopen_pos : IsOpen (posOrthant (Fin n)) := by
    have hset : posOrthant (Fin n) = ⋂ i : Fin n, { x : Fin n → ℝ | 0 < x i } := by
      ext x; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hrow_cont : ContinuousOn (fun x : Fin n → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) / xStar i))
      (posOrthant (Fin n)) := by
    have hsup_cont : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        ContinuousOn (fun x : Fin n → ℝ ↦
          s.sup' hs (fun i : Fin n ↦
            (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) / xStar i))
          (posOrthant (Fin n)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.sup'_singleton]
        refine ContinuousOn.div_const ?_ (xStar a)
        exact continuousOn_finsetSum _ fun j _ ↦
          (hjac_entry_cont a j).abs.mul continuousOn_const
      | cons a s ha hs' ih =>
        have hfn : (fun x : Fin n → ℝ ↦
              Finset.sup' (Finset.cons a s ha) (Finset.cons_nonempty ha)
                (fun i ↦ (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) / xStar i)) =
            ((fun x ↦ (∑ j : Fin n, |tsmStepJacMat E F b x a j| * xStar j) / xStar a) ⊔
              fun x ↦ Finset.sup' s hs'
                (fun i ↦ (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) / xStar i)) := by
          ext x; exact Finset.sup'_cons hs' _
        rw [hfn]
        refine ContinuousOn.sup' ?_ ih
        refine ContinuousOn.div_const ?_ (xStar a)
        exact continuousOn_finsetSum _ fun j _ ↦
          (hjac_entry_cont a j).abs.mul continuousOn_const
    exact hsup_cont Finset.univ Finset.univ_nonempty
  have hrow_at_xStar : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ (∑ j : Fin n, |tsmStepJacMat E F b xStar i j| * xStar j) / xStar i) < c := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (hxStar i)).mpr
      ((hrow₀ i).trans_lt (mul_lt_mul_of_pos_right hq₀_lt_c (hxStar i)))
  have hnhds : ∀ᶠ x in 𝓝 xStar,
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) / xStar i) < c :=
    ((hrow_cont.continuousAt (hopen_pos.mem_nhds hxStar)).eventually (gt_mem_nhds hrow_at_xStar))
  obtain ⟨r_eucl, hr_eucl_pos, hr_eucl⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hnorm_eq⟩ := weightedInfNorm_equiv_piNorm hxStar
  let δ : ℝ := min (1 / 2) ((r_eucl * C₁) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hball_sub_eucl : ∀ x ∈ weightedClosedBall xStar δ, dist x xStar < r_eucl := by
    intro x hx
    rw [dist_eq_norm]
    have h1 : C₁ * ‖x - xStar‖ ≤ δ := (hnorm_eq (x - xStar)).1.trans hx
    have h2 : δ ≤ (r_eucl * C₁) / 2 := min_le_right _ _
    have h3 : ‖x - xStar‖ ≤ r_eucl / 2 := by
      have : C₁ * ‖x - xStar‖ ≤ C₁ * (r_eucl / 2) := by linarith
      exact le_of_mul_le_mul_left this hC₁_pos
    linarith
  have hrow_ball : ∀ x ∈ weightedClosedBall xStar δ, ∀ i : Fin n,
      (∑ j : Fin n, |tsmStepJacMat E F b x i j| * xStar j) ≤ c * xStar i := by
    intro x hx i
    have hlt := hr_eucl (hball_sub_eucl x hx)
    rw [Finset.sup'_lt_iff] at hlt
    exact ((div_lt_iff₀ (hxStar i)).mp (hlt i (Finset.mem_univ i))).le
  let Φ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (weightScaleEquiv hxStar).toContinuousLinearEquiv.toContinuousLinearMap
  let Φinv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (weightScaleEquiv hxStar).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ_norm : ∀ v : Fin n → ℝ, ‖Φ v‖ = weightedInfNorm xStar v := fun v ↦
    (weightedInfNorm_eq_piNorm xStar v).symm
  have hΦinv_norm : ∀ w : Fin n → ℝ, weightedInfNorm xStar (Φinv w) = ‖w‖ := by
    intro w
    rw [weightedInfNorm_eq_piNorm]
    have hfn : (fun i : Fin n ↦ (Φinv w) i / xStar i) = w :=
      funext fun i ↦ by simp [Φinv, weightScaleEquiv, mul_div_cancel_right₀ _ (hxStar i).ne']
    rw [hfn]
  have hconv_ball : Convex ℝ (weightedClosedBall xStar δ) := by
    intro x hx y hy a b ha hb hab
    have hdiff : a • x + b • y - xStar = a • (x - xStar) + b • (y - xStar) := by
      have h1 : (a + b) • xStar = xStar := by rw [hab, one_smul]
      calc a • x + b • y - xStar = a • x + b • y - (a + b) • xStar := by rw [h1]
        _ = a • (x - xStar) + b • (y - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
    change weightedInfNorm xStar (a • x + b • y - xStar) ≤ δ
    rw [hdiff]
    calc weightedInfNorm xStar (a • (x - xStar) + b • (y - xStar))
        ≤ weightedInfNorm xStar (a • (x - xStar)) + weightedInfNorm xStar (b • (y - xStar)) :=
          weightedInfNorm_add_le _ _ _
      _ = |a| * weightedInfNorm xStar (x - xStar) + |b| * weightedInfNorm xStar (y - xStar) := by
          rw [weightedInfNorm_smul, weightedInfNorm_smul]
      _ ≤ a * δ + b * δ := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * δ := by ring
      _ = δ := by rw [hab, one_mul]
  have hlip_ball : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y) := by
    intro x hx y hy
    let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun w ↦ Φ (tsmStep E F b (Φinv w))
    let U : Set (Fin n → ℝ) := Metric.closedBall (Φ xStar) δ
    have hU_conv : Convex ℝ U := convex_closedBall _ _
    have hΦ_mem : ∀ z ∈ weightedClosedBall xStar δ, Φ z ∈ U := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, hΦ_norm]
      exact hz
    have hΨ_deriv : ∀ w ∈ U, HasFDerivWithinAt Ψ
        (Φ.comp ((tsmStepJacMat E F b (Φinv w)).mulVecLin.toContinuousLinearMap.comp Φinv))
        U w := by
      intro w hw
      have hz_mem : Φinv w ∈ weightedClosedBall xStar δ := by
        change weightedInfNorm xStar (Φinv w - xStar) ≤ δ
        have hsub : Φinv w - xStar = Φinv (w - Φ xStar) := by
          rw [map_sub]
          congr 1
          ext i
          simp [Φ, Φinv, weightScaleEquiv, div_mul_cancel₀ _ (hxStar i).ne']
        rw [hsub, hΦinv_norm, ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hw
      have hz_pos := weightedClosedBall_subset_posOrthant hxStar hδ_lt1 hz_mem
      have h1 := Φ.hasFDerivAt.comp (Φinv w) (hasFDerivAt_tsmStep hsplit hb hz_pos)
      have h2 := h1.comp w Φinv.hasFDerivAt
      exact h2.hasFDerivWithinAt
    have hΨ_norm_le : ∀ w ∈ U,
        ‖Φ.comp ((tsmStepJacMat E F b (Φinv w)).mulVecLin.toContinuousLinearMap.comp Φinv)‖ ≤
          c := by
      intro w hw
      refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun u ↦ ?_
      have hz_mem : Φinv w ∈ weightedClosedBall xStar δ := by
        change weightedInfNorm xStar (Φinv w - xStar) ≤ δ
        have hsub : Φinv w - xStar = Φinv (w - Φ xStar) := by
          rw [map_sub]
          congr 1
          ext i
          simp [Φ, Φinv, weightScaleEquiv, div_mul_cancel₀ _ (hxStar i).ne']
        rw [hsub, hΦinv_norm, ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hw
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, hΦ_norm]
      calc weightedInfNorm xStar (tsmStepJacMat E F b (Φinv w) *ᵥ Φinv u)
          ≤ c * weightedInfNorm xStar (Φinv u) :=
            weightedInfNorm_mulVec_le hxStar hc_nn (hrow_ball _ hz_mem) _
        _ = c * ‖u‖ := by rw [hΦinv_norm]
    have hmvt := hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hΨ_deriv hΨ_norm_le
      (hΦ_mem y hy) (hΦ_mem x hx)
    have hΦinv_Φ : ∀ z : Fin n → ℝ, Φinv (Φ z) = z := fun z ↦
      (weightScaleEquiv hxStar).symm_apply_apply z
    simpa [Ψ, hΦinv_Φ, ← map_sub, hΦ_norm] using hmvt
  have hself_ball : ∀ x ∈ weightedClosedBall xStar δ,
      tsmStep E F b x ∈ weightedClosedBall xStar δ := by
    intro x hx
    have hxStar_mem : xStar ∈ weightedClosedBall xStar δ := by
      change weightedInfNorm xStar (xStar - xStar) ≤ δ
      rw [sub_self, weightedInfNorm_zero]
      exact hδ_pos.le
    have hfix : tsmStep E F b xStar = xStar :=
      (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le) (fun i ↦ (hxStar i).le)).mpr hsol
    change weightedInfNorm xStar (tsmStep E F b x - xStar) ≤ δ
    have hsub : tsmStep E F b x - xStar = tsmStep E F b x - tsmStep E F b xStar := by rw [hfix]
    rw [hsub]
    calc weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b xStar)
        ≤ c * weightedInfNorm xStar (x - xStar) := hlip_ball x hx xStar hxStar_mem
      _ ≤ 1 * δ := mul_le_mul hc_lt.le hx (weightedInfNorm_nonneg xStar _) zero_le_one
      _ = δ := one_mul δ
  have hf_smooth : ContDiffOn ℝ 2 (tsmResidual E F b) (posOrthant (Fin n)) :=
    ContDiffOn.sub (contDiffOn_tsmStep_posOrthant hsplit hb) contDiffOn_id
  have hdf_smooth : ContDiffOn ℝ 1 (fderiv ℝ (tsmResidual E F b)) (posOrthant (Fin n)) :=
    hf_smooth.fderiv_of_isOpen hopen_pos (by norm_num)
  have hball_compact : IsCompact (weightedClosedBall xStar δ) := by
    have heq : weightedClosedBall xStar δ = Φ ⁻¹' Metric.closedBall (Φ xStar) δ := by
      ext x
      simp [weightedClosedBall, Metric.mem_closedBall, dist_eq_norm, ← map_sub, hΦ_norm]
    rw [heq]
    exact (weightScaleEquiv hxStar).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall _ _)
  have hball_sub_pos : weightedClosedBall xStar δ ⊆ posOrthant (Fin n) :=
    weightedClosedBall_subset_posOrthant hxStar hδ_lt1
  have hdiff_on_ball : ∀ x ∈ weightedClosedBall xStar δ,
      DifferentiableAt ℝ (fderiv ℝ (tsmResidual E F b)) x := fun x hx ↦
    (hdf_smooth.differentiableOn one_ne_zero x (hball_sub_pos hx)).differentiableAt
      (hopen_pos.mem_nhds (hball_sub_pos hx))
  have h2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (tsmResidual E F b)))
      (weightedClosedBall xStar δ) :=
    (hdf_smooth.continuousOn_fderiv_of_isOpen hopen_pos le_rfl).mono hball_sub_pos
  obtain ⟨M₂, hM₂⟩ := hball_compact.exists_bound_of_continuousOn h2_cont
  let M₂' : ℝ := max M₂ 1
  have hM₂'_pos : 0 < M₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let γ : ℝ := (M₂' * C₂) / (C₁ * C₁)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨δ, c, γ, hδ_pos, hδ_lt1, hc_nn, hc_lt, hγ_pos, hself_ball, hlip_ball, ?_⟩
  intro x hx y hy v
  have hlip_eucl : ‖fderiv ℝ (tsmResidual E F b) x - fderiv ℝ (tsmResidual E F b) y‖ ≤
      M₂' * ‖x - y‖ := by
    refine hconv_ball.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ HasFDerivAt.hasFDerivWithinAt (DifferentiableAt.hasFDerivAt (hdiff_on_ball z hz)))
      (fun z hz ↦ (hM₂ z hz).trans (le_max_left _ _)) hy hx
  have h2 : weightedInfNorm xStar
      (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
      C₂ * ‖fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v‖ :=
    (hnorm_eq _).2
  have h3 : ‖fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v‖ ≤
      (M₂' * ‖x - y‖) * ‖v‖ := by
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hlip_eucl (norm_nonneg v))
  have hx_bound : C₁ * ‖x - y‖ ≤ weightedInfNorm xStar (x - y) := (hnorm_eq (x - y)).1
  have hv_bound : C₁ * ‖v‖ ≤ weightedInfNorm xStar v := (hnorm_eq v).1
  have h_prod : (C₁ * C₁) * (‖x - y‖ * ‖v‖) ≤
      weightedInfNorm xStar (x - y) * weightedInfNorm xStar v := by
    calc (C₁ * C₁) * (‖x - y‖ * ‖v‖)
        = (C₁ * ‖x - y‖) * (C₁ * ‖v‖) := by ring
      _ ≤ weightedInfNorm xStar (x - y) * weightedInfNorm xStar v :=
          mul_le_mul hx_bound hv_bound (by positivity) (weightedInfNorm_nonneg xStar _)
  have hC₁_ne : C₁ ≠ 0 := hC₁_pos.ne'
  calc weightedInfNorm xStar
        (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v)
      ≤ C₂ * ((M₂' * ‖x - y‖) * ‖v‖) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = γ * ((C₁ * C₁) * (‖x - y‖ * ‖v‖)) := by
        dsimp only [γ]; field_simp [hC₁_ne]
    _ ≤ γ * (weightedInfNorm xStar (x - y) * weightedInfNorm xStar v) :=
        mul_le_mul_of_nonneg_left h_prod hγ_pos.le
    _ = γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v := by ring

/-- Subsolution cone $\mathbb{I} = \{\mathbf{x} \in \mathbb{R}_{++}^n \mid
\mathbf{0} < \mathcal{A}\mathbf{x}^{m+1} \le \mathbf{b}\}$ defined in Proposition `\ref{le2}`. -/
def subsolutionCone {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (b : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  { x | x ∈ posOrthant (Fin n) ∧ ∀ i : Fin n, 0 < contract A x i ∧ contract A x i ≤ b i }

/-- Definitional unfolding of `subsolutionCone`. -/
lemma subsolutionCone_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (b : Fin n → ℝ) :
    subsolutionCone A b =
      { x | x ∈ posOrthant (Fin n) ∧
        ∀ i : Fin n, 0 < contract A x i ∧ contract A x i ≤ b i } :=
  rfl

/-- Membership characterization for `subsolutionCone`. -/
@[simp, grind =]
lemma mem_subsolutionCone {m n : ℕ} {A : Hypermatrix (m + 2) (Fin n) ℝ} {b x : Fin n → ℝ} :
    x ∈ subsolutionCone A b ↔
      x ∈ posOrthant (Fin n) ∧ ∀ i : Fin n, 0 < contract A x i ∧ contract A x i ≤ b i :=
  Iff.rfl

/-- **Proposition `\ref{le2}`**: For any strong $\mathcal{M}$-tensor $\mathcal{A}$
(`[NeZero n]`), $\mathbf{b} \in \mathbb{R}_{++}^n$, positive solution $\mathbf{x}^*$, and
radius $\delta > 0$, the intersection
$(\mathbb{I} \setminus \{\mathbf{x}^*\}) \cap (\mathbb{U}_\delta \setminus \{\mathbf{x}^*\})$
is nonempty. -/
theorem exists_subsolution_in_ball_ne_sol {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ xHat : Fin n → ℝ,
      xHat ∈ subsolutionCone A b ∧ xHat ≠ xStar ∧ xHat ∈ weightedClosedBall xStar δ := by
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le_δ : t ≤ δ := (min_le_right _ _).trans (by linarith)
  let s : ℝ := 1 - t
  have hs_pos : 0 < s := sub_pos.mpr ht_lt1
  have hs_lt1 : s < 1 := by dsimp only [s]; linarith
  let xHat : Fin n → ℝ := s • xStar
  refine ⟨xHat, ⟨fun i ↦ mul_pos hs_pos (hxStar i), fun i ↦ ?_⟩, ?_, ?_⟩
  · have hhom := congrFun (contract_smul_right (Nat.succ_pos _) A s xStar) i
    simp only [Pi.smul_apply, smul_eq_mul, congrFun hsol i] at hhom
    rw [hhom]
    exact ⟨mul_pos (pow_pos hs_pos _) (hb i),
      mul_le_of_le_one_left (hb i).le (pow_le_one₀ hs_pos.le hs_lt1.le)⟩
  · intro heq
    have h0 : xHat 0 = xStar 0 := congrFun heq 0
    simp only [xHat, Pi.smul_apply, smul_eq_mul] at h0
    nlinarith [hxStar 0]
  · change weightedInfNorm xStar (xHat - xStar) ≤ δ
    have hdiff : xHat - xStar = (-t) • xStar := by
      ext i
      simp only [xHat, s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, weightedInfNorm_smul, abs_neg, abs_of_pos ht_pos]
    have hunit : weightedInfNorm xStar xStar = 1 := by
      rw [weightedInfNorm_eq_piNorm]
      have heq : (fun i : Fin n ↦ xStar i / xStar i) = fun _ : Fin n ↦ (1 : ℝ) :=
        funext fun i ↦ div_self (hxStar i).ne'
      rw [heq, pi_norm_const]
      simp
    rw [hunit, mul_one]
    exact ht_le_δ

/-- **Lemma `\ref{lemain}` (`\eqref{eq}`)**: On any ball $\mathbb{U}_\delta \subseteq
\mathbb{R}_{++}^n$ where $Df_{\mathcal{E}}$ is $\gamma$-Lipschitz in `Matrix.weightedInfNorm xStar`,
the quadratic Taylor remainder bound
$$\|f_{\mathcal{E}}(\mathbf{x}) - Df_{\mathcal{E}}(\mathbf{x}^*)(\mathbf{x} - \mathbf{x}^*)
\|_{\mathbf{x}^*,\infty} \le
\frac{\gamma}{2} \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}^2$$
holds for all $\mathbf{x} \in \mathbb{U}_\delta$. -/
theorem tsmResidual_taylor_remainder_le {m n : ℕ}
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n))
    {δ γ : ℝ} (hδ : δ < 1) (hγ : 0 ≤ γ)
    (hLip : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ, ∀ v : Fin n → ℝ,
      weightedInfNorm xStar
        (fderiv ℝ (tsmResidual E F b) x v - fderiv ℝ (tsmResidual E F b) y v) ≤
        γ * weightedInfNorm xStar (x - y) * weightedInfNorm xStar v)
    {x : Fin n → ℝ} (hx : x ∈ weightedClosedBall xStar δ) :
    weightedInfNorm xStar
      (tsmResidual E F b x - tsmResidual E F b xStar -
        fderiv ℝ (tsmResidual E F b) xStar (x - xStar)) ≤
      γ / 2 * (weightedInfNorm xStar (x - xStar)) ^ 2 := by
  let Φ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (weightScaleEquiv hxStar).toContinuousLinearEquiv.toContinuousLinearMap
  let Φinv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (weightScaleEquiv hxStar).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ_norm : ∀ v : Fin n → ℝ, ‖Φ v‖ = weightedInfNorm xStar v := fun v ↦
    (weightedInfNorm_eq_piNorm xStar v).symm
  have hΦinv_norm : ∀ w : Fin n → ℝ, weightedInfNorm xStar (Φinv w) = ‖w‖ := by
    intro w
    rw [weightedInfNorm_eq_piNorm]
    congr 1
    ext i
    simp [Φinv, weightScaleEquiv, mul_div_cancel_right₀ _ (hxStar i).ne']
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun w ↦ Φ (tsmResidual E F b (Φinv w))
  let U : Set (Fin n → ℝ) := Metric.closedBall (Φ xStar) δ
  have hΦinv_mem : ∀ w ∈ U, Φinv w ∈ weightedClosedBall xStar δ := by
    intro w hw
    change weightedInfNorm xStar (Φinv w - xStar) ≤ δ
    have hsub : Φinv w - xStar = Φinv (w - Φ xStar) := by
      rw [map_sub]
      congr 1
      ext i
      simp [Φ, Φinv, weightScaleEquiv, div_mul_cancel₀ _ (hxStar i).ne']
    rw [hsub, hΦinv_norm, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hw
  have hG_hasFDeriv : ∀ w ∈ U, HasFDerivAt G
      (Φ.comp ((fderiv ℝ (tsmResidual E F b) (Φinv w)).comp Φinv)) w := by
    intro w hw
    have hz_pos := weightedClosedBall_subset_posOrthant hxStar hδ (hΦinv_mem w hw)
    have hdiff : DifferentiableAt ℝ (tsmResidual E F b) (Φinv w) :=
      (hasFDerivAt_tsmResidual hsplit hb hz_pos).differentiableAt
    exact (Φ.hasFDerivAt (x := tsmResidual E F b (Φinv w))).comp w
      (hdiff.hasFDerivAt.comp w Φinv.hasFDerivAt)
  have hG_fderiv : ∀ w ∈ U, fderiv ℝ G w =
      Φ.comp ((fderiv ℝ (tsmResidual E F b) (Φinv w)).comp Φinv) := fun w hw ↦
    (hG_hasFDeriv w hw).fderiv
  have hxStar_mem_U : Φ xStar ∈ U := by
    rw [Metric.mem_closedBall, dist_self]
    have h0 : weightedInfNorm xStar (x - xStar) ≥ 0 := weightedInfNorm_nonneg xStar _
    exact h0.trans hx
  have hx_mem_U : Φ x ∈ U := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, hΦ_norm]
    exact hx
  have hG_lip : ∀ w₁ ∈ U, ∀ w₂ ∈ U, ‖fderiv ℝ G w₁ - fderiv ℝ G w₂‖ ≤ γ * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    rw [hG_fderiv w₁ hw₁, hG_fderiv w₂ hw₂]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub, hΦ_norm]
    have hsub_eq : Φinv w₁ - Φinv w₂ = Φinv (w₁ - w₂) := (map_sub Φinv w₁ w₂).symm
    calc weightedInfNorm xStar
          (fderiv ℝ (tsmResidual E F b) (Φinv w₁) (Φinv u) -
            fderiv ℝ (tsmResidual E F b) (Φinv w₂) (Φinv u))
        ≤ γ * weightedInfNorm xStar (Φinv w₁ - Φinv w₂) * weightedInfNorm xStar (Φinv u) :=
          hLip (Φinv w₁) (hΦinv_mem w₁ hw₁) (Φinv w₂) (hΦinv_mem w₂ hw₂) (Φinv u)
      _ = γ * ‖w₁ - w₂‖ * ‖u‖ := by rw [hsub_eq, hΦinv_norm, hΦinv_norm]
  let x₀ : Fin n → ℝ := Φ xStar
  let h : Fin n → ℝ := Φ x - Φ xStar
  let φ : ℝ → Fin n → ℝ := fun t ↦ G (x₀ + t • h) - G x₀ - t • fderiv ℝ G x₀ h
  let φ' : ℝ → Fin n → ℝ := fun t ↦ fderiv ℝ G (x₀ + t • h) h - fderiv ℝ G x₀ h
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • h ∈ U := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hh_le : ‖h‖ ≤ δ := by
      dsimp only [h]
      rw [← map_sub, hΦ_norm]
      exact hx
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh_le
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hseg : HasDerivAt (fun s : ℝ ↦ x₀ + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
    have hG_at : HasFDerivAt G (fderiv ℝ G (x₀ + t • h)) (x₀ + t • h) := by
      rw [hG_fderiv _ (hmem_seg t ht)]
      exact hG_hasFDeriv _ (hmem_seg t ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ G (x₀ + s • h)) (fderiv ℝ G (x₀ + t • h) h) t :=
      HasFDerivAt.comp_hasDerivAt (l := G) t hG_at hseg
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G x₀ h) (fderiv ℝ G x₀ h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ G x₀ h)
    exact (h1.sub_const (G x₀)).sub h2
  have hφ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t‖ ≤ t * (γ * ‖h‖ ^ 2) := fun t ht ↦ by
    calc ‖φ' t‖ = ‖(fderiv ℝ G (x₀ + t • h) - fderiv ℝ G x₀) h‖ := by
          simp [φ', sub_apply]
      _ ≤ ‖fderiv ℝ G (x₀ + t • h) - fderiv ℝ G x₀‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (γ * ‖(x₀ + t • h) - x₀‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (hG_lip _ (hmem_seg t ht) x₀ hxStar_mem_U) (norm_nonneg h)
      _ = t * (γ * ‖h‖ ^ 2) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring
  have hsum_nat : ∀ N : ℕ, 2 * ∑ i ∈ Finset.range N, (i + 1) = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      ‖φ 1‖ ≤ (((N : ℝ) + 1) / (2 * (N : ℝ))) * (γ * ‖h‖ ^ 2) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hφ0 : φ 0 = 0 := by simp [φ]
    have htele : φ 1 - φ 0 =
        ∑ i ∈ Finset.range N, (φ (((i + 1 : ℕ) : ℝ) / N) - φ ((i : ℝ) / N)) := by
      have := (Finset.sum_range_sub (fun i : ℕ ↦ φ ((i : ℝ) / N)) N).symm
      simpa [Nat.cast_zero, zero_div, div_self hN_pos.ne'] using this
    have hstep : ∀ i ∈ Finset.range N,
        ‖φ (((i + 1 : ℕ) : ℝ) / N) - φ ((i : ℝ) / N)‖ ≤
          (((i + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) * (γ * ‖h‖ ^ 2) := by
      intro i hi
      rw [Finset.mem_range] at hi
      let a : ℝ := (i : ℝ) / (N : ℝ)
      let b' : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
      have hab : a ≤ b' := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN_pos.le
      have hsub_icc : Set.Icc a b' ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨le_trans (div_nonneg (Nat.cast_nonneg i) hN_pos.le) ht.1,
          ht.2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast hi))⟩
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := a) (b := b')
        (f' := φ') (C := b' * (γ * ‖h‖ ^ 2))
        (fun t ht ↦ (hφ_deriv t (hsub_icc ht)).hasDerivWithinAt)
        (fun t ht ↦ (hφ'_bound t (hsub_icc ⟨ht.1, ht.2.le⟩)).trans
          (mul_le_mul_of_nonneg_right ht.2.le (by positivity)))
        b' ⟨hab, le_rfl⟩
      have hdiff_ab : b' - a = 1 / (N : ℝ) := by
        dsimp only [a, b']; push_cast; ring
      calc ‖φ b' - φ a‖ ≤ b' * (γ * ‖h‖ ^ 2) * (b' - a) := hmvt
        _ = (((i + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) * (γ * ‖h‖ ^ 2) := by
            rw [hdiff_ab]; dsimp only [b']; ring
    have hsum_cast :
        (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have hnat : (2 : ℝ) * (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) =
          (N : ℝ) * ((N : ℝ) + 1) := by
        exact_mod_cast hsum_nat N
      linarith
    calc ‖φ 1‖ = ‖φ 1 - φ 0‖ := by rw [hφ0, sub_zero]
      _ ≤ ∑ i ∈ Finset.range N, ‖φ (((i + 1 : ℕ) : ℝ) / N) - φ ((i : ℝ) / N)‖ := by
          rw [htele]; exact norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) * (γ * ‖h‖ ^ 2) :=
          Finset.sum_le_sum hstep
      _ = ((∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) / (N : ℝ) ^ 2) * (γ * ‖h‖ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = (((N : ℝ) + 1) / (2 * (N : ℝ))) * (γ * ‖h‖ ^ 2) := by
          rw [hsum_cast]; field_simp [hN_pos.ne']
  have htend : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) / (2 * (N : ℝ))) * (γ * ‖h‖ ^ 2))
      atTop (𝓝 ((1 / 2 : ℝ) * (γ * ‖h‖ ^ 2))) := by
    have h1 : (fun N : ℕ ↦ (((N : ℝ) + 1) / (2 * (N : ℝ))) * (γ * ‖h‖ ^ 2)) =ᶠ[atTop]
        fun N : ℕ ↦ (1 / 2 + (1 / 2 : ℝ) * (1 / (N : ℝ))) * (γ * ‖h‖ ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      field_simp [hN_pos.ne']
    have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 + (1 / 2 : ℝ) * (1 / (N : ℝ))) * (γ * ‖h‖ ^ 2))
        atTop (𝓝 ((1 / 2 + (1 / 2 : ℝ) * 0) * (γ * ‖h‖ ^ 2))) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
    simpa using hlim.congr' h1.symm
  have hbound : ‖φ 1‖ ≤ γ / 2 * ‖h‖ ^ 2 := by
    have hle := ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun N hN ↦ hbound_N N hN)
    linarith
  have hΦinv_Φ : ∀ z : Fin n → ℝ, Φinv (Φ z) = z := fun z ↦
    (weightScaleEquiv hxStar).symm_apply_apply z
  have hx_eq : x₀ + (1 : ℝ) • h = Φ x := by
    dsimp only [x₀, h]; rw [one_smul, add_sub_cancel]
  have hnorm_h : ‖h‖ = weightedInfNorm xStar (x - xStar) := by
    dsimp only [h]; rw [← map_sub, hΦ_norm]
  rw [hnorm_h] at hbound
  dsimp only [φ] at hbound
  rw [hx_eq, one_smul, hG_fderiv (Φ xStar) hxStar_mem_U] at hbound
  simpa only [G, x₀, h, hΦinv_Φ, ContinuousLinearMap.comp_apply, ← map_sub, hΦ_norm] using hbound

/-- **Lemma `\ref{lemain}` (`\eqref{eq2}`)**: For any $\mathbf{x} \in \mathbb{U}_\delta$,
$$(1 - c)\|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty} \le
\|f_{\mathcal{E}}(\mathbf{x})\|_{\mathbf{x}^*,\infty} \le
(1 + c)\|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{x}^*,\infty}.$$ -/
theorem tsmResidual_bilipschitz_bounds {m n : ℕ}
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ posOrthant (Fin n)) (hsol : contract A xStar = b)
    {δ c : ℝ}
    (hLip : ∀ x ∈ weightedClosedBall xStar δ, ∀ y ∈ weightedClosedBall xStar δ,
      weightedInfNorm xStar (tsmStep E F b x - tsmStep E F b y) ≤
        c * weightedInfNorm xStar (x - y))
    {x : Fin n → ℝ} (hx : x ∈ weightedClosedBall xStar δ) :
    (1 - c) * weightedInfNorm xStar (x - xStar) ≤ weightedInfNorm xStar (tsmResidual E F b x) ∧
      weightedInfNorm xStar (tsmResidual E F b x) ≤
        (1 + c) * weightedInfNorm xStar (x - xStar) := by
  have hfix : tsmStep E F b xStar = xStar :=
    (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le) (fun i ↦ (hxStar i).le)).mpr hsol
  have hxStar_mem : xStar ∈ weightedClosedBall xStar δ := by
    change weightedInfNorm xStar (xStar - xStar) ≤ δ
    rw [sub_self, weightedInfNorm_zero]
    exact (weightedInfNorm_nonneg xStar _).trans hx
  have hcontr : weightedInfNorm xStar (tsmStep E F b x - xStar) ≤
      c * weightedInfNorm xStar (x - xStar) := by
    have hsub : tsmStep E F b x - xStar = tsmStep E F b x - tsmStep E F b xStar := by rw [hfix]
    rw [hsub]
    exact hLip x hx xStar hxStar_mem
  have hres_eq : tsmResidual E F b x = (tsmStep E F b x - xStar) - (x - xStar) := by
    ext i
    simp only [tsmResidual_apply, Pi.sub_apply]
    ring
  refine ⟨?_, ?_⟩
  · have hrev : weightedInfNorm xStar (x - xStar) -
        weightedInfNorm xStar (tsmStep E F b x - xStar) ≤
        weightedInfNorm xStar (tsmResidual E F b x) := by
      rw [hres_eq, weightedInfNorm_sub_comm xStar (tsmStep E F b x - xStar) (x - xStar)]
      exact weightedInfNorm_sub_weightedInfNorm_le xStar (x - xStar) (tsmStep E F b x - xStar)
    linarith [show (1 - c) * weightedInfNorm xStar (x - xStar) =
      weightedInfNorm xStar (x - xStar) - c * weightedInfNorm xStar (x - xStar) by ring]
  · have htri : weightedInfNorm xStar (tsmResidual E F b x) ≤
        weightedInfNorm xStar (tsmStep E F b x - xStar) +
          weightedInfNorm xStar (x - xStar) := by
      have hsub_add : (tsmStep E F b x - xStar) - (x - xStar) =
          (tsmStep E F b x - xStar) + (-(x - xStar)) := sub_eq_add_neg _ _
      rw [hres_eq, hsub_add]
      have hneg : weightedInfNorm xStar (-(x - xStar)) = weightedInfNorm xStar (x - xStar) := by
        simpa using weightedInfNorm_smul xStar (-1) (x - xStar)
      rw [← hneg]
      exact weightedInfNorm_add_le xStar _ _
    linarith [show (1 + c) * weightedInfNorm xStar (x - xStar) =
      weightedInfNorm xStar (x - xStar) + c * weightedInfNorm xStar (x - xStar) by ring]

end LocalContractionAndTaylor

end Papers.arxiv_2211_10857
