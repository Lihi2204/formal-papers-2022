module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.LocalOptimization

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ridge Polyak–Łojasiewicz Bounds and Outer-Weight Gradient Descent Telescoping

Ridge-regularized linear least squares and its `4 * c_3` Polyak–Łojasiewicz inequality,
outer-weight Cesàro telescoping and Polyak–Łojasiewicz geometric
risk recursion (Section 4.2 Step 5), and hyperparameter condition (`\label{th1eq6}`, Remark 2)
under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `ridgeLeastSquaresRisk`, `hasGradientAt_ridgeLeastSquaresRisk`,
  `differentiable_ridgeLeastSquaresRisk`, `gradient_ridgeLeastSquaresRisk`,
  `ridgeLeastSquaresRisk_polyak_lojasiewicz`, `exists_isMinOn_ridgeLeastSquaresRisk`
* `projOuter`, `replaceOuter`, `gdIter_outer_convex_telescope`, `gdIter_pl_recursion`,
  `gdIter_outer_pl_recursion`
* `SatisfiesHyperparamCond`, `satisfiesHyperparamCond_repaired_remark2`,
  `not_satisfiesHyperparamCond_literal_remark2`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{th1eq6}` & Remark 2 (lines 646–652, 716–722): `SatisfiesHyperparamCond`,
    `satisfiesHyperparamCond_repaired_remark2`, `not_satisfiesHyperparamCond_literal_remark2`.
  - `\label{se5eq1}`, `\label{le6}` (lines 1226–1259): `ridgeLeastSquaresRisk`,
    `ridgeLeastSquaresRisk_polyak_lojasiewicz`, `exists_isMinOn_ridgeLeastSquaresRisk`.
  - Section 4.2 Step 5 (lines 1762–2010): `projOuter`, `replaceOuter`,
    `gdIter_outer_convex_telescope`, `gdIter_pl_recursion`, `gdIter_outer_pl_recursion`.

## Formalization Notes

* Remark 2 (`main.tex` lines 716–722) proposes `c_4 = 1 / c_5`, `c_6 = c_5 / 4`, and
  `c_3 = 1 / (8 * c_5)` to satisfy `\label{th1eq6}` (`2 * c_3 * c_6 ≥ 1`, `c_4 * c_5 ≥ 1`,
  `4 * c_4 * c_6 ≤ 1`). For any `c_5 ≠ 0`, `2 * (1 / (8 * c_5)) * (c_5 / 4) = 1 / 16 < 1`
  (`not_satisfiesHyperparamCond_literal_remark2`); setting `c_3 = 2 / c_5` instead satisfies all
  three inequalities with equality for every `0 < c_5`
  (`satisfiesHyperparamCond_repaired_remark2`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology

/-! ### 1. Ridge-Regularized Least Squares and Polyak–Łojasiewicz Inequality -/

section RidgeLeastSquares

variable {α : Type*} {K n : ℕ}

/-- Ridge-regularized empirical linear least-squares risk:
`(1 / n) * ∑ i, ((∑ k, a_k * B_k(x_i)) - y_i)^2 + c3 * ∑ k, a_k^2` (with empirical term `0` when
`n = 0`). -/
def ridgeLeastSquaresRisk (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) (c3 : ℝ)
    (a : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2) +
    c3 * ∑ k : Fin K, (a k) ^ 2

/-- Definitional expansion of `ridgeLeastSquaresRisk`. -/
theorem ridgeLeastSquaresRisk_def (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) (c3 : ℝ)
    (a : EuclideanSpace ℝ (Fin K)) :
    ridgeLeastSquaresRisk B x y c3 a =
      (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2) +
        c3 * ∑ k : Fin K, (a k) ^ 2 := rfl

@[simp, grind =] theorem ridgeLeastSquaresRisk_zero_samples (B : Fin K → α → ℝ) (x : Fin 0 → α)
    (y : Fin 0 → ℝ) (c3 : ℝ) (a : EuclideanSpace ℝ (Fin K)) :
    ridgeLeastSquaresRisk B x y c3 a = c3 * ∑ k : Fin K, (a k) ^ 2 := by
  simp [ridgeLeastSquaresRisk]

/-- Uniform representation of `ridgeLeastSquaresRisk` without case-splitting on `n = 0`. -/
theorem ridgeLeastSquaresRisk_eq_inv_mul_sum (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (c3 : ℝ) (a : EuclideanSpace ℝ (Fin K)) :
    ridgeLeastSquaresRisk B x y c3 a =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2) +
        c3 * ∑ k : Fin K, (a k) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [ridgeLeastSquaresRisk]
  · simp [ridgeLeastSquaresRisk, hn]

/-- Nonnegativity of `ridgeLeastSquaresRisk B x y c3 a` when `0 ≤ c3`. -/
theorem ridgeLeastSquaresRisk_nonneg (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    {c3 : ℝ} (hc3 : 0 ≤ c3) (a : EuclideanSpace ℝ (Fin K)) :
    0 ≤ ridgeLeastSquaresRisk B x y c3 a := by
  rw [ridgeLeastSquaresRisk_eq_inv_mul_sum]
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hc3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private def ridgeFeatureVec (B : Fin K → α → ℝ) (x : Fin n → α) (i : Fin n) :
    EuclideanSpace ℝ (Fin K) := (EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦ B k (x i)

private lemma inner_ridgeFeatureVec (B : Fin K → α → ℝ) (x : Fin n → α)
    (a : EuclideanSpace ℝ (Fin K)) (i : Fin n) :
    inner ℝ a (ridgeFeatureVec B x i) = ∑ k : Fin K, a k * B k (x i) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [ridgeFeatureVec, mul_comm]

private def ridgeGradCand (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) (c3 : ℝ)
    (a : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (2 * (n : ℝ)⁻¹) • (∑ i : Fin n, (inner ℝ a (ridgeFeatureVec B x i) - y i) • ridgeFeatureVec B x i)
    + (2 * c3) • a

private lemma ridgeGradCand_apply (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) (c3 : ℝ)
    (a : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    ridgeGradCand B x y c3 a k = 2 * (n : ℝ)⁻¹ *
      (∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i)) + 2 * c3 * a k := by
  simp only [ridgeGradCand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, inner_ridgeFeatureVec]
  simp only [ridgeFeatureVec, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]

private def ridgeHessOp (B : Fin K → α → ℝ) (x : Fin n → α) (c3 : ℝ)
    (d : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (n : ℝ)⁻¹ • (∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) • ridgeFeatureVec B x i) + c3 • d

private lemma ridgeLeastSquaresRisk_add_eq (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (c3 : ℝ) (a d : EuclideanSpace ℝ (Fin K)) :
    ridgeLeastSquaresRisk B x y c3 (a + d) =
      ridgeLeastSquaresRisk B x y c3 a + inner ℝ (ridgeGradCand B x y c3 a) d +
        inner ℝ d (ridgeHessOp B x c3 d) := by
  have hF : ∀ v : EuclideanSpace ℝ (Fin K), ridgeLeastSquaresRisk B x y c3 v =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (inner ℝ v (ridgeFeatureVec B x i) - y i) ^ 2) + c3 * ‖v‖ ^ 2 :=
    fun v ↦ by
      rw [ridgeLeastSquaresRisk_eq_inv_mul_sum, EuclideanSpace.real_norm_sq_eq]
      simp_rw [inner_ridgeFeatureVec]
  rw [hF (a + d), hF a]
  have hgrad_inner : inner ℝ (ridgeGradCand B x y c3 a) d =
      2 * (n : ℝ)⁻¹ * (∑ i : Fin n,
        (inner ℝ a (ridgeFeatureVec B x i) - y i) * inner ℝ d (ridgeFeatureVec B x i)) +
        2 * c3 * inner ℝ a d := by
    simp only [ridgeGradCand, inner_add_left, real_inner_smul_left, sum_inner]
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (ridgeFeatureVec B x i) d]
  have hhess_inner : inner ℝ d (ridgeHessOp B x c3 d) =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (inner ℝ d (ridgeFeatureVec B x i)) ^ 2) + c3 * ‖d‖ ^ 2 := by
    simp only [ridgeHessOp, inner_add_right, real_inner_smul_right, inner_sum,
      real_inner_self_eq_norm_sq, sq]
  rw [hgrad_inner, hhess_inner, norm_add_sq_real]
  have hpoint : ∀ i : Fin n, (inner ℝ (a + d) (ridgeFeatureVec B x i) - y i) ^ 2 =
      ((inner ℝ a (ridgeFeatureVec B x i) - y i) ^ 2 +
        2 * ((inner ℝ a (ridgeFeatureVec B x i) - y i) * inner ℝ d (ridgeFeatureVec B x i))) +
        (inner ℝ d (ridgeFeatureVec B x i)) ^ 2 := fun i ↦ by rw [inner_add_left]; ring
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Explicit `HasGradientAt` formula for `ridgeLeastSquaresRisk B x y c3` at any point `a`. -/
theorem hasGradientAt_ridgeLeastSquaresRisk (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (c3 : ℝ) (a : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (ridgeLeastSquaresRisk B x y c3)
      ((EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦
        2 * (n : ℝ)⁻¹ * (∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i)) +
          2 * c3 * a k) a := by
  have hcand_eq : ridgeGradCand B x y c3 a =
      (EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦
        2 * (n : ℝ)⁻¹ * (∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i)) +
          2 * c3 * a k := by ext k; exact ridgeGradCand_apply B x y c3 a k
  rw [← hcand_eq, hasGradientAt_iff_isLittleO_nhds_zero]
  let C : ℝ := (n : ℝ)⁻¹ * (∑ i : Fin n, ‖ridgeFeatureVec B x i‖ ^ 2) + |c3|
  have hC_nonneg : 0 ≤ C := add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (abs_nonneg c3)
  have hrem_bound : ∀ d : EuclideanSpace ℝ (Fin K),
      ‖ridgeLeastSquaresRisk B x y c3 (a + d) - ridgeLeastSquaresRisk B x y c3 a -
        inner ℝ (ridgeGradCand B x y c3 a) d‖ ≤ C * ‖d‖ ^ 2 := fun d ↦ by
    have hrem_eq : ridgeLeastSquaresRisk B x y c3 (a + d) - ridgeLeastSquaresRisk B x y c3 a -
        inner ℝ (ridgeGradCand B x y c3 a) d = inner ℝ d (ridgeHessOp B x c3 d) := by
      linarith [ridgeLeastSquaresRisk_add_eq B x y c3 a d]
    rw [hrem_eq]
    simp only [ridgeHessOp, inner_add_right, real_inner_smul_right, inner_sum,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) *
        inner ℝ d (ridgeFeatureVec B x i)| ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ridgeFeatureVec B x i‖ ^ 2) * ‖d‖ ^ 2 := by
      have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          inner ℝ d (ridgeFeatureVec B x i) * inner ℝ d (ridgeFeatureVec B x i) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      rw [abs_of_nonneg hnonneg, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      calc inner ℝ d (ridgeFeatureVec B x i) * inner ℝ d (ridgeFeatureVec B x i)
          = |inner ℝ d (ridgeFeatureVec B x i)| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (‖d‖ * ‖ridgeFeatureVec B x i‖) ^ 2 :=
          sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (abs_real_inner_le_norm _ _)
        _ = ‖ridgeFeatureVec B x i‖ ^ 2 * ‖d‖ ^ 2 := by ring
    have h2 : |c3 * ‖d‖ ^ 2| = |c3| * ‖d‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖d‖)]
    calc |(n : ℝ)⁻¹ * (∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) *
          inner ℝ d (ridgeFeatureVec B x i)) + c3 * ‖d‖ ^ 2|
        ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) *
            inner ℝ d (ridgeFeatureVec B x i)| + |c3 * ‖d‖ ^ 2| := abs_add_le _ _
      _ ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖ridgeFeatureVec B x i‖ ^ 2) * ‖d‖ ^ 2 + |c3| * ‖d‖ ^ 2 :=
        add_le_add h1 h2.le
      _ = C * ‖d‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hC0 : C = 0
  · refine Filter.Eventually.of_forall fun d ↦ (hrem_bound d).trans ?_
    simp only [hC0, zero_mul]; positivity
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin K)) (div_pos hε hC_pos)]
      with d hd
    have hd_norm : ‖d‖ ≤ ε / C := (mem_ball_zero_iff.mp hd).le
    calc ‖ridgeLeastSquaresRisk B x y c3 (a + d) - ridgeLeastSquaresRisk B x y c3 a -
          inner ℝ (ridgeGradCand B x y c3 a) d‖
        ≤ (C * ‖d‖) * ‖d‖ := by linarith [hrem_bound d, show C * ‖d‖ ^ 2 = (C * ‖d‖) * ‖d‖ by ring]
      _ ≤ (C * (ε / C)) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_norm hC_pos.le) (norm_nonneg d)
      _ = ε * ‖d‖ := by rw [mul_div_cancel₀ ε hC_pos.ne']

/-- Global differentiability of `ridgeLeastSquaresRisk B x y c3` over `ℝ`. -/
theorem differentiable_ridgeLeastSquaresRisk (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (c3 : ℝ) : Differentiable ℝ (ridgeLeastSquaresRisk B x y c3) :=
  fun a ↦ (hasGradientAt_ridgeLeastSquaresRisk B x y c3 a).differentiableAt

/-- Explicit vector formula for `gradient (ridgeLeastSquaresRisk B x y c3) a`. -/
theorem gradient_ridgeLeastSquaresRisk (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    (c3 : ℝ) (a : EuclideanSpace ℝ (Fin K)) :
    gradient (ridgeLeastSquaresRisk B x y c3) a =
      (EuclideanSpace.equiv (Fin K) ℝ).symm fun k ↦
        2 * (n : ℝ)⁻¹ * (∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i)) +
          2 * c3 * a k :=
  (hasGradientAt_ridgeLeastSquaresRisk B x y c3 a).gradient

@[simp, grind =] theorem gradient_ridgeLeastSquaresRisk_apply (B : Fin K → α → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (c3 : ℝ) (a : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    gradient (ridgeLeastSquaresRisk B x y c3) a k = 2 * (n : ℝ)⁻¹ *
      (∑ i : Fin n, ((∑ j : Fin K, a j * B j (x i)) - y i) * B k (x i)) + 2 * c3 * a k := by
  rw [gradient_ridgeLeastSquaresRisk]; rfl

/-- Polyak–Łojasiewicz inequality for `ridgeLeastSquaresRisk`: for `0 < c3` and
any global minimizer `aOpt` of `ridgeLeastSquaresRisk B x y c3`, every `a` satisfies
`4 * c3 * (F a - F aOpt) ≤ ‖gradient F a‖ ^ 2`. -/
theorem ridgeLeastSquaresRisk_polyak_lojasiewicz {B : Fin K → α → ℝ} {x : Fin n → α}
    {y : Fin n → ℝ} {c3 : ℝ} (hc3 : 0 < c3) {aOpt : EuclideanSpace ℝ (Fin K)}
    (haOpt : ∀ b, ridgeLeastSquaresRisk B x y c3 aOpt ≤ ridgeLeastSquaresRisk B x y c3 b)
    (a : EuclideanSpace ℝ (Fin K)) :
    4 * c3 * (ridgeLeastSquaresRisk B x y c3 a - ridgeLeastSquaresRisk B x y c3 aOpt) ≤
      ‖gradient (ridgeLeastSquaresRisk B x y c3) a‖ ^ 2 := by
  let F := ridgeLeastSquaresRisk B x y c3
  have hlocal : IsLocalMin F aOpt := (isMinOn_univ_iff.mpr haOpt).isLocalMin Filter.univ_mem
  have hgrad_opt : gradient F aOpt = 0 := by rw [gradient, hlocal.fderiv_eq_zero, map_zero]
  have hcand_eq_grad : ∀ v, ridgeGradCand B x y c3 v = gradient F v := fun v ↦ by
    ext k; rw [ridgeGradCand_apply, gradient_ridgeLeastSquaresRisk_apply]
  let d := a - aOpt
  have ha_eq : a = aOpt + d := (add_sub_cancel aOpt a).symm
  have hF_diff : F a - F aOpt = inner ℝ d (ridgeHessOp B x c3 d) := by
    have hexp := ridgeLeastSquaresRisk_add_eq B x y c3 aOpt d
    rw [← ha_eq, hcand_eq_grad aOpt, hgrad_opt, inner_zero_left, add_zero] at hexp
    change F a = F aOpt + inner ℝ d (ridgeHessOp B x c3 d) at hexp; linarith
  have hgrad_diff : gradient F a = (2 : ℝ) • ridgeHessOp B x c3 d := by
    have hzero : gradient F aOpt = 0 := hgrad_opt
    rw [← sub_zero (gradient F a), ← hzero, ← hcand_eq_grad a, ← hcand_eq_grad aOpt]
    have hsum_sub :
        (∑ i : Fin n, (inner ℝ a (ridgeFeatureVec B x i) - y i) • ridgeFeatureVec B x i) -
          (∑ i : Fin n, (inner ℝ aOpt (ridgeFeatureVec B x i) - y i) • ridgeFeatureVec B x i) =
          ∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) • ridgeFeatureVec B x i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, sub_sub_sub_cancel_right, ← inner_sub_left]
    simp only [ridgeGradCand, ridgeHessOp, d]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, hsum_sub, smul_add, smul_smul, smul_smul]
  let A : EuclideanSpace ℝ (Fin K) :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, inner ℝ d (ridgeFeatureVec B x i) • ridgeFeatureVec B x i
  have hhess_split : ridgeHessOp B x c3 d = A + c3 • d := rfl
  have hdA_nonneg : 0 ≤ inner ℝ d A := by
    simp only [A, real_inner_smul_right, inner_sum]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  rw [hF_diff, hgrad_diff, hhess_split, norm_smul, Real.norm_ofNat, mul_pow]
  have hquad_gen : ∀ u : EuclideanSpace ℝ (Fin K), 0 ≤ inner ℝ d u →
      c3 * inner ℝ d (u + c3 • d) ≤ ‖u + c3 • d‖ ^ 2 := fun u hdu ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_add_sq_real,
      real_inner_smul_right, norm_smul_of_nonneg hc3.le, mul_pow, real_inner_comm d u]
    linarith [sq_nonneg ‖u‖, mul_nonneg hc3.le hdu]
  linarith [hquad_gen A hdA_nonneg]

/-- For `0 < c3`, `ridgeLeastSquaresRisk B x y c3` attains its global minimum at some
`aOpt : EuclideanSpace ℝ (Fin K)` with `gradient (ridgeLeastSquaresRisk B x y c3) aOpt = 0`, and
every global minimizer `aOpt` satisfies the `4 * c3` Polyak–Łojasiewicz inequality.
-/
theorem exists_isMinOn_ridgeLeastSquaresRisk (B : Fin K → α → ℝ) (x : Fin n → α) (y : Fin n → ℝ)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (∃ aOpt : EuclideanSpace ℝ (Fin K),
      (∀ a, ridgeLeastSquaresRisk B x y c3 aOpt ≤ ridgeLeastSquaresRisk B x y c3 a) ∧
      gradient (ridgeLeastSquaresRisk B x y c3) aOpt = 0) ∧
    ∀ aOpt : EuclideanSpace ℝ (Fin K),
      (∀ a, ridgeLeastSquaresRisk B x y c3 aOpt ≤ ridgeLeastSquaresRisk B x y c3 a) →
      ∀ a : EuclideanSpace ℝ (Fin K),
        4 * c3 * (ridgeLeastSquaresRisk B x y c3 a - ridgeLeastSquaresRisk B x y c3 aOpt) ≤
          ‖gradient (ridgeLeastSquaresRisk B x y c3) a‖ ^ 2 := by
  let F := ridgeLeastSquaresRisk B x y c3
  have hF0_nonneg : 0 ≤ F 0 := ridgeLeastSquaresRisk_nonneg B x y hc3.le 0
  let R : ℝ := Real.sqrt (F 0 / c3)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hcont : ContinuousOn F (closedBall (0 : EuclideanSpace ℝ (Fin K)) R) :=
    (differentiable_ridgeLeastSquaresRisk B x y c3).continuous.continuousOn
  obtain ⟨aOpt, _, hmin_ball⟩ := IsCompact.exists_isMinOn (isCompact_closedBall 0 R)
    ⟨0, mem_closedBall_self hR_nonneg⟩ hcont
  have hmin_global : ∀ a : EuclideanSpace ℝ (Fin K), F aOpt ≤ F a := fun a ↦ by
    have haOpt_le_zero : F aOpt ≤ F 0 := isMinOn_iff.mp hmin_ball 0 (mem_closedBall_self hR_nonneg)
    by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin K)) R
    · exact isMinOn_iff.mp hmin_ball a ha
    · have hR_lt : R < ‖a‖ := by simpa [mem_closedBall_zero_iff] using ha
      have hsq_lt : F 0 / c3 < ‖a‖ ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg hF0_nonneg hc3.le)]
        exact sq_lt_sq₀ hR_nonneg (norm_nonneg a) |>.mpr hR_lt
      have hF0_lt_c3_norm : F 0 < c3 * ‖a‖ ^ 2 := (div_lt_iff₀' hc3).mp hsq_lt
      have hc3_norm_le_Fa : c3 * ‖a‖ ^ 2 ≤ F a := by
        change c3 * ‖a‖ ^ 2 ≤ ridgeLeastSquaresRisk B x y c3 a
        rw [ridgeLeastSquaresRisk_eq_inv_mul_sum, EuclideanSpace.real_norm_sq_eq]
        have hemp_nonneg :
            0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((∑ k : Fin K, a k * B k (x i)) - y i) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
      linarith
  have hgrad_opt : gradient F aOpt = 0 := by
    have hlocal : IsLocalMin F aOpt := (isMinOn_univ_iff.mpr hmin_global).isLocalMin Filter.univ_mem
    rw [gradient, hlocal.fderiv_eq_zero, map_zero]
  exact ⟨⟨aOpt, hmin_global, hgrad_opt⟩,
    fun bOpt hbOpt a ↦ ridgeLeastSquaresRisk_polyak_lojasiewicz hc3 hbOpt a⟩

end RidgeLeastSquares

/-! ### 2. Outer-Weight Projections, Block-Convex Telescoping, and PL Recursion -/

section OuterWeightCoords
variable {ι : Type*}

/-- Coordinate projection onto the outer-weight coordinates `{i : ι | isOuter i}` in
`EuclideanSpace ℝ ι`. -/
def projOuter (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun i ↦ if isOuter i then w i else 0

/-- Definitional expansion of `projOuter`. -/
theorem projOuter_def (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) :
    projOuter isOuter w = (EuclideanSpace.equiv ι ℝ).symm fun i ↦ if isOuter i then w i else 0 :=
  rfl

@[simp, grind =] theorem projOuter_apply (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) (i : ι) :
    projOuter isOuter w i = if isOuter i then w i else 0 := rfl
@[simp, grind =] theorem projOuter_zero (isOuter : ι → Bool) :
    projOuter isOuter (0 : EuclideanSpace ℝ ι) = 0 := by ext i; simp
@[simp, grind =] theorem projOuter_add (isOuter : ι → Bool) (u v : EuclideanSpace ℝ ι) :
    projOuter isOuter (u + v) = projOuter isOuter u + projOuter isOuter v := by
  ext i; by_cases h : isOuter i <;> simp [h]
@[simp, grind =] theorem projOuter_sub (isOuter : ι → Bool) (u v : EuclideanSpace ℝ ι) :
    projOuter isOuter (u - v) = projOuter isOuter u - projOuter isOuter v := by
  ext i; by_cases h : isOuter i <;> simp [h]
@[simp, grind =] theorem projOuter_smul (isOuter : ι → Bool) (c : ℝ) (u : EuclideanSpace ℝ ι) :
    projOuter isOuter (c • u) = c • projOuter isOuter u := by
  ext i; by_cases h : isOuter i <;> simp [h]
@[simp, grind =] theorem projOuter_idem (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) :
    projOuter isOuter (projOuter isOuter w) = projOuter isOuter w := by
  ext i; by_cases h : isOuter i <;> simp [h]

/-- Replaces the outer-weight coordinates `{i : ι | isOuter i}` of `w` by those of `aStar`,
leaving all inner-weight coordinates of `w` unchanged. -/
def replaceOuter (isOuter : ι → Bool) (w aStar : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun i ↦ if isOuter i then aStar i else w i

/-- Definitional expansion of `replaceOuter`. -/
theorem replaceOuter_def (isOuter : ι → Bool) (w aStar : EuclideanSpace ℝ ι) :
    replaceOuter isOuter w aStar =
      (EuclideanSpace.equiv ι ℝ).symm fun i ↦ if isOuter i then aStar i else w i := rfl

@[simp, grind =] theorem replaceOuter_apply (isOuter : ι → Bool) (w aStar : EuclideanSpace ℝ ι)
    (i : ι) : replaceOuter isOuter w aStar i = if isOuter i then aStar i else w i := rfl
@[simp, grind =] theorem projOuter_replaceOuter (isOuter : ι → Bool)
    (w aStar : EuclideanSpace ℝ ι) :
    projOuter isOuter (replaceOuter isOuter w aStar) = projOuter isOuter aStar := by
  ext i; by_cases h : isOuter i <;> simp [h]
@[simp, grind =] theorem replaceOuter_self (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) :
    replaceOuter isOuter w w = w := by ext i; by_cases h : isOuter i <;> simp [h]
@[simp, grind =] theorem replaceOuter_replaceOuter (isOuter : ι → Bool)
    (w a₁ a₂ : EuclideanSpace ℝ ι) :
    replaceOuter isOuter (replaceOuter isOuter w a₁) a₂ = replaceOuter isOuter w a₂ := by
  ext i; by_cases h : isOuter i <;> simp [h]

end OuterWeightCoords

section OuterWeightOptimization
variable {ι : Type*} [Fintype ι]

@[simp, grind =] theorem projOuter_gdStep (isOuter : ι → Bool) (F : EuclideanSpace ℝ ι → ℝ)
    (lam : ℝ) (a : EuclideanSpace ℝ ι) :
    projOuter isOuter (gdStep F lam a) =
      projOuter isOuter a - lam • projOuter isOuter (gradient F a) := by
  rw [gdStep_def, projOuter_sub, projOuter_smul]

/-- The squared Euclidean norm of `projOuter isOuter w` never exceeds `‖w‖ ^ 2`. -/
theorem norm_projOuter_sq_le (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) :
    ‖projOuter isOuter w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases h : isOuter i <;> simp [h, sq_nonneg]

/-- `projOuter isOuter` is nonexpansive in Euclidean norm: `‖projOuter isOuter w‖ ≤ ‖w‖`. -/
theorem norm_projOuter_le (isOuter : ι → Bool) (w : EuclideanSpace ℝ ι) :
    ‖projOuter isOuter w‖ ≤ ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_projOuter_sq_le isOuter w)

/-- Block-convex outer-weight gradient descent Cesàro telescoping: if `projOuter isOuter a0 = 0`,
`0 < L`, `1 ≤ t`, one-step gradient descent holds along `0, ..., t - 1`, and `F` is slicewise
convex in the outer coordinates relative to `aStar` along `0, ..., t - 1`, then
`F (gdIter F (1 / L) a0 t)` is bounded by the average over `s < t` of
`F (replaceOuter isOuter (gdIter F (1 / L) a0 s) aStar)` plus
`L * ‖projOuter isOuter aStar‖ ^ 2 / (2 * t)`. -/
theorem gdIter_outer_convex_telescope {isOuter : ι → Bool} {F : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    {t : ℕ} {a0 aStar : EuclideanSpace ℝ ι} (ha0 : projOuter isOuter a0 = 0) (hL : 0 < L)
    (ht : 1 ≤ t)
    (hdesc : ∀ s < t, F (gdIter F (1 / L) a0 (s + 1)) ≤
      F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2)
    (hconv : ∀ s < t,
      F (gdIter F (1 / L) a0 s) - F (replaceOuter isOuter (gdIter F (1 / L) a0 s) aStar) ≤
        inner ℝ (projOuter isOuter (gradient F (gdIter F (1 / L) a0 s)))
          (projOuter isOuter (gdIter F (1 / L) a0 s) - projOuter isOuter aStar)) :
    F (gdIter F (1 / L) a0 t) ≤
      (t : ℝ)⁻¹ * (∑ s ∈ Finset.range t, F (replaceOuter isOuter (gdIter F (1 / L) a0 s) aStar)) +
        L * ‖projOuter isOuter aStar‖ ^ 2 / (2 * (t : ℝ)) := by
  let w : ℕ → EuclideanSpace ℝ ι := gdIter F (1 / L) a0
  let p : ℕ → EuclideanSpace ℝ ι := fun s ↦ projOuter isOuter (w s)
  let pStar : EuclideanSpace ℝ ι := projOuter isOuter aStar
  have hmono_step : ∀ s < t, F (w (s + 1)) ≤ F (w s) := fun s hs ↦ by
    linarith [hdesc s hs, show 0 ≤ (1 / (2 * L)) * ‖gradient F (w s)‖ ^ 2 by positivity]
  have hstep_bound : ∀ s < t, F (w (s + 1)) ≤ F (replaceOuter isOuter (w s) aStar) +
      (L / 2) * (‖p s - pStar‖ ^ 2 - ‖p (s + 1) - pStar‖ ^ 2) := fun s hs ↦ by
    let g := projOuter isOuter (gradient F (w s))
    have hp_succ : p (s + 1) - pStar = (p s - pStar) - (1 / L) • g := by
      simp only [p, w, gdIter_succ, projOuter_gdStep, g]; abel
    have hnorm_succ : ‖p (s + 1) - pStar‖ ^ 2 =
        ‖p s - pStar‖ ^ 2 - (2 / L) * inner ℝ g (p s - pStar) + (1 / L ^ 2) * ‖g‖ ^ 2 := by
      rw [hp_succ, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hL), real_inner_comm (p s - pStar) g]; ring
    have hinner_eq : inner ℝ g (p s - pStar) =
        (L / 2) * (‖p s - pStar‖ ^ 2 - ‖p (s + 1) - pStar‖ ^ 2) + (1 / (2 * L)) * ‖g‖ ^ 2 := by
      rw [hnorm_succ]; field_simp [hL.ne']; ring
    have hg_le : (1 / (2 * L)) * ‖g‖ ^ 2 ≤ (1 / (2 * L)) * ‖gradient F (w s)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (norm_projOuter_sq_le isOuter _) (by positivity)
    have hcs := hconv s hs; have hds := hdesc s hs
    change F (w s) - F (replaceOuter isOuter (w s) aStar) ≤ inner ℝ g (p s - pStar) at hcs
    change F (w (s + 1)) ≤ F (w s) - (1 / (2 * L)) * ‖gradient F (w s)‖ ^ 2 at hds; linarith
  have hsum_wt : (t : ℝ) * F (w t) ≤ ∑ s ∈ Finset.range t, F (w (s + 1)) := by
    rw [show (t : ℝ) * F (w t) = ∑ _s ∈ Finset.range t, F (w t) by simp]
    exact Finset.sum_le_sum fun s hs ↦
      gdIter_le_of_step_le hmono_step (Nat.succ_le_of_lt (Finset.mem_range.mp hs)) le_rfl
  have hsum_rhs : ∑ s ∈ Finset.range t, F (w (s + 1)) ≤
      (∑ s ∈ Finset.range t, F (replaceOuter isOuter (w s) aStar)) + (L / 2) * ‖pStar‖ ^ 2 := by
    calc ∑ s ∈ Finset.range t, F (w (s + 1))
        ≤ ∑ s ∈ Finset.range t, (F (replaceOuter isOuter (w s) aStar) +
            (L / 2) * (‖p s - pStar‖ ^ 2 - ‖p (s + 1) - pStar‖ ^ 2)) :=
          Finset.sum_le_sum fun s hs ↦ hstep_bound s (Finset.mem_range.mp hs)
      _ = (∑ s ∈ Finset.range t, F (replaceOuter isOuter (w s) aStar)) +
          (L / 2) * (‖p 0 - pStar‖ ^ 2 - ‖p t - pStar‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub' (fun s ↦ ‖p s - pStar‖ ^ 2) t]
      _ ≤ (∑ s ∈ Finset.range t, F (replaceOuter isOuter (w s) aStar)) + (L / 2) * ‖pStar‖ ^ 2 := by
        have hp0 : p 0 = 0 := ha0
        rw [hp0, zero_sub, norm_neg]; linarith [show 0 ≤ (L / 2) * ‖p t - pStar‖ ^ 2 by positivity]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv := mul_le_mul_of_nonneg_left (hsum_wt.trans hsum_rhs) (inv_nonneg.mpr ht_pos.le)
  rw [inv_mul_cancel_left₀ ht_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_; dsimp only [w, pStar]; field_simp [ht_pos.ne']

private lemma gdIter_pl_recursion_aux {F : EuclideanSpace ℝ ι → ℝ} {L c3 : ℝ}
    {a0 : EuclideanSpace ℝ ι} {wStar : ℕ → EuclideanSpace ℝ ι} (hL : 0 < L) (hc3L : 2 * c3 ≤ L) :
    ∀ m : ℕ, (∀ s < m, F (gdIter F (1 / L) a0 (s + 1)) ≤
        F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2) →
      (∀ s < m, 4 * c3 * (F (gdIter F (1 / L) a0 s) - F (wStar s)) ≤
        ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2) →
      F (gdIter F (1 / L) a0 m) ≤ (1 - 2 * c3 / L) ^ m * F a0 +
        ∑ s ∈ Finset.range m, (2 * c3 / L) * (1 - 2 * c3 / L) ^ (m - 1 - s) * F (wStar s) := by
  intro m; induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro hdesc hpl
    have hq_nonneg : 0 ≤ 1 - 2 * c3 / L := sub_nonneg.mpr ((div_le_one hL).mpr hc3L)
    have hm_bound := ih (fun s hs ↦ hdesc s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hpl s (Nat.lt_succ_of_lt hs))
    have hstep_m : F (gdIter F (1 / L) a0 (m + 1)) ≤
        (1 - 2 * c3 / L) * F (gdIter F (1 / L) a0 m) + (2 * c3 / L) * F (wStar m) := by
      have hd := hdesc m (Nat.lt_succ_self m)
      have hp := mul_le_mul_of_nonneg_left (hpl m (Nat.lt_succ_self m))
        (show 0 ≤ 1 / (2 * L) by positivity)
      have hident : (1 / (2 * L)) * (4 * c3 * (F (gdIter F (1 / L) a0 m) - F (wStar m))) =
          (2 * c3 / L) * (F (gdIter F (1 / L) a0 m) - F (wStar m)) := by field_simp [hL.ne']; ring
      linarith
    have hmul_ih := mul_le_mul_of_nonneg_left hm_bound hq_nonneg
    calc F (gdIter F (1 / L) a0 (m + 1))
        ≤ (1 - 2 * c3 / L) * ((1 - 2 * c3 / L) ^ m * F a0 +
            ∑ s ∈ Finset.range m, (2 * c3 / L) * (1 - 2 * c3 / L) ^ (m - 1 - s) * F (wStar s)) +
            (2 * c3 / L) * F (wStar m) := hstep_m.trans (add_le_add_left hmul_ih _)
      _ = (1 - 2 * c3 / L) ^ (m + 1) * F a0 +
          ((∑ s ∈ Finset.range m, (2 * c3 / L) * (1 - 2 * c3 / L) ^ (m - s) * F (wStar s)) +
            (2 * c3 / L) * (1 - 2 * c3 / L) ^ 0 * F (wStar m)) := by
        rw [pow_succ', mul_add, add_assoc, Finset.mul_sum]; congr 1
        · ring
        · congr 1
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hexp : (m - 1 - s) + 1 = m - s := by have := Finset.mem_range.mp hs; omega
            calc (1 - 2 * c3 / L) * ((2 * c3 / L) * (1 - 2 * c3 / L) ^ (m - 1 - s) * F (wStar s))
                = (2 * c3 / L) * ((1 - 2 * c3 / L) ^ (m - 1 - s) * (1 - 2 * c3 / L)) *
                    F (wStar s) := by ring
              _ = (2 * c3 / L) * (1 - 2 * c3 / L) ^ (m - s) * F (wStar s) := by
                rw [← pow_succ, hexp]
          · simp
      _ = (1 - 2 * c3 / L) ^ (m + 1) * F a0 + ∑ s ∈ Finset.range (m + 1),
            (2 * c3 / L) * (1 - 2 * c3 / L) ^ (m + 1 - 1 - s) * F (wStar s) := by
        rw [Finset.sum_range_succ]; simp

/-- Companion Polyak–Łojasiewicz geometric risk recursion matching Section 4.2 Step 5 of
`arXiv:2210.01443`: when `1 ≤ t`, `0 < L`, `0 < c3`, `2 * c3 ≤ L`, one-step gradient descent holds
along `0, ..., t - 1`, and a `4 * c3` gradient lower bound holds relative to `wStar s` at each
step `s < t`, `F (gdIter F (1 / L) a0 t)` satisfies the geometric recursion bound together with
exact geometric weight summation, strict contraction `(1 - 2 * c3 / L) ^ t < 1`, and exponential
decay `(1 - 2 * c3 / L) ^ t ≤ Real.exp (-(2 * c3 / L) * t)`. -/
theorem gdIter_pl_recursion {F : EuclideanSpace ℝ ι → ℝ} {L c3 : ℝ} {t : ℕ}
    {a0 : EuclideanSpace ℝ ι} {wStar : ℕ → EuclideanSpace ℝ ι} (ht : 1 ≤ t) (hL : 0 < L)
    (hc3 : 0 < c3) (hc3L : 2 * c3 ≤ L)
    (hdesc : ∀ s < t, F (gdIter F (1 / L) a0 (s + 1)) ≤
      F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2)
    (hpl : ∀ s < t, 4 * c3 * (F (gdIter F (1 / L) a0 s) - F (wStar s)) ≤
      ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2) :
    F (gdIter F (1 / L) a0 t) ≤ (1 - 2 * c3 / L) ^ t * F a0 +
        ∑ k ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k * F (wStar (t - 1 - k)) ∧
      ∑ k ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k = 1 - (1 - 2 * c3 / L) ^ t ∧
      (1 - 2 * c3 / L) ^ t < 1 ∧
      (1 - 2 * c3 / L) ^ t ≤ Real.exp (-(2 * c3 / L) * (t : ℝ)) := by
  have hrec := gdIter_pl_recursion_aux hL hc3L t hdesc hpl
  have hreflect :
      ∑ s ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ (t - 1 - s) * F (wStar s) =
        ∑ k ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k * F (wStar (t - 1 - k)) := by
    refine (Finset.sum_range_reflect
      (fun s ↦ (2 * c3 / L) * (1 - 2 * c3 / L) ^ (t - 1 - s) * F (wStar s)) t).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hidx : t - 1 - (t - 1 - k) = k := by have := Finset.mem_range.mp hk; omega
    rw [hidx]
  have hq_nonneg : 0 ≤ 1 - 2 * c3 / L := sub_nonneg.mpr ((div_le_one hL).mpr hc3L)
  have hq_lt_one : 1 - 2 * c3 / L < 1 := sub_lt_self 1 (div_pos (mul_pos zero_lt_two hc3) hL)
  have hgeom : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k = 1 - (1 - 2 * c3 / L) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have hpow_lt : (1 - 2 * c3 / L) ^ t < 1 := pow_lt_one₀ hq_nonneg hq_lt_one (Nat.ne_of_gt ht)
  have hexp : (1 - 2 * c3 / L) ^ t ≤ Real.exp (-(2 * c3 / L) * (t : ℝ)) := by
    have hbase : 1 - 2 * c3 / L ≤ Real.exp (-(2 * c3 / L)) := by
      linarith [Real.add_one_le_exp (-(2 * c3 / L))]
    calc (1 - 2 * c3 / L) ^ t ≤ (Real.exp (-(2 * c3 / L))) ^ t := pow_le_pow_left₀ hq_nonneg hbase t
      _ = Real.exp (-(2 * c3 / L) * (t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  exact ⟨hreflect ▸ hrec, hgeom t, hpow_lt, hexp⟩

/-- Outer-weight projected specialization of `gdIter_pl_recursion`: since
`‖projOuter isOuter g‖ ^ 2 ≤ ‖g‖ ^ 2`, a `4 * c3` Polyak–Łojasiewicz lower bound on the outer
gradient `projOuter isOuter (gradient F (gdIter F (1 / L) a0 s))` suffices for the full geometric
recursion. -/
theorem gdIter_outer_pl_recursion {isOuter : ι → Bool} {F : EuclideanSpace ℝ ι → ℝ} {L c3 : ℝ}
    {t : ℕ} {a0 : EuclideanSpace ℝ ι} {wStar : ℕ → EuclideanSpace ℝ ι} (ht : 1 ≤ t) (hL : 0 < L)
    (hc3 : 0 < c3) (hc3L : 2 * c3 ≤ L)
    (hdesc : ∀ s < t, F (gdIter F (1 / L) a0 (s + 1)) ≤
      F (gdIter F (1 / L) a0 s) - (1 / (2 * L)) * ‖gradient F (gdIter F (1 / L) a0 s)‖ ^ 2)
    (hpl_outer : ∀ s < t, 4 * c3 * (F (gdIter F (1 / L) a0 s) - F (wStar s)) ≤
      ‖projOuter isOuter (gradient F (gdIter F (1 / L) a0 s))‖ ^ 2) :
    F (gdIter F (1 / L) a0 t) ≤ (1 - 2 * c3 / L) ^ t * F a0 +
        ∑ k ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k * F (wStar (t - 1 - k)) ∧
      ∑ k ∈ Finset.range t, (2 * c3 / L) * (1 - 2 * c3 / L) ^ k = 1 - (1 - 2 * c3 / L) ^ t ∧
      (1 - 2 * c3 / L) ^ t < 1 ∧
      (1 - 2 * c3 / L) ^ t ≤ Real.exp (-(2 * c3 / L) * (t : ℝ)) :=
  gdIter_pl_recursion ht hL hc3 hc3L hdesc fun s hs ↦
    (hpl_outer s hs).trans (norm_projOuter_sq_le isOuter _)

end OuterWeightOptimization

/-! ### 3. Hyperparameter Condition and Remark 2 -/

section HyperparamCond

/-- Joint hyperparameter coupling condition:
`2 * c3 * c6 ≥ 1`, `c4 * c5 ≥ 1`, and `4 * c4 * c6 ≤ 1`. -/
def SatisfiesHyperparamCond (c3 c4 c5 c6 : ℝ) : Prop :=
  1 ≤ 2 * c3 * c6 ∧ 1 ≤ c4 * c5 ∧ 4 * c4 * c6 ≤ 1

/-- Definitional expansion of `SatisfiesHyperparamCond`. -/
theorem satisfiesHyperparamCond_def (c3 c4 c5 c6 : ℝ) :
    SatisfiesHyperparamCond c3 c4 c5 c6 =
      (1 ≤ 2 * c3 * c6 ∧ 1 ≤ c4 * c5 ∧ 4 * c4 * c6 ≤ 1) := rfl

@[simp, grind =]
theorem satisfiesHyperparamCond_iff {c3 c4 c5 c6 : ℝ} :
    SatisfiesHyperparamCond c3 c4 c5 c6 ↔
      1 ≤ 2 * c3 * c6 ∧ 1 ≤ c4 * c5 ∧ 4 * c4 * c6 ≤ 1 := Iff.rfl

/-- Repaired Remark 2 witness: for every `c5 ≠ 0`, setting `c4 = 1 / c5`, `c6 = c5 / 4`, and
`c3 = 2 / c5` satisfies all three inequalities of `SatisfiesHyperparamCond` with equality. -/
theorem satisfiesHyperparamCond_repaired_remark2 {c5 : ℝ} (hc5 : c5 ≠ 0) :
    SatisfiesHyperparamCond (2 / c5) (1 / c5) c5 (c5 / 4) := by
  rw [satisfiesHyperparamCond_iff]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hc5]; norm_num)

/-- Counterexample to the literal formula `c3 = 1 / (8 * c5)` printed in Remark 2: for every
`c5 ≠ 0`, `2 * (1 / (8 * c5)) * (c5 / 4) = 1 / 16 < 1`, violating `1 ≤ 2 * c3 * c6`. -/
theorem not_satisfiesHyperparamCond_literal_remark2 {c5 : ℝ} (hc5 : c5 ≠ 0) :
    ¬ SatisfiesHyperparamCond (1 / (8 * c5)) (1 / c5) c5 (c5 / 4) := by
  rw [satisfiesHyperparamCond_iff]
  rintro ⟨h1, _, _⟩
  have heq : 2 * (1 / (8 * c5)) * (c5 / 4) = 1 / 16 := by field_simp [hc5]; ring
  linarith

end HyperparamCond

end Papers.arxiv_2210_01443

end
