/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Gradient
   Tracking: A Unified Approach to Smooth Distributed Optimization", arXiv:2202.09804v1,
   https://arxiv.org/abs/2202.09804v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09804.ConsensusAndSmoothness
public import Papers.arxiv_2202_09804.SpectralRadius3x3

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Counterexamples to Three Statement Discrepancies in Li and Su (`arXiv:2202.09804`)

This module constructs explicit, verified counterexamples on canonical carriers demonstrating that
three literal statements in Section III (`\label{convergence}`) and the Appendix (`\label{gra}`) of
`work8.tex` are false without repair:

1. **`errata_min_smooth_counterexample`**: Defining the aggregate smoothness parameter as
   $l = \min_{i \in \mathcal{V}} l_i$ instead of $l = \max_{i \in \mathcal{V}} l_i$ allows step
   sizes satisfying all conditions of Theorem 1 while CTA-UGT diverges geometrically.
2. **`errata_min_contract_counterexample`**: Defining the centralized gradient contraction factor
   as $\eta = \min\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}$ instead of
   $\max\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}$ falsifies Lemma 4 (`\label{gra}`).
3. **`errata_primitive_doublyStochastic_unit_singular_counterexample`**: A non-symmetric primitive
   doubly stochastic matrix $W$ can satisfy $\|W - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| = 1
   \notin (0, 1)$, contrary to the claim following Assumption 1 (`\label{W}`).

## Main declarations

* `Papers.arxiv_2202_09804.errata_min_smooth_counterexample`
* `Papers.arxiv_2202_09804.errata_min_contract_counterexample`
* `Papers.arxiv_2202_09804.errata_primitive_doublyStochastic_unit_singular_counterexample`

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`):
  - Section III (`\label{convergence}`), line 923 ($l = \min_{i \in \mathcal{V}} l_i$):
    `errata_min_smooth_counterexample`.
  - Section III (`\label{convergence}`), line 923 and Appendix (`\label{gra}`), line 1057
    ($\eta = \min\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}$):
    `errata_min_contract_counterexample`.
  - Section III (`\label{W}`), lines 908--910 ($\|W_r - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\|
    \in (0, 1)$): `errata_primitive_doublyStochastic_unit_singular_counterexample`.
-/

namespace Papers.arxiv_2202_09804

open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

public section

noncomputable section

section Helpers

private lemma hasGradientAt_const_mul_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (x : H) :
    HasGradientAt (fun z : H ↦ c * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) (c • x) x := by
  have h0 : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    hasFDerivAt_half_norm_sq x
  have hf : HasFDerivAt (fun z : H ↦ c * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) (c • innerSL ℝ x) x :=
    h0.const_smul c
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  convert hf using 1
  ext v
  simp

private lemma strongConvexOn_const_mul_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) :
    StrongConvexOn Set.univ c (fun z : H ↦ c * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
  refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_const_mul_half_norm_sq c z)).mpr fun x _ y _ ↦ ?_
  rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

private def ceW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]

private def ceGrad2 : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i x ↦ if i = 0 then x else (100 : ℝ) • x

private def ceX0 : AgentState 2 1 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ EuclideanSpace.single 0 (if i = 0 then (0 : ℝ) else 1)

private abbrev ceState (k : ℕ) : AgentState 2 1 × AgentState 2 1 :=
  ctaUGTSeq ceW2 ceW2 ceGrad2 (1 / 10) 0 ceX0 k

private def ceU (k : ℕ) : ℝ := (ceState k).1 0 0

private def ceV (k : ℕ) : ℝ := (ceState k).1 1 0

private def ceP (k : ℕ) : ℝ := (ceState k).2 0 0

private def ceQ (k : ℕ) : ℝ := (ceState k).2 1 0

private lemma ceU_zero : ceU 0 = 0 := by simp [ceU, ceState, ctaUGTSeq_zero, ceX0]

private lemma ceV_zero : ceV 0 = 1 := by simp [ceV, ceState, ctaUGTSeq_zero, ceX0]

private lemma ceP_zero : ceP 0 = 0 := by
  simp [ceP, ceState, ctaUGTSeq_zero, Optimization.networkGrad_apply, ceGrad2, ceX0]

private lemma ceQ_zero : ceQ 0 = 10 := by
  simp only [ceQ, ceState, ctaUGTSeq_zero, PiLp.smul_apply,
    Optimization.networkGrad_apply, ceGrad2, ceX0, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul]
  norm_num

private lemma ceU_succ (k : ℕ) :
    ceU (k + 1) = (3 / 4 : ℝ) * ceU k + (1 / 4 : ℝ) * ceV k - ceP k := by
  simp only [ceU, ceV, ceP, ceState, ctaUGTSeq_succ, ctaUGTStep_def,
    PiLp.sub_apply, kroneckerAction_apply, Fin.sum_univ_two, ceW2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private lemma ceV_succ (k : ℕ) :
    ceV (k + 1) = (1 / 4 : ℝ) * ceU k + (3 / 4 : ℝ) * ceV k - ceQ k := by
  simp only [ceU, ceV, ceQ, ceState, ctaUGTSeq_succ, ctaUGTStep_def,
    PiLp.sub_apply, kroneckerAction_apply, Fin.sum_univ_two, ceW2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private lemma ceP_succ (k : ℕ) :
    ceP (k + 1) = (3 / 4 : ℝ) * ceP k + (1 / 4 : ℝ) * ceQ k +
      (1 / 10 : ℝ) * (ceU (k + 1) - ceU k) := by
  rw [ceU_succ]
  dsimp only [ceP, ceState]
  rw [ctaUGTSeq_succ, ctaUGTStep_def]
  simp only [ceU, ceV, ceQ, ceState, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    kroneckerAction_apply, Optimization.networkGrad_apply, ceGrad2, ↓reduceIte,
    Fin.sum_univ_two, ceW2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, smul_eq_mul]

private lemma ceQ_succ (k : ℕ) :
    ceQ (k + 1) = (1 / 4 : ℝ) * ceP k + (3 / 4 : ℝ) * ceQ k +
      (10 : ℝ) * (ceV (k + 1) - ceV k) := by
  rw [ceV_succ]
  dsimp only [ceQ, ceState]
  rw [ctaUGTSeq_succ, ctaUGTStep_def]
  simp only [ceU, ceV, ceP, ceState, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    kroneckerAction_apply, Optimization.networkGrad_apply, ceGrad2, one_ne_zero, ↓reduceIte,
    Fin.sum_univ_two, ceW2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, smul_eq_mul]
  ring

private lemma ce_invariant (k : ℕ) :
    let s : ℝ := (-1 : ℝ) ^ (k + 1)
    let V : ℝ := s * ceV (k + 1)
    (3 / 2 : ℝ) ^ (k + 1) ≤ V ∧
      |s * ceU (k + 1)| ≤ (1 / 5 : ℝ) * V ∧
      |s * ceP (k + 1)| ≤ (1 / 2 : ℝ) * V ∧
      9 * V ≤ s * ceQ (k + 1) ∧
      s * ceQ (k + 1) ≤ 11 * V := by
  induction k with
  | zero =>
    have hu1 : ceU 1 = 1 / 4 := by
      rw [ceU_succ, ceU_zero, ceV_zero, ceP_zero]; norm_num
    have hv1 : ceV 1 = -37 / 4 := by
      rw [ceV_succ, ceU_zero, ceV_zero, ceQ_zero]; norm_num
    have hp1 : ceP 1 = 101 / 40 := by
      rw [ceP_succ, ceP_zero, ceQ_zero, hu1, ceU_zero]; norm_num
    have hq1 : ceQ 1 = -95 := by
      rw [ceQ_succ, ceP_zero, ceQ_zero, hv1, ceV_zero]; norm_num
    dsimp only
    rw [hu1, hv1, hp1, hq1]
    norm_num
  | succ k ih =>
    rcases ih with ⟨hV, hU, hP, hQlo, hQhi⟩
    set s : ℝ := (-1 : ℝ) ^ (k + 1)
    set U : ℝ := s * ceU (k + 1)
    set V : ℝ := s * ceV (k + 1)
    set P : ℝ := s * ceP (k + 1)
    set Q : ℝ := s * ceQ (k + 1)
    have hs_succ : (-1 : ℝ) ^ (k + 2) = -s := by
      simp [s, pow_succ]
    have hU_bounds : -(1 / 5 : ℝ) * V ≤ U ∧ U ≤ (1 / 5 : ℝ) * V := by
      have h := abs_le.mp hU
      exact ⟨by linarith, h.2⟩
    have hP_bounds : -(1 / 2 : ℝ) * V ≤ P ∧ P ≤ (1 / 2 : ℝ) * V := by
      have h := abs_le.mp hP
      exact ⟨by linarith, h.2⟩
    have hU'_eq : (-1 : ℝ) ^ (k + 2) * ceU (k + 2) =
        P - (3 / 4 : ℝ) * U - (1 / 4 : ℝ) * V := by
      rw [hs_succ, ceU_succ]
      dsimp only [U, V, P]
      ring
    have hV'_eq : (-1 : ℝ) ^ (k + 2) * ceV (k + 2) =
        Q - (1 / 4 : ℝ) * U - (3 / 4 : ℝ) * V := by
      rw [hs_succ, ceV_succ]
      dsimp only [U, V, Q]
      ring
    have hP'_eq : (-1 : ℝ) ^ (k + 2) * ceP (k + 2) =
        -(3 / 4 : ℝ) * P - (1 / 4 : ℝ) * Q +
          (1 / 10 : ℝ) * ((-1 : ℝ) ^ (k + 2) * ceU (k + 2) + U) := by
      rw [hs_succ, ceP_succ]
      dsimp only [U, P, Q]
      ring
    have hQ'_eq : (-1 : ℝ) ^ (k + 2) * ceQ (k + 2) =
        -(1 / 4 : ℝ) * P - (3 / 4 : ℝ) * Q +
          (10 : ℝ) * ((-1 : ℝ) ^ (k + 2) * ceV (k + 2) + V) := by
      rw [hs_succ, ceQ_succ]
      dsimp only [V, P, Q]
      ring
    dsimp only
    set U' : ℝ := (-1 : ℝ) ^ (k + 2) * ceU (k + 2)
    set V' : ℝ := (-1 : ℝ) ^ (k + 2) * ceV (k + 2)
    set P' : ℝ := (-1 : ℝ) ^ (k + 2) * ceP (k + 2)
    set Q' : ℝ := (-1 : ℝ) ^ (k + 2) * ceQ (k + 2)
    have hV'_lo : (82 / 10 : ℝ) * V ≤ V' := by linarith [hU_bounds.2, hQlo]
    have hV'_hi : V' ≤ (103 / 10 : ℝ) * V := by linarith [hU_bounds.1, hQhi]
    have hU'_lo : -(9 / 10 : ℝ) * V ≤ U' := by linarith [hP_bounds.1, hU_bounds.2]
    have hU'_hi : U' ≤ (9 / 10 : ℝ) * V := by linarith [hP_bounds.2, hU_bounds.1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc
        (3 / 2 : ℝ) ^ (k + 2) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) := by ring
        _ ≤ (3 / 2 : ℝ) * V := by gcongr
        _ ≤ V' := by linarith
    · rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_le]
      exact ⟨by linarith [hP_bounds.2, hQhi, hU'_lo, hU_bounds.1],
        by linarith [hP_bounds.1, hQlo, hU'_hi, hU_bounds.2]⟩
    · linarith [hP_bounds.2, hQhi]
    · linarith [hP_bounds.1, hQlo]

end Helpers

/-- **Erratum 1 (`work8.tex`, Section III `\label{convergence}`, line 923)**:
Defining the aggregate smoothness parameter as $l = \min_{i \in \mathcal{V}} l_i$ instead of
$l = \max_{i \in \mathcal{V}} l_i$ falsifies Theorem 1 (`\label{the1}`). On $n = 2, m = 1$ with
$f_0(x) = \frac{1}{2}\|x\|^2$ ($l_0 = 1$), $f_1(x) = 50\|x\|^2$ ($l_1 = 100$), doubly stochastic
primitive matrix $W = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$ ($\sigma_1 =
\sigma_2 = 1/2$), $\beta = 0$, and $\alpha = 1/10$, the step sizes satisfy the paper's literal
bounds with $l_{\min} = 1$, yet CTA-UGT diverges geometrically with
$\|\mathbf{x}^k\| \ge (3/2)^k$. -/
theorem errata_min_smooth_counterexample :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else (50 : ℝ) * ‖x‖ ^ 2
    let grad : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ if i = 0 then x else (100 : ℝ) • x
    let l : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 1 else 100
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    let lMin : ℝ := min (l 0 : ℝ) (l 1 : ℝ)
    let x₀ : AgentState 2 1 :=
      WithLp.toLp 2 fun i : Fin 2 ↦ EuclideanSpace.single 0 (if i = 0 then (0 : ℝ) else 1)
    W ∈ doublyStochastic ℝ (Fin 2) ∧
      W.IsPrimitive ∧
      ‖W - avgMat 2‖ = 1 / 2 ∧
      StrongConvexOn Set.univ (101 / 2 : ℝ) (globalObj f) ∧
      (∀ i x, HasGradientAt (f i) (grad i x) x) ∧
      (∀ i, LipschitzWith (l i) (grad i)) ∧
      IsMinOn (globalObj f) Set.univ 0 ∧
      lMin = 1 ∧
      0 ≤ (0 : ℝ) ∧
      (0 : ℝ) < betaUpperBound (1 / 2) (1 / 2) ∧
      0 < (1 / 10 : ℝ) ∧
      (1 / 10 : ℝ) < ctaAlphaUpperBound (1 / 2) (1 / 2) lMin (101 / 2) 0 ∧
      (ctaUGTSeq W W grad (1 / 10) 0 x₀ 2).1 ≠ consensusVec 2 0 ∧
      ∀ k : ℕ, (3 / 2 : ℝ) ^ k ≤ ‖(ctaUGTSeq W W grad (1 / 10) 0 x₀ k).1‖ := by
  intro f grad l W lMin x₀
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
    · fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hW_prim : W.IsPrimitive := by
    rw [Matrix.isPrimitive_iff]
    refine ⟨hW_ds.1, ⟨1, by omega, fun i j ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> simp [W]
  have hW_norm : ‖W - avgMat 2‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
      simp [PiLp.norm_sq_eq_of_L2, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, W, mul_pow]
      nlinarith [sq_nonneg (v 0 + v 1)]
    · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
      have hv_norm : ‖v‖ = Real.sqrt 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by norm_num)]
        simp [v, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        norm_num
      have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; positivity
      have hMv_norm : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ((W - avgMat 2) *ᵥ v)‖ =
          (1 / 2 : ℝ) * ‖v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
        rw [hv_norm, mul_pow, Real.sq_sqrt (by norm_num)]
        simp [v, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Matrix.mulVec, dotProduct, W]
        norm_num
      have hle := Matrix.l2_opNorm_mulVec (W - avgMat 2) v
      rw [hMv_norm] at hle
      exact le_of_mul_le_mul_right hle hv_pos
  have hf_eq : globalObj f = fun x : EuclideanSpace ℝ (Fin 1) ↦
      (101 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x
    simp only [globalObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hF_sc : StrongConvexOn Set.univ (101 / 2 : ℝ) (globalObj f) := by
    rw [hf_eq]
    exact strongConvexOn_const_mul_half_norm_sq (101 / 2 : ℝ)
  have hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x := by
    intro i x
    fin_cases i
    · change HasGradientAt (f 0) (grad 0 x) x
      have h1 : f 0 = fun z : EuclideanSpace ℝ (Fin 1) ↦
          (1 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        ext z; simp [f]
      rw [h1]
      simpa [grad] using hasGradientAt_const_mul_half_norm_sq (1 : ℝ) x
    · change HasGradientAt (f 1) (grad 1 x) x
      have h1 : f 1 = fun z : EuclideanSpace ℝ (Fin 1) ↦
          (100 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        ext z; simp [f]; ring
      rw [h1]
      simpa [grad] using hasGradientAt_const_mul_half_norm_sq (100 : ℝ) x
  have hlip : ∀ i, LipschitzWith (l i) (grad i) := by
    intro i
    fin_cases i
    · change LipschitzWith (l 0) (grad 0)
      have h1 : grad 0 = id := by ext z; simp [grad]
      have hl0 : l 0 = 1 := rfl
      rw [h1, hl0]
      exact LipschitzWith.id
    · change LipschitzWith (l 1) (grad 1)
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
      have hl1 : (l 1 : ℝ) = 100 := by simp [l]
      rw [hl1, dist_eq_norm, dist_eq_norm]
      simp only [grad, Fin.isValue, one_ne_zero, ↓reduceIte, ← smul_sub,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), le_rfl]
  have hmin : IsMinOn (globalObj f) Set.univ 0 := by
    intro x _
    rw [hf_eq]
    simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  have hlMin : lMin = 1 := by
    simp only [lMin, l, Fin.isValue, ↓reduceIte, one_ne_zero, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  have hbeta_pos : (0 : ℝ) < betaUpperBound (1 / 2) (1 / 2) := by
    rw [betaUpperBound_def]; norm_num
  have halpha_lt : (1 / 10 : ℝ) < ctaAlphaUpperBound (1 / 2) (1 / 2) lMin (101 / 2) 0 := by
    rw [hlMin, ctaAlphaUpperBound_def]
    refine lt_min (by norm_num) ?_
    have hsqrt : (1113 / 10 : ℝ) <
        Real.sqrt ((2 * (101 / 2) * 1) ^ 2 -
          4 * (1 ^ 3 + (101 / 2) * 1 ^ 2) *
            ((101 / 2) * (0 * (1 / 2) * (1 + 1 / 2) - (1 - 1 / 2) * (1 - 1 / 2)))) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hdiv : ∀ k : ℕ, (3 / 2 : ℝ) ^ k ≤ ‖(ctaUGTSeq W W grad (1 / 10) 0 x₀ k).1‖ := by
    have hW_eq : W = ceW2 := rfl
    have hgrad_eq : grad = ceGrad2 := rfl
    have hx₀_eq : x₀ = ceX0 := rfl
    rw [hW_eq, hgrad_eq, hx₀_eq]
    intro k
    cases k with
    | zero =>
      simp only [pow_zero, ctaUGTSeq_zero, ceX0]
      refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp
    | succ k =>
      obtain ⟨hV, _, _, _, _⟩ := ce_invariant k
      have hcoord : |ceV (k + 1)| ≤ ‖(ceState (k + 1)).1‖ := by
        have h1 : ‖(ceState (k + 1)).1 1‖ ≤ ‖(ceState (k + 1)).1‖ :=
          PiLp.norm_apply_le (ceState (k + 1)).1 1
        have h2 : |ceV (k + 1)| ≤ ‖(ceState (k + 1)).1 1‖ := by
          simpa [ceV, Real.norm_eq_abs] using PiLp.norm_apply_le ((ceState (k + 1)).1 1) 0
        exact h2.trans h1
      have habs : (-1 : ℝ) ^ (k + 1) * ceV (k + 1) ≤ |ceV (k + 1)| := by
        rcases neg_one_pow_eq_or ℝ (k + 1) with hs | hs <;> rw [hs]
        · simpa using le_abs_self (ceV (k + 1))
        · simpa using neg_le_abs (ceV (k + 1))
      exact hV.trans (habs.trans hcoord)
  have hne : (ctaUGTSeq W W grad (1 / 10) 0 x₀ 2).1 ≠ consensusVec 2 0 := by
    intro heq
    have hnorm : ‖(ctaUGTSeq W W grad (1 / 10) 0 x₀ 2).1‖ = 0 := by
      rw [heq, norm_consensusVec_eq, norm_zero, mul_zero]
    have hge := hdiv 2
    rw [hnorm] at hge
    norm_num at hge
  exact ⟨hW_ds, hW_prim, hW_norm, hF_sc, hgrad, hlip, hmin, hlMin, le_rfl, hbeta_pos,
    by norm_num, halpha_lt, hne, hdiv⟩

/-- **Erratum 2 (`work8.tex`, Section III `\label{convergence}` line 923 & Appendix
`\label{gra}` line 1057)**:
Defining $\eta = \min\{|1 - \alpha\mu|, |1 - \alpha\bar{l}|\}$ instead of
$\max\{|1 - \alpha\mu|, |1 - \alpha\bar{l}|\}$ makes Lemma 4 (`\label{gra}`) false. For
$F(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^1$ ($\mu = 1$, $\bar{l} = 10$, $x^* = 0$),
$\alpha = 1/10$, and $x = e_0$, the minimum formula gives $\eta = 0$ whereas
$\|x - \alpha \nabla F(x) - x^*\| = 9/10 > 0$. -/
theorem errata_min_contract_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let μ : ℝ := 1
    let lBar : ℝ := 10
    let α : ℝ := 1 / 10
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    StrongConvexOn Set.univ μ F ∧
      (∀ x, HasGradientAt F (g x) x) ∧
      LipschitzWith 10 g ∧
      IsMinOn F Set.univ 0 ∧
      min |1 - α * μ| |1 - α * lBar| = 0 ∧
      (min |1 - α * μ| |1 - α * lBar|) * ‖x - 0‖ < ‖(x - α • g x) - 0‖ := by
  intro F g μ lBar α x
  have hF_eq : F = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; simp [F]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]
    exact strongConvexOn_const_mul_half_norm_sq 1
  · intro z
    rw [hF_eq]
    simpa [g] using hasGradientAt_const_mul_half_norm_sq 1 z
  · exact LipschitzWith.id.weaken (by norm_num : (1 : ℝ≥0) ≤ 10)
  · intro z _
    simp only [Set.mem_ofPred_eq, F, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  · dsimp only [α, μ, lBar]
    norm_num
  · have hmin0 : min |1 - α * μ| |1 - α * lBar| = 0 := by dsimp only [α, μ, lBar]; norm_num
    rw [hmin0, zero_mul]
    have hstep : (x - α • g x) - 0 = (9 / 10 : ℝ) • x := by
      simp only [g, id_eq, sub_zero, α]
      module
    rw [hstep, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    have hx : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      simp [x]
    rw [hx]
    norm_num

/-- **Erratum 3 (`work8.tex`, Section III `\label{W}`, lines 908--910)**:
A non-symmetric primitive doubly stochastic matrix $W$ need not satisfy
$\|W - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$. For the $4 \times 4$ doubly stochastic
matrix $W$ with rows $(\frac{1}{2}, \frac{1}{2}, 0, 0)$ and $(0, 0, \frac{1}{2}, \frac{1}{2})$
repeated, $W^2 = \frac{1}{4}\mathbf{1}\mathbf{1}^\top > 0$ so $W$ is primitive, yet
$\|W - \frac{1}{4}\mathbf{1}\mathbf{1}^\top\| = 1 \notin (0, 1)$, as witnessed by
$v = (1, 1, -1, -1)^\top$. -/
theorem errata_primitive_doublyStochastic_unit_singular_counterexample :
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0, 0], ![0, 0, 1 / 2, 1 / 2],
        ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1 / 2, 1 / 2]]
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 1, -1, -1]
    W ∈ doublyStochastic ℝ (Fin 4) ∧
      W.IsPrimitive ∧
      ‖W - avgMat 4‖ = 1 ∧
      ‖W - avgMat 4‖ ∉ Set.Ioo (0 : ℝ) 1 ∧
      (W - avgMat 4) *ᵥ v = ![(1 : ℝ), -1, 1, -1] ∧
      ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm ((W - avgMat 4) *ᵥ v)‖ = ‖v‖ := by
  intro W v
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · fin_cases i <;> simp [W, Fin.sum_univ_four] <;> norm_num
    · fin_cases j <;> simp [W, Fin.sum_univ_four] <;> norm_num
  have hW_prim : W.IsPrimitive := by
    rw [Matrix.isPrimitive_iff]
    refine ⟨hW_ds.1, ⟨2, by omega, fun i j ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, W, Fin.sum_univ_four]
  have hv_norm : ‖v‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp [v, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    norm_num
  have hWv : (W - avgMat 4) *ᵥ v = ![(1 : ℝ), -1, 1, -1] := by
    ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, W, avgMat_apply] <;>
      norm_num
  have hWv_norm : ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm ((W - avgMat 4) *ᵥ v)‖ = ‖v‖ := by
    rw [hv_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp [hWv, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    norm_num
  have hW_norm : ‖W - avgMat 4‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [PiLp.norm_sq_eq_of_L2, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, W]
      nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 2), sq_nonneg (u 0 + u 3),
        sq_nonneg (u 1 + u 2), sq_nonneg (u 1 + u 3), sq_nonneg (u 2 - u 3)]
    · have hle := Matrix.l2_opNorm_mulVec (W - avgMat 4) v
      rw [hWv_norm, hv_norm] at hle
      linarith
  have hnot_ioo : ‖W - avgMat 4‖ ∉ Set.Ioo (0 : ℝ) 1 := by
    rw [hW_norm]
    simp
  exact ⟨hW_ds, hW_prim, hW_norm, hnot_ioo, hWv, hWv_norm⟩

end

end

end Papers.arxiv_2202_09804
