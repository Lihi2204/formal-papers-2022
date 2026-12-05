module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.StepExpectation

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conditional Surrogate Variance and One-Step Contraction Recurrence (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms the conditional surrogate prediction
variance bound, the expected squared step movement bound, and the one-step conditional MSE
recurrence combining the NTK spectral lower bound with $\mathbf{I}_{1,t}, \mathbf{I}_{2,t}$ for
Appendix D.5 of arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.lam0_le_one_of_le_eigenvalues₀`: proof that
  $\lambda_0 \le \lambda_{\min}(\mathbf{H}^\infty) \le 1$ under normalized patched data.
* `Papers.arxiv_2210_16105.surrogateCondPredVarBound`: $\theta$-factored surrogate variance bound
  satisfying $\theta \cdot \mathrm{surrogateCondPredVarBound} = \mathrm{surrogatePredVarBound}$.
* `Papers.arxiv_2210_16105.integral_norm_sq_predVec_sub_asyncDropStep_le`: expected squared step
  prediction change $\mathbb{E}_{\mathbf{M}}[\|\mathbf{u}_{\mathrm{curr}} -
  \mathbf{u}_{\mathrm{next}}\|_2^2]$.
* `Papers.arxiv_2210_16105.stepDropErr` and
  `Papers.arxiv_2210_16105.integral_norm_sq_predVec_asyncDropStep_sub_le`: one-step MSE
  contraction recurrence with contraction factor $1 - \frac{1}{3}\xi\theta\eta\lambda_0$.

## Source correspondence

* Appendix D.5 (`AsyncDrop.tex`, lines 1332–1509): step-wise squared-loss expansion, variance
  absorption, and one-step contraction recurrence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset Matrix
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Infinite-Width NTK Upper Bound and Conditional Surrogate Variance -/

/-- Under normalized patched inputs $\|\hat{\mathbf{x}}_i^{(j)}\|_2 \le 1$, any lower bound
$\lambda_0 \le \lambda_{\min}(\mathbf{H}^\infty)$ satisfies $\lambda_0 \le 1$. -/
theorem lam0_le_one_of_le_eigenvalues₀ {n p d : ℕ} (hn : 0 < n)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {lam0 : ℝ}
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩) :
    lam0 ≤ 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨i0⟩
  let e0 : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i : Fin n ↦ if i = i0 then (1 : ℝ) else 0)
  have he0_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin n, ‖e0 i‖ ^ 2) = ∑ i : Fin n, if i = i0 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |(if i = i0 then (1 : ℝ) else 0)| ^ 2 = if i = i0 then (1 : ℝ) else 0
      split_ifs <;> norm_num
    rw [hsum, Finset.sum_ite_eq' Finset.univ i0 (fun _ ↦ (1 : ℝ))]
    simp
  have hinner_e0 : ⟪e0, (infNtkMatrix X).toEuclideanLin e0⟫ = infNtkMatrix X i0 i0 := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct]
    have hterm : ∀ i : Fin n,
        (∑ x : Fin n, infNtkMatrix X i x * e0 x) * e0 i =
          if i = i0 then infNtkMatrix X i0 i0 else 0 := by
      intro i
      have hrow : (∑ x : Fin n, infNtkMatrix X i x * e0 x) = infNtkMatrix X i i0 := by
        have hif : ∀ x : Fin n,
            infNtkMatrix X i x * e0 x = if x = i0 then infNtkMatrix X i i0 else 0 := by
          intro x
          change infNtkMatrix X i x * (if x = i0 then (1 : ℝ) else 0) =
            if x = i0 then infNtkMatrix X i i0 else 0
          split_ifs with hx
          · subst hx; ring
          · ring
        simp_rw [hif, Finset.sum_ite_eq' Finset.univ i0 (fun _ ↦ infNtkMatrix X i i0)]
        simp
      rw [hrow]
      change infNtkMatrix X i i0 * (if i = i0 then (1 : ℝ) else 0) =
        if i = i0 then infNtkMatrix X i0 i0 else 0
      split_ifs with hi
      · subst hi; ring
      · ring
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i0 (fun _ ↦ infNtkMatrix X i0 i0)]
    simp
  have hray := (infNtkMatrix_isHermitian X).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e0
  simp only [Fintype.card_fin] at hray
  rw [he0_sq, mul_one, hinner_e0] at hray
  have hdiag : infNtkMatrix X i0 i0 ≤ 1 := (le_abs_self _).trans (abs_infNtkMatrix_le hX i0 i0)
  linarith

/-- Conditional surrogate prediction variance bound factored by
$\theta = \mathrm{activeProb}(\xi, S)$, satisfying
$\theta \cdot \mathrm{surrogateCondPredVarBound} = \mathrm{surrogatePredVarBound}$. -/
def surrogateCondPredVarBound (m n S : ℕ) (ξ κ R Brow : ℝ) : ℝ :=
  if activeProb ξ S = 0 then 0
  else 4 * (n : ℝ) * κ ^ 2 * (surrogateMixVarBound ξ S / activeProb ξ S) +
    (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2)

theorem surrogateCondPredVarBound_def (m n S : ℕ) (ξ κ R Brow : ℝ) :
    surrogateCondPredVarBound m n S ξ κ R Brow =
      if activeProb ξ S = 0 then 0
      else 4 * (n : ℝ) * κ ^ 2 * (surrogateMixVarBound ξ S / activeProb ξ S) +
        (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := rfl

@[simp] theorem surrogateCondPredVarBound_one (m n S : ℕ) (κ R Brow : ℝ) :
    surrogateCondPredVarBound m n S 1 κ R Brow = 0 := by
  rw [surrogateCondPredVarBound_def]
  split_ifs <;> simp

theorem surrogateCondPredVarBound_nonneg {m n S : ℕ} {ξ κ R Brow : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) :
    0 ≤ surrogateCondPredVarBound m n S ξ κ R Brow := by
  rw [surrogateCondPredVarBound_def]
  split_ifs with h0
  · exact le_rfl
  · have hθ : 0 ≤ activeProb ξ S := activeProb_nonneg hξ₀ hξ₁ S
    have hmix : 0 ≤ surrogateMixVarBound ξ S := surrogateMixVarBound_nonneg hξ₀ hξ₁ S
    positivity

theorem activeProb_mul_surrogateCondPredVarBound (m n S : ℕ) (ξ : I) (κ R Brow : ℝ) :
    activeProb (ξ : ℝ) S * surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow =
      surrogatePredVarBound m n S (ξ : ℝ) κ R Brow := by
  rw [surrogateCondPredVarBound_def, surrogatePredVarBound_def]
  by_cases hθ : activeProb (ξ : ℝ) S = 0
  · simp only [hθ, ite_true, mul_zero, zero_mul]
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · have h0 : surrogateMixVarBound (ξ : ℝ) 0 = 0 := by
        rw [surrogateMixVarBound_def, activeProb_def]
        simp only [pow_zero, sub_self, mul_zero, CharP.cast_eq_zero, zero_add, div_one]
        exact min_eq_left (mul_nonneg zero_le_two (sub_nonneg.mpr ξ.2.2))
      simp [h0]
    · have hpow : (1 - (ξ : ℝ)) ^ S = 1 := by rw [activeProb_def] at hθ; linarith
      have hξ0 : (ξ : ℝ) = 0 := by
        by_contra hne
        have hlt : 1 - (ξ : ℝ) < 1 := by
          have hpos : 0 < (ξ : ℝ) := lt_of_le_of_ne ξ.2.1 (Ne.symm hne)
          linarith
        have hplt : (1 - (ξ : ℝ)) ^ S < 1 :=
          pow_lt_one₀ (sub_nonneg.mpr ξ.2.2) hlt hSpos.ne'
        linarith
      simp only [hξ0, surrogateMixVarBound_def, sub_zero, mul_one,
        activeProb_def, one_pow, sub_self, mul_zero]
      rw [min_eq_left (by positivity)]
      ring
  · simp only [hθ, ite_false]
    rw [mul_add]
    congr 1
    · field_simp [hθ]
    · ring

theorem surrogateCondPredVarBound_le_of_pos {m n S : ℕ} (hS : 0 < S) {ξ κ R Brow : ℝ}
    (hξ_pos : 0 < ξ) (hξ₁ : ξ ≤ 1) :
    surrogateCondPredVarBound m n S ξ κ R Brow ≤
      8 * (n : ℝ) * κ ^ 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) +
        (1 - ξ) ^ 2 * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := by
  have h1ξ_le : (1 - ξ) ^ S ≤ 1 - ξ := by
    calc
      (1 - ξ) ^ S ≤ (1 - ξ) ^ 1 :=
          pow_le_pow_of_le_one (sub_nonneg.mpr hξ₁) (by linarith) hS
      _ = 1 - ξ := pow_one _
  have hξ_le_θ : ξ ≤ activeProb ξ S := by rw [activeProb_def]; linarith
  have hθ_pos : 0 < activeProb ξ S := lt_of_lt_of_le hξ_pos hξ_le_θ
  rw [surrogateCondPredVarBound_def]
  split_ifs with h0
  · exact absurd h0 hθ_pos.ne'
  have hdiv : surrogateMixVarBound ξ S / activeProb ξ S ≤
      2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) := by
    calc
      surrogateMixVarBound ξ S / activeProb ξ S
        ≤ (2 * (1 - ξ) / ((S : ℝ) + 1)) / activeProb ξ S :=
            div_le_div_of_nonneg_right (surrogateMixVarBound_le_div ξ S) hθ_pos.le
      _ ≤ (2 * (1 - ξ) / ((S : ℝ) + 1)) / ξ :=
            div_le_div_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hξ₁))
              (by positivity)) hξ_pos hξ_le_θ
      _ = 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) := by rw [div_div, mul_comm ((S : ℝ) + 1) ξ]
  rw [show 8 * (n : ℝ) * κ ^ 2 * (1 - ξ) / (ξ * ((S : ℝ) + 1)) =
      4 * (n : ℝ) * κ ^ 2 * (2 * (1 - ξ) / (ξ * ((S : ℝ) + 1))) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity)) le_rfl

/-! ### Part 2: Expected Squared Step Change and One-Step Contraction Recurrence -/

private lemma integrable_norm_sq_aggSurrogateGrad {n S m p d : ℕ} (ξ : I)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W r‖ ^ 2)
      (stepMaskMeasure S m ξ) := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin p, |a r j| *
    ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) * ‖X i j‖
  refine Integrable.of_bound
    ((measurable_aggSurrogateGrad a X y W r).norm.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_aggSurrogateGrad_le_univ_of_isBinaryMask hM a X y W r) 2

private lemma measurable_predVec_asyncDropStep {n S m p d : ℕ} (ξ η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦
      predVec ξ a X (asyncDropStep η M a X y W_curr W_del)) := by
  have hcont : Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) ↦ predVec ξ a X W) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_)
    exact (Continuous.inner continuous_const (continuous_apply r)).max continuous_const
  exact hcont.measurable.comp (measurable_asyncDropStep η a X y W_curr W_del)

private lemma integrable_norm_sq_predVec_sub_asyncDropStep {n S m p d : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦
        ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2)
      (stepMaskMeasure S m ξ) := by
  have hm : Measurable (fun M : Fin S → Fin m → ℝ ↦
      ‖predVec (ξ : ℝ) a X W_curr -
        predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2) :=
    ((measurable_const.sub
      (measurable_predVec_asyncDropStep (ξ : ℝ) η a X y W_curr W_del)).norm.pow_const 2)
  have hdom : Integrable (fun M : Fin S → Fin m → ℝ ↦
      (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2)
      (stepMaskMeasure S m ξ) :=
    (integrable_finsetSum Finset.univ fun r _ ↦
      integrable_norm_sq_aggSurrogateGrad ξ a X y W_del r).const_mul _
  refine hdom.mono hm.aestronglyMeasurable (ae_of_all _ fun M ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hlip := norm_predVec_sub_le (ξ : ℝ) ha hX W_curr (asyncDropStep η M a X y W_curr W_del)
  have hsq : ‖predVec (ξ : ℝ) a X W_curr -
        predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤
      (Real.sqrt n * |(ξ : ℝ)| *
        weightsFrobNorm (fun r ↦ W_curr r - asyncDropStep η M a X y W_curr W_del r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs, weightsFrobNorm_sq]
  have hsum : (∑ r : Fin m, ‖W_curr r - asyncDropStep η M a X y W_curr W_del r‖ ^ 2) =
      η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
        η • aggSurrogateGrad M a X y W_del r := by rw [asyncDropStep_def]; abel
    rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hsum]; ring

/-- Expected squared prediction change over one `AsyncDrop` step given any surrogate discrepancy
variance bound $V \ge 0$:
$\mathbb{E}_{\mathbf{M}}[\|\mathbf{u}_{\mathrm{curr}} - \mathbf{u}_{\mathrm{next}}\|_2^2] \le
2 n^2 \xi^2 \eta^2 (V + \theta \|\mathbf{u}_{\mathrm{del}} - \mathbf{y}\|_2^2)$. -/
theorem integral_norm_sq_predVec_sub_asyncDropStep_le {n S m p d : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d))
    {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ r : Fin m, ∫ M, filterActiveInd M r *
      ‖tildePredVec M a X W_del r - predVec (ξ : ℝ) a X W_del‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤ V) :
    ∫ M, ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤
      2 * (n : ℝ) ^ 2 * (ξ : ℝ) ^ 2 * η ^ 2 *
        (V + activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖ ^ 2) := by
  set μ := stepMaskMeasure S m ξ
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hz : ∀ M : Fin S → Fin 0 → ℝ,
        predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) = 0 := fun M ↦ by
      ext i; simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def]
    simp_rw [hz, norm_zero, zero_pow two_ne_zero, integral_zero]
    positivity
  have hpt : ∀ M : Fin S → Fin m → ℝ,
      ‖predVec (ξ : ℝ) a X W_curr -
        predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤
      (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 := by
    intro M
    have hlip := norm_predVec_sub_le (ξ : ℝ) ha hX W_curr (asyncDropStep η M a X y W_curr W_del)
    have hsq : ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤
        (Real.sqrt n * |(ξ : ℝ)| *
          weightsFrobNorm (fun r ↦ W_curr r - asyncDropStep η M a X y W_curr W_del r)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs, weightsFrobNorm_sq]
    have hsum : (∑ r : Fin m, ‖W_curr r - asyncDropStep η M a X y W_curr W_del r‖ ^ 2) =
        η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
          η • aggSurrogateGrad M a X y W_del r := by rw [asyncDropStep_def]; abel
      rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsum]; ring
  have hint_lhs := integrable_norm_sq_predVec_sub_asyncDropStep (S := S) ξ η ha hX y W_curr W_del
  have hint_g2 : ∀ r : Fin m, Integrable (fun M : Fin S → Fin m → ℝ ↦
      ‖aggSurrogateGrad M a X y W_del r‖ ^ 2) μ :=
    fun r ↦ integrable_norm_sq_aggSurrogateGrad ξ a X y W_del r
  have hint_rhs : Integrable (fun M : Fin S → Fin m → ℝ ↦
      (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 * ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hint_g2 r).const_mul _
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  calc
    ∫ M, ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ∂μ
      ≤ ∫ M, (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 *
          ∑ r : Fin m, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
    _ = (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 *
          ∑ r : Fin m, ∫ M, ‖aggSurrogateGrad M a X y W_del r‖ ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hint_g2 r]
    _ ≤ (n : ℝ) * (ξ : ℝ) ^ 2 * η ^ 2 *
          ∑ _r : Fin m, (2 * ((n : ℝ) / m) *
            (V + activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
          exact integral_norm_sq_aggSurrogateGrad_le_of_var ξ ha hX y W_del r (hV r)
    _ = 2 * (n : ℝ) ^ 2 * (ξ : ℝ) ^ 2 * η ^ 2 *
          (V + activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_ne]

/-- One-step additive dropout error neighborhood:
$\frac{128 (1 - \xi)^2 n^3 \kappa^2 d}{m \lambda_0} +
\mathrm{surrogateCondPredVarBound}(m, n, S, \xi, \kappa, R, B_{\mathrm{row}})$,
vanishing identically when $\xi = 1$. -/
def stepDropErr (m n d S : ℕ) (ξ κ R Brow lam0 : ℝ) : ℝ :=
  128 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
    surrogateCondPredVarBound m n S ξ κ R Brow

theorem stepDropErr_def (m n d S : ℕ) (ξ κ R Brow lam0 : ℝ) :
    stepDropErr m n d S ξ κ R Brow lam0 =
      128 * (1 - ξ) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
        surrogateCondPredVarBound m n S ξ κ R Brow := rfl

@[simp] theorem stepDropErr_one (m n d S : ℕ) (κ R Brow lam0 : ℝ) :
    stepDropErr m n d S 1 κ R Brow lam0 = 0 := by
  simp [stepDropErr_def]

theorem stepDropErr_nonneg {m n d S : ℕ} {ξ κ R Brow lam0 : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) (hlam0 : 0 ≤ lam0) :
    0 ≤ stepDropErr m n d S ξ κ R Brow lam0 := by
  rw [stepDropErr_def]
  exact add_nonneg (by positivity) (surrogateCondPredVarBound_nonneg hξ₀ hξ₁ hBrow)

private lemma two_mul_le_weighted {a b α : ℝ} (hα : 0 < α) :
    2 * a * b ≤ α * b ^ 2 + a ^ 2 / α := by
  have hsq : 0 ≤ (Real.sqrt α * b - a / Real.sqrt α) ^ 2 := sq_nonneg _
  have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hmul : 2 * (Real.sqrt α * b) * (a / Real.sqrt α) = 2 * a * b := by
    field_simp [hne]
  have hsq1 : (Real.sqrt α * b) ^ 2 = α * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]
  have hsq2 : (a / Real.sqrt α) ^ 2 = a ^ 2 / α := by rw [div_pow, Real.sq_sqrt hα.le]
  nlinarith

private lemma integrable_norm_stepI2 {n S m p d : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦
        ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖)
      (stepMaskMeasure S m ξ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hz : ∀ M : Fin S → Fin 0 → ℝ,
        stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) = 0 := fun M ↦ by
      ext i; simp [Finset.eq_empty_of_isEmpty]
    simp_rw [hz, norm_zero]
    exact integrable_const 0
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hz : ∀ M : Fin S → Fin m → ℝ,
        stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) = 0 := fun M ↦ by
      ext i; simp
    simp_rw [hz, norm_zero]
    exact integrable_const 0
  have hint_rhs : Integrable (fun M : Fin S → Fin m → ℝ ↦
      (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ _i : Fin n, ∑ _j : Fin p,
        ∑ r ∈ actFlipSet (X _i _j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖)
      (stepMaskMeasure S m ξ) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦
        (integrable_aggSurrogateGrad ξ a X y W_del r).norm).const_mul _)
  refine hint_rhs.mono
    (measurable_stepI2 (ξ : ℝ) η a X y R W₀ W_curr W_del).norm.aestronglyMeasurable
    (ae_of_all _ fun M ↦ ?_)
  have hpt : ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ≤
      (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
        ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖ := by
    have hl1 : ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ≤
        ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i| := by
      have hsq : ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤
          (∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr
            (asyncDropStep η M a X y W_curr W_del) i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin n, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i‖ ^ 2
            = ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr
                (asyncDropStep η M a X y W_curr W_del) i| ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
          _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsq
    refine hl1.trans ?_
    calc
      ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i|
        ≤ ∑ i : Fin n, ((ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ *
            ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [stepI2_apply, abs_mul, abs_of_nonneg ξ.2.1, mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ ξ.2.1
            calc
              |∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                  a r j * (relu ⟪X i j, W_curr r⟫ -
                    relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫)|
                ≤ ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                    |a r j| * |relu ⟪X i j, W_curr r⟫ -
                      relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                      (Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul]))
              _ ≤ ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                    ((p : ℝ) * Real.sqrt m)⁻¹ * (|η| * ‖aggSurrogateGrad M a X y W_del r‖) := by
                    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
                    rw [ha.abs_eq r j, one_div]
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hrel := (abs_relu_inner_sub_le (X i j) (W_curr r)
                      (asyncDropStep η M a X y W_curr W_del r)).trans
                      (mul_le_of_le_one_left (norm_nonneg _) (hX i j))
                    have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
                        η • aggSurrogateGrad M a X y W_del r := by rw [asyncDropStep_def]; abel
                    rwa [hdiff, norm_smul, Real.norm_eq_abs] at hrel
              _ = |η| * (((p : ℝ) * Real.sqrt m)⁻¹ *
                    ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                      ‖aggSurrogateGrad M a X y W_del r‖) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun _ _ ↦ ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ *
            ∑ i : Fin n, ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
              ‖aggSurrogateGrad M a X y W_del r‖ := by
            simp_rw [← Finset.mul_sum]
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _))]
  exact hpt

private lemma integrable_norm_sq_predVec_asyncDropStep_sub {n S m p d : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦
        ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ^ 2)
      (stepMaskMeasure S m ξ) := by
  have hm : Measurable (fun M : Fin S → Fin m → ℝ ↦
      ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ^ 2) :=
    ((measurable_predVec_asyncDropStep (ξ : ℝ) η a X y W_curr W_del).sub_const y).norm.pow_const 2
  have hdom : Integrable (fun M : Fin S → Fin m → ℝ ↦
      2 * ‖predVec (ξ : ℝ) a X W_curr - y‖ ^ 2 +
        2 * ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ ^ 2)
      (stepMaskMeasure S m ξ) :=
    (integrable_const _).add
      ((integrable_norm_sq_predVec_sub_asyncDropStep (S := S) ξ η ha hX y W_curr W_del).const_mul 2)
  refine hdom.mono hm.aestronglyMeasurable (ae_of_all _ fun M ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have htri : ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ≤
      ‖predVec (ξ : ℝ) a X W_curr - y‖ +
        ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖ := by
    have heq : predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y =
        (predVec (ξ : ℝ) a X W_curr - y) -
          (predVec (ξ : ℝ) a X W_curr -
            predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)) := by abel
    rw [heq]; exact norm_sub_le _ _
  have hsq : ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ^ 2 ≤
      (‖predVec (ξ : ℝ) a X W_curr - y‖ +
        ‖predVec (ξ : ℝ) a X W_curr -
          predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖predVec (ξ : ℝ) a X W_curr - y‖ -
    ‖predVec (ξ : ℝ) a X W_curr -
      predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)‖)]

/-- **One-step conditional MSE recurrence** (Appendix D.5): combining the NTK spectral lower bound
$\lambda_{\min}(\mathbf{H}(\mathbf{W}_{\mathrm{curr}})) \ge \lambda_0 / 2$ with the
$\mathbf{I}_{1,t}, \mathbf{I}_{2,t}$ decomposition, $\boldsymbol{\gamma}_{1,2,3}$ bounds, and
step-change variance estimate yields
$\mathbb{E}_{\mathbf{M}}[\|\mathbf{u}_{\mathrm{next}} - \mathbf{y}\|_2^2] \le
(1 - \frac{1}{3} \xi \theta \eta \lambda_0) \|\mathbf{u}_{\mathrm{curr}} - \mathbf{y}\|_2^2 +
\xi \theta \eta (\frac{33 n^3}{\lambda_0} \|\mathbf{W}_{\mathrm{del}} -
\mathbf{W}_{\mathrm{curr}}\|_F^2 + \mathrm{stepDropErr})$. -/
theorem integral_norm_sq_predVec_asyncDropStep_sub_le {n S m p d : ℕ} (ξ : I) {η : ℝ}
    (hn : 0 < n) (hm : 0 < m) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    {W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)} {κ R Brow B lam0 : ℝ}
    (hBrow : 0 ≤ Brow) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hlam0 : 0 < lam0) (hlam0_le : lam0 ≤ 1)
    (hflip_bd : 6 * (n : ℝ) * Real.sqrt n * (B / m) ≤ lam0 / 8)
    (hstep_eta : 4 * (n : ℝ) ^ 2 * η ≤ lam0 / 18)
    (hW_curr : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R)
    (hW_del : ∀ r : Fin m, ‖W_del r - W₀ r‖ ≤ R)
    (hW_next : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
      ∀ r : Fin m, ‖asyncDropStep η M a X y W_curr W_del r - W₀ r‖ ≤ R)
    (hfrob_curr : weightsFrobNorm W_curr ≤ κ * Real.sqrt (2 * m * d))
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (hlam : lam0 / 2 ≤ (ntkMatrix_isHermitian a X W_curr).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩) :
    ∫ M, ‖predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del) - y‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤
      (1 - (ξ : ℝ) * activeProb (ξ : ℝ) S * η * lam0 / 3) *
          ‖predVec (ξ : ℝ) a X W_curr - y‖ ^ 2 +
        (ξ : ℝ) * activeProb (ξ : ℝ) S * η *
          (33 * (n : ℝ) ^ 3 / lam0 * weightsFrobNorm (fun r ↦ W_del r - W_curr r) ^ 2 +
            stepDropErr m n d S (ξ : ℝ) κ R Brow lam0) := by
  set μ := stepMaskMeasure S m ξ
  set θ := activeProb (ξ : ℝ) S
  set Vc := surrogateCondPredVarBound m n S (ξ : ℝ) κ R Brow
  set V := surrogatePredVarBound m n S (ξ : ℝ) κ R Brow
  set u_c := predVec (ξ : ℝ) a X W_curr
  set u_d := predVec (ξ : ℝ) a X W_del
  set u_n : (Fin S → Fin m → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun M ↦ predVec (ξ : ℝ) a X (asyncDropStep η M a X y W_curr W_del)
  set D_y := ‖u_c - y‖
  set D_d := ‖u_d - y‖
  set Δ := weightsFrobNorm (fun r ↦ W_del r - W_curr r)
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hξ1 : (ξ : ℝ) ≤ 1 := ξ.2.2
  have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr hξ1
  have hθ0 : 0 ≤ θ := activeProb_nonneg hξ0 hξ1 S
  have hVc0 : 0 ≤ Vc := surrogateCondPredVarBound_nonneg hξ0 hξ1 hBrow
  have hV_eq : θ * Vc = V := activeProb_mul_surrogateCondPredVarBound m n S ξ κ R Brow
  have hV0 : 0 ≤ V := by rw [← hV_eq]; exact mul_nonneg hθ0 hVc0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn1 : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΔ0 : 0 ≤ Δ := weightsFrobNorm_nonneg _
  have hDy0 : 0 ≤ D_y := norm_nonneg _
  have hI1_int := integrable_stepI1 (S := S) ξ η a X y R W₀ W_curr W_del
  have hI2_int := integrable_norm_stepI2 (S := S) ξ η ha hX y R W₀ W_curr W_del
  have hun_int :=
    integrable_norm_sq_predVec_asyncDropStep_sub (S := S) ξ η ha hX y W_curr W_del
  have hstep_int :=
    integrable_norm_sq_predVec_sub_asyncDropStep (S := S) ξ η ha hX y W_curr W_del
  have hinner_int : Integrable (fun M : Fin S → Fin m → ℝ ↦
      -2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)⟫) μ :=
    ((innerSL ℝ (u_c - y)).integrable_comp hI1_int).const_mul (-2)
  have hpt : ∀ M : Fin S → Fin m → ℝ,
      ‖u_n M - y‖ ^ 2 ≤ D_y ^ 2 +
        (-2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)⟫) +
        2 * D_y * ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ +
        ‖u_c - u_n M‖ ^ 2 := by
    intro M
    have heq : u_n M - y = (u_c - y) - (u_c - u_n M) := by abel
    rw [heq, norm_sub_sq_real]
    have hsplit : u_c - u_n M =
        stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) +
          stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) :=
      predVec_sub_eq_stepI1_add_stepI2 (ξ : ℝ) a X R W₀ W_curr
        (asyncDropStep η M a X y W_curr W_del)
    rw [hsplit, inner_add_right]
    have hI2_bd : -⟪u_c - y, stepI2 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del)⟫ ≤
        D_y * ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    linarith
  have hint_sum : Integrable (fun M : Fin S → Fin m → ℝ ↦ D_y ^ 2 +
      (-2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)⟫) +
      2 * D_y * ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ +
      ‖u_c - u_n M‖ ^ 2) μ :=
    (((integrable_const _).add hinner_int).add (hI2_int.const_mul _)).add hstep_int
  have hmono := integral_mono hun_int hint_sum hpt
  have hsum_eq : (∫ M, D_y ^ 2 +
        (-2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del)⟫) +
        2 * D_y * ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ +
        ‖u_c - u_n M‖ ^ 2 ∂μ) =
      D_y ^ 2 + (-2 * ⟪u_c - y, ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del) ∂μ⟫) +
        2 * D_y *
          ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ∂μ +
        ∫ M, ‖u_c - u_n M‖ ^ 2 ∂μ := by
    have ha1 : Integrable (fun M : Fin S → Fin m → ℝ ↦
        D_y ^ 2 + (-2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del)⟫)) μ :=
      (integrable_const _).add hinner_int
    have ha2 : Integrable (fun M : Fin S → Fin m → ℝ ↦
        D_y ^ 2 + (-2 * ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del)⟫) +
        2 * D_y * ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖) μ :=
      ha1.add (hI2_int.const_mul _)
    have h_in :
        (∫ M, ⟪u_c - y, stepI1 (ξ : ℝ) a X R W₀ W_curr
            (asyncDropStep η M a X y W_curr W_del)⟫ ∂μ) =
          ⟪u_c - y, ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr
            (asyncDropStep η M a X y W_curr W_del) ∂μ⟫ :=
      (innerSL ℝ (u_c - y)).integral_comp_comm hI1_int
    rw [integral_add ha2 hstep_int, integral_add ha1 (hI2_int.const_mul _),
      integral_add (integrable_const _) hinner_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul (-2), integral_const_mul (2 * D_y), h_in]
  rw [hsum_eq] at hmono
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hI1_bound :
      -2 * ⟪u_c - y, ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr
          (asyncDropStep η M a X y W_curr W_del) ∂μ⟫ ≤
        (ξ : ℝ) * θ * η * (-lam0 * D_y ^ 2 +
          4 * (n : ℝ) * (B / m) * D_y ^ 2 +
          (lam0 / 8) * D_y ^ 2 +
          128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
          16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2) := by
    rw [integral_stepI1_eq ξ η a X y W₀ W_curr W_del hW_curr hW_next]
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right]
    have hmat_sub : (ntkMatrix a X W_curr - ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin
          (u_c - y) =
        (ntkMatrix a X W_curr).toEuclideanLin (u_c - y) -
          (ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin (u_c - y) := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hmat_sub, inner_sub_right]
    have hray :=
      (ntkMatrix_isHermitian a X W_curr).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
        (u_c - y)
    simp only [Fintype.card_fin] at hray
    have hntk_lb : (lam0 / 2) * D_y ^ 2 ≤
        ⟪u_c - y, (ntkMatrix a X W_curr).toEuclideanLin (u_c - y)⟫ :=
      (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)).trans hray
    have hflip_ub : ⟪u_c - y, (ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin (u_c - y)⟫ ≤
        (n : ℝ) * (B / m) * D_y ^ 2 :=
      (le_abs_self _).trans (abs_inner_toEuclideanLin_ntkFlipMatrix_le ha hX W₀ W_curr hB hflip _)
    have hg1_bd := norm_gamma1_le (S := S) ξ η ha hX R W₀ W_curr
    have hg2_bd := norm_gamma2_le (S := S) ξ η ha hX y W₀ W_curr W_del hB hW_curr hW_del hflip
    have hg3_bd := norm_gamma3_le (S := S) ξ η ha hX R W₀ W_curr W_del
    rw [abs_of_nonneg hη] at hg1_bd hg2_bd hg3_bd
    have hg1_inner : -2 * ⟪u_c - y, gamma1 (ξ : ℝ) S η a X R W₀ W_curr⟫ ≤
        2 * D_y * ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ := by
      calc
        -2 * ⟪u_c - y, gamma1 (ξ : ℝ) S η a X R W₀ W_curr⟫
          ≤ 2 * |⟪u_c - y, gamma1 (ξ : ℝ) S η a X R W₀ W_curr⟫| := by
              linarith only [neg_le_abs ⟪u_c - y, gamma1 (ξ : ℝ) S η a X R W₀ W_curr⟫]
        _ ≤ 2 * (D_y * ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ = _ := by ring
    have hg2_inner : -2 * ⟪u_c - y, gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del⟫ ≤
        2 * D_y * ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ := by
      calc
        -2 * ⟪u_c - y, gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del⟫
          ≤ 2 * |⟪u_c - y, gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del⟫| := by
              linarith only [neg_le_abs ⟪u_c - y, gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del⟫]
        _ ≤ 2 * (D_y * ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ = _ := by ring
    have hg3_inner : -2 * ⟪u_c - y, gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del⟫ ≤
        2 * D_y * ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖ := by
      calc
        -2 * ⟪u_c - y, gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del⟫
          ≤ 2 * |⟪u_c - y, gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del⟫| := by
              linarith only [neg_le_abs ⟪u_c - y, gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del⟫]
        _ ≤ 2 * (D_y * ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ = _ := by ring
    have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hfrob_div : (n : ℝ) / m * weightsFrobNorm W_curr ≤
        κ * (n : ℝ) * Real.sqrt (2 * d / m) := by
      calc
        (n : ℝ) / m * weightsFrobNorm W_curr
          ≤ (n : ℝ) / m * (κ * Real.sqrt (2 * m * d)) := by gcongr
        _ = κ * (n : ℝ) * Real.sqrt (2 * d / m) := by
            rw [show (2 : ℝ) * m * d = (m : ℝ) * (2 * d) by ring,
              Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_div (by positivity)]
            field_simp [hsm_ne, hm_ne]
            rw [Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    have hW_pp : 2 * (2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m)) *
          D_y ≤
        (lam0 / 16) * D_y ^ 2 +
          128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) := by
      have hpp := two_mul_le_weighted
        (a := 2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m))
        (b := D_y) (show 0 < lam0 / 16 by positivity)
      refine hpp.trans_eq ?_
      congr 1
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
      field_simp [hlam0.ne', hm_ne]
      ring
    have hΔ_coeff : (ξ : ℝ) * Real.sqrt n * (n : ℝ) * Δ +
          (1 - (ξ : ℝ)) * Real.sqrt n * ((n : ℝ) / m * Δ) ≤
        Real.sqrt n * (n : ℝ) * Δ := by
      have hdiv_le : (n : ℝ) / m * Δ ≤ (n : ℝ) * Δ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg n)
          (inv_le_one_of_one_le₀ hm1)) hΔ0
      nlinarith only [mul_nonneg h1ξ (Real.sqrt_nonneg n), hdiv_le]
    have hΔ_pp : 2 * (Real.sqrt n * (n : ℝ) * Δ) * D_y ≤
        (lam0 / 16) * D_y ^ 2 + 16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 := by
      have hpp := two_mul_le_weighted (a := Real.sqrt n * (n : ℝ) * Δ) (b := D_y)
        (show 0 < lam0 / 16 by positivity)
      refine hpp.trans_eq ?_
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hlam0.ne']
    have hξθη0 : 0 ≤ (ξ : ℝ) * θ * η := by positivity
    have h123 : 2 * D_y * (‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ +
          ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ +
          ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖) ≤
        (ξ : ℝ) * θ * η * (2 * (n : ℝ) * (B / m) * D_y ^ 2 +
          (lam0 / 8) * D_y ^ 2 +
          128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
          16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2) := by
      have hg_sum : ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ +
            ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ +
            ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖ ≤
          (ξ : ℝ) * θ * η * ((n : ℝ) * (B / m) * D_y +
            2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m) +
            Real.sqrt n * (n : ℝ) * Δ) := by
        have hg1_le : ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ ≤
            (ξ : ℝ) * θ * η *
              ((1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m)) := by
          refine hg1_bd.trans ?_
          have hmul : Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * θ * η *
                ((n : ℝ) / m * weightsFrobNorm W_curr)) ≤
              Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * θ * η *
                (κ * (n : ℝ) * Real.sqrt (2 * d / m))) := by
            gcongr
          exact hmul.trans_eq (by ring)
        have hg3_le : ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖ ≤
            (ξ : ℝ) * θ * η * ((1 - (ξ : ℝ)) * Real.sqrt n * ((n : ℝ) / m * Δ) +
              (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m)) := by
          refine hg3_bd.trans ?_
          have h1 : (n : ℝ) / m * Δ + (n : ℝ) / m * weightsFrobNorm W_curr ≤
              (n : ℝ) / m * Δ + κ * (n : ℝ) * Real.sqrt (2 * d / m) := add_le_add le_rfl hfrob_div
          have h2 : Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * θ * η *
                ((n : ℝ) / m * Δ + (n : ℝ) / m * weightsFrobNorm W_curr)) ≤
              Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * θ * η *
                ((n : ℝ) / m * Δ + κ * (n : ℝ) * Real.sqrt (2 * d / m))) := by
            gcongr
          exact h2.trans_eq (by ring)
        have hg2_eq : Real.sqrt n * ((ξ : ℝ) ^ 2 * θ * η * (n : ℝ) * Δ +
              (ξ : ℝ) * θ * η * (B / m) * Real.sqrt n * D_y) =
            (ξ : ℝ) * θ * η * ((n : ℝ) * (B / m) * D_y +
              (ξ : ℝ) * Real.sqrt n * (n : ℝ) * Δ) := by
          calc
            Real.sqrt n * ((ξ : ℝ) ^ 2 * θ * η * (n : ℝ) * Δ +
                  (ξ : ℝ) * θ * η * (B / m) * Real.sqrt n * D_y)
              = (ξ : ℝ) * θ * η * ((B / m) * (Real.sqrt n * Real.sqrt n) * D_y +
                  (ξ : ℝ) * Real.sqrt n * (n : ℝ) * Δ) := by ring
            _ = (ξ : ℝ) * θ * η * ((n : ℝ) * (B / m) * D_y +
                  (ξ : ℝ) * Real.sqrt n * (n : ℝ) * Δ) := by
                  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
        rw [hg2_eq] at hg2_bd
        have hstep : ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ +
              ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ +
              ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖ ≤
            (ξ : ℝ) * θ * η * ((n : ℝ) * (B / m) * D_y +
              2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m) +
              ((ξ : ℝ) * Real.sqrt n * (n : ℝ) * Δ +
                (1 - (ξ : ℝ)) * Real.sqrt n * ((n : ℝ) / m * Δ))) := by
          linarith only [hg1_le, hg2_bd, hg3_le]
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith only [hΔ_coeff]) hξθη0)
      calc
        2 * D_y * (‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ +
            ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ +
            ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖)
          ≤ 2 * D_y * ((ξ : ℝ) * θ * η * ((n : ℝ) * (B / m) * D_y +
              2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m) +
              Real.sqrt n * (n : ℝ) * Δ)) := by gcongr
        _ = (ξ : ℝ) * θ * η * (2 * (n : ℝ) * (B / m) * D_y ^ 2 +
              2 * (2 * (1 - (ξ : ℝ)) * Real.sqrt n * (n : ℝ) * κ * Real.sqrt (2 * d / m)) * D_y +
              2 * (Real.sqrt n * (n : ℝ) * Δ) * D_y) := by ring
        _ ≤ (ξ : ℝ) * θ * η * (2 * (n : ℝ) * (B / m) * D_y ^ 2 +
              ((lam0 / 16) * D_y ^ 2 +
                128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0)) +
              ((lam0 / 16) * D_y ^ 2 + 16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2)) := by
              gcongr
        _ = _ := by ring
    linarith only [mul_le_mul_of_nonneg_left hntk_lb hξθη0,
      mul_le_mul_of_nonneg_left hflip_ub hξθη0, hg1_inner, hg2_inner, hg3_inner, h123]
  have hDd_le : D_d ≤ Real.sqrt n * (ξ : ℝ) * Δ + D_y := by
    have htri : D_d ≤ ‖u_d - u_c‖ + D_y := by
      have heq : u_d - y = (u_d - u_c) + (u_c - y) := by abel
      dsimp only [D_d, D_y]; rw [heq]; exact norm_add_le _ _
    have hpred := norm_predVec_sub_le (ξ : ℝ) ha hX W_del W_curr
    have hΔeq : weightsFrobNorm (fun r ↦ W_del r - W_curr r) = Δ := rfl
    rw [abs_of_nonneg hξ0, hΔeq] at hpred
    linarith only [htri, hpred]
  have hI2_bound : 2 * D_y * ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr
        (asyncDropStep η M a X y W_curr W_del)‖ ∂μ ≤
      (ξ : ℝ) * θ * η * (2 * (n : ℝ) * Real.sqrt n * (B / m) * D_y ^ 2 +
        (lam0 / 24) * D_y ^ 2 + (1 / 48) * Vc +
        (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2) := by
    have hV_spec : ∀ r : Fin m, ∫ M, filterActiveInd M r *
        ‖tildePredVec M a X W_del r - predVec (ξ : ℝ) a X W_del‖ ^ 2 ∂μ ≤ V :=
      fun r ↦ integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le
        ξ ha hX hBrow hW_del hinner hrow r
    have hI2_base := integral_norm_stepI2_le_of_var ξ η ha hX y W₀ W_curr W_del hB hflip hV_spec
    rw [abs_of_nonneg hη] at hI2_base
    have hsqrt_V : Real.sqrt (θ * V) = θ * Real.sqrt Vc := by
      rw [← hV_eq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0]
    rw [hsqrt_V] at hI2_base
    have h2B : 2 * (n : ℝ) * Real.sqrt n * (B / m) ≤ lam0 / 24 := by linarith only [hflip_bd]
    have hpp_Vc : (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * Real.sqrt Vc ≤
        (lam0 / 48) * D_y ^ 2 + (1 / 48) * Vc := by
      have h1 : (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * Real.sqrt Vc ≤
          (lam0 / 24) * (D_y * Real.sqrt Vc) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2B (mul_nonneg hDy0 (Real.sqrt_nonneg _))
      have h2 : 2 * D_y * Real.sqrt Vc ≤ D_y ^ 2 + Vc := by
        nlinarith only [sq_nonneg (D_y - Real.sqrt Vc), Real.sq_sqrt hVc0]
      have h3 : (lam0 / 24) * (D_y * Real.sqrt Vc) ≤ (lam0 / 48) * D_y ^ 2 + (lam0 / 48) * Vc := by
        nlinarith only [hlam0.le, h2]
      have h4 : (lam0 / 48) * Vc ≤ (1 / 48) * Vc := by nlinarith only [hlam0_le, hVc0]
      linarith only [h1, h3, h4]
    have hpp_Δ : (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * (Real.sqrt n * (ξ : ℝ) * Δ) ≤
        (lam0 / 48) * D_y ^ 2 + (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2 := by
      have h1 : (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * (Real.sqrt n * (ξ : ℝ) * Δ) ≤
          (lam0 / 24) * (D_y * (Real.sqrt n * (ξ : ℝ) * Δ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2B (by positivity)
      have h2 : 2 * D_y * (Real.sqrt n * (ξ : ℝ) * Δ) ≤ D_y ^ 2 + (Real.sqrt n * (ξ : ℝ) * Δ) ^ 2 :=
        by nlinarith only [sq_nonneg (D_y - Real.sqrt n * (ξ : ℝ) * Δ)]
      have h3 : (lam0 / 24) * (D_y * (Real.sqrt n * (ξ : ℝ) * Δ)) ≤
          (lam0 / 48) * D_y ^ 2 + (lam0 / 48) * (Real.sqrt n * (ξ : ℝ) * Δ) ^ 2 := by
        nlinarith only [hlam0.le, h2]
      have h4 : (lam0 / 48) * (Real.sqrt n * (ξ : ℝ) * Δ) ^ 2 ≤
          (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hξsq : (ξ : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hξ0 hξ1
        have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1, hn_sq]
        have hlam_inv : lam0 ≤ 1 / lam0 := by
          rw [le_div_iff₀ hlam0]; nlinarith only [hlam0_le, hlam0.le]
        calc
          (lam0 / 48) * ((n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2)
            ≤ (lam0 / 48) * ((n : ℝ) ^ 3 * 1 * Δ ^ 2) := by gcongr
          _ = (lam0 / 48) * (n : ℝ) ^ 3 * Δ ^ 2 := by ring
          _ ≤ (1 / lam0 / 48) * (n : ℝ) ^ 3 * Δ ^ 2 := by gcongr
          _ = (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2 := by ring
      linarith only [h1, h3, h4]
    have hI2_step :
        ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ∂μ ≤
          (ξ : ℝ) * η * (n : ℝ) * Real.sqrt n * (B / m) *
            (θ * Real.sqrt Vc + θ * (Real.sqrt n * (ξ : ℝ) * Δ + D_y)) := by
      refine hI2_base.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change θ * Real.sqrt Vc + θ * D_d ≤
        θ * Real.sqrt Vc + θ * (Real.sqrt n * (ξ : ℝ) * Δ + D_y)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDd_le hθ0)
    calc
      2 * D_y * ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ∂μ
        ≤ 2 * D_y * ((ξ : ℝ) * η * (n : ℝ) * Real.sqrt n * (B / m) *
            (θ * Real.sqrt Vc + θ * (Real.sqrt n * (ξ : ℝ) * Δ + D_y))) :=
            mul_le_mul_of_nonneg_left hI2_step (by positivity)
      _ = (ξ : ℝ) * θ * η * (2 * (n : ℝ) * Real.sqrt n * (B / m) * D_y ^ 2 +
            (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * Real.sqrt Vc +
            (2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y * (Real.sqrt n * (ξ : ℝ) * Δ)) := by ring
      _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith only [hpp_Vc, hpp_Δ]
  have hstep_bound : ∫ M, ‖u_c - u_n M‖ ^ 2 ∂μ ≤
      (ξ : ℝ) * θ * η * ((lam0 / 18) * D_y ^ 2 + (1 / 36) * Vc +
        (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2) := by
    have hV_spec : ∀ r : Fin m, ∫ M, filterActiveInd M r *
        ‖tildePredVec M a X W_del r - predVec (ξ : ℝ) a X W_del‖ ^ 2 ∂μ ≤ V :=
      fun r ↦ integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le
        ξ ha hX hBrow hW_del hinner hrow r
    have hsq_base :=
      integral_norm_sq_predVec_sub_asyncDropStep_le ξ η ha hX y W_curr W_del hV0 hV_spec
    have hDd_sq : D_d ^ 2 ≤ 2 * D_y ^ 2 + 2 * (n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2 := by
      have h1 : D_d ^ 2 ≤ (Real.sqrt n * (ξ : ℝ) * Δ + D_y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDd_le 2
      have h2 : (Real.sqrt n * (ξ : ℝ) * Δ + D_y) ^ 2 ≤
          2 * D_y ^ 2 + 2 * (Real.sqrt n * (ξ : ℝ) * Δ) ^ 2 := by
        nlinarith only [sq_nonneg (Real.sqrt n * (ξ : ℝ) * Δ - D_y)]
      have h3 : (Real.sqrt n * (ξ : ℝ) * Δ) ^ 2 = (n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith only [h1, h2, h3]
    have h2eta : 2 * (n : ℝ) ^ 2 * (ξ : ℝ) * η ≤ lam0 / 36 := by
      have h1 : 2 * (n : ℝ) ^ 2 * (ξ : ℝ) * η ≤ 2 * (n : ℝ) ^ 2 * η := by
        have : 2 * (n : ℝ) ^ 2 * η * (ξ : ℝ) ≤ 2 * (n : ℝ) ^ 2 * η * 1 :=
          mul_le_mul_of_nonneg_left hξ1 (by positivity)
        linarith only [this]
      linarith only [h1, hstep_eta]
    have hterm_vc : (lam0 / 36) * Vc ≤ (1 / 36) * Vc := by nlinarith only [hlam0_le, hVc0]
    have hterm_Δ : (lam0 / 36) * (2 * (n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2) ≤
        (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2 := by
      have hξsq : (ξ : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hξ0 hξ1
      have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1, hn_sq]
      have hlam_inv : lam0 ≤ 1 / lam0 := by
        rw [le_div_iff₀ hlam0]; nlinarith only [hlam0_le, hlam0.le]
      calc
        (lam0 / 36) * (2 * (n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2)
          = (lam0 / 18) * ((n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2) := by ring
        _ ≤ (lam0 / 18) * ((n : ℝ) ^ 3 * 1 * Δ ^ 2) := by gcongr
        _ = (lam0 / 18) * (n : ℝ) ^ 3 * Δ ^ 2 := by ring
        _ ≤ (1 / lam0 / 18) * (n : ℝ) ^ 3 * Δ ^ 2 := by gcongr
        _ = (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2 := by ring
    calc
      ∫ M, ‖u_c - u_n M‖ ^ 2 ∂μ
        ≤ 2 * (n : ℝ) ^ 2 * (ξ : ℝ) ^ 2 * η ^ 2 * (V + θ * D_d ^ 2) := hsq_base
      _ = (ξ : ℝ) * θ * η * ((2 * (n : ℝ) ^ 2 * (ξ : ℝ) * η) * (Vc + D_d ^ 2)) := by
          rw [← hV_eq]; ring
      _ ≤ (ξ : ℝ) * θ * η *
            ((lam0 / 36) * (Vc + (2 * D_y ^ 2 + 2 * (n : ℝ) * (ξ : ℝ) ^ 2 * Δ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h2eta (add_le_add le_rfl hDd_sq) (by positivity) (by positivity)
      _ ≤ (ξ : ℝ) * θ * η * ((lam0 / 18) * D_y ^ 2 + (1 / 36) * Vc +
            (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [hterm_vc, hterm_Δ]
  have hflip_sum : (4 * (n : ℝ) * (B / m) + 2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y ^ 2 ≤
      (lam0 / 8) * D_y ^ 2 := by
    have h4le : 4 * (n : ℝ) * (B / m) ≤ 4 * (n : ℝ) * Real.sqrt n * (B / m) := by
      have : 4 * (n : ℝ) * (B / m) * 1 ≤ 4 * (n : ℝ) * (B / m) * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hsn1 (by positivity)
      linarith only [this]
    have hcoeff : 4 * (n : ℝ) * (B / m) + 2 * (n : ℝ) * Real.sqrt n * (B / m) ≤ lam0 / 8 := by
      linarith only [h4le, hflip_bd]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D_y)
  have hΔ_total : 16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 + (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2 +
        (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2 ≤
      33 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 := by
    have h0 : 0 ≤ (n : ℝ) ^ 3 / lam0 * Δ ^ 2 := by positivity
    have h1 : 16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 + (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2 +
        (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2 =
        (16 + 1 / 48 + 1 / 18) * ((n : ℝ) ^ 3 / lam0 * Δ ^ 2) := by ring
    have h2 : 33 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 = 33 * ((n : ℝ) ^ 3 / lam0 * Δ ^ 2) := by ring
    rw [h1, h2]
    nlinarith only [h0]
  have hVc_total : (1 / 48) * Vc + (1 / 36) * Vc ≤ Vc := by linarith only [hVc0]
  have hDy_decay : -lam0 * D_y ^ 2 +
        (4 * (n : ℝ) * (B / m) + 2 * (n : ℝ) * Real.sqrt n * (B / m)) * D_y ^ 2 +
        (lam0 / 8) * D_y ^ 2 + (lam0 / 24) * D_y ^ 2 + (lam0 / 18) * D_y ^ 2 ≤
      -(lam0 / 3) * D_y ^ 2 := by
    nlinarith only [sq_nonneg D_y, hlam0, hflip_sum]
  have hξθη0 : 0 ≤ (ξ : ℝ) * θ * η := by positivity
  calc
    ∫ M, ‖u_n M - y‖ ^ 2 ∂μ
      ≤ D_y ^ 2 + (-2 * ⟪u_c - y, ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr
            (asyncDropStep η M a X y W_curr W_del) ∂μ⟫) +
          2 * D_y *
            ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ∂μ +
          ∫ M, ‖u_c - u_n M‖ ^ 2 ∂μ := hmono
    _ ≤ D_y ^ 2 + (ξ : ℝ) * θ * η * (-(lam0 / 3) * D_y ^ 2 +
          33 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 +
          stepDropErr m n d S (ξ : ℝ) κ R Brow lam0) := by
          rw [stepDropErr_def]
          have hcomb : -lam0 * D_y ^ 2 + 4 * (n : ℝ) * (B / m) * D_y ^ 2 + (lam0 / 8) * D_y ^ 2 +
                128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) +
                16 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 +
              (2 * (n : ℝ) * Real.sqrt n * (B / m) * D_y ^ 2 + (lam0 / 24) * D_y ^ 2 +
                (1 / 48) * Vc + (n : ℝ) ^ 3 / (48 * lam0) * Δ ^ 2) +
              ((lam0 / 18) * D_y ^ 2 + (1 / 36) * Vc + (n : ℝ) ^ 3 / (18 * lam0) * Δ ^ 2) ≤
              -(lam0 / 3) * D_y ^ 2 + 33 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 +
                (128 * (1 - (ξ : ℝ)) ^ 2 * (n : ℝ) ^ 3 * κ ^ 2 * d / ((m : ℝ) * lam0) + Vc) := by
            linarith only [hΔ_total, hVc_total, hDy_decay]
          have hcomb_mul := mul_le_mul_of_nonneg_left hcomb hξθη0
          linarith only [hI1_bound, hI2_bound, hstep_bound, hcomb_mul]
    _ = (1 - (ξ : ℝ) * θ * η * lam0 / 3) * D_y ^ 2 +
          (ξ : ℝ) * θ * η *
            (33 * (n : ℝ) ^ 3 / lam0 * Δ ^ 2 + stepDropErr m n d S (ξ : ℝ) κ R Brow lam0) := by
          ring

end

end Papers.arxiv_2210_16105
