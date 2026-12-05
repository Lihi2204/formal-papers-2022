module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.SimulationModel
public import Papers.arxiv_2201_05868.GradientIPA
public import Papers.arxiv_2201_05868.GradientBP
public import PaperLib.Optimization.SparseSphere.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# RNN Analogy, $L_1$-Regularized Optimization, and Two-Stage Inventory Selection

Sample-path and expected Back-Propagation gradient theorems, RNN unfolding and SAA objective,
$L_1$-regularized SSGD, FISTA soft-thresholding, two-stage sparse base-stock optimization, and
multi-echelon BOM joint non-vacuity from Tan Wan and L. Jeff Hong (`arXiv:2201.05868v1`).

## Main declarations

* `hasGradientAt_cumulativeCost_bpGradient`, `gradient_cumulativeCost_eq_bpGradient`,
  `hasGradientAt_expectedCumulativeCost_bp`, `hasGradientAt_saaInventoryObjective_bp`.
* `rnnHiddenSeq`, `rnnOutputSeq`, `rnnEmpiricalObjective`, `saaInventoryObjective`.
* `l1RegularizedObjective`, `l1SignSubgradient`, `ssgdStep`, `fistaProxL1`, `fistaStep`,
  `l1SignSubgradient_mem_subdifferential`, `fistaProxL1_eq_softThreshold`, `isMinOn_fistaProxL1`.
* `stage2Mask`, `stage2_cost_le_stage1_unregularized`,
  `exists_inventory_strict_stage2_improvement`, `exists_intended_multiechelon_bom_instance`.

## Source correspondence

* Sections 2.2, 3, 5.1, 5.2, and 6.2 (`main.tex:154, 309-342, 453-458, 619-668, 833-845`).
-/

public section
namespace Papers.arxiv_2201_05868
open Matrix BigOperators Filter Topology MeasureTheory

/-! ### Unified Back-Propagation Sample-Path and Expected Gradient Corollaries -/

/-- Sample-path Euclidean gradient of `cumulativeCost` via `bpGradient` (`main.tex:154, 619`). -/
theorem hasGradientAt_cumulativeCost_bpGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ)
    (leadTime : ℕ → Fin n → ℕ) (hL : ∀ u i, 1 ≤ leadTime u i) (h p : Fin n → ℝ) (T : ℕ)
    {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    HasGradientAt (cumulativeCost A iInit dOut leadTime h p T)
      (WithLp.toLp 2 (bpGradient A iInit dOut leadTime h p T s)) s := by
  rw [toLp_bpGradient_eq_toLp_ipaGradient A hA iInit dOut leadTime hL h p T s]
  exact hasGradientAt_cumulativeCost_ipaGradient hA iInit dOut leadTime h p T hND

/-- Identity between `gradient (cumulativeCost ...)` and `bpGradient` (`main.tex:154, 619`). -/
theorem gradient_cumulativeCost_eq_bpGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ)
    (leadTime : ℕ → Fin n → ℕ) (hL : ∀ u i, 1 ≤ leadTime u i) (h p : Fin n → ℝ) (T : ℕ)
    {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    gradient (cumulativeCost A iInit dOut leadTime h p T) s =
      WithLp.toLp 2 (bpGradient A iInit dOut leadTime h p T s) :=
  (hasGradientAt_cumulativeCost_bpGradient hA iInit dOut leadTime hL h p T hND).gradient

/-- Unbiasedness of `bpGradient` for expected cumulative inventory cost (`main.tex:453-458`). -/
theorem hasGradientAt_expectedCumulativeCost_bp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (iInit : Fin n → ℝ) (D_out : Ω → ℕ → Fin n → ℝ) (L : Ω → ℕ → Fin n → ℕ)
    (hL : ∀ᵐ ω ∂μ, ∀ u i, 1 ≤ L ω u i) (h p : Fin n → ℝ) (T : ℕ)
    {s₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 s₀)
    {lipBound : Ω → ℝ} (hMeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s) μ)
    (hInt0 : Integrable (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s₀) μ)
    (hGradMeas : AEStronglyMeasurable
      (fun ω ↦ WithLp.toLp 2 (bpGradient A iInit (D_out ω) (L ω) h p T s₀)) μ)
    (hBoundInt : Integrable lipBound μ)
    (hLip : ∀ᵐ ω ∂μ, ∀ s₁ ∈ U, ∀ s₂ ∈ U, |cumulativeCost A iInit (D_out ω) (L ω) h p T s₁ -
      cumulativeCost A iInit (D_out ω) (L ω) h p T s₂| ≤ lipBound ω * ‖s₁ - s₂‖)
    (hND : ∀ᵐ ω ∂μ, IsNonDegenerateSamplePath A iInit (D_out ω) (L ω) h p T s₀) :
    HasGradientAt (fun s ↦ ∫ ω, cumulativeCost A iInit (D_out ω) (L ω) h p T s ∂μ)
      (∫ ω, WithLp.toLp 2 (bpGradient A iInit (D_out ω) (L ω) h p T s₀) ∂μ) s₀ := by
  have hEq : (fun ω ↦ WithLp.toLp 2 (bpGradient A iInit (D_out ω) (L ω) h p T s₀)) =ᵐ[μ]
      (fun ω ↦ WithLp.toLp 2 (ipaGradient A iInit (D_out ω) (L ω) h p T s₀)) :=
    hL.mono fun ω hω ↦ toLp_bpGradient_eq_toLp_ipaGradient A hA iInit (D_out ω) (L ω) hω h p T s₀
  rw [integral_congr_ae hEq]
  exact hasGradientAt_expectedCumulativeCost_ipa μ hA iInit D_out L h p T hU hMeas hInt0
    (hGradMeas.congr hEq) hBoundInt hLip hND

/-! ### Section 3: RNN Temporal Unfolding and Sample-Average Inventory Objective -/

section RNNAndSAA
variable {N dH dX dY : ℕ} (f : (Fin dH → ℝ) → (Fin dH → ℝ)) (g : (Fin dY → ℝ) → (Fin dY → ℝ))
  (W : Matrix (Fin dH) (Fin dH) ℝ) (U : Matrix (Fin dH) (Fin dX) ℝ)
  (V : Matrix (Fin dY) (Fin dH) ℝ) (b h0 : Fin dH → ℝ) (c : Fin dY → ℝ)
/-- Recurrent hidden-state sequence (`eq:rnn1`, `main.tex:313`). -/
def rnnHiddenSeq (x : ℕ → Fin dX → ℝ) : ℕ → Fin dH → ℝ
  | 0 => h0
  | t + 1 => f ((W *ᵥ rnnHiddenSeq x t) + (U *ᵥ x (t + 1)) + b)
@[simp] theorem rnnHiddenSeq_zero (x : ℕ → Fin dX → ℝ) :
    rnnHiddenSeq f W U b h0 x 0 = h0 := by rfl
@[simp] theorem rnnHiddenSeq_succ (x : ℕ → Fin dX → ℝ) (t : ℕ) :
    rnnHiddenSeq f W U b h0 x (t + 1) =
      f ((W *ᵥ rnnHiddenSeq f W U b h0 x t) + (U *ᵥ x (t + 1)) + b) := by rfl
/-- Recurrent neural network predicted output sequence (`eq:rnn2`, `main.tex:314`). -/
def rnnOutputSeq (x : ℕ → Fin dX → ℝ) (t : ℕ) : Fin dY → ℝ :=
  g ((V *ᵥ rnnHiddenSeq f W U b h0 x t) + c)
@[simp] theorem rnnOutputSeq_apply (x : ℕ → Fin dX → ℝ) (t : ℕ) :
    rnnOutputSeq f g W U V b h0 c x t = g ((V *ᵥ rnnHiddenSeq f W U b h0 x t) + c) := by rfl
/-- Empirical RNN training objective (`eq:rnntraining`, `main.tex:327`). -/
noncomputable def rnnEmpiricalObjective (loss : (Fin dY → ℝ) → (Fin dY → ℝ) → ℝ)
    (x : Fin N → ℕ → Fin dX → ℝ) (y : Fin N → ℕ → Fin dY → ℝ) (T : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ m : Fin N, ∑ t ∈ Finset.Icc 1 T,
    loss (y m t) (rnnOutputSeq f g W U V b h0 c (x m) t)
theorem rnnEmpiricalObjective_def (loss : (Fin dY → ℝ) → (Fin dY → ℝ) → ℝ)
    (x : Fin N → ℕ → Fin dX → ℝ) (y : Fin N → ℕ → Fin dY → ℝ) (T : ℕ) :
    rnnEmpiricalObjective f g W U V b h0 c loss x y T =
      (1 / (N : ℝ)) * ∑ m : Fin N, ∑ t ∈ Finset.Icc 1 T,
        loss (y m t) (rnnOutputSeq f g W U V b h0 c (x m) t) := by rfl
end RNNAndSAA

/-- Sample-average approximation (SAA) inventory objective (`main.tex:337`). -/
noncomputable def saaInventoryObjective {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOutSample : Fin N → ℕ → Fin n → ℝ)
    (leadSample : Fin N → ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ m : Fin N, cumulativeCost A iInit (dOutSample m) (leadSample m) h p T s
@[simp] theorem saaInventoryObjective_apply {N n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOutSample : Fin N → ℕ → Fin n → ℝ)
    (leadSample : Fin N → ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) :
    saaInventoryObjective A iInit dOutSample leadSample h p T s =
      (1 / (N : ℝ)) * ∑ m : Fin N,
        cumulativeCost A iInit (dOutSample m) (leadSample m) h p T s := by rfl

/-- Exact Euclidean gradient of `saaInventoryObjective` via `bpGradient` (`main.tex:337-341`). -/
theorem hasGradientAt_saaInventoryObjective_bp {N n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ)
    (dOutSample : Fin N → ℕ → Fin n → ℝ) (leadSample : Fin N → ℕ → Fin n → ℕ)
    (hL : ∀ m u i, 1 ≤ leadSample m u i) (h p : Fin n → ℝ) (T : ℕ)
    {s : EuclideanSpace ℝ (Fin n)} (hND : ∀ m : Fin N,
      IsNonDegenerateSamplePath A iInit (dOutSample m) (leadSample m) h p T s) :
    HasGradientAt (saaInventoryObjective A iInit dOutSample leadSample h p T)
      ((1 / (N : ℝ)) • ∑ m : Fin N,
        WithLp.toLp 2 (bpGradient A iInit (dOutSample m) (leadSample m) h p T s)) s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hSum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_cumulativeCost_bpGradient hA iInit (dOutSample m) (leadSample m) (hL m) h p T
      (hND m))
  exact (hSum.const_mul (1 / (N : ℝ))).congr_fderiv (by rw [map_smul, map_sum])

/-! ### Section 5.2: $L_1$-Regularized Optimization, SSGD, FISTA, and Two-Stage Procedure -/

section L1Optimization
variable {n : ℕ}
/-- $L_1$-regularized inventory objective $F(S) + \lambda \|S\|_1$ (`eq:L1`, `main.tex:628`). -/
noncomputable def l1RegularizedObjective (F : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ := F s + lam * EuclideanSpace.l1Norm s
@[simp] theorem l1RegularizedObjective_apply (F : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    l1RegularizedObjective F lam s = F s + lam * EuclideanSpace.l1Norm s := by
  rfl

/-- Sign subgradient $\xi = \lambda \, \mathrm{sign}(S)$ of $\lambda \|S\|_1$ (`main.tex:635`). -/
noncomputable def l1SignSubgradient (lam : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ lam * Real.sign (s i))
theorem l1SignSubgradient_def (lam : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    l1SignSubgradient lam s = WithLp.toLp 2 (fun i ↦ lam * Real.sign (s i)) := by rfl
@[simp] theorem l1SignSubgradient_apply (lam : ℝ) (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    l1SignSubgradient lam s i = lam * Real.sign (s i) := by rfl

/-- One SSGD step $S_{k+1} = S_k - t_k (\nabla f(S_k) + \lambda \, \mathrm{sign}(S_k))$
(`main.tex:635, 833`). -/
noncomputable def ssgdStep (t_k lam : ℝ) (grad_f s_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := s_k - t_k • (grad_f + l1SignSubgradient lam s_k)
@[simp] theorem ssgdStep_apply (t_k lam : ℝ) (grad_f s_k : EuclideanSpace ℝ (Fin n)) :
    ssgdStep t_k lam grad_f s_k = s_k - t_k • (grad_f + l1SignSubgradient lam s_k) := by rfl

private lemma sign_mul_self_eq_abs (u : ℝ) : Real.sign u * u = |u| := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
private lemma sign_mul_le_abs (u v : ℝ) : Real.sign u * v ≤ |v| := by
  rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;>
    [linarith [neg_abs_le v]; simp; simpa using le_abs_self v]

/-- First-order convex subgradient inequality for `l1SignSubgradient` (`main.tex:635, 833`). -/
theorem l1SignSubgradient_subgradient_ineq {lam : ℝ} (hlam : 0 ≤ lam)
    (s s' : EuclideanSpace ℝ (Fin n)) :
    lam * EuclideanSpace.l1Norm s + inner ℝ (l1SignSubgradient lam s) (s' - s) ≤
      lam * EuclideanSpace.l1Norm s' := by
  rw [EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def, PiLp.inner_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [l1SignSubgradient_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  nlinarith [sign_mul_self_eq_abs (s i), sign_mul_le_abs (s i) (s' i)]

/-- Membership of `l1SignSubgradient` in `TauCeti.subdifferential` of $\lambda \|\cdot\|_1$. -/
theorem l1SignSubgradient_mem_subdifferential {lam : ℝ} (hlam : 0 ≤ lam)
    (s : EuclideanSpace ℝ (Fin n)) :
    l1SignSubgradient lam s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((lam * EuclideanSpace.l1Norm z : ℝ) : EReal)) s := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro s'; rw [innerₗ_apply_apply, real_inner_comm]
  exact l1SignSubgradient_subgradient_ineq hlam s s'

/-- Coordinatewise $L_1$ proximal operator (`main.tex:646`). -/
noncomputable def fistaProxL1 (stepLam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ Real.sign (x i) * max 0 (|x i| - stepLam))
theorem fistaProxL1_def (stepLam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fistaProxL1 stepLam x =
      WithLp.toLp 2 (fun i ↦ Real.sign (x i) * max 0 (|x i| - stepLam)) := by rfl
@[simp] theorem fistaProxL1_apply (stepLam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fistaProxL1 stepLam x i = Real.sign (x i) * max 0 (|x i| - stepLam) := by rfl

/-- One FISTA step ($r \ge 3$, `main.tex:643-645`). -/
noncomputable def fistaStep (tNext lam r : ℝ) (k : ℕ)
    (grad_y x_k y_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let xNext := fistaProxL1 (tNext * lam) (y_k - tNext • grad_y)
  (xNext, xNext + ((k : ℝ) / ((k : ℝ) + r)) • (xNext - x_k))
theorem fistaStep_def (tNext lam r : ℝ) (k : ℕ) (grad_y x_k y_k : EuclideanSpace ℝ (Fin n)) :
    fistaStep tNext lam r k grad_y x_k y_k =
      let xNext := fistaProxL1 (tNext * lam) (y_k - tNext • grad_y)
      (xNext, xNext + ((k : ℝ) / ((k : ℝ) + r)) • (xNext - x_k)) := by rfl
@[simp] theorem fistaStep_fst (tNext lam r : ℝ) (k : ℕ)
    (grad_y x_k y_k : EuclideanSpace ℝ (Fin n)) :
    (fistaStep tNext lam r k grad_y x_k y_k).1 =
      fistaProxL1 (tNext * lam) (y_k - tNext • grad_y) := by rfl
@[simp] theorem fistaStep_snd (tNext lam r : ℝ) (k : ℕ)
    (grad_y x_k y_k : EuclideanSpace ℝ (Fin n)) :
    (fistaStep tNext lam r k grad_y x_k y_k).2 =
      (fistaStep tNext lam r k grad_y x_k y_k).1 +
        ((k : ℝ) / ((k : ℝ) + r)) • ((fistaStep tNext lam r k grad_y x_k y_k).1 - x_k) := by rfl
/-- For $\tau \ge 0$, `fistaProxL1` coincides with `EuclideanSpace.softThreshold`
(`main.tex:646`). -/
theorem fistaProxL1_eq_softThreshold {stepLam : ℝ} (hStepLam : 0 ≤ stepLam)
    (x : EuclideanSpace ℝ (Fin n)) :
    fistaProxL1 stepLam x = EuclideanSpace.softThreshold stepLam x := by
  ext i; rw [fistaProxL1_apply, EuclideanSpace.softThreshold_apply]
  rcases le_or_gt (|x i|) stepLam with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · rcases lt_trichotomy (x i) 0 with hneg | hz | hpos
    · have hle : x i ≤ -stepLam := by rw [abs_of_neg hneg] at habs; linarith
      rw [Real.softThreshold_of_le_neg hStepLam hle, Real.sign_of_neg hneg, abs_of_neg hneg,
        max_eq_right (by linarith)]; ring
    · rw [hz, abs_zero] at habs; linarith
    · have hge : stepLam ≤ x i := by rw [abs_of_pos hpos] at habs; linarith
      rw [Real.softThreshold_of_ge hStepLam hge, Real.sign_of_pos hpos, abs_of_pos hpos,
        max_eq_right (by linarith)]; ring
/-- Global optimality of `fistaProxL1 (tNext * lam) z` for the proximal $L_1$ subproblem. -/
theorem isMinOn_fistaProxL1 {tNext lam : ℝ} (ht : 0 ≤ tNext) (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun θ : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2) * ‖z - θ‖ ^ 2 + (tNext * lam) * EuclideanSpace.l1Norm θ) Set.univ
      (fistaProxL1 (tNext * lam) z) := by
  rw [fistaProxL1_eq_softThreshold (mul_nonneg ht hlam) z]
  simpa [EuclideanSpace.l1Norm_def] using
    EuclideanSpace.isMinOn_proximal_softThreshold (mul_nonneg ht hlam) z
/-- Unique global minimizer characterization of `fistaProxL1 stepLam z` (`main.tex:646`). -/
theorem eq_fistaProxL1_iff_forall_proximal_le {stepLam : ℝ} (hStepLam : 0 ≤ stepLam)
    (z θ : EuclideanSpace ℝ (Fin n)) :
    θ = fistaProxL1 stepLam z ↔ ∀ θ' : EuclideanSpace ℝ (Fin n),
      (1 / 2) * ‖z - θ‖ ^ 2 + stepLam * EuclideanSpace.l1Norm θ ≤
        (1 / 2) * ‖z - θ'‖ ^ 2 + stepLam * EuclideanSpace.l1Norm θ' := by
  rw [fistaProxL1_eq_softThreshold hStepLam z,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hStepLam z θ,
    EuclideanSpace.l1Norm_def]
  exact forall_congr' fun θ' ↦ by rw [EuclideanSpace.l1Norm_def]
/-- Exact coordinate sparsity threshold of `fistaProxL1` (`main.tex:646, 835`). -/
theorem fistaProxL1_apply_eq_zero_iff {stepLam : ℝ} (hStepLam : 0 ≤ stepLam)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fistaProxL1 stepLam z i = 0 ↔ |z i| ≤ stepLam := by
  rw [fistaProxL1_eq_softThreshold hStepLam z,
    EuclideanSpace.softThreshold_apply_eq_zero_iff hStepLam z i]
/-- Stage 2 active-location mask $\tilde S = S \odot 1_{\{S_1^* > 0\}}$ (`main.tex:661`). -/
noncomputable def stage2Mask (s1Star s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 (fun i ↦ if 0 < s1Star i then s i else 0)
theorem stage2Mask_def (s1Star s : EuclideanSpace ℝ (Fin n)) :
    stage2Mask s1Star s =
      (by classical exact WithLp.toLp 2 (fun i ↦ if 0 < s1Star i then s i else 0)) := by rfl
@[simp] theorem stage2Mask_apply (s1Star s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stage2Mask s1Star s i = (by classical exact if 0 < s1Star i then s i else 0) := by rfl
/-- Support size of `stage2Mask s1Star s` is at most the positive-entry count of `s1Star`. -/
theorem card_support_stage2Mask_le (s1Star s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (stage2Mask s1Star s) ≤
      (by classical exact (Finset.univ.filter (fun i : Fin n ↦ 0 < s1Star i)).card) := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stage2Mask_apply] at hi ⊢
    by_contra hnot; exact hi (by simp [hnot])
/-- Any non-negative Stage 1 vector $S_1^* \ge 0$ is fixed by `stage2Mask s1Star`. -/
theorem stage2Mask_self_of_nonneg {s1Star : EuclideanSpace ℝ (Fin n)}
    (hnn : ∀ i, 0 ≤ s1Star i) : stage2Mask s1Star s1Star = s1Star := by
  ext i; rw [stage2Mask_apply]; split_ifs with hpos <;> [rfl; linarith [hnn i]]
/-- Any Stage 2 global minimizer $S_2^*$ on active locations of $S_1^* \ge 0$ achieves
unregularized cost at most $F(S_1^*)$ (`main.tex:649-664`). -/
theorem stage2_cost_le_stage1_unregularized (F : EuclideanSpace ℝ (Fin n) → ℝ)
    {s1Star s2Star : EuclideanSpace ℝ (Fin n)} (hnn : ∀ i, 0 ≤ s1Star i)
    (hMin : IsMinOn (fun s ↦ F (stage2Mask s1Star s)) Set.univ s2Star) :
    F (stage2Mask s1Star s2Star) ≤ F s1Star := by
  simpa [stage2Mask_self_of_nonneg hnn] using (show F (stage2Mask s1Star s2Star) ≤
    F (stage2Mask s1Star s1Star) from hMin (Set.mem_univ s1Star))
end L1Optimization

section ConcreteWitnessHelpers
private lemma simRun_succ_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let prev := tensorizedSimRun A iInit dOut leadTime h p s t
    let cur := tensorizedSimRun A iInit dOut leadTime h p s (t + 1)
    cur.ip = prev.ip + prev.ord - (prev.ord ᵥ* Aᵀ) - effDemand dOut t ∧
    cur.ord = iterOrderVec A cur.ip (dOut (t + 1)) s.ofLp (bomLayerCount A - 1) ∧
    cur.iTemp = prev.inv + prev.arrivals (t + 1) - prev.bOut - dOut (t + 1) ∧
    cur.i0 = (fun i ↦ max 0 (cur.iTemp i)) ∧ cur.bOut = (fun i ↦ -min 0 (cur.iTemp i)) ∧
    cur.iNeed = (cur.ord + prev.ordBacklog) ᵥ* Aᵀ ∧ cur.fill = fillRateVec cur.i0 cur.iNeed ∧
    cur.prod = prodQtyVec A cur.fill cur.ord prev.ordBacklog ∧
    cur.ordBacklog = cur.ord + prev.ordBacklog - cur.prod ∧ cur.inv = cur.i0 - (cur.prod ᵥ* Aᵀ) ∧
    cur.cumCost = prev.cumCost + ∑ i : Fin n, (h i * cur.inv i + p i * cur.bOut i) := by
  rw [tensorizedSimRun_succ, tensorizedSimStep_def]; dsimp only [Nat.add_sub_cancel]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private noncomputable def coinMeasure : Measure Bool :=
  ((2 : ENNReal)⁻¹) • Measure.dirac false + ((2 : ENNReal)⁻¹) • Measure.dirac true
private instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩
private lemma integral_coinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂coinMeasure = (1 / 2 : ℝ) • f false + (1 / 2 : ℝ) • f true := by
  have hInt (b : Bool) : Integrable f (((2 : ENNReal)⁻¹) • Measure.dirac b) :=
    Integrable.smul_measure Integrable.of_finite (by simp)
  rw [coinMeasure, integral_add_measure (hInt false) (hInt true), integral_smul_measure,
    integral_smul_measure, integral_dirac' f false .of_discrete,
    integral_dirac' f true .of_discrete,
    show ((2 : ENNReal)⁻¹).toReal = 1 / 2 by norm_num [ENNReal.toReal_inv]]
private lemma raw_two_period_cumulativeCost (d2 h p : Fin 2 → ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    cumulativeCost (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun t ↦ if t = 1 then 0 else d2)
      (fun _ _ ↦ 1) h p 2 s =
      ∑ i : Fin 2, (h i * max 0 (max 0 (s i) - d2 i) + p i * (-min 0 (max 0 (s i) - d2 i))) := by
  let dOut : ℕ → Fin 2 → ℝ := fun t ↦ if t = 1 then 0 else d2
  obtain ⟨hip1, hord1, hiTemp1, hi0_1, hbOut1, _, _, _, _, hinv1, hcum1⟩ :=
    simRun_succ_eq (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 dOut (fun _ _ ↦ 1) h p s 0
  obtain ⟨_, _, hiTemp2, hi0_2, hbOut2, _, _, _, _, hinv2, hcum2⟩ :=
    simRun_succ_eq (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 dOut (fun _ _ ↦ 1) h p s 1
  have hip1_0 : (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).ip = 0 := by
    rw [hip1]; simp [Matrix.transpose_zero, Matrix.vecMul_zero]
  have hord1_eq (i : Fin 2) :
      (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).ord i = max 0 (s i) := by
    rw [hord1, hip1_0]; cases bomLayerCount (0 : Matrix (Fin 2) (Fin 2) ℝ) - 1 <;>
      simp only [iterOrderVec_zero, iterOrderVec_succ, initialOrderVec_apply,
        baseStockOrderMap_apply, Pi.zero_apply, Matrix.transpose_zero, Matrix.vecMul_zero, dOut,
        ↓reduceIte] <;> (rcases le_total 0 (s i) with hs | hs <;>
        [rw [min_eq_right (by linarith), max_eq_right hs];
         rw [min_eq_left (by linarith), max_eq_left hs]] <;> ring)
  have hiTemp1_0 : (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).iTemp = 0 := by
    rw [hiTemp1]; simp [dOut]
  have hinv1_0 : (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).inv = 0 := by
    rw [hinv1, hi0_1, hiTemp1_0]; ext i; simp [Matrix.transpose_zero, Matrix.vecMul_zero]
  have hbOut1_0 : (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).bOut = 0 := by
    rw [hbOut1, hiTemp1_0]; ext i; simp
  have harr1 (i : Fin 2) :
      (tensorizedSimRun 0 0 dOut (fun _ _ ↦ 1) h p s 1).arrivals 2 i = max 0 (s i) := by
    have hfilt : (Finset.Icc 1 1).filter (fun u ↦ u + 1 = 2) = {1} := by decide
    rw [simRun_arrivals_eq_sum, hfilt, Finset.sum_singleton,
      shippedQtyVec_of_isRawMaterial _ _ _ ((isRawMaterial_iff _ i).mpr fun _ ↦ rfl), hord1_eq i]
  rw [cumulativeCost_def, hcum2, hcum1, tensorizedSimRun_zero, initPeriodVariables_cumCost,
    hinv1_0, hbOut1_0, hinv2, hi0_2, hbOut2, hiTemp2, hinv1_0, hbOut1_0, Matrix.transpose_zero,
    Matrix.vecMul_zero]
  simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Pi.sub_apply, harr1 i, dOut, show (1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
end ConcreteWitnessHelpers

/-- Concrete 2-item stochastic inventory system (`T = 2`) where unregularized optimization keeps
positive base-stock at all items, Stage 1 ($L_1$-regularized optimization) sparsifies to item `0`
only, and Stage 2 re-optimization achieves strictly lower expected cumulative cost than Stage 1
(`main.tex:626, 649-666, 844`). -/
theorem exists_inventory_strict_stage2_improvement :
    ∃ (μ : Measure Bool) (A : Matrix (Fin 2) (Fin 2) ℝ) (iInit : Fin 2 → ℝ)
      (D_out : Bool → ℕ → Fin 2 → ℝ) (L : Bool → ℕ → Fin 2 → ℕ) (h p : Fin 2 → ℝ) (lam : ℝ)
      (s0Star s1Star s2Star : EuclideanSpace ℝ (Fin 2)),
      let F := fun s ↦ ∫ ω, cumulativeCost A iInit (D_out ω) (L ω) h p 2 s ∂μ
      IsProbabilityMeasure μ ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < h i ∧ 0 < p i) ∧ 0 < lam ∧
      (IsMinOn F Set.univ s0Star ∧ ∀ i, 0 < s0Star i) ∧
      (IsMinOn (l1RegularizedObjective F lam) Set.univ s1Star ∧
        (∀ i, 0 ≤ s1Star i) ∧ 0 < s1Star 0 ∧ s1Star 1 = 0) ∧
      IsMinOn (fun s ↦ F (stage2Mask s1Star s)) Set.univ s2Star ∧
      F (stage2Mask s1Star s2Star) < F s1Star := by
  let d2 (ω : Bool) : Fin 2 → ℝ := if ω then ![2, 1] else ![1, 1]
  let D_out (ω : Bool) (t : ℕ) : Fin 2 → ℝ := if t = 1 then 0 else d2 ω
  let s0Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let s1Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s2Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let F (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ∫ ω, cumulativeCost 0 0 (D_out ω) (fun _ _ ↦ 1) ![1, 1] ![3, 1] 2 s ∂coinMeasure
  let φ0 (x : ℝ) : ℝ := (1 / 2) * (max 0 (max 0 x - 1) + 3 * (-min 0 (max 0 x - 1))) +
    (1 / 2) * (max 0 (max 0 x - 2) + 3 * (-min 0 (max 0 x - 2)))
  let φ1 (y : ℝ) : ℝ := max 0 (max 0 y - 1) + (-min 0 (max 0 y - 1))
  have hF (s : EuclideanSpace ℝ (Fin 2)) : F s = φ0 (s 0) + φ1 (s 1) := by
    dsimp only [F, φ0, φ1]; rw [integral_coinMeasure,
      raw_two_period_cumulativeCost (d2 false) ![1, 1] ![3, 1] s,
      raw_two_period_cumulativeCost (d2 true) ![1, 1] ![3, 1] s, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [d2, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hφ0 (x : ℝ) : (1 / 2) ≤ φ0 x ∧ (7 / 2) ≤ φ0 x + 2 * |x| := by
    dsimp only [φ0]; rcases le_total x 0 with hx0 | hx0
    · rw [max_eq_left hx0, abs_of_nonpos hx0]; refine ⟨by norm_num, by norm_num; linarith⟩
    · rw [max_eq_right hx0, abs_of_nonneg hx0]; rcases le_total x 1 with hx1 | hx1
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right (by linarith)]; constructor <;> linarith
      · rcases le_total x 2 with hx2 | hx2 <;>
          [rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_right (by linarith)];
           rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
            min_eq_left (by linarith)]] <;> (constructor <;> linarith)
  have hφ1 (y : ℝ) : 0 ≤ φ1 y ∧ 1 ≤ φ1 y + 2 * |y| := by
    dsimp only [φ1]; have h1 := le_max_left 0 (max 0 y - 1)
    have h2 := min_le_left 0 (max 0 y - 1); refine ⟨by linarith, ?_⟩
    rcases le_total y 0 with hy0 | hy0
    · rw [max_eq_left hy0, abs_of_nonpos hy0]; norm_num; linarith
    · rw [max_eq_right hy0, abs_of_nonneg hy0]; rcases le_total y 1 with hy1 | hy1 <;>
        [rw [max_eq_left (by linarith), min_eq_right (by linarith)];
         rw [max_eq_right (by linarith), min_eq_left (by linarith)]] <;> linarith
  have hFs0 : F s0Star = 1 / 2 := by rw [hF]; norm_num [φ0, φ1, s0Star]
  have hFs1 : F s1Star = 5 / 2 := by rw [hF]; norm_num [φ0, φ1, s1Star]
  have hFs2 : F (stage2Mask s1Star s2Star) = 3 / 2 := by
    rw [show stage2Mask s1Star s2Star = s2Star by
      ext i; fin_cases i <;> simp [stage2Mask_apply, s1Star, s2Star], hF]
    norm_num [φ0, φ1, s2Star]
  refine ⟨coinMeasure, 0, 0, D_out, fun _ _ _ ↦ 1, ![1, 1], ![3, 1], 2, s0Star, s1Star, s2Star,
    inferInstance, fun _ _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num, by norm_num,
    ⟨fun s _ ↦ by change F s0Star ≤ F s; rw [hFs0, hF]; linarith [(hφ0 (s 0)).1, (hφ1 (s 1)).1],
      fun i ↦ by fin_cases i <;> norm_num [s0Star]⟩,
    ⟨fun s _ ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [s1Star],
      by norm_num [s1Star], by simp [s1Star]⟩, fun s _ ↦ ?_, by linarith [hFs1, hFs2]⟩
  · change l1RegularizedObjective F 2 s1Star ≤ l1RegularizedObjective F 2 s
    rw [l1RegularizedObjective_apply, l1RegularizedObjective_apply, hFs1, hF,
      EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two,
      show |s1Star 0| + |s1Star 1| = 1 by norm_num [s1Star]]
    linarith [(hφ0 (s 0)).2, (hφ1 (s 1)).2]
  · change F (stage2Mask s1Star s2Star) ≤ F (stage2Mask s1Star s)
    have hm1 : φ1 (stage2Mask s1Star s 1) = 1 := by
      rw [show stage2Mask s1Star s 1 = 0 by simp [stage2Mask_apply, s1Star]]; norm_num [φ1]
    rw [hFs2, hF, hm1]; linarith [(hφ0 (stage2Mask s1Star s 0)).1]

/-! ### Intended-Domain Multi-Echelon BOM Joint Non-Vacuity -/

section MultiEchelonWitness
private def bom3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0
private lemma bom3_nonneg (i j : Fin 3) : 0 ≤ bom3 i j := by
  simp only [bom3, Matrix.of_apply]; split_ifs <;> norm_num
private lemma bom3_sq : bom3 ^ 2 = 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [bom3]
private lemma isAcyclicBom_bom3 : IsAcyclicBom bom3 := by
  rw [isAcyclicBom_iff]; intro r i; refine ⟨fun w ↦ ?_⟩
  have hpos := (pow_apply_pos_iff_nonempty_bomWalk bom3_nonneg (r + 1) i i).mpr ⟨w⟩
  cases r with
  | zero => rw [pow_one] at hpos; fin_cases i <;> simp [bom3] at hpos
  | succ r' =>
    rw [show r' + 1 + 1 = 2 + r' by omega, pow_add, bom3_sq, Matrix.zero_mul] at hpos
    norm_num at hpos
private lemma bomLayerCount_bom3 : bomLayerCount bom3 = 2 := by
  rw [bomLayerCount_def]; let S := {r : ℕ | ∃ i j : Fin 3, 0 < (bom3 ^ r) i j}
  have h1 : 1 ∈ S := ⟨0, 2, by simp [bom3]⟩
  have hub : ∀ r ∈ S, r ≤ 1 := fun r ⟨i, j, hpos⟩ ↦ by
    by_contra! hgt; rw [show r = 2 + (r - 2) by omega, pow_add, bom3_sq, Matrix.zero_mul] at hpos
    norm_num at hpos
  have hsup : sSup S = 1 := le_antisymm (csSup_le ⟨1, h1⟩ hub) (le_csSup ⟨1, hub⟩ h1)
  change sSup S + 1 = 2; omega
private lemma bomDensity_bom3_pos : 0 < bomDensity bom3 := by
  rw [bomDensity_of_two_le (by omega) bom3]
  have hcard : 0 < bomEdgeCount bom3 := by
    rw [bomEdgeCount_def]
    exact Finset.card_pos.mpr ⟨(0, 2), (mem_bomEdgeSet_iff _ _).mpr (by simp [bom3])⟩
  positivity
private lemma isRaw_bom3 {i : Fin 3} (hi : i ≠ 2) : IsRawMaterial bom3 i := by
  rw [isRawMaterial_iff]; intro j; fin_cases i <;> fin_cases j <;> simp_all [bom3]
private lemma isProd_bom3_two : IsProductionItem bom3 2 :=
  (isProductionItem_iff _ _).mpr ⟨0, by simp [bom3]⟩
private lemma prodQtyVec_bom3 {r ord ob : Fin 3 → ℝ} (hr : r 0 ≤ r 1) :
    prodQtyVec bom3 r ord ob = ![0, 0, r 0 * (ord 2 + ob 2)] := by
  have h0 : (0 : Fin 3) ∈ upstreamItems bom3 2 :=
    (mem_upstreamItems_iff _ _ _).mpr (by simp [bom3])
  have hmin : minUpstreamFillRate bom3 r 2 = r 0 := by
    rw [minUpstreamFillRate_of_nonempty bom3 r ⟨0, h0⟩]
    refine le_antisymm (Finset.inf'_le r h0) (Finset.le_inf' ⟨0, h0⟩ r fun j hj ↦ ?_)
    rw [mem_upstreamItems_iff] at hj; fin_cases j <;> [exact le_rfl; exact hr; simp [bom3] at hj]
  ext i; fin_cases i <;> [exact prodQtyVec_of_isRawMaterial _ _ _ _ (isRaw_bom3 (by decide));
    exact prodQtyVec_of_isRawMaterial _ _ _ _ (isRaw_bom3 (by decide));
    (change prodQtyVec _ _ _ _ 2 = r 0 * (ord 2 + ob 2);
     rw [prodQtyVec_of_isProductionItem _ _ _ _ isProd_bom3_two, hmin])]
private lemma shippedQtyVec_bom3 (ord prod : Fin 3 → ℝ) :
    shippedQtyVec bom3 ord prod = ![ord 0, ord 1, prod 2] := by
  ext i; fin_cases i <;> [exact shippedQtyVec_of_isRawMaterial _ _ _ (isRaw_bom3 (by decide));
    exact shippedQtyVec_of_isRawMaterial _ _ _ (isRaw_bom3 (by decide));
    exact shippedQtyVec_of_isProductionItem _ _ _ isProd_bom3_two]
private lemma fillRateVec_bom3 {a b d : ℝ} (hd : 0 < d) (ha : a ≤ d) (hb : d ≤ b) :
    fillRateVec ![a, b, 0] ![d, d, 0] = ![a / d, 1, 1] := by
  ext i; fin_cases i <;> simp only [fillRateVec_apply]
  · change fillRateScalar a d = a / d
    rw [fillRateScalar_of_pos _ hd, min_eq_left ((div_le_one hd).mpr ha)]
  · change fillRateScalar b d = 1
    rw [fillRateScalar_of_pos _ hd, min_eq_right ((one_le_div hd).mpr hb)]
  · exact fillRateScalar_of_nonpos 0 le_rfl
private lemma vecMul_bom3_tr (v : Fin 3 → ℝ) : v ᵥ* bom3ᵀ = ![v 2, v 2, 0] := by
  ext i; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> simp [bom3]

private noncomputable def mD (ω : Bool) (t : ℕ) : Fin 3 → ℝ :=
  if t = 1 then ![1, 1, 2] else ![12, 1, if ω then 3 else 2]
private noncomputable def mS (u : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 30 + u, 6]
private noncomputable def mR (ω : Bool) (u : ℝ) : ℕ → PeriodVariables 3 :=
  tensorizedSimRun bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] (mS u)
private lemma mR_def (ω : Bool) (u : ℝ) :
    tensorizedSimRun bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] (mS u) =
      mR ω u := rfl

private lemma me_simRun_ray (ω : Bool) {u : ℝ} (hu1 : -1 < u) :
    let d2 : ℝ := if ω then 3 else 2
    cumulativeCost bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] 2 (mS u) =
        (55 + 3 * d2) + u ∧ (mR ω u 1).ip = ![3, 21, 0] ∧ (mR ω u 1).iTemp = ![2, 20, -2] ∧
      (mR ω u 1).i0 = ![2, 20, 0] ∧ (mR ω u 1).iNeed = ![8, 8, 0] ∧
      (mR ω u 1).fill = ![1 / 4, 1, 1] ∧
      iterOrderVec bom3 ![3, 21, 0] (mD ω 1) (mS u).ofLp 0 = ![8, 10 + u, 8] ∧
      (mR ω u 2).ip = ![10, 30 + u, 6] ∧ (mR ω u 2).iTemp = ![4, 35 + u, -d2] ∧
      (mR ω u 2).i0 = ![4, 35 + u, 0] ∧ (mR ω u 2).iNeed = ![d2 + 6, d2 + 6, 0] ∧
      (mR ω u 2).fill = ![4 / (d2 + 6), 1, 1] ∧
      iterOrderVec bom3 ![10, 30 + u, 6] (mD ω 2) (mS u).ofLp 0 = ![12, 1, d2] := by
  intro d2
  have hd2 : 2 ≤ d2 ∧ d2 ≤ 3 := by cases ω <;> norm_num [d2]
  have hLayer : bomLayerCount bom3 - 1 = 1 := by rw [bomLayerCount_bom3]
  have hs1 := simRun_succ_eq bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] (mS u) 0
  have hs2 := simRun_succ_eq bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] (mS u) 1
  rw [mR_def ω u] at hs1 hs2
  obtain ⟨hip1_eq, hord1_eq, hiTemp1_eq, hi0_1_eq, hbOut1_eq, hiNeed1_eq, hfill1_eq,
    hprod1_eq, hob1_eq, hinv1_eq, hcum1_eq⟩ := hs1
  obtain ⟨hip2_eq, hord2_eq, hiTemp2_eq, hi0_2_eq, hbOut2_eq, hiNeed2_eq, hfill2_eq,
    hprod2_eq, _, hinv2_eq, hcum2_eq⟩ := hs2
  have hz0 : mR ω u 0 = initPeriodVariables ![3, 21, 0] := tensorizedSimRun_zero _ _ _ _ _ _ _
  have hip1 : (mR ω u 1).ip = ![3, 21, 0] := by
    rw [hip1_eq, hz0]; ext i; simp [Matrix.zero_vecMul]
  have ho1_0 : iterOrderVec bom3 ![3, 21, 0] (mD ω 1) (mS u).ofLp 0 = ![8, 10 + u, 8] := by
    ext i; rw [iterOrderVec_zero, initialOrderVec_apply]; fin_cases i <;>
      dsimp only [mD, mS] <;> simp only [↓reduceIte] <;> norm_num;
      rw [min_eq_right (by linarith)]; ring
  have hord1 : (mR ω u 1).ord = ![16, 18 + u, 8] := by
    rw [hord1_eq, hLayer, hip1, iterOrderVec_succ, ho1_0]; ext i
    rw [baseStockOrderMap_apply, vecMul_bom3_tr]; fin_cases i <;>
      dsimp only [mD, mS] <;> simp only [↓reduceIte] <;> norm_num;
      rw [min_eq_right (by linarith)]; ring
  have hiTemp1 : (mR ω u 1).iTemp = ![2, 20, -2] := by
    rw [hiTemp1_eq, hz0]; ext i; fin_cases i <;> norm_num [mD]
  have hi0_1 : (mR ω u 1).i0 = ![2, 20, 0] := by
    rw [hi0_1_eq, hiTemp1]; ext i; fin_cases i <;> norm_num
  have hbOut1 : (mR ω u 1).bOut = ![0, 0, 2] := by
    rw [hbOut1_eq, hiTemp1]; ext i; fin_cases i <;> norm_num
  have hiNeed1 : (mR ω u 1).iNeed = ![8, 8, 0] := by
    rw [hiNeed1_eq, hord1, hz0, initPeriodVariables_ordBacklog, add_zero, vecMul_bom3_tr]
    ext i; fin_cases i <;> rfl
  have hfill1 : (mR ω u 1).fill = ![1 / 4, 1, 1] := by
    rw [hfill1_eq, hi0_1, hiNeed1, fillRateVec_bom3 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hprod1 : (mR ω u 1).prod = ![0, 0, 2] := by
    rw [hprod1_eq, hfill1, hord1, hz0, initPeriodVariables_ordBacklog,
      prodQtyVec_bom3 (by norm_num)]; norm_num
  have hob1 : (mR ω u 1).ordBacklog = ![16, 18 + u, 6] := by
    rw [hob1_eq, hord1, hz0, initPeriodVariables_ordBacklog, add_zero, hprod1]
    ext i; fin_cases i <;> norm_num
  have hinv1 : (mR ω u 1).inv = ![0, 18, 0] := by
    rw [hinv1_eq, hi0_1, hprod1, vecMul_bom3_tr]; ext i; fin_cases i <;> norm_num
  have harr1_2 : (mR ω u 1).arrivals 2 = ![16, 18 + u, 2] := by
    have hfilt : (Finset.Icc 1 1).filter (fun v ↦ v + 1 = 2) = {1} := by decide
    ext i; rw [← mR_def, simRun_arrivals_eq_sum, hfilt, Finset.sum_singleton, mR_def ω u,
      shippedQtyVec_bom3, hord1, hprod1]; fin_cases i <;> rfl
  have hip2 : (mR ω u 2).ip = ![10, 30 + u, 6] := by
    rw [hip2_eq, hip1, hord1, vecMul_bom3_tr, effDemand_of_pos _ (by omega)]
    ext i; fin_cases i <;> norm_num [mD]; ring
  have ho2_0 : iterOrderVec bom3 ![10, 30 + u, 6] (mD ω 2) (mS u).ofLp 0 = ![12, 1, d2] := by
    ext i; rw [iterOrderVec_zero, initialOrderVec_apply]; fin_cases i <;>
      dsimp only [mD, mS, d2] <;> simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] <;>
      norm_num; rw [min_eq_right (by linarith)]; ring
  have hord2 : (mR ω u 2).ord = ![12 + d2, 1 + d2, d2] := by
    rw [hord2_eq, hLayer, hip2, iterOrderVec_succ, ho2_0]; ext i
    rw [baseStockOrderMap_apply, vecMul_bom3_tr]; fin_cases i <;>
      dsimp only [mD, mS, d2] <;> simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] <;>
      norm_num <;> rw [min_eq_right (by linarith)] <;> ring
  have hiTemp2 : (mR ω u 2).iTemp = ![4, 35 + u, -d2] := by
    rw [hiTemp2_eq, hinv1, harr1_2, hbOut1]; ext i; fin_cases i <;> norm_num [mD, d2]; ring
  have hi0_2 : (mR ω u 2).i0 = ![4, 35 + u, 0] := by
    rw [hi0_2_eq, hiTemp2]; ext i; fin_cases i <;>
      simp [max_eq_right (show 0 ≤ 35 + u by linarith), max_eq_left (show -d2 ≤ 0 by linarith)]
  have hbOut2 : (mR ω u 2).bOut = ![0, 0, d2] := by
    rw [hbOut2_eq, hiTemp2]; ext i; fin_cases i <;>
      simp [min_eq_left (show 0 ≤ 35 + u by linarith), min_eq_right (show -d2 ≤ 0 by linarith)]
  have hiNeed2 : (mR ω u 2).iNeed = ![d2 + 6, d2 + 6, 0] := by
    rw [hiNeed2_eq, hord2, hob1, vecMul_bom3_tr]; ext i; fin_cases i <;> simp
  have hfill2 : (mR ω u 2).fill = ![4 / (d2 + 6), 1, 1] := by
    rw [hfill2_eq, hi0_2, hiNeed2, fillRateVec_bom3 (by linarith) (by linarith) (by linarith)]
  have hprod2 : (mR ω u 2).prod = ![0, 0, 4] := by
    rw [hprod2_eq, hfill2, hord2, hob1,
      prodQtyVec_bom3 ((div_le_one (by linarith)).mpr (by linarith))]
    ext i; fin_cases i <;> simp [show d2 + 6 ≠ 0 by linarith]
  have hinv2 : (mR ω u 2).inv = ![0, 31 + u, 0] := by
    rw [hinv2_eq, hi0_2, hprod2, vecMul_bom3_tr]; ext i; fin_cases i <;> norm_num; ring
  have hcum2 : cumulativeCost bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1) ![1, 1, 1] ![3, 3, 3] 2
      (mS u) = (55 + 3 * d2) + u := by
    rw [cumulativeCost_def, mR_def ω u, hcum2_eq, hcum1_eq, hz0, initPeriodVariables_cumCost,
      hinv1, hbOut1, hinv2, hbOut2, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring
  exact ⟨hcum2, hip1, hiTemp1, hi0_1, hiNeed1, hfill1, ho1_0, hip2, hiTemp2, hi0_2, hiNeed2,
    hfill2, ho2_0⟩

private lemma me_isNonDegenerate (ω : Bool) :
    IsNonDegenerateSamplePath bom3 ![3, 21, 0] (mD ω) (fun _ _ ↦ 1)
      ![1, 1, 1] ![3, 3, 3] 2 (mS 0) := by
  obtain ⟨_, hip1, hiTemp1, hi0_1, hiNeed1, hfill1, ho1_0, hip2, hiTemp2, hi0_2, hiNeed2,
    hfill2, ho2_0⟩ := me_simRun_ray ω (u := 0) (by norm_num)
  have hd2 : 2 ≤ (if ω then (3 : ℝ) else 2) ∧ (if ω then (3 : ℝ) else 2) ≤ 3 := by
    cases ω <;> norm_num
  have hLayer : bomLayerCount bom3 - 1 = 1 := by rw [bomLayerCount_bom3]
  have hConj5 {r : Fin 3 → ℝ} (hr : r 0 < r 1) {i : Fin 3} (hp : IsProductionItem bom3 i) :
      ∃ jStar ∈ upstreamItems bom3 i, ∀ j ∈ upstreamItems bom3 i, j ≠ jStar → r jStar < r j := by
    rw [isProductionItem_iff] at hp; rcases hp with ⟨m, hm⟩
    have hi2 : i = 2 := by fin_cases i <;> fin_cases m <;> simp [bom3] at hm ⊢
    subst hi2; refine ⟨0, by rw [mem_upstreamItems_iff]; simp [bom3], fun j hj hj0 ↦ ?_⟩
    rw [mem_upstreamItems_iff] at hj
    have hj1 : j = 1 := by fin_cases j <;> simp_all [bom3]
    subst hj1; exact hr
  rw [isNonDegenerateSamplePath_iff, mR_def ω 0]; intro t ht1 ht2
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> dsimp only [Nat.reduceSub] <;> rw [hLayer]
  · refine ⟨fun i ↦ by rw [hip1]; fin_cases i <;> norm_num [mD, mS], fun k hk i ↦ ?_,
      fun i ↦ by rw [hiTemp1]; fin_cases i <;> norm_num,
      fun j hj ↦ by rw [hiNeed1] at hj ⊢; rw [hi0_1]; fin_cases j <;> simp at hj ⊢,
      fun i hp _ ↦ hConj5 (by rw [hfill1]; norm_num) hp⟩
    obtain rfl : k = 0 := by omega
    rw [hip1, ho1_0, vecMul_bom3_tr]; fin_cases i <;> norm_num [mD, mS]
  · refine ⟨fun i ↦ by rw [hip2]; fin_cases i <;> norm_num [mD, mS]; linarith,
      fun k hk i ↦ ?_, fun i ↦ by rw [hiTemp2]; fin_cases i <;> norm_num; linarith,
      fun j hj ↦ ?_,
      fun i hp _ ↦ hConj5 (by rw [hfill2]; exact (div_lt_one (by linarith)).mpr (by linarith)) hp⟩
    · obtain rfl : k = 0 := by omega
      rw [hip2, ho2_0, vecMul_bom3_tr]; fin_cases i <;> norm_num [mD, mS] <;> linarith
    · rw [hiNeed2] at hj ⊢; rw [hi0_2]; fin_cases j
      · norm_num; linarith
      · norm_num; linarith
      · norm_num at hj

private lemma coord_one_eq_one_of_ray_linear {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3)} (hGrad : HasGradientAt F g (mS 0)) (c : ℝ)
    (hLin : ∀ u : ℝ, -1 < u → u < 1 → F (mS u) = c + u) : g 1 = 1 := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hRayEq : mS = fun u : ℝ ↦ mS 0 + u • e₁ := by ext u i; fin_cases i <;> simp [mS, e₁]
  have hRayDeriv : HasDerivAt mS e₁ 0 := by
    rw [hRayEq]; exact ((hasDerivAt_const (0 : ℝ) (mS 0)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const e₁)).congr_deriv (by simp)
  have hComp : HasDerivAt (F ∘ mS) (inner ℝ g e₁) 0 :=
    (hasGradientAt_iff_hasFDerivAt.mp hGrad).comp_hasDerivAt 0 hRayDeriv
  have hEv : (F ∘ mS) =ᶠ[𝓝 0] (fun u : ℝ ↦ c + u) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with u hu using hLin u hu.1 hu.2
  have hLinDeriv : HasDerivAt (F ∘ mS) 1 0 :=
    (((hasDerivAt_const (0 : ℝ) c).add (hasDerivAt_id (0 : ℝ))).congr_deriv
      (zero_add 1)).congr_of_eventuallyEq hEv
  have hInner : inner ℝ g e₁ = g 1 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁]
  linarith [hComp.unique hLinDeriv, hInner]
end MultiEchelonWitness

/-- Concrete 3-item, 2-layer multi-echelon assembly BOM (`A 0 2 = 1`, `A 1 2 = 1`,
`bomLayerCount A = 2`, `0 < bomDensity A`, `IsAcyclicBom A`) with a genuine probability space
and stochastic demand jointly satisfying all hypotheses of `SimulationModel`, `GradientIPA`, and
`GradientBP` with non-zero sample-path and expected BP gradients. -/
theorem exists_intended_multiechelon_bom_instance :
    ∃ (μ : Measure Bool) (A : Matrix (Fin 3) (Fin 3) ℝ) (iInit : Fin 3 → ℝ)
      (D_out : Bool → ℕ → Fin 3 → ℝ) (L : Bool → ℕ → Fin 3 → ℕ) (h p : Fin 3 → ℝ)
      (s₀ : EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure μ ∧ D_out false ≠ D_out true ∧
      A 0 2 = 1 ∧ A 1 2 = 1 ∧ (∀ i j, 0 ≤ A i j) ∧ IsAcyclicBom A ∧
      bomLayerCount A = 2 ∧ 0 < bomDensity A ∧
      (∀ ω u i, 1 ≤ L ω u i) ∧ (∀ ω, NonCrossingLeadTimes 2 (L ω)) ∧
      (∀ i, 0 < h i ∧ 0 < p i) ∧
      (∀ ω, IsNonDegenerateSamplePath A iInit (D_out ω) (L ω) h p 2 s₀ ∧
        bpGradient A iInit (D_out ω) (L ω) h p 2 s₀ =
          ipaGradient A iInit (D_out ω) (L ω) h p 2 s₀ ∧
        bpGradient A iInit (D_out ω) (L ω) h p 2 s₀ ≠ 0) ∧
      HasGradientAt (fun s ↦ ∫ ω, cumulativeCost A iInit (D_out ω) (L ω) h p 2 s ∂μ)
        (∫ ω, WithLp.toLp 2 (bpGradient A iInit (D_out ω) (L ω) h p 2 s₀) ∂μ) s₀ ∧
      (∫ ω, WithLp.toLp 2 (bpGradient A iInit (D_out ω) (L ω) h p 2 s₀) ∂μ) ≠ 0 := by
  let h : Fin 3 → ℝ := ![1, 1, 1]; let p : Fin 3 → ℝ := ![3, 3, 3]
  let L0 : ℕ → Fin 3 → ℕ := fun _ _ ↦ 1
  obtain ⟨Kf, Uf, hUf, hLipf⟩ := exists_lipschitzOnWith_cumulativeCost_of_isNonDegenerate
    bom3_nonneg ![3, 21, 0] (mD false) L0 h p 2 (me_isNonDegenerate false)
  obtain ⟨Kt, Ut, hUt, hLipt⟩ := exists_lipschitzOnWith_cumulativeCost_of_isNonDegenerate
    bom3_nonneg ![3, 21, 0] (mD true) L0 h p 2 (me_isNonDegenerate true)
  let lipBound (ω : Bool) : ℝ := if ω then (Kt : ℝ) else (Kf : ℝ)
  have hExpGrad : HasGradientAt
      (fun s ↦ ∫ ω, cumulativeCost bom3 ![3, 21, 0] (mD ω) L0 h p 2 s ∂coinMeasure)
      (∫ ω, WithLp.toLp 2 (bpGradient bom3 ![3, 21, 0] (mD ω) L0 h p 2 (mS 0)) ∂coinMeasure)
      (mS 0) := by
    refine hasGradientAt_expectedCumulativeCost_bp coinMeasure bom3_nonneg ![3, 21, 0] mD
      (fun _ ↦ L0) (Eventually.of_forall fun _ _ _ ↦ le_rfl) h p 2 (Filter.inter_mem hUf hUt)
      (lipBound := lipBound)
      (Eventually.of_forall fun _ ↦ StronglyMeasurable.aestronglyMeasurable .of_discrete)
      Integrable.of_finite (StronglyMeasurable.aestronglyMeasurable .of_discrete)
      Integrable.of_finite (Eventually.of_forall fun ω s₁ hs₁ s₂ hs₂ ↦ ?_)
      (Eventually.of_forall me_isNonDegenerate)
    cases ω <;> [simpa [lipBound, Real.norm_eq_abs] using
      (lipschitzOnWith_iff_norm_sub_le.mp hLipf) hs₁.1 hs₂.1;
      simpa [lipBound, Real.norm_eq_abs] using
        (lipschitzOnWith_iff_norm_sub_le.mp hLipt) hs₁.2 hs₂.2]
  have hDiff : mD false ≠ mD true := fun hEq ↦ by
    have := congr_fun (congr_fun hEq 2) 2; norm_num [mD] at this
  refine ⟨coinMeasure, bom3, ![3, 21, 0], mD, fun _ ↦ L0, h, p, mS 0, inferInstance, hDiff,
    by simp [bom3], by simp [bom3], bom3_nonneg, isAcyclicBom_bom3, bomLayerCount_bom3,
    bomDensity_bom3_pos, fun _ _ _ ↦ le_rfl, fun _ ↦ nonCrossingLeadTimes_of_const 2 (fun _ ↦ 1),
    fun i ↦ by fin_cases i <;> norm_num [h, p], fun ω ↦ ?_, hExpGrad, ?_⟩
  · refine ⟨me_isNonDegenerate ω, bpGradient_eq_ipaGradient bom3 bom3_nonneg ![3, 21, 0] (mD ω)
      L0 (fun _ _ ↦ le_rfl) h p 2 (mS 0), fun hz ↦ ?_⟩
    have hGradω := hasGradientAt_cumulativeCost_bpGradient bom3_nonneg ![3, 21, 0] (mD ω) L0
      (fun _ _ ↦ le_rfl) h p 2 (me_isNonDegenerate ω)
    have h1 := coord_one_eq_one_of_ray_linear hGradω (55 + 3 * (if ω then (3 : ℝ) else 2))
      (fun u hu1 _ ↦ (me_simRun_ray ω hu1).1)
    rw [hz] at h1; norm_num at h1
  · intro hz
    have h1 := coord_one_eq_one_of_ray_linear hExpGrad (125 / 2) fun u hu1 _ ↦ by
      rw [integral_coinMeasure, (me_simRun_ray false hu1).1, (me_simRun_ray true hu1).1]
      norm_num [smul_eq_mul]; ring
    rw [hz] at h1; norm_num at h1

end Papers.arxiv_2201_05868
