module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cross-Entropy Sample and Logit-Matrix Derivatives and Convexity (`arXiv:2209.09211v2`)

This module establishes the Euclidean smoothness (`C^r` for every `r : ℕ∞ω`), explicit first and
second Fréchet derivatives, Hessian positive semidefiniteness, uniform-logit Hessian evaluation,
global convexity, and first-order supporting-hyperplane inequalities for the sample cross-entropy
loss `ceLoss` and the logit-matrix objective `logitObjective`.

## Main declarations

- `Papers.arxiv_2209_09211.ceSampleHessianBilin`,
  `Papers.arxiv_2209_09211.ceSampleHessianBilin_self_nonneg`,
  `Papers.arxiv_2209_09211.ceSampleHessianBilin_const`,
  `Papers.arxiv_2209_09211.logitHessianBilin`,
  `Papers.arxiv_2209_09211.logitHessianBilin_self_nonneg`: sample and logit-matrix cross-entropy
  Hessian bilinear forms, positive semidefiniteness, and uniform-logit evaluation.
- `Papers.arxiv_2209_09211.contDiff_ceLoss`, `Papers.arxiv_2209_09211.hasFDerivAt_ceLoss`,
  `Papers.arxiv_2209_09211.fderiv_ceLoss_apply`,
  `Papers.arxiv_2209_09211.fderiv_fderiv_ceLoss_apply`,
  `Papers.arxiv_2209_09211.logitObjectivePi`,
  `Papers.arxiv_2209_09211.contDiff_logitObjectivePi`,
  `Papers.arxiv_2209_09211.fderiv_logitObjectivePi_apply`,
  `Papers.arxiv_2209_09211.fderiv_fderiv_logitObjectivePi_apply`,
  `Papers.arxiv_2209_09211.contDiff_logitGradMatrix_pi_apply`: smoothness and explicit first
  and second Fréchet derivatives of `ceLoss`, `logitObjectivePi`, and `logitGradMatrix`.
- `Papers.arxiv_2209_09211.convexOn_univ_logitObjective`,
  `Papers.arxiv_2209_09211.ceLoss_sub_ge_sum_softmax_mul`,
  `Papers.arxiv_2209_09211.logitObjective_sub_ge_trace_logitGradMatrix`: convexity and
  first-order supporting-hyperplane inequalities for `ceLoss` and `logitObjective`.

## Source correspondence

- `Sections_revised_main/appendix.tex`, lines 144–171 (`\label{subsec:grad CE}`), lines 277–294
  (`\label{eq:M grad}`, `\label{eqn:gradient-CE}`), and lines 510–513 (`\label{eqn:hessian-lce}`):
  all declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open scoped BigOperators ContDiff InnerProductSpace Matrix

/-- Second-derivative bilinear form of the cross-entropy sample loss at logit vector `z`:
`∑ ℓ, softmax(z)_ℓ u_ℓ v_ℓ - (∑ ℓ, softmax(z)_ℓ u_ℓ) (∑ ℓ, softmax(z)_ℓ v_ℓ)`. -/
def ceSampleHessianBilin {K : ℕ} (z u v : Fin K → ℝ) : ℝ :=
  ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * u ℓ * v ℓ -
    (∑ ℓ : Fin K, Finset.univ.softmax z ℓ * u ℓ) *
      (∑ ℓ : Fin K, Finset.univ.softmax z ℓ * v ℓ)

/-- Definitional unfolding of `ceSampleHessianBilin`. -/
theorem ceSampleHessianBilin_def {K : ℕ} (z u v : Fin K → ℝ) :
    ceSampleHessianBilin z u v =
      ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * u ℓ * v ℓ -
        (∑ ℓ : Fin K, Finset.univ.softmax z ℓ * u ℓ) *
          (∑ ℓ : Fin K, Finset.univ.softmax z ℓ * v ℓ) := by rw [ceSampleHessianBilin]

@[simp]
theorem ceSampleHessianBilin_zero_left {K : ℕ} (z v : Fin K → ℝ) :
    ceSampleHessianBilin z 0 v = 0 := by simp [ceSampleHessianBilin]

@[simp]
theorem ceSampleHessianBilin_zero_right {K : ℕ} (z u : Fin K → ℝ) :
    ceSampleHessianBilin z u 0 = 0 := by simp [ceSampleHessianBilin]

/-- The cross-entropy sample Hessian quadratic form `ceSampleHessianBilin z u u` is nonnegative for
all `z` and `u`. -/
theorem ceSampleHessianBilin_self_nonneg {K : ℕ} (z u : Fin K → ℝ) :
    0 ≤ ceSampleHessianBilin z u u := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [ceSampleHessianBilin]
  · have hs : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
    set p : Fin K → ℝ := Finset.univ.softmax z
    set μ : ℝ := ∑ ℓ : Fin K, p ℓ * u ℓ
    have hvar : ceSampleHessianBilin z u u = ∑ ℓ : Fin K, p ℓ * (u ℓ - μ) ^ 2 := by
      have hterm (ℓ : Fin K) :
          p ℓ * (u ℓ - μ) ^ 2 = p ℓ * u ℓ * u ℓ - 2 * μ * (p ℓ * u ℓ) + μ ^ 2 * p ℓ := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_softmax hs z, ceSampleHessianBilin]
      ring
    rw [hvar]
    exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (Finset.univ.softmax_nonneg z ℓ) (sq_nonneg _)

/-- At any constant logit vector `fun _ ↦ c` with `1 ≤ K`, `ceSampleHessianBilin` evaluates to the
scaled centering bilinear form `K⁻¹ ∑_ℓ u_ℓ v_ℓ - (K²)⁻¹ (∑_ℓ u_ℓ) (∑_ℓ v_ℓ)`. -/
theorem ceSampleHessianBilin_const {K : ℕ} (hK : 1 ≤ K) (c : ℝ) (u v : Fin K → ℝ) :
    ceSampleHessianBilin (fun _ ↦ c) u v =
      (K : ℝ)⁻¹ * ∑ ℓ : Fin K, u ℓ * v ℓ -
        ((K : ℝ) ^ 2)⁻¹ * (∑ ℓ : Fin K, u ℓ) * (∑ ℓ : Fin K, v ℓ) := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  have hsoft (ℓ : Fin K) : Finset.univ.softmax (fun _ ↦ c) ℓ = (K : ℝ)⁻¹ := by
    simpa using Finset.softmax_const hs c ℓ
  rw [ceSampleHessianBilin]
  simp_rw [hsoft, mul_assoc (K : ℝ)⁻¹, ← Finset.mul_sum]
  ring

/-- Second-derivative bilinear form of `logitObjective K n` at `M : Matrix (Fin K) (Fin (K * n)) ℝ`,
averaging `ceSampleHessianBilin` across the `K * n` columns. -/
def logitHessianBilin (K n : ℕ) (M U V : Matrix (Fin K) (Fin (K * n)) ℝ) : ℝ :=
  ((K * n : ℕ) : ℝ)⁻¹ *
    ∑ idx : Fin (K * n),
      ceSampleHessianBilin (Matrix.frameCol M idx) (Matrix.frameCol U idx)
        (Matrix.frameCol V idx)

/-- Definitional unfolding of `logitHessianBilin`. -/
theorem logitHessianBilin_def (K n : ℕ) (M U V : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitHessianBilin K n M U V =
      ((K * n : ℕ) : ℝ)⁻¹ *
        ∑ idx : Fin (K * n),
          ceSampleHessianBilin (Matrix.frameCol M idx) (Matrix.frameCol U idx)
            (Matrix.frameCol V idx) := by rw [logitHessianBilin]

@[simp]
theorem logitHessianBilin_zero_left (K n : ℕ) (M V : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitHessianBilin K n M 0 V = 0 := by
  have h0 (idx : Fin (K * n)) :
      (Matrix.frameCol (0 : Matrix (Fin K) (Fin (K * n)) ℝ) idx : Fin K → ℝ) = 0 := by
    ext ℓ; simp [Matrix.frameCol_apply]
  simp [logitHessianBilin, h0]

@[simp]
theorem logitHessianBilin_zero_right (K n : ℕ) (M U : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitHessianBilin K n M U 0 = 0 := by
  have h0 (idx : Fin (K * n)) :
      (Matrix.frameCol (0 : Matrix (Fin K) (Fin (K * n)) ℝ) idx : Fin K → ℝ) = 0 := by
    ext ℓ; simp [Matrix.frameCol_apply]
  simp [logitHessianBilin, h0]

/-- Positive semidefiniteness of `logitHessianBilin K n M` along any perturbation `U`. -/
theorem logitHessianBilin_self_nonneg (K n : ℕ) (M U : Matrix (Fin K) (Fin (K * n)) ℝ) :
    0 ≤ logitHessianBilin K n M U U := by
  rw [logitHessianBilin]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun idx _ ↦ ceSampleHessianBilin_self_nonneg _ _)

private theorem hasFDerivAt_sum_exp {K : ℕ} (z : Fin K → ℝ) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ ∑ ℓ : Fin K, Real.exp (w ℓ))
      (∑ ℓ : Fin K, Real.exp (z ℓ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ) z := by
  have hterm (ℓ : Fin K) :
      HasFDerivAt (fun w : Fin K → ℝ ↦ Real.exp (w ℓ))
        (Real.exp (z ℓ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ) z := by
    refine ((Real.hasDerivAt_exp (z ℓ)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ).hasFDerivAt).congr_fderiv ?_
    ext u; simp [mul_comm]
  simpa using HasFDerivAt.fun_sum fun ℓ _ ↦ hterm ℓ

/-- The cross-entropy sample loss `z ↦ ceLoss z k` is `C^r` smooth for every smoothness order
`r : ℕ∞ω` (in particular `r = ∞` and `r = 2`). -/
theorem contDiff_ceLoss {K : ℕ} (k : Fin K) {r : ℕ∞ω} :
    ContDiff ℝ r (fun z : Fin K → ℝ ↦ ceLoss z k) := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hrew : (fun z : Fin K → ℝ ↦ ceLoss z k) =
      fun z ↦ Real.log (∑ ℓ : Fin K, Real.exp (z ℓ)) - z k := by
    funext z; rw [ceLoss_eq_logSumExp_sub, Finset.logSumExp_def]
  rw [hrew]
  have hexp : ContDiff ℝ r (fun z : Fin K → ℝ ↦ ∑ ℓ : Fin K, Real.exp (z ℓ)) :=
    ContDiff.sum fun ℓ _ ↦
      Real.contDiff_exp.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ).contDiff
  exact (contDiff_iff_contDiffAt.mpr fun z ↦
    (hexp.contDiffAt (x := z)).log (Finset.sum_exp_pos hs z).ne').sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).contDiff

/-- Explicit `HasFDerivAt` formula for `z ↦ ceLoss z k` at `z : Fin K → ℝ`. -/
theorem hasFDerivAt_ceLoss {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ ceLoss w k)
      (∑ ℓ : Fin K,
        (Finset.univ.softmax z ℓ - if ℓ = k then 1 else 0) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ) z := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hpos : (∑ ℓ : Fin K, Real.exp (z ℓ)) ≠ 0 := (Finset.sum_exp_pos hs z).ne'
  have hrew : (fun w : Fin K → ℝ ↦ ceLoss w k) =
      fun w ↦ Real.log (∑ ℓ : Fin K, Real.exp (w ℓ)) - w k := by
    funext w; rw [ceLoss_eq_logSumExp_sub, Finset.logSumExp_def]
  rw [hrew]
  refine (((Real.hasDerivAt_log hpos).comp_hasFDerivAt z (hasFDerivAt_sum_exp z)).sub
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).hasFDerivAt).congr_fderiv ?_
  ext u
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.softmax_apply]
  have hdelta : ∑ ℓ : Fin K, (if ℓ = k then (1 : ℝ) else 0) * u ℓ = u k := by simp
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hdelta, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [div_eq_mul_inv]; ring

/-- Directional Fréchet derivative of `z ↦ ceLoss z k` along `u : Fin K → ℝ`. -/
theorem fderiv_ceLoss_apply {K : ℕ} (z u : Fin K → ℝ) (k : Fin K) :
    fderiv ℝ (fun w : Fin K → ℝ ↦ ceLoss w k) z u =
      ∑ ℓ : Fin K, (Finset.univ.softmax z ℓ - if ℓ = k then 1 else 0) * u ℓ := by
  rw [(hasFDerivAt_ceLoss z k).fderiv]; simp

private theorem hasFDerivAt_softmax_apply {K : ℕ} (hs : (Finset.univ : Finset (Fin K)).Nonempty)
    (z : Fin K → ℝ) (ℓ : Fin K) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ Finset.univ.softmax w ℓ)
      (Finset.univ.softmax z ℓ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ -
        Finset.univ.softmax z ℓ •
          ∑ j : Fin K,
            Finset.univ.softmax z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) z := by
  have hS_ne : (∑ j : Fin K, Real.exp (z j)) ≠ 0 := (Finset.sum_exp_pos hs z).ne'
  have hexp :
      HasFDerivAt (fun w : Fin K → ℝ ↦ Real.exp (w ℓ))
        (Real.exp (z ℓ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ) z := by
    refine ((Real.hasDerivAt_exp (z ℓ)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ).hasFDerivAt).congr_fderiv ?_
    ext u; simp [mul_comm]
  have hinv := (hasDerivAt_inv hS_ne).comp_hasFDerivAt z (hasFDerivAt_sum_exp z)
  have hrew : (fun w : Fin K → ℝ ↦ Finset.univ.softmax w ℓ) =
      fun w : Fin K → ℝ ↦ Real.exp (w ℓ) * (∑ j : Fin K, Real.exp (w j))⁻¹ := by
    funext w; rw [Finset.softmax_apply, div_eq_mul_inv]
  rw [hrew]
  refine (hexp.mul hinv).congr_fderiv ?_
  ext u
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, Finset.softmax_apply]
  set S : ℝ := ∑ j : Fin K, Real.exp (z j)
  have hcomp_z : ((fun y : ℝ ↦ y⁻¹) ∘ fun w ↦ ∑ ℓ, Real.exp (w ℓ)) z = S⁻¹ := rfl
  have hsum_S :
      ∑ j : Fin K, Real.exp (z j) / S * u j = (∑ j : Fin K, Real.exp (z j) * u j) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_S, hcomp_z]
  field_simp [hS_ne]
  ring

/-- Second Fréchet derivative of `z ↦ ceLoss z k` evaluated on `(u, v)`. -/
theorem fderiv_fderiv_ceLoss_apply {K : ℕ} (z u v : Fin K → ℝ) (k : Fin K) :
    fderiv ℝ (fderiv ℝ (fun w : Fin K → ℝ ↦ ceLoss w k)) z u v =
      ceSampleHessianBilin z u v := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hfderiv_eq : fderiv ℝ (fun w : Fin K → ℝ ↦ ceLoss w k) = fun w : Fin K → ℝ ↦
      ∑ ℓ : Fin K, (Finset.univ.softmax w ℓ - if ℓ = k then 1 else 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ :=
    funext fun w ↦ (hasFDerivAt_ceLoss w k).fderiv
  have hsum :
      HasFDerivAt (fderiv ℝ (fun w : Fin K → ℝ ↦ ceLoss w k))
        (∑ ℓ : Fin K,
          (Finset.univ.softmax z ℓ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ -
              Finset.univ.softmax z ℓ •
                ∑ j : Fin K,
                  Finset.univ.softmax z j •
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).smulRight
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ)) z := by
    rw [hfderiv_eq]
    simpa using HasFDerivAt.fun_sum fun ℓ _ ↦
      ((hasFDerivAt_softmax_apply hs z ℓ).sub_const (if ℓ = k then (1 : ℝ) else 0)).smul_const
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ℓ)
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, ceSampleHessianBilin]
  have hexp_term (ℓ : Fin K) :
      (Finset.univ.softmax z ℓ * u ℓ -
          Finset.univ.softmax z ℓ * ∑ j : Fin K, Finset.univ.softmax z j * u j) * v ℓ =
        Finset.univ.softmax z ℓ * u ℓ * v ℓ -
          (∑ j : Fin K, Finset.univ.softmax z j * u j) *
            (Finset.univ.softmax z ℓ * v ℓ) := by ring
  simp_rw [hexp_term, Finset.sum_sub_distrib, ← Finset.mul_sum]

private def piColCLM (I J : Type*) [Fintype I] [Fintype J] (j : J) :
    (I → J → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private theorem piColCLM_apply (I J : Type*) [Fintype I] [Fintype J] (j : J) (M : I → J → ℝ) :
    piColCLM I J j M = (Matrix.frameCol (Matrix.of M) j : I → ℝ) := by
  ext i; rfl

/-- Function-space carrier for `logitObjective K n` on `Fin K → Fin (K * n) → ℝ`. -/
def logitObjectivePi (K n : ℕ) (M : Fin K → Fin (K * n) → ℝ) : ℝ :=
  logitObjective K n (Matrix.of M)

/-- Definitional unfolding of `logitObjectivePi`. -/
theorem logitObjectivePi_def (K n : ℕ) (M : Fin K → Fin (K * n) → ℝ) :
    logitObjectivePi K n M = logitObjective K n (Matrix.of M) := by rw [logitObjectivePi]

/-- The logit-matrix cross-entropy objective `logitObjectivePi K n` is `C^r` smooth for every
`r : ℕ∞ω` (in particular `r = ∞` and `r = 2`). -/
theorem contDiff_logitObjectivePi (K n : ℕ) {r : ℕ∞ω} :
    ContDiff ℝ r (logitObjectivePi K n) := by
  have hrew : logitObjectivePi K n = fun M : Fin K → Fin (K * n) → ℝ ↦
      ((K * n : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * n),
        ceLoss (piColCLM (Fin K) (Fin (K * n)) idx M) (sampleClass idx) := by
    funext M; rw [logitObjectivePi_def, logitObjective_eq_sum_samples]; simp
  rw [hrew]
  exact contDiff_const.mul
    (ContDiff.sum fun idx _ ↦
      (contDiff_ceLoss (sampleClass idx)).comp (piColCLM (Fin K) (Fin (K * n)) idx).contDiff)

private theorem hasFDerivAt_logitObjectivePi (K n : ℕ) (M : Fin K → Fin (K * n) → ℝ) :
    HasFDerivAt (logitObjectivePi K n)
      (((K * n : ℕ) : ℝ)⁻¹ •
        ∑ idx : Fin (K * n),
          (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx))
              (Matrix.frameCol (Matrix.of M) idx)).comp
            (piColCLM (Fin K) (Fin (K * n)) idx)) M := by
  have hrew : logitObjectivePi K n = fun M' : Fin K → Fin (K * n) → ℝ ↦
      ((K * n : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * n),
        ceLoss (piColCLM (Fin K) (Fin (K * n)) idx M') (sampleClass idx) := by
    funext M'; rw [logitObjectivePi_def, logitObjective_eq_sum_samples]; simp
  rw [hrew]
  have hsum :
      HasFDerivAt
        (fun M' : Fin K → Fin (K * n) → ℝ ↦ ∑ idx : Fin (K * n),
          ceLoss (piColCLM (Fin K) (Fin (K * n)) idx M') (sampleClass idx))
        (∑ idx : Fin (K * n),
          (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx))
              (Matrix.frameCol (Matrix.of M) idx)).comp
            (piColCLM (Fin K) (Fin (K * n)) idx)) M := by
    exact HasFDerivAt.fun_sum fun idx _ ↦ by
      have hce := ((contDiff_ceLoss (sampleClass idx) (r := 1)).differentiable one_ne_zero
        (piColCLM (Fin K) (Fin (K * n)) idx M)).hasFDerivAt
      rw [← piColCLM_apply (Fin K) (Fin (K * n)) idx M]
      exact hce.comp M (piColCLM (Fin K) (Fin (K * n)) idx).hasFDerivAt
  simpa [smul_eq_mul] using hsum.const_mul (((K * n : ℕ) : ℝ)⁻¹)

/-- Directional Fréchet derivative of `logitObjectivePi K n` at `M` along `U`:
`fderiv ℝ (logitObjectivePi K n) M U = ((logitGradMatrix K n (Matrix.of M))ᵀ * Matrix.of U).trace`.
-/
theorem fderiv_logitObjectivePi_apply (K n : ℕ) (M U : Fin K → Fin (K * n) → ℝ) :
    fderiv ℝ (logitObjectivePi K n) M U =
      ((logitGradMatrix K n (Matrix.of M))ᵀ * Matrix.of U).trace := by
  rw [(hasFDerivAt_logitObjectivePi K n M).fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    piColCLM_apply, smul_eq_mul, fderiv_ceLoss_apply, Matrix.frameCol_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, logitGradMatrix_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Second Fréchet derivative of `logitObjectivePi K n` at `M` evaluated on `(U, V)`. -/
theorem fderiv_fderiv_logitObjectivePi_apply (K n : ℕ)
    (M U V : Fin K → Fin (K * n) → ℝ) :
    fderiv ℝ (fderiv ℝ (logitObjectivePi K n)) M U V =
      logitHessianBilin K n (Matrix.of M) (Matrix.of U) (Matrix.of V) := by
  have hfderiv_eq : fderiv ℝ (logitObjectivePi K n) = fun M' : Fin K → Fin (K * n) → ℝ ↦
      ((K * n : ℕ) : ℝ)⁻¹ • ∑ idx : Fin (K * n),
        (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx))
            (piColCLM (Fin K) (Fin (K * n)) idx M')).comp
          (piColCLM (Fin K) (Fin (K * n)) idx) := by
    funext M'; rw [(hasFDerivAt_logitObjectivePi K n M').fderiv]; simp
  have hterm (idx : Fin (K * n)) :
      HasFDerivAt
        (fun M' : Fin K → Fin (K * n) → ℝ ↦
          (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx))
              (piColCLM (Fin K) (Fin (K * n)) idx M')).comp
            (piColCLM (Fin K) (Fin (K * n)) idx))
        (((ContinuousLinearMap.compL ℝ (Fin K → Fin (K * n) → ℝ) (Fin K → ℝ) ℝ).flip
            (piColCLM (Fin K) (Fin (K * n)) idx)).comp
          ((fderiv ℝ (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx)))
              (Matrix.frameCol (Matrix.of M) idx)).comp
            (piColCLM (Fin K) (Fin (K * n)) idx))) M := by
    let Lpost := (ContinuousLinearMap.compL ℝ (Fin K → Fin (K * n) → ℝ) (Fin K → ℝ) ℝ).flip
      (piColCLM (Fin K) (Fin (K * n)) idx)
    have hD2 : DifferentiableAt ℝ (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx)))
        (piColCLM (Fin K) (Fin (K * n)) idx M) :=
      (((contDiff_ceLoss (sampleClass idx) (r := 2)).contDiffAt).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hinner : HasFDerivAt
        (fun M' : Fin K → Fin (K * n) → ℝ ↦
          fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx))
            (piColCLM (Fin K) (Fin (K * n)) idx M'))
        ((fderiv ℝ (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx)))
            (Matrix.frameCol (Matrix.of M) idx)).comp
          (piColCLM (Fin K) (Fin (K * n)) idx)) M := by
      rw [← piColCLM_apply (Fin K) (Fin (K * n)) idx M]
      exact hD2.hasFDerivAt.comp M (piColCLM (Fin K) (Fin (K * n)) idx).hasFDerivAt
    exact Lpost.hasFDerivAt.comp M hinner
  have hD2_full : HasFDerivAt (fderiv ℝ (logitObjectivePi K n))
      (((K * n : ℕ) : ℝ)⁻¹ • ∑ idx : Fin (K * n),
        ((ContinuousLinearMap.compL ℝ (Fin K → Fin (K * n) → ℝ) (Fin K → ℝ) ℝ).flip
            (piColCLM (Fin K) (Fin (K * n)) idx)).comp
          ((fderiv ℝ (fderiv ℝ (fun z : Fin K → ℝ ↦ ceLoss z (sampleClass idx)))
              (Matrix.frameCol (Matrix.of M) idx)).comp
            (piColCLM (Fin K) (Fin (K * n)) idx))) M := by
    rw [hfderiv_eq]
    exact (HasFDerivAt.fun_sum fun idx _ ↦ hterm idx).const_smul (((K * n : ℕ) : ℝ)⁻¹)
  rw [hD2_full.fderiv]
  simp [logitHessianBilin, fderiv_fderiv_ceLoss_apply]

private def basisPi (I J : Type*) [DecidableEq I] [DecidableEq J] (i : I) (j : J) :
    I → J → ℝ :=
  fun i' j' ↦ if i' = i ∧ j' = j then 1 else 0

/-- Smoothness of each entry `(ℓ, idx)` of the logit-gradient matrix `logitGradMatrix K n` on
`Fin K → Fin (K * n) → ℝ`. -/
theorem contDiff_logitGradMatrix_pi_apply (K n : ℕ) (ℓ : Fin K) (idx : Fin (K * n)) :
    ContDiff ℝ ∞
      (fun M : Fin K → Fin (K * n) → ℝ ↦ logitGradMatrix K n (Matrix.of M) ℓ idx) := by
  have hfn :
      (fun M : Fin K → Fin (K * n) → ℝ ↦ logitGradMatrix K n (Matrix.of M) ℓ idx) =
      fun M ↦ fderiv ℝ (logitObjectivePi K n) M (basisPi (Fin K) (Fin (K * n)) ℓ idx) := by
    funext M
    rw [fderiv_logitObjectivePi_apply, Matrix.trace]
    change _ = ∑ j : Fin (K * n),
      ((logitGradMatrix K n (Matrix.of M))ᵀ * Matrix.of (basisPi _ _ ℓ idx)) j j
    simp only [basisPi, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, logitGradMatrix_apply, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single idx
        (fun j hj ↦ Finset.sum_eq_zero fun j₁ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj),
      Fintype.sum_eq_single ℓ (fun j₁ hj₁ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj₁)]
    simp
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (basisPi (Fin K) (Fin (K * n)) ℓ idx)).contDiff.comp
    ((contDiff_logitObjectivePi K n (r := (⊤ : WithTop ℕ∞))).fderiv_right (by simp))

private theorem convexOn_univ_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x := by
      funext x; simp [Finset.sum_insert hi]
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Global convexity of `logitObjective K n` on `Set.univ`. -/
theorem convexOn_univ_logitObjective (K n : ℕ) :
    ConvexOn ℝ Set.univ (logitObjective K n) := by
  have hrew : logitObjective K n = fun M : Matrix (Fin K) (Fin (K * n)) ℝ ↦
      ((K * n : ℕ) : ℝ)⁻¹ • ∑ idx : Fin (K * n), ceLoss (Matrix.frameCol M idx) (sampleClass idx) :=
    funext fun M ↦ by rw [logitObjective_eq_sum_samples, smul_eq_mul]
  rw [hrew]
  refine (convexOn_univ_finset_sum Finset.univ _ fun idx _ ↦ ?_).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  let k : Fin K := sampleClass idx
  let colMap : Matrix (Fin K) (Fin (K * n)) ℝ →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun M ℓ ↦ M ℓ idx, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let negCoordMap : Matrix (Fin K) (Fin (K * n)) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ -M k idx
      map_add' := fun A B ↦ by simp; ring
      map_smul' := fun c A ↦ by simp }
  have hterm_eq : (fun M : Matrix (Fin K) (Fin (K * n)) ℝ ↦ ceLoss (Matrix.frameCol M idx) k) =
      fun M ↦ Finset.univ.logSumExp (colMap M) + negCoordMap M := by
    funext M
    have hcol : (Matrix.frameCol M idx : Fin K → ℝ) = colMap M := by
      ext ℓ; rw [Matrix.frameCol_apply]; rfl
    have hneg : negCoordMap M = -colMap M k := rfl
    rw [ceLoss_eq_logSumExp_sub, hcol, hneg, sub_eq_add_neg]
  rw [hterm_eq]
  exact ((Finset.convexOn_univ_logSumExp ⟨k, Finset.mem_univ k⟩).comp_linearMap colMap).add
    (negCoordMap.convexOn convex_univ)

/-- Sample-level first-order convexity inequality for `ceLoss` via Kullback–Leibler duality on the
probability simplex. -/
theorem ceLoss_sub_ge_sum_softmax_mul {K : ℕ} (z z' : Fin K → ℝ) (k : Fin K) :
    ∑ ℓ : Fin K, (Finset.univ.softmax z ℓ - if ℓ = k then 1 else 0) * (z' ℓ - z ℓ) ≤
      ceLoss z' k - ceLoss z k := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hkl := Finset.sum_mul_sub_sum_mul_log_le_logSumExp (Finset.isSimplexWeightOn_softmax hs z) z'
  have hent : ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * Real.log (Finset.univ.softmax z ℓ) =
      ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * z ℓ - Finset.univ.logSumExp z := by
    simp_rw [Finset.log_softmax hs z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_softmax hs z, one_mul]
  have hsub : ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * (z' ℓ - z ℓ) =
      ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * z' ℓ -
        ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * z ℓ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hdelta : ∑ ℓ : Fin K, (if ℓ = k then (1 : ℝ) else 0) * (z' ℓ - z ℓ) = z' k - z k := by simp
  have hsplit : ∑ ℓ : Fin K, (Finset.univ.softmax z ℓ - if ℓ = k then 1 else 0) * (z' ℓ - z ℓ) =
      ∑ ℓ : Fin K, Finset.univ.softmax z ℓ * (z' ℓ - z ℓ) - (z' k - z k) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hdelta]
  rw [ceLoss_eq_logSumExp_sub, ceLoss_eq_logSumExp_sub, hsplit]
  linarith

/-- First-order convexity inequality for `logitObjective K n`:
`((logitGradMatrix K n M)ᵀ * (M' - M)).trace ≤ logitObjective K n M' - logitObjective K n M`. -/
theorem logitObjective_sub_ge_trace_logitGradMatrix (K n : ℕ)
    (M M' : Matrix (Fin K) (Fin (K * n)) ℝ) :
    ((logitGradMatrix K n M)ᵀ * (M' - M)).trace ≤
      logitObjective K n M' - logitObjective K n M := by
  have htrace : ((logitGradMatrix K n M)ᵀ * (M' - M)).trace =
      ((K * n : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * n), ∑ ℓ : Fin K,
        (Finset.univ.softmax (Matrix.frameCol M idx) ℓ -
            if ℓ = sampleClass idx then 1 else 0) *
          (Matrix.frameCol M' idx ℓ - Matrix.frameCol M idx ℓ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, logitGradMatrix_apply, Matrix.frameCol_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hobj : logitObjective K n M' - logitObjective K n M =
      ((K * n : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (K * n),
        (ceLoss (Matrix.frameCol M' idx) (sampleClass idx) -
          ceLoss (Matrix.frameCol M idx) (sampleClass idx)) := by
    rw [logitObjective_eq_sum_samples, logitObjective_eq_sum_samples, ← mul_sub,
      Finset.sum_sub_distrib]
  rw [htrace, hobj]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun idx _ ↦ ceLoss_sub_ge_sum_softmax_mul _ _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

end Papers.arxiv_2209_09211

end
