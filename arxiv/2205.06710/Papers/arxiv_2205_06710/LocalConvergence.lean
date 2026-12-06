module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.Setting
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Linear Convergence Under Lipschitz-Continuous Hessians

Formalizes Section 4.2 (`main.tex:815-895`, local convergence subsection) of Bellavia,
Fabrizi, and Morini (`arXiv:2205.06710`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- **Assumption 4.5**: Lipschitz-continuous Hessians (`HasLipschitzHessian`),
  equivalence with `TauCeti.HasLipschitzHessian` (`hasLipschitzHessian_iff_tauCeti`), the
  second-order Taylor gradient remainder bound (`HasLipschitzHessian.grad_taylor_remainder`),
  probabilistically accurate Hessian estimators (`IsProbAccurateHessian`) under canonical
  start-of-iteration filtration indexing `ℱ k`, and conditional independence of gradient and
  Hessian accuracy events (`IsCondIndepGivenFiltration`);
- **Lemma 4.6**: single-step joint accuracy probability bounds under
  conditional independence (`prob_inter_ge_of_condIndep`) and unconditional union bound
  (`prob_inter_ge_union_bound`), deterministic single-step local linear contraction
  (`lemma4_6_local_linear_contraction_step`), stochastic single-step contraction bounds
  (`lemma4_6_single_step_prob_lower_bound`, `lemma4_6_unconditional_union_bound`), and the full
  multi-step inductive local linear contraction theorem (`lemma4_6_multi_step_local_contraction`);
- Sharpness counterexample (`erratum_dependent_estimators_prob_bound`) and nontrivial filtration
  non-vacuity witnesses (`localConvergence_filtration_witness`,
  `lemma4_6_multi_step_local_contraction_witness`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2205_06710

section Assumption4_5

variable {n : ℕ}

private lemma toEuclideanCLM_sub (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A - B).toEuclideanLin.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A - Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
  ext v
  simp [Matrix.toEuclideanCLM_apply]

/-- First part of **Assumption 4.5**: Lipschitz continuity of the Hessian
operator `x ↦ (hess x).toEuclideanLin.toContinuousLinearMap` with constant `L_H > 0`. -/
def HasLipschitzHessian
    (hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (L_H : ℝ) : Prop :=
  0 < L_H ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
    ‖(hess x - hess y).toEuclideanLin.toContinuousLinearMap‖ ≤ L_H * ‖x - y‖

/-- Unfolding lemma for `HasLipschitzHessian`. -/
theorem hasLipschitzHessian_def
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L_H : ℝ} :
    HasLipschitzHessian hess L_H ↔
      0 < L_H ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
        ‖(hess x - hess y).toEuclideanLin.toContinuousLinearMap‖ ≤ L_H * ‖x - y‖ :=
  Iff.rfl

/-- Characterization of `HasLipschitzHessian` in terms of `TauCeti.HasLipschitzHessian` under
**Assumption 2.2** (`SmoothStronglyConvexObjective`). -/
theorem hasLipschitzHessian_iff_tauCeti
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN) :
    HasLipschitzHessian hess L_H ↔ 0 < L_H ∧ PaperLib.Optimization.HasLipschitzHessian L_H f := by
  rw [hasLipschitzHessian_def, PaperLib.Optimization.hasLipschitzHessian_iff]
  have hdiff_f : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
  have hdiff_grad : Differentiable ℝ (gradient f) := by
    rw [hf.gradient_eq]
    exact fun x ↦ (hf.hasFDerivAt_grad x).differentiableAt
  constructor
  · rintro ⟨hLH_pos, hlip⟩
    refine ⟨hLH_pos, hLH_pos.le, hdiff_f, hdiff_grad, fun x y ↦ ?_⟩
    rw [hf.hessianOperator_eq x, hf.hessianOperator_eq y, ← toEuclideanCLM_sub]
    exact hlip x y
  · rintro ⟨hLH_pos, _, _, _, hlip⟩
    refine ⟨hLH_pos, fun x y ↦ ?_⟩
    rw [toEuclideanCLM_sub, ← hf.hessianOperator_eq x, ← hf.hessianOperator_eq y]
    exact hlip x y

/-- Second-order Taylor remainder bound for gradients under Lipschitz-continuous Hessians:
`‖(hess x).toEuclideanLin (x - y) - (grad x - grad y)‖ ≤ (L_H / 2) * ‖x - y‖ ^ 2`. -/
theorem HasLipschitzHessian.grad_taylor_remainder
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hHlip : HasLipschitzHessian hess L_H)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(hess x).toEuclideanLin (x - y) - (grad x - grad y)‖ ≤ (L_H / 2) * ‖x - y‖ ^ 2 := by
  have htau : PaperLib.Optimization.HasLipschitzHessian L_H f :=
    ((hasLipschitzHessian_iff_tauCeti hf).mp hHlip).2
  have hbound := htau.norm_gradient_sub_sub_hessian_le x y
  rw [hf.gradient_eq, hf.hessianOperator_eq x, Matrix.toEuclideanCLM_apply] at hbound
  have hvec : (hess x).toEuclideanLin (x - y) - (grad x - grad y) =
      grad y - grad x - (hess x).toEuclideanLin (y - x) := by
    rw [← neg_sub y x, map_neg]
    abel
  rw [hvec, norm_sub_rev x y]
  exact hbound

/-- Second part of **Assumption 4.5**: using canonical start-of-iteration
filtration indexing where `ℱ k` is the history at the start of iteration `k` (so `J k` is
`ℱ (k + 1)`-measurable), `P(J k = 1 | ℱ k) ≥ 1 - δ_H` almost surely for all `k : ℕ`, with
`δ_H ∈ (0, 1)`. -/
def IsProbAccurateHessian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (J : ℕ → Ω → Prop) (δ_H : ℝ) : Prop :=
  0 < δ_H ∧ δ_H < 1 ∧
    ∀ k : ℕ, ∀ᵐ ω ∂P, 1 - δ_H ≤ P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω

/-- Unfolding lemma for `IsProbAccurateHessian`. -/
theorem isProbAccurateHessian_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {J : ℕ → Ω → Prop} {δ_H : ℝ} :
    IsProbAccurateHessian P ℱ J δ_H ↔
      0 < δ_H ∧ δ_H < 1 ∧
        ∀ k : ℕ, ∀ᵐ ω ∂P,
          1 - δ_H ≤ P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω :=
  Iff.rfl

/-- Conditional independence of the gradient and Hessian accuracy events `I k` and `J k` given
the start-of-iteration sigma-algebra `ℱ k`, needed for
`P(I k ∩ J k | ℱ k) ≥ (1 - δ_g)(1 - δ_H)` in **Lemma 4.6**. -/
def IsCondIndepGivenFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (I J : ℕ → Ω → Prop) : Prop :=
  ∀ k : ℕ, ∀ᵐ ω ∂P,
    P[Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω =
      P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω *
        P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω

/-- Unfolding lemma for `IsCondIndepGivenFiltration`. -/
theorem isCondIndepGivenFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {I J : ℕ → Ω → Prop} :
    IsCondIndepGivenFiltration P ℱ I J ↔
      ∀ k : ℕ, ∀ᵐ ω ∂P,
        P[Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω =
          P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω *
            P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω :=
  Iff.rfl

end Assumption4_5

section Lemma4_6

variable {n : ℕ}

/-- Under conditional independence given `ℱ k`, `(1 - δ_g) * (1 - δ_H) ≤ P.real {ω | I k ω ∧
J k ω}` for all `k : ℕ`. -/
theorem prob_inter_ge_of_condIndep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {I J : ℕ → Ω → Prop} {δ_g δ_H : ℝ}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | J k ω})
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ J δ_H)
    (hindep : IsCondIndepGivenFiltration P ℱ I J)
    (k : ℕ) :
    (1 - δ_g) * (1 - δ_H) ≤ P.real {ω | I k ω ∧ J k ω} := by
  obtain ⟨_, hδg1, hI_cond⟩ := isProbAccurateGradient_def.mp hI_acc
  obtain ⟨_, hδH1, hJ_cond⟩ := isProbAccurateHessian_def.mp hJ_acc
  have h1g_nonneg : 0 ≤ 1 - δ_g := sub_nonneg.mpr hδg1.le
  have h1H_nonneg : 0 ≤ 1 - δ_H := sub_nonneg.mpr hδH1.le
  have hmeas_IJ : MeasurableSet[mΩ] {ω | I k ω ∧ J k ω} :=
    (ℱ.le (k + 1) _ (hI_meas k)).inter (ℱ.le (k + 1) _ (hJ_meas k))
  have hint_eq : P.real {ω | I k ω ∧ J k ω} =
      ∫ ω, Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) hmeas_IJ, smul_eq_mul, mul_one]
  have hce_eq : ∫ ω, Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω, P[Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P :=
    (MeasureTheory.integral_condExp (ℱ.le k)).symm
  have hae_lb : ∀ᵐ ω ∂P,
      (1 - δ_g) * (1 - δ_H) ≤
        P[Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω := by
    filter_upwards [hindep k, hI_cond k, hJ_cond k] with ω hprod hIω hJω
    rw [hprod]
    exact mul_le_mul hIω hJω h1H_nonneg (h1g_nonneg.trans hIω)
  have hint_lb : ∫ _ω, (1 - δ_g) * (1 - δ_H) ∂P ≤
      ∫ ω, P[Set.indicator {ω' | I k ω' ∧ J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P :=
    integral_mono_ae (integrable_const _) integrable_condExp hae_lb
  rw [integral_const, probReal_univ, one_smul] at hint_lb
  linarith

/-- Without conditional independence, the union bound yields
`1 - δ_g - δ_H ≤ P.real {ω | I k ω ∧ J k ω}` for all `k : ℕ`. -/
theorem prob_inter_ge_union_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {I J : ℕ → Ω → Prop} {δ_g δ_H : ℝ}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | J k ω})
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ J δ_H)
    (k : ℕ) :
    1 - δ_g - δ_H ≤ P.real {ω | I k ω ∧ J k ω} := by
  obtain ⟨_, _, hI_cond⟩ := isProbAccurateGradient_def.mp hI_acc
  obtain ⟨_, _, hJ_cond⟩ := isProbAccurateHessian_def.mp hJ_acc
  have hIm : MeasurableSet[mΩ] {ω | I k ω} := ℱ.le (k + 1) _ (hI_meas k)
  have hJm : MeasurableSet[mΩ] {ω | J k ω} := ℱ.le (k + 1) _ (hJ_meas k)
  have hPI : 1 - δ_g ≤ P.real {ω | I k ω} := by
    have h1 : P.real {ω | I k ω} =
        ∫ ω, P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P := by
      rw [MeasureTheory.integral_condExp (ℱ.le k),
        MeasureTheory.integral_indicator_const (1 : ℝ) hIm, smul_eq_mul, mul_one]
    have h2 : ∫ _ω, (1 - δ_g) ∂P ≤
        ∫ ω, P[Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P :=
      integral_mono_ae (integrable_const _) integrable_condExp (hI_cond k)
    rw [integral_const, probReal_univ, one_smul] at h2
    linarith
  have hPJ : 1 - δ_H ≤ P.real {ω | J k ω} := by
    have h1 : P.real {ω | J k ω} =
        ∫ ω, P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P := by
      rw [MeasureTheory.integral_condExp (ℱ.le k),
        MeasureTheory.integral_indicator_const (1 : ℝ) hJm, smul_eq_mul, mul_one]
    have h2 : ∫ _ω, (1 - δ_H) ∂P ≤
        ∫ ω, P[Set.indicator {ω' | J k ω'} (fun _ ↦ (1 : ℝ)) | ℱ k] ω ∂P :=
      integral_mono_ae (integrable_const _) integrable_condExp (hJ_cond k)
    rw [integral_const, probReal_univ, one_smul] at h2
    linarith
  have hunion : P.real ({ω | I k ω} ∪ {ω | J k ω}) + P.real ({ω | I k ω} ∩ {ω | J k ω}) =
      P.real {ω | I k ω} + P.real {ω | J k ω} :=
    MeasureTheory.measureReal_union_add_inter hJm
  have hunion_le : P.real ({ω | I k ω} ∪ {ω | J k ω}) ≤ 1 := by
    simp
  have hinter_eq : {ω | I k ω ∧ J k ω} = {ω | I k ω} ∩ {ω | J k ω} := rfl
  rw [hinter_eq]
  linarith

/-- **Lemma 4.6** (`main.tex:844-895`, deterministic single-step local linear contraction):
when `t = 1` (`t_max = 1`), the full CG step `x + s` is accepted, and both gradient accuracy
(`I_k`) and Hessian accuracy (`J_k`) hold, we have
`‖(x + (1 : ℝ) • s) - xstar‖ ≤ (1 / lam1) * ((L_H / 2) * ‖x - xstar‖ + C * η_k +
2 * lamN * η_k / (1 - η_bar)) * ‖x - xstar‖`, and strictly `< C_tilde * ‖x - xstar‖` whenever
`x ≠ xstar`. -/
theorem lemma4_6_local_linear_contraction_step
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN L_H C η_bar η_k C_tilde : ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {x xstar g r : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    (hxstar : IsMinOn f Set.univ xstar)
    (hHlip : HasLipschitzHessian hess L_H)
    (hH : HasLoewnerBounds H lam1 lamN)
    (hη_pos : 0 < η_k) (hη_lt : η_k < η_bar) (hη_bar : η_bar < 1)
    (hcg : IsInexactNewtonStep H g (H.cgIterate (-g) 0 m) r η_k)
    (htrue : IsTrueGradientStep grad x g 1 η_k)
    (hhess_acc : ‖(H - hess x).toEuclideanLin.toContinuousLinearMap‖ ≤ C * η_k)
    (hsmall : (1 / lam1) * ((L_H / 2) * ‖x - xstar‖ + C * η_k +
      (2 * lamN * η_k) / (1 - η_bar)) < C_tilde) :
    let s := H.cgIterate (-g) 0 m
    ‖(x + (1 : ℝ) • s) - xstar‖ ≤
      (1 / lam1) * ((L_H / 2) * ‖x - xstar‖ + C * η_k +
        (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ ∧
      (x ≠ xstar → ‖(x + (1 : ℝ) • s) - xstar‖ < C_tilde * ‖x - xstar‖) := by
  intro s
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have h1mηbar : 0 < 1 - η_bar := sub_pos.mpr hη_bar
  have hsub_lin : (H - hess x).toEuclideanLin (x - xstar) =
      H.toEuclideanLin (x - xstar) - (hess x).toEuclideanLin (x - xstar) := by
    ext i
    simp [Matrix.toEuclideanLin]
  have hvec_id : H.toEuclideanLin ((x + (1 : ℝ) • s) - xstar) =
      ((hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)) +
      (H - hess x).toEuclideanLin (x - xstar) +
      (grad x - g) + r := by
    have hHs : H.toEuclideanLin s = -g + r := (isInexactNewtonStep_def.mp hcg).1
    have hg0 : grad xstar = 0 := hf.grad_eq_zero_of_isMinOn hxstar
    rw [one_smul, add_sub_right_comm, map_add, hHs, hg0, sub_zero, hsub_lin]
    abel
  have hinv_bound : ‖(x + (1 : ℝ) • s) - xstar‖ ≤
      (1 / lam1) * ‖H.toEuclideanLin ((x + (1 : ℝ) • s) - xstar)‖ := by
    have h1 := hH.mul_norm_le_norm_apply ((x + (1 : ℝ) • s) - xstar)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam1]
    linarith
  have hterm1 : ‖(hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)‖ ≤
      (L_H / 2) * ‖x - xstar‖ ^ 2 :=
    hHlip.grad_taylor_remainder hf x xstar
  have hterm2 : ‖(H - hess x).toEuclideanLin (x - xstar)‖ ≤ C * η_k * ‖x - xstar‖ :=
    (ContinuousLinearMap.le_opNorm
      ((H - hess x).toEuclideanLin.toContinuousLinearMap) (x - xstar)).trans
      (mul_le_mul_of_nonneg_right hhess_acc (norm_nonneg _))
  have htrue' : ‖grad x - g‖ ≤ η_k * ‖g‖ := by
    have h1 := isTrueGradientStep_def.mp htrue
    rw [one_mul, norm_sub_rev] at h1
    exact h1
  have hg_le_grad : (1 - η_k) * ‖g‖ ≤ ‖grad x‖ := by
    have htri : ‖g‖ ≤ ‖g - grad x‖ + ‖grad x‖ := by
      simpa [sub_add_cancel] using norm_add_le (g - grad x) (grad x)
    have h1 : ‖g - grad x‖ ≤ η_k * ‖g‖ := by
      simpa [one_mul] using isTrueGradientStep_def.mp htrue
    linarith
  have hg_le_dist : ‖g‖ ≤ (lamN / (1 - η_bar)) * ‖x - xstar‖ := by
    have hgrad_ub : ‖grad x‖ ≤ lamN * ‖x - xstar‖ := (hf.grad_norm_bounds hxstar x).2
    have h1 : (1 - η_bar) * ‖g‖ ≤ (1 - η_k) * ‖g‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mηbar]
    linarith
  have hterm34 : ‖grad x - g‖ + ‖r‖ ≤ ((2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by
    have h1 : ‖grad x - g‖ + ‖r‖ ≤ 2 * η_k * ‖g‖ := by
      linarith [htrue', (isInexactNewtonStep_def.mp hcg).2]
    have h2 : 2 * η_k * ‖g‖ ≤ 2 * η_k * ((lamN / (1 - η_bar)) * ‖x - xstar‖) :=
      mul_le_mul_of_nonneg_left hg_le_dist (by positivity)
    have h3 : 2 * η_k * ((lamN / (1 - η_bar)) * ‖x - xstar‖) =
        ((2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by ring
    linarith
  have hnorm_rhs : ‖H.toEuclideanLin ((x + (1 : ℝ) • s) - xstar)‖ ≤
      ((L_H / 2) * ‖x - xstar‖ + C * η_k + (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by
    rw [hvec_id]
    have htri : ‖((hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)) +
        (H - hess x).toEuclideanLin (x - xstar) + (grad x - g) + r‖ ≤
        ‖(hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)‖ +
        ‖(H - hess x).toEuclideanLin (x - xstar)‖ + (‖grad x - g‖ + ‖r‖) := by
      have t1 := norm_add_le
        (((hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)) +
          (H - hess x).toEuclideanLin (x - xstar) + (grad x - g)) r
      have t2 := norm_add_le
        (((hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar)) +
          (H - hess x).toEuclideanLin (x - xstar)) (grad x - g)
      have t3 := norm_add_le
        ((hess x).toEuclideanLin (x - xstar) - (grad x - grad xstar))
        ((H - hess x).toEuclideanLin (x - xstar))
      linarith
    have hsum_eq : (L_H / 2) * ‖x - xstar‖ ^ 2 + C * η_k * ‖x - xstar‖ +
        ((2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ =
        ((L_H / 2) * ‖x - xstar‖ + C * η_k + (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by
      ring
    linarith
  have hmain : ‖(x + (1 : ℝ) • s) - xstar‖ ≤
      (1 / lam1) * ((L_H / 2) * ‖x - xstar‖ + C * η_k +
        (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by
    calc
      ‖(x + (1 : ℝ) • s) - xstar‖ ≤
          (1 / lam1) * ‖H.toEuclideanLin ((x + (1 : ℝ) • s) - xstar)‖ := hinv_bound
      _ ≤ (1 / lam1) * (((L_H / 2) * ‖x - xstar‖ + C * η_k +
          (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖) :=
          mul_le_mul_of_nonneg_left hnorm_rhs (by positivity)
      _ = (1 / lam1) * ((L_H / 2) * ‖x - xstar‖ + C * η_k +
          (2 * lamN * η_k) / (1 - η_bar)) * ‖x - xstar‖ := by ring
  refine ⟨hmain, fun hne ↦ ?_⟩
  have hdist_pos : 0 < ‖x - xstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact lt_of_le_of_lt hmain (mul_lt_mul_of_pos_right hsmall hdist_pos)

private lemma single_step_contraction_subset
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (hHlip : HasLipschitzHessian hess L_H) {Ω : Type*}
    {X G r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {H : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {C eta_bar C_tilde : ℝ} {k_bar : ℕ}
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H k ω) lam1 lamN)
    (hη_pos : ∀ ω, 0 < eta k_bar ω) (hη_lt : ∀ ω, eta k_bar ω < eta_bar) (hη_bar : eta_bar < 1)
    (hcg : ∀ ω, IsInexactNewtonStep (H k_bar ω) (G k_bar ω)
      ((H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω)) (r k_bar ω) (eta k_bar ω))
    (hstep : ∀ ω, X (k_bar + 1) ω =
      X k_bar ω + (1 : ℝ) • (H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω))
    (hsmall : ∀ ω, (1 / lam1) * ((L_H / 2) * ‖X k_bar ω - xstar‖ + C * eta k_bar ω +
      (2 * lamN * eta k_bar ω) / (1 - eta_bar)) < C_tilde) :
    {ω | IsTrueGradientStep grad (X k_bar ω) (G k_bar ω) 1 (eta k_bar ω) ∧
      ‖(H k_bar ω - hess (X k_bar ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
        C * eta k_bar ω} ⊆
    {ω | ‖X (k_bar + 1) ω - xstar‖ ≤ C_tilde * ‖X k_bar ω - xstar‖ ∧
      (X k_bar ω ≠ xstar → ‖X (k_bar + 1) ω - xstar‖ < C_tilde * ‖X k_bar ω - xstar‖)} := by
  intro ω ⟨hIω, hJω⟩
  have hHω := (hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k_bar
  have hdet := lemma4_6_local_linear_contraction_step hf hxstar hHlip
    hHω (hη_pos ω) (hη_lt ω) hη_bar (hcg ω) hIω hJω (hsmall ω)
  dsimp only at hdet
  dsimp only [mem_ofPred_eq]
  rw [hstep ω]
  refine ⟨hdet.1.trans (mul_le_mul_of_nonneg_right (hsmall ω).le (norm_nonneg _)), hdet.2⟩

/-- **Lemma 4.6** (`main.tex:844-895`, stochastic single-step local contraction): under
**Assumption 4.5** and conditional independence of the gradient and Hessian accuracy events
given `ℱ k_bar`, accepting a full CG step `X (k_bar + 1) = X k_bar + s_{k_bar}` achieves local
linear contraction with factor `C_tilde` with probability at least `(1 - δ_g) * (1 - δ_H)`. -/
theorem lemma4_6_single_step_prob_lower_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (hHlip : HasLipschitzHessian hess L_H)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {X G r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {H : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {C eta_bar δ_g δ_H C_tilde : ℝ} {k_bar : ℕ}
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H k ω) lam1 lamN)
    (hη_pos : ∀ ω, 0 < eta k_bar ω) (hη_lt : ∀ ω, eta k_bar ω < eta_bar) (hη_bar : eta_bar < 1)
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)) δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ
      (fun k ω ↦ ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω) δ_H)
    (hindep : IsCondIndepGivenFiltration P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω))
      (fun k ω ↦ ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω))
    (hcg : ∀ ω, IsInexactNewtonStep (H k_bar ω) (G k_bar ω)
      ((H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω)) (r k_bar ω) (eta k_bar ω))
    (hstep : ∀ ω, X (k_bar + 1) ω =
      X k_bar ω + (1 : ℝ) • (H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω))
    (hsmall : ∀ ω, (1 / lam1) * ((L_H / 2) * ‖X k_bar ω - xstar‖ + C * eta k_bar ω +
      (2 * lamN * eta k_bar ω) / (1 - eta_bar)) < C_tilde) :
    (1 - δ_g) * (1 - δ_H) ≤
      P.real {ω | ‖X (k_bar + 1) ω - xstar‖ ≤ C_tilde * ‖X k_bar ω - xstar‖ ∧
        (X k_bar ω ≠ xstar → ‖X (k_bar + 1) ω - xstar‖ < C_tilde * ‖X k_bar ω - xstar‖)} :=
  (prob_inter_ge_of_condIndep hI_meas hJ_meas hI_acc hJ_acc hindep k_bar).trans
    (MeasureTheory.measureReal_mono
      (single_step_contraction_subset hf hxstar hHlip hH_unif hη_pos hη_lt hη_bar hcg hstep hsmall))

/-- Unconditional union-bound counterpart of **Lemma 4.6** when gradient and Hessian accuracy
events need not be conditionally independent given `ℱ k_bar`. -/
theorem lemma4_6_unconditional_union_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (hHlip : HasLipschitzHessian hess L_H)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {X G r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {H : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {C eta_bar δ_g δ_H C_tilde : ℝ} {k_bar : ℕ}
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H k ω) lam1 lamN)
    (hη_pos : ∀ ω, 0 < eta k_bar ω) (hη_lt : ∀ ω, eta k_bar ω < eta_bar) (hη_bar : eta_bar < 1)
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)) δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ
      (fun k ω ↦ ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω) δ_H)
    (hcg : ∀ ω, IsInexactNewtonStep (H k_bar ω) (G k_bar ω)
      ((H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω)) (r k_bar ω) (eta k_bar ω))
    (hstep : ∀ ω, X (k_bar + 1) ω =
      X k_bar ω + (1 : ℝ) • (H k_bar ω).cgIterate (-G k_bar ω) 0 (m_cg k_bar ω))
    (hsmall : ∀ ω, (1 / lam1) * ((L_H / 2) * ‖X k_bar ω - xstar‖ + C * eta k_bar ω +
      (2 * lamN * eta k_bar ω) / (1 - eta_bar)) < C_tilde) :
    1 - δ_g - δ_H ≤
      P.real {ω | ‖X (k_bar + 1) ω - xstar‖ ≤ C_tilde * ‖X k_bar ω - xstar‖ ∧
        (X k_bar ω ≠ xstar → ‖X (k_bar + 1) ω - xstar‖ < C_tilde * ‖X k_bar ω - xstar‖)} :=
  (prob_inter_ge_union_bound hI_meas hJ_meas hI_acc hJ_acc k_bar).trans
    (MeasureTheory.measureReal_mono
      (single_step_contraction_subset hf hxstar hHlip hH_unif hη_pos hη_lt hη_bar hcg hstep hsmall))

private lemma multi_step_good_event_prob_ge
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {I J : ℕ → Ω → Prop} {δ_g δ_H : ℝ}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | J k ω})
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ J δ_H)
    (hindep : IsCondIndepGivenFiltration P ℱ I J)
    (k_bar ℓ : ℕ) :
    ((1 - δ_g) * (1 - δ_H)) ^ ℓ ≤
      P.real {ω | ∀ j < ℓ, I (k_bar + j) ω ∧ J (k_bar + j) ω} := by
  obtain ⟨_, hδg1, hI_cond⟩ := isProbAccurateGradient_def.mp hI_acc
  obtain ⟨_, hδH1, hJ_cond⟩ := isProbAccurateHessian_def.mp hJ_acc
  have h1g_nonneg : 0 ≤ 1 - δ_g := sub_nonneg.mpr hδg1.le
  have h1H_nonneg : 0 ≤ 1 - δ_H := sub_nonneg.mpr hδH1.le
  have hp_nonneg : 0 ≤ (1 - δ_g) * (1 - δ_H) := mul_nonneg h1g_nonneg h1H_nonneg
  induction ℓ with
  | zero => simp [probReal_univ]
  | succ m ih =>
    let A : Set Ω := {ω | ∀ j < m, I (k_bar + j) ω ∧ J (k_bar + j) ω}
    let B : Set Ω := {ω | I (k_bar + m) ω ∧ J (k_bar + m) ω}
    have hsplit : {ω | ∀ j < m + 1, I (k_bar + j) ω ∧ J (k_bar + j) ω} = A ∩ B := by
      ext ω
      simp only [A, B, mem_ofPred_eq, mem_inter_iff, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), h m (Or.inr rfl)⟩,
        fun ⟨hA, hB⟩ j hj ↦ hj.elim (hA j) (fun heq ↦ heq ▸ hB)⟩
    have hA_ℱ : MeasurableSet[ℱ (k_bar + m)] A := by
      rw [show A = ⋂ j ∈ Finset.range m, {ω | I (k_bar + j) ω ∧ J (k_bar + j) ω} by ext ω; simp [A]]
      refine Finset.measurableSet_biInter (Finset.range m) fun j hj ↦ ?_
      have hle_idx : k_bar + j + 1 ≤ k_bar + m := by have := Finset.mem_range.mp hj; omega
      exact (ℱ.mono hle_idx _ (hI_meas (k_bar + j))).inter (ℱ.mono hle_idx _ (hJ_meas (k_bar + j)))
    have hA_mΩ : MeasurableSet[mΩ] A := ℱ.le (k_bar + m) _ hA_ℱ
    have hB_mΩ : MeasurableSet[mΩ] B :=
      (ℱ.le (k_bar + m + 1) _ (hI_meas (k_bar + m))).inter
        (ℱ.le (k_bar + m + 1) _ (hJ_meas (k_bar + m)))
    have hind_AB : Set.indicator (A ∩ B) (fun _ ↦ (1 : ℝ)) =
        Set.indicator A (Set.indicator B (fun _ ↦ (1 : ℝ))) := by
      ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]
    have hint_AB : P.real (A ∩ B) =
        ∫ ω in A, P[Set.indicator B (fun _ ↦ (1 : ℝ)) | ℱ (k_bar + m)] ω ∂P := by
      rw [← mul_one (P.real (A ∩ B)), ← smul_eq_mul,
        ← MeasureTheory.integral_indicator_const (1 : ℝ) (hA_mΩ.inter hB_mΩ),
        hind_AB, MeasureTheory.integral_indicator hA_mΩ,
        MeasureTheory.setIntegral_condExp (ℱ.le (k_bar + m))
          ((integrable_const (1 : ℝ)).indicator hB_mΩ) hA_ℱ]
    have hae_step : ∀ᵐ ω ∂P,
        (1 - δ_g) * (1 - δ_H) ≤ P[Set.indicator B (fun _ ↦ (1 : ℝ)) | ℱ (k_bar + m)] ω := by
      filter_upwards [hindep (k_bar + m), hI_cond (k_bar + m), hJ_cond (k_bar + m)] with
        ω hprod hIω hJω
      change (1 - δ_g) * (1 - δ_H) ≤
        P[Set.indicator {ω' | I (k_bar + m) ω' ∧ J (k_bar + m) ω'} (fun _ ↦ (1 : ℝ)) |
          ℱ (k_bar + m)] ω
      rw [hprod]
      exact mul_le_mul hIω hJω h1H_nonneg (h1g_nonneg.trans hIω)
    have hint_lb : P.real A * ((1 - δ_g) * (1 - δ_H)) ≤
        ∫ ω in A, P[Set.indicator B (fun _ ↦ (1 : ℝ)) | ℱ (k_bar + m)] ω ∂P := by
      have h := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top P A))
        integrable_condExp.integrableOn (ae_restrict_of_ae hae_step)
      rwa [MeasureTheory.setIntegral_const, smul_eq_mul] at h
    rw [hsplit, hint_AB, pow_succ', mul_comm ((1 - δ_g) * (1 - δ_H)) _]
    exact (mul_le_mul_of_nonneg_right ih hp_nonneg).trans hint_lb

/-- **Lemma 4.6** (`main.tex:844-895`, `ℓ`-step local linear contraction): when `{η_k}` is
non-increasing, iterations `k_bar, ..., k_bar + ℓ - 1` accept full CG steps with `t_k = 1`, and
the initial contraction factor at `k_bar` is strictly less than `C_tilde < 1`, induction on
`j < ℓ` proves that on the joint `ℓ`-step accuracy event (which occurs with probability at least
`((1 - δ_g) * (1 - δ_H)) ^ ℓ`), every step satisfies
`‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖` and strict error decrease
whenever `X (k_bar + j) ω ≠ xstar`. -/
theorem lemma4_6_multi_step_local_contraction
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam1 lamN L_H : ℝ}
    (hf : SmoothStronglyConvexObjective f grad hess lam1 lamN)
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn f Set.univ xstar)
    (hHlip : HasLipschitzHessian hess L_H)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {X G r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {H : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {eta : ℕ → Ω → ℝ} {m_cg : ℕ → Ω → ℕ} {C eta_bar δ_g δ_H C_tilde : ℝ} {k_bar ℓ : ℕ}
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ H k ω) lam1 lamN)
    (hC_pos : 0 < C) (hη_pos : ∀ ω k, 0 < eta k ω) (hη_lt : ∀ ω k, eta k ω < eta_bar)
    (hη_bar : eta_bar < 1) (hη_noninc : ∀ ω j, eta (k_bar + j + 1) ω ≤ eta (k_bar + j) ω)
    (hCtilde_pos : 0 < C_tilde) (hCtilde_lt : C_tilde < 1)
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)})
    (hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)]
      {ω | ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω})
    (hI_acc : IsProbAccurateGradient P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)) δ_g)
    (hJ_acc : IsProbAccurateHessian P ℱ
      (fun k ω ↦ ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω) δ_H)
    (hindep : IsCondIndepGivenFiltration P ℱ
      (fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω))
      (fun k ω ↦ ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ C * eta k ω))
    (hcg : ∀ ω k, k_bar ≤ k → k < k_bar + ℓ →
      IsInexactNewtonStep (H k ω) (G k ω)
        ((H k ω).cgIterate (-G k ω) 0 (m_cg k ω)) (r k ω) (eta k ω))
    (hstep : ∀ ω k, k_bar ≤ k → k < k_bar + ℓ →
      X (k + 1) ω = X k ω + (1 : ℝ) • (H k ω).cgIterate (-G k ω) 0 (m_cg k ω))
    (hsmall : ∀ ω, (1 / lam1) * ((L_H / 2) * ‖X k_bar ω - xstar‖ + C * eta k_bar ω +
      (2 * lamN * eta k_bar ω) / (1 - eta_bar)) < C_tilde) :
    ((1 - δ_g) * (1 - δ_H)) ^ ℓ ≤
      P.real {ω | ∀ j < ℓ,
        IsTrueGradientStep grad (X (k_bar + j) ω) (G (k_bar + j) ω) 1 (eta (k_bar + j) ω) ∧
        ‖(H (k_bar + j) ω - hess (X (k_bar + j) ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
          C * eta (k_bar + j) ω} ∧
    (∀ ω,
      (∀ j < ℓ,
        IsTrueGradientStep grad (X (k_bar + j) ω) (G (k_bar + j) ω) 1 (eta (k_bar + j) ω) ∧
        ‖(H (k_bar + j) ω - hess (X (k_bar + j) ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
          C * eta (k_bar + j) ω) →
      ∀ j < ℓ,
        ‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖ ∧
        (X (k_bar + j) ω ≠ xstar →
          ‖X (k_bar + j + 1) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖)) ∧
    ((1 - δ_g) * (1 - δ_H)) ^ ℓ ≤
      P.real {ω | ∀ j < ℓ,
        ‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖ ∧
        (X (k_bar + j) ω ≠ xstar →
          ‖X (k_bar + j + 1) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖)} := by
  have hprob : ((1 - δ_g) * (1 - δ_H)) ^ ℓ ≤
      P.real {ω | ∀ j < ℓ,
        IsTrueGradientStep grad (X (k_bar + j) ω) (G (k_bar + j) ω) 1 (eta (k_bar + j) ω) ∧
        ‖(H (k_bar + j) ω - hess (X (k_bar + j) ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
          C * eta (k_bar + j) ω} :=
    multi_step_good_event_prob_ge hI_meas hJ_meas hI_acc hJ_acc hindep k_bar ℓ
  have hlam1 : 0 < lam1 := hf.lam1_pos
  have hlamN : 0 < lamN := lt_of_lt_of_le hlam1 hf.lam1_le_lamn
  have h1mηbar : 0 < 1 - eta_bar := sub_pos.mpr hη_bar
  have hpath : ∀ ω,
      (∀ j < ℓ,
        IsTrueGradientStep grad (X (k_bar + j) ω) (G (k_bar + j) ω) 1 (eta (k_bar + j) ω) ∧
        ‖(H (k_bar + j) ω - hess (X (k_bar + j) ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
          C * eta (k_bar + j) ω) →
      ∀ j < ℓ,
        ‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖ ∧
        (X (k_bar + j) ω ≠ xstar →
          ‖X (k_bar + j + 1) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖) := by
    intro ω hgood
    have hind : ∀ j < ℓ,
        ((1 / lam1) * ((L_H / 2) * ‖X (k_bar + j) ω - xstar‖ + C * eta (k_bar + j) ω +
          (2 * lamN * eta (k_bar + j) ω) / (1 - eta_bar)) < C_tilde) ∧
        ‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖ ∧
        (X (k_bar + j) ω ≠ xstar →
          ‖X (k_bar + j + 1) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖) := by
      have hstep_of_small : ∀ j (hj : j < ℓ),
          ((1 / lam1) * ((L_H / 2) * ‖X (k_bar + j) ω - xstar‖ + C * eta (k_bar + j) ω +
            (2 * lamN * eta (k_bar + j) ω) / (1 - eta_bar)) < C_tilde) →
          ‖X (k_bar + j + 1) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + j) ω - xstar‖ ∧
          (X (k_bar + j) ω ≠ xstar →
            ‖X (k_bar + j + 1) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖) := by
        intro j hj hsmall_j
        have hHj := (hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 (k_bar + j)
        have hdet := lemma4_6_local_linear_contraction_step hf hxstar hHlip
          hHj (hη_pos ω (k_bar + j)) (hη_lt ω (k_bar + j)) hη_bar
          (hcg ω (k_bar + j) (by omega) (by omega))
          (hgood j hj).1 (hgood j hj).2 hsmall_j
        dsimp only at hdet
        rw [hstep ω (k_bar + j) (by omega) (by omega)]
        refine ⟨hdet.1.trans (mul_le_mul_of_nonneg_right hsmall_j.le (norm_nonneg _)), fun hne ↦ ?_⟩
        have hdist_pos : 0 < ‖X (k_bar + j) ω - xstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hstrictj : C_tilde * ‖X (k_bar + j) ω - xstar‖ < ‖X (k_bar + j) ω - xstar‖ := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hCtilde_lt hdist_pos
        exact (hdet.2 hne).trans hstrictj
      intro j hj
      induction j with
      | zero =>
        have hsmall0 : (1 / lam1) * ((L_H / 2) * ‖X (k_bar + 0) ω - xstar‖ +
            C * eta (k_bar + 0) ω + (2 * lamN * eta (k_bar + 0) ω) / (1 - eta_bar)) < C_tilde := by
          simpa using hsmall ω
        exact ⟨hsmall0, hstep_of_small 0 hj hsmall0⟩
      | succ m ih =>
        obtain ⟨hsmall_m, hle_m, _⟩ := ih (by omega)
        have hnorm_le : ‖X (k_bar + (m + 1)) ω - xstar‖ ≤ ‖X (k_bar + m) ω - xstar‖ := by
          have h1 : ‖X (k_bar + (m + 1)) ω - xstar‖ ≤ C_tilde * ‖X (k_bar + m) ω - xstar‖ := by
            simpa only [← Nat.add_assoc] using hle_m
          have h2 : C_tilde * ‖X (k_bar + m) ω - xstar‖ ≤ 1 * ‖X (k_bar + m) ω - xstar‖ :=
            mul_le_mul_of_nonneg_right hCtilde_lt.le (norm_nonneg _)
          linarith [mul_nonneg hCtilde_pos.le (norm_nonneg (X (k_bar + m) ω - xstar))]
        have hη_le : eta (k_bar + (m + 1)) ω ≤ eta (k_bar + m) ω := by
          simpa only [← Nat.add_assoc] using hη_noninc ω m
        have hsmall_succ : (1 / lam1) * ((L_H / 2) * ‖X (k_bar + (m + 1)) ω - xstar‖ +
            C * eta (k_bar + (m + 1)) ω +
            (2 * lamN * eta (k_bar + (m + 1)) ω) / (1 - eta_bar)) < C_tilde := by
          have ht1 : (L_H / 2) * ‖X (k_bar + (m + 1)) ω - xstar‖ ≤
              (L_H / 2) * ‖X (k_bar + m) ω - xstar‖ :=
            mul_le_mul_of_nonneg_left hnorm_le (by linarith [hHlip.1])
          have ht2 : C * eta (k_bar + (m + 1)) ω ≤ C * eta (k_bar + m) ω :=
            mul_le_mul_of_nonneg_left hη_le hC_pos.le
          have ht3 : (2 * lamN * eta (k_bar + (m + 1)) ω) / (1 - eta_bar) ≤
              (2 * lamN * eta (k_bar + m) ω) / (1 - eta_bar) :=
            div_le_div_of_nonneg_right (by nlinarith) h1mηbar.le
          have hsum_le : (L_H / 2) * ‖X (k_bar + (m + 1)) ω - xstar‖ +
              C * eta (k_bar + (m + 1)) ω +
              (2 * lamN * eta (k_bar + (m + 1)) ω) / (1 - eta_bar) ≤
              (L_H / 2) * ‖X (k_bar + m) ω - xstar‖ +
              C * eta (k_bar + m) ω +
              (2 * lamN * eta (k_bar + m) ω) / (1 - eta_bar) := by
            linarith
          exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_lt hsmall_m
        exact ⟨hsmall_succ, hstep_of_small (m + 1) hj hsmall_succ⟩
    exact fun j hj ↦ (hind j hj).2
  refine ⟨hprob, hpath, hprob.trans (MeasureTheory.measureReal_mono fun ω hgood ↦ hpath ω hgood)⟩

end Lemma4_6

section CounterexampleAndWitness

/-- Counterexample demonstrating why conditional independence is required in **Lemma 4.6**: on
the fair coin `Ω = Bool` (`P = (1 / 2) • dirac true +
(1 / 2) • dirac false`), the complementary events `I = {true}` and `J = {false}` each have
probability `1 / 2 ≥ 1 - 1 / 2`, yet `P.real (I ∩ J) = 0 < (1 - 1 / 2) * (1 - 1 / 2) = 1 / 4`. -/
theorem erratum_dependent_estimators_prob_bound :
    let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let I : Set Bool := {true}
    let J : Set Bool := {false}
    IsProbabilityMeasure P ∧
      (1 - (1 / 2 : ℝ)) ≤ P.real I ∧
      (1 - (1 / 2 : ℝ)) ≤ P.real J ∧
      P.real (I ∩ J) = 0 ∧
      P.real (I ∩ J) < (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) := by
  intro P I J
  have huniv : P Set.univ = 1 := by simp [P, ENNReal.inv_two_add_inv_two]
  have hPI : P.real I = 1 / 2 := by simp [P, I, Measure.real]
  have hPJ : P.real J = 1 / 2 := by simp [P, J, Measure.real]
  have hIJ : I ∩ J = ∅ := by ext b; cases b <;> simp [I, J]
  have hPIJ : P.real (I ∩ J) = 0 := by rw [hIJ]; simp
  refine ⟨⟨huniv⟩, ?_, ?_, hPIJ, ?_⟩ <;> linarith

/-- Non-vacuity witness on a nontrivial finite probability space (`Ω = Fin 4` with uniform
measure, nontrivial filtration `ℱ 0 = ⊥` and `ℱ (k + 1) = ⊤`, independent half-space events
at step `0` given by `I 0 = {0, 1}` and `J 0 = {0, 2}`, and `δ_g = δ_H = 1 / 2`) jointly
satisfying `IsProbAccurateGradient`, `IsProbAccurateHessian`, and `IsCondIndepGivenFiltration`. -/
theorem localConvergence_filtration_witness :
    let P : Measure (Fin 4) :=
      (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 4 : ℝ≥0∞) • Measure.dirac 2 + (1 / 4 : ℝ≥0∞) • Measure.dirac 3
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) :=
      ⟨fun k ↦ if k = 0 then ⊥ else ⊤,
        fun i j hij ↦ by
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exact bot_le
          · omega
          · exact le_rfl,
        fun k ↦ by
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact fun s _ ↦ MeasurableSet.of_discrete⟩
    let I : ℕ → Fin 4 → Prop := fun k ω ↦ if k = 0 then ω = 0 ∨ ω = 1 else True
    let J : ℕ → Fin 4 → Prop := fun k ω ↦ if k = 0 then ω = 0 ∨ ω = 2 else True
    IsProbabilityMeasure P ∧
      ℱ 0 ≠ ℱ 1 ∧
      IsProbAccurateGradient P ℱ I (1 / 2) ∧
      IsProbAccurateHessian P ℱ J (1 / 2) ∧
      IsCondIndepGivenFiltration P ℱ I J ∧
      P.real {ω | I 0 ω ∧ J 0 ω} = 1 / 4 := by
  intro P ℱ I J
  have huniv : P Set.univ = 1 := by
    refine (ENNReal.toReal_eq_toReal_iff' (by simp [P]) ENNReal.one_ne_top).mp ?_
    simp [P, ENNReal.toReal_add, ENNReal.toReal_inv]; norm_num
  have hprob : IsProbabilityMeasure P := ⟨huniv⟩
  have hPreal : ∀ S : Set (Fin 4), P.real S =
      ((S.indicator (1 : Fin 4 → ℝ≥0∞) 0).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 1).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 2).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 3).toReal) * (1 / 4) := by
    intro S
    have hfin : ∀ x : Fin 4, ((1 / 4 : ℝ≥0∞) • Measure.dirac x) S ≠ ∞ :=
      fun x ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    simp only [P, Measure.real, FunLike.coe_add, Pi.add_apply]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨hfin 0, hfin 1⟩, hfin 2⟩) (hfin 3),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin 0, hfin 1⟩) (hfin 2),
      ENNReal.toReal_add (hfin 0) (hfin 1)]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply,
      ENNReal.toReal_mul]
    norm_num [ENNReal.toReal_inv]
    ring
  have hI0 : {ω : Fin 4 | I 0 ω} = {0, 1} := by
    ext ω; fin_cases ω <;> simp [I]
  have hJ0 : {ω : Fin 4 | J 0 ω} = {0, 2} := by
    ext ω; fin_cases ω <;> simp [J]
  have hIJ0 : {ω : Fin 4 | I 0 ω ∧ J 0 ω} = {0} := by
    ext ω; fin_cases ω <;> simp [I, J]
  have hPI0 : P.real {ω | I 0 ω} = 1 / 2 := by rw [hI0, hPreal]; simp; norm_num
  have hPJ0 : P.real {ω | J 0 ω} = 1 / 2 := by rw [hJ0, hPreal]; simp; norm_num
  have hPIJ0 : P.real {ω | I 0 ω ∧ J 0 ω} = 1 / 4 := by rw [hIJ0, hPreal]; simp
  have hnontriv : ℱ 0 ≠ ℱ 1 := by
    intro h
    have hmeas : MeasurableSet[⊥] ({0} : Set (Fin 4)) := by
      change MeasurableSet[ℱ 0] ({0} : Set (Fin 4))
      rw [h]
      exact MeasurableSet.of_discrete
    rw [MeasurableSpace.measurableSet_bot_iff] at hmeas
    rcases hmeas with h0 | h1
    · exact Set.singleton_ne_empty (0 : Fin 4) h0
    · have hmem : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h1.symm ▸ Set.mem_univ 1
      simp at hmem
  have hcond_bot : ∀ S : Set (Fin 4),
      P[Set.indicator S (fun _ ↦ (1 : ℝ)) | ℱ 0] = fun _ ↦ P.real S := by
    intro S
    change P[Set.indicator S (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ P.real S
    rw [MeasureTheory.condExp_bot]
    ext _
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (.of_discrete), smul_eq_mul, mul_one]
  have hcond_top_univ : ∀ k : ℕ,
      P[Set.indicator (Set.univ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) | ℱ (k + 1)] =
        fun _ ↦ (1 : ℝ) := by
    intro k
    have hset : Set.indicator (Set.univ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext _; simp
    rw [hset]
    exact MeasureTheory.condExp_of_stronglyMeasurable (ℱ.le (k + 1))
      stronglyMeasurable_const (integrable_const (1 : ℝ))
  refine ⟨hprob, hnontriv,
    isProbAccurateGradient_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩,
    isProbAccurateHessian_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩,
    isCondIndepGivenFiltration_def.mpr fun k ↦ ?_, hPIJ0⟩
  · cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 1 - (1 / 2 : ℝ) ≤ P[Set.indicator {ω' | I 0 ω'} (fun _ ↦ (1 : ℝ)) | ℱ 0] ω
      rw [hcond_bot, hPI0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have huniv_m : {ω' : Fin 4 | I (m + 1) ω'} = Set.univ := by ext _; simp [I]
      rw [huniv_m, hcond_top_univ m]; norm_num
  · cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 1 - (1 / 2 : ℝ) ≤ P[Set.indicator {ω' | J 0 ω'} (fun _ ↦ (1 : ℝ)) | ℱ 0] ω
      rw [hcond_bot, hPJ0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have huniv_m : {ω' : Fin 4 | J (m + 1) ω'} = Set.univ := by ext _; simp [J]
      rw [huniv_m, hcond_top_univ m]; norm_num
  · cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [hcond_bot {ω' | I 0 ω' ∧ J 0 ω'}, hcond_bot {ω' | I 0 ω'}, hcond_bot {ω' | J 0 ω'},
        hPIJ0, hPI0, hPJ0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hI_u : {ω' : Fin 4 | I (m + 1) ω'} = Set.univ := by ext _; simp [I]
      have hJ_u : {ω' : Fin 4 | J (m + 1) ω'} = Set.univ := by ext _; simp [J]
      have hIJ_u : {ω' : Fin 4 | I (m + 1) ω' ∧ J (m + 1) ω'} = Set.univ := by
        ext _; simp [I, J]
      rw [hIJ_u, hI_u, hJ_u, hcond_top_univ m]; norm_num

private noncomputable def witnessF : EuclideanSpace ℝ (Fin 2) → ℝ :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  fun x ↦ (1 / 2) * (p0 x ^ 2 + 2 * p1 x ^ 2) - (1 / 100) * Real.cos (p0 x)

private noncomputable def witnessGrad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  fun x ↦ WithLp.toLp 2 ![p0 x + (1 / 100) * Real.sin (p0 x), 2 * p1 x]

private noncomputable def witnessHess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  fun x ↦ Matrix.diagonal ![1 + (1 / 100) * Real.cos (p0 x), 2]

private lemma witness_smoothStronglyConvex :
    SmoothStronglyConvexObjective witnessF witnessGrad witnessHess (1 / 2) 3 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcd : ContDiff ℝ 2 witnessF :=
    (contDiff_const.mul ((p0.contDiff.pow 2).add (contDiff_const.mul (p1.contDiff.pow 2)))).sub
      (contDiff_const.mul ((Real.contDiff_cos (n := 2)).comp p0.contDiff))
  have hgrad : ∀ x, HasGradientAt witnessF (witnessGrad x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun y ↦ p0 y ^ 2) ((2 * p0 x) • p0) x := by
      simpa [pow_one, mul_comm] using (p0.hasFDerivAt (x := x)).pow 2
    have h1 : HasFDerivAt (fun y ↦ 2 * p1 y ^ 2) ((4 * p1 x) • p1) x := by
      have hp1 : HasFDerivAt (fun y ↦ p1 y ^ 2) ((2 * p1 x) • p1) x := by
        simpa [pow_one, mul_comm] using (p1.hasFDerivAt (x := x)).pow 2
      convert hp1.const_mul (2 : ℝ) using 1
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    have hcos : HasFDerivAt (fun y ↦ Real.cos (p0 y)) ((-Real.sin (p0 x)) • p0) x := by
      convert (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)) using 1
      ext v
      simp
    have hsum : HasFDerivAt witnessF
        ((1 / 2 : ℝ) • ((2 * p0 x) • p0 + (4 * p1 x) • p1) - (1 / 100 : ℝ) •
          ((-Real.sin (p0 x)) • p0)) x :=
      ((h0.add h1).const_mul (1 / 2 : ℝ)).sub (hcos.const_mul (1 / 100 : ℝ))
    convert hsum using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, add_apply, smul_eq_mul]
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [witnessGrad, p0, p1, PiLp.proj_apply, star_trivial, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hhess : ∀ x, HasFDerivAt witnessGrad
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessHess x)) x := by
    intro x
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hsin : HasFDerivAt (fun y ↦ Real.sin (p0 y)) ((Real.cos (p0 x)) • p0) x := by
      convert (Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)) using 1
      ext v
      simp
    have hc0 : HasFDerivAt (fun y ↦ p0 y + (1 / 100) * Real.sin (p0 y))
        (p0 + (1 / 100 : ℝ) • ((Real.cos (p0 x)) • p0)) x :=
      (p0.hasFDerivAt (x := x)).add (hsin.const_mul (1 / 100 : ℝ))
    have hc1 : HasFDerivAt (fun y ↦ 2 * p1 y) ((2 : ℝ) • p1) x :=
      (p1.hasFDerivAt (x := x)).const_mul (2 : ℝ)
    convert (hc0.smul_const e0).add (hc1.smul_const e1) using 1
    · ext y i
      fin_cases i
      · simp [witnessGrad, p0, e0, e1]
      · simp [witnessGrad, p1, e0, e1]
    · ext v i
      fin_cases i
      · simp [witnessHess, p0, e0, e1, Matrix.mulVec, dotProduct]
        ring
      · simp [witnessHess, p1, e0, e1, Matrix.mulVec, dotProduct]
  have hloew : ∀ x, HasLoewnerBounds (witnessHess x) (1 / 2) 3 := by
    intro x
    rw [hasLoewnerBounds_def]
    have hcos_lo : -1 ≤ Real.cos (p0 x) := Real.neg_one_le_cos (p0 x)
    have hcos_hi : Real.cos (p0 x) ≤ 1 := Real.cos_le_one (p0 x)
    refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
    · have hsub : witnessHess x - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![1 / 2 + (1 / 100) * Real.cos (p0 x), 3 / 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [witnessHess, p0]
        · ring
        · norm_num
      rw [hsub]
      exact Matrix.PosSemidef.diagonal
        (Fin.forall_fin_two.mpr ⟨by dsimp; linarith, by norm_num⟩)
    · have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessHess x =
          Matrix.diagonal ![2 - (1 / 100) * Real.cos (p0 x), 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [witnessHess, p0]
        · ring
        · norm_num
      rw [hsub]
      exact Matrix.PosSemidef.diagonal
        (Fin.forall_fin_two.mpr ⟨by dsimp; linarith, by norm_num⟩)
  exact ⟨hcd, hgrad, hhess, hloew, by norm_num, by norm_num⟩

private lemma witness_isMinOn : IsMinOn witnessF Set.univ 0 := by
  intro x _
  change witnessF 0 ≤ witnessF x
  simp only [witnessF, PiLp.proj_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, Real.cos_zero, mul_one, zero_sub]
  have hcos : Real.cos (x.ofLp 0) ≤ 1 := Real.cos_le_one _
  have h0 : 0 ≤ x.ofLp 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ x.ofLp 1 ^ 2 := sq_nonneg _
  linarith

private lemma witness_hess_ne : witnessHess 0 ≠ witnessHess (WithLp.toLp 2 ![1, 0]) := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [witnessHess, PiLp.proj_apply, PiLp.zero_apply, Real.cos_zero, mul_one,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hcos_eq : Real.cos 1 = 1 := by linarith
  have hlt := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])).mp hcos_eq
  exact one_ne_zero hlt

private lemma witness_hasLipschitzHessian : HasLipschitzHessian witnessHess 1 := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  have hclm : (witnessHess x - witnessHess y).toEuclideanLin.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessHess x - witnessHess y) := by
    ext v; simp [Matrix.toEuclideanCLM_apply]
  rw [hclm, Matrix.l2_opNorm_toEuclideanCLM]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hdiff : witnessHess x - witnessHess y =
      Matrix.diagonal ![(1 / 100) * (Real.cos (p0 x) - Real.cos (p0 y)), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessHess, p0]; ring
  rw [hdiff, Matrix.l2_opNorm_diagonal, one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · change |(1 / 100 : ℝ) * (Real.cos (p0 x) - Real.cos (p0 y))| ≤ ‖x - y‖
    rw [abs_mul]
    have hcos : |Real.cos (p0 x) - Real.cos (p0 y)| ≤ |p0 x - p0 y| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul (p0 x) (p0 y)
    have hp0 : |p0 x - p0 y| ≤ ‖x - y‖ := by
      simpa [p0, PiLp.proj_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have h100 : |(1 / 100 : ℝ)| = 1 / 100 := by norm_num
    rw [h100]
    calc (1 / 100 : ℝ) * |Real.cos (p0 x) - Real.cos (p0 y)|
        ≤ (1 / 100) * |p0 x - p0 y| := by gcongr
      _ ≤ (1 / 100) * ‖x - y‖ := by gcongr
      _ ≤ ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  · simp

private noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 100, 0]

private noncomputable def witnessX : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0, _ => witnessX0
  | k + 1, ω =>
    let x := witnessX k ω
    let g := if k = 0 then (if ω = 0 ∨ ω = 1 then witnessGrad x else 0) else witnessGrad x
    let H := if k = 0 then (if ω = 0 ∨ ω = 2 then witnessHess x else 1) else witnessHess x
    x + (1 : ℝ) • H.cgIterate (-g) 0 2

private noncomputable def witnessG (k : ℕ) (ω : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then (if ω = 0 ∨ ω = 1 then witnessGrad (witnessX 0 ω) else 0)
  else witnessGrad (witnessX k ω)

private noncomputable def witnessH (k : ℕ) (ω : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then (if ω = 0 ∨ ω = 2 then witnessHess (witnessX 0 ω) else 1)
  else witnessHess (witnessX k ω)

private lemma witnessG_zero (ω : Fin 4) :
    witnessG 0 ω = if ω = 0 ∨ ω = 1 then witnessGrad witnessX0 else 0 := rfl

private lemma witnessH_zero (ω : Fin 4) :
    witnessH 0 ω = if ω = 0 ∨ ω = 2 then witnessHess witnessX0 else 1 := rfl

private lemma witness_grad_x0_ne_zero : witnessGrad witnessX0 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp only [witnessGrad, witnessX0, PiLp.proj_apply, Matrix.cons_val_zero,
    PiLp.zero_apply] at h0
  have hsin : |Real.sin (1 / 100)| ≤ |1 / 100| := Real.abs_sin_le_abs
  have hsin' : -(1 / 100 : ℝ) ≤ Real.sin (1 / 100) := (abs_le.mp (by simpa using hsin)).1
  linarith

private lemma witness_identity_sub_hess_norm_gt :
    (1 / 100 : ℝ) < ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      witnessHess witnessX0).toEuclideanLin.toContinuousLinearMap‖ := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hop : ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      witnessHess witnessX0).toEuclideanLin.toContinuousLinearMap e1‖ = 1 := by
    have hvec : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        witnessHess witnessX0).toEuclideanLin.toContinuousLinearMap e1 = -e1 := by
      apply WithLp.ofLp_injective 2
      ext i
      have hclm : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          witnessHess witnessX0).toEuclideanLin.toContinuousLinearMap =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - witnessHess witnessX0) := by
        ext v; simp [Matrix.toEuclideanCLM_apply]
      rw [hclm, Matrix.ofLp_toEuclideanCLM]
      fin_cases i
      · simp [witnessHess, witnessX0, e1, Matrix.mulVec, dotProduct]
      · simp [witnessHess, witnessX0, e1, Matrix.mulVec, dotProduct]
        norm_num
    rw [hvec, norm_neg, he1]
  have hle := ContinuousLinearMap.le_opNorm
    ((1 - witnessHess witnessX0).toEuclideanLin.toContinuousLinearMap) e1
  rw [hop, he1, mul_one] at hle
  linarith

private lemma witnessP_isProb : IsProbabilityMeasure
    ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : Fin 4) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2 + (1 / 4 : ℝ≥0∞) • Measure.dirac 3) := by
  refine ⟨(ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.one_ne_top).mp ?_⟩
  simp [ENNReal.toReal_add, ENNReal.toReal_inv]; norm_num

private lemma witnessP_real_eq (S : Set (Fin 4)) :
    ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : Fin 4) + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2 + (1 / 4 : ℝ≥0∞) • Measure.dirac 3).real S =
      ((S.indicator (1 : Fin 4 → ℝ≥0∞) 0).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 1).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 2).toReal +
        (S.indicator (1 : Fin 4 → ℝ≥0∞) 3).toReal) * (1 / 4) := by
  let P : Measure (Fin 4) :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2 + (1 / 4 : ℝ≥0∞) • Measure.dirac 3
  have hfin : ∀ x : Fin 4, ((1 / 4 : ℝ≥0∞) • Measure.dirac x) S ≠ ∞ :=
    fun x ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  change P.real S = _
  simp only [P, Measure.real, FunLike.coe_add, Pi.add_apply]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨hfin 0, hfin 1⟩, hfin 2⟩) (hfin 3),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin 0, hfin 1⟩) (hfin 2),
    ENNReal.toReal_add (hfin 0) (hfin 1)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply,
    ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_inv]
  ring

private lemma witnessF_eq :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) *
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x ^ 2 +
          2 * (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x ^ 2) -
      (1 / 100 : ℝ) *
        Real.cos ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x)) =
      witnessF := rfl

private lemma witnessGrad_eq :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2
        ![(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x +
          (1 / 100 : ℝ) *
            Real.sin ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x),
          (2 : ℝ) *
            (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x]) =
      witnessGrad := rfl

private lemma witnessHess_eq :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.diagonal
        ![(1 : ℝ) + (1 / 100 : ℝ) *
          Real.cos ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x),
          (2 : ℝ)]) =
      witnessHess := rfl

private lemma witness_hH_loew1 : HasLoewnerBounds (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 3 := by
  rw [hasLoewnerBounds_def]
  refine ⟨Matrix.isSymm_one, ?_, ?_⟩
  · have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![1 / 2, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  · have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

private lemma witness_hH_unif
    (hf : SmoothStronglyConvexObjective witnessF witnessGrad witnessHess (1 / 2) 3)
    (ω : Fin 4) : HasUniformlyBoundedSPDModel (fun k ↦ witnessH k ω) (1 / 2) 3 := by
  rw [hasUniformlyBoundedSPDModel_def]
  refine ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [witnessH_zero]
    split_ifs
    · exact hf.hess_loewner _
    · exact witness_hH_loew1
  | succ m =>
    exact hf.hess_loewner _

private lemma witness_hI0_set :
    {ω : Fin 4 | IsTrueGradientStep witnessGrad (witnessX 0 ω) (witnessG 0 ω) 1 (1 / 100)} =
      {0, 1} := by
  ext ω
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [witnessG_zero]
  fin_cases ω
  · simp [isTrueGradientStep_def, witnessX]
  · simp [isTrueGradientStep_def, witnessX]
  · split_ifs with h
    · exfalso; revert h; decide
    · rw [isTrueGradientStep_def, one_mul, zero_sub, norm_neg, norm_zero, mul_zero]
      exact iff_of_false (not_le_of_gt (norm_pos_iff.mpr witness_grad_x0_ne_zero)) (by decide)
  · split_ifs with h
    · exfalso; revert h; decide
    · rw [isTrueGradientStep_def, one_mul, zero_sub, norm_neg, norm_zero, mul_zero]
      exact iff_of_false (not_le_of_gt (norm_pos_iff.mpr witness_grad_x0_ne_zero)) (by decide)

private lemma witness_hJ0_set :
    {ω : Fin 4 |
      ‖(witnessH 0 ω - witnessHess (witnessX 0 ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
        1 * (1 / 100)} = {0, 2} := by
  ext ω
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [witnessH_zero]
  fin_cases ω
  · simp [witnessX]
  · split_ifs with h
    · exfalso; revert h; decide
    · rw [one_mul]
      exact iff_of_false (not_le_of_gt witness_identity_sub_hess_norm_gt) (by decide)
  · simp [witnessX]
  · split_ifs with h
    · exfalso; revert h; decide
    · rw [one_mul]
      exact iff_of_false (not_le_of_gt witness_identity_sub_hess_norm_gt) (by decide)

private lemma witness_hcg
    (hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ witnessH k ω) (1 / 2) 3)
    (ω : Fin 4) (k : ℕ) :
    IsInexactNewtonStep (witnessH k ω) (witnessG k ω)
      ((witnessH k ω).cgIterate (-witnessG k ω) 0 2) (0 : EuclideanSpace ℝ (Fin 2)) (1 / 100) := by
  have hpd : (witnessH k ω).PosDef :=
    ((hasUniformlyBoundedSPDModel_def.mp (hH_unif ω)).2.2 k).posDef (by norm_num)
  rw [isInexactNewtonStep_def]
  refine ⟨?_, ?_⟩
  · rw [Matrix.cgIterate_eq_of_card_le hpd (-witnessG k ω) 0 (by simp),
      Matrix.toEuclideanCLM_apply]
    have hdet : IsUnit (witnessH k ω).det :=
      (witnessH k ω).isUnit_iff_isUnit_det.mp hpd.isUnit
    simp [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv (witnessH k ω) hdet]
  · simp only [norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)

/-- Non-degenerate joint-hypothesis witness for **Lemma 4.6**: constructs a
non-quadratic $C^2$ strongly convex objective `f` on `EuclideanSpace ℝ (Fin 2)` with
Lipschitz-continuous non-constant Hessian (`hess 0 ≠ hess (1, 0)`), uniform probability measure on
`Fin 4`, nontrivial filtration `ℱ 0 = ⊥` and `ℱ (k + 1) = ⊤`, and a 2-step full-CG process
starting at `x0 = (1 / 100, 0) ≠ 0`, jointly satisfying every hypothesis and instantiating both
`lemma4_6_single_step_prob_lower_bound` and `lemma4_6_multi_step_local_contraction`. -/
theorem lemma4_6_multi_step_local_contraction_witness :
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 / 2) * (p0 x ^ 2 + 2 * p1 x ^ 2) - (1 / 100) * Real.cos (p0 x)
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 ![p0 x + (1 / 100) * Real.sin (p0 x), 2 * p1 x]
    let hess : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.diagonal ![1 + (1 / 100) * Real.cos (p0 x), 2]
    let P : Measure (Fin 4) :=
      (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
        (1 / 4 : ℝ≥0∞) • Measure.dirac 2 + (1 / 4 : ℝ≥0∞) • Measure.dirac 3
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) :=
      ⟨fun k ↦ if k = 0 then ⊥ else ⊤,
        fun i j hij ↦ by
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exact bot_le
          · omega
          · exact le_rfl,
        fun k ↦ by
          by_cases hk : k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact fun s _ ↦ MeasurableSet.of_discrete⟩
    let eta : ℕ → Fin 4 → ℝ := fun _ _ ↦ 1 / 100
    ∃ (X G : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2))
      (H : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      let I := fun k ω ↦ IsTrueGradientStep grad (X k ω) (G k ω) 1 (eta k ω)
      let J := fun k ω ↦
        ‖(H k ω - hess (X k ω)).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 * eta k ω
      SmoothStronglyConvexObjective f grad hess (1 / 2) 3 ∧
      IsMinOn f Set.univ 0 ∧
      hess 0 ≠ hess (WithLp.toLp 2 ![1, 0]) ∧
      HasLipschitzHessian hess 1 ∧
      IsProbabilityMeasure P ∧
      ℱ 0 ≠ ℱ 1 ∧
      (∀ ω, X 0 ω = WithLp.toLp 2 ![1 / 100, 0] ∧ X 0 ω ≠ 0) ∧
      (∀ k ω, X (k + 1) ω = X k ω + (1 : ℝ) • (H k ω).cgIterate (-G k ω) 0 2) ∧
      (∀ ω, G 0 ω = (if ω = 0 ∨ ω = 1 then grad (X 0 ω) else 0) ∧
        ∀ k, G (k + 1) ω = grad (X (k + 1) ω)) ∧
      (∀ ω, H 0 ω = (if ω = 0 ∨ ω = 2 then hess (X 0 ω) else 1) ∧
        ∀ k, H (k + 1) ω = hess (X (k + 1) ω)) ∧
      IsProbAccurateGradient P ℱ I (1 / 2) ∧
      IsProbAccurateHessian P ℱ J (1 / 2) ∧
      IsCondIndepGivenFiltration P ℱ I J ∧
      ¬ I 0 2 ∧ ¬ J 0 1 ∧
      P.real {ω | I 0 ω ∧ J 0 ω} = 1 / 4 ∧
      ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) ≤
        P.real {ω | ‖X (0 + 1) ω - 0‖ ≤ (1 / 2) * ‖X 0 ω - 0‖ ∧
          (X 0 ω ≠ 0 → ‖X (0 + 1) ω - 0‖ < (1 / 2) * ‖X 0 ω - 0‖)}) ∧
      (((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ))) ^ 2 ≤
        P.real {ω | ∀ j < 2, I (0 + j) ω ∧ J (0 + j) ω} ∧
      (∀ ω, (∀ j < 2, I (0 + j) ω ∧ J (0 + j) ω) → ∀ j < 2,
        ‖X (0 + j + 1) ω - 0‖ ≤ (1 / 2) * ‖X (0 + j) ω - 0‖ ∧
        (X (0 + j) ω ≠ 0 → ‖X (0 + j + 1) ω - 0‖ < ‖X (0 + j) ω - 0‖)) ∧
      ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ))) ^ 2 ≤
        P.real {ω | ∀ j < 2,
          ‖X (0 + j + 1) ω - 0‖ ≤ (1 / 2) * ‖X (0 + j) ω - 0‖ ∧
          (X (0 + j) ω ≠ 0 → ‖X (0 + j + 1) ω - 0‖ < ‖X (0 + j) ω - 0‖)}) := by
  intro p0 p1 f grad hess P ℱ eta
  refine ⟨witnessX, witnessG, witnessH, ?_⟩
  intro I J
  have hf_eq : f = witnessF := witnessF_eq
  have hgrad_eq : grad = witnessGrad := witnessGrad_eq
  have hhess_eq : hess = witnessHess := witnessHess_eq
  have hf : SmoothStronglyConvexObjective f grad hess (1 / 2) 3 := by
    rw [hf_eq, hgrad_eq, hhess_eq]
    exact witness_smoothStronglyConvex
  have hxstar : IsMinOn f Set.univ 0 := by
    rw [hf_eq]
    exact witness_isMinOn
  have hhess_ne : hess 0 ≠ hess (WithLp.toLp 2 ![1, 0]) := by
    rw [hhess_eq]
    exact witness_hess_ne
  have hHlip : HasLipschitzHessian hess 1 := by
    rw [hhess_eq]
    exact witness_hasLipschitzHessian
  have hprob : IsProbabilityMeasure P := witnessP_isProb
  have : IsProbabilityMeasure P := hprob
  have hnontriv : ℱ 0 ≠ ℱ 1 := by
    intro h
    have hmeas : MeasurableSet[⊥] ({0} : Set (Fin 4)) := by
      change MeasurableSet[ℱ 0] ({0} : Set (Fin 4))
      rw [h]
      exact MeasurableSet.of_discrete
    rw [MeasurableSpace.measurableSet_bot_iff] at hmeas
    rcases hmeas with h0 | h1
    · exact Set.singleton_ne_empty (0 : Fin 4) h0
    · have hmem : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h1.symm ▸ Set.mem_univ 1
      simp at hmem
  have hx0_ne : ∀ ω, witnessX 0 ω = WithLp.toLp 2 ![1 / 100, 0] ∧ witnessX 0 ω ≠ 0 := by
    intro ω
    refine ⟨rfl, fun h ↦ ?_⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [witnessX, witnessX0] at h0
  have hstep : ∀ k ω, witnessX (k + 1) ω =
      witnessX k ω + (1 : ℝ) • (witnessH k ω).cgIterate (-witnessG k ω) 0 2 := by
    intro k ω
    cases k <;> rfl
  have hG_eq : ∀ ω, witnessG 0 ω = (if ω = 0 ∨ ω = 1 then grad (witnessX 0 ω) else 0) ∧
      ∀ k, witnessG (k + 1) ω = grad (witnessX (k + 1) ω) :=
    fun ω ↦ ⟨rfl, fun _ ↦ rfl⟩
  have hH_eq : ∀ ω, witnessH 0 ω = (if ω = 0 ∨ ω = 2 then hess (witnessX 0 ω) else 1) ∧
      ∀ k, witnessH (k + 1) ω = hess (witnessX (k + 1) ω) :=
    fun ω ↦ ⟨rfl, fun _ ↦ rfl⟩
  have hH_unif : ∀ ω, HasUniformlyBoundedSPDModel (fun k ↦ witnessH k ω) (1 / 2) 3 :=
    witness_hH_unif witness_smoothStronglyConvex
  have hI0_set : {ω : Fin 4 | I 0 ω} = {0, 1} := by
    change {ω : Fin 4 | IsTrueGradientStep grad (witnessX 0 ω) (witnessG 0 ω) 1 (1 / 100)} = {0, 1}
    rw [hgrad_eq]
    exact witness_hI0_set
  have hJ0_set : {ω : Fin 4 | J 0 ω} = {0, 2} := by
    change {ω : Fin 4 |
      ‖(witnessH 0 ω - hess (witnessX 0 ω)).toEuclideanLin.toContinuousLinearMap‖ ≤
        1 * (1 / 100)} = {0, 2}
    rw [hhess_eq]
    exact witness_hJ0_set
  have hIJ0_set : {ω : Fin 4 | I 0 ω ∧ J 0 ω} = {0} := by
    have h : {ω : Fin 4 | I 0 ω ∧ J 0 ω} = {ω | I 0 ω} ∩ {ω | J 0 ω} := rfl
    rw [h, hI0_set, hJ0_set]
    ext ω; fin_cases ω <;> simp
  have hPI0 : P.real {ω | I 0 ω} = 1 / 2 := by
    rw [hI0_set, witnessP_real_eq]; simp; norm_num
  have hPJ0 : P.real {ω | J 0 ω} = 1 / 2 := by
    rw [hJ0_set, witnessP_real_eq]; simp; norm_num
  have hPIJ0 : P.real {ω | I 0 ω ∧ J 0 ω} = 1 / 4 := by
    rw [hIJ0_set, witnessP_real_eq]; simp
  have hI_succ : ∀ m ω, I (m + 1) ω := by
    intro m ω
    dsimp only [I]
    rw [hgrad_eq]
    simp [isTrueGradientStep_def, witnessG, eta]
  have hJ_succ : ∀ m ω, J (m + 1) ω := by
    intro m ω
    dsimp only [J]
    rw [hhess_eq]
    simp [witnessH, eta]
  have hcond_bot : ∀ S : Set (Fin 4),
      P[Set.indicator S (fun _ ↦ (1 : ℝ)) | ℱ 0] = fun _ ↦ P.real S := by
    intro S
    change P[Set.indicator S (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ P.real S
    rw [MeasureTheory.condExp_bot]
    ext _
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (.of_discrete), smul_eq_mul, mul_one]
  have hcond_top_univ : ∀ k : ℕ,
      P[Set.indicator (Set.univ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) | ℱ (k + 1)] =
        fun _ ↦ (1 : ℝ) := by
    intro k
    have hset : Set.indicator (Set.univ : Set (Fin 4)) (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext _; simp
    rw [hset]
    exact MeasureTheory.condExp_of_stronglyMeasurable (ℱ.le (k + 1))
      stronglyMeasurable_const (integrable_const (1 : ℝ))
  have hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω} := fun k ↦ by
    change MeasurableSet[⊤] {ω | I k ω}
    exact MeasurableSet.of_discrete
  have hJ_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | J k ω} := fun k ↦ by
    change MeasurableSet[⊤] {ω | J k ω}
    exact MeasurableSet.of_discrete
  have hI_acc : IsProbAccurateGradient P ℱ I (1 / 2) := by
    refine isProbAccurateGradient_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 1 - (1 / 2 : ℝ) ≤ P[Set.indicator {ω' | I 0 ω'} (fun _ ↦ (1 : ℝ)) | ℱ 0] ω
      rw [hcond_bot, hPI0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have huniv_m : {ω' : Fin 4 | I (m + 1) ω'} = Set.univ := by ext _; simp [hI_succ]
      rw [huniv_m, hcond_top_univ m]; norm_num
  have hJ_acc : IsProbAccurateHessian P ℱ J (1 / 2) := by
    refine isProbAccurateHessian_def.mpr ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change 1 - (1 / 2 : ℝ) ≤ P[Set.indicator {ω' | J 0 ω'} (fun _ ↦ (1 : ℝ)) | ℱ 0] ω
      rw [hcond_bot, hPJ0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have huniv_m : {ω' : Fin 4 | J (m + 1) ω'} = Set.univ := by ext _; simp [hJ_succ]
      rw [huniv_m, hcond_top_univ m]; norm_num
  have hindep : IsCondIndepGivenFiltration P ℱ I J := by
    refine isCondIndepGivenFiltration_def.mpr fun k ↦ ?_
    cases k with
    | zero =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [hcond_bot {ω' | I 0 ω' ∧ J 0 ω'}, hcond_bot {ω' | I 0 ω'}, hcond_bot {ω' | J 0 ω'},
        hPIJ0, hPI0, hPJ0]; norm_num
    | succ m =>
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hI_u : {ω' : Fin 4 | I (m + 1) ω'} = Set.univ := by ext _; simp [hI_succ]
      have hJ_u : {ω' : Fin 4 | J (m + 1) ω'} = Set.univ := by ext _; simp [hJ_succ]
      have hIJ_u : {ω' : Fin 4 | I (m + 1) ω' ∧ J (m + 1) ω'} = Set.univ := by
        ext _; simp [hI_succ, hJ_succ]
      rw [hIJ_u, hI_u, hJ_u, hcond_top_univ m]; norm_num
  have hnotI02 : ¬ I 0 2 := by
    have hmem : (2 : Fin 4) ∉ {ω : Fin 4 | I 0 ω} := by rw [hI0_set]; decide
    exact hmem
  have hnotJ01 : ¬ J 0 1 := by
    have hmem : (1 : Fin 4) ∉ {ω : Fin 4 | J 0 ω} := by rw [hJ0_set]; decide
    exact hmem
  have hcg : ∀ ω k, IsInexactNewtonStep (witnessH k ω) (witnessG k ω)
      ((witnessH k ω).cgIterate (-witnessG k ω) 0 2) (0 : EuclideanSpace ℝ (Fin 2)) (eta k ω) :=
    witness_hcg hH_unif
  have hsmall : ∀ ω, (1 / (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * ‖witnessX 0 ω - 0‖ +
      (1 : ℝ) * eta 0 ω + (2 * 3 * eta 0 ω) / (1 - (1 / 2 : ℝ))) < (1 / 2 : ℝ) := by
    intro ω
    have hnorm : ‖witnessX 0 ω - 0‖ = 1 / 100 := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [witnessX, witnessX0, Real.norm_eq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq (abs_nonneg _), abs_of_pos (by norm_num)]
    rw [hnorm]
    norm_num [eta]
  have hsingle := lemma4_6_single_step_prob_lower_bound (k_bar := 0) (m_cg := fun _ _ ↦ 2)
    (r := fun _ _ ↦ 0) (C := 1) (eta_bar := 1 / 2) (δ_g := 1 / 2) (δ_H := 1 / 2)
    (C_tilde := 1 / 2) hf hxstar hHlip hH_unif (fun _ ↦ by norm_num [eta])
    (fun _ ↦ by norm_num [eta]) (by norm_num) hI_meas hJ_meas hI_acc hJ_acc hindep
    (fun ω ↦ hcg ω 0) (fun ω ↦ hstep 0 ω) hsmall
  have hmulti := lemma4_6_multi_step_local_contraction (k_bar := 0) (ℓ := 2)
    (m_cg := fun _ _ ↦ 2) (r := fun _ _ ↦ 0) (C := 1) (eta_bar := 1 / 2) (δ_g := 1 / 2)
    (δ_H := 1 / 2) (C_tilde := 1 / 2) hf hxstar hHlip hH_unif (by norm_num)
    (fun _ _ ↦ by norm_num [eta]) (fun _ _ ↦ by norm_num [eta]) (by norm_num)
    (fun _ _ ↦ by norm_num [eta]) (by norm_num) (by norm_num)
    hI_meas hJ_meas hI_acc hJ_acc hindep (fun ω k _ _ ↦ hcg ω k) (fun ω k _ _ ↦ hstep k ω) hsmall
  exact ⟨hf, hxstar, hhess_ne, hHlip, hprob, hnontriv, hx0_ne, hstep, hG_eq, hH_eq,
    hI_acc, hJ_acc, hindep, hnotI02, hnotJ01, hPIJ0, hsingle, hmulti⟩

end CounterexampleAndWitness

end Papers.arxiv_2205_06710
