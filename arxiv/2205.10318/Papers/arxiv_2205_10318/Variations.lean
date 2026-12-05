module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2205_10318.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Conservative and Herglotz Action Variations, Counterexample, and Third Variation

Formalization of Sections I, II.A, II.B, the third-variation formulas of Section III, and
Appendix B of Joseph Ryan, *"When action is not least for systems with action-dependent
Lagrangians"* (`arXiv:2205.10318`), proved under standard Lean axioms.

## Main declarations

* Sec. I: `Papers.arxiv_2205_10318.conservativeAction_eq_lagrangianAction`,
  `Papers.arxiv_2205_10318.hasDerivAt_conservativeAction`,
  `Papers.arxiv_2205_10318.conservative_stationary_iff_eulerLagrange`.
* Sec. II.A: `Papers.arxiv_2205_10318.iteratedDeriv_init_paperHerglotzAction_eq_zero`,
  `Papers.arxiv_2205_10318.deriv_init_paperHerglotzAction_eq_zero`,
  `Papers.arxiv_2205_10318.paperFirstVar_integratingFactor`,
  `Papers.arxiv_2205_10318.hasDerivAt_paperHerglotzAction`,
  `Papers.arxiv_2205_10318.exists_hasDerivAt_paperHerglotzAction`,
  `Papers.arxiv_2205_10318.paperFirstVar_eq_zero_iff_integral`,
  `Papers.arxiv_2205_10318.paperFirstVar_eq_zero_iff_eulerLagrange`,
  `Papers.arxiv_2205_10318.isKineticFocusDet_one_iff`,
  `Papers.arxiv_2205_10318.quarticApproxTrajectory`,
  `Papers.arxiv_2205_10318.quarticScaledTrajectory`,
  `Papers.arxiv_2205_10318.quarticApproxTrajectory_eq_scaled`,
  `Papers.arxiv_2205_10318.exists_isKineticFocus1D_quarticScaledTrajectory`,
  `Papers.arxiv_2205_10318.quarticScaledTrajectoryByVel`,
  `Papers.arxiv_2205_10318.deriv_quarticScaledTrajectoryByVel_zero`,
  `Papers.arxiv_2205_10318.exists_isKineticFocus1D_quarticScaledTrajectoryByVel`,
  `Papers.arxiv_2205_10318.quarticScaledTrajectory_caustic_eq`.
* Sec. II.B: `Papers.arxiv_2205_10318.paperFirstVar_eq_inner_momentum`,
  `Papers.arxiv_2205_10318.hasDerivAt_deriv_paperHerglotzAction`,
  `Papers.arxiv_2205_10318.paperSecondVar_eq_deriv_deriv`,
  `Papers.arxiv_2205_10318.exists_paperSecondVar`, `Papers.arxiv_2205_10318.herglotzQ_eq_1D`,
  `Papers.arxiv_2205_10318.paperTransposedQ`,
  `Papers.arxiv_2205_10318.counterexample2DLagrangian`,
  `Papers.arxiv_2205_10318.counterexample2DVariation`,
  `Papers.arxiv_2205_10318.counterexample2D_secondVar_ne_transposed`,
  `Papers.arxiv_2205_10318.paperSecondVar_of_indep_S`.
* Sec. III & App. B: `Papers.arxiv_2205_10318.paperParamATilde`,
  `Papers.arxiv_2205_10318.paperParamB`, `Papers.arxiv_2205_10318.paperThirdVar`,
  `Papers.arxiv_2205_10318.hasDerivWithinAt_iteratedDeriv_three_paperHerglotzAction`,
  `Papers.arxiv_2205_10318.iteratedDeriv_three_paperHerglotzAction_eq_paperThirdVar`,
  `Papers.arxiv_2205_10318.exists_paperThirdVar`,
  `Papers.arxiv_2205_10318.paperParam_potentialDamping_1D`,
  `Papers.arxiv_2205_10318.paperThirdVar_potentialDamping_1D`.

## Formalization notes

`aiptemplate.tex` (`arXiv:2205.10318v1`):
`\label{eq:action_def}`–`\label{app:B}`. Statement note: `\label{eq:f'=ver2}` / `\label{eq:Q_def}`
transpose indices in `Q` (`herglotzQ_eq_1D` for `d = 1`,
`counterexample2D_secondVar_ne_transposed` for `d = 2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_10318
open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Section I: Conservative Stationary Action Principle -/
section ConservativeAction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Agreement of `TauCeti.intervalAction` and `TauCeti.lagrangianAction` on `[ti, tf]`. -/
theorem conservativeAction_eq_lagrangianAction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L₀ : F × F → ℝ) (x : ℝ → F) {ti tf : ℝ} (hti : ti ≤ tf) :
    intervalAction (fun p ↦ L₀ (p.2.1, p.2.2)) x ti tf = lagrangianAction (fun _ ↦ L₀) x ti tf :=
  intervalAction_eq_lagrangianAction (fun p ↦ L₀ (p.2.1, p.2.2)) x hti

private lemma hasFDerivAt_conservative_pair {L₀ : E × E → ℝ} (hL₀ : ContDiff ℝ 1 L₀) (q v : E) :
    HasFDerivAt (fun p : E × E ↦ L₀ (p.1, p.2)) ((innerSL ℝ (gradient (fun q' ↦ L₀ (q', v)) q))
      |>.coprod (innerSL ℝ (gradient (fun v' ↦ L₀ (q, v')) v))) (q, v) := by
  have hd := hL₀.differentiable one_ne_zero (q, v)
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd p]
  simp [coprod_apply, innerSL_apply_apply, inner_gradient_left]

private lemma continuous_conservative_grad {L₀ : E × E → ℝ} (hL₀ : ContDiff ℝ 1 L₀) :
    Continuous (fun p : ℝ × E × E ↦ gradient (fun q ↦ L₀ (q, p.2.2)) p.2.1) ∧
      Continuous (fun p : ℝ × E × E ↦ gradient (fun v ↦ L₀ (p.2.1, v)) p.2.2) := by
  have hL : ContDiff ℝ 1 (fun z : ℝ × E × E × ℝ ↦ L₀ (z.2.1, z.2.2.1)) :=
    hL₀.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  have emb : Continuous (fun p : ℝ × E × E ↦ (p.1, p.2.1, p.2.2, (0 : ℝ))) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_const))
  exact ⟨((contDiff_herglotzGradQ (m := 0) hL).continuous.comp emb).congr
      (fun _ ↦ by simp [herglotzGradQ_def]),
    ((contDiff_herglotzGradV (m := 0) hL).continuous.comp emb).congr
      (fun _ ↦ by simp [herglotzGradV_def])⟩

/-- Directional derivative `(d/dε)|_{ε = 0}` of the conservative action along `x + ε • y`. -/
theorem hasDerivAt_conservativeAction {L₀ : E × E → ℝ} (hL₀ : ContDiff ℝ 1 L₀) {x y : ℝ → E}
    {ti tf : ℝ} (hti : ti < tf) (hx : ContDiffOn ℝ 1 x (Icc ti tf))
    (hy : ContDiffOn ℝ 1 y (Icc ti tf)) : HasDerivAt
      (fun ε : ℝ ↦ intervalAction (fun p ↦ L₀ (p.2.1, p.2.2)) (fun t ↦ x t + ε • y t) ti tf)
      (firstVariation (fun p ↦ gradient (fun q ↦ L₀ (q, p.2.2)) p.2.1)
        (fun p ↦ gradient (fun v ↦ L₀ (p.2.1, v)) p.2.2) x y ti tf) 0 :=
  hasDerivAt_intervalAction_of_continuous hti
    (hL₀.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd))
    (continuous_conservative_grad hL₀).1 (continuous_conservative_grad hL₀).2
    (fun _ _ q v ↦ hasFDerivAt_conservative_pair hL₀ q v) hx hy

/-- Fixed-endpoint stationarity of the conservative action on `[ti, tf]` holds iff `∇_v L₀` is `C¹`
along `x` and satisfies `(d/dt)(∇_v L₀) = ∇_q L₀` on `[ti, tf]`. -/
theorem conservative_stationary_iff_eulerLagrange {L₀ : E × E → ℝ} (hL₀ : ContDiff ℝ 1 L₀)
    {x : ℝ → E} {ti tf : ℝ} (hti : ti < tf) (hx : ContDiffOn ℝ 1 x (Icc ti tf)) :
    (∀ y : ℝ → E, ContDiffOn ℝ 1 y (Icc ti tf) → y ti = 0 → y tf = 0 → HasDerivAt
        (fun ε : ℝ ↦ intervalAction (fun p ↦ L₀ (p.2.1, p.2.2)) (fun t ↦ x t + ε • y t) ti tf)
        0 0) ↔
      ContDiffOn ℝ 1 (fun t ↦ gradient (fun v ↦ L₀ (x t, v)) (derivWithin x (Icc ti tf) t))
          (Icc ti tf) ∧ ∀ t ∈ Icc ti tf,
        derivWithin (fun τ ↦ gradient (fun v ↦ L₀ (x τ, v)) (derivWithin x (Icc ti tf) τ))
          (Icc ti tf) t = gradient (fun q ↦ L₀ (q, derivWithin x (Icc ti tf) t)) (x t) := by
  let L : ℝ × E × E × ℝ → ℝ := fun z ↦ L₀ (z.2.1, z.2.2.1)
  have hL : ContDiff ℝ 1 L := hL₀.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  have hEL := herglotz_firstVariation_eq_zero_iff_eulerLagrange hL hti hx
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc ti tf))
  simp only [L, herglotzFirstVar_of_indep_S (fun p : ℝ × E × E ↦ L₀ (p.2.1, p.2.2)),
    herglotzGradV_def, herglotzGradQ_def,
    herglotzDerivS_of_indep_S (fun p : ℝ × E × E ↦ L₀ (p.2.1, p.2.2)), zero_smul, add_zero] at hEL
  exact ⟨fun hs ↦ hEL.1 fun y hy hi hf ↦ (hasDerivAt_conservativeAction hL₀ hti hx hy).unique
      (hs y hy hi hf),
    fun h y hy hi hf ↦ (hasDerivAt_conservativeAction hL₀ hti hx hy).congr_deriv
      (hEL.2 h y hy hi hf)⟩
end ConservativeAction

/-! ### 2. Section II.A: Herglotz First Variation, Euler–Lagrange Equation & Kinetic Foci -/
section HerglotzFirstVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fixed initial action `S(ε, 0) = s₀` implies `(d^n / dε^n) S(ε, 0)|_{ε = 0} = 0` for `n ≥ 1`. -/
theorem iteratedDeriv_init_paperHerglotzAction_eq_zero {S : ℝ → ℝ → ℝ} {s₀ : ℝ}
    (hS_init : ∀ ε, S ε 0 = s₀) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun ε ↦ S ε 0) 0 = 0 := by
  rw [show (fun ε ↦ S ε 0) = fun _ : ℝ ↦ s₀ from funext hS_init]
  simp [iteratedDeriv_const, Nat.one_le_iff_ne_zero.1 hn]

/-- First parameter derivative of a fixed initial action `S(ε, 0) = s₀` vanishes. -/
theorem deriv_init_paperHerglotzAction_eq_zero {S : ℝ → ℝ → ℝ} {s₀ : ℝ}
    (hS_init : ∀ ε, S ε 0 = s₀) : deriv (fun ε ↦ S ε 0) 0 = 0 := by
  simpa [iteratedDeriv_one] using iteratedDeriv_init_paperHerglotzAction_eq_zero hS_init le_rfl

/-- Integrating-factor solution of `f'(t) = A(t) + B(t) f(t)` on `[0, tf]`. -/
theorem paperFirstVar_integratingFactor {A B f : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hA : ContinuousOn A (Icc 0 tf)) (hB : ContinuousOn B (Icc 0 tf))
    (hf : ContinuousOn f (Icc 0 tf))
    (hf' : ∀ t ∈ Icc 0 tf, HasDerivWithinAt f (A t + B t * f t) (Icc 0 tf) t) :
    f tf = f 0 * Real.exp (∫ τ in (0 : ℝ)..tf, B τ) + Real.exp (∫ τ in (0 : ℝ)..tf, B τ) *
      ∫ τ in (0 : ℝ)..tf, A τ * Real.exp (-(∫ s in (0 : ℝ)..τ, B s)) := by
  rw [eq_exp_integral_mul_add_integral_of_hasDerivWithinAt htf hA hB hf hf' tf
    (right_mem_Icc.2 htf.le)]; ring

/-- First parameter derivative `(d / dε) S(ε, t)|_{ε = 0} = paperFirstVar L x S₀ y t`. -/
theorem hasDerivAt_paperHerglotzAction {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    HasDerivAt (fun ε ↦ S ε t) (paperFirstVar L x S₀ y t) 0 :=
  paperFirstVar_apply L x S₀ y t ▸ hasDerivAt_herglotzAction_param hL htf hδ hx hy hS0
    (fun ε hε ↦ isPaperHerglotzAction_iff.1 (hS_sol ε hε)) hS_diff hS'_cont ht

/-- Existence of a local `C^(n + 1)` Herglotz action family realizing `paperFirstVar`. -/
theorem exists_hasDerivAt_paperHerglotzAction {n : ℕ∞} {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ (n + 1) L) {x y : ℝ → E} {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (htf : 0 < tf)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ (n + 1) (fun ε ↦ S ε t)) ∧
      ∀ t ∈ Icc 0 tf, HasDerivAt (fun ε ↦ S ε t) (paperFirstVar L x S₀ y t) 0 := by
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hd⟩ :=
    exists_hasDerivAt_herglotzAction_param hL htf hx hy (isPaperHerglotzAction_iff.1 hS₀)
  exact ⟨δ, hδ, S, hS0, fun ε hε ↦ isPaperHerglotzAction_iff.2 (hS_sol ε hε), hS_cd,
    fun t ht ↦ paperFirstVar_apply L x S₀ y t ▸ hd t ht⟩

/-- Vanishing of `paperFirstVar` at `tf` is equivalent to the weighted integral condition. -/
theorem paperFirstVar_eq_zero_iff_integral (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (y : ℝ → E) (tf : ℝ) :
    paperFirstVar L x S₀ y tf = 0 ↔ ∫ τ in (0 : ℝ)..tf,
      (⟪herglotzGradQ L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ), y τ⟫_ℝ +
        ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ),
          derivWithin y (Icc 0 tf) τ⟫_ℝ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ,
          herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s))) = 0 := by
  rw [paperFirstVar_apply, herglotzFirstVar_def, mul_eq_zero]
  exact or_iff_right (Real.exp_ne_zero _)

/-- Herglotz generalized Euler–Lagrange theorem on `[0, tf]`. -/
theorem paperFirstVar_eq_zero_iff_eulerLagrange {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hS₀ : ContinuousOn S₀ (Icc 0 tf)) :
    (∀ y : ℝ → E, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
        paperFirstVar L x S₀ y tf = 0) ↔
      ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
          (Icc 0 tf) ∧ ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
          (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
          herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
            herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) := by
  simpa only [paperFirstVar_apply] using
    herglotz_firstVariation_eq_zero_iff_eulerLagrange hL htf hx hS₀

/-- In dimension `d = 1`, `IsKineticFocusDet` reduces to `IsKineticFocus1D` (`∂X / ∂v₀ = 0`). -/
theorem isKineticFocusDet_one_iff (X : ℝ → ℝ → ℝ) (v₀ t : ℝ) :
    IsKineticFocusDet (d := 1) (fun v s _ ↦ X (v 0) s) (fun _ ↦ v₀) t ↔
      IsKineticFocus1D X v₀ t := by
  rw [isKineticFocusDet_iff, isKineticFocus1D_iff]
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let f : ℝ → ℝ := fun s ↦ X s t; let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ X (v 0) t
  have hF_eq : F = e.symm ∘ f ∘ e := by ext v i; fin_cases i; simp [F, f, e]
  have hf_eq : f = e ∘ F ∘ e.symm := by ext s; simp [F, f, e]
  have hv₀ : (fun _ : Fin 1 ↦ v₀) = e.symm v₀ := by ext i; fin_cases i; simp [e]
  have hdiff : DifferentiableAt ℝ F (e.symm v₀) ↔ DifferentiableAt ℝ f v₀ :=
    ⟨fun h ↦ hf_eq ▸ e.differentiableAt.comp _ (h.comp _ e.symm.differentiableAt),
     fun h ↦ hF_eq ▸ e.symm.differentiableAt.comp _
      (((e.apply_symm_apply v₀).symm ▸ h).comp _ e.differentiableAt)⟩
  have hfd (h : DifferentiableAt ℝ f v₀) : HasFDerivAt F
      (deriv f v₀ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) (e.symm v₀) :=
    (hF_eq ▸ e.symm.hasFDerivAt.comp (e.symm v₀) (((e.apply_symm_apply v₀).symm ▸
      hasFDerivAt_iff_hasDerivAt.2 h.hasDerivAt).comp (e.symm v₀) e.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by ext i; fin_cases i; simp [e, mul_comm])
  rw [hv₀]; refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨hdiff.1 h1, by
    rw [(hfd (hdiff.1 h1)).fderiv] at h2; simpa [LinearMap.det_smul] using h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hdiff.2 h1, by
      rw [(hfd h1).fderiv, h2, zero_smul]; exact LinearMap.det_zero' (Pi.basisFun ℝ (Fin 1))⟩⟩

/-- Approximate trajectory `x(t) = A sin(√(3 C / (4 m)) A t)` of the quartic oscillator. -/
def quarticApproxTrajectory (C m A t : ℝ) : ℝ :=
  A * Real.sin (Real.sqrt (3 * C / (4 * m)) * A * t)
/-- Definitional unfolding of `quarticApproxTrajectory`. -/
theorem quarticApproxTrajectory_def (C m A : ℝ) : quarticApproxTrajectory C m A =
    fun t ↦ A * Real.sin (Real.sqrt (3 * C / (4 * m)) * A * t) := by rfl
@[simp, grind =] theorem quarticApproxTrajectory_apply (C m A t : ℝ) :
    quarticApproxTrajectory C m A t = A * Real.sin (Real.sqrt (3 * C / (4 * m)) * A * t) := by rfl

/-- Dimensionlessly time-rescaled quartic-oscillator trajectory `x(τ) = A sin(√(3 / 4) A τ)`. -/
def quarticScaledTrajectory (A τ : ℝ) : ℝ := A * Real.sin (Real.sqrt (3 / 4) * A * τ)
/-- Definitional unfolding of `quarticScaledTrajectory`. -/
theorem quarticScaledTrajectory_def (A : ℝ) :
    quarticScaledTrajectory A = fun τ ↦ A * Real.sin (Real.sqrt (3 / 4) * A * τ) := by rfl
@[simp, grind =] theorem quarticScaledTrajectory_apply (A τ : ℝ) :
    quarticScaledTrajectory A τ = A * Real.sin (Real.sqrt (3 / 4) * A * τ) := by rfl

/-- Time-rescaling identity for `quarticApproxTrajectory` when `0 ≤ C` and `0 < m`. -/
theorem quarticApproxTrajectory_eq_scaled {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (A t : ℝ) :
    quarticApproxTrajectory C m A t = quarticScaledTrajectory A (Real.sqrt (C / m) * t) := by
  rw [quarticApproxTrajectory_apply, quarticScaledTrajectory_apply]; congr 2
  rw [show 3 * C / (4 * m) = (3 / 4 : ℝ) * (C / m) by ring,
    Real.sqrt_mul' (3 / 4) (div_nonneg hC hm.le)]; ring

/-- Every rescaled quartic-oscillator trajectory with `A > 0` has an interior kinetic focus. -/
theorem exists_isKineticFocus1D_quarticScaledTrajectory {A : ℝ} (hA : 0 < A) :
    ∃ τ ∈ Ioo 0 (2 * Real.pi / (Real.sqrt (3 / 4) * A)),
      IsKineticFocus1D quarticScaledTrajectory A τ := by
  let k := Real.sqrt (3 / 4); have hkA : 0 < k * A := mul_pos (Real.sqrt_pos.2 (by norm_num)) hA
  let g : ℝ → ℝ := fun u ↦ Real.sin u + u * Real.cos u
  obtain ⟨u₀, hu₀, hgz⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    ((Real.continuous_sin.add (continuous_id.mul Real.continuous_cos)).continuousOn :
      ContinuousOn g (Icc (Real.pi / 2) Real.pi))
    (show (0 : ℝ) ∈ Icc (g Real.pi) (g (Real.pi / 2)) by
      simp only [g, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      exact ⟨by linarith [Real.pi_pos], by norm_num⟩)
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (half_pos Real.pi_pos) hu₀.1
  have hmul : k * A * (u₀ / (k * A)) = u₀ := mul_div_cancel₀ u₀ hkA.ne'
  have hd : HasDerivAt (fun a ↦ quarticScaledTrajectory a (u₀ / (k * A))) (g u₀) A :=
    ((hasDerivAt_id' A).mul ((((hasDerivAt_id' A).const_mul k).mul_const
      (u₀ / (k * A))).sin)).congr_deriv (by
      rw [show A * (Real.cos (k * A * (u₀ / (k * A))) * (k * 1 * (u₀ / (k * A)))) =
        (k * A * (u₀ / (k * A))) * Real.cos (k * A * (u₀ / (k * A))) by ring, hmul]
      simp [g])
  exact ⟨u₀ / (k * A), ⟨div_pos hu₀_pos hkA, (div_lt_div_iff_of_pos_right hkA).2
    (lt_of_le_of_lt hu₀.2 (by linarith [Real.pi_pos]))⟩,
    isKineticFocus1D_iff.2 ⟨div_pos hu₀_pos hkA, hd.differentiableAt, hd.deriv.trans hgz⟩⟩

/-- Dimensionless quartic-oscillator trajectory parametrized by initial rescaled velocity
`v₀ = dx/dτ(0) = √(3 / 4) A²` (`0 < v₀`, line 237). -/
def quarticScaledTrajectoryByVel (v₀ τ : ℝ) : ℝ :=
  quarticScaledTrajectory (Real.sqrt (v₀ / Real.sqrt (3 / 4))) τ

/-- Definitional unfolding of `quarticScaledTrajectoryByVel`. -/
theorem quarticScaledTrajectoryByVel_def (v₀ : ℝ) :
    quarticScaledTrajectoryByVel v₀ =
      fun τ ↦ quarticScaledTrajectory (Real.sqrt (v₀ / Real.sqrt (3 / 4))) τ := by rfl

@[simp, grind =] theorem quarticScaledTrajectoryByVel_apply (v₀ τ : ℝ) :
    quarticScaledTrajectoryByVel v₀ τ =
      quarticScaledTrajectory (Real.sqrt (v₀ / Real.sqrt (3 / 4))) τ := by rfl

/-- Initial rescaled velocity `(d/dτ)|_{τ = 0} quarticScaledTrajectoryByVel v₀ τ = v₀` for
`0 < v₀`. -/
theorem deriv_quarticScaledTrajectoryByVel_zero {v₀ : ℝ} (hv₀ : 0 < v₀) :
    deriv (quarticScaledTrajectoryByVel v₀) 0 = v₀ := by
  let k := Real.sqrt (3 / 4)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  let A := Real.sqrt (v₀ / k)
  have hA_sq : A ^ 2 = v₀ / k := Real.sq_sqrt (div_nonneg hv₀.le hk.le)
  have hd : HasDerivAt (quarticScaledTrajectoryByVel v₀) (k * A ^ 2) 0 := by
    rw [show quarticScaledTrajectoryByVel v₀ = fun τ ↦ A * Real.sin (k * A * τ) from
      funext fun τ ↦ quarticScaledTrajectory_apply A τ]
    exact ((((hasDerivAt_id' (0 : ℝ)).const_mul (k * A)).sin).const_mul A).congr_deriv (by
      simp only [mul_zero, Real.cos_zero]; ring)
  rw [hd.deriv, hA_sq, mul_div_cancel₀ v₀ hk.ne']

/-- Velocity-derivative kinetic focus equivalence `∂x/∂v₀ = 0 ↔ ∂x/∂A = 0` (`0 < v₀`,
line 237) and caustic relation `x_KF(τ) = (u₀ / (√(3/4) τ)) sin u₀` (`Fig. 1`). -/
theorem exists_isKineticFocus1D_quarticScaledTrajectoryByVel {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let A := Real.sqrt (v₀ / Real.sqrt (3 / 4))
    ∃ τ ∈ Ioo 0 (2 * Real.pi / (Real.sqrt (3 / 4) * A)),
      IsKineticFocus1D quarticScaledTrajectoryByVel v₀ τ ∧
      quarticScaledTrajectoryByVel v₀ τ =
        ((Real.sqrt (3 / 4) * A * τ) / (Real.sqrt (3 / 4) * τ)) *
          Real.sin (Real.sqrt (3 / 4) * A * τ) := by
  intro A
  let k := Real.sqrt (3 / 4)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hv₀ hk)
  obtain ⟨τ, hτ_mem, hkf_A⟩ := exists_isKineticFocus1D_quarticScaledTrajectory hA
  have hA_d : HasDerivAt (fun v ↦ Real.sqrt (v / k)) (1 / (2 * k * A)) v₀ := by
    have hd_div : HasDerivAt (fun v ↦ v / k) (1 / k) v₀ := (hasDerivAt_id' v₀).div_const k
    exact (hd_div.sqrt (div_pos hv₀ hk).ne').congr_deriv (by
      dsimp only [A, k]; field_simp [hk.ne', hA.ne'])
  have hx_d := (isKineticFocus1D_iff.1 hkf_A).2.1.hasDerivAt
  have hcomp : HasDerivAt (fun v ↦ quarticScaledTrajectoryByVel v τ)
      (deriv (fun a ↦ quarticScaledTrajectory a τ) A * (1 / (2 * k * A))) v₀ := by
    change HasDerivAt ((fun a ↦ quarticScaledTrajectory a τ) ∘ fun v ↦ Real.sqrt (v / k)) _ v₀
    exact hx_d.comp v₀ hA_d
  refine ⟨τ, hτ_mem, isKineticFocus1D_iff.2 ⟨hτ_mem.1, hcomp.differentiableAt, ?_⟩, ?_⟩
  · rw [hcomp.deriv, (isKineticFocus1D_iff.1 hkf_A).2.2, zero_mul]
  · rw [quarticScaledTrajectoryByVel_apply, quarticScaledTrajectory_apply]
    have hkt : k * τ ≠ 0 := mul_ne_zero hk.ne' hτ_mem.1.ne'
    have hdiv : k * A * τ / (k * τ) = A := by
      rw [mul_right_comm, mul_div_cancel_left₀ A hkt]
    rw [hdiv]

/-- Universal caustic hyperbola for the rescaled quartic oscillator (`Fig. 1`, Footnote 4,
line 237): there exists a universal root `u₀ ∈ (π / 2, π)` of `sin u + u cos u = 0` such that,
with positive constant `c = u₀ sin u₀ / √(3 / 4)`, every amplitude `A > 0` (and every initial
rescaled velocity `v₀ > 0` with `A = √(v₀ / √(3 / 4))`) has first kinetic focus at
`τ_KF = u₀ / (√(3 / 4) * A)` lying on the universal caustic curve `x = c / τ_KF`. -/
theorem quarticScaledTrajectory_caustic_eq :
    ∃ u₀ ∈ Ioo (Real.pi / 2) Real.pi,
      Real.sin u₀ + u₀ * Real.cos u₀ = 0 ∧
      let c := u₀ * Real.sin u₀ / Real.sqrt (3 / 4)
      0 < c ∧
      (∀ A : ℝ, 0 < A →
        let τKF := u₀ / (Real.sqrt (3 / 4) * A)
        IsFirstKineticFocus1D quarticScaledTrajectory A τKF ∧
        quarticScaledTrajectory A τKF = c / τKF) ∧
      (∀ v₀ : ℝ, 0 < v₀ →
        let A := Real.sqrt (v₀ / Real.sqrt (3 / 4))
        let τKF := u₀ / (Real.sqrt (3 / 4) * A)
        IsFirstKineticFocus1D quarticScaledTrajectoryByVel v₀ τKF ∧
        quarticScaledTrajectoryByVel v₀ τKF = c / τKF) := by
  let k := Real.sqrt (3 / 4)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  let g : ℝ → ℝ := fun u ↦ Real.sin u + u * Real.cos u
  have hg_cont : Continuous g := Real.continuous_sin.add (continuous_id.mul Real.continuous_cos)
  have hg_half : g (Real.pi / 2) = 1 := by
    simp [g, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hg_pi : g Real.pi = -Real.pi := by
    simp [g, Real.sin_pi, Real.cos_pi]
  obtain ⟨u₀, hu₀_icc, hgu₀⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    hg_cont.continuousOn (show (0 : ℝ) ∈ Icc (g Real.pi) (g (Real.pi / 2)) by
      rw [hg_pi, hg_half]; exact ⟨by linarith [Real.pi_pos], by norm_num⟩)
  have hu₀_gt : Real.pi / 2 < u₀ := lt_of_le_of_ne hu₀_icc.1 fun h ↦ by
    rw [← h, hg_half] at hgu₀; norm_num at hgu₀
  have hu₀_lt : u₀ < Real.pi := lt_of_le_of_ne hu₀_icc.2 fun h ↦ by
    rw [h, hg_pi] at hgu₀; linarith [Real.pi_pos]
  have hu₀_pos : 0 < u₀ := lt_trans (half_pos Real.pi_pos) hu₀_gt
  have hsin_u₀ : 0 < Real.sin u₀ := Real.sin_pos_of_pos_of_lt_pi hu₀_pos hu₀_lt
  have hg_pos : ∀ u ∈ Ioo 0 u₀, 0 < g u := by
    intro u hu
    by_cases hle : u ≤ Real.pi / 2
    · have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_trans hu.2 hu₀_lt)
      have hc : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hu.1, Real.pi_pos], hle⟩
      exact add_pos_of_pos_of_nonneg hs (mul_nonneg hu.1.le hc)
    · have hle : Real.pi / 2 < u := lt_of_not_ge hle
      have hd_g : ∀ s ∈ Ioo u u₀, HasDerivAt g (2 * Real.cos s - s * Real.sin s) s := by
        intro s _
        exact ((Real.hasDerivAt_sin s).add
          ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).congr_deriv (by ring)
      obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ 2 * Real.cos s - s * Real.sin s) hu.2 hg_cont.continuousOn hd_g
      have hs_pos : 0 < s := lt_trans hu.1 hs.1
      have hs_gt : Real.pi / 2 < s := lt_trans hle hs.1
      have hs_lt : s < Real.pi := lt_trans hs.2 hu₀_lt
      have hcos_neg : Real.cos s < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hs_gt (lt_trans hs_lt (by linarith [Real.pi_pos]))
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs_pos hs_lt
      have hslope_neg : (g u₀ - g u) / (u₀ - u) < 0 := by
        rw [← hsl]; nlinarith
      rw [hgu₀, zero_sub, div_lt_iff₀ (sub_pos.2 hu.2), zero_mul] at hslope_neg
      linarith
  have hd_A : ∀ A τ : ℝ,
      HasDerivAt (fun a ↦ quarticScaledTrajectory a τ) (g (k * A * τ)) A := fun A τ ↦
    ((hasDerivAt_id' A).mul ((((hasDerivAt_id' A).const_mul k).mul_const τ).sin)).congr_deriv (by
      simp only [g]; ring)
  have hA_main : ∀ A : ℝ, 0 < A →
      let τKF := u₀ / (k * A)
      IsFirstKineticFocus1D quarticScaledTrajectory A τKF ∧
      quarticScaledTrajectory A τKF = (u₀ * Real.sin u₀ / k) / τKF := by
    intro A hA τKF
    have hkA : 0 < k * A := mul_pos hk hA
    have hτKF : 0 < τKF := div_pos hu₀_pos hkA
    have hmul : k * A * τKF = u₀ := mul_div_cancel₀ u₀ hkA.ne'
    refine ⟨isFirstKineticFocus1D_iff.2 ⟨isKineticFocus1D_iff.2
      ⟨hτKF, (hd_A A τKF).differentiableAt, by rw [(hd_A A τKF).deriv, hmul, hgu₀]⟩,
      fun τ hτ ↦ ?_⟩, ?_⟩
    · rw [(hd_A A τ).deriv]
      have hu_mem : k * A * τ ∈ Ioo 0 u₀ :=
        ⟨mul_pos hkA hτ.1, by
          calc k * A * τ < k * A * τKF := mul_lt_mul_of_pos_left hτ.2 hkA
          _ = u₀ := hmul⟩
      exact (hg_pos _ hu_mem).ne'
    · rw [quarticScaledTrajectory_apply, hmul]
      dsimp only [τKF]
      field_simp [hk.ne', hA.ne', hu₀_pos.ne']
  refine ⟨u₀, ⟨hu₀_gt, hu₀_lt⟩, hgu₀, div_pos (mul_pos hu₀_pos hsin_u₀) hk, hA_main, ?_⟩
  intro v₀ hv₀ A τKF
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hv₀ hk)
  have hA_d : HasDerivAt (fun v ↦ Real.sqrt (v / k)) (1 / (2 * k * A)) v₀ := by
    have hd_div : HasDerivAt (fun v ↦ v / k) (1 / k) v₀ := (hasDerivAt_id' v₀).div_const k
    exact (hd_div.sqrt (div_pos hv₀ hk).ne').congr_deriv (by
      dsimp only [A, k]; field_simp [hk.ne', hA.ne'])
  have hcomp : ∀ τ : ℝ, HasDerivAt (fun v ↦ quarticScaledTrajectoryByVel v τ)
      (g (k * A * τ) * (1 / (2 * k * A))) v₀ := fun τ ↦ by
    change HasDerivAt ((fun a ↦ quarticScaledTrajectory a τ) ∘ fun v ↦ Real.sqrt (v / k)) _ v₀
    exact (hd_A A τ).comp v₀ hA_d
  have ⟨hKF_A, hcaust_A⟩ := hA_main A hA
  have hτKF : 0 < τKF := (isKineticFocus1D_iff.1 (isFirstKineticFocus1D_iff.1 hKF_A).1).1
  have hmul : k * A * τKF = u₀ := mul_div_cancel₀ u₀ (mul_pos hk hA).ne'
  refine ⟨isFirstKineticFocus1D_iff.2 ⟨isKineticFocus1D_iff.2
    ⟨hτKF, (hcomp τKF).differentiableAt, by rw [(hcomp τKF).deriv, hmul, hgu₀, zero_mul]⟩,
    fun τ hτ ↦ ?_⟩, ?_⟩
  · rw [(hcomp τ).deriv]
    have hnz_A : g (k * A * τ) ≠ 0 := by
      rw [← (hd_A A τ).deriv]
      exact (isFirstKineticFocus1D_iff.1 hKF_A).2 τ hτ
    exact mul_ne_zero hnz_A (one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk.ne') hA.ne'))
  · exact (quarticScaledTrajectoryByVel_apply v₀ τKF).trans hcaust_A
end HerglotzFirstVariation

/-! ### 3. Section II.B: Herglotz Second Variation, 2D Counterexample & Conservative Limit -/
section HerglotzSecondVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Free-right-endpoint momentum identity `f(t) = ⟪∇_v L, y(t)⟫` along a Herglotz extremal. -/
theorem paperFirstVar_eq_inner_momentum {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    {x : ℝ → E} {S₀ : ℝ → ℝ} {tf : ℝ} (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hS₀ : ContinuousOn S₀ (Icc 0 tf)) (hgv : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) (Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    {y : ℝ → E} (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    paperFirstVar L x S₀ y t =
      ⟪herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t), y t⟫_ℝ :=
  paperFirstVar_apply L x S₀ y t ▸ herglotz_firstVar_eq_inner_momentum hL hx hS₀ hgv hEL hy hy0 ht

/-- Second-order parameter derivative ODE on `[0, tf]` for any `C²` Herglotz action family. -/
theorem hasDerivAt_deriv_paperHerglotzAction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ × F × F × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x y : ℝ → F} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ}
    {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf)) :
    let x' := derivWithin x (Icc 0 tf); let y' := derivWithin y (Icc 0 tf)
    let f : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ S ε τ) 0
    let h : ℝ → ℝ := fun τ ↦ deriv (fun ε ↦ deriv (fun r ↦ S r τ) ε) 0
    (∀ t ∈ Icc 0 tf, HasDerivAt (fun ε ↦ deriv (fun r ↦ S r t) ε)
      (∫ τ in (0 : ℝ)..t, (fderiv ℝ (fderiv ℝ (fun p : F × F × ℝ ↦ L (τ, p.1, p.2.1, p.2.2)))
        (x τ, x' τ, S₀ τ) (y τ, y' τ, f τ) (y τ, y' τ, f τ) +
        herglotzDerivS L (τ, x τ, x' τ, S₀ τ) * h τ)) 0) ∧ h 0 = 0 ∧
    ∀ t ∈ Icc 0 tf, HasDerivWithinAt h
      (fderiv ℝ (fderiv ℝ (fun p : F × F × ℝ ↦ L (t, p.1, p.2.1, p.2.2)))
        (x t, x' t, S₀ t) (y t, y' t, f t) (y t, y' t, f t) +
        herglotzDerivS L (t, x t, x' t, S₀ t) * h t) (Icc 0 tf) t :=
  hasDerivAt_deriv_herglotzAction_param hL htf hδ hx hy hS0
    (fun ε hε ↦ isPaperHerglotzAction_iff.1 (hS_sol ε hε)) hS_diff hS'_diff hS'_cont hS''_cont

/-- Exact evaluation `(d²S / dε²)|_{ε = 0, t = tf} = paperSecondVar L x S₀ y tf`. -/
theorem paperSecondVar_eq_deriv_deriv {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x y : ℝ → E}
    {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0)
    (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun r ↦ S r t) ε)
    (hS'_diff : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (fun r ↦ deriv (fun u ↦ S u t) r) ε)
    (hS'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hS''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ deriv (fun u ↦ S u p.2) r) p.1)
      (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) :
    deriv (fun ε ↦ deriv (fun r ↦ S r tf) ε) 0 = paperSecondVar L x S₀ y tf :=
  paperSecondVar_apply L x S₀ y tf ▸ herglotzSecondVar_eq_integral hL htf hδ hx hy hy0 hS0
    (fun ε hε ↦ isPaperHerglotzAction_iff.1 (hS_sol ε hε)) hS_diff hS'_diff hS'_cont hS''_cont
    hgv hEL (right_mem_Icc.2 htf.le)

/-- Existence of a canonical `C²` Herglotz action family realizing `paperSecondVar` at `tf`. -/
theorem exists_paperSecondVar {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {x y : ℝ → E}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀)
    (hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 2 (fun ε ↦ S ε t)) ∧
      HasDerivAt (fun ε ↦ S ε tf) (paperFirstVar L x S₀ y tf) 0 ∧
      HasDerivAt (fun ε ↦ deriv (fun r ↦ S r tf) ε) (paperSecondVar L x S₀ y tf) 0 := by
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hd⟩ :=
    exists_herglotzSecondVar_eq_integral hL htf hx hy hy0 (isPaperHerglotzAction_iff.1 hS₀) hgv hEL
  obtain ⟨hd1, hd2⟩ := hd tf (right_mem_Icc.2 htf.le)
  exact ⟨δ, hδ, S, hS0, fun ε hε ↦ isPaperHerglotzAction_iff.2 (hS_sol ε hε), hS_cd,
    paperFirstVar_apply L x S₀ y tf ▸ hd1, paperSecondVar_apply L x S₀ y tf ▸ hd2⟩

private lemma deriv_deriv_prod_1D {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (a b : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ ψ (x, y)) b) a = fderiv ℝ (fderiv ℝ ψ) (a, b) (1, 0) (0, 1) ∧
      deriv (fun y ↦ deriv (fun x ↦ ψ (x, y)) a) b =
        fderiv ℝ (fderiv ℝ ψ) (a, b) (0, 1) (1, 0) := by
  have h1 x : deriv (fun y ↦ ψ (x, y)) b = fderiv ℝ ψ (x, b) (0, 1) :=
    ((hψ.differentiable two_ne_zero (x, b)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b x).prodMk (hasDerivAt_id' b))).deriv
  have h2 y : deriv (fun x ↦ ψ (x, y)) a = fderiv ℝ ψ (a, y) (1, 0) :=
    ((hψ.differentiable two_ne_zero (a, y)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a y))).deriv
  exact ⟨by simp_rw [h1]; exact (((hψ.contDiffAt (x := (a, b))).hasFDerivAt_fderiv_apply le_rfl
      (0, 1)).comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))).deriv,
    by simp_rw [h2]; exact (((hψ.contDiffAt (x := (a, b))).hasFDerivAt_fderiv_apply le_rfl
      (1, 0)).comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))).deriv⟩

section
open InnerProductSpace
/-- In dimension `d = 1`, `Variational.herglotzQ` matches `(∂_q ∂_v L + (∂_S ∂_v L)(∂_v L)) u w`. -/
theorem herglotzQ_eq_1D {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L) (z : ℝ × ℝ × ℝ × ℝ)
    (u w : ℝ) :
    herglotzQ L z u w = (deriv (fun q ↦ deriv (fun v ↦ L (z.1, q, v, z.2.2.2)) z.2.2.1) z.2.1 +
      deriv (fun s ↦ deriv (fun v ↦ L (z.1, z.2.1, v, s)) z.2.2.1) z.2.2.2 *
        deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1) * u * w := by
  let ψqv : ℝ × ℝ → ℝ := fun p ↦ L (z.1, p.1, p.2, z.2.2.2)
  let ψvs : ℝ × ℝ → ℝ := fun p ↦ L (z.1, z.2.1, p.1, p.2)
  have hψqv : ContDiff ℝ 2 ψqv :=
    hL.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hψvs : ContDiff ℝ 2 ψvs :=
    hL.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  obtain ⟨hvs1, hvs2⟩ := deriv_deriv_prod_1D hψvs z.2.2.1 z.2.2.2
  have hsym := ((hψvs.contDiffAt (x := (z.2.2.1, z.2.2.2))).isSymmSndFDerivAt (by simp)).eq
    (1, 0) (0, 1)
  have hgv : ⟪herglotzGradV L z, u⟫_ℝ = u * deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 :=
    by rw [herglotzGradV_def, inner_gradient_left, fderiv_eq_smul_deriv, smul_eq_mul]
  have hdvB : fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 w =
      w * deriv (fun s ↦ deriv (fun v ↦ L (z.1, z.2.1, v, s)) z.2.2.1) z.2.2.2 := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]; simp only [herglotzDerivS_def]
    change w * deriv (fun v' ↦ deriv (fun s ↦ ψvs (v', s)) z.2.2.2) z.2.2.1 =
      w * deriv (fun s ↦ deriv (fun v ↦ ψvs (v, s)) z.2.2.1) z.2.2.2; rw [hvs1, hsym, ← hvs2]
  have hbil : (fderiv ℝ (fderiv ℝ ψqv) (z.2.1, z.2.2.1)) (u, 0) (0, w) =
      deriv (fun q ↦ deriv (fun v ↦ L (z.1, q, v, z.2.2.2)) z.2.2.1) z.2.1 * u * w := by
    rw [show (u, (0 : ℝ)) = u • ((1 : ℝ), (0 : ℝ)) by simp,
      show ((0 : ℝ), w) = w • ((0 : ℝ), (1 : ℝ)) by simp]
    simp only [map_smul, smul_apply, smul_eq_mul, ← (deriv_deriv_prod_1D hψqv z.2.1 z.2.2.1).1]
    ring
  rw [herglotzQ_def]; simp only [add_apply, bilinearComp_apply, inl_apply, inr_apply,
    smulRight_apply, innerSL_apply_apply]
  change (fderiv ℝ (fderiv ℝ ψqv) (z.2.1, z.2.2.1)) (u, 0) (0, w) + ⟪herglotzGradV L z, u⟫_ℝ *
    fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 w = _
  rw [hbil, hgv, hdvB]; ring
end

/-- Index-transposed mixed bilinear term `D²_{q,v} L (u, w) + (D_v B u) ⟪∇_v L, w⟫_ℝ`. -/
def paperTransposedQ (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) (u w : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ (fun p : E × E ↦ L (z.1, p.1, p.2, z.2.2.2))) (z.2.1, z.2.2.1))
    (u, 0) (0, w) + fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 u *
      ⟪herglotzGradV L z, w⟫_ℝ
/-- Definitional unfolding of `paperTransposedQ`. -/
theorem paperTransposedQ_def (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ) :
    paperTransposedQ L z = fun u w ↦ (fderiv ℝ (fderiv ℝ (fun p : E × E ↦
      L (z.1, p.1, p.2, z.2.2.2))) (z.2.1, z.2.2.1)) (u, 0) (0, w) +
      fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 u *
        ⟪herglotzGradV L z, w⟫_ℝ := by rfl
@[simp, grind =] theorem paperTransposedQ_apply (L : ℝ × E × E × ℝ → ℝ) (z : ℝ × E × E × ℝ)
    (u w : E) : paperTransposedQ L z u w = (fderiv ℝ (fderiv ℝ (fun p : E × E ↦
      L (z.1, p.1, p.2, z.2.2.2))) (z.2.1, z.2.2.1)) (u, 0) (0, w) +
      fderiv ℝ (fun v' ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) z.2.2.1 u *
        ⟪herglotzGradV L z, w⟫_ℝ := by rfl

/-- Smooth 2D Herglotz Lagrangian `L(t, q, v, S) = (1/2) ‖v‖² + v₀ + S v₁`. -/
def counterexample2DLagrangian
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 + z.2.2.1.ofLp 0 + z.2.2.2 * z.2.2.1.ofLp 1
/-- Definitional unfolding of `counterexample2DLagrangian`. -/
theorem counterexample2DLagrangian_def : counterexample2DLagrangian =
    fun z ↦ (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 + z.2.2.1.ofLp 0 + z.2.2.2 * z.2.2.1.ofLp 1 := by rfl
@[simp, grind =] theorem counterexample2DLagrangian_apply
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) :
    counterexample2DLagrangian z =
      (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 + z.2.2.1.ofLp 0 + z.2.2.2 * z.2.2.1.ofLp 1 := by rfl

/-- Fixed-endpoint 2D variation `y(t) = (sin(π t), sin(2 π t))` on `[0, 1]`. -/
def counterexample2DVariation (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sin (Real.pi * t) • EuclideanSpace.single 0 (1 : ℝ) +
    Real.sin (2 * Real.pi * t) • EuclideanSpace.single 1 (1 : ℝ)
/-- Definitional unfolding of `counterexample2DVariation`. -/
theorem counterexample2DVariation_def : counterexample2DVariation = fun t ↦
    Real.sin (Real.pi * t) • EuclideanSpace.single 0 (1 : ℝ) +
      Real.sin (2 * Real.pi * t) • EuclideanSpace.single 1 (1 : ℝ) := by rfl
@[simp, grind =] theorem counterexample2DVariation_apply (t : ℝ) : counterexample2DVariation t =
    Real.sin (Real.pi * t) • EuclideanSpace.single 0 (1 : ℝ) +
      Real.sin (2 * Real.pi * t) • EuclideanSpace.single 1 (1 : ℝ) := by rfl

private lemma counterexample2D_integrals :
    (∫ τ in (0 : ℝ)..1, ((Real.pi * Real.cos (Real.pi * τ)) ^ 2 +
      (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2)) = (5 / 2 : ℝ) * Real.pi ^ 2 ∧
    (∫ τ in (0 : ℝ)..1, 2 * (Real.sin (Real.pi * τ) * (2 * Real.pi * Real.cos (2 * Real.pi * τ)))) =
      -(8 / 3 : ℝ) ∧
    (∫ τ in (0 : ℝ)..1, 2 * (Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ)))) =
      (8 / 3 : ℝ) := by
  have i01 {f F : ℝ → ℝ} (hf : Continuous f) (hd : ∀ τ, HasDerivAt F (f τ) τ) :
      (∫ τ in (0 : ℝ)..1, f τ) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hf.intervalIntegrable 0 1)
  have hI3 : (∫ τ in (0 : ℝ)..1,
      2 * (Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ)))) = (8 / 3 : ℝ) := by
    rw [i01 (F := fun τ ↦ -(4 / 3 : ℝ) * Real.cos (Real.pi * τ) ^ 3) (by fun_prop) fun τ ↦
      (((((hasDerivAt_id' τ).const_mul Real.pi).cos).pow 3).const_mul (-(4 / 3 : ℝ))).congr_deriv
        (by
          rw [show 2 * Real.pi * τ = 2 * (Real.pi * τ) by ring, Real.sin_two_mul]; norm_num; ring)]
    simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]; norm_num
  have hsum : (∫ τ in (0 : ℝ)..1, (2 * (Real.sin (Real.pi * τ) *
      (2 * Real.pi * Real.cos (2 * Real.pi * τ))) +
      2 * (Real.sin (2 * Real.pi * τ) * (Real.pi * Real.cos (Real.pi * τ))))) = 0 := by
    rw [i01 (F := fun τ ↦ 2 * Real.sin (Real.pi * τ) * Real.sin (2 * Real.pi * τ)) (by fun_prop)
      fun τ ↦ (((((hasDerivAt_id' τ).const_mul Real.pi).sin).const_mul 2).mul
        (((hasDerivAt_id' τ).const_mul (2 * Real.pi)).sin)).congr_deriv (by ring)]; simp
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)] at hsum
  refine ⟨?_, by linarith, hI3⟩
  rw [i01 (F := fun τ ↦ (5 / 2 : ℝ) * Real.pi ^ 2 * τ + (Real.pi / 4) * Real.sin (2 * Real.pi * τ) +
      (Real.pi / 2) * Real.sin (4 * Real.pi * τ)) (by fun_prop) fun τ ↦
    ((((hasDerivAt_id' τ).const_mul ((5 / 2 : ℝ) * Real.pi ^ 2)).add
      ((((hasDerivAt_id' τ).const_mul (2 * Real.pi)).sin).const_mul (Real.pi / 4))).add
      ((((hasDerivAt_id' τ).const_mul (4 * Real.pi)).sin).const_mul (Real.pi / 2))).congr_deriv (by
        rw [show 4 * Real.pi * τ = 2 * (2 * Real.pi * τ) by ring, Real.cos_two_mul,
          show 2 * Real.pi * τ = 2 * (Real.pi * τ) by ring, Real.cos_two_mul]; ring)]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  simp [hs4]

/-- Genuine 2D index-transposition counterexample separating `paperSecondVar` from the
transposed-index bilinear formula on `[0, 1]`. -/
theorem counterexample2D_secondVar_ne_transposed :
    let L := counterexample2DLagrangian; let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := 0
    let S₀ : ℝ → ℝ := 0; let y := counterexample2DVariation
    ContDiff ℝ ∞ L ∧ (∀ z w, herglotzP L z w w = ‖w‖ ^ 2) ∧ IsPaperHerglotzAction L x₀ 1 0 S₀ ∧
    ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t))
      (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ))
        (Icc 0 1) t = herglotzGradQ L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t) +
        herglotzDerivS L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t) •
          herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t)) ∧
    ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ y 1 = 0 ∧
    paperSecondVar L x₀ S₀ y 1 = (5 / 2 : ℝ) * Real.pi ^ 2 - 8 / 3 ∧
    Real.exp (∫ s in (0 : ℝ)..1, herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 1) s, S₀ s)) *
      (∫ τ in (0 : ℝ)..1,
        (herglotzP L (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ)
            (derivWithin y (Icc 0 1) τ) (derivWithin y (Icc 0 1) τ) +
          2 * paperTransposedQ L (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ)
            (y τ) (derivWithin y (Icc 0 1) τ) +
          herglotzR0 L (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ) (y τ) (y τ)) *
        Real.exp (-(∫ s in (0 : ℝ)..τ,
          herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 1) s, S₀ s)))) =
      (5 / 2 : ℝ) * Real.pi ^ 2 + 8 / 3 ∧
    (5 / 2 : ℝ) * Real.pi ^ 2 + 8 / 3 ≠ paperSecondVar L x₀ S₀ y 1 := by
  intro L x₀ S₀ y
  let Z := ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hB (z : Z) : herglotzDerivS L z = z.2.2.1.ofLp 1 := by
    rw [herglotzDerivS_def]
    exact (((hasDerivAt_const z.2.2.2 ((1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 + z.2.2.1.ofLp 0)).add
      ((hasDerivAt_id' z.2.2.2).mul_const (z.2.2.1.ofLp 1))).congr_deriv (by ring)).deriv
  have hfd_v (z : Z) v : HasFDerivAt (fun v' ↦ L (z.1, z.2.1, v', z.2.2.2))
      (innerSL ℝ v + p₀ + z.2.2.2 • p₁) v :=
    ((((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_add
      p₀.hasFDerivAt).fun_add (p₁.hasFDerivAt.const_mul z.2.2.2)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp only [add_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]; ring)
  have hGv (z : Z) : herglotzGradV L z = z.2.2.1 + e₀ + z.2.2.2 • e₁ := by
    rw [herglotzGradV_def]; refine (hasGradientAt_iff_hasFDerivAt.2 ((hfd_v z z.2.2.1).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [InnerProductSpace.toDual_apply_apply,
        innerSL_apply_apply, e₀, e₁, p₀, p₁, EuclideanSpace.inner_single_left]))).gradient
  have hP_eval (z : Z) w : herglotzP L z w w = ‖w‖ ^ 2 := by
    rw [herglotzP_def, show fderiv ℝ (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) =
        fun v ↦ innerSL ℝ v + p₀ + z.2.2.2 • p₁ from funext fun v ↦ (hfd_v z v).fderiv]
    have hd2 := (((innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := z.2.2.1)).fun_add
      (hasFDerivAt_const p₀ z.2.2.1)).fun_add (hasFDerivAt_const (z.2.2.2 • p₁) z.2.2.1)
    change fderiv ℝ (fun v ↦ innerSL ℝ v + p₀ + z.2.2.2 • p₁) z.2.2.1 w w = ‖w‖ ^ 2
    rw [hd2.fderiv]; simp only [add_zero]; exact real_inner_self_eq_norm_sq w
  have hz₀ τ : (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ) = (τ, 0, 0, 0) := by simp [x₀, S₀]
  have hB0 s : herglotzDerivS L (s, 0, 0, 0) = 0 := by simp [hB]
  have hqv_zero (τ : ℝ) u w : (fderiv ℝ (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ L (τ, p.1, p.2, 0))) (0, 0)) (u, 0) (0, w) = 0 := by
    let φv : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + p₀ v
    have hφv : ContDiff ℝ 2 φv := (contDiff_const.mul (contDiff_norm_sq ℝ)).add p₀.contDiff
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ L (τ, p.1, p.2, 0)) =
        (fun _ ↦ (0 : ℝ)) ∘ Prod.fst + φv ∘ Prod.snd by
      ext p; simp [L, counterexample2DLagrangian_def, φv, p₀],
      TauCeti.fderiv_fderiv_comp_fst_add_comp_snd contDiffAt_const hφv.contDiffAt]
    simp [ContinuousLinearMap.coprodEquivL_apply_apply]
  have hdvB (τ : ℝ) : fderiv ℝ (fun v' ↦ herglotzDerivS L (τ, 0, v', 0)) 0 = p₁ := by
    rw [show (fun v' ↦ herglotzDerivS L (τ, 0, v', 0)) = p₁ from funext fun _ ↦ hB _]
    exact p₁.fderiv
  have hR0_zero (τ : ℝ) u : herglotzR0 L (τ, 0, 0, 0) u u = 0 := by
    rw [herglotzR0_def]; dsimp only
    rw [show (fun q' ↦ herglotzDerivS L (τ, q', 0, 0)) = Function.const _ 0 from
        funext fun _ ↦ hB _,
      show (fun s' : ℝ ↦ herglotzDerivS L (τ, 0, 0, s')) = fun _ ↦ 0 from funext fun _ ↦ hB _,
      show (fun q' ↦ L (τ, q', 0, 0)) = Function.const _ 0 from
        funext fun _ ↦ by simp [L, counterexample2DLagrangian_def], fderiv_const, deriv_const]
    simp
  have hgv_eq : (fun t ↦ herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t)) =
      Function.const ℝ e₀ := by ext t; simp [hz₀, hGv]
  have hy' τ (hτ : τ ∈ Icc (0 : ℝ) 1) : derivWithin y (Icc 0 1) τ =
      (Real.pi * Real.cos (Real.pi * τ)) • e₀ + (2 * Real.pi * Real.cos (2 * Real.pi * τ)) • e₁ :=
    (((((hasDerivAt_id' τ).const_mul Real.pi).sin).smul_const e₀).congr_deriv (by congr 1; ring)
      |>.add (((((hasDerivAt_id' τ).const_mul (2 * Real.pi)).sin).smul_const e₁).congr_deriv
      (by congr 1; ring))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hnorm_y' τ (hτ : τ ∈ Icc (0 : ℝ) 1) : ‖derivWithin y (Icc 0 1) τ‖ ^ 2 =
      (Real.pi * Real.cos (Real.pi * τ)) ^ 2 + (2 * Real.pi * Real.cos (2 * Real.pi * τ)) ^ 2 := by
    rw [hy' τ hτ, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, e₀, e₁, sq_abs]
  have he₀_in (v : EuclideanSpace ℝ (Fin 2)) : ⟪e₀, v⟫_ℝ = v.ofLp 0 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  obtain ⟨hI_sq, hI_true, hI_trans⟩ := counterexample2D_integrals
  have eval_I (q g : ℝ → ℝ) v (hg : Continuous g) (hqg : ∀ τ ∈ Icc (0 : ℝ) 1, q τ = g τ)
      (hv : (∫ τ in (0 : ℝ)..1, 2 * g τ) = v) :
      (∫ τ in (0 : ℝ)..1, (‖derivWithin y (Icc 0 1) τ‖ ^ 2 + 2 * q τ)) =
        (5 / 2 : ℝ) * Real.pi ^ 2 + v := by
    rw [intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hτ
      rw [hnorm_y' τ hτ', hqg τ hτ'], intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((hg.const_mul 2).intervalIntegrable 0 1), hI_sq, hv]
  have hsec_true : paperSecondVar L x₀ S₀ y 1 = (5 / 2 : ℝ) * Real.pi ^ 2 - 8 / 3 := by
    rw [paperSecondVar_apply, herglotzSecondVar_def]; simp only [hz₀, hB0,
      intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul, mul_one,
      herglotzSecondaryLagrangian_def, hP_eval, hR0_zero, add_zero]
    rw [eval_I _ _ _ (by fun_prop) (fun τ hτ ↦ by
      rw [herglotzQ_def]; simp only [add_apply, bilinearComp_apply, inl_apply, inr_apply,
        smulRight_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
      rw [hqv_zero τ, hdvB τ, zero_add, show herglotzGradV L (τ, 0, 0, 0) = e₀ by simp [hGv],
        he₀_in, hy' τ hτ]; simp [y, e₀, e₁, p₁]) hI_true]; ring
  refine ⟨((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).add
      (p₀.contDiff.comp contDiff_snd.snd.fst)).add
      (contDiff_snd.snd.snd.mul (p₁.contDiff.comp contDiff_snd.snd.fst)),
    hP_eval, isPaperHerglotzAction_iff.2 (isHerglotzActionSolOn_iff.2 ⟨rfl, continuousOn_const,
      fun t _ ↦ ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl)
        |>.congr_deriv (by simp [x₀, S₀, L, counterexample2DLagrangian_def])⟩),
    by rw [hgv_eq]; exact contDiffOn_const, fun t _ ↦ by
      rw [hgv_eq, derivWithin_const, hz₀, hB0, zero_smul, add_zero, herglotzGradQ_def]
      simp [L, counterexample2DLagrangian_def],
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const),
    by simp [y], by simp [y], hsec_true, ?_, by rw [hsec_true]; linarith⟩
  simp only [hz₀, hB0, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul, mul_one,
    hP_eval, hR0_zero, add_zero]
  exact eval_I _ _ _ (by fun_prop) (fun τ hτ ↦ by
    rw [paperTransposedQ_apply, hqv_zero, zero_add, hdvB,
      show herglotzGradV L (τ, 0, 0, 0) = e₀ by simp [hGv], he₀_in, hy' τ hτ]
    simp [y, e₀, e₁, p₁]) hI_trans

/-- Conservative reduction of the Herglotz second variation when `L` is independent of `S`. -/
theorem paperSecondVar_of_indep_S {L₀ : ℝ × E × E → ℝ} (hL₀ : ContDiff ℝ 2 L₀)
    (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E) (t : ℝ) :
    paperSecondVar (fun p ↦ L₀ (p.1, p.2.1, p.2.2.1)) x S₀ y t =
      ∫ τ in (0 : ℝ)..t, fderiv ℝ (fderiv ℝ (fun p : E × E ↦ L₀ (τ, p.1, p.2)))
        (x τ, derivWithin x (Icc 0 t) τ)
        (y τ, derivWithin y (Icc 0 t) τ) (y τ, derivWithin y (Icc 0 t) τ) :=
  paperSecondVar_apply _ x S₀ y t ▸ herglotzSecondVar_of_indep_S hL₀ x S₀ y 0 t
end HerglotzSecondVariation

/-! ### 4. Section III & Appendix B: Herglotz Third Variation & Potential-Damping Formula -/
section HerglotzThirdVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Parameterized inhomogeneous source `Ã(ε, t) = ⟪∇_q L, y(t)⟫ + ⟪∇_v L, y'(t)⟫` on `[0, tf]`. -/
def paperParamATilde (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S : ℝ → ℝ → ℝ)
    (ε t : ℝ) : ℝ :=
  ⟪herglotzGradQ L (t, x t + ε • y t,
      derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t), y t⟫_ℝ +
    ⟪herglotzGradV L (t, x t + ε • y t,
      derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t),
      derivWithin y (Icc 0 tf) t⟫_ℝ
/-- Definitional unfolding of `paperParamATilde`. -/
theorem paperParamATilde_def (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S : ℝ → ℝ → ℝ) :
    paperParamATilde L x y tf S = fun ε t ↦
      ⟪herglotzGradQ L (t, x t + ε • y t,
          derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t), y t⟫_ℝ +
        ⟪herglotzGradV L (t, x t + ε • y t,
          derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t),
          derivWithin y (Icc 0 tf) t⟫_ℝ := by rfl
@[simp, grind =] theorem paperParamATilde_apply (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S : ℝ → ℝ → ℝ) (ε t : ℝ) : paperParamATilde L x y tf S ε t =
      ⟪herglotzGradQ L (t, x t + ε • y t,
          derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t), y t⟫_ℝ +
        ⟪herglotzGradV L (t, x t + ε • y t,
          derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t),
          derivWithin y (Icc 0 tf) t⟫_ℝ := by rfl

/-- Parameterized dissipation rate `B(ε, t) = (∂L / ∂S)(z(ε, t))` along `x + ε • y` on `[0, tf]`. -/
def paperParamB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × F × F × ℝ → ℝ)
    (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) (ε t : ℝ) : ℝ :=
  herglotzDerivS L (t, x t + ε • y t,
    derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t)
/-- Definitional unfolding of `paperParamB`. -/
theorem paperParamB_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) :
    paperParamB L x y tf S = fun ε t ↦ herglotzDerivS L (t, x t + ε • y t,
      derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t) := by rfl
@[simp, grind =] theorem paperParamB_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × F × F × ℝ → ℝ) (x y : ℝ → F) (tf : ℝ) (S : ℝ → ℝ → ℝ) (ε t : ℝ) :
    paperParamB L x y tf S ε t = herglotzDerivS L (t, x t + ε • y t,
      derivWithin x (Icc 0 tf) t + ε • derivWithin y (Icc 0 tf) t, S ε t) := by rfl

/-- Stationary-path Herglotz third variation `f''(t) = (d³S / dε³)|_{ε = 0}`. -/
def paperThirdVar (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ)
    (S : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, paperParamB L x y tf S 0 s) * ∫ τ in (0 : ℝ)..t,
    (iteratedDeriv 2 (fun ε ↦ paperParamATilde L x y tf S ε τ) 0 +
      iteratedDeriv 2 (fun ε ↦ paperParamB L x y tf S ε τ) 0 *
        ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ), y τ⟫_ℝ +
      2 * deriv (fun ε ↦ paperParamB L x y tf S ε τ) 0 * iteratedDeriv 2 (fun ε ↦ S ε τ) 0) *
    Real.exp (-(∫ s in (0 : ℝ)..τ, paperParamB L x y tf S 0 s))
/-- Definitional unfolding of `paperThirdVar`. -/
theorem paperThirdVar_def (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ) (S₀ : ℝ → ℝ)
    (S : ℝ → ℝ → ℝ) : paperThirdVar L x y tf S₀ S = fun t ↦
      Real.exp (∫ s in (0 : ℝ)..t, paperParamB L x y tf S 0 s) * ∫ τ in (0 : ℝ)..t,
        (iteratedDeriv 2 (fun ε ↦ paperParamATilde L x y tf S ε τ) 0 +
          iteratedDeriv 2 (fun ε ↦ paperParamB L x y tf S ε τ) 0 *
            ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ), y τ⟫_ℝ +
          2 * deriv (fun ε ↦ paperParamB L x y tf S ε τ) 0 * iteratedDeriv 2 (fun ε ↦ S ε τ) 0) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, paperParamB L x y tf S 0 s)) := by rfl
@[simp, grind =] theorem paperThirdVar_apply (L : ℝ × E × E × ℝ → ℝ) (x y : ℝ → E) (tf : ℝ)
    (S₀ : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (t : ℝ) : paperThirdVar L x y tf S₀ S t =
      Real.exp (∫ s in (0 : ℝ)..t, paperParamB L x y tf S 0 s) * ∫ τ in (0 : ℝ)..t,
        (iteratedDeriv 2 (fun ε ↦ paperParamATilde L x y tf S ε τ) 0 +
          iteratedDeriv 2 (fun ε ↦ paperParamB L x y tf S ε τ) 0 *
            ⟪herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ), y τ⟫_ℝ +
          2 * deriv (fun ε ↦ paperParamB L x y tf S ε τ) 0 * iteratedDeriv 2 (fun ε ↦ S ε τ) 0) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, paperParamB L x y tf S 0 s)) := by rfl

private lemma deriv_integral_on_Ioo {tf a b : ℝ} {G F F' : ℝ → ℝ → ℝ}
    (hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo a b ×ˢ Icc 0 tf))
    (hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Ioo a b ×ˢ Icc 0 tf))
    (hG_int : ∀ ε ∈ Ioo a b, ∀ t ∈ Icc 0 tf, G ε t = ∫ τ in (0 : ℝ)..t, F ε τ)
    (hpt : ∀ r ∈ Ioo a b, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun u ↦ F u τ) (F' r τ) r)
    {ε : ℝ} (hε : ε ∈ Ioo a b) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    deriv (fun r ↦ G r t) ε = ∫ τ in (0 : ℝ)..t, F' ε τ := by
  let c₀ := (a + ε) / 2; let c₁ := (ε + b) / 2
  have hc_sub : Icc c₀ c₁ ⊆ Ioo a b := fun _ hr ↦
    ⟨by dsimp [c₀] at hr; linarith [hr.1, hε.1], by dsimp [c₁] at hr; linarith [hr.2, hε.2]⟩
  have hc_nhds : Icc c₀ c₁ ∈ 𝓝 ε :=
    Icc_mem_nhds (by dsimp [c₀]; linarith [hε.1]) (by dsimp [c₁]; linarith [hε.2])
  have hF_cc := hF_c.mono (prod_mono_left hc_sub); have hF'_cc := hF'_c.mono (prod_mono_left hc_sub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cc.norm
  have hsub : Icc 0 t ⊆ Icc 0 tf := Icc_subset_Icc_right ht.2
  have hint {H : ℝ → ℝ → ℝ} (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc c₀ c₁ ×ˢ Icc 0 tf))
      r (hr : r ∈ Icc c₀ c₁) : IntervalIntegrable (H r) volume 0 t :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hr, hsub hτ⟩).intervalIntegrable_of_Icc ht.1
  exact ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := ε) (s := Icc c₀ c₁) (bound := fun _ ↦ M) hc_nhds
    (Filter.eventually_of_mem hc_nhds fun r hr ↦ by
      simpa only [uIoc_of_le ht.1] using (hint hF_cc r hr).1.aestronglyMeasurable)
    (hint hF_cc ε (mem_of_mem_nhds hc_nhds)) (by simpa only [uIoc_of_le ht.1] using
      (hint hF'_cc ε (mem_of_mem_nhds hc_nhds)).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ hτ r hr ↦ hM (mem_image_of_mem
      (fun w : ℝ × ℝ ↦ ‖F' w.1 w.2‖)
      (mk_mem_prod hr (hsub (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hτ))))))
      intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ hτ r hr ↦ hpt r (hc_sub hr) τ
      ⟨(uIoc_of_le ht.1 ▸ hτ).1.le, (uIoc_of_le ht.1 ▸ hτ).2.trans ht.2⟩)).2.congr_of_eventuallyEq
    (Filter.eventually_of_mem hc_nhds fun r hr ↦ hG_int r (hc_sub hr) t ht)).deriv

private lemma hasDerivAt_iteratedDeriv_succ (k : ℕ) {f : ℝ → ℝ} {ε : ℝ}
    (hd : DifferentiableAt ℝ (iteratedDeriv k f) ε) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f ε) ε :=
  (congrFun (iteratedDeriv_succ (n := k) (f := f)) ε).symm ▸ hd.hasDerivAt

private abbrev HasJet2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (tf δ : ℝ)
    (g g₁ g₂ : ℝ → ℝ → V) : Prop :=
  (∀ ε ∈ Ioo (-δ) δ, ∀ τ ∈ Icc 0 tf,
    HasDerivAt (fun r ↦ g r τ) (g₁ ε τ) ε ∧ HasDerivAt (fun r ↦ g₁ r τ) (g₂ ε τ) ε) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g₁ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ g₂ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf)

private lemma HasJet2.comp_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : W → ℝ} (hG : ContDiff ℝ 2 G) {tf δ : ℝ} {z z₁ z₂ : ℝ → ℝ → W}
    (hz : HasJet2 tf δ z z₁ z₂) :
    HasJet2 tf δ (fun ε τ ↦ G (z ε τ)) (fun ε τ ↦ deriv (fun r ↦ G (z r τ)) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ G (z r τ)) ε) := by
  let d₁ : ℝ → ℝ → ℝ := fun ε τ ↦ fderiv ℝ G (z ε τ) (z₁ ε τ)
  let d₂ : ℝ → ℝ → ℝ := fun ε τ ↦
    fderiv ℝ (fderiv ℝ G) (z ε τ) (z₁ ε τ) (z₁ ε τ) + fderiv ℝ G (z ε τ) (z₂ ε τ)
  have hd₁ ε (hε : ε ∈ Ioo (-δ) δ) τ (hτ : τ ∈ Icc 0 tf) :
      HasDerivAt (fun r ↦ G (z r τ)) (d₁ ε τ) ε :=
    (hG.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt ε (hz.1 ε hε τ hτ).1
  have heq1 ε (hε : ε ∈ Ioo (-δ) δ) τ (hτ : τ ∈ Icc 0 tf) :
      deriv (fun r ↦ G (z r τ)) ε = d₁ ε τ := (hd₁ ε hε τ hτ).deriv
  have hd₂ ε (hε : ε ∈ Ioo (-δ) δ) τ (hτ : τ ∈ Icc 0 tf) :
      HasDerivAt (fun r ↦ deriv (fun u ↦ G (z u τ)) r) (d₂ ε τ) ε :=
    ((((hG.contDiffAt (x := z ε τ)).hasFDerivAt_fderiv le_rfl).comp_hasDerivAt ε
      (hz.1 ε hε τ hτ).1).clm_apply (hz.1 ε hε τ hτ).2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hε.1 hε.2) fun r hr ↦ heq1 r hr τ hτ)
  have heq2 ε (hε : ε ∈ Ioo (-δ) δ) τ (hτ : τ ∈ Icc 0 tf) :
      iteratedDeriv 2 (fun r ↦ G (z r τ)) ε = d₂ ε τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd₂ ε hε τ hτ).deriv
  have hDG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right le_rfl
  exact ⟨fun ε hε τ hτ ↦ ⟨(hd₁ ε hε τ hτ).congr_deriv (heq1 ε hε τ hτ).symm,
      (hd₂ ε hε τ hτ).congr_deriv (heq2 ε hε τ hτ).symm⟩,
    hG.continuous.comp_continuousOn hz.2.1,
    ((hDG.continuous.comp_continuousOn hz.2.1).clm_apply hz.2.2.1).congr
      (fun p hp ↦ heq1 p.1 hp.1 p.2 hp.2),
    (((((hDG.fderiv_right (m := 0) (by simp)).continuous.comp_continuousOn hz.2.1).clm_apply
      hz.2.2.1).clm_apply hz.2.2.1).add
      ((hDG.continuous.comp_continuousOn hz.2.1).clm_apply hz.2.2.2)).congr
      (fun p hp ↦ heq2 p.1 hp.1 p.2 hp.2)⟩

private lemma hasJet2_of_iteratedDeriv {tf δ : ℝ} {S : ℝ → ℝ → ℝ}
    (hS_diff : ∀ k : ℕ, k < 3 → ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (iteratedDeriv k (fun r ↦ S r t)) ε)
    (hS_cont : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc 0 tf)) :
    HasJet2 tf δ S (fun ε τ ↦ deriv (fun r ↦ S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ S r τ) ε) ∧
    HasJet2 tf δ (fun ε τ ↦ deriv (fun r ↦ S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 3 (fun r ↦ S r τ) ε) := by
  have hd (k : ℕ) (hk : k < 3) ε hε τ hτ := hasDerivAt_iteratedDeriv_succ k (hS_diff k hk ε hε τ hτ)
  have hd0 (ε : ℝ) (hε : ε ∈ Ioo (-δ) δ) (τ : ℝ) (hτ : τ ∈ Icc 0 tf) :
      HasDerivAt (fun r ↦ S r τ) (deriv (fun r ↦ S r τ) ε) ε := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hd 0 (by omega) ε hε τ hτ
  have hd1 (ε : ℝ) (hε : ε ∈ Ioo (-δ) δ) (τ : ℝ) (hτ : τ ∈ Icc 0 tf) :
      HasDerivAt (fun r ↦ deriv (fun u ↦ S u τ) r) (iteratedDeriv 2 (fun u ↦ S u τ) ε) ε := by
    simpa [iteratedDeriv_one] using hd 1 (by omega) ε hε τ hτ
  have hc0 : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) := by
    simpa [iteratedDeriv_zero] using hS_cont 0 (by omega)
  have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    by simpa [iteratedDeriv_one] using hS_cont 1 (by omega)
  exact ⟨⟨fun ε hε τ hτ ↦ ⟨hd0 ε hε τ hτ, hd1 ε hε τ hτ⟩, hc0, hc1, hS_cont 2 (by omega)⟩,
    ⟨fun ε hε τ hτ ↦ ⟨hd1 ε hε τ hτ, hd 2 (by omega) ε hε τ hτ⟩,
      hc1, hS_cont 2 (by omega), hS_cont 3 le_rfl⟩⟩

private lemma paperParam_jets {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 3 L) {x y : ℝ → E}
    {tf δ : ℝ} {S : ℝ → ℝ → ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hS : HasJet2 tf δ S (fun ε τ ↦ deriv (fun r ↦ S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ S r τ) ε)) :
    HasJet2 tf δ (paperParamATilde L x y tf S)
      (fun ε τ ↦ deriv (fun r ↦ paperParamATilde L x y tf S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ paperParamATilde L x y tf S r τ) ε) ∧
    HasJet2 tf δ (paperParamB L x y tf S)
      (fun ε τ ↦ deriv (fun r ↦ paperParamB L x y tf S r τ) ε)
      (fun ε τ ↦ iteratedDeriv 2 (fun r ↦ paperParamB L x y tf S r τ) ε) := by
  let x' := derivWithin x (Icc 0 tf); let y' := derivWithin y (Icc 0 tf)
  have hu := uniqueDiffOn_Icc htf
  have hsnd : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ Icc 0 tf) (Icc 0 tf) := fun _ hp ↦ hp.2
  have hy_c := hy.continuousOn.comp continuousOn_snd hsnd
  have hy'_c := (hy.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd
  have hw : HasJet2 tf δ
      (fun ε τ ↦ ((τ, x τ + ε • y τ, x' τ + ε • y' τ, S ε τ), (y τ, y' τ)))
      (fun ε τ ↦ ((0, y τ, y' τ, deriv (fun r ↦ S r τ) ε), ((0 : E), (0 : E))))
      (fun ε τ ↦ ((0, 0, 0, iteratedDeriv 2 (fun r ↦ S r τ) ε), ((0 : E), (0 : E)))) :=
    ⟨fun ε hε τ hτ ↦ ⟨((hasDerivAt_const ε τ).prodMk
        ((((hasDerivAt_id' ε).smul_const (y τ)).const_add (x τ)).congr_deriv (by simp) |>.prodMk
          ((((hasDerivAt_id' ε).smul_const (y' τ)).const_add (x' τ)).congr_deriv (by simp)
            |>.prodMk (hS.1 ε hε τ hτ).1))).prodMk (hasDerivAt_const ε (y τ, y' τ)),
      ((hasDerivAt_const ε (0 : ℝ)).prodMk ((hasDerivAt_const ε (y τ)).prodMk
        ((hasDerivAt_const ε (y' τ)).prodMk (hS.1 ε hε τ hτ).2))).prodMk
        (hasDerivAt_const ε ((0 : E), (0 : E)))⟩,
      (continuousOn_snd.prodMk (((hx.continuousOn.comp continuousOn_snd hsnd).add
        (continuousOn_fst.smul hy_c)).prodMk
        ((((hx.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd).add
          (continuousOn_fst.smul hy'_c)).prodMk hS.2.1))).prodMk (hy_c.prodMk hy'_c),
      (continuousOn_const.prodMk (hy_c.prodMk (hy'_c.prodMk hS.2.2.1))).prodMk continuousOn_const,
      (continuousOn_const.prodMk (continuousOn_const.prodMk
        (continuousOn_const.prodMk hS.2.2.2))).prodMk continuousOn_const⟩
  exact ⟨HasJet2.comp_contDiff
    ((((contDiff_herglotzGradQ (m := 2) hL).comp contDiff_fst).inner ℝ contDiff_snd.fst).add
      (((contDiff_herglotzGradV (m := 2) hL).comp contDiff_fst).inner ℝ contDiff_snd.snd)) hw,
    HasJet2.comp_contDiff ((contDiff_herglotzDerivS (m := 2) hL).comp contDiff_fst) hw⟩

private lemma thirdVar_ode_of_jets {tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    {A₀ A₁ A₂ B₀ B₁ B₂ S₁ S₂ S₃ : ℝ → ℝ → ℝ}
    (hA : HasJet2 tf δ A₀ A₁ A₂) (hB : HasJet2 tf δ B₀ B₁ B₂) (hS : HasJet2 tf δ S₁ S₂ S₃)
    (hS1_int : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      S₁ ε t = ∫ τ in (0 : ℝ)..t, (A₀ ε τ + B₀ ε τ * S₁ ε τ)) :
    S₃ 0 0 = 0 ∧ ContinuousOn (S₃ 0) (Icc 0 tf) ∧
    (∀ t ∈ Icc 0 tf, HasDerivWithinAt (S₃ 0)
      (A₂ 0 t + B₂ 0 t * S₁ 0 t + 2 * B₁ 0 t * S₂ 0 t + B₀ 0 t * S₃ 0 t) (Icc 0 tf) t) ∧
    ∀ t ∈ Icc 0 tf, S₃ 0 t = Real.exp (∫ s in (0 : ℝ)..t, B₀ 0 s) * ∫ τ in (0 : ℝ)..t,
      (A₂ 0 τ + B₂ 0 τ * S₁ 0 τ + 2 * B₁ 0 τ * S₂ 0 τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B₀ 0 s)) := by
  let F₁ : ℝ → ℝ → ℝ := fun ε τ ↦ A₀ ε τ + B₀ ε τ * S₁ ε τ
  let F₂ : ℝ → ℝ → ℝ := fun ε τ ↦ A₁ ε τ + B₁ ε τ * S₁ ε τ + B₀ ε τ * S₂ ε τ
  let F₃ : ℝ → ℝ → ℝ := fun ε τ ↦ A₂ ε τ + B₂ ε τ * S₁ ε τ + 2 * B₁ ε τ * S₂ ε τ + B₀ ε τ * S₃ ε τ
  have hF₁_c : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    hA.2.1.add (hB.2.1.mul hS.2.1)
  have hF₂_c : ContinuousOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    (hA.2.2.1.add (hB.2.2.1.mul hS.2.1)).add (hB.2.1.mul hS.2.2.1)
  have hF₃_c : ContinuousOn (fun p : ℝ × ℝ ↦ F₃ p.1 p.2) (Ioo (-δ) δ ×ˢ Icc 0 tf) :=
    ((hA.2.2.2.add (hB.2.2.2.mul hS.2.1)).add ((continuousOn_const.mul hB.2.2.1).mul hS.2.2.1)).add
      (hB.2.1.mul hS.2.2.2)
  have hS2_int ε hε t ht : S₂ ε t = ∫ τ in (0 : ℝ)..t, F₂ ε τ :=
    ((hS.1 ε hε t ht).1.deriv).symm.trans (deriv_integral_on_Ioo hF₁_c hF₂_c hS1_int
      (fun r hr τ hτ ↦ ((hA.1 r hr τ hτ).1.add
        ((hB.1 r hr τ hτ).1.mul (hS.1 r hr τ hτ).1)).congr_deriv (by dsimp [F₂]; ring)) hε ht)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hf₂_int t ht : S₃ 0 t = ∫ τ in (0 : ℝ)..t, F₃ 0 τ :=
    ((hS.1 0 h0 t ht).2.deriv).symm.trans (deriv_integral_on_Ioo hF₂_c hF₃_c hS2_int
      (fun r hr τ hτ ↦ (((hA.1 r hr τ hτ).2.add ((hB.1 r hr τ hτ).2.mul (hS.1 r hr τ hτ).1)).add
        ((hB.1 r hr τ hτ).1.mul (hS.1 r hr τ hτ).2)).congr_deriv (by dsimp [F₃]; ring)) h0 ht)
  have fix0 {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Ioo (-δ) δ ×ˢ Icc 0 tf)) : ContinuousOn (g 0) (Icc 0 tf) :=
    (hg.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun _ hy ↦ ⟨h0, hy⟩).congr (fun _ _ ↦ rfl)
  have hf₂_ode t (ht : t ∈ Icc 0 tf) : HasDerivWithinAt (S₃ 0) (F₃ 0 t) (Icc 0 tf) t :=
    have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
    (intervalIntegral.integral_hasDerivWithinAt_right
      (((fix0 hF₃_c).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((fix0 hF₃_c).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (fix0 hF₃_c t ht)).congr (fun r hr ↦ hf₂_int r hr) (hf₂_int t ht)
  have hf₂_0 : S₃ 0 0 = 0 := by
    rw [hf₂_int 0 (left_mem_Icc.2 htf.le), intervalIntegral.integral_same]
  have hA₃_c := ((fix0 hA.2.2.2).add ((fix0 hB.2.2.2).mul (fix0 hS.2.1))).add
    (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Icc 0 tf)).mul
      (fix0 hB.2.2.1)).mul (fix0 hS.2.2.1))
  refine ⟨hf₂_0, fix0 hS.2.2.2, hf₂_ode, fun t ht ↦ ?_⟩
  have hsol := eq_exp_integral_mul_add_integral_of_hasDerivWithinAt htf hA₃_c (fix0 hB.2.1)
    (fix0 hS.2.2.2) (fun r hr ↦ (hf₂_ode r hr).congr_deriv rfl) t ht
  rw [hf₂_0, zero_add] at hsol; exact hsol

/-- Third-variation linear ODE and general integrating-factor formula (`f''(0) = 0`,
`(d/dt) f'' = Ã'' + B'' f + 2 B' f' + B f''`) for any `C³` Herglotz action family on `[0, tf]`. -/
theorem hasDerivWithinAt_iteratedDeriv_three_paperHerglotzAction {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (htf : 0 < tf) (hδ : 0 < δ) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ k : ℕ, k < 3 → ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (iteratedDeriv k (fun r ↦ S r t)) ε)
    (hS_cont : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc 0 tf)) :
    iteratedDeriv 3 (fun ε ↦ S ε 0) 0 = 0 ∧
    ContinuousOn (fun t ↦ iteratedDeriv 3 (fun ε ↦ S ε t) 0) (Icc 0 tf) ∧
    (∀ t ∈ Icc 0 tf, HasDerivWithinAt (fun τ ↦ iteratedDeriv 3 (fun ε ↦ S ε τ) 0)
      (iteratedDeriv 2 (fun ε ↦ paperParamATilde L x y tf S ε t) 0 +
        iteratedDeriv 2 (fun ε ↦ paperParamB L x y tf S ε t) 0 * deriv (fun ε ↦ S ε t) 0 +
        2 * deriv (fun ε ↦ paperParamB L x y tf S ε t) 0 * iteratedDeriv 2 (fun ε ↦ S ε t) 0 +
        paperParamB L x y tf S 0 t * iteratedDeriv 3 (fun ε ↦ S ε t) 0) (Icc 0 tf) t) ∧
    ∀ t ∈ Icc 0 tf, iteratedDeriv 3 (fun ε ↦ S ε t) 0 =
      Real.exp (∫ s in (0 : ℝ)..t, paperParamB L x y tf S 0 s) * ∫ τ in (0 : ℝ)..t,
        (iteratedDeriv 2 (fun ε ↦ paperParamATilde L x y tf S ε τ) 0 +
          iteratedDeriv 2 (fun ε ↦ paperParamB L x y tf S ε τ) 0 * deriv (fun ε ↦ S ε τ) 0 +
          2 * deriv (fun ε ↦ paperParamB L x y tf S ε τ) 0 * iteratedDeriv 2 (fun ε ↦ S ε τ) 0) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, paperParamB L x y tf S 0 s)) := by
  let x' := derivWithin x (Icc 0 tf); let y' := derivWithin y (Icc 0 tf)
  have hL1 : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  obtain ⟨hS_jet, hS'_jet⟩ := hasJet2_of_iteratedDeriv hS_diff hS_cont
  obtain ⟨hA_jet, hB_jet⟩ := paperParam_jets hL htf hx hy hS_jet
  refine thirdVar_ode_of_jets htf hδ hA_jet hB_jet hS'_jet fun ε hε t ht ↦
    (herglotzAction_param_deriv_eq_integral hL1 htf hδ hx hy hS0
      (fun r hr ↦ isPaperHerglotzAction_iff.1 (hS_sol r hr))
      (fun r hr τ hτ ↦ (hS_jet.1 r hr τ hτ).1.differentiableAt) hS_jet.2.2.1 hε ht).deriv.trans
      (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  have hd : DifferentiableAt ℝ (fun p : E × E × ℝ ↦ L (τ, p.1, p.2.1, p.2.2))
      (x τ + ε • y τ, x' τ + ε • y' τ, S ε τ) := (hL1.differentiable one_ne_zero _).comp _
    ((differentiableAt_const τ).prodMk differentiableAt_id)
  have hd₂ : DifferentiableAt ℝ (fun qv : E × ℝ ↦ L (τ, x τ + ε • y τ, qv.1, qv.2))
      (x' τ + ε • y' τ, S ε τ) :=
    hd.comp _ (hasFDerivAt_prodMk_right (x τ + ε • y τ) _).differentiableAt
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd₂]
  simp only [paperParamATilde_apply, paperParamB_apply, herglotzGradQ_def, herglotzGradV_def,
    inner_gradient_left, herglotzDerivS_def, fderiv_eq_smul_deriv, smul_eq_mul, x', y']; ring

/-- Stationary-path Herglotz third-variation formula along an extremal with `y(0) = 0`. -/
theorem iteratedDeriv_three_paperHerglotzAction_eq_paperThirdVar {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {tf s₀ δ : ℝ} {S₀ : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (htf : 0 < tf) (hδ : 0 < δ) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hS0 : S 0 = S₀)
    (hS_sol : ∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε))
    (hS_diff : ∀ k : ℕ, k < 3 → ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 tf,
      DifferentiableAt ℝ (iteratedDeriv k (fun r ↦ S r t)) ε)
    (hS_cont : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun ε ↦ S ε p.2) p.1) (Ioo (-δ) δ ×ˢ Icc 0 tf))
    (hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    iteratedDeriv 3 (fun ε ↦ S ε t) 0 = paperThirdVar L x y tf S₀ S t := by
  have hL1 : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  have hS₀_c : ContinuousOn S₀ (Icc 0 tf) :=
    hS0 ▸ (isHerglotzActionSolOn_iff.1
      (isPaperHerglotzAction_iff.1 (hS_sol 0 ⟨by linarith, by linarith⟩))).2.1
  obtain ⟨hS_jet, _⟩ := hasJet2_of_iteratedDeriv hS_diff hS_cont
  obtain ⟨_, _, _, hsol⟩ := hasDerivWithinAt_iteratedDeriv_three_paperHerglotzAction hL htf hδ hx
    hy hS0 hS_sol hS_diff hS_cont
  rw [hsol t ht, paperThirdVar_apply]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_ab : τ ∈ Icc 0 tf := Icc_subset_Icc_right ht.2 (by simpa [uIcc_of_le ht.1] using hτ)
  rw [(hasDerivAt_paperHerglotzAction hL1 htf hδ hx hy hS0 hS_sol
    (fun r hr u hu ↦ (hS_jet.1 r hr u hu).1.differentiableAt) hS_jet.2.2.1 hτ_ab).deriv.trans
    (paperFirstVar_eq_inner_momentum hL1 hx hS₀_c hgv hEL hy hy0 hτ_ab)]

/-- Existence of a canonical `C⁴` Herglotz action family realizing `paperThirdVar` together with
the `O(ε)` third-variation Lipschitz bound `|f''(ε, tf) - f''(0, tf)| ≤ C |ε|`. -/
theorem exists_paperThirdVar {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 4 L) {x y : ℝ → E}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (htf : 0 < tf) (hx : ContDiffOn ℝ 1 x (Icc 0 tf))
    (hy : ContDiffOn ℝ 1 y (Icc 0 tf)) (hy0 : y 0 = 0) (hS₀ : IsPaperHerglotzAction L x tf s₀ S₀)
    (hgv : ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t))
      (Icc 0 tf))
    (hEL : ∀ t ∈ Icc 0 tf,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
        (Icc 0 tf) t = herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, S₀ t)) :
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, ∃ C ≥ 0, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      iteratedDeriv 3 (fun ε ↦ S ε tf) 0 = paperThirdVar L x y tf S₀ S tf ∧
      ∀ ε ∈ Icc (-δ / 2) (δ / 2),
        |iteratedDeriv 3 (fun r ↦ S r tf) ε - paperThirdVar L x y tf S₀ S tf| ≤ C * |ε| := by
  obtain ⟨δ, hδ, S, hS0, hS_sol, hS_cd, hS_cont, _, _, _⟩ :=
    exists_contDiffAt_herglotzAction_family (n := (3 : ℕ∞)) (hL.of_le (by norm_num)) htf hx hy
      (isPaperHerglotzAction_iff.1 hS₀)
  have hS_cd4 t (ht : t ∈ Icc 0 tf) : ContDiff ℝ 4 (fun ε ↦ S ε t) :=
    (hS_cd t ht).of_le (by norm_num)
  have htf_mem : tf ∈ Icc 0 tf := right_mem_Icc.2 htf.le
  have heq3 := iteratedDeriv_three_paperHerglotzAction_eq_paperThirdVar (hL.of_le (by norm_num))
    htf hδ hx hy hy0 hS0 (fun ε hε ↦ isPaperHerglotzAction_iff.2 (hS_sol ε hε))
    (fun k hk ε _ t ht ↦ (hS_cd4 t ht).differentiable_iteratedDeriv k (by norm_cast; omega) ε)
    (fun k hk ↦ hS_cont k (by norm_cast; omega)) hgv hEL htf_mem
  have hg₄_c : ContinuousOn (iteratedDeriv 4 (fun r ↦ S r tf)) (Icc (-δ / 2) (δ / 2)) :=
    ((hS_cont 4 (by norm_num)).comp (continuousOn_id.prodMk (continuousOn_const (c := tf)))
      fun ε hε ↦ (⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, htf_mem⟩ :
        (ε, tf) ∈ Ioo (-δ) δ ×ˢ Icc 0 tf)).congr fun _ _ ↦ rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg₄_c.norm
  refine ⟨δ, hδ, S, max M 0, le_max_right M 0, hS0,
    fun ε hε ↦ isPaperHerglotzAction_iff.2 (hS_sol ε hε), hS_cd4, heq3, fun ε hε ↦ ?_⟩
  simpa only [Real.norm_eq_abs, sub_zero, heq3] using
    (convex_Icc (-δ / 2) (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ ↦
      (hasDerivAt_iteratedDeriv_succ 3 ((hS_cd4 tf htf_mem).differentiable_iteratedDeriv 3
        (by norm_num) r)).hasDerivWithinAt)
      (fun r hr ↦ (hM (mem_image_of_mem (fun u ↦ ‖iteratedDeriv 4 (fun v ↦ S v tf) u‖) hr))
        |>.trans (le_max_left M 0)) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (-δ / 2) (δ / 2)) hε

private lemma potentialDamping_atilde_snd_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U)
    (m x₀ y₀ x' y' : ℝ) :
    iteratedDeriv 2 (fun ε ↦ -(y₀ * deriv U (x₀ + ε * y₀)) + m * y' * (x' + ε * y')) 0 =
      -(iteratedDeriv 3 U x₀) * y₀ ^ 3 := by
  have hlin (c d ε : ℝ) : HasDerivAt (fun r ↦ c + r * d) d ε :=
    ((hasDerivAt_const ε c).add ((hasDerivAt_id' ε).mul_const d)).congr_deriv (by ring)
  have hd1 ε : HasDerivAt (fun r ↦ -(y₀ * deriv U (x₀ + r * y₀)) + m * y' * (x' + r * y'))
      (-(y₀ ^ 2 * iteratedDeriv 2 U (x₀ + ε * y₀)) + m * y' ^ 2) ε := by
    have hu2 : HasDerivAt (deriv U) (iteratedDeriv 2 U (x₀ + ε * y₀)) (x₀ + ε * y₀) := by
      simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_succ 1
        (hU.differentiable_iteratedDeriv 1 (by norm_num) (x₀ + ε * y₀))
    exact (((hu2.comp ε (hlin x₀ y₀ ε)).const_mul y₀).neg.add
      ((hlin x' y' ε).const_mul (m * y'))).congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun r ↦ -(y₀ * deriv U (x₀ + r * y₀)) + m * y' * (x' + r * y')) = fun ε ↦
      -(y₀ ^ 2 * iteratedDeriv 2 U (x₀ + ε * y₀)) + m * y' ^ 2 from funext fun ε ↦ (hd1 ε).deriv]
  have hu3 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x₀) (x₀ + (0 : ℝ) * y₀) := by
    rw [zero_mul, add_zero]
    exact hasDerivAt_iteratedDeriv_succ 2 (hU.differentiable_iteratedDeriv 2 (by norm_num) x₀)
  exact ((((hu3.comp (0 : ℝ) (hlin x₀ y₀ 0)).const_mul (y₀ ^ 2)).neg.add
    (hasDerivAt_const (0 : ℝ) (m * y' ^ 2))).congr_deriv (by ring)).deriv

section
open InnerProductSpace
/-- Component evaluations for `L(t, q, v, S) = (1/2) m v² - U(t, q) + g(t) S`. -/
theorem paperParam_potentialDamping_1D (m : ℝ) (U : ℝ → ℝ → ℝ) (g x y : ℝ → ℝ) (tf : ℝ)
    (S : ℝ → ℝ → ℝ) (τ : ℝ) (hUτ : ContDiff ℝ 3 (U τ)) :
    (∀ ε, paperParamB (herglotzPotentialDampingLagrangian m U g) x y tf S ε τ = g τ) ∧
    deriv (fun ε ↦ paperParamB (herglotzPotentialDampingLagrangian m U g) x y tf S ε τ) 0 = 0 ∧
    iteratedDeriv 2
      (fun ε ↦ paperParamB (herglotzPotentialDampingLagrangian m U g) x y tf S ε τ) 0 = 0 ∧
    iteratedDeriv 2
      (fun ε ↦ paperParamATilde (herglotzPotentialDampingLagrangian m U g) x y tf S ε τ) 0 =
      -(iteratedDeriv 3 (U τ) (x τ)) * y τ ^ 3 := by
  let L := herglotzPotentialDampingLagrangian m U g
  have hB ε : paperParamB L x y tf S ε τ = g τ := by
    rw [paperParamB_apply, herglotzDerivS_def]
    simp_rw [L, herglotzPotentialDampingLagrangian_def]
    exact (((hasDerivAt_const (S ε τ) ((1 / 2 : ℝ) * m * (derivWithin x (Icc 0 tf) τ +
      ε • derivWithin y (Icc 0 tf) τ) ^ 2 - U τ (x τ + ε • y τ))).add
      ((hasDerivAt_id' (S ε τ)).const_mul (g τ))).congr_deriv (by ring)).deriv
  have hB_fun : (fun ε ↦ paperParamB L x y tf S ε τ) = fun _ ↦ g τ := funext hB
  let x' := derivWithin x (Icc 0 tf) τ; let y' := derivWithin y (Icc 0 tf) τ
  have hA_eq : (fun ε ↦ paperParamATilde L x y tf S ε τ) =
      fun ε ↦ -(y τ * deriv (U τ) (x τ + ε * y τ)) + m * y' * (x' + ε * y') := by
    ext ε; rw [paperParamATilde_apply, herglotzGradQ_def, herglotzGradV_def, inner_gradient_left,
      inner_gradient_left, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv]
    have hdq : HasDerivAt (fun q ↦ (1 / 2 : ℝ) * m * (x' + ε * y') ^ 2 - U τ q + g τ * S ε τ)
        (-deriv (U τ) (x τ + ε * y τ)) (x τ + ε * y τ) := (((hasDerivAt_const _ _).sub
      (hUτ.differentiable (by norm_num) (x τ + ε * y τ)).hasDerivAt).add
      (hasDerivAt_const _ _)).congr_deriv (by ring)
    have hdv : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * m * v ^ 2 - U τ (x τ + ε * y τ) + g τ * S ε τ)
        (m * (x' + ε * y')) (x' + ε * y') := (((((hasDerivAt_id' (x' + ε * y')).pow 2).const_mul
      ((1 / 2 : ℝ) * m)).sub (hasDerivAt_const _ _) |>.add (hasDerivAt_const _ _)).congr_deriv
      (by ring))
    simp only [L, herglotzPotentialDampingLagrangian_def, smul_eq_mul, x', y'] at hdq hdv ⊢
    rw [hdq.deriv, hdv.deriv]; ring
  exact ⟨hB, by rw [hB_fun, deriv_const], by rw [hB_fun]; simp [iteratedDeriv_const],
    hA_eq ▸ potentialDamping_atilde_snd_deriv hUτ m (x τ) (y τ) x' y'⟩

/-- Explicit 1D potential-damping third-variation integral formula on `[0, tf]`. -/
theorem paperThirdVar_potentialDamping_1D (m : ℝ) {U : ℝ → ℝ → ℝ} (g x y : ℝ → ℝ) {tf : ℝ}
    (htf : 0 ≤ tf) (S₀ : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (hU : ∀ τ ∈ Icc 0 tf, ContDiff ℝ 3 (U τ)) :
    paperThirdVar (herglotzPotentialDampingLagrangian m U g) x y tf S₀ S tf =
      -Real.exp (∫ s in (0 : ℝ)..tf, g s) * ∫ τ in (0 : ℝ)..tf,
        iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 * Real.exp (-(∫ s in (0 : ℝ)..τ, g s)) := by
  have hB0 (t : ℝ) (ht : t ∈ Icc 0 tf) : (∫ s in (0 : ℝ)..t,
      paperParamB (herglotzPotentialDampingLagrangian m U g) x y tf S 0 s) =
      ∫ s in (0 : ℝ)..t, g s := intervalIntegral.integral_congr fun s hs ↦
    (paperParam_potentialDamping_1D m U g x y tf S s
      (hU s (Icc_subset_Icc_right ht.2 (by simpa [uIcc_of_le ht.1] using hs)))).1 0
  rw [paperThirdVar_apply, hB0 tf (right_mem_Icc.2 htf), neg_mul, ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc 0 tf := by simpa [uIcc_of_le htf] using hτ
  obtain ⟨_, hdB1, hdB2, hdA2⟩ := paperParam_potentialDamping_1D m U g x y tf S τ (hU τ hτ')
  rw [hB0 τ hτ', hdA2, hdB1, hdB2]; ring
end
end HerglotzThirdVariation

end Papers.arxiv_2205_10318
