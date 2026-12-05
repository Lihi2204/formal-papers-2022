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

public import Papers.arxiv_2205_10318.Defs
public import Papers.arxiv_2205_10318.KineticFoci

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2205_10318.Variations
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section III Counterexamples, Appendix B Sign Check & Potential-Damping Action Difference

Counterexamples for Section III and Appendix B, together with
the potential-damping cubic action-difference theorems of Joseph Ryan, *"When action is not
least for systems with
action-dependent Lagrangians"* (`arXiv:2205.10318`), proved under standard Lean axioms:

* **Section III & Appendix B counterexamples**:
  * `counterexampleSec3_positionOnly_ne`: closed-form 1D `C^∞` Herglotz system
    `L = (1/2) v² - q² - 2 S + v S` on `[0, π]` at `(x₀ = 0, S₀ = 0)` refuting the un-repaired
    position-only formulas `\label{eq:delta^2S_diff}` (lines 416–420) and `\label{eq:S1-S0=full}`
    (lines 439–445).
  * `appendixB_outerSign_counterexample`: closed-form 1D `C^∞` system `L = (1/2) v² - S` on
    `[0, 1]` refuting the outer `-∫ B` sign typo in Appendix B (line 846).
* **Potential-damping specialization**:
  `potentialDamping_paperFullSecondVarDiffLead_eq`, `potentialDamping_actionDiff_simplified`,
  `potentialDamping_actionDiff_cubic_sign`, and `potentialDamping_actionDiff_conservative`.

## Main declarations

* `Papers.arxiv_2205_10318.counterexampleSec3Lagrangian`,
  `Papers.arxiv_2205_10318.counterexampleSec3Variation`,
  `Papers.arxiv_2205_10318.counterexampleSec3_positionOnly_ne`.
* `Papers.arxiv_2205_10318.appendixBLagrangian`,
  `Papers.arxiv_2205_10318.appendixBVariation`,
  `Papers.arxiv_2205_10318.appendixB_outerSign_counterexample`.
* `Papers.arxiv_2205_10318.potentialDamping_paperFullSecondVarDiffLead_eq`,
  `Papers.arxiv_2205_10318.potentialDamping_actionDiff_simplified`,
  `Papers.arxiv_2205_10318.potentialDamping_actionDiff_cubic_sign`,
  `Papers.arxiv_2205_10318.potentialDamping_actionDiff_conservative`.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`), lines
416–466 and 846.

## Formalization notes

* `\label{eq:delta^2S_diff}` (lines 416–420) and `\label{eq:S1-S0=full}` (lines 439–445) omit
  velocity and action derivatives of `2 Ω` and `B` (`counterexampleSec3_positionOnly_ne`).
* Appendix B (line 846) writes `e^{-∫ B^{(0)}}` instead of `e^{+∫ B^{(0)}}`
  (`appendixB_outerSign_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Section III Position-Only and Appendix B Counterexamples -/

section Counterexamples

/-- Smooth 1D Herglotz Lagrangian `L(t, q, v, S) = (1/2) v² - q² - 2 S + v S` separating
`paperFullSecondVarDiffLead` from `paperPosOnlySecondVarDiffLead`. -/
def counterexampleSec3Lagrangian (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.1 ^ 2 - 2 * z.2.2.2 + z.2.2.1 * z.2.2.2

/-- Definitional unfolding of `counterexampleSec3Lagrangian`. -/
theorem counterexampleSec3Lagrangian_def :
    counterexampleSec3Lagrangian = fun z ↦
      (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.1 ^ 2 - 2 * z.2.2.2 + z.2.2.1 * z.2.2.2 := by rfl

@[simp, grind =] theorem counterexampleSec3Lagrangian_apply (z : ℝ × ℝ × ℝ × ℝ) :
    counterexampleSec3Lagrangian z =
      (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.1 ^ 2 - 2 * z.2.2.2 + z.2.2.1 * z.2.2.2 := by rfl

/-- Damped Jacobi zero-mode variation `y(t) = exp(-t) sin t` on `[0, π]`. -/
def counterexampleSec3Variation (t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sin t

/-- Definitional unfolding of `counterexampleSec3Variation`. -/
theorem counterexampleSec3Variation_def :
    counterexampleSec3Variation = fun t ↦ Real.exp (-t) * Real.sin t := by rfl

@[simp, grind =] theorem counterexampleSec3Variation_apply (t : ℝ) :
    counterexampleSec3Variation t = Real.exp (-t) * Real.sin t := by rfl

private lemma sec3_derivS (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzDerivS counterexampleSec3Lagrangian z = -2 + z.2.2.1 := by
  rw [herglotzDerivS_def]; simp_rw [counterexampleSec3Lagrangian_apply]
  have hd : HasDerivAt (fun s : ℝ ↦
      (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.1 ^ 2 - 2 * s + z.2.2.1 * s) (-2 + z.2.2.1) z.2.2.2 :=
    ((((hasDerivAt_const z.2.2.2 _).sub ((hasDerivAt_id' z.2.2.2).const_mul 2)).add
      ((hasDerivAt_id' z.2.2.2).const_mul z.2.2.1)).congr_deriv (by ring))
  exact hd.deriv

private lemma sec3_gradV (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradV counterexampleSec3Lagrangian z = z.2.2.1 + z.2.2.2 := by
  rw [herglotzGradV_def, gradient_eq_deriv']; simp_rw [counterexampleSec3Lagrangian_apply]
  have hd : HasDerivAt (fun v : ℝ ↦
      (1 / 2 : ℝ) * v ^ 2 - z.2.1 ^ 2 - 2 * z.2.2.2 + v * z.2.2.2) (z.2.2.1 + z.2.2.2)
      z.2.2.1 :=
    ((((((hasDerivAt_pow 2 z.2.2.1).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).add ((hasDerivAt_id' z.2.2.1).mul_const z.2.2.2)).congr_deriv
      (by push_cast; ring))
  exact hd.deriv

private lemma sec3_gradQ (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradQ counterexampleSec3Lagrangian z = -2 * z.2.1 := by
  rw [herglotzGradQ_def, gradient_eq_deriv']; simp_rw [counterexampleSec3Lagrangian_apply]
  have hd : HasDerivAt (fun q : ℝ ↦
      (1 / 2 : ℝ) * z.2.2.1 ^ 2 - q ^ 2 - 2 * z.2.2.2 + z.2.2.1 * z.2.2.2) (-2 * z.2.1)
      z.2.1 :=
    ((((hasDerivAt_const z.2.1 _).sub (hasDerivAt_pow 2 z.2.1)).sub (hasDerivAt_const _ _)).add
      (hasDerivAt_const _ _)).congr_deriv (by push_cast; ring)
  exact hd.deriv

private lemma sec3_secondary (z : ℝ × ℝ × ℝ × ℝ) (u w : ℝ) :
    herglotzSecondaryLagrangian counterexampleSec3Lagrangian z u w =
      w ^ 2 + 2 * (z.2.2.1 + z.2.2.2) * u * w - 2 * u ^ 2 := by
  have hdv (q v₀ s : ℝ) :
      deriv (fun v ↦ counterexampleSec3Lagrangian (z.1, q, v, s)) v₀ = v₀ + s := by
    simp_rw [counterexampleSec3Lagrangian_apply]
    have h : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 - q ^ 2 - 2 * s + v * s)
        (v₀ + s) v₀ :=
      (((((hasDerivAt_pow 2 v₀).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_const _ _)).sub
        (hasDerivAt_const _ _)).add ((hasDerivAt_id' v₀).mul_const s)).congr_deriv (by simp)
    exact h.deriv
  have hP : herglotzP counterexampleSec3Lagrangian z w w = w ^ 2 := by
    rw [herglotzP_def, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
    have hd1 : deriv (fun v : ℝ ↦ counterexampleSec3Lagrangian (z.1, z.2.1, v, z.2.2.2)) =
        fun v ↦ v + z.2.2.2 := funext fun v ↦ hdv z.2.1 v z.2.2.2
    have hd2 : iteratedDeriv 2 (fun v : ℝ ↦
        counterexampleSec3Lagrangian (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 = 1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((hasDerivAt_id' z.2.2.1).add (hasDerivAt_const z.2.2.1 z.2.2.2)).congr_deriv
        (by ring)).deriv
    rw [hd2, smul_eq_mul]; ring
  have hL : ContDiff ℝ 2 counterexampleSec3Lagrangian := by
    rw [counterexampleSec3Lagrangian_def]; fun_prop
  have hQ : herglotzQ counterexampleSec3Lagrangian z u w = (z.2.2.1 + z.2.2.2) * u * w := by
    rw [herglotzQ_eq_1D hL]
    have hqv : (fun q ↦ deriv (fun v ↦ counterexampleSec3Lagrangian (z.1, q, v, z.2.2.2))
        z.2.2.1) = fun _ ↦ z.2.2.1 + z.2.2.2 := funext fun q ↦ hdv q z.2.2.1 z.2.2.2
    have hsv : (fun s ↦ deriv (fun v ↦ counterexampleSec3Lagrangian (z.1, z.2.1, v, s))
        z.2.2.1) = fun s ↦ z.2.2.1 + s := funext fun s ↦ hdv z.2.1 z.2.2.1 s
    have hds : deriv (fun s ↦ z.2.2.1 + s) z.2.2.2 = 1 :=
      (((hasDerivAt_const z.2.2.2 z.2.2.1).add (hasDerivAt_id' z.2.2.2)).congr_deriv
        (zero_add 1)).deriv
    rw [hqv, hsv, deriv_const, zero_add, hdv z.2.1 z.2.2.1 z.2.2.2, hds, one_mul]
  have hR0 : herglotzR0 counterexampleSec3Lagrangian z u u = -2 * u ^ 2 := by
    have hBq : (fun q' ↦ herglotzDerivS counterexampleSec3Lagrangian
        (z.1, q', z.2.2.1, z.2.2.2)) = Function.const ℝ (-2 + z.2.2.1) :=
      funext fun _ ↦ sec3_derivS _
    have hBs : (fun s' ↦ herglotzDerivS counterexampleSec3Lagrangian
        (z.1, z.2.1, z.2.2.1, s')) = fun _ ↦ -2 + z.2.2.1 :=
      funext fun _ ↦ sec3_derivS _
    have hR0_clm : herglotzR0 counterexampleSec3Lagrangian z = fderiv ℝ (fderiv ℝ
        (fun q' ↦ counterexampleSec3Lagrangian (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 :=
      ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        rw [herglotzR0_def]; dsimp only; rw [hBq, hBs, fderiv_const, deriv_const]; simp
    have hd1 : deriv (fun q' : ℝ ↦ counterexampleSec3Lagrangian (z.1, q', z.2.2.1, z.2.2.2)) =
        fun q' ↦ -2 * q' := funext fun q' ↦ by
      simp_rw [counterexampleSec3Lagrangian_apply]
      have h : HasDerivAt (fun q' : ℝ ↦
          (1 / 2 : ℝ) * z.2.2.1 ^ 2 - q' ^ 2 - 2 * z.2.2.2 + z.2.2.1 * z.2.2.2)
          (-2 * q') q' :=
        ((((hasDerivAt_const q' _).sub (hasDerivAt_pow 2 q')).sub
          (hasDerivAt_const _ _)).add (hasDerivAt_const _ _)).congr_deriv (by simp)
      exact h.deriv
    rw [hR0_clm, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
      iteratedDeriv_one, hd1,
      (((hasDerivAt_id' z.2.1).const_mul (-2 : ℝ)).congr_deriv (mul_one _)).deriv, smul_eq_mul]
    ring
  rw [herglotzSecondaryLagrangian_def, hP, hQ, hR0]; ring

private lemma sec3_hasDerivAt_S_zero {δ : ℝ} {S : ℝ → ℝ → ℝ} (hδ : 0 < δ) (hS0 : S 0 = (0 : ℝ → ℝ))
    (hS_sol : ∀ r ∈ Ioo (-δ) δ,
      IsPaperHerglotzAction counterexampleSec3Lagrangian (fun τ ↦ r • counterexampleSec3Variation τ)
        Real.pi 0 (S r))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) Real.pi) :
    HasDerivAt (fun r ↦ S r τ) 0 0 := by
  let y := counterexampleSec3Variation
  let y' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.cos t - Real.sin t)
  have hy_eq : y = fun t ↦ Real.exp (-t) * Real.sin t := funext counterexampleSec3Variation_apply
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hu := uniqueDiffOn_Icc hpi
  have hy_d : ∀ t : ℝ, HasDerivAt y (y' t) t := fun t ↦
    (((hasDerivAt_id' t).neg.exp).mul (Real.hasDerivAt_sin t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [y']; ring)
  have hS_bound : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      S r t = r ^ 2 * Real.exp (-(2 * t - r * y t)) * ∫ s in (0 : ℝ)..t,
        Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2) := by
    intro r hr t ht
    obtain ⟨h0, hcont, hderiv⟩ :=
      isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 (hS_sol r hr))
    let ψ : ℝ → ℝ := fun s ↦ 2 * s - r * y s
    let G : ℝ → ℝ := fun s ↦ Real.exp (ψ s) * S r s
    have hψ_d : ∀ s : ℝ, HasDerivAt ψ (2 - r * y' s) s := fun s ↦
      (((hasDerivAt_id' s).const_mul 2).sub ((hy_d s).const_mul r)).congr_deriv (by ring)
    have hG_d : ∀ s ∈ Icc (0 : ℝ) Real.pi, HasDerivWithinAt G
        (r ^ 2 * (Real.exp (ψ s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2))) (Icc 0 Real.pi) s := by
      intro s hs
      have hdy : derivWithin (fun u ↦ r • y u) (Icc 0 Real.pi) s = r * y' s :=
        (((hy_d s).const_mul r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          simp [smul_eq_mul])).hasDerivWithinAt.derivWithin (hu s hs)
      have hs_d := hderiv s hs
      rw [counterexampleSec3Lagrangian_apply, hdy, smul_eq_mul] at hs_d
      refine ((((hψ_d s).exp.hasDerivWithinAt).mul hs_d).congr_deriv ?_)
      simp only [ψ]; ring
    have hG_cont : ContinuousOn G (Icc 0 Real.pi) :=
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (by rw [hy_eq]; fun_prop)))).continuousOn).mul hcont
    have hg_cont : Continuous (fun s : ℝ ↦
        r ^ 2 * (Real.exp (ψ s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2))) := by
      dsimp [ψ, y']; rw [hy_eq]; fun_prop
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hG_cont.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        have hs' : s ∈ Ioo 0 Real.pi := ⟨hs.1, hs.2.trans_le ht.2⟩
        (hG_d s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2))
      (hg_cont.intervalIntegrable 0 t)
    simp only [G, h0, mul_zero, sub_zero] at hsub
    have heq := congrArg (fun u ↦ Real.exp (-(ψ t)) * u) hsub.symm
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      intervalIntegral.integral_const_mul] at heq
    rw [heq]; ring
  let δ₁ := min δ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
  have hbd : ∃ M ≥ 0, ∀ r ∈ Ioo (-δ₁) δ₁, |S r τ| ≤ M * r ^ 2 := by
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(2 * τ - p.1 * y τ)) *
      Real.exp (2 * p.2 - p.1 * y p.2) * ((1 / 2 : ℝ) * y' p.2 ^ 2 - y p.2 ^ 2)
    have hF_c : Continuous F := by dsimp [F, y']; rw [hy_eq]; fun_prop
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi)).bddAbove_image hF_c.continuousOn.norm
    refine ⟨max (Real.pi * K) 0, le_max_right _ _, fun r hr ↦ ?_⟩
    have hr_oo : r ∈ Ioo (-δ) δ :=
      ⟨by linarith [hr.1, min_le_left δ 1], by linarith [hr.2, min_le_left δ 1]⟩
    have hr_1 : r ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hr.1, min_le_right δ 1], by linarith [hr.2, min_le_right δ 1]⟩
    have hS_τ := hS_bound r hr_oo τ hτ
    have hint_le : |∫ s in (0 : ℝ)..τ, Real.exp (-(2 * τ - r * y τ)) *
        (Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2))| ≤
        K * |τ - 0| := by
      have hint0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
        (f := fun s ↦ Real.exp (-(2 * τ - r * y τ)) *
          (Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2))) (C := K)
        fun s hs ↦ by
          have hs_icc : s ∈ Icc (0 : ℝ) Real.pi :=
            Icc_subset_Icc_right hτ.2 (Ioc_subset_Icc_self (uIoc_of_le hτ.1 ▸ hs))
          simpa only [F, mul_assoc] using
            hK (mem_image_of_mem (fun p : ℝ × ℝ ↦ ‖F p‖) (mk_mem_prod hr_1 hs_icc))
      rwa [Real.norm_eq_abs] at hint0
    rw [hS_τ, show r ^ 2 * Real.exp (-(2 * τ - r * y τ)) * ∫ s in (0 : ℝ)..τ,
        Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2) =
        r ^ 2 * ∫ s in (0 : ℝ)..τ, Real.exp (-(2 * τ - r * y τ)) *
          (Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2)) by
        rw [intervalIntegral.integral_const_mul]; ring, abs_mul, abs_pow, sq_abs]
    have hK_nn : 0 ≤ K := by
      have h0_mem : (0, (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi :=
        ⟨⟨by norm_num, by norm_num⟩, left_mem_Icc.2 hpi.le⟩
      exact (norm_nonneg (F (0, 0))).trans (hK (mem_image_of_mem (fun p ↦ ‖F p‖) h0_mem))
    have hτ_le : |τ - 0| ≤ Real.pi := by rw [sub_zero, abs_of_nonneg hτ.1]; exact hτ.2
    have h1 : r ^ 2 * |∫ s in (0 : ℝ)..τ, Real.exp (-(2 * τ - r * y τ)) *
        (Real.exp (2 * s - r * y s) * ((1 / 2 : ℝ) * y' s ^ 2 - y s ^ 2))| ≤
        r ^ 2 * (Real.pi * K) := by
      refine mul_le_mul_of_nonneg_left (hint_le.trans ?_) (sq_nonneg _)
      nlinarith
    exact h1.trans (by
      rw [mul_comm (r ^ 2) _]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨M, hM_nn, hM⟩ := hbd
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  have hS0_eq : S 0 τ = 0 := by rw [hS0]; rfl
  intro c hc
  let δ₂ := min δ₁ (c / (M + 1))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (div_pos hc (by linarith))
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ₂) hδ₂] with r hr
  have hr₁ : r ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hr.1, min_le_left δ₁ (c / (M + 1))],
    by linarith [hr.2, min_le_left δ₁ (c / (M + 1))]⟩
  have hrc : |r| ≤ c / (M + 1) := (abs_lt.2 ⟨by linarith [hr.1, min_le_right δ₁ (c / (M + 1))],
    by linarith [hr.2, min_le_right δ₁ (c / (M + 1))]⟩).le
  simp only [hS0_eq, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
  have hMr : M * |r| ≤ c := by
    have h1 : M * |r| ≤ (M + 1) * |r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg r)
    have h2 : (M + 1) * |r| ≤ (M + 1) * (c / (M + 1)) :=
      mul_le_mul_of_nonneg_left hrc (by linarith)
    have hm1 : M + 1 ≠ 0 := by linarith
    exact (h1.trans h2).trans_eq (by field_simp [hm1])
  calc |S r τ| ≤ M * r ^ 2 := hM r hr₁
    _ = (M * |r|) * |r| := by rw [← sq_abs]; ring
    _ ≤ c * |r| := mul_le_mul_of_nonneg_right hMr (abs_nonneg r)

/-- **Section III position-only counterexample** refuting eqs. `\label{eq:delta^2S_diff}` (lines
416–420) and `\label{eq:S1-S0=full}` (lines 439–445): on `[0, π]`, for `L = (1/2) v² - q² - 2 S +
v S`, `x₀ = 0`, `S₀ = 0`, and `y(t) = exp(-t) sin t`, the path `x₀` is a stationary Herglotz
extremal with `paperSecondVar L x₀ S₀ y π = 0` and `paperPosOnlySecondVarDiffLead L x₀ y π S₀ = 0`,
whereas for every Herglotz action family `S` near `r = 0` (and in particular for the canonical
family from `paperSecondVar_diff_eq_full`), `0 < paperFullSecondVarDiffLead L x₀ y π S₀ S`. -/
theorem counterexampleSec3_positionOnly_ne :
    let L := counterexampleSec3Lagrangian
    let x₀ : ℝ → ℝ := 0
    let S₀ : ℝ → ℝ := 0
    let y := counterexampleSec3Variation
    ContDiff ℝ ∞ L ∧
    IsPaperHerglotzAction L x₀ Real.pi 0 S₀ ∧
    ContDiffOn ℝ 1 (fun t ↦ herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t))
      (Icc 0 Real.pi) ∧
    (∀ t ∈ Icc (0 : ℝ) Real.pi,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x₀ τ, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ))
        (Icc 0 Real.pi) t =
      herglotzGradQ L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) +
        herglotzDerivS L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) •
          herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t)) ∧
    ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ y Real.pi = 0 ∧
    paperSecondVar L x₀ S₀ y Real.pi = 0 ∧
    paperPosOnlySecondVarDiffLead L x₀ y Real.pi S₀ = 0 ∧
    (∀ {δ : ℝ} {S : ℝ → ℝ → ℝ}, 0 < δ → S 0 = S₀ →
      (∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ x₀ τ + r • y τ) Real.pi 0 (S r)) →
      0 < paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ∧
        paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ≠
          paperPosOnlySecondVarDiffLead L x₀ y Real.pi S₀) ∧
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x₀ t + ε • y t) Real.pi 0 (S ε)) ∧
      (∀ t ∈ Icc (0 : ℝ) Real.pi, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      0 < paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ∧
      paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ≠
        paperPosOnlySecondVarDiffLead L x₀ y Real.pi S₀ := by
  intro L x₀ S₀ y
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hu := uniqueDiffOn_Icc hpi
  have hL_cd : ContDiff ℝ ∞ L := by
    dsimp only [L]; rw [counterexampleSec3Lagrangian_def]; fun_prop
  have hy_cd : ContDiff ℝ ∞ y := by
    dsimp only [y]; rw [counterexampleSec3Variation_def]; fun_prop
  have hy0 : y 0 = 0 := by simp [y]
  have hypi : y Real.pi = 0 := by simp [y]
  have hx₀' : ∀ t, derivWithin x₀ (Icc 0 Real.pi) t = 0 := fun t ↦ by simp [x₀]
  have hz₀ : ∀ τ, (τ, x₀ τ, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ) = (τ, 0, 0, 0) :=
    fun τ ↦ by simp [x₀, S₀]
  have hsol₀ : IsPaperHerglotzAction L x₀ Real.pi 0 S₀ := by
    rw [isPaperHerglotzAction_iff, isHerglotzActionSolOn_iff]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [show L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) = 0 by
      simp [x₀, S₀, hx₀', L, counterexampleSec3Lagrangian_def] ]
    exact (hasDerivWithinAt_const t (Icc (0 : ℝ) Real.pi) (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl
  have hgv₀ : (fun t ↦ herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t)) = 0 :=
    funext fun t ↦ by dsimp only [L]; rw [hz₀, sec3_gradV]; simp
  have hEL₀ : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x₀ τ, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ))
        (Icc 0 Real.pi) t =
      herglotzGradQ L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) +
        herglotzDerivS L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) •
          herglotzGradV L (t, x₀ t, derivWithin x₀ (Icc 0 Real.pi) t, S₀ t) := fun t _ ↦ by
    rw [hgv₀]; dsimp only [L]; rw [hz₀, sec3_gradQ, sec3_gradV]; simp
  let y' : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.cos t - Real.sin t)
  have hy_d : ∀ t : ℝ, HasDerivAt y (y' t) t := fun t ↦
    (((hasDerivAt_id' t).neg.exp).mul (Real.hasDerivAt_sin t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [y']; ring)
  have hy'_eq : ∀ τ ∈ Icc (0 : ℝ) Real.pi, derivWithin y (Icc 0 Real.pi) τ = y' τ := fun τ hτ ↦
    (hy_d τ).hasDerivWithinAt.derivWithin (hu τ hτ)
  have hB₀ : ∀ s, herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s) = -2 :=
    fun s ↦ by dsimp only [L]; rw [hz₀, sec3_derivS]; ring
  have hB_int : ∀ u, (∫ s in (0 : ℝ)..u,
      herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)) = -2 * u := fun u ↦ by
    simp [hB₀, mul_comm]
  have hsec0 : paperSecondVar L x₀ S₀ y Real.pi = 0 := by
    rw [paperSecondVar_apply, herglotzSecondVar_def]
    have hcongr : (∫ τ in (0 : ℝ)..Real.pi,
        herglotzSecondaryLagrangian L (τ, x₀ τ, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ)
          (y τ) (derivWithin y (Icc 0 Real.pi) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ,
          herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)))) =
        ∫ τ in (0 : ℝ)..Real.pi, (Real.cos (2 * τ) - Real.sin (2 * τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc (0 : ℝ) Real.pi := uIcc_of_le hpi.le ▸ hτ
      dsimp only [L]
      rw [hz₀, sec3_secondary, hy'_eq τ hτ', hB_int, show -( -2 * τ) = 2 * τ by ring]
      have hexp : Real.exp (-τ) ^ 2 * Real.exp (2 * τ) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, show -τ + -τ + 2 * τ = 0 by ring, Real.exp_zero]
      rw [Real.cos_two_mul', Real.sin_two_mul]
      simp only [y, y', counterexampleSec3Variation_apply, add_zero]
      linear_combination ((Real.cos τ - Real.sin τ) ^ 2 - 2 * Real.sin τ ^ 2) * hexp
    have hanti : ∀ τ : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (Real.sin (2 * s) + Real.cos (2 * s)))
        (Real.cos (2 * τ) - Real.sin (2 * τ)) τ := fun τ ↦
      ((((((hasDerivAt_id' τ).const_mul 2).sin).add
        (((hasDerivAt_id' τ).const_mul 2).cos)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring))
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hanti τ)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
    simp [show Real.sin (2 * Real.pi) = 0 by exact_mod_cast Real.sin_nat_mul_pi 2]
  have hpos_only : paperPosOnlySecondVarDiffLead L x₀ y Real.pi S₀ = 0 := by
    have hO : ∀ τ, deriv (fun q ↦ herglotzSecondaryLagrangian L
        (τ, q, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ) (y τ)
        (derivWithin y (Icc 0 Real.pi) τ)) (x₀ τ) = 0 := fun τ ↦ by
      have hfn : (fun q ↦ herglotzSecondaryLagrangian L
          (τ, q, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ) (y τ)
          (derivWithin y (Icc 0 Real.pi) τ)) =
          fun _ ↦ derivWithin y (Icc 0 Real.pi) τ ^ 2 - 2 * y τ ^ 2 :=
        funext fun q ↦ by
          dsimp only [L]; rw [sec3_secondary]; simp [hx₀', S₀]
      rw [hfn, deriv_const]
    have hB : ∀ s, deriv (fun q ↦ herglotzDerivS L
        (s, q, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)) (x₀ s) = 0 := fun s ↦ by
      have hfn : (fun q ↦ herglotzDerivS L (s, q, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)) =
          fun _ ↦ (-2 : ℝ) :=
        funext fun q ↦ by dsimp only [L]; rw [sec3_derivS]; simp [hx₀']
      rw [hfn, deriv_const]
    rw [paperPosOnlySecondVarDiffLead_apply]
    simp [hO, hB]
  have hfull : ∀ {δ : ℝ} {S : ℝ → ℝ → ℝ}, 0 < δ → S 0 = S₀ →
      (∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ x₀ τ + r • y τ) Real.pi 0 (S r)) →
      0 < paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ∧
        paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S ≠
          paperPosOnlySecondVarDiffLead L x₀ y Real.pi S₀ := by
    intro δ S hδ hS0 hS_sol
    have hS_sol' : ∀ r ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun τ ↦ r • y τ) Real.pi 0 (S r) :=
      fun r hr ↦ by simpa only [x₀, Pi.zero_apply, zero_add] using hS_sol r hr
    have hB_eq : ∀ τ ∈ Icc (0 : ℝ) Real.pi, paperBDeriv L x₀ y Real.pi S τ = y' τ := fun τ hτ ↦ by
      rw [paperBDeriv_apply]
      have hfn : (fun r ↦ paperParamB L x₀ y Real.pi S r τ) = fun r ↦ -2 + r * y' τ :=
        funext fun r ↦ by
          rw [paperParamB_apply]; dsimp only [L]; rw [sec3_derivS]
          simp [x₀, hx₀', hy'_eq τ hτ, smul_eq_mul]
      rw [hfn]
      exact (((hasDerivAt_const (0 : ℝ) (-2 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (y' τ))
        ).congr_deriv (by ring)).deriv
    have hB_int_eq : ∀ u ∈ Icc (0 : ℝ) Real.pi,
        (∫ s in (0 : ℝ)..u, paperBDeriv L x₀ y Real.pi S s) = y u := fun u hu_icc ↦ by
      rw [intervalIntegral.integral_congr fun s hs ↦
        hB_eq s (Icc_subset_Icc_right hu_icc.2 (uIcc_of_le hu_icc.1 ▸ hs)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_d s)
          (Continuous.intervalIntegrable (by fun_prop) 0 u), hy0, sub_zero]
    have hO_eq : ∀ τ ∈ Icc (0 : ℝ) Real.pi,
        paperOmegaDeriv L x₀ y Real.pi S τ = 2 * y τ * y' τ ^ 2 := fun τ hτ ↦ by
      have hdS := sec3_hasDerivAt_S_zero hδ hS0 hS_sol' hτ
      have hL3 : ContDiff ℝ 3 L := hL_cd.of_le (by norm_num)
      rw [paperOmegaDeriv_eq_chain hL3 x₀ y Real.pi S hdS.differentiableAt, hdS.deriv, mul_zero,
        add_zero]
      have hO0 : fderiv ℝ (fun q ↦ herglotzSecondaryLagrangian L
          (τ, q, derivWithin x₀ (Icc 0 Real.pi) τ, S 0 τ) (y τ) (derivWithin y (Icc 0 Real.pi) τ))
          (x₀ τ) (y τ) = 0 := by
        have hfn : (fun q ↦ herglotzSecondaryLagrangian L
            (τ, q, derivWithin x₀ (Icc 0 Real.pi) τ, S 0 τ) (y τ)
            (derivWithin y (Icc 0 Real.pi) τ)) =
            Function.const ℝ (derivWithin y (Icc 0 Real.pi) τ ^ 2 - 2 * y τ ^ 2) :=
          funext fun q ↦ by
            dsimp only [L]; rw [sec3_secondary]; simp [hx₀', hS0, S₀]
        rw [hfn, fderiv_const]; simp
      have hdv : fderiv ℝ (fun v ↦ herglotzSecondaryLagrangian L (τ, x₀ τ, v, S 0 τ) (y τ)
          (derivWithin y (Icc 0 Real.pi) τ)) (derivWithin x₀ (Icc 0 Real.pi) τ)
          (derivWithin y (Icc 0 Real.pi) τ) = 2 * y τ * y' τ ^ 2 := by
        have hfn : (fun v ↦ herglotzSecondaryLagrangian L (τ, x₀ τ, v, S 0 τ) (y τ)
            (derivWithin y (Icc 0 Real.pi) τ)) = fun v ↦
            y' τ ^ 2 + 2 * (v + 0) * y τ * y' τ - 2 * y τ ^ 2 :=
          funext fun v ↦ by
            dsimp only [L]; rw [sec3_secondary]; simp [hS0, S₀, hy'_eq τ hτ]
        rw [hfn, hx₀', hy'_eq τ hτ, fderiv_eq_smul_deriv]
        have hd : HasDerivAt (fun v : ℝ ↦ y' τ ^ 2 + 2 * (v + 0) * y τ * y' τ - 2 * y τ ^ 2)
            (2 * y τ * y' τ) 0 :=
          (((((hasDerivAt_const 0 _).add (((((hasDerivAt_id' 0).add (hasDerivAt_const 0 0)
            ).const_mul 2).mul_const (y τ)).mul_const (y' τ))).sub (hasDerivAt_const 0 _))
            ).congr_deriv (by ring))
        rw [hd.deriv, smul_eq_mul]; ring
      rw [hO0, zero_add, hdv]
    have hlead_eq : paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S =
        Real.exp (-2 * Real.pi) * ∫ τ in (0 : ℝ)..Real.pi,
          Real.exp (-τ) * (Real.sin τ + (4 / 3 : ℝ) * Real.sin τ ^ 3) := by
      rw [paperFullSecondVarDiffLead_apply]; dsimp only
      have hpi_b : (∫ s in (0 : ℝ)..Real.pi, paperBDeriv L x₀ y Real.pi S s) = 0 :=
        (hB_int_eq Real.pi (right_mem_Icc.2 hpi.le)).trans hypi
      have hint_eq : (∫ τ in (0 : ℝ)..Real.pi,
          (paperOmegaDeriv L x₀ y Real.pi S τ -
            herglotzSecondaryLagrangian L (τ, x₀ τ, derivWithin x₀ (Icc 0 Real.pi) τ, S₀ τ)
              (y τ) (derivWithin y (Icc 0 Real.pi) τ) *
              ∫ s in (0 : ℝ)..τ, paperBDeriv L x₀ y Real.pi S s) *
            Real.exp (-(∫ s in (0 : ℝ)..τ,
              herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)))) =
          ∫ τ in (0 : ℝ)..Real.pi, (Real.exp (-τ) * (Real.sin τ + (4 / 3 : ℝ) * Real.sin τ ^ 3) -
            (-(2 / 3 : ℝ) * Real.exp (-τ) * Real.sin τ ^ 3 +
              2 * Real.exp (-τ) * Real.sin τ ^ 2 * Real.cos τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        have hτ' : τ ∈ Icc (0 : ℝ) Real.pi := uIcc_of_le hpi.le ▸ hτ
        rw [hO_eq τ hτ']; dsimp only [L]
        rw [hz₀, sec3_secondary, hy'_eq τ hτ', hB_int_eq τ hτ', hB_int, show -(-2 * τ) = 2 * τ by
          ring]
        have hexp : Real.exp (-τ) ^ 3 * Real.exp (2 * τ) = Real.exp (-τ) := by
          rw [show Real.exp (-τ) ^ 3 = Real.exp (-τ) * Real.exp (-τ) * Real.exp (-τ) by ring,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            show -τ + -τ + -τ + 2 * τ = -τ by ring]
        have hpyth := Real.sin_sq_add_cos_sq τ
        simp only [y, y', counterexampleSec3Variation_apply, add_zero]
        linear_combination (Real.sin τ * (Real.cos τ - Real.sin τ) ^ 2 + 2 * Real.sin τ ^ 3) *
          hexp + Real.exp (-τ) * Real.sin τ * hpyth
      have hderiv_zero : (∫ τ in (0 : ℝ)..Real.pi,
          (-(2 / 3 : ℝ) * Real.exp (-τ) * Real.sin τ ^ 3 +
            2 * Real.exp (-τ) * Real.sin τ ^ 2 * Real.cos τ)) = 0 := by
        have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ (2 / 3 : ℝ) * Real.exp (-s) * Real.sin s ^ 3)
            (-(2 / 3 : ℝ) * Real.exp (-τ) * Real.sin τ ^ 3 +
              2 * Real.exp (-τ) * Real.sin τ ^ 2 * Real.cos τ) τ := fun τ ↦ by
          have h0 := ((((hasDerivAt_id' τ).neg.exp).const_mul (2 / 3 : ℝ)).mul
            ((Real.hasDerivAt_sin τ).pow 3))
          refine h0.congr_deriv ?_; simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
          (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
        simp
      have hB_pi : (∫ s in (0 : ℝ)..Real.pi,
          herglotzDerivS L (s, x₀ s, derivWithin x₀ (Icc 0 Real.pi) s, S₀ s)) = -2 * Real.pi :=
        hB_int Real.pi
      rw [hB_pi, hpi_b, zero_mul, add_zero, hint_eq, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), hderiv_zero, sub_zero]
    have hpos_int : 0 < ∫ τ in (0 : ℝ)..Real.pi,
        Real.exp (-τ) * (Real.sin τ + (4 / 3 : ℝ) * Real.sin τ ^ 3) := by
      refine intervalIntegral.integral_pos hpi (Continuous.continuousOn (by fun_prop))
        (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (by
          have hs := Real.sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hτ)
          exact add_nonneg hs (mul_nonneg (by norm_num) (pow_nonneg hs 3))))
        ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, by
          simp only [Real.sin_pi_div_two, one_pow, mul_one]
          exact mul_pos (Real.exp_pos _) (by norm_num)⟩
    have hpos : 0 < paperFullSecondVarDiffLead L x₀ y Real.pi S₀ S :=
      hlead_eq ▸ mul_pos (Real.exp_pos _) hpos_int
    exact ⟨hpos, hpos_only.symm ▸ hpos.ne'⟩
  obtain ⟨δ, hδ, S, _, _, hS0, hS_sol, hS_cd, _⟩ :=
    paperSecondVar_diff_eq_full (hL_cd.of_le (by norm_num)) hpi
      (contDiffOn_const : ContDiffOn ℝ 2 x₀ (Icc 0 Real.pi))
      (hy_cd.of_le (by norm_num)).contDiffOn hy0 hypi hsol₀ hEL₀
  obtain ⟨hpos_ex, hne_ex⟩ := hfull hδ hS0 hS_sol
  exact ⟨hL_cd, hsol₀, hgv₀ ▸ contDiffOn_const, hEL₀, hy_cd, hy0, hypi, hsec0, hpos_only, hfull,
    δ, hδ, S, hS0, hS_sol, hS_cd, hpos_ex, hne_ex⟩

/-- Smooth 1D Herglotz Lagrangian `L(t, q, v, S) = (1/2) v² - S` for the Appendix B outer-sign
counterexample (`B = -1`). -/
def appendixBLagrangian (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.2.2

/-- Definitional unfolding of `appendixBLagrangian`. -/
theorem appendixBLagrangian_def :
    appendixBLagrangian = fun z ↦ (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.2.2 := by rfl

@[simp, grind =] theorem appendixBLagrangian_apply (z : ℝ × ℝ × ℝ × ℝ) :
    appendixBLagrangian z = (1 / 2 : ℝ) * z.2.2.1 ^ 2 - z.2.2.2 := by rfl

/-- Dirichlet variation `y(t) = t (1 - t)` on `[0, 1]`. -/
def appendixBVariation (t : ℝ) : ℝ :=
  t * (1 - t)

/-- Definitional unfolding of `appendixBVariation`. -/
theorem appendixBVariation_def : appendixBVariation = fun t ↦ t * (1 - t) := by rfl

@[simp, grind =] theorem appendixBVariation_apply (t : ℝ) :
    appendixBVariation t = t * (1 - t) := by rfl

/-- **Appendix B outer-sign counterexample** refuting line 846 (`e^{-∫ B^{(0)}}` vs `e^{+∫
B^{(0)}}`): on `[0, 1]` for `L = (1/2) v² - S`, `x₀ = 0`, `S₀ = 0`, and `y(t) = t (1 - t)`, the
true second variation `paperSecondVar L x₀ S₀ y 1 = exp(-1) * I` strictly differs from the
line-846 expression `exp(+1) * I`. -/
theorem appendixB_outerSign_counterexample :
    let L := appendixBLagrangian
    let x₀ : ℝ → ℝ := 0; let S₀ : ℝ → ℝ := 0; let y := appendixBVariation
    let z := fun τ ↦ (τ, x₀ τ, derivWithin x₀ (Icc 0 1) τ, S₀ τ)
    let B := fun τ ↦ herglotzDerivS L (z τ)
    let I := ∫ τ in (0 : ℝ)..1,
      herglotzSecondaryLagrangian L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s))
    ContDiff ℝ ∞ L ∧ IsPaperHerglotzAction L x₀ 1 0 S₀ ∧
    (∀ t, B t = -1) ∧ y 0 = 0 ∧ y 1 = 0 ∧ 0 < I ∧
    paperSecondVar L x₀ S₀ y 1 = Real.exp (-1) * I ∧
    paperSecondVar L x₀ S₀ y 1 < Real.exp (-(∫ s in (0 : ℝ)..1, B s)) * I ∧
    paperSecondVar L x₀ S₀ y 1 ≠ Real.exp (-(∫ s in (0 : ℝ)..1, B s)) * I := by
  intro L x₀ S₀ y z B I
  have hL_cd : ContDiff ℝ ∞ L := by dsimp only [L]; rw [appendixBLagrangian_def]; fun_prop
  have hsol₀ : IsPaperHerglotzAction L x₀ 1 0 S₀ := by
    rw [isPaperHerglotzAction_iff, isHerglotzActionSolOn_iff]
    refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [show L (t, x₀ t, derivWithin x₀ (Icc 0 1) t, S₀ t) = 0 by
      simp [x₀, S₀, L, appendixBLagrangian_def] ]
    exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl
  have hB_all : ∀ w, herglotzDerivS L w = -1 := fun w ↦ by
    rw [herglotzDerivS_def]; simp_rw [L, appendixBLagrangian_apply]
    exact (((hasDerivAt_const w.2.2.2 ((1 / 2 : ℝ) * w.2.2.1 ^ 2)).sub
      (hasDerivAt_id' w.2.2.2)).congr_deriv (by simp)).deriv
  have hB : ∀ t, B t = -1 := fun t ↦ hB_all (z t)
  have hy_d : ∀ t : ℝ, HasDerivAt y (1 - 2 * t) t := fun t ↦
    ((hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hu := uniqueDiffOn_Icc zero_lt_one
  have hsec_integrand : ∀ τ ∈ Icc (0 : ℝ) 1,
      herglotzSecondaryLagrangian L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ, B s)) = (1 - 2 * τ) ^ 2 * Real.exp τ := fun τ hτ ↦ by
    have hL_eq : L = herglotzPotentialDampingLagrangian 1 (fun _ _ ↦ 0) (fun _ ↦ -1) := by
      ext ⟨_, _, v, s⟩; simp [L, appendixBLagrangian_def, herglotzPotentialDampingLagrangian_def]
      ring
    have hP : herglotzP L (z τ) (derivWithin y (Icc 0 1) τ) (derivWithin y (Icc 0 1) τ) =
        (1 - 2 * τ) ^ 2 := by
      rw [hL_eq, herglotzP_potentialDamping_1D, (hy_d τ).hasDerivWithinAt.derivWithin (hu τ hτ)]
      ring
    have hQ : herglotzQ L (z τ) (y τ) (derivWithin y (Icc 0 1) τ) = 0 := by
      rw [hL_eq, herglotzQ_potentialDamping_1D contDiff_const]; simp
    have hR0 : herglotzR0 L (z τ) (y τ) (y τ) = 0 := by
      rw [herglotzR0_def]; dsimp only
      rw [show (fun q' ↦ herglotzDerivS L ((z τ).1, q', (z τ).2.2.1, (z τ).2.2.2)) =
          Function.const ℝ (-1 : ℝ) from funext fun _ ↦ hB_all _,
        show (fun s' ↦ herglotzDerivS L ((z τ).1, (z τ).2.1, (z τ).2.2.1, s')) = fun _ ↦ -1 from
          funext fun _ ↦ hB_all _,
        show (fun q' ↦ L ((z τ).1, q', (z τ).2.2.1, (z τ).2.2.2)) =
          Function.const ℝ ((1 / 2 : ℝ) * (z τ).2.2.1 ^ 2 - (z τ).2.2.2) from
          funext fun _ ↦ by simp [L, appendixBLagrangian_apply], fderiv_const, deriv_const]; simp
    have hB_int : (∫ s in (0 : ℝ)..τ, B s) = -τ := by simp [hB]
    rw [herglotzSecondaryLagrangian_def, hP, hQ, hR0, hB_int, neg_neg]; ring
  have hI_pos : 0 < I := by
    rw [show I = ∫ τ in (0 : ℝ)..1, (1 - 2 * τ) ^ 2 * Real.exp τ from
      intervalIntegral.integral_congr fun τ hτ ↦
        hsec_integrand τ (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hτ)]
    exact intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
      (fun τ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ⟨0, left_mem_Icc.2 zero_le_one, by norm_num⟩
  have hB1 : (∫ s in (0 : ℝ)..1, B s) = -1 := by simp [hB]
  have hsec_eq : paperSecondVar L x₀ S₀ y 1 = Real.exp (-1) * I := by
    rw [paperSecondVar_apply, herglotzSecondVar_def, hB1]
  have hlt : Real.exp (-1) * I < Real.exp (-(∫ s in (0 : ℝ)..1, B s)) * I := by
    rw [hB1, neg_neg]; exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by norm_num)) hI_pos
  exact ⟨hL_cd, hsol₀, hB, by simp [y], by simp [y], hI_pos, hsec_eq, hsec_eq ▸ hlt,
    hsec_eq ▸ hlt.ne⟩

end Counterexamples

/-! ### 2. Potential-Damping Action Difference -/

section PotentialDampingActionDiff

private lemma iteratedDeriv_slice_snd_eq {F : ℝ → ℝ → ℝ} (k : ℕ) (hF : ContDiff ℝ k F.uncurry)
    (τ q : ℝ) :
    iteratedDeriv k (F τ) q = iteratedFDeriv ℝ k F.uncurry (τ, q) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hk : ContDiff ℝ k F.uncurry := hF.of_le (by exact_mod_cast Nat.le_succ k)
    have hif_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ k F.uncurry) := by
      refine hF.iteratedFDeriv_right (m := 1) ?_
      rw [show (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) by
        norm_cast; omega]
    have hev : iteratedDeriv k (F τ) =
        fun u ↦ iteratedFDeriv ℝ k F.uncurry (τ, u) (fun _ ↦ (0, 1)) :=
      funext fun u ↦ ih hk u
    have hd : HasDerivAt (fun u ↦ iteratedFDeriv ℝ k F.uncurry (τ, u) (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) ((fderiv ℝ (iteratedFDeriv ℝ k F.uncurry) (τ, q))
          ((0 : ℝ), (1 : ℝ))))) q := by
      have hd0 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).hasFDerivAt.comp_hasDerivAt q
        ((hif_cd.differentiable one_ne_zero (τ, q)).hasFDerivAt.comp_hasDerivAt q
          ((hasDerivAt_const q τ).prodMk (hasDerivAt_id' q)))
      have hd1 : HasDerivAt (fun u ↦ iteratedFDeriv ℝ k F.uncurry (τ, u)
          (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
            (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) ∘SL
            fderiv ℝ (iteratedFDeriv ℝ k F.uncurry) (τ, q)) ((0 : ℝ), (1 : ℝ))) q :=
        hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp [ContinuousLinearMap.comp_apply])
      exact hd1
    rw [iteratedDeriv_succ, hev, hd.deriv]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := F.uncurry) (x := (τ, q))
      (n := k) (m := fun _ : Fin (k + 1) ↦ ((0 : ℝ), (1 : ℝ)))).symm

private lemma continuousOn_iteratedDeriv_slice {U : ℝ → ℝ → ℝ} {k : ℕ}
    (hU : ContDiff ℝ k U.uncurry) {x : ℝ → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun τ ↦ iteratedDeriv k (U τ) (x τ)) s := by
  have hcon : (fun τ ↦ iteratedDeriv k (U τ) (x τ)) = fun τ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1)))
        (iteratedFDeriv ℝ k U.uncurry (τ, x τ)) :=
    funext fun τ ↦ iteratedDeriv_slice_snd_eq k hU τ (x τ)
  rw [hcon]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ _).continuous.comp_continuousOn
    ((hU.continuous_iteratedFDeriv (m := k) le_rfl).comp_continuousOn
      (continuousOn_id.prodMk hx))

private lemma herglotzR0_potentialDamping_apply {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (z : ℝ × ℝ × ℝ × ℝ) (u₁ u₂ : ℝ) :
    herglotzR0 (herglotzPotentialDampingLagrangian m U g) z u₁ u₂ =
      -iteratedDeriv 2 (U z.1) z.2.1 * u₁ * u₂ := by
  let L := herglotzPotentialDampingLagrangian m U g
  have hB : ∀ w, herglotzDerivS L w = g w.1 := fun w ↦ by
    rw [herglotzDerivS_def]; simp_rw [L, herglotzPotentialDampingLagrangian_def]
    exact (((hasDerivAt_const w.2.2.2 ((1 / 2 : ℝ) * m * w.2.2.1 ^ 2 - U w.1 w.2.1)).add
      ((hasDerivAt_id' w.2.2.2).const_mul (g w.1))).congr_deriv (by simp)).deriv
  have hUq : ContDiff ℝ 2 (U z.1) := hU.comp (contDiff_const.prodMk contDiff_id)
  have hd1 : deriv (fun q' : ℝ ↦ L (z.1, q', z.2.2.1, z.2.2.2)) = -deriv (U z.1) :=
    funext fun q' ↦ by
      simp_rw [L, herglotzPotentialDampingLagrangian_def]
      exact ((((hasDerivAt_const q' ((1 / 2 : ℝ) * m * z.2.2.1 ^ 2)).sub
        (hUq.differentiable two_ne_zero q').hasDerivAt).add
        (hasDerivAt_const q' (g z.1 * z.2.2.2))).congr_deriv
        (by simp [Pi.neg_apply])).deriv
  have hR0 : herglotzR0 L z =
      fderiv ℝ (fderiv ℝ (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2))) z.2.1 :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      rw [herglotzR0_def]; dsimp only
      rw [show (fun q' ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) = Function.const ℝ (g z.1)
          from funext fun _ ↦ hB _,
        show (fun s' ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) = fun _ ↦ g z.1 from
          funext fun _ ↦ hB _,
        fderiv_const, deriv_const]; simp
  rw [hR0, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
    iteratedDeriv_one, hd1, deriv.neg, iteratedDeriv_succ, iteratedDeriv_one, smul_eq_mul]
  ring

/-- Exact closed-form evaluation of `paperFullSecondVarDiffLead` for any 1D potential-damping
Herglotz Lagrangian `L(t, q, v, S) = (1/2) m v² - U(t, q) + g(t) S`: `paperBDeriv = 0` and
`paperOmegaDeriv = -U'''(τ, x(τ)) y(τ)³`, yielding `-exp(∫_0^{tf} g) ∫_0^{tf} U''' y³
exp(-∫_0^τ g)`. -/
theorem potentialDamping_paperFullSecondVarDiffLead_eq (m : ℝ) {U : ℝ → ℝ → ℝ} (g x y : ℝ → ℝ)
    (tf : ℝ) (S₀ : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (hU : ContDiff ℝ 3 U.uncurry) :
    let L := herglotzPotentialDampingLagrangian m U g
    paperFullSecondVarDiffLead L x y tf S₀ S =
      -Real.exp (∫ s in (0 : ℝ)..tf, g s) *
        ∫ τ in (0 : ℝ)..tf, iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 *
          Real.exp (-(∫ s in (0 : ℝ)..τ, g s)) := by
  intro L
  have hB : ∀ z, herglotzDerivS L z = g z.1 := fun z ↦ by
    rw [herglotzDerivS_def]; simp_rw [L, herglotzPotentialDampingLagrangian_def]
    exact (((hasDerivAt_const z.2.2.2 ((1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1)).add
      ((hasDerivAt_id' z.2.2.2).const_mul (g z.1))).congr_deriv (by simp)).deriv
  have hU2 : ContDiff ℝ 2 U.uncurry := hU.of_le (by norm_num)
  have hBD : ∀ s, paperBDeriv L x y tf S s = 0 := fun s ↦ by
    rw [paperBDeriv_apply, show (fun r ↦ paperParamB L x y tf S r s) = fun _ ↦ g s from
      funext fun r ↦ by rw [paperParamB_apply]; exact hB _, deriv_const]
  have hO : ∀ τ, paperOmegaDeriv L x y tf S τ = -iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 :=
    fun τ ↦ by
      rw [paperOmegaDeriv_apply, show (fun r ↦ herglotzSecondaryLagrangian L
          (τ, x τ + r • y τ, derivWithin x (Icc 0 tf) τ + r • derivWithin y (Icc 0 tf) τ, S r τ)
          (y τ) (derivWithin y (Icc 0 tf) τ)) = fun r ↦ m * derivWithin y (Icc 0 tf) τ ^ 2 -
            iteratedDeriv 2 (U τ) (x τ + r * y τ) * y τ ^ 2 from funext fun r ↦ by
          rw [herglotzSecondaryLagrangian_def, herglotzP_potentialDamping_1D,
            herglotzQ_potentialDamping_1D hU2, zero_apply, zero_apply, mul_zero, add_zero,
            herglotzR0_potentialDamping_apply hU2]; simp only [smul_eq_mul]; ring]
      have hUτ3 : ContDiff ℝ 3 (U τ) := hU.comp (contDiff_const.prodMk contDiff_id)
      have hlin : HasDerivAt (fun r ↦ x τ + r * y τ) (y τ) 0 :=
        ((hasDerivAt_const 0 (x τ)).add ((hasDerivAt_id' 0).mul_const (y τ))).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (iteratedDeriv 2 (U τ)) (iteratedDeriv 3 (U τ) (x τ)) (x τ + 0 * y τ) :=
        by
          rw [zero_mul, add_zero]
          exact ((hUτ3.differentiable_iteratedDeriv 2 (by norm_num) (x τ)).hasDerivAt).congr_deriv
            (congrFun (iteratedDeriv_succ (n := 2) (f := U τ)) (x τ)).symm
      exact (((hasDerivAt_const 0 (m * derivWithin y (Icc 0 tf) τ ^ 2)).sub
        ((hd2.comp 0 hlin).mul_const (y τ ^ 2))).congr_deriv (by ring)).deriv
  have hB₀ : ∀ t, (∫ s in (0 : ℝ)..t,
      herglotzDerivS L (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) = ∫ s in (0 : ℝ)..t, g s :=
    fun t ↦ intervalIntegral.integral_congr fun s _ ↦ hB _
  rw [paperFullSecondVarDiffLead_apply]; dsimp only
  have hpi_B : (∫ s in (0 : ℝ)..tf, paperBDeriv L x y tf S s) = 0 := by simp_rw [hBD]; simp
  rw [hpi_B, zero_mul, add_zero, hB₀, neg_mul, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [hO τ, show (∫ s in (0 : ℝ)..τ, paperBDeriv L x y tf S s) = 0 by simp_rw [hBD]; simp,
    mul_zero, sub_zero, hB₀]; ring

/-- **Simplified potential-damping cubic action difference** (`\label{eq:L=Herglotz}`, lines
454–461): for `L(t, q, v, S) = (1/2) m v² - U(t, q) + g(t) S`
along a Herglotz extremal `x` and nearby stationary variations `x + ε y` (`y 0 = y tf = 0`),
`S(ε, tf) - S(0, tf) = (ε³ / 12) exp(∫_0^{tf} g) ∫_0^{tf} U'''(τ, x(τ)) y(τ)³ exp(-∫_0^τ g) dτ +
O(ε⁴)`. -/
theorem potentialDamping_actionDiff_simplified {m : ℝ} {U : ℝ → ℝ → ℝ} {g x y : ℝ → ℝ}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (hU : ContDiff ℝ 4 U.uncurry) (hg : ContDiff ℝ 4 g) (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS₀ : IsPaperHerglotzAction (herglotzPotentialDampingLagrangian m U g) x tf s₀ S₀)
    (hEL₀ : ∀ t ∈ Icc 0 tf,
      m * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t -
        m * g t * derivWithin x (Icc 0 tf) t + deriv (U t) (x t) = 0) :
    let L := herglotzPotentialDampingLagrangian m U g
    let I₃ := Real.exp (∫ s in (0 : ℝ)..tf, g s) *
      ∫ τ in (0 : ℝ)..tf, iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 *
        Real.exp (-(∫ s in (0 : ℝ)..τ, g s))
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, ∃ C ≥ 0, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      ∀ ε ∈ Icc (-δ / 4) (δ / 4),
        (∀ t ∈ Icc 0 tf,
          let xε := fun τ ↦ x τ + ε • y τ
          m * derivWithin (derivWithin xε (Icc 0 tf)) (Icc 0 tf) t -
            m * g t * derivWithin xε (Icc 0 tf) t + deriv (U t) (xε t) = 0) →
        |(1 / 2 : ℝ) * (bidirectionalActionVar (fun r ↦ S r tf) ε 2 0 -
            bidirectionalActionVar (fun r ↦ S r tf) ε 2 1) - (ε ^ 3 / 4) * I₃| ≤ C * |ε| ^ 4 ∧
        |S ε tf - S 0 tf - (ε ^ 3 / 12) * I₃| ≤ C * |ε| ^ 4 := by
  intro L I₃
  have hL : ContDiff ℝ 4 L := by
    rw [show L = fun z : ℝ × ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1 +
        g z.1 * z.2.2.2 from funext (herglotzPotentialDampingLagrangian_def m U g)]
    exact ((contDiff_const.mul (contDiff_snd.snd.fst.pow 2)).sub
      (hU.comp (contDiff_fst.prodMk contDiff_snd.fst))).add
      ((hg.comp contDiff_fst).mul contDiff_snd.snd.snd)
  have hU1 : ContDiff ℝ 1 U.uncurry := hU.of_le (by norm_num)
  have hEL0' := (herglotz_eulerLagrange_1D_iff hU1 htf hx (S₀ := S₀)).2 hEL₀
  obtain ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, hmain⟩ :=
    paperActionDiff_eq_full hL htf hx hy hy0 hytf hS₀ hEL0'
  refine ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, fun ε hε hEL1 ↦ ?_⟩
  have hEL1' := (herglotz_eulerLagrange_1D_iff hU1 htf (hx.add (hy.const_smul ε))
    (S₀ := S ε)).2 hEL1
  obtain ⟨h2, _, htot⟩ := hmain ε hε hEL1'
  have hlead := potentialDamping_paperFullSecondVarDiffLead_eq m g x y tf S₀ S
    (hU.of_le (by norm_num))
  have hUτ : ∀ τ ∈ Icc 0 tf, ContDiff ℝ 3 (U τ) :=
    fun τ _ ↦ (hU.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have h3 := paperThirdVar_potentialDamping_1D m g x y htf.le S₀ S hUτ
  dsimp only [L] at h2 htot
  rw [hlead] at h2; rw [h3] at htot
  refine ⟨?_, ?_⟩
  · simpa [I₃, show -(ε ^ 3 / 4) * (-I₃) = (ε ^ 3 / 4) * I₃ by ring] using h2
  · simpa [I₃, show -(ε ^ 3 / 12) * (-I₃) = (ε ^ 3 / 12) * I₃ by ring] using htot

/-- **Sign-change criterion for the potential-damping cubic action difference** (line 463): when
`0 < U'''(τ, x(τ))` on `[0, tf]` and `0 < y(τ)` on `(0, tf)`, `S(ε, tf) - S(0, tf)` changes sign
across `ε = 0` (`S(ε, tf) < S(0, tf)` for small `ε < 0` and `S(0, tf) < S(ε, tf)` for small
`ε > 0`). -/
theorem potentialDamping_actionDiff_cubic_sign {m : ℝ} {U : ℝ → ℝ → ℝ} {g x y : ℝ → ℝ}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (hU : ContDiff ℝ 4 U.uncurry) (hg : ContDiff ℝ 4 g) (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS₀ : IsPaperHerglotzAction (herglotzPotentialDampingLagrangian m U g) x tf s₀ S₀)
    (hEL₀ : ∀ t ∈ Icc 0 tf,
      m * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t -
        m * g t * derivWithin x (Icc 0 tf) t + deriv (U t) (x t) = 0)
    (hU3_pos : ∀ τ ∈ Icc 0 tf, 0 < iteratedDeriv 3 (U τ) (x τ))
    (hy_pos : ∀ τ ∈ Ioo 0 tf, 0 < y τ) :
    let L := herglotzPotentialDampingLagrangian m U g
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      ∀ ε ∈ Ioo (-δ) δ,
        (∀ t ∈ Icc 0 tf,
          let xε := fun τ ↦ x τ + ε • y τ
          m * derivWithin (derivWithin xε (Icc 0 tf)) (Icc 0 tf) t -
            m * g t * derivWithin xε (Icc 0 tf) t + deriv (U t) (xε t) = 0) →
        (0 < ε → S 0 tf < S ε tf) ∧ (ε < 0 → S ε tf < S 0 tf) := by
  intro L
  obtain ⟨δ, hδ, S, C, hC, hS0, hS_sol, _, hmain⟩ :=
    potentialDamping_actionDiff_simplified hU hg htf hx hy hy0 hytf hS₀ hEL₀
  let I₃ := Real.exp (∫ s in (0 : ℝ)..tf, g s) *
    ∫ τ in (0 : ℝ)..tf, iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 *
      Real.exp (-(∫ s in (0 : ℝ)..τ, g s))
  have hU3_c : ContinuousOn (fun τ ↦ iteratedDeriv 3 (U τ) (x τ)) (Icc 0 tf) :=
    continuousOn_iteratedDeriv_slice (hU.of_le (by norm_num)) (hx.of_le one_le_two).continuousOn
  have hg_c : Continuous g := hg.continuous
  have hE_c : Continuous (fun τ : ℝ ↦ Real.exp (-(∫ s in (0 : ℝ)..τ, g s))) :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun τ ↦
      (intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 τ)
        (hg_c.stronglyMeasurableAtFilter volume (𝓝 τ)) hg_c.continuousAt).continuousAt).neg
  have hint_c : ContinuousOn (fun τ ↦
      iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 * Real.exp (-(∫ s in (0 : ℝ)..τ, g s))) (Icc 0 tf) :=
    (hU3_c.mul ((hy.of_le one_le_two).continuousOn.pow 3)).mul hE_c.continuousOn
  have hI3_pos : 0 < I₃ := by
    refine mul_pos (Real.exp_pos _) (intervalIntegral.integral_pos htf hint_c (fun τ hτ ↦ ?_)
      ⟨tf / 2, ⟨by linarith, by linarith⟩, ?_⟩)
    · have hy_nn : 0 ≤ y τ := by
        rcases eq_or_lt_of_le hτ.2 with rfl | h1
        · rw [hytf]
        · exact (hy_pos τ ⟨hτ.1, h1⟩).le
      exact mul_nonneg (mul_nonneg (hU3_pos τ (Ioc_subset_Icc_self hτ)).le (pow_nonneg hy_nn 3))
        (Real.exp_pos _).le
    · have hm : tf / 2 ∈ Ioo 0 tf := ⟨by linarith, by linarith⟩
      exact mul_pos (mul_pos (hU3_pos _ (Ioo_subset_Icc_self hm)) (pow_pos (hy_pos _ hm) 3))
        (Real.exp_pos _)
  let δ₁ := min (δ / 4) (I₃ / (24 * (C + 1)))
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by positivity)
  refine ⟨δ₁, hδ₁, S, hS0, fun ε hε ↦ hS_sol ε
    ⟨by linarith [hε.1, min_le_left (δ / 4) (I₃ / (24 * (C + 1)))],
     by linarith [hε.2, min_le_left (δ / 4) (I₃ / (24 * (C + 1)))]⟩, fun ε hε hEL1 ↦ ?_⟩
  have hε_icc : ε ∈ Icc (-δ / 4) (δ / 4) :=
    ⟨by linarith [hε.1, min_le_left (δ / 4) (I₃ / (24 * (C + 1)))],
     by linarith [hε.2, min_le_left (δ / 4) (I₃ / (24 * (C + 1)))]⟩
  have hε_bd : |ε| < I₃ / (24 * (C + 1)) :=
    abs_lt.2 ⟨by linarith [hε.1, min_le_right (δ / 4) (I₃ / (24 * (C + 1)))],
      by linarith [hε.2, min_le_right (δ / 4) (I₃ / (24 * (C + 1)))]⟩
  have hrem := (hmain ε hε_icc hEL1).2
  have hC_lt : C * |ε| ≤ I₃ / 24 := by
    have h1 : C * |ε| ≤ (C + 1) * |ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ε)
    have h2 : (C + 1) * |ε| ≤ (C + 1) * (I₃ / (24 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hε_bd.le (by positivity)
    have hC1 : (C + 1 : ℝ) ≠ 0 := by positivity
    exact (h1.trans h2).trans_eq (by field_simp [hC1])
  refine ⟨fun hε_pos ↦ ?_, fun hε_neg ↦ ?_⟩
  · have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
    have habs : C * |ε| ^ 4 ≤ (ε ^ 3 / 24) * I₃ := by
      have hm := mul_le_mul_of_nonneg_right hC_lt hε3.le
      rw [show |ε| ^ 4 = |ε| * |ε| ^ 3 by ring, ← mul_assoc, abs_of_pos hε_pos]
      rw [abs_of_pos hε_pos] at hm
      exact hm.trans_eq (by ring)
    have hle := (abs_le.1 hrem).1
    linarith [mul_pos (div_pos hε3 (by norm_num : (0 : ℝ) < 24)) hI3_pos]
  · have hε3 : ε ^ 3 < 0 := Odd.pow_neg (by decide) hε_neg
    have hneg_nn : 0 ≤ -ε := by linarith
    have habs : C * |ε| ^ 4 ≤ -(ε ^ 3 / 24) * I₃ := by
      have hpos3 : 0 ≤ (-ε) ^ 3 := pow_nonneg hneg_nn 3
      have hm := mul_le_mul_of_nonneg_right hC_lt hpos3
      rw [show |ε| ^ 4 = |ε| * |ε| ^ 3 by ring, ← mul_assoc, abs_of_neg hε_neg]
      rw [abs_of_neg hε_neg] at hm
      exact hm.trans_eq (by ring)
    have hle := (abs_le.1 hrem).2
    have hneg_prod : (ε ^ 3 / 24) * I₃ < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hε3 (by norm_num : (0 : ℝ) < 24)) hI3_pos
    linarith

/-- **Conservative Gray–Taylor specialization** (`g = 0`, line 463): the damping exponentials in
`\label{eq:S1-S0=simplified}` equal `1` and the cubic coefficient reduces to `(ε³ / 12) ∫_0^{tf}
U'''(τ, x(τ)) y(τ)³ dτ`. -/
theorem potentialDamping_actionDiff_conservative {m : ℝ} {U : ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    {tf s₀ : ℝ} {S₀ : ℝ → ℝ} (hU : ContDiff ℝ 4 U.uncurry) (htf : 0 < tf)
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) (hy : ContDiffOn ℝ 2 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0)
    (hS₀ : IsPaperHerglotzAction (herglotzPotentialDampingLagrangian m U 0) x tf s₀ S₀)
    (hEL₀ : ∀ t ∈ Icc 0 tf,
      m * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t + deriv (U t) (x t) = 0) :
    let L := herglotzPotentialDampingLagrangian m U 0
    let I₃ := ∫ τ in (0 : ℝ)..tf, iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3
    ∃ δ > 0, ∃ S : ℝ → ℝ → ℝ, ∃ C ≥ 0, S 0 = S₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, IsPaperHerglotzAction L (fun t ↦ x t + ε • y t) tf s₀ (S ε)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 4 (fun ε ↦ S ε t)) ∧
      ∀ ε ∈ Icc (-δ / 4) (δ / 4),
        (∀ t ∈ Icc 0 tf,
          let xε := fun τ ↦ x τ + ε • y τ
          m * derivWithin (derivWithin xε (Icc 0 tf)) (Icc 0 tf) t + deriv (U t) (xε t) = 0) →
        |S ε tf - S 0 tf - (ε ^ 3 / 12) * I₃| ≤ C * |ε| ^ 4 := by
  intro L I₃
  have hS₀' : IsPaperHerglotzAction (herglotzPotentialDampingLagrangian m U (fun _ ↦ (0 : ℝ)))
      x tf s₀ S₀ := hS₀
  have hEL₀' : ∀ t ∈ Icc 0 tf,
      m * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) t -
        m * (0 : ℝ) * derivWithin x (Icc 0 tf) t + deriv (U t) (x t) = 0 := fun t ht ↦ by
    simpa only [mul_zero, zero_mul, sub_zero] using hEL₀ t ht
  obtain ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, hmain⟩ :=
    potentialDamping_actionDiff_simplified hU (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ ↦ (0 : ℝ)))
      htf hx hy hy0 hytf hS₀' hEL₀'
  refine ⟨δ, hδ, S, C, hC, hS0, hS_sol, hS_cd, fun ε hε hEL1 ↦ ?_⟩
  have h1 := (hmain ε hε fun t ht ↦ by
    simpa only [mul_zero, zero_mul, sub_zero] using hEL1 t ht).2
  change |S ε tf - S 0 tf - (ε ^ 3 / 12) * (Real.exp (∫ s in (0 : ℝ)..tf, (0 : ℝ)) *
    ∫ τ in (0 : ℝ)..tf, iteratedDeriv 3 (U τ) (x τ) * y τ ^ 3 *
      Real.exp (-(∫ s in (0 : ℝ)..τ, (0 : ℝ))))| ≤ C * |ε| ^ 4 at h1
  simpa only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul, mul_one] using h1

end PotentialDampingActionDiff

end Papers.arxiv_2205_10318

end
