module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v1), https://arxiv.org/abs/2209.07563v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07563.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness, Nonnegativity, and Boundedness of the Two-Strain Competition Model

This module establishes global forward existence, uniqueness, positivity, and uniform boundedness
for the four-dimensional two-strain virus competition model with cross-immunity time delay
introduced in Section 2 of Pell, Brozak, Phan, Wu, and Kuang (`arXiv:2209.07563v1`) under standard
Lean axioms.

## Main declarations

* Continuity and solution bridges: `Papers.arxiv_2209_07563.continuous_competitionStepField`,
  `Papers.arxiv_2209_07563.continuous_competitionODEField`,
  `Papers.arxiv_2209_07563.isGlobalConstantDelaySol_competition_iff`,
  `Papers.arxiv_2209_07563.isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ`,
  `Papers.arxiv_2209_07563.isGlobalForwardODESol_nonnegStateSet_iff_zero`.
* Variation-of-constants identities:
  `Papers.arxiv_2209_07563.strainOne_eq_mul_exp_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.strainOne_eq_mul_exp_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.strainOne_sign_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.strainOne_sign_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.strainTwo_eq_mul_exp_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.strainTwo_eq_mul_exp_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.strainTwo_sign_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.strainTwo_sign_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.susceptible_mul_exp_eq_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.susceptible_mul_exp_eq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.recovered_mul_exp_eq_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.recovered_eq_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.recovered_eq_shifted_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.recovered_mul_exp_eq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.recovered_eq_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.recovered_eq_shifted_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.paperDisplayedRecoveredIntegral`,
  `Papers.arxiv_2209_07563.not_recovered_eq_paperDisplayedRecoveredIntegral_witness`.
* Nonnegativity and positivity: `Papers.arxiv_2209_07563.susceptible_pos_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.susceptible_pos_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.mem_nonnegStateSet_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.mem_nonnegStateSet_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.strainOne_ge_mul_exp_of_isGlobalRetardedSol`.
* Delay functional and uniform boundedness: `Papers.arxiv_2209_07563.populationDelayFunctional`,
  `Papers.arxiv_2209_07563.strainOneUniformBound`,
  `Papers.arxiv_2209_07563.populationDecayRate`,
  `Papers.arxiv_2209_07563.populationUniformBound`,
  `Papers.arxiv_2209_07563.susceptible_le_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.susceptible_add_strainOne_le_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.susceptible_add_strainOne_le_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.susceptible_add_strainOne_le_gamma_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.hasDerivAt_populationDelayFunctional_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.populationDelayFunctional_le_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.populationDelayFunctional_le_of_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.totalPopulation_and_coord_le_of_isConstantDelaySolOn`,
  `Papers.arxiv_2209_07563.totalPopulation_and_coord_le_of_isGlobalRetardedSol`.
* Global existence and uniqueness:
  `Papers.arxiv_2209_07563.existsUnique_nonneg_isGlobalRetardedSol`,
  `Papers.arxiv_2209_07563.existsUnique_nonneg_isGlobalConstantDelaySol`,
  `Papers.arxiv_2209_07563.existsUnique_nonneg_isGlobalForwardODESol`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v1`), Section 2: integral representation `\label{eqn: R_l
  integral}` (L207–214),
  subsection 2.1 (L266–314), nonnegativity `\label{th: full positivity}` (L270–282), boundedness
  `\label{th: full bounded}` (L287–313), and global continuation $s = +\infty$ (L268, L314).

## Formalization Notes

Display (2) (`Draft6.tex:206–209`, also invoked at `Draft6.tex:281`)
omits the homogeneous term $R_l(0) e^{-\int_0^t (\beta_2 I_2(\sigma) + d)\,\mathrm{d}\sigma}$ and
integrates from $0$ to $t - \tau$ instead of from $-\tau$ to $t - \tau$. Consequently, it vanishes
at $t = \tau$ (and at $t = 0$ when $\tau = 0, R_l(0) > 0$) and is negative on $(0, \tau)$ whenever
$I_1 > 0$, as verified by `not_recovered_eq_paperDisplayedRecoveredIntegral_witness` and documented
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter MeasureTheory Metric ODE Set Topology

/-! ### Internal Scalar Calculus Helpers -/

private lemma hasDerivAt_add_fn {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u ↦ f u + g u) (f' + g') s := hf.add hg

private lemma mul_exp_integral_eq_add_integral {T : ℝ} (hT : 0 ≤ T) {y q r : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt y (r s - q s * y s) s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t * Real.exp (∫ s in (0 : ℝ)..t, q s) =
      y 0 + ∫ u in (0 : ℝ)..t, r u * Real.exp (∫ s in (0 : ℝ)..u, q s) := by
  let Q : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, q s
  have hqInt : IntervalIntegrable q volume 0 T := (uIcc_of_le hT ▸ hq).intervalIntegrable
  have hQ_cont : ContinuousOn Q (Icc 0 T) := by
    simpa only [Q, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hqInt left_mem_uIcc
  have hQ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt Q (q s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (hqInt.mono_set (by
        rw [uIcc_of_le hs.1.le, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2.le))
      ((hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hq.continuousAt (Icc_mem_nhds hs.1 hs.2))
  let g : ℝ → ℝ := fun u ↦ y u * Real.exp (Q u)
  let g' : ℝ → ℝ := fun u ↦ r u * Real.exp (Q u)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hy.mul (Real.continuous_exp.comp_continuousOn hQ_cont)).mono hsub
  have hg'_int : IntervalIntegrable g' volume 0 t :=
    ((hr.mul (Real.continuous_exp.comp_continuousOn hQ_cont)).mono
      (uIcc_of_le ht.1 ▸ hsub)).intervalIntegrable
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact ((hd s hsT).mul (hQ_deriv s hsT).exp).congr_deriv (by dsimp only [g']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hg'_int
  have hg0 : g 0 = y 0 := by simp [g, Q]
  dsimp only [g, g', Q] at hftc hg0; linarith

private lemma eq_mul_exp_integral_of_deriv_eq_mul {T : ℝ} (hT : 0 ≤ T) {y p : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt y (p s * y s) s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = y 0 * Real.exp (∫ s in (0 : ℝ)..t, p s) := by
  have h := mul_exp_integral_eq_add_integral hT hy (q := fun s ↦ -p s) (r := fun _ ↦ 0)
    hp.neg continuousOn_const (fun s hs ↦ (hd s hs).congr_deriv (by ring)) ht
  simp only [intervalIntegral.integral_neg, zero_mul, intervalIntegral.integral_zero, add_zero] at h
  calc y t = (y t * Real.exp (-(∫ s in (0 : ℝ)..t, p s))) *
        Real.exp (∫ s in (0 : ℝ)..t, p s) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (∫ s in (0 : ℝ)..t, p s) := by rw [h]

private lemma le_div_add_sub_mul_exp_of_deriv_le {T α C : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    {z z' : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 T)) (hz' : ∀ s ∈ Ioo 0 T, HasDerivAt z (z' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, z' s ≤ C - α * z s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t ≤ C / α + (z 0 - C / α) * Real.exp (-α * t) := by
  let W : ℝ → ℝ := fun s ↦ (z s - C / α) * Real.exp (α * s)
  have hW_cont : ContinuousOn W (Icc 0 T) := (hz.sub continuousOn_const).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hW_anti : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ (z' s + α * z s - C) * Real.exp (α * s))
      (convex_Icc 0 T) hW_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
      have hd1 : HasDerivAt (fun u ↦ z u - C / α) (z' s) s := (hz' s hs').sub_const (C / α)
      have hd2 : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul α).exp
      exact ((hd1.mul hd2).congr_deriv (by
        have hmul : α * (C / α) = C := mul_div_cancel₀ C hα.ne'
        linear_combination -Real.exp (α * s) * hmul)).hasDerivWithinAt
    · have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq s hs']) (Real.exp_nonneg _)
  have hle : W t ≤ W 0 := hW_anti ⟨le_rfl, hT⟩ ht ht.1
  have h0 : W 0 = z 0 - C / α := by simp [W]
  rw [h0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-α * t))
  have hexp : (z t - C / α) * Real.exp (α * t) * Real.exp (-α * t) = z t - C / α := by
    rw [mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
  dsimp only [W] at hmul; linarith

private lemma le_max_of_le_div_add_sub_mul_exp {α C z₀ zt t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hle : zt ≤ C / α + (z₀ - C / α) * Real.exp (-α * t)) : zt ≤ max z₀ (C / α) := by
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod : (z₀ - C / α) * Real.exp (-α * t) ≤ (max z₀ (C / α) - C / α) * 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_left _ _) _) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr (le_max_right _ _)))
  linarith

private lemma window_integral_continuousOn_and_hasDerivAt {τ T : ℝ} {g : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hg : ContinuousOn g (Icc (-τ) T)) :
    ContinuousOn (fun u ↦ ∫ s in (u - τ)..u, g s) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun u ↦ ∫ s in (u - τ)..u, g s) (g t - g (t - τ)) t := by
  let P : ℝ → ℝ := fun u ↦ ∫ s in (-τ)..u, g s
  have hle : -τ ≤ T := by linarith
  have hgInt : IntervalIntegrable g volume (-τ) T := (uIcc_of_le hle ▸ hg).intervalIntegrable
  have hP_cont : ContinuousOn P (Icc (-τ) T) := by
    simpa only [P, uIcc_of_le hle] using
      intervalIntegral.continuousOn_primitive_interval' hgInt left_mem_uIcc
  have hP_deriv : ∀ r ∈ Ioo (-τ) T, HasDerivAt P (g r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      (hgInt.mono_set (by
        rw [uIcc_of_le hr.1.le, uIcc_of_le hle]; exact Icc_subset_Icc_right hr.2.le))
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hg.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have heq : ∀ u ∈ Icc 0 T, (∫ s in (u - τ)..u, g s) = P u - P (u - τ) := fun u hu ↦ by
    have hsplit : P (u - τ) + ∫ s in (u - τ)..u, g s = P u :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg.mono (uIcc_of_le (by linarith [hu.1] : -τ ≤ u - τ) ▸
          Icc_subset_Icc_right (by linarith [hu.2, hτ]))).intervalIntegrable)
        ((hg.mono (uIcc_of_le (by linarith : u - τ ≤ u) ▸
          Icc_subset_Icc (by linarith [hu.1]) hu.2)).intervalIntegrable)
    linarith
  have hshift_cont : ContinuousOn (fun u ↦ P (u - τ)) (Icc 0 T) :=
    hP_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, hτ]⟩
  refine ⟨((hP_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))).sub hshift_cont).congr heq,
    fun t ht ↦ ?_⟩
  have hd_left : HasDerivAt (fun u ↦ P (u - τ)) (g (t - τ)) t := by
    simpa only [Function.comp_def, mul_one] using
      (hP_deriv (t - τ) ⟨by linarith [ht.1], by linarith [ht.2, hτ]⟩).comp t
        ((hasDerivAt_id' t).sub_const τ)
  exact ((hP_deriv t ⟨by linarith [ht.1, hτ], ht.2⟩).sub hd_left).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) heq)

/-! ### 1. Continuity and Solution-Concept Bridges -/

/-- Joint continuity of `competitionStepField` in the instantaneous and delayed state vectors. -/
theorem continuous_competitionStepField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ p.1 p.2) := by
  rw [continuous_pi_iff]; intro i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, competitionStepField_zero,
      competitionStepField_one, competitionStepField_two, competitionStepField_three] <;>
    fun_prop

/-- Continuity of the zero-delay autonomous vector field `competitionODEField`. -/
theorem continuous_competitionODEField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    Continuous (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) := by
  rw [funext (competitionODEField_def a d β₁ β₂ γ₁ γ₂ d₁ d₂)]
  exact (continuous_competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂).comp
    (continuous_id.prodMk continuous_id)

/-- For nonnegative delay `0 ≤ τ`, global constant-delay solutions of `competitionDelayField`
coincide with global retarded solutions of `competitionRetardedField`. -/
theorem isGlobalConstantDelaySol_competition_iff {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} (hτ : 0 ≤ τ)
    (φ x : ℝ → (Fin 4 → ℝ)) :
    IsGlobalConstantDelaySol τ (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x ↔
      IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x := by
  rw [competitionDelayField_def, funext (competitionRetardedField_def a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ)]
  exact isGlobalConstantDelaySol_iff_isGlobalRetardedSol hτ
    (continuous_competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x

/-- At zero delay `τ = 0`, global retarded solutions of `competitionRetardedField` from history `φ`
coincide with global forward ODE solutions of `competitionODEField` from initial state `φ 0`. -/
theorem isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ)
    (φ x : ℝ → (Fin 4 → ℝ)) :
    IsGlobalRetardedSol 0 (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) φ x ↔
      IsGlobalForwardODESol (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) univ (φ 0) x := by
  refine ⟨fun hx ↦ ⟨hx.apply_zero le_rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩,
    fun hx ↦ ⟨fun θ hθ ↦ ?_, by simpa only [neg_zero] using hx.continuousOn, fun t ht ↦ ?_⟩⟩
  · simpa only [competitionRetardedField_apply, historySegment_apply, neg_zero, add_zero,
      competitionODEField_apply] using hx.hasDerivWithinAt t ht
  · obtain rfl : θ = 0 := le_antisymm hθ.2 (by simpa only [neg_zero] using hθ.1)
    exact hx.apply_zero
  · simpa only [competitionRetardedField_apply, historySegment_apply, neg_zero, add_zero,
      competitionODEField_apply] using hx.hasDerivWithinAt ht

/-- At zero delay `τ = 0`, global forward ODE solutions of `competitionODEField` constrained to
`nonnegStateSet` from `x₀` coincide with global retarded solutions from the constant history
`fun _ ↦ x₀` staying in `nonnegStateSet` on `[0, ∞)`. -/
theorem isGlobalForwardODESol_nonnegStateSet_iff_zero (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ)
    (x₀ : Fin 4 → ℝ) (x : ℝ → (Fin 4 → ℝ)) :
    IsGlobalForwardODESol (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) nonnegStateSet x₀ x ↔
      IsGlobalRetardedSol 0 (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) (fun _ ↦ x₀) x ∧
        ∀ t ∈ Ici (0 : ℝ), x t ∈ nonnegStateSet := by
  rw [isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ,
    isGlobalForwardODESol_iff_isGlobalODESolutionIci, isGlobalForwardODESol_univ_iff]

/-! ### 2. Variation-of-Constants and Integrating-Factor Identities -/

section IdentitiesAndPositivity

variable {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ T : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}

private lemma continuousOn_coord_Icc (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    (i : Fin 4) : ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
  ((continuous_apply i).comp_continuousOn hx.continuousOn).mono
    (Icc_subset_Icc_left (neg_nonpos.mpr hτ))

private lemma hasDerivAt_coord
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (i : Fin 4) :
    HasDerivAt (fun u ↦ x u i)
      (competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (x s) (x (s - τ)) i) s := by
  have hd := hx.hasDerivAt hs; rw [competitionDelayField_apply] at hd
  exact (hasDerivAt_pi.mp hd) i

private lemma to_solOn
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) (T : ℝ) :
    IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x := by
  rw [funext (competitionRetardedField_def a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ)] at hx
  rw [competitionDelayField_def]
  exact (isGlobalConstantDelaySol_of_isGlobalRetardedSol hx).isConstantDelaySolOn T

/-- Exponential representation of the first-strain infectious compartment $I_1(t)$ along a
finite-horizon constant-delay solution on `[0, T]`. -/
theorem strainOne_eq_mul_exp_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 1 = x 0 1 * Real.exp (∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁)) := by
  have h0 := continuousOn_coord_Icc hτ hx 0
  exact eq_mul_exp_integral_of_deriv_eq_mul (ht.1.trans ht.2) (continuousOn_coord_Icc hτ hx 1)
    (by fun_prop) (fun s hs ↦ (hasDerivAt_coord hx hs 1).congr_deriv
      (by simp only [competitionStepField_one]; ring)) ht

/-- Exponential representation of the first-strain infectious compartment $I_1(t)$ along a global
retarded solution for `t ≥ 0`. -/
theorem strainOne_eq_mul_exp_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 1 = x 0 1 * Real.exp (∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁)) :=
  strainOne_eq_mul_exp_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Along a finite-horizon constant-delay solution, $I_1(t) = 0$ iff $I_1(0) = 0$, $I_1(t) > 0$ iff
$I_1(0) > 0$, and $I_1(t) \ge 0$ iff $I_1(0) \ge 0$. -/
theorem strainOne_sign_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t 1 = 0 ↔ x 0 1 = 0) ∧ (0 < x t 1 ↔ 0 < x 0 1) ∧ (0 ≤ x t 1 ↔ 0 ≤ x 0 1) := by
  rw [strainOne_eq_mul_exp_of_isConstantDelaySolOn hτ hx ht]
  have hexp := Real.exp_pos (∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁))
  exact ⟨mul_eq_zero_iff_right hexp.ne', mul_pos_iff_of_pos_right hexp,
    mul_nonneg_iff_of_pos_right hexp⟩

/-- Along a global retarded solution, $I_1(t) = 0$ iff $I_1(0) = 0$, $I_1(t) > 0$ iff $I_1(0) > 0$,
and $I_1(t) \ge 0$ iff $I_1(0) \ge 0$ for all `t ≥ 0`. -/
theorem strainOne_sign_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (x t 1 = 0 ↔ x 0 1 = 0) ∧ (0 < x t 1 ↔ 0 < x 0 1) ∧ (0 ≤ x t 1 ↔ 0 ≤ x 0 1) :=
  strainOne_sign_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Exponential representation of the second-strain infectious compartment $I_2(t)$ along a
finite-horizon constant-delay solution on `[0, T]`. -/
theorem strainTwo_eq_mul_exp_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 2 = x 0 2 * Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) := by
  have h0 := continuousOn_coord_Icc hτ hx 0; have h3 := continuousOn_coord_Icc hτ hx 3
  exact eq_mul_exp_integral_of_deriv_eq_mul (ht.1.trans ht.2) (continuousOn_coord_Icc hτ hx 2)
    (by fun_prop) (fun s hs ↦ (hasDerivAt_coord hx hs 2).congr_deriv
      (by simp only [competitionStepField_two]; ring)) ht

/-- Exponential representation of the second-strain infectious compartment $I_2(t)$ along a global
retarded solution for `t ≥ 0`. -/
theorem strainTwo_eq_mul_exp_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 2 = x 0 2 * Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂)) :=
  strainTwo_eq_mul_exp_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Along a finite-horizon constant-delay solution, $I_2(t) = 0$ iff $I_2(0) = 0$, $I_2(t) > 0$ iff
$I_2(0) > 0$, and $I_2(t) \ge 0$ iff $I_2(0) \ge 0$. -/
theorem strainTwo_sign_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t 2 = 0 ↔ x 0 2 = 0) ∧ (0 < x t 2 ↔ 0 < x 0 2) ∧ (0 ≤ x t 2 ↔ 0 ≤ x 0 2) := by
  rw [strainTwo_eq_mul_exp_of_isConstantDelaySolOn hτ hx ht]
  have hexp := Real.exp_pos (∫ s in (0 : ℝ)..t, (β₂ * x s 0 + β₂ * x s 3 - γ₂ - d₂))
  exact ⟨mul_eq_zero_iff_right hexp.ne', mul_pos_iff_of_pos_right hexp,
    mul_nonneg_iff_of_pos_right hexp⟩

/-- Along a global retarded solution, $I_2(t) = 0$ iff $I_2(0) = 0$, $I_2(t) > 0$ iff $I_2(0) > 0$,
and $I_2(t) \ge 0$ iff $I_2(0) \ge 0$ for all `t ≥ 0`. -/
theorem strainTwo_sign_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (x t 2 = 0 ↔ x 0 2 = 0) ∧ (0 < x t 2 ↔ 0 < x 0 2) ∧ (0 ≤ x t 2 ↔ 0 ≤ x 0 2) :=
  strainTwo_sign_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Integrating-factor identity for the susceptible compartment $S(t)$ along a finite-horizon
constant-delay solution on `[0, T]`. -/
theorem susceptible_mul_exp_eq_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 * Real.exp (∫ s in (0 : ℝ)..t, (d + β₁ * x s 1 + β₂ * x s 2)) =
      x 0 0 +
        ∫ u in (0 : ℝ)..t, a * Real.exp (∫ s in (0 : ℝ)..u, (d + β₁ * x s 1 + β₂ * x s 2)) := by
  have h1 := continuousOn_coord_Icc hτ hx 1; have h2 := continuousOn_coord_Icc hτ hx 2
  exact mul_exp_integral_eq_add_integral (ht.1.trans ht.2) (continuousOn_coord_Icc hτ hx 0)
    (by fun_prop) continuousOn_const (fun s hs ↦ (hasDerivAt_coord hx hs 0).congr_deriv
      (by simp only [competitionStepField_zero]; ring)) ht

/-- Integrating-factor identity for the susceptible compartment $S(t)$ along a global retarded
solution for `t ≥ 0`. -/
theorem susceptible_mul_exp_eq_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 * Real.exp (∫ s in (0 : ℝ)..t, (d + β₁ * x s 1 + β₂ * x s 2)) =
      x 0 0 +
        ∫ u in (0 : ℝ)..t, a * Real.exp (∫ s in (0 : ℝ)..u, (d + β₁ * x s 1 + β₂ * x s 2)) :=
  susceptible_mul_exp_eq_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Integrating-factor identity for the cross-immune recovered compartment $R_l(t)$ along a
finite-horizon constant-delay solution on `[0, T]`. -/
theorem recovered_mul_exp_eq_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 3 * Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d)) =
      x 0 3 + ∫ u in (0 : ℝ)..t,
        γ₁ * x (u - τ) 1 * Real.exp (∫ s in (0 : ℝ)..u, (β₂ * x s 2 + d)) := by
  have h2 := continuousOn_coord_Icc hτ hx 2
  have hdel : ContinuousOn (fun s ↦ γ₁ * x (s - τ) 1) (Icc 0 T) :=
    continuousOn_const.mul (((continuous_apply 1).comp_continuousOn hx.continuousOn).comp
      (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩)
  exact mul_exp_integral_eq_add_integral (ht.1.trans ht.2) (continuousOn_coord_Icc hτ hx 3)
    (by fun_prop) hdel (fun s hs ↦ (hasDerivAt_coord hx hs 3).congr_deriv
      (by simp only [competitionStepField_three]; ring)) ht

/-- Solved variation-of-constants integral representation of $R_l(t)$ along a finite-horizon
constant-delay solution on `[0, T]`. -/
theorem recovered_eq_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 3 = x 0 3 * Real.exp (-(∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d))) +
      ∫ u in (0 : ℝ)..t, γ₁ * x (u - τ) 1 * Real.exp (-(∫ s in u..t, (β₂ * x s 2 + d))) := by
  let q : ℝ → ℝ := fun s ↦ β₂ * x s 2 + d
  have h2 := continuousOn_coord_Icc hτ hx 2
  have hq : ContinuousOn q (Icc 0 T) := by fun_prop
  have hlhs : x t 3 = (x t 3 * Real.exp (∫ s in (0 : ℝ)..t, q s)) *
      Real.exp (-(∫ s in (0 : ℝ)..t, q s)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hlhs, recovered_mul_exp_eq_of_isConstantDelaySolOn hτ hx ht, add_mul,
    ← intervalIntegral.integral_mul_const]
  congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht.1] at hu
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hq.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right (hu.2.trans ht.2))).intervalIntegrable
      (μ := volume))
    ((hq.mono (uIcc_of_le hu.2 ▸ Icc_subset_Icc hu.1 ht.2)).intervalIntegrable (μ := volume))
  rw [mul_assoc, ← Real.exp_add]; congr 2; linarith

/-- Shifted-variable integral representation of $R_l(t)$ over $[-\tau, t - \tau]$ along a
finite-horizon constant-delay solution on `[0, T]`. -/
theorem recovered_eq_shifted_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 3 = x 0 3 * Real.exp (-(∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d))) +
      ∫ u in (-τ)..(t - τ),
        γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d))) := by
  rw [recovered_eq_of_isConstantDelaySolOn hτ hx ht]
  congr 1
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u ↦ γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d)))) τ (a := 0) (b := t)
  simpa only [zero_sub, sub_add_cancel] using hshift

/-- Integrating-factor identity for the cross-immune recovered compartment $R_l(t)$ along a global
retarded solution for `t ≥ 0`. -/
theorem recovered_mul_exp_eq_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 3 * Real.exp (∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d)) =
      x 0 3 + ∫ u in (0 : ℝ)..t,
        γ₁ * x (u - τ) 1 * Real.exp (∫ s in (0 : ℝ)..u, (β₂ * x s 2 + d)) :=
  recovered_mul_exp_eq_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Solved variation-of-constants integral representation of $R_l(t)$ along a global retarded
solution for `t ≥ 0`. -/
theorem recovered_eq_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 3 = x 0 3 * Real.exp (-(∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d))) +
      ∫ u in (0 : ℝ)..t, γ₁ * x (u - τ) 1 * Real.exp (-(∫ s in u..t, (β₂ * x s 2 + d))) :=
  recovered_eq_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Shifted-variable integral representation of $R_l(t)$ over $[-\tau, t - \tau]$ along a global
retarded solution for `t ≥ 0`. -/
theorem recovered_eq_shifted_of_isGlobalRetardedSol (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 3 = x 0 3 * Real.exp (-(∫ s in (0 : ℝ)..t, (β₂ * x s 2 + d))) +
      ∫ u in (-τ)..(t - τ),
        γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d))) :=
  recovered_eq_shifted_of_isConstantDelaySolOn hτ (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Unshifted zero-initial integral formula
`∫ u in (0 : ℝ)..(t - τ), γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d)))`
for $R_l(t)$, omitting the initial-history interval $[-\tau, 0]$ and homogeneous $R_l(0)$ term. -/
noncomputable def paperDisplayedRecoveredIntegral
    (β₂ γ₁ d τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(t - τ),
    γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d)))

/-- Definitional equation for `paperDisplayedRecoveredIntegral`. -/
theorem paperDisplayedRecoveredIntegral_def
    (β₂ γ₁ d τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) :
    paperDisplayedRecoveredIntegral β₂ γ₁ d τ x t =
      ∫ u in (0 : ℝ)..(t - τ),
        γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d))) := by rfl

/-- Evaluation lemma for `paperDisplayedRecoveredIntegral`. -/
@[simp, grind =]
theorem paperDisplayedRecoveredIntegral_apply
    (β₂ γ₁ d τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) :
    paperDisplayedRecoveredIntegral β₂ γ₁ d τ x t =
      ∫ u in (0 : ℝ)..(t - τ),
        γ₁ * x u 1 * Real.exp (-(∫ s in (u + τ)..t, (β₂ * x s 2 + d))) := by rfl

/-! ### 3. Nonnegativity and Strict Positivity of Solutions -/

/-- Along a finite-horizon constant-delay solution with `a > 0`, $S(0) \ge 0$ implies $S(t) \ge 0$
for `t ∈ [0, T]` and $S(t) > 0$ for `t ∈ (0, T]`, while $S(0) > 0$ implies $S(t) > 0$ for all
`t ∈ [0, T]`. -/
theorem susceptible_pos_of_isConstantDelaySolOn (ha : 0 < a) (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x) :
    (0 ≤ x 0 0 → ∀ t ∈ Icc 0 T, 0 ≤ x t 0) ∧
      (0 < x 0 0 → ∀ t ∈ Icc 0 T, 0 < x t 0) ∧
      (0 ≤ x 0 0 → ∀ t ∈ Ioc 0 T, 0 < x t 0) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨fun _ _ ht ↦ absurd (ht.1.trans ht.2) hT.not_ge,
      fun _ _ ht ↦ absurd (ht.1.trans ht.2) hT.not_ge,
      fun _ _ ht ↦ absurd (ht.1.le.trans ht.2) hT.not_ge⟩
  let q : ℝ → ℝ := fun s ↦ d + β₁ * x s 1 + β₂ * x s 2
  have h1 := continuousOn_coord_Icc hτ hx 1; have h2 := continuousOn_coord_Icc hτ hx 2
  have hq : ContinuousOn q (Icc 0 T) := by fun_prop
  have hQ : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, q s) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval'
      ((uIcc_of_le hT ▸ hq).intervalIntegrable (μ := volume)) left_mem_uIcc
  have hg_cont : ContinuousOn (fun u ↦ a * Real.exp (∫ s in (0 : ℝ)..u, q s)) (Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hQ)
  have hint_nn : ∀ t ∈ Icc 0 T, 0 ≤ ∫ u in (0 : ℝ)..t,
      a * Real.exp (∫ s in (0 : ℝ)..u, q s) := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg ha.le (Real.exp_nonneg _)
  refine ⟨fun hx0 t ht ↦ ?_, fun hx0 t ht ↦ ?_, fun hx0 t ht ↦ ?_⟩
  · have hmul := susceptible_mul_exp_eq_of_isConstantDelaySolOn hτ hx ht
    exact nonneg_of_mul_nonneg_left (by linarith [hint_nn t ht]) (Real.exp_pos _)
  · have hmul := susceptible_mul_exp_eq_of_isConstantDelaySolOn hτ hx ht
    exact pos_of_mul_pos_left (by linarith [hint_nn t ht]) (Real.exp_nonneg _)
  · have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hmul := susceptible_mul_exp_eq_of_isConstantDelaySolOn hτ hx ht_Icc
    have hint_pos := intervalIntegral.integral_pos ht.1 (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun _ _ ↦ mul_nonneg ha.le (Real.exp_nonneg _))
      ⟨0, ⟨le_rfl, ht.1.le⟩, mul_pos ha (Real.exp_pos _)⟩
    exact pos_of_mul_pos_left (by linarith) (Real.exp_nonneg _)

/-- Along a global retarded solution with `a > 0`, $S(0) \ge 0$ implies $S(t) \ge 0$ for `t ≥ 0`
and $S(t) > 0$ for `t > 0`, while $S(0) > 0$ implies $S(t) > 0$ for all `t ≥ 0`. -/
theorem susceptible_pos_of_isGlobalRetardedSol (ha : 0 < a) (hτ : 0 ≤ τ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    (0 ≤ x 0 0 → ∀ t ≥ 0, 0 ≤ x t 0) ∧
      (0 < x 0 0 → ∀ t ≥ 0, 0 < x t 0) ∧
      (0 ≤ x 0 0 → ∀ t > 0, 0 < x t 0) :=
  ⟨fun hx0 t ht ↦ (susceptible_pos_of_isConstantDelaySolOn ha hτ (to_solOn hx t)).1
      hx0 t ⟨ht, le_rfl⟩,
    fun hx0 t ht ↦ (susceptible_pos_of_isConstantDelaySolOn ha hτ (to_solOn hx t)).2.1
      hx0 t ⟨ht, le_rfl⟩,
    fun hx0 t ht ↦ (susceptible_pos_of_isConstantDelaySolOn ha hτ (to_solOn hx t)).2.2
      hx0 t ⟨ht, le_rfl⟩⟩

/-- Every finite-horizon constant-delay solution starting from a nonnegative history on `[-τ, 0]`
remains componentwise nonnegative (`x t ∈ nonnegStateSet`) on `[-τ, T]`. -/
theorem mem_nonnegStateSet_of_isConstantDelaySolOn (ha : 0 < a) (hγ₁ : 0 < γ₁) (hτ : 0 ≤ τ)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc (-τ) T) : x t ∈ nonnegStateSet := by
  rw [isNonnegHistory_iff] at hφ; rw [mem_nonnegStateSet_iff]
  by_cases ht0 : t ≤ 0
  · exact fun i ↦ hx.eqOn ⟨ht.1, ht0⟩ ▸ hφ.2 t ⟨ht.1, ht0⟩ i
  · have ht_Icc : t ∈ Icc 0 T := ⟨(not_le.mp ht0).le, ht.2⟩
    have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦ hx.apply_zero hτ ▸ hφ.2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩ i
    have hI1 : ∀ s ∈ Icc (-τ) T, 0 ≤ x s 1 := fun s hs ↦ by
      by_cases hs0 : s ≤ 0
      · exact hx.eqOn ⟨hs.1, hs0⟩ ▸ hφ.2 s ⟨hs.1, hs0⟩ 1
      · exact (strainOne_sign_of_isConstantDelaySolOn hτ hx ⟨(not_le.mp hs0).le, hs.2⟩).2.2.mpr
          (hx0 1)
    intro i; fin_cases i
    · exact (susceptible_pos_of_isConstantDelaySolOn ha hτ hx).1 (hx0 0) t ht_Icc
    · exact hI1 t ht
    · simp only [Fin.reduceFinMk]
      exact (strainTwo_sign_of_isConstantDelaySolOn hτ hx ht_Icc).2.2.mpr (hx0 2)
    · simp only [Fin.reduceFinMk, recovered_eq_of_isConstantDelaySolOn hτ hx ht_Icc]
      exact add_nonneg (mul_nonneg (hx0 3) (Real.exp_nonneg _))
        (intervalIntegral.integral_nonneg ht_Icc.1 fun u hu ↦
          mul_nonneg (mul_nonneg hγ₁.le (hI1 (u - τ)
            ⟨by linarith [hu.1], by linarith [hu.2, ht_Icc.2, hτ]⟩)) (Real.exp_nonneg _))

/-- Every global retarded solution starting from a nonnegative history on `[-τ, 0]` remains
componentwise nonnegative (`x t ∈ nonnegStateSet`) for all `t ≥ -τ`. -/
theorem mem_nonnegStateSet_of_isGlobalRetardedSol (ha : 0 < a) (hγ₁ : 0 < γ₁) (hτ : 0 ≤ τ)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : -τ ≤ t) : x t ∈ nonnegStateSet :=
  mem_nonnegStateSet_of_isConstantDelaySolOn ha hγ₁ hτ hφ (to_solOn hx (max t 0))
    ⟨ht, le_max_left t 0⟩

/-- Exponential lower bound $I_1(0) e^{-(\gamma_1 + d_1) t} \le I_1(t)$ along any global retarded
solution starting from a nonnegative history with `a > 0` and `β₁ > 0`. -/
theorem strainOne_ge_mul_exp_of_isGlobalRetardedSol (ha : 0 < a) (hβ₁ : 0 < β₁) (hτ : 0 ≤ τ)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) : x 0 1 * Real.exp (-(γ₁ + d₁) * t) ≤ x t 1 := by
  have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦
    hx.apply_zero hτ ▸ (isNonnegHistory_iff.mp hφ).2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩ i
  have hS_nn := (susceptible_pos_of_isGlobalRetardedSol ha hτ hx).1 (hx0 0)
  have h0 := continuousOn_coord_Icc hτ (to_solOn hx t) 0
  have hint_ge : -(γ₁ + d₁) * t ≤ ∫ s in (0 : ℝ)..t, (β₁ * x s 0 - γ₁ - d₁) := by
    have hconst : -(γ₁ + d₁) * t = ∫ _ in (0 : ℝ)..t, -(γ₁ + d₁) := by simp; ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (((by fun_prop : ContinuousOn (fun s ↦ β₁ * x s 0 - γ₁ - d₁) (Icc 0 t)).mono
        (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable)
      fun s hs ↦ by nlinarith [hS_nn s hs.1]
  rw [strainOne_eq_mul_exp_of_isGlobalRetardedSol hτ hx ht]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_ge) (hx0 1)

end IdentitiesAndPositivity

/-! ### 4. Delay Functional and Uniform Boundedness -/

/-- The delay-compensated total population functional
$f(t) = N(t) + \gamma_1 \int_{t - \tau}^t I_1(s)\,\mathrm{d}s$. -/
noncomputable def populationDelayFunctional (γ₁ τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) : ℝ :=
  totalPopulation (x t) + γ₁ * ∫ s in (t - τ)..t, x s 1

theorem populationDelayFunctional_def (γ₁ τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) :
    populationDelayFunctional γ₁ τ x t =
      totalPopulation (x t) + γ₁ * ∫ s in (t - τ)..t, x s 1 := by rfl

@[simp, grind =]
theorem populationDelayFunctional_apply (γ₁ τ : ℝ) (x : ℝ → (Fin 4 → ℝ)) (t : ℝ) :
    populationDelayFunctional γ₁ τ x t =
      totalPopulation (x t) + γ₁ * ∫ s in (t - τ)..t, x s 1 := by rfl

/-- Explicit uniform upper bound $B$ on $I_1(s)$ across $s \in [-\tau, \infty)$ in terms of the
initial history norm and $\max(S(0) + I_1(0), a / \min(d, d_1))$. -/
noncomputable def strainOneUniformBound (a d d₁ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) : ℝ :=
  max (historySupNorm τ φ) (max (φ 0 0 + φ 0 1) (a / min d d₁))

theorem strainOneUniformBound_def (a d d₁ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    strainOneUniformBound a d d₁ τ φ =
      max (historySupNorm τ φ) (max (φ 0 0 + φ 0 1) (a / min d d₁)) := by rfl

@[simp, grind =]
theorem strainOneUniformBound_apply (a d d₁ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    strainOneUniformBound a d d₁ τ φ =
      max (historySupNorm τ φ) (max (φ 0 0 + φ 0 1) (a / min d d₁)) := by rfl

/-- Overall per-compartment removal rate lower bound
$\alpha = \min(d, \min(d_1, \gamma_2 + d_2))$. -/
noncomputable def populationDecayRate (d γ₂ d₁ d₂ : ℝ) : ℝ := min d (min d₁ (γ₂ + d₂))

theorem populationDecayRate_def (d γ₂ d₁ d₂ : ℝ) :
    populationDecayRate d γ₂ d₁ d₂ = min d (min d₁ (γ₂ + d₂)) := by rfl

@[simp, grind =]
theorem populationDecayRate_apply (d γ₂ d₁ d₂ : ℝ) :
    populationDecayRate d γ₂ d₁ d₂ = min d (min d₁ (γ₂ + d₂)) := by rfl

/-- Explicit uniform upper bound $M$ on `totalPopulation (x t)` (`t ≥ 0`) and every coordinate
`x t i` (`t ≥ -τ`) along nonnegative trajectories starting from `φ`. -/
noncomputable def populationUniformBound (a d γ₁ γ₂ d₁ d₂ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) : ℝ :=
  max (historySupNorm τ φ)
    (max (totalPopulation (φ 0)) (a / populationDecayRate d γ₂ d₁ d₂) +
      γ₁ * τ * strainOneUniformBound a d d₁ τ φ)

theorem populationUniformBound_def (a d γ₁ γ₂ d₁ d₂ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ =
      max (historySupNorm τ φ)
        (max (totalPopulation (φ 0)) (a / populationDecayRate d γ₂ d₁ d₂) +
          γ₁ * τ * strainOneUniformBound a d d₁ τ φ) := by rfl

@[simp, grind =]
theorem populationUniformBound_apply (a d γ₁ γ₂ d₁ d₂ τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ =
      max (historySupNorm τ φ)
        (max (totalPopulation (φ 0)) (a / populationDecayRate d γ₂ d₁ d₂) +
          γ₁ * τ * strainOneUniformBound a d d₁ τ φ) := by rfl

section Boundedness

variable {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ T : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}

private lemma hasDerivAt_totalPop_of_coords {s : ℝ} {v : Fin 4 → ℝ}
    (h : ∀ i, HasDerivAt (fun u ↦ x u i) (v i) s) :
    HasDerivAt (fun u ↦ totalPopulation (x u)) (v 0 + v 1 + v 2 + v 3) s := by
  rw [funext fun u ↦ totalPopulation_apply (x u)]
  exact hasDerivAt_add_fn (hasDerivAt_add_fn (hasDerivAt_add_fn (h 0) (h 1)) (h 2)) (h 3)

/-- Exponential upper bound $S(t) \le \frac{a}{d} + (S(0) - \frac{a}{d}) e^{-d t}$ along any global
retarded solution starting from a nonnegative history. -/
theorem susceptible_le_of_isGlobalRetardedSol (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) : x t 0 ≤ a / d + (x 0 0 - a / d) * Real.exp (-d * t) := by
  have hsol := to_solOn hx t
  have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦
    hx.apply_zero hτ ▸ (isNonnegHistory_iff.mp hφ).2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩ i
  refine le_div_add_sub_mul_exp_of_deriv_le ht hd (continuousOn_coord_Icc hτ hsol 0)
    (fun s hs ↦ hasDerivAt_coord hsol hs 0) (fun s hs ↦ ?_) ⟨ht, le_rfl⟩
  have hs_Icc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have hS := (susceptible_pos_of_isConstantDelaySolOn ha hτ hsol).1 (hx0 0) s hs_Icc
  have hI1 := (strainOne_sign_of_isConstantDelaySolOn hτ hsol hs_Icc).2.2.mpr (hx0 1)
  have hI2 := (strainTwo_sign_of_isConstantDelaySolOn hτ hsol hs_Icc).2.2.mpr (hx0 2)
  simp only [competitionStepField_zero]
  nlinarith [mul_nonneg (mul_nonneg hβ₁.le hS) hI1, mul_nonneg (mul_nonneg hβ₂.le hS) hI2]

/-- Exponential and uniform upper bounds on $S(t) + I_1(t)$ along a finite-horizon constant-delay
solution starting from a nonnegative history. -/
theorem susceptible_add_strainOne_le_of_isConstantDelaySolOn (ha : 0 < a) (hd : 0 < d)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 + x t 1 ≤
        a / min d d₁ + (x 0 0 + x 0 1 - a / min d d₁) * Real.exp (-min d d₁ * t) ∧
      x t 0 + x t 1 ≤ max (x 0 0 + x 0 1) (a / min d d₁) := by
  have hα₁ : 0 < min d d₁ := lt_min hd hd₁
  have h0 := continuousOn_coord_Icc hτ hx 0; have h1 := continuousOn_coord_Icc hτ hx 1
  have hexp := le_div_add_sub_mul_exp_of_deriv_le (C := a) (z := fun u ↦ x u 0 + x u 1)
    (ht.1.trans ht.2) hα₁ (by fun_prop)
    (fun s hs ↦ hasDerivAt_add_fn (hasDerivAt_coord hx hs 0) (hasDerivAt_coord hx hs 1))
    (fun s hs ↦ by
      have hnn := mem_nonnegStateSet_iff.mp
        (mem_nonnegStateSet_of_isConstantDelaySolOn ha hγ₁ hτ hφ hx
          ⟨by linarith [hs.1, hτ], hs.2.le⟩)
      simp only [competitionStepField_zero, competitionStepField_one]
      linarith [mul_le_mul_of_nonneg_right (min_le_left d d₁) (hnn 0),
        mul_le_mul_of_nonneg_right (min_le_right d d₁) (hnn 1),
        mul_nonneg (mul_nonneg hβ₂.le (hnn 0)) (hnn 2), mul_nonneg hγ₁.le (hnn 1)]) ht
  exact ⟨hexp, le_max_of_le_div_add_sub_mul_exp hα₁ ht.1 hexp⟩

/-- Exponential and uniform upper bounds on $S(t) + I_1(t)$ along a global retarded solution
starting from a nonnegative history. -/
theorem susceptible_add_strainOne_le_of_isGlobalRetardedSol (ha : 0 < a) (hd : 0 < d)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 ≤
        a / min d d₁ + (x 0 0 + x 0 1 - a / min d d₁) * Real.exp (-min d d₁ * t) ∧
      x t 0 + x t 1 ≤ max (x 0 0 + x 0 1) (a / min d d₁) :=
  susceptible_add_strainOne_le_of_isConstantDelaySolOn ha hd hβ₂ hγ₁ hd₁ hτ hφ
    (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Sharper exponential upper bound on $S(t) + I_1(t)$ retaining the $\gamma_1 + d_1$ removal rate
from $(S + I_1)' \le a - \min(d, \gamma_1 + d_1)(S + I_1)$ along nonnegative global retarded
solutions. -/
theorem susceptible_add_strainOne_le_gamma_of_isGlobalRetardedSol (ha : 0 < a) (hd : 0 < d)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 ≤ a / min d (γ₁ + d₁) +
      (x 0 0 + x 0 1 - a / min d (γ₁ + d₁)) * Real.exp (-min d (γ₁ + d₁) * t) := by
  have hsol := to_solOn hx t
  have h0 := continuousOn_coord_Icc hτ hsol 0; have h1 := continuousOn_coord_Icc hτ hsol 1
  refine le_div_add_sub_mul_exp_of_deriv_le (z := fun u ↦ x u 0 + x u 1) ht
    (lt_min hd (by positivity)) (by fun_prop)
    (fun s hs ↦ hasDerivAt_add_fn (hasDerivAt_coord hsol hs 0) (hasDerivAt_coord hsol hs 1))
    (fun s hs ↦ ?_) ⟨ht, le_rfl⟩
  have hnn := mem_nonnegStateSet_iff.mp
    (mem_nonnegStateSet_of_isGlobalRetardedSol (t := s) ha hγ₁ hτ hφ hx (by linarith [hs.1, hτ]))
  simp only [competitionStepField_zero, competitionStepField_one]
  linarith [mul_le_mul_of_nonneg_right (min_le_left d (γ₁ + d₁)) (hnn 0),
    mul_le_mul_of_nonneg_right (min_le_right d (γ₁ + d₁)) (hnn 1),
    mul_nonneg (mul_nonneg hβ₂.le (hnn 0)) (hnn 2)]

/-- Exact interior derivative identity
$f'(s) = a - d S(s) - d_1 I_1(s) - (\gamma_2 + d_2) I_2(s) - d R_l(s)$ of
`populationDelayFunctional` along a finite-horizon constant-delay solution. -/
theorem hasDerivAt_populationDelayFunctional_of_isConstantDelaySolOn (hτ : 0 ≤ τ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (populationDelayFunctional γ₁ τ x)
      (a - d * x s 0 - d₁ * x s 1 - (γ₂ + d₂) * x s 2 - d * x s 3) s := by
  have hwin := (window_integral_continuousOn_and_hasDerivAt (g := fun u ↦ x u 1) hτ
    (hs.1.le.trans hs.2.le) ((continuous_apply 1).comp_continuousOn hx.continuousOn)).2 s hs
  rw [funext (populationDelayFunctional_def γ₁ τ x)]
  exact (hasDerivAt_add_fn (hasDerivAt_totalPop_of_coords (hasDerivAt_coord hx hs))
    (hwin.const_mul γ₁)).congr_deriv (by
      simp only [competitionStepField_zero, competitionStepField_one, competitionStepField_two,
        competitionStepField_three]; ring)

private lemma delay_functional_and_uniform_bounds_on_Icc {vN1 wN : ℝ → ℝ}
    (hd : 0 < d) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hφ : IsNonnegHistory τ φ)
    (heq : EqOn x φ (Icc (-τ) 0)) (hcont : ContinuousOn x (Icc (-τ) T))
    (hnn : ∀ t ∈ Icc (-τ) T, ∀ i, 0 ≤ x t i)
    (hvN1_d : ∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ x u 0 + x u 1) (vN1 s) s)
    (hvN1_le : ∀ s ∈ Ioo 0 T, vN1 s ≤ a - d * x s 0 - d₁ * x s 1)
    (hwN_d : ∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ totalPopulation (x u)) (wN s) s)
    (hwN_le : ∀ s ∈ Ioo 0 T, wN s + γ₁ * (x s 1 - x (s - τ) 1) ≤
      a - d * x s 0 - d₁ * x s 1 - (γ₂ + d₂) * x s 2 - d * x s 3) :
    let α := populationDecayRate d γ₂ d₁ d₂
    let B := strainOneUniformBound a d d₁ τ φ
    (∀ t ∈ Icc 0 T, populationDelayFunctional γ₁ τ x t ≤ (a + α * γ₁ * τ * B) / α +
        (populationDelayFunctional γ₁ τ x 0 - (a + α * γ₁ * τ * B) / α) * Real.exp (-α * t)) ∧
      (∀ t ∈ Icc 0 T, totalPopulation (x t) ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) ∧
      (∀ t ∈ Icc (-τ) T, ∀ i, x t i ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) := by
  intro α B
  have hφ_cont : ContinuousOn φ (Icc (-τ) 0) := (isNonnegHistory_iff.mp hφ).1
  have hx0 : x 0 = φ 0 := heq ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hα₁ : 0 < min d d₁ := lt_min hd hd₁
  have hα : 0 < α := lt_min hd (lt_min hd₁ (by positivity))
  have hc (i : Fin 4) : ContinuousOn (fun u ↦ x u i) (Icc 0 T) :=
    ((continuous_apply i).comp_continuousOn hcont).mono (Icc_subset_Icc_left (neg_nonpos.mpr hτ))
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  have hN1_bound : ∀ t ∈ Icc 0 T, x t 0 + x t 1 ≤ max (φ 0 0 + φ 0 1) (a / min d d₁) := by
    intro t ht
    have hexp := le_div_add_sub_mul_exp_of_deriv_le (C := a) (z := fun u ↦ x u 0 + x u 1) hT hα₁
      (by fun_prop) hvN1_d (fun s hs ↦ by
        have hsT : s ∈ Icc (-τ) T := ⟨by linarith [hs.1, hτ], hs.2.le⟩
        linarith [hvN1_le s hs, mul_le_mul_of_nonneg_right (min_le_left d d₁) (hnn s hsT 0),
          mul_le_mul_of_nonneg_right (min_le_right d d₁) (hnn s hsT 1)]) ht
    rw [hx0] at hexp; exact le_max_of_le_div_add_sub_mul_exp hα₁ ht.1 hexp
  have hI1_le_B : ∀ s ∈ Icc (-τ) T, x s 1 ≤ B := fun s hs ↦ by
    by_cases hs0 : s ≤ 0
    · rw [heq ⟨hs.1, hs0⟩]
      exact ((le_abs_self _).trans ((norm_le_pi_norm (φ s) 1).trans
        (norm_apply_le_historySupNorm hφ_cont ⟨hs.1, hs0⟩))).trans (le_max_left _ _)
    · exact ((by linarith [hnn s hs 0] : x s 1 ≤ x s 0 + x s 1).trans
        (hN1_bound s ⟨(not_le.mp hs0).le, hs.2⟩)).trans (le_max_right _ _)
  have hI1_cont : ContinuousOn (fun s ↦ x s 1) (Icc (-τ) T) :=
    (continuous_apply 1).comp_continuousOn hcont
  obtain ⟨hwin_cont, hwin_deriv⟩ := window_integral_continuousOn_and_hasDerivAt hτ hT hI1_cont
  have hwin_bounds : ∀ t ∈ Icc 0 T,
      0 ≤ (∫ s in (t - τ)..t, x s 1) ∧ (∫ s in (t - τ)..t, x s 1) ≤ τ * B := fun t ht ↦ by
    have htle : t - τ ≤ t := by linarith
    have hsub : uIcc (t - τ) t ⊆ Icc (-τ) T :=
      uIcc_of_le htle ▸ Icc_subset_Icc (by linarith [ht.1]) ht.2
    have hmono := intervalIntegral.integral_mono_on htle
      ((hI1_cont.mono hsub).intervalIntegrable (μ := volume)) intervalIntegrable_const
      fun s hs ↦ hI1_le_B s ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact ⟨intervalIntegral.integral_nonneg htle fun s hs ↦
      hnn s ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩ 1, by linarith⟩
  have hf_cont : ContinuousOn (populationDelayFunctional γ₁ τ x) (Icc 0 T) := by
    have heq_f : populationDelayFunctional γ₁ τ x =
        fun t ↦ (x t 0 + x t 1 + x t 2 + x t 3) + γ₁ * ∫ s in (t - τ)..t, x s 1 := by
      ext t; simp only [populationDelayFunctional_apply, totalPopulation_apply]
    rw [heq_f]; fun_prop
  have hf_exp : ∀ t ∈ Icc 0 T, populationDelayFunctional γ₁ τ x t ≤
      (a + α * γ₁ * τ * B) / α +
        (populationDelayFunctional γ₁ τ x 0 - (a + α * γ₁ * τ * B) / α) *
          Real.exp (-α * t) := fun t ht ↦
    le_div_add_sub_mul_exp_of_deriv_le (C := a + α * γ₁ * τ * B) hT hα hf_cont
      (fun s hs ↦ by
        rw [funext (populationDelayFunctional_def γ₁ τ x)]
        exact hasDerivAt_add_fn (hwN_d s hs) ((hwin_deriv s hs).const_mul γ₁))
      (fun s hs ↦ by
        have hsT : s ∈ Icc (-τ) T := ⟨by linarith [hs.1, hτ], hs.2.le⟩
        have hmul_win := mul_le_mul_of_nonneg_left (hwin_bounds s (Ioo_subset_Icc_self hs)).2
          (mul_nonneg hα.le hγ₁.le)
        have hm0 : α * x s 0 ≤ d * x s 0 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (hnn s hsT 0)
        have hm1 : α * x s 1 ≤ d₁ * x s 1 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (hnn s hsT 1)
        have hm2 : α * x s 2 ≤ (γ₂ + d₂) * x s 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (hnn s hsT 2)
        have hm3 : α * x s 3 ≤ d * x s 3 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (hnn s hsT 3)
        simp only [populationDelayFunctional_apply, totalPopulation_apply]
        linarith [hwN_le s hs]) ht
  have htot_le_M : ∀ t ∈ Icc 0 T,
      totalPopulation (x t) ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ := fun t ht ↦ by
    have hf_max := le_max_of_le_div_add_sub_mul_exp hα ht.1 (hf_exp t ht)
    have hf0_le : populationDelayFunctional γ₁ τ x 0 ≤ totalPopulation (φ 0) + γ₁ * τ * B := by
      simp only [populationDelayFunctional_apply, hx0]
      linarith [mul_le_mul_of_nonneg_left (hwin_bounds 0 ⟨le_rfl, hT⟩).2 hγ₁.le]
    have hdiv_eq : (a + α * γ₁ * τ * B) / α = a / α + γ₁ * τ * B := by
      have hne : α ≠ 0 := hα.ne'; field_simp
    have hN_le_f : totalPopulation (x t) ≤ populationDelayFunctional γ₁ τ x t := by
      simp only [populationDelayFunctional_apply]
      linarith [mul_nonneg hγ₁.le (hwin_bounds t ht).1]
    have hmax_le : max (populationDelayFunctional γ₁ τ x 0) ((a + α * γ₁ * τ * B) / α) ≤
        max (totalPopulation (φ 0)) (a / α) + γ₁ * τ * B := by
      rw [hdiv_eq]
      exact max_le (by linarith [hf0_le, le_max_left (totalPopulation (φ 0)) (a / α)])
        (by linarith [le_max_right (totalPopulation (φ 0)) (a / α)])
    exact (hN_le_f.trans (hf_max.trans hmax_le)).trans (le_max_right _ _)
  refine ⟨hf_exp, htot_le_M, fun t ht i ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [heq ⟨ht.1, ht0⟩]
    exact ((le_abs_self _).trans ((norm_le_pi_norm (φ t) i).trans
      (norm_apply_le_historySupNorm hφ_cont ⟨ht.1, ht0⟩))).trans (le_max_left _ _)
  · have hle_tot : x t i ≤ totalPopulation (x t) := by
      have h0 := hnn t ht 0; have h1 := hnn t ht 1; have h2 := hnn t ht 2; have h3 := hnn t ht 3
      rw [totalPopulation_apply]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    exact hle_tot.trans (htot_le_M t ⟨(not_le.mp ht0).le, ht.2⟩)

private lemma solOn_bounds (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hφ : IsNonnegHistory τ φ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x) :
    let α := populationDecayRate d γ₂ d₁ d₂
    let B := strainOneUniformBound a d d₁ τ φ
    (∀ t ∈ Icc 0 T, populationDelayFunctional γ₁ τ x t ≤ (a + α * γ₁ * τ * B) / α +
        (populationDelayFunctional γ₁ τ x 0 - (a + α * γ₁ * τ * B) / α) * Real.exp (-α * t)) ∧
      (∀ t ∈ Icc 0 T, totalPopulation (x t) ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) ∧
      (∀ t ∈ Icc (-τ) T, ∀ i, x t i ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) := by
  have hnn : ∀ s ∈ Icc (-τ) T, ∀ i, 0 ≤ x s i := fun s hs ↦
    mem_nonnegStateSet_iff.mp (mem_nonnegStateSet_of_isConstantDelaySolOn ha hγ₁ hτ hφ hx hs)
  exact delay_functional_and_uniform_bounds_on_Icc (a := a) hd hγ₁ hγ₂ hd₁ hd₂ hτ hT hφ
    hx.eqOn hx.continuousOn hnn
    (fun s hs ↦ hasDerivAt_add_fn (hasDerivAt_coord hx hs 0) (hasDerivAt_coord hx hs 1))
    (fun s hs ↦ by
      have hsT : s ∈ Icc (-τ) T := ⟨by linarith [hs.1, hτ], hs.2.le⟩
      simp only [competitionStepField_zero, competitionStepField_one]
      linarith [mul_nonneg (mul_nonneg hβ₂.le (hnn s hsT 0)) (hnn s hsT 2),
        mul_nonneg hγ₁.le (hnn s hsT 1)])
    (fun s hs ↦ hasDerivAt_totalPop_of_coords (hasDerivAt_coord hx hs))
    (fun s _ ↦ by
      simp only [competitionStepField_zero, competitionStepField_one, competitionStepField_two,
        competitionStepField_three]; linarith)

/-- Exponential upper bound on `populationDelayFunctional` along a finite-horizon constant-delay
solution starting from a nonnegative history. -/
theorem populationDelayFunctional_le_of_isConstantDelaySolOn
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let α := populationDecayRate d γ₂ d₁ d₂
    let B := strainOneUniformBound a d d₁ τ φ
    populationDelayFunctional γ₁ τ x t ≤
      (a + α * γ₁ * τ * B) / α +
        (populationDelayFunctional γ₁ τ x 0 - (a + α * γ₁ * τ * B) / α) * Real.exp (-α * t) :=
  (solOn_bounds ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ (ht.1.trans ht.2) hφ hx).1 t ht

/-- Exponential upper bound on `populationDelayFunctional` along a global retarded solution
starting from a nonnegative history. -/
theorem populationDelayFunctional_le_of_isGlobalRetardedSol
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    {t : ℝ} (ht : 0 ≤ t) :
    let α := populationDecayRate d γ₂ d₁ d₂
    let B := strainOneUniformBound a d d₁ τ φ
    populationDelayFunctional γ₁ τ x t ≤
      (a + α * γ₁ * τ * B) / α +
        (populationDelayFunctional γ₁ τ x 0 - (a + α * γ₁ * τ * B) / α) * Real.exp (-α * t) :=
  populationDelayFunctional_le_of_isConstantDelaySolOn ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ
    (to_solOn hx t) ⟨ht, le_rfl⟩

/-- Uniform upper bounds on `totalPopulation (x t)` (`t ∈ [0, T]`) and every coordinate `x t i`
(`t ∈ [-τ, T]`) along a finite-horizon constant-delay solution starting from a nonnegative
history. -/
theorem totalPopulation_and_coord_le_of_isConstantDelaySolOn
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsConstantDelaySolOn τ T (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x) :
    (∀ t ∈ Icc 0 T, totalPopulation (x t) ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) ∧
      (∀ t ∈ Icc (-τ) T, ∀ i, x t i ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨fun _ ht ↦ absurd (ht.1.trans ht.2) hT.not_ge, fun t ht i ↦ ?_⟩
    have ht0 : t ∈ Icc (-τ) 0 := ⟨ht.1, ht.2.trans hT.le⟩
    rw [hx.eqOn ht0]
    exact ((le_abs_self _).trans ((norm_le_pi_norm (φ t) i).trans
      (norm_apply_le_historySupNorm (isNonnegHistory_iff.mp hφ).1 ht0))).trans (le_max_left _ _)
  · exact (solOn_bounds ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hT hφ hx).2

/-- Uniform upper bounds on `totalPopulation (x t)` (`t ≥ 0`), every coordinate `x t i` (`t ≥ -τ`),
and metric boundedness of `x '' Ici 0` and `x '' Ici (-τ)` along any global retarded solution
starting from a nonnegative history. -/
theorem totalPopulation_and_coord_le_of_isGlobalRetardedSol
    (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ)
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x) :
    (∀ t ≥ 0, totalPopulation (x t) ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) ∧
      (∀ t ≥ -τ, ∀ i, x t i ≤ populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ) ∧
      Bornology.IsBounded (x '' Ici 0) ∧
      Bornology.IsBounded (x '' Ici (-τ)) := by
  let M := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  have hM_nn : 0 ≤ M := (historySupNorm_nonneg τ φ).trans (le_max_left _ _)
  have htot : ∀ t ≥ 0, totalPopulation (x t) ≤ M := fun t ht ↦
    (totalPopulation_and_coord_le_of_isConstantDelaySolOn ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ
      (to_solOn hx t)).1 t ⟨ht, le_rfl⟩
  have hcoord : ∀ t ≥ -τ, ∀ i, x t i ≤ M := fun t ht i ↦
    (totalPopulation_and_coord_le_of_isConstantDelaySolOn ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ
      (to_solOn hx (max t 0))).2 t ⟨ht, le_max_left t 0⟩ i
  have hnorm : ∀ t ≥ -τ, ‖x t‖ ≤ M := fun t ht ↦
    (pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ by
      have hnn := mem_nonnegStateSet_iff.mp
        (mem_nonnegStateSet_of_isGlobalRetardedSol ha hγ₁ hτ hφ hx ht) i
      rw [Real.norm_of_nonneg hnn]; exact hcoord t ht i
  have hbdd_delay : Bornology.IsBounded (x '' Ici (-τ)) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, forall_mem_image.mpr fun t ht ↦ hnorm t ht⟩
  exact ⟨htot, hcoord,
    hbdd_delay.subset (image_mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))), hbdd_delay⟩

end Boundedness

/-! ### 5. Global Existence and Uniqueness on `[-τ, ∞)` and `[0, ∞)` -/

private def clampBox (R u : ℝ) : ℝ := max 0 (min u R)

private lemma clampBox_nonneg (R u : ℝ) : 0 ≤ clampBox R u := le_max_left 0 (min u R)
private lemma clampBox_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clampBox R u ≤ R :=
  max_le hR (min_le_right u R)

private lemma clampBox_of_nonpos {R u : ℝ} (hR : 0 ≤ R) (hu : u ≤ 0) : clampBox R u = 0 := by
  rw [clampBox, min_eq_left (hu.trans hR), max_eq_left hu]

private lemma clampBox_of_mem_Icc {R u : ℝ} (hu : u ∈ Icc 0 R) : clampBox R u = u := by
  rw [clampBox, min_eq_left hu.2, max_eq_right hu.1]

private lemma clampBox_le_self_of_nonneg (R : ℝ) {u : ℝ} (hu : 0 ≤ u) : clampBox R u ≤ u :=
  max_le hu (min_le_left u R)

private lemma abs_clampBox_sub_le (R u v : ℝ) : |clampBox R u - clampBox R v| ≤ |u - v| := by
  have hmin : |min u R - min v R| ≤ |u - v| := by
    rcases le_total u R with hu | hu <;> rcases le_total v R with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
        by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, hx, hy] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
        by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
  exact (hmax (min u R) (min v R)).trans hmin

private lemma abs_clampBox_mul_sub_le {R : ℝ} (hR : 0 ≤ R) (u₁ v₁ u₂ v₂ : ℝ) :
    |clampBox R u₁ * clampBox R v₁ - clampBox R u₂ * clampBox R v₂| ≤
      R * |u₁ - u₂| + R * |v₁ - v₂| := by
  rw [show clampBox R u₁ * clampBox R v₁ - clampBox R u₂ * clampBox R v₂ =
      (clampBox R u₁ - clampBox R u₂) * clampBox R v₁ +
        clampBox R u₂ * (clampBox R v₁ - clampBox R v₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (clampBox_nonneg R v₁), abs_of_nonneg (clampBox_nonneg R u₂)]
  linarith [mul_le_mul (abs_clampBox_sub_le R u₁ u₂) (clampBox_le hR v₁)
      (clampBox_nonneg R v₁) (abs_nonneg _),
    mul_le_mul (clampBox_le hR u₂) (abs_clampBox_sub_le R v₁ v₂) (abs_nonneg _) hR]

private lemma mul_sub_bounds {c M u v : ℝ} (hc : 0 ≤ c) (h : |u - v| ≤ M) :
    -(c * M) ≤ c * u - c * v ∧ c * u - c * v ≤ c * M := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 hc],
    by linarith [mul_le_mul_of_nonneg_left h2 hc]⟩

private def clampedStepField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ R : ℝ) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with
    | 0 => a - d * x 0 - β₁ * (clampBox R (x 0) * clampBox R (x 1)) -
        β₂ * (clampBox R (x 0) * clampBox R (x 2))
    | 1 => β₁ * (clampBox R (x 0) * clampBox R (x 1)) - (γ₁ + d₁) * x 1
    | 2 => β₂ * (clampBox R (x 0) * clampBox R (x 2)) +
        β₂ * (clampBox R (x 3) * clampBox R (x 2)) - (γ₂ + d₂) * x 2
    | 3 => γ₁ * clampBox R (y 1) - β₂ * (clampBox R (x 3) * clampBox R (x 2)) - d * x 3

private def clampedRetardedField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ : ℝ)
    (φ : ℝ → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  clampedStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R (φ 0) (φ (-τ))

private lemma clampedStepField_eq_competitionStepField {a d β₁ β₂ γ₁ γ₂ d₁ d₂ R : ℝ}
    {x y : Fin 4 → ℝ} (hx : ∀ i, x i ∈ Icc 0 R) (hy : y 1 ∈ Icc 0 R) :
    clampedStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R x y =
      competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y := by
  ext i; fin_cases i <;>
    simp only [clampedStepField, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      competitionStepField_zero, competitionStepField_one, competitionStepField_two,
      competitionStepField_three, clampBox_of_mem_Icc (hx 0), clampBox_of_mem_Icc (hx 1),
      clampBox_of_mem_Icc (hx 2), clampBox_of_mem_Icc (hx 3), clampBox_of_mem_Icc hy] <;>
    ring

private lemma isRetardedLipschitz_clampedRetardedField {a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ : ℝ}
    (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hR : 0 ≤ R) (hτ : 0 ≤ τ) :
    IsRetardedLipschitz (clampedRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ) τ
      (d + γ₁ + d₁ + γ₂ + d₂ + 2 * β₁ * R + 4 * β₂ * R) := by
  let L := d + γ₁ + d₁ + γ₂ + d₂ + 2 * β₁ * R + 4 * β₂ * R
  have hL : 0 ≤ L := by positivity
  refine ⟨hL, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  let S := historySupNorm τ (φ₁ - φ₂)
  have hS_nn : 0 ≤ S := historySupNorm_nonneg _ _
  have h0_le (i : Fin 4) : |φ₁ 0 i - φ₂ 0 i| ≤ S :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0) i).trans
      (norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨neg_nonpos.mpr hτ, le_rfl⟩)
  have hτ_le : |φ₁ (-τ) 1 - φ₂ (-τ) 1| ≤ S :=
    (norm_le_pi_norm ((φ₁ - φ₂) (-τ)) 1).trans
      (norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨le_rfl, neg_nonpos.mpr hτ⟩)
  have hquad (i j : Fin 4) : |clampBox R (φ₁ 0 i) * clampBox R (φ₁ 0 j) -
      clampBox R (φ₂ 0 i) * clampBox R (φ₂ 0 j)| ≤ 2 * (R * S) :=
    (abs_clampBox_mul_sub_le hR _ _ _ _).trans
      (by linarith [mul_le_mul_of_nonneg_left (h0_le i) hR, mul_le_mul_of_nonneg_left (h0_le j) hR])
  obtain ⟨hd0₁, hd0₂⟩ := mul_sub_bounds hd.le (h0_le 0)
  obtain ⟨hd3₁, hd3₂⟩ := mul_sub_bounds hd.le (h0_le 3)
  obtain ⟨h1₁, h1₂⟩ := mul_sub_bounds (by positivity : 0 ≤ γ₁ + d₁) (h0_le 1)
  obtain ⟨h2₁, h2₂⟩ := mul_sub_bounds (by positivity : 0 ≤ γ₂ + d₂) (h0_le 2)
  obtain ⟨hdel₁, hdel₂⟩ := mul_sub_bounds hγ₁.le ((abs_clampBox_sub_le R _ _).trans hτ_le)
  obtain ⟨hc01₁, hc01₂⟩ := mul_sub_bounds hβ₁.le (hquad 0 1)
  obtain ⟨hc02₁, hc02₂⟩ := mul_sub_bounds hβ₂.le (hquad 0 2)
  obtain ⟨hc32₁, hc32₂⟩ := mul_sub_bounds hβ₂.le (hquad 3 2)
  have he1 : (γ₁ + d₁) * S = γ₁ * S + d₁ * S := add_mul _ _ _
  have he2 : (γ₂ + d₂) * S = γ₂ * S + d₂ * S := add_mul _ _ _
  have he01 : β₁ * (2 * (R * S)) = 2 * (β₁ * R * S) := by ring
  have he02 : β₂ * (2 * (R * S)) = 2 * (β₂ * R * S) := by ring
  have hd_S : 0 ≤ d * S := mul_nonneg hd.le hS_nn
  have hγ₁_S : 0 ≤ γ₁ * S := mul_nonneg hγ₁.le hS_nn
  have hd₁_S : 0 ≤ d₁ * S := mul_nonneg hd₁.le hS_nn
  have hγ₂_S : 0 ≤ γ₂ * S := mul_nonneg hγ₂.le hS_nn
  have hd₂_S : 0 ≤ d₂ * S := mul_nonneg hd₂.le hS_nn
  have hβ₁R_S : 0 ≤ β₁ * R * S := mul_nonneg (mul_nonneg hβ₁.le hR) hS_nn
  have hβ₂R_S : 0 ≤ β₂ * R * S := mul_nonneg (mul_nonneg hβ₂.le hR) hS_nn
  have hLS : L * S = d * S + γ₁ * S + d₁ * S + γ₂ * S + d₂ * S +
      2 * (β₁ * R * S) + 4 * (β₂ * R * S) := by dsimp only [L]; ring
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL hS_nn)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, hLS]; fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, clampedRetardedField,
      clampedStepField] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Global existence and uniqueness on `[-τ, ∞)`**: for positive parameters `a, d, β₁, β₂, γ₁,
γ₂, d₁, d₂`, delay `0 ≤ τ`, and any continuous nonnegative initial history `φ` on `[-τ, 0]`,
`competitionRetardedField` admits a global retarded solution `x` staying in `nonnegStateSet` for
all `t ≥ -τ`, and every global retarded solution from `φ` coincides with `x` on `[-τ, ∞)`. -/
theorem existsUnique_nonneg_isGlobalRetardedSol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) :
    ∃ x : ℝ → (Fin 4 → ℝ),
      IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x ∧
        (∀ t ∈ Ici (-τ), x t ∈ nonnegStateSet) ∧
        ∀ y : ℝ → (Fin 4 → ℝ),
          IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ y →
          EqOn y x (Ici (-τ)) := by
  let M := populationUniformBound a d γ₁ γ₂ d₁ d₂ τ φ
  let R := M + 1
  have hM_nn : 0 ≤ M := (historySupNorm_nonneg τ φ).trans (le_max_left _ _)
  have hR_nn : 0 ≤ R := by linarith
  have hLip := isRetardedLipschitz_clampedRetardedField (a := a) (R := R)
    hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hR_nn hτ
  obtain ⟨x, hx⟩ := exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ hLip
    (isNonnegHistory_iff.mp hφ).1
  have hx_nn : ∀ t ∈ Ici (-τ), ∀ i, 0 ≤ x t i := fun t ht i ↦ by
    by_cases ht0 : t ≤ 0
    · exact hx.eqOn ⟨ht, ht0⟩ ▸ (isNonnegHistory_iff.mp hφ).2 t ⟨ht, ht0⟩ i
    · have hy_cont : ContinuousOn (fun s ↦ -x s i) (Ici 0) :=
        ((continuous_apply i).comp_continuousOn hx.continuousOn).neg.mono
          (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))
      have hy_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ -x r i)
          (-(clampedRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ (historySegment x s) i))
          (Ici s) s := fun s hs ↦
        (((hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt s hs)) i).neg).mono (Ici_subset_Ici.mpr hs)
      have hy0 : -x 0 i ≤ 0 := by
        have hφ0 := (isNonnegHistory_iff.mp hφ).2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩ i
        rw [hx.apply_zero hτ]; linarith
      have hle := le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont hy_deriv hy0 (fun s _ hgt ↦ ?_)
        t (not_le.mp ht0).le
      · linarith
      · fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hgt <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, clampedRetardedField,
            clampedStepField, historySegment_apply] <;>
          rw [add_zero, clampBox_of_nonpos hR_nn (neg_pos.mp hgt).le] <;>
          nlinarith [clampBox_nonneg R (x (s + -τ) 1)]
  have hx_le_R : ∀ t ∈ Ici (-τ), ∀ i, x t i ∈ Icc 0 R := fun t ht i ↦ by
    let T := max t 0
    have hcoord_d : ∀ s ∈ Ioo 0 T, ∀ j, HasDerivAt (fun u ↦ x u j)
        (clampedStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R (x s) (x (s - τ)) j) s := fun s hs j ↦ by
      simpa only [clampedRetardedField, historySegment_apply, add_zero, ← sub_eq_add_neg] using
        (hasDerivAt_pi.mp (hx.hasDerivAt hs.1)) j
    have hle_M := (delay_functional_and_uniform_bounds_on_Icc (a := a) hd hγ₁ hγ₂ hd₁ hd₂ hτ
      (le_max_right t 0) hφ hx.eqOn (hx.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ hx_nn s hs.1)
      (fun s hs ↦ hasDerivAt_add_fn (hcoord_d s hs 0) (hcoord_d s hs 1))
      (fun s hs ↦ by
        dsimp only [clampedStepField]
        have hs_mem : s ∈ Ici (-τ) := mem_Ici.mpr (by linarith [hs.1, hτ])
        linarith [mul_nonneg hβ₂.le (mul_nonneg (clampBox_nonneg R (x s 0))
          (clampBox_nonneg R (x s 2))), mul_nonneg hγ₁.le (hx_nn s hs_mem 1)])
      (fun s hs ↦ hasDerivAt_totalPop_of_coords (hcoord_d s hs))
      (fun s hs ↦ by
        dsimp only [clampedStepField]
        have hdel_mem : s - τ ∈ Ici (-τ) := mem_Ici.mpr (by linarith [hs.1])
        linarith [mul_le_mul_of_nonneg_left
          (clampBox_le_self_of_nonneg R (hx_nn (s - τ) hdel_mem 1)) hγ₁.le])).2.2
      t ⟨ht, le_max_left t 0⟩ i
    exact ⟨hx_nn t ht i, hle_M.trans (by linarith : M ≤ R)⟩
  have hx_unclamped : IsGlobalRetardedSol τ
      (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x :=
    ⟨hx.eqOn, hx.continuousOn, fun t ht ↦ by
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have heq : clampedRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ (historySegment x t) =
          competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (historySegment x t) := by
        simp only [clampedRetardedField, competitionRetardedField_apply, historySegment_apply,
          add_zero]
        exact clampedStepField_eq_competitionStepField
          (hx_le_R t (mem_Ici.mpr (by linarith))) (hx_le_R (t + -τ) (mem_Ici.mpr (by linarith)) 1)
      exact heq ▸ hx.hasDerivWithinAt t ht⟩
  refine ⟨x, hx_unclamped, fun t ht ↦ mem_nonnegStateSet_iff.mpr (hx_nn t ht), fun y hy ↦ ?_⟩
  have hy_nn : ∀ t ∈ Ici (-τ), ∀ i, 0 ≤ y t i := fun t ht ↦
    mem_nonnegStateSet_iff.mp (mem_nonnegStateSet_of_isGlobalRetardedSol ha hγ₁ hτ hφ hy ht)
  have hy_M := (totalPopulation_and_coord_le_of_isGlobalRetardedSol ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂
    hτ hφ hy).2.1
  have hy_clamped : IsGlobalRetardedSol τ
      (clampedRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ) φ y :=
    ⟨hy.eqOn, hy.continuousOn, fun t ht ↦ by
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have heq : clampedRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ R τ (historySegment y t) =
          competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (historySegment y t) := by
        simp only [clampedRetardedField, competitionRetardedField_apply, historySegment_apply,
          add_zero]
        exact clampedStepField_eq_competitionStepField
          (fun i ↦ ⟨hy_nn t (mem_Ici.mpr (by linarith)) i,
            (hy_M t (by linarith) i).trans (by linarith)⟩)
          ⟨hy_nn (t + -τ) (mem_Ici.mpr (by linarith)) 1,
            (hy_M (t + -τ) (by linarith) 1).trans (by linarith)⟩
      exact heq.symm ▸ hy.hasDerivWithinAt t ht⟩
  exact eqOn_of_isGlobalRetardedSol hτ hLip hy_clamped hx (eqOn_refl φ (Icc (-τ) 0))

/-- **Global existence and uniqueness in constant-delay form**: for positive parameters, delay
`0 ≤ τ`, and any continuous nonnegative initial history `φ` on `[-τ, 0]`, `competitionDelayField`
admits a unique global constant-delay solution on `[-τ, ∞)`, and it stays in `nonnegStateSet`. -/
theorem existsUnique_nonneg_isGlobalConstantDelaySol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ} {φ : ℝ → (Fin 4 → ℝ)}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hτ : 0 ≤ τ) (hφ : IsNonnegHistory τ φ) :
    ∃ x : ℝ → (Fin 4 → ℝ),
      IsGlobalConstantDelaySol τ (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ x ∧
        (∀ t ∈ Ici (-τ), x t ∈ nonnegStateSet) ∧
        ∀ y : ℝ → (Fin 4 → ℝ),
          IsGlobalConstantDelaySol τ (competitionDelayField a d β₁ β₂ γ₁ γ₂ d₁ d₂) φ y →
          EqOn y x (Ici (-τ)) := by
  obtain ⟨x, hx, hnn, huniq⟩ := existsUnique_nonneg_isGlobalRetardedSol
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ
  exact ⟨x, (isGlobalConstantDelaySol_competition_iff hτ φ x).mpr hx, hnn,
    fun y hy ↦ huniq y ((isGlobalConstantDelaySol_competition_iff hτ φ y).mp hy)⟩

/-- **Zero-delay global existence and uniqueness on `[0, ∞)`**: for positive parameters and any
`x₀ ∈ nonnegStateSet`, `competitionODEField` admits a global forward ODE solution staying in
`nonnegStateSet`, and every global forward ODE solution starting from `x₀` coincides with it on
`[0, ∞)`. -/
theorem existsUnique_nonneg_isGlobalForwardODESol
    {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hx₀ : x₀ ∈ nonnegStateSet) :
    ∃ x : ℝ → (Fin 4 → ℝ),
      IsGlobalForwardODESol (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) nonnegStateSet x₀ x ∧
        ∀ y : ℝ → (Fin 4 → ℝ),
          IsGlobalForwardODESol (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) univ x₀ y →
          EqOn y x (Ici 0) := by
  have hφ : IsNonnegHistory 0 (fun _ ↦ x₀) :=
    isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ mem_nonnegStateSet_iff.mp hx₀ i⟩
  obtain ⟨x, hx, hnn, huniq⟩ := existsUnique_nonneg_isGlobalRetardedSol
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hφ
  refine ⟨x, (isGlobalForwardODESol_nonnegStateSet_iff_zero a d β₁ β₂ γ₁ γ₂ d₁ d₂ x₀ x).mpr
    ⟨hx, fun t ht ↦ hnn t (by simpa only [neg_zero] using ht)⟩, fun y hy ↦ ?_⟩
  simpa only [neg_zero] using huniq y
    ((isGlobalRetardedSol_zero_iff_isGlobalForwardODESol_univ a d β₁ β₂ γ₁ γ₂ d₁ d₂
      (fun _ ↦ x₀) y).mpr hy)

/-- Concrete biological counterexample (`a = 10`, `d = 1/20`, `β₁ = β₂ = 3/1000`, `γ₁ = 1/4`,
`γ₂ = 1/5`, `d₁ = d₂ = 3/20`, satisfying `d ≤ d₁`, `d ≤ d₂`, and `N(0) = a / d`):
for every `τ > 0` and constant history `φ _ = ![198, 1, 1, 0]`, the unique global retarded
solution `x` has `0 < x τ 3` and `0 < x (τ / 2) 3`, whereas `paperDisplayedRecoveredIntegral`
vanishes at `t = τ` and is strictly negative at `t = τ / 2`; and for `τ = 0` with
`φ' _ = ![197, 1, 1, 1]`,
`x' 0 3 = 1 ≠ 0 = paperDisplayedRecoveredIntegral (3/1000) (1/4) (1/20) 0 x' 0`. -/
theorem not_recovered_eq_paperDisplayedRecoveredIntegral_witness :
    let a : ℝ := 10; let d : ℝ := 1 / 20; let β₁ : ℝ := 3 / 1000; let β₂ : ℝ := 3 / 1000
    let γ₁ : ℝ := 1 / 4; let γ₂ : ℝ := 1 / 5; let d₁ : ℝ := 3 / 20; let d₂ : ℝ := 3 / 20
    let φ : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![198, 1, 1, 0]
    let φ' : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![197, 1, 1, 1]
    d ≤ d₁ ∧ d ≤ d₂ ∧
      0 < φ 0 0 ∧ 0 < φ 0 1 ∧ 0 ≤ φ 0 2 ∧ 0 ≤ φ 0 3 ∧ totalPopulation (φ 0) = a / d ∧
      0 < φ' 0 0 ∧ 0 < φ' 0 1 ∧ 0 ≤ φ' 0 2 ∧ 0 < φ' 0 3 ∧ totalPopulation (φ' 0) = a / d ∧
      (∀ τ > 0, IsNonnegHistory τ φ ∧ ∃ x : ℝ → (Fin 4 → ℝ),
        IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x ∧
          0 < x τ 3 ∧
          paperDisplayedRecoveredIntegral β₂ γ₁ d τ x τ = 0 ∧
          x τ 3 ≠ paperDisplayedRecoveredIntegral β₂ γ₁ d τ x τ ∧
          0 < x (τ / 2) 3 ∧
          paperDisplayedRecoveredIntegral β₂ γ₁ d τ x (τ / 2) < 0 ∧
          x (τ / 2) 3 ≠ paperDisplayedRecoveredIntegral β₂ γ₁ d τ x (τ / 2)) ∧
      (IsNonnegHistory 0 φ' ∧ ∃ x' : ℝ → (Fin 4 → ℝ),
        IsGlobalRetardedSol 0 (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) φ' x' ∧
          x' 0 3 = 1 ∧
          paperDisplayedRecoveredIntegral β₂ γ₁ d 0 x' 0 = 0 ∧
          x' 0 3 ≠ paperDisplayedRecoveredIntegral β₂ γ₁ d 0 x' 0) := by
  dsimp only
  have htot : totalPopulation (![198, 1, 1, 0] : Fin 4 → ℝ) = 10 / (1 / 20) := by
    rw [totalPopulation_apply]; norm_num
  have htot' : totalPopulation (![197, 1, 1, 1] : Fin 4 → ℝ) = 10 / (1 / 20) := by
    rw [totalPopulation_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, htot,
    by norm_num, by norm_num, by norm_num, by norm_num, htot', fun τ hτ ↦ ?_, ?_⟩
  · let φ : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![198, 1, 1, 0]
    have hφ : IsNonnegHistory τ φ := isNonnegHistory_iff.mpr
      ⟨continuousOn_const, fun _ _ i ↦ by fin_cases i <;> dsimp only [φ] <;> norm_num⟩
    obtain ⟨x, hx, hnn, _⟩ := existsUnique_nonneg_isGlobalRetardedSol
      (a := 10) (d := 1 / 20) (β₁ := 3 / 1000) (β₂ := 3 / 1000)
      (γ₁ := 1 / 4) (γ₂ := 1 / 5) (d₁ := 3 / 20) (d₂ := 3 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ.le hφ
    let M : ℝ := populationUniformBound 10 (1 / 20) (1 / 4) (1 / 5) (3 / 20) (3 / 20) τ φ
    have hM := (totalPopulation_and_coord_le_of_isGlobalRetardedSol
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hτ.le hφ hx).2.1
    have hM_nn : 0 ≤ M := (historySupNorm_nonneg τ φ).trans (le_max_left _ _)
    let q : ℝ → ℝ := fun s ↦ (3 / 1000 : ℝ) * x s 2 + 1 / 20
    have hq_cont : ContinuousOn q (Icc 0 τ) := by
      have hx2 : ContinuousOn (fun s ↦ x s 2) (Icc 0 τ) :=
        ((continuous_apply 2).comp_continuousOn hx.continuousOn).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le)))
      fun_prop
    have hq_int : IntervalIntegrable q volume 0 τ :=
      (uIcc_of_le hτ.le ▸ hq_cont).intervalIntegrable
    let Q : ℝ → ℝ := fun w ↦ ∫ s in (0 : ℝ)..w, q s
    have hQ_cont : ContinuousOn Q (Icc 0 τ) := by
      simpa only [Q, uIcc_of_le hτ.le] using
        intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
    let g : ℝ → ℝ → ℝ := fun t u ↦
      (1 / 4 : ℝ) * x u 1 * Real.exp (-(∫ s in (u + τ)..t, q s))
    have hg_cont : ∀ {t : ℝ}, t ∈ Icc 0 τ → ContinuousOn (g t) (Icc (-τ) 0) := by
      intro t ht
      have hx1 : ContinuousOn (fun u ↦ x u 1) (Icc (-τ) 0) :=
        ((continuous_apply 1).comp_continuousOn hx.continuousOn).mono Icc_subset_Ici_self
      have hQu : ContinuousOn (fun u ↦ Q (u + τ)) (Icc (-τ) 0) :=
        hQ_cont.comp (continuous_id.add continuous_const).continuousOn
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcont_rhs : ContinuousOn
          (fun u ↦ (1 / 4 : ℝ) * x u 1 * Real.exp (-(Q t - Q (u + τ)))) (Icc (-τ) 0) :=
        (continuousOn_const.mul hx1).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hQu).neg)
      refine hcont_rhs.congr fun u hu ↦ ?_
      have huτ : u + τ ∈ Icc 0 τ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h1 : IntervalIntegrable q volume 0 (u + τ) := hq_int.mono_set
        (by rw [uIcc_of_le hτ.le]; exact uIcc_subset_Icc ⟨le_rfl, hτ.le⟩ huτ)
      have h2 : IntervalIntegrable q volume (u + τ) t :=
        hq_int.mono_set (by rw [uIcc_of_le hτ.le]; exact uIcc_subset_Icc huτ ht)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [g, Q]
      rw [show ∫ s in (u + τ)..t, q s = Q t - Q (u + τ) by dsimp only [Q]; linarith]
    have hg_lb : ∀ {t : ℝ}, t ∈ Icc 0 τ → ∀ {u : ℝ}, u ∈ Icc (-τ) 0 → u + τ ≤ t →
        (1 / 4 : ℝ) * Real.exp (-(((3 / 1000 : ℝ) * M + 1 / 20) * τ)) ≤ g t u := by
      intro t ht u hu hut
      have hx1 : x u 1 = 1 := by rw [hx.eqOn hu]; norm_num [φ]
      have h_upper : ∫ s in (u + τ)..t, q s ≤ ((3 / 1000 : ℝ) * M + 1 / 20) * τ := by
        have hint_c : ∫ _ in (u + τ)..t, ((3 / 1000 : ℝ) * M + 1 / 20) =
            ((3 / 1000 : ℝ) * M + 1 / 20) * (t - (u + τ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hle_c : ∫ s in (u + τ)..t, q s ≤
            ∫ _ in (u + τ)..t, ((3 / 1000 : ℝ) * M + 1 / 20) := by
          refine intervalIntegral.integral_mono_on hut
            (hq_int.mono_set (by
              rw [uIcc_of_le hτ.le]
              exact uIcc_subset_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩ ht))
            intervalIntegrable_const fun s hs ↦ ?_
          dsimp only [q]
          have hs_le : x s 2 ≤ M := hM s (by linarith [hu.1, hs.1, hτ]) 2
          linarith
        have hlen : t - (u + τ) ≤ τ := by linarith [ht.2, hu.1]
        have hmul_le : ((3 / 1000 : ℝ) * M + 1 / 20) * (t - (u + τ)) ≤
            ((3 / 1000 : ℝ) * M + 1 / 20) * τ :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        linarith
      dsimp only [g]; rw [hx1, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    let c : ℝ := (1 / 4 : ℝ) * Real.exp (-(((3 / 1000 : ℝ) * M + 1 / 20) * τ))
    have hc : 0 < c := by positivity
    have hxτ_rec := recovered_eq_shifted_of_isGlobalRetardedSol hτ.le hx hτ.le
    have hx03 : x 0 3 = 0 := by rw [hx.apply_zero hτ.le]; norm_num [φ]
    rw [hx03, zero_mul, zero_add, sub_self] at hxτ_rec
    have hxτ_ge : τ * c ≤ x τ 3 := by
      have hint_c : ∫ _ in (-τ)..0, c = τ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hxτ_rec, ← hint_c]
      refine intervalIntegral.integral_mono_on (neg_nonpos.mpr hτ.le) intervalIntegrable_const
        ((uIcc_of_le (neg_nonpos.mpr hτ.le) ▸ hg_cont ⟨hτ.le, le_rfl⟩).intervalIntegrable)
        fun u hu ↦ hg_lb ⟨hτ.le, le_rfl⟩ hu (by linarith [hu.2])
    have hxτ_pos : 0 < x τ 3 := (mul_pos hτ hc).trans_le hxτ_ge
    have hpτ_eq : paperDisplayedRecoveredIntegral (3 / 1000) (1 / 4) (1 / 20) τ x τ = 0 := by
      simp [paperDisplayedRecoveredIntegral_apply]
    have hhalf_mem : τ / 2 ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have hxhalf_rec := recovered_eq_shifted_of_isGlobalRetardedSol hτ.le hx hhalf_mem.1
    rw [hx03, zero_mul, zero_add, show τ / 2 - τ = -(τ / 2) by ring] at hxhalf_rec
    have hxhalf_ge : (τ / 2) * c ≤ x (τ / 2) 3 := by
      have hint_c : ∫ _ in (-τ)..(-(τ / 2)), c = (τ / 2) * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hxhalf_rec, ← hint_c]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hg_cont hhalf_mem).mono (by
          rw [uIcc_of_le (by linarith : -τ ≤ -(τ / 2))]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
        fun u hu ↦ hg_lb hhalf_mem ⟨hu.1, hu.2.trans (by linarith)⟩ (by linarith [hu.2])
    have hxhalf_pos : 0 < x (τ / 2) 3 := (mul_pos (half_pos hτ) hc).trans_le hxhalf_ge
    have hphalf_neg :
        paperDisplayedRecoveredIntegral (3 / 1000) (1 / 4) (1 / 20) τ x (τ / 2) < 0 := by
      rw [paperDisplayedRecoveredIntegral_apply, show τ / 2 - τ = -(τ / 2) by ring,
        intervalIntegral.integral_symm]
      have hint_lb : (τ / 2) * (1 / 4 : ℝ) ≤ ∫ u in (-(τ / 2))..0, g (τ / 2) u := by
        have hint_c : ∫ _ in (-(τ / 2))..0, (1 / 4 : ℝ) = (τ / 2) * (1 / 4 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hint_c]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hg_cont hhalf_mem).mono (by
            rw [uIcc_of_le (by linarith : -(τ / 2) ≤ 0)]
            exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
          fun u hu ↦ ?_
        have hu_mem : u ∈ Icc (-τ) 0 := ⟨by linarith [hu.1], hu.2⟩
        have hx1 : x u 1 = 1 := by rw [hx.eqOn hu_mem]; norm_num [φ]
        have hint_nonneg : 0 ≤ ∫ s in (τ / 2)..(u + τ), q s := by
          refine intervalIntegral.integral_nonneg (by linarith [hu.1]) fun s hs ↦ ?_
          have hs2 : 0 ≤ x s 2 :=
            mem_nonnegStateSet_iff.mp (hnn s (mem_Ici.mpr (by linarith [hs.1, hτ]))) 2
          dsimp only [q]; positivity
        have hexp_ge : 1 ≤ Real.exp (-(∫ s in (u + τ)..(τ / 2), q s)) := by
          rw [intervalIntegral.integral_symm (a := τ / 2) (b := u + τ), neg_neg]
          exact Real.one_le_exp hint_nonneg
        dsimp only [g]; rw [hx1, mul_one]
        linarith
      linarith [mul_pos (half_pos hτ) (by norm_num : (0 : ℝ) < 1 / 4)]
    exact ⟨hφ, x, hx, hxτ_pos, hpτ_eq, ne_of_gt (hpτ_eq ▸ hxτ_pos),
      hxhalf_pos, hphalf_neg, ne_of_gt (hphalf_neg.trans hxhalf_pos)⟩
  · let φ' : ℝ → (Fin 4 → ℝ) := fun _ ↦ ![197, 1, 1, 1]
    have hφ' : IsNonnegHistory 0 φ' := isNonnegHistory_iff.mpr
      ⟨continuousOn_const, fun _ _ i ↦ by fin_cases i <;> dsimp only [φ'] <;> norm_num⟩
    obtain ⟨x', hx', _, _⟩ := existsUnique_nonneg_isGlobalRetardedSol
      (a := 10) (d := 1 / 20) (β₁ := 3 / 1000) (β₂ := 3 / 1000)
      (γ₁ := 1 / 4) (γ₂ := 1 / 5) (d₁ := 3 / 20) (d₂ := 3 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hφ'
    have hx'03 : x' 0 3 = 1 := by rw [hx'.apply_zero le_rfl]; norm_num [φ']
    have hp0_eq : paperDisplayedRecoveredIntegral (3 / 1000) (1 / 4) (1 / 20) 0 x' 0 = 0 := by
      simp [paperDisplayedRecoveredIntegral_apply]
    exact ⟨hφ', x', hx', hx'03, hp0_eq, by linarith⟩

end Papers.arxiv_2209_07563
