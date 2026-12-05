module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs
public import Papers.arxiv_2211_06359.OrnsteinUhlenbeck
public import Papers.arxiv_2211_06359.SmoothnessExamples

import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Counterexample to Off-Origin Smoothness Transference in Section 4.1

This file formalizes a self-contained counterexample showing that the claim in Section 4.1
(`\label{S_OU}`, p. 16 of `arXiv:2211.06359v1`)—that for `f̃(x) = exp(-‖x‖² / 2) f(x)`,
`f ∈ 𝒟_st^{2σ}(x)` if and only if `f̃ ∈ 𝒟_st^{2σ}(x)`—fails when `x ≠ 0` and `d + 2 σ > 3`.

## Main declarations

* `Papers.«arxiv-2211.06359».ouToHermiteFn_not_isStrictlyAlphaSmoothAt_counterexample`:
  for `d = 3`, `σ = 1 / 2` (`α = 2 σ = 1`), `x₀ = EuclideanSpace.single ⟨0, _⟩ 1 ≠ 0`, and
  `f = oddRadialExample 3 1 x₀`, we have `weightedL1 (ouWeight 3 (1 / 2)) f` and
  `IsStrictlyAlphaSmoothAt (2 * (1 / 2)) f x₀`, yet `¬ IsAlphaSmoothAt (2 * (1 / 2))
  (ouToHermiteFn 3 f) x₀` and `¬ IsStrictlyAlphaSmoothAt (2 * (1 / 2)) (ouToHermiteFn 3 f) x₀`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`, Section 4.1 `\label{S_OU}`,
  p. 16): counterexample to the off-origin transference equivalence
  `f ∈ 𝒟_st^{2σ}(x) ↔ f̃ ∈ 𝒟_st^{2σ}(x)`.

## Implementation notes

* Section 4.1 (`\label{S_OU}`, p. 16 of `arXiv:2211.06359v1`) asserts that
  `f ∈ 𝒟_st^{2σ}(x)` iff `f̃ ∈ 𝒟_st^{2σ}(x)`. While this equivalence holds at `x = 0`
  (`isStrictlyAlphaSmoothAt_ouToHermiteFn_zero_iff`), at `x ≠ 0` the first-order Taylor term
  `-2 ⟨x, h⟩` of `exp(-‖x‖² / 2)` couples to `Δ^1_h f(x)` with singularity `‖h‖^{-(d + 2 σ - 1)}`.
  For `d = 3`, `σ = 1 / 2`, `x₀ = e₁`, and `f(x) = sign((x - x₀)₁) ‖x - x₀‖⁻¹`, `Δ^2_h f(x₀) = 0`
  and `|Δ^1_h f(x₀)| / ‖h‖^{3 + 1 - 3} = 2 ‖h‖⁻² ∈ L¹(B(0, 1))`, so `f ∈ 𝒟_st^1(x₀)`, whereas
  `|Δ^2_h f̃(x₀)| / ‖h‖⁴ ≳ h₁ / ‖h‖⁵ ∉ L¹(B(0, δ))` for every `δ > 0`, so `f̃ ∉ 𝒟^1(x₀)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set
open scoped RealInnerProductSpace Pointwise

private lemma exp_sub_exp_ge_of_inner_pos {x₀ h : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : ‖x₀‖ = 1) (hh_norm : ‖h‖ ≤ 1 / 2) (hh_inner : 0 < inner ℝ h x₀) :
    2 * Real.exp (-2) * inner ℝ h x₀ ≤
      Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) - Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) := by
  have hdiff : -(‖x₀ - h‖ ^ 2 / 2) - -(‖x₀ + h‖ ^ 2 / 2) = 2 * inner ℝ h x₀ := by
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_comm x₀ h]; ring
  have hexp_mul : Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) =
      Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) * Real.exp (2 * inner ℝ h x₀) := by
    rw [← Real.exp_add, ← hdiff]; ring_nf
  have h1le : 2 * inner ℝ h x₀ ≤ Real.exp (2 * inner ℝ h x₀) - 1 := by
    linarith [Real.add_one_le_exp (2 * inner ℝ h x₀)]
  have hexp_low : Real.exp (-2) ≤ Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖x₀ + h‖ ≤ 3 / 2 := by
      calc ‖x₀ + h‖ ≤ ‖x₀‖ + ‖h‖ := norm_add_le x₀ h
        _ ≤ 1 + 1 / 2 := by linarith
        _ = 3 / 2 := by norm_num
    have hsq : ‖x₀ + h‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (x₀ + h)]
    linarith
  calc 2 * Real.exp (-2) * inner ℝ h x₀
      = Real.exp (-2) * (2 * inner ℝ h x₀) := by ring
    _ ≤ Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) * (Real.exp (2 * inner ℝ h x₀) - 1) :=
        mul_le_mul hexp_low h1le (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) - Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) := by
        rw [hexp_mul]; ring

private lemma not_integrableOn_halfBall_inner_div_rpow5
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_norm : ‖x₀‖ = 1) (hx₀_inner : inner ℝ x₀ x₀ = 1) :
    ¬ IntegrableOn (fun h : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ))
      (Metric.ball 0 (1 / 2) ∩ {h | 0 < inner ℝ h x₀}) volume := by
  intro hint
  set E : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 2) ∩ {h | 0 < inner ℝ h x₀}
  set E₂ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 4) ∩ {h | 0 < inner ℝ h x₀}
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun h ↦ inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ)
  have hE_meas : MeasurableSet E := measurableSet_ball.inter
    (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  have hE₂_sub : E₂ ⊆ E := fun h hh ↦
    ⟨Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hh.1, hh.2⟩
  have hφ_nonneg : ∀ h ∈ E, 0 ≤ φ h := fun h hh ↦
    div_nonneg hh.2.le (Real.rpow_nonneg (norm_nonneg h) _)
  have hI_pos : 0 < ∫ h in E, φ h := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem hE_meas] with h hh; exact hφ_nonneg h hh) hint]
    have hsub : Function.support φ ∩ E = E := by
      ext h; simp only [Function.mem_support, Set.mem_inter_iff, E, Set.mem_ofPred_eq,
        and_iff_right_iff_imp]
      rintro ⟨_, hh_pos⟩
      have hne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_pos
      exact (div_pos hh_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)).ne'
    have hopen : IsOpen (Function.support φ ∩ E) := by
      rw [hsub]
      exact Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    refine hopen.measure_pos volume ⟨(1 / 4 : ℝ) • x₀, ?_⟩
    simp only [Function.mem_support, Set.mem_inter_iff, E, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      hx₀_norm, mul_one, inner_smul_left, hx₀_inner]
    refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
    dsimp only [φ]
    simp only [inner_smul_left, hx₀_inner, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hx₀_norm, mul_one]
    exact (div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hsmul_set : ((1 / 2 : ℝ) • E) = E₂ := by
    ext h; simp only [Set.mem_smul_set, E, E₂, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_left]
      exact ⟨by linarith, mul_pos (by norm_num) hw2⟩
    · rintro ⟨hh1, hh2⟩
      refine ⟨(2 : ℝ) • h, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      · rw [inner_smul_left]; exact mul_pos (by norm_num) hh2
      · rw [smul_smul]; norm_num
  have hcomp :=
    Measure.setIntegral_comp_smul_of_pos (μ := volume) φ E (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hsmul_set, finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hφ_scale : (fun w : EuclideanSpace ℝ (Fin 3) ↦ φ ((1 / 2 : ℝ) • w)) =
      fun w ↦ (16 : ℝ) * φ w := by
    ext w; dsimp only [φ]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg w)]
    have h25 : ((1 / 2 : ℝ) ^ (5 : ℝ))⁻¹ = 32 := by
      have h5 : (1 / 2 : ℝ) ^ (5 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) := Real.rpow_natCast (1 / 2 : ℝ) 5
      rw [h5]; norm_num
    calc (1 / 2 : ℝ) * inner ℝ w x₀ / ((1 / 2 : ℝ) ^ (5 : ℝ) * ‖w‖ ^ (5 : ℝ))
        = ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (5 : ℝ))⁻¹) * (inner ℝ w x₀ / ‖w‖ ^ (5 : ℝ)) := by ring
      _ = 16 * (inner ℝ w x₀ / ‖w‖ ^ (5 : ℝ)) := by rw [h25]; norm_num
  rw [hφ_scale, integral_const_mul] at hcomp
  have h23 : ((1 / 2 : ℝ) ^ 3)⁻¹ = 8 := by norm_num
  rw [h23] at hcomp
  have hle : ∫ h in E₂, φ h ≤ ∫ h in E, φ h :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem hE_meas hφ_nonneg) hE₂_sub.eventuallySubset
  linarith

/-- **Section 4.1 counterexample (`arXiv:2211.06359v1`, p. 16)**:
for `d = 3`, `σ = 1 / 2` (`α = 2 σ = 1`), `x₀ = EuclideanSpace.single ⟨0, _⟩ 1 ≠ 0`, and
`f = oddRadialExample 3 1 x₀`, we have:
1. `x₀ ≠ 0`,
2. `f ∈ L¹(Φ^𝒪_{1/2})`,
3. `f ∈ 𝒟_st^{2(1/2)}(x₀)`, yet
4. `f̃ = ouToHermiteFn 3 f ∉ 𝒟^{2(1/2)}(x₀)` and `f̃ ∉ 𝒟_st^{2(1/2)}(x₀)`. -/
theorem ouToHermiteFn_not_isStrictlyAlphaSmoothAt_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := oddRadialExample 3 1 x₀
    x₀ ≠ 0 ∧
      weightedL1 (ouWeight 3 (1 / 2)) f ∧
      IsStrictlyAlphaSmoothAt (2 * (1 / 2)) f x₀ ∧
      ¬ IsAlphaSmoothAt (2 * (1 / 2)) (ouToHermiteFn 3 f) x₀ ∧
      ¬ IsStrictlyAlphaSmoothAt (2 * (1 / 2)) (ouToHermiteFn 3 f) x₀ := by
  intro x₀ f
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v ⟨0, by omega⟩) h0
    simp [x₀] at h
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_inner : inner ℝ x₀ x₀ = 1 := by simp [x₀]
  have hf_alpha : IsAlphaSmoothAt 1 f x₀ :=
    isAlphaSmoothAt_oddRadialExample (d := 3) (γ := 1) (α := 1) (by norm_num) x₀
  have hw1 : weightedL1 (ouWeight 3 (1 / 2)) f := by
    rw [weightedL1_def]
    have hmeas_f : Measurable f := by
      dsimp only [f]
      have hfun : oddRadialExample 3 1 x₀ = fun x ↦
          if x = x₀ then 0 else
            Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, by omega⟩ 1)) /
              ‖x - x₀‖ ^ (1 : ℝ) := by
        ext x; simp [oddRadialExample_def]
      rw [hfun]
      refine Measurable.ite (measurableSet_singleton x₀) measurable_const ?_
      have hsign_m : Measurable Real.sign := by
        have hs : Real.sign = fun r : ℝ ↦ if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0 := by
          ext r; split_ifs with h1 h2
          · exact Real.sign_of_pos h1
          · exact Real.sign_of_neg h2
          · have : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2); simp [this]
        rw [hs]
        exact Measurable.ite measurableSet_Ioi measurable_const
          (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      exact (hsign_m.comp
          ((continuous_id.sub continuous_const).inner continuous_const).measurable).div
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _)
    have hmeas_w : Measurable (ouWeight 3 (1 / 2)) := by
      have hw : ouWeight 3 (1 / 2) = fun y ↦
          Real.exp (-‖y‖ ^ 2) / (Real.log (Real.exp 1 + ‖y‖)) ^ (1 / 2 : ℝ) :=
        funext (ouWeight_def 3 (1 / 2))
      rw [hw]
      exact (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.div
        ((Real.measurable_log.comp (measurable_const.add continuous_norm.measurable)).pow_const _)
    have h_in : IntegrableOn (fun y ↦ f y * ouWeight 3 (1 / 2) y)
        (Metric.closedBall x₀ 1) volume := by
      have hcb :=
        (hf_alpha.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x₀ 1)).norm
      refine hcb.mono' (hmeas_f.mul hmeas_w).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouWeight_nonneg 3 (1 / 2) y)]
      have hw_le1 : ouWeight 3 (1 / 2) y ≤ 1 := by
        rw [ouWeight_def]
        have h1 : Real.exp (-‖y‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖])
        have h2 : 1 ≤ (Real.log (Real.exp 1 + ‖y‖)) ^ (1 / 2 : ℝ) := by
          refine Real.one_le_rpow ?_ (by norm_num)
          rw [Real.le_log_iff_exp_le (by positivity)]
          linarith [norm_nonneg y]
        calc Real.exp (-‖y‖ ^ 2) / (Real.log (Real.exp 1 + ‖y‖)) ^ (1 / 2 : ℝ)
            ≤ 1 / 1 := div_le_div₀ zero_le_one h1 zero_lt_one h2
          _ = 1 := div_one 1
      calc |f y| * ouWeight 3 (1 / 2) y ≤ |f y| * 1 := by gcongr
        _ = |f y| := mul_one _
    have h_out : IntegrableOn (fun y ↦ f y * ouWeight 3 (1 / 2) y)
        (Metric.closedBall x₀ 1)ᶜ volume := by
      have hg : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖ ^ 2)) volume :=
        (TauCeti.PDE.integrable_exp_neg_mul_norm_sq (N := 3) zero_lt_one).congr
          (Filter.Eventually.of_forall fun y ↦ by dsimp only; congr 1; ring)
      refine hg.integrableOn.mono' (hmeas_f.mul hmeas_w).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouWeight_nonneg 3 (1 / 2) y)]
      have hf_le1 : |f y| ≤ 1 := by
        have hy_ne : y ≠ x₀ := fun h ↦ by subst h; simp at hy; linarith
        dsimp only [f]
        simp only [oddRadialExample_def, (by omega : 1 ≤ 3), hy_ne, ↓reduceDIte, ↓reduceIte,
          abs_div, Real.rpow_one, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne))]
        have hs_le : |Real.sign (inner ℝ (y - x₀) (EuclideanSpace.single 0 1))| ≤ 1 := by
          rcases Real.sign_apply_eq
              (inner ℝ (y - x₀) (EuclideanSpace.single 0 1)) with h | h | h <;> simp [h]
        calc |Real.sign (inner ℝ (y - x₀) (EuclideanSpace.single 0 1))| / ‖y - x₀‖
            ≤ 1 / 1 := div_le_div₀ zero_le_one hs_le zero_lt_one hy.le
          _ = 1 := div_one 1
      have hw_le : ouWeight 3 (1 / 2) y ≤ Real.exp (-‖y‖ ^ 2) := by
        rw [ouWeight_def]
        have h2 : 1 ≤ (Real.log (Real.exp 1 + ‖y‖)) ^ (1 / 2 : ℝ) := by
          refine Real.one_le_rpow ?_ (by norm_num)
          rw [Real.le_log_iff_exp_le (by positivity)]
          linarith [norm_nonneg y]
        exact div_le_self (Real.exp_pos _).le h2
      calc |f y| * ouWeight 3 (1 / 2) y ≤ 1 * Real.exp (-‖y‖ ^ 2) :=
            mul_le_mul hf_le1 hw_le (ouWeight_nonneg 3 (1 / 2) y) zero_le_one
        _ = Real.exp (-‖y‖ ^ 2) := one_mul _
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall x₀ 1)]
    exact h_in.union h_out
  have hf_strict : IsStrictlyAlphaSmoothAt (2 * (1 / 2)) f x₀ := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, isStrictlyAlphaSmoothAt_iff_ball]
    refine ⟨hf_alpha, 1, zero_lt_one, ?_⟩
    have hdom : IntegrableOn (fun h : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * ‖h‖ ^ (-2 : ℝ))
        (Metric.ball 0 1) volume := by
      refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) ?_).const_mul 2
      rw [finrank_euclideanSpace_fin]; norm_num
    refine hdom.mono'
      (((integrableOn_firstSymmDiff_closedBall
          hf_alpha.locallyIntegrable x₀ 1).mono_set
        Metric.ball_subset_closedBall).aestronglyMeasurable.mul
      (continuous_norm.measurable.pow_const _).inv.aestronglyMeasurable |>.congr
      (Filter.Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with h _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    by_cases hh0 : h = 0
    · subst hh0; simp [firstSymmDiff_def]
    · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hxp : x₀ + h ≠ x₀ := by simpa using hh0
      have hxm : x₀ - h ≠ x₀ := fun heq ↦ hh0 (sub_eq_self.mp heq)
      have h1 : |firstSymmDiff f x₀ h| ≤ 2 / ‖h‖ := by
        rw [firstSymmDiff_def]
        have hf_p : |f (x₀ + h)| ≤ 1 / ‖h‖ := by
          dsimp only [f]
          simp only [oddRadialExample_def, (by omega : 1 ≤ 3), hxp, ↓reduceDIte, ↓reduceIte,
            add_sub_cancel_left, abs_div, Real.rpow_one, abs_of_pos hn0]
          have hs_le : |Real.sign (inner ℝ h (EuclideanSpace.single 0 1))| ≤ 1 := by
            rcases Real.sign_apply_eq
                (inner ℝ h (EuclideanSpace.single 0 1)) with hs | hs | hs <;> simp [hs]
          exact div_le_div_of_nonneg_right hs_le hn0.le
        have hf_m : |f (x₀ - h)| ≤ 1 / ‖h‖ := by
          dsimp only [f]
          simp only [oddRadialExample_def, (by omega : 1 ≤ 3), hxm, ↓reduceDIte, ↓reduceIte,
            sub_sub_cancel_left, abs_div, Real.rpow_one, norm_neg, inner_neg_left, abs_of_pos hn0]
          have hs_le : |Real.sign (-inner ℝ h (EuclideanSpace.single 0 1))| ≤ 1 := by
            rcases Real.sign_apply_eq
                (-inner ℝ h (EuclideanSpace.single 0 1)) with hs | hs | hs <;> simp [hs]
          exact div_le_div_of_nonneg_right hs_le hn0.le
        calc |f (x₀ + h) - f (x₀ - h)| ≤ |f (x₀ + h)| + |f (x₀ - h)| := abs_sub _ _
          _ ≤ 1 / ‖h‖ + 1 / ‖h‖ := add_le_add hf_p hf_m
          _ = 2 / ‖h‖ := by ring
      have hexp : ((3 : ℕ) : ℝ) + 1 - 3 = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      calc |firstSymmDiff f x₀ h| / ‖h‖ ≤ (2 / ‖h‖) / ‖h‖ := div_le_div_of_nonneg_right h1 hn0.le
        _ = 2 * ‖h‖ ^ (-2 : ℝ) := by
            rw [div_div, ← sq, Real.rpow_neg hn0.le, ← Real.rpow_natCast ‖h‖ 2, div_eq_mul_inv]
            norm_num
  have hnot_alpha : ¬ IsAlphaSmoothAt (2 * (1 / 2)) (ouToHermiteFn 3 f) x₀ := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    intro hsm
    have hcb := (isAlphaSmoothAt_iff_forall_pos.mp hsm).2 (1 / 2) (by norm_num)
    set E : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 2) ∩ {h | 0 < inner ℝ h x₀}
    have hE_meas : MeasurableSet E := measurableSet_ball.inter
      (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
    have hE_sub : E ⊆ Metric.closedBall 0 (1 / 2) :=
      Set.inter_subset_left.trans Metric.ball_subset_closedBall
    have h_int_E := (hcb.mono_set hE_sub).norm
    have hφ_meas : Measurable
        (fun h : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ)) :=
      (continuous_id.inner continuous_const).measurable.div (continuous_norm.measurable.pow_const _)
    have h_dom : IntegrableOn (fun h : EuclideanSpace ℝ (Fin 3) ↦
        (2 * Real.exp (-2)) * (inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ))) E volume := by
      refine h_int_E.mono' (measurable_const.mul hφ_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hE_meas] with h ⟨hh_ball, hh_inner⟩
      have hh_norm : ‖h‖ ≤ 1 / 2 := by
        rw [Metric.mem_ball, dist_zero_right] at hh_ball; exact hh_ball.le
      have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_inner
      have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hxp : x₀ + h ≠ x₀ := by simpa using hh0
      have hxm : x₀ - h ≠ x₀ := fun heq ↦ hh0 (sub_eq_self.mp heq)
      have hfp : f (x₀ + h) = 1 / ‖h‖ := by
        dsimp only [f]
        simp only [oddRadialExample_def, (by omega : 1 ≤ 3), hxp, ↓reduceDIte, ↓reduceIte,
          add_sub_cancel_left, Real.rpow_one]
        change Real.sign (inner ℝ h x₀) / ‖h‖ = 1 / ‖h‖
        rw [Real.sign_of_pos hh_inner]
      have hfm : f (x₀ - h) = -(1 / ‖h‖) := by
        dsimp only [f]
        simp only [oddRadialExample_def, (by omega : 1 ≤ 3), hxm, ↓reduceDIte, ↓reduceIte,
          sub_sub_cancel_left, Real.rpow_one, norm_neg, inner_neg_left]
        change Real.sign (-inner ℝ h x₀) / ‖h‖ = -(1 / ‖h‖)
        rw [Real.sign_of_neg (neg_lt_zero.mpr hh_inner), neg_div]
      have hf0 : f x₀ = 0 := oddRadialExample_self 3 1 x₀
      have hsec : secondSymmDiff (ouToHermiteFn 3 f) x₀ h =
          -(Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) - Real.exp (-(‖x₀ + h‖ ^ 2 / 2))) * (1 / ‖h‖) := by
        rw [secondSymmDiff_def, ouToHermiteFn_def, ouToHermiteFn_def, ouToHermiteFn_def,
          hfp, hfm, hf0]
        ring
      have habs_sec : (2 * Real.exp (-2) * inner ℝ h x₀) * (1 / ‖h‖) ≤
          |secondSymmDiff (ouToHermiteFn 3 f) x₀ h| := by
        rw [hsec, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hn0),
          abs_of_nonneg (by
            linarith [exp_sub_exp_ge_of_inner_pos hx₀_norm hh_norm hh_inner,
              mul_pos (mul_pos zero_lt_two (Real.exp_pos (-2))) hh_inner])]
        exact mul_le_mul_of_nonneg_right
          (exp_sub_exp_ge_of_inner_pos hx₀_norm hh_norm hh_inner) (one_div_nonneg.mpr hn0.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hn0.le _),
        abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hh_inner.le
          (Real.rpow_nonneg hn0.le _)))]
      have hexp4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
      rw [hexp4]
      calc (2 * Real.exp (-2)) * (inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ))
          = ((2 * Real.exp (-2) * inner ℝ h x₀) * (1 / ‖h‖)) / ‖h‖ ^ (4 : ℝ) := by
              have h4 : ‖h‖ ^ (4 : ℝ) = ‖h‖ ^ (4 : ℕ) := Real.rpow_natCast ‖h‖ 4
              have h5 : ‖h‖ ^ (5 : ℝ) = ‖h‖ ^ (5 : ℕ) := Real.rpow_natCast ‖h‖ 5
              rw [div_eq_mul_inv, div_eq_mul_inv, h4, h5]
              have hp : (‖h‖ ^ (4 : ℕ))⁻¹ * ‖h‖⁻¹ = (‖h‖ ^ (5 : ℕ))⁻¹ := by
                rw [← mul_inv, ← pow_succ]
              calc (2 * Real.exp (-2)) * (inner ℝ h x₀ * (‖h‖ ^ (5 : ℕ))⁻¹)
                  = (2 * Real.exp (-2) * inner ℝ h x₀) * (‖h‖ ^ (5 : ℕ))⁻¹ := by ring
                _ = (2 * Real.exp (-2) * inner ℝ h x₀) * (‖h‖⁻¹ * (‖h‖ ^ (4 : ℕ))⁻¹) := by
                      rw [← hp]; ring
                _ = ((2 * Real.exp (-2) * inner ℝ h x₀) * (1 / ‖h‖)) * (‖h‖ ^ (4 : ℕ))⁻¹ := by
                      rw [one_div]; ring
        _ ≤ |secondSymmDiff (ouToHermiteFn 3 f) x₀ h| / ‖h‖ ^ (4 : ℝ) :=
              div_le_div_of_nonneg_right habs_sec (Real.rpow_nonneg hn0.le _)
    have h_int_raw : IntegrableOn
        (fun h : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ h x₀ / ‖h‖ ^ (5 : ℝ)) E volume := by
      refine (h_dom.const_mul ((2 * Real.exp (-2))⁻¹)).congr
        (Filter.Eventually.of_forall fun h ↦ ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact not_integrableOn_halfBall_inner_div_rpow5 hx₀_norm hx₀_inner h_int_raw
  exact ⟨hx₀_ne, hw1, hf_strict, hnot_alpha, fun hst ↦ hnot_alpha hst.isAlphaSmoothAt⟩

end Papers.arxiv_2211_06359

end
