module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.RateKernel
public import Papers.arxiv_2211_06948.Stability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Convergence Rate of `(CDS)` for Polynomial Weights (Theorem 4.2)

This module formalizes Theorem 4.2 from Section 4 of Ramzi May, *On the
convergence of the continuous version of the Moudafi's viscosity approximation method*
(`arXiv:2211.06948`, staged source `main.tex` dated September 27, 2023), proved under standard
Lean axioms, together with intended-domain instantiations verifying joint consistency of the
hypotheses of `(VP)`, Theorem 3.1, Theorem 4.1, and Theorem 4.2:

1. **Polynomial weight rate estimate (`Theorem 4.2`, , )**:
   `norm_sub_apply_le_of_theta_div_rpow` establishes that for `θ(t) = K / (1 + t)^ν` with either
   `0 < ν < 1` and `K > 0` or `ν = 1` and `K > 1 / (1 - α)`, every `(CDS)` trajectory `x` satisfies
   `‖x(t) - T(x(t))‖ ≤ C_ν / (1 + t)^ν` for all `t ≥ 0`.
2. **Intended-domain instantiations**:
   - `concrete_viscosity_example_converges` verifies `(VP)` and Theorem 3.1 on `H = ℝ`,
     `C = [0, 2]`, `f(x) = x / 2 + 1 / 4`, `T(x) = min(max(x, 0), 1)`, and `θ(t) = 1 / (1 + t)`.
   - `concrete_viscosity_stability_and_rate_witness` verifies Theorem 4.1 with nonzero perturbation
     `h(t) = 1 / (1 + t)^2` and both branches of Theorem 4.2 (`0 < ν < 1` with `ν = 1 / 2, K = 1`,
     and `ν = 1` with `K = 3 > 1 / (1 - 1 / 2)` on an explicit non-constant trajectory).

## Main declarations

- `Papers.arxiv_2211_06948.norm_sub_apply_le_of_theta_div_rpow`.
- `Papers.arxiv_2211_06948.concrete_viscosity_example_converges`.
- `Papers.arxiv_2211_06948.concrete_viscosity_stability_and_rate_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

- , , – (Section 4, Theorem 4.2):
  `norm_sub_apply_le_of_theta_div_rpow`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Convergence rate for polynomial weights `θ(t) = K / (1 + t)^ν` (`Theorem 4.2`) -/

section ConvergenceRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isCDSTrajectory_shift {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    IsCDSTrajectory C f T (fun s ↦ θ (T₀ + s)) (x T₀) (fun s ↦ x (T₀ + s)) := by
  refine ⟨?_, ?_, by simp, ?_⟩
  · exact hx.contDiffOn.comp (contDiffOn_const.add contDiffOn_id)
      fun s hs ↦ by simp only [mem_Ici]; linarith [show 0 ≤ s from hs]
  · intro s hs
    exact hx.mem_set (by simp only [mem_Ici]; linarith [show 0 ≤ s from hs])
  · intro s hs
    have hcont_lhs : ContinuousOn
        (fun r ↦ derivWithin (fun u ↦ x (T₀ + u)) (Ici 0) r + x (T₀ + r)) (Ici 0) :=
      ((hx.contDiffOn.comp (contDiffOn_const.add contDiffOn_id)
        fun r hr ↦ by simp only [mem_Ici, id_eq]; linarith [show 0 ≤ r from hr]
        ).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).add
        (hx.continuousOn.comp (continuousOn_const.add continuousOn_id)
          fun r hr ↦ by simp only [mem_Ici]; linarith [show 0 ≤ r from hr])
    have hcont_rhs : ContinuousOn
        (fun r ↦ derivWithin x (Ici 0) (T₀ + r) + x (T₀ + r)) (Ici 0) :=
      ((hx.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp
        (continuousOn_const.add continuousOn_id)
        fun r hr ↦ by simp only [mem_Ici, Pi.add_apply, id_eq]; linarith [show 0 ≤ r from hr]).add
        (hx.continuousOn.comp (continuousOn_const.add continuousOn_id)
          fun r hr ↦ by simp only [mem_Ici]; linarith [show 0 ≤ r from hr])
    have heq_Ioi : EqOn
        (fun r ↦ derivWithin (fun u ↦ x (T₀ + u)) (Ici 0) r + x (T₀ + r))
        (fun r ↦ derivWithin x (Ici 0) (T₀ + r) + x (T₀ + r)) (Ioi 0) := by
      intro r hr
      dsimp only
      have hd_shift : HasDerivAt (fun u ↦ x (T₀ + u)) (derivWithin x (Ici 0) (T₀ + r)) r := by
        have h1 : HasDerivAt (fun u : ℝ ↦ T₀ + u) 1 r := (hasDerivAt_id r).const_add T₀
        have h2 := (hx.hasDerivAt (show 0 < T₀ + r by linarith [show 0 < r from hr])).scomp r h1
        simpa only [Function.comp_def, one_smul] using h2
      rw [hd_shift.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr.le)]
    have heq_s := heq_Ioi.of_subset_closure hcont_lhs hcont_rhs Ioi_subset_Ici_self
      (by rw [closure_Ioi]) hs
    dsimp only at heq_s
    rw [heq_s]
    exact hx.derivWithin_add_eq (by simp only [mem_Ici]; linarith [show 0 ≤ s from hs])

/-- **Convergence rate of `‖x(t) - T(x(t))‖` for polynomial weights**: when
`θ(t) = K / (1 + t)^ν` with either `0 < ν < 1` and `K > 0` or `ν = 1` and `K > 1 / (1 - α)`,
there exists a constant `C_ν > 0` such that `‖x(t) - T(x(t))‖ ≤ C_ν / (1 + t)^ν` for every
`t ≥ 0`. -/
theorem norm_sub_apply_le_of_theta_div_rpow [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {K ν : ℝ}
    (hKν : (0 < ν ∧ ν < 1 ∧ 0 < K) ∨ (ν = 1 ∧ 1 / (1 - α) < K))
    {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T (fun t ↦ K / (1 + t) ^ ν) x₀ x) :
    ∃ C_ν > (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖x t - T (x t)‖ ≤ C_ν / (1 + t) ^ ν := by
  let γ : ℝ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα₁
  have hν_pos : 0 < ν := by
    rcases hKν with ⟨hν0, _, _⟩ | ⟨rfl, _⟩
    · exact hν0
    · exact zero_lt_one
  have hK_pos : 0 < K := by
    rcases hKν with ⟨_, _, hK⟩ | ⟨_, hK⟩
    · exact hK
    · have h1 : 0 < 1 / (1 - α) := by positivity
      linarith
  let T₀ : ℝ := max (K ^ (1 / ν)) 0
  have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
  let x_s : ℝ → H := fun s ↦ x (T₀ + s)
  let θ_s : ℝ → ℝ := fun s ↦ K / (1 + (T₀ + s)) ^ ν
  have hx_s : IsCDSTrajectory C f T θ_s (x T₀) x_s := isCDSTrajectory_shift hx hT₀_nn
  have hθ_s_cont : ContinuousOn θ_s (Ici 0) :=
    theta_rpow_continuousOn.comp (continuousOn_const.add continuousOn_id)
      fun s hs ↦ by simp only [mem_Ici]; linarith [show 0 ≤ s from hs]
  have hθ_s_mem : ∀ s ∈ Ici (0 : ℝ), θ_s s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have h1s : 0 < 1 + (T₀ + s) := by linarith [show 0 ≤ s from hs]
    refine ⟨by dsimp only [θ_s]; positivity, ?_⟩
    dsimp only [θ_s]
    rw [div_le_one (Real.rpow_pos_of_pos h1s ν)]
    have hbase_nn : 0 ≤ K ^ (1 / ν) := Real.rpow_nonneg hK_pos.le _
    have hle1 : K ^ (1 / ν) ≤ 1 + (T₀ + s) := by
      have : K ^ (1 / ν) ≤ T₀ := le_max_left _ _
      linarith [show 0 ≤ s from hs]
    have hrpow := Real.rpow_le_rpow hbase_nn hle1 hν_pos.le
    have hcancel : (K ^ (1 / ν)) ^ ν = K := by
      rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one]
    rwa [hcancel] at hrpow
  have hθ_s_ac : ∀ T₁ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ_s 0 T₁ := by
    intro T₁ hT₁
    have hcont_d : ContinuousOn (fun s : ℝ ↦ -K * ν / (1 + (T₀ + s)) ^ (ν + 1)) (Icc 0 T₁) :=
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).rpow_const
          fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
        (fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne')
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    have hlip : LipschitzOnWith ⟨max Cd 0, by positivity⟩ θ_s (Icc 0 T₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hd : ∀ z ∈ Icc 0 T₁,
          HasDerivWithinAt θ_s (-K * ν / (1 + (T₀ + z)) ^ (ν + 1)) (Icc 0 T₁) z := by
        intro z hz
        have h1z : HasDerivAt (fun u : ℝ ↦ T₀ + u) 1 z := (hasDerivAt_id z).const_add T₀
        have hd1 :=
          (theta_rpow_hasDerivAt (K := K) (ν := ν) (by linarith [hz.1] : -1 < T₀ + z)).comp z h1z
        exact (hd1.congr_deriv (by ring)).hasDerivWithinAt
      exact (convex_Icc 0 T₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun z hz ↦ (hCd z hz).trans (le_max_left Cd 0)) hb ha
    rw [← uIcc_of_le hT₁] at hlip
    exact hlip.absolutelyContinuousOnInterval
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_cdsTrajectory_and_images hC_ne hC_closed hC_conv hα₀ hα₁
    hf_lip hT_lip hFix_ne hθ_s_cont hθ_s_mem hx_s
  have hderiv_θs : ∀ s > (0 : ℝ), |deriv θ_s s| = K * ν / (1 + (T₀ + s)) ^ (ν + 1) := by
    intro s hs
    have h1s : 0 < 1 + (T₀ + s) := by linarith
    have hd1 : HasDerivAt θ_s (-K * ν / (1 + (T₀ + s)) ^ (ν + 1)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ T₀ + u) 1 s := (hasDerivAt_id s).const_add T₀
      have hd0 :=
        (theta_rpow_hasDerivAt (K := K) (ν := ν) (by linarith : -1 < T₀ + s)).comp s h1
      exact hd0.congr_deriv (by ring)
    rw [hd1.deriv, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1s _), abs_mul (-K) ν, abs_neg,
      abs_of_pos hK_pos, abs_of_pos hν_pos]
  obtain ⟨B_tail, hB_tail_pos, hB_tail⟩ :
      ∃ B_tail > (0 : ℝ), ∀ s ≥ (0 : ℝ), ‖x_s s - T (x_s s)‖ ≤ B_tail / (1 + s) ^ ν := by
    have hstep1 : ∀ s ≥ (0 : ℝ),
        ‖x_s s - T (x_s s)‖ ≤ M * θ_s s +
          Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) * ‖derivWithin x_s (Ici 0) 0‖ +
          M * (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
            ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|) := by
      intro s hs
      have h1 : ‖x_s s - T (x_s s)‖ ≤ M * θ_s s + ‖derivWithin x_s (Ici 0) s‖ :=
        norm_cdsTrajectory_sub_apply_le hx_s hM hs (hθ_s_mem s hs).1
      have h2 := norm_derivWithin_cdsTrajectory_le hC_ne hC_closed hC_conv hα₀ hα₁.le hf_lip hT_lip
        hθ_s_ac hθ_s_mem hx_s hM_pos.le hM hs
      dsimp only [γ]
      linarith
    have hθs_le : ∀ s ≥ (0 : ℝ), θ_s s ≤ K / (1 + s) ^ ν := by
      intro s hs
      dsimp only [θ_s]
      exact div_le_div_of_nonneg_left hK_pos.le (Real.rpow_pos_of_pos (by linarith) ν)
        (Real.rpow_le_rpow (by linarith) (by linarith) hν_pos.le)
    let K' : ℝ := K / (1 + T₀) ^ ν
    have hK'_pos : 0 < K' := by dsimp only [K']; positivity
    have hθs_ge : ∀ r ≥ (0 : ℝ), K' / (1 + r) ^ ν ≤ θ_s r := by
      intro r hr
      dsimp only [K', θ_s]
      rw [div_div]
      refine div_le_div_of_nonneg_left hK_pos.le
        (Real.rpow_pos_of_pos (by linarith) ν) ?_
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by nlinarith) hν_pos.le
    rcases hKν with ⟨hν0, hν1, hK⟩ | ⟨rfl, hK⟩
    · obtain ⟨C₂, hC₂_pos, hC₂⟩ := case2_rate_estimates hK'_pos hν0 hν1 hγ
      have hΘ_ge : ∀ r ≥ (0 : ℝ),
          (∫ τ in (0 : ℝ)..r, K' / (1 + τ) ^ ν) ≤ ∫ τ in (0 : ℝ)..r, θ_s τ := by
        intro r hr
        exact intervalIntegral.integral_mono_on hr
          ((theta_rpow_continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr)
          ((hθ_s_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr)
          fun τ hτ ↦ hθs_ge τ hτ.1
      have hint_s_le : ∀ s ≥ (0 : ℝ),
          Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
            ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r| ≤
              (1 + T₀) ^ ν * (C₂ / (1 + s) ^ ν) := by
        intro s hs
        let θ' : ℝ → ℝ := fun u ↦ K' / (1 + u) ^ ν
        have hcongr_rhs :
            (∫ r in (0 : ℝ)..s,
              Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) * |deriv θ' r|)) =
            Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
              ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) * |deriv θ' r| :=
          intervalIntegral.integral_const_mul _ _
        have hcongr_lhs :
            (∫ r in (0 : ℝ)..s,
              Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|)) =
            Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
              ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r| :=
          intervalIntegral.integral_const_mul _ _
        have hii_lhs : IntervalIntegrable
            (fun r ↦ Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
              (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|)) volume 0 s := by
          refine IntervalIntegrable.const_mul ?_ _
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
          have hcont_exp :
              ContinuousOn (fun r ↦ Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ)) (Icc 0 s) :=
            Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul
                ((continuousOn_integral_zero_Ici hθ_s_cont).mono Icc_subset_Ici_self))
          obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_exp
          have hii_d : IntegrableOn (fun r ↦ |deriv θ_s r|) (Icc 0 s) volume :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp
              (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv (hθ_s_ac s hs)).norm
          refine (hii_d.const_mul (max Ce 0)).mono'
            ((hcont_exp.aestronglyMeasurable measurableSet_Icc).mul hii_d.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hCe r hr).trans (le_max_left Ce 0)))
            (abs_nonneg _)
        have hii_rhs : IntervalIntegrable
            (fun r ↦ (1 + T₀) ^ ν *
              (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) * |deriv θ' r|))) volume 0 s := by
          refine IntervalIntegrable.const_mul (IntervalIntegrable.const_mul ?_ _) _
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
          have hcont_exp :
              ContinuousOn (fun r ↦ Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ)) (Icc 0 s) :=
            Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul
                ((continuousOn_integral_zero_Ici theta_rpow_continuousOn).mono Icc_subset_Ici_self))
          obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_exp
          have hii_d : IntegrableOn (fun r ↦ |deriv θ' r|) (Icc 0 s) volume := by
            have hcongr_d :
                EqOn (fun r ↦ |deriv θ' r|) (fun r ↦ K' * ν / (1 + r) ^ (ν + 1)) (Ioi 0) := by
              intro r hr
              have h1r : 0 < 1 + r := by linarith [show 0 < r from hr]
              have hd := (theta_rpow_hasDerivAt (K := K') (ν := ν)
                (by linarith [show 0 < r from hr] : -1 < r)).deriv
              dsimp only [θ']
              rw [hd, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1r _), abs_mul (-K') ν, abs_neg,
                abs_of_pos hK'_pos, abs_of_pos hν_pos]
            have hcont_d : ContinuousOn (fun r : ℝ ↦ K' * ν / (1 + r) ^ (ν + 1)) (Icc 0 s) :=
              continuousOn_const.div
                ((continuousOn_const.add continuousOn_id).rpow_const
                  fun r hr ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hr.1]))
                (fun r hr ↦ (Real.rpow_pos_of_pos (by linarith [hr.1]) _).ne')
            have hii_c : IntegrableOn (fun r : ℝ ↦ K' * ν / (1 + r) ^ (ν + 1)) (Icc 0 s) volume :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp
                (hcont_d.intervalIntegrable_of_Icc hs)
            refine hii_c.congr_fun_ae ?_
            change ∀ᵐ r ∂volume.restrict (Icc 0 s), _ = _
            rw [ae_restrict_iff' measurableSet_Icc]
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hne hr
            exact (hcongr_d (lt_of_le_of_ne hr.1 (Ne.symm hne))).symm
          refine (hii_d.const_mul (max Ce 0)).mono'
            ((hcont_exp.aestronglyMeasurable measurableSet_Icc).mul hii_d.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hCe r hr).trans (le_max_left Ce 0)))
            (abs_nonneg _)
        have hmono_int :
            (∫ r in (0 : ℝ)..s,
              Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|)) ≤
            ∫ r in (0 : ℝ)..s,
              (1 + T₀) ^ ν *
                (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                  (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) * |deriv θ' r|)) := by
          refine intervalIntegral.integral_mono_ae_restrict hs hii_lhs hii_rhs ?_
          change ∀ᵐ r ∂volume.restrict (Icc 0 s), _ ≤ _
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hne hr
          have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
          have hrs : r ≤ s := hr.2
          have h1r : 0 < 1 + r := by linarith
          have h1sr : 0 < 1 + (T₀ + r) := by linarith
          have hsplit_s : (∫ τ in (0 : ℝ)..s, θ_s τ) =
              (∫ τ in (0 : ℝ)..r, θ_s τ) + ∫ τ in r..s, θ_s τ :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((hθ_s_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
              ((hθ_s_cont.mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_pos.le))
                ).intervalIntegrable_of_Icc hrs)).symm
          have hsplit_s' : (∫ τ in (0 : ℝ)..s, θ' τ) =
              (∫ τ in (0 : ℝ)..r, θ' τ) + ∫ τ in r..s, θ' τ :=
            (intervalIntegral.integral_add_adjacent_intervals
              (((theta_rpow_continuousOn (K := K') (ν := ν)).mono
                Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
              (((theta_rpow_continuousOn (K := K') (ν := ν)).mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_pos.le))
                ).intervalIntegrable_of_Icc hrs)).symm
          have hexp_tail_le :
              Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                  Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) ≤
                Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                  Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) := by
            rw [← Real.exp_add, ← Real.exp_add, hsplit_s, hsplit_s']
            have h1 : -(γ * ((∫ τ in (0 : ℝ)..r, θ_s τ) + ∫ τ in r..s, θ_s τ)) +
                γ * ∫ τ in (0 : ℝ)..r, θ_s τ = -(γ * ∫ τ in r..s, θ_s τ) := by ring
            have h2 : -(γ * ((∫ τ in (0 : ℝ)..r, θ' τ) + ∫ τ in r..s, θ' τ)) +
                γ * ∫ τ in (0 : ℝ)..r, θ' τ = -(γ * ∫ τ in r..s, θ' τ) := by ring
            rw [h1, h2]
            refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hγ.le))
            exact intervalIntegral.integral_mono_on hrs
              (((theta_rpow_continuousOn (K := K') (ν := ν)).mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_pos.le))
                ).intervalIntegrable_of_Icc hrs)
              ((hθ_s_cont.mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr_pos.le))
                ).intervalIntegrable_of_Icc hrs)
              fun τ hτ ↦ hθs_ge τ (le_trans hr_pos.le hτ.1)
          have hd_le : |deriv θ_s r| ≤ (1 + T₀) ^ ν * |deriv θ' r| := by
            rw [hderiv_θs r hr_pos]
            have hd' := (theta_rpow_hasDerivAt (K := K') (ν := ν) (by linarith : -1 < r)).deriv
            dsimp only [θ']
            rw [hd', abs_div, abs_of_pos (Real.rpow_pos_of_pos h1r _), abs_mul (-K') ν, abs_neg,
              abs_of_pos hK'_pos, abs_of_pos hν_pos]
            have hnum : (1 + T₀) ^ ν * (K' * ν) = K * ν := by
              dsimp only [K']
              have hne : (1 + T₀) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by linarith) ν).ne'
              field_simp [hne]
            rw [← mul_div_assoc, hnum]
            exact div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos h1r _)
              (Real.rpow_le_rpow h1r.le (by linarith) (by positivity))
          calc Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                  (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|)
              = (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                  Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ)) * |deriv θ_s r| := by ring
            _ ≤ (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                  Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ)) * ((1 + T₀) ^ ν * |deriv θ' r|) :=
                mul_le_mul hexp_tail_le hd_le (abs_nonneg _)
                  (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
            _ = (1 + T₀) ^ ν *
                  (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ' τ)) *
                    (Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ' τ) * |deriv θ' r|)) := by ring
        rw [hcongr_lhs, intervalIntegral.integral_const_mul, hcongr_rhs] at hmono_int
        exact hmono_int.trans (mul_le_mul_of_nonneg_left (hC₂ s hs).2
          (Real.rpow_nonneg (by linarith) _))
      let B2 := M * K + C₂ * ‖derivWithin x_s (Ici 0) 0‖ + M * ((1 + T₀) ^ ν * C₂) + 1
      refine ⟨B2, by positivity, fun s hs ↦ ?_⟩
      have h1t_pos : 0 < 1 + s := by linarith
      have hexp_s_le : Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) ≤
          Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, K' / (1 + τ) ^ ν)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hΘ_ge s hs) hγ.le))
      have hbd_a : M * θ_s s ≤ (M * K) / (1 + s) ^ ν := by
        calc M * θ_s s ≤ M * (K / (1 + s) ^ ν) :=
              mul_le_mul_of_nonneg_left (hθs_le s hs) hM_pos.le
          _ = (M * K) / (1 + s) ^ ν := by ring
      have hbd_b : Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) * ‖derivWithin x_s (Ici 0) 0‖ ≤
          (C₂ * ‖derivWithin x_s (Ici 0) 0‖) / (1 + s) ^ ν := by
        calc Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) * ‖derivWithin x_s (Ici 0) 0‖
            ≤ (C₂ / (1 + s) ^ ν) * ‖derivWithin x_s (Ici 0) 0‖ :=
              mul_le_mul_of_nonneg_right (hexp_s_le.trans (hC₂ s hs).1) (norm_nonneg _)
          _ = (C₂ * ‖derivWithin x_s (Ici 0) 0‖) / (1 + s) ^ ν := by ring
      have hbd_c : M * (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
          ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|) ≤
          (M * ((1 + T₀) ^ ν * C₂)) / (1 + s) ^ ν := by
        calc M * (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
              ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|)
            ≤ M * ((1 + T₀) ^ ν * (C₂ / (1 + s) ^ ν)) :=
              mul_le_mul_of_nonneg_left (hint_s_le s hs) hM_pos.le
          _ = (M * ((1 + T₀) ^ ν * C₂)) / (1 + s) ^ ν := by ring
      have hB2_ge : M * K + C₂ * ‖derivWithin x_s (Ici 0) 0‖ + M * ((1 + T₀) ^ ν * C₂) ≤ B2 := by
        dsimp only [B2]; linarith
      calc ‖x_s s - T (x_s s)‖
          ≤ (M * K) / (1 + s) ^ ν + (C₂ * ‖derivWithin x_s (Ici 0) 0‖) / (1 + s) ^ ν +
              (M * ((1 + T₀) ^ ν * C₂)) / (1 + s) ^ ν := by
            linarith [hstep1 s hs]
        _ = (M * K + C₂ * ‖derivWithin x_s (Ici 0) 0‖ + M * ((1 + T₀) ^ ν * C₂)) / (1 + s) ^ ν := by
            ring
        _ ≤ B2 / (1 + s) ^ ν :=
            div_le_div_of_nonneg_right hB2_ge (Real.rpow_nonneg h1t_pos.le _)
    · have hKγ : 1 < K * γ := by
        have h1 : 1 / γ < K := hK
        exact (div_lt_iff₀ hγ).mp h1
      have hInt_θs : ∀ r ≥ (0 : ℝ),
          ∫ τ in (0 : ℝ)..r, θ_s τ = K * Real.log (1 + (T₀ + r)) - K * Real.log (1 + T₀) := by
        intro r hr
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u : ℝ ↦ K / (1 + u) ^ (1 : ℝ)) T₀ (a := 0) (b := r)
        have hcomp' : (∫ τ in (0 : ℝ)..r, θ_s τ) =
            ∫ u in T₀..(T₀ + r), K / (1 + u) ^ (1 : ℝ) := by
          simpa only [θ_s, add_zero, add_comm _ T₀] using hcomp
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((theta_rpow_continuousOn (K := K) (ν := 1)).mono Icc_subset_Ici_self
            |>.intervalIntegrable_of_Icc hT₀_nn)
          ((theta_rpow_continuousOn (K := K) (ν := 1)).mono
            (fun u hu ↦ show 0 ≤ u by linarith [hu.1])
            |>.intervalIntegrable_of_Icc (μ := volume) (by linarith : T₀ ≤ T₀ + r))
        rw [← hcomp', integral_theta_one_eq hT₀_nn,
          integral_theta_one_eq (by linarith : 0 ≤ T₀ + r)] at hsplit
        linarith
      have hexp_θs : ∀ r ≥ (0 : ℝ),
          Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) =
            (1 + (T₀ + r)) ^ (K * γ) * (1 + T₀) ^ (-(K * γ)) := by
        intro r hr
        have h1r : 0 < 1 + (T₀ + r) := by linarith
        have h1T : 0 < 1 + T₀ := by linarith
        rw [hInt_θs r hr]
        have hmul : γ * (K * Real.log (1 + (T₀ + r)) - K * Real.log (1 + T₀)) =
            Real.log (1 + (T₀ + r)) * (K * γ) + Real.log (1 + T₀) * (-(K * γ)) := by ring
        rw [hmul, Real.exp_add, ← Real.rpow_def_of_pos h1r, ← Real.rpow_def_of_pos h1T]
      let B1 := M * K + (1 + T₀) ^ (K * γ) * ‖derivWithin x_s (Ici 0) 0‖ +
        M * (K / (K * γ - 1)) + 1
      refine ⟨B1, by positivity, fun s hs ↦ ?_⟩
      have h1s_pos : 0 < 1 + s := by linarith
      have h1Ts_pos : 0 < 1 + (T₀ + s) := by linarith
      have h1T_pos : 0 < 1 + T₀ := by linarith
      have hexp_neg_s : Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) =
          (1 + (T₀ + s)) ^ (-(K * γ)) * (1 + T₀) ^ (K * γ) := by
        rw [Real.exp_neg, hexp_θs s hs, mul_inv, Real.rpow_neg h1Ts_pos.le,
          Real.rpow_neg h1T_pos.le, inv_inv]
      have hexp_bd : Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) ≤
          (1 + T₀) ^ (K * γ) / (1 + s) ^ (1 : ℝ) := by
        rw [hexp_neg_s, Real.rpow_one]
        have hpow_le : (1 + s) ^ (1 : ℝ) ≤ (1 + (T₀ + s)) ^ (K * γ) := by
          calc (1 + s) ^ (1 : ℝ) ≤ (1 + (T₀ + s)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow h1s_pos.le (by linarith) zero_le_one
            _ ≤ (1 + (T₀ + s)) ^ (K * γ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hKγ.le
        rw [Real.rpow_one] at hpow_le
        rw [Real.rpow_neg h1Ts_pos.le, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ h1s_pos hpow_le)
          (Real.rpow_nonneg h1T_pos.le _)
      let F : ℝ → ℝ := fun r ↦ (K / (K * γ - 1)) * (1 + (T₀ + r)) ^ (K * γ - 1)
      have hF_cont : ContinuousOn F (Icc 0 s) :=
        continuousOn_const.mul
          ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).rpow_const
            fun r hr ↦ Or.inl (by
              simp only [Pi.add_apply, id_eq]
              linarith [hr.1, le_max_right (K ^ (1 / (1 : ℝ))) (0 : ℝ)]))
      have hF_deriv : ∀ r ∈ Ioo 0 s, HasDerivAt F (K * (1 + (T₀ + r)) ^ (K * γ - 2)) r := by
        intro r hr
        have h1r : 0 < 1 + (T₀ + r) := by linarith [hr.1]
        have hd_rpow : HasDerivAt (fun u : ℝ ↦ (1 + (T₀ + u)) ^ (K * γ - 1))
            ((K * γ - 1) * (1 + (T₀ + r)) ^ ((K * γ - 1) - 1)) r := by
          simpa using (((hasDerivAt_id r).const_add T₀).const_add 1).rpow_const
            (p := K * γ - 1) (Or.inl h1r.ne')
        refine (hd_rpow.const_mul (K / (K * γ - 1))).congr_deriv ?_
        have hexp2 : (K * γ - 1) - 1 = K * γ - 2 := by ring
        rw [hexp2]
        have hne : K * γ - 1 ≠ 0 := by linarith
        field_simp [hne]
      have hf_int : IntervalIntegrable (fun r : ℝ ↦ K * (1 + (T₀ + r)) ^ (K * γ - 2)) volume 0 s :=
        (continuousOn_const.mul
          ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).rpow_const
            fun r hr ↦ Or.inl (by
              simp only [Pi.add_apply, id_eq]
              linarith [hr.1, le_max_right (K ^ (1 / (1 : ℝ))) (0 : ℝ)]))
          ).intervalIntegrable_of_Icc hs
      have hae_eq : ∀ᵐ r ∂volume, r ∈ uIoc 0 s →
          Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r| =
            (1 + T₀) ^ (-(K * γ)) * (K * (1 + (T₀ + r)) ^ (K * γ - 2)) := by
        filter_upwards with r hr
        rw [uIoc_of_le hs] at hr
        have hr_pos : 0 < r := hr.1
        have h1r : 0 < 1 + (T₀ + r) := by linarith
        rw [hexp_θs r hr_pos.le, hderiv_θs r hr_pos]
        have hexp11 : (1 : ℝ) + 1 = (2 : ℝ) := by norm_num
        rw [hexp11]
        calc (1 + (T₀ + r)) ^ (K * γ) * (1 + T₀) ^ (-(K * γ)) *
                (K * 1 / (1 + (T₀ + r)) ^ (2 : ℝ))
            = (1 + T₀) ^ (-(K * γ)) *
                (K * ((1 + (T₀ + r)) ^ (K * γ) / (1 + (T₀ + r)) ^ (2 : ℝ))) := by
              ring
          _ = (1 + T₀) ^ (-(K * γ)) * (K * (1 + (T₀ + r)) ^ (K * γ - 2)) := by
              rw [← Real.rpow_sub h1r]
      have hF0_pos : 0 < F 0 := by
        dsimp only [F]
        have hden : 0 < K * γ - 1 := by linarith
        positivity
      have hint_le : ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r| ≤
          (1 + T₀) ^ (-(K * γ)) * ((K / (K * γ - 1)) * (1 + (T₀ + s)) ^ (K * γ - 1)) := by
        rw [intervalIntegral.integral_congr_ae hae_eq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv hf_int]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1T_pos.le _)
        dsimp only [F] at hF0_pos ⊢
        linarith
      have hcancel_T : (1 + T₀) ^ (K * γ) * (1 + T₀) ^ (-(K * γ)) = 1 := by
        rw [← Real.rpow_add h1T_pos, add_neg_cancel, Real.rpow_zero]
      have hconv_bd : Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
          ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r| ≤
            (K / (K * γ - 1)) / (1 + s) ^ (1 : ℝ) := by
        calc Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|
            ≤ ((1 + (T₀ + s)) ^ (-(K * γ)) * (1 + T₀) ^ (K * γ)) *
                ((1 + T₀) ^ (-(K * γ)) * ((K / (K * γ - 1)) * (1 + (T₀ + s)) ^ (K * γ - 1))) :=
              mul_le_mul hexp_neg_s.le hint_le
                (intervalIntegral.integral_nonneg hs fun _ _ ↦
                  mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
                (by positivity)
          _ = ((1 + T₀) ^ (K * γ) * (1 + T₀) ^ (-(K * γ))) * (K / (K * γ - 1)) *
                ((1 + (T₀ + s)) ^ (-(K * γ)) * (1 + (T₀ + s)) ^ (K * γ - 1)) := by ring
          _ = (K / (K * γ - 1)) * ((1 + (T₀ + s)) ^ (-(K * γ) + (K * γ - 1))) := by
              rw [hcancel_T, one_mul, ← Real.rpow_add h1Ts_pos]
          _ = (K / (K * γ - 1)) / (1 + (T₀ + s)) ^ (1 : ℝ) := by
              have hexp3 : -(K * γ) + (K * γ - 1) = -(1 : ℝ) := by ring
              rw [hexp3, Real.rpow_neg h1Ts_pos.le, Real.rpow_one, ← div_eq_mul_inv]
          _ ≤ (K / (K * γ - 1)) / (1 + s) ^ (1 : ℝ) := by
              rw [Real.rpow_one, Real.rpow_one]
              have hden : 0 < K * γ - 1 := by linarith
              exact div_le_div_of_nonneg_left (by positivity) h1s_pos (by linarith)
      have hB1_ge : M * K + (1 + T₀) ^ (K * γ) * ‖derivWithin x_s (Ici 0) 0‖ +
          M * (K / (K * γ - 1)) ≤ B1 := by
        dsimp only [B1]; linarith
      calc ‖x_s s - T (x_s s)‖
          ≤ M * θ_s s +
              Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) * ‖derivWithin x_s (Ici 0) 0‖ +
              M * (Real.exp (-(γ * ∫ τ in (0 : ℝ)..s, θ_s τ)) *
                ∫ r in (0 : ℝ)..s, Real.exp (γ * ∫ τ in (0 : ℝ)..r, θ_s τ) * |deriv θ_s r|) :=
            hstep1 s hs
        _ ≤ M * (K / (1 + s) ^ (1 : ℝ)) +
              ((1 + T₀) ^ (K * γ) / (1 + s) ^ (1 : ℝ)) * ‖derivWithin x_s (Ici 0) 0‖ +
              M * ((K / (K * γ - 1)) / (1 + s) ^ (1 : ℝ)) := by
            gcongr
            exact hθs_le s hs
        _ = (M * K + (1 + T₀) ^ (K * γ) * ‖derivWithin x_s (Ici 0) 0‖ +
              M * (K / (K * γ - 1))) / (1 + s) ^ (1 : ℝ) := by ring
        _ ≤ B1 / (1 + s) ^ (1 : ℝ) :=
            div_le_div_of_nonneg_right hB1_ge (Real.rpow_nonneg h1s_pos.le _)
  have hcont_head : ContinuousOn (fun t : ℝ ↦ ‖x t - T (x t)‖ * (1 + t) ^ ν) (Icc 0 T₀) := by
    have hT_cont_on : ContinuousOn (fun t : ℝ ↦ T (x t)) (Icc 0 T₀) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
        (hx.continuousOn.mono Icc_subset_Ici_self) t ht ε hε
      refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
      have hdist' := hδ r hr hdist
      rw [dist_eq_norm] at hdist' ⊢
      exact (hT_lip (x r) (hx.mem_set hr.1) (x t) (hx.mem_set ht.1)).trans_lt hdist'
    exact ((hx.continuousOn.mono Icc_subset_Ici_self).sub hT_cont_on).norm.mul
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [ht.1]))
  obtain ⟨B_head, hB_head⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_head
  let C_ν : ℝ := max (max B_head 0) (B_tail * (1 + T₀) ^ ν) + 1
  refine ⟨C_ν, by positivity, fun t ht ↦ ?_⟩
  have h1t_pos : 0 < 1 + t := by linarith [show 0 ≤ t from ht]
  rcases le_or_gt t T₀ with htT₀ | hT₀t
  · have hbd0 := hB_head t ⟨ht, htT₀⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h1t_pos.le _))] at hbd0
    have hC_ge : B_head ≤ C_ν := by
      dsimp only [C_ν]
      linarith [(le_max_left B_head 0).trans (le_max_left (max B_head 0) (B_tail * (1 + T₀) ^ ν))]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos h1t_pos ν)]
    exact hbd0.trans hC_ge
  · let s : ℝ := t - T₀
    have hs_pos : 0 < s := sub_pos.mpr hT₀t
    have hts : T₀ + s = t := add_sub_cancel T₀ t
    have h1s_pos : 0 < 1 + s := by linarith
    have h1t_le : (1 + t) ^ ν ≤ (1 + T₀) ^ ν * (1 + s) ^ ν := by
      rw [← Real.mul_rpow (by linarith) h1s_pos.le]
      exact Real.rpow_le_rpow h1t_pos.le (by dsimp only [s]; nlinarith) hν_pos.le
    have hxs_bd : ‖x t - T (x t)‖ ≤ B_tail / (1 + s) ^ ν := by
      have h1 := hB_tail s hs_pos.le
      dsimp only [x_s] at h1
      rwa [hts] at h1
    have hC_ge : B_tail * (1 + T₀) ^ ν ≤ C_ν := by
      dsimp only [C_ν]
      linarith [le_max_right (max B_head 0) (B_tail * (1 + T₀) ^ ν)]
    calc ‖x t - T (x t)‖ ≤ B_tail / (1 + s) ^ ν := hxs_bd
      _ = (B_tail * (1 + T₀) ^ ν) / ((1 + T₀) ^ ν * (1 + s) ^ ν) := by
          have hne : (1 + T₀) ^ ν ≠ 0 := (Real.rpow_pos_of_pos (by linarith) ν).ne'
          field_simp [hne]
      _ ≤ (B_tail * (1 + T₀) ^ ν) / (1 + t) ^ ν :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h1t_pos ν) h1t_le
      _ ≤ C_ν / (1 + t) ^ ν :=
          div_le_div_of_nonneg_right hC_ge (Real.rpow_nonneg h1t_pos.le ν)

end ConvergenceRate

/-! ### Intended-domain non-vacuity verification -/

section ConcreteInstantiation

private lemma concreteT_maps :
    MapsTo (fun x : ℝ ↦ min (max x 0) 1) (Icc 0 2) (Icc 0 2) := fun x _ ↦
  ⟨le_min (le_max_right x 0) zero_le_one, (min_le_right _ _).trans one_le_two⟩

private lemma concreteT_lip :
    ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2,
      ‖min (max x 0) 1 - min (max y 0) 1‖ ≤ ‖x - y‖ := fun x _ y _ ↦ by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  simp only [min_def, max_def]
  constructor <;> split_ifs <;>
    linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_le_abs (x - y)]

private lemma concreteTheta_ac :
    ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 / (1 + t)) 0 T₀ := by
  intro T₀ hT₀
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ 1 / (1 + t)) (Icc 0 T₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have hd : ∀ z ∈ Icc 0 T₀,
        HasDerivWithinAt (fun t : ℝ ↦ 1 / (1 + t)) (-1 / (1 + z) ^ 2) (Icc 0 T₀) z := by
      intro z hz
      have h1z : 0 < 1 + z := by linarith [hz.1]
      have hd1 := (hasDerivAt_const z (1 : ℝ)).div ((hasDerivAt_id z).const_add 1) h1z.ne'
      refine (hd1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]
      ring
    have hbound := (convex_Icc 0 T₀).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (1 : ℝ)) hd
      (fun z hz ↦ ?_) hb ha
    · simpa [dist_eq_norm] using hbound
    · have h1z : 0 < 1 + z := by linarith [hz.1]
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]
      nlinarith [hz.1]
  rw [← uIcc_of_le hT₀] at hlip
  exact hlip.absolutelyContinuousOnInterval

private lemma concreteTheta_int :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, 1 / (1 + s)) atTop atTop := by
  have hev : ∀ᶠ t in atTop, Real.log (1 + t) = ∫ s in (0 : ℝ)..t, 1 / (1 + s) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := integral_theta_one_eq (K := 1) ht
    simpa using h1.symm
  exact (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' hev

private lemma concreteTheta_cond5 :
    IntegrableOn (deriv (fun t : ℝ ↦ 1 / (1 + t))) (Ici 0) volume ∨
      Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ 1 / (1 + s)) t / (1 / (1 + t))) atTop (𝓝 0) := by
  refine Or.inr ?_
  have hev : ∀ᶠ t in atTop,
      deriv (fun s : ℝ ↦ 1 / (1 + s)) t / (1 / (1 + t)) = -1 / (1 + t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1t : 0 < 1 + t := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ 1 / (1 + s)) (-1 / (1 + t) ^ 2) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_add 1) h1t.ne'
        ).congr_deriv ?_
      simp only [id]
      ring
    rw [hd.deriv]
    field_simp [h1t.ne']
  exact (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' (hev.mono fun _ h ↦ h.symm)

private lemma concrete_viscosityVPSol_eq :
    viscosityVPSol (Icc (0 : ℝ) 2) (fun x ↦ x / 2 + 1 / 4) (fun x ↦ min (max x 0) 1) = 1 / 2 := by
  have hf_lip : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2,
      ‖(x / 2 + 1 / 4) - (y / 2 + 1 / 4)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : (x / 2 + 1 / 4) - (y / 2 + 1 / 4) = (1 / 2 : ℝ) * (x - y) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hFix_ne : (fixedPointsOn (Icc (0 : ℝ) 2) (fun x ↦ min (max x 0) 1)).Nonempty :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [Function.IsFixedPt]⟩
  have hvp : IsViscosityVPSol (Icc (0 : ℝ) 2) (fun x ↦ x / 2 + 1 / 4)
      (fun x ↦ min (max x 0) 1) (1 / 2) := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num [Function.IsFixedPt]⟩, fun z hz ↦ ?_⟩
    have hz1 : z ≤ 1 := by
      have hTz : min (max z 0) 1 = z := hz.2
      linarith [min_le_right (max z 0) 1]
    rw [RCLike.inner_apply, conj_trivial]
    nlinarith
  exact (existsUnique_isViscosityVPSol isClosed_Icc (convex_Icc 0 2) (by norm_num) (by norm_num)
    hf_lip concreteT_lip hFix_ne).unique
    (isViscosityVPSol_viscosityVPSol isClosed_Icc (convex_Icc 0 2) (by norm_num) (by norm_num)
      hf_lip concreteT_lip hFix_ne) hvp

/-- Concrete non-vacuity verification on `H = ℝ`, `C = [0, 2]`, `f(x) = x / 2 + 1 / 4`,
`T(x) = min(max(x, 0), 1)`, and `θ(t) = 1 / (1 + t)`: the hypotheses of the variational problem
and the strong convergence theorem are jointly satisfied with unique variational solution
`q* = 1 / 2`. -/
theorem concrete_viscosity_example_converges :
    let C : Set ℝ := Icc 0 2
    let f : ℝ → ℝ := fun x ↦ x / 2 + 1 / 4
    let T : ℝ → ℝ := fun x ↦ min (max x 0) 1
    let θ : ℝ → ℝ := fun t ↦ 1 / (1 + t)
    viscosityVPSol C f T = 1 / 2 ∧
      Tendsto (cdsTrajectory C f T θ 2) atTop (𝓝 (1 / 2)) := by
  intro C f T θ
  have hC_ne : C.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_two⟩
  have hf_maps : MapsTo f C C := fun x hx ↦ by
    dsimp only [f]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : f x - f y = (1 / 2 : ℝ) * (x - y) := by dsimp only [f]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hFix_ne : (fixedPointsOn C T).Nonempty :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [T, Function.IsFixedPt]⟩
  have hq_eq : viscosityVPSol C f T = 1 / 2 := concrete_viscosityVPSol_eq
  have hθ_cont : ContinuousOn θ (Ici 0) := by
    simpa [θ] using theta_rpow_continuousOn (K := 1) (ν := 1)
  have hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t := fun t ht ↦ by
    dsimp only [θ]
    have : 0 < 1 + t := by linarith [show 0 ≤ t from ht]
    positivity
  have hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1 := fun t ht ↦ by
    dsimp only [θ]
    rw [div_le_one (by linarith [show 0 ≤ t from ht])]
    linarith [show 0 ≤ t from ht]
  have hθ_zero : Tendsto θ atTop (𝓝 0) := by
    dsimp only [θ]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hx := isCDSTrajectory_cdsTrajectory hC_ne isClosed_Icc (convex_Icc 0 2) (by norm_num)
    (by norm_num) hf_maps concreteT_maps hf_lip concreteT_lip hθ_cont
    (fun t ht ↦ ⟨(hθ_pos t ht).le, hθ_le_one t ht⟩) (show (2 : ℝ) ∈ C by simp [C])
  have hconv := tendsto_cdsTrajectory_viscosityVPSol hC_ne isClosed_Icc (convex_Icc 0 2)
    (by norm_num) (by norm_num) hf_lip concreteT_lip hFix_ne concreteTheta_ac hθ_pos hθ_le_one
    hθ_zero concreteTheta_int concreteTheta_cond5 hx
  rw [hq_eq] at hconv
  exact ⟨hq_eq, hconv⟩

/-- Concrete non-vacuity verification for perturbed stability and both branches of the polynomial
convergence rate estimate on `H = ℝ` and `C = [0, 2]`:
1. With `f(x) = x / 2 + 1 / 4`, `T(x) = min(max(x, 0), 1)`, `θ(t) = 1 / (1 + t)`, and nonzero
   perturbation `h(t) = 1 / (1 + t)^2`, the perturbed system admits a global trajectory converging
   to `q* = 1 / 2`.
2. With sublinear weight `θ_sub(t) = 1 / (1 + t)^(1 / 2)`, the trajectory of `(CDS)` from `x₀ = 2`
   satisfies the `O((1 + t)^(-1 / 2))` residual rate bound.
3. With `f₁(x) = x / 2 + 1 / 2`, critical weight `θ₁(t) = 3 / (1 + t)^1` (`K = 3 > 1 / (1 - α)`),
   and explicit non-constant trajectory `x₁(t) = 1 + (1 / 2) * exp (-t) * (1 + t)^(3 / 2)`, the
   trajectory solves `(CDS)` and satisfies the `O((1 + t)^(-1))` residual rate bound. -/
theorem concrete_viscosity_stability_and_rate_witness :
    let C : Set ℝ := Icc 0 2
    let f : ℝ → ℝ := fun x ↦ x / 2 + 1 / 4
    let f₁ : ℝ → ℝ := fun x ↦ x / 2 + 1 / 2
    let T : ℝ → ℝ := fun x ↦ min (max x 0) 1
    let θ : ℝ → ℝ := fun t ↦ 1 / (1 + t)
    let h : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ 2
    let θ_sub : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ (1 / 2 : ℝ)
    let x₁ : ℝ → ℝ := fun t ↦ 1 + (1 / 2 : ℝ) * Real.exp (-t) * (1 + t) ^ (3 / 2 : ℝ)
    (∃ y : ℝ → ℝ,
      IsPCDSTrajectory C f T θ h 2 y ∧ Tendsto y atTop (𝓝 (1 / 2))) ∧
      (∃ C_sub > (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
        ‖cdsTrajectory C f T θ_sub 2 t - T (cdsTrajectory C f T θ_sub 2 t)‖ ≤
          C_sub / (1 + t) ^ (1 / 2 : ℝ)) ∧
      (IsCDSTrajectory C f₁ T (fun t ↦ 3 / (1 + t) ^ (1 : ℝ)) (3 / 2) x₁ ∧
        ∃ C₁ > (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
          ‖x₁ t - T (x₁ t)‖ ≤ C₁ / (1 + t) ^ (1 : ℝ)) := by
  intro C f f₁ T θ h θ_sub x₁
  have hC_ne : C.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_two⟩
  have hf_maps : MapsTo f C C := fun x hx ↦ by
    dsimp only [f]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : f x - f y = (1 / 2 : ℝ) * (x - y) := by dsimp only [f]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hf₁_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f₁ x - f₁ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : f₁ x - f₁ y = (1 / 2 : ℝ) * (x - y) := by dsimp only [f₁]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hFix_ne : (fixedPointsOn C T).Nonempty :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [T, Function.IsFixedPt]⟩
  have hstab : ∃ y : ℝ → ℝ,
      IsPCDSTrajectory C f T θ h 2 y ∧
        Tendsto y atTop (𝓝 (1 / 2)) := by
    have hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t := fun t ht ↦ by
      dsimp only [θ]
      have : 0 < 1 + t := by linarith [show 0 ≤ t from ht]
      positivity
    have hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1 := fun t ht ↦ by
      dsimp only [θ]
      rw [div_le_one (by linarith [show 0 ≤ t from ht])]
      linarith [show 0 ≤ t from ht]
    have hθ_zero : Tendsto θ atTop (𝓝 0) := by
      dsimp only [θ]
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hh_cont : ContinuousOn h (Ici 0) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun t ht ↦ pow_ne_zero 2 (by linarith [show 0 ≤ t from ht])
    have hh_cond : IntegrableOn h (Ici 0) volume ∨
        Tendsto (fun t ↦ ‖h t‖ / θ t) atTop (𝓝 0) := by
      refine Or.inr ?_
      have hev : ∀ᶠ t in atTop, ‖h t‖ / θ t = 1 / (1 + t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h1t : 0 < 1 + t := by linarith
        dsimp only [h, θ]
        rw [Real.norm_of_nonneg (by positivity)]
        field_simp [h1t.ne']
      exact (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' (hev.mono fun _ h ↦ h.symm)
    obtain ⟨⟨y, hy, hconv⟩, _⟩ := exists_and_eqOn_and_tendsto_isPCDSTrajectory hC_ne isClosed_Icc
      (convex_Icc 0 2) (by norm_num) (by norm_num) hf_maps concreteT_maps hf_lip concreteT_lip
      hFix_ne concreteTheta_ac hθ_pos hθ_le_one hθ_zero concreteTheta_int concreteTheta_cond5
      hh_cont hh_cond (show (2 : ℝ) ∈ C by simp [C])
    rw [concrete_viscosityVPSol_eq] at hconv
    exact ⟨y, hy, hconv⟩
  have hrate_sub : ∃ C_sub > (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      ‖cdsTrajectory C f T θ_sub 2 t - T (cdsTrajectory C f T θ_sub 2 t)‖ ≤
        C_sub / (1 + t) ^ (1 / 2 : ℝ) := by
    have hθ_sub_mem : ∀ t ∈ Ici (0 : ℝ), θ_sub t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
      have h1t : 1 ≤ 1 + t := by linarith [show 0 ≤ t from ht]
      have h1t_pos : 0 < 1 + t := by linarith
      refine ⟨by dsimp only [θ_sub]; positivity, ?_⟩
      dsimp only [θ_sub]
      rw [div_le_one (Real.rpow_pos_of_pos h1t_pos _)]
      exact Real.one_le_rpow h1t (by norm_num)
    have hx_sub := isCDSTrajectory_cdsTrajectory hC_ne isClosed_Icc (convex_Icc 0 2) (by norm_num)
      (by norm_num) hf_maps concreteT_maps hf_lip concreteT_lip
      (theta_rpow_continuousOn (K := 1) (ν := 1 / 2)) hθ_sub_mem (show (2 : ℝ) ∈ C by simp [C])
    exact norm_sub_apply_le_of_theta_div_rpow hC_ne isClosed_Icc (convex_Icc 0 2) (by norm_num)
      (by norm_num) hf_lip concreteT_lip hFix_ne (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
      hx_sub
  have hx₁_traj : IsCDSTrajectory C f₁ T (fun t ↦ 3 / (1 + t) ^ (1 : ℝ)) (3 / 2) x₁ := by
    have hx₁_c1 : ContDiffOn ℝ 1 x₁ (Ici 0) := by
      have hbase : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 + t) ^ (3 / 2 : ℝ)) (Ici 0) :=
        (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
          fun t ht ↦ by simp only [id_eq]; linarith [show 0 ≤ t from ht]
      have hexp : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) :=
        (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      exact contDiffOn_const.add ((contDiffOn_const.mul hexp).mul hbase)
    have hx₁_mem : ∀ t ∈ Ici (0 : ℝ), x₁ t ∈ C := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      have h1t_pos : 0 < 1 + t := by linarith
      have hu_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-t) * (1 + t) ^ (3 / 2 : ℝ) := by positivity
      have hu_le : (1 / 2 : ℝ) * Real.exp (-t) * (1 + t) ^ (3 / 2 : ℝ) ≤ 1 := by
        have hexp_sum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * t) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hexp_sum
        have hpoly : (1 + t) ^ 3 ≤ 4 * Real.exp (2 * t) := by nlinarith
        have hsq : ((1 + t) ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 * Real.exp t) ^ 2 := by
          have hlhs : ((1 + t) ^ (3 / 2 : ℝ)) ^ 2 = (1 + t) ^ 3 := by
            rw [← Real.rpow_natCast ((1 + t) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul h1t_pos.le]
            norm_num
          have hrhs : (2 * Real.exp t) ^ 2 = 4 * Real.exp (2 * t) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            norm_num
          rw [hlhs, hrhs]
          exact hpoly
        have hle_exp : (1 + t) ^ (3 / 2 : ℝ) ≤ 2 * Real.exp t :=
          (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        rw [Real.exp_neg]
        calc (1 / 2 : ℝ) * (Real.exp t)⁻¹ * (1 + t) ^ (3 / 2 : ℝ)
            ≤ (1 / 2 : ℝ) * (Real.exp t)⁻¹ * (2 * Real.exp t) :=
              mul_le_mul_of_nonneg_left hle_exp (by positivity)
          _ = 1 := by field_simp [(Real.exp_pos t).ne']
      exact ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
    refine ⟨hx₁_c1, hx₁_mem, by dsimp only [x₁]; norm_num, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht
    have h1t_pos : 0 < 1 + t := by linarith
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ)) t := by
      have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1t_pos.ne')
      refine h1.congr_deriv ?_
      norm_num
    have hd_x₁ : HasDerivAt x₁
        ((1 / 2 : ℝ) * (-Real.exp (-t)) * (1 + t) ^ (3 / 2 : ℝ) +
          (1 / 2 : ℝ) * Real.exp (-t) * ((3 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ))) t := by
      exact (((hd_exp.const_mul (1 / 2 : ℝ)).mul hd_pow).const_add 1).congr_deriv (by ring)
    rw [hd_x₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    have hTx₁ : T (x₁ t) = 1 := by
      have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-t) * (1 + t) ^ (3 / 2 : ℝ) := by positivity
      have hge1 : 1 ≤ x₁ t := by dsimp only [x₁]; linarith
      dsimp only [T]
      rw [max_eq_left (by linarith), min_eq_right hge1]
    have hpow_rel : (1 + t) ^ (3 / 2 : ℝ) = (1 + t) ^ (1 / 2 : ℝ) * (1 + t) := by
      have hexp : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [hexp, Real.rpow_add_one h1t_pos.ne']
    dsimp only [f₁, x₁, smul_eq_mul]
    rw [hTx₁, Real.rpow_one, hpow_rel]
    field_simp [h1t_pos.ne']
    ring
  have hrate_crit := norm_sub_apply_le_of_theta_div_rpow hC_ne isClosed_Icc (convex_Icc 0 2)
    (by norm_num) (by norm_num) hf₁_lip concreteT_lip hFix_ne (Or.inr ⟨rfl, by norm_num⟩) hx₁_traj
  refine ⟨hstab, hrate_sub, hx₁_traj, ?_⟩
  simpa using hrate_crit

end ConcreteInstantiation

end Papers.arxiv_2211_06948
