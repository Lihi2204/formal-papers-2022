module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.PenaltyReduction

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Differential-Relation Penalty Gradient, Subdifferential Calculus, and `Theorem 3`

Formalization of Section 4 (`Formula 16'`, `Theorem 3`, eq. `\label{17}`, lines 291–439) of
A. V. Fominyh, *The Subdifferential Descent Method in a Nonsmooth Variational Problem*
(`arXiv:2205.01093`):

1. **Differential-relation penalty Gateaux gradient (lines 294–297)**: `gradPhi`, `memLp_gradPhi`,
   `hasDirDerivRight_phiPenalty`, and `isFuncSubdiffAt_phiPenalty` via Fubini / integration by
   parts.
2. **Functional subdifferential calculus (`\label{16'}`, lines 396–420)**:
   `isFuncSubdiffAt_smul_nonneg`, `isFuncSubdiffAt_add`, and `formula_sixteen_prime_subdiff_I`.
3. **Necessary minimum condition (`Theorem 3`, eq. `\label{17}`, lines 423–437)**:
   `zero_mem_funcSubdiff_of_isMinOn` and `theorem_three_necessary_optimality`.

## Main declarations

* `Papers.arxiv_2205_01093.gradPhi`, `Papers.arxiv_2205_01093.memLp_gradPhi`,
  `Papers.arxiv_2205_01093.hasDirDerivRight_phiPenalty`,
  `Papers.arxiv_2205_01093.isFuncSubdiffAt_phiPenalty`.
* `Papers.arxiv_2205_01093.isFuncSubdiffAt_smul_nonneg`,
  `Papers.arxiv_2205_01093.isFuncSubdiffAt_add`,
  `Papers.arxiv_2205_01093.formula_sixteen_prime_subdiff_I`,
  `Papers.arxiv_2205_01093.zero_mem_funcSubdiff_of_isMinOn`,
  `Papers.arxiv_2205_01093.theorem_three_necessary_optimality`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 4, eqs. `\label{16'}`, `\label{17}` & `Theorem 3` (lines 291–439):
    `gradPhi`, `memLp_gradPhi`, `hasDirDerivRight_phiPenalty`, `isFuncSubdiffAt_phiPenalty`,
    `isFuncSubdiffAt_smul_nonneg`, `isFuncSubdiffAt_add`,
    `formula_sixteen_prime_subdiff_I`, `zero_mem_funcSubdiff_of_isMinOn`,
    `theorem_three_necessary_optimality`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2205_01093

/-- Gateaux gradient $\nabla \varphi(x, z)(t) = \big(x(t) - x_0 - \int_0^t z(\tau)\,d\tau,\;
-\int_t^T (x(\tau) - x_0 - \int_0^\tau z(s)\,ds)\,d\tau\big) \in \mathbb{R}^{2n}$ of the
differential-relation penalty functional $\varphi$ (lines 294–297). -/
@[expose] noncomputable def gradPhi {n : ℕ} (T : ℝ) (x₀ : Eucl n) (x z : ℝ → Eucl n) (t : ℝ) :
    StateDeriv n :=
  pairStateDeriv (x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ)
    (-(∫ τ in t..T, (x τ - x₀ - ∫ s in (0 : ℝ)..τ, z s)))

/-- Definitional characterization of `gradPhi`. -/
lemma gradPhi_def {n : ℕ} (T : ℝ) (x₀ : Eucl n) (x z : ℝ → Eucl n) (t : ℝ) :
    gradPhi T x₀ x z t =
      pairStateDeriv (x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ)
        (-(∫ τ in t..T, (x τ - x₀ - ∫ s in (0 : ℝ)..τ, z s))) :=
  rfl

private lemma isPiecewiseContinuousOn_primitive {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ → Eucl n} (hz : IsPiecewiseContinuousOn T z) :
    IsPiecewiseContinuousOn T (fun t ↦ ∫ τ in (0 : ℝ)..t, z τ) :=
  .of_continuousOn ((intervalIntegral.continuousOn_primitive_interval'
    (hz.intervalIntegrable hT) left_mem_uIcc).mono (by rw [Set.uIcc_of_le hT]))

private lemma isPiecewiseContinuousOn_upperPrimitive {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {e : ℝ → Eucl n} (he : IsPiecewiseContinuousOn T e) :
    IsPiecewiseContinuousOn T (fun t ↦ ∫ τ in t..T, e τ) := by
  have hint := he.intervalIntegrable hT
  have hcont_prim : ContinuousOn (fun t ↦ (∫ τ in (0 : ℝ)..T, e τ) - ∫ τ in (0 : ℝ)..t, e τ)
      (Set.Icc 0 T) :=
    continuousOn_const.sub ((intervalIntegral.continuousOn_primitive_interval'
      hint left_mem_uIcc).mono (by rw [Set.uIcc_of_le hT]))
  refine .of_continuousOn (hcont_prim.congr fun t ht ↦ ?_)
  have hint_0t : IntervalIntegrable e volume 0 t :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
  have hint_tT : IntervalIntegrable e volume t T :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hT]; exact ht))
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals hint_0t hint_tT

/-- `gradPhi` belongs to $L_2^{2n}[0, T]$. -/
lemma memLp_gradPhi {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : Eucl n)
    {x z : ℝ → Eucl n} (hx : TauCeti.IsPiecewiseC1On x 0 T)
    (hz : IsPiecewiseContinuousOn T z) :
    MemLp (gradPhi T x₀ x z) 2 (intervalMeasure T) := by
  let e : ℝ → Eucl n := fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ
  have he_pc : IsPiecewiseContinuousOn T e :=
    ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).sub
      (.of_continuousOn continuousOn_const)).sub
      (isPiecewiseContinuousOn_primitive hT hz)
  exact (he_pc.pair (isPiecewiseContinuousOn_upperPrimitive hT he_pc).neg).memLp 2

private lemma integral_inner_primitive_eq_integral_inner_upperPrimitive {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {e h₂ : ℝ → Eucl n}
    (he : IsPiecewiseContinuousOn T e) (hh₂ : IsPiecewiseContinuousOn T h₂) :
    (∫ t in (0 : ℝ)..T, ⟪e t, ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, e τ, h₂ t⟫_ℝ := by
  let F : ℝ → ℝ → ℝ := fun t τ ↦ if τ ≤ t then ⟪e t, h₂ τ⟫_ℝ else 0
  let μ₀ : Measure ℝ := volume.restrict (Set.uIoc 0 T)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Set.uIoc_of_le hT]⟩
  have hμ₀_le : μ₀ ≤ intervalMeasure T := by
    dsimp only [μ₀]
    rw [Set.uIoc_of_le hT, intervalMeasure_def]
    exact Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
  have he_meas : AEStronglyMeasurable e μ₀ := he.aestronglyMeasurable.mono_measure hμ₀_le
  have hh₂_meas : AEStronglyMeasurable h₂ μ₀ := hh₂.aestronglyMeasurable.mono_measure hμ₀_le
  have hint_e := he.intervalIntegrable hT
  have hint_h₂ := hh₂.intervalIntegrable hT
  obtain ⟨_, ⟨M_e, he_b⟩⟩ := he
  obtain ⟨_, ⟨M_h₂, hh₂_b⟩⟩ := hh₂
  have hF_int : Integrable (Function.uncurry F) (μ₀.prod μ₀) := by
    have h_inner_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪e p.1, h₂ p.2⟫_ℝ) (μ₀.prod μ₀) :=
      (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
        ((he_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hh₂_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have h_ind_eq : Function.uncurry F =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ ⟪e p.1, h₂ p.2⟫_ℝ) := by
      ext ⟨t, τ⟩
      simp [F, Set.indicator]
    have h_meas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ₀.prod μ₀) := by
      rw [h_ind_eq]
      exact h_inner_meas.indicator h_meas_set
    have h_ae1 : ∀ᵐ p ∂(μ₀.prod μ₀), p.1 ∈ Set.Icc 0 T := by
      have h1 : ∀ᵐ t ∂μ₀, t ∈ Set.Icc 0 T := by
        dsimp only [μ₀]
        rw [Set.uIoc_of_le hT, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Icc_self ht
      exact Measure.quasiMeasurePreserving_fst.ae h1
    have h_ae2 : ∀ᵐ p ∂(μ₀.prod μ₀), p.2 ∈ Set.Icc 0 T := by
      have h2 : ∀ᵐ τ ∂μ₀, τ ∈ Set.Icc 0 T := by
        dsimp only [μ₀]
        rw [Set.uIoc_of_le hT, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Icc_self ht
      exact Measure.quasiMeasurePreserving_snd.ae h2
    refine Integrable.of_bound hF_meas (max M_e 0 * max M_h₂ 0) ?_
    filter_upwards [h_ae1, h_ae2] with ⟨t, τ⟩ ht1 ht2
    dsimp only [Function.uncurry, F]
    split_ifs with hτt
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (e t) (h₂ τ)).trans
        (mul_le_mul ((he_b t ht1).trans (le_max_left _ _))
          ((hh₂_b τ ht2).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    · rw [norm_zero]
      positivity
  have hswap := MeasureTheory.intervalIntegral_integral_swap hF_int
  have hlhs : (∫ t in (0 : ℝ)..T, ∫ τ, F t τ ∂μ₀) =
      ∫ t in (0 : ℝ)..T, ⟪e t, ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun t ht_u ↦ ?_
    rw [Set.uIoc_of_le hT] at ht_u
    have ht : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht_u
    have hμ₀_int : ∫ τ, F t τ ∂μ₀ = ∫ τ in (0 : ℝ)..T, F t τ := by
      dsimp only [μ₀]
      rw [Set.uIoc_of_le hT, ← intervalIntegral.integral_of_le hT]
    rw [hμ₀_int]
    have hint_h₂_0t : IntervalIntegrable h₂ volume 0 t :=
      hint_h₂.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
    have hF_0t : (∫ τ in (0 : ℝ)..t, F t τ) = ⟪e t, ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ := by
      have hcongr : (∫ τ in (0 : ℝ)..t, F t τ) = ∫ τ in (0 : ℝ)..t, ⟪e t, h₂ τ⟫_ℝ := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Eventually.of_forall fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ht.1] at hτ
        simp [F, hτ.2]
      rw [hcongr]
      exact ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (e t)) hint_h₂_0t
    have hF_tT : (∫ τ in t..T, F t τ) = 0 := by
      have hcongr : (∫ τ in t..T, F t τ) = ∫ _ in t..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Eventually.of_forall fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ht.2] at hτ
        simp [F, not_le.mpr hτ.1]
      rw [hcongr, intervalIntegral.integral_zero]
    have hF_int_0t : IntervalIntegrable (F t) volume 0 t := by
      refine IntervalIntegrable.congr_ae
        ⟨(innerSL ℝ (e t)).integrable_comp hint_h₂_0t.1,
         (innerSL ℝ (e t)).integrable_comp hint_h₂_0t.2⟩ ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht.1] at hτ
      simp [F, hτ.2]
    have hF_int_tT : IntervalIntegrable (F t) volume t T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht.2] at hτ
      simp [F, not_le.mpr hτ.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_int_0t hF_int_tT, hF_0t, hF_tT,
      add_zero]
  have hrhs : (∫ τ, (∫ t in (0 : ℝ)..T, F t τ) ∂μ₀) =
      ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, e τ, h₂ t⟫_ℝ := by
    have hμ₀_outer : (∫ τ, (∫ t in (0 : ℝ)..T, F t τ) ∂μ₀) =
        ∫ τ in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F t τ := by
      dsimp only [μ₀]
      rw [Set.uIoc_of_le hT]
      exact (intervalIntegral.integral_of_le (μ := volume) hT).symm
    rw [hμ₀_outer]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun τ hτ_u ↦ ?_
    rw [Set.uIoc_of_le hT] at hτ_u
    have hτ : τ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hτ_u
    have hint_e_τT : IntervalIntegrable e volume τ T :=
      hint_e.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hT]; exact hτ))
    have hne_τ : ∀ᵐ t ∂volume, t ≠ τ := by simp [ae_iff, measure_singleton]
    have hF_0τ : (∫ t in (0 : ℝ)..τ, F t τ) = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..τ, F t τ) = ∫ _ in (0 : ℝ)..τ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne_τ] with t ht htu
        rw [Set.uIoc_of_le hτ.1] at htu
        have hlt : ¬ τ ≤ t := not_le.mpr (lt_of_le_of_ne htu.2 ht)
        simp [F, hlt]
      rw [hcongr, intervalIntegral.integral_zero]
    have hF_τT : (∫ t in τ..T, F t τ) = ⟪∫ t in τ..T, e t, h₂ τ⟫_ℝ := by
      have hcongr : (∫ t in τ..T, F t τ) = ∫ t in τ..T, ⟪h₂ τ, e t⟫_ℝ := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [Set.uIoc_of_le hτ.2] at ht
        simp [F, ht.1.le, real_inner_comm]
      rw [hcongr, real_inner_comm]
      exact ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (h₂ τ)) hint_e_τT
    have hF_int_0τ : IntervalIntegrable (fun t ↦ F t τ) volume 0 τ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne_τ] with t ht htu
      rw [Set.uIoc_of_le hτ.1] at htu
      have hlt : ¬ τ ≤ t := not_le.mpr (lt_of_le_of_ne htu.2 ht)
      simp [F, hlt]
    have hF_int_τT : IntervalIntegrable (fun t ↦ F t τ) volume τ T := by
      refine IntervalIntegrable.congr_ae
        ⟨(innerSL ℝ (h₂ τ)).integrable_comp hint_e_τT.1,
         (innerSL ℝ (h₂ τ)).integrable_comp hint_e_τT.2⟩ ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le hτ.2] at ht
      simp [F, ht.1.le, real_inner_comm]
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_int_0τ hF_int_τT, hF_0τ, hF_τT,
      zero_add]
  exact (hlhs.symm.trans hswap).trans hrhs

private lemma intervalIntegrable_inner_of_pc {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Eucl n}
    (hu : IsPiecewiseContinuousOn T u) (hv : IsPiecewiseContinuousOn T v) :
    IntervalIntegrable (fun t ↦ ⟪u t, v t⟫_ℝ) volume 0 T := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hu_aem : AEStronglyMeasurable u (intervalMeasure T) := hu.aestronglyMeasurable
  have hv_aem : AEStronglyMeasurable v (intervalMeasure T) := hv.aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  obtain ⟨_, ⟨Mu, hbu⟩⟩ := hu
  obtain ⟨_, ⟨Mv, hbv⟩⟩ := hv
  have hint_Icc : IntegrableOn (fun t ↦ ⟪u t, v t⟫_ℝ) (Set.Icc 0 T) volume := by
    refine Integrable.of_bound (hu_aem.inner hv_aem) (max Mu 0 * max Mv 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hbu t ht).trans (le_max_left _ _))
        ((hbv t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  exact hint_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma phiPenalty_quotient_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : Eucl n)
    {x z h₁ h₂ : ℝ → Eucl n}
    (hx : IsPiecewiseContinuousOn T x) (hz : IsPiecewiseContinuousOn T z)
    (hh₁ : IsPiecewiseContinuousOn T h₁) (hh₂ : IsPiecewiseContinuousOn T h₂)
    {α : ℝ} (hα : α ≠ 0) :
    (phiPenalty T x₀ (x + α • h₁) (z + α • h₂) - phiPenalty T x₀ x z) / α =
      (∫ t in (0 : ℝ)..T, ⟪x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ,
        h₁ t - ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ) +
        (1 / 2 : ℝ) * α * ∫ t in (0 : ℝ)..T, ‖h₁ t - ∫ τ in (0 : ℝ)..t, h₂ τ‖ ^ 2 := by
  let e : ℝ → Eucl n := fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ
  let δe : ℝ → Eucl n := fun t ↦ h₁ t - ∫ τ in (0 : ℝ)..t, h₂ τ
  have he_pc : IsPiecewiseContinuousOn T e :=
    (hx.sub (.of_continuousOn continuousOn_const)).sub (isPiecewiseContinuousOn_primitive hT hz)
  have hδe_pc : IsPiecewiseContinuousOn T δe :=
    hh₁.sub (isPiecewiseContinuousOn_primitive hT hh₂)
  have hint_e_sq : IntervalIntegrable (fun t ↦ ‖e t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_inner_of_pc hT he_pc he_pc).congr fun t _ ↦ real_inner_self_eq_norm_sq _
  have hint_e_δe : IntervalIntegrable (fun t ↦ ⟪e t, δe t⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_pc hT he_pc hδe_pc
  have hint_δe_sq : IntervalIntegrable (fun t ↦ ‖δe t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_inner_of_pc hT hδe_pc hδe_pc).congr fun t _ ↦ real_inner_self_eq_norm_sq _
  have hint_z := hz.intervalIntegrable hT
  have hint_smul_h₂ := (hh₂.smul α).intervalIntegrable hT
  have h_int1 :
      (∫ t in (0 : ℝ)..T, ‖(x + α • h₁) t - x₀ - ∫ τ in (0 : ℝ)..t, (z + α • h₂) τ‖ ^ 2) =
        ∫ t in (0 : ℝ)..T, (‖e t‖ ^ 2 + (2 * α * ⟪e t, δe t⟫_ℝ + α ^ 2 * ‖δe t‖ ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hint_z_0t : IntervalIntegrable z volume 0 t :=
      hint_z.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
    have hint_smul_0t : IntervalIntegrable (fun τ ↦ α • h₂ τ) volume 0 t :=
      hint_smul_h₂.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
    have h_vec : (x + α • h₁) t - x₀ - ∫ τ in (0 : ℝ)..t, (z + α • h₂) τ = e t + α • δe t := by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [intervalIntegral.integral_add (f := z) (g := fun τ ↦ α • h₂ τ) hint_z_0t hint_smul_0t,
        intervalIntegral.integral_smul]
      dsimp only [e, δe]
      rw [smul_sub]
      abel
    rw [h_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (δe t) (e t)]
    ring
  rw [phiPenalty_def, phiPenalty_def, ← mul_sub, h_int1,
    intervalIntegral.integral_add hint_e_sq
      ((hint_e_δe.const_mul (2 * α)).add (hint_δe_sq.const_mul (α ^ 2))),
    intervalIntegral.integral_add (hint_e_δe.const_mul (2 * α)) (hint_δe_sq.const_mul (α ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp only [e, δe]
  field_simp [hα]
  ring

/-- Right-hand directional derivative of $\xi \mapsto \varphi(x, z)$ on
$C_n[0, T] \times P_n[0, T]$ (lines 294–297). -/
theorem hasDirDerivRight_phiPenalty {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : Eucl n)
    {x z : ℝ → Eucl n} (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z)
    {ξ g : ℝ → StateDeriv n}
    (hξx : (fun t ↦ statePart (ξ t)) = x) (hξz : (fun t ↦ derivPart (ξ t)) = z)
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    HasDirDerivRight
      (fun η ↦ phiPenalty T x₀ (fun t ↦ statePart (η t)) (fun t ↦ derivPart (η t))) ξ g
      (l2InnerProd T (gradPhi T x₀ x z) g) := by
  let h₁ : ℝ → Eucl n := fun t ↦ statePart (g t)
  let h₂ : ℝ → Eucl n := fun t ↦ derivPart (g t)
  let e : ℝ → Eucl n := fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ
  let δe : ℝ → Eucl n := fun t ↦ h₁ t - ∫ τ in (0 : ℝ)..t, h₂ τ
  have he_pc : IsPiecewiseContinuousOn T e :=
    ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).sub (.of_continuousOn continuousOn_const)).sub
      (isPiecewiseContinuousOn_primitive hT hz)
  have h_inner_eq : l2InnerProd T (gradPhi T x₀ x z) g = ∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ := by
    have hint1 : IntervalIntegrable (fun t ↦ ⟪e t, h₁ t⟫_ℝ) volume 0 T :=
      intervalIntegrable_inner_of_pc hT he_pc (isPiecewiseContinuousOn_of_isPiecewiseC1On hgx)
    have hint2 : IntervalIntegrable (fun t ↦ ⟪e t, ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ) volume 0 T :=
      intervalIntegrable_inner_of_pc hT he_pc (isPiecewiseContinuousOn_primitive hT hgz)
    have hint3 : IntervalIntegrable (fun t ↦ ⟪∫ τ in t..T, e τ, h₂ t⟫_ℝ) volume 0 T :=
      intervalIntegrable_inner_of_pc hT (isPiecewiseContinuousOn_upperPrimitive hT he_pc) hgz
    have hlhs : (∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ) =
        (∫ t in (0 : ℝ)..T, ⟪e t, h₁ t⟫_ℝ) -
          ∫ t in (0 : ℝ)..T, ⟪e t, ∫ τ in (0 : ℝ)..t, h₂ τ⟫_ℝ := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [δe]
      rw [inner_sub_right]
    have hrhs : l2InnerProd T (gradPhi T x₀ x z) g =
        (∫ t in (0 : ℝ)..T, ⟪e t, h₁ t⟫_ℝ) -
          ∫ t in (0 : ℝ)..T, ⟪∫ τ in t..T, e τ, h₂ t⟫_ℝ := by
      rw [l2InnerProd_def, ← intervalIntegral.integral_sub hint1 hint3]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [e, h₁, h₂]
      rw [gradPhi_def]
      conv_lhs => rw [← pairStateDeriv_statePart_derivPart (g t), inner_pairStateDeriv]
      rw [inner_neg_left, ← sub_eq_add_neg]
    rw [hlhs, hrhs, integral_inner_primitive_eq_integral_inner_upperPrimitive hT he_pc hgz]
  rw [h_inner_eq, hasDirDerivRight_def]
  have h_quot : ∀ α : ℝ, α ≠ 0 →
      (phiPenalty T x₀ (fun t ↦ statePart ((ξ + α • g) t)) (fun t ↦ derivPart ((ξ + α • g) t)) -
        phiPenalty T x₀ (fun t ↦ statePart (ξ t)) (fun t ↦ derivPart (ξ t))) / α =
      (∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ) +
        (1 / 2 : ℝ) * α * ∫ t in (0 : ℝ)..T, ‖δe t‖ ^ 2 := by
    intro α hα
    have h_state_sum : (fun t ↦ statePart ((ξ + α • g) t)) = x + α • h₁ := by
      funext t
      have h1 := pairStateDeriv_add (statePart (ξ t)) (derivPart (ξ t))
        (α • statePart (g t)) (α • derivPart (g t))
      rw [pairStateDeriv_statePart_derivPart, pairStateDeriv_smul,
        pairStateDeriv_statePart_derivPart] at h1
      have h2 := congrArg statePart h1
      simpa [h₁, congrFun hξx t] using h2.symm
    have h_deriv_sum : (fun t ↦ derivPart ((ξ + α • g) t)) = z + α • h₂ := by
      funext t
      have h1 := pairStateDeriv_add (statePart (ξ t)) (derivPart (ξ t))
        (α • statePart (g t)) (α • derivPart (g t))
      rw [pairStateDeriv_statePart_derivPart, pairStateDeriv_smul,
        pairStateDeriv_statePart_derivPart] at h1
      have h2 := congrArg derivPart h1
      simpa [h₂, congrFun hξz t] using h2.symm
    rw [h_state_sum, h_deriv_sum, hξx, hξz]
    exact phiPenalty_quotient_eq hT x₀ (isPiecewiseContinuousOn_of_isPiecewiseC1On hx) hz
      (isPiecewiseContinuousOn_of_isPiecewiseC1On hgx) hgz hα
  have hev : (fun α : ℝ ↦
      (phiPenalty T x₀ (fun t ↦ statePart ((ξ + α • g) t)) (fun t ↦ derivPart ((ξ + α • g) t)) -
        phiPenalty T x₀ (fun t ↦ statePart (ξ t)) (fun t ↦ derivPart (ξ t))) / α) =ᶠ[𝓝[>] (0 : ℝ)]
      fun α : ℝ ↦ (∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ) +
        (1 / 2 : ℝ) * α * ∫ t in (0 : ℝ)..T, ‖δe t‖ ^ 2 :=
    eventuallyEq_nhdsWithin_of_eqOn fun α (hα : (0 : ℝ) < α) ↦ h_quot α hα.ne'
  rw [Filter.tendsto_congr' hev]
  have hlim : Tendsto
      (fun α : ℝ ↦ (∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ) +
        (1 / 2 : ℝ) * α * ∫ t in (0 : ℝ)..T, ‖δe t‖ ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ t in (0 : ℝ)..T, ⟪e t, δe t⟫_ℝ) +
        (1 / 2 : ℝ) * 0 * ∫ t in (0 : ℝ)..T, ‖δe t‖ ^ 2)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)).mono_left
      nhdsWithin_le_nhds
  simpa using hlim

/-- Functional subdifferentiability of $\xi \mapsto \varphi(x, z)$ on
$C_n[0, T] \times P_n[0, T]$ with singleton subdifferential $\{\nabla \varphi(x, z)\}$
(lines 294–297). -/
theorem isFuncSubdiffAt_phiPenalty {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : Eucl n)
    {x z : ℝ → Eucl n} (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z)
    {ξ : ℝ → StateDeriv n}
    (hξx : (fun t ↦ statePart (ξ t)) = x) (hξz : (fun t ↦ derivPart (ξ t)) = z) :
    IsFuncSubdiffAt T
      (fun η ↦ phiPenalty T x₀ (fun t ↦ statePart (η t)) (fun t ↦ derivPart (η t))) ξ
      {toLpProd (memLp_gradPhi hT x₀ hx hz)} := by
  have hgrad := memLp_gradPhi hT x₀ hx hz
  refine ⟨singleton_nonempty _, convex_singleton _,
    isCompact_singleton.image (toWeakSpaceCLM ℝ (L2Space n T)).continuous, fun g hgx hgz ↦ ?_⟩
  have hsup : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' ({toLpProd hgrad})) =
      l2InnerProd T (gradPhi T x₀ x z) g := by
    rw [Set.image_singleton, csSup_singleton, l2InnerProd_def, l2InnerProd_def]
    refine intervalIntegral.integral_congr_ae ?_
    have h_coe := (ae_restrict_iff' measurableSet_Icc).mp hgrad.coeFn_toLp
    filter_upwards [h_coe] with t ht ht_Ioc
    rw [Set.uIoc_of_le hT] at ht_Ioc
    rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]
  rw [hsup]
  exact hasDirDerivRight_phiPenalty hT x₀ hx hz hξx hξz hgx hgz

/-! ### Functional subdifferential calculus and `Theorem 3` -/

private lemma exists_isMaxOn_l2InnerProd {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {D : Set (L2Space n T)} (hne : D.Nonempty)
    (hcomp : IsCompact (toWeakSpace ℝ (L2Space n T) '' D))
    {g : ℝ → StateDeriv n}
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    ∃ v₀ ∈ D, IsMaxOn (fun v : L2Space n T ↦ l2InnerProd T v g) D v₀ := by
  have hg_pc : IsPiecewiseContinuousOn T g := isPiecewiseContinuousOn_of_parts hgx hgz
  have hg_lp : MemLp g 2 (intervalMeasure T) := hg_pc.memLp 2
  let f_g : StrongDual ℝ (L2Space n T) :=
    InnerProductSpace.toDual ℝ (L2Space n T) (toLpProd hg_lp)
  have h_eq : ∀ v : L2Space n T, l2InnerProd T v g = f_g ((toWeakSpace ℝ (L2Space n T)).symm
      (toWeakSpace ℝ (L2Space n T) v)) := by
    intro v
    rw [LinearEquiv.symm_apply_apply, ← rieszFunctional_toLpProd_eq hT v hg_lp,
      rieszFunctional_def, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hcont_w : Continuous (fun w : WeakSpace ℝ (L2Space n T) ↦
      f_g ((toWeakSpace ℝ (L2Space n T)).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (L2Space n T)).flip f_g
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    hcomp.exists_isMaxOn (hne.image (toWeakSpace ℝ (L2Space n T))) hcont_w.continuousOn
  obtain ⟨v₀, hv₀, rfl⟩ := hw₀_mem
  refine ⟨v₀, hv₀, fun v hv ↦ ?_⟩
  change l2InnerProd T v g ≤ l2InnerProd T v₀ g
  rw [h_eq v, h_eq v₀]
  exact hw₀_max ⟨v, hv, rfl⟩

private lemma sSup_image_l2InnerProd_eq_of_isMaxOn {n : ℕ} {T : ℝ}
    {D : Set (L2Space n T)} {g : ℝ → StateDeriv n} {v₀ : L2Space n T}
    (hv₀ : v₀ ∈ D) (hmax : IsMaxOn (fun v : L2Space n T ↦ l2InnerProd T v g) D v₀) :
    sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) = l2InnerProd T v₀ g := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨v₀, hv₀⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  · refine le_csSup ?_ ⟨v₀, hv₀, rfl⟩
    exact ⟨l2InnerProd T v₀ g, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

private lemma l2InnerProd_add_left {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (v₁ v₂ : L2Space n T) {g : ℝ → StateDeriv n}
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    l2InnerProd T (v₁ + v₂) g = l2InnerProd T v₁ g + l2InnerProd T v₂ g := by
  have hg_pc : IsPiecewiseContinuousOn T g := isPiecewiseContinuousOn_of_parts hgx hgz
  have hg_lp : MemLp g 2 (intervalMeasure T) := hg_pc.memLp 2
  rw [← rieszFunctional_toLpProd_eq hT (v₁ + v₂) hg_lp,
    ← rieszFunctional_toLpProd_eq hT v₁ hg_lp,
    ← rieszFunctional_toLpProd_eq hT v₂ hg_lp,
    rieszFunctional_def, rieszFunctional_def, rieszFunctional_def, map_add, add_apply]

private lemma l2InnerProd_smul_left {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (c : ℝ) (v : L2Space n T) {g : ℝ → StateDeriv n}
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    l2InnerProd T (c • v) g = c * l2InnerProd T v g := by
  have hg_pc : IsPiecewiseContinuousOn T g := isPiecewiseContinuousOn_of_parts hgx hgz
  have hg_lp : MemLp g 2 (intervalMeasure T) := hg_pc.memLp 2
  rw [← rieszFunctional_toLpProd_eq hT (c • v) hg_lp,
    ← rieszFunctional_toLpProd_eq hT v hg_lp,
    rieszFunctional_def, rieszFunctional_def, map_smul, smul_apply, smul_eq_mul]

/-- Nonnegative scalar multiplication rule for functional subdifferentiability on
$C_n[0, T] \times P_n[0, T]$ (line 397 & eq. `\label{16'}`). -/
theorem isFuncSubdiffAt_smul_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : (ℝ → StateDeriv n) → ℝ} {ξ : ℝ → StateDeriv n} {D : Set (L2Space n T)}
    (h : IsFuncSubdiffAt T I ξ D) {c : ℝ} (hc : 0 ≤ c) :
    IsFuncSubdiffAt T (fun η ↦ c * I η) ξ ((c • ·) '' D) := by
  refine ⟨h.1.image _, h.2.1.linear_image (LinearMap.lsmul ℝ (L2Space n T) c), ?_,
    fun g hgx hgz ↦ ?_⟩
  · have himg : toWeakSpace ℝ (L2Space n T) '' ((c • ·) '' D) =
        (fun w : WeakSpace ℝ (L2Space n T) ↦ c • w) '' (toWeakSpace ℝ (L2Space n T) '' D) := by
      ext w
      simp only [Set.mem_image, exists_exists_and_eq_and]
      rfl
    rw [himg]
    exact h.2.2.1.image (continuous_const_smul c)
  · obtain ⟨v₀, hv₀, hv₀max⟩ := exists_isMaxOn_l2InnerProd hT h.1 h.2.2.1 hgx hgz
    have hmax_c : IsMaxOn (fun v : L2Space n T ↦ l2InnerProd T v g) ((c • ·) '' D) (c • v₀) := by
      rintro _ ⟨v, hv, rfl⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [l2InnerProd_smul_left hT c v hgx hgz, l2InnerProd_smul_left hT c v₀ hgx hgz]
      exact mul_le_mul_of_nonneg_left (hv₀max hv) hc
    have hsup_eq : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' ((c • ·) '' D)) =
        c * sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) := by
      rw [sSup_image_l2InnerProd_eq_of_isMaxOn (Set.mem_image_of_mem (c • ·) hv₀) hmax_c,
        sSup_image_l2InnerProd_eq_of_isMaxOn hv₀ hv₀max, l2InnerProd_smul_left hT c v₀ hgx hgz]
    rw [hsup_eq]
    exact (h.2.2.2 g hgx hgz).const_mul c

/-- Finite sum rule for functional subdifferentiability on $C_n[0, T] \times P_n[0, T]$
(line 408 & eq. `\label{16'}`). -/
theorem isFuncSubdiffAt_add {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I₁ I₂ : (ℝ → StateDeriv n) → ℝ} {ξ : ℝ → StateDeriv n} {D₁ D₂ : Set (L2Space n T)}
    (h₁ : IsFuncSubdiffAt T I₁ ξ D₁) (h₂ : IsFuncSubdiffAt T I₂ ξ D₂) :
    IsFuncSubdiffAt T (fun η ↦ I₁ η + I₂ η) ξ (D₁ + D₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_, fun g hgx hgz ↦ ?_⟩
  · have himg : toWeakSpace ℝ (L2Space n T) '' (D₁ + D₂) =
        (toWeakSpace ℝ (L2Space n T) '' D₁) + (toWeakSpace ℝ (L2Space n T) '' D₂) := by
      ext w
      simp only [Set.mem_image, Set.mem_add]
      constructor
      · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
        exact ⟨toWeakSpace ℝ (L2Space n T) v₁, ⟨v₁, hv₁, rfl⟩,
          toWeakSpace ℝ (L2Space n T) v₂, ⟨v₂, hv₂, rfl⟩,
          map_add (toWeakSpace ℝ (L2Space n T)) v₁ v₂⟩
      · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
        exact ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩,
          map_add (toWeakSpace ℝ (L2Space n T)) v₁ v₂⟩
    rw [himg]
    exact h₁.2.2.1.add h₂.2.2.1
  · obtain ⟨v₁, hv₁, hv₁max⟩ := exists_isMaxOn_l2InnerProd hT h₁.1 h₁.2.2.1 hgx hgz
    obtain ⟨v₂, hv₂, hv₂max⟩ := exists_isMaxOn_l2InnerProd hT h₂.1 h₂.2.2.1 hgx hgz
    have hmax : IsMaxOn (fun v : L2Space n T ↦ l2InnerProd T v g) (D₁ + D₂) (v₁ + v₂) := by
      rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [l2InnerProd_add_left hT w₁ w₂ hgx hgz, l2InnerProd_add_left hT v₁ v₂ hgx hgz]
      exact add_le_add (hv₁max hw₁) (hv₂max hw₂)
    have hsup_eq : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' (D₁ + D₂)) =
        sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D₁) +
          sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D₂) := by
      rw [sSup_image_l2InnerProd_eq_of_isMaxOn (Set.add_mem_add hv₁ hv₂) hmax,
        sSup_image_l2InnerProd_eq_of_isMaxOn hv₁ hv₁max,
        sSup_image_l2InnerProd_eq_of_isMaxOn hv₂ hv₂max, l2InnerProd_add_left hT v₁ v₂ hgx hgz]
    rw [hsup_eq]
    exact (h₁.2.2.2 g hgx hgz).add (h₂.2.2.2 g hgx hgz)

/-- **Formula `\label{16'}` (lines 416–420)**: for $T > 0$, $\lambda \ge 0$, and $(x, z) \in
C_n[0, T] \times P_n[0, T]$ satisfying the hypotheses of `Theorem 2`, the decoupled penalty
functional $I(x, z) = J(x, z) + \lambda \psi(z) + \lambda \varphi(x, z)$ is subdifferentiable
on $C_n[0, T] \times P_n[0, T]$ with subdifferential
$$\underline{\partial} I(x, z) = \underline{\partial} J(x, z) + \{\lambda \nabla \psi(z)\} +
  \{\lambda \nabla \varphi(x, z)\}.$$ -/
theorem formula_sixteen_prime_subdiff_I {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    (x₀ xT : Eucl n) {lam : ℝ} (hlam : 0 ≤ lam) {x z : ℝ → Eucl n}
    (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sub : ∀ t ∈ Set.Icc 0 T,
      IsSubdiffAt (fun w ↦ f w t) (pairStateDeriv (x t) (z t))
        (subdiffF (pairStateDeriv (x t) (z t)) t))
    (hf_abs : IsAbsUniformlySubdiffAlong T f
      (fun t ↦ subdiffF (pairStateDeriv (x t) (z t)) t)
      (fun t ↦ pairStateDeriv (x t) (z t)))
    (hΓ_uhc : UpperHemicontinuous
      (fun t : Set.Icc 0 T ↦ subdiffF (pairStateDeriv (x t.1) (z t.1)) t.1)) :
    IsFuncSubdiffAt T
      (fun ξ ↦ decoupledPenaltyFunctional T f x₀ xT lam
        (fun t ↦ statePart (ξ t)) (fun t ↦ derivPart (ξ t)))
      (fun t ↦ pairStateDeriv (x t) (z t))
      (integralSubdiff T subdiffF (fun t ↦ pairStateDeriv (x t) (z t)) +
        {lam • toLpProd (memLp_gradPsi T x₀ xT z)} +
        {lam • toLpProd (memLp_gradPhi hT.le x₀ hx hz)}) := by
  let ξ : ℝ → StateDeriv n := fun t ↦ pairStateDeriv (x t) (z t)
  have hξx : (fun t ↦ statePart (ξ t)) = x := funext fun t ↦ statePart_pairStateDeriv (x t) (z t)
  have hξz : (fun t ↦ derivPart (ξ t)) = z := funext fun t ↦ derivPart_pairStateDeriv (x t) (z t)
  have hJ := theorem_two_integral_subdiff hT hx hz hf_cont hf_sub hf_abs hΓ_uhc
  have hJ_congr : IsFuncSubdiffAt T
      (fun η ↦ integralFunctional T f (fun t ↦ pairStateDeriv (statePart (η t)) (derivPart (η t))))
      ξ (integralSubdiff T subdiffF ξ) := by
    have heq : (fun η : ℝ → StateDeriv n ↦
        integralFunctional T f (fun t ↦ pairStateDeriv (statePart (η t)) (derivPart (η t)))) =
        integralFunctional T f := by
      funext η
      congr 1
      funext t
      exact pairStateDeriv_statePart_derivPart (η t)
    rwa [heq]
  have hPsi := isFuncSubdiffAt_smul_nonneg hT.le
    (isFuncSubdiffAt_psiPenalty hT.le x₀ xT hz hξz) hlam
  have hPhi := isFuncSubdiffAt_smul_nonneg hT.le
    (isFuncSubdiffAt_phiPenalty hT.le x₀ hx hz hξx hξz) hlam
  rw [Set.image_singleton] at hPsi hPhi
  have h12 := isFuncSubdiffAt_add hT.le hJ_congr hPsi
  have h123 := isFuncSubdiffAt_add hT.le h12 hPhi
  have h_obj : (fun η : ℝ → StateDeriv n ↦
      (integralFunctional T f (fun t ↦ pairStateDeriv (statePart (η t)) (derivPart (η t))) +
        lam * psiPenalty T x₀ xT (fun t ↦ derivPart (η t))) +
        lam * phiPenalty T x₀ (fun t ↦ statePart (η t)) (fun t ↦ derivPart (η t))) =
      fun η ↦ decoupledPenaltyFunctional T f x₀ xT lam
        (fun t ↦ statePart (η t)) (fun t ↦ derivPart (η t)) := by
    funext η
    rw [decoupledPenaltyFunctional_def]
  rwa [h_obj] at h123

/-- **Necessary minimum condition on $C_n[0, T] \times P_n[0, T]$ (line 425)**: if
$(\overline{x}, \overline{z}) \in C_n[0, T] \times P_n[0, T]$ minimizes a functional $I$ over
$C_n[0, T] \times P_n[0, T]$ and $\underline{\partial} I(\overline{x}, \overline{z}) = D$, then
$0 \in D$ in $L_2^{2n}[0, T]$. -/
theorem zero_mem_funcSubdiff_of_isMinOn {n : ℕ} {T : ℝ} (hT : 0 < T)
    {I : (ℝ → StateDeriv n) → ℝ} {x_bar z_bar : ℝ → Eucl n} {D : Set (L2Space n T)}
    (hx_bar : TauCeti.IsPiecewiseC1On x_bar 0 T) (hz_bar : IsPiecewiseContinuousOn T z_bar)
    (hmin : ∀ x z : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
      I (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) ≤ I (fun t ↦ pairStateDeriv (x t) (z t)))
    (hsub : IsFuncSubdiffAt T I (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) D) :
    (0 : L2Space n T) ∈ D := by
  by_contra h0
  have hD_closed : IsClosed D := by
    have hcl : closure (toWeakSpace ℝ (L2Space n T) '' D) =
        toWeakSpace ℝ (L2Space n T) '' D := hsub.2.2.1.isClosed.closure_eq
    have himg : (toWeakSpace ℝ (L2Space n T)) '' closure D =
        toWeakSpace ℝ (L2Space n T) '' D := by
      rw [hsub.2.1.toWeakSpace_closure (𝕜 := ℝ), hcl]
    rw [← closure_eq_iff_isClosed]
    exact Set.image_injective.mpr (toWeakSpace ℝ (L2Space n T)).injective himg
  obtain ⟨F, u, hF0, hFu⟩ := geometric_hahn_banach_point_closed hsub.2.1 hD_closed h0
  rw [map_zero] at hF0
  let V₀ : L2Space n T := -((InnerProductSpace.toDual ℝ (L2Space n T)).symm F)
  have hV₀_lt : ∀ v ∈ D, ⟪v, V₀⟫_ℝ < -u := by
    intro v hv
    have hfv : u < F v := hFu v hv
    have hinner : ⟪v, V₀⟫_ℝ = -F v := by
      simp only [V₀, inner_neg_right, neg_inj]
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    linarith
  have hD_bounded : Bornology.IsBounded D := by
    have hpre : (toWeakSpace ℝ (L2Space n T)) ⁻¹' (toWeakSpace ℝ (L2Space n T) '' D) = D :=
      Set.preimage_image_eq D (toWeakSpace ℝ (L2Space n T)).injective
    rw [← hpre]
    exact hsub.2.2.1.isBounded_toWeakSpace_preimage
  obtain ⟨R, hR_bound⟩ := isBounded_iff_forall_norm_le.mp hD_bounded
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let ε : ℝ := u / (2 * R₁)
  have hε_pos : 0 < ε := div_pos hF0 (by positivity)
  obtain ⟨G, hG_dist, gx, gz, hgx, hgz, rfl⟩ :=
    Metric.dense_iff.mp (dense_product_in_L2Space hT) V₀ ε hε_pos
  let hxz_g : MemLp (fun t ↦ pairStateDeriv (gx t) (gz t)) 2 (intervalMeasure T) :=
    ((isPiecewiseContinuousOn_of_isPiecewiseC1On hgx).pair hgz).memLp 2
  let g : ℝ → StateDeriv n := fun t ↦ pairStateDeriv (gx t) (gz t)
  have hg_state : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T := by
    have heq : (fun t ↦ statePart (g t)) = gx :=
      funext fun t ↦ statePart_pairStateDeriv (gx t) (gz t)
    rwa [heq]
  have hg_deriv : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t)) := by
    have heq : (fun t ↦ derivPart (g t)) = gz :=
      funext fun t ↦ derivPart_pairStateDeriv (gx t) (gz t)
    rwa [heq]
  have hsup_neg : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' D) ≤ -u / 2 := by
    refine csSup_le (hsub.1.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hinner_eq : l2InnerProd T v g = ⟪v, toLpProd hxz_g⟫_ℝ :=
      (rieszFunctional_toLpProd_eq hT.le v hxz_g).symm
    dsimp only
    rw [hinner_eq]
    have hsplit : ⟪v, toLpProd hxz_g⟫_ℝ = ⟪v, V₀⟫_ℝ + ⟪v, toLpProd hxz_g - V₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have herr : ⟪v, toLpProd hxz_g - V₀⟫_ℝ ≤ u / 2 := by
      calc
        ⟪v, toLpProd hxz_g - V₀⟫_ℝ ≤ |⟪v, toLpProd hxz_g - V₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖v‖ * ‖toLpProd hxz_g - V₀‖ := abs_real_inner_le_norm _ _
        _ ≤ R₁ * ε := by
          rw [Metric.mem_ball, dist_eq_norm] at hG_dist
          exact mul_le_mul ((hR_bound v hv).trans ((le_max_left R 0).trans (le_add_of_nonneg_right
            zero_le_one))) hG_dist.le (norm_nonneg _) hR₁_pos.le
        _ = u / 2 := by
          dsimp only [ε]
          field_simp [hR₁_pos.ne']
    linarith [hV₀_lt v hv]
  have hdir := hsub.2.2.2 g hg_state hg_deriv
  rw [hasDirDerivRight_def, Metric.tendsto_nhdsWithin_nhds] at hdir
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hdir (u / 4) (by linarith)
  let α : ℝ := δ / 2
  have hα_pos : 0 < α := half_pos hδ_pos
  have hα_dist : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact half_lt_self hδ_pos
  have hquot_lt : (I ((fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) + α • g) -
      I (fun t ↦ pairStateDeriv (x_bar t) (z_bar t))) / α < 0 := by
    have h1 := hδ_spec hα_pos hα_dist
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2, hsup_neg]
  have hI_lt : I ((fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) + α • g) <
      I (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) := by
    rw [div_lt_iff₀ hα_pos, zero_mul, sub_lt_zero] at hquot_lt
    exact hquot_lt
  have hpert_eq : (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) + α • g =
      fun t ↦ pairStateDeriv ((x_bar + α • gx) t) ((z_bar + α • gz) t) := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, g, pairStateDeriv_add, pairStateDeriv_smul]
  rw [hpert_eq] at hI_lt
  exact not_lt_of_ge (hmin (x_bar + α • gx) (z_bar + α • gz)
    ((hx_bar.add (hgx.const_smul α)).congr fun _ _ ↦ rfl) (hz_bar.add (hgz.smul α))) hI_lt

/-- **`Theorem 3` (`\label{17}`, lines 430–436)**: for $T > 0$ and $\lambda \ge 0$, if
$(\overline{x}, \overline{z}) \in C_n[0, T] \times P_n[0, T]$ minimizes the decoupled penalty
functional $I(x, z)$ over $C_n[0, T] \times P_n[0, T]$ and $f$ satisfies the hypotheses of
`Theorem 2` along $(\overline{x}, \overline{z})$, then for almost every $t \in [0, T]$,
$$\mathbf{0}_{2n} \in \underline{\partial} f(\overline{x}(t), \overline{z}(t), t) +
  \{\lambda \nabla \psi(\overline{z})(t) +
    \lambda \nabla \varphi(\overline{x}, \overline{z})(t)\}.$$ -/
theorem theorem_three_necessary_optimality {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    (x₀ xT : Eucl n) {lam : ℝ} (hlam : 0 ≤ lam) {x_bar z_bar : ℝ → Eucl n}
    (hx_bar : TauCeti.IsPiecewiseC1On x_bar 0 T) (hz_bar : IsPiecewiseContinuousOn T z_bar)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sub : ∀ t ∈ Set.Icc 0 T,
      IsSubdiffAt (fun w ↦ f w t) (pairStateDeriv (x_bar t) (z_bar t))
        (subdiffF (pairStateDeriv (x_bar t) (z_bar t)) t))
    (hf_abs : IsAbsUniformlySubdiffAlong T f
      (fun t ↦ subdiffF (pairStateDeriv (x_bar t) (z_bar t)) t)
      (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)))
    (hΓ_uhc : UpperHemicontinuous
      (fun t : Set.Icc 0 T ↦ subdiffF (pairStateDeriv (x_bar t.1) (z_bar t.1)) t.1))
    (hmin : ∀ x z : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
      decoupledPenaltyFunctional T f x₀ xT lam x_bar z_bar ≤
        decoupledPenaltyFunctional T f x₀ xT lam x z) :
    ∀ᵐ t ∂(intervalMeasure T),
      (0 : StateDeriv n) ∈ subdiffF (pairStateDeriv (x_bar t) (z_bar t)) t +
        {lam • gradPsi T x₀ xT z_bar t + lam • gradPhi T x₀ x_bar z_bar t} := by
  have hgradPsi : MemLp (gradPsi T x₀ xT z_bar) 2 (intervalMeasure T) :=
    memLp_gradPsi T x₀ xT z_bar
  have hgradPhi : MemLp (gradPhi T x₀ x_bar z_bar) 2 (intervalMeasure T) :=
    memLp_gradPhi hT.le x₀ hx_bar hz_bar
  have hsub_I := formula_sixteen_prime_subdiff_I hT x₀ xT hlam hx_bar hz_bar
    hf_cont hf_sub hf_abs hΓ_uhc
  have hmin' : ∀ x z : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
      decoupledPenaltyFunctional T f x₀ xT lam
        (fun t ↦ statePart (pairStateDeriv (x_bar t) (z_bar t)))
        (fun t ↦ derivPart (pairStateDeriv (x_bar t) (z_bar t))) ≤
      decoupledPenaltyFunctional T f x₀ xT lam
        (fun t ↦ statePart (pairStateDeriv (x t) (z t)))
        (fun t ↦ derivPart (pairStateDeriv (x t) (z t))) := by
    intro x z hx hz
    have h1 : (fun t ↦ statePart (pairStateDeriv (x_bar t) (z_bar t))) = x_bar :=
      funext fun t ↦ statePart_pairStateDeriv (x_bar t) (z_bar t)
    have h2 : (fun t ↦ derivPart (pairStateDeriv (x_bar t) (z_bar t))) = z_bar :=
      funext fun t ↦ derivPart_pairStateDeriv (x_bar t) (z_bar t)
    have h3 : (fun t ↦ statePart (pairStateDeriv (x t) (z t))) = x :=
      funext fun t ↦ statePart_pairStateDeriv (x t) (z t)
    have h4 : (fun t ↦ derivPart (pairStateDeriv (x t) (z t))) = z :=
      funext fun t ↦ derivPart_pairStateDeriv (x t) (z t)
    rw [h1, h2, h3, h4]
    exact hmin x z hx hz
  have h0_mem := zero_mem_funcSubdiff_of_isMinOn hT hx_bar hz_bar hmin' hsub_I
  rw [Set.mem_add] at h0_mem
  obtain ⟨W₁₂, hW₁₂, W₃, hW₃, hsum0⟩ := h0_mem
  rw [Set.mem_singleton_iff] at hW₃
  rw [Set.mem_add] at hW₁₂
  obtain ⟨W₁, hW₁, W₂, hW₂, rfl⟩ := hW₁₂
  rw [Set.mem_singleton_iff] at hW₂
  rw [integralSubdiff_def] at hW₁
  obtain ⟨v, hv, rfl⟩ := hW₁
  have h_zero_lp : (0 : L2Space n T) =
      toLpProd (memLp_of_integralSubdiffFuncs hv) +
        lam • toLpProd hgradPsi + lam • toLpProd hgradPhi := by
    rw [← hW₂, ← hW₃]
    exact hsum0.symm
  have h_Icc_ae : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Icc 0 T := by
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ ht ↦ ht
  have h_coe_zero := Lp.coeFn_zero (StateDeriv n) 2 (intervalMeasure T)
  have h_coe_add1 := Lp.coeFn_add
    (toLpProd (memLp_of_integralSubdiffFuncs hv) + lam • toLpProd hgradPsi)
    (lam • toLpProd hgradPhi)
  have h_coe_add2 := Lp.coeFn_add
    (toLpProd (memLp_of_integralSubdiffFuncs hv))
    (lam • toLpProd hgradPsi)
  have h_coe_v := (memLp_of_integralSubdiffFuncs hv).coeFn_toLp
  have h_coe_smul1 := Lp.coeFn_smul lam (toLpProd hgradPsi)
  have h_coe_smul2 := Lp.coeFn_smul lam (toLpProd hgradPhi)
  have h_coe_psi := hgradPsi.coeFn_toLp
  have h_coe_phi := hgradPhi.coeFn_toLp
  filter_upwards [h_Icc_ae, h_coe_zero, h_coe_add1, h_coe_add2, h_coe_v,
    h_coe_smul1, h_coe_smul2, h_coe_psi, h_coe_phi]
    with t ht hcz hca1 hca2 hcv hcs1 hcs2 hcpsi hcphi
  have hpt : (0 : StateDeriv n) =
      v t + (lam • gradPsi T x₀ xT z_bar t + lam • gradPhi T x₀ x_bar z_bar t) := by
    have h0t := congrArg (fun f : L2Space n T ↦ f t) h_zero_lp
    rw [hcz, Pi.zero_apply, hca1, Pi.add_apply, hca2, Pi.add_apply,
      toLpProd_def, hcv, hcs1, Pi.smul_apply, toLpProd_def, hcpsi,
      hcs2, Pi.smul_apply, toLpProd_def, hcphi, add_assoc] at h0t
    exact h0t
  rw [hpt]
  exact Set.add_mem_add (hv.2.2 t ht) (Set.mem_singleton _)

end Papers.arxiv_2205_01093
