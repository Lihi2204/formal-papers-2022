module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import Papers.arxiv_2203_13142.MorseCoord

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Appendix A: Steepest-Descent Saddle-Point Asymptotics

This module formalizes Perron's steepest-descent saddle-point method to all asymptotic orders along
a `C¹` contour through a simple critical point, together with its real-scale specialization and
square-root branch elimination, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_13142.saddlepoint_steepestDescent`,
  `Papers.arxiv_2203_13142.saddlepoint_steepestDescent_realScale`,
  `Papers.arxiv_2203_13142.saddlepoint_steepestDescent_exists_sqrt`: all-orders steepest-descent
  asymptotic expansion along a `C¹` contour through a simple critical point.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), Appendix A, Lemma A.1 (`lem:saddlepoint`,
  lines 1762–1834) and Remark A.2 (lines 1832–1834).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### Steepest-descent saddle-point theorem -/

private lemma hasAllOrders_zero_of_exp_decay {F : ℝ → ℂ} {C η : ℝ} (hη : 0 < η)
    (hbound : ∀ᶠ r in atTop, ‖F r‖ ≤ C * Real.exp (-η * r)) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop (fun n (r : ℝ) ↦ (r ^ n)⁻¹) F (fun _ ↦ 0) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  simp only [smul_zero, Finset.sum_const_zero, sub_zero]
  have h1 : F =O[atTop] (fun r : ℝ ↦ Real.exp (-η * r)) := by
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [hbound] with r hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have h2 : (fun r : ℝ ↦ Real.exp (-η * r)) =O[atTop] (fun r : ℝ ↦ (r ^ N)⁻¹) := by
    have htend : Tendsto (fun r : ℝ ↦ (η * r) ^ N * Real.exp (-(η * r))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
        (Tendsto.const_mul_atTop hη tendsto_id)
    have htend' : Tendsto (fun r : ℝ ↦ r ^ N * Real.exp (-η * r)) atTop (𝓝 0) := by
      have hdiv := htend.const_mul (η ^ N)⁻¹
      rw [mul_zero] at hdiv
      refine hdiv.congr fun r ↦ ?_
      have hη_ne : η ^ N ≠ 0 := pow_ne_zero N hη.ne'
      rw [mul_pow, neg_mul]
      field_simp [hη_ne]
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [htend'.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      eventually_gt_atTop (0 : ℝ)] with r hr hr_pos
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le N)), one_mul]
    rw [dist_zero_right, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hr_pos.le N) (Real.exp_pos _).le)] at hr
    rw [← one_div, le_div_iff₀ (pow_pos hr_pos N), mul_comm]
    exact hr.le
  exact h1.trans h2

private lemma exp_decay_of_intervalIntegral {α β η : ℝ} (hαβ : α ≤ β) (_hη : 0 < η)
    {ϕ ψ₀ : ℝ → ℂ} (_hϕ : ContinuousOn ϕ (Icc α β)) (hψ₀ : ContinuousOn ψ₀ (Icc α β))
    (hre : ∀ t ∈ Icc α β, (ϕ t).re ≤ -η) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      ‖∫ t in α..β, cexp ((r : ℂ) * ϕ t) * ψ₀ t‖ ≤ C * Real.exp (-η * r) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ₀
  refine ⟨max M 0 * (β - α), fun r hr ↦ ?_⟩
  have hle : ‖∫ t in α..β, cexp ((r : ℂ) * ϕ t) * ψ₀ t‖ ≤
      (max M 0 * Real.exp (-η * r)) * |β - α| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hαβ] at ht
    have ht_icc : t ∈ Icc α β := Ioc_subset_Icc_self ht
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    have hexp : Real.exp (r * (ϕ t).re) ≤ Real.exp (-η * r) :=
      Real.exp_le_exp.mpr (by nlinarith [hre t ht_icc])
    have hψ_le : ‖ψ₀ t‖ ≤ max M 0 := (hM t ht_icc).trans (le_max_left M 0)
    calc Real.exp (r * (ϕ t).re) * ‖ψ₀ t‖
        ≤ Real.exp (-η * r) * max M 0 :=
          mul_le_mul hexp hψ_le (norm_nonneg _) (Real.exp_pos _).le
      _ = max M 0 * Real.exp (-η * r) := mul_comm _ _
  rw [abs_of_nonneg (sub_nonneg.mpr hαβ)] at hle
  calc ‖∫ t in α..β, cexp ((r : ℂ) * ϕ t) * ψ₀ t‖
      ≤ max M 0 * Real.exp (-η * r) * (β - α) := hle
    _ = max M 0 * (β - α) * Real.exp (-η * r) := by ring

private lemma intervalIntegral_comp_sq_complex {T : ℝ} (hT : 0 < T) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Icc 0 (T ^ 2))) :
    (∫ t in (0 : ℝ)..T, F (t ^ 2)) =
      ∫ η in (0 : ℝ)..(T ^ 2), ((2 * Real.sqrt η)⁻¹ : ℝ) • F η := by
  have hint_rhs : IntegrableOn (fun η : ℝ ↦ ((2 * Real.sqrt η)⁻¹ : ℝ) • F η)
      (Ioc 0 (T ^ 2)) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    have hrpow : IntegrableOn (fun η : ℝ ↦ (max M 0 / 2) * η ^ (-(1 / 2 : ℝ)))
        (Ioc 0 (T ^ 2)) volume := by
      have hi : IntervalIntegrable (fun η : ℝ ↦ η ^ (-(1 / 2 : ℝ))) volume 0 (T ^ 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact hi.1.const_mul _
    refine hrpow.mono' ?_ ?_
    · have hmeas_F : AEStronglyMeasurable F (volume.restrict (Ioc 0 (T ^ 2))) :=
        (hF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hmeas_s : AEStronglyMeasurable (fun η : ℝ ↦ (2 * Real.sqrt η)⁻¹)
          (volume.restrict (Ioc 0 (T ^ 2))) :=
        (ContinuousOn.inv₀ (s := Ioc 0 (T ^ 2))
          (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
          fun _ h ↦ ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr h.1))).aestronglyMeasurable
          measurableSet_Ioc
      exact hmeas_s.smul hmeas_F
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have hη_pos : 0 < η := hη.1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have hsq : Real.sqrt η = η ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow η
      rw [hsq, mul_inv, ← Real.rpow_neg hη_pos.le]
      have hF_le : ‖F η‖ ≤ max M 0 := (hM η (Ioc_subset_Icc_self hη)).trans (le_max_left M 0)
      calc (2⁻¹ * η ^ (-(1 / 2 : ℝ))) * ‖F η‖
          ≤ (2⁻¹ * η ^ (-(1 / 2 : ℝ))) * max M 0 :=
            mul_le_mul_of_nonneg_left hF_le (mul_nonneg (by positivity)
              (Real.rpow_nonneg hη_pos.le _))
        _ = (max M 0 / 2) * η ^ (-(1 / 2 : ℝ)) := by ring
  have hsub : ∀ ε ∈ Ioo (0 : ℝ) T,
      (∫ t in ε..T, F (t ^ 2)) =
        ∫ η in (ε ^ 2)..(T ^ 2), ((2 * Real.sqrt η)⁻¹ : ℝ) • F η := by
    intro ε hε
    have hεT : ε ≤ T := hε.2.le
    have hre_im : ∀ (L : ℂ →L[ℝ] ℝ),
        (∫ t in ε..T, L (F (t ^ 2))) =
          ∫ η in (ε ^ 2)..(T ^ 2), L (((2 * Real.sqrt η)⁻¹ : ℝ) • F η) := by
      intro L
      have hderiv : ∀ t ∈ uIcc ε T, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
        fun t _ ↦ by simpa using (hasDerivAt_id t).fun_pow 2
      have hcont_g : ContinuousOn (fun η : ℝ ↦ L (((2 * Real.sqrt η)⁻¹ : ℝ) • F η))
          ((fun x : ℝ ↦ x ^ 2) '' uIcc ε T) := by
        have himg : (fun x : ℝ ↦ x ^ 2) '' uIcc ε T ⊆ Icc (ε ^ 2) (T ^ 2) := by
          rintro _ ⟨t, ht, rfl⟩
          rw [uIcc_of_le hεT] at ht
          dsimp only
          exact ⟨pow_le_pow_left₀ hε.1.le ht.1 2,
            pow_le_pow_left₀ (le_trans hε.1.le ht.1) ht.2 2⟩
        refine ContinuousOn.mono ?_ himg
        refine L.continuous.comp_continuousOn ?_
        refine ContinuousOn.fun_smul ?_ (hF.mono (Icc_subset_Icc (sq_nonneg ε) le_rfl))
        refine ContinuousOn.inv₀ (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
        intro η hη
        have : 0 < η := lt_of_lt_of_le (sq_pos_of_pos hε.1) hη.1
        positivity
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv
        (by fun_prop) hcont_g
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hεT] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      simp only [Function.comp_def, map_smul, smul_eq_mul, Real.sqrt_sq ht_pos.le]
      field_simp [ht_pos.ne']
    have hintL : IntervalIntegrable (fun t : ℝ ↦ F (t ^ 2)) volume ε T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hεT]
      refine hF.comp (continuous_pow 2).continuousOn fun t ht ↦ ?_
      exact ⟨sq_nonneg t, pow_le_pow_left₀ (le_trans hε.1.le ht.1) ht.2 2⟩
    have hintR : IntervalIntegrable
        (fun η : ℝ ↦ ((2 * Real.sqrt η)⁻¹ : ℝ) • F η) volume (ε ^ 2) (T ^ 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
        (pow_le_pow_left₀ hε.1.le hεT 2)]
      exact hint_rhs.mono_set (Ioc_subset_Ioc_left (sq_nonneg ε))
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hintL,
        ← Complex.reCLM.intervalIntegral_comp_comm hintR]
      exact hre_im Complex.reCLM
    · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm hintL,
        ← Complex.imCLM.intervalIntegral_comp_comm hintR]
      exact hre_im Complex.imCLM
  have htendL : Tendsto (fun ε : ℝ ↦ ∫ t in ε..T, F (t ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..T, F (t ^ 2))) := by
    have hint0 : IntegrableOn (fun t : ℝ ↦ F (t ^ 2)) (uIcc 0 T) volume := by
      rw [uIcc_of_le hT.le]
      exact (hF.comp (continuous_pow 2).continuousOn fun (t : ℝ) (ht : t ∈ Icc 0 T) ↦
        ⟨sq_nonneg t, pow_le_pow_left₀ ht.1 ht.2 2⟩).integrableOn_Icc
    have hc := (intervalIntegral.continuousOn_primitive_interval_left hint0) 0
      (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    refine hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [Ioo_mem_nhdsGT hT] with x hx
    rw [uIcc_of_le hT.le]; exact ⟨hx.1.le, hx.2.le⟩
  have htendR : Tendsto (fun ε : ℝ ↦ ∫ η in (ε ^ 2)..(T ^ 2), ((2 * Real.sqrt η)⁻¹ : ℝ) • F η)
      (𝓝[>] 0) (𝓝 (∫ η in (0 : ℝ)..(T ^ 2), ((2 * Real.sqrt η)⁻¹ : ℝ) • F η)) := by
    have hint0 : IntegrableOn (fun η : ℝ ↦ ((2 * Real.sqrt η)⁻¹ : ℝ) • F η)
        (uIcc 0 (T ^ 2)) volume := by
      rw [uIcc_of_le (sq_nonneg T), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint_rhs
    have hc := (intervalIntegral.continuousOn_primitive_interval_left hint0) (0 : ℝ)
      (by rw [uIcc_of_le (sq_nonneg T)]; exact ⟨le_rfl, sq_nonneg T⟩)
    have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[uIcc 0 (T ^ 2)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
        rw [uIcc_of_le (sq_nonneg T)]
        exact ⟨sq_nonneg ε, pow_le_pow_left₀ hε.1.le hε.2.le 2⟩
    exact hc.tendsto.comp hsq_tend
  exact tendsto_nhds_unique htendL
    (htendR.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT) fun ε hε ↦ (hsub ε hε).symm))

private lemma hasAllOrders_even_sqrt_mul {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) (s₀ : ℂ) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun n (η : ℝ) ↦ η ^ (1 / 2 + 1 * (n : ℝ) - 1))
      (fun η : ℝ ↦ ((2 * Real.sqrt η)⁻¹ : ℝ) •
        ((s ((Real.sqrt η : ℂ) * s₀) + s (-((Real.sqrt η : ℂ) * s₀))) * s₀))
      (fun n ↦ (iteratedDeriv (2 * n) s 0 / ((2 * n).factorial : ℂ)) * s₀ ^ (2 * n + 1)) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  obtain ⟨h, hh_an, hdecomp⟩ := analyticAt_taylor_rem hs (2 * N)
  have hsum_even : ∀ t : ℝ,
      (∑ k ∈ Finset.range (2 * N),
        iteratedDeriv k s 0 / (k.factorial : ℂ) * ((t : ℂ) * s₀) ^ k) +
      (∑ k ∈ Finset.range (2 * N),
        iteratedDeriv k s 0 / (k.factorial : ℂ) * (-((t : ℂ) * s₀)) ^ k) =
      2 * ∑ j ∈ Finset.range N,
        (iteratedDeriv (2 * j) s 0 / ((2 * j).factorial : ℂ)) *
          ((t ^ 2 : ℝ) : ℂ) ^ j * s₀ ^ (2 * j) := by
    intro t
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit : ∀ k : ℕ,
        iteratedDeriv k s 0 / (k.factorial : ℂ) * ((t : ℂ) * s₀) ^ k +
        iteratedDeriv k s 0 / (k.factorial : ℂ) * (-((t : ℂ) * s₀)) ^ k =
        if Even k then
          2 * (iteratedDeriv k s 0 / (k.factorial : ℂ)) * ((t : ℂ) * s₀) ^ k
        else 0 := fun k ↦ by
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte, hk.neg_pow]; ring
      · simp only [hk, ↓reduceIte, (Nat.not_even_iff_odd.mp hk).neg_pow]; ring
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      obtain ⟨j₁, rfl⟩ := hk₁.2
      obtain ⟨j₂, rfl⟩ := hk₂.2
      omega
    · intro j hj
      refine ⟨2 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, ⟨j, by ring⟩⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨j, rfl⟩ := hk.2
      have hk2 : (j + j) / 2 = j := by omega
      have h2j : j + j = 2 * j := by ring
      rw [hk2, h2j, mul_pow, pow_mul]
      push_cast; ring
  have hcont_h : ContinuousAt h 0 := hh_an.continuousAt
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.continuousAt_iff.mp hcont_h 1 zero_lt_one
  refine Asymptotics.IsBigO.of_bound ((‖h 0‖ + 1) * ‖s₀‖ ^ (2 * N + 1)) ?_
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, Real.sqrt η * ‖s₀‖ < δ := by
    have ht : Tendsto (fun η : ℝ ↦ Real.sqrt η * ‖s₀‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const ‖s₀‖
    exact ht.eventually (gt_mem_nhds hδ_pos)
  filter_upwards [self_mem_nhdsWithin, hsmall] with η hη_pos hη_sm
  have hη : (0 : ℝ) < η := hη_pos
  set t : ℝ := Real.sqrt η
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hη
  have ht_sq : t ^ 2 = η := Real.sq_sqrt hη.le
  have hdiff : ((2 * t)⁻¹ : ℝ) • ((s ((t : ℂ) * s₀) + s (-((t : ℂ) * s₀))) * s₀) -
      ∑ j ∈ Finset.range N, (η ^ (1 / 2 + 1 * (j : ℝ) - 1)) •
        ((iteratedDeriv (2 * j) s 0 / ((2 * j).factorial : ℂ)) * s₀ ^ (2 * j + 1)) =
      ((2 * t)⁻¹ : ℝ) •
        ((((t : ℂ) * s₀) ^ (2 * N) * h ((t : ℂ) * s₀) +
          (-((t : ℂ) * s₀)) ^ (2 * N) * h (-((t : ℂ) * s₀))) * s₀) := by
    have hsum_eq : ∑ j ∈ Finset.range N, (η ^ (1 / 2 + 1 * (j : ℝ) - 1)) •
        ((iteratedDeriv (2 * j) s 0 / ((2 * j).factorial : ℂ)) * s₀ ^ (2 * j + 1)) =
        ((2 * t)⁻¹ : ℝ) •
          ((2 * ∑ j ∈ Finset.range N,
            (iteratedDeriv (2 * j) s 0 / ((2 * j).factorial : ℂ)) *
              ((t ^ 2 : ℝ) : ℂ) ^ j * s₀ ^ (2 * j)) * s₀) := by
      rw [Complex.real_smul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.real_smul, ht_sq]
      have hrpow : η ^ (1 / 2 + 1 * (j : ℝ) - 1) = t⁻¹ * η ^ j := by
        have h1 : (1 / 2 : ℝ) + 1 * (j : ℝ) - 1 = -(1 / 2 : ℝ) + (j : ℝ) := by ring
        rw [h1, Real.rpow_add hη, Real.rpow_neg hη.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      rw [hrpow]
      push_cast
      rw [pow_succ]
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      field_simp [ht_ne]
    rw [hsum_eq, ← smul_sub, ← sub_mul, ← hsum_even t, hdecomp ((t : ℂ) * s₀),
      hdecomp (-((t : ℂ) * s₀))]
    congr 2; ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hu_le : ‖h ((t : ℂ) * s₀)‖ ≤ ‖h 0‖ + 1 := by
    have hd : dist ((t : ℂ) * s₀) 0 < δ := by
      simpa [dist_zero_right, Complex.norm_real, abs_of_pos ht_pos] using hη_sm
    have := hδ_bound hd
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le (h ((t : ℂ) * s₀)) (h 0)]
  have hnu_le : ‖h (-((t : ℂ) * s₀))‖ ≤ ‖h 0‖ + 1 := by
    have hd : dist (-((t : ℂ) * s₀)) 0 < δ := by
      simpa [dist_zero_right, Complex.norm_real, abs_of_pos ht_pos] using hη_sm
    have := hδ_bound hd
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le (h (-((t : ℂ) * s₀))) (h 0)]
  have hpow_n : ‖((t : ℂ) * s₀) ^ (2 * N)‖ = η ^ N * ‖s₀‖ ^ (2 * N) := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow,
      pow_mul, ht_sq]
  have hinner : ‖(((t : ℂ) * s₀) ^ (2 * N) * h ((t : ℂ) * s₀) +
      (-((t : ℂ) * s₀)) ^ (2 * N) * h (-((t : ℂ) * s₀))) * s₀‖ ≤
      2 * (η ^ N * ‖s₀‖ ^ (2 * N) * (‖h 0‖ + 1)) * ‖s₀‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖((t : ℂ) * s₀) ^ (2 * N) * h ((t : ℂ) * s₀) +
            (-((t : ℂ) * s₀)) ^ (2 * N) * h (-((t : ℂ) * s₀))‖
        ≤ ‖((t : ℂ) * s₀) ^ (2 * N) * h ((t : ℂ) * s₀)‖ +
          ‖(-((t : ℂ) * s₀)) ^ (2 * N) * h (-((t : ℂ) * s₀))‖ := norm_add_le _ _
      _ = ‖((t : ℂ) * s₀) ^ (2 * N)‖ * ‖h ((t : ℂ) * s₀)‖ +
          ‖((t : ℂ) * s₀) ^ (2 * N)‖ * ‖h (-((t : ℂ) * s₀))‖ := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
      _ ≤ (η ^ N * ‖s₀‖ ^ (2 * N)) * (‖h 0‖ + 1) +
          (η ^ N * ‖s₀‖ ^ (2 * N)) * (‖h 0‖ + 1) := by
            rw [hpow_n]
            exact add_le_add (mul_le_mul_of_nonneg_left hu_le (by positivity))
              (mul_le_mul_of_nonneg_left hnu_le (by positivity))
      _ = 2 * (η ^ N * ‖s₀‖ ^ (2 * N) * (‖h 0‖ + 1)) := by ring
  have hrhs_norm : ‖η ^ (1 / 2 + 1 * (N : ℝ) - 1)‖ = t⁻¹ * η ^ N := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hη.le _)]
    have h1 : (1 / 2 : ℝ) + 1 * (N : ℝ) - 1 = -(1 / 2 : ℝ) + (N : ℝ) := by ring
    rw [h1, Real.rpow_add hη, Real.rpow_neg hη.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hrhs_norm]
  calc (2 * t)⁻¹ * ‖(((t : ℂ) * s₀) ^ (2 * N) * h ((t : ℂ) * s₀) +
        (-((t : ℂ) * s₀)) ^ (2 * N) * h (-((t : ℂ) * s₀))) * s₀‖
      ≤ (2 * t)⁻¹ * (2 * (η ^ N * ‖s₀‖ ^ (2 * N) * (‖h 0‖ + 1)) * ‖s₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (‖h 0‖ + 1) * ‖s₀‖ ^ (2 * N + 1) * (t⁻¹ * η ^ N) := by
        rw [pow_succ]; field_simp [ht_pos.ne']

/-- **Appendix A, Lemma A.1 (`lem:saddlepoint`)**: Perron's steepest-descent asymptotic expansion
to all orders along a `C¹` contour `γ : [a, b] → U` passing through a simple critical point `z'`
where `Re(e^{iψ} f(γ t))` attains its unique strict maximum on `[a, b]` with nondegenerate descent
crossing `Re(e^{iψ} f''(z') γ'(t₀)^2) < 0`. -/
theorem saddlepoint_steepestDescent {f g : ℂ → ℂ} {U : Set ℂ} {z' s_c : ℂ} {γ : ℝ → ℂ}
    {a t₀ b ψ : ℝ} (hU : IsOpen U) (hz' : z' ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2)
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hγ_diff : ContDiffOn ℝ 1 γ (Icc a b)) (hγ_mem : γ '' Icc a b ⊆ U)
    (hγ_t₀ : γ t₀ = z') (_hγ'_ne : deriv γ t₀ ≠ 0)
    (hmax : ∀ t ∈ Icc a b, t ≠ t₀ →
      (cexp (I * ψ) * f (γ t)).re < (cexp (I * ψ) * f z').re)
    (hdesc : (cexp (I * ψ) * deriv (deriv f) z' * deriv γ t₀ ^ 2).re < 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹)
        (fun r ↦ (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
          cexp (-((r : ℂ) * cexp (I * ψ)) * f z') *
          ∫ t in a..b, cexp (((r : ℂ) * cexp (I * ψ)) * f (γ t)) * g (γ t) * deriv γ t)
        (fun n ↦ saddleCoeff f g z' s_c n) := by
  set c : ℂ := deriv (deriv f) z' / 2
  have hc_ne : c ≠ 0 := div_ne_zero hf2 (by norm_num)
  have hs_c_ne : s_c ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs_c; exact hc_ne hs_c.symm
  -- Step 1: Choose `s₀` with `s₀^2 = -e^{-iψ} c⁻¹` and `Re(γ'(t₀)/s₀) > 0`.
  set s₁ : ℂ := Complex.I * cexp (-(I * ψ) / 2) * s_c⁻¹
  have hs₁_sq : s₁ ^ 2 = -cexp (-(I * ψ)) * c⁻¹ := by
    simp only [s₁, mul_pow, Complex.I_sq, inv_pow, hs_c]
    rw [← Complex.exp_nat_mul]
    have : (2 : ℕ) * (-(I * (ψ : ℂ)) / 2) = -(I * (ψ : ℂ)) := by push_cast; ring
    rw [this]; ring
  have hs₁_ne : s₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) (inv_ne_zero hs_c_ne)
  have hcone_s₁ : 0 < ((deriv γ t₀ / s₁) ^ 2).re := by
    have hsq : (deriv γ t₀ / s₁) ^ 2 = -(cexp (I * ψ) * c * deriv γ t₀ ^ 2) := by
      rw [div_pow, hs₁_sq, div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← Complex.exp_neg]
      simp only [neg_neg]
      ring
    rw [hsq, Complex.neg_re]
    have h2c : deriv (deriv f) z' = 2 * c := by dsimp only [c]; ring
    rw [h2c] at hdesc
    have : (cexp (I * ψ) * (2 * c) * deriv γ t₀ ^ 2).re =
        2 * (cexp (I * ψ) * c * deriv γ t₀ ^ 2).re := by
      have heq : cexp (I * ψ) * (2 * c) * deriv γ t₀ ^ 2 =
          (2 : ℝ) * (cexp (I * ψ) * c * deriv γ t₀ ^ 2) := by push_cast; ring
      rw [heq, Complex.re_ofReal_mul]
    linarith
  have hre_ne : (deriv γ t₀ / s₁).re ≠ 0 := by
    intro h0
    have : ((deriv γ t₀ / s₁) ^ 2).re = (deriv γ t₀ / s₁).re ^ 2 - (deriv γ t₀ / s₁).im ^ 2 := by
      simp [sq]
    rw [h0] at this; nlinarith
  set ε : ℂ := if 0 < (deriv γ t₀ / s₁).re then 1 else -1
  have hε_sign : ε = 1 ∨ ε = -1 := by
    by_cases h : 0 < (deriv γ t₀ / s₁).re <;> simp [ε, h]
  have hε_sq : ε ^ 2 = 1 := by rcases hε_sign with h | h <;> simp [h]
  set s₀ : ℂ := ε * s₁
  have hs₀_sq : s₀ ^ 2 = -cexp (-(I * ψ)) * c⁻¹ := by
    simp only [s₀, mul_pow, hε_sq, one_mul, hs₁_sq]
  have hs₀_ne : s₀ ≠ 0 := by
    rcases hε_sign with h | h <;> simp [s₀, h, hs₁_ne]
  have hcexp_c_s₀ : cexp (I * ψ) * c * s₀ ^ 2 = -1 := by
    rw [hs₀_sq]
    have hexp : cexp (I * ψ) * cexp (-(I * ψ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc cexp (I * ψ) * c * (-cexp (-(I * ψ)) * c⁻¹)
        = -(cexp (I * ψ) * cexp (-(I * ψ))) * (c * c⁻¹) := by ring
      _ = -1 := by rw [hexp, mul_inv_cancel₀ hc_ne]; ring
  have hcone_s₀ : |(deriv γ t₀ / s₀).im| < (deriv γ t₀ / s₀).re := by
    have hre_pos : 0 < (deriv γ t₀ / s₀).re := by
      by_cases h : 0 < (deriv γ t₀ / s₁).re
      · simp [s₀, ε, h]
      · have hlt : (deriv γ t₀ / s₁).re < 0 := lt_of_le_of_ne (le_of_not_gt h) hre_ne
        have hε_eq : ε = -1 := by simp [ε, h]
        have hs₀_eq : s₀ = -s₁ := by simp [s₀, hε_eq]
        rw [hs₀_eq, div_neg, Complex.neg_re]
        exact neg_pos.mpr hlt
    have hsq_pos : 0 < ((deriv γ t₀ / s₀) ^ 2).re := by
      have : (deriv γ t₀ / s₀) ^ 2 = (deriv γ t₀ / s₁) ^ 2 := by
        simp only [s₀, div_pow, mul_pow, hε_sq, one_mul]
      rw [this]; exact hcone_s₁
    have hre_sq : ((deriv γ t₀ / s₀) ^ 2).re =
        (deriv γ t₀ / s₀).re ^ 2 - (deriv γ t₀ / s₀).im ^ 2 := by simp [sq]
    rw [abs_lt]; constructor <;> nlinarith
  -- Step 2: Morse coordinate `w` and local inverse `zInv` with `ball z' r ⊆ U`.
  obtain ⟨zInv, r₀, R₀, hr₀, hR₀, hw_anOn, hw_0, hw_d1, hquad,
      hzInv_anOn, hzInv_0, _, hright, hleft⟩ :=
    exists_morse_sqrt_coord (hf z' hz') hf1 hf2
  set w := morseCoord f z'
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU z' hz'
  set r := min r₀ rU
  have hr_pos : 0 < r := lt_min hr₀ hrU_pos
  have hbr_U : ball z' r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hrU_sub
  have hbr_r₀ : ball z' r ⊆ ball z' r₀ := ball_subset_ball (min_le_left _ _)
  have hzInv_br_ev : ∀ᶠ u in 𝓝 (0 : ℂ), zInv u ∈ ball z' r := by
    have hc : ContinuousAt zInv 0 := (hzInv_anOn 0 (mem_ball_self hR₀)).continuousAt
    rw [ContinuousAt, hzInv_0] at hc
    exact hc.eventually (Metric.ball_mem_nhds z' hr_pos)
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hzInv_br_ev
  set R := min R₀ R₁
  have hR_pos : 0 < R := lt_min hR₀ hR₁_pos
  have hbR_R₀ : ball (0 : ℂ) R ⊆ ball (0 : ℂ) R₀ := ball_subset_ball (min_le_left _ _)
  have hbR_zInv : ∀ u ∈ ball 0 R, zInv u ∈ ball z' r :=
    fun u hu ↦ hR₁_sub u (ball_subset_ball (min_le_right _ _) hu)
  -- Step 3: Pick small `δ > 0` so `γ` stays inside `ball z' r`, `w ∘ γ` inside `ball 0 R`,
  -- and `w(γ(t₀ ± δ)) / s₀` lie in the open right/left quarter-cones.
  have hIcc_nhds : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds hat₀ ht₀b
  have hγ_c1_at : ContDiffAt ℝ 1 γ t₀ := hγ_diff.contDiffAt hIcc_nhds
  have hγ_hd_t₀ : HasDerivAt γ (deriv γ t₀) t₀ :=
    (hγ_c1_at.differentiableAt one_ne_zero).hasDerivAt
  have hφ_hd : HasDerivAt (fun t : ℝ ↦ w (γ t) / s₀) (deriv γ t₀ / s₀) t₀ := by
    have hw_hd : HasDerivAt w 1 (γ t₀) := by
      rw [hγ_t₀]; simpa [hw_d1] using (hw_anOn z' (mem_ball_self hr₀)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ w (γ t)) (1 * deriv γ t₀) t₀ := by
      simpa [Function.comp_def, smul_eq_mul] using hw_hd.scomp t₀ hγ_hd_t₀
    simpa using hcomp.div_const s₀
  have hcone_open : IsOpen {u : ℂ | |u.im| < u.re} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re
  have hpos_cone : ∀ᶠ δ : ℝ in 𝓝[>] 0, |(w (γ (t₀ + δ)) / s₀).im| < (w (γ (t₀ + δ)) / s₀).re := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ_hd
    have hslope_pos : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (w (γ (t₀ + δ)) / s₀)) (𝓝[>] 0)
        (𝓝 (deriv γ t₀ / s₀)) := by
      refine (hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).congr fun δ ↦ ?_
      simp [hγ_t₀, hw_0]
    filter_upwards [self_mem_nhdsWithin,
      hslope_pos.eventually (hcone_open.mem_nhds hcone_s₀)] with δ hδ hmem
    have hδ_pos : (0 : ℝ) < δ := hδ
    simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hmem
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)] at hmem
    exact lt_of_mul_lt_mul_left hmem (inv_nonneg.mpr hδ_pos.le)
  have hneg_cone : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |(w (γ (t₀ - δ)) / s₀).im| < -(w (γ (t₀ - δ)) / s₀).re := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ_hd
    have hneg_tend : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ neg_ne_zero.mpr (ne_of_gt hδ))
    have hslope_neg : Tendsto (fun δ : ℝ ↦ δ⁻¹ • -(w (γ (t₀ - δ)) / s₀)) (𝓝[>] 0)
        (𝓝 (deriv γ t₀ / s₀)) := by
      refine (hslope.comp hneg_tend).congr fun δ ↦ ?_
      simp [hγ_t₀, hw_0, sub_eq_add_neg, smul_neg]
    filter_upwards [self_mem_nhdsWithin,
      hslope_neg.eventually (hcone_open.mem_nhds hcone_s₀)] with δ hδ hmem
    have hδ_pos : (0 : ℝ) < δ := hδ
    simp only [Complex.real_smul, Complex.neg_im, Complex.neg_re,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hmem
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ_pos)] at hmem
    exact lt_of_mul_lt_mul_left hmem (inv_nonneg.mpr hδ_pos.le)
  have hγ_loc : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo a b ∧ γ t ∈ ball z' r ∧ w (γ t) ∈ ball 0 R := by
    have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo a b := isOpen_Ioo.mem_nhds ⟨hat₀, ht₀b⟩
    have h2 : ∀ᶠ t in 𝓝 t₀, γ t ∈ ball z' r := by
      have hc := hγ_hd_t₀.continuousAt
      rw [ContinuousAt, hγ_t₀] at hc
      exact hc.eventually (Metric.ball_mem_nhds z' hr_pos)
    have h3 : ∀ᶠ t in 𝓝 t₀, w (γ t) ∈ ball 0 R := by
      have hw_cont : ContinuousAt w (γ t₀) := by
        rw [hγ_t₀]; exact (hw_anOn z' (mem_ball_self hr₀)).continuousAt
      have hc : ContinuousAt (fun t ↦ w (γ t)) t₀ := hw_cont.comp hγ_hd_t₀.continuousAt
      rw [ContinuousAt, hγ_t₀, hw_0] at hc
      exact hc.eventually (Metric.ball_mem_nhds 0 hR_pos)
    exact h1.and (h2.and h3)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp hγ_loc
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_pcone, hδ_ncone⟩ :
      ∃ δ > 0, δ < δ₀ ∧
        |(w (γ (t₀ + δ)) / s₀).im| < (w (γ (t₀ + δ)) / s₀).re ∧
        |(w (γ (t₀ - δ)) / s₀).im| < -(w (γ (t₀ - δ)) / s₀).re := by
    have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀_pos
    have hev := hIoo.and (hpos_cone.and hneg_cone)
    obtain ⟨δ, ⟨h1, h2⟩, h3, h4⟩ := hev.exists
    exact ⟨δ, h1, h2, h3, h4⟩
  have hδ_icc : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      t ∈ Ioo a b ∧ γ t ∈ ball z' r ∧ w (γ t) ∈ ball 0 R := fun t ht ↦
    hδ₀_sub t (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have ha_lt : a < t₀ - δ := (hδ_icc (t₀ - δ) ⟨le_rfl, by linarith⟩).1.1
  have hb_gt : t₀ + δ < b := (hδ_icc (t₀ + δ) ⟨by linarith, le_rfl⟩).1.2
  -- Step 4: Set `T := R / (2 * ‖s₀‖) > 0` and build the primitive identity on `ball 0 R`.
  set T : ℝ := R / (2 * ‖s₀‖)
  have hT_pos : 0 < T := div_pos hR_pos (mul_pos two_pos (norm_pos_iff.mpr hs₀_ne))
  have hTs₀_ball : ∀ t ∈ Icc (-T) T, (t : ℂ) * s₀ ∈ ball 0 R := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| ≤ T := abs_le.mpr ht
    calc |t| * ‖s₀‖ ≤ T * ‖s₀‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = R / 2 := by simp [T]; field_simp [norm_ne_zero_iff.mpr hs₀_ne]
      _ < R := half_lt_self hR_pos
  set s : ℂ → ℂ := fun u ↦ g (zInv u) * deriv zInv u
  have hs_anOn : AnalyticOnNhd ℂ s (ball (0 : ℂ) R) := fun u hu ↦
    ((hg (zInv u) (hbr_U (hbR_zInv u hu))).fun_comp (hzInv_anOn u (hbR_R₀ hu))).fun_mul
      (hzInv_anOn u (hbR_R₀ hu)).deriv
  set wp : ℂ := w (γ (t₀ + δ))
  set wm : ℂ := w (γ (t₀ - δ))
  have hwp_ball : wp ∈ ball 0 R := (hδ_icc (t₀ + δ) ⟨by linarith, le_rfl⟩).2.2
  have hwm_ball : wm ∈ ball 0 R := (hδ_icc (t₀ - δ) ⟨le_rfl, by linarith⟩).2.2
  let sigP : ℝ → ℂ := fun τ ↦ ((1 - τ : ℝ) : ℂ) * ((T : ℂ) * s₀) + (τ : ℂ) * wp
  let sigM : ℝ → ℂ := fun τ ↦ ((1 - τ : ℝ) : ℂ) * (-(T : ℂ) * s₀) + (τ : ℂ) * wm
  have hsigP_ball : ∀ τ ∈ Icc (0 : ℝ) 1, sigP τ ∈ ball 0 R := fun τ hτ ↦ by
    simpa [sigP, Complex.real_smul] using
      convex_ball (0 : ℂ) R (hTs₀_ball T ⟨by linarith, le_rfl⟩) hwp_ball
        (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hsigM_ball : ∀ τ ∈ Icc (0 : ℝ) 1, sigM τ ∈ ball 0 R := fun τ hτ ↦ by
    simpa [sigM, Complex.real_smul] using
      convex_ball (0 : ℂ) R (hTs₀_ball (-T) ⟨le_rfl, by linarith⟩) hwm_ball
        (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  set dγ : ℝ → ℂ := derivWithin γ (Icc a b)
  have hdγ_cont : ContinuousOn dγ (Icc a b) :=
    hγ_diff.continuousOn_derivWithin (uniqueDiffOn_Icc (hat₀.trans ht₀b)) le_rfl
  have hγ_sub : ∀ t ∈ Ioo a b, HasDerivAt γ (deriv γ t) t ∧ deriv γ t = dγ t := fun t ht ↦
    ⟨((hγ_diff.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt,
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm⟩
  have hcont_dγ_prod : ∀ {Φ : ℝ → ℂ} {α β : ℝ}, a ≤ α → α ≤ β → β ≤ b →
      ContinuousOn Φ (Icc α β) → IntervalIntegrable (fun t ↦ Φ t * dγ t) volume α β :=
    fun haα hαβ hβb hΦ ↦ (hΦ.mul (hdγ_cont.mono (Icc_subset_Icc haα hβb))).intervalIntegrable_of_Icc
      hαβ
  have hae_dγ : ∀ {Φ : ℝ → ℂ} {α β : ℝ}, a ≤ α → α ≤ β → β ≤ b →
      (fun t ↦ Φ t * deriv γ t) =ᵐ[volume.restrict (uIoc α β)] (fun t ↦ Φ t * dγ t) := by
    intro Φ α β haα hαβ hβb
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb ht
    rw [uIoc_of_le hαβ] at ht
    exact congrArg (Φ t * ·) (hγ_sub t ⟨lt_of_le_of_lt haα ht.1,
      lt_of_le_of_ne (ht.2.trans hβb) htb⟩).2
  have hf_cont_icc : ContinuousOn (fun t ↦ f (γ t)) (Icc a b) :=
    hf.continuousOn.comp hγ_diff.continuousOn ((mapsTo_image γ (Icc a b)).mono_right hγ_mem)
  have hg_cont_icc : ContinuousOn (fun t ↦ g (γ t)) (Icc a b) :=
    hg.continuousOn.comp hγ_diff.continuousOn ((mapsTo_image γ (Icc a b)).mono_right hγ_mem)
  have hsplit_all : ∀ r : ℝ,
      let ζ : ℂ := (r : ℂ) * cexp (I * ψ)
      cexp (-ζ * f z') *
        (∫ t in a..b, cexp (ζ * f (γ t)) * g (γ t) * deriv γ t) =
      (∫ t in a..(t₀ - δ), cexp (ζ * (f (γ t) - f z')) * (g (γ t) * dγ t)) +
      (∫ t in (t₀ + δ)..b, cexp (ζ * (f (γ t) - f z')) * (g (γ t) * dγ t)) +
      (∫ τ in (0 : ℝ)..1, cexp (ζ * c * sigP τ ^ 2) * (s (sigP τ) * (wp - (T : ℂ) * s₀))) -
      (∫ τ in (0 : ℝ)..1, cexp (ζ * c * sigM τ ^ 2) * (s (sigM τ) * (wm - (-(T : ℂ) * s₀)))) +
      (∫ t in (-T)..T, cexp (ζ * c * ((t : ℂ) * s₀) ^ 2) * (s ((t : ℂ) * s₀) * s₀)) := by
    intro r ζ
    let F_ζ : ℂ → ℂ := fun u ↦ cexp (ζ * c * u ^ 2) * s u
    have hF_diff : DifferentiableOn ℂ F_ζ (ball 0 R) := fun u hu ↦
      (((differentiableAt_id.fun_pow 2).const_mul (ζ * c)).cexp.fun_mul
        (hs_anOn u hu).differentiableAt).differentiableWithinAt
    obtain ⟨P, hP⟩ := hF_diff.isExactOn_ball
    have hint_mid : IntervalIntegrable (fun t ↦ cexp (ζ * c * ((t : ℂ) * s₀) ^ 2) *
        (s ((t : ℂ) * s₀) * s₀)) volume (-T) T := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      refine (((Complex.continuous_ofReal.mul continuous_const).pow 2 |>.const_mul
        (ζ * c)).cexp.continuousOn).mul ?_
      exact (hs_anOn.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        hTs₀_ball).mul continuousOn_const
    have hI_mid : (∫ t in (-T)..T, cexp (ζ * c * ((t : ℂ) * s₀) ^ 2) * (s ((t : ℂ) * s₀) * s₀)) =
        P ((T : ℂ) * s₀) - P (-(T : ℂ) * s₀) := by
      have hderiv : ∀ t ∈ uIcc (-T) T,
          HasDerivAt (fun x : ℝ ↦ P ((x : ℂ) * s₀))
            (cexp (ζ * c * ((t : ℂ) * s₀) ^ 2) * (s ((t : ℂ) * s₀) * s₀)) t := by
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * s₀) s₀ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const s₀
        exact ((hP _ (hTs₀_ball t ht)).scomp t hu).congr_deriv
          (by simp [F_ζ, smul_eq_mul]; ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_mid
    have hI_seg : ∀ {u₀ u₁ : ℂ} (σ : ℝ → ℂ)
        (hσ_eq : σ = fun τ : ℝ ↦ ((1 - τ : ℝ) : ℂ) * u₀ + (τ : ℂ) * u₁)
        (hσ_ball : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ ball 0 R),
        (∫ τ in (0 : ℝ)..1, cexp (ζ * c * σ τ ^ 2) * (s (σ τ) * (u₁ - u₀))) =
          P u₁ - P u₀ := by
      intro u₀ u₁ σ hσ_eq hσ_ball
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ P (σ x))
            (cexp (ζ * c * σ τ ^ 2) * (s (σ τ) * (u₁ - u₀))) τ := by
        intro τ hτ
        rw [uIcc_of_le zero_le_one] at hτ
        have hu : HasDerivAt σ (u₁ - u₀) τ := by
          rw [hσ_eq]
          have h1 : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) τ := by
            simpa using ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id τ)).ofReal_comp
          have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ :=
            Complex.ofRealCLM.hasDerivAt (x := τ)
          convert (h1.mul_const u₀).fun_add (h2.mul_const u₁) using 1; ring
        exact ((hP _ (hσ_ball τ hτ)).scomp τ hu).congr_deriv
          (by simp [F_ζ, smul_eq_mul]; ring)
      have hint_σ : IntervalIntegrable
          (fun τ ↦ cexp (ζ * c * σ τ ^ 2) * (s (σ τ) * (u₁ - u₀))) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have hσ_cont : Continuous σ := by rw [hσ_eq]; fun_prop
        exact ((hσ_cont.pow 2 |>.const_mul (ζ * c)).cexp.continuousOn).mul
          ((hs_anOn.continuousOn.comp hσ_cont.continuousOn hσ_ball).mul continuousOn_const)
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_σ
      have hσ0 : σ 0 = u₀ := by rw [hσ_eq]; simp
      have hσ1 : σ 1 = u₁ := by rw [hσ_eq]; simp
      simpa [hσ0, hσ1] using hres
    have hseg_p := hI_seg sigP rfl hsigP_ball
    have hseg_m := hI_seg sigM rfl hsigM_ball
    have hint_core : (∫ t in (t₀ - δ)..(t₀ + δ),
        cexp (ζ * (f (γ t) - f z')) * (g (γ t) * deriv γ t)) = P wp - P wm := by
      have hderiv : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ),
          HasDerivAt (fun x : ℝ ↦ P (w (γ x)))
            (cexp (ζ * (f (γ t) - f z')) * (g (γ t) * deriv γ t)) t := by
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        have ht_info := hδ_icc t ht
        have hgt_r₀ : γ t ∈ ball z' r₀ := hbr_r₀ ht_info.2.1
        have hw_hd : HasDerivAt w (deriv w (γ t)) (γ t) :=
          (hw_anOn (γ t) hgt_r₀).differentiableAt.hasDerivAt
        have hcomp_w : HasDerivAt (fun x : ℝ ↦ w (γ x)) (deriv γ t • deriv w (γ t)) t :=
          hw_hd.scomp t (hγ_sub t ht_info.1).1
        have hchain := (hP _ ht_info.2.2).scomp t hcomp_w
        have hcomp_zw : HasDerivAt (zInv ∘ w) (deriv zInv (w (γ t)) * deriv w (γ t)) (γ t) :=
          (hzInv_anOn (w (γ t)) (hbR_R₀ ht_info.2.2)).differentiableAt.hasDerivAt.comp
            (γ t) hw_hd
        have hid_zw : HasDerivAt (zInv ∘ w) 1 (γ t) :=
          (hasDerivAt_id (γ t)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hgt_r₀) hleft)
        have hdzw : deriv zInv (w (γ t)) * deriv w (γ t) = 1 := hcomp_zw.unique hid_zw
        have hs_eq : s (w (γ t)) * deriv w (γ t) = g (γ t) := by
          simp only [s, hleft (γ t) hgt_r₀, mul_assoc, hdzw, mul_one]
        have hf_eq : cexp (ζ * (f (γ t) - f z')) = cexp (ζ * c * w (γ t) ^ 2) := by
          rw [hquad (γ t) hgt_r₀]; congr 1; dsimp only [c]; ring
        refine hchain.congr_deriv ?_
        dsimp only [F_ζ]
        rw [hf_eq, smul_eq_mul, smul_eq_mul, ← hs_eq]; ring
      have hcont_core : ContinuousOn (fun t ↦ cexp (ζ * (f (γ t) - f z')) *
          (g (γ t) * deriv γ t)) (Icc (t₀ - δ) (t₀ + δ)) := by
        have heq : EqOn (fun t ↦ cexp (ζ * (f (γ t) - f z')) * (g (γ t) * deriv γ t))
            (fun t ↦ cexp (ζ * (f (γ t) - f z')) * (g (γ t) * dγ t))
            (Icc (t₀ - δ) (t₀ + δ)) := fun t ht ↦ by
          dsimp only; rw [(hγ_sub t (hδ_icc t ht).1).2]
        refine ContinuousOn.congr ?_ heq
        exact ((hf_cont_icc.sub continuousOn_const |>.const_mul ζ |>.cexp).mul
          (hg_cont_icc.mul hdγ_cont)).mono (Icc_subset_Icc ha_lt.le hb_gt.le)
      have hint_core_ii : IntervalIntegrable (fun t ↦ cexp (ζ * (f (γ t) - f z')) *
          (g (γ t) * deriv γ t)) volume (t₀ - δ) (t₀ + δ) :=
        hcont_core.intervalIntegrable_of_Icc (by linarith)
      simpa [wp, wm] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_core_ii
    set Φ : ℝ → ℂ := fun t ↦ cexp (ζ * (f (γ t) - f z')) * g (γ t)
    have hΦ_cont : ContinuousOn Φ (Icc a b) :=
      ((hf_cont_icc.sub continuousOn_const |>.const_mul ζ).cexp).mul hg_cont_icc
    have hi_full := (hcont_dγ_prod le_rfl (hat₀.trans ht₀b).le le_rfl hΦ_cont).congr_ae
      (hae_dγ le_rfl (hat₀.trans ht₀b).le le_rfl).symm
    have hi_1 := hi_full.mono_set (by
      rw [uIcc_of_le ha_lt.le, uIcc_of_le (hat₀.trans ht₀b).le]
      exact Icc_subset_Icc_right (by linarith))
    have hi_2 := hi_full.mono_set (by
      rw [uIcc_of_le (by linarith : t₀ - δ ≤ t₀ + δ), uIcc_of_le (hat₀.trans ht₀b).le]
      exact Icc_subset_Icc ha_lt.le hb_gt.le)
    have hi_3 := hi_full.mono_set (by
      rw [uIcc_of_le hb_gt.le, uIcc_of_le (hat₀.trans ht₀b).le]
      exact Icc_subset_Icc_left (by linarith))
    have hint_pull : cexp (-ζ * f z') *
        (∫ t in a..b, cexp (ζ * f (γ t)) * g (γ t) * deriv γ t) =
        ∫ t in a..b, Φ t * deriv γ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [Φ]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals (hi_1.trans hi_2) hi_3
    have hsplit_12 := intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2
    rw [hint_pull, ← hsplit_int, ← hsplit_12]
    have h_L : (∫ t in a..(t₀ - δ), Φ t * deriv γ t) =
        ∫ t in a..(t₀ - δ), cexp (ζ * (f (γ t) - f z')) * (g (γ t) * dγ t) := by
      simpa [Φ, mul_assoc] using intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp (hae_dγ (Φ := Φ) le_rfl ha_lt.le (by linarith)))
    have h_R : (∫ t in (t₀ + δ)..b, Φ t * deriv γ t) =
        ∫ t in (t₀ + δ)..b, cexp (ζ * (f (γ t) - f z')) * (g (γ t) * dγ t) := by
      simpa [Φ, mul_assoc] using intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp (hae_dγ (Φ := Φ) (by linarith) hb_gt.le le_rfl))
    have h_C : (∫ t in (t₀ - δ)..(t₀ + δ), Φ t * deriv γ t) = P wp - P wm := by
      simpa [Φ, mul_assoc] using hint_core
    rw [h_L, h_R, h_C, hI_mid, hseg_p, hseg_m]; ring
  -- Step 5: Exponential decay bounds on `tail_L`, `tail_R`, `seg₊`, and `seg₋`.
  have hdecay_L : ∃ C η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 ≤ r →
      ‖∫ t in a..(t₀ - δ),
        cexp ((r : ℂ) * cexp (I * ψ) * (f (γ t) - f z')) * (g (γ t) * dγ t)‖ ≤
        C * Real.exp (-η * r) := by
    set ϕ : ℝ → ℂ := fun t ↦ cexp (I * ψ) * (f (γ t) - f z')
    have hϕ_cont : ContinuousOn ϕ (Icc a (t₀ - δ)) :=
      continuousOn_const.mul ((hf_cont_icc.mono (Icc_subset_Icc_right (by linarith))).sub
        continuousOn_const)
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr ha_lt.le) (Complex.continuous_re.comp_continuousOn hϕ_cont)
    have hre_neg : (ϕ t₁).re < 0 := by
      have hne : t₁ ≠ t₀ := by linarith [ht₁_mem.2]
      have hmem : t₁ ∈ Icc a b := ⟨ht₁_mem.1, by linarith [ht₁_mem.2]⟩
      simpa [ϕ, mul_sub] using sub_neg.mpr (hmax t₁ hmem hne)
    obtain ⟨C, hC⟩ := exp_decay_of_intervalIntegral ha_lt.le (neg_pos.mpr hre_neg) hϕ_cont
      ((hg_cont_icc.mul hdγ_cont).mono (Icc_subset_Icc_right (by linarith)))
      (fun t ht ↦ by have hle : (ϕ t).re ≤ (ϕ t₁).re := ht₁_max ht; linarith)
    exact ⟨C, -(ϕ t₁).re, neg_pos.mpr hre_neg, fun r hr ↦ by
      simpa [ϕ, mul_assoc] using hC r hr⟩
  have hdecay_R : ∃ C η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 ≤ r →
      ‖∫ t in (t₀ + δ)..b,
        cexp ((r : ℂ) * cexp (I * ψ) * (f (γ t) - f z')) * (g (γ t) * dγ t)‖ ≤
        C * Real.exp (-η * r) := by
    set ϕ : ℝ → ℂ := fun t ↦ cexp (I * ψ) * (f (γ t) - f z')
    have hϕ_cont : ContinuousOn ϕ (Icc (t₀ + δ) b) :=
      continuousOn_const.mul ((hf_cont_icc.mono (Icc_subset_Icc_left (by linarith))).sub
        continuousOn_const)
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hb_gt.le) (Complex.continuous_re.comp_continuousOn hϕ_cont)
    have hre_neg : (ϕ t₁).re < 0 := by
      have hne : t₁ ≠ t₀ := by linarith [ht₁_mem.1]
      have hmem : t₁ ∈ Icc a b := ⟨by linarith [ht₁_mem.1], ht₁_mem.2⟩
      simpa [ϕ, mul_sub] using sub_neg.mpr (hmax t₁ hmem hne)
    obtain ⟨C, hC⟩ := exp_decay_of_intervalIntegral hb_gt.le (neg_pos.mpr hre_neg) hϕ_cont
      ((hg_cont_icc.mul hdγ_cont).mono (Icc_subset_Icc_left (by linarith)))
      (fun t ht ↦ by have hle : (ϕ t).re ≤ (ϕ t₁).re := ht₁_max ht; linarith)
    exact ⟨C, -(ϕ t₁).re, neg_pos.mpr hre_neg, fun r hr ↦ by
      simpa [ϕ, mul_assoc] using hC r hr⟩
  have hcone_seg : ∀ {v : ℂ} (hv : |v.im| < v.re) {σ : ℝ → ℂ}
      (hσ : σ = fun τ : ℝ ↦ ((1 - τ : ℝ) : ℂ) * ((T : ℂ) * s₀) + (τ : ℂ) * (s₀ * v)),
      ∃ η > 0, ∀ τ ∈ Icc (0 : ℝ) 1, (cexp (I * ψ) * c * σ τ ^ 2).re ≤ -η := by
    intro v hv σ hσ
    let z : ℝ → ℂ := fun τ ↦ ((1 - τ : ℝ) : ℂ) * (T : ℂ) + (τ : ℂ) * v
    have hϕ_cont : Continuous (fun τ : ℝ ↦ cexp (I * ψ) * c * σ τ ^ 2) := by
      rw [hσ]; fun_prop
    obtain ⟨τ₁, hτ₁_mem, hτ₁_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr zero_le_one) (Complex.continuous_re.comp hϕ_cont).continuousOn
    have hcone_z : ∀ τ ∈ Icc (0 : ℝ) 1, |(z τ).im| < (z τ).re := fun τ hτ ↦ by
      have hz_re : (z τ).re = (1 - τ) * T + τ * v.re := by simp [z]
      have hz_im : (z τ).im = τ * v.im := by simp [z]
      rw [hz_re, hz_im, abs_mul, abs_of_nonneg hτ.1]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · simp [hT_pos]
      · nlinarith [mul_le_mul_of_nonneg_left hT_pos.le (sub_nonneg.mpr hτ.2),
          mul_lt_mul_of_pos_left hv hτ_pos]
    have hre_neg : (cexp (I * ψ) * c * σ τ₁ ^ 2).re < 0 := by
      have hσz : σ τ₁ = s₀ * z τ₁ := by rw [hσ]; dsimp [z]; ring
      have heq : cexp (I * ψ) * c * σ τ₁ ^ 2 = -(z τ₁ ^ 2) := by
        rw [hσz, mul_pow, ← mul_assoc, hcexp_c_s₀]; ring
      rw [heq, Complex.neg_re]
      have hsq : (z τ₁ ^ 2).re = (z τ₁).re ^ 2 - (z τ₁).im ^ 2 := by simp [sq]
      have hc := hcone_z τ₁ hτ₁_mem
      rw [abs_lt] at hc
      rw [hsq]; nlinarith
    exact ⟨-(cexp (I * ψ) * c * σ τ₁ ^ 2).re, neg_pos.mpr hre_neg,
      fun τ hτ ↦ by
        have hle : (cexp (I * ψ) * c * σ τ ^ 2).re ≤
            (cexp (I * ψ) * c * σ τ₁ ^ 2).re := hτ₁_max hτ
        linarith⟩
  have hdecay_p : ∃ C η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 ≤ r →
      ‖∫ τ in (0 : ℝ)..1,
        cexp ((r : ℂ) * cexp (I * ψ) * c * sigP τ ^ 2) * (s (sigP τ) * (wp - (T : ℂ) * s₀))‖ ≤
        C * Real.exp (-η * r) := by
    obtain ⟨η, hη, hre⟩ := hcone_seg hδ_pcone (σ := sigP) (by
      ext τ; simp only [sigP]; rw [mul_div_cancel₀ _ hs₀_ne])
    have hσ_cont : Continuous sigP := by simp only [sigP]; fun_prop
    obtain ⟨C, hC⟩ := exp_decay_of_intervalIntegral zero_le_one hη
      (continuous_const.mul (hσ_cont.pow 2)).continuousOn
      ((hs_anOn.continuousOn.comp hσ_cont.continuousOn hsigP_ball).mul continuousOn_const) hre
    exact ⟨C, η, hη, fun r hr ↦ by simpa [mul_assoc] using hC r hr⟩
  have hdecay_m : ∃ C η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 ≤ r →
      ‖∫ τ in (0 : ℝ)..1,
        cexp ((r : ℂ) * cexp (I * ψ) * c * sigM τ ^ 2) *
          (s (sigM τ) * (wm - (-(T : ℂ) * s₀)))‖ ≤ C * Real.exp (-η * r) := by
    have hv : |(-(wm / s₀)).im| < (-(wm / s₀)).re := by
      simpa [Complex.neg_im, Complex.neg_re, abs_neg] using hδ_ncone
    have hσ_neg : ∀ τ : ℝ, sigM τ = -(((1 - τ : ℝ) : ℂ) * ((T : ℂ) * s₀) +
        (τ : ℂ) * (s₀ * -(wm / s₀))) := fun τ ↦ by
      simp only [sigM]; rw [mul_neg, mul_div_cancel₀ _ hs₀_ne]; ring
    obtain ⟨η, hη, hre⟩ := hcone_seg hv (σ := fun τ ↦ -sigM τ) (by
      ext τ; rw [hσ_neg]; ring)
    have hre' : ∀ τ ∈ Icc (0 : ℝ) 1, (cexp (I * ψ) * c * sigM τ ^ 2).re ≤ -η := fun τ hτ ↦ by
      simpa [neg_sq] using hre τ hτ
    have hσ_cont : Continuous sigM := by simp only [sigM]; fun_prop
    obtain ⟨C, hC⟩ := exp_decay_of_intervalIntegral zero_le_one hη
      (continuous_const.mul (hσ_cont.pow 2)).continuousOn
      ((hs_anOn.continuousOn.comp hσ_cont.continuousOn hsigM_ball).mul continuousOn_const) hre'
    exact ⟨C, η, hη, fun r hr ↦ by simpa [mul_assoc] using hC r hr⟩
  have hsqrt_exp : ∀ {F : ℝ → ℂ} {C η₀ : ℝ}, 0 < η₀ →
      (∀ r : ℝ, 0 ≤ r → ‖F r‖ ≤ C * Real.exp (-η₀ * r)) →
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹)
        (fun r ↦ (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) * F r) (fun _ ↦ 0) := by
    intro F C η₀ hη₀ hF
    have hbound : ∀ᶠ r in atTop,
        ‖(ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) * F r‖ ≤
          (max C 0 * (2 / η₀ + 1)) * Real.exp (-(η₀ / 2) * r) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hε_norm : ‖ε‖ = 1 := by rcases hε_sign with h | h <;> simp [h]
      have hexp_norm : ‖cexp (I * (ψ : ℂ) / 2)‖ = 1 := by
        rw [show I * (ψ : ℂ) / 2 = (((ψ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hsq_le : Real.sqrt r ≤ (2 / η₀ + 1) * Real.exp (η₀ / 2 * r) := by
        have hlin : r ≤ (2 / η₀) * Real.exp (η₀ / 2 * r) := by
          have := Real.add_one_le_exp (η₀ / 2 * r)
          calc r = (2 / η₀) * (η₀ / 2 * r) := by field_simp [hη₀.ne']
            _ ≤ (2 / η₀) * Real.exp (η₀ / 2 * r) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hsqrt_r1 : Real.sqrt r ≤ r + 1 := by
          nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r]
        have h1_le : (1 : ℝ) ≤ Real.exp (η₀ / 2 * r) := Real.one_le_exp (by positivity)
        nlinarith [hlin, h1_le, hsqrt_r1]
      calc ‖(ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) * F r‖
          = Real.sqrt r * ‖F r‖ := by
            rw [norm_mul, norm_mul, norm_mul, hε_norm, hexp_norm, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul, mul_one]
        _ ≤ Real.sqrt r * (max C 0 * Real.exp (-η₀ * r)) :=
            mul_le_mul_of_nonneg_left ((hF r hr).trans (mul_le_mul_of_nonneg_right
              (le_max_left C 0) (Real.exp_pos _).le)) (Real.sqrt_nonneg _)
        _ ≤ ((2 / η₀ + 1) * Real.exp (η₀ / 2 * r)) * (max C 0 * Real.exp (-η₀ * r)) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = (max C 0 * (2 / η₀ + 1)) * Real.exp (-(η₀ / 2) * r) := by
            have hexp_eq : Real.exp (η₀ / 2 * r) * Real.exp (-η₀ * r) =
                Real.exp (-(η₀ / 2) * r) := by
              rw [← Real.exp_add]; congr 1; ring
            calc ((2 / η₀ + 1) * Real.exp (η₀ / 2 * r)) * (max C 0 * Real.exp (-η₀ * r))
                = (max C 0 * (2 / η₀ + 1)) *
                    (Real.exp (η₀ / 2 * r) * Real.exp (-η₀ * r)) := by ring
              _ = (max C 0 * (2 / η₀ + 1)) * Real.exp (-(η₀ / 2) * r) := by rw [hexp_eq]
    have hexp := hasAllOrders_zero_of_exp_decay (half_pos hη₀) hbound
    rw [Asymptotics.hasAllOrdersPoincareExpansion_iff] at hexp ⊢
    intro N
    have hN := hexp N
    rw [Asymptotics.hasPoincareExpansion_iff] at hN ⊢
    refine (hN.congr' (Filter.Eventually.of_forall fun r ↦ by simp)
      Filter.EventuallyEq.rfl).trans (Asymptotics.isBigO_iff.mpr ⟨1,
        Filter.Eventually.of_forall fun r ↦ by
          simp only [one_mul, norm_inv, norm_pow, norm_mul, Complex.norm_real]
          rw [show I * (ψ : ℂ) = ((ψ : ℂ) * I) by ring, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_eq_abs]⟩)
  obtain ⟨CL, ηL, hηL, hCL⟩ := hdecay_L
  obtain ⟨CR, ηR, hηR, hCR⟩ := hdecay_R
  obtain ⟨Cp, ηp, hηp, hCp⟩ := hdecay_p
  obtain ⟨Cm, ηm, hηm, hCm⟩ := hdecay_m
  have herr_L := hsqrt_exp hηL hCL
  have herr_R := hsqrt_exp hηR hCR
  have herr_p := hsqrt_exp hηp hCp
  have herr_m := hsqrt_exp hηm hCm
  -- Step 6: Main Gaussian integral `∫_{-T}^T` via `intervalIntegral_comp_sq_complex` + Watson.
  let Φ : ℝ → ℂ := fun η ↦ ((2 * Real.sqrt η)⁻¹ : ℝ) •
    ((s ((Real.sqrt η : ℂ) * s₀) + s (-((Real.sqrt η : ℂ) * s₀))) * s₀)
  have hI_mid_eq : ∀ r : ℝ,
      (∫ t in (-T)..T, cexp ((r : ℂ) * cexp (I * ψ) * c * ((t : ℂ) * s₀) ^ 2) *
        (s ((t : ℂ) * s₀) * s₀)) =
      ∫ η in (0 : ℝ)..(T ^ 2), Real.exp (-r * η) • Φ η := by
    intro r
    have hsimp : ∀ t : ℝ,
        cexp ((r : ℂ) * cexp (I * ψ) * c * ((t : ℂ) * s₀) ^ 2) * (s ((t : ℂ) * s₀) * s₀) =
          (Real.exp (-r * t ^ 2) : ℂ) * (s ((t : ℂ) * s₀) * s₀) := fun t ↦ by
      have hexp : (r : ℂ) * cexp (I * ψ) * c * ((t : ℂ) * s₀) ^ 2 =
          ((-r * t ^ 2 : ℝ) : ℂ) := by
        calc (r : ℂ) * cexp (I * ψ) * c * ((t : ℂ) * s₀) ^ 2
            = (r : ℂ) * (cexp (I * ψ) * c * s₀ ^ 2) * (t : ℂ) ^ 2 := by ring
          _ = (r : ℂ) * (-1) * (t : ℂ) ^ 2 := by rw [hcexp_c_s₀]
          _ = ((-r * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, Complex.ofReal_exp]
    simp_rw [hsimp]
    have hc_int : ContinuousOn (fun t : ℝ ↦ (Real.exp (-r * t ^ 2) : ℂ) *
        (s ((t : ℂ) * s₀) * s₀)) (Icc (-T) T) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).continuousOn.mul
        ((hs_anOn.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          hTs₀_ball).mul continuousOn_const)
    have h1 : IntervalIntegrable _ volume (-T) T :=
      hc_int.intervalIntegrable_of_Icc (by linarith)
    have hiL := h1.mono_set (by
      rw [uIcc_of_le (by linarith : -T ≤ 0), uIcc_of_le (by linarith : -T ≤ T)]
      exact Icc_subset_Icc_right hT_pos.le)
    have hiR := h1.mono_set (by
      rw [uIcc_of_le hT_pos.le, uIcc_of_le (by linarith : -T ≤ T)]
      exact Icc_subset_Icc_left (by linarith))
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hneg : (∫ t in (-T)..0, (Real.exp (-r * t ^ 2) : ℂ) * (s ((t : ℂ) * s₀) * s₀)) =
        ∫ t in (0 : ℝ)..T, (Real.exp (-r * t ^ 2) : ℂ) * (s (-((t : ℂ) * s₀)) * s₀) := by
      have h := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ (Real.exp (-r * t ^ 2) : ℂ) * (s ((t : ℂ) * s₀) * s₀)) (a := 0) (b := T)
      simpa [neg_sq] using h.symm
    have hiR_neg : IntervalIntegrable
        (fun t : ℝ ↦ (Real.exp (-r * t ^ 2) : ℂ) * (s (-((t : ℂ) * s₀)) * s₀)) volume 0 T := by
      have hm_neg : MapsTo (fun t : ℝ ↦ -((t : ℂ) * s₀)) (Icc 0 T) (ball 0 R) := fun t ht ↦ by
        simpa using hTs₀_ball (-t) ⟨by linarith [ht.2], by linarith [ht.1, hT_pos]⟩
      have hc_neg : ContinuousOn
          (fun t : ℝ ↦ (Real.exp (-r * t ^ 2) : ℂ) * (s (-((t : ℂ) * s₀)) * s₀)) (Icc 0 T) :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).continuousOn.mul
          ((hs_anOn.continuousOn.comp
            ((Complex.continuous_ofReal.mul continuous_const).neg).continuousOn hm_neg).mul
            continuousOn_const)
      exact hc_neg.intervalIntegrable_of_Icc hT_pos.le
    rw [hneg, ← intervalIntegral.integral_add hiR_neg hiR]
    have heven : (∫ t in (0 : ℝ)..T,
        ((Real.exp (-r * t ^ 2) : ℂ) * (s (-((t : ℂ) * s₀)) * s₀) +
          (Real.exp (-r * t ^ 2) : ℂ) * (s ((t : ℂ) * s₀) * s₀))) =
        ∫ t in (0 : ℝ)..T,
          (Real.exp (-r * t ^ 2) : ℂ) * ((s ((t : ℂ) * s₀) + s (-((t : ℂ) * s₀))) * s₀) := by
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [heven]
    have hF_cont : ContinuousOn (fun η : ℝ ↦ (Real.exp (-r * η) : ℂ) *
        ((s ((Real.sqrt η : ℂ) * s₀) + s (-((Real.sqrt η : ℂ) * s₀))) * s₀)) (Icc 0 (T ^ 2)) := by
      have hm1 : MapsTo (fun η : ℝ ↦ (Real.sqrt η : ℂ) * s₀) (Icc 0 (T ^ 2)) (ball 0 R) :=
        fun η hη ↦ hTs₀_ball (Real.sqrt η)
          ⟨(neg_nonpos.mpr hT_pos.le).trans (Real.sqrt_nonneg _),
            Real.sqrt_le_iff.mpr ⟨hT_pos.le, hη.2⟩⟩
      have hm2 : MapsTo (fun η : ℝ ↦ -((Real.sqrt η : ℂ) * s₀)) (Icc 0 (T ^ 2)) (ball 0 R) :=
        fun η hη ↦ by
          have hsq : Real.sqrt η ≤ T := Real.sqrt_le_iff.mpr ⟨hT_pos.le, hη.2⟩
          simpa using hTs₀_ball (-Real.sqrt η)
            ⟨by linarith, by linarith [Real.sqrt_nonneg η, hT_pos]⟩
      exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn).mul
        (((hs_anOn.continuousOn.comp ((Complex.continuous_ofReal.comp
          Real.continuous_sqrt).mul continuous_const).continuousOn hm1).add
          (hs_anOn.continuousOn.comp (((Complex.continuous_ofReal.comp
            Real.continuous_sqrt).mul continuous_const).neg).continuousOn hm2)).mul
          continuousOn_const)
    have hsub_sq := intervalIntegral_comp_sq_complex hT_pos hF_cont
    have hlhs : (∫ t in (0 : ℝ)..T,
        (Real.exp (-r * t ^ 2) : ℂ) * ((s ((t : ℂ) * s₀) + s (-((t : ℂ) * s₀))) * s₀)) =
        ∫ t in (0 : ℝ)..T, (Real.exp (-r * t ^ 2) : ℂ) *
          ((s ((Real.sqrt (t ^ 2) : ℂ) * s₀) + s (-((Real.sqrt (t ^ 2) : ℂ) * s₀))) * s₀) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT_pos.le] at ht
      rw [Real.sqrt_sq ht.1]
    rw [hlhs, hsub_sq]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    dsimp only [Φ]
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; ring
  have hΦ_int : IntegrableOn Φ (Ioc 0 (T ^ 2)) volume := by
    have hcont_g : ContinuousOn
        (fun η : ℝ ↦ (s ((Real.sqrt η : ℂ) * s₀) + s (-((Real.sqrt η : ℂ) * s₀))) * s₀)
        (Icc 0 (T ^ 2)) := by
      have hm1 : MapsTo (fun η : ℝ ↦ (Real.sqrt η : ℂ) * s₀) (Icc 0 (T ^ 2)) (ball 0 R) :=
        fun η hη ↦ hTs₀_ball (Real.sqrt η)
          ⟨(neg_nonpos.mpr hT_pos.le).trans (Real.sqrt_nonneg _),
            (Real.sqrt_le_iff.mpr ⟨hT_pos.le, hη.2⟩)⟩
      have hm2 : MapsTo (fun η : ℝ ↦ -((Real.sqrt η : ℂ) * s₀)) (Icc 0 (T ^ 2)) (ball 0 R) :=
        fun η hη ↦ by
          have hsq : Real.sqrt η ≤ T := Real.sqrt_le_iff.mpr ⟨hT_pos.le, hη.2⟩
          simpa using hTs₀_ball (-Real.sqrt η)
            ⟨by linarith, by linarith [Real.sqrt_nonneg η, hT_pos]⟩
      exact ((hs_anOn.continuousOn.comp ((Complex.continuous_ofReal.comp
        Real.continuous_sqrt).mul continuous_const).continuousOn hm1).add
        (hs_anOn.continuousOn.comp (((Complex.continuous_ofReal.comp
          Real.continuous_sqrt).mul continuous_const).neg).continuousOn hm2)).mul continuousOn_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
    have hi : IntegrableOn (fun η : ℝ ↦ (max M 0 / 2) * η ^ (-(1 / 2 : ℝ)))
        (Ioc 0 (T ^ 2)) volume := by
      have hhi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T ^ 2)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).1
      exact hhi.const_mul _
    refine hi.mono' ?_ ?_
    · have hmeas : ContinuousOn Φ (Ioc 0 (T ^ 2)) :=
        (((continuousOn_const (c := (2 : ℝ))).mul Real.continuous_sqrt.continuousOn).inv₀
          fun x (hx : x ∈ Ioc 0 (T ^ 2)) ↦
            ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))).fun_smul
          (hcont_g.mono Ioc_subset_Icc_self)
      exact hmeas.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have hη_pos : 0 < η := hη.1
      dsimp only [Φ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        mul_inv, show (Real.sqrt η)⁻¹ = η ^ (-(1 / 2 : ℝ)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hη_pos.le]]
      have hle := (hM η (Ioc_subset_Icc_self hη)).trans (le_max_left M 0)
      calc (2⁻¹ * η ^ (-(1 / 2 : ℝ))) * _ ≤ (2⁻¹ * η ^ (-(1 / 2 : ℝ))) * max M 0 :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity)
              (Real.rpow_nonneg hη_pos.le _))
        _ = (max M 0 / 2) * η ^ (-(1 / 2 : ℝ)) := by ring
  have hwatson := Asymptotics.hasAllOrdersPoincareExpansion_laplace_interval
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (sq_pos_of_pos hT_pos) hΦ_int
    (hasAllOrders_even_sqrt_mul (hs_anOn 0 (mem_ball_self hR_pos)) s₀)
  have hmid_exp : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun n (r : ℝ) ↦ (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹)
      (fun r ↦ (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
        ∫ t in (-T)..T, cexp ((r : ℂ) * cexp (I * ψ) * c * ((t : ℂ) * s₀) ^ 2) *
          (s ((t : ℂ) * s₀) * s₀))
      (fun n ↦ saddleCoeff f g z' s_c n) := by
    rw [Asymptotics.hasAllOrdersPoincareExpansion_iff] at hwatson ⊢
    intro N
    have hN := hwatson N
    rw [Asymptotics.hasPoincareExpansion_iff] at hN ⊢
    have hpref : (fun r : ℝ ↦ ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) =O[atTop]
        (fun r : ℝ ↦ Real.sqrt r) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun r ↦ ?_⟩
      have hε_norm : ‖ε‖ = 1 := by rcases hε_sign with h | h <;> simp [h]
      have hexp1 : ‖cexp (I * (ψ : ℂ) / 2)‖ = 1 := by
        rw [show I * (ψ : ℂ) / 2 = (((ψ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hε_norm, hexp1, Complex.norm_real, one_mul, mul_one]
    have hmul := hpref.mul hN
    have hcoeff_eq : ∀ (n : ℕ) (r : ℝ), 0 < r →
        (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
          (r ^ (-(1 / 2 + 1 * (n : ℝ))) •
            (Real.Gamma (1 / 2 + 1 * (n : ℝ)) •
              ((iteratedDeriv (2 * n) s 0 / ((2 * n).factorial : ℂ)) * s₀ ^ (2 * n + 1)))) =
        (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹ • saddleCoeff f g z' s_c n := by
      intro n r hr
      have hsc_pow :
          (ε * cexp (I * ψ / 2)) * s₀ ^ (2 * n + 1) =
            (cexp (I * ψ) ^ n)⁻¹ * (Complex.I * (-1 : ℂ) ^ n * (s_c ^ (2 * n + 1))⁻¹) := by
        have hs0_pow : s₀ ^ (2 * n + 1) =
            ε * (Complex.I * (-1 : ℂ) ^ n) * cexp (-((2 * n + 1 : ℂ) * (I * ψ / 2))) *
              (s_c ^ (2 * n + 1))⁻¹ := by
          simp only [s₀, s₁, mul_pow, inv_pow, ← Complex.exp_nat_mul]
          have hεp : ε ^ (2 * n + 1) = ε := by rw [pow_succ, pow_mul, hε_sq, one_pow, one_mul]
          have hIp : Complex.I ^ (2 * n + 1) = Complex.I * (-1 : ℂ) ^ n := by
            rw [pow_succ, pow_mul, Complex.I_sq]; ring
          have hexpp : ((2 * n + 1 : ℕ) : ℂ) * (-(I * (ψ : ℂ)) / 2) =
              -((2 * n + 1 : ℂ) * (I * ψ / 2)) := by push_cast; ring
          rw [hεp, hIp, hexpp]; ring
        have hexp_phase : cexp (I * ψ / 2) * cexp (-((2 * n + 1 : ℂ) * (I * ψ / 2))) =
            (cexp (I * ψ) ^ n)⁻¹ := by
          rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_neg]
          congr 1; ring
        calc (ε * cexp (I * ψ / 2)) * s₀ ^ (2 * n + 1)
            = (ε * ε) * (cexp (I * ψ / 2) * cexp (-((2 * n + 1 : ℂ) * (I * ψ / 2)))) *
                (Complex.I * (-1 : ℂ) ^ n * (s_c ^ (2 * n + 1))⁻¹) := by rw [hs0_pow]; ring
          _ = (cexp (I * ψ) ^ n)⁻¹ * (Complex.I * (-1 : ℂ) ^ n * (s_c ^ (2 * n + 1))⁻¹) := by
              rw [show ε * ε = ε ^ 2 by ring, hε_sq, hexp_phase, one_mul]
      have hr_pow : Real.sqrt r * r ^ (-(1 / 2 + 1 * (n : ℝ))) = (r ^ n)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr, show (1 / 2 : ℝ) + -(1 / 2 + 1 * (n : ℝ)) =
          -(n : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_natCast]
      have hgam : (Real.Gamma (1 / 2 + 1 * (n : ℝ)) : ℂ) = Complex.Gamma ((n : ℂ) + 1 / 2) := by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
      have hright_inv : ∀ᶠ u in 𝓝 (0 : ℂ), morseCoord f z' (zInv u) = u :=
        Metric.eventually_nhds_iff_ball.mpr ⟨R₀, hR₀, fun u hu ↦ (hright u hu).1⟩
      have hsc_eq := saddleCoeff_eq_iteratedDeriv (g := g) (s_c := s_c) n (hf z' hz') hf1 hf2
        hzInv_0 (hzInv_anOn 0 (mem_ball_self hR₀)).continuousAt hright_inv
      rw [hsc_eq]
      simp only [smul_eq_mul, Complex.real_smul]
      dsimp only [s]
      calc (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
            (((r ^ (-(1 / 2 + 1 * (n : ℝ))) : ℝ) : ℂ) *
              (((Real.Gamma (1 / 2 + 1 * (n : ℝ)) : ℝ) : ℂ) *
                (iteratedDeriv (2 * n) (fun u ↦ g (zInv u) * deriv zInv u) 0 /
                  ((2 * n).factorial : ℂ) * s₀ ^ (2 * n + 1))))
          = (((Real.sqrt r * r ^ (-(1 / 2 + 1 * (n : ℝ))) : ℝ) : ℂ)) *
              ((ε * cexp (I * ψ / 2)) * s₀ ^ (2 * n + 1)) *
              ((Real.Gamma (1 / 2 + 1 * (n : ℝ)) : ℝ) : ℂ) *
              (iteratedDeriv (2 * n) (fun u ↦ g (zInv u) * deriv zInv u) 0 /
                ((2 * n).factorial : ℂ)) := by push_cast; ring
        _ = (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹ *
              (Complex.I * (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) *
                (s_c ^ (2 * n + 1))⁻¹ *
                (iteratedDeriv (2 * n) (fun u ↦ g (zInv u) * deriv zInv u) 0 /
                  ((2 * n).factorial : ℂ))) := by
            rw [hr_pow, hsc_pow, hgam]; push_cast; rw [mul_pow, mul_inv]; ring
    refine (hmul.congr' ?_ Filter.EventuallyEq.rfl).trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hI_mid_eq r, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact hcoeff_eq n r hr
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hexp2 : ‖cexp (I * (ψ : ℂ))‖ = 1 := by
        rw [show I * (ψ : ℂ) = ((ψ : ℂ) * I) by ring, Complex.norm_exp_ofReal_mul_I]
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, hexp2, mul_one, one_mul]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), Real.sqrt_eq_rpow, ← Real.rpow_add hr,
        show (1 / 2 : ℝ) + -(1 / 2 + (N : ℝ)) = -(N : ℝ) by ring,
        Real.rpow_neg hr.le, Real.rpow_natCast]
  have hsum := (((herr_L.add herr_R).add herr_p).sub herr_m).add hmid_exp
  refine ⟨ε, hε_sign, fun N ↦ ((hsum N).congr_left ?_).congr_coeff ?_⟩
  · filter_upwards with r
    have hs := hsplit_all r
    dsimp only at hs
    rw [show (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
        cexp (-((r : ℂ) * cexp (I * ψ)) * f z') *
        ∫ t in a..b, cexp (((r : ℂ) * cexp (I * ψ)) * f (γ t)) * g (γ t) * deriv γ t =
      (ε * (Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
        (cexp (-((r : ℂ) * cexp (I * ψ)) * f z') *
          ∫ t in a..b, cexp (((r : ℂ) * cexp (I * ψ)) * f (γ t)) * g (γ t) * deriv γ t) by ring,
      hs]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  · intro n _
    simp

/-- Real-parameter (`ψ = 0`) specialization of `saddlepoint_steepestDescent`. -/
theorem saddlepoint_steepestDescent_realScale {f g : ℂ → ℂ} {U : Set ℂ} {z' s_c : ℂ} {γ : ℝ → ℂ}
    {a t₀ b : ℝ} (hU : IsOpen U) (hz' : z' ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2)
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hγ_diff : ContDiffOn ℝ 1 γ (Icc a b)) (hγ_mem : γ '' Icc a b ⊆ U)
    (hγ_t₀ : γ t₀ = z') (hγ'_ne : deriv γ t₀ ≠ 0)
    (hmax : ∀ t ∈ Icc a b, t ≠ t₀ → (f (γ t)).re < (f z').re)
    (hdesc : (deriv (deriv f) z' * deriv γ t₀ ^ 2).re < 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ ((r : ℂ) ^ n)⁻¹)
        (fun r ↦ (ε * (Real.sqrt r : ℂ)) * cexp (-(r : ℂ) * f z') *
          ∫ t in a..b, cexp ((r : ℂ) * f (γ t)) * g (γ t) * deriv γ t)
        (fun n ↦ saddleCoeff f g z' s_c n) := by
  obtain ⟨ε, hε, hexp⟩ := saddlepoint_steepestDescent (ψ := 0) hU hz' hf hg hf1 hf2 hs_c
    hat₀ ht₀b hγ_diff hγ_mem hγ_t₀ hγ'_ne (by simpa using hmax) (by simpa using hdesc)
  refine ⟨ε, hε, fun N ↦ ?_⟩
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine (hexp N).congr (fun r ↦ ?_) (fun r ↦ by simp)
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]

/-- Existence of a square-root branch `s_c` with `s_c ^ 2 = f''(z') / 2` eliminating the sign
`ε = ±1` from `saddlepoint_steepestDescent`. -/
theorem saddlepoint_steepestDescent_exists_sqrt {f g : ℂ → ℂ} {U : Set ℂ} {z' : ℂ} {γ : ℝ → ℂ}
    {a t₀ b ψ : ℝ} (hU : IsOpen U) (hz' : z' ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hγ_diff : ContDiffOn ℝ 1 γ (Icc a b)) (hγ_mem : γ '' Icc a b ⊆ U)
    (hγ_t₀ : γ t₀ = z') (hγ'_ne : deriv γ t₀ ≠ 0)
    (hmax : ∀ t ∈ Icc a b, t ≠ t₀ →
      (cexp (I * ψ) * f (γ t)).re < (cexp (I * ψ) * f z').re)
    (hdesc : (cexp (I * ψ) * deriv (deriv f) z' * deriv γ t₀ ^ 2).re < 0) :
    ∃ s_c : ℂ, s_c ^ 2 = deriv (deriv f) z' / 2 ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop
        (fun n (r : ℝ) ↦ (((r : ℂ) * cexp (I * ψ)) ^ n)⁻¹)
        (fun r ↦ ((Real.sqrt r : ℂ) * cexp (I * ψ / 2)) *
          cexp (-((r : ℂ) * cexp (I * ψ)) * f z') *
          ∫ t in a..b, cexp (((r : ℂ) * cexp (I * ψ)) * f (γ t)) * g (γ t) * deriv γ t)
        (fun n ↦ saddleCoeff f g z' s_c n) := by
  let s_b : ℂ := cexp (Complex.log (deriv (deriv f) z' / 2) / 2)
  have hs_b : s_b ^ 2 = deriv (deriv f) z' / 2 := by
    simp only [s_b, ← Complex.exp_nat_mul]
    rw [show (2 : ℕ) * (Complex.log (deriv (deriv f) z' / 2) / 2) =
        Complex.log (deriv (deriv f) z' / 2) by push_cast; ring,
      Complex.exp_log (div_ne_zero hf2 (by norm_num))]
  obtain ⟨ε, hε, hexp⟩ := saddlepoint_steepestDescent hU hz' hf hg hf1 hf2 hs_b hat₀ ht₀b
    hγ_diff hγ_mem hγ_t₀ hγ'_ne hmax hdesc
  rcases hε with rfl | rfl
  · refine ⟨s_b, hs_b, hexp.congr_left (Filter.Eventually.of_forall fun r ↦ ?_)⟩
    simp [one_mul]
  · refine ⟨-s_b, by simp [hs_b], fun N ↦ ?_⟩
    refine (((hexp N).neg).congr_left (Filter.Eventually.of_forall fun r ↦ ?_)).congr_coeff
      fun n _ ↦ by simp [saddleCoeff_neg_sqrt]
    simp only [Pi.neg_apply, neg_mul, one_mul, neg_neg]

end Papers.arxiv_2203_13142
