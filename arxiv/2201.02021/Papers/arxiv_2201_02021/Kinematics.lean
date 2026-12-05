module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Problem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Polar Kinematics, Reachability Bound, and Polar Feasible Set

This module formalizes the reachability bound `r₀ ≤ t_f`, the straight-line equality
characterization, and the polar-frame kinematics (Section 3.3, Eqs. ,
, , and `\mathcal{F}_P`) of
Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`).

## Main declarations

* `Papers.arxiv_2201_02021.continuousOn_const_of_sin_cos_linear_eq_zero`,
  `Papers.arxiv_2201_02021.continuousOn_eq_zero_of_integral_eq_zero`: analytic helper lemmas.
* `Papers.arxiv_2201_02021.dist_le_time_of_isFeasibleControl`,
  `Papers.arxiv_2201_02021.straight_line_of_feasible_eq`: reachability `r₀ ≤ t_f` and
  collinear straight-line rigidity at `r₀ = t_f`.
* `Papers.arxiv_2201_02021.polarRadius`, `Papers.arxiv_2201_02021.cosLookAngle`,
  `Papers.arxiv_2201_02021.sinLookAngle`, `Papers.arxiv_2201_02021.lookAngle`,
  `Papers.arxiv_2201_02021.signedLookAngle`: polar range and look angle (`σ = π + λ - θ`).
* `Papers.arxiv_2201_02021.polarRadius_hasDerivAt`,
  `Papers.arxiv_2201_02021.lookAngle_hasDerivAt`,
  `Papers.arxiv_2201_02021.signedLookAngle_hasDerivAt`: Eq. ODE.
* `Papers.arxiv_2201_02021.eq_sigma_t_sign_discrepancy`: counterexample witnessing the omitted
  minus sign in Eq..
* `Papers.arxiv_2201_02021.IsPolarFeasible`: repaired polar feasible set `\mathcal{F}_P`.

## Source correspondence

* `main.tex`:
  * Eqs.,,:
    `polarRadius`, `cosLookAngle`, `sinLookAngle`, `lookAngle`, `signedLookAngle`,
    `polarRadius_hasDerivAt`, `lookAngle_hasDerivAt`, `eq_sigma_t_sign_discrepancy`.
  * Polar feasible set `\mathcal{F}_P` (line 365): `IsPolarFeasible`.

## Formalization Notes

* Eq. (line 355) and its repetition in the proof of Lemma 4 (line 930) omit
  the leading minus sign: with `σ = π + λ - θ`, `cos σ = -(x cos θ + y sin θ) / √(x² + y²)`,
  consistent with `r' = -cos σ` in Eq..
* The set comprehension `\mathcal{F}_P = {(r_c, σ_c, t_g) | r_c > 0, σ_c ∈ [0, π], t_g > 0}`
  (line 365) omits `r_c ≤ t_g` (and `r_c = t_g → σ_c = 0`), as proved in
  `dist_le_time_of_isFeasibleControl` and `straight_line_of_feasible_eq`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Analytic Helpers for Constant Headings and Nonnegative Integrals -/

private lemma cos_one_ne_one : Real.cos 1 ≠ 1 := by
  intro h
  rw [Real.cos_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk_ne : k ≠ 0 := by rintro rfl; norm_num at hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  have hpi : (2 : ℝ) * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  rw [hk, abs_one] at hpi
  linarith [Real.two_le_pi]

/-- If `θ` is continuous on `[a, b]` (`a ≤ b`) and `c₁ sin(θ t) - c₂ cos(θ t) = 0` on `[a, b]`
with `(c₁, c₂) ≠ (0, 0)`, then `θ` is constant on `[a, b]`. -/
theorem continuousOn_const_of_sin_cos_linear_eq_zero {a b c₁ c₂ : ℝ} (hab : a ≤ b)
    (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (heq : ∀ t ∈ Icc a b, c₁ * Real.sin (θ t) - c₂ * Real.cos (θ t) = 0) :
    ∀ t ∈ Icc a b, θ t = θ a := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hcross (t : ℝ) (ht : t ∈ Icc a b) : Real.sin (θ t - θ a) = 0 := by
    have ht0 := heq t ht
    have ha0 := heq a ha
    have hdet : c₁ * (Real.sin (θ t) * Real.cos (θ a) - Real.cos (θ t) * Real.sin (θ a)) = 0 := by
      linear_combination Real.cos (θ a) * ht0 - Real.cos (θ t) * ha0
    have hdet2 :
        c₂ * (Real.sin (θ t) * Real.cos (θ a) - Real.cos (θ t) * Real.sin (θ a)) = 0 := by
      linear_combination Real.sin (θ a) * ht0 - Real.sin (θ t) * ha0
    rw [Real.sin_sub]
    rcases eq_or_ne c₁ 0 with rfl | hc1
    · have hc2 : c₂ ≠ 0 := by intro h; rw [h] at hc; simp at hc
      exact (mul_eq_zero.mp hdet2).resolve_left hc2
    · exact (mul_eq_zero.mp hdet).resolve_left hc1
  let g : ℝ → ℝ := fun t ↦ Real.cos (θ t - θ a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    Real.continuous_cos.comp_continuousOn (hθ.sub continuousOn_const)
  have hg_one : ∀ t ∈ Icc a b, g t = 1 := by
    intro t ht
    have hsq : g t ^ 2 = 1 := by
      have hs := hcross t ht
      have hcs := Real.cos_sq_add_sin_sq (θ t - θ a)
      simp only [g, hs, zero_pow two_ne_zero, add_zero] at hcs ⊢
      exact hcs
    have hsq_eq : g t = 1 ∨ g t = -1 := sq_eq_one_iff.mp hsq
    by_contra hne
    have hneg : g t = -1 := hsq_eq.resolve_left hne
    have h0_mem : (0 : ℝ) ∈ Icc (g t) (g a) := by simp [g, hneg]
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht.1
      (hg_cont.mono (Icc_subset_Icc_right ht.2)) h0_mem
    have hs_mem : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hs1 : g s ^ 2 = 1 := by
      have hss := hcross s hs_mem
      have hcs := Real.cos_sq_add_sin_sq (θ s - θ a)
      simp only [g, hss, zero_pow two_ne_zero, add_zero] at hcs ⊢
      exact hcs
    rw [hgs] at hs1
    norm_num at hs1
  have hgap : ∀ t ∈ Icc a b, |θ t - θ a| < 1 := by
    intro t ht
    by_contra! hge
    have hpi : ∃ s ∈ Icc a t, |θ s - θ a| = 1 := by
      rcases le_total (θ a) (θ t) with hle | hle
      · have h1 : (1 : ℝ) ∈ Icc (θ a - θ a) (θ t - θ a) := by
          rw [sub_self]
          exact ⟨zero_le_one, by linarith [abs_of_nonneg (sub_nonneg.mpr hle)]⟩
        obtain ⟨s, hs, hval⟩ := intermediate_value_Icc ht.1
          ((hθ.sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)) h1
        exact ⟨s, hs, by change θ s - θ a = 1 at hval; rw [hval, abs_one]⟩
      · have h1 : (-1 : ℝ) ∈ Icc (θ t - θ a) (θ a - θ a) := by
          rw [sub_self]
          exact ⟨by linarith [abs_of_nonpos (sub_nonpos.mpr hle)], by norm_num⟩
        obtain ⟨s, hs, hval⟩ := intermediate_value_Icc' ht.1
          ((hθ.sub continuousOn_const).mono (Icc_subset_Icc_right ht.2)) h1
        exact ⟨s, hs, by change θ s - θ a = -1 at hval; rw [hval, abs_neg, abs_one]⟩
    obtain ⟨s, hs, hs1⟩ := hpi
    have hcos1 := hg_one s ⟨hs.1, hs.2.trans ht.2⟩
    simp only [g] at hcos1
    rcases abs_eq zero_le_one |>.mp hs1 with h | h
    · rw [h] at hcos1; exact cos_one_ne_one hcos1
    · rw [h, Real.cos_neg] at hcos1; exact cos_one_ne_one hcos1
  intro t ht
  have hcos1 := hg_one t ht
  simp only [g] at hcos1
  rw [Real.cos_eq_one_iff] at hcos1
  obtain ⟨k, hk⟩ := hcos1
  have hlt := hgap t ht
  have hk0 : k = 0 := by
    by_contra hkne
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hpi : (2 : ℝ) * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
    rw [hk] at hpi
    linarith [Real.two_le_pi]
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- If a nonnegative continuous function `g` on `[0, t_f]` has `∫₀^{t_f} g = 0`, then
`g = 0` everywhere on `[0, t_f]`. -/
theorem continuousOn_eq_zero_of_integral_eq_zero {t_f : ℝ} (htf : 0 < t_f)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 t_f)) (hg_nn : ∀ t ∈ Icc 0 t_f, 0 ≤ g t)
    (hg_int : ∫ t in (0 : ℝ)..t_f, g t = 0) :
    ∀ t ∈ Icc 0 t_f, g t = 0 := by
  have hint : IntegrableOn g (Ioc 0 t_f) :=
    (hg_cont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hae0 : ∀ᵐ t ∂volume.restrict (Ioc 0 t_f), g t = 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t_f)] g := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht ↦ hg_nn t (Ioc_subset_Icc_self ht)
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae htf.le hnn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htf.le).mpr hint)).mp hg_int
  have hoo : ∀ t ∈ Ioo 0 t_f, g t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t (Ioo_subset_Icc_self ht)) (Ne.symm hne)
    have hca : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨δ₁, hδ₁, hs1⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
    obtain ⟨δ₂, hδ₂, hs2⟩ := Metric.mem_nhds_iff.mp (hca.eventually (Ioi_mem_nhds hpos))
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hball : ∀ s ∈ Metric.ball t δ, s ∈ Ioc 0 t_f ∧ g s ≠ 0 := fun s hs ↦
      ⟨Ioo_subset_Ioc_self (hs1 ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _))),
        (hs2 ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _))).ne'⟩
    have hnull_res : (volume.restrict (Ioc 0 t_f)) (Metric.ball t δ) = 0 := by
      have h0 : (volume.restrict (Ioc 0 t_f)) {s | g s ≠ 0} = 0 := by
        rw [← ae_iff]; exact hae0
      exact measure_mono_null (fun s hs ↦ (hball s hs).2) h0
    have hle_vol : volume (Metric.ball t δ) = 0 := by
      rw [Measure.restrict_apply measurableSet_ball,
        inter_eq_left.mpr (fun s hs ↦ (hball s hs).1)] at hnull_res
      exact hnull_res
    exact (Metric.measure_ball_pos volume t hδ).ne' hle_vol
  intro t ht
  by_cases h0 : t = 0
  · subst h0
    by_contra hne
    have hpos : 0 < g 0 := lt_of_le_of_ne (hg_nn 0 (left_mem_Icc.mpr htf.le)) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hg_cont 0 (left_mem_Icc.mpr htf.le)) (g 0 / 2) (half_pos hpos)
    let s := min (δ / 2) (t_f / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos htf)
    have hs_Ioo : s ∈ Ioo 0 t_f := ⟨hs_pos, (min_le_right _ _).trans_lt (half_lt_self htf)⟩
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hgs := hball (Ioo_subset_Icc_self hs_Ioo) hs_dist
    rw [hoo s hs_Ioo, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hgs
    linarith
  · by_cases hf : t = t_f
    · rw [hf]
      by_contra hne
      have hpos : 0 < g t_f := lt_of_le_of_ne (hg_nn t_f (right_mem_Icc.mpr htf.le)) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hg_cont t_f (right_mem_Icc.mpr htf.le)) (g t_f / 2) (half_pos hpos)
      let d := min (δ / 2) (t_f / 2)
      have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos htf)
      have hs_Ioo : t_f - d ∈ Ioo 0 t_f :=
        ⟨by linarith [min_le_right (δ / 2) (t_f / 2)], sub_lt_self t_f hd_pos⟩
      have hs_dist : dist (t_f - d) t_f < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hgs := hball (Ioo_subset_Icc_self hs_Ioo) hs_dist
      rw [hoo (t_f - d) hs_Ioo, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hgs
      linarith
    · exact hoo t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hf⟩

/-! ### Reachability Bound (`r₀ ≤ t_f`) and Straight-Line Characterization -/

/-- Necessary reachability bound: any feasible control steering `(x₀, y₀)` to `(0, 0)` in time
`t_f` satisfies `√(x₀ ^ 2 + y₀ ^ 2) ≤ t_f`. -/
theorem dist_le_time_of_isFeasibleControl {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleControl t_f x₀ y₀ θ₀ u) :
    Real.sqrt (x₀ ^ 2 + y₀ ^ 2) ≤ t_f := by
  have htf := hu.pos
  have hx : x₀ = -∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) := by
    linarith [hu.posX, posXOf_def x₀ θ₀ u t_f]
  have hy : y₀ = -∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u s) := by
    linarith [hu.posY, posYOf_def y₀ θ₀ u t_f]
  have hc_cont : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu.l2)
  have hs_cont : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu.l2)
  have hcs (c s_ang : ℝ) :
      c * (-x₀) + s_ang * (-y₀) =
        ∫ s in (0 : ℝ)..t_f,
          c * Real.cos (headingOf θ₀ u s) + s_ang * Real.sin (headingOf θ₀ u s) := by
    rw [hx, hy, neg_neg, neg_neg,
      intervalIntegral.integral_add
        ((hc_cont.intervalIntegrable_of_Icc htf.le).const_mul c)
        ((hs_cont.intervalIntegrable_of_Icc htf.le).const_mul s_ang),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  change r₀ ≤ t_f
  rcases eq_or_ne r₀ 0 with hr0 | hr0
  · rw [hr0]; exact htf.le
  · have hlin := hcs (-x₀ / r₀) (-y₀ / r₀)
    have hleft : (-x₀ / r₀) * (-x₀) + (-y₀ / r₀) * (-y₀) = r₀ := by
      have hrr : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr0]
      linarith
    have hle : ∫ s in (0 : ℝ)..t_f,
          (-x₀ / r₀) * Real.cos (headingOf θ₀ u s) +
            (-y₀ / r₀) * Real.sin (headingOf θ₀ u s) ≤
        ∫ _ in (0 : ℝ)..t_f, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on htf.le
        (((hc_cont.intervalIntegrable_of_Icc htf.le).const_mul _).add
          ((hs_cont.intervalIntegrable_of_Icc htf.le).const_mul _))
        intervalIntegrable_const fun s _ ↦ ?_
      have hrr : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt (by positivity)
      have hsq : (-x₀ / r₀) ^ 2 + (-y₀ / r₀) ^ 2 = 1 := by
        field_simp [hr0]; linarith
      have hb : ((-x₀ / r₀) * Real.cos (headingOf θ₀ u s) +
            (-y₀ / r₀) * Real.sin (headingOf θ₀ u s)) ^ 2 ≤ 1 := by
        have hcs_sq := Real.cos_sq_add_sin_sq (headingOf θ₀ u s)
        nlinarith [sq_nonneg ((-x₀ / r₀) * Real.sin (headingOf θ₀ u s) -
          (-y₀ / r₀) * Real.cos (headingOf θ₀ u s))]
      nlinarith [sq_nonneg (((-x₀ / r₀) * Real.cos (headingOf θ₀ u s) +
        (-y₀ / r₀) * Real.sin (headingOf θ₀ u s)) - 1)]
    have hrhs : ∫ _ in (0 : ℝ)..t_f, (1 : ℝ) = t_f := by simp
    linarith

/-- If `√(x₀ ^ 2 + y₀ ^ 2) = t_f` (`0 < t_f`), any feasible control must vanish a.e. (`u =ᵐ 0`)
and the initial state must satisfy `(x₀, y₀) = (-t_f cos θ₀, -t_f sin θ₀)`. -/
theorem straight_line_of_feasible_eq {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleControl t_f x₀ y₀ θ₀ u)
    (heq : Real.sqrt (x₀ ^ 2 + y₀ ^ 2) = t_f) :
    u =ᵐ[volume.restrict (Icc 0 t_f)] 0 ∧
      x₀ = -t_f * Real.cos θ₀ ∧ y₀ = -t_f * Real.sin θ₀ := by
  have htf := hu.pos
  have ht_pos : 0 < t_f := htf
  have hx : x₀ = -∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) := by
    linarith [hu.posX, posXOf_def x₀ θ₀ u t_f]
  have hy : y₀ = -∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u s) := by
    linarith [hu.posY, posYOf_def y₀ θ₀ u t_f]
  have hθ_cont : ContinuousOn (headingOf θ₀ u) (Icc 0 t_f) :=
    continuousOn_headingOf htf.le θ₀ hu.l2
  have hc_cont : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn hθ_cont
  have hs_cont : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn hθ_cont
  let a := -x₀ / t_f
  let b := -y₀ / t_f
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hsq : x₀ ^ 2 + y₀ ^ 2 = t_f ^ 2 := by
      calc x₀ ^ 2 + y₀ ^ 2 = (Real.sqrt (x₀ ^ 2 + y₀ ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ = t_f ^ 2 := by rw [heq]
    simp only [a, b]
    field_simp [ht_pos.ne']
    linarith
  let g : ℝ → ℝ := fun s ↦ 1 - (a * Real.cos (headingOf θ₀ u s) + b * Real.sin (headingOf θ₀ u s))
  have hg_cont : ContinuousOn g (Icc 0 t_f) :=
    continuousOn_const.sub ((continuousOn_const.mul hc_cont).add (continuousOn_const.mul hs_cont))
  have hg_nn : ∀ s ∈ Icc 0 t_f, 0 ≤ g s := fun s _ ↦ by
    have h1 : (a * Real.cos (headingOf θ₀ u s) + b * Real.sin (headingOf θ₀ u s)) ^ 2 ≤ 1 := by
      have hcs := Real.cos_sq_add_sin_sq (headingOf θ₀ u s)
      nlinarith [sq_nonneg (a * Real.sin (headingOf θ₀ u s) - b * Real.cos (headingOf θ₀ u s))]
    simp only [g]
    nlinarith [sq_nonneg (1 - (a * Real.cos (headingOf θ₀ u s) + b * Real.sin (headingOf θ₀ u s)))]
  have hg_int : ∫ s in (0 : ℝ)..t_f, g s = 0 := by
    have hint1 : IntervalIntegrable
        (fun s ↦ a * Real.cos (headingOf θ₀ u s) + b * Real.sin (headingOf θ₀ u s)) volume 0 t_f :=
      ((hc_cont.intervalIntegrable_of_Icc htf.le).const_mul a).add
        ((hs_cont.intervalIntegrable_of_Icc htf.le).const_mul b)
    rw [show g = fun s ↦ 1 - (a * Real.cos (headingOf θ₀ u s) + b * Real.sin (headingOf θ₀ u s))
      from rfl, intervalIntegral.integral_sub intervalIntegrable_const hint1,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_add
        ((hc_cont.intervalIntegrable_of_Icc htf.le).const_mul a)
        ((hs_cont.intervalIntegrable_of_Icc htf.le).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hx' : ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) = -x₀ := by linarith
    have hy' : ∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u s) = -y₀ := by linarith
    rw [hx', hy']
    have hsq : x₀ ^ 2 + y₀ ^ 2 = t_f ^ 2 := by
      calc x₀ ^ 2 + y₀ ^ 2 = (Real.sqrt (x₀ ^ 2 + y₀ ^ 2)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ = t_f ^ 2 := by rw [heq]
    simp only [a, b]
    field_simp [ht_pos.ne']
    linarith
  have hg_zero : ∀ s ∈ Icc 0 t_f, g s = 0 :=
    continuousOn_eq_zero_of_integral_eq_zero ht_pos hg_cont hg_nn hg_int
  have hcol : ∀ s ∈ Icc 0 t_f,
      a * Real.sin (headingOf θ₀ u s) - b * Real.cos (headingOf θ₀ u s) = 0 := by
    intro s hs
    have hgs := hg_zero s hs
    simp only [g] at hgs
    have hcs := Real.cos_sq_add_sin_sq (headingOf θ₀ u s)
    nlinarith [sq_nonneg (a * Real.sin (headingOf θ₀ u s) - b * Real.cos (headingOf θ₀ u s))]
  have hθ_const := continuousOn_const_of_sin_cos_linear_eq_zero htf.le
    (by rw [hab]; exact one_ne_zero) hθ_cont hcol
  have hθ_eq0 : ∀ s ∈ Icc 0 t_f, headingOf θ₀ u s = θ₀ := fun s hs ↦ by
    simpa [headingOf_zero] using hθ_const s hs
  have hu0 := ae_zero_of_headingOf_eq_const htf.le hu.l2 hθ_eq0
  have hx_eq : x₀ = -t_f * Real.cos θ₀ := by
    have hcongr : ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) =
        ∫ _ in (0 : ℝ)..t_f, Real.cos θ₀ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htf.le] at hs; rw [hθ_eq0 s hs]
    rw [hx, hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hy_eq : y₀ = -t_f * Real.sin θ₀ := by
    have hcongr : ∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u s) =
        ∫ _ in (0 : ℝ)..t_f, Real.sin θ₀ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htf.le] at hs; rw [hθ_eq0 s hs]
    rw [hy, hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  exact ⟨hu0, hx_eq, hy_eq⟩

/-! ### Polar Kinematics -/

/-- Euclidean distance `r = √(x² + y²)` from the interceptor to the target at `(0, 0)`. -/
noncomputable def polarRadius (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2)

/-- Cosine of the look angle `cos σ = -(x cos θ + y sin θ) / √(x² + y²)`. -/
noncomputable def cosLookAngle (x y θ : ℝ) : ℝ :=
  -(x * Real.cos θ + y * Real.sin θ) / polarRadius x y

/-- Signed sine of the look angle `sin σ = (x sin θ - y cos θ) / √(x² + y²)`. -/
noncomputable def sinLookAngle (x y θ : ℝ) : ℝ :=
  (x * Real.sin θ - y * Real.cos θ) / polarRadius x y

/-- Unsigned look angle `σ = arccos(cosLookAngle x y θ) ∈ [0, π]`. -/
noncomputable def lookAngle (x y θ : ℝ) : ℝ :=
  Real.arccos (cosLookAngle x y θ)

/-- Signed look angle in `[-π, π]` whose sign matches `sinLookAngle x y θ`. -/
noncomputable def signedLookAngle (x y θ : ℝ) : ℝ :=
  if 0 ≤ sinLookAngle x y θ then lookAngle x y θ else -lookAngle x y θ

lemma polarRadius_def (x y : ℝ) : polarRadius x y = Real.sqrt (x ^ 2 + y ^ 2) := by rfl

lemma cosLookAngle_def (x y θ : ℝ) :
    cosLookAngle x y θ = -(x * Real.cos θ + y * Real.sin θ) / polarRadius x y := by rfl

lemma sinLookAngle_def (x y θ : ℝ) :
    sinLookAngle x y θ = (x * Real.sin θ - y * Real.cos θ) / polarRadius x y := by rfl

lemma lookAngle_def (x y θ : ℝ) :
    lookAngle x y θ = Real.arccos (cosLookAngle x y θ) := by rfl

lemma signedLookAngle_def (x y θ : ℝ) :
    signedLookAngle x y θ =
      if 0 ≤ sinLookAngle x y θ then lookAngle x y θ else -lookAngle x y θ := by rfl

lemma polarRadius_nonneg (x y : ℝ) : 0 ≤ polarRadius x y :=
  Real.sqrt_nonneg _

lemma polarRadius_pos_iff (x y : ℝ) : 0 < polarRadius x y ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [polarRadius, Real.sqrt_pos]
  constructor
  · intro h
    by_contra! h0
    simp [h0.1, h0.2] at h
  · intro h
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)

lemma polarRadius_sq (x y : ℝ) : polarRadius x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cosLookAngle_sq_add_sinLookAngle_sq {x y : ℝ} (h : polarRadius x y ≠ 0) (θ : ℝ) :
    cosLookAngle x y θ ^ 2 + sinLookAngle x y θ ^ 2 = 1 := by
  simp only [cosLookAngle, sinLookAngle]
  have hsq : polarRadius x y ^ 2 = x ^ 2 + y ^ 2 := polarRadius_sq x y
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [h]
  calc (x * Real.cos θ + y * Real.sin θ) ^ 2 + (x * Real.sin θ - Real.cos θ * y) ^ 2
      = (x ^ 2 + y ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = polarRadius x y ^ 2 := by rw [hcs, mul_one, hsq]

lemma abs_cosLookAngle_le_one (x y θ : ℝ) : |cosLookAngle x y θ| ≤ 1 := by
  rcases eq_or_ne (polarRadius x y) 0 with hr | hr
  · simp [cosLookAngle, hr]
  · have hsq := cosLookAngle_sq_add_sinLookAngle_sq hr θ
    have hle : cosLookAngle x y θ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (sinLookAngle x y θ)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle zero_le_one)

lemma cos_lookAngle {x y θ : ℝ} (_h : polarRadius x y ≠ 0) :
    Real.cos (lookAngle x y θ) = cosLookAngle x y θ := by
  have hb := abs_le.mp (abs_cosLookAngle_le_one x y θ)
  exact Real.cos_arccos hb.1 hb.2

lemma sin_lookAngle_nonneg (x y θ : ℝ) : 0 ≤ Real.sin (lookAngle x y θ) :=
  Real.sin_arccos _ ▸ Real.sqrt_nonneg _

lemma sin_lookAngle_eq_abs {x y θ : ℝ} (h : polarRadius x y ≠ 0) :
    Real.sin (lookAngle x y θ) = |sinLookAngle x y θ| := by
  rw [lookAngle, Real.sin_arccos, ← Real.sqrt_sq (abs_nonneg (sinLookAngle x y θ))]
  congr 1
  have hsq := cosLookAngle_sq_add_sinLookAngle_sq h θ
  rw [sq_abs]
  linarith

lemma lookAngle_mem_Icc (x y θ : ℝ) : lookAngle x y θ ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma signedLookAngle_mem_Icc (x y θ : ℝ) : signedLookAngle x y θ ∈ Icc (-Real.pi) Real.pi := by
  have h := lookAngle_mem_Icc x y θ
  dsimp only [signedLookAngle]
  split_ifs <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

lemma cos_signedLookAngle {x y θ : ℝ} (h : polarRadius x y ≠ 0) :
    Real.cos (signedLookAngle x y θ) = cosLookAngle x y θ := by
  dsimp only [signedLookAngle]
  split_ifs
  · exact cos_lookAngle h
  · rw [Real.cos_neg]; exact cos_lookAngle h

lemma sin_signedLookAngle {x y θ : ℝ} (h : polarRadius x y ≠ 0) :
    Real.sin (signedLookAngle x y θ) = sinLookAngle x y θ := by
  dsimp only [signedLookAngle]
  split_ifs with hsin
  · rw [sin_lookAngle_eq_abs h, abs_of_nonneg hsin]
  · rw [Real.sin_neg, sin_lookAngle_eq_abs h, abs_of_neg (lt_of_not_ge hsin), neg_neg]

/-- First equation of Eq.: `r'(t) = -cos σ(t)` whenever `r(t) > 0`. -/
theorem polarRadius_hasDerivAt {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f) {u : ℝ → ℝ}
    (hu : IsL2Control t_f u) {t : ℝ} (ht : t ∈ Ioo 0 t_f)
    (hr : 0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)) :
    HasDerivAt (fun s ↦ polarRadius (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s))
      (-cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) t := by
  have hdx := posXOf_hasDerivAt htf x₀ θ₀ hu ht
  have hdy := posYOf_hasDerivAt htf y₀ θ₀ hu ht
  have hsum : HasDerivAt (fun s ↦ posXOf x₀ θ₀ u s ^ 2 + posYOf y₀ θ₀ u s ^ 2)
      (2 * posXOf x₀ θ₀ u t * Real.cos (headingOf θ₀ u t) +
        2 * posYOf y₀ θ₀ u t * Real.sin (headingOf θ₀ u t)) t :=
    ((hdx.pow 2).add (hdy.pow 2)).congr_deriv (by ring)
  have hpos : posXOf x₀ θ₀ u t ^ 2 + posYOf y₀ θ₀ u t ^ 2 ≠ 0 := by
    have := polarRadius_sq (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)
    nlinarith
  have hsqrt := hsum.sqrt hpos
  refine hsqrt.congr_deriv ?_
  simp only [cosLookAngle, polarRadius]
  field_simp [hr.ne']

/-- Second equation of Eq.: `σ'(t) = sin σ(t) / r(t) - u(t)` at any
interior time where `u` is continuous, `r(t) > 0`, and `sinLookAngle > 0` (`σ ∈ (0, π)`). -/
theorem lookAngle_hasDerivAt {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 t_f)) {t : ℝ} (ht : t ∈ Ioo 0 t_f)
    (hr : 0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t))
    (hsig : 0 < sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) :
    HasDerivAt (fun s ↦ lookAngle (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s) (headingOf θ₀ u s))
      (sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) /
        polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) - u t) t := by
  have huL2 := isL2Control_of_continuousOn hu
  have hdx := posXOf_hasDerivAt htf x₀ θ₀ huL2 ht
  have hdy := posYOf_hasDerivAt htf y₀ θ₀ huL2 ht
  have hdθ := headingOf_hasDerivAt_of_continuousOn htf θ₀ hu ht
  have hdr := polarRadius_hasDerivAt htf huL2 ht hr
  let x := posXOf x₀ θ₀ u
  let y := posYOf y₀ θ₀ u
  let θ := headingOf θ₀ u
  let r := fun s ↦ polarRadius (x s) (y s)
  have hnum : HasDerivAt (fun s ↦ -(x s * Real.cos (θ s) + y s * Real.sin (θ s)))
      (-(Real.cos (θ t) * Real.cos (θ t) + x t * (-Real.sin (θ t) * u t) +
        (Real.sin (θ t) * Real.sin (θ t) + y t * (Real.cos (θ t) * u t)))) t := by
    have h1 := hdx.mul hdθ.cos
    have h2 := hdy.mul hdθ.sin
    exact (h1.add h2).neg
  have hc_deriv : HasDerivAt (fun s ↦ cosLookAngle (x s) (y s) (θ s))
      ((-((Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) -
          (x t * Real.sin (θ t) - y t * Real.cos (θ t)) * u t) * r t -
        -(x t * Real.cos (θ t) + y t * Real.sin (θ t)) *
          (-cosLookAngle (x t) (y t) (θ t))) / (r t) ^ 2) t :=
    (hnum.div hdr hr.ne').congr_deriv (by ring)
  have hlt1 : cosLookAngle (x t) (y t) (θ t) < 1 := by
    have hsq := cosLookAngle_sq_add_sinLookAngle_sq hr.ne' (θ t)
    have hsq_pos : 0 < sinLookAngle (x t) (y t) (θ t) ^ 2 := sq_pos_of_pos hsig
    nlinarith [abs_cosLookAngle_le_one (x t) (y t) (θ t)]
  have hgt_neg1 : -1 < cosLookAngle (x t) (y t) (θ t) := by
    have hsq := cosLookAngle_sq_add_sinLookAngle_sq hr.ne' (θ t)
    have hsq_pos : 0 < sinLookAngle (x t) (y t) (θ t) ^ 2 := sq_pos_of_pos hsig
    nlinarith [abs_cosLookAngle_le_one (x t) (y t) (θ t)]
  have harccos := (Real.hasDerivAt_arccos hgt_neg1.ne' hlt1.ne).comp t hc_deriv
  refine harccos.congr_deriv ?_
  have h1m : 1 - cosLookAngle (x t) (y t) (θ t) ^ 2 =
      sinLookAngle (x t) (y t) (θ t) ^ 2 := by
    linarith [cosLookAngle_sq_add_sinLookAngle_sq hr.ne' (θ t)]
  rw [h1m, Real.sqrt_sq hsig.le]
  have hcs := Real.cos_sq_add_sin_sq (headingOf θ₀ u t)
  have hrr : polarRadius (x t) (y t) ^ 2 = x t ^ 2 + y t ^ 2 := polarRadius_sq (x t) (y t)
  dsimp only [x, y, θ, r] at hsig hrr ⊢
  simp only [cosLookAngle, sinLookAngle] at hsig ⊢
  have hsig_num : posXOf x₀ θ₀ u t * Real.sin (headingOf θ₀ u t) -
      posYOf y₀ θ₀ u t * Real.cos (headingOf θ₀ u t) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hsig
    exact lt_irrefl 0 hsig
  field_simp [hr.ne', hsig_num]
  rw [hrr]
  ring

/-- On the open region where `sinLookAngle > 0`, `signedLookAngle` agrees with `lookAngle` and
satisfies Eq.. -/
theorem signedLookAngle_hasDerivAt_of_pos {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 t_f)) {t : ℝ} (ht : t ∈ Ioo 0 t_f)
    (hr : 0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t))
    (hsig : 0 < sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) :
    HasDerivAt
      (fun s ↦ signedLookAngle (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s) (headingOf θ₀ u s))
      (sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) /
        polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) - u t) t := by
  have hL2 := isL2Control_of_continuousOn hu
  have hx := (continuousOn_posXOf htf.le x₀ θ₀ hL2).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hy := (continuousOn_posYOf htf.le y₀ θ₀ hL2).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hθ := (continuousOn_headingOf htf.le θ₀ hL2).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hr_cont : ContinuousAt
      (fun s ↦ polarRadius (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s)) t :=
    ContinuousAt.sqrt ((hx.pow 2).add (hy.pow 2))
  have hs_cont : ContinuousAt
      (fun s ↦ sinLookAngle (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s) (headingOf θ₀ u s)) t :=
    ((hx.mul (Real.continuous_sin.continuousAt.comp hθ)).sub
      (hy.mul (Real.continuous_cos.continuousAt.comp hθ))).div hr_cont hr.ne'
  have hev : ∀ᶠ s in 𝓝 t,
      signedLookAngle (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s) (headingOf θ₀ u s) =
        lookAngle (posXOf x₀ θ₀ u s) (posYOf y₀ θ₀ u s) (headingOf θ₀ u s) := by
    filter_upwards [hs_cont.eventually (Ioi_mem_nhds hsig)] with s hs
    simp [signedLookAngle, hs.le]
  exact (lookAngle_hasDerivAt htf hu ht hr hsig).congr_of_eventuallyEq hev

/-- Verification of Eq. sign discrepancy: if
`x(t) = t - 1, y(t) = 0, θ(t) = 0` (`r(t) = 1 - t` approaching `(0, 0)` along the straight line),
then `r'(1/2) = -1` per Eq., whereas the unsigned formula
`+(x cos θ + y sin θ) / √(x² + y²)` in line 355 gives `-1` rather than `+1 = cos 0`. -/
theorem eq_sigma_t_sign_discrepancy :
    let t := (1 / 2 : ℝ)
    let x := t - 1
    let y := (0 : ℝ)
    let θ := (0 : ℝ)
    (x * Real.cos θ + y * Real.sin θ) / Real.sqrt (x ^ 2 + y ^ 2) = -1 ∧
      cosLookAngle x y θ = 1 := by
  simp only [cosLookAngle, polarRadius, Real.cos_zero, Real.sin_zero]
  rw [show (1 / 2 - 1 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Repaired Polar Feasible Set `\mathcal{F}_P` -/

/-- Repaired polar feasible set `\mathcal{F}_P` (line 365): adds the necessary reachability bound
`r_c ≤ t_g` and collinear equality boundary `r_c = t_g → σ_c = 0`. -/
def IsPolarFeasible (r_c σ_c t_g : ℝ) : Prop :=
  0 < r_c ∧ σ_c ∈ Icc 0 Real.pi ∧ 0 < t_g ∧ r_c ≤ t_g ∧ (r_c = t_g → σ_c = 0)

lemma isPolarFeasible_def (r_c σ_c t_g : ℝ) :
    IsPolarFeasible r_c σ_c t_g =
      (0 < r_c ∧ σ_c ∈ Icc 0 Real.pi ∧ 0 < t_g ∧ r_c ≤ t_g ∧ (r_c = t_g → σ_c = 0)) := by rfl

@[simp, grind =]
lemma isPolarFeasible_iff (r_c σ_c t_g : ℝ) :
    IsPolarFeasible r_c σ_c t_g ↔
      0 < r_c ∧ σ_c ∈ Icc 0 Real.pi ∧ 0 < t_g ∧ r_c ≤ t_g ∧ (r_c = t_g → σ_c = 0) :=
  by exact Iff.rfl

theorem IsPolarFeasible.r_pos {r_c σ_c t_g : ℝ} (h : IsPolarFeasible r_c σ_c t_g) : 0 < r_c :=
  h.1

theorem IsPolarFeasible.sigma_mem {r_c σ_c t_g : ℝ} (h : IsPolarFeasible r_c σ_c t_g) :
    σ_c ∈ Icc 0 Real.pi := h.2.1

theorem IsPolarFeasible.tg_pos {r_c σ_c t_g : ℝ} (h : IsPolarFeasible r_c σ_c t_g) : 0 < t_g :=
  h.2.2.1

theorem IsPolarFeasible.r_le {r_c σ_c t_g : ℝ} (h : IsPolarFeasible r_c σ_c t_g) : r_c ≤ t_g :=
  h.2.2.2.1

theorem IsPolarFeasible.sigma_eq_zero_of_eq {r_c σ_c t_g : ℝ}
    (h : IsPolarFeasible r_c σ_c t_g) (heq : r_c = t_g) : σ_c = 0 :=
  h.2.2.2.2 heq

/-- Any feasible Problem 1 trajectory starting at positive range `r₀ > 0` lies in the repaired
polar feasible set `IsPolarFeasible`. -/
theorem isPolarFeasible_of_isFeasibleControl {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleControl t_f x₀ y₀ θ₀ u) (hr : 0 < polarRadius x₀ y₀) :
    IsPolarFeasible (polarRadius x₀ y₀) (lookAngle x₀ y₀ θ₀) t_f := by
  refine ⟨hr, lookAngle_mem_Icc x₀ y₀ θ₀, hu.pos, dist_le_time_of_isFeasibleControl hu, ?_⟩
  intro heq
  obtain ⟨_, hx0, hy0⟩ := straight_line_of_feasible_eq hu heq
  have hcos : cosLookAngle x₀ y₀ θ₀ = 1 := by
    simp only [cosLookAngle, hx0, hy0, polarRadius_def] at heq ⊢
    have hcs := Real.cos_sq_add_sin_sq θ₀
    have htf_ne : t_f ≠ 0 := hu.pos.ne'
    have hsq : (-t_f * Real.cos θ₀) ^ 2 + (-t_f * Real.sin θ₀) ^ 2 = t_f ^ 2 := by
      calc (-t_f * Real.cos θ₀) ^ 2 + (-t_f * Real.sin θ₀) ^ 2
          = t_f ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
        _ = t_f ^ 2 := by rw [hcs, mul_one]
    rw [heq]
    field_simp [htf_ne]
    nlinarith [hcs]
  rw [lookAngle, hcos, Real.arccos_one]

end Papers.arxiv_2201_02021
