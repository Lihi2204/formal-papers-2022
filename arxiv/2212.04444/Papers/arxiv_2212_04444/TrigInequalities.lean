module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2212_04444.TrigBasic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Endpoint and Three-Angle Power-Sine Inequalities for Planar Frame Potentials

This module formalizes the endpoint-minimization lemmas for $L_p$, $P_p$, and $R_{p,\alpha}$
together with the three-angle power-sine inequalities from Section 2 of `arXiv:2212.04444v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04444.funcL`, `Papers.arxiv_2212_04444.lem_LL_endpoint_min`,
  `Papers.arxiv_2212_04444.lem_LL_ge_two`: endpoint minimization and lower bound
  $L_p(\alpha) \ge 2$ for $L_p(\alpha) = 1 + 2\sin^p(\alpha / 2) + \cos^p(\alpha)$.
* `Papers.arxiv_2212_04444.funcP`, `Papers.arxiv_2212_04444.lem_PP_min`,
  `Papers.arxiv_2212_04444.lem_PP_ge_two_thirds`: minimization of
  $P_p(\alpha) = \cos^p(\alpha) + \cos^p(2\pi / 3 - \alpha)$ at $\pi / 3$.
* `Papers.arxiv_2212_04444.funcR`, `Papers.arxiv_2212_04444.lem_RR_endpoint_min`: endpoint
  minimization of $R_{p,\alpha}(\rho) = \sin^p(\rho) + \sin^p(\alpha - \rho)$ on
  $[0, \alpha / 2]$.
* `Papers.arxiv_2212_04444.lem_eps`, `Papers.arxiv_2212_04444.lem_eps_sum`,
  `Papers.arxiv_2212_04444.sin_rpow_add_cos_rpow_add_sin_sub_gt_one`: three-angle power-sine
  inequalities for $0 < p \le \log 3 / \log 2$.

## Source correspondence

* Lemma `\label{LL}` and subsequent Remark: `funcL`, `lem_LL_endpoint_min`, `lem_LL_endpoint_lt`,
  `lem_LL_ge_two`, `lem_LL_gt_two`.
* Lemma `\label{PP}`: `funcP`, `lem_PP_min`, `lem_PP_gt`, `lem_PP_ge_two_thirds`.
* Lemma `\label{RR}`: `funcR`, `lem_RR_endpoint_min`, `lem_RR_endpoint_lt`.
* Lemma `\label{lem:eps}` and Section 2 cross-angle estimate: `lem_eps`, `lem_eps_sum`,
  `sin_rpow_add_cos_rpow_add_sin_sub_ge_one`, `sin_rpow_add_cos_rpow_add_sin_sub_gt_one`.

## Formalization Notes

* `errata_lem_PP_lt_two_thirds`: for $\log 3 / \log 2 < p \le 1.73$ (such as $p = 8 / 5$),
  $P_p(\pi / 3) = (1 / 2)^{p - 1} < 2 / 3$, while $P_p(\alpha) \ge P_p(\pi / 3)$ holds on
  $4 / 3 < p \le 1.73$ (`lem_PP_min`) and $P_p(\alpha) \ge 2 / 3$ holds on
  $4 / 3 < p \le \log 3 / \log 2$ (`lem_PP_ge_two_thirds`).
-/

public section

namespace Papers.arxiv_2212_04444

/-! ### General compact-interval endpoint minimization helper -/

/-- A continuous function on $[a, b]$ with no interior local minimum attains its minimum at the
endpoints, strictly exceeding $\min(f(a), f(b))$ at every interior point. -/
private lemma endpoint_min_of_no_interior_localMin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hno : ∀ x ∈ Set.Ioo a b, ¬ IsLocalMin f x) :
    (∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x) ∧
      (∀ x ∈ Set.Ioo a b, min (f a) (f b) < f x) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hf
  have hnot_min : ∀ y ∈ Set.Ioo a b, ¬ IsMinOn f (Set.Icc a b) y := fun y hy hymin ↦
    hno y hy (hymin.isLocalMin (Icc_mem_nhds hy.1 hy.2))
  have hx₀_end : x₀ = a ∨ x₀ = b := by
    by_contra hne
    push Not at hne
    exact hnot_min x₀ ⟨lt_of_le_of_ne hx₀.1 hne.1.symm, lt_of_le_of_ne hx₀.2 hne.2⟩ hmin
  have hfx₀ : min (f a) (f b) = f x₀ := by
    rcases hx₀_end with rfl | rfl
    · exact min_eq_left (hmin (Set.right_mem_Icc.mpr hab))
    · exact min_eq_right (hmin (Set.left_mem_Icc.mpr hab))
  refine ⟨fun x hx ↦ hfx₀.le.trans (hmin hx), fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne (hfx₀.le.trans (hmin (Set.Ioo_subset_Icc_self hx))) (fun heq ↦ ?_)
  exact hnot_min x hx (fun z hz ↦ (heq.symm.trans hfx₀).le.trans (hmin hz))


/-! ### Auxiliary function `funcL` -/

/-- The auxiliary function $L_p(\alpha) = 1 + 2\sin^p(\alpha / 2) + \cos^p(\alpha)$. -/
noncomputable def funcL (p α : ℝ) : ℝ := 1 + 2 * (Real.sin (α / 2)) ^ p + (Real.cos α) ^ p

/-- Definitional formula for `funcL`. -/
theorem funcL_def (p α : ℝ) :
    funcL p α = 1 + 2 * (Real.sin (α / 2)) ^ p + (Real.cos α) ^ p := by rfl

/-- Left endpoint value $L_p(0) = 2$ for $0 < p$. -/
theorem funcL_zero {p : ℝ} (hp : 0 < p) : funcL p 0 = 2 := by
  rw [funcL_def, zero_div, Real.sin_zero, Real.zero_rpow hp.ne', mul_zero, add_zero,
    Real.cos_zero, Real.one_rpow]
  norm_num

/-- Right endpoint value $L_p(\pi / 3) = 1 + 3 \cdot (1 / 2)^p$. -/
theorem funcL_pi_div_three (p : ℝ) :
    funcL p (Real.pi / 3) = 1 + 3 * (1 / 2 : ℝ) ^ p := by
  rw [funcL_def, show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six,
    Real.cos_pi_div_three]
  ring

private noncomputable def funcM (p u : ℝ) : ℝ := 1 + 2 * u ^ (p / 2) + (1 - 2 * u) ^ p

private noncomputable def funcMDeriv1 (p u : ℝ) : ℝ :=
  p * u ^ (p / 2 - 1) - 2 * p * (1 - 2 * u) ^ (p - 1)

private noncomputable def funcMDeriv2 (p u : ℝ) : ℝ :=
  p * (p / 2 - 1) * u ^ (p / 2 - 2) + 4 * p * (p - 1) * (1 - 2 * u) ^ (p - 2)

private lemma hasDerivAt_funcM {p u : ℝ} (hu : u ∈ Set.Ioc 0 (1 / 4)) :
    HasDerivAt (funcM p) (funcMDeriv1 p u) u := by
  have hu_pos : 0 < u := hu.1
  have h12u : 0 < 1 - 2 * u := by linarith [hu.2]
  unfold funcM funcMDeriv1
  have hd1 :=
    ((Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hu_pos.ne')).const_mul 2).const_add 1
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_sub 1
  have hd2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl h12u.ne')).comp u hsub
  exact (hd1.add hd2).congr_deriv (by ring)

private lemma hasDerivAt_funcMDeriv1 {p u : ℝ} (hu : u ∈ Set.Ioc 0 (1 / 4)) :
    HasDerivAt (funcMDeriv1 p) (funcMDeriv2 p u) u := by
  have hu_pos : 0 < u := hu.1
  have h12u : 0 < 1 - 2 * u := by linarith [hu.2]
  unfold funcMDeriv1 funcMDeriv2
  have hd1 := (Real.hasDerivAt_rpow_const (p := p / 2 - 1) (Or.inl hu_pos.ne')).const_mul p
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) u := by
    simpa using ((hasDerivAt_id u).const_mul 2).const_sub 1
  have hd2 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl h12u.ne')).comp u hsub).const_mul
    (2 * p)
  refine (hd1.sub hd2).congr_deriv ?_
  have he1 : p / 2 - 1 - 1 = p / 2 - 2 := by ring
  have he2 : p - 1 - 1 = p - 2 := by ring
  rw [he1, he2]
  ring

private lemma funcMDeriv1_quarter (p : ℝ) : funcMDeriv1 p (1 / 4) = 0 := by
  unfold funcMDeriv1
  have hq : (1 / 4 : ℝ) ^ (p / 2 - 1) = 2 * (1 / 2 : ℝ) ^ (p - 1) := by
    have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h14, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (p / 2 - 1) = (p - 1) - 1 by ring,
      Real.rpow_sub_one (by positivity)]
    ring
  rw [hq, show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num]
  ring

private lemma strictMonoOn_funcMDeriv2 {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    StrictMonoOn (funcMDeriv2 p) (Set.Ioc 0 (1 / 4)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold funcMDeriv2
  have ht1 : p * (p / 2 - 1) * u₁ ^ (p / 2 - 2) < p * (p / 2 - 1) * u₂ ^ (p / 2 - 2) := by
    have hpow : u₂ ^ (p / 2 - 2) < u₁ ^ (p / 2 - 2) :=
      Real.rpow_lt_rpow_of_neg hu₁.1 hlt (by linarith)
    exact mul_lt_mul_of_neg_left hpow (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have ht2 : 4 * p * (p - 1) * (1 - 2 * u₁) ^ (p - 2) <
      4 * p * (p - 1) * (1 - 2 * u₂) ^ (p - 2) := by
    have hpow : (1 - 2 * u₁) ^ (p - 2) < (1 - 2 * u₂) ^ (p - 2) :=
      Real.rpow_lt_rpow_of_neg (by linarith [hu₂.2]) (by linarith) (by linarith)
    exact mul_lt_mul_of_pos_left hpow (by positivity)
  exact add_lt_add ht1 ht2

private lemma funcM_endpoint_min {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    (∀ u ∈ Set.Icc 0 (1 / 4), min (funcM p 0) (funcM p (1 / 4)) ≤ funcM p u) ∧
      (∀ u ∈ Set.Ioo 0 (1 / 4), min (funcM p 0) (funcM p (1 / 4)) < funcM p u) := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp_lt
  · have hval : ∀ u : ℝ, funcM 2 u = 7 / 4 + 4 * (u - 1 / 4) ^ 2 := fun u ↦ by
      unfold funcM
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
      ring
    have hmin : min (funcM 2 0) (funcM 2 (1 / 4)) = 7 / 4 := by
      rw [hval 0, hval (1 / 4)]
      norm_num
    rw [hmin]
    refine ⟨fun u _ ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hval u]; nlinarith [sq_nonneg (u - 1 / 4)]
    · rw [hval u]
      have hpos : 0 < (u - 1 / 4) ^ 2 := sq_pos_of_ne_zero (by linarith [hu.2])
      linarith
  · have hcont : ContinuousOn (funcM p) (Set.Icc 0 (1 / 4)) := by
      unfold funcM
      have hc1 : Continuous (fun u : ℝ ↦ 1 + 2 * u ^ (p / 2)) :=
        continuous_const.add (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))
      have hc2 : Continuous (fun u : ℝ ↦ (1 - 2 * u) ^ p) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr (by positivity)
      exact (hc1.add hc2).continuousOn
    refine endpoint_min_of_no_interior_localMin (by norm_num) hcont (fun u₀ hu₀ hloc ↦ ?_)
    have hderiv0 : funcMDeriv1 p u₀ = 0 := by
      rw [← (hasDerivAt_funcM ⟨hu₀.1, hu₀.2.le⟩).deriv]
      exact hloc.deriv_eq_zero
    have hsub : Set.Icc u₀ (1 / 4) ⊆ Set.Ioc 0 (1 / 4) :=
      fun s hs ↦ ⟨lt_of_lt_of_le hu₀.1 hs.1, hs.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (funcMDeriv1 p) (funcMDeriv2 p) hu₀.2
      (fun s hs ↦ (hasDerivAt_funcMDeriv1 (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hasDerivAt_funcMDeriv1 (hsub (Set.Ioo_subset_Icc_self hs)))
    rw [funcMDeriv1_quarter p, hderiv0, sub_zero, zero_div] at hslope
    have hanti_d1 : StrictAntiOn (funcMDeriv1 p) (Set.Icc u₀ c) := by
      have hsub_c : Set.Icc u₀ c ⊆ Set.Ioc 0 (1 / 4) :=
        fun s hs ↦ ⟨lt_of_lt_of_le hu₀.1 hs.1, hs.2.trans hc.2.le⟩
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s hs ↦ (hasDerivAt_funcMDeriv1 (hsub_c hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      rw [(hasDerivAt_funcMDeriv1 (hsub_c (Set.Ioo_subset_Icc_self hs))).deriv, ← hslope]
      exact strictMonoOn_funcMDeriv2 hp₁ hp_lt (hsub_c (Set.Ioo_subset_Icc_self hs))
        (hsub (Set.Ioo_subset_Icc_self hc)) hs.2
    have hanti_M : StrictAntiOn (funcM p) (Set.Icc u₀ c) := by
      have hsub_c : Set.Icc u₀ c ⊆ Set.Ioc 0 (1 / 4) :=
        fun s hs ↦ ⟨lt_of_lt_of_le hu₀.1 hs.1, hs.2.trans hc.2.le⟩
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s hs ↦ (hasDerivAt_funcM (hsub_c hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      rw [(hasDerivAt_funcM (hsub_c (Set.Ioo_subset_Icc_self hs))).deriv, ← hderiv0]
      exact hanti_d1 ⟨le_rfl, hc.1.le⟩ (Set.Ioo_subset_Icc_self hs) hs.1
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem] at hloc
    obtain ⟨V, hV_mem, hV⟩ := hloc
    rw [Metric.mem_nhds_iff] at hV_mem
    obtain ⟨ε, hε, hball⟩ := hV_mem
    set δ : ℝ := min (ε / 2) ((c - u₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hc.1))
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le_c : u₀ + δ ≤ c := by
      have hle : δ ≤ (c - u₀) / 2 := min_le_right _ _
      linarith [hc.1]
    have hge : funcM p u₀ ≤ funcM p (u₀ + δ) := hV (u₀ + δ) (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_ε))
    have hlt : funcM p (u₀ + δ) < funcM p u₀ :=
      hanti_M ⟨le_rfl, hc.1.le⟩ ⟨by linarith, hδ_le_c⟩ (by linarith)
    linarith

private lemma funcL_eq_funcM {p α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 3)) :
    funcL p α = funcM p ((Real.sin (α / 2)) ^ 2) := by
  unfold funcL funcM
  have hsin_nonneg : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hpow : ((Real.sin (α / 2)) ^ 2) ^ (p / 2) = (Real.sin (α / 2)) ^ p := by
    rw [← Real.rpow_natCast (Real.sin (α / 2)) 2, ← Real.rpow_mul hsin_nonneg]
    congr 1; push_cast; ring
  have hcos : Real.cos α = 1 - 2 * (Real.sin (α / 2)) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hpow, hcos]

/-- Endpoint minimization of $L_p$ on $[0, \pi / 3]$ for $4 / 3 \le p \le 2$:
$\min(L_p(0), L_p(\pi / 3)) \le L_p(\alpha)$. -/
theorem lem_LL_endpoint_min {p α : ℝ} (hp₁ : 4 / 3 ≤ p) (hp₂ : p ≤ 2)
    (hα : α ∈ Set.Icc 0 (Real.pi / 3)) :
    min (funcL p 0) (funcL p (Real.pi / 3)) ≤ funcL p α := by
  have hp_gt1 : 1 < p := by linarith
  have h0 : funcL p 0 = funcM p 0 := by
    simpa using funcL_eq_funcM (p := p) ⟨le_rfl, by positivity⟩
  have hpi3 : funcL p (Real.pi / 3) = funcM p (1 / 4) := by
    have h := funcL_eq_funcM (p := p) ⟨by positivity, le_rfl⟩
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    norm_num at h
    exact h
  rw [h0, hpi3, funcL_eq_funcM hα]
  have hsin_nonneg : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hsin_le : Real.sin (α / 2) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hα.2])
  exact (funcM_endpoint_min hp_gt1 hp₂).1 _ ⟨sq_nonneg _, by nlinarith⟩

/-- Strict interior bound for $L_p$: for $4 / 3 \le p \le 2$ and $\alpha \in (0, \pi / 3)$,
$\min(L_p(0), L_p(\pi / 3)) < L_p(\alpha)$. -/
theorem lem_LL_endpoint_lt {p α : ℝ} (hp₁ : 4 / 3 ≤ p) (hp₂ : p ≤ 2)
    (hα : α ∈ Set.Ioo 0 (Real.pi / 3)) :
    min (funcL p 0) (funcL p (Real.pi / 3)) < funcL p α := by
  have hp_gt1 : 1 < p := by linarith
  have h0 : funcL p 0 = funcM p 0 := by
    simpa using funcL_eq_funcM (p := p) ⟨le_rfl, by positivity⟩
  have hpi3 : funcL p (Real.pi / 3) = funcM p (1 / 4) := by
    have h := funcL_eq_funcM (p := p) ⟨by positivity, le_rfl⟩
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    norm_num at h
    exact h
  rw [h0, hpi3, funcL_eq_funcM (Set.Ioo_subset_Icc_self hα)]
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
  have hsin_lt : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin
      ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hα.2])
  exact (funcM_endpoint_min hp_gt1 hp₂).2 _ ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩

/-- Lower bound $2 \le L_p(\alpha)$ for $4 / 3 \le p \le \log 3 / \log 2$ and
$\alpha \in [0, \pi / 3]$. -/
theorem lem_LL_ge_two {p α : ℝ} (hp₁ : 4 / 3 ≤ p) (hp₂ : p ≤ pCrit)
    (hα : α ∈ Set.Icc 0 (Real.pi / 3)) :
    2 ≤ funcL p α := by
  have hmin : 2 ≤ min (funcL p 0) (funcL p (Real.pi / 3)) := by
    rw [le_min_iff, funcL_zero (by linarith), funcL_pi_div_three]
    refine ⟨le_rfl, ?_⟩
    have hpow : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
      rw [← half_rpow_pCrit]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hp₂
    linarith
  exact hmin.trans (lem_LL_endpoint_min hp₁ (hp₂.trans pCrit_lt_two.le) hα)

/-- Strict interior lower bound $2 < L_p(\alpha)$ for $4 / 3 \le p \le \log 3 / \log 2$ and
$\alpha \in (0, \pi / 3)$. -/
theorem lem_LL_gt_two {p α : ℝ} (hp₁ : 4 / 3 ≤ p) (hp₂ : p ≤ pCrit)
    (hα : α ∈ Set.Ioo 0 (Real.pi / 3)) :
    2 < funcL p α := by
  have hmin : 2 ≤ min (funcL p 0) (funcL p (Real.pi / 3)) := by
    rw [le_min_iff, funcL_zero (by linarith), funcL_pi_div_three]
    refine ⟨le_rfl, ?_⟩
    have hpow : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
      rw [← half_rpow_pCrit]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hp₂
    linarith
  exact lt_of_le_of_lt hmin (lem_LL_endpoint_lt hp₁ (hp₂.trans pCrit_lt_two.le) hα)

/-! ### Auxiliary function `funcP` -/

/-- The auxiliary function $P_p(\alpha) = \cos^p(\alpha) + \cos^p(2\pi / 3 - \alpha)$. -/
noncomputable def funcP (p α : ℝ) : ℝ :=
  (Real.cos α) ^ p + (Real.cos (2 * Real.pi / 3 - α)) ^ p

/-- Definitional formula for `funcP`. -/
theorem funcP_def (p α : ℝ) :
    funcP p α = (Real.cos α) ^ p + (Real.cos (2 * Real.pi / 3 - α)) ^ p := by rfl

/-- Left endpoint value $P_p(\pi / 3) = (1 / 2)^{p - 1}$. -/
theorem funcP_pi_div_three (p : ℝ) :
    funcP p (Real.pi / 3) = (1 / 2 : ℝ) ^ (p - 1) := by
  rw [funcP_def, show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three,
    Real.rpow_sub_one (by positivity)]
  ring

private lemma funcP_pi_div_three_lt_pi_div_two {p : ℝ} (hp : 4 / 3 < p) :
    funcP p (Real.pi / 3) < funcP p (Real.pi / 2) := by
  have hp_pos : 0 < p := by linarith
  rw [funcP_pi_div_three, funcP_def, Real.cos_pi_div_two, Real.zero_rpow hp_pos.ne', zero_add,
    show 2 * Real.pi / 3 - Real.pi / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hmul_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by positivity) p
  suffices h : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ p * (Real.sqrt 3 / 2) ^ p by
    exact lt_of_mul_lt_mul_left h hmul_pos.le
  have hlhs : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ (p - 1) = 2 := by
    rw [Real.rpow_sub_one (by positivity), show (1 / 2 : ℝ) ^ p = ((2 : ℝ) ^ p)⁻¹ by
      rw [one_div, Real.inv_rpow (by positivity)]]
    have hne : (2 : ℝ) ^ p ≠ 0 := hmul_pos.ne'
    field_simp [hne]
  have hrhs : (2 : ℝ) ^ p * (Real.sqrt 3 / 2) ^ p = (3 : ℝ) ^ (p / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hlhs, hrhs]
  have hgt_43 : (3 : ℝ) ^ (2 / 3 : ℝ) < (3 : ℝ) ^ (p / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2_lt : (2 : ℝ) < (3 : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow3 : ((2 : ℝ)) ^ (3 : ℕ) < ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    by_contra! hle
    have hpow_le : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 3
    linarith
  exact h2_lt.trans hgt_43

/-- Strict minimization of $P_p$ at $\pi / 3$: for $4 / 3 < p \le 173 / 100$ and
$\alpha \in (\pi / 3, \pi / 2]$, $P_p(\pi / 3) < P_p(\alpha)$. -/
theorem lem_PP_gt {p α : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ 173 / 100)
    (hα : α ∈ Set.Ioc (Real.pi / 3) (Real.pi / 2)) :
    funcP p (Real.pi / 3) < funcP p α := by
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_le2 : p ≤ 2 := by linarith
  have hp_pos : 0 < p := by linarith
  have hθc_lt : thetaC p < Real.pi / 3 := thetaC_lt_pi_div_three hp₁
  have hcont : ContinuousOn (funcP p) (Set.Icc (Real.pi / 3) (Real.pi / 2)) := by
    unfold funcP
    exact ((Real.continuous_cos.rpow_const fun _ ↦ Or.inr hp_pos.le).add
      ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).rpow_const
        fun _ ↦ Or.inr hp_pos.le)).continuousOn
  have hno : ∀ α₀ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2), ¬ IsLocalMin (funcP p) α₀ := by
    intro α₀ hα₀ hloc
    have hc1 : 0 < Real.cos α₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, Real.pi_pos], hα₀.2⟩
    have hc2 : 0 < Real.cos (2 * Real.pi / 3 - α₀) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hα₀.2, Real.pi_pos], by linarith [hα₀.1, Real.pi_pos]⟩
    have hd1 : HasDerivAt (fun s ↦ (Real.cos s) ^ p) (-p * funcG p α₀) α₀ := by
      have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hc1.ne')).comp α₀
        (Real.hasDerivAt_cos α₀)
      exact h.congr_deriv (by rw [funcG_def]; ring)
    have hd2 : HasDerivAt (fun s ↦ (Real.cos (2 * Real.pi / 3 - s)) ^ p)
        (p * funcG p (2 * Real.pi / 3 - α₀)) α₀ := by
      have hsub : HasDerivAt (fun s ↦ 2 * Real.pi / 3 - s) (-1) α₀ := by
        simpa using (hasDerivAt_id α₀).const_sub (2 * Real.pi / 3)
      have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hc2.ne')).comp α₀
        ((Real.hasDerivAt_cos _).comp α₀ hsub)
      exact h.congr_deriv (by rw [funcG_def]; ring)
    have hderiv0 : p * (funcG p (2 * Real.pi / 3 - α₀) - funcG p α₀) = 0 := by
      have hd : HasDerivAt (funcP p)
          (p * (funcG p (2 * Real.pi / 3 - α₀) - funcG p α₀)) α₀ := by
        unfold funcP
        exact (hd1.add hd2).congr_deriv (by ring)
      rw [← hd.deriv]
      exact hloc.deriv_eq_zero
    have hG_eq : funcG p (2 * Real.pi / 3 - α₀) = funcG p α₀ := by
      rcases mul_eq_zero.mp hderiv0 with hp0 | hsub0
      · linarith
      · exact sub_eq_zero.mp hsub0
    have hx_le : 2 * Real.pi / 3 - α₀ ≤ thetaC p := by
      by_contra! hgt
      have hlt := (lem_GG_a_mono hp_ge1 hp_le2).2 ⟨hgt.le, by linarith [hα₀.1, Real.pi_pos]⟩
        ⟨(hθc_lt.trans hα₀.1).le, hα₀.2.le⟩ (by linarith [hα₀.1])
      linarith
    have hmid := lem_GG_d hp_ge1 hp₂ (by linarith [hα₀.2, Real.pi_pos]) hα₀.2.le hx_le
      (hθc_lt.trans hα₀.1).le hG_eq
    linarith
  have hend := endpoint_min_of_no_interior_localMin (by linarith [Real.pi_pos]) hcont hno
  have hmin_eq : min (funcP p (Real.pi / 3)) (funcP p (Real.pi / 2)) = funcP p (Real.pi / 3) :=
    min_eq_left (funcP_pi_div_three_lt_pi_div_two hp₁).le
  rcases eq_or_lt_of_le hα.2 with rfl | hlt_pi2
  · exact funcP_pi_div_three_lt_pi_div_two hp₁
  · rw [← hmin_eq]
    exact hend.2 α ⟨hα.1, hlt_pi2⟩

/-- Minimization of $P_p$ at $\pi / 3$: for $4 / 3 < p \le 173 / 100$ and
$\alpha \in [\pi / 3, \pi / 2]$, $P_p(\pi / 3) \le P_p(\alpha)$. -/
theorem lem_PP_min {p α : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ 173 / 100)
    (hα : α ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    funcP p (Real.pi / 3) ≤ funcP p α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · exact le_rfl
  · exact (lem_PP_gt hp₁ hp₂ ⟨hgt, hα.2⟩).le

/-- Repaired lower bound $2 / 3 \le P_p(\alpha)$ for $4 / 3 < p \le \log 3 / \log 2$ and
$\alpha \in [\pi / 3, \pi / 2]$. -/
theorem lem_PP_ge_two_thirds {p α : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ pCrit)
    (hα : α ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    2 / 3 ≤ funcP p α := by
  have hp3 : 2 / 3 ≤ funcP p (Real.pi / 3) := by
    rw [funcP_pi_div_three]
    have hpCrit_val : (1 / 2 : ℝ) ^ (pCrit - 1) = 2 / 3 := by
      rw [Real.rpow_sub_one (by positivity), half_rpow_pCrit]
      norm_num
    rw [← hpCrit_val]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
  exact hp3.trans (lem_PP_min hp₁ (hp₂.trans pCrit_le_173_div_100) hα)

/-- Boundary counterexample for $P_p$: for every $p \in (\log 3 / \log 2, 173 / 100]$ (and
concretely at $p = 8 / 5$), $4 / 3 < p \le 173 / 100$ holds while $P_p(\pi / 3) < 2 / 3$. -/
theorem errata_lem_PP_lt_two_thirds :
    (∀ p ∈ Set.Ioc pCrit (173 / 100),
      (4 : ℝ) / 3 < p ∧ p ≤ 173 / 100 ∧ funcP p (Real.pi / 3) < 2 / 3) ∧
      ((4 : ℝ) / 3 < 8 / 5 ∧ (8 : ℝ) / 5 ≤ 173 / 100 ∧
        funcP (8 / 5) (Real.pi / 3) < 2 / 3) := by
  have hgen : ∀ p ∈ Set.Ioc pCrit (173 / 100),
      (4 : ℝ) / 3 < p ∧ p ≤ 173 / 100 ∧ funcP p (Real.pi / 3) < 2 / 3 := by
    intro p hp
    refine ⟨four_thirds_lt_pCrit.trans hp.1, hp.2, ?_⟩
    rw [funcP_pi_div_three]
    have hpCrit_val : (1 / 2 : ℝ) ^ (pCrit - 1) = 2 / 3 := by
      rw [Real.rpow_sub_one (by positivity), half_rpow_pCrit]
      norm_num
    rw [← hpCrit_val]
    exact Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by norm_num) (by linarith [hp.1])
  exact ⟨hgen, hgen (8 / 5) ⟨pCrit_lt_eight_fifths, by norm_num⟩⟩

/-! ### Auxiliary function `funcR` -/

/-- The auxiliary function $R_{p,\alpha}(\rho) = \sin^p(\rho) + \sin^p(\alpha - \rho)$. -/
noncomputable def funcR (p α ρ : ℝ) : ℝ := (Real.sin ρ) ^ p + (Real.sin (α - ρ)) ^ p

/-- Definitional formula for `funcR`. -/
theorem funcR_def (p α ρ : ℝ) :
    funcR p α ρ = (Real.sin ρ) ^ p + (Real.sin (α - ρ)) ^ p := by rfl

private lemma lem_RR_both {p α : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ 173 / 100)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi / 3) :
    (∀ ρ ∈ Set.Icc 0 (α / 2), min (funcR p α 0) (funcR p α (α / 2)) ≤ funcR p α ρ) ∧
      (∀ ρ ∈ Set.Ioo 0 (α / 2), min (funcR p α 0) (funcR p α (α / 2)) < funcR p α ρ) := by
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_le2 : p ≤ 2 := by linarith
  have hp_pos : 0 < p := by linarith
  have hθc_lt : thetaC p < Real.pi / 3 := thetaC_lt_pi_div_three hp₁
  have hcont : ContinuousOn (funcR p α) (Set.Icc 0 (α / 2)) := by
    unfold funcR
    exact ((Real.continuous_sin.rpow_const fun _ ↦ Or.inr hp_pos.le).add
      ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).rpow_const
        fun _ ↦ Or.inr hp_pos.le)).continuousOn
  refine endpoint_min_of_no_interior_localMin (by positivity) hcont (fun ρ₀ hρ₀ hloc ↦ ?_)
  have hs1 : 0 < Real.sin ρ₀ :=
    Real.sin_pos_of_mem_Ioo ⟨hρ₀.1, by linarith [hρ₀.2, hα₁, Real.pi_pos]⟩
  have hs2 : 0 < Real.sin (α - ρ₀) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hρ₀.2], by linarith [hρ₀.1, hα₁, Real.pi_pos]⟩
  have hd1 : HasDerivAt (fun s ↦ (Real.sin s) ^ p) (p * funcG p (Real.pi / 2 - ρ₀)) ρ₀ := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs1.ne')).comp ρ₀
      (Real.hasDerivAt_sin ρ₀)
    exact h.congr_deriv (by
      rw [funcG_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      ring)
  have hd2 : HasDerivAt (fun s ↦ (Real.sin (α - s)) ^ p)
      (-p * funcG p (Real.pi / 2 - α + ρ₀)) ρ₀ := by
    have hsub : HasDerivAt (fun s ↦ α - s) (-1) ρ₀ := by
      simpa using (hasDerivAt_id ρ₀).const_sub α
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs2.ne')).comp ρ₀
      ((Real.hasDerivAt_sin _).comp ρ₀ hsub)
    exact h.congr_deriv (by
      rw [funcG_def, show Real.pi / 2 - α + ρ₀ = Real.pi / 2 - (α - ρ₀) by ring,
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      ring)
  have hderiv0 : p * (funcG p (Real.pi / 2 - ρ₀) - funcG p (Real.pi / 2 - α + ρ₀)) = 0 := by
    have hd : HasDerivAt (funcR p α)
        (p * (funcG p (Real.pi / 2 - ρ₀) - funcG p (Real.pi / 2 - α + ρ₀))) ρ₀ := by
      unfold funcR
      exact (hd1.add hd2).congr_deriv (by ring)
    rw [← hd.deriv]
    exact hloc.deriv_eq_zero
  have hG_eq : funcG p (Real.pi / 2 - α + ρ₀) = funcG p (Real.pi / 2 - ρ₀) := by
    rcases mul_eq_zero.mp hderiv0 with hp0 | hsub0
    · linarith
    · exact (sub_eq_zero.mp hsub0).symm
  set x : ℝ := Real.pi / 2 - α + ρ₀
  set y : ℝ := Real.pi / 2 - ρ₀
  have hxy : x < y := by unfold x y; linarith [hρ₀.2]
  have hx0 : 0 ≤ x := by unfold x; linarith [hα₁, hρ₀.1, Real.pi_pos]
  have hy_pi2 : y ≤ Real.pi / 2 := by unfold y; linarith [hρ₀.1]
  have hx_le : x ≤ thetaC p := by
    by_contra! hgt
    have hlt := (lem_GG_a_mono hp_ge1 hp_le2).2 ⟨hgt.le, hxy.le.trans hy_pi2⟩
      ⟨(hgt.trans hxy).le, hy_pi2⟩ hxy
    linarith
  have hy_ge : thetaC p ≤ y := by
    by_contra! hlt_c
    have hlt := (lem_GG_a_mono hp_ge1 hp_le2).1 ⟨hx0, (hxy.trans hlt_c).le⟩
      ⟨hx0.trans hxy.le, hlt_c.le⟩ hxy
    linarith
  have hmid := lem_GG_d hp_ge1 hp₂ hx0 hy_pi2 hx_le hy_ge hG_eq
  have havg : Real.pi / 3 ≤ (x + y) / 2 := by unfold x y; linarith [hα₁]
  linarith

/-- Endpoint minimization of $R_{p,\alpha}$ on $[0, \alpha / 2]$ for $4 / 3 < p \le 173 / 100$ and
$0 \le \alpha \le \pi / 3$. -/
theorem lem_RR_endpoint_min {p α ρ : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ 173 / 100)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi / 3) (hρ : ρ ∈ Set.Icc 0 (α / 2)) :
    min (funcR p α 0) (funcR p α (α / 2)) ≤ funcR p α ρ :=
  (lem_RR_both hp₁ hp₂ hα₀ hα₁).1 ρ hρ

/-- Strict interior bound for $R_{p,\alpha}$: for $4 / 3 < p \le 173 / 100$,
$0 < \alpha \le \pi / 3$, and $\rho \in (0, \alpha / 2)$,
$\min(R_{p,\alpha}(0), R_{p,\alpha}(\alpha / 2)) < R_{p,\alpha}(\rho)$. -/
theorem lem_RR_endpoint_lt {p α ρ : ℝ} (hp₁ : 4 / 3 < p) (hp₂ : p ≤ 173 / 100)
    (hα₀ : 0 < α) (hα₁ : α ≤ Real.pi / 3) (hρ : ρ ∈ Set.Ioo 0 (α / 2)) :
    min (funcR p α 0) (funcR p α (α / 2)) < funcR p α ρ :=
  (lem_RR_both hp₁ hp₂ hα₀.le hα₁).2 ρ hρ

/-! ### Three-angle power-sine inequalities -/

private lemma sin_rpow_add_cos_rpow_ge_one {p α : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ 2)
    (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    1 ≤ (Real.sin α) ^ p + (Real.cos α) ^ p := by
  have hs0 : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hc0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hs : (Real.sin α) ^ 2 ≤ (Real.sin α) ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hs0 (Real.sin_le_one α) hp₁.le hp₂
  have hc : (Real.cos α) ^ 2 ≤ (Real.cos α) ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hc0 (Real.cos_le_one α) hp₁.le hp₂
  linarith [Real.sin_sq_add_cos_sq α]

private lemma sin_rpow_add_cos_rpow_gt_one {p α : ℝ} (hp₂ : p < 2)
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    1 < (Real.sin α) ^ p + (Real.cos α) ^ p := by
  have hs_pos : 0 < Real.sin α :=
    Real.sin_pos_of_mem_Ioo ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩
  have hc_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hs_lt1 : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [hα.1, Real.pi_pos], hα.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hα.2
  have hc_lt1 : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hα.1
  have hs : (Real.sin α) ^ 2 < (Real.sin α) ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_lt_rpow_of_exponent_gt hs_pos hs_lt1 hp₂
  have hc : (Real.cos α) ^ 2 < (Real.cos α) ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_lt_rpow_of_exponent_gt hc_pos hc_lt1 hp₂
  linarith [Real.sin_sq_add_cos_sq α]

private lemma lem_eps_ordered {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hsum : a + b + c = Real.pi / 2) :
    1 ≤ (Real.sin a) ^ pCrit + (Real.sin b) ^ pCrit + (Real.sin c) ^ pCrit := by
  set α : ℝ := a + b
  have hα₀ : 0 ≤ α := by unfold α; linarith
  have hα₁ : α ≤ Real.pi / 3 := by unfold α; linarith
  have hrr := lem_RR_endpoint_min four_thirds_lt_pCrit pCrit_le_173_div_100 hα₀ hα₁
    (ρ := a) ⟨ha, by unfold α; linarith⟩
  have hR0 : funcR pCrit α 0 = (Real.sin α) ^ pCrit := by
    rw [funcR_def, Real.sin_zero, Real.zero_rpow pCrit_pos.ne', zero_add, sub_zero]
  have hR2 : funcR pCrit α (α / 2) = 2 * (Real.sin (α / 2)) ^ pCrit := by
    rw [funcR_def, show α - α / 2 = α / 2 by ring]; ring
  have hRa : funcR pCrit α a = (Real.sin a) ^ pCrit + (Real.sin b) ^ pCrit := by
    rw [funcR_def, show α - a = b by unfold α; ring]
  have hc_sin : Real.sin c = Real.cos α := by
    rw [show c = Real.pi / 2 - α by unfold α; linarith, Real.sin_pi_div_two_sub]
  rw [hR0, hR2, hRa] at hrr
  rw [hc_sin]
  rcases le_total ((Real.sin α) ^ pCrit) (2 * (Real.sin (α / 2)) ^ pCrit) with hle | hle
  · rw [min_eq_left hle] at hrr
    have h1 := sin_rpow_add_cos_rpow_ge_one pCrit_pos pCrit_lt_two.le
      ⟨hα₀, by linarith [hα₁, Real.pi_pos]⟩
    linarith
  · rw [min_eq_right hle] at hrr
    have hL := lem_LL_ge_two four_thirds_lt_pCrit.le le_rfl ⟨hα₀, hα₁⟩
    rw [funcL_def] at hL
    linarith

/-- For $0 < p \le \log 3 / \log 2$ and nonnegative angles $\varepsilon_1, \varepsilon_2,
\varepsilon_3$ with $\varepsilon_1 + \varepsilon_2 + \varepsilon_3 = \pi / 2$,
$1 \le \sin^p(\varepsilon_1) + \sin^p(\varepsilon_2) + \sin^p(\varepsilon_3)$. -/
theorem lem_eps {p ε₁ ε₂ ε₃ : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) (hsum : ε₁ + ε₂ + ε₃ = Real.pi / 2) :
    1 ≤ (Real.sin ε₁) ^ p + (Real.sin ε₂) ^ p + (Real.sin ε₃) ^ p := by
  have hmon : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → (Real.sin t) ^ pCrit ≤ (Real.sin t) ^ p := by
    intro t ht0 ht1
    exact Real.rpow_le_rpow_of_exponent_ge'
      (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]))
      (Real.sin_le_one t) hp₁.le hp₂
  have hm1 := hmon ε₁ hε₁ (by linarith)
  have hm2 := hmon ε₂ hε₂ (by linarith)
  have hm3 := hmon ε₃ hε₃ (by linarith)
  suffices hcrit :
      1 ≤ (Real.sin ε₁) ^ pCrit + (Real.sin ε₂) ^ pCrit + (Real.sin ε₃) ^ pCrit by linarith
  rcases le_total ε₁ ε₂ with h12 | h21 <;> rcases le_total ε₂ ε₃ with h23 | h32 <;>
    rcases le_total ε₁ ε₃ with h13 | h31
  · exact lem_eps_ordered hε₁ h12 h23 hsum
  · exact lem_eps_ordered hε₁ h12 h23 hsum
  · have h := lem_eps_ordered hε₁ h13 h32 (by linarith); linarith
  · have h := lem_eps_ordered hε₃ h31 h12 (by linarith); linarith
  · have h := lem_eps_ordered hε₂ h21 h13 (by linarith); linarith
  · have h := lem_eps_ordered hε₂ h23 h31 (by linarith); linarith
  · have h := lem_eps_ordered hε₃ h32 h21 (by linarith); linarith
  · have h := lem_eps_ordered hε₃ h32 h21 (by linarith); linarith

/-- Indexed-sum form: if $\varepsilon : \mathrm{Fin}\, 3 \to \mathbb{R}$ has nonnegative entries
summing to $\pi / 2$ and $0 < p \le \log 3 / \log 2$, then
$1 \le \sum_{i = 0}^2 \sin^p(\varepsilon_i)$. -/
theorem lem_eps_sum {p : ℝ} {ε : Fin 3 → ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit)
    (hε : ∀ i, 0 ≤ ε i) (hsum : (∑ i : Fin 3, ε i) = Real.pi / 2) :
    1 ≤ ∑ i : Fin 3, (Real.sin (ε i)) ^ p := by
  rw [Fin.sum_univ_three] at hsum ⊢
  exact lem_eps hp₁ hp₂ (hε 0) (hε 1) (hε 2) hsum

/-- Non-strict cross-angle inequality: for $0 < p \le \log 3 / \log 2$, $0 \le \rho$,
and $\alpha \in [2\rho, \pi / 2 - \rho]$,
$1 \le \sin^p(\rho) + \cos^p(\alpha) + \sin^p(\alpha - \rho)$. -/
theorem sin_rpow_add_cos_rpow_add_sin_sub_ge_one {p ρ α : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit)
    (hρ₀ : 0 ≤ ρ) (hα : α ∈ Set.Icc (2 * ρ) (Real.pi / 2 - ρ)) :
    1 ≤ (Real.sin ρ) ^ p + (Real.cos α) ^ p + (Real.sin (α - ρ)) ^ p := by
  rw [← Real.sin_pi_div_two_sub α]
  exact lem_eps hp₁ hp₂ hρ₀ (by linarith [hα.2]) (by linarith [hα.1]) (by ring)

/-- Strict cross-angle inequality: for $0 < p \le \log 3 / \log 2$, $0 < \rho < \pi / 6$, and
$\alpha \in [2\rho, \pi / 2 - \rho]$,
$1 < \sin^p(\rho) + \cos^p(\alpha) + \sin^p(\alpha - \rho)$. -/
theorem sin_rpow_add_cos_rpow_add_sin_sub_gt_one {p ρ α : ℝ} (hp₁ : 0 < p) (hp₂ : p ≤ pCrit)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < Real.pi / 6) (hα : α ∈ Set.Icc (2 * ρ) (Real.pi / 2 - ρ)) :
    1 < (Real.sin ρ) ^ p + (Real.cos α) ^ p + (Real.sin (α - ρ)) ^ p := by
  have hsρ : (Real.sin ρ) ^ pCrit ≤ (Real.sin ρ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge'
      (Real.sin_nonneg_of_nonneg_of_le_pi hρ₀.le (by linarith [Real.pi_pos]))
      (Real.sin_le_one ρ) hp₁.le hp₂
  have hcα : (Real.cos α) ^ pCrit ≤ (Real.cos α) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge'
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, hρ₀, Real.pi_pos], by linarith [hα.2]⟩)
      (Real.cos_le_one α) hp₁.le hp₂
  have hs_sub : (Real.sin (α - ρ)) ^ pCrit ≤ (Real.sin (α - ρ)) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge'
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1])
        (by linarith [hα.2, Real.pi_pos]))
      (Real.sin_le_one _) hp₁.le hp₂
  suffices hcrit :
      1 < (Real.sin ρ) ^ pCrit + (Real.cos α) ^ pCrit + (Real.sin (α - ρ)) ^ pCrit by linarith
  have hlt_pi3 : ∀ β : ℝ, 2 * ρ ≤ β → β < Real.pi / 3 →
      1 < (Real.sin ρ) ^ pCrit + (Real.cos β) ^ pCrit + (Real.sin (β - ρ)) ^ pCrit := by
    intro β hβ_ge hβ_lt
    have hβ_pos : 0 < β := by linarith
    have hrr := lem_RR_endpoint_min four_thirds_lt_pCrit pCrit_le_173_div_100 hβ_pos.le hβ_lt.le
      (ρ := ρ) ⟨hρ₀.le, by linarith⟩
    have hR0 : funcR pCrit β 0 = (Real.sin β) ^ pCrit := by
      rw [funcR_def, Real.sin_zero, Real.zero_rpow pCrit_pos.ne', zero_add, sub_zero]
    have hR2 : funcR pCrit β (β / 2) = 2 * (Real.sin (β / 2)) ^ pCrit := by
      rw [funcR_def, show β - β / 2 = β / 2 by ring]; ring
    rw [hR0, hR2, funcR_def] at hrr
    rcases le_total ((Real.sin β) ^ pCrit) (2 * (Real.sin (β / 2)) ^ pCrit) with hle | hle
    · rw [min_eq_left hle] at hrr
      have h1 := sin_rpow_add_cos_rpow_gt_one pCrit_lt_two
        ⟨hβ_pos, by linarith [Real.pi_pos]⟩
      linarith
    · rw [min_eq_right hle] at hrr
      have hL := lem_LL_gt_two four_thirds_lt_pCrit.le le_rfl ⟨hβ_pos, hβ_lt⟩
      rw [funcL_def] at hL
      linarith
  by_cases hα_lt : α < Real.pi / 3
  · exact hlt_pi3 α hα.1 hα_lt
  · push Not at hα_lt
    set α' : ℝ := Real.pi / 2 + ρ - α
    have hgt := hlt_pi3 α' (by unfold α'; linarith [hα.2]) (by unfold α'; linarith)
    have hcos_eq : Real.cos α' = Real.sin (α - ρ) := by
      rw [show α' = Real.pi / 2 - (α - ρ) by unfold α'; ring, Real.cos_pi_div_two_sub]
    have hsin_eq : Real.sin (α' - ρ) = Real.cos α := by
      rw [show α' - ρ = Real.pi / 2 - α by unfold α'; ring, Real.sin_pi_div_two_sub]
    rw [hcos_eq, hsin_eq] at hgt
    linarith


end Papers.arxiv_2212_04444

end
