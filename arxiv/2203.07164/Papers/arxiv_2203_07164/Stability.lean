/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanin Al Jebawy, Abdellatif Elbadia, Faouzi
   Triki, "Inverse moving point source problem for the wave equation", arXiv:2203.07164,
   https://arxiv.org/abs/2203.07164, DOI: https://doi.org/10.1088/1361-6420/ac9999. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07164.Reconstruction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz Stability Estimates for Moving Point Source Reconstruction

This module formalizes Section 4 of `arXiv:2203.07164`, deriving quantitative
Lipschitz stability estimates for all three stages of the inverse moving point source problem:

1. **Wavefront arrival time stability (Theorem 4.1, ):**
   $|t_{x_i} - \tilde{t}_{x_i}| \le (8\pi T_{\mathrm{obs}} \mathrm{diam}(\Omega) / \lambda)
   \|\tilde{\phi}(x_i, \cdot) - \phi(x_i, \cdot)\|_{L^\infty(0, T_{\mathrm{obs}})}$.
2. **Retarded time stability (Theorem 4.2, ):**
   $\|r(x_i, \cdot) - \tilde{r}(x_i, \cdot)\|_{L^\infty(t_{0, i}, T_{\mathrm{obs}})} \le
   C(\Omega, \lambda, T, c, c_0, D)
   \|\phi(x_i, \cdot) - \tilde{\phi}(x_i, \cdot)\|_{L^\infty(0, T_{\mathrm{obs}})}$,
   proved via an integrating-factor estimate for the difference ODE `\eqref{ODE}` on
   $[\max(t_{x_i}, \tilde{t}_{x_i}), T_{\mathrm{obs}}]$ combined with subsonic Lipschitz
   continuity across $[t_{0, i}, \max(t_{x_i}, \tilde{t}_{x_i})]$.
3. **Trajectory stability (Theorem 4.3, , repaired):**
   $\|b - \tilde{b}\|_{L^\infty(0, T)} \le C(\Omega, \lambda, T, c, c_0, D, x)
   \sup_{k \in \mathrm{Fin}\,3} (\|\tilde{\phi}(x_{2k}, \cdot) - \phi(x_{2k}, \cdot)\|_{L^\infty}
   + \|\tilde{\phi}(x_{2k+1}, \cdot) - \phi(x_{2k+1}, \cdot)\|_{L^\infty})$,
   explicitly recording the dependence of $C$ on the boundary observation points $x$ via
   $\sum_{i, k} |(X^{-1})_{ik}|$.

## Main declarations

* `Papers.arxiv_2203_07164.abs_wavefrontArrivalTime_sub_le`,
  `Papers.arxiv_2203_07164.stability_wavefrontArrivalTime`:
  single-point and six-point wavefront arrival time stability (Theorem 4.1, ).
* `Papers.arxiv_2203_07164.retardedTimeStabilityConst`,
  `Papers.arxiv_2203_07164.retardedTimeStabilityConst_pos`,
  `Papers.arxiv_2203_07164.abs_retardedTime_sub_le`,
  `Papers.arxiv_2203_07164.abs_reconstructedRetardedTime_sub_le`,
  `Papers.arxiv_2203_07164.eLpNorm_retardedTime_sub_le`,
  `Papers.arxiv_2203_07164.stability_retardedTime`:
  explicit constant, pointwise, and $L^\infty$ retarded-time stability (Theorem 4.2,
  ).
* `Papers.arxiv_2203_07164.trajectoryStabilityConst`,
  `Papers.arxiv_2203_07164.trajectoryStabilityConst_pos`,
  `Papers.arxiv_2203_07164.abs_arrivalTimeMap_sub_arrivalTimeMap_le`,
  `Papers.arxiv_2203_07164.norm_trajectory_sub_le`,
  `Papers.arxiv_2203_07164.eLpNorm_trajectory_sub_le`,
  `Papers.arxiv_2203_07164.stability_trajectory`:
  explicit constant, pointwise, and $L^\infty(0, T)$ trajectory stability (Theorem 4.3,
  ).

## Source correspondence

* `main.tex` (`arXiv:2203.07164`):
  * Theorem 4.1 (, lines 376–400): `abs_wavefrontArrivalTime_sub_le`,
    `stability_wavefrontArrivalTime`.
  * Theorem 4.2 (, lines 401–444): `retardedTimeStabilityConst`,
    `abs_retardedTime_sub_le`, `abs_reconstructedRetardedTime_sub_le`,
    `eLpNorm_retardedTime_sub_le`, `stability_retardedTime`.
  * Theorem 4.3 (, lines 445–499): `trajectoryStabilityConst`,
    `abs_arrivalTimeMap_sub_arrivalTimeMap_le`, `norm_trajectory_sub_le`,
    `eLpNorm_trajectory_sub_le`, `stability_trajectory`.

## Formalization Notes

* In Theorem 4.3 (, line 453), the stated constant
  $C = C(\Omega, \lambda, T, c, c_0, D)$ omits dependence on the observation points
  $\{x_i\}_{1 \le i \le 6}$ (line 495 incurs $\|X^{-1}\|_\infty$). Here `stability_trajectory`
  states the sharp repaired dependence $C = C(\Omega, \lambda, T, c, c_0, D, x)$; the sharpness
  disproof showing no observation-point-independent constant exists is formalized in
  `Papers.arxiv_2203_07164.StabilitySharpness`.
-/

public section

noncomputable section

open Filter LienardWiechert MeasureTheory Metric Set TauCeti Topology WithLp
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2203_07164

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Auxiliary $L^\infty$ integral and essential-supremum lemmas -/

section LInfHelpers

private lemma eLpNorm_top_sub_comm {α : Type*} {m₀ : MeasurableSpace α} {μ : Measure α}
    (f g : α → ℝ) : eLpNorm (fun t ↦ f t - g t) ⊤ μ = eLpNorm (fun t ↦ g t - f t) ⊤ μ := by
  have h : (fun t ↦ f t - g t) = -(fun t ↦ g t - f t) := by ext t; simp
  rw [h, eLpNorm_neg]

private lemma le_obsHorizon_and_pos {Ω D : Set E3} {T c : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hc : 0 < c) :
    T ≤ obsHorizon Ω D T c ∧ 0 < obsHorizon Ω D T c := by
  have hle : T ≤ obsHorizon Ω D T c := by
    rw [obsHorizon_apply]; linarith [propagationThreshold_nonneg hΩ_open hΩ_bdd hD_sub hc]
  exact ⟨hle, hT_pos.trans_le hle⟩

private lemma norm_sub_zero_div_lt_obsHorizon {Ω D : Set E3} {T c : ℝ} {x : E3} {b : ℝ → E3}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω)
    (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hx : x ∈ frontier Ω)
    (hb0 : b 0 ∈ D) : ‖x - b 0‖ / c < obsHorizon Ω D T c :=
  ((div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hb0).trans_lt hT).trans_le
    (le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc).1

private lemma ae_abs_le_eLpNorm_top_toReal {f : ℝ → ℝ} {S : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo 0 S))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 S)),
      |f t| ≤ (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S))).toReal := by
  have hne : eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S)) ≠ ⊤ := hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Ioo 0 S))] with t ht
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_toReal hne] at ht
  exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg |>.mp ht

private lemma integrableOn_abs_Ioo_of_memLp_top {f : ℝ → ℝ} {S a b : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo 0 S))) (ha : 0 ≤ a) (hb : b ≤ S) :
    IntegrableOn (fun t ↦ |f t|) (Set.Ioo a b) volume := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 S := Set.Ioo_subset_Ioo ha hb
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hmem_sub : MemLp f ⊤ (volume.restrict (Set.Ioo a b)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  exact (hmem_sub.integrable le_top).abs

private lemma intervalIntegral_abs_le_mul_eLpNorm_top {f : ℝ → ℝ} {S a b : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo 0 S))) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
    ∫ t in a..b, |f t| ≤ (b - a) * (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S))).toReal := by
  set M := (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S))).toReal
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 S := Set.Ioo_subset_Ioo ha hb
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), |f t| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_abs_le_eLpNorm_top_toReal hf)
  have hfin : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hint_abs := integrableOn_abs_Ioo_of_memLp_top hf ha hb
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc
    ∫ t in Set.Ioo a b, |f t| ≤ ∫ _ in Set.Ioo a b, M :=
      setIntegral_mono_ae_restrict hint_abs (integrableOn_const (hs := hfin)) hae
    _ = (b - a) * M := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab]

private lemma eLpNorm_top_toReal_le_of_continuousOn_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b M : ℝ} (hM : 0 ≤ M) (hf : ContinuousOn f (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M) :
    (eLpNorm f ⊤ (volume.restrict (Set.Ioo a b))).toReal ≤ M := by
  have hae_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)) :=
    (hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hle : eLpNorm f ⊤ (volume.restrict (Set.Ioo a b)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hae_meas]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbound t (Set.Ioo_subset_Icc_self ht)
  exact ENNReal.toReal_le_of_le_ofReal hM hle

end LInfHelpers

/-! ### Stability estimate of wavefront arrival times -/

section WavefrontStability

variable {Ω D : Set E3} {T c c₀ lam : ℝ} {b b₂ : ℝ → E3}

private lemma wavefrontArrivalTime_sub_le_of_lt {x : E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω) (hlt : ‖x - b₂ 0‖ / c < ‖x - b 0‖ / c) :
    ‖x - b 0‖ / c - ‖x - b₂ 0‖ / c ≤
      (8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / lam) *
        (eLpNorm (fun t ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ x t -
          movingSourceField c lam (obsHorizon Ω D T c) b x t)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  set T_obs := obsHorizon Ω D T c
  set t₁ := ‖x - b 0‖ / c
  set t₂ := ‖x - b₂ 0‖ / c
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have ht₁_lt : t₁ < T_obs := norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub hT_pos hT hc hx
    (hbD ⟨le_rfl, hT_obs_pos.le⟩)
  have ht₂_pos : 0 < t₂ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx
      (hb₂D ⟨le_rfl, hT_obs_pos.le⟩)))) hc
  have hdiam_pos : 0 < Metric.diam Ω :=
    (frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
      ⟨b 0, hD_sub (subset_closure (hbD ⟨le_rfl, hT_obs_pos.le⟩))⟩).2
  have hmem_diff : MemLp (fun t ↦ movingSourceField c lam T_obs b₂ x t -
      movingSourceField c lam T_obs b x t) ⊤ (volume.restrict (Set.Ioo 0 T_obs)) :=
    (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1 hb₂D hderiv₂
      hx).1.sub
      (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD hderiv
        hx).1
  have ht₁_le_exit₂ : t₁ ≤ exitArrivalTime c b₂ T_obs x := by
    rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x - b₂ T_obs)) hc.le]
  have hlow : ∀ s ∈ Set.Ioo t₂ t₁,
      lam / (8 * Real.pi * Metric.diam Ω) ≤
        |movingSourceField c lam T_obs b₂ x s - movingSourceField c lam T_obs b x s| := by
    intro s hs
    rw [movingSourceField_eq_zero_of_lt hT_obs_pos hc hc₀c hb_c1 hderiv lam hs.2, sub_zero]
    have hge := movingSourceField_ge_of_mem_Icc hΩ_open hΩ_bdd hD_sub hT_obs_pos hc hc₀c hlam
      hb₂_c1 hb₂D hderiv₂ hx ⟨hs.1.le, hs.2.le.trans ht₁_le_exit₂⟩
    rw [abs_of_nonneg (le_trans (by positivity) hge)]
    exact hge
  have hfin : volume (Set.Ioo t₂ t₁) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hInt_le : (t₁ - t₂) * (lam / (8 * Real.pi * Metric.diam Ω)) ≤
      ∫ s in t₂..t₁,
        |movingSourceField c lam T_obs b₂ x s - movingSourceField c lam T_obs b x s| := by
    rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hint_abs := integrableOn_abs_Ioo_of_memLp_top hmem_diff ht₂_pos.le ht₁_lt.le
    calc
      (t₁ - t₂) * (lam / (8 * Real.pi * Metric.diam Ω))
          = ∫ _ in Set.Ioo t₂ t₁, lam / (8 * Real.pi * Metric.diam Ω) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlt.le]
      _ ≤ ∫ s in Set.Ioo t₂ t₁,
            |movingSourceField c lam T_obs b₂ x s - movingSourceField c lam T_obs b x s| :=
          setIntegral_mono_on (integrableOn_const (hs := hfin)) hint_abs measurableSet_Ioo hlow
  have hInt_ub := intervalIntegral_abs_le_mul_eLpNorm_top hmem_diff ht₂_pos.le hlt.le ht₁_lt.le
  have hcomb : (t₁ - t₂) * (lam / (8 * Real.pi * Metric.diam Ω)) ≤
      T_obs * (eLpNorm (fun t ↦ movingSourceField c lam T_obs b₂ x t -
        movingSourceField c lam T_obs b x t) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal :=
    hInt_le.trans (hInt_ub.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg))
  have hfac_pos : 0 < lam / (8 * Real.pi * Metric.diam Ω) := by positivity
  calc
    t₁ - t₂ = ((t₁ - t₂) * (lam / (8 * Real.pi * Metric.diam Ω))) /
        (lam / (8 * Real.pi * Metric.diam Ω)) := by field_simp [hfac_pos.ne']
    _ ≤ (T_obs * (eLpNorm (fun t ↦ movingSourceField c lam T_obs b₂ x t -
          movingSourceField c lam T_obs b x t) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal) /
        (lam / (8 * Real.pi * Metric.diam Ω)) := div_le_div_of_nonneg_right hcomb hfac_pos.le
    _ = (8 * Real.pi * T_obs * Metric.diam Ω / lam) *
        (eLpNorm (fun t ↦ movingSourceField c lam T_obs b₂ x t -
          movingSourceField c lam T_obs b x t) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal := by
      field_simp [hlam.ne', Real.pi_ne_zero, hdiam_pos.ne']

/-- Wavefront arrival time stability (single-point form): for any `x ∈ frontier Ω`,
the wavefront arrival times `t_x` and `t̃_x` satisfy
`|t_x - t̃_x| ≤ (8π T_obs diam(Ω) / lam) * ‖φ̃(x, ·) - φ(x, ·)‖_{L^∞(0, T_obs)}`. -/
theorem abs_wavefrontArrivalTime_sub_le {x : E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω) :
    |wavefrontArrivalTime (obsHorizon Ω D T c) (movingSourceField c lam (obsHorizon Ω D T c) b) x -
      wavefrontArrivalTime (obsHorizon Ω D T c)
        (movingSourceField c lam (obsHorizon Ω D T c) b₂) x| ≤
      (8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / lam) *
        (eLpNorm (fun t ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ x t -
          movingSourceField c lam (obsHorizon Ω D T c) b x t)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  set T_obs := obsHorizon Ω D T c
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have ht₁_le : ‖x - b 0‖ / c ≤ T_obs := (norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub
    hT_pos hT hc hx (hbD ⟨le_rfl, hT_obs_pos.le⟩)).le
  have ht₂_le : ‖x - b₂ 0‖ / c ≤ T_obs := (norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub
    hT_pos hT hc hx (hb₂D ⟨le_rfl, hT_obs_pos.le⟩)).le
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD
      hderiv hx ht₁_le,
    wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1 hb₂D
      hderiv₂ hx ht₂_le]
  rcases lt_trichotomy (‖x - b₂ 0‖ / c) (‖x - b 0‖ / c) with hlt | heq | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact wavefrontArrivalTime_sub_le_of_lt hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD
      hderiv hb₂_c1 hb₂D hderiv₂ hx hlt
  · rw [heq, sub_self, abs_zero]
    have hdiam : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt), eLpNorm_top_sub_comm]
    exact wavefrontArrivalTime_sub_le_of_lt hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb₂_c1 hb₂D
      hderiv₂ hb_c1 hbD hderiv hx hgt

/-- Wavefront arrival time stability (six-point form): for any six boundary points
`x : Fin 6 → E3` on `frontier Ω` (in particular when `obsMatrix x` is invertible), every `i` obeys
`|t_{x_i} - t̃_{x_i}| ≤ (8π T_obs diam(Ω) / lam) * ‖φ̃(x_i, ·) - φ(x_i, ·)‖_{L^∞(0, T_obs)}`. -/
theorem stability_wavefrontArrivalTime {x : Fin 6 → E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : ∀ i : Fin 6, x i ∈ frontier Ω) :
    ∀ i : Fin 6,
      |wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b) (x i) -
        wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b₂) (x i)| ≤
        (8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / lam) *
          (eLpNorm (fun t ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x i) t -
            movingSourceField c lam (obsHorizon Ω D T c) b (x i) t)
            ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal :=
  fun i ↦ abs_wavefrontArrivalTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD
    hderiv hb₂_c1 hb₂D hderiv₂ (hx i)

end WavefrontStability

/-! ### Stability estimate for retarded time `r(x_i, ·)` -/

section RetardedTimeStability

variable {Ω D : Set E3} {T c c₀ lam : ℝ} {b b₂ : ℝ → E3}

/-- Explicit positive retarded-time stability constant $C_r(\Omega, \lambda, T, c, c_0, D)$,
independent of boundary observation points and trajectories. -/
def retardedTimeStabilityConst (Ω D : Set E3) (lam T c c₀ : ℝ) : ℝ :=
  8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / (lam * (1 - c₀ / c)) +
    4 * Real.pi * c * (obsHorizon Ω D T c) ^ 2 / lam

theorem retardedTimeStabilityConst_def (Ω D : Set E3) (lam T c c₀ : ℝ) :
    retardedTimeStabilityConst Ω D lam T c c₀ =
      8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / (lam * (1 - c₀ / c)) +
        4 * Real.pi * c * (obsHorizon Ω D T c) ^ 2 / lam := by rfl

/-- Strict positivity of `retardedTimeStabilityConst` under the standing geometric and subsonic
hypotheses. -/
theorem retardedTimeStabilityConst_pos (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam) :
    0 < retardedTimeStabilityConst Ω D lam T c c₀ := by
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have h1c : 0 < 1 - c₀ / c := sub_pos.mpr ((div_lt_one hc).mpr hc₀c)
  have hdiam : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
  rw [retardedTimeStabilityConst_def]
  have hterm1 : 0 ≤ 8 * Real.pi * obsHorizon Ω D T c * Metric.diam Ω / (lam * (1 - c₀ / c)) := by
    positivity
  have hterm2 : 0 < 4 * Real.pi * c * (obsHorizon Ω D T c) ^ 2 / lam := by positivity
  linarith

private lemma lip_obs (hT_obs_pos : 0 < obsHorizon Ω D T c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) :
    LipschitzWith ⟨c₀, nonneg_of_norm_derivWithin_le hT_obs_pos.le hderiv⟩
      (tangentExtendIcc 0 (obsHorizon Ω D T c) b) :=
  lipschitzWith_tangentExtendIcc hT_obs_pos (nonneg_of_norm_derivWithin_le hT_obs_pos.le hderiv)
    hb_c1 hderiv

private lemma abs_retardedTime_sub_le_of_le {x : E3} {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω) (hle_t : ‖x - b₂ 0‖ / c ≤ ‖x - b 0‖ / c)
    (ht : t ∈ Set.Icc (‖x - b₂ 0‖ / c) (obsHorizon Ω D T c)) :
    |retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
      retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t| ≤
      retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b x s -
          movingSourceField c lam (obsHorizon Ω D T c) b₂ x s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  set T_obs := obsHorizon Ω D T c
  set t₁ := ‖x - b 0‖ / c
  set t₂ := ‖x - b₂ 0‖ / c
  set r₁ := retardedTime c (tangentExtendIcc 0 T_obs b) x
  set r₂ := retardedTime c (tangentExtendIcc 0 T_obs b₂) x
  set φ₁ := movingSourceField c lam T_obs b x
  set φ₂ := movingSourceField c lam T_obs b₂ x
  set ess := (eLpNorm (fun s ↦ φ₁ s - φ₂ s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have h1c_pos : 0 < 1 - c₀ / c := sub_pos.mpr ((div_lt_one hc).mpr hc₀c)
  have ht₁_lt : t₁ < T_obs := norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub hT_pos hT hc hx
    (hbD ⟨le_rfl, hT_obs_pos.le⟩)
  have ht₂_lt : t₂ < T_obs := hle_t.trans_lt ht₁_lt
  have ht₁_pos : 0 < t₁ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx
      (hbD ⟨le_rfl, hT_obs_pos.le⟩)))) hc
  have hlip₁ := lip_obs hT_obs_pos hb_c1 hderiv
  have hlip₂ := lip_obs hT_obs_pos hb₂_c1 hderiv₂
  have hwf₁ := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1
    hbD hderiv hx ht₁_lt.le
  have hwf₂ := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1
    hb₂D hderiv₂ hx ht₂_lt.le
  have hr₁_zero : r₁ t₁ = 0 := by
    have h0 := retardedTime_at_wavefrontArrivalTime hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD
      hderiv hx ht₁_lt.le
    simpa only [hwf₁] using h0
  have hr₂_zero : r₂ t₂ = 0 := by
    have h0 := retardedTime_at_wavefrontArrivalTime hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1
      hb₂D hderiv₂ hx ht₂_lt.le
    simpa only [hwf₂] using h0
  have htx_stab : t₁ - t₂ ≤ (8 * Real.pi * T_obs * Metric.diam Ω / lam) * ess := by
    have habs := abs_wavefrontArrivalTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1
      hbD hderiv hb₂_c1 hb₂D hderiv₂ hx
    rw [hwf₁, hwf₂, abs_of_nonneg (sub_nonneg.mpr hle_t), eLpNorm_top_sub_comm] at habs
    exact habs
  have hterm1_bound : (1 - c₀ / c)⁻¹ * (t₁ - t₂) ≤
      (8 * Real.pi * T_obs * Metric.diam Ω / (lam * (1 - c₀ / c))) * ess := by
    calc
      (1 - c₀ / c)⁻¹ * (t₁ - t₂)
          ≤ (1 - c₀ / c)⁻¹ * ((8 * Real.pi * T_obs * Metric.diam Ω / lam) * ess) :=
            mul_le_mul_of_nonneg_left htx_stab (inv_nonneg.mpr h1c_pos.le)
      _ = (8 * Real.pi * T_obs * Metric.diam Ω / (lam * (1 - c₀ / c))) * ess := by
            field_simp [hlam.ne', h1c_pos.ne']
  rcases le_or_gt t t₁ with ht_le | ht_gt
  · -- Case 2: `t ∈ [t₂, t₁]`
    have hlip_r₁ : |r₁ t| ≤ (1 - c₀ / c)⁻¹ * (t₁ - t) := by
      have h := abs_retardedTime_sub_le_time hc hlip₁ hc₀c x t t₁
      change |r₁ t - r₁ t₁| ≤ (1 - c₀ / c)⁻¹ * |t - t₁| at h
      rwa [hr₁_zero, sub_zero, abs_sub_comm t t₁, abs_of_nonneg (sub_nonneg.mpr ht_le)] at h
    have hlip_r₂ : |r₂ t| ≤ (1 - c₀ / c)⁻¹ * (t - t₂) := by
      have h := abs_retardedTime_sub_le_time hc hlip₂ hc₀c x t t₂
      change |r₂ t - r₂ t₂| ≤ (1 - c₀ / c)⁻¹ * |t - t₂| at h
      rwa [hr₂_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    have hsum : |r₁ t - r₂ t| ≤ (1 - c₀ / c)⁻¹ * (t₁ - t₂) := by
      calc
        |r₁ t - r₂ t| ≤ |r₁ t| + |r₂ t| := abs_sub _ _
        _ ≤ (1 - c₀ / c)⁻¹ * (t₁ - t) + (1 - c₀ / c)⁻¹ * (t - t₂) := add_le_add hlip_r₁ hlip_r₂
        _ = (1 - c₀ / c)⁻¹ * (t₁ - t₂) := by ring
    refine hsum.trans (hterm1_bound.trans ?_)
    rw [retardedTimeStabilityConst_def, add_mul]
    have hnonneg : 0 ≤ (4 * Real.pi * c * T_obs ^ 2 / lam) * ess :=
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    linarith
  · -- Case 1: `t ∈ (t₁, T_obs]` via integrating factor on `[t₁, t]`
    have hode₁ := isRetardedODESolOn_retardedTime_Icc hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1
      hbD hderiv hx ht₁_lt
    have hode₂ := isRetardedODESolOn_retardedTime_Icc hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1
      hb₂D hderiv₂ hx ht₂_lt
    rw [hwf₁, isRetardedODESolOn_def] at hode₁
    rw [hwf₂, isRetardedODESolOn_def] at hode₂
    have hT_obs_le_exit₁ : T_obs ≤ exitArrivalTime c b T_obs x := by
      rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x - b T_obs)) hc.le]
    have hT_obs_le_exit₂ : T_obs ≤ exitArrivalTime c b₂ T_obs x := by
      rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x - b₂ T_obs)) hc.le]
    have hφ₁_cont : ContinuousOn φ₁ (Set.Icc t₁ T_obs) :=
      (continuousOn_movingSourceField_postWavefront hΩ_open hD_sub hT_obs_pos hc hc₀c hb_c1 hbD
        hderiv hx lam).mono (Set.Icc_subset_Icc_right hT_obs_le_exit₁)
    have hφ₂_cont : ContinuousOn φ₂ (Set.Icc t₁ T_obs) :=
      (continuousOn_movingSourceField_postWavefront hΩ_open hD_sub hT_obs_pos hc hc₀c hb₂_c1 hb₂D
        hderiv₂ hx lam).mono (Set.Icc_subset_Icc hle_t hT_obs_le_exit₂)
    let p_c : ℝ → ℝ := fun u ↦ 4 * Real.pi * c * φ₁ (max t₁ (min T_obs u)) / lam
    have hp_cont : Continuous p_c :=
      ((continuousOn_const.mul hφ₁_cont).div_const lam).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
          ⟨le_max_left _ _, max_le ht₁_lt.le (min_le_left _ _)⟩
    have hp_nonneg : ∀ u : ℝ, 0 ≤ p_c u := fun u ↦ by
      have hmem : max t₁ (min T_obs u) ∈ Set.Icc t₁ T_obs :=
        ⟨le_max_left _ _, max_le ht₁_lt.le (min_le_left _ _)⟩
      have hφ_nn := (movingSourceField_bounds_of_le_exitArrivalTime hΩ_open hΩ_bdd hD_sub
        hT_obs_pos hc hc₀c hlam hb_c1 hbD hderiv hx (hmem.2.trans hT_obs_le_exit₁)).1
      exact div_nonneg (mul_nonneg (by positivity) hφ_nn) hlam.le
    let E : ℝ → ℝ := fun u ↦ Real.exp (∫ v in t₁..u, p_c v)
    have hE_deriv : ∀ u : ℝ, HasDerivAt E (p_c u * E u) u := fun u ↦ by
      simpa only [E, mul_comm] using
        (intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable t₁ u)
          (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt).exp
    have hE_mono : ∀ s ∈ Set.Icc t₁ t, E s ≤ E t := fun s hs ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable (μ := (volume : Measure ℝ)) t₁ s)
        (hp_cont.intervalIntegrable (μ := (volume : Measure ℝ)) s t)
      have hnn : 0 ≤ ∫ v in s..t, p_c v :=
        intervalIntegral.integral_nonneg (μ := (volume : Measure ℝ)) hs.2 fun v _ ↦ hp_nonneg v
      change ∫ v in t₁..s, p_c v ≤ ∫ v in t₁..t, p_c v
      linarith
    have hEt₁ : E t₁ = 1 := by simp [E]
    have h1_le_Et : 1 ≤ E t := hEt₁ ▸ hE_mono t₁ ⟨le_rfl, ht_gt.le⟩
    have hsub₁ : Set.Icc t₁ t ⊆ Set.Icc t₁ T_obs := Set.Icc_subset_Icc_right ht.2
    have hsub₂ : Set.Icc t₁ t ⊆ Set.Icc t₂ T_obs := Set.Icc_subset_Icc hle_t ht.2
    let g : ℝ → ℝ := fun s ↦ E s * ((4 * Real.pi * c / lam) * (φ₁ s - φ₂ s) * (s - r₂ s))
    have hEw_cont : ContinuousOn (fun s ↦ E s * (r₁ s - r₂ s)) (Set.Icc t₁ t) :=
      (continuous_iff_continuousAt.mpr fun u ↦ (hE_deriv u).continuousAt).continuousOn.mul
        ((hode₁.1.continuousOn.mono hsub₁).sub (hode₂.1.continuousOn.mono hsub₂))
    have hg_cont : ContinuousOn g (Set.Icc t₁ t) :=
      ((continuous_iff_continuousAt.mpr fun u ↦ (hE_deriv u).continuousAt).continuousOn).mul
        ((continuousOn_const.mul ((hφ₁_cont.mono hsub₁).sub (hφ₂_cont.mono hsub₁))).mul
          (continuousOn_id.sub (hode₂.1.continuousOn.mono hsub₂)))
    have hEw_deriv : ∀ s ∈ Set.Ioo t₁ t, HasDerivAt (fun u ↦ E u * (r₁ u - r₂ u)) (g s) s := by
      intro s hs
      have hs₁ : s ∈ interior (Set.Icc t₁ T_obs) := by
        rw [interior_Icc]; exact ⟨hs.1, hs.2.trans_le ht.2⟩
      have hs₂ : s ∈ interior (Set.Icc t₂ T_obs) := by
        rw [interior_Icc]; exact ⟨hle_t.trans_lt hs.1, hs.2.trans_le ht.2⟩
      have hdr₁ := (hode₁.1.differentiableOn one_ne_zero s (interior_subset hs₁)).hasDerivWithinAt
        |>.hasDerivAt (mem_interior_iff_mem_nhds.mp hs₁)
      have hdr₂ := (hode₂.1.differentiableOn one_ne_zero s (interior_subset hs₂)).hasDerivWithinAt
        |>.hasDerivAt (mem_interior_iff_mem_nhds.mp hs₂)
      have heq₁ := hode₁.2.2.2 s (interior_subset hs₁)
      have heq₂ := hode₂.2.2.2 s (interior_subset hs₂)
      rw [hdr₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₁_lt s (interior_subset hs₁))]
        at heq₁
      rw [hdr₂.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₂_lt s (interior_subset hs₂))]
        at heq₂
      have hp_eq : p_c s = 4 * Real.pi * c * φ₁ s / lam := by
        simp only [p_c, min_eq_right (hs.2.le.trans ht.2), max_eq_right hs.1.le]
      have hd₁ : derivWithin r₁ (Set.Icc t₁ T_obs) s =
          (4 * Real.pi * c * φ₁ s / lam) * (s - r₁ s) := by linarith
      have hd₂ : derivWithin r₂ (Set.Icc t₂ T_obs) s =
          (4 * Real.pi * c * φ₂ s / lam) * (s - r₂ s) := by linarith
      have hderiv_sub : HasDerivAt (fun u ↦ E u * (r₁ u - r₂ u))
          ((p_c s * E s) * (r₁ s - r₂ s) +
            E s * ((4 * Real.pi * c * φ₁ s / lam) * (s - r₁ s) -
              (4 * Real.pi * c * φ₂ s / lam) * (s - r₂ s))) s :=
        (hE_deriv s).mul
          ((hdr₁.congr_deriv (hdr₁.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc ht₁_lt s (interior_subset hs₁)) ▸ hd₁)).sub
           (hdr₂.congr_deriv (hdr₂.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc ht₂_lt s (interior_subset hs₂)) ▸ hd₂)))
      refine hderiv_sub.congr_deriv ?_
      dsimp only [g]; rw [hp_eq]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_gt.le hEw_cont hEw_deriv
      (hg_cont.intervalIntegrable_of_Icc ht_gt.le)
    have hg_bound : ∀ s ∈ Set.Icc t₁ t,
        |g s| ≤ E t * (4 * Real.pi * c * T_obs / lam) * |φ₁ s - φ₂ s| := by
      intro s hs
      have hr₂_nn : 0 ≤ r₂ s := hode₂.2.1 s (hsub₂ hs)
      have hr₂_le : r₂ s ≤ s := retardedTime_le_self hc hlip₂ hc₀c x s
      have hs_sub : |s - r₂ s| ≤ T_obs := by
        rw [abs_of_nonneg (sub_nonneg.mpr hr₂_le)]; linarith [hs.2, ht.2]
      have hEs_pos : 0 < E s := Real.exp_pos _
      calc
        |g s| = E s * ((4 * Real.pi * c / lam) * |φ₁ s - φ₂ s| * |s - r₂ s|) := by
          dsimp only [g]
          rw [abs_mul, abs_of_pos hEs_pos, abs_mul, abs_mul,
            abs_of_pos (by positivity : 0 < 4 * Real.pi * c / lam)]
        _ ≤ E t * ((4 * Real.pi * c / lam) * |φ₁ s - φ₂ s| * T_obs) := by
          gcongr
          exact hE_mono s hs
        _ = E t * (4 * Real.pi * c * T_obs / lam) * |φ₁ s - φ₂ s| := by ring
    have hmem_diff : MemLp (fun s ↦ φ₁ s - φ₂ s) ⊤ (volume.restrict (Set.Ioo 0 T_obs)) :=
      (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD hderiv
        hx).1.sub
        (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1 hb₂D
          hderiv₂ hx).1
    have hInt_bound : |∫ s in t₁..t, g s| ≤
        E t * (4 * Real.pi * c * T_obs ^ 2 / lam) * ess := by
      calc
        |∫ s in t₁..t, g s| ≤ ∫ s in t₁..t, |g s| :=
          intervalIntegral.abs_integral_le_integral_abs ht_gt.le
        _ ≤ ∫ s in t₁..t, E t * (4 * Real.pi * c * T_obs / lam) * |φ₁ s - φ₂ s| :=
          intervalIntegral.integral_mono_on ht_gt.le
            (hg_cont.abs.intervalIntegrable_of_Icc ht_gt.le)
            ((continuousOn_const.mul ((hφ₁_cont.mono hsub₁).sub
              (hφ₂_cont.mono hsub₁)).abs).intervalIntegrable_of_Icc ht_gt.le)
            hg_bound
        _ = E t * (4 * Real.pi * c * T_obs / lam) * ∫ s in t₁..t, |φ₁ s - φ₂ s| :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ E t * (4 * Real.pi * c * T_obs / lam) * ((t - t₁) * ess) := by
          gcongr
          exact intervalIntegral_abs_le_mul_eLpNorm_top hmem_diff ht₁_pos.le ht_gt.le ht.2
        _ ≤ E t * (4 * Real.pi * c * T_obs / lam) * (T_obs * ess) := by
          have hsub_le : t - t₁ ≤ T_obs := by linarith [ht.2, ht₁_pos]
          gcongr
        _ = E t * (4 * Real.pi * c * T_obs ^ 2 / lam) * ess := by ring
    have hinit : |r₁ t₁ - r₂ t₁| ≤ (1 - c₀ / c)⁻¹ * (t₁ - t₂) := by
      rw [hr₁_zero, zero_sub, abs_neg]
      have h := abs_retardedTime_sub_le_time hc hlip₂ hc₀c x t₁ t₂
      change |r₂ t₁ - r₂ t₂| ≤ (1 - c₀ / c)⁻¹ * |t₁ - t₂| at h
      rwa [hr₂_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle_t)] at h
    have hEt_pos : 0 < E t := Real.exp_pos _
    have hEw_abs : E t * |r₁ t - r₂ t| ≤
        E t * (retardedTimeStabilityConst Ω D lam T c c₀ * ess) := by
      have heq_t : E t * (r₁ t - r₂ t) = (r₁ t₁ - r₂ t₁) + ∫ s in t₁..t, g s := by
        rw [hftc, hEt₁, one_mul]; ring
      have hdiam_nn : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
      have hterm1_nn : 0 ≤ (8 * Real.pi * T_obs * Metric.diam Ω / (lam * (1 - c₀ / c))) * ess :=
        mul_nonneg (by positivity) ENNReal.toReal_nonneg
      calc
        E t * |r₁ t - r₂ t| = |E t * (r₁ t - r₂ t)| := by rw [abs_mul, abs_of_pos hEt_pos]
        _ = |(r₁ t₁ - r₂ t₁) + ∫ s in t₁..t, g s| := by rw [heq_t]
        _ ≤ |r₁ t₁ - r₂ t₁| + |∫ s in t₁..t, g s| := abs_add_le _ _
        _ ≤ 1 * ((8 * Real.pi * T_obs * Metric.diam Ω / (lam * (1 - c₀ / c))) * ess) +
            E t * ((4 * Real.pi * c * T_obs ^ 2 / lam) * ess) := by
          rw [one_mul]
          exact add_le_add (hinit.trans hterm1_bound) (by simpa only [mul_assoc] using hInt_bound)
        _ ≤ E t * ((8 * Real.pi * T_obs * Metric.diam Ω / (lam * (1 - c₀ / c))) * ess) +
            E t * ((4 * Real.pi * c * T_obs ^ 2 / lam) * ess) :=
          add_le_add (mul_le_mul_of_nonneg_right h1_le_Et hterm1_nn) le_rfl
        _ = E t * (retardedTimeStabilityConst Ω D lam T c c₀ * ess) := by
          rw [retardedTimeStabilityConst_def]; ring
    exact le_of_mul_le_mul_left hEw_abs hEt_pos

/-- Pointwise retarded-time stability: for any `x ∈ frontier Ω` and any
`t ∈ [min t_x t̃_x, T_obs]`,
`|r(x, t) - r̃(x, t)| ≤ retardedTimeStabilityConst Ω D lam T c c₀ * ‖φ(x, ·) - φ̃(x, ·)‖_{L^∞}`. -/
theorem abs_retardedTime_sub_le {x : E3} {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc
      (min (wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b) x)
        (wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b₂) x))
      (obsHorizon Ω D T c)) :
    |retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
      retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t| ≤
      retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b x s -
          movingSourceField c lam (obsHorizon Ω D T c) b₂ x s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  set T_obs := obsHorizon Ω D T c
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have ht₁_le : ‖x - b 0‖ / c ≤ T_obs := (norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub
    hT_pos hT hc hx (hbD ⟨le_rfl, hT_obs_pos.le⟩)).le
  have ht₂_le : ‖x - b₂ 0‖ / c ≤ T_obs := (norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub
    hT_pos hT hc hx (hb₂D ⟨le_rfl, hT_obs_pos.le⟩)).le
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD
      hderiv hx ht₁_le,
    wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb₂_c1 hb₂D
      hderiv₂ hx ht₂_le] at ht
  rcases le_total (‖x - b₂ 0‖ / c) (‖x - b 0‖ / c) with hle | hge
  · rw [min_eq_right hle] at ht
    exact abs_retardedTime_sub_le_of_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD
      hderiv hb₂_c1 hb₂D hderiv₂ hx hle ht
  · rw [min_eq_left hge] at ht
    rw [abs_sub_comm, eLpNorm_top_sub_comm]
    exact abs_retardedTime_sub_le_of_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb₂_c1 hb₂D
      hderiv₂ hb_c1 hbD hderiv hx hge ht

/-- Pointwise stability for the causal reconstructed retarded time `max 0 (r(x, t))`. -/
theorem abs_reconstructedRetardedTime_sub_le {x : E3} {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc
      (min (wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b) x)
        (wavefrontArrivalTime (obsHorizon Ω D T c)
          (movingSourceField c lam (obsHorizon Ω D T c) b₂) x))
      (obsHorizon Ω D T c)) :
    |reconstructedRetardedTime c (obsHorizon Ω D T c) b x t -
      reconstructedRetardedTime c (obsHorizon Ω D T c) b₂ x t| ≤
      retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b x s -
          movingSourceField c lam (obsHorizon Ω D T c) b₂ x s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  have hmax : |reconstructedRetardedTime c (obsHorizon Ω D T c) b x t -
      reconstructedRetardedTime c (obsHorizon Ω D T c) b₂ x t| ≤
      |retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
        retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t| := by
    simp only [reconstructedRetardedTime_apply, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
        retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t),
        neg_le_abs (retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
        retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t)]
  exact hmax.trans (abs_retardedTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD
    hderiv hb₂_c1 hb₂D hderiv₂ hx ht)

/-- Explicit-constant $L^\infty(t_{0}, T_{\mathrm{obs}})$ retarded-time stability bound. -/
theorem eLpNorm_retardedTime_sub_le {x : E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : x ∈ frontier Ω) :
    (eLpNorm (fun t ↦ retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) x t -
        retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) x t) ⊤
      (volume.restrict (Set.Ioo
        (min (wavefrontArrivalTime (obsHorizon Ω D T c)
            (movingSourceField c lam (obsHorizon Ω D T c) b) x)
          (wavefrontArrivalTime (obsHorizon Ω D T c)
            (movingSourceField c lam (obsHorizon Ω D T c) b₂) x))
        (obsHorizon Ω D T c)))).toReal ≤
      retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b x s -
          movingSourceField c lam (obsHorizon Ω D T c) b₂ x s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have hC_pos := retardedTimeStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam
  refine eLpNorm_top_toReal_le_of_continuousOn_bound (mul_nonneg hC_pos.le ENNReal.toReal_nonneg)
    ((continuous_retardedTime hc (lip_obs hT_obs_pos hb_c1 hderiv) hc₀c x).sub
      (continuous_retardedTime hc (lip_obs hT_obs_pos hb₂_c1 hderiv₂) hc₀c x)).continuousOn
    fun t ht ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_retardedTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD hderiv
    hb₂_c1 hb₂D hderiv₂ hx ht

/-- Uniform retarded-time stability: there exists a strictly positive constant
`C = C(Ω, lam, T, c, c₀, D) > 0` (independent of the boundary points `x` and trajectories `b, b₂`)
such that for all invertible six-point configurations `x` on `frontier Ω`, all admissible
subsonic trajectories `b, b₂` on `[0, T_obs]`, and every `i : Fin 6`,
`‖r(x_i, ·) - r̃(x_i, ·)‖_{L^∞(t_{0,i}, T_obs)} ≤ C * ‖φ(x_i, ·) - φ̃(x_i, ·)‖_{L^∞(0, T_obs)}`. -/
theorem stability_retardedTime (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin 6 → E3), (∀ i : Fin 6, x i ∈ frontier Ω) →
      IsUnit (obsMatrix x) → ∀ (b b₂ : ℝ → E3),
        ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)) →
        Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D →
        (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
          ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
        ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)) →
        Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D →
        (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
          ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
        ∀ i : Fin 6,
          (eLpNorm (fun t ↦ retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b) (x i) t -
              retardedTime c (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂) (x i) t) ⊤
            (volume.restrict (Set.Ioo
              (min (wavefrontArrivalTime (obsHorizon Ω D T c)
                  (movingSourceField c lam (obsHorizon Ω D T c) b) (x i))
                (wavefrontArrivalTime (obsHorizon Ω D T c)
                  (movingSourceField c lam (obsHorizon Ω D T c) b₂) (x i)))
              (obsHorizon Ω D T c)))).toReal ≤
            C * (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b (x i) s -
              movingSourceField c lam (obsHorizon Ω D T c) b₂ (x i) s)
              ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal :=
  ⟨retardedTimeStabilityConst Ω D lam T c c₀,
    retardedTimeStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam,
    fun _ hx _ _ _ hb_c1 hbD hderiv hb₂_c1 hb₂D hderiv₂ i ↦
      eLpNorm_retardedTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD hderiv
        hb₂_c1 hb₂D hderiv₂ (hx i)⟩

end RetardedTimeStability

/-! ### Stability estimate for trajectory `b` -/

section TrajectoryStability

variable {Ω D : Set E3} {T c c₀ lam : ℝ} {b b₂ : ℝ → E3} {x : Fin 6 → E3}

/-- Explicit positive trajectory stability constant $C_{\mathrm{traj}}(\Omega, \lambda, T, c, c_0,
D, x)$, exhibiting the dependence on the observation points `x` through
`∑ i, ∑ k, |(obsMatrix x)⁻¹ i k|`. -/
def trajectoryStabilityConst (Ω D : Set E3) (lam T c c₀ : ℝ) (x : Fin 6 → E3) : ℝ :=
  2 * (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * obsHorizon Ω D T c *
    retardedTimeStabilityConst Ω D lam T c c₀

theorem trajectoryStabilityConst_def (Ω D : Set E3) (lam T c c₀ : ℝ) (x : Fin 6 → E3) :
    trajectoryStabilityConst Ω D lam T c c₀ x =
      2 * (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * obsHorizon Ω D T c *
        retardedTimeStabilityConst Ω D lam T c c₀ := by rfl

/-- Strict positivity of `trajectoryStabilityConst` whenever `obsMatrix x` is invertible. -/
theorem trajectoryStabilityConst_pos (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hX : IsUnit (obsMatrix x)) :
    0 < trajectoryStabilityConst Ω D lam T c c₀ x := by
  have ⟨_, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have hinv := sum_abs_inv_obsMatrix_pos hX
  have hCr := retardedTimeStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam
  rw [trajectoryStabilityConst_def]
  positivity

/-- Arrival-time perturbation bound: for `p ∈ frontier Ω` and `τ ∈ [0, T]`,
`|t_{p, τ} - t̃_{p, τ}| ≤ 2 * C_r * ‖φ̃(p, ·) - φ(p, ·)‖_{L^∞(0, T_obs)}`. -/
theorem abs_arrivalTimeMap_sub_arrivalTimeMap_le {p : E3} {τ : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hp : p ∈ frontier Ω) (hτ : τ ∈ Set.Icc 0 T) :
    |arrivalTimeMap c b p τ - arrivalTimeMap c b₂ p τ| ≤
      2 * retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ p s -
          movingSourceField c lam (obsHorizon Ω D T c) b p s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal := by
  set T_obs := obsHorizon Ω D T c
  have ⟨hT_le, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have hτ_obs : τ ∈ Set.Icc 0 T_obs := Set.Icc_subset_Icc_right hT_le hτ
  have hlip₂ := lip_obs hT_obs_pos hb₂_c1 hderiv₂
  set t₁ := arrivalTimeMap c b p τ
  set r₂_at := retardedTime c (tangentExtendIcc 0 T_obs b₂) p t₁
  have ht₁_eq : t₁ = arrivalTimeMap c (tangentExtendIcc 0 T_obs b₂) p r₂_at :=
    (arrivalTimeMap_retardedTime hc hlip₂ hc₀c p t₁).symm
  have ht₂_eq : arrivalTimeMap c b₂ p τ = arrivalTimeMap c (tangentExtendIcc 0 T_obs b₂) p τ := by
    rw [arrivalTimeMap_apply, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 T_obs b₂ hτ_obs]
  have hlip_arr : |t₁ - arrivalTimeMap c b₂ p τ| ≤ (1 + c₀ / c) * |r₂_at - τ| := by
    rw [ht₁_eq, ht₂_eq, arrivalTimeMap_apply, arrivalTimeMap_apply]
    have htri : |r₂_at + ‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ / c -
        (τ + ‖p - tangentExtendIcc 0 T_obs b₂ τ‖ / c)| ≤
        |r₂_at - τ| + |‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ -
          ‖p - tangentExtendIcc 0 T_obs b₂ τ‖| / c := by
      have hrew : r₂_at + ‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ / c -
          (τ + ‖p - tangentExtendIcc 0 T_obs b₂ τ‖ / c) =
          (r₂_at - τ) + (‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ -
            ‖p - tangentExtendIcc 0 T_obs b₂ τ‖) / c := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hc])
    have hnorm : |‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ -
        ‖p - tangentExtendIcc 0 T_obs b₂ τ‖| ≤ c₀ * |r₂_at - τ| := calc
      |‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ - ‖p - tangentExtendIcc 0 T_obs b₂ τ‖|
          ≤ ‖(p - tangentExtendIcc 0 T_obs b₂ r₂_at) -
              (p - tangentExtendIcc 0 T_obs b₂ τ)‖ := abs_norm_sub_norm_le _ _
      _ = dist (tangentExtendIcc 0 T_obs b₂ τ) (tangentExtendIcc 0 T_obs b₂ r₂_at) := by
          rw [sub_sub_sub_cancel_left, dist_eq_norm]
      _ ≤ c₀ * dist τ r₂_at := hlip₂.dist_le_mul τ r₂_at
      _ = c₀ * |r₂_at - τ| := by rw [Real.dist_eq, abs_sub_comm]
    have hle' : |‖p - tangentExtendIcc 0 T_obs b₂ r₂_at‖ -
        ‖p - tangentExtendIcc 0 T_obs b₂ τ‖| / c ≤ (c₀ / c) * |r₂_at - τ| := by
      calc
        _ ≤ (c₀ * |r₂_at - τ|) / c := div_le_div_of_nonneg_right hnorm hc.le
        _ = (c₀ / c) * |r₂_at - τ| := by ring
    calc
      _ ≤ |r₂_at - τ| + (c₀ / c) * |r₂_at - τ| := htri.trans (add_le_add_right hle' _)
      _ = (1 + c₀ / c) * |r₂_at - τ| := by ring
  have h1c_le_2 : 1 + c₀ / c ≤ 2 := by linarith [(div_lt_one hc).mpr hc₀c]
  have hτ_eq_r₁ : τ = retardedTime c (tangentExtendIcc 0 T_obs b) p t₁ :=
    (retardedTime_arrivalTimeMap_of_mem_Icc hT_obs_pos hc hc₀c hb_c1 hderiv hτ_obs).symm
  have ht₁_le_obs : t₁ ≤ T_obs :=
    (arrivalTimeMap_mem_Icc_obsHorizon hΩ_bdd hD_sub hc hp hτ (hbD hτ_obs)).2
  have ht₁_ge_wf : wavefrontArrivalTime T_obs (movingSourceField c lam T_obs b) p ≤ t₁ := by
    have htx_le : ‖p - b 0‖ / c ≤ T_obs := (norm_sub_zero_div_lt_obsHorizon hΩ_open hΩ_bdd hD_sub
      hT_pos hT hc hp (hbD ⟨le_rfl, hT_obs_pos.le⟩)).le
    rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD
      hderiv hp htx_le]
    exact (arrivalTimeMap_mem_Icc_exitArrivalTime (x := p) hT_obs_pos hc hc₀c hb_c1 hderiv hτ_obs).1
  have hr_diff : |r₂_at - τ| ≤ retardedTimeStabilityConst Ω D lam T c c₀ *
      (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ p s -
        movingSourceField c lam T_obs b p s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal := by
    rw [hτ_eq_r₁, abs_sub_comm, eLpNorm_top_sub_comm]
    exact abs_retardedTime_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD hderiv
      hb₂_c1 hb₂D hderiv₂ hp ⟨(min_le_left _ _).trans ht₁_ge_wf, ht₁_le_obs⟩
  calc
    |t₁ - arrivalTimeMap c b₂ p τ| ≤ (1 + c₀ / c) * |r₂_at - τ| := hlip_arr
    _ ≤ 2 * |r₂_at - τ| := mul_le_mul_of_nonneg_right h1c_le_2 (abs_nonneg _)
    _ ≤ 2 * (retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ p s -
          movingSourceField c lam T_obs b p s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal) :=
      mul_le_mul_of_nonneg_left hr_diff (by norm_num)
    _ = 2 * retardedTimeStabilityConst Ω D lam T c c₀ *
        (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ p s -
          movingSourceField c lam T_obs b p s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal := by
      ring

/-- Pointwise trajectory stability: for all `τ ∈ [0, T]`,
`‖b τ - b₂ τ‖ ≤ trajectoryStabilityConst Ω D lam T c c₀ x *`
`Finset.univ.sup' ... (fun k ↦ ‖φ̃(x_{2k}) - φ(x_{2k})‖ + ‖φ̃(x_{2k+1}) - φ(x_{2k+1})‖)`. -/
theorem norm_trajectory_sub_le {τ : ℝ} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x)) (hτ : τ ∈ Set.Icc 0 T) :
    ‖b τ - b₂ τ‖ ≤ trajectoryStabilityConst Ω D lam T c c₀ x *
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow k)) s -
            movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow k)) s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh k)) s -
            movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh k)) s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) := by
  set T_obs := obsHorizon Ω D T c
  have ⟨hT_le, hT_obs_pos⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have hτ_obs : τ ∈ Set.Icc 0 T_obs := Set.Icc_subset_Icc_right hT_le hτ
  let t₁ : Fin 6 → ℝ := fun m ↦ arrivalTimeMap c b (x m) τ
  let t₂ : Fin 6 → ℝ := fun m ↦ arrivalTimeMap c b₂ (x m) τ
  rw [eq_reconstructPoint_arrivalTimeMap hT_obs_pos hc hc₀c hb_c1 hderiv hτ_obs hX,
    eq_reconstructPoint_arrivalTimeMap hT_obs_pos hc hc₀c hb₂_c1 hderiv₂ hτ_obs hX]
  have ht_mem : ∀ m : Fin 6, t₁ m ∈ Set.Icc τ T_obs ∧ t₂ m ∈ Set.Icc τ T_obs := fun m ↦
    ⟨arrivalTimeMap_mem_Icc_obsHorizon hΩ_bdd hD_sub hc (hx m) hτ (hbD hτ_obs),
      arrivalTimeMap_mem_Icc_obsHorizon hΩ_bdd hD_sub hc (hx m) hτ (hb₂D hτ_obs)⟩
  have hrec := norm_reconstructPoint_sub_le_sum_abs c x t₁ t₂ ht_mem
  set S_φ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
    (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairLow k)) s -
        movingSourceField c lam T_obs b (x (obsPairLow k)) s)
      ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal +
    (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairHigh k)) s -
        movingSourceField c lam T_obs b (x (obsPairHigh k)) s)
      ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal)
  have hsup_t : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
      |t₁ (obsPairLow k) - t₂ (obsPairLow k)| + |t₁ (obsPairHigh k) - t₂ (obsPairHigh k)|) ≤
      2 * retardedTimeStabilityConst Ω D lam T c c₀ * S_φ := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    have hlo := abs_arrivalTimeMap_sub_arrivalTimeMap_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c
      hlam hb_c1 hbD hderiv hb₂_c1 hb₂D hderiv₂ (hx (obsPairLow k)) hτ
    have hhi := abs_arrivalTimeMap_sub_arrivalTimeMap_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c
      hlam hb_c1 hbD hderiv hb₂_c1 hb₂D hderiv₂ (hx (obsPairHigh k)) hτ
    have hle_S : (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairLow k)) s -
          movingSourceField c lam T_obs b (x (obsPairLow k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal +
        (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairHigh k)) s -
          movingSourceField c lam T_obs b (x (obsPairHigh k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal ≤ S_φ :=
      Finset.le_sup' (fun j : Fin 3 ↦
        (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairLow j)) s -
            movingSourceField c lam T_obs b (x (obsPairLow j)) s)
          ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal +
        (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairHigh j)) s -
            movingSourceField c lam T_obs b (x (obsPairHigh j)) s)
          ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal) (Finset.mem_univ k)
    have hCr_pos := retardedTimeStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam
    calc
      |t₁ (obsPairLow k) - t₂ (obsPairLow k)| + |t₁ (obsPairHigh k) - t₂ (obsPairHigh k)|
          ≤ 2 * retardedTimeStabilityConst Ω D lam T c c₀ *
              ((eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairLow k)) s -
                  movingSourceField c lam T_obs b (x (obsPairLow k)) s)
                ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal +
              (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairHigh k)) s -
                  movingSourceField c lam T_obs b (x (obsPairHigh k)) s)
                ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal) := by linarith
      _ ≤ 2 * retardedTimeStabilityConst Ω D lam T c c₀ * S_φ :=
            mul_le_mul_of_nonneg_left hle_S (by positivity)
  have hsum_nn : 0 ≤ ∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT_sub_le : T_obs - τ ≤ T_obs := by linarith [hτ.1]
  have hT_sub_nn : 0 ≤ T_obs - τ := by linarith [hτ.2, hT_le]
  have hCr_pos := retardedTimeStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
      |t₁ (obsPairLow k) - t₂ (obsPairLow k)| + |t₁ (obsPairHigh k) - t₂ (obsPairHigh k)|) :=
    le_trans (by positivity)
      (Finset.le_sup' (fun k : Fin 3 ↦ |t₁ (obsPairLow k) - t₂ (obsPairLow k)| +
        |t₁ (obsPairHigh k) - t₂ (obsPairHigh k)|) (Finset.mem_univ 0))
  calc
    ‖reconstructPoint c x t₁ τ - reconstructPoint c x t₂ τ‖
        ≤ (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) *
            Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
              |t₁ (obsPairLow k) - t₂ (obsPairLow k)| +
                |t₁ (obsPairHigh k) - t₂ (obsPairHigh k)|) := hrec
    _ ≤ (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * T_obs *
          (2 * retardedTimeStabilityConst Ω D lam T c c₀ * S_φ) := by
        gcongr
    _ = trajectoryStabilityConst Ω D lam T c c₀ x * S_φ := by
        rw [trajectoryStabilityConst_def]; ring

/-- Explicit-constant $L^\infty(0, T)$ trajectory Lipschitz stability bound. -/
theorem eLpNorm_trajectory_sub_le (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x)) :
    (eLpNorm (fun τ ↦ b τ - b₂ τ) ⊤ (volume.restrict (Set.Ioo 0 T))).toReal ≤
      trajectoryStabilityConst Ω D lam T c c₀ x *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
          (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow k)) s -
              movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow k)) s)
            ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
          (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh k)) s -
              movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh k)) s)
            ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) := by
  have ⟨hT_le, _⟩ := le_obsHorizon_and_pos hΩ_open hΩ_bdd hD_sub hT_pos hc
  have hC_pos := trajectoryStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam hX
  have hS_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
      (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow k)) s -
          movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
      (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh k)) s -
          movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) :=
    le_trans (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.le_sup' (fun j : Fin 3 ↦
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow j)) s -
            movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow j)) s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
        (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh j)) s -
            movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh j)) s)
          ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) (Finset.mem_univ 0))
  refine eLpNorm_top_toReal_le_of_continuousOn_bound (mul_nonneg hC_pos.le hS_nn)
    ((hb_c1.continuousOn.mono (Set.Icc_subset_Icc_right hT_le)).sub
      (hb₂_c1.continuousOn.mono (Set.Icc_subset_Icc_right hT_le))) fun τ hτ ↦ ?_
  exact norm_trajectory_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD hderiv
    hb₂_c1 hb₂D hderiv₂ hx hX hτ

/-- Trajectory Lipschitz stability with observation-point-dependent constant: for fixed six
boundary points `x : Fin 6 → E3` on `frontier Ω` with invertible `obsMatrix x`, there exists a
strictly positive constant `C = C(Ω, lam, T, c, c₀, D, x) > 0` (independent of the trajectories
`b, b₂`) such that for all admissible subsonic $C^1$ trajectories `b, b₂` on `[0, T_obs]`,
`‖b - b₂‖_{L^∞(0, T)} ≤ C * sup_k (‖φ̃(x_{2k}) - φ(x_{2k})‖ + ‖φ̃(x_{2k+1}) - φ(x_{2k+1})‖)`. -/
theorem stability_trajectory (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam) (hx : ∀ m : Fin 6, x m ∈ frontier Ω)
    (hX : IsUnit (obsMatrix x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b b₂ : ℝ → E3),
      ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)) →
      Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D →
      (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
        ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
      ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)) →
      Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D →
      (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
        ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
      (eLpNorm (fun τ ↦ b τ - b₂ τ) ⊤ (volume.restrict (Set.Ioo 0 T))).toReal ≤
        C * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
          (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow k)) s -
              movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow k)) s)
            ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
          (eLpNorm (fun s ↦ movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh k)) s -
              movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh k)) s)
            ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) :=
  ⟨trajectoryStabilityConst Ω D lam T c c₀ x,
    trajectoryStabilityConst_pos hΩ_open hΩ_bdd hD_sub hT_pos hc hc₀c hlam hX,
    fun _ _ hb_c1 hbD hderiv hb₂_c1 hb₂D hderiv₂ ↦
      eLpNorm_trajectory_sub_le hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c hlam hb_c1 hbD hderiv
        hb₂_c1 hb₂D hderiv₂ hx hX⟩

end TrajectoryStability

end Papers.arxiv_2203_07164
