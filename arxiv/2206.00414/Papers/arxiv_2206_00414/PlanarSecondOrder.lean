module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.PlanarRegularity

import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
import PaperLib.Analysis.Sobolev.PeriodicLadyzhenskaya
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Second-Order Sobolev `H_2` and `P_{2,1}` Time-Average Estimates

This module formalizes the two-dimensional (`d = 2`) second-order Sobolev estimates and
`P_{2,1}` bounds of `arXiv:2206.00414v2`:

1. Exact identity `P_{2,1}(u) = \sqrt{H_2(u)}` and the generalized 2D Poincaré inequality
   `H_1(u) \le (2\pi)^{-2} H_2(u)` for `1`-periodic `C^2` vector fields of arbitrary mean.
2. Finite-horizon bound on `\langle H_2 \rangle_T`, subcritical decay to zero when
   `\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`, finite-horizon and asymptotic bounds on
   `\langle P_{2,1} \rangle_T` (sharp, supercritical `\mathrm{Re}^{3/2}`, subcritical, and
   viscous velocity scale `\mathrm{Re}_\nu = 1`).
3. Unconditional finite-horizon and asymptotic platform-regularized ratio bounds on
   `\langle H_2 / (H_1 + \eta) \rangle_T` for `\eta > 0`.

## Main declarations

Within `Papers.arxiv_2206_00414`:

* `planarNormP_two_one`, `sobolevH_one_le_inv_twoPi_sq_mul_two`.
* `IsPeriodicITTSolutionOn.timeAvg_sobolevH_two_le_two`,
  `IsPeriodicITTSolutionOn.tendsto_timeAvg_sobolevH_two_zero_of_lt`,
  `IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_sharp`,
  `IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_of_one_le`,
  `IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_subcrit`,
  `IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_viscousScale`.
* `IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_eq_zero_of_lt`,
  `IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le_sharp`,
  `IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le`,
  `IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le_viscousScale`,
  `IsPeriodicITTSolutionOn.timeAvg_sobolevH_two_div_one_add_le`,
  `IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_two_div_one_add_le`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:est2}`, and
    `\label{P2sect}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Second-Order Identities, Continuity, and `H_2` Time Averages -/

/-- Exact identity `P_{2,1}(u) = \sqrt{H_2(u)}` on `unitPeriodicBox 2`. -/
theorem planarNormP_two_one (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP 2 1 u = Real.sqrt (sobolevH 2 u) := by
  have hsc : scalingExponent 2 1 2 = 1 / 2 := by
    rw [scalingExponent_two]
    norm_num
  rw [planarNormP_apply, hsc, show (2 : ℝ) * 1 = 2 by norm_num,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, sobolevH_apply,
    ← unitLpNorm_two_iteratedGradHSNorm_sq 2 u, Real.sqrt_sq (unitLpNorm_nonneg 2 _)]

/-- Generalized 2D Poincaré inequality for velocity gradients of arbitrary spatial mean:
`H_1(u) \le (2\pi)^{-2} H_2(u)` for every `1`-periodic `C^2` map `u : \mathbb{R}^2 \to
\mathbb{R}^2`. -/
theorem sobolevH_one_le_inv_twoPi_sq_mul_two
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u) :
    sobolevH 1 u ≤ (1 / (2 * Real.pi) ^ 2) * sobolevH 2 u := by
  rw [sobolevH_apply, sobolevH_apply,
    unitSobolevEnergy_succ_right 0 (hu_cd.of_le one_le_two), unitSobolevEnergy_succ_right 1 hu_cd,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact unitSobolevEnergy_zero_le_of_zeroMean
    (isPeriodicZeroMean_coordPartial zero_lt_one hu_per (hu_cd.of_le one_le_two) j)
    (hu_cd.coordPartial le_rfl j)

private lemma IsPeriodicITTSolutionOn.continuousOn_joint_multiPartialDeriv {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U)
    (n : ℕ) (α : Fin n → Fin d) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := by
  intro q hq
  have hsp : Continuous (multiPartialDeriv α (u q.1)) :=
    (ContDiff.boxMultiPartialDeriv (m := 0) α
      ((hsol.u_spatial_smooth q.1 (hsub hq.1)).of_le (by simp))).continuous
  obtain ⟨hdt_cont, hdt⟩ := hsol.u_time_diff n α
  have hloc : ContinuousAt
      (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u r.1) r.2) q := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
    obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
      (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn
      (hdt_cont.mono (prod_mono
        ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
        (subset_univ _)))
    let M' : ℝ := max M 1
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hsp.continuousAt (x := q.2))
      (ε / 2) (half_pos hε)
    let δ : ℝ := min (min (r / 2) 1) (min δ₁ ((ε / 2) / M'))
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨δ, lt_min (lt_min (half_pos hr_pos) zero_lt_one)
      (lt_min hδ₁_pos (div_pos (half_pos hε) hM'_pos)), fun s hs ↦ ?_⟩
    rw [Prod.dist_eq] at hs
    have hs1 : dist s.1 q.1 ≤ r / 2 := (le_max_left _ _).trans
      (hs.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs2 : dist s.2 q.2 ≤ 1 := (le_max_right _ _).trans
      (hs.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hs2_δ₁ : dist s.2 q.2 < δ₁ := (le_max_right _ _).trans_lt
      (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hs1_ε : dist s.1 q.1 < (ε / 2) / M' := (le_max_left _ _).trans_lt
      (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hsub1 : ‖multiPartialDeriv α (u s.1) s.2 - multiPartialDeriv α (u q.1) s.2‖ ≤
        M' * ‖s.1 - q.1‖ :=
      (convex_closedBall q.1 (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ (hdt τ (hr_sub (Metric.closedBall_subset_ball
          (half_lt_self hr_pos) hτ)) s.2).hasDerivWithinAt)
        (fun τ hτ ↦ (hM (τ, s.2) ⟨hτ, Metric.mem_closedBall.mpr hs2⟩).trans (le_max_left M 1))
        (Metric.mem_closedBall_self (half_pos hr_pos).le) (Metric.mem_closedBall.mpr hs1)
    have h1_lt : ‖multiPartialDeriv α (u s.1) s.2 - multiPartialDeriv α (u q.1) s.2‖ < ε / 2 :=
      hsub1.trans_lt (lt_of_lt_of_eq (mul_lt_mul_of_pos_left
        (by simpa [Real.dist_eq] using hs1_ε) hM'_pos) (mul_div_cancel₀ _ hM'_pos.ne'))
    have h2_lt : ‖multiPartialDeriv α (u q.1) s.2 - multiPartialDeriv α (u q.1) q.2‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁ hs2_δ₁
    calc dist (multiPartialDeriv α (u s.1) s.2) (multiPartialDeriv α (u q.1) q.2)
        = ‖multiPartialDeriv α (u s.1) s.2 - multiPartialDeriv α (u q.1) q.2‖ :=
          dist_eq_norm _ _
      _ ≤ ‖multiPartialDeriv α (u s.1) s.2 - multiPartialDeriv α (u q.1) s.2‖ +
            ‖multiPartialDeriv α (u q.1) s.2 - multiPartialDeriv α (u q.1) q.2‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  exact hloc.continuousWithinAt

private lemma IsPeriodicITTSolutionOn.continuousOn_deriv_sobolevH_one {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ deriv (fun τ ↦ sobolevH 1 (u τ)) t) (Set.Icc 0 T) := by
  have heq : ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ sobolevH 1 (u τ)) t =
      2 * ∑ α : Fin 1 → Fin 2, ∫ x in unitPeriodicBox 2,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ :=
    fun t ht ↦ by simpa only [sobolevH_def] using
      (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) 1).deriv
  refine ContinuousOn.congr ?_ heq
  have hterm_cont : ∀ α : Fin 1 → Fin 2, ContinuousOn
      (fun t ↦ ∫ x in unitPeriodicBox 2,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ)
      (Set.Icc 0 T) := fun α ↦ by
    rcases lt_or_ge T 0 with hT_neg | _
    · rw [Set.Icc_eq_empty_of_lt hT_neg]
      exact continuousOn_empty _
    · have hjoint : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ⟪multiPartialDeriv α (u q.1) q.2, multiPartialDeriv α (timeDerivVec u q.1) q.2⟫_ℝ)
          (Set.Icc 0 T ×ˢ unitPeriodicBox 2) :=
        (hsol.continuousOn_joint_multiPartialDeriv hU hsub 1 α).inner
          ((hsol.u_time_diff 1 α).1.mono (prod_mono hsub (subset_univ _)))
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        (isCompact_unitPeriodicBox 2)).exists_bound_of_continuousOn hjoint
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
        (fun t ht ↦ ?_)
        (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox 2)).mpr
          (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
        (integrableOn_const (hs := (isCompact_unitPeriodicBox 2).measure_lt_top.ne))
        ((ae_restrict_iff' (measurableSet_unitPeriodicBox 2)).mpr
          (Eventually.of_forall fun x hx ↦ fun t ht ↦
            hjoint.comp (Continuous.prodMk_left x).continuousOn (fun τ hτ ↦ ⟨hτ, hx⟩) t ht))
      exact ((ContDiff.boxMultiPartialDeriv (m := 0) α
        ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))).continuous.inner
        ((hsol.u_time_diff 1 α).1.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨hsub ht, mem_univ x⟩)).aestronglyMeasurable
  have hsum_cont : ∀ s : Finset (Fin 1 → Fin 2), ContinuousOn
      (fun t ↦ ∑ α ∈ s, ∫ x in unitPeriodicBox 2,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ)
      (Set.Icc 0 T) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm_cont a).add ih
  exact continuousOn_const.mul (hsum_cont Finset.univ)

private lemma IsPeriodicITTSolutionOn.continuousOn_sobolevH {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (k : ℕ) :
    ContinuousOn (fun t ↦ sobolevH k (u t)) (Set.Icc 0 T) := fun t ht ↦ by
  simpa only [sobolevH_def] using
    (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) k).continuousAt.continuousWithinAt

/-- Finite-horizon time-averaged `H_2` bound from the sharp 2D enstrophy inequality:
`\langle H_2 \rangle_T \le \alpha_0 \mathrm{Re}_\nu \langle H_1 \rangle_T +
\mathrm{Re}_\nu H_1(u(0)) / (2T)`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_two_le_two {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ sobolevH 2 (u t)) ≤
      P.α₀ * P.Re_ν * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
        P.Re_ν * sobolevH 1 (u 0) / (2 * T) := by
  have hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ sobolevH 1 (u τ)) (deriv (fun τ ↦ sobolevH 1 (u τ)) t) t :=
    fun t ht ↦ by
      have hd := hsol.hasDerivAt_sobolevH_one_two hU (hsub ht)
      rw [hd.deriv]
      exact hd
  have hdt_int : IntervalIntegrable (fun t ↦ deriv (fun τ ↦ sobolevH 1 (u τ)) t) volume 0 T :=
    (hsol.continuousOn_deriv_sobolevH_one hU hsub).intervalIntegrable_of_Icc hT.le
  have hH1_int : IntervalIntegrable (fun t ↦ sobolevH 1 (u t)) volume 0 T :=
    (hsol.continuousOn_sobolevH hU hsub 1).intervalIntegrable_of_Icc hT.le
  have hH2_int : IntervalIntegrable (fun t ↦ sobolevH 2 (u t)) volume 0 T :=
    (hsol.continuousOn_sobolevH hU hsub 2).intervalIntegrable_of_Icc hT.le
  have hftc := timeAvg_deriv hT hderiv hdt_int
  have hmono := timeAvg_mono hT
    ((hdt_int.const_mul (1 / 2 : ℝ)).add (hH2_int.const_mul P.Re_ν⁻¹))
    (hH1_int.const_mul P.α₀)
    (fun t ht ↦ hsol.sobolevH_one_sharp_inequality_two hU (hsub ht))
  rw [timeAvg_add (hdt_int.const_mul (1 / 2 : ℝ)) (hH2_int.const_mul P.Re_ν⁻¹),
    timeAvg_const_mul, timeAvg_const_mul, timeAvg_const_mul, hftc] at hmono
  have hHT_nn : 0 ≤ sobolevH 1 (u T) := sobolevH_nonneg 1 (u T)
  have h2T_pos : 0 < 2 * T := mul_pos zero_lt_two hT
  have hinv_le : P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 2 (u t)) ≤
      P.α₀ * timeAvg T (fun t ↦ sobolevH 1 (u t)) + sobolevH 1 (u 0) / (2 * T) := by
    have hdiv_eq : (1 / 2 : ℝ) * ((sobolevH 1 (u T) - sobolevH 1 (u 0)) / T) =
        sobolevH 1 (u T) / (2 * T) - sobolevH 1 (u 0) / (2 * T) := by ring
    have hT_nn : 0 ≤ sobolevH 1 (u T) / (2 * T) := div_nonneg hHT_nn h2T_pos.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv_le P.Re_ν_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ P.Re_ν_pos.ne', one_mul] at hmul
  linarith [show P.Re_ν * (P.α₀ * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
      sobolevH 1 (u 0) / (2 * T)) =
      P.α₀ * P.Re_ν * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
        P.Re_ν * sobolevH 1 (u 0) / (2 * T) by ring]

private lemma IsPeriodicITTSolutionOn.timeAvg_sobolevH_two_le_subcrit {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    timeAvg T (fun t ↦ sobolevH 2 (u t)) ≤
      P.Re_ν * sobolevH 1 (u 0) /
        (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2) * T) := by
  let c : ℝ := 1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2
  have h2pi_pos : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos)
  have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one h2pi_pos).mpr hlt)
  have h2 := hsol.timeAvg_sobolevH_two_le_two hU hT hsub
  have hpoinc := timeAvg_mono hT
    ((hsol.continuousOn_sobolevH hU hsub 1).intervalIntegrable_of_Icc hT.le)
    (((hsol.continuousOn_sobolevH hU hsub 2).intervalIntegrable_of_Icc hT.le).const_mul
      (1 / (2 * Real.pi) ^ 2))
    (fun t ht ↦ sobolevH_one_le_inv_twoPi_sq_mul_two (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num)))
  rw [timeAvg_const_mul] at hpoinc
  have hα_mul := mul_le_mul_of_nonneg_left hpoinc (mul_pos P.α₀_pos P.Re_ν_pos).le
  have hcomb : c * timeAvg T (fun t ↦ sobolevH 2 (u t)) ≤
      P.Re_ν * sobolevH 1 (u 0) / (2 * T) := by
    have hsimp : P.α₀ * P.Re_ν * ((1 / (2 * Real.pi) ^ 2) *
        timeAvg T (fun t ↦ sobolevH 2 (u t))) =
        (P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2) * timeAvg T (fun t ↦ sobolevH 2 (u t)) := by
      ring
    dsimp only [c]
    linarith
  refine ((le_div_iff₀' hc_pos).mpr hcomb).trans_eq ?_
  dsimp only [c]
  have hc0 : 1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2 ≠ 0 := hc_pos.ne'
  have hT0 : T ≠ 0 := hT.ne'
  field_simp

/-- Subcritical decay to zero of `\langle H_2 \rangle_T` when `\alpha_0 \mathrm{Re}_\nu <
(2\pi)^2`. -/
theorem IsPeriodicITTSolutionOn.tendsto_timeAvg_sobolevH_two_zero_of_lt {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Tendsto (fun T ↦ timeAvg T (fun t ↦ sobolevH 2 (u t))) Filter.atTop (𝓝 0) := by
  let c : ℝ := 1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2
  let B : ℝ → ℝ := fun T ↦ (P.Re_ν * sobolevH 1 (u 0) / (2 * c)) / T
  have hlim_B : Tendsto B Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_B ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact timeAvg_nonneg hT fun _ _ ↦ sobolevH_nonneg 2 _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h2 := hsol.timeAvg_sobolevH_two_le_subcrit hU hT (fun _ hτ ↦ hsub hτ.1) hlt
    refine h2.trans_eq ?_
    dsimp only [B, c]
    rw [div_div]

/-! ### 2. Finite-Horizon and Asymptotic `P_{2,1}` Estimates -/

/-- Unconditional finite-horizon `P_{2,1}` bound valid for all `P` and `T > 0`:
`\langle P_{2,1} \rangle_T \le \alpha_0 \mathrm{Re}_\nu \sqrt{\mathcal{A}_0} +
\sqrt{(\alpha_0 \mathrm{Re}_\nu^2 H_0(u(0)) + \mathrm{Re}_\nu H_1(u(0)) / 2) / T}`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_sharp {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
      P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
        Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
          P.Re_ν * sobolevH 1 (u 0) / 2) / T) := by
  let K : ℝ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  have hK_nn : 0 ≤ K := add_nonneg
    (mul_nonneg (mul_pos P.α₀_pos (sq_pos_of_pos P.Re_ν_pos)).le (sobolevH_nonneg 0 _))
    (div_nonneg (mul_nonneg P.Re_ν_pos.le (sobolevH_nonneg 1 _)) zero_le_two)
  have hj := timeAvg_rpow_le hT (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (hsol.continuousOn_sobolevH hU hsub 2)
    (fun _ _ ↦ sobolevH_nonneg 2 _)
  simp_rw [← Real.sqrt_eq_rpow, ← planarNormP_two_one] at hj
  have h2 := hsol.timeAvg_sobolevH_two_le_two hU hT hsub
  have h1 := hsol.timeAvg_sobolevH_one_le hU hT hsub
  have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
    max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
  have h1' : timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤
      P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T :=
    h1.trans (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax P.Re_ν_pos.le) hT.le) _)
  have hmul := mul_le_mul_of_nonneg_left h1' (mul_pos P.α₀_pos P.Re_ν_pos).le
  have h2_le : timeAvg T (fun t ↦ sobolevH 2 (u t)) ≤
      (P.α₀ * P.Re_ν) ^ 2 * P.activityParam + K / T := by
    refine h2.trans ((add_le_add_left hmul _).trans_eq ?_)
    dsimp only [K]
    ring
  have ha_nn : 0 ≤ (P.α₀ * P.Re_ν) ^ 2 * P.activityParam :=
    mul_nonneg (sq_nonneg _) P.activityParam_pos.le
  have hb_nn : 0 ≤ K / T := div_nonneg hK_nn hT.le
  have hsubadd := Real.rpow_add_le_add_rpow ha_nn hb_nn
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp_rw [← Real.sqrt_eq_rpow] at hsubadd
  have hsq : Real.sqrt ((P.α₀ * P.Re_ν) ^ 2 * P.activityParam) =
      P.α₀ * P.Re_ν * Real.sqrt P.activityParam := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos P.α₀_pos P.Re_ν_pos).le]
  calc timeAvg T (fun t ↦ planarNormP 2 1 (u t))
      ≤ Real.sqrt (timeAvg T (fun t ↦ sobolevH 2 (u t))) := hj
    _ ≤ Real.sqrt ((P.α₀ * P.Re_ν) ^ 2 * P.activityParam + K / T) := Real.sqrt_le_sqrt h2_le
    _ ≤ Real.sqrt ((P.α₀ * P.Re_ν) ^ 2 * P.activityParam) + Real.sqrt (K / T) := hsubadd
    _ = P.α₀ * P.Re_ν * Real.sqrt P.activityParam + Real.sqrt (K / T) := by rw [hsq]

/-- Finite-horizon supercritical `P_{2,1}` bound when `1 \le \alpha_0 \mathrm{Re}_\nu`:
`\langle P_{2,1} \rangle_T \le \sqrt{\mathcal{A}_0} (\alpha_0 \mathrm{Re}_\nu)^{3/2} +
\sqrt{(\alpha_0 \mathrm{Re}_\nu^2 H_0(u(0)) + \mathrm{Re}_\nu H_1(u(0)) / 2) / T}`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_of_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (hRe : 1 ≤ P.α₀ * P.Re_ν) :
    timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
      Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) +
        Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
          P.Re_ν * sobolevH 1 (u 0) / 2) / T) := by
  have hsharp := hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub
  have hpow_le : P.α₀ * P.Re_ν ≤ (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hRe (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hmul : P.α₀ * P.Re_ν * Real.sqrt P.activityParam ≤
      Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) := by
    calc P.α₀ * P.Re_ν * Real.sqrt P.activityParam
        = Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) := by ring
      _ ≤ Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
  exact hsharp.trans (add_le_add_left hmul _)

/-- Finite-horizon subcritical `P_{2,1}` bound when `\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`:
`\langle P_{2,1} \rangle_T \le \sqrt{\frac{\mathrm{Re}_\nu H_1(u(0))}{2 (1 - \alpha_0
\mathrm{Re}_\nu / (2\pi)^2) T}}`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_subcrit {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
      Real.sqrt (P.Re_ν * sobolevH 1 (u 0) /
        (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2) * T)) := by
  have hj := timeAvg_rpow_le hT (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (hsol.continuousOn_sobolevH hU hsub 2)
    (fun _ _ ↦ sobolevH_nonneg 2 _)
  simp_rw [← Real.sqrt_eq_rpow, ← planarNormP_two_one] at hj
  exact hj.trans (Real.sqrt_le_sqrt (hsol.timeAvg_sobolevH_two_le_subcrit hU hT hsub hlt))

/-- Unconditional finite-horizon `P_{2,1}` bound at the viscous velocity scale
`\mathrm{Re}_\nu = 1` for all `\alpha_0 > 0` and `T > 0`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_planarNormP_two_one_le_viscousScale {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (hRe : P.Re_ν = 1) :
    timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
      P.α₀ ^ (3 / 2 : ℝ) * (1 + P.α₀) ^ (1 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) +
        Real.sqrt ((P.α₀ * sobolevH 0 (u 0) + sobolevH 1 (u 0) / 2) / T) := by
  have hsharp := hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub
  rw [hRe, mul_one, one_pow, mul_one, one_mul, DimensionlessITT.activityParam_def] at hsharp
  have hrhs_eq : P.α₀ * Real.sqrt (P.α₀ / P.Re_β) =
      P.α₀ ^ (3 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow P.α₀_pos.le P.Re_β_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg P.Re_β_pos.le, ← mul_assoc]
    congr 1
    calc P.α₀ * P.α₀ ^ (1 / 2 : ℝ)
        = P.α₀ ^ (1 : ℝ) * P.α₀ ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = P.α₀ ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add P.α₀_pos 1 (1 / 2)).symm
      _ = P.α₀ ^ (3 / 2 : ℝ) := by norm_num
  have h1_le : 1 ≤ (1 + P.α₀) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [P.α₀_pos]) (by norm_num)
  have hmain : P.α₀ * Real.sqrt (P.α₀ / P.Re_β) ≤
      P.α₀ ^ (3 / 2 : ℝ) * (1 + P.α₀) ^ (1 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := by
    calc P.α₀ * Real.sqrt (P.α₀ / P.Re_β)
        = P.α₀ ^ (3 / 2 : ℝ) * 1 * P.Re_β ^ (-(1 / 2 : ℝ)) := by rw [hrhs_eq]; ring
      _ ≤ P.α₀ ^ (3 / 2 : ℝ) * (1 + P.α₀) ^ (1 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg P.α₀_pos.le _))
            (Real.rpow_nonneg P.Re_β_pos.le _)
  exact hsharp.trans (add_le_add_left hmain _)

/-- Subcritical zero asymptotic limit for `\langle P_{2,1} \rangle_T` when
`\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_eq_zero_of_lt
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop = 0 := by
  have hlim2 := hsol.tendsto_timeAvg_sobolevH_two_zero_of_lt hU hsub hlt
  have hlim_sqrt : Tendsto (fun T ↦ Real.sqrt (timeAvg T (fun t ↦ sobolevH 2 (u t))))
      Filter.atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hlim2.sqrt
  have hlimP : Tendsto (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sqrt ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hIcc : Set.Icc 0 T ⊆ U := fun _ hτ ↦ hsub hτ.1
      have hj := timeAvg_rpow_le hT (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (hsol.continuousOn_sobolevH hU hIcc 2)
        (fun _ _ ↦ sobolevH_nonneg 2 _)
      simp_rw [← Real.sqrt_eq_rpow, ← planarNormP_two_one] at hj
      exact hj
  exact hlimP.limsup_eq

/-- Sharp asymptotic bound `\limsup_{T \to \infty} \langle P_{2,1} \rangle_T \le
\alpha_0 \mathrm{Re}_\nu \sqrt{\mathcal{A}_0}` valid for all `P`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le_sharp
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop ≤
      P.α₀ * P.Re_ν * Real.sqrt P.activityParam := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _)
  let K : ℝ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  let B : ℝ → ℝ := fun T ↦ P.α₀ * P.Re_ν * Real.sqrt P.activityParam + Real.sqrt (K / T)
  have hB_lim : Tendsto B Filter.atTop (𝓝 (P.α₀ * P.Re_ν * Real.sqrt P.activityParam)) := by
    have hK_lim : Tendsto (fun T : ℝ ↦ K / T) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsqrt_lim : Tendsto (fun T : ℝ ↦ Real.sqrt (K / T)) Filter.atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hK_lim.sqrt
    simpa only [add_zero] using
      (tendsto_const_nhds (x := P.α₀ * P.Re_ν * Real.sqrt P.activityParam)).add hsqrt_lim
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hB_lim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        exact hsol.timeAvg_planarNormP_two_one_le_sharp hU hT (fun _ hτ ↦ hsub hτ.1)
    _ = P.α₀ * P.Re_ν * Real.sqrt P.activityParam := hB_lim.limsup_eq

/-- Unconditional asymptotic bound `\limsup_{T \to \infty} \langle P_{2,1} \rangle_T \le
\sqrt{\mathcal{A}_0} (\alpha_0 \mathrm{Re}_\nu)^{3/2}`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop ≤
      Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) := by
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · rw [hsol.limsup_timeAvg_planarNormP_two_one_eq_zero_of_lt hU hsub hlt]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_pos P.α₀_pos P.Re_ν_pos).le _)
  · have hge1 : 1 ≤ P.α₀ * P.Re_ν := by
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have hpow_le : P.α₀ * P.Re_ν ≤ (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop
        ≤ P.α₀ * P.Re_ν * Real.sqrt P.activityParam :=
          hsol.limsup_timeAvg_planarNormP_two_one_le_sharp hU hsub
      _ = Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) := by ring
      _ ≤ Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)

/-- Unconditional asymptotic bound at the viscous velocity scale `\mathrm{Re}_\nu = 1`:
`\limsup_{T \to \infty} \langle P_{2,1} \rangle_T \le \alpha_0^{3/2} (1 + \alpha_0)^{1/2}
\mathrm{Re}_\beta^{-1/2}`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_two_one_le_viscousScale
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    (hRe : P.Re_ν = 1) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop ≤
      P.α₀ ^ (3 / 2 : ℝ) * (1 + P.α₀) ^ (1 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := by
  have hsharp := hsol.limsup_timeAvg_planarNormP_two_one_le_sharp hU hsub
  rw [hRe, mul_one, DimensionlessITT.activityParam_def] at hsharp
  have hrhs_eq : P.α₀ * Real.sqrt (P.α₀ / P.Re_β) =
      P.α₀ ^ (3 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow P.α₀_pos.le P.Re_β_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg P.Re_β_pos.le, ← mul_assoc]
    congr 1
    calc P.α₀ * P.α₀ ^ (1 / 2 : ℝ)
        = P.α₀ ^ (1 : ℝ) * P.α₀ ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = P.α₀ ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add P.α₀_pos 1 (1 / 2)).symm
      _ = P.α₀ ^ (3 / 2 : ℝ) := by norm_num
  have h1_le : 1 ≤ (1 + P.α₀) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [P.α₀_pos]) (by norm_num)
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 2 1 (u t))) Filter.atTop
      ≤ P.α₀ ^ (3 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := hsharp.trans_eq hrhs_eq
    _ = P.α₀ ^ (3 / 2 : ℝ) * 1 * P.Re_β ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ P.α₀ ^ (3 / 2 : ℝ) * (1 + P.α₀) ^ (1 / 2 : ℝ) * P.Re_β ^ (-(1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg P.α₀_pos.le _))
          (Real.rpow_nonneg P.Re_β_pos.le _)

/-! ### 3. Platform-Regularized Enstrophy Dissipation Ratio Bounds -/

/-- Unconditional platform-regularized finite-horizon bound on
`\langle H_2 / (H_1 + \eta) \rangle_T` for every `\eta > 0`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_two_div_one_add_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η)) ≤
      P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) * Real.log ((sobolevH 1 (u 0) + η) / η) := by
  have hden_pos : ∀ t, 0 < sobolevH 1 (u t) + η :=
    fun t ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 (u t)) hη
  have hlog_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ Real.log (sobolevH 1 (u τ) + η))
        (deriv (fun τ ↦ sobolevH 1 (u τ)) t / (sobolevH 1 (u t) + η)) t := fun t ht ↦ by
    have hd := hsol.hasDerivAt_sobolevH_one_two hU (hsub ht)
    have hd' : HasDerivAt (fun τ ↦ sobolevH 1 (u τ))
        (deriv (fun τ ↦ sobolevH 1 (u τ)) t) t := by
      rw [hd.deriv]
      exact hd
    exact (hd'.add_const η).log (hden_pos t).ne'
  have hden_cont : ContinuousOn (fun t ↦ sobolevH 1 (u t) + η) (Set.Icc 0 T) :=
    (hsol.continuousOn_sobolevH hU hsub 1).add continuousOn_const
  have hlog_int : IntervalIntegrable
      (fun t ↦ deriv (fun τ ↦ sobolevH 1 (u τ)) t / (sobolevH 1 (u t) + η)) volume 0 T :=
    ((hsol.continuousOn_deriv_sobolevH_one hU hsub).div hden_cont
      fun t _ ↦ (hden_pos t).ne').intervalIntegrable_of_Icc hT.le
  have hftc := timeAvg_deriv hT hlog_deriv hlog_int
  have hpt : ∀ t ∈ Set.Icc 0 T,
      P.Re_ν⁻¹ * (sobolevH 2 (u t) / (sobolevH 1 (u t) + η)) ≤
        P.α₀ - (1 / 2 : ℝ) *
          (deriv (fun τ ↦ sobolevH 1 (u τ)) t / (sobolevH 1 (u t) + η)) := fun t ht ↦ by
    have hsharp := hsol.sobolevH_one_sharp_inequality_two hU (hsub ht)
    have hdp := hden_pos t
    have hα_nn : 0 ≤ P.α₀ * η := mul_pos P.α₀_pos hη |>.le
    have h1 : (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 1 (u τ)) t +
        P.Re_ν⁻¹ * sobolevH 2 (u t) ≤ P.α₀ * (sobolevH 1 (u t) + η) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hdp.le
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_right₀ _ hdp.ne'] at h2
    linarith
  have hratio_int : IntervalIntegrable
      (fun t ↦ P.Re_ν⁻¹ * (sobolevH 2 (u t) / (sobolevH 1 (u t) + η))) volume 0 T :=
    (((hsol.continuousOn_sobolevH hU hsub 2).div hden_cont
      fun t _ ↦ (hden_pos t).ne').const_mul P.Re_ν⁻¹).intervalIntegrable_of_Icc hT.le
  have hmono := timeAvg_mono hT hratio_int
    (intervalIntegrable_const.sub (hlog_int.const_mul (1 / 2 : ℝ))) hpt
  rw [timeAvg_const_mul,
    timeAvg_sub intervalIntegrable_const (hlog_int.const_mul (1 / 2 : ℝ)),
    timeAvg_const hT.ne' P.α₀, timeAvg_const_mul, hftc] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono P.Re_ν_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ P.Re_ν_pos.ne', one_mul] at hmul
  have hlog_le : -(Real.log (sobolevH 1 (u T) + η) - Real.log (sobolevH 1 (u 0) + η)) ≤
      Real.log ((sobolevH 1 (u 0) + η) / η) := by
    rw [Real.log_div (hden_pos 0).ne' hη.ne']
    have hmono_log : Real.log η ≤ Real.log (sobolevH 1 (u T) + η) :=
      Real.log_le_log hη (by linarith [sobolevH_nonneg 1 (u T)])
    linarith
  have hT0 := hT.ne'
  have hstep : P.Re_ν * (P.α₀ - (1 / 2 : ℝ) *
      ((Real.log (sobolevH 1 (u T) + η) - Real.log (sobolevH 1 (u 0) + η)) / T)) ≤
      P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) * Real.log ((sobolevH 1 (u 0) + η) / η) := by
    have hsub_eq : P.Re_ν * (P.α₀ - (1 / 2 : ℝ) *
        ((Real.log (sobolevH 1 (u T) + η) - Real.log (sobolevH 1 (u 0) + η)) / T)) =
        P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) *
          (-(Real.log (sobolevH 1 (u T) + η) - Real.log (sobolevH 1 (u 0) + η))) := by
      field_simp
      ring
    rw [hsub_eq]
    have hcoeff : 0 ≤ P.Re_ν / (2 * T) := div_nonneg P.Re_ν_pos.le (mul_pos zero_lt_two hT).le
    exact add_le_add_right (mul_le_mul_of_nonneg_left hlog_le hcoeff) (P.α₀ * P.Re_ν)
  exact hmul.trans hstep

/-- Unconditional asymptotic platform-regularized ratio bound
`\limsup_{T \to \infty} \langle H_2 / (H_1 + \eta) \rangle_T \le \alpha_0 \mathrm{Re}_\nu`
for every `\eta > 0`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_two_div_one_add_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    {η : ℝ} (hη : 0 < η) :
    Filter.limsup
      (fun T ↦ timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η)))
      Filter.atTop ≤ P.α₀ * P.Re_ν := by
  let Clog : ℝ := Real.log ((sobolevH 1 (u 0) + η) / η)
  let B : ℝ → ℝ := fun T ↦ P.α₀ * P.Re_ν + (P.Re_ν * Clog) / (2 * T)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.α₀ * P.Re_ν)) := by
    have hdiv : Tendsto (fun T : ℝ ↦ (P.Re_ν * Clog) / (2 * T)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun T ↦
      timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦
        div_nonneg (sobolevH_nonneg 2 _) (add_pos_of_nonneg_of_pos (sobolevH_nonneg 1 _) hη).le)
  calc Filter.limsup
        (fun T ↦ timeAvg T (fun t ↦ sobolevH 2 (u t) / (sobolevH 1 (u t) + η)))
        Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_sobolevH_two_div_one_add_le hU hT hη (fun _ hτ ↦ hsub hτ.1)
        dsimp only [B, Clog]
        rwa [div_mul_eq_mul_div] at h1
    _ = P.α₀ * P.Re_ν := hlim.limsup_eq

end Papers.arxiv_2206_00414

end
