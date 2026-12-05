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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2206_00414.EnergyEstimates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Time-Averaged Energy and Enstrophy Bounds, Ratio Counterexample, and Sharp Repairs

This module formalizes the finite-horizon `O(T^{-1})` and asymptotic `\limsup_{T \to \infty}`
time-averaged energy and enstrophy estimates of Section 4 of `arXiv:2206.00414v2`:

1. Finite-horizon and `limsup` bounds on `\langle H_0 \rangle_T`, `\langle H_1 \rangle_T`,
   `\langle \int_{V_d} |u|^4 \, dx \rangle_T`, `\langle P_{1,1} \rangle_T` (`d = 2`), and
   `\langle Q_{1,1} \rangle_T` (`d = 3`).
2. A smooth zero-mean 3D helical Beltrami counterexample showing that the unregularized ratio
   estimate `\langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu` can fail by an arbitrarily
   large factor for all `T > 0` without a positive kinetic-energy floor.
3. Two sharp repairs for the time-averaged enstrophy-to-energy ratio:
   * Exact finite-horizon bound with explicit logarithmic boundary correction
     `(\mathrm{Re}_\nu / (2T)) \log(H_0(0) / H_0(T))` when `H_0(t) > 0` on `[0, T]` (yielding
     `\limsup_{T \to \infty} \langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu` under any
     uniform positive floor `H_0(t) \ge c > 0`).
   * Unconditional finite-horizon and asymptotic bounds on the activity-regularized ratio
     `\langle H_1 / (H_0 + \mathcal{A}_0) \rangle_T`.

## Main declarations

* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_sobolevH_zero_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_zero_le`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_le`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_integral_norm_pow_four_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_integral_norm_pow_four_le`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_planarNormP_one_one_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_one_one_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_threeDimNormQ_one_one_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_threeDimNormQ_one_one_le`.
* `Papers.arxiv_2206_00414.not_limsup_timeAvg_sobolevH_one_div_zero_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_div_zero_le_of_ge`.
* Platform-regularized ratio bounds
  `IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_add_activityParam_le` and
  `IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_div_zero_add_activityParam_le`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{sec:energy}`,
    `\label{ee4b}`.

## Formalization Notes

* In `\label{ee3c}`, the source states `\langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu`
  (up to `O(T^{-1})`) in every dimension without a positive lower bound on `H_0(t)`. For
  high-wavenumber zero-mean 3D helical solutions `u(t, x) = a(t) w_k(x)` with
  `(2 \pi k)^2 / \mathrm{Re}_\nu > \alpha_0`, `H_0(t) = a(t)^2 > 0` decays exponentially while
  `H_1(t) / H_0(t) \equiv (2 \pi k)^2` can exceed any multiple of `\alpha_0 \mathrm{Re}_\nu` for
  all `T > 0` (`not_limsup_timeAvg_sobolevH_one_div_zero_le`). Exact finite-`T` and asymptotic
  bounds hold either with an explicit logarithmic boundary term
  `(\mathrm{Re}_\nu / (2T)) \log(H_0(0)/H_0(T))` (`timeAvg_sobolevH_one_div_zero_le`) or
  unconditionally after platform regularization `H_1 / (H_0 + \mathcal{A}_0)`
  (`timeAvg_sobolevH_one_div_zero_add_activityParam_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Finite-Horizon `O(T^{-1})` and Asymptotic `limsup` Time-Average Bounds -/

private lemma IsPeriodicITTSolutionOn.continuousOn_joint_u {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := by
  intro q hq
  have hsp : Continuous (u q.1) := (hsol.u_spatial_smooth q.1 (hsub hq.1)).continuous
  obtain ⟨hdt0_cont, hdt0⟩ := hsol.u_time_diff 0 default
  have hloc : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2) q := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
    obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
      (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn
      (hdt0_cont.mono (prod_mono
        ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
        (subset_univ _)))
    let M' : ℝ := max M 1
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hsp.continuousAt (x := q.2))
      (ε / 2) (half_pos hε)
    let δ : ℝ := min (min (r / 2) 1) (min δ₁ ((ε / 2) / M'))
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨δ, lt_min (lt_min (half_pos hr_pos) zero_lt_one)
      (lt_min hδ₁_pos (div_pos (half_pos hε) hM'_pos)), fun p hp ↦ ?_⟩
    rw [Prod.dist_eq] at hp
    have hp1 : dist p.1 q.1 ≤ r / 2 := (le_max_left _ _).trans
      (hp.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : dist p.2 q.2 ≤ 1 := (le_max_right _ _).trans
      (hp.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp2_δ₁ : dist p.2 q.2 < δ₁ := (le_max_right _ _).trans_lt
      (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hp1_ε : dist p.1 q.1 < (ε / 2) / M' := (le_max_left _ _).trans_lt
      (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hconv : Convex ℝ (Metric.closedBall q.1 (r / 2)) := convex_closedBall _ _
    have hsub1 : ‖u p.1 p.2 - u q.1 p.2‖ ≤ M' * ‖p.1 - q.1‖ :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ by
          have hs_mem : s ∈ U :=
            hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hs)
          simpa [multiPartialDeriv_zero] using (hdt0 s hs_mem p.2).hasDerivWithinAt)
        (fun s hs ↦ by
          have hbound : ‖multiPartialDeriv (default : Fin 0 → Fin d) (timeDerivVec u s) p.2‖ ≤ M :=
            hM (s, p.2) ⟨hs, Metric.mem_closedBall.mpr hp2⟩
          rw [multiPartialDeriv_zero, timeDerivVec_apply] at hbound
          exact hbound.trans (le_max_left M 1))
        (Metric.mem_closedBall_self (half_pos hr_pos).le)
        (Metric.mem_closedBall.mpr hp1)
    have h1_lt : ‖u p.1 p.2 - u q.1 p.2‖ < ε / 2 := by
      calc ‖u p.1 p.2 - u q.1 p.2‖ ≤ M' * ‖p.1 - q.1‖ := hsub1
        _ < M' * ((ε / 2) / M') :=
          mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hp1_ε) hM'_pos
        _ = ε / 2 := mul_div_cancel₀ _ hM'_pos.ne'
    have h2_lt : ‖u q.1 p.2 - u q.1 q.2‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁ hp2_δ₁
    calc dist (u p.1 p.2) (u q.1 q.2) = ‖u p.1 p.2 - u q.1 q.2‖ := dist_eq_norm _ _
      _ ≤ ‖u p.1 p.2 - u q.1 p.2‖ + ‖u q.1 p.2 - u q.1 q.2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  exact hloc.continuousWithinAt

private lemma IsPeriodicITTSolutionOn.continuousOn_integral_norm_pow_four {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) (Set.Icc 0 T) := by
  have hu_joint : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖u q.1 q.2‖ ^ (4 : ℝ))
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) :=
    (hsol.continuousOn_joint_u hU hsub).norm.rpow_const fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 4)
  rcases lt_or_ge T 0 with hT_neg | hT_nn
  · rw [Set.Icc_eq_empty_of_lt hT_neg]
    exact continuousOn_empty _
  · obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hu_joint
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun t ht ↦ ((hsol.u_spatial_smooth t (hsub ht)).continuous.norm.rpow_const
        fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 4)).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
        (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
      (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
      ((ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
        (Eventually.of_forall fun x hx ↦ fun t ht ↦
          hu_joint.comp (Continuous.prodMk_left x).continuousOn (fun τ hτ ↦ ⟨hτ, hx⟩) t ht))

private lemma IsPeriodicITTSolutionOn.timeAvg_energy_balance {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    (sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T) +
        P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 1 (u t)) +
        P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) =
      P.α₀ * timeAvg T (fun t ↦ sobolevH 0 (u t)) := by
  have hE_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ sobolevH 0 (u τ))
        (2 * (P.α₀ * sobolevH 0 (u t) - P.Re_ν⁻¹ * sobolevH 1 (u t) -
          P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))) t :=
    fun t ht ↦ hsol.hasDerivAt_sobolevH_zero hU (hsub ht)
  have hE_cont : ContinuousOn (fun t ↦ sobolevH 0 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE_int : IntervalIntegrable (fun t ↦ sobolevH 0 (u t)) volume 0 T :=
    hE_cont.intervalIntegrable_of_Icc hT.le
  have hH1_cont : ContinuousOn (fun t ↦ sobolevH 1 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) 1).continuousAt.continuousWithinAt
  have hH1_int : IntervalIntegrable (fun t ↦ sobolevH 1 (u t)) volume 0 T :=
    hH1_cont.intervalIntegrable_of_Icc hT.le
  have hL4_int : IntervalIntegrable
      (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) volume 0 T :=
    (hsol.continuousOn_integral_norm_pow_four hU hsub).intervalIntegrable_of_Icc hT.le
  have hftc := timeAvg_deriv hT hE_deriv
    (((hE_int.const_mul P.α₀).sub (hH1_int.const_mul P.Re_ν⁻¹)).sub
      (hL4_int.const_mul P.Re_β) |>.const_mul 2)
  rw [timeAvg_const_mul, timeAvg_sub ((hE_int.const_mul P.α₀).sub (hH1_int.const_mul P.Re_ν⁻¹))
    (hL4_int.const_mul P.Re_β), timeAvg_sub (hE_int.const_mul P.α₀) (hH1_int.const_mul P.Re_ν⁻¹),
    timeAvg_const_mul, timeAvg_const_mul, timeAvg_const_mul] at hftc
  have hdiv2 : (sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T) =
      ((sobolevH 0 (u T) - sobolevH 0 (u 0)) / T) / 2 := by ring
  linarith

/-- Finite-horizon time-averaged kinetic energy bound with explicit `O(T^{-1})` transient term:
`\langle H_0 \rangle_T \le \mathcal{A}_0 + \frac{\max(H_0(0) - H_0(T), 0)}{2 \alpha_0 T}`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_zero_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
      P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T) := by
  have hbal := hsol.timeAvg_energy_balance hU hT hsub
  have hE_cont : ContinuousOn (fun t ↦ sobolevH 0 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_sobolevH_zero hU (hsub ht)).continuousAt.continuousWithinAt
  have hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ sobolevH 0 (u t) := fun t _ ↦ sobolevH_nonneg 0 (u t)
  have hH1_nn : 0 ≤ P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 1 (u t)) :=
    mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le)
      (timeAvg_nonneg hT fun t _ ↦ sobolevH_nonneg 1 (u t))
  have hE2_int : IntervalIntegrable (fun t ↦ sobolevH 0 (u t) ^ 2) volume 0 T :=
    (hE_cont.pow 2).intervalIntegrable_of_Icc hT.le
  have hL4_int : IntervalIntegrable
      (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) volume 0 T :=
    (hsol.continuousOn_integral_norm_pow_four hU hsub).intervalIntegrable_of_Icc hT.le
  have hE2_le_L4 : timeAvg T (fun t ↦ sobolevH 0 (u t) ^ 2) ≤
      timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) :=
    timeAvg_mono hT hE2_int hL4_int fun t ht ↦
      sobolevH_zero_sq_le_integral_norm_pow_four (hsol.u_spatial_smooth t (hsub ht)).continuous
  have hjen := timeAvg_rpow_le hT (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (f := fun t ↦ sobolevH 0 (u t) ^ 2) (hE_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
  have hsq_le : timeAvg T (fun t ↦ sobolevH 0 (u t)) ^ 2 ≤
      timeAvg T (fun t ↦ sobolevH 0 (u t) ^ 2) := by
    have heq : (fun t ↦ (sobolevH 0 (u t) ^ 2) ^ ((1 : ℝ) / 2)) =
        fun t ↦ sobolevH 0 (u t) := funext fun t ↦ by
      rw [← Real.rpow_natCast (sobolevH 0 (u t)) 2, ← Real.rpow_mul (sobolevH_nonneg 0 (u t))]
      norm_num
    rw [heq] at hjen
    have hpow := Real.rpow_le_rpow (timeAvg_nonneg hT hE_nn) hjen (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (timeAvg_nonneg hT fun _ _ ↦ sq_nonneg _)] at hpow
    have h2 : ((1 : ℝ) / 2) * 2 = 1 := by norm_num
    rw [h2, Real.rpow_one, Real.rpow_two] at hpow
    exact hpow
  let A : ℝ := timeAvg T (fun t ↦ sobolevH 0 (u t))
  have h2T_pos : 0 < 2 * T := mul_pos zero_lt_two hT
  have h2αT_pos : 0 < 2 * P.α₀ * T := mul_pos (mul_pos zero_lt_two P.α₀_pos) hT
  have hquad : P.Re_β * A ^ 2 ≤
      P.α₀ * A + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
    have h1 : P.Re_β * A ^ 2 ≤
        P.α₀ * A - (sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T) := by
      have := mul_le_mul_of_nonneg_left (hsq_le.trans hE2_le_L4) P.Re_β_pos.le
      linarith
    have h2 : -((sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T)) ≤
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right
        (by linarith [le_max_left (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0]) h2T_pos.le
    linarith
  rcases le_or_gt A P.activityParam with hleA | hgtA
  · exact hleA.trans (le_add_of_nonneg_right (div_nonneg (le_max_right _ _) h2αT_pos.le))
  · have hA_eq : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
    have hstep : P.α₀ * (A - P.activityParam) ≤
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
      have h1 : P.Re_β * P.activityParam * (A - P.activityParam) ≤
          P.Re_β * A * (A - P.activityParam) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgtA.le P.Re_β_pos.le) (sub_pos.mpr hgtA).le
      rw [hA_eq] at hquad ⊢
      linarith [show P.Re_β * A * (A - P.activityParam) =
        P.Re_β * A ^ 2 - P.Re_β * P.activityParam * A by ring]
    have hdiv : A - P.activityParam ≤
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) / P.α₀ :=
      (le_div_iff₀ P.α₀_pos).mpr (by linarith)
    have hdiv_eq : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) / P.α₀ =
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T) := by
      have hα0 := P.α₀_pos.ne'
      have hT0 := hT.ne'
      field_simp
    linarith

private lemma tendsto_const_add_const_div_mul_atTop (a c k : ℝ) (hk : 0 < k) :
    Tendsto (fun T : ℝ ↦ a + c / (k * T)) Filter.atTop (𝓝 a) := by
  have hmul : Tendsto (fun T : ℝ ↦ k * T) Filter.atTop Filter.atTop :=
    tendsto_id.const_mul_atTop hk
  have hdiv : Tendsto (fun T : ℝ ↦ c / (k * T)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmul
  simpa using tendsto_const_nhds.add hdiv

/-- Asymptotic time-averaged kinetic energy bound
`\limsup_{T \to \infty} \langle H_0 \rangle_T \le \mathcal{A}_0`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_zero_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 0 (u t))) Filter.atTop ≤
      P.activityParam := by
  let B : ℝ → ℝ := fun T ↦ P.activityParam + sobolevH 0 (u 0) / (2 * P.α₀ * T)
  have h2α_pos : 0 < 2 * P.α₀ := mul_pos zero_lt_two P.α₀_pos
  have hlim : Tendsto B Filter.atTop (𝓝 P.activityParam) :=
    tendsto_const_add_const_div_mul_atTop P.activityParam (sobolevH 0 (u 0)) (2 * P.α₀) h2α_pos
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ sobolevH 0 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ sobolevH_nonneg 0 _)
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 0 (u t))) Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_sobolevH_zero_le hU hT (fun _ hτ ↦ hsub hτ.1)
        have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
          max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
        have hdiv := div_le_div_of_nonneg_right hmax (mul_pos h2α_pos hT).le
        exact h1.trans (add_le_add_right hdiv P.activityParam)
    _ = P.activityParam := hlim.limsup_eq

/-- Finite-horizon time-averaged enstrophy bound with explicit `O(T^{-1})` transient term on
`\langle H_1 \rangle_T`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤
      P.α₀ * P.activityParam * P.Re_ν +
        P.Re_ν * max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
  have hbal := hsol.timeAvg_energy_balance hU hT hsub
  have h0 := hsol.timeAvg_sobolevH_zero_le hU hT hsub
  have hl4_nn : 0 ≤ P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) :=
    mul_nonneg P.Re_β_pos.le (timeAvg_nonneg hT fun _ _ ↦
      setIntegral_nonneg (measurableSet_unitPeriodicBox d)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hinv_le : P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤
      P.α₀ * P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
    have h2T_pos : 0 < 2 * T := mul_pos zero_lt_two hT
    have h1 : P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤
        P.α₀ * (P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) +
          max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
      have hsub0 : -((sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T)) ≤
          max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right
          (by linarith [le_max_left (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0]) h2T_pos.le
      have hα_mul : P.α₀ * timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
          P.α₀ * (P.activityParam +
            max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) :=
        mul_le_mul_of_nonneg_left h0 P.α₀_pos.le
      linarith
    have hα0 := P.α₀_pos.ne'
    have hT0 := hT.ne'
    have hsimpl : P.α₀ * (P.activityParam +
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) +
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) =
        P.α₀ * P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv_le P.Re_ν_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ P.Re_ν_pos.ne', one_mul] at hmul
  linarith [show P.Re_ν * (P.α₀ * P.activityParam +
      max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T) =
      P.α₀ * P.activityParam * P.Re_ν +
        P.Re_ν * max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T by ring]

/-- Asymptotic time-averaged enstrophy bound
`\limsup_{T \to \infty} \langle H_1 \rangle_T \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t))) Filter.atTop ≤
      P.α₀ * P.activityParam * P.Re_ν := by
  let B : ℝ → ℝ := fun T ↦
    P.α₀ * P.activityParam * P.Re_ν + (P.Re_ν * sobolevH 0 (u 0)) / (1 * T)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.α₀ * P.activityParam * P.Re_ν)) :=
    tendsto_const_add_const_div_mul_atTop (P.α₀ * P.activityParam * P.Re_ν)
      (P.Re_ν * sobolevH 0 (u 0)) 1 zero_lt_one
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ sobolevH_nonneg 1 _)
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t))) Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_sobolevH_one_le hU hT (fun _ hτ ↦ hsub hτ.1)
        have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
          max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
        dsimp only [B]
        rw [one_mul]
        have hdiv := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax P.Re_ν_pos.le) hT.le
        exact h1.trans (add_le_add_right hdiv (P.α₀ * P.activityParam * P.Re_ν))
    _ = P.α₀ * P.activityParam * P.Re_ν := hlim.limsup_eq

/-- Finite-horizon time-averaged `L^4` energy bound with explicit `O(T^{-1})` transient term on
`\langle \int_{V_d} |u|^4 \, dx \rangle_T`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_integral_norm_pow_four_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) ≤
      P.activityParam ^ 2 + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (P.Re_β * T) := by
  have hbal := hsol.timeAvg_energy_balance hU hT hsub
  have h0 := hsol.timeAvg_sobolevH_zero_le hU hT hsub
  have hH1_nn : 0 ≤ P.Re_ν⁻¹ * timeAvg T (fun t ↦ sobolevH 1 (u t)) :=
    mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le) (timeAvg_nonneg hT fun _ _ ↦ sobolevH_nonneg 1 _)
  have hbeta_le : P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) ≤
      P.α₀ * P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
    have h2T_pos : 0 < 2 * T := mul_pos zero_lt_two hT
    have h1 : P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) ≤
        P.α₀ * (P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) +
          max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
      have hsub0 : -((sobolevH 0 (u T) - sobolevH 0 (u 0)) / (2 * T)) ≤
          max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right
          (by linarith [le_max_left (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0]) h2T_pos.le
      have hα_mul : P.α₀ * timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
          P.α₀ * (P.activityParam +
            max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) :=
        mul_le_mul_of_nonneg_left h0 P.α₀_pos.le
      linarith
    have hα0 := P.α₀_pos.ne'
    have hT0 := hT.ne'
    have hsimpl : P.α₀ * (P.activityParam +
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * P.α₀ * T)) +
        max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (2 * T) =
        P.α₀ * P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
      field_simp
      ring
    linarith
  have hdiv : timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) ≤
      (P.α₀ * P.activityParam + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T) / P.Re_β :=
    (le_div_iff₀ P.Re_β_pos).mpr (by linarith)
  have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
  have hβ0 := P.Re_β_pos.ne'
  have hT0 := hT.ne'
  have hrhs : (P.α₀ * P.activityParam +
      max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T) / P.Re_β =
      P.activityParam ^ 2 + max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / (P.Re_β * T) := by
    rw [hA]
    field_simp
  linarith

/-- Asymptotic time-averaged `L^4` energy bound
`\limsup_{T \to \infty} \langle \int_{V_d} |u|^4 \, dx \rangle_T \le \mathcal{A}_0^2`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_integral_norm_pow_four_le {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)))
      Filter.atTop ≤ P.activityParam ^ 2 := by
  let B : ℝ → ℝ := fun T ↦ P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.activityParam ^ 2)) :=
    tendsto_const_add_const_div_mul_atTop (P.activityParam ^ 2) (sobolevH 0 (u 0)) P.Re_β
      P.Re_β_pos
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦
        setIntegral_nonneg (measurableSet_unitPeriodicBox d)
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)))
        Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_integral_norm_pow_four_le hU hT (fun _ hτ ↦ hsub hτ.1)
        have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
          max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
        have hdiv := div_le_div_of_nonneg_right hmax (mul_pos P.Re_β_pos hT).le
        exact h1.trans (add_le_add_right hdiv (P.activityParam ^ 2))
    _ = P.activityParam ^ 2 := hlim.limsup_eq

/-- Planar (`d = 2`) finite-horizon base bound on `\langle P_{1,1} \rangle_T`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_planarNormP_one_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ planarNormP 1 1 (u t)) ≤
      P.α₀ * P.activityParam * P.Re_ν +
        P.Re_ν * max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
  have heq : (fun t ↦ planarNormP 1 1 (u t)) = fun t ↦ sobolevH 1 (u t) := by
    ext t
    rw [planarNormP_one_one, sobolevH_def]
  rw [heq]
  exact hsol.timeAvg_sobolevH_one_le hU hT hsub

/-- Planar (`d = 2`) asymptotic base bound
`\limsup_{T \to \infty} \langle P_{1,1} \rangle_T \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_planarNormP_one_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 1 1 (u t))) Filter.atTop ≤
      P.α₀ * P.activityParam * P.Re_ν := by
  have heq : (fun t ↦ planarNormP 1 1 (u t)) = fun t ↦ sobolevH 1 (u t) := by
    ext t
    rw [planarNormP_one_one, sobolevH_def]
  simp_rw [heq]
  exact hsol.limsup_timeAvg_sobolevH_one_le hU hsub

/-- Three-dimensional (`d = 3`) finite-horizon base bound on `\langle Q_{1,1} \rangle_T`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_threeDimNormQ_one_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 3 P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ≤
      P.α₀ * P.activityParam * P.Re_ν +
        P.Re_ν * max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T := by
  simpa only [threeDimNormQ_one_one, ← sobolevH_def] using hsol.timeAvg_sobolevH_one_le hU hT hsub

/-- Three-dimensional (`d = 3`) asymptotic base bound
`\limsup_{T \to \infty} \langle Q_{1,1} \rangle_T \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_threeDimNormQ_one_one_le {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 3 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t))) Filter.atTop ≤
      P.α₀ * P.activityParam * P.Re_ν := by
  simpa only [threeDimNormQ_one_one, ← sobolevH_def] using
    hsol.limsup_timeAvg_sobolevH_one_le hU hsub

/-! ### 2. Counterexample and Sharp Repairs for `\langle H_1 / H_0 \rangle_T` -/

/-- Counterexample showing that `\langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu` fails
arbitrarily badly without a positive lower bound on `H_0(t)`: for any `P : DimensionlessITT` and
any `C : \mathbb{R}`, a decaying zero-mean 3D helical solution satisfies `H_0(t) > 0` for all
`t \ge 0` while `\langle H_1 / H_0 \rangle_T > C \alpha_0 \mathrm{Re}_\nu` for every `T > 0` and
in the `T \to \infty` limit. -/
theorem not_limsup_timeAvg_sobolevH_one_div_zero_le (P : DimensionlessITT) (C : ℝ) :
    ∃ (U : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ Set.Ici (0 : ℝ) ⊆ U ∧
        IsPeriodicITTSolutionOn 3 P U u (fun _ _ ↦ 0) ∧
        (∀ t ≥ 0, IsPeriodicZeroMean 1 (u t)) ∧
        (∀ t ≥ 0, 0 < sobolevH 0 (u t)) ∧
        (∀ T > 0, C * (P.α₀ * P.Re_ν) <
          timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t))) ∧
        C * (P.α₀ * P.Re_ν) <
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t)))
            Filter.atTop := by
  let B : ℝ := max (P.α₀ * P.Re_ν) (C * (P.α₀ * P.Re_ν)) + 1
  obtain ⟨n, hn⟩ := exists_nat_gt B
  let k : ℤ := (n : ℤ) + 1
  have hk_gt : B < (2 * Real.pi * (k : ℝ)) ^ 2 := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
      dsimp only [k]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h2pik : (2 : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by nlinarith
    have hn_lt : B < (k : ℝ) := by
      dsimp only [k]
      push_cast
      linarith
    nlinarith
  have hk_mode : P.α₀ < (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν := by
    rw [lt_div_iff₀ P.Re_ν_pos]
    have h1 : P.α₀ * P.Re_ν < B := by
      dsimp only [B]
      linarith [le_max_left (P.α₀ * P.Re_ν) (C * (P.α₀ * P.Re_ν))]
    linarith
  have hC_lt : C * (P.α₀ * P.Re_ν) < (2 * Real.pi * (k : ℝ)) ^ 2 := by
    have h1 : C * (P.α₀ * P.Re_ν) < B := by
      dsimp only [B]
      linarith [le_max_right (P.α₀ * P.Re_ν) (C * (P.α₀ * P.Re_ν))]
    linarith
  refine ⟨decayingHelicalDomain P k 1, decayingHelicalVelocity P k 1,
    isOpen_decayingHelicalDomain P k 1, Ici_subset_decayingHelicalDomain hk_mode zero_lt_one,
    isPeriodicITTSolutionOn_decayingHelicalVelocity P k hk_mode zero_lt_one,
    ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [decayingHelicalVelocity_def]
    have hk0 : k ≠ 0 := by dsimp only [k]; omega
    exact (isPeriodicZeroMean_helicalMode hk0).smul _
  · intro t ht
    have hden_pos : 0 < decayingHelicalDenom P k 1 t :=
      mem_decayingHelicalDomain_iff.mp (Ici_subset_decayingHelicalDomain hk_mode zero_lt_one ht)
    rw [sobolevH_apply, unitSobolevEnergy_zero_decayingHelicalVelocity,
      decayingHelicalAmplitude_apply]
    exact sq_pos_of_pos (Real.rpow_pos_of_pos hden_pos _)
  · intro T hT
    have hratio : ∀ t ≥ 0,
        sobolevH 1 (decayingHelicalVelocity P k 1 t) /
          sobolevH 0 (decayingHelicalVelocity P k 1 t) = (2 * Real.pi * (k : ℝ)) ^ 2 := by
      intro t ht
      have hden_pos : 0 < decayingHelicalDenom P k 1 t :=
        mem_decayingHelicalDomain_iff.mp (Ici_subset_decayingHelicalDomain hk_mode zero_lt_one ht)
      have hamp_ne : decayingHelicalAmplitude P k 1 t ^ 2 ≠ 0 := by
        rw [decayingHelicalAmplitude_apply]
        exact (sq_pos_of_pos (Real.rpow_pos_of_pos hden_pos _)).ne'
      rw [sobolevH_apply, sobolevH_apply, unitSobolevEnergy_one_decayingHelicalVelocity,
        unitSobolevEnergy_zero_decayingHelicalVelocity, mul_div_cancel_left₀ _ hamp_ne]
    have havg : timeAvg T (fun t ↦ sobolevH 1 (decayingHelicalVelocity P k 1 t) /
        sobolevH 0 (decayingHelicalVelocity P k 1 t)) = (2 * Real.pi * (k : ℝ)) ^ 2 := by
      have hcongr : ∫ τ in (0 : ℝ)..T,
          sobolevH 1 (decayingHelicalVelocity P k 1 τ) /
            sobolevH 0 (decayingHelicalVelocity P k 1 τ) =
          ∫ _ in (0 : ℝ)..T, (2 * Real.pi * (k : ℝ)) ^ 2 := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hτ
        exact hratio τ hτ.1
      rw [timeAvg_apply, hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ hT.ne']
    rwa [havg]
  · have hev : ∀ᶠ T in Filter.atTop,
        timeAvg T (fun t ↦ sobolevH 1 (decayingHelicalVelocity P k 1 t) /
          sobolevH 0 (decayingHelicalVelocity P k 1 t)) = (2 * Real.pi * (k : ℝ)) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hcongr : ∫ τ in (0 : ℝ)..T,
          sobolevH 1 (decayingHelicalVelocity P k 1 τ) /
            sobolevH 0 (decayingHelicalVelocity P k 1 τ) =
          ∫ _ in (0 : ℝ)..T, (2 * Real.pi * (k : ℝ)) ^ 2 := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hτ
        have hden_pos : 0 < decayingHelicalDenom P k 1 τ :=
          mem_decayingHelicalDomain_iff.mp
            (Ici_subset_decayingHelicalDomain hk_mode zero_lt_one hτ.1)
        have hamp_ne : decayingHelicalAmplitude P k 1 τ ^ 2 ≠ 0 := by
          rw [decayingHelicalAmplitude_apply]
          exact (sq_pos_of_pos (Real.rpow_pos_of_pos hden_pos _)).ne'
        rw [sobolevH_apply, sobolevH_apply, unitSobolevEnergy_one_decayingHelicalVelocity,
          unitSobolevEnergy_zero_decayingHelicalVelocity, mul_div_cancel_left₀ _ hamp_ne]
      rw [timeAvg_apply, hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ hT.ne']
    have hlim : Tendsto (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (decayingHelicalVelocity P k 1 t) /
        sobolevH 0 (decayingHelicalVelocity P k 1 t))) Filter.atTop
        (𝓝 ((2 * Real.pi * (k : ℝ)) ^ 2)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rwa [hlim.limsup_eq]

/-- Exact finite-horizon logarithmic repair of `\langle H_1 / H_0 \rangle_T` when `H_0(t) > 0` on
`[0, T]`, with boundary term `(\mathrm{Re}_\nu / (2T)) \log(H_0(0)/H_0(T))`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (hpos : ∀ t ∈ Set.Icc 0 T, 0 < sobolevH 0 (u t)) :
    timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t)) ≤
      P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) * Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) := by
  have hE_cont : ContinuousOn (fun t ↦ sobolevH 0 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_sobolevH_zero hU (hsub ht)).continuousAt.continuousWithinAt
  have hH1_cont : ContinuousOn (fun t ↦ sobolevH 1 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) 1).continuousAt.continuousWithinAt
  have hlog_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ Real.log (sobolevH 0 (u τ)))
        (deriv (fun τ ↦ sobolevH 0 (u τ)) t / sobolevH 0 (u t)) t := by
    intro t ht
    have hd := hsol.hasDerivAt_sobolevH_zero hU (hsub ht)
    have hd' : HasDerivAt (fun τ ↦ sobolevH 0 (u τ))
        (deriv (fun τ ↦ sobolevH 0 (u τ)) t) t := by
      rw [hd.deriv]
      exact hd
    exact hd'.log (hpos t ht).ne'
  have hdt_cont : ContinuousOn (fun t ↦ deriv (fun τ ↦ sobolevH 0 (u τ)) t) (Set.Icc 0 T) := by
    have heq : ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ sobolevH 0 (u τ)) t =
        2 * (P.α₀ * sobolevH 0 (u t) - P.Re_ν⁻¹ * sobolevH 1 (u t) -
          P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) :=
      fun t ht ↦ (hsol.hasDerivAt_sobolevH_zero hU (hsub ht)).deriv
    refine ContinuousOn.congr ?_ heq
    exact (((continuousOn_const.mul hE_cont).sub (continuousOn_const.mul hH1_cont)).sub
      (continuousOn_const.mul (hsol.continuousOn_integral_norm_pow_four hU hsub))).const_mul 2
  have hlog_int : IntervalIntegrable
      (fun t ↦ deriv (fun τ ↦ sobolevH 0 (u τ)) t / sobolevH 0 (u t)) volume 0 T :=
    (hdt_cont.div hE_cont fun t ht ↦ (hpos t ht).ne').intervalIntegrable_of_Icc hT.le
  have hftc := timeAvg_deriv hT hlog_deriv hlog_int
  have hpt : ∀ t ∈ Set.Icc 0 T,
      P.Re_ν⁻¹ * (sobolevH 1 (u t) / sobolevH 0 (u t)) ≤
        P.α₀ - (1 / 2 : ℝ) * (deriv (fun τ ↦ sobolevH 0 (u τ)) t / sobolevH 0 (u t)) := by
    intro t ht
    have hid := hsol.sobolevH_zero_energy_identity hU (hsub ht)
    have hEt_pos := hpos t ht
    have hl4_nn : 0 ≤ P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ) :=
      mul_nonneg P.Re_β_pos.le (setIntegral_nonneg (measurableSet_unitPeriodicBox d)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 0 (u τ)) t +
        P.Re_ν⁻¹ * sobolevH 1 (u t) ≤ P.α₀ * sobolevH 0 (u t) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hEt_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_right₀ _ hEt_pos.ne'] at h2
    linarith
  have hratio_int : IntervalIntegrable
      (fun t ↦ P.Re_ν⁻¹ * (sobolevH 1 (u t) / sobolevH 0 (u t))) volume 0 T :=
    ((hH1_cont.div hE_cont fun t ht ↦ (hpos t ht).ne').const_mul P.Re_ν⁻¹).intervalIntegrable_of_Icc
      hT.le
  have hmono := timeAvg_mono hT hratio_int
    (intervalIntegrable_const.sub (hlog_int.const_mul (1 / 2 : ℝ))) hpt
  rw [timeAvg_const_mul,
    timeAvg_sub intervalIntegrable_const (hlog_int.const_mul (1 / 2 : ℝ)),
    timeAvg_const hT.ne' P.α₀, timeAvg_const_mul, hftc] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono P.Re_ν_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ P.Re_ν_pos.ne', one_mul] at hmul
  have hlog_sub : Real.log (sobolevH 0 (u T)) - Real.log (sobolevH 0 (u 0)) =
      -Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) := by
    rw [Real.log_div (hpos 0 ⟨le_rfl, hT.le⟩).ne' (hpos T ⟨hT.le, le_rfl⟩).ne']
    ring
  rw [hlog_sub] at hmul
  have hT0 := hT.ne'
  have hrhs : P.Re_ν * (P.α₀ - (1 / 2 : ℝ) *
      (-Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) / T)) =
      P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) * Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) := by
    field_simp
    ring
  linarith

/-- Asymptotic ratio bound
`\limsup_{T \to \infty} \langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu`
under any uniform positive kinetic-energy floor `H_0(u(t)) \ge c > 0`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_div_zero_le_of_ge {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    {c : ℝ} (hc : 0 < c) (hfloor : ∀ t ≥ 0, c ≤ sobolevH 0 (u t)) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t)))
      Filter.atTop ≤ P.α₀ * P.Re_ν := by
  have h0_pos : 0 < sobolevH 0 (u 0) := lt_of_lt_of_le hc (hfloor 0 le_rfl)
  let Clog : ℝ := max (Real.log (sobolevH 0 (u 0) / c)) 0
  let B : ℝ → ℝ := fun T ↦ P.α₀ * P.Re_ν + (P.Re_ν * Clog) / (2 * T)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.α₀ * P.Re_ν)) :=
    tendsto_const_add_const_div_mul_atTop (P.α₀ * P.Re_ν) (P.Re_ν * Clog) 2 zero_lt_two
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦
        div_nonneg (sobolevH_nonneg 1 _) (sobolevH_nonneg 0 _))
  calc Filter.limsup (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / sobolevH 0 (u t)))
        Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_sobolevH_one_div_zero_le hU hT (fun _ hτ ↦ hsub hτ.1)
          (fun t ht ↦ lt_of_lt_of_le hc (hfloor t ht.1))
        have hT_pos : 0 < sobolevH 0 (u T) := lt_of_lt_of_le hc (hfloor T hT.le)
        have hlog_le : Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) ≤ Clog :=
          (Real.log_le_log (div_pos h0_pos hT_pos)
            (div_le_div_of_nonneg_left h0_pos.le hc (hfloor T hT.le))).trans (le_max_left _ _)
        dsimp only [B]
        have hstep : (P.Re_ν / (2 * T)) * Real.log (sobolevH 0 (u 0) / sobolevH 0 (u T)) ≤
            (P.Re_ν * Clog) / (2 * T) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le P.Re_ν_pos.le) (mul_pos zero_lt_two hT).le
        linarith
    _ = P.α₀ * P.Re_ν := hlim.limsup_eq

/-- Unconditional platform-regularized finite-horizon bound on
`\langle H_1 / (H_0 + \mathcal{A}_0) \rangle_T` for smooth periodic dimensionless ITT solutions. -/
theorem IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_add_activityParam_le
    {d : ℕ} {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam)) ≤
      P.α₀ * P.Re_ν +
        (P.Re_ν / (2 * T)) *
          Real.log ((sobolevH 0 (u 0) + P.activityParam) / P.activityParam) := by
  have hE_cont : ContinuousOn (fun t ↦ sobolevH 0 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_sobolevH_zero hU (hsub ht)).continuousAt.continuousWithinAt
  have hH1_cont : ContinuousOn (fun t ↦ sobolevH 1 (u t)) (Set.Icc 0 T) :=
    fun t ht ↦ (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) 1).continuousAt.continuousWithinAt
  have hden_pos : ∀ t, 0 < sobolevH 0 (u t) + P.activityParam :=
    fun t ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg 0 (u t)) P.activityParam_pos
  have hlog_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ Real.log (sobolevH 0 (u τ) + P.activityParam))
        (deriv (fun τ ↦ sobolevH 0 (u τ)) t / (sobolevH 0 (u t) + P.activityParam)) t := by
    intro t ht
    have hd := hsol.hasDerivAt_sobolevH_zero hU (hsub ht)
    have hd' : HasDerivAt (fun τ ↦ sobolevH 0 (u τ))
        (deriv (fun τ ↦ sobolevH 0 (u τ)) t) t := by
      rw [hd.deriv]
      exact hd
    exact (hd'.add_const P.activityParam).log (hden_pos t).ne'
  have hdt_cont : ContinuousOn (fun t ↦ deriv (fun τ ↦ sobolevH 0 (u τ)) t) (Set.Icc 0 T) := by
    have heq : ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ sobolevH 0 (u τ)) t =
        2 * (P.α₀ * sobolevH 0 (u t) - P.Re_ν⁻¹ * sobolevH 1 (u t) -
          P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) :=
      fun t ht ↦ (hsol.hasDerivAt_sobolevH_zero hU (hsub ht)).deriv
    refine ContinuousOn.congr ?_ heq
    exact (((continuousOn_const.mul hE_cont).sub (continuousOn_const.mul hH1_cont)).sub
      (continuousOn_const.mul (hsol.continuousOn_integral_norm_pow_four hU hsub))).const_mul 2
  have hden_cont : ContinuousOn (fun t ↦ sobolevH 0 (u t) + P.activityParam) (Set.Icc 0 T) :=
    hE_cont.add continuousOn_const
  have hlog_int : IntervalIntegrable
      (fun t ↦ deriv (fun τ ↦ sobolevH 0 (u τ)) t / (sobolevH 0 (u t) + P.activityParam))
      volume 0 T :=
    (hdt_cont.div hden_cont fun t _ ↦ (hden_pos t).ne').intervalIntegrable_of_Icc hT.le
  have hftc := timeAvg_deriv hT hlog_deriv hlog_int
  have hpt : ∀ t ∈ Set.Icc 0 T,
      P.Re_ν⁻¹ * (sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam)) ≤
        P.α₀ - (1 / 2 : ℝ) *
          (deriv (fun τ ↦ sobolevH 0 (u τ)) t / (sobolevH 0 (u t) + P.activityParam)) := by
    intro t ht
    have hid := hsol.sobolevH_zero_energy_identity hU (hsub ht)
    have hdp := hden_pos t
    have hl4_nn : 0 ≤ P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ) :=
      mul_nonneg P.Re_β_pos.le (setIntegral_nonneg (measurableSet_unitPeriodicBox d)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 0 (u τ)) t +
        P.Re_ν⁻¹ * sobolevH 1 (u t) ≤ P.α₀ * (sobolevH 0 (u t) + P.activityParam) := by
      have hα_nn : 0 ≤ P.α₀ * P.activityParam := mul_pos P.α₀_pos P.activityParam_pos |>.le
      nlinarith
    have h2 := div_le_div_of_nonneg_right h1 hdp.le
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_right₀ _ hdp.ne'] at h2
    linarith
  have hratio_int : IntervalIntegrable
      (fun t ↦ P.Re_ν⁻¹ * (sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam))) volume 0 T :=
    ((hH1_cont.div hden_cont fun t _ ↦
      (hden_pos t).ne').const_mul P.Re_ν⁻¹).intervalIntegrable_of_Icc hT.le
  have hmono := timeAvg_mono hT hratio_int
    (intervalIntegrable_const.sub (hlog_int.const_mul (1 / 2 : ℝ))) hpt
  rw [timeAvg_const_mul,
    timeAvg_sub intervalIntegrable_const (hlog_int.const_mul (1 / 2 : ℝ)),
    timeAvg_const hT.ne' P.α₀, timeAvg_const_mul, hftc] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono P.Re_ν_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ P.Re_ν_pos.ne', one_mul] at hmul
  have hlog_le : -(Real.log (sobolevH 0 (u T) + P.activityParam) -
      Real.log (sobolevH 0 (u 0) + P.activityParam)) ≤
      Real.log ((sobolevH 0 (u 0) + P.activityParam) / P.activityParam) := by
    rw [Real.log_div (hden_pos 0).ne' P.activityParam_pos.ne']
    have hmono_log : Real.log P.activityParam ≤ Real.log (sobolevH 0 (u T) + P.activityParam) :=
      Real.log_le_log P.activityParam_pos (by linarith [sobolevH_nonneg 0 (u T)])
    linarith
  have hT0 := hT.ne'
  have hstep : P.Re_ν * (P.α₀ - (1 / 2 : ℝ) *
      ((Real.log (sobolevH 0 (u T) + P.activityParam) -
        Real.log (sobolevH 0 (u 0) + P.activityParam)) / T)) ≤
      P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) *
        Real.log ((sobolevH 0 (u 0) + P.activityParam) / P.activityParam) := by
    have hsub_eq : P.Re_ν * (P.α₀ - (1 / 2 : ℝ) *
        ((Real.log (sobolevH 0 (u T) + P.activityParam) -
          Real.log (sobolevH 0 (u 0) + P.activityParam)) / T)) =
        P.α₀ * P.Re_ν + (P.Re_ν / (2 * T)) *
          (-(Real.log (sobolevH 0 (u T) + P.activityParam) -
            Real.log (sobolevH 0 (u 0) + P.activityParam))) := by
      field_simp
      ring
    rw [hsub_eq]
    have hcoeff : 0 ≤ P.Re_ν / (2 * T) := div_nonneg P.Re_ν_pos.le (mul_pos zero_lt_two hT).le
    exact add_le_add_right (mul_le_mul_of_nonneg_left hlog_le hcoeff) (P.α₀ * P.Re_ν)
  exact hmul.trans hstep

/-- Unconditional asymptotic platform-regularized ratio bound on
`\langle H_1 / (H_0 + \mathcal{A}_0) \rangle_T`. -/
theorem IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_div_zero_add_activityParam_le
    {d : ℕ} {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup
      (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam)))
      Filter.atTop ≤ P.α₀ * P.Re_ν := by
  let Clog : ℝ := Real.log ((sobolevH 0 (u 0) + P.activityParam) / P.activityParam)
  let B : ℝ → ℝ := fun T ↦ P.α₀ * P.Re_ν + (P.Re_ν * Clog) / (2 * T)
  have hlim : Tendsto B Filter.atTop (𝓝 (P.α₀ * P.Re_ν)) :=
    tendsto_const_add_const_div_mul_atTop (P.α₀ * P.Re_ν) (P.Re_ν * Clog) 2 zero_lt_two
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun T ↦
      timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦
        div_nonneg (sobolevH_nonneg 1 _)
          (add_pos_of_nonneg_of_pos (sobolevH_nonneg 0 _) P.activityParam_pos).le)
  calc Filter.limsup
        (fun T ↦ timeAvg T (fun t ↦ sobolevH 1 (u t) / (sobolevH 0 (u t) + P.activityParam)))
        Filter.atTop
      ≤ Filter.limsup B Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h1 := hsol.timeAvg_sobolevH_one_div_zero_add_activityParam_le hU hT
          (fun _ hτ ↦ hsub hτ.1)
        dsimp only [B, Clog]
        rwa [div_mul_eq_mul_div] at h1
    _ = P.α₀ * P.Re_ν := hlim.limsup_eq

end Papers.arxiv_2206_00414

end
