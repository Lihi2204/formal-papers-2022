module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v2), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2208_11542.ConvergenceRates
public import Papers.arxiv_2208_11542.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2208_11542.BallCubeMoments
import Papers.arxiv_2208_11542.JensenBounds

/-!
# The `δ`-Effect, High-Dimensional Collapse, and Deterministic Design Efficiency

This module formalizes the high-dimensional breakdown of the asymptotic weak-covering radius in
Section 3.3 and the uniform `δ`-cube sampling and deterministic/low-discrepancy design analyses in
Sections 4.1 and 4.2 of Noonan and Zhigljavsky, *Improving exploration strategies in large
dimensions and rate of convergence of global random search algorithms*, `arXiv:2208.11542v2`,
under standard Lean axioms.

## Main declarations

* `coveredRegion_deltaCube_subset_enlarged`, `expectedCoverage_deltaCube_le_enlarged_volume`,
  `tendsto_expectedCoverage_deltaCube_asymptoticRadius`,
  `deltaCube_asymptotic_limit_lt_unitCube`: asymptotic suboptimality of `0 < δ < 1` relative to
  `δ = 1` as `n → ∞` in fixed dimension `d ≥ 1`.
* `tendsto_joint_dist_prob_sqrt_one`, `tendsto_joint_dist_prob_sqrt_zero`,
  `tendsto_expectedCoverage_product_sqrt_zero`: high-dimensional `√d`-scale concentration for
  product probability measures with equal coordinate means.
* `exists_delta_lt_one_expectedCoverage_eq_one_and_unitCube_lt_one`,
  `tendsto_expectedCoverage_deltaCube_sqrt_one`, `tendsto_expectedCoverage_unitCube_sqrt_zero`,
  `delta_effect_high_dim_dichotomy`, `tendsto_refined_jensen_half_vs_one`: finite-sample and
  high-dimensional `δ`-effect, including the `3 / 4`-Jensen comparison at `δ = 1 / 2` vs. `δ = 1`.
* `eventually_asymptoticRadius_le_quarter_sqrt`,
  `tendsto_expectedCoverage_unitCube_asymptoticRadius_dim_zero`: high-dimensional collapse of
  expected coverage at the Weibull asymptotic radius `r_{n, 1 - γ}`.
* `weakCoveringRadius`, `weakCoveringSampleThreshold`,
  `eventually_weakCoveringRadius_deltaCube_lt_unitCube`,
  `eventually_weakCoveringSampleThreshold_deltaCube_lt_unitCube`: quantile radius `r_{n, 1 - γ}`
  and sample-size threshold `n_γ`, with strict high-dimensional improvements under `C_δ` sampling.
* `deterministicCoverage`, `coverageEfficiencyRatio`,
  `expectedCoverage_eq_integral_deterministicCoverage`,
  `exists_deltaCube_design_deterministicCoverage_ge`,
  `deterministicCoverage_unitCube_le_mul_unitBallVolume`,
  `deterministicCoverage_le_div_dim_of_le_quarter_sqrt`,
  `tendsto_sSup_deterministicCoverage_asymptoticRadius_zero`: deterministic covered proportion,
  efficiency ratio, Fubini identity, deterministic realization in `C_δ`, universal `n * r ^ d * V_d`
  cap, `16 * n / d` bound for `r ≤ √d / 4`, and universal collapse at the asymptotic radius.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v2`):
* Section 3.3 (`\label{key_figure1}`, line 727): high-dimensional collapse of expected coverage at
  the asymptotic radius `r_{n, 1 - γ}` for fixed sample size `n`.
* Section 4.1 (`\label{sec:delta1_1}`, `\label{key_figure13}`–`\label{key_figure16}`,
  `\label{covering_table}`, `\label{n_gamma_1}`, `\label{n_gamma_3}`, lines 851–987): `δ`-cube
  sampling, asymptotic limit vs. high-dimensional `δ`-effect, `3 / 4`-Jensen comparison, and
  `r_{n, 1 - γ}` / `n_γ` thresholds.
* Section 4.2 (`\label{sec:delta1_2}`, `\label{key_figure17}`–`\label{key_figure20}`,
  `\label{sobol_efficiency1}`–`\label{sobol_efficiency2}`, lines 989–1050): deterministic /
  low-discrepancy designs, efficiency ratios, and universal high-dimensional collapse.

See `Papers/arxiv-2208.11542/JensenBounds.lean`,
`Papers/arxiv-2208.11542/BetaAndDesigns.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal

/-! ### 1. Uniform `δ`-cube sampling, asymptotic suboptimality, and the `δ`-effect -/

private lemma ae_mem_deltaCube (d : ℕ) (δ : ℝ) :
    ∀ᵐ x ∂deltaCubeMeasure d δ, x ∈ deltaCube d δ := by
  rw [ae_iff, deltaCubeMeasure_def, lebesgueUniformOn_def,
    ProbabilityTheory.cond_apply (measurableSet_deltaCube d δ) volume,
    show deltaCube d δ ∩ {x | x ∉ deltaCube d δ} = ∅ by ext; simp, measure_empty, mul_zero]

private lemma measurable_closedBall_measureReal {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (r : ℝ) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ P.real (closedBall u r)) := by
  have hs : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ r} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hpre (u : EuclideanSpace ℝ (Fin d)) :
      Prod.mk u ⁻¹' {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ r} =
        closedBall u r := by ext x; simp [dist_comm]
  simp_rw [Measure.real, ← hpre]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)

private lemma measurable_ballCubeProb_point {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ballCubeProb d δ u r) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  simp_rw [ballCubeProb_def]; exact measurable_closedBall_measureReal (deltaCubeMeasure d δ) r

private lemma mem_enlarged_deltaCube_of_dist_le {d : ℕ} {δ r : ℝ} (hr : 0 ≤ r)
    {u x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ deltaCube d δ) (hdist : dist u x ≤ r) :
    u ∈ deltaCube d (δ + 2 * r) := by
  refine mem_deltaCube.mpr fun i ↦ ?_
  rw [dist_eq_norm] at hdist
  have hsq : (u i - x i) ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k - x k)) (Finset.mem_univ i)).trans
      ((norm_sub_sq_eq_sum u x).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hdist 2))
  have habs : |u i - x i| ≤ r := by simpa only [abs_of_nonneg hr] using sq_le_sq.mp hsq
  have hxi := mem_deltaCube.mp hx i
  rw [abs_sub_le_iff] at habs
  exact ⟨by linarith [hxi.1, habs.2], by linarith [hxi.2, habs.1]⟩

/-- If all `n` design centers lie in `C_δ` and `0 ≤ r`, then every point of `[0, 1]^d` covered at
radius `r` lies in `[0, 1]^d ∩ C_{δ + 2 r}`. -/
theorem coveredRegion_deltaCube_subset_enlarged {d n : ℕ} {δ r : ℝ}
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} (hpts : ∀ j : Fin n, pts j ∈ deltaCube d δ)
    (hr : 0 ≤ r) :
    coveredRegion (EuclideanSpace.unitCube d) pts r ⊆
      EuclideanSpace.unitCube d ∩ deltaCube d (δ + 2 * r) := fun _ hu ↦ by
  rw [coveredRegion_eq_inter_ballUnion] at hu
  obtain ⟨j, hj⟩ := mem_ballUnion.mp hu.2
  exact ⟨hu.1, mem_enlarged_deltaCube_of_dist_le hr (hpts j) hj⟩

private lemma ballCubeProb_eq_zero_of_notMem_enlarged {d : ℕ} {δ r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∉ deltaCube d (δ + 2 * r)) :
    ballCubeProb d δ u r = 0 := by
  have hdisj : deltaCube d δ ∩ closedBall u r = ∅ := eq_empty_iff_forall_notMem.mpr
    fun x ⟨hx, hcb⟩ ↦ hu (mem_enlarged_deltaCube_of_dist_le hr hx (by rwa [dist_comm]))
  rw [ballCubeProb_def, deltaCubeMeasure_def,
    lebesgueUniformOn_real_apply (measurableSet_deltaCube d δ), hdisj, measureReal_empty, zero_div]

/-- For `0 < δ`, `0 ≤ r`, and `δ + 2 * r ≤ 1`, uniform `n`-point sampling in `C_δ` covers in
expectation at most a `(δ + 2 * r) ^ d` fraction of `[0, 1]^d`. -/
theorem expectedCoverage_deltaCube_le_enlarged_volume {d : ℕ} {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 ≤ r) (hδr : δ + 2 * r ≤ 1) (n : ℕ) [NeZero n] :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      (δ + 2 * r) ^ d := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [expectedCoverage_eq_integral_cond]; simp_rw [← ballCubeProb_def]
  have hm := measurable_ballCubeProb_point (d := d) hδ r
  have hint : Integrable (fun u ↦ 1 - (1 - ballCubeProb d δ u r) ^ n)
      (EuclideanSpace.unitCubeMeasure d) :=
    Integrable.of_mem_Icc 0 1
      ((measurable_const.sub ((measurable_const.sub hm).pow_const n)).aemeasurable)
      (Eventually.of_forall fun u ↦ by
        have h0 := ballCubeProb_nonneg d δ u r; have h1 := ballCubeProb_le_one d δ u r
        exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)),
          sub_le_self 1 (pow_nonneg (by linarith) n)⟩)
  let E := deltaCube d (δ + 2 * r)
  have hE : MeasurableSet E := measurableSet_deltaCube d (δ + 2 * r)
  have hle (u : EuclideanSpace ℝ (Fin d)) :
      1 - (1 - ballCubeProb d δ u r) ^ n ≤
        E.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) u := by
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu, Pi.one_apply]
      exact sub_le_self 1 (pow_nonneg (sub_nonneg.mpr (ballCubeProb_le_one d δ u r)) n)
    · simp [Set.indicator_of_notMem hu, ballCubeProb_eq_zero_of_notMem_enlarged hr hu]
  refine (integral_mono hint ((integrable_const (1 : ℝ)).indicator hE) hle).trans_eq ?_
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_one, ← lebesgueUniformOn_unitCube,
    lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d)
      (deltaCube_subset_unitCube hδr),
    volumeReal_unitCube, div_one, volumeReal_deltaCube d (by linarith)]

/-- As `n → ∞` at the asymptotic weak-covering radius `asymptoticRadius d n γ`, expected coverage
of `[0, 1]^d` under `n` i.i.d. uniform samples in `C_δ` (`0 < δ < 1`) converges to
`δ ^ d * (1 - γ ^ ((δ ^ d)⁻¹))`. -/
theorem tendsto_expectedCoverage_deltaCube_asymptoticRadius {d : ℕ} (hd : 1 ≤ d) {δ γ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n : ℕ+ ↦
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) (n : ℕ)
        (asymptoticRadius d (n : ℕ) γ))
      atTop (nhds (δ ^ d * (1 - γ ^ ((δ ^ d)⁻¹)))) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ0
  let rad : ℕ → ℝ := fun m ↦ asymptoticRadius d m γ
  have hlog_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hrad_nn (k : ℕ) : 0 ≤ rad (k + 1) := by
    dsimp only [rad]; rw [asymptoticRadius_eq hd (k + 1) hγ0 hγ1]
    exact mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (EuclideanSpace.unitBallVolume_pos d).le) _)
      (Real.rpow_nonneg hlog_pos.le _)
  have hrad_tend : Tendsto (fun k : ℕ ↦ rad (k + 1)) atTop (nhds 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d)
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
        (EuclideanSpace.unitBallVolume_pos d)
    have hrp : Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d) ^ (-(1 : ℝ) / d))
        atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (div_pos zero_lt_one (Nat.cast_pos.mpr hd))).comp hbase).congr
        fun k ↦ by dsimp only [Function.comp_apply]; rw [neg_div]
    simpa [rad, asymptoticRadius_eq hd _ hγ0 hγ1] using
      hrp.mul_const ((-Real.log γ) ^ ((1 : ℝ) / d))
  have hvol_rad (k : ℕ) :
      EuclideanSpace.unitBallVolume d * rad (k + 1) ^ d = (-Real.log γ) / ((k + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * EuclideanSpace.unitBallVolume d :=
      mul_pos (by positivity) (EuclideanSpace.unitBallVolume_pos d)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
    dsimp only [rad]
    rw [asymptoticRadius_eq hd (k + 1) hγ0 hγ1, mul_pow, ← Real.rpow_natCast _ d,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hlog_pos.le,
      div_mul_cancel₀ (-1) hd_ne, div_mul_cancel₀ 1 hd_ne, Real.rpow_neg_one, Real.rpow_one]
    field_simp [(EuclideanSpace.unitBallVolume_pos d).ne']
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k u ↦
    1 - (1 - ballCubeProb d δ u (rad (k + 1))) ^ (k + 1)
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (interior (deltaCube d δ)).indicator (fun _ ↦ 1 - γ ^ ((δ ^ d)⁻¹))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (EuclideanSpace.unitCubeMeasure d) :=
    (measurable_const.sub ((measurable_const.sub
      (measurable_ballCubeProb_point hδ0 (rad (k + 1)))).pow_const (k + 1))).aestronglyMeasurable
  have hF_bdd (k : ℕ) : ∀ᵐ u ∂(EuclideanSpace.unitCubeMeasure d), ‖F k u‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun u ↦ by
      have h0 := ballCubeProb_nonneg d δ u (rad (k + 1))
      have h1 := ballCubeProb_le_one d δ u (rad (k + 1))
      have hp0 : 0 ≤ (1 - ballCubeProb d δ u (rad (k + 1))) ^ (k + 1) := pow_nonneg (by linarith) _
      have hp1 : (1 - ballCubeProb d δ u (rad (k + 1))) ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; linarith)]; dsimp [F]; linarith
  have hfront_vol : volume (frontier (deltaCube d δ)) = 0 :=
    (compact_convex_frontier_volume_zero (isCompact_deltaCube d δ) (convex_deltaCube d δ)
      (by rw [volumeReal_deltaCube d hδ0.le]; exact pow_pos hδ0 d)).2.1
  have hae_nf : ∀ᵐ u ∂(EuclideanSpace.unitCubeMeasure d), u ∉ frontier (deltaCube d δ) := by
    rw [ae_iff,
      show {u | ¬ u ∉ frontier (deltaCube d δ)} = frontier (deltaCube d δ) by ext; simp,
      ← lebesgueUniformOn_unitCube, lebesgueUniformOn_def,
      ProbabilityTheory.cond_apply (EuclideanSpace.measurableSet_unitCube d) volume,
      measure_mono_null inter_subset_right hfront_vol, mul_zero]
  have hae_tend : ∀ᵐ u ∂(EuclideanSpace.unitCubeMeasure d),
      Tendsto (fun k ↦ F k u) atTop (nhds (g u)) := by
    refine hae_nf.mono fun u hu_nf ↦ ?_
    by_cases hu_int : u ∈ interior (deltaCube d δ)
    · rw [show g u = 1 - γ ^ ((δ ^ d)⁻¹) from Set.indicator_of_mem hu_int _]
      obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu_int)
      have hev : ∀ᶠ k : ℕ in atTop,
          F k u = 1 - (1 + (Real.log γ / δ ^ d) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
        filter_upwards [hrad_tend.eventually (gt_mem_nhds hε_pos)] with k hk
        have hcb_sub := (closedBall_subset_ball hk).trans hball_sub
        have hp_eq : ballCubeProb d δ u (rad (k + 1)) =
            (-Real.log γ / δ ^ d) / ((k + 1 : ℕ) : ℝ) := by
          rw [ballCubeProb_def, deltaCubeMeasure_def,
            lebesgueUniformOn_real_of_subset (measurableSet_deltaCube d δ) hcb_sub,
            volumeReal_closedBall_eq u (hrad_nn k), hvol_rad k,
            volumeReal_deltaCube d hδ0.le, div_right_comm]
        dsimp [F]; rw [hp_eq]; ring
      have h1 := (Real.tendsto_one_add_div_pow_exp (Real.log γ / δ ^ d)).comp
        (tendsto_add_atTop_nat 1)
      rw [show Real.exp (Real.log γ / δ ^ d) = γ ^ ((δ ^ d)⁻¹) by
        rw [Real.rpow_def_of_pos hγ0, div_eq_mul_inv]] at h1
      exact (by simpa using tendsto_const_nhds.sub h1 : Tendsto _ atTop _).congr'
        (hev.mono fun _ hk ↦ hk.symm)
    · rw [show g u = 0 from Set.indicator_of_notMem hu_int _]
      have hu_ndc : u ∉ deltaCube d δ := fun h ↦
        hu_nf (by rw [frontier, (isClosed_deltaCube d δ).closure_eq]; exact ⟨h, hu_int⟩)
      obtain ⟨ε, hε_pos, hball_compl⟩ :=
        Metric.isOpen_iff.mp (isClosed_deltaCube d δ).isOpen_compl u hu_ndc
      have hev : ∀ᶠ k : ℕ in atTop, F k u = 0 := by
        filter_upwards [hrad_tend.eventually (gt_mem_nhds hε_pos)] with k hk
        have hdisj : deltaCube d δ ∩ closedBall u (rad (k + 1)) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hcb⟩ ↦
            hball_compl (closedBall_subset_ball hk hcb) hx
        have hp0 : ballCubeProb d δ u (rad (k + 1)) = 0 := by
          rw [ballCubeProb_def, deltaCubeMeasure_def,
            lebesgueUniformOn_real_apply (measurableSet_deltaCube d δ), hdisj, measureReal_empty,
            zero_div]
        dsimp [F]; simp [hp0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
    (integrable_const (1 : ℝ)) hF_bdd hae_tend
  have hint_g : ∫ u, g u ∂(EuclideanSpace.unitCubeMeasure d) = δ ^ d * (1 - γ ^ ((δ ^ d)⁻¹)) := by
    dsimp [g]
    rw [integral_indicator_const _ isOpen_interior.measurableSet, smul_eq_mul,
      ← lebesgueUniformOn_unitCube,
      lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d)
        (interior_subset.trans (deltaCube_subset_unitCube hδ1.le)), volumeReal_unitCube, div_one]
    have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := deltaCube d δ)
      (t := interior (deltaCube d δ)) isOpen_interior.measurableSet
      (isCompact_deltaCube d δ).measure_lt_top.ne
    rw [inter_eq_self_of_subset_right interior_subset,
      ← show frontier (deltaCube d δ) = deltaCube d δ \ interior (deltaCube d δ) by
        rw [frontier, (isClosed_deltaCube d δ).closure_eq],
      show volume.real (frontier (deltaCube d δ)) = 0 by simp [Measure.real, hfront_vol],
      add_zero, volumeReal_deltaCube d hδ0.le] at hsplit
    rw [hsplit]
  rw [hint_g] at hdom
  have hint_F (k : ℕ) : ∫ u, F k u ∂(EuclideanSpace.unitCubeMeasure d) =
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) (k + 1)
        (rad (k + 1)) := by
    rw [expectedCoverage_eq_integral_cond]; simp_rw [← ballCubeProb_def]; rfl
  simp_rw [hint_F] at hdom
  have hpred : Tendsto PNat.natPred atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
      have hle : b + 1 ≤ (n : ℕ) := hn; have hp := PNat.natPred_add_one n; omega⟩
  refine (hdom.comp hpred).congr fun n ↦ ?_
  change expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ)
      (n.natPred + 1) (rad (n.natPred + 1)) =
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) (n : ℕ) (rad (n : ℕ))
  congr 1 <;> simp [PNat.natPred_add_one]

/-- Strict asymptotic suboptimality of `C_δ` (`0 < δ < 1`) relative to `[0, 1]^d` (`δ = 1`): for
every `1 ≤ d`, `0 < δ < 1`, and `0 < γ < 1`, `δ ^ d * (1 - γ ^ ((δ ^ d)⁻¹)) < 1 - γ`. -/
theorem deltaCube_asymptotic_limit_lt_unitCube {d : ℕ} (hd : 1 ≤ d) {δ γ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    δ ^ d * (1 - γ ^ ((δ ^ d)⁻¹)) < 1 - γ := by
  have hx0 : 0 < δ ^ d := pow_pos hδ0 d
  have hp : 1 < (δ ^ d)⁻¹ :=
    (one_lt_inv₀ hx0).mpr (pow_lt_one₀ hδ0.le hδ1 (Nat.one_le_iff_ne_zero.mp hd))
  have hbern := one_add_mul_self_lt_rpow_one_add (s := γ - 1) (by linarith) (by linarith) hp
  rw [add_sub_cancel] at hbern
  have hmul := mul_lt_mul_of_pos_left hbern hx0
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul] at hmul; linarith

private lemma expectedCoverage_deltaCube_eq_one_of_ge (d n : ℕ) [NeZero n] {δ r : ℝ}
    (hδ : 0 < δ) (hrad : (1 + δ) / 2 * √(d : ℝ) ≤ r) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r = 1 := by
  have hr0 : 0 ≤ r := (mul_nonneg (by positivity) (Real.sqrt_nonneg _)).trans hrad
  rw [expectedCoverage_deltaCube_eq d hδ n r]
  have hae0 : ∀ᵐ u ∂(EuclideanSpace.unitCubeMeasure d), (1 - ballCubeProb d δ u r) ^ n = 0 := by
    filter_upwards [EuclideanSpace.ae_mem_unitCube d] with u hu
    have hsub : deltaCube d δ ⊆ closedBall u r := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0, norm_sub_sq_eq_sum]
      calc
        ∑ i : Fin d, (x i - u i) ^ 2 ≤ ∑ _i : Fin d, ((1 + δ) / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hui := EuclideanSpace.mem_unitCube_iff.mp hu i
            have hxi := mem_deltaCube.mp hx i
            rw [sq_le_sq, abs_of_pos (by positivity : 0 < (1 + δ) / 2)]
            exact abs_le.mpr ⟨by linarith [hxi.1, hui.2], by linarith [hxi.2, hui.1]⟩
        _ = ((1 + δ) / 2 * √(d : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        _ ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hrad 2
    have hp1 : ballCubeProb d δ u r = 1 := by
      rw [ballCubeProb_def, deltaCubeMeasure_def,
        lebesgueUniformOn_real_apply (measurableSet_deltaCube d δ),
        inter_eq_self_of_subset_left hsub,
        div_self (by rw [volumeReal_deltaCube d hδ.le]; exact (pow_pos hδ d).ne')]
    rw [hp1, sub_self, zero_pow (NeZero.ne n)]
  rw [integral_congr_ae hae0, integral_zero, sub_zero]

/-- Non-asymptotic `δ`-effect in intermediate radii: whenever `1 ≤ d` and `√d / 2 < r < √d`, there
exists `δ ∈ (0, 1)` such that `n` samples in `C_δ` achieve exact coverage `1` on `[0, 1]^d` while
`n` uniform samples in `[0, 1]^d` have expected coverage strictly less than `1`. -/
theorem exists_delta_lt_one_expectedCoverage_eq_one_and_unitCube_lt_one {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) [NeZero n] {r : ℝ} (hr_low : √(d : ℝ) / 2 < r) (hr_high : r < √(d : ℝ)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r = 1 ∧
        expectedCoverage (EuclideanSpace.unitCubeMeasure d)
          (EuclideanSpace.unitCubeMeasure d) n r < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let δ : ℝ := min (1 / 2) (2 * (r / √(d : ℝ)) - 1)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by
    have hhalf : 1 / 2 < r / √(d : ℝ) := by rw [lt_div_iff₀ hsqd_pos]; linarith
    linarith)
  refine ⟨δ, ⟨hδ0, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_, ?_⟩
  · refine expectedCoverage_deltaCube_eq_one_of_ge d n hδ0 ?_
    have hle : δ ≤ 2 * (r / √(d : ℝ)) - 1 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 + δ) / 2 ≤ r / √(d : ℝ)) hsqd_pos.le
    rwa [div_mul_cancel₀ _ hsqd_pos.ne'] at hmul
  · let η : ℝ := min (1 / 4) ((1 - r / √(d : ℝ)) / 4)
    have hrat_lt : r / √(d : ℝ) < 1 := (div_lt_one hsqd_pos).mpr hr_high
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_q : η ≤ 1 / 4 := min_le_left _ _
    let A₀ : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, u i ∈ Icc 0 η}
    let A₁ : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (1 - η) 1}
    have hA₀_sub : A₀ ⊆ EuclideanSpace.unitCube d := fun _ hu ↦
      EuclideanSpace.mem_unitCube_iff.mpr fun i ↦ ⟨(hu i).1, (hu i).2.trans (by linarith)⟩
    have hA₁_sub : A₁ ⊆ EuclideanSpace.unitCube d := fun _ hx ↦
      EuclideanSpace.mem_unitCube_iff.mpr fun i ↦ ⟨by linarith [(hx i).1], (hx i).2⟩
    have hA₀_prob : 0 < (EuclideanSpace.unitCubeMeasure d).real A₀ := by
      rw [← lebesgueUniformOn_unitCube,
        lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d) hA₀_sub,
        volumeReal_unitCube, div_one, Measure.real, volume_axisBox]
      simp only [sub_zero, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hη_pos.le,
        ENNReal.toReal_ofReal (pow_nonneg hη_pos.le d)]; exact pow_pos hη_pos d
    have hA₁_prob : 0 < (EuclideanSpace.unitCubeMeasure d).real A₁ := by
      rw [← lebesgueUniformOn_unitCube,
        lebesgueUniformOn_real_of_subset (EuclideanSpace.measurableSet_unitCube d) hA₁_sub,
        volumeReal_unitCube, div_one, Measure.real, volume_axisBox]
      simp only [show (1 : ℝ) - (1 - η) = η by ring, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow hη_pos.le, ENNReal.toReal_ofReal (pow_nonneg hη_pos.le d)]
      exact pow_pos hη_pos d
    have hfar : ∀ u ∈ A₀, ∀ x ∈ A₁, r < dist u x := fun u hu x hx ↦ by
      have hle : η ≤ (1 - r / √(d : ℝ)) / 4 := min_le_right _ _
      have hgap : r < (1 - 2 * η) * √(d : ℝ) := (div_lt_iff₀ hsqd_pos).mp (by linarith)
      have h12η : 0 < 1 - 2 * η := by linarith
      rw [dist_eq_norm]; refine lt_of_lt_of_le hgap ?_
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_pos h12η hsqd_pos).le]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_sub_sq_eq_sum, mul_pow, Real.sq_sqrt hd_pos.le]
      calc
        (1 - 2 * η) ^ 2 * (d : ℝ) = ∑ _i : Fin d, (1 - 2 * η) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin d, (u i - x i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hui := hu i; have hxi := hx i; nlinarith [hui.2, hxi.1]
    let S : Set (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
      {p | designDist p.1 p.2 ≤ r}
    have hS_meas : MeasurableSet S := by
      simp_rw [S, designDist_def]
      exact (isClosed_le (Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
        continuous_fst.dist ((continuous_apply j).comp continuous_snd))
        continuous_const).measurableSet
    let M := A₀ ×ˢ Set.pi univ (fun _ : Fin n ↦ A₁)
    have hM_sub : M ⊆ Sᶜ := fun ⟨u, pts⟩ ⟨hu, hpts⟩ hcov ↦ by
      obtain ⟨j, hj⟩ := designDist_le_iff.mp hcov
      exact (hfar u hu (pts j) (hpts j (mem_univ j))).not_ge hj
    let μ := (EuclideanSpace.unitCubeMeasure d).prod
      (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure d)
    have hpi_prob : (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure d).real
        (Set.pi univ fun _ : Fin n ↦ A₁) = ((EuclideanSpace.unitCubeMeasure d).real A₁) ^ n := by
      rw [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow,
        ← Measure.real]
    have hM_pos : 0 < μ.real M := by
      rw [measureReal_prod_prod, hpi_prob]; exact mul_pos hA₀_prob (pow_pos hA₁_prob n)
    have hSc_pos : 0 < μ.real Sᶜ := hM_pos.trans_le (measureReal_mono hM_sub (measure_ne_top _ _))
    rw [expectedCoverage_def, show {p | designDist p.1 p.2 ≤ r} = S from rfl]
    linarith [probReal_compl_eq_one_sub (μ := μ) hS_meas]

/-! ### High-dimensional product-measure Chebyshev concentration -/

/-- Lower bound `P_{U, X}(‖U - X‖ ≤ r) ≤ F_d(r, X_n)` by monotonicity in `n ≥ 1`. -/
theorem joint_dist_prob_le_expectedCoverage {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n] (r : ℝ) :
    (P_target.prod P_sample).real {p | dist p.1 p.2 ≤ r} ≤
      expectedCoverage P_target P_sample n r := by
  rw [joint_dist_prob_eq_integral, expectedCoverage_eq_integral_cond]
  have hm := measurable_closedBall_measureReal P_sample r
  have hint1 : Integrable (fun u ↦ P_sample.real (closedBall u r)) P_target :=
    Integrable.of_mem_Icc 0 1 hm.aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hint2 : Integrable (fun u ↦ 1 - (1 - P_sample.real (closedBall u r)) ^ n) P_target :=
    Integrable.of_mem_Icc 0 1
      ((measurable_const.sub ((measurable_const.sub hm).pow_const n)).aemeasurable)
      (Eventually.of_forall fun _ ↦
        ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
          (sub_le_self 1 measureReal_nonneg)),
          sub_le_self 1 (pow_nonneg (sub_nonneg.mpr measureReal_le_one) n)⟩)
  refine integral_mono hint1 hint2 fun u ↦ ?_
  have hpow : (1 - P_sample.real (closedBall u r)) ^ n ≤ 1 - P_sample.real (closedBall u r) :=
    pow_le_of_le_one (sub_nonneg.mpr measureReal_le_one)
      (sub_le_self 1 measureReal_nonneg) (NeZero.ne n)
  linarith

private lemma integral_sq_sub_prod_eq_add_variance {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {a b : ℝ}
    (hb₁ : ∀ᵐ u ∂μ₁, u ∈ Icc a b) (hb₂ : ∀ᵐ x ∂μ₂, x ∈ Icc a b)
    (hmean : ∫ u, u ∂μ₁ = ∫ x, x ∂μ₂) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ₁.prod μ₂) = variance id μ₁ + variance id μ₂ := by
  let m := ∫ u, u ∂μ₁
  have hm₁ : MemLp id 2 μ₁ := memLp_of_bounded hb₁ measurable_id.aestronglyMeasurable 2
  have hm₂ : MemLp id 2 μ₂ := memLp_of_bounded hb₂ measurable_id.aestronglyMeasurable 2
  have hint₁ : Integrable (fun u : ℝ ↦ u - m) μ₁ :=
    (hm₁.integrable one_le_two).sub (integrable_const m)
  have hint₂ : Integrable (fun x : ℝ ↦ x - m) μ₂ :=
    (hm₂.integrable one_le_two).sub (integrable_const m)
  have hint_s1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2) (μ₁.prod μ₂) :=
    (hm₁.sub (memLp_const m)).integrable_sq.comp_fst μ₂
  have hint_s2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - m) ^ 2) (μ₁.prod μ₂) :=
    (hm₂.sub (memLp_const m)).integrable_sq.comp_snd μ₁
  have hint_m : Integrable (fun p : ℝ × ℝ ↦ 2 * ((p.1 - m) * (p.2 - m))) (μ₁.prod μ₂) :=
    (hint₁.mul_prod hint₂).const_mul 2
  simp_rw [show ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 =
    ((p.1 - m) ^ 2 + (p.2 - m) ^ 2) - 2 * ((p.1 - m) * (p.2 - m)) from fun _ ↦ by ring]
  rw [integral_sub (hint_s1.fun_add hint_s2) hint_m, integral_add hint_s1 hint_s2,
    integral_const_mul, integral_prod_mul (f := fun u ↦ u - m) (g := fun x ↦ x - m)]
  have hz₁ : ∫ u, (u - m) ∂μ₁ = 0 := by
    rw [integral_sub (f := fun u : ℝ ↦ u) (hm₁.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hv₁ : ∫ p : ℝ × ℝ, (p.1 - m) ^ 2 ∂(μ₁.prod μ₂) = variance id μ₁ := by
    rw [integral_prod _ hint_s1]; simp [variance_eq_integral aemeasurable_id, m]
  have hv₂ : ∫ p : ℝ × ℝ, (p.2 - m) ^ 2 ∂(μ₁.prod μ₂) = variance id μ₂ := by
    rw [integral_prod _ hint_s2]; simp [variance_eq_integral aemeasurable_id, m, hmean]
  rw [hz₁, zero_mul, mul_zero, sub_zero, hv₁, hv₂]

private lemma expectedCoverage_nonneg {d : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) [NeZero n] (r : ℝ) :
    0 ≤ expectedCoverage P₁ P₂ n r := by rw [expectedCoverage_def]; exact measureReal_nonneg

private lemma expectedCoverage_le_one {d : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage P₁ P₂ n r ≤ 1 := by rw [expectedCoverage_def]; exact measureReal_le_one

private lemma joint_dist_prob_eq_pi_sum_sq {d : ℕ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hmp₁ : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) P₁ (Measure.pi fun _ : Fin d ↦ μ₁))
    (hmp₂ : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) P₂ (Measure.pi fun _ : Fin d ↦ μ₂))
    {r : ℝ} (hr : 0 ≤ r) :
    (P₁.prod P₂).real {q | dist q.1 q.2 ≤ r} =
      (Measure.pi fun _ : Fin d ↦ μ₁.prod μ₂).real
        {ω | ∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2 ≤ r ^ 2} := by
  have hm_to := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hm_of := (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hto₁ : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) (Measure.pi fun _ : Fin d ↦ μ₁) P₁ :=
    ⟨hm_to, by rw [← hmp₁.map_eq, Measure.map_map hm_to hm_of]; simp [Function.comp_def]⟩
  have hto₂ : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) (Measure.pi fun _ : Fin d ↦ μ₂) P₂ :=
    ⟨hm_to, by rw [← hmp₂.map_eq, Measure.map_map hm_to hm_of]; simp [Function.comp_def]⟩
  have hΦ := (hto₁.prod hto₂).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ ↦ μ₁) (fun _ ↦ μ₂))
  have hB : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ r} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  rw [Measure.real, ← hΦ.measure_preimage hB.nullMeasurableSet, ← Measure.real]
  congr 1; ext ω; simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_eq_sum]; rfl

private lemma pi_prod_sq_sub_tail_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {a b : ℝ} (hab : a ≤ b)
    (hb₁ : ∀ᵐ u ∂μ₁, u ∈ Icc a b) (hb₂ : ∀ᵐ x ∂μ₂, x ∈ Icc a b)
    (hmean : ∫ u, u ∂μ₁ = ∫ x, x ∂μ₂) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin d ↦ μ₁.prod μ₂).real
      {ω | ε * (d : ℝ) ≤
        |(∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2) -
          (d : ℝ) * (variance id μ₁ + variance id μ₂)|} ≤
      variance (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ₁.prod μ₂) / (ε ^ 2 * (d : ℝ)) := by
  let ν := μ₁.prod μ₂
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
  have hprod_ae :=
    ((measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae hb₁).and
      ((measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae hb₂)
  have hψ_bdd : ∀ᵐ p ∂ν, ψ p ∈ Icc 0 ((b - a) ^ 2) := by
    filter_upwards [hprod_ae] with p ⟨hp₁, hp₂⟩
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_le.mpr ⟨by linarith [hp₁.1, hp₂.2], by linarith [hp₁.2, hp₂.1]⟩
  have hψ_memLp : MemLp ψ 2 ν :=
    memLp_of_bounded hψ_bdd (by fun_prop : Continuous ψ).aestronglyMeasurable 2
  let m := variance id μ₁ + variance id μ₂
  have hm_eq : ∫ p, ψ p ∂ν = m := integral_sq_sub_prod_eq_add_variance hb₁ hb₂ hmean
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let μ_d := Measure.pi fun _ : Fin d ↦ ν
  let S_d : (Fin d → ℝ × ℝ) → ℝ := fun ω ↦ ∑ i : Fin d, ψ (ω i)
  have hS_memLp : MemLp S_d 2 μ_d :=
    memLp_finsetSum Finset.univ fun i _ ↦
      hψ_memLp.comp_measurePreserving (measurePreserving_eval _ i)
  have hS_mean : ∫ ω, S_d ω ∂μ_d = (d : ℝ) * m := by
    dsimp only [S_d]
    rw [integral_finsetSum _ fun i _ ↦ (show Integrable (fun ω : Fin d → ℝ × ℝ ↦ ψ (ω i)) μ_d
      from (hψ_memLp.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two)]
    have hterm (i : Fin d) : ∫ ω, ψ (ω i) ∂μ_d = m := by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ ν) i
      have h := hm_eq
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by fun_prop : Continuous ψ).aestronglyMeasurable] at h
      exact h
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hS_var : variance S_d μ_d = (d : ℝ) * variance ψ ν := by
    rw [show S_d = ∑ i : Fin d, fun ω ↦ ψ (ω i) by ext ω; simp [S_d],
      variance_sum_pi (fun _ ↦ hψ_memLp), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hS_memLp (mul_pos hε hd_pos)
  rw [hS_mean, hS_var, show (d : ℝ) * variance ψ ν / (ε * (d : ℝ)) ^ 2 =
    variance ψ ν / (ε ^ 2 * (d : ℝ)) by field_simp [hd_pos.ne', hε.ne']] at hcheb
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg ψ ν) (by positivity)))

/-- Lower-tail high-dimensional concentration for product probability measures: if one-dimensional
probability measures `μ₁, μ₂` are supported almost everywhere on `[a, b]`, have equal means, and
satisfy `variance id μ₁ + variance id μ₂ < c ^ 2` (`0 ≤ c`), and `WithLp.ofLp` pushes `P₁ d` and
`P₂ d` to `d`-fold product measures of `μ₁` and `μ₂`, then `((P₁ d).prod (P₂ d)).real
{q | dist q.1 q.2 ≤ c * √d}` converges to `1` as `d → ∞`. -/
theorem tendsto_joint_dist_prob_sqrt_one {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    {P₂ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ d, IsProbabilityMeasure (P₁ d)] [∀ d, IsProbabilityMeasure (P₂ d)]
    (hmp₁ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₁ d)
      (Measure.pi fun _ : Fin d ↦ μ₁))
    (hmp₂ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₂ d)
      (Measure.pi fun _ : Fin d ↦ μ₂))
    {a b : ℝ} (hab : a ≤ b) (hb₁ : ∀ᵐ u ∂μ₁, u ∈ Icc a b) (hb₂ : ∀ᵐ x ∂μ₂, x ∈ Icc a b)
    (hmean : ∫ u, u ∂μ₁ = ∫ x, x ∂μ₂) {c : ℝ} (hc0 : 0 ≤ c)
    (hvar_lt : variance id μ₁ + variance id μ₂ < c ^ 2) :
    Tendsto (fun d : ℕ ↦ ((P₁ d).prod (P₂ d)).real {q | dist q.1 q.2 ≤ c * √(d : ℝ)})
      atTop (nhds 1) := by
  set m := variance id μ₁ + variance id μ₂
  set ε := c ^ 2 - m with hε_def
  have hε : 0 < ε := sub_pos.mpr hvar_lt
  let V := variance (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ₁.prod μ₂)
  have herr : Tendsto (fun d : ℕ ↦ (1 : ℝ) - V / (ε ^ 2 * (d : ℝ))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hε)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [joint_dist_prob_eq_pi_sum_sq (hmp₁ d) (hmp₂ d) (mul_nonneg hc0 (Real.sqrt_nonneg _))]
  let A : Set (Fin d → ℝ × ℝ) := {ω | ∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2 ≤ (c * √(d : ℝ)) ^ 2}
  have hA : MeasurableSet A := measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ (((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_snd.comp (measurable_pi_apply i))).pow_const 2)) measurable_const
  have hsub : Aᶜ ⊆ {ω | ε * (d : ℝ) ≤
      |(∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2) - (d : ℝ) * m|} := fun ω hω ↦ by
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hω
    refine le_trans ?_ (le_abs_self _); nlinarith [hε_def]
  have hcompl := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin d ↦ μ₁.prod μ₂) hA
  have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans
    (pi_prod_sq_sub_tail_le hab hb₁ hb₂ hmean hd hε)
  linarith

/-- Upper-tail high-dimensional concentration for product probability measures: when `0 ≤ c` and
`c ^ 2 < variance id μ₁ + variance id μ₂`, `((P₁ d).prod (P₂ d)).real {q | dist q.1 q.2 ≤
c * √d}` converges to `0` as `d → ∞`. -/
theorem tendsto_joint_dist_prob_sqrt_zero {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    {P₂ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    (hmp₁ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₁ d)
      (Measure.pi fun _ : Fin d ↦ μ₁))
    (hmp₂ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₂ d)
      (Measure.pi fun _ : Fin d ↦ μ₂))
    {a b : ℝ} (hab : a ≤ b) (hb₁ : ∀ᵐ u ∂μ₁, u ∈ Icc a b) (hb₂ : ∀ᵐ x ∂μ₂, x ∈ Icc a b)
    (hmean : ∫ u, u ∂μ₁ = ∫ x, x ∂μ₂) {c : ℝ} (hc0 : 0 ≤ c)
    (hvar_gt : c ^ 2 < variance id μ₁ + variance id μ₂) :
    Tendsto (fun d : ℕ ↦ ((P₁ d).prod (P₂ d)).real {q | dist q.1 q.2 ≤ c * √(d : ℝ)})
      atTop (nhds 0) := by
  set m := variance id μ₁ + variance id μ₂
  set ε := m - c ^ 2 with hε_def
  have hε : 0 < ε := sub_pos.mpr hvar_gt
  let V := variance (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ₁.prod μ₂)
  have herr : Tendsto (fun d : ℕ ↦ V / (ε ^ 2 * (d : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [joint_dist_prob_eq_pi_sum_sq (hmp₁ d) (hmp₂ d) (mul_nonneg hc0 (Real.sqrt_nonneg _))]
  have hsub : {ω : Fin d → ℝ × ℝ |
      ∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2 ≤ (c * √(d : ℝ)) ^ 2} ⊆
      {ω | ε * (d : ℝ) ≤
        |(∑ i : Fin d, ((ω i).1 - (ω i).2) ^ 2) - (d : ℝ) * m|} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hω
    refine le_trans ?_ (neg_le_abs _); nlinarith [hε_def]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (pi_prod_sq_sub_tail_le hab hb₁ hb₂ hmean hd hε)

/-- For any fixed sample size `n ≥ 1`, expected coverage under `n` i.i.d. product samples
converges to `0` as `d → ∞` whenever `0 ≤ c` and `c ^ 2 < variance id μ₁ + variance id μ₂`. -/
theorem tendsto_expectedCoverage_product_sqrt_zero {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P₁ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    {P₂ : (d : ℕ) → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ d, IsProbabilityMeasure (P₁ d)] [∀ d, IsProbabilityMeasure (P₂ d)]
    (hmp₁ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₁ d)
      (Measure.pi fun _ : Fin d ↦ μ₁))
    (hmp₂ : ∀ d, MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) (P₂ d)
      (Measure.pi fun _ : Fin d ↦ μ₂))
    {a b : ℝ} (hab : a ≤ b) (hb₁ : ∀ᵐ u ∂μ₁, u ∈ Icc a b) (hb₂ : ∀ᵐ x ∂μ₂, x ∈ Icc a b)
    (hmean : ∫ u, u ∂μ₁ = ∫ x, x ∂μ₂) (n : ℕ) [NeZero n] {c : ℝ} (hc0 : 0 ≤ c)
    (hvar_gt : c ^ 2 < variance id μ₁ + variance id μ₂) :
    Tendsto (fun d : ℕ ↦ expectedCoverage (P₁ d) (P₂ d) n (c * √(d : ℝ))) atTop (nhds 0) := by
  have hp := tendsto_joint_dist_prob_sqrt_zero hmp₁ hmp₂ hab hb₁ hb₂ hmean hc0 hvar_gt
  have hub : Tendsto (fun d : ℕ ↦ 1 -
      (1 - ((P₁ d).prod (P₂ d)).real {q | dist q.1 q.2 ≤ c * √(d : ℝ)}) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).pow n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun d ↦ expectedCoverage_nonneg (P₁ d) (P₂ d) n _)
    (Eventually.of_forall fun d ↦ expectedCoverage_le_average_jensen (P₁ d) (P₂ d) n _)

/-! ### 2. Uniform `δ`-effect in high dimensions and collapse at the asymptotic radius -/

private lemma ae_mem_Icc_coordUniform_common (δ : ℝ) :
    min 0 (1 / 2 - δ / 2) ≤ max 1 (1 / 2 + δ / 2) ∧
      (∀ᵐ u ∂coordUniformMeasure 1,
        u ∈ Icc (min 0 (1 / 2 - δ / 2)) (max 1 (1 / 2 + δ / 2))) ∧
      (∀ᵐ x ∂coordUniformMeasure δ,
        x ∈ Icc (min 0 (1 / 2 - δ / 2)) (max 1 (1 / 2 + δ / 2))) := by
  have hae (η : ℝ) : ∀ᵐ z ∂coordUniformMeasure η, z ∈ Icc (1 / 2 - η / 2) (1 / 2 + η / 2) :=
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 2 - η / 2)
      (b := 1 / 2 + η / 2)).mono fun _ hz ↦ Ioc_subset_Icc_self hz
  refine ⟨(min_le_left _ _).trans ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)), ?_, ?_⟩
  · filter_upwards [hae 1] with u hu
    exact ⟨(min_le_left _ _).trans (by linarith [hu.1]),
      (by linarith [hu.2] : u ≤ 1).trans (le_max_left _ _)⟩
  · filter_upwards [hae δ] with x hx
    exact ⟨(min_le_right _ _).trans hx.1, hx.2.trans (le_max_right _ _)⟩

/-- High-dimensional uniform `δ`-cube concentration: for `0 < δ`, `n ≥ 1`, and
`√((1 + δ ^ 2) / 12) < c`, expected coverage of `[0, 1]^d` under `n` i.i.d. uniform samples in
`C_δ` at radius `c * √d` converges to `1` as `d → ∞`. -/
theorem tendsto_expectedCoverage_deltaCube_sqrt_one {δ : ℝ} (hδ : 0 < δ) (n : ℕ) [NeZero n]
    {c : ℝ} (hc : √((1 + δ ^ 2) / 12) < c) :
    Tendsto (fun d : ℕ ↦
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n (c * √(d : ℝ)))
      atTop (nhds 1) := by
  have : IsProbabilityMeasure (coordUniformMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (coordUniformMeasure δ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have (d : ℕ) : IsProbabilityMeasure (deltaCubeMeasure d δ) :=
    isProbabilityMeasure_deltaCubeMeasure d hδ
  obtain ⟨hab, hb₁, hb₂⟩ := ae_mem_Icc_coordUniform_common δ
  have hc0 : 0 ≤ c := (Real.sqrt_nonneg _).trans hc.le
  have hvar : variance id (coordUniformMeasure 1) + variance id (coordUniformMeasure δ) <
      c ^ 2 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by norm_num),
      TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
    have hsq := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h1 : (1 / 2 + (1 : ℝ) / 2 - (1 / 2 - 1 / 2)) ^ 2 / 12 = 1 / 12 := by norm_num
    have hδ_eq : (1 / 2 + δ / 2 - (1 / 2 - δ / 2)) ^ 2 / 12 = δ ^ 2 / 12 := by ring
    linarith
  have hmp₁ (d : ℕ) : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ))
      (EuclideanSpace.unitCubeMeasure d) (Measure.pi fun _ : Fin d ↦ coordUniformMeasure 1) :=
    deltaCubeMeasure_one d ▸ measurePreserving_ofLp_deltaCubeMeasure d zero_lt_one
  have hp := tendsto_joint_dist_prob_sqrt_one hmp₁
    (fun d ↦ measurePreserving_ofLp_deltaCubeMeasure d hδ) hab hb₁ hb₂
    (by
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
        TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
      ring)
    hc0 hvar
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hp tendsto_const_nhds
    (Eventually.of_forall fun d ↦
      joint_dist_prob_le_expectedCoverage (EuclideanSpace.unitCubeMeasure d)
        (deltaCubeMeasure d δ) n _)
    (Eventually.of_forall fun d ↦
      expectedCoverage_le_one (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n _)

/-- High-dimensional unit-cube concentration failure: for `0 ≤ c < 1 / √6` and `n ≥ 1`, expected
coverage of `[0, 1]^d` under `n` i.i.d. uniform samples on `[0, 1]^d` at radius `c * √d`
converges to `0` as `d → ∞`. -/
theorem tendsto_expectedCoverage_unitCube_sqrt_zero {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / √6)
    (n : ℕ) [NeZero n] :
    Tendsto (fun d : ℕ ↦
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (EuclideanSpace.unitCubeMeasure d) n
        (c * √(d : ℝ)))
      atTop (nhds 0) := by
  have : IsProbabilityMeasure (coordUniformMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  obtain ⟨hab, hb₁, _⟩ := ae_mem_Icc_coordUniform_common 1
  have hvar : c ^ 2 <
      variance id (coordUniformMeasure 1) + variance id (coordUniformMeasure 1) := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
    have hsq := pow_lt_pow_left₀ hc hc0 two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
    have h1 : (1 / 2 + (1 : ℝ) / 2 - (1 / 2 - 1 / 2)) ^ 2 / 12 = 1 / 12 := by norm_num
    linarith
  have hmp₁ (d : ℕ) : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ))
      (EuclideanSpace.unitCubeMeasure d) (Measure.pi fun _ : Fin d ↦ coordUniformMeasure 1) :=
    deltaCubeMeasure_one d ▸ measurePreserving_ofLp_deltaCubeMeasure d zero_lt_one
  exact tendsto_expectedCoverage_product_sqrt_zero hmp₁ hmp₁ hab hb₁ hb₁ rfl n hc0 hvar

/-- High-dimensional `δ`-effect dichotomy: for every `0 < δ < 1` and `n ≥ 1`, the critical
variance threshold `(1 + δ ^ 2) / 12` is strictly below `1 / 6`, and for every scaling constant
`c ∈ (√((1 + δ ^ 2) / 12), 1 / √6)`, expected coverage at radius `c * √d` converges to `1` under
`C_δ` sampling while converging to `0` under uniform sampling on `[0, 1]^d`. -/
theorem delta_effect_high_dim_dichotomy {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) [NeZero n] :
    (1 + δ ^ 2) / 12 < 1 / 6 ∧
      ∀ c ∈ Ioo (√((1 + δ ^ 2) / 12)) (1 / √6),
        Tendsto (fun d : ℕ ↦
          expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n
            (c * √(d : ℝ)))
          atTop (nhds 1) ∧
        Tendsto (fun d : ℕ ↦
          expectedCoverage (EuclideanSpace.unitCubeMeasure d) (EuclideanSpace.unitCubeMeasure d) n
            (c * √(d : ℝ)))
          atTop (nhds 0) :=
  ⟨by nlinarith, fun c hc ↦ ⟨tendsto_expectedCoverage_deltaCube_sqrt_one hδ0 n hc.1,
    tendsto_expectedCoverage_unitCube_sqrt_zero ((Real.sqrt_nonneg _).trans hc.1.le) hc.2 n⟩⟩

private lemma factorial_succ_le_pow_mul_exp (k : ℕ) :
    ((k + 1).factorial : ℝ) ≤ ((k : ℝ) + 1) ^ (k + 2) * Real.exp (-(k : ℝ)) := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj2_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have h1 : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ Real.exp (-1 / ((j : ℝ) + 2)) := by
      have ha := Real.add_one_le_exp (-1 / ((j : ℝ) + 2))
      rwa [show -1 / ((j : ℝ) + 2) + 1 = ((j : ℝ) + 1) / ((j : ℝ) + 2) by field_simp; ring] at ha
    have hstep : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ (j + 2) ≤ Real.exp (-1) :=
      (pow_le_pow_left₀ (by positivity) h1 (j + 2)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp)
    have hpow : ((j : ℝ) + 1) ^ (j + 2) ≤ ((j : ℝ) + 2) ^ (j + 2) * Real.exp (-1) := by
      have hm := mul_le_mul_of_nonneg_left hstep (pow_nonneg hj2_pos.le (j + 2))
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hj2_pos.ne')] at hm; linarith
    have hexp : Real.exp (-1) * Real.exp (-(j : ℝ)) = Real.exp (-((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc
      ((j + 1 + 1).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ ((j : ℝ) + 2) * (((j : ℝ) + 1) ^ (j + 2) * Real.exp (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left ih hj2_pos.le
      _ ≤ ((j : ℝ) + 2) * (((j : ℝ) + 2) ^ (j + 2) * Real.exp (-1) * Real.exp (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) hj2_pos.le
      _ = (((j + 1 : ℕ) : ℝ) + 1) ^ (j + 3) * Real.exp (-((j + 1 : ℕ) : ℝ)) := by
        rw [mul_assoc (((j : ℝ) + 2) ^ (j + 2)), hexp, ← mul_assoc, ← pow_succ']
        congr 2; push_cast; ring

private lemma gamma_half_add_one_le_factorial (d : ℕ) :
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ (((d / 2 + 1).factorial) : ℝ) := by
  have hodd (k : ℕ) : Real.Gamma ((k : ℝ) + 3 / 2) ≤ Real.Gamma ((k : ℝ) + 2) := by
    induction k with
    | zero =>
      push_cast; rw [zero_add, zero_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Nat.factorial_one,
        Nat.cast_one]
      have hsq : √Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      linarith
    | succ m ihm =>
      rw [show ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by push_cast; ring,
        show ((m + 1 : ℕ) : ℝ) + 2 = ((m : ℝ) + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
      exact mul_le_mul (by linarith) ihm (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [Nat.mul_div_right k two_pos, show ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 by
      push_cast; ring, Real.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  · rw [show (2 * k + 1) / 2 = k by omega,
      show ((2 * k + 1 : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 3 / 2 by push_cast; ring]
    exact (hodd k).trans_eq (by
      rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial])

/-- For every fixed positive sample size `n ≥ 1` and confidence level `0 < γ < 1`, the Weibull
asymptotic radius `asymptoticRadius d n γ` eventually lies below `(1 / 4) * √d` as `d → ∞`. -/
theorem eventually_asymptoticRadius_le_quarter_sqrt {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ d : ℕ in atTop, asymptoticRadius d n γ ≤ (1 / 4) * √(d : ℝ) := by
  have hlog_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have htend : Tendsto (fun k : ℕ ↦
      (2 * Real.exp 1) * ((k : ℝ) ^ 2 / (17 / 16 : ℝ) ^ k)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2
      (by norm_num : (1 : ℝ) < 17 / 16)).const_mul (2 * Real.exp 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (inv_pos.mpr hlog_pos)))
  filter_upwards [eventually_ge_atTop (max 12 (2 * K + 2))] with d hd
  have hd12 : 12 ≤ d := (le_max_left _ _).trans hd
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let k := d / 2
  have hk_ge_K : K ≤ k := by have := (le_max_right 12 (2 * K + 2)).trans hd; omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have h2k_le : 2 * (k : ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d 2
  refine le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) ?_
  have hvol_rad : EuclideanSpace.unitBallVolume d * (asymptoticRadius d n γ) ^ d =
      (-Real.log γ) / (n : ℝ) := by
    have hm_pos : (0 : ℝ) < (n : ℝ) * EuclideanSpace.unitBallVolume d :=
      mul_pos (by positivity) (EuclideanSpace.unitBallVolume_pos d)
    rw [asymptoticRadius_eq hd1 n hγ0 hγ1, mul_pow, ← Real.rpow_natCast _ d,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hlog_pos.le,
      div_mul_cancel₀ (-1) hd_pos.ne', div_mul_cancel₀ 1 hd_pos.ne', Real.rpow_neg_one,
      Real.rpow_one]
    field_simp [(EuclideanSpace.unitBallVolume_pos d).ne']
  suffices hgoal : -Real.log γ ≤ EuclideanSpace.unitBallVolume d * ((1 / 4) * √(d : ℝ)) ^ d by
    exact (mul_le_mul_iff_of_pos_left (EuclideanSpace.unitBallVolume_pos d)).mp
      (hvol_rad.trans_le ((div_le_self hlog_pos.le (Nat.one_le_cast.mpr hn)).trans hgoal))
  have hnum_pow : ((Real.pi / 8) * (k : ℝ)) ^ k ≤
      Real.pi ^ ((d : ℝ) / 2) * ((1 / 4) * √(d : ℝ)) ^ d := by
    have hpow_d : ((1 / 4) * √(d : ℝ)) ^ d = ((d : ℝ) / 16) ^ ((d : ℝ) / 2) := by
      calc
        ((1 / 4) * √(d : ℝ)) ^ d = ((1 / 4) * √(d : ℝ)) ^ ((2 : ℕ) * ((d : ℝ) / 2)) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (((1 / 4) * √(d : ℝ)) ^ 2) ^ ((d : ℝ) / 2) := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ = ((d : ℝ) / 16) ^ ((d : ℝ) / 2) := by
          congr 1; rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    rw [hpow_d, ← Real.mul_rpow Real.pi_nonneg (by positivity),
      show Real.pi * ((d : ℝ) / 16) = Real.pi * (d : ℝ) / 16 by ring]
    have hbase1 : 1 ≤ Real.pi * (d : ℝ) / 16 := by
      have hd12' : (12 : ℝ) ≤ d := Nat.cast_le.mpr hd12; nlinarith [Real.pi_gt_three]
    exact (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) k).trans
      ((Real.rpow_natCast _ k).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)))
  have hden : Real.Gamma ((d : ℝ) / 2 + 1) ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 2) * (k : ℝ) ^ k / (Real.exp 1) ^ k := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk1
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
    have hexp_eq : Real.exp (-(j : ℝ)) = Real.exp 1 / (Real.exp 1) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_sub]; congr 1; push_cast; ring
    calc
      Real.Gamma ((d : ℝ) / 2 + 1) ≤ (((k + 1).factorial) : ℝ) := gamma_half_add_one_le_factorial d
      _ = (((j + 1 : ℕ) : ℝ) + 1) * ((j + 1).factorial : ℝ) := by
        rw [hj, Nat.factorial_succ]; push_cast; ring
      _ ≤ (((j + 1 : ℕ) : ℝ) + 1) * (((j : ℝ) + 1) ^ (j + 2) * Real.exp (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left (factorial_succ_le_pow_mul_exp j) (by positivity)
      _ = (((j + 1 : ℕ) : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) * Real.exp 1 *
          ((j + 1 : ℕ) : ℝ) ^ (j + 1) / (Real.exp 1) ^ (j + 1) := by
        rw [hexp_eq, ← hcast, pow_succ']; ring
      _ ≤ (2 * Real.exp 1 * (k : ℝ) ^ 2) * (k : ℝ) ^ k / (Real.exp 1) ^ k := by
        rw [← hj]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        exact (mul_le_mul_of_nonneg_right (by nlinarith : ((k : ℝ) + 1) * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2)
          (Real.exp_nonneg 1)).trans_eq (by ring)
  have h17 : (17 / 16 : ℝ) ≤ Real.pi * Real.exp 1 / 8 := by
    nlinarith [Real.pi_gt_d2, Real.exp_one_gt_d9]
  have hinv : -Real.log γ ≤ (17 / 16 : ℝ) ^ k / (2 * Real.exp 1 * (k : ℝ) ^ 2) := by
    have hsmall : (2 * Real.exp 1 * (k : ℝ) ^ 2) / (17 / 16 : ℝ) ^ k ≤ (-Real.log γ)⁻¹ :=
      ((by ring : (2 * Real.exp 1 * (k : ℝ) ^ 2) / (17 / 16 : ℝ) ^ k =
        (2 * Real.exp 1) * ((k : ℝ) ^ 2 / (17 / 16 : ℝ) ^ k)).trans_le (hK k hk_ge_K).le)
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (17 / 16 : ℝ) ^ k)).mp hsmall
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
    rw [mul_right_comm (-Real.log γ)⁻¹, inv_mul_cancel₀ hlog_pos.ne', one_mul] at h2
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    -Real.log γ ≤ (17 / 16 : ℝ) ^ k / (2 * Real.exp 1 * (k : ℝ) ^ 2) := hinv
    _ ≤ (Real.pi * Real.exp 1 / 8) ^ k / (2 * Real.exp 1 * (k : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h17 k) (by positivity)
    _ = ((Real.pi / 8) * (k : ℝ)) ^ k /
        ((2 * Real.exp 1 * (k : ℝ) ^ 2) * (k : ℝ) ^ k / (Real.exp 1) ^ k) := by
      have hkne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hk_pos.ne'
      have hene : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero k (Real.exp_pos 1).ne'
      rw [div_div_eq_mul_div, mul_pow (Real.pi / 8) (k : ℝ),
        show Real.pi * Real.exp 1 / 8 = (Real.pi / 8) * Real.exp 1 by ring, mul_pow]
      field_simp [hkne, hene]
    _ ≤ (Real.pi ^ ((d : ℝ) / 2) * ((1 / 4) * √(d : ℝ)) ^ d) / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_le_div₀ (by positivity) hnum_pow (Real.Gamma_pos_of_pos (by positivity)) hden
    _ = EuclideanSpace.unitBallVolume d * ((1 / 4) * √(d : ℝ)) ^ d := by
      rw [EuclideanSpace.unitBallVolume_def]; ring

private lemma expectedCoverage_mono_radius {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n]
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    expectedCoverage P_target P_sample n r₁ ≤ expectedCoverage P_target P_sample n r₂ := by
  rw [expectedCoverage_def, expectedCoverage_def]
  exact measureReal_mono (fun _ hp ↦ hp.trans hr) (measure_ne_top _ _)

/-- High-dimensional breakdown of the Weibull asymptotic radius on `[0, 1]^d`: for every fixed
sample size `n ≥ 1` and `0 < γ < 1`, expected coverage of `[0, 1]^d` under `n` uniform random
points at radius `asymptoticRadius d n γ` converges to `0` (rather than `1 - γ`) as `d → ∞`. -/
theorem tendsto_expectedCoverage_unitCube_asymptoticRadius_dim_zero (n : ℕ) [NeZero n]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun d : ℕ ↦
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (EuclideanSpace.unitCubeMeasure d) n
        (asymptoticRadius d n γ))
      atTop (nhds 0) := by
  have h14_lt : (1 / 4 : ℝ) < 1 / √6 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hub := tendsto_expectedCoverage_unitCube_sqrt_zero (by norm_num : (0 : ℝ) ≤ 1 / 4) h14_lt n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun d ↦
      expectedCoverage_nonneg (EuclideanSpace.unitCubeMeasure d)
        (EuclideanSpace.unitCubeMeasure d) n _) ?_
  filter_upwards [eventually_asymptoticRadius_le_quarter_sqrt
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) hγ0 hγ1] with d hd
  exact expectedCoverage_mono_radius _ _ n hd

/-! ### 3. Refined `3 / 4`-Jensen comparison, quantile radii, and sample-size thresholds -/

private lemma memLp_ballSqDist (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (U : EuclideanSpace ℝ (Fin d)) :
    MemLp (ballSqDist U) 2 (deltaCubeMeasure d δ) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  refine memLp_of_bounded (a := 0) (b := ∑ i : Fin d, (|U i - 1 / 2| + δ / 2) ^ 2) ?_
    ((by rw [funext (ballSqDist_def U)]; fun_prop : Continuous (ballSqDist U)).aestronglyMeasurable)
    2
  filter_upwards [ae_mem_deltaCube d δ] with X hX
  refine ⟨ballSqDist_nonneg U X, ?_⟩
  rw [ballSqDist_def, norm_sub_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := mem_deltaCube.mp hX i
  rw [← sq_abs (U i - X i)]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 2
  exact ⟨by linarith [hi.2, le_abs_self (U i - 1 / 2), neg_le_abs (U i - 1 / 2)],
    by linarith [hi.1, le_abs_self (U i - 1 / 2), neg_le_abs (U i - 1 / 2)]⟩

private lemma ballSqDist_chebyshev_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (U : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    (deltaCubeMeasure d δ).real {X | t ≤ |ballSqDist U X - ballSqMean d δ U|} ≤
      ballSqVar d δ U / t ^ 2 := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  have hcheb := meas_ge_le_variance_div_sq (memLp_ballSqDist d hδ U) ht
  rw [← ballSqMean_def, ← ballSqVar_def] at hcheb
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (by rw [ballSqVar_def]; exact variance_nonneg _ _)
      (by positivity)))

private lemma norm_constVec_three_quarters_sub_half_sq (d : ℕ) :
    ‖constVec d (3 / 4) - constVec d (1 / 2)‖ ^ 2 = (d : ℝ) / 16 := by
  rw [norm_sub_constVec_sq]
  simp only [constVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- High-dimensional comparison of the refined `3 / 4`-centered Jensen bound on `C_{1 / 2}` versus
`[0, 1]^d`: for every `c ∈ (1 / √12, √(7 / 48))` and `n ≥ 1`, as `d → ∞`, the `3 / 4`-Jensen
expression converges to `1` at `δ = 1 / 2` while converging to `0` at `δ = 1`. -/
theorem tendsto_refined_jensen_half_vs_one {c : ℝ} (hc : c ∈ Ioo (1 / √12) (√(7 / 48)))
    (n : ℕ) [NeZero n] :
    Tendsto (fun d : ℕ ↦
      1 - (1 - ballCubeProb d (1 / 2) (constVec d (3 / 4)) (c * √(d : ℝ))) ^ n)
      atTop (nhds 1) ∧
    Tendsto (fun d : ℕ ↦
      1 - (1 - ballCubeProb d 1 (constVec d (3 / 4)) (c * √(d : ℝ))) ^ n)
      atTop (nhds 0) := by
  have hc0 : 0 < c := (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))).trans hc.1
  have hc_low : 1 / 12 < c ^ 2 := by
    have h := pow_lt_pow_left₀ hc.1 (by positivity) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)] at h
  have hc_high : c ^ 2 < 7 / 48 := by
    have h := pow_lt_pow_left₀ hc.2 hc0.le two_ne_zero
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 48)] at h
  constructor
  · set ε₁ := c ^ 2 - 1 / 12 with hε₁_def
    have hε₁ : 0 < ε₁ := sub_pos.mpr hc_low
    have hp1 : Tendsto (fun d : ℕ ↦
        ballCubeProb d (1 / 2) (constVec d (3 / 4)) (c * √(d : ℝ))) atTop (nhds 1) := by
      have herr : Tendsto (fun d : ℕ ↦
          (1 : ℝ) - ((1 / 180 : ℝ) / ε₁ ^ 2) / (d : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr tendsto_const_nhds ?_
        (Eventually.of_forall fun d ↦ ballCubeProb_le_one d (1 / 2) _ _)
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have := isProbabilityMeasure_deltaCubeMeasure d (by norm_num : (0 : ℝ) < 1 / 2)
      let U := constVec d (3 / 4)
      rw [ballCubeProb_eq_sq_prob d (1 / 2) U (by positivity)]
      let A : Set (EuclideanSpace ℝ (Fin d)) := {X | ballSqDist U X ≤ (c * √(d : ℝ)) ^ 2}
      have hA : MeasurableSet A :=
        (isClosed_le (by rw [funext (ballSqDist_def U)]; fun_prop) continuous_const).measurableSet
      have hm_eq : ballSqMean d (1 / 2) U = (d : ℝ) / 12 := by
        rw [ballSqMean_eq d (by norm_num) U, norm_constVec_three_quarters_sub_half_sq]; ring
      have hv_eq : ballSqVar d (1 / 2) U = (1 / 180) * (d : ℝ) := by
        rw [ballSqVar_eq d (by norm_num) U, norm_constVec_three_quarters_sub_half_sq]; ring
      have hsub : Aᶜ ⊆ {X | ε₁ * (d : ℝ) ≤ |ballSqDist U X - ballSqMean d (1 / 2) U|} :=
        fun X hX ↦ by
          simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hX ⊢
          rw [mul_pow, Real.sq_sqrt hd_pos.le] at hX
          rw [hm_eq]; refine le_trans ?_ (le_abs_self _); nlinarith [hε₁_def]
      have hcompl := probReal_compl_eq_one_sub (μ := deltaCubeMeasure d (1 / 2)) hA
      have hcheb := (measureReal_mono hsub (measure_ne_top _ _)).trans
        (ballSqDist_chebyshev_le (by norm_num) U (mul_pos hε₁ hd_pos))
      rw [hv_eq, show (1 / 180) * (d : ℝ) / (ε₁ * (d : ℝ)) ^ 2 =
        ((1 / 180 : ℝ) / ε₁ ^ 2) / (d : ℝ) by field_simp [hd_pos.ne', hε₁.ne']] at hcheb
      linarith
    simpa [zero_pow (NeZero.ne n)] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hp1).pow n)
  · set ε₂ := 7 / 48 - c ^ 2 with hε₂_def
    have hε₂ : 0 < ε₂ := sub_pos.mpr hc_high
    have hp0 : Tendsto (fun d : ℕ ↦
        ballCubeProb d 1 (constVec d (3 / 4)) (c * √(d : ℝ))) atTop (nhds 0) := by
      have herr : Tendsto (fun d : ℕ ↦
          ((19 / 720 : ℝ) / ε₂ ^ 2) / (d : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
        (Eventually.of_forall fun d ↦ ballCubeProb_nonneg d 1 _ _) ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      let U := constVec d (3 / 4)
      rw [ballCubeProb_eq_sq_prob d 1 U (by positivity)]
      have hm_eq : ballSqMean d 1 U = (7 / 48) * (d : ℝ) := by
        rw [ballSqMean_eq d zero_lt_one U, norm_constVec_three_quarters_sub_half_sq]; ring
      have hv_eq : ballSqVar d 1 U = (19 / 720) * (d : ℝ) := by
        rw [ballSqVar_eq d zero_lt_one U, norm_constVec_three_quarters_sub_half_sq]; ring
      have hsub : {X | ballSqDist U X ≤ (c * √(d : ℝ)) ^ 2} ⊆
          {X | ε₂ * (d : ℝ) ≤ |ballSqDist U X - ballSqMean d 1 U|} := fun X hX ↦ by
        simp only [mem_ofPred_eq] at hX ⊢
        rw [mul_pow, Real.sq_sqrt hd_pos.le] at hX
        rw [hm_eq]; refine le_trans ?_ (neg_le_abs _); nlinarith [hε₂_def]
      have hcheb := (measureReal_mono hsub (measure_ne_top _ _)).trans
        (ballSqDist_chebyshev_le zero_lt_one U (mul_pos hε₂ hd_pos))
      rwa [hv_eq, show (19 / 720) * (d : ℝ) / (ε₂ * (d : ℝ)) ^ 2 =
        ((19 / 720 : ℝ) / ε₂ ^ 2) / (d : ℝ) by field_simp [hd_pos.ne', hε₂.ne']] at hcheb
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).pow n)

/-- Minimum nonnegative radius `r_{n, 1 - γ}` at which `n` independent uniform samples in `C_δ`
achieve expected coverage at least `1 - γ` on `[0, 1]^d`. -/
noncomputable def weakCoveringRadius (d : ℕ) (δ : ℝ) (n : ℕ) [NeZero n] (γ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    1 - γ ≤ expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r}

theorem weakCoveringRadius_def (d : ℕ) (δ : ℝ) (n : ℕ) [NeZero n] (γ : ℝ) :
    weakCoveringRadius d δ n γ =
      sInf {r : ℝ | 0 ≤ r ∧
        1 - γ ≤
          expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r} := by
  rfl

/-- Minimum positive sample size `n_γ` required for independent uniform samples in `C_δ` to
achieve expected coverage at least `1 - γ` on `[0, 1]^d` at radius `r`. -/
noncomputable def weakCoveringSampleThreshold (d : ℕ) (δ r γ : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ h : NeZero n,
    1 - γ ≤
      @expectedCoverage d (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n h r}

theorem weakCoveringSampleThreshold_def (d : ℕ) (δ r γ : ℝ) :
    weakCoveringSampleThreshold d δ r γ =
      sInf {n : ℕ | ∃ h : NeZero n,
        1 - γ ≤
          @expectedCoverage d (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n h r} := by
  rfl

/-- High-dimensional strict quantile-radius improvement: for every `0 < δ < 1`, `0 < γ < 1`, and
`n ≥ 1`, eventually `weakCoveringRadius d δ n γ < weakCoveringRadius d 1 n γ` as `d → ∞`. -/
theorem eventually_weakCoveringRadius_deltaCube_lt_unitCube {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) [NeZero n] :
    ∀ᶠ d : ℕ in atTop, weakCoveringRadius d δ n γ < weakCoveringRadius d 1 n γ := by
  let a := √((1 + δ ^ 2) / 12)
  let b := 1 / √6
  have hab : a < b := by
    rw [show b = √(1 / 6 : ℝ) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  let c₁ := (2 * a + b) / 3
  let c₂ := (a + 2 * b) / 3
  have hc₁_gt : a < c₁ := by dsimp [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂_lt : c₂ < b := by dsimp [c₂]; linarith
  have hc₂_nn : 0 ≤ c₂ := le_trans (Real.sqrt_nonneg _) (hc₁_gt.trans hc₁₂).le
  have ht₁ := (tendsto_expectedCoverage_deltaCube_sqrt_one hδ0 n hc₁_gt).eventually
    (le_mem_nhds (by linarith : 1 - γ < 1))
  have ht₂ := (tendsto_expectedCoverage_unitCube_sqrt_zero hc₂_nn hc₂_lt n).eventually
    (gt_mem_nhds (by linarith : 0 < 1 - γ))
  filter_upwards [eventually_ge_atTop 1, ht₁, ht₂] with d hd hcov₁ hcov₂
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hle₁ : weakCoveringRadius d δ n γ ≤ c₁ * √(d : ℝ) := by
    rw [weakCoveringRadius_def]
    exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩
      ⟨mul_nonneg ((Real.sqrt_nonneg _).trans hc₁_gt.le) hsqd_pos.le, hcov₁⟩
  have hge₂ : c₂ * √(d : ℝ) ≤ weakCoveringRadius d 1 n γ := by
    rw [weakCoveringRadius_def]
    refine le_csInf ⟨√(d : ℝ), Real.sqrt_nonneg _, ?_⟩ fun r hr ↦ ?_
    · rw [expectedCoverage_deltaCube_eq_one_of_ge d n zero_lt_one (by linarith)]; linarith
    · by_contra! hlt
      have := isProbabilityMeasure_deltaCubeMeasure d zero_lt_one
      have hmono := expectedCoverage_mono_radius (EuclideanSpace.unitCubeMeasure d)
        (deltaCubeMeasure d 1) n hlt.le
      rw [deltaCubeMeasure_one] at hmono hr; linarith [hr.2]
  exact hle₁.trans_lt ((mul_lt_mul_of_pos_right hc₁₂ hsqd_pos).trans_le hge₂)

private lemma expectedCoverage_mono_sample {d : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {m N : ℕ} [NeZero m] [NeZero N] (hle : m ≤ N) (r : ℝ) :
    expectedCoverage P₁ P₂ m r ≤ expectedCoverage P₁ P₂ N r := by
  rw [expectedCoverage_eq_one_sub_integral, expectedCoverage_eq_one_sub_integral]
  refine sub_le_sub_left ?_ 1
  have hm := measurable_closedBall_measureReal P₂ r
  have hint (k : ℕ) : Integrable (fun u ↦ (1 - P₂.real (closedBall u r)) ^ k) P₁ :=
    Integrable.of_mem_Icc 0 1 ((measurable_const.sub hm).pow_const k).aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨pow_nonneg (sub_nonneg.mpr measureReal_le_one) k,
        pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 measureReal_nonneg)⟩)
  exact integral_mono (hint N) (hint m) fun u ↦
    pow_le_pow_of_le_one (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 measureReal_nonneg) hle

private lemma exists_sample_expectedCoverage_unitCube_ge {d : ℕ} (hd : 1 ≤ d) {r γ : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) :
    ∃ (n : ℕ) (h : NeZero n),
      1 - γ ≤
        @expectedCoverage d (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d 1) n h r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let η := min (1 / 2) (r / √(d : ℝ))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hr hsqd_pos)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_rad : η * √(d : ℝ) ≤ r := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / √(d : ℝ))) hsqd_pos.le
    rwa [div_mul_cancel₀ _ hsqd_pos.ne'] at h
  have hprob_ge (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ EuclideanSpace.unitCube d) :
      η ^ d ≤ ballCubeProb d 1 u r := by
    let a : Fin d → ℝ := fun i ↦ if u i ≤ 1 / 2 then u i else u i - η
    let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (a i) (a i + η)}
    have hB_sub : B ⊆ deltaCube d 1 ∩ closedBall u r := fun x hx ↦ by
      refine ⟨(deltaCube_one d).symm ▸ EuclideanSpace.mem_unitCube_iff.mpr fun i ↦ ?_, ?_⟩
      · have hui := EuclideanSpace.mem_unitCube_iff.mp hu i
        have hxi := hx i; dsimp [a] at hxi
        split_ifs at hxi
        · exact ⟨hui.1.trans hxi.1, hxi.2.trans (by linarith)⟩
        · exact ⟨(by linarith : 0 ≤ u i - η).trans hxi.1, hxi.2.trans (by linarith [hui.2])⟩
      · rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le, norm_sub_sq_eq_sum]
        calc
          ∑ i : Fin d, (x i - u i) ^ 2 ≤ ∑ _i : Fin d, η ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hxi := hx i; dsimp [a] at hxi; rw [sq_le_sq, abs_of_pos hη_pos]
              split_ifs at hxi <;> exact abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
          _ = (η * √(d : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt hd_pos.le]
            ring
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hη_rad 2
    rw [ballCubeProb_def, deltaCubeMeasure_def,
      lebesgueUniformOn_real_apply (measurableSet_deltaCube d 1),
      volumeReal_deltaCube d zero_le_one, one_pow, div_one]
    have hvolB : volume.real B = η ^ d := by
      rw [Measure.real, volume_axisBox]
      simp_rw [add_sub_cancel_left, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow hη_pos.le, ENNReal.toReal_ofReal (pow_nonneg hη_pos.le d)]
    exact hvolB ▸ measureReal_mono hB_sub (ne_top_of_le_ne_top
      (isCompact_deltaCube d 1).measure_lt_top.ne (measure_mono inter_subset_left))
  have h1_lt : 1 - η ^ d < 1 := sub_lt_self 1 (pow_pos hη_pos d)
  have h1_nn : 0 ≤ 1 - η ^ d := sub_nonneg.mpr ((pow_le_pow_left₀ hη_pos.le hη_half d).trans
    (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h1_nn h1_lt).eventually (gt_mem_nhds hγ))
  refine ⟨k + 1, inferInstance, ?_⟩
  rw [expectedCoverage_deltaCube_eq d zero_lt_one (k + 1) r]
  have hint : Integrable (fun u ↦ (1 - ballCubeProb d 1 u r) ^ (k + 1))
      (EuclideanSpace.unitCubeMeasure d) :=
    Integrable.of_mem_Icc 0 1
      ((measurable_const.sub (measurable_ballCubeProb_point zero_lt_one r)).pow_const
        (k + 1)).aemeasurable
      (Eventually.of_forall fun u ↦ ⟨pow_nonneg (sub_nonneg.mpr (ballCubeProb_le_one d 1 u r)) _,
        pow_le_one₀ (sub_nonneg.mpr (ballCubeProb_le_one d 1 u r))
          (sub_le_self 1 (ballCubeProb_nonneg d 1 u r))⟩)
  have hle_int : ∫ u, (1 - ballCubeProb d 1 u r) ^ (k + 1) ∂(EuclideanSpace.unitCubeMeasure d) ≤
      (1 - η ^ d) ^ (k + 1) := by
    refine (integral_mono_ae hint (integrable_const ((1 - η ^ d) ^ (k + 1))) ?_).trans_eq
      (by simp)
    filter_upwards [EuclideanSpace.ae_mem_unitCube d] with u hu
    exact pow_le_pow_left₀ (sub_nonneg.mpr (ballCubeProb_le_one d 1 u r))
      (sub_le_sub_left (hprob_ge u hu) 1) (k + 1)
  linarith [hk (k + 1) (Nat.le_succ k)]

/-- High-dimensional sample-complexity collapse under `C_δ` versus explosion on `[0, 1]^d`: for
`0 < δ < 1`, `0 < γ < 1`, and any `N ≥ 1`, the critical interval `(√((1 + δ ^ 2) / 12), 1 / √6)`
is nonempty and for every `c` in it, eventually a single `C_δ` sample suffices
(`weakCoveringSampleThreshold = 1`) while `[0, 1]^d` sampling requires strictly more than `N`
points (`N < weakCoveringSampleThreshold`). -/
theorem eventually_weakCoveringSampleThreshold_deltaCube_lt_unitCube {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {N : ℕ} (hN : 1 ≤ N) :
    √((1 + δ ^ 2) / 12) < 1 / √6 ∧
      ∀ c ∈ Ioo (√((1 + δ ^ 2) / 12)) (1 / √6), ∀ᶠ d : ℕ in atTop,
        weakCoveringSampleThreshold d δ (c * √(d : ℝ)) γ = 1 ∧
          N < weakCoveringSampleThreshold d 1 (c * √(d : ℝ)) γ := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [show (1 : ℝ) / √6 = √(1 / 6 : ℝ) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hN_nz : NeZero N := ⟨Nat.one_le_iff_ne_zero.mp hN⟩
  have hc_pos : 0 < c := lt_of_le_of_lt (Real.sqrt_nonneg _) hc.1
  have ht₁ := (tendsto_expectedCoverage_deltaCube_sqrt_one hδ0 1 hc.1).eventually
    (le_mem_nhds (by linarith : 1 - γ < 1))
  have ht₂ := (@tendsto_expectedCoverage_unitCube_sqrt_zero c hc_pos.le hc.2 N hN_nz).eventually
    (gt_mem_nhds (by linarith : 0 < 1 - γ))
  filter_upwards [eventually_ge_atTop 1, ht₁, ht₂] with d hd hcov₁ hcovN
  have hr_pos : 0 < c * √(d : ℝ) := mul_pos hc_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  constructor
  · rw [weakCoveringSampleThreshold_def]
    have hmem1 : 1 ∈ {n : ℕ | ∃ h : NeZero n,
        1 - γ ≤ @expectedCoverage d (EuclideanSpace.unitCubeMeasure d)
          (deltaCubeMeasure d δ) n h (c * √(d : ℝ))} := ⟨inferInstance, hcov₁⟩
    refine le_antisymm (Nat.sInf_le hmem1) ?_
    obtain ⟨h0, _⟩ := Nat.sInf_mem ⟨1, hmem1⟩
    exact Nat.one_le_iff_ne_zero.mpr h0.ne
  · rw [weakCoveringSampleThreshold_def]
    let S := {n : ℕ | ∃ h : NeZero n,
      1 - γ ≤ @expectedCoverage d (EuclideanSpace.unitCubeMeasure d)
        (deltaCubeMeasure d 1) n h (c * √(d : ℝ))}
    obtain ⟨m₀, hm₀_nz, hm₀⟩ := exists_sample_expectedCoverage_unitCube_ge hd hr_pos hγ0
    obtain ⟨hm_nz, hm_cov⟩ := Nat.sInf_mem (s := S) ⟨m₀, hm₀_nz, hm₀⟩
    by_contra! hle
    have := isProbabilityMeasure_deltaCubeMeasure d zero_lt_one
    have hmono := @expectedCoverage_mono_sample d (EuclideanSpace.unitCubeMeasure d)
      (deltaCubeMeasure d 1) _ _ (sInf S) N hm_nz hN_nz hle (c * √(d : ℝ))
    rw [deltaCubeMeasure_one] at hmono hm_cov; linarith

/-! ### 4. Deterministic designs, efficiency ratios, and universal high-dimensional collapse -/

/-- Covered volume proportion `F_d(r, X_n) = vol(B(X_n, r))` of `[0, 1]^d` achieved by a
deterministic `n`-point design `pts`. -/
noncomputable def deterministicCoverage (d : ℕ) {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  volume.real (coveredRegion (EuclideanSpace.unitCube d) pts r)

theorem deterministicCoverage_def (d : ℕ) {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    deterministicCoverage d pts r =
      volume.real (coveredRegion (EuclideanSpace.unitCube d) pts r) := by rfl

/-- Efficiency ratio `F_d(r, X_{n, U}) / F_d(r, X_{n, S})` comparing expected coverage under `n`
i.i.d. uniform points in `C_δ` against deterministic coverage of a fixed `n`-point design `pts`. -/
noncomputable def coverageEfficiencyRatio (d : ℕ) (δ : ℝ) (n : ℕ) [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r /
    deterministicCoverage d pts r

theorem coverageEfficiencyRatio_def (d : ℕ) (δ : ℝ) (n : ℕ) [NeZero n]
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    coverageEfficiencyRatio d δ n pts r =
      expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r /
        deterministicCoverage d pts r := by rfl

/-- Fubini identity expressing expected `C_δ` coverage (`0 < δ`) as the average of
`deterministicCoverage` over `n` independent uniform points in `C_δ`. -/
theorem expectedCoverage_eq_integral_deterministicCoverage (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (r : ℝ) :
    expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r =
      ∫ pts, deterministicCoverage d pts r
        ∂(Measure.pi fun _ : Fin n ↦ deltaCubeMeasure d δ) := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  rw [← lebesgueUniformOn_unitCube,
    expectedCoverage_lebesgueUniformOn_eq_integral_of_volume_one
      (EuclideanSpace.measurableSet_unitCube d) (volumeReal_unitCube d)]
  rfl

/-- Probabilistic existence of a deterministic `n`-point design in `C_δ` (`0 < δ`) whose covered
proportion of `[0, 1]^d` is at least the expected coverage of `n` i.i.d. uniform samples in
`C_δ`. -/
theorem exists_deltaCube_design_deterministicCoverage_ge (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (r : ℝ) :
    ∃ pts : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ j : Fin n, pts j ∈ deltaCube d δ) ∧
        expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
          deterministicCoverage d pts r := by
  have := isProbabilityMeasure_deltaCubeMeasure d hδ
  let ν := Measure.pi fun _ : Fin n ↦ deltaCubeMeasure d δ
  have hpi : ν (Set.pi univ fun _ : Fin n ↦ deltaCube d δ) = 1 := by
    have hpos : 0 < volume.real (deltaCube d δ) := by
      rw [volumeReal_deltaCube d hδ.le]; exact pow_pos hδ d
    have h1 : (deltaCubeMeasure d δ) (deltaCube d δ) = 1 := by
      rw [deltaCubeMeasure_def, lebesgueUniformOn_def,
        ProbabilityTheory.cond_apply (measurableSet_deltaCube d δ) volume, inter_self,
        ENNReal.inv_mul_cancel (by intro h0; simp [Measure.real, h0] at hpos)
          (isCompact_deltaCube d δ).measure_lt_top.ne]
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin, h1, one_pow]
  have hae_mem : ∀ᵐ pts ∂ν, ∀ j : Fin n, pts j ∈ deltaCube d δ := by
    rw [ae_iff, show {pts : Fin n → EuclideanSpace ℝ (Fin d) | ¬ ∀ j : Fin n, pts j ∈ deltaCube d δ}
      = (Set.pi univ fun _ : Fin n ↦ deltaCube d δ)ᶜ by ext; simp]
    exact (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_deltaCube d δ)).mpr
      hpi
  have hint : Integrable (fun pts ↦ deterministicCoverage d pts r) ν := by
    let A : Set (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
      {p | designDist p.1 p.2 ≤ r}
    have hA : MeasurableSet A := by
      simp_rw [A, designDist_def]
      exact (isClosed_le (Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
        continuous_fst.dist ((continuous_apply j).comp continuous_snd))
        continuous_const).measurableSet
    have hf : Integrable (A.indicator
        (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ))
        ((EuclideanSpace.unitCubeMeasure d).prod ν) := (integrable_const (1 : ℝ)).indicator hA
    refine hf.integral_prod_right.congr (Eventually.of_forall fun pts ↦ ?_)
    dsimp only
    have hsec : (fun u ↦ A.indicator
          (1 : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) (u, pts)) =
        (ballUnion pts r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      ext u; by_cases h : designDist u pts ≤ r
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (designDist_le_iff_mem_ballUnion.mp h)]
        rfl
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (mt designDist_le_iff_mem_ballUnion.mpr h)]
    have hbu : MeasurableSet (ballUnion pts r) := by
      rw [ballUnion_def]
      exact (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall).measurableSet
    rw [hsec, integral_indicator_one hbu, ← lebesgueUniformOn_unitCube,
      lebesgueUniformOn_real_apply (EuclideanSpace.measurableSet_unitCube d), volumeReal_unitCube,
      div_one, ← coveredRegion_eq_inter_ballUnion, ← deterministicCoverage_def]
  set M := expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r
  by_contra! hlt
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun pts ↦ M - deterministicCoverage d pts r
  have hg_nn : 0 ≤ᵐ[ν] g := hae_mem.mono fun pts hpts ↦ (sub_pos.mpr (hlt pts hpts)).le
  have hg_supp : 0 < ν (Function.support g) :=
    (zero_lt_one.trans_eq hpi.symm).trans_le (measure_mono fun pts hpts ↦
      (sub_pos.mpr (hlt pts fun j ↦ hpts j (mem_univ j))).ne')
  have hpos_int : 0 < ∫ pts, g pts ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae hg_nn ((integrable_const M).sub hint)).mpr hg_supp
  have hzero_int : ∫ pts, g pts ∂ν = 0 := by
    rw [integral_sub (integrable_const M) hint, integral_const, probReal_univ, one_smul,
      ← expectedCoverage_eq_integral_deterministicCoverage d hδ n r, sub_self]
  linarith

/-- Whenever a deterministic design `pts` achieves positive covered volume at least the expected
coverage under `C_δ` sampling, its random-to-deterministic efficiency ratio is at most `1`. -/
theorem coverageEfficiencyRatio_le_one_of_le {d : ℕ} {δ : ℝ} {n : ℕ} [NeZero n]
    {pts : Fin n → EuclideanSpace ℝ (Fin d)} {r : ℝ} (hpos : 0 < deterministicCoverage d pts r)
    (hle : expectedCoverage (EuclideanSpace.unitCubeMeasure d) (deltaCubeMeasure d δ) n r ≤
      deterministicCoverage d pts r) :
    coverageEfficiencyRatio d δ n pts r ≤ 1 := by
  rw [coverageEfficiencyRatio_def]; exact (div_le_one hpos).mpr hle

/-- Universal Euclidean ball-volume cap on deterministic coverage: for any `n`-point design `pts`
in `ℝ^d` and `0 ≤ r`,
`deterministicCoverage d pts r ≤ n * r ^ d * EuclideanSpace.unitBallVolume d`. -/
theorem deterministicCoverage_unitCube_le_mul_unitBallVolume {d n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    deterministicCoverage d pts r ≤ (n : ℝ) * r ^ d * EuclideanSpace.unitBallVolume d := by
  rw [deterministicCoverage_def, coveredRegion_def]
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun j _ ↦
      volumeReal_restrictedBall_le (EuclideanSpace.unitCube d) (pts j) hr).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))

/-- Universal high-dimensional deterministic coverage bound: for `1 ≤ d`, `r ≤ (1 / 4) * √d`, and
any `n`-point design `pts` in `ℝ^d` (including any low-discrepancy or Sobol point set),
`deterministicCoverage d pts r ≤ 16 * n / d`. -/
theorem deterministicCoverage_le_div_dim_of_le_quarter_sqrt {d n : ℕ} (hd : 1 ≤ d)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ (1 / 4) * √(d : ℝ)) :
    deterministicCoverage d pts r ≤ 16 * (n : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hterm (j : Fin n) : ballCubeProb d 1 (pts j) r ≤ 16 / (d : ℝ) := by
    rcases lt_or_ge r 0 with hr0 | hr0
    · rw [ballCubeProb_of_neg d 1 (pts j) hr0]; positivity
    · have hr_sq : r ^ 2 ≤ (d : ℝ) / 16 :=
        (pow_le_pow_left₀ hr0 hr 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring)
      let U := pts j
      let s := ‖U - constVec d (1 / 2)‖ ^ 2
      have hs : 0 ≤ s := sq_nonneg _
      let t := s + (d : ℝ) / 48
      have ht : 0 < t := by positivity
      have hm_eq : ballSqMean d 1 U = s + (d : ℝ) / 12 := by
        rw [ballSqMean_eq d zero_lt_one U]; ring
      have hv_eq : ballSqVar d 1 U = (1 / 3) * (s + (d : ℝ) / 60) := by
        rw [ballSqVar_eq d zero_lt_one U]; ring
      have hsub : {X | ballSqDist U X ≤ r ^ 2} ⊆
          {X | t ≤ |ballSqDist U X - ballSqMean d 1 U|} := fun X hX ↦ by
        simp only [mem_ofPred_eq] at hX ⊢
        rw [hm_eq]; refine le_trans ?_ (neg_le_abs _); dsimp [t]; linarith [hX]
      rw [ballCubeProb_eq_sq_prob d 1 U hr0]
      refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
        (ballSqDist_chebyshev_le zero_lt_one U ht)).trans ?_
      rw [hv_eq, div_le_div_iff₀ (sq_pos_of_pos ht) hd_pos]; dsimp [t]; nlinarith
  have hvol_eq (j : Fin n) :
      volume.real (restrictedBall (EuclideanSpace.unitCube d) (pts j) r) =
        ballCubeProb d 1 (pts j) r := by
    rw [ballCubeProb_def, deltaCubeMeasure_def, deltaCube_one,
      lebesgueUniformOn_real_apply (EuclideanSpace.measurableSet_unitCube d), volumeReal_unitCube,
      div_one, restrictedBall_def]
  rw [deterministicCoverage_def, coveredRegion_def]
  calc
    volume.real (⋃ j : Fin n, restrictedBall (EuclideanSpace.unitCube d) (pts j) r)
      ≤ ∑ j : Fin n, volume.real (restrictedBall (EuclideanSpace.unitCube d) (pts j) r) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ j : Fin n, ballCubeProb d 1 (pts j) r := Finset.sum_congr rfl fun j _ ↦ hvol_eq j
    _ ≤ ∑ _j : Fin n, 16 / (d : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 16 * (n : ℝ) / (d : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Universal high-dimensional collapse of arbitrary `n`-point deterministic designs at the Weibull
asymptotic radius: for every fixed `n ≥ 1` and `0 < γ < 1`, the supremum of
`deterministicCoverage d pts (asymptoticRadius d n γ)` over all `n`-point designs `pts` in `ℝ^d`
converges to `0` as `d → ∞`. -/
theorem tendsto_sSup_deterministicCoverage_asymptoticRadius_zero {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun d : ℕ ↦
      sSup (Set.range fun pts : Fin n → EuclideanSpace ℝ (Fin d) ↦
        deterministicCoverage d pts (asymptoticRadius d n γ)))
      atTop (nhds 0) := by
  have hub : Tendsto (fun d : ℕ ↦ (16 * (n : ℝ)) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun d ↦ ?_) ?_
  · have hbdd : BddAbove (Set.range fun pts : Fin n → EuclideanSpace ℝ (Fin d) ↦
        deterministicCoverage d pts (asymptoticRadius d n γ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨pts, rfl⟩; dsimp only
      rw [deterministicCoverage_def, ← volumeReal_unitCube d]
      exact measureReal_mono (coveredRegion_subset _ _ _)
        (EuclideanSpace.isCompact_unitCube d).measure_lt_top.ne
    exact le_trans (by dsimp only; rw [deterministicCoverage_def]; exact measureReal_nonneg)
      (le_csSup hbdd ⟨0, rfl⟩)
  · filter_upwards [eventually_ge_atTop 1,
      eventually_asymptoticRadius_le_quarter_sqrt hn hγ0 hγ1] with d hd hrad
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨pts, rfl⟩; exact deterministicCoverage_le_div_dim_of_le_quarter_sqrt hd pts hrad

end Papers.arxiv_2208_11542
