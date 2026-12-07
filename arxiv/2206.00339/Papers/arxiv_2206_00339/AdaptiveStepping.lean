module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v3), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Adaptive Single-Rate and Multirate Time Stepping for Center-Based Models

Formalizes adaptive forward Euler step-size selection, the matrix $\ell_\infty$ logarithmic norm
characterization and nonlinear flow-separation estimate, the global convergence bound for adaptive
explicit one-step schemes, the two-level multirate forward Euler (MRFE) partition and
accuracy/stability analysis, and computational work comparisons (MRFE vs. single-rate, SRBE vs.
SRFE, and deterministic vs. Poisson-exponential proliferation work) for center-based models.

## Main declarations

* Matrix $\ell_\infty$ logarithmic norm and flow separation:
  `lpLogNorm_top_eq_gershgorin_max`, `norm_sub_le_exp_lpLogNorm_top`.
* Global error bounds for adaptive explicit one-step schemes:
  `theorem2_globalError_bound`, `theorem2_globalError_bound_ne_zero`,
  `theorem2_adaptive_globalError`, `theorem2_adaptive_globalError_ne_zero`,
  `theorem2_fineLevel_error`.
* Forward Euler local error, finite-difference Jacobian-force approximation, and single-rate step
  selection:
  `forwardEuler_second_deriv`, `forwardEuler_localError_isLittleO`,
  `jacobianForce_diffQuot_tendsto`, `srfe_step_accuracy`, `srfe_step_scaling`,
  `forwardEuler_diff_meanValue`.
* Multirate time-step selection and partition (MRFE):
  `mrfeChiA0`, `mrfeChiA1`, `mrfeChiS1`, `mrfeChiS0`, `mrfeChi1`, `mrfeChi0`, `mrfeFastSet`,
  `mrfeSlowSet`, `mrfeDt0`, `mrfeDt1`, `mrfeFastSet_disjoint_mrfeSlowSet`,
  `mrfeFastSet_union_mrfeSlowSet`, `mrfeDt1_eq_mul_mrfeDt0`, `mrfeDt1_eq_min_alg3`,
  `mrfeChi1_eq_alg3`, `mrfeDt0_lt_stab`, `mrfeDt1_le_stab`, `mrfe_fast_accuracy`,
  `mrfe_slow_accuracy`, `mrfe_small_accel_degenerate`.
* Computational work estimates:
  `mrfe_work_lt_single_rate`, `mrfe_work_le_single_rate`, `mrfe_work_exp_decay`,
  `mrfe_work_tendsto_one`, `srbe_vs_srfe_work_iff`, `srbe_vs_srfe_work_example`,
  `srbe_vs_srfe_work_of_ratio_lt_one`, `deterministic_total_work`, `stochastic_expected_work`.
* Concrete non-vacuity witnesses:
  `witness_theorem2_pos_L`, `witness_theorem2_neg_L`, `witness_mrfe_table1`.

## Source correspondence

Formalizes results from `arXiv:2206.00339v3` (`main.tex`):
* Section 3.1.1 (`eq:forwardEerr`, `eq:forwardEerrest`, `eq:forwardErelerr`, `eq:forwardEdt`,
  `eq:limdisp`, Algorithm I `alg:SRFE`): `forwardEuler_second_deriv`,
  `forwardEuler_localError_isLittleO`, `jacobianForce_diffQuot_tendsto`,
  `srfe_step_accuracy`, `srfe_step_scaling`.
* Section 3.1.2 (`eq:forwardEdiff`, Algorithm II `alg:SRFES`): `forwardEuler_diff_meanValue`.
* Section 3.2.1 (`eq:taudef`–`eq:tau02def`, Algorithm III `alg:MRFE`): `mrfeChiA0`–`mrfeDt1`,
  `mrfeFastSet_disjoint_mrfeSlowSet`, `mrfeFastSet_union_mrfeSlowSet`, `mrfeDt1_eq_mul_mrfeDt0`,
  `mrfeDt1_eq_min_alg3`, `mrfeChi1_eq_alg3`, `mrfeDt0_lt_stab`, `mrfeDt1_le_stab`,
  `mrfe_fast_accuracy`, `mrfe_slow_accuracy`, `mrfe_small_accel_degenerate`.
* Section 3.2.2 (Theorem 2, `eq:explRK`, `eq:Ldef`, `eq:Ebound`, `eq:localseterr`,
  `eq:localseterr2`): `lpLogNorm_top_eq_gershgorin_max`, `norm_sub_le_exp_lpLogNorm_top`,
  `theorem2_globalError_bound`, `theorem2_globalError_bound_ne_zero`,
  `theorem2_adaptive_globalError`, `theorem2_adaptive_globalError_ne_zero`,
  `theorem2_fineLevel_error`.
* Section 3.2.3 (`eq:workest`, `eq:etaeq`, `eq:k1`, `eq:workest2`): `mrfe_work_lt_single_rate`,
  `mrfe_work_le_single_rate`, `mrfe_work_exp_decay`, `mrfe_work_tendsto_one`.
* Section 3.3 (`eq:workcmp`): `srbe_vs_srfe_work_iff`, `srbe_vs_srfe_work_example`,
  `srbe_vs_srfe_work_of_ratio_lt_one`.
* Section 4.2.3 (`eq:workapp`, `eq:workdet`, `eq:workstoch`): `deterministic_total_work`,
  `stochastic_expected_work`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2206_00339

/-! ### Matrix $\ell_\infty$ logarithmic norm and flow-separation estimate -/

section LInftyLogNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $\ell_\infty$ logarithmic norm `Matrix.lpLogNorm ⊤ A` coincides with the Gershgorin upper
bound $\max_j (\xi_j + \rho_j)$ where $\xi_j = A_{jj}$ and
$\rho_j = \sum_{k \ne j} |A_{jk}|$. -/
theorem lpLogNorm_top_eq_gershgorin_max [Nonempty ι] (A : Matrix ι ι ℝ) :
    Matrix.lpLogNorm ⊤ A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ A j j + ∑ k ∈ Finset.univ.filter (· ≠ j), |A j k|) := by
  rw [Matrix.lpLogNorm_top_eq_sup']
  congr 1; ext j; congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp [Finset.mem_erase, Finset.mem_filter]

/-- Entrywise integral of a continuous matrix family over `[0, 1]` preserves the $\ell_\infty$
logarithmic norm upper bound. -/
private lemma lpLogNorm_top_integral_le [Nonempty ι] {M : ℝ → Matrix ι ι ℝ} {L : ℝ}
    (hM_cont : ContinuousOn M (Icc 0 1))
    (hM_le : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.lpLogNorm ⊤ (M s) ≤ L) :
    Matrix.lpLogNorm ⊤ (Matrix.of fun j k ↦ ∫ s in (0 : ℝ)..1, M s j k) ≤ L := by
  rw [Matrix.lpLogNorm_top_eq_sup']
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hint : ∀ k : ι, IntervalIntegrable (fun s ↦ M s j k) volume 0 1 := fun k ↦
    ((continuous_apply_apply j k).comp_continuousOn hM_cont).intervalIntegrable_of_Icc zero_le_one
  have habs_int : ∀ k : ι, IntervalIntegrable (fun s ↦ |M s j k|) volume 0 1 := fun k ↦
    (continuous_abs.comp_continuousOn ((continuous_apply_apply j k).comp_continuousOn
      hM_cont)).intervalIntegrable_of_Icc zero_le_one
  have hsum_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.univ.erase j, |M s j k|) volume 0 1 := by
    have h0 := IntervalIntegrable.sum (Finset.univ.erase j) (f := fun k s ↦ |M s j k|)
      fun k _ ↦ habs_int k
    rwa [Finset.sum_fn] at h0
  have hrow_int : IntervalIntegrable
      (fun s ↦ M s j j + ∑ k ∈ Finset.univ.erase j, |M s j k|) volume 0 1 :=
    (hint j).add hsum_int
  calc
    (∫ s in (0 : ℝ)..1, M s j j) + ∑ k ∈ Finset.univ.erase j, |∫ s in (0 : ℝ)..1, M s j k|
        ≤ (∫ s in (0 : ℝ)..1, M s j j) +
            ∑ k ∈ Finset.univ.erase j, ∫ s in (0 : ℝ)..1, |M s j k| :=
          add_le_add_right (Finset.sum_le_sum fun k _ ↦
            intervalIntegral.abs_integral_le_integral_abs zero_le_one) _
    _ = (∫ s in (0 : ℝ)..1, M s j j) +
            ∫ s in (0 : ℝ)..1, ∑ k ∈ Finset.univ.erase j, |M s j k| := by
          rw [intervalIntegral.integral_finsetSum fun k _ ↦ habs_int k]
    _ = ∫ s in (0 : ℝ)..1, (M s j j + ∑ k ∈ Finset.univ.erase j, |M s j k|) :=
          (intervalIntegral.integral_add (hint j) hsum_int).symm
    _ ≤ ∫ _ in (0 : ℝ)..1, L :=
          intervalIntegral.integral_mono_on zero_le_one hrow_int intervalIntegrable_const
            fun s hs ↦ by
              have hMs := hM_le s hs
              rw [Matrix.lpLogNorm_top_eq_sup'] at hMs
              exact (Finset.le_sup' (fun i ↦ M s i i + ∑ k ∈ Finset.univ.erase i, |M s i k|)
                (Finset.mem_univ j)).trans hMs
    _ = L := by simp

omit [DecidableEq ι] in
/-- Mean-value integral representation for `F v - F u` along a convex set `U` when `F` has
continuous Jacobian matrix `A` on `U`. -/
private lemma sub_eq_integral_mulVec {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ}
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U) {u v : ι → ℝ} (hu : u ∈ U) (hv : v ∈ U) :
    F v - F u =
      (Matrix.of fun j k ↦ ∫ s in (0 : ℝ)..1, A (u + s • (v - u)) j k) *ᵥ (v - u) := by
  let γ : ℝ → ι → ℝ := fun s ↦ u + s • (v - u)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs ↦ by
    have hconv : (1 - s) • u + s • v ∈ U := hU hu hv (by linarith [hs.2]) hs.1 (by ring)
    have heq : γ s = (1 - s) • u + s • v := by
      ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rwa [heq]
  have hγ_cont : Continuous γ := by fun_prop
  have hAγ_cont : ContinuousOn (fun s ↦ A (γ s)) (Icc 0 1) :=
    hA_cont.comp hγ_cont.continuousOn fun s hs ↦ hγ_mem s hs
  ext j
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ F (γ r) j) (∑ k : ι, A (γ s) j k * (v k - u k)) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hγ_d : HasDerivAt γ (v - u) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ u + r • (v - u)) (0 + (1 : ℝ) • (v - u)) s :=
        (hasDerivAt_const s u).add ((hasDerivAt_id s).smul_const (v - u))
      simpa [γ] using h1
    have hcomp : HasDerivAt (fun r ↦ F (γ r)) ((A (γ s)).mulVecLin (v - u)) s :=
      (hF (γ s) (hγ_mem s hs)).comp_hasDerivAt s hγ_d
    have hproj : HasDerivAt (fun r ↦ F (γ r) j) (((A (γ s)).mulVecLin (v - u)) j) s :=
      (hasDerivAt_pi.mp hcomp) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hproj
  have hint_k : ∀ k : ι, IntervalIntegrable (fun s ↦ A (γ s) j k * (v k - u k)) volume 0 1 :=
    fun k ↦ (((continuous_apply_apply j k).comp_continuousOn hAγ_cont).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable (fun s ↦ ∑ k : ι, A (γ s) j k * (v k - u k)) volume 0 1 := by
    have h0 := IntervalIntegrable.sum Finset.univ (f := fun k s ↦ A (γ s) j k * (v k - u k))
      fun k _ ↦ hint_k k
    rwa [Finset.sum_fn] at h0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sum
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [Pi.sub_apply, ← hftc, intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]

/-- **Nonlinear $\ell_\infty$ flow-separation estimate**: if `F` has continuous Jacobian `A` on a
convex set `U` with $\ell_\infty$ logarithmic norm bounded by `L`, then any two ODE solutions
`y, z` staying in `U` on `[a, b]` satisfy
`‖z b - y b‖ ≤ ‖z a - y a‖ * Real.exp (L * (b - a))`. -/
theorem norm_sub_le_exp_lpLogNorm_top [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L a b : ℝ}
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    (hab : a ≤ b) {y z : ℝ → ι → ℝ}
    (hy_mem : ∀ t ∈ Icc a b, y t ∈ U) (hz_mem : ∀ t ∈ Icc a b, z t ∈ U)
    (hy_ode : ∀ t ∈ Icc a b, HasDerivAt y (F (y t)) t)
    (hz_ode : ∀ t ∈ Icc a b, HasDerivAt z (F (z t)) t) :
    ‖z b - y b‖ ≤ ‖z a - y a‖ * Real.exp (L * (b - a)) := by
  let M : ℝ → Matrix ι ι ℝ := fun t ↦
    Matrix.of fun j k ↦ ∫ s in (0 : ℝ)..1, A (y t + s • (z t - y t)) j k
  let e : ℝ → WithLp ⊤ (ι → ℝ) := fun t ↦ WithLp.toLp ⊤ (z t - y t)
  have hy_cont : ContinuousOn y (Icc a b) := fun t ht ↦
    (hy_ode t ht).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z (Icc a b) := fun t ht ↦
    (hz_ode t ht).continuousAt.continuousWithinAt
  have hseg_mem : ∀ p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, y p.1 + p.2 • (z p.1 - y p.1) ∈ U :=
    fun p hp ↦ by
      have hconv : (1 - p.2) • y p.1 + p.2 • z p.1 ∈ U :=
        hU (hy_mem p.1 hp.1) (hz_mem p.1 hp.1) (by linarith [hp.2.2]) hp.2.1 (by ring)
      have heq : y p.1 + p.2 • (z p.1 - y p.1) = (1 - p.2) • y p.1 + p.2 • z p.1 := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rwa [heq]
  have hfst : Set.MapsTo Prod.fst (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b) := fun _ hp ↦ hp.1
  have hseg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 + p.2 • (z p.1 - y p.1))
      (Icc a b ×ˢ Icc 0 1) :=
    (hy_cont.comp continuousOn_fst hfst).add
      (continuousOn_snd.smul ((hz_cont.comp continuousOn_fst hfst).sub
        (hy_cont.comp continuousOn_fst hfst)))
  have hA_prod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ A (y p.1 + p.2 • (z p.1 - y p.1)))
      (Icc a b ×ˢ Icc 0 1) := hA_cont.comp hseg_cont hseg_mem
  have hM_cont : ContinuousOn M (Icc a b) := by
    change ContinuousOn (fun t ↦ (fun j k ↦ ∫ s in (0 : ℝ)..1,
      A (y t + s • (z t - y t)) j k : ι → ι → ℝ)) (Icc a b)
    rw [continuousOn_pi]; intro j; rw [continuousOn_pi]; intro k
    have hcont_jk : ContinuousOn (fun p : ℝ × ℝ ↦ A (y p.1 + p.2 • (z p.1 - y p.1)) j k)
        (Icc a b ×ˢ Icc 0 1) := (continuous_apply_apply j k).comp_continuousOn hA_prod_cont
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_jk
    have h_eq : ∀ t ∈ Icc a b,
        (∫ s in (0 : ℝ)..1, A (y t + s • (z t - y t)) j k) =
          ∫ s in Ioc (0 : ℝ) 1, A (y t + s • (z t - y t)) j k := fun _ _ ↦
      intervalIntegral.integral_of_le zero_le_one
    refine ContinuousOn.congr ?_ h_eq
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ K) ?_ ?_ ?_ ?_
    · intro t ht
      have hct : ContinuousOn (fun s : ℝ ↦ A (y t + s • (z t - y t)) j k) (Icc (0 : ℝ) 1) :=
        hcont_jk.comp ((continuous_const.prodMk continuous_id).continuousOn) fun s hs ↦ ⟨ht, hs⟩
      exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hK (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact fun t ht ↦ (hcont_jk.comp ((continuous_id.prodMk continuous_const).continuousOn)
        fun r hr ↦ ⟨hr, Ioc_subset_Icc_self hs⟩) t ht
  have hCLM_cont : ContinuousOn (fun t ↦ Matrix.toLpCLM ⊤ (M t)) (Icc a b) :=
    (Matrix.continuous_toLpCLM ⊤).comp_continuousOn hM_cont
  have hCLM_meas : AEStronglyMeasurable (fun t ↦ Matrix.toLpCLM ⊤ (M t))
      (volume.restrict (Icc a b)) := hCLM_cont.aestronglyMeasurable measurableSet_Icc
  have hCLM_int : IntegrableOn (fun t ↦ ‖Matrix.toLpCLM ⊤ (M t)‖) (Icc a b) :=
    (continuous_norm.comp_continuousOn hCLM_cont).integrableOn_Icc
  have he_deriv : ∀ t ∈ Icc a b, HasDerivAt e (Matrix.toLpCLM ⊤ (M t) (e t)) t := fun t ht ↦ by
    have hdiff : HasDerivAt (fun r ↦ z r - y r) (F (z t) - F (y t)) t :=
      (hz_ode t ht).sub (hy_ode t ht)
    have hfac : F (z t) - F (y t) = M t *ᵥ (z t - y t) :=
      sub_eq_integral_mulVec hU hF hA_cont (hy_mem t ht) (hz_mem t ht)
    rw [hfac] at hdiff
    have hcomp := (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : ι ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t hdiff
    exact hcomp.congr_deriv (by rw [Matrix.toLpCLM_apply]; rfl)
  have he_ac : AbsolutelyContinuousOnInterval e a b := by
    have hderiv_cont : ContinuousOn (fun t ↦ Matrix.toLpCLM ⊤ (M t) (e t)) (Icc a b) := by
      have he_cont : ContinuousOn e (Icc a b) := fun t ht ↦
        (he_deriv t ht).continuousAt.continuousWithinAt
      exact hCLM_cont.clm_apply he_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
    have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
    have hlip : LipschitzOnWith ⟨C, hC_nn⟩ e (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (he_deriv t ht).hasDerivWithinAt) fun t ht ↦ ?_
      exact_mod_cast hC t ht
    exact hlip.absolutelyContinuousOnInterval
  have hlog_le : ∀ t ∈ Icc a b, (Matrix.toLpCLM ⊤ (M t)).logNorm ≤ L := fun t ht ↦ by
    rw [← Matrix.lpLogNorm_def]
    refine lpLogNorm_top_integral_le ?_ fun s hs ↦ hL _ (hseg_mem (t, s) ⟨ht, hs⟩)
    exact hA_prod_cont.comp ((continuous_const.prodMk continuous_id).continuousOn)
      fun s hs ↦ ⟨ht, hs⟩
  have hgron := ODE.norm_le_mul_exp_integral_logNorm hab hCLM_meas hCLM_int he_ac
    (ae_restrict_of_forall_mem measurableSet_Icc he_deriv) b ⟨hab, le_rfl⟩
  have hint_le : ∫ s in a..b, (Matrix.toLpCLM ⊤ (M s)).logNorm ≤ L * (b - a) := by
    have hint_log : IntervalIntegrable (fun s ↦ (Matrix.toLpCLM ⊤ (M s)).logNorm) volume a b :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (ODE.integrableOn_logNorm hCLM_meas hCLM_int))
    calc
      ∫ s in a..b, (Matrix.toLpCLM ⊤ (M s)).logNorm
          ≤ ∫ _ in a..b, L := intervalIntegral.integral_mono_on hab hint_log
              intervalIntegrable_const hlog_le
      _ = L * (b - a) := by simp [mul_comm]
  calc
    ‖z b - y b‖ = ‖e b‖ := (PiLp.norm_toLp (z b - y b)).symm
    _ ≤ ‖e a‖ * Real.exp (∫ s in a..b, (Matrix.toLpCLM ⊤ (M s)).logNorm) := hgron
    _ ≤ ‖e a‖ * Real.exp (L * (b - a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg _)
    _ = ‖z a - y a‖ * Real.exp (L * (b - a)) := by rw [PiLp.norm_toLp]

end LInftyLogNorm

/-! ### Global error bounds for adaptive explicit one-step schemes -/

section GlobalError

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary bound on a step's exponential amplification factor by the interval integral of
`s ↦ Real.exp (L * (T - s))`. -/
private lemma step_mul_exp_le_integral {L T a b Δt_max : ℝ}
    (hab : a < b) (hstep : b - a ≤ Δt_max) :
    (b - a) * Real.exp (L * (T - b)) ≤
      (if 0 ≤ L then 1 else Real.exp (-L * Δt_max)) *
        ∫ s in a..b, Real.exp (L * (T - s)) := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (L * (T - s))) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  by_cases hL : 0 ≤ L
  · simp only [hL, ↓reduceIte, one_mul]
    calc
      (b - a) * Real.exp (L * (T - b))
          = ∫ _ in a..b, Real.exp (L * (T - b)) := by simp
      _ ≤ ∫ s in a..b, Real.exp (L * (T - s)) :=
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint fun s hs ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL)
  · simp only [hL, ↓reduceIte]
    have hL_neg : L < 0 := not_le.mp hL
    have hconst : Real.exp (-L * Δt_max) * ∫ s in a..b, Real.exp (L * (T - s)) =
        ∫ s in a..b, Real.exp (-L * Δt_max) * Real.exp (L * (T - s)) := by
      rw [intervalIntegral.integral_const_mul]
    rw [hconst]
    calc
      (b - a) * Real.exp (L * (T - b))
          = ∫ _ in a..b, Real.exp (L * (T - b)) := by simp
      _ ≤ ∫ s in a..b, Real.exp (-L * Δt_max) * Real.exp (L * (T - s)) := by
          refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
            (hint.const_mul _) fun s hs ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul : L * Δt_max ≤ L * (b - s) :=
            mul_le_mul_of_nonpos_left (by linarith [hs.1, hstep]) hL_neg.le
          linarith

/-- Explicit evaluation of `∫ s in 0..T, Real.exp (L * (T - s)) = gronwallEnvelope L T`. -/
private lemma integral_exp_sub_eq_gronwallEnvelope (L T : ℝ) :
    ∫ s in (0 : ℝ)..T, Real.exp (L * (T - s)) = gronwallEnvelope L T := by
  by_cases hL : L = 0
  · subst hL; simp [gronwallEnvelope_zero_left]
  · rw [gronwallEnvelope_of_ne_zero hL]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun r ↦ -Real.exp (L * (T - r)) / L) (Real.exp (L * (T - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ L * (T - r)) (-L) s := by
        simpa using ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul L
      have h2 : HasDerivAt (fun r ↦ -Real.exp (L * (T - r)) / L)
          (-((Real.exp (L * (T - s))) * (-L)) / L) s := (h1.exp.neg).div_const L
      exact h2.congr_deriv (by field_simp [hL])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    rw [hftc]; simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]; ring

/-- **Variable-step global error bound** (Hairer–Nørsett–Wanner Theorem II.3.4):
if the right-hand side `F` has continuous Jacobian `A` with $\ell_\infty$ logarithmic norm
bounded by `L` on a convex set `U`, each local trajectory `y i` solves `y' = F(y)` from
`y i (t i) = x_num i` inside `U`, and the one-step local errors satisfy
`‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (Δt i) ^ (p + 1)` with `C i ≤ C_max` and
`0 < Δt i ≤ Δt_max`, then the global error at `t n` satisfies
`‖y 0 (t n) - x_num n‖ ≤ Δt_max ^ p * C_max * C' * gronwallEnvelope L (t n)`. -/
theorem theorem2_globalError_bound [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L : ℝ}
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    {n p : ℕ} {t : ℕ → ℝ} {Δt_max C_max : ℝ} {C : ℕ → ℝ}
    {x_num : ℕ → ι → ℝ} {y : ℕ → ℝ → ι → ℝ}
    (ht0 : t 0 = 0)
    (hdt_pos : ∀ i < n, 0 < t (i + 1) - t i)
    (hdt_le : ∀ i < n, t (i + 1) - t i ≤ Δt_max)
    (hC_le : ∀ i < n, C i ≤ C_max)
    (hC_max_nn : 0 ≤ C_max)
    (hy_init : ∀ i ≤ n, y i (t i) = x_num i)
    (hy_mem : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), y i s ∈ U)
    (hy_ode : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), HasDerivAt (y i) (F (y i s)) s) :
    (∀ i < n, ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (t (i + 1) - t i) ^ (p + 1)) →
    ‖y 0 (t n) - x_num n‖ ≤
      Δt_max ^ p * C_max * (if 0 ≤ L then 1 else Real.exp (-L * Δt_max)) *
        gronwallEnvelope L (t n) := by
  intro hloc
  have ht_mono : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j := by
    intro i j hij hjn
    induction j with
    | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hij
      subst this; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hk_lt : k < n := Nat.lt_of_succ_le hjn
        exact (ih (Nat.lt_succ_iff.mp hlt) hk_lt.le).trans (by linarith [hdt_pos k hk_lt])
  cases n with
  | zero =>
    rw [hy_init 0 le_rfl, sub_self, norm_zero, ht0, gronwallEnvelope_zero_right, mul_zero]
  | succ m =>
    have htele : y 0 (t (m + 1)) - x_num (m + 1) =
        ∑ i ∈ Finset.range (m + 1), (y i (t (m + 1)) - y (i + 1) (t (m + 1))) := by
      have hsum := Finset.sum_range_sub' (fun i ↦ y i (t (m + 1))) (m + 1)
      rw [hy_init (m + 1) le_rfl] at hsum
      exact hsum.symm
    have hΔt_max_pos : 0 < Δt_max :=
      lt_of_lt_of_le (hdt_pos 0 (Nat.zero_lt_succ m)) (hdt_le 0 (Nat.zero_lt_succ m))
    let C' : ℝ := if 0 ≤ L then 1 else Real.exp (-L * Δt_max)
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ‖y i (t (m + 1)) - y (i + 1) (t (m + 1))‖ ≤
          Δt_max ^ p * C_max * C' * ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s)) := by
      intro i hi
      have hi_lt : i < m + 1 := Finset.mem_range.mp hi
      have hti1_le : t (i + 1) ≤ t (m + 1) := ht_mono (i + 1) (m + 1) hi_lt le_rfl
      have hsub_icc : Icc (t (i + 1)) (t (m + 1)) ⊆ Icc (t i) (t (m + 1)) :=
        Icc_subset_Icc_left (ht_mono i (i + 1) (Nat.le_succ i) hi_lt)
      have hsep := norm_sub_le_exp_lpLogNorm_top hU hF hA_cont hL hti1_le
        (fun s hs ↦ hy_mem (i + 1) hi_lt s hs)
        (fun s hs ↦ hy_mem i hi_lt.le s (hsub_icc hs))
        (fun s hs ↦ hy_ode (i + 1) hi_lt s hs)
        (fun s hs ↦ hy_ode i hi_lt.le s (hsub_icc hs))
      rw [hy_init (i + 1) hi_lt] at hsep
      have hdt_i_pos : 0 < t (i + 1) - t i := hdt_pos i hi_lt
      have hdt_i_le : t (i + 1) - t i ≤ Δt_max := hdt_le i hi_lt
      have hpow_le : (t (i + 1) - t i) ^ p ≤ Δt_max ^ p :=
        pow_le_pow_left₀ hdt_i_pos.le hdt_i_le p
      have hloc_bound : ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤
          Δt_max ^ p * C_max * (t (i + 1) - t i) := by
        have h1 : C i * (t (i + 1) - t i) ^ (p + 1) ≤ C_max * (t (i + 1) - t i) ^ (p + 1) :=
          mul_le_mul_of_nonneg_right (hC_le i hi_lt) (pow_nonneg hdt_i_pos.le _)
        have h2 : C_max * (t (i + 1) - t i) ^ (p + 1) =
            (t (i + 1) - t i) ^ p * C_max * (t (i + 1) - t i) := by rw [pow_succ]; ring
        have h3 : (t (i + 1) - t i) ^ p * C_max * (t (i + 1) - t i) ≤
            Δt_max ^ p * C_max * (t (i + 1) - t i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hC_max_nn) hdt_i_pos.le
        exact (hloc i hi_lt).trans (h1.trans (h2.le.trans h3))
      have hint_step := step_mul_exp_le_integral (L := L) (T := t (m + 1))
        (lt_of_sub_pos hdt_i_pos) hdt_i_le
      calc
        ‖y i (t (m + 1)) - y (i + 1) (t (m + 1))‖
            ≤ ‖y i (t (i + 1)) - x_num (i + 1)‖ * Real.exp (L * (t (m + 1) - t (i + 1))) := hsep
        _ ≤ (Δt_max ^ p * C_max * (t (i + 1) - t i)) *
              Real.exp (L * (t (m + 1) - t (i + 1))) :=
            mul_le_mul_of_nonneg_right hloc_bound (Real.exp_nonneg _)
        _ = Δt_max ^ p * C_max *
              ((t (i + 1) - t i) * Real.exp (L * (t (m + 1) - t (i + 1)))) := by ring
        _ ≤ Δt_max ^ p * C_max * (C' * ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s))) :=
            mul_le_mul_of_nonneg_left hint_step (mul_nonneg (pow_nonneg hΔt_max_pos.le p) hC_max_nn)
        _ = Δt_max ^ p * C_max * C' * ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s)) := by
            ring
    have hsum_int : ∑ i ∈ Finset.range (m + 1),
        ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s)) =
        ∫ s in (0 : ℝ)..t (m + 1), Real.exp (L * (t (m + 1) - s)) := by
      rw [← ht0]
      exact intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    calc
      ‖y 0 (t (m + 1)) - x_num (m + 1)‖
          = ‖∑ i ∈ Finset.range (m + 1), (y i (t (m + 1)) - y (i + 1) (t (m + 1)))‖ := by
            rw [htele]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ‖y i (t (m + 1)) - y (i + 1) (t (m + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            Δt_max ^ p * C_max * C' * ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s)) :=
          Finset.sum_le_sum hterm
      _ = Δt_max ^ p * C_max * C' *
            ∑ i ∈ Finset.range (m + 1), ∫ s in t i..t (i + 1), Real.exp (L * (t (m + 1) - s)) :=
          (Finset.mul_sum _ _ _).symm
      _ = Δt_max ^ p * C_max * C' * ∫ s in (0 : ℝ)..t (m + 1), Real.exp (L * (t (m + 1) - s)) := by
          rw [hsum_int]
      _ = Δt_max ^ p * C_max * C' * gronwallEnvelope L (t (m + 1)) := by
          rw [integral_exp_sub_eq_gronwallEnvelope]

/-- Explicit nonzero-`L` form of `theorem2_globalError_bound`, matching
`Δt_max ^ p * C_max * (C' / L) * (Real.exp (L * t n) - 1)`. -/
theorem theorem2_globalError_bound_ne_zero [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L : ℝ} (hL_ne : L ≠ 0)
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    {n p : ℕ} {t : ℕ → ℝ} {Δt_max C_max : ℝ} {C : ℕ → ℝ}
    {x_num : ℕ → ι → ℝ} {y : ℕ → ℝ → ι → ℝ}
    (ht0 : t 0 = 0)
    (hdt_pos : ∀ i < n, 0 < t (i + 1) - t i)
    (hdt_le : ∀ i < n, t (i + 1) - t i ≤ Δt_max)
    (hC_le : ∀ i < n, C i ≤ C_max)
    (hC_max_nn : 0 ≤ C_max)
    (hy_init : ∀ i ≤ n, y i (t i) = x_num i)
    (hy_mem : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), y i s ∈ U)
    (hy_ode : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), HasDerivAt (y i) (F (y i s)) s)
    (hloc : ∀ i < n, ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (t (i + 1) - t i) ^ (p + 1)) :
    ‖y 0 (t n) - x_num n‖ ≤
      Δt_max ^ p * C_max * ((if 0 ≤ L then 1 else Real.exp (-L * Δt_max)) / L) *
        (Real.exp (L * t n) - 1) := by
  have h := theorem2_globalError_bound hU hF hA_cont hL ht0 hdt_pos hdt_le hC_le hC_max_nn
    hy_init hy_mem hy_ode hloc
  rw [gronwallEnvelope_of_ne_zero hL_ne] at h
  linarith [show Δt_max ^ p * C_max * (if 0 ≤ L then 1 else Real.exp (-L * Δt_max)) *
      ((Real.exp (L * t n) - 1) / L) =
      Δt_max ^ p * C_max * ((if 0 ≤ L then 1 else Real.exp (-L * Δt_max)) / L) *
        (Real.exp (L * t n) - 1) by ring]

/-- **Adaptive global error bound**: under the hypotheses of `theorem2_globalError_bound`, when
adaptive step sizes satisfy `C i * (Δt i) ^ (p + 1) = ε` with `0 < ε` and
`0 < C_min ≤ C i ≤ C_max`, every step satisfies `Δt i ≤ (ε / C_min) ^ (1 / (p + 1))` and the
global error satisfies the adaptive `ε ^ (p / (p + 1))` bound. -/
theorem theorem2_adaptive_globalError [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L : ℝ}
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    {n p : ℕ} {t : ℕ → ℝ} {ε C_min C_max : ℝ} {C : ℕ → ℝ}
    {x_num : ℕ → ι → ℝ} {y : ℕ → ℝ → ι → ℝ}
    (hε : 0 < ε) (hC_min_pos : 0 < C_min) (hC_min_le_max : C_min ≤ C_max)
    (ht0 : t 0 = 0)
    (hdt_pos : ∀ i < n, 0 < t (i + 1) - t i)
    (hC_bounds : ∀ i < n, C_min ≤ C i ∧ C i ≤ C_max)
    (hadapt : ∀ i < n, C i * (t (i + 1) - t i) ^ (p + 1) = ε)
    (hy_init : ∀ i ≤ n, y i (t i) = x_num i)
    (hy_mem : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), y i s ∈ U)
    (hy_ode : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), HasDerivAt (y i) (F (y i s)) s)
    (hloc : ∀ i < n, ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (t (i + 1) - t i) ^ (p + 1)) :
    (∀ i < n, t (i + 1) - t i ≤ (ε / C_min) ^ (1 / ((p : ℝ) + 1))) ∧
    ‖y 0 (t n) - x_num n‖ ≤
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) *
        (if 0 ≤ L then 1 else Real.exp (-L * (ε / C_min) ^ (1 / ((p : ℝ) + 1)))) *
        gronwallEnvelope L (t n) := by
  set Δt_max := (ε / C_min) ^ (1 / ((p : ℝ) + 1))
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hdt_le : ∀ i < n, t (i + 1) - t i ≤ Δt_max := fun i hi ↦ by
    have hdt_i := hdt_pos i hi
    have hCi_pos : 0 < C i := hC_min_pos.trans_le (hC_bounds i hi).1
    have hpow_le : (t (i + 1) - t i) ^ (p + 1) ≤ ε / C_min := by
      have heq : (t (i + 1) - t i) ^ (p + 1) = ε / C i := by
        rw [eq_div_iff hCi_pos.ne', mul_comm]; exact hadapt i hi
      rw [heq]
      exact div_le_div_of_nonneg_left hε.le hC_min_pos (hC_bounds i hi).1
    have hrpow : ((t (i + 1) - t i) ^ (p + 1)) ^ (1 / ((p : ℝ) + 1)) ≤ Δt_max :=
      Real.rpow_le_rpow (pow_nonneg hdt_i.le _) hpow_le (by positivity)
    have hsimp : ((t (i + 1) - t i) ^ (p + 1)) ^ (1 / ((p : ℝ) + 1)) = t (i + 1) - t i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdt_i.le]
      push_cast
      rw [mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    rwa [hsimp] at hrpow
  refine ⟨hdt_le, ?_⟩
  have hbound := theorem2_globalError_bound hU hF hA_cont hL ht0 hdt_pos hdt_le
    (fun i hi ↦ (hC_bounds i hi).2) (hC_min_pos.le.trans hC_min_le_max) hy_init hy_mem hy_ode hloc
  have hpow_eq : Δt_max ^ p * C_max =
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) := by
    have h1 : Δt_max ^ p = (ε / C_min) ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
      rw [← Real.rpow_natCast Δt_max p, ← Real.rpow_mul (div_nonneg hε.le hC_min_pos.le)]
      congr 1; ring
    rw [h1, Real.div_rpow hε.le hC_min_pos.le]; ring
  rwa [hpow_eq] at hbound

/-- Explicit nonzero-`L` form of `theorem2_adaptive_globalError`. -/
theorem theorem2_adaptive_globalError_ne_zero [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L : ℝ} (hL_ne : L ≠ 0)
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    {n p : ℕ} {t : ℕ → ℝ} {ε C_min C_max : ℝ} {C : ℕ → ℝ}
    {x_num : ℕ → ι → ℝ} {y : ℕ → ℝ → ι → ℝ}
    (hε : 0 < ε) (hC_min_pos : 0 < C_min) (hC_min_le_max : C_min ≤ C_max)
    (ht0 : t 0 = 0)
    (hdt_pos : ∀ i < n, 0 < t (i + 1) - t i)
    (hC_bounds : ∀ i < n, C_min ≤ C i ∧ C i ≤ C_max)
    (hadapt : ∀ i < n, C i * (t (i + 1) - t i) ^ (p + 1) = ε)
    (hy_init : ∀ i ≤ n, y i (t i) = x_num i)
    (hy_mem : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), y i s ∈ U)
    (hy_ode : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t n), HasDerivAt (y i) (F (y i s)) s)
    (hloc : ∀ i < n, ‖y i (t (i + 1)) - x_num (i + 1)‖ ≤ C i * (t (i + 1) - t i) ^ (p + 1)) :
    ‖y 0 (t n) - x_num n‖ ≤
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) *
        ((if 0 ≤ L then 1 else Real.exp (-L * (ε / C_min) ^ (1 / ((p : ℝ) + 1)))) / L) *
        (Real.exp (L * t n) - 1) := by
  have h := (theorem2_adaptive_globalError hU hF hA_cont hL hε hC_min_pos hC_min_le_max
    ht0 hdt_pos hC_bounds hadapt hy_init hy_mem hy_ode hloc).2
  rw [gronwallEnvelope_of_ne_zero hL_ne] at h
  have hrearr :
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) *
        (if 0 ≤ L then 1 else Real.exp (-L * (ε / C_min) ^ (1 / ((p : ℝ) + 1)))) *
        ((Real.exp (L * t n) - 1) / L) =
      ε ^ ((p : ℝ) / ((p : ℝ) + 1)) * (C_max / C_min ^ ((p : ℝ) / ((p : ℝ) + 1))) *
        ((if 0 ≤ L then 1 else Real.exp (-L * (ε / C_min) ^ (1 / ((p : ℝ) + 1)))) / L) *
        (Real.exp (L * t n) - 1) := by ring
  linarith

/-- Fine-level specialization of the global error bound after `m` uniform steps of size `Δτ₀`
with order `p = 1` and constant `C = (1 / 2) * χ_a0`. -/
theorem theorem2_fineLevel_error [Nonempty ι]
    {U : Set (ι → ℝ)} (hU : Convex ℝ U)
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {L : ℝ}
    (hF : ∀ w ∈ U, HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w)
    (hA_cont : ContinuousOn A U)
    (hL : ∀ w ∈ U, Matrix.lpLogNorm ⊤ (A w) ≤ L)
    {m : ℕ} {Δτ₀ χ_a0 : ℝ}
    (hdt0 : 0 < Δτ₀) (hχnn : 0 ≤ χ_a0)
    {x_num : ℕ → ι → ℝ} {y : ℕ → ℝ → ι → ℝ}
    (hy_init : ∀ i ≤ m, y i (i * Δτ₀) = x_num i)
    (hy_mem : ∀ i ≤ m, ∀ s ∈ Icc ((i : ℝ) * Δτ₀) ((m : ℝ) * Δτ₀), y i s ∈ U)
    (hy_ode : ∀ i ≤ m, ∀ s ∈ Icc ((i : ℝ) * Δτ₀) ((m : ℝ) * Δτ₀), HasDerivAt (y i) (F (y i s)) s)
    (hloc : ∀ i < m, ‖y i (((i + 1 : ℕ) : ℝ) * Δτ₀) - x_num (i + 1)‖ ≤
      ((1 / 2 : ℝ) * χ_a0) * Δτ₀ ^ 2) :
    ‖y 0 ((m : ℝ) * Δτ₀) - x_num m‖ ≤
      (χ_a0 * Δτ₀ / 2) * (if 0 ≤ L then 1 else Real.exp (-L * Δτ₀)) *
        gronwallEnvelope L ((m : ℝ) * Δτ₀) := by
  have h := theorem2_globalError_bound (p := 1) (t := fun i ↦ (i : ℝ) * Δτ₀)
    (Δt_max := Δτ₀) (C_max := (1 / 2 : ℝ) * χ_a0) (C := fun _ ↦ (1 / 2 : ℝ) * χ_a0)
    hU hF hA_cont hL (by simp)
    (fun i _ ↦ by push_cast; linarith)
    (fun i _ ↦ by push_cast; linarith)
    (fun _ _ ↦ le_rfl) (mul_nonneg (by norm_num) hχnn)
    hy_init hy_mem hy_ode
    (fun i hi ↦ by
      have hdiff : ((i + 1 : ℕ) : ℝ) * Δτ₀ - (i : ℝ) * Δτ₀ = Δτ₀ := by push_cast; ring
      rw [hdiff]; exact hloc i hi)
  have hrearr :
      Δτ₀ ^ 1 * (1 / 2 * χ_a0) * (if 0 ≤ L then 1 else Real.exp (-L * Δτ₀)) *
        gronwallEnvelope L ((m : ℝ) * Δτ₀) =
      (χ_a0 * Δτ₀ / 2) * (if 0 ≤ L then 1 else Real.exp (-L * Δτ₀)) *
        gronwallEnvelope L ((m : ℝ) * Δτ₀) := by ring
  linarith

end GlobalError

/-! ### Forward Euler local error, finite-difference approximation, and single-rate stepping -/

section ForwardEulerLocal

variable {ι : Type*} [Fintype ι]

/-- Along an ODE solution `x' = F(x)`, the second derivative is `A(x t) *ᵥ F(x t)` whenever `F`
has Jacobian `A(x t)` at `x t`. -/
theorem forwardEuler_second_deriv
    {F : (ι → ℝ) → (ι → ℝ)} {A : (ι → ℝ) → Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (F (x t)) t)
    (hF : HasFDerivAt F (A (x t)).mulVecLin.toContinuousLinearMap (x t)) :
    HasDerivAt (fun s ↦ F (x s)) (A (x t) *ᵥ F (x t)) t :=
  (hF.comp_hasDerivAt t hx).congr_deriv rfl

/-- **Forward Euler local truncation error expansion**: if `x` has first derivative `F (x t)` on a
neighborhood of `t` and second derivative `A *ᵥ F (x t)` at `t`, then
`x (t + h) - (x t + h • F (x t)) - ((1 / 2) * h ^ 2) • (A *ᵥ F (x t)) = o(h ^ 2)` as `h → 0`. -/
theorem forwardEuler_localError_isLittleO
    {F : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx_ev : ∀ᶠ s in 𝓝 t, HasDerivAt x (F (x s)) s)
    (hx2 : HasDerivAt (fun s ↦ F (x s)) (A *ᵥ F (x t)) t) :
    (fun h : ℝ ↦ x (t + h) - (x t + h • F (x t)) - ((1 / 2 : ℝ) * h ^ 2) • (A *ᵥ F (x t)))
      =o[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  let g : ℝ → ι → ℝ := fun h ↦
    x (t + h) - (x t + h • F (x t)) - ((1 / 2 : ℝ) * h ^ 2) • (A *ᵥ F (x t))
  let g' : ℝ → ι → ℝ := fun h ↦ F (x (t + h)) - F (x t) - h • (A *ᵥ F (x t))
  have hg'_o : g' =o[𝓝 0] (fun h : ℝ ↦ h) := by
    have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp hx2
    simpa [g', sub_sub] using h0
  rw [Asymptotics.isLittleO_iff] at hg'_o ⊢
  intro c hc
  have hshift_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt x (F (x (t + s))) (t + s) := by
    have hcont : Continuous (fun s : ℝ ↦ t + s) := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ t + s) (𝓝 0) (𝓝 t) := by
      simpa using hcont.tendsto 0
    exact htend.eventually hx_ev
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := Metric.eventually_nhds_iff.mp ((hg'_o (half_pos hc)).and hshift_ev)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have hball_sub : ∀ s ∈ uIcc (0 : ℝ) h, dist s 0 < δ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero] at hh ⊢
    rcases le_total 0 h with h0h | hh0
    · rw [uIcc_of_le h0h] at hs
      rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 (by rwa [abs_of_nonneg h0h] at hh)
    · rw [uIcc_of_ge hh0] at hs
      rw [abs_of_nonpos hs.2]
      have habs : -h < δ := by rwa [abs_of_nonpos hh0] at hh
      linarith [hs.1]
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) h, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hxs : HasDerivAt x (F (x (t + s))) (t + s) := (hδ_ev (hball_sub s hs)).2
    have hshift : HasDerivAt (fun r : ℝ ↦ t + r) 1 s :=
      ((hasDerivAt_const s t).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
    have h1 : HasDerivAt (fun r : ℝ ↦ x (t + r)) (F (x (t + s))) s :=
      (hxs.scomp s hshift).congr_deriv (one_smul ℝ _)
    have h2 : HasDerivAt (fun r : ℝ ↦ x t + r • F (x t)) (F (x t)) s := by
      have h2' : HasDerivAt (fun r : ℝ ↦ x t + r • F (x t)) (0 + (1 : ℝ) • F (x t)) s :=
        (hasDerivAt_const s (x t)).add ((hasDerivAt_id s).smul_const (F (x t)))
      simpa using h2'
    have h3 : HasDerivAt (fun r : ℝ ↦ ((1 / 2 : ℝ) * r ^ 2) • (A *ᵥ F (x t)))
        (s • (A *ᵥ F (x t))) s := by
      have hp : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s :=
        ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact hp.smul_const (A *ᵥ F (x t))
    exact (h1.sub h2).sub h3
  have hg_zero : g 0 = 0 := by simp [g]
  have hnorm_g' : ∀ s ∈ uIcc (0 : ℝ) h, ‖g' s‖ ≤ c / 2 * |h| := fun s hs ↦ by
    have hs_b := (hδ_ev (hball_sub s hs)).1
    have hs_le : |s| ≤ |h| := by
      rcases le_total 0 h with h0h | hh0
      · rw [uIcc_of_le h0h] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0h]; exact hs.2
      · rw [uIcc_of_ge hh0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hh0]; linarith [hs.1]
    calc
      ‖g' s‖ ≤ c / 2 * ‖s‖ := hs_b
      _ = c / 2 * |s| := by rw [Real.norm_eq_abs]
      _ ≤ c / 2 * |h| := mul_le_mul_of_nonneg_left hs_le (half_pos hc).le
  have hmv : ‖g h - g 0‖ ≤ (c / 2 * |h|) * ‖h - 0‖ :=
    (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hnorm_g' left_mem_uIcc right_mem_uIcc
  rw [hg_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  have hmv' : ‖g h‖ ≤ c / 2 * h ^ 2 := by
    calc ‖g h‖ ≤ c / 2 * |h| * |h| := hmv
      _ = c / 2 * |h| ^ 2 := by ring
      _ = c / 2 * h ^ 2 := by rw [sq_abs]
  change ‖g h‖ ≤ c * h ^ 2
  nlinarith [sq_nonneg h]

/-- **Finite-difference approximation of the Jacobian-force product**: if `F` has Jacobian `A` at
`x`, then `ε⁻¹ • (F (x + ε • F x) - F x) → A *ᵥ F x` as `ε → 0`, `ε ≠ 0`. -/
theorem jacobianForce_diffQuot_tendsto
    {F : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hF : HasFDerivAt F A.mulVecLin.toContinuousLinearMap x) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • (F (x + ε • F x) - F x)) (𝓝[≠] 0) (𝓝 (A *ᵥ F x)) := by
  have hγ : HasDerivAt (fun ε : ℝ ↦ x + ε • F x) (F x) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ x + ε • F x) (0 + (1 : ℝ) • F x) 0 :=
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (F x))
    simpa using h1
  have hF0 : HasFDerivAt F A.mulVecLin.toContinuousLinearMap (x + (0 : ℝ) • F x) := by
    simpa using hF
  have hcomp : HasDerivAt (fun ε : ℝ ↦ F (x + ε • F x)) (A *ᵥ F x) 0 :=
    (hF0.comp_hasDerivAt 0 hγ).congr_deriv rfl
  simpa [slope_def_field, zero_smul, add_zero] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp

/-- Single-rate forward Euler accuracy bound: if `0 < ε`, `0 < ‖AF‖`, and
`0 ≤ Δt ≤ √(2 * ε / ‖AF‖)`, then `(1 / 2) * Δt ^ 2 * ‖AF‖ ≤ ε`. -/
theorem srfe_step_accuracy {ε Δt : ℝ} {AF : ι → ℝ}
    (hε : 0 < ε) (hAF : 0 < ‖AF‖) (hΔt_nn : 0 ≤ Δt)
    (hΔt_le : Δt ≤ Real.sqrt (2 * ε / ‖AF‖)) :
    (1 / 2 : ℝ) * Δt ^ 2 * ‖AF‖ ≤ ε := by
  have hsq : Δt ^ 2 ≤ 2 * ε / ‖AF‖ := by
    have h := pow_le_pow_left₀ hΔt_nn hΔt_le 2
    rwa [Real.sq_sqrt (div_nonneg (by positivity) hAF.le)] at h
  have hmul := mul_le_mul_of_nonneg_right hsq hAF.le
  rw [div_mul_cancel₀ _ hAF.ne'] at hmul
  linarith

/-- Spring-stiffness scaling of the SRFE step size: scaling both `A` and `F` by `μ > 0` scales
`√(2 * ε / ‖A *ᵥ F‖)` by `μ⁻¹`. -/
theorem srfe_step_scaling {ε μ : ℝ} {A : Matrix ι ι ℝ} {v : ι → ℝ}
    (hμ : 0 < μ) :
    Real.sqrt (2 * ε / ‖(μ • A) *ᵥ (μ • v)‖) = μ⁻¹ * Real.sqrt (2 * ε / ‖A *ᵥ v‖) := by
  have hvec : (μ • A) *ᵥ (μ • v) = (μ ^ 2) • (A *ᵥ v) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hμ)]
  have hdiv : 2 * ε / (μ ^ 2 * ‖A *ᵥ v‖) = (μ⁻¹) ^ 2 * (2 * ε / ‖A *ᵥ v‖) := by
    field_simp [hμ.ne']
  rw [hdiv, Real.sqrt_mul (sq_nonneg μ⁻¹), Real.sqrt_sq (inv_nonneg.mpr hμ.le)]

/-- **Componentwise mean-value representation of `F v - F u`**: if `F` is differentiable on the
segment between `u` and `v`, then there exist `θ : ι → ℝ` with `θ k ∈ [0, 1]` such that
`F v - F u = Ã *ᵥ (v - u)` where row `k` of `Ã` is the gradient of `F_k` at
`θ k • u + (1 - θ k) • v`. -/
theorem forwardEuler_diff_meanValue [DecidableEq ι]
    {F : (ι → ℝ) → (ι → ℝ)} {u v : ι → ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F ((1 - t) • u + t • v)) :
    ∃ θ : ι → ℝ, (∀ k : ι, θ k ∈ Icc (0 : ℝ) 1) ∧
      F v - F u =
        (Matrix.of fun k j ↦
          fderiv ℝ (fun z ↦ F z k) (θ k • u + (1 - θ k) • v) (Pi.single j 1)) *ᵥ (v - u) := by
  have hcomp : ∀ k : ι, ∃ t ∈ Icc (0 : ℝ) 1,
      F v k - F u k =
        ∑ j : ι, fderiv ℝ (fun z ↦ F z k) ((1 - t) • u + t • v) (Pi.single j 1) * (v j - u j) := by
    intro k
    let γ : ℝ → ι → ℝ := fun t ↦ (1 - t) • u + t • v
    let g : ℝ → ℝ := fun t ↦ F (γ t) k
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (fderiv ℝ (fun z ↦ F z k) (γ t) (v - u)) t := fun t ht ↦ by
      have hγ_d : HasDerivAt γ (v - u) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • u) ((0 - 1 : ℝ) • u) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u
        have h2 : HasDerivAt (fun r : ℝ ↦ r • v) ((1 : ℝ) • v) t :=
          (hasDerivAt_id t).smul_const v
        exact (h1.add h2).congr_deriv (by ext i; simp; ring)
      have hFk_diff : DifferentiableAt ℝ (fun z ↦ F z k) (γ t) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).hasFDerivAt.comp (γ t)
          (hF t ht).hasFDerivAt).differentiableAt
      exact hFk_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ fderiv ℝ (fun z ↦ F z k) (γ t) (v - u)) zero_lt_one
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
    refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
    have hg0 : g 0 = F u k := by simp [g, γ]
    have hg1 : g 1 = F v k := by simp [g, γ]
    rw [hg1, hg0, sub_zero, div_one] at hslope
    rw [← hslope]
    have hv_eq : v - u = ∑ j : ι, (v j - u j) • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  choose t ht_mem ht_eq using hcomp
  refine ⟨fun k ↦ 1 - t k, fun k ↦ ⟨by linarith [(ht_mem k).2], by linarith [(ht_mem k).1]⟩, ?_⟩
  ext k
  have h1 : 1 - (1 - t k) = t k := by ring
  simpa [Matrix.mulVec, dotProduct, h1] using ht_eq k

end ForwardEulerLocal

/-! ### Multirate time-step selection and partition (MRFE) -/

section MultirateSelection

variable {ι : Type*} [Fintype ι]

/-- Maximum acceleration magnitude `χ_{a0} = ‖η‖_∞ = max_k |η_k|`. -/
noncomputable def mrfeChiA0 (η : ι → ℝ) : ℝ := ‖η‖

/-- Definitional unfolding of `mrfeChiA0`. -/
lemma mrfeChiA0_def (η : ι → ℝ) : mrfeChiA0 η = ‖η‖ := rfl

/-- Coarse-level accuracy threshold `χ_{a1} = χ_{a0} / m`. -/
noncomputable def mrfeChiA1 (η : ι → ℝ) (m : ℝ) : ℝ := mrfeChiA0 η / m

/-- Definitional unfolding of `mrfeChiA1`. -/
lemma mrfeChiA1_def (η : ι → ℝ) (m : ℝ) : mrfeChiA1 η m = mrfeChiA0 η / m := rfl

/-- Coarse-level stability threshold `χ_{s1} = 2 * ε / Δτ_s ^ 2`. -/
noncomputable def mrfeChiS1 (ε Δτs : ℝ) : ℝ := 2 * ε / Δτs ^ 2

/-- Definitional unfolding of `mrfeChiS1`. -/
lemma mrfeChiS1_def (ε Δτs : ℝ) : mrfeChiS1 ε Δτs = 2 * ε / Δτs ^ 2 := rfl

/-- Fine-level stability threshold `χ_{s0} = m * χ_{s1}`. -/
noncomputable def mrfeChiS0 (ε Δτs m : ℝ) : ℝ := m * mrfeChiS1 ε Δτs

/-- Definitional unfolding of `mrfeChiS0`. -/
lemma mrfeChiS0_def (ε Δτs m : ℝ) : mrfeChiS0 ε Δτs m = m * mrfeChiS1 ε Δτs := rfl

/-- Combined coarse threshold `χ₁ = max (χ_{a1}, χ_{s1})`. -/
noncomputable def mrfeChi1 (η : ι → ℝ) (ε Δτs m : ℝ) : ℝ :=
  max (mrfeChiA1 η m) (mrfeChiS1 ε Δτs)

/-- Definitional unfolding of `mrfeChi1`. -/
lemma mrfeChi1_def (η : ι → ℝ) (ε Δτs m : ℝ) :
    mrfeChi1 η ε Δτs m = max (mrfeChiA1 η m) (mrfeChiS1 ε Δτs) := rfl

/-- Combined fine threshold `χ₀ = m * χ₁`. -/
noncomputable def mrfeChi0 (η : ι → ℝ) (ε Δτs m : ℝ) : ℝ := m * mrfeChi1 η ε Δτs m

/-- Definitional unfolding of `mrfeChi0`. -/
lemma mrfeChi0_def (η : ι → ℝ) (ε Δτs m : ℝ) :
    mrfeChi0 η ε Δτs m = m * mrfeChi1 η ε Δτs m := rfl

/-- Fast-equation index set `𝒦₀ = {k | χ₁ < |η k| ∧ |η k| ≤ χ₀}`. -/
noncomputable def mrfeFastSet (η : ι → ℝ) (ε Δτs m : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ mrfeChi1 η ε Δτs m < |η k| ∧ |η k| ≤ mrfeChi0 η ε Δτs m

/-- Membership characterization for `mrfeFastSet`. -/
@[simp, grind =] lemma mem_mrfeFastSet {η : ι → ℝ} {ε Δτs m : ℝ} {k : ι} :
    k ∈ mrfeFastSet η ε Δτs m ↔
      mrfeChi1 η ε Δτs m < |η k| ∧ |η k| ≤ mrfeChi0 η ε Δτs m := by
  classical simp [mrfeFastSet]

/-- Slow-equation index set `𝒦₁ = {k | |η k| ≤ χ₁}`. -/
noncomputable def mrfeSlowSet (η : ι → ℝ) (ε Δτs m : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ |η k| ≤ mrfeChi1 η ε Δτs m

/-- Membership characterization for `mrfeSlowSet`. -/
@[simp, grind =] lemma mem_mrfeSlowSet {η : ι → ℝ} {ε Δτs m : ℝ} {k : ι} :
    k ∈ mrfeSlowSet η ε Δτs m ↔ |η k| ≤ mrfeChi1 η ε Δτs m := by
  classical simp [mrfeSlowSet]

/-- Fine-level time step `Δτ₀ = √(2 * ε / (m * χ₀))`. -/
noncomputable def mrfeDt0 (η : ι → ℝ) (ε Δτs m : ℝ) : ℝ :=
  Real.sqrt (2 * ε / (m * mrfeChi0 η ε Δτs m))

/-- Definitional unfolding of `mrfeDt0`. -/
lemma mrfeDt0_def (η : ι → ℝ) (ε Δτs m : ℝ) :
    mrfeDt0 η ε Δτs m = Real.sqrt (2 * ε / (m * mrfeChi0 η ε Δτs m)) := rfl

/-- Coarse-level time step `Δτ₁ = √(2 * ε / χ₁)`. -/
noncomputable def mrfeDt1 (η : ι → ℝ) (ε Δτs m : ℝ) : ℝ :=
  Real.sqrt (2 * ε / mrfeChi1 η ε Δτs m)

/-- Definitional unfolding of `mrfeDt1`. -/
lemma mrfeDt1_def (η : ι → ℝ) (ε Δτs m : ℝ) :
    mrfeDt1 η ε Δτs m = Real.sqrt (2 * ε / mrfeChi1 η ε Δτs m) := rfl

/-- Auxiliary positivity of `mrfeChi1` for positive `ε` and `Δτs`. -/
private lemma mrfeChi1_pos (η : ι → ℝ) {ε Δτs : ℝ} (hε : 0 < ε) (hdtS : 0 < Δτs) (m : ℝ) :
    0 < mrfeChi1 η ε Δτs m :=
  lt_of_lt_of_le (div_pos (by positivity) (sq_pos_of_pos hdtS)) (le_max_right _ _)

/-- The fast and slow index sets `𝒦₀` and `𝒦₁` are disjoint. -/
theorem mrfeFastSet_disjoint_mrfeSlowSet (η : ι → ℝ) (ε Δτs m : ℝ) :
    Disjoint (mrfeFastSet η ε Δτs m) (mrfeSlowSet η ε Δτs m) := by
  rw [Finset.disjoint_left]
  intro k hk0 hk1
  rw [mem_mrfeFastSet] at hk0
  rw [mem_mrfeSlowSet] at hk1
  linarith

/-- For `m > 0`, the fast and slow index sets cover every coordinate (`𝒦₀ ∪ 𝒦₁ = univ`). -/
theorem mrfeFastSet_union_mrfeSlowSet [DecidableEq ι] (η : ι → ℝ) (ε Δτs : ℝ) {m : ℝ}
    (hm : 0 < m) :
    mrfeFastSet η ε Δτs m ∪ mrfeSlowSet η ε Δτs m = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_mrfeFastSet, mem_mrfeSlowSet, Finset.mem_univ, iff_true]
  by_cases h : |η k| ≤ mrfeChi1 η ε Δτs m
  · exact Or.inr h
  · push Not at h
    refine Or.inl ⟨h, ?_⟩
    have hnorm : |η k| ≤ mrfeChiA0 η := by
      rw [mrfeChiA0_def, ← Real.norm_eq_abs]; exact norm_le_pi_norm η k
    have h1 : mrfeChiA1 η m ≤ mrfeChi1 η ε Δτs m := le_max_left _ _
    have h2 : mrfeChiA0 η ≤ m * mrfeChi1 η ε Δτs m := by
      have hmul := mul_le_mul_of_nonneg_left h1 hm.le
      rwa [mrfeChiA1_def, mul_div_cancel₀ _ hm.ne'] at hmul
    exact hnorm.trans h2

/-- Step-size ratio relation `Δτ₁ = m * Δτ₀` for `0 < m`. -/
theorem mrfeDt1_eq_mul_mrfeDt0 (η : ι → ℝ) {ε Δτs m : ℝ} (hm : 0 < m) :
    mrfeDt1 η ε Δτs m = m * mrfeDt0 η ε Δτs m := by
  rw [mrfeDt1_def, mrfeDt0_def, mrfeChi0_def]
  have h1 : 2 * ε / (m * (m * mrfeChi1 η ε Δτs m)) =
      (m⁻¹) ^ 2 * (2 * ε / mrfeChi1 η ε Δτs m) := by
    field_simp [hm.ne']
  rw [h1, Real.sqrt_mul (sq_nonneg m⁻¹), Real.sqrt_sq (inv_nonneg.mpr hm.le)]
  field_simp [hm.ne']

/-- Equivalence of `mrfeDt1` with the closed-form step selection
`min (√(2 * ε * m / χ_{a0})) Δτs` when `0 < χ_{a0}`, `0 < ε`, `0 < Δτs`, and `0 < m`. -/
theorem mrfeDt1_eq_min_alg3 {η : ι → ℝ} {ε Δτs m : ℝ}
    (hε : 0 < ε) (hdtS : 0 < Δτs) (hm : 0 < m) (hη : 0 < mrfeChiA0 η) :
    mrfeDt1 η ε Δτs m = min (Real.sqrt (2 * ε * m / mrfeChiA0 η)) Δτs := by
  rw [mrfeDt1_def, mrfeChi1_def, mrfeChiA1_def, mrfeChiS1_def]
  have hstab : Real.sqrt (2 * ε / (2 * ε / Δτs ^ 2)) = Δτs := by
    have hdiv : 2 * ε / (2 * ε / Δτs ^ 2) = Δτs ^ 2 := by field_simp [hε.ne', hdtS.ne']
    rw [hdiv, Real.sqrt_sq hdtS.le]
  have hacc : Real.sqrt (2 * ε / (mrfeChiA0 η / m)) = Real.sqrt (2 * ε * m / mrfeChiA0 η) := by
    congr 1; field_simp [hm.ne', hη.ne']
  by_cases hcmp : mrfeChiA0 η / m ≤ 2 * ε / Δτs ^ 2
  · rw [max_eq_right hcmp, hstab]
    refine (min_eq_right ?_).symm
    rw [← hstab, ← hacc]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (div_pos hη hm) hcmp)
  · push Not at hcmp
    rw [max_eq_left hcmp.le, hacc]
    refine (min_eq_left ?_).symm
    rw [← hstab, ← hacc]
    exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by positivity) (div_pos (by positivity) (sq_pos_of_pos hdtS))
        hcmp.le)

/-- Exact threshold recovery `χ₁ = 2 * ε / Δτ₁ ^ 2` for `0 < ε` and `0 < Δτs`. -/
theorem mrfeChi1_eq_alg3 (η : ι → ℝ) {ε Δτs m : ℝ} (hε : 0 < ε) (hdtS : 0 < Δτs) :
    mrfeChi1 η ε Δτs m = 2 * ε / (mrfeDt1 η ε Δτs m) ^ 2 := by
  have hχ1 : 0 < mrfeChi1 η ε Δτs m := mrfeChi1_pos η hε hdtS m
  rw [mrfeDt1_def, Real.sq_sqrt (div_nonneg (by positivity) hχ1.le)]
  field_simp [hε.ne', hχ1.ne']

/-- Coarse-level stability bound `Δτ₁ ≤ Δτs` for `0 < ε` and `0 < Δτs`. -/
theorem mrfeDt1_le_stab (η : ι → ℝ) {ε Δτs m : ℝ} (hε : 0 < ε) (hdtS : 0 < Δτs) :
    mrfeDt1 η ε Δτs m ≤ Δτs := by
  rw [mrfeDt1_def]
  have hχs1 : 0 < mrfeChiS1 ε Δτs := div_pos (by positivity) (sq_pos_of_pos hdtS)
  have hdiv : 2 * ε / mrfeChi1 η ε Δτs m ≤ Δτs ^ 2 := by
    calc
      2 * ε / mrfeChi1 η ε Δτs m ≤ 2 * ε / mrfeChiS1 ε Δτs :=
        div_le_div_of_nonneg_left (by positivity) hχs1 (le_max_right _ _)
      _ = Δτs ^ 2 := by rw [mrfeChiS1_def]; field_simp [hε.ne', hdtS.ne']
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hdtS.le)

/-- Fine-level strict stability bound `Δτ₀ < Δτs` for `0 < ε`, `0 < Δτs`, and `1 < m`. -/
theorem mrfeDt0_lt_stab (η : ι → ℝ) {ε Δτs m : ℝ} (hε : 0 < ε) (hdtS : 0 < Δτs) (hm : 1 < m) :
    mrfeDt0 η ε Δτs m < Δτs := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hdt0_pos : 0 < mrfeDt0 η ε Δτs m := by
    rw [mrfeDt0_def, mrfeChi0_def]
    exact Real.sqrt_pos.mpr (div_pos (by positivity)
      (mul_pos hm_pos (mul_pos hm_pos (mrfeChi1_pos η hε hdtS m))))
  have h1 := mrfeDt1_le_stab η hε hdtS (m := m)
  rw [mrfeDt1_eq_mul_mrfeDt0 η hm_pos] at h1
  nlinarith

/-- Fast-set local error bound: for every `k ∈ mrfeFastSet η ε Δτs m`,
`(m / 2) * |η k| * Δτ₀ ^ 2 ≤ ε`. -/
theorem mrfe_fast_accuracy {η : ι → ℝ} {ε Δτs m : ℝ} {k : ι}
    (hε : 0 < ε) (hdtS : 0 < Δτs) (hm : 0 < m) (hk : k ∈ mrfeFastSet η ε Δτs m) :
    (m / 2) * |η k| * (mrfeDt0 η ε Δτs m) ^ 2 ≤ ε := by
  have hχ0_pos : 0 < mrfeChi0 η ε Δτs m := mul_pos hm (mrfeChi1_pos η hε hdtS m)
  have hsq : (mrfeDt0 η ε Δτs m) ^ 2 = 2 * ε / (m * mrfeChi0 η ε Δτs m) := by
    rw [mrfeDt0_def, Real.sq_sqrt (div_nonneg (by positivity) (mul_pos hm hχ0_pos).le)]
  rw [hsq]
  have hk_le : |η k| ≤ mrfeChi0 η ε Δτs m := (mem_mrfeFastSet.mp hk).2
  have hmul : (m / 2) * |η k| * (2 * ε / (m * mrfeChi0 η ε Δτs m)) ≤
      (m / 2) * mrfeChi0 η ε Δτs m * (2 * ε / (m * mrfeChi0 η ε Δτs m)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by positivity))
      (div_nonneg (by positivity) (mul_pos hm hχ0_pos).le)
  have heq : (m / 2) * mrfeChi0 η ε Δτs m * (2 * ε / (m * mrfeChi0 η ε Δτs m)) = ε := by
    field_simp [hm.ne', hχ0_pos.ne']
  linarith

/-- Slow-set local error bound: for every `k ∈ mrfeSlowSet η ε Δτs m`,
`(1 / 2) * |η k| * Δτ₁ ^ 2 ≤ ε`. -/
theorem mrfe_slow_accuracy {η : ι → ℝ} {ε Δτs m : ℝ} {k : ι}
    (hε : 0 < ε) (hdtS : 0 < Δτs) (hk : k ∈ mrfeSlowSet η ε Δτs m) :
    (1 / 2 : ℝ) * |η k| * (mrfeDt1 η ε Δτs m) ^ 2 ≤ ε := by
  have hχ1_pos : 0 < mrfeChi1 η ε Δτs m := mrfeChi1_pos η hε hdtS m
  have hsq : (mrfeDt1 η ε Δτs m) ^ 2 = 2 * ε / mrfeChi1 η ε Δτs m := by
    rw [mrfeDt1_def, Real.sq_sqrt (div_nonneg (by positivity) hχ1_pos.le)]
  rw [hsq]
  have hk_le : |η k| ≤ mrfeChi1 η ε Δτs m := mem_mrfeSlowSet.mp hk
  have hmul : (1 / 2 : ℝ) * |η k| * (2 * ε / mrfeChi1 η ε Δτs m) ≤
      (1 / 2 : ℝ) * mrfeChi1 η ε Δτs m * (2 * ε / mrfeChi1 η ε Δτs m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by positivity))
      (div_nonneg (by positivity) hχ1_pos.le)
  have heq : (1 / 2 : ℝ) * mrfeChi1 η ε Δτs m * (2 * ε / mrfeChi1 η ε Δτs m) = ε := by
    field_simp [hχ1_pos.ne']
  linarith

/-- Small-acceleration degenerate regime: if `χ_{a0} < χ_{s1}` (with `0 < ε`, `0 < Δτs`,
`1 < m`), then `𝒦₀ = ∅` and all equations advance at the stability step `Δτ₁ = Δτs`. -/
theorem mrfe_small_accel_degenerate {η : ι → ℝ} {ε Δτs m : ℝ}
    (hε : 0 < ε) (hdtS : 0 < Δτs) (hm : 1 < m) (hsmall : mrfeChiA0 η < mrfeChiS1 ε Δτs) :
    mrfeFastSet η ε Δτs m = ∅ ∧ mrfeDt1 η ε Δτs m = Δτs := by
  have ha1_lt : mrfeChiA1 η m < mrfeChiS1 ε Δτs := by
    rw [mrfeChiA1_def]
    exact lt_of_le_of_lt (div_le_self (norm_nonneg η) hm.le) hsmall
  have hχ1_eq : mrfeChi1 η ε Δτs m = mrfeChiS1 ε Δτs := max_eq_right ha1_lt.le
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_, ?_⟩
  · have hlt := (mem_mrfeFastSet.mp hk).1
    rw [hχ1_eq] at hlt
    have hle : |η k| ≤ mrfeChiA0 η := by
      rw [mrfeChiA0_def, ← Real.norm_eq_abs]; exact norm_le_pi_norm η k
    linarith
  · rw [mrfeDt1_def, hχ1_eq, mrfeChiS1_def]
    have hdiv : 2 * ε / (2 * ε / Δτs ^ 2) = Δτs ^ 2 := by field_simp [hε.ne', hdtS.ne']
    rw [hdiv, Real.sqrt_sq hdtS.le]

end MultirateSelection

/-! ### Computational work estimates -/

section WorkEstimates

/-- Strict MRFE work advantage over uniform fine stepping: if `1 < m`, `0 < p₁`, and
`p₀ + p₁ = 1`, then `m * p₀ + p₁ < m`. -/
theorem mrfe_work_lt_single_rate {m p₀ p₁ : ℝ}
    (hm : 1 < m) (hp₁ : 0 < p₁) (hsum : p₀ + p₁ = 1) :
    m * p₀ + p₁ < m := by nlinarith

/-- Non-strict MRFE work bound: if `1 ≤ m`, `0 ≤ p₁`, and `p₀ + p₁ = 1`, then
`m * p₀ + p₁ ≤ m`. -/
theorem mrfe_work_le_single_rate {m p₀ p₁ : ℝ}
    (hm : 1 ≤ m) (hp₁ : 0 ≤ p₁) (hsum : p₀ + p₁ = 1) :
    m * p₀ + p₁ ≤ m := by nlinarith

/-- Exact MRFE work formula under exponential spatial decay of the acceleration profile:
for `d ≠ 0` and `N ≠ 0`, with `p₀ = (1 + k_e * log m) / (d * N)` and `p₁ = 1 - p₀`,
`m * p₀ + p₁ = 1 + (m - 1) * (1 + k_e * log m) / (d * N)`. -/
theorem mrfe_work_exp_decay (m k_e d N : ℝ) (hd : d ≠ 0) (hN : N ≠ 0) :
    let p₀ := (1 + k_e * Real.log m) / (d * N)
    let p₁ := 1 - p₀
    m * p₀ + p₁ = 1 + (m - 1) * (1 + k_e * Real.log m) / (d * N) := by
  intro p₀ p₁; dsimp only [p₀, p₁]; field_simp [hd, hN]; ring

/-- As the cell count `N → ∞` (for fixed `m, k_e` and `d ≠ 0`), the MRFE work per coarse step
approaches `1`. -/
theorem mrfe_work_tendsto_one (m k_e : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun N : ℝ ↦ 1 + (m - 1) * (1 + k_e * Real.log m) / (d * N)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℝ ↦ (d * N)⁻¹) atTop (𝓝 0) := by
    by_cases h : 0 < d
    · exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop h tendsto_id)
    · exact tendsto_inv_atBot_zero.comp
        (tendsto_const_nhds.neg_mul_atTop (lt_of_le_of_ne (not_lt.mp h) hd) tendsto_id)
  have hterm : Tendsto (fun N : ℝ ↦ (m - 1) * (1 + k_e * Real.log m) / (d * N)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul ((m - 1) * (1 + k_e * Real.log m))
  simpa using hterm.const_add 1

/-- **Backward vs. forward Euler total-work comparison**: for positive `T`, `Δt_a`, `Δt_s`,
the total SRBE work `(k_N * (k_G + 2) + 3) * T / Δt_a` is strictly smaller than the total SRFE
work `2 * T / Δt_s` if and only if `(k_N * (k_G + 2) + 3) / 2 < Δt_a / Δt_s`. -/
theorem srbe_vs_srfe_work_iff {k_N k_G T Δt_a Δt_s : ℝ}
    (hT : 0 < T) (hΔt_a : 0 < Δt_a) (hΔt_s : 0 < Δt_s) :
    (k_N * (k_G + 2) + 3) * T / Δt_a < 2 * T / Δt_s ↔
      (k_N * (k_G + 2) + 3) / 2 < Δt_a / Δt_s := by
  rw [div_lt_div_iff₀ hΔt_a hΔt_s, div_lt_div_iff₀ two_pos hΔt_s]
  constructor <;> intro h <;> nlinarith

/-- Concrete SRBE vs. SRFE threshold for `k_N = 3` Newton iterations and `k_G = 3` GMRES
iterations: SRBE is cheaper if and only if `9 < Δt_a / Δt_s`. -/
theorem srbe_vs_srfe_work_example {T Δt_a Δt_s : ℝ}
    (hT : 0 < T) (hΔt_a : 0 < Δt_a) (hΔt_s : 0 < Δt_s) :
    ((3 : ℝ) * (3 + 2) + 3) * T / Δt_a < 2 * T / Δt_s ↔ 9 < Δt_a / Δt_s := by
  rw [srbe_vs_srfe_work_iff hT hΔt_a hΔt_s]; norm_num

/-- When `Δt_a / Δt_s < 1` and `0 ≤ k_N`, `0 ≤ k_G`, single-rate forward Euler is strictly cheaper
than single-rate backward Euler: `2 * T / Δt_s < (k_N * (k_G + 2) + 3) * T / Δt_a`. -/
theorem srbe_vs_srfe_work_of_ratio_lt_one {k_N k_G T Δt_a Δt_s : ℝ}
    (hkN : 0 ≤ k_N) (hkG : 0 ≤ k_G)
    (hT : 0 < T) (hΔt_a : 0 < Δt_a) (hΔt_s : 0 < Δt_s)
    (hratio : Δt_a / Δt_s < 1) :
    2 * T / Δt_s < (k_N * (k_G + 2) + 3) * T / Δt_a := by
  have hdt : Δt_a < Δt_s := (div_lt_one hΔt_s).mp hratio
  have hk : (2 : ℝ) < k_N * (k_G + 2) + 3 := by nlinarith
  have h1 : 2 * T * Δt_a < 2 * T * Δt_s := mul_lt_mul_of_pos_left hdt (by positivity)
  have h2 : 2 * T * Δt_s < (k_N * (k_G + 2) + 3) * T * Δt_s :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk hT) hΔt_s
  rw [div_lt_div_iff₀ hΔt_s hΔt_a]
  exact h1.trans h2

/-- **Deterministic proliferation total work**: over `ν` equally spaced intervals of length `ΔT`
summing to `T = ν * ΔT` (with `ν ≠ 0`), summing `W(ΔT) = W₀ * (1 - exp(-ΔT / τ)) + W₁ * ΔT`
gives `ν * W₀ * (1 - exp(-T / (ν * τ))) + W₁ * T`. -/
theorem deterministic_total_work {ν : ℕ} (hν : ν ≠ 0) (W₀ W₁ τ ΔT T : ℝ)
    (hT : T = (ν : ℝ) * ΔT) :
    ∑ _i ∈ Finset.range ν, (W₀ * (1 - Real.exp (-ΔT / τ)) + W₁ * ΔT) =
      (ν : ℝ) * W₀ * (1 - Real.exp (-T / ((ν : ℝ) * τ))) + W₁ * T := by
  have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
  have hdiv : -T / ((ν : ℝ) * τ) = -ΔT / τ := by rw [hT]; field_simp [hν_ne]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdiv, hT]; ring

/-- Auxiliary antiderivative and tail limit for `x ↦ x * exp (-a * x)` on `[0, ∞)` (`0 < a`). -/
private lemma hasDerivAt_and_tendsto_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r ↦ -(a * r + 1) / a ^ 2 * Real.exp (-a * r))
        (x * Real.exp (-a * x)) x) ∧
    Tendsto (fun x : ℝ ↦ -(a * x + 1) / a ^ 2 * Real.exp (-a * x)) atTop (𝓝 0) := by
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · have h1 : HasDerivAt (fun r : ℝ ↦ -(a * r + 1) / a ^ 2) (-a / a ^ 2) x := by
      simpa using ((((hasDerivAt_id x).const_mul a).add_const 1).neg).div_const (a ^ 2)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r)) (Real.exp (-a * x) * (-a)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-a)).exp
    exact (h1.mul h2).congr_deriv (by field_simp [ha.ne']; ring)
  · have hmul_top : Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop ha tendsto_id
    have h1 : Tendsto (fun x : ℝ ↦ (a * x) * Real.exp (-(a * x))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_top
      exact h0.congr fun x ↦ by simp [pow_one]
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-(a * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul_top
    have hcomb : Tendsto (fun x : ℝ ↦
        (-1 / a ^ 2) * ((a * x) * Real.exp (-(a * x)) + Real.exp (-(a * x)))) atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul (-1 / a ^ 2)
    refine hcomb.congr fun x ↦ ?_
    simp only [neg_mul]; ring

/-- **Stochastic Poisson-exponential expected total work**: with exponentially distributed
inter-proliferation intervals of rate `λ = ν / T > 0` and transient time scale `τ > 0`, the
expected total work over `ν` intervals equals `ν * W₀ / (1 + ν * τ / T) + W₁ * T`. -/
theorem stochastic_expected_work {ν T τ : ℝ} (W₀ W₁ : ℝ)
    (hν : 0 < ν) (hT : 0 < T) (hτ : 0 < τ) :
    let lam := ν / T
    ν * ∫ x : ℝ in Ioi 0,
        (W₀ * (1 - Real.exp (-x / τ)) + W₁ * x) * (lam * Real.exp (-lam * x)) =
      ν * W₀ / (1 + ν * τ / T) + W₁ * T := by
  intro lam
  have hlam : 0 < lam := div_pos hν hT
  have hrate : 0 < lam + τ⁻¹ := by positivity
  obtain ⟨hderiv_x, htop_x⟩ := hasDerivAt_and_tendsto_mul_exp_neg_mul hlam
  have hnonneg_x : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-lam * x) := fun x hx ↦
    mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)
  have hint_x_int : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-lam * x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_x hnonneg_x htop_x
  have hint_x_val : ∫ x : ℝ in Ioi 0, x * Real.exp (-lam * x) = 1 / lam ^ 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_x hnonneg_x htop_x]
    simp only [mul_zero, zero_add, Real.exp_zero, mul_one]; ring
  let f1 : ℝ → ℝ := fun x ↦ (W₀ * lam) * Real.exp (-lam * x)
  let f2 : ℝ → ℝ := fun x ↦ (W₀ * lam) * Real.exp (-(lam + τ⁻¹) * x)
  let f3 : ℝ → ℝ := fun x ↦ (W₁ * lam) * (x * Real.exp (-lam * x))
  have hsplit : ∀ x : ℝ,
      (W₀ * (1 - Real.exp (-x / τ)) + W₁ * x) * (lam * Real.exp (-lam * x)) =
        (f1 x - f2 x) + f3 x := fun x ↦ by
    have hexp : Real.exp (-x / τ) * Real.exp (-lam * x) = Real.exp (-(lam + τ⁻¹) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [f1, f2, f3]
    calc
      (W₀ * (1 - Real.exp (-x / τ)) + W₁ * x) * (lam * Real.exp (-lam * x))
          = (W₀ * lam) * Real.exp (-lam * x) -
              (W₀ * lam) * (Real.exp (-x / τ) * Real.exp (-lam * x)) +
              (W₁ * lam) * (x * Real.exp (-lam * x)) := by ring
      _ = ((W₀ * lam) * Real.exp (-lam * x) -
            (W₀ * lam) * Real.exp (-(lam + τ⁻¹) * x)) +
            (W₁ * lam) * (x * Real.exp (-lam * x)) := by rw [hexp]
  have hint1 : IntegrableOn f1 (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (W₀ * lam)
  have hint2 : IntegrableOn f2 (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul (W₀ * lam)
  have hint3 : IntegrableOn f3 (Ioi 0) := hint_x_int.const_mul (W₁ * lam)
  have hint_eq : ∫ x : ℝ in Ioi 0,
      (W₀ * (1 - Real.exp (-x / τ)) + W₁ * x) * (lam * Real.exp (-lam * x)) =
      (∫ x in Ioi 0, f1 x) - (∫ x in Ioi 0, f2 x) + (∫ x in Ioi 0, f3 x) := by
    simp_rw [hsplit]
    have h12 := integral_add (μ := volume.restrict (Ioi 0)) (hint1.sub hint2) hint3
    have h1 := integral_sub (μ := volume.restrict (Ioi 0)) hint1 hint2
    exact h12.trans (congrArg (· + ∫ x in Ioi 0, f3 x) h1)
  rw [hint_eq]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0, hint_x_val]
  simp only [mul_zero, Real.exp_zero]
  have hden : 1 + ν * τ / T ≠ 0 := by positivity
  have hrate_ne : lam + τ⁻¹ ≠ 0 := hrate.ne'
  dsimp only [lam] at hrate_ne ⊢
  field_simp [hν.ne', hT.ne', hτ.ne', hden, hrate_ne]; ring

end WorkEstimates

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `theorem2_globalError_bound` with `L = 1 > 0` (`C' = 1`):
for the linear ODE `y' = y` on `Fin 1 → ℝ` integrated by one forward Euler step of size `h = 1`
from `x_0 = 1`, `Matrix.lpLogNorm ⊤ 1 = 1` and the joint hypotheses and error bound hold with
`C' = 1`. -/
theorem witness_theorem2_pos_L :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w ↦ w
    let A : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let t : ℕ → ℝ := fun i ↦ (i : ℝ)
    let x_num : ℕ → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
    let y : ℕ → ℝ → Fin 1 → ℝ := fun i s _ ↦ (if i = 0 then 1 else 2) * Real.exp (s - (i : ℝ))
    (∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)),
      HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w) ∧
    (∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)), Matrix.lpLogNorm ⊤ (A w) ≤ (1 : ℝ)) ∧
    (∀ i ≤ 1, ∀ s ∈ Icc (t i) (t 1), HasDerivAt (y i) (F (y i s)) s) ∧
    ‖y 0 (t 1) - x_num 1‖ ≤
      (1 : ℝ) ^ 1 * (Real.exp 1 - 2) * (if 0 ≤ (1 : ℝ) then 1 else Real.exp (-(1 : ℝ) * 1)) *
        gronwallEnvelope 1 1 := by
  intro F A t x_num y
  have hL : ∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)), Matrix.lpLogNorm ⊤ (A w) ≤ (1 : ℝ) :=
    fun _ _ ↦ by rw [Matrix.lpLogNorm_one]
  have hF : ∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)),
      HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w := fun w _ ↦ by
    have hmap : (A w).mulVecLin.toContinuousLinearMap = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
      ext v j; simp [A]
    rw [hmap]; exact hasFDerivAt_id w
  have hy_ode : ∀ i ≤ 1, ∀ s ∈ Icc (t i) (t 1), HasDerivAt (y i) (F (y i s)) s := fun i _ s _ ↦ by
    rw [hasDerivAt_pi]; intro _
    dsimp only [y, F]
    exact ((((hasDerivAt_id s).sub_const (i : ℝ)).exp).const_mul
      (if i = 0 then (1 : ℝ) else 2)).congr_deriv (by simp)
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbound := theorem2_globalError_bound (n := 1) (p := 1) (t := t) (Δt_max := 1)
    (C_max := Real.exp 1 - 2) (C := fun _ ↦ Real.exp 1 - 2) (x_num := x_num) (y := y)
    convex_univ hF continuousOn_const hL (by simp [t])
    (fun i hi ↦ by have := Nat.lt_one_iff.mp hi; subst this; simp [t])
    (fun i hi ↦ by have := Nat.lt_one_iff.mp hi; subst this; simp [t])
    (fun _ _ ↦ le_rfl) (by linarith)
    (fun i _ ↦ by ext j; simp [y, x_num, t])
    (fun _ _ _ _ ↦ Set.mem_univ _)
    hy_ode
    (fun i hi ↦ by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      simp only [t, y, x_num, Nat.cast_zero, sub_zero, one_mul, ↓reduceIte]
      rw [pi_norm_le_iff_of_nonneg (by norm_num; linarith)]
      intro _; simp [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hexp_ge)])
  exact ⟨hF, hL, hy_ode, by simpa [t] using hbound⟩

/-- Non-vacuity witness for `theorem2_globalError_bound` with `L = -1 < 0`
(`C' = Real.exp Δt_max`): for the decaying linear ODE `y' = -y` on `Fin 1 → ℝ` integrated by one
forward Euler step of size `h = 1/2` from `x_0 = 1`, `Matrix.lpLogNorm ⊤ (-1) = -1` and the
negative-`L` joint hypotheses and error bound hold. -/
theorem witness_theorem2_neg_L :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun w ↦ -w
    let A : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let t : ℕ → ℝ := fun i ↦ (i : ℝ) * (1 / 2 : ℝ)
    let x_num : ℕ → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 1 / 2
    let y : ℕ → ℝ → Fin 1 → ℝ := fun i s _ ↦
      (if i = 0 then 1 else 1 / 2) * Real.exp (-(s - (i : ℝ) * (1 / 2 : ℝ)))
    (∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)),
      HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w) ∧
    (∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)), Matrix.lpLogNorm ⊤ (A w) ≤ (-1 : ℝ)) ∧
    (∀ i ≤ 1, ∀ s ∈ Icc (t i) (t 1), HasDerivAt (y i) (F (y i s)) s) ∧
    ‖y 0 (t 1) - x_num 1‖ ≤
      (1 / 2 : ℝ) ^ 1 * (4 * (Real.exp (-(1 / 2 : ℝ)) - 1 / 2)) *
        (if 0 ≤ (-1 : ℝ) then 1 else Real.exp (-(-1 : ℝ) * (1 / 2 : ℝ))) *
        gronwallEnvelope (-1) (1 / 2) := by
  intro F A t x_num y
  have hL : ∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)), Matrix.lpLogNorm ⊤ (A w) ≤ (-1 : ℝ) :=
    fun _ _ ↦ by
      rw [Matrix.lpLogNorm_top_eq_sup']
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
        ext k; simp [Subsingleton.elim k 0]
      rw [herase]; simp [A]
  have hF : ∀ w ∈ (Set.univ : Set (Fin 1 → ℝ)),
      HasFDerivAt F (A w).mulVecLin.toContinuousLinearMap w := fun w _ ↦ by
    have hmap : (A w).mulVecLin.toContinuousLinearMap = -ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
      ext v j; simp [A]
    rw [hmap]; exact (hasFDerivAt_id w).neg
  have hy_ode : ∀ i ≤ 1, ∀ s ∈ Icc (t i) (t 1), HasDerivAt (y i) (F (y i s)) s := fun i _ s _ ↦ by
    rw [hasDerivAt_pi]; intro _
    dsimp only [y, F, Pi.neg_apply]
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r - (i : ℝ) * (1 / 2 : ℝ))) (-1) s :=
      (((hasDerivAt_id s).sub_const ((i : ℝ) * (1 / 2 : ℝ))).neg).congr_deriv rfl
    exact (h1.exp.const_mul _).congr_deriv (by ring)
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hbound := theorem2_globalError_bound (n := 1) (p := 1) (t := t) (Δt_max := 1 / 2)
    (C_max := 4 * (Real.exp (-(1 / 2 : ℝ)) - 1 / 2))
    (C := fun _ ↦ 4 * (Real.exp (-(1 / 2 : ℝ)) - 1 / 2))
    (x_num := x_num) (y := y)
    convex_univ hF continuousOn_const hL (by simp [t])
    (fun i hi ↦ by have := Nat.lt_one_iff.mp hi; subst this; simp [t])
    (fun i hi ↦ by have := Nat.lt_one_iff.mp hi; subst this; simp [t])
    (fun _ _ ↦ le_rfl) (by linarith)
    (fun i _ ↦ by ext j; simp [y, x_num, t])
    (fun _ _ _ _ ↦ Set.mem_univ _)
    hy_ode
    (fun i hi ↦ by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro _
      simp only [t, y, x_num, Pi.sub_apply, Real.norm_eq_abs, zero_add, Nat.cast_one, one_mul,
        Nat.cast_zero, zero_mul, sub_zero, ↓reduceIte, one_ne_zero, one_div, Nat.reduceAdd]
      rw [abs_of_nonneg (by simpa [one_div] using sub_nonneg.mpr hexp_ge)]
      norm_num; linarith)
  exact ⟨hF, hL, hy_ode, by simpa [t] using hbound⟩

/-- Non-vacuity witness for MRFE using Table 1 parameters `m = 14`, `ε = 0.005`, stability step
`Δτ_s = 1`, and a two-component acceleration profile `η = ![14, 1/2]`: the fast set is `{0}`,
the slow set is `{1}`, `Δτ₁ = 14 * Δτ₀`, `Δτ₁ ≤ 1`, and both accuracy bounds hold. -/
theorem witness_mrfe_table1 :
    let η : Fin 2 → ℝ := ![14, 1 / 2]
    let ε : ℝ := 5 / 1000
    let Δτ_s : ℝ := 1
    let m : ℝ := 14
    (0 : Fin 2) ∈ mrfeFastSet η ε Δτ_s m ∧
    (1 : Fin 2) ∈ mrfeSlowSet η ε Δτ_s m ∧
    mrfeDt1 η ε Δτ_s m = m * mrfeDt0 η ε Δτ_s m ∧
    mrfeDt1 η ε Δτ_s m ≤ Δτ_s ∧
    (m / 2) * |η 0| * (mrfeDt0 η ε Δτ_s m) ^ 2 ≤ ε ∧
    (1 / 2 : ℝ) * |η 1| * (mrfeDt1 η ε Δτ_s m) ^ 2 ≤ ε := by
  intro η ε Δτ_s m
  have hε : 0 < ε := by norm_num [ε]
  have hΔτ_s : 0 < Δτ_s := by norm_num [Δτ_s]
  have hm : 0 < m := by norm_num [m]
  have hη_norm : mrfeChiA0 η = 14 := by
    rw [mrfeChiA0_def]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> norm_num [η]
    · have h0 := norm_le_pi_norm η 0
      simpa [η] using h0
  have hχ1 : mrfeChi1 η ε Δτ_s m = 1 := by
    rw [mrfeChi1_def, mrfeChiA1_def, mrfeChiS1_def, hη_norm]
    norm_num [ε, Δτ_s, m]
  have hχ0 : mrfeChi0 η ε Δτ_s m = 14 := by
    rw [mrfeChi0_def, hχ1]; norm_num [m]
  have h0 : (0 : Fin 2) ∈ mrfeFastSet η ε Δτ_s m := by
    rw [mem_mrfeFastSet, hχ1, hχ0]; norm_num [η]
  have h1 : (1 : Fin 2) ∈ mrfeSlowSet η ε Δτ_s m := by
    rw [mem_mrfeSlowSet, hχ1]; norm_num [η]
  exact ⟨h0, h1,
    mrfeDt1_eq_mul_mrfeDt0 η hm,
    mrfeDt1_le_stab η hε hΔτ_s,
    mrfe_fast_accuracy hε hΔτ_s hm h0,
    mrfe_slow_accuracy hε hΔτ_s h1⟩

end Witnesses

end Papers.arxiv_2206_00339
