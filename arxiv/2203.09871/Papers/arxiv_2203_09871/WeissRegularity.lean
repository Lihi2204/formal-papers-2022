module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.AdmissibleOutput

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weiss's Regularity Theorem for Bounded-Input Admissible-Output Controller Systems

Complete proof of Weiss (1994), *Regular linear systems with feedback*, Theorem 5.5
(`AdmissibleControllerOutput.trajectory_obs_regular`), used in Lemma 3.3
of Paunonen and Humaloja (2022) (`arXiv:2203.09871v1`):

For any abstract controller `(\mathcal{G}_1, \mathcal{G}_2, K)` on a Hilbert space $Z$ (where
$\mathcal{G}_2 \in \mathcal{L}(Y, Z)$ is bounded) and any admissible output operator
$Q \in \mathcal{L}(D(\mathcal{G}_1), V)$ (`AdmissibleControllerOutput ctrl V`), the system
$(\mathcal{G}_1, \mathcal{G}_2, Q, 0)$ is regular: along every mild controller trajectory
$z(t) = \mathcal{T}_1(t) z_0 + \int_0^t \mathcal{T}_1(t - s) \mathcal{G}_2 e(s)\,ds$ driven by
$e \in L^2_{\mathrm{loc}}(0, \infty; Y)$,
1. $z(t) \in D(Q_\Lambda)$ for almost every $t > 0$,
2. $Q_\Lambda z(\cdot) \in L^2_{\mathrm{loc}}(0, \infty; V)$, and
3. $Q\left(\int_{Ioc\ 0\ t} z(s)\,ds\right) = \int_{Ioc\ 0\ t} Q_\Lambda z(s)\,ds$ for all $t \ge
   0$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Finite-Horizon Laplace Splitting and Abelian Limit Helpers -/

private theorem ofReal_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (x : E) : (c : ℂ) • x = c • x :=
  algebraMap_smul ℂ c x

/-- Abelian Laplace-type limit on $[0, 1]$: if $F : \mathbb{R} \to V$ is continuous on $[0, 1]$
with $F(0) = 0$ and right derivative $v_0$ at $0$, then
$\lim_{r \to +\infty} \int_{Ioc\ 0\ 1} (r^2 e^{-r \tau}) \bullet F(\tau)\,d\tau = v_0$. -/
private theorem laplace_abelian_limit {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ → V} {v0 : V} (hF_cont : ContinuousOn F (Icc 0 1)) (hF0 : F 0 = 0)
    (hF_deriv : HasDerivWithinAt F v0 (Ioi 0) 0) :
    Tendsto (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • F τ)
      atTop (nhds v0) := by
  let h : ℝ → V := fun τ ↦ F τ - τ • v0
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    hF_cont.sub (continuous_id.continuousOn.smul continuousOn_const)
  have hscalar : ∀ r : ℝ,
      ∫ τ in Ioc 0 1, r ^ 2 * τ * Real.exp (-r * τ) =
        1 - (1 + r) * Real.exp (-r) := fun r ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -(1 + r * x) * Real.exp (-r * x))
          (r ^ 2 * τ * Real.exp (-r * τ)) τ := fun τ _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 + r * x)) (-r) τ :=
        (((hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id τ).const_mul r)).neg).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (-r * Real.exp (-r * τ)) τ := by
        have hc := (Real.hasDerivAt_exp (-r * τ)).comp τ ((hasDerivAt_id τ).const_mul (-r))
        exact hc.congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun τ : ℝ ↦ r ^ 2 * τ * Real.exp (-r * τ)) volume 0 1 :=
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_one, mul_zero, add_zero, Real.exp_zero]
    ring
  have hscalar_lim : Tendsto (fun r : ℝ ↦ 1 - (1 + r) * Real.exp (-r)) atTop (nhds 1) := by
    have he1 : Tendsto (fun r : ℝ ↦ Real.exp (-r)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have he2 : Tendsto (fun r : ℝ ↦ r * Real.exp (-r)) atTop (nhds 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
      rw [Real.rpow_one]; congr 1; congr 1; ring
    have hsum : Tendsto (fun r : ℝ ↦ (1 + r) * Real.exp (-r)) atTop (nhds 0) := by
      simpa only [add_mul, one_mul, add_zero] using he1.add he2
    simpa using tendsto_const_nhds.sub hsum
  have hlin_lim : Tendsto
      (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • (τ • v0))
      atTop (nhds v0) := by
    have heq : (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • (τ • v0)) =
        fun r : ℝ ↦ (1 - (1 + r) * Real.exp (-r)) • v0 := by
      ext r
      have h1 : (fun τ : ℝ ↦ (r ^ 2 * Real.exp (-r * τ)) • (τ • v0)) =
          fun τ : ℝ ↦ (r ^ 2 * τ * Real.exp (-r * τ)) • v0 :=
        funext fun τ ↦ by rw [smul_smul]; congr 1; ring
      rw [h1, integral_smul_const, hscalar r]
    rw [heq]
    simpa only [one_smul] using hscalar_lim.smul_const v0
  have hrem_lim : Tendsto
      (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • h τ)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsl := hasDerivWithinAt_iff_tendsto.mp hF_deriv
    have hev_δ := (Metric.tendsto_nhds.mp hsl) (ε / 2) (by positivity)
    obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_δ
    let δ : ℝ := min (δ0 / 2) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hsmall_δ : ∀ τ ∈ Ioc (0 : ℝ) δ, ‖h τ‖ ≤ (ε / 2) * τ := by
      intro τ hτ
      have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ0 ∩ Ioi 0 := by
        refine ⟨?_, hτ.1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        have : δ ≤ δ0 / 2 := min_le_left _ _
        linarith [hτ.2]
      have hlt := hδ0_sub hτ_ball
      simp only [Set.mem_ofPred_eq, sub_zero, hF0, dist_zero_right] at hlt
      have h1 : τ⁻¹ * ‖h τ‖ < ε / 2 := by
        rwa [Real.norm_of_nonneg hτ.1.le,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ.1.le) (norm_nonneg _))] at hlt
      have h2 : ‖h τ‖ / τ < ε / 2 := by rwa [div_eq_inv_mul]
      exact ((div_lt_iff₀ hτ.1).mp h2).le
    let fh_map : C(Icc (0 : ℝ) 1, V) := ⟨(Icc 0 1).domRestrict h, hh_cont.domRestrict⟩
    let Mh : ℝ := ‖fh_map‖ + 1
    have hMh_pos : 0 < Mh := by positivity
    have htail_lim : Tendsto (fun r : ℝ ↦ Mh * (r ^ 2 * Real.exp (-δ * r))) atTop (nhds 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ 2 * Real.exp (-δ * r)) atTop (nhds 0) := by
        refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 δ hδ_pos).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
        rw [Real.rpow_two]
      simpa only [mul_zero] using h1.const_mul Mh
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Metric.tendsto_nhds.mp htail_lim) (ε / 2) (by positivity)] with r hr_pos htail_lt
    rw [dist_zero_right]
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at htail_lt
    have hint_norm : IntegrableOn
        (fun τ ↦ ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) (Ioc 0 1) volume :=
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.smul hh_cont).norm).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hsplit : (∫ τ in Ioc 0 1, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) =
        (∫ τ in Ioc 0 δ, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) +
          ∫ τ in Ioc δ 1, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
            (hint_norm.mono_set (Ioc_subset_Ioc_right hδ_le1)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le1).mpr
            (hint_norm.mono_set (Ioc_subset_Ioc hδ_pos.le le_rfl))),
        intervalIntegral.integral_of_le hδ_pos.le, intervalIntegral.integral_of_le hδ_le1]
    have hp1 : (∫ τ in Ioc 0 δ, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) ≤ ε / 2 := by
      have hsc_int : IntegrableOn
          (fun τ : ℝ ↦ (ε / 2) * (r ^ 2 * τ * Real.exp (-r * τ))) (Ioc 0 δ) volume :=
        ((((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).const_mul
          (ε / 2)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      have hm := integral_mono_ae (hint_norm.mono_set (Ioc_subset_Ioc_right hδ_le1)) hsc_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc r ^ 2 * Real.exp (-r * τ) * ‖h τ‖
              ≤ r ^ 2 * Real.exp (-r * τ) * ((ε / 2) * τ) :=
                mul_le_mul_of_nonneg_left (hsmall_δ τ hτ) (by positivity)
            _ = (ε / 2) * (r ^ 2 * τ * Real.exp (-r * τ)) := by ring)
      rw [integral_const_mul] at hm
      have hsc_le1 : (∫ τ in Ioc 0 δ, r ^ 2 * τ * Real.exp (-r * τ)) ≤ 1 := by
        have hsc1 : IntegrableOn
            (fun τ : ℝ ↦ r ^ 2 * τ * Real.exp (-r * τ)) (Ioc 0 1) volume :=
          ((((continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)))).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        have hm1 : (∫ τ in Ioc 0 δ, r ^ 2 * τ * Real.exp (-r * τ)) ≤
            ∫ τ in Ioc 0 1, r ^ 2 * τ * Real.exp (-r * τ) :=
          setIntegral_mono_set hsc1
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
                exact mul_nonneg (mul_nonneg (sq_nonneg r) hτ.1.le) (Real.exp_nonneg _))
            (Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hδ_le1⟩)
        rw [hscalar r] at hm1
        have hpos_rem : 0 ≤ (1 + r) * Real.exp (-r) := by positivity
        linarith
      exact hm.trans (mul_le_of_le_one_right (by positivity) hsc_le1)
    have hp2 : (∫ τ in Ioc δ 1, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) ≤
        Mh * (r ^ 2 * Real.exp (-δ * r)) := by
      have hc_int : IntegrableOn
          (fun _ ↦ Mh * (r ^ 2 * Real.exp (-δ * r))) (Ioc δ 1) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hm := integral_mono_ae (hint_norm.mono_set (Ioc_subset_Ioc hδ_pos.le le_rfl)) hc_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hδ_pos.le hτ.1.le, hτ.2⟩
          have hh_le : ‖h τ‖ ≤ Mh :=
            (ContinuousMap.norm_coe_le_norm fh_map ⟨τ, hτ_mem⟩).trans (lt_add_one _).le
          have hexp_le : Real.exp (-r * τ) ≤ Real.exp (-δ * r) :=
            Real.exp_le_exp.mpr (by nlinarith [hτ.1, hr_pos])
          calc r ^ 2 * Real.exp (-r * τ) * ‖h τ‖
              ≤ r ^ 2 * Real.exp (-δ * r) * Mh :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg r)) hh_le
                  (norm_nonneg _) (by positivity)
            _ = Mh * (r ^ 2 * Real.exp (-δ * r)) := by ring)
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ_le1), smul_eq_mul] at hm
      have hlen_le1 : 1 - δ ≤ 1 := by linarith
      exact hm.trans (mul_le_of_le_one_left (by positivity) hlen_le1)
    calc ‖∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • h τ‖
        ≤ ∫ τ in Ioc 0 1, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖ :=
          norm_integral_le_integral_norm _
      _ = (∫ τ in Ioc 0 δ, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖) +
            ∫ τ in Ioc δ 1, ‖(r ^ 2 * Real.exp (-r * τ)) • h τ‖ := hsplit
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hp1 (hp2.trans_lt htail_lt)
      _ = ε := add_halves ε
  have hsum_eq : (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • F τ) =
      fun r : ℝ ↦ (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • (τ • v0)) +
        ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • h τ := by
    ext r
    have hi1 : IntegrableOn
        (fun τ ↦ (r ^ 2 * Real.exp (-r * τ)) • (τ • v0)) (Ioc 0 1) volume :=
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.smul
        (continuous_id.continuousOn.smul continuousOn_const))).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn
        (fun τ ↦ (r ^ 2 * Real.exp (-r * τ)) • h τ) (Ioc 0 1) volume :=
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.smul hh_cont)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    dsimp [h]
    rw [← smul_add, add_sub_cancel]
  rw [hsum_eq]
  simpa only [add_zero] using hlin_lim.add hrem_lim

/-- Unit-horizon Laplace splitting of $J_r w_0 = r R(r, \mathcal{G}_1) w_0$ into $(0, 1]$ and
$(1, \infty)$. -/
private theorem yosidaId_split_unit {Z U Y : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ctrl : AbstractController Z U Y) {ω0 M0 r : ℝ}
    (hb : ctrl.semigroup.HasGrowthBound ω0 M0) (hr : 2 * (max ω0 0 + 1) ≤ r) (w0 : Z) :
    ctrl.yosidaId r w0 =
      Real.exp (-r) • ctrl.yosidaId r (ctrl.semigroup.realOperator 1 w0) +
        ∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) • ctrl.semigroup.realOperator τ w0 := by
  have hr_pos : 0 < r := by linarith [le_max_right ω0 0]
  have hω_lt : ω0 < ((r : ℂ)).re := by
    simp only [ofReal_re]; linarith [le_max_left ω0 0, le_max_right ω0 0]
  have hres_apply : ∀ w : Z, LinearPMap.resolvent ctrl.generator (r : ℂ) w =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w := fun w ↦ by
    change LinearPMap.resolvent (ctrl.semigroup.complexGenerator ctrl.isComplexLinear)
        (r : ℂ) w = _
    rw [ctrl.semigroup.resolvent_complexGenerator_apply ctrl.isComplexLinear hb hω_lt w]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hexp_c : Complex.exp (-((r : ℂ) * (τ : ℂ))) = (Real.exp (-r * τ) : ℂ) := by
      rw [ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_c, ofReal_smul_eq]
  have hint_Ioi : ∀ w : Z, IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w) (Ioi 0) volume := fun w ↦ by
    have hω_real : ω0 < r := by linarith [le_max_left ω0 0, le_max_right ω0 0]
    simpa only [neg_mul] using ctrl.semigroup.integrableOn_resolvent_integrand hb r hω_real w
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
  have hsplit_res : LinearPMap.resolvent ctrl.generator (r : ℂ) w0 =
      (∫ τ in Ioc 0 1, Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w0) +
        ∫ τ in Ioi 1, Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w0 := by
    rw [hres_apply w0, ← hunion, setIntegral_union hdisj measurableSet_Ioi
      ((hint_Ioi w0).mono_set (by rw [← hunion]; exact subset_union_left))
      ((hint_Ioi w0).mono_set (by rw [← hunion]; exact subset_union_right))]
  have htail_eq : (∫ τ in Ioi 1, Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w0) =
      Real.exp (-r) • LinearPMap.resolvent ctrl.generator (r : ℂ)
        (ctrl.semigroup.realOperator 1 w0) := by
    let g1 : ℝ → Z := Set.indicator (Ioi (1 : ℝ))
      (fun τ ↦ Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w0)
    have h1 : (∫ τ in Ioi 1, Real.exp (-r * τ) • ctrl.semigroup.realOperator τ w0) =
        ∫ u, g1 (u + 1) := by
      rw [← integral_indicator measurableSet_Ioi]
      exact (MeasureTheory.integral_add_right_eq_self g1 1).symm
    have h2 : (fun u : ℝ ↦ g1 (u + 1)) = Set.indicator (Ioi (0 : ℝ))
        (fun u ↦ Real.exp (-r) •
          (Real.exp (-r * u) • ctrl.semigroup.realOperator u
            (ctrl.semigroup.realOperator 1 w0))) := by
      ext u
      by_cases hu : 0 < u
      · have hu1 : 1 < u + 1 := by linarith
        simp only [g1, mem_Ioi, hu, hu1, Set.indicator_of_mem]
        rw [ctrl.semigroup.realOperator_add_apply u 1 hu.le zero_le_one w0, smul_smul,
          ← Real.exp_add]
        congr 2; ring
      · have hu1 : ¬ (1 < u + 1) := by linarith
        simp [g1, mem_Ioi, hu, hu1]
    rw [h1, h2, integral_indicator measurableSet_Ioi, integral_smul, hres_apply]
  simp only [AbstractController.yosidaId_def, smul_apply, ofReal_smul_eq]
  rw [hsplit_res, htail_eq, smul_add, smul_comm r (Real.exp (-r)), ← integral_smul, add_comm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ smul_smul r _ _

/-- Fubini integration-by-parts identity on $(0, 1]$ for a continuous curve $\zeta : \mathbb{R} \to
Z$. -/
private theorem laplace_fubini_on_unit {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ζ : ℝ → Z} (hζ : ContinuousOn ζ (Icc 0 1)) (r : ℝ) :
    ∫ s in Ioc 0 1, (r * Real.exp (-r * s)) • ζ s =
      (r * Real.exp (-r)) • (∫ s in Ioc 0 1, ζ s) +
        ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • (∫ s in Ioc 0 τ, ζ s) := by
  let μ1 : Measure ℝ := volume.restrict (Ioc 0 1)
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  let K0 : ℝ × ℝ → Z := fun p ↦ (r ^ 2 * Real.exp (-r * p.1)) • ζ p.2
  let K2 : ℝ → ℝ → Z := fun τ s ↦ tri.indicator K0 (τ, s)
  have hK0_cont : ContinuousOn K0 (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).continuousOn).smul
      (hζ.comp continuousOn_snd (fun _ hp ↦ hp.2))
  have hK_int : Integrable (Function.uncurry K2) (μ1.prod μ1) := by
    have hprod_sub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hK0_int : Integrable K0 (μ1.prod μ1) := by
      rw [Measure.prod_restrict]
      exact (hK0_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hprod_sub
    exact hK0_int.indicator htri_meas
  have hswap := MeasureTheory.integral_integral_swap (f := K2) hK_int
  have hlhs_eq : (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • (∫ s in Ioc 0 τ, ζ s)) =
      ∫ τ, (∫ s, K2 τ s ∂μ1) ∂μ1 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [← integral_smul]
    have hset : Ioc 0 1 ∩ Iic τ = Ioc 0 τ := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨hs0, _⟩, hsτ⟩ ↦ ⟨hs0, hsτ⟩, fun ⟨hs0, hsτ⟩ ↦ ⟨⟨hs0, hsτ.trans hτ.2⟩, hsτ⟩⟩
    have h_eq : ∀ s : ℝ, K2 τ s = (Iic τ).indicator (fun s ↦ K0 (τ, s)) s := fun _ ↦ rfl
    simp_rw [h_eq]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, hset]
  have hrhs_eq : (∫ s, (∫ τ, K2 τ s ∂μ1) ∂μ1) =
      ∫ s in Ioc 0 1, ((r * Real.exp (-r * s)) • ζ s - (r * Real.exp (-r)) • ζ s) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset : Ioc 0 1 ∩ Ici s = Icc s 1 := by
      ext τ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hτ1⟩, hsτ⟩ ↦ ⟨hsτ, hτ1⟩,
        fun ⟨hsτ, hτ1⟩ ↦ ⟨⟨lt_of_lt_of_le hs.1 hsτ, hτ1⟩, hsτ⟩⟩
    have h_eq : ∀ τ : ℝ, K2 τ s = (Ici s).indicator (fun τ ↦ K0 (τ, s)) τ := fun _ ↦ rfl
    simp_rw [h_eq]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, hset, MeasureTheory.integral_Icc_eq_integral_Ioc]
    dsimp only [K0]
    rw [integral_smul_const, ← intervalIntegral.integral_of_le hs.2]
    have hderiv : ∀ τ ∈ uIcc s 1,
        HasDerivAt (fun x : ℝ ↦ -r * Real.exp (-r * x)) (r ^ 2 * Real.exp (-r * τ)) τ :=
      fun τ _ ↦ by
        have hc := ((Real.hasDerivAt_exp (-r * τ)).comp τ
          ((hasDerivAt_id τ).const_mul (-r))).const_mul (-r)
        exact hc.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable s 1)]
    have hcoef : -r * Real.exp (-r * 1) - -r * Real.exp (-r * s) =
        r * Real.exp (-r * s) - r * Real.exp (-r) := by
      rw [mul_one]; ring
    rw [hcoef, sub_smul]
  have hi1 : IntegrableOn (fun s ↦ (r * Real.exp (-r * s)) • ζ s) (Ioc 0 1) volume :=
    ((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.smul hζ)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun s ↦ (r * Real.exp (-r)) • ζ s) (Ioc 0 1) volume :=
    ((hζ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).smul _
  rw [hlhs_eq, hswap, hrhs_eq, integral_sub hi1 hi2, integral_smul, add_sub_cancel]

/-! ### 2. Proof of Weiss's Regularity Theorem (`[Wei94, Thm. 5.5]`) -/

namespace AdmissibleControllerOutput

variable {Z U Y V : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {ctrl : AbstractController Z U Y} (Q : AdmissibleControllerOutput ctrl V)

/-- Construction of a fast $L^2_{\mathrm{loc}}$-Cauchy Yosida output sequence $Q_{r_k} z(\cdot)$
and its $L^2_{\mathrm{loc}}(0, \infty; V)$ limit $g$ satisfying $Q(\int_{Ioc\ 0\ t} z) =
\int_{Ioc\ 0\ t} g$ for all $t \ge 0$. -/
private theorem exists_yosidaApprox_l2_limit {z0 : Z} {e : ℝ → Y} {z : ℝ → Z}
    (hctrl : ctrl.IsControllerTrajectory z0 e z)
    {ω0 M0 : ℝ} (hb : ctrl.semigroup.HasGrowthBound ω0 M0) :
    ∃ (rSeq : ℕ → ℝ) (g : ℝ → V),
      Tendsto rSeq atTop atTop ∧
      (∀ k : ℕ, 2 * (max ω0 0 + 1) + (k : ℝ) ≤ rSeq k) ∧
      MemL2Loc g ∧
      ∀ {t : ℝ}, 0 ≤ t →
        ∃ hZ : (∫ s in Ioc 0 t, z s) ∈ ctrl.generator.domain,
          ctrl.generator ⟨∫ s in Ioc 0 t, z s, hZ⟩ =
            z t - z0 - ∫ s in Ioc 0 t, ctrl.inputOp (e s) ∧
          Q.obsOp ⟨∫ s in Ioc 0 t, z s, hZ⟩ = ∫ s in Ioc 0 t, g s := by
  have he : MemL2Loc e := hctrl.1
  have hf : MemL2Loc (fun s ↦ ctrl.inputOp (e s)) := he.comp_clm ctrl.inputOp
  have hz_mild : EqOn z (ctrl.mildState z0 e) (Ici 0) :=
    ctrl.eq_mildState_of_isControllerTrajectory hctrl
  let R_base : ℝ := 2 * (max ω0 0 + 1)
  have hdiff_l2 : ∀ (N : ℕ), ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ {r r' : ℝ}, R_base ≤ r → R_base ≤ r' →
        ∫ t in Ioc 0 (N : ℝ), ‖Q.yosidaApprox r (z t) - Q.yosidaApprox r' (z t)‖ ^ 2 ≤
          2 * C_N ^ 2 * ‖(ctrl.yosidaId r - ctrl.yosidaId r') z0‖ ^ 2 +
            2 * (N : ℝ) * C_N ^ 2 *
              ∫ s in Ioc 0 (N : ℝ),
                ‖(ctrl.yosidaId r - ctrl.yosidaId r') (ctrl.inputOp (e s))‖ ^ 2 := by
    intro N
    obtain ⟨C_N, hCN_nn, hCN⟩ := Q.admissible_nat N
    refine ⟨C_N, hCN_nn, fun {r r'} hr hr' ↦ ?_⟩
    obtain ⟨hmem_r, _⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr
    obtain ⟨hmem_r', _⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr'
    let L : Z →L[ℂ] Z := ctrl.yosidaId r - ctrl.yosidaId r'
    let G_L : Z →L[ℂ] Z :=
      (r : ℂ) • (ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) -
        (r' : ℂ) • (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z)
    have hL_dom : ∀ w : Z, L w ∈ ctrl.generator.domain := fun w ↦
      ctrl.generator.domain.sub_mem (ctrl.yosidaId_mem_domain hmem_r w)
        (ctrl.yosidaId_mem_domain hmem_r' w)
    have hGL : ∀ w : Z, ctrl.generator ⟨L w, hL_dom w⟩ = G_L w := fun w ↦ by
      have hsub : (⟨L w, hL_dom w⟩ : ctrl.generator.domain) =
          ⟨ctrl.yosidaId r w, ctrl.yosidaId_mem_domain hmem_r w⟩ -
            ⟨ctrl.yosidaId r' w, ctrl.yosidaId_mem_domain hmem_r' w⟩ := Subtype.ext rfl
      rw [hsub, ctrl.generator.map_sub, ctrl.generator_yosidaId_apply hmem_r w,
        ctrl.generator_yosidaId_apply hmem_r' w]
      rfl
    let QL : Z →L[ℂ] V := Q.yosidaApprox r - Q.yosidaApprox r'
    have hQL : ∀ (t : ℝ) (w : Z), QL (ctrl.semigroup.realOperator t w) =
        Q.classicalOrbit ⟨L w, hL_dom w⟩ t := fun t w ↦ by
      change Q.yosidaApprox r (ctrl.semigroup.realOperator t w) -
          Q.yosidaApprox r' (ctrl.semigroup.realOperator t w) = _
      rw [Q.yosidaApprox_realOperator_eq_classicalOrbit hmem_r t w,
        Q.yosidaApprox_realOperator_eq_classicalOrbit hmem_r' t w]
      dsimp only [classicalOrbit_def]
      rw [← Q.obsOp.map_sub]
      exact congrArg Q.obsOp (Subtype.ext (map_sub (ctrl.semigroup.realOperator t) _ _).symm)
    have hdu := Q.classicalOrbit_duhamel_l2_bound L G_L hL_dom hGL QL hQL N hCN hf
    have horb := hCN ⟨L z0, hL_dom z0⟩
    have hcont_z : ContinuousOn z (Icc 0 (N : ℝ)) := hctrl.2.1.mono Icc_subset_Ici_self
    have hint_lhs : IntegrableOn
        (fun t ↦ ‖Q.yosidaApprox r (z t) - Q.yosidaApprox r' (z t)‖ ^ 2) (Ioc 0 (N : ℝ)) volume :=
      (((QL.continuous.comp_continuousOn hcont_z).norm.pow 2).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_o : IntegrableOn (fun t ↦ 2 * ‖Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t‖ ^ 2)
        (Ioc 0 (N : ℝ)) volume :=
      (((((Q.continuous_classicalOrbit _).norm.pow 2).const_mul 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hint_d : IntegrableOn (fun t ↦ 2 * ‖QL (duhamelIntegral ctrl.semigroup
        (fun s ↦ ctrl.inputOp (e s)) t)‖ ^ 2) (Ioc 0 (N : ℝ)) volume :=
      (((((QL.continuous.comp_continuousOn (duhamelIntegral_continuousOn ctrl.semigroup hf)).mono
        Icc_subset_Ici_self).norm.pow 2).const_mul 2).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_od : IntegrableOn
        (fun t ↦ 2 * ‖Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t‖ ^ 2 +
          2 * ‖QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t)‖ ^ 2)
        (Ioc 0 (N : ℝ)) volume := hint_o.add hint_d
    have hm := integral_mono_ae hint_lhs hint_od (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change ‖QL (z t)‖ ^ 2 ≤
        2 * ‖Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t‖ ^ 2 +
          2 * ‖QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t)‖ ^ 2
      rw [hz_mild ht.1.le, ctrl.mildState_eq_duhamel, map_add, hQL t z0]
      have htri := norm_add_le (Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t)
        (QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t))
      nlinarith [norm_nonneg (Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t +
          QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t)),
        norm_nonneg (Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t),
        norm_nonneg (QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t)),
        sq_nonneg (‖Q.classicalOrbit ⟨L z0, hL_dom z0⟩ t‖ -
          ‖QL (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t)‖)])
    rw [integral_add hint_o hint_d, integral_const_mul, integral_const_mul] at hm
    linarith
  have htendsto_err : ∀ (N : ℕ) (C_N : ℝ),
      Tendsto (fun r : ℝ ↦
        2 * C_N ^ 2 * ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0‖ ^ 2 +
          2 * (N : ℝ) * C_N ^ 2 *
            ∫ s in Ioc 0 (N : ℝ),
              ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2)
        atTop (nhds 0) := by
    intro N C_N
    have ht0 : Tendsto (fun r : ℝ ↦
        2 * C_N ^ 2 * ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0‖ ^ 2)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ ‖ctrl.yosidaId r z0 - z0‖ ^ 2) atTop (nhds 0) := by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (ctrl.tendsto_yosidaId z0)).pow 2)
      simpa using h1.const_mul (2 * C_N ^ 2)
    have ht_int : Tendsto (fun r : ℝ ↦
        ∫ s in Ioc 0 (N : ℝ),
          ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2)
        atTop (nhds 0) := by
      have hdct :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (F := fun r s ↦
            ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2)
          (bound := fun s ↦ (2 * M0 + 1) ^ 2 * ‖ctrl.inputOp (e s)‖ ^ 2)
          (Eventually.of_forall fun r ↦
            ((((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z).continuous.comp_aestronglyMeasurable
              hf.1).norm.pow 2).mono_set Ioc_subset_Ioi_self))
          (by
            filter_upwards [eventually_ge_atTop R_base] with r hr
            obtain ⟨_, hJ_le⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr
            filter_upwards with s
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hop : ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ≤
                (2 * M0 + 1) * ‖ctrl.inputOp (e s)‖ := by
              calc ‖ctrl.yosidaId r (ctrl.inputOp (e s)) - ctrl.inputOp (e s)‖
                  ≤ ‖ctrl.yosidaId r (ctrl.inputOp (e s))‖ + ‖ctrl.inputOp (e s)‖ :=
                    norm_sub_le _ _
                _ ≤ ‖ctrl.yosidaId r‖ * ‖ctrl.inputOp (e s)‖ + ‖ctrl.inputOp (e s)‖ :=
                    add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
                _ ≤ (2 * M0 + 1) * ‖ctrl.inputOp (e s)‖ := by
                    nlinarith [norm_nonneg (ctrl.inputOp (e s))]
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2)
          ((hf.integrableOn_norm_sq (Nat.cast_nonneg N)).const_mul ((2 * M0 + 1) ^ 2))
          (Eventually.of_forall fun s ↦ by
            simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
              (ctrl.tendsto_yosidaId (ctrl.inputOp (e s)))).pow 2))
      rwa [integral_zero] at hdct
    simpa using ht0.add (ht_int.const_mul (2 * (N : ℝ) * C_N ^ 2))
  have hex_rad : ∀ k : ℕ, ∃ rk : ℝ, R_base + (k : ℝ) ≤ rk ∧
      ∀ {r r' : ℝ}, rk ≤ r → rk ≤ r' →
        ∫ t in Ioc 0 ((k + 1 : ℕ) : ℝ),
          ‖Q.yosidaApprox r (z t) - Q.yosidaApprox r' (z t)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    obtain ⟨Ck, _, hCk_diff⟩ := hdiff_l2 (k + 1)
    let err_k : ℝ → ℝ := fun r ↦
      2 * Ck ^ 2 * ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0‖ ^ 2 +
        2 * ((k + 1 : ℕ) : ℝ) * Ck ^ 2 *
          ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ),
            ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2
    obtain ⟨Rk, hRk⟩ := Filter.mem_atTop_sets.mp ((htendsto_err (k + 1) Ck).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1))))
    let rk : ℝ := max Rk (R_base + (k : ℝ))
    refine ⟨rk, le_max_right _ _, fun {r r'} hr hr' ↦ ?_⟩
    have hrk_base : R_base ≤ rk :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_max_right Rk _)
    have hr_err : err_k r ≤ (1 / 4 : ℝ) ^ (k + 1) := (hRk r ((le_max_left _ _).trans hr)).le
    have hr'_err : err_k r' ≤ (1 / 4 : ℝ) ^ (k + 1) := (hRk r' ((le_max_left _ _).trans hr')).le
    have hd_z0 : ‖(ctrl.yosidaId r - ctrl.yosidaId r') z0‖ ^ 2 ≤
        2 * ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0‖ ^ 2 +
          2 * ‖(ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0‖ ^ 2 := by
      have hsplit : (ctrl.yosidaId r - ctrl.yosidaId r') z0 =
          (ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0 -
            (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0 := by
        simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
      rw [hsplit]
      have htri := norm_sub_le ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0)
        ((ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0)
      nlinarith [norm_nonneg ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0 -
          (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0),
        norm_nonneg ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0),
        norm_nonneg ((ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0),
        sq_nonneg (‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) z0‖ -
          ‖(ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) z0‖)]
    have hd_int : (∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ),
          ‖(ctrl.yosidaId r - ctrl.yosidaId r') (ctrl.inputOp (e s))‖ ^ 2) ≤
        2 * (∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ),
          ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2) +
          2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ),
            ‖(ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2 := by
      have hi1 :=
        ((hf.comp_clm (ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z)).integrableOn_norm_sq
          (Nat.cast_nonneg (k + 1))).const_mul 2
      have hi2 :=
        ((hf.comp_clm (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z)).integrableOn_norm_sq
          (Nat.cast_nonneg (k + 1))).const_mul 2
      have hi12 : IntegrableOn
          (fun s ↦ 2 * ‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2 +
            2 * ‖(ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ ^ 2)
          (Ioc 0 ((k + 1 : ℕ) : ℝ)) volume := hi1.add hi2
      have hm := integral_mono_ae
        ((hf.comp_clm (ctrl.yosidaId r - ctrl.yosidaId r')).integrableOn_norm_sq
          (Nat.cast_nonneg (k + 1)))
        hi12 (Eventually.of_forall fun s ↦ by
          dsimp only
          have hsplit : (ctrl.yosidaId r - ctrl.yosidaId r') (ctrl.inputOp (e s)) =
              (ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s)) -
                (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s)) := by
            simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
          rw [hsplit]
          have htri := norm_sub_le
            ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s)))
            ((ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s)))
          nlinarith [norm_nonneg
              ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s)) -
                (ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))),
            norm_nonneg ((ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))),
            norm_nonneg ((ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))),
            sq_nonneg (‖(ctrl.yosidaId r - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖ -
              ‖(ctrl.yosidaId r' - ContinuousLinearMap.id ℂ Z) (ctrl.inputOp (e s))‖)])
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hm
      exact hm
    have h1 := hCk_diff (hrk_base.trans hr) (hrk_base.trans hr')
    have h2 : 2 * Ck ^ 2 * ‖(ctrl.yosidaId r - ctrl.yosidaId r') z0‖ ^ 2 +
        2 * ((k + 1 : ℕ) : ℝ) * Ck ^ 2 *
          ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ),
            ‖(ctrl.yosidaId r - ctrl.yosidaId r') (ctrl.inputOp (e s))‖ ^ 2 ≤
        2 * err_k r + 2 * err_k r' := by
      dsimp [err_k]
      nlinarith [mul_le_mul_of_nonneg_left hd_z0 (by positivity : 0 ≤ 2 * Ck ^ 2),
        mul_le_mul_of_nonneg_left hd_int (by positivity : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) * Ck ^ 2)]
    have hpow : 4 * (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) ^ k := by rw [pow_succ]; ring
    linarith
  obtain ⟨rSeq, hrSeq_atTop, hrSeq_base, hrSeq_cauchy⟩ :
      ∃ rSeq : ℕ → ℝ, Tendsto rSeq atTop atTop ∧
        (∀ k : ℕ, R_base + (k : ℝ) ≤ rSeq k) ∧
        ∀ {k m : ℕ}, k ≤ m →
          ∫ t in Ioc 0 ((k + 1 : ℕ) : ℝ),
            ‖Q.yosidaApprox (rSeq m) (z t) - Q.yosidaApprox (rSeq k) (z t)‖ ^ 2 ≤
            (1 / 4 : ℝ) ^ k := by
    choose rk_raw hrk_raw_ge hrk_raw_bound using hex_rad
    let rSeq0 : ℕ → ℝ := Nat.rec (rk_raw 0) (fun k prev ↦ max (prev + 1) (rk_raw (k + 1)))
    have hrSeq_ge_raw : ∀ k : ℕ, rk_raw k ≤ rSeq0 k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have hrSeq_mono : Monotone rSeq0 := monotone_nat_of_le_succ fun k ↦
      (lt_add_one (rSeq0 k)).le.trans (le_max_left _ _)
    have hrSeq_b : ∀ k : ℕ, R_base + (k : ℝ) ≤ rSeq0 k := fun k ↦
      (hrk_raw_ge k).trans (hrSeq_ge_raw k)
    refine ⟨rSeq0, tendsto_atTop_mono hrSeq_b
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop), hrSeq_b, fun {k m} hkm ↦
      hrk_raw_bound k ((hrSeq_ge_raw k).trans (hrSeq_mono hkm)) (hrSeq_ge_raw k)⟩
  let diffSeq : ℕ → ℝ → V := fun k t ↦
    Q.yosidaApprox (rSeq (k + 1)) (z t) - Q.yosidaApprox (rSeq k) (z t)
  let g : ℝ → V := fun t ↦
    if 0 < t then Q.yosidaApprox (rSeq 0) (z t) + ∑' k : ℕ, diffSeq k t else 0
  have hdiff_cont : ∀ k : ℕ, ContinuousOn (diffSeq k) (Ici 0) := fun k ↦
    ((Q.yosidaApprox (rSeq (k + 1)) - Q.yosidaApprox (rSeq k)).continuous.comp_continuousOn
      hctrl.2.1)
  have hae_summable_N : ∀ N : ℕ,
      ∀ᵐ t ∂(volume.restrict (Ioc 0 ((N + 1 : ℕ) : ℝ))),
        Summable (fun k : ℕ ↦ ‖diffSeq k t‖) := by
    intro N
    let μN := volume.restrict (Ioc 0 ((N + 1 : ℕ) : ℝ))
    let tail_en : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
      ENNReal.ofReal (if k < N then 0 else ‖diffSeq k t‖)
    have hmeas_k : ∀ k : ℕ, AEMeasurable (tail_en k) μN := fun k ↦ by
      by_cases hk : k < N
      · simp [tail_en, hk, aemeasurable_const]
      · simp only [tail_en, hk, ↓reduceIte]
        have hint_k : Integrable (fun t ↦ ‖diffSeq k t‖) μN :=
          (((hdiff_cont k).mono (Icc_subset_Ici_self : Icc 0 ((N + 1 : ℕ) : ℝ) ⊆ Ici 0)
            ).norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        exact hint_k.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlint_le : ∀ k : ℕ,
        ∫⁻ t, tail_en k t ∂μN ≤
          ENNReal.ofReal (Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
      intro k
      by_cases hk : k < N
      · simp [tail_en, hk]
      · have hNk : N ≤ k := not_lt.mp hk
        have hsimpl : tail_en k = fun t ↦ ENNReal.ofReal ‖diffSeq k t‖ := by
          ext t; simp [tail_en, hk]
        have hint_d : Integrable (fun t ↦ ‖diffSeq k t‖) μN :=
          ((((hdiff_cont k).mono (Icc_subset_Ici_self : Icc 0 ((N + 1 : ℕ) : ℝ) ⊆ Ici 0)
            ).norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        have hint_d2 : Integrable (fun t ↦ ‖diffSeq k t‖ ^ 2) μN :=
          (((((hdiff_cont k).mono (Icc_subset_Ici_self : Icc 0 ((N + 1 : ℕ) : ℝ) ⊆ Ici 0)
            ).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        rw [hsimpl, ← ofReal_integral_eq_lintegral_ofReal hint_d
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs := sq_integral_mul_le μN (a := fun _ ↦ (1 : ℝ)) (b := fun t ↦ ‖diffSeq k t‖)
          aestronglyMeasurable_const hint_d.aestronglyMeasurable
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_d2
        simp only [one_mul, one_pow] at hcs
        have hconst : (∫ _ in Ioc 0 ((N + 1 : ℕ) : ℝ), (1 : ℝ)) = ((N + 1 : ℕ) : ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (Nat.cast_nonneg (N + 1)), smul_eq_mul, mul_one]
        rw [hconst] at hcs
        have hmono_int : (∫ t in Ioc 0 ((N + 1 : ℕ) : ℝ), ‖diffSeq k t‖ ^ 2) ≤
            ∫ t in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖diffSeq k t‖ ^ 2 :=
          setIntegral_mono_set
            (((((hdiff_cont k).mono (Icc_subset_Ici_self : Icc 0 ((k + 1 : ℕ) : ℝ) ⊆ Ici 0)
              ).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ ht ↦
              ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.succ_le_succ hNk)⟩)
        have hsub_int : (∫ t in Ioc 0 ((N + 1 : ℕ) : ℝ), ‖diffSeq k t‖ ^ 2) ≤ (1 / 4 : ℝ) ^ k :=
          hmono_int.trans (hrSeq_cauchy (Nat.le_succ k))
        have hsq_rhs : (Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 =
            ((N + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (N + 1)), ← pow_mul, mul_comm k 2, pow_mul]
          norm_num
        have hsq_tot : (∫ t, ‖diffSeq k t‖ ∂μN) ^ 2 ≤
            (Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [hsq_rhs]
          exact hcs.trans (mul_le_mul_of_nonneg_left hsub_int (Nat.cast_nonneg (N + 1)))
        have hrhs_nn : 0 ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
        have hint_nn : 0 ≤ ∫ t, ‖diffSeq k t‖ ∂μN :=
          integral_nonneg (f := fun t ↦ ‖diffSeq k t‖) (fun t ↦ norm_nonneg (diffSeq k t))
        nlinarith
    have htsum_lt : (∫⁻ t, (∑' k : ℕ, tail_en k t) ∂μN) < ⊤ := by
      rw [lintegral_tsum hmeas_k]
      have hgeom : Summable (fun k : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc (∑' k : ℕ, ∫⁻ t, tail_en k t ∂μN)
          ≤ ∑' k : ℕ, ENNReal.ofReal (Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
            tsum_le_tsum hlint_le
        _ = ENNReal.ofReal (∑' k : ℕ, Real.sqrt ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top' (AEMeasurable.tsum hmeas_k) htsum_lt.ne
    filter_upwards [hae_fin] with t ht_fin
    have htail_sum : Summable (fun k : ℕ ↦ if k < N then (0 : ℝ) else ‖diffSeq k t‖) := by
      refine summable_of_sum_range_le (c := (∑' k : ℕ, tail_en k t).toReal)
        (fun k ↦ by split_ifs <;> positivity)
        (fun M ↦ ?_)
      have hle_tsum : (∑ k ∈ Finset.range M, tail_en k t) ≤ ∑' k : ℕ, tail_en k t :=
        sum_le_tsum (Finset.range M)
      have hofReal : ENNReal.ofReal
            (∑ k ∈ Finset.range M, if k < N then (0 : ℝ) else ‖diffSeq k t‖) =
          ∑ k ∈ Finset.range M, tail_en k t :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity
      rw [← hofReal] at hle_tsum
      exact (ENNReal.ofReal_le_iff_le_toReal ht_fin.ne).mp hle_tsum
    exact (summable_nat_add_iff N).mp (htail_sum.comp_injective (add_left_injective N) |>.congr
      fun m ↦ by simp)
  have hae_tendsto_g : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun K : ℕ ↦ Q.yosidaApprox (rSeq K) (z t)) atTop (nhds (g t)) := by
    have hall : ∀ᵐ t ∂volume, ∀ N : ℕ, t ∈ Ioc 0 ((N + 1 : ℕ) : ℝ) →
        Summable (fun k : ℕ ↦ ‖diffSeq k t‖) :=
      ae_all_iff.mpr fun N ↦ ae_imp_of_ae_restrict (hae_summable_N N)
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem measurableSet_Ioi] with t ht_all ht_pos
    have hsum_norm : Summable (fun k : ℕ ↦ ‖diffSeq k t‖) :=
      ht_all ⌊t⌋₊ ⟨ht_pos, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
    have hhas : HasSum (fun k : ℕ ↦ diffSeq k t) (∑' k : ℕ, diffSeq k t) :=
      hsum_norm.of_norm.hasSum
    have hpart := hhas.tendsto_sum_nat.const_add (Q.yosidaApprox (rSeq 0) (z t))
    have ht0_gt : 0 < t := ht_pos
    have hgt : g t = Q.yosidaApprox (rSeq 0) (z t) + ∑' k : ℕ, diffSeq k t := by
      simp [g, ht0_gt]
    rw [hgt]
    refine hpart.congr fun K ↦ ?_
    rw [Finset.sum_range_sub (fun k ↦ Q.yosidaApprox (rSeq k) (z t)) K]
    abel
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun K ↦ ((Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn
        (hctrl.2.1.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      hae_tendsto_g
  have hg_l2_err : ∀ (N K : ℕ), N ≤ K →
      IntegrableOn (fun t ↦ ‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2)
        (Ioc 0 ((N + 1 : ℕ) : ℝ)) volume ∧
      ∫ t in Ioc 0 ((N + 1 : ℕ) : ℝ), ‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2 ≤
        (1 / 4 : ℝ) ^ K := by
    intro N K hNK
    let μN := volume.restrict (Ioc 0 ((N + 1 : ℕ) : ℝ))
    let fn : ℕ → ℝ → ℝ≥0∞ := fun M t ↦
      ENNReal.ofReal (‖Q.yosidaApprox (rSeq (M + K)) (z t) -
        Q.yosidaApprox (rSeq K) (z t)‖ ^ 2)
    have hfn_meas : ∀ M : ℕ, AEMeasurable (fn M) μN := fun M ↦ by
      have hint_M : Integrable (fun t ↦
          ‖Q.yosidaApprox (rSeq (M + K)) (z t) - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) μN :=
        (((((Q.yosidaApprox (rSeq (M + K)) - Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn
          (hctrl.2.1.mono (Icc_subset_Ici_self : Icc 0 ((N + 1 : ℕ) : ℝ) ⊆ Ici 0)
            )).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      exact hint_M.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hfn_lint : ∀ M : ℕ, ∫⁻ t, fn M t ∂μN ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ K) := fun M ↦ by
      have hint_M : Integrable (fun t ↦
          ‖Q.yosidaApprox (rSeq (M + K)) (z t) - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) μN :=
        (((((Q.yosidaApprox (rSeq (M + K)) - Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn
          (hctrl.2.1.mono (Icc_subset_Ici_self : Icc 0 ((N + 1 : ℕ) : ℝ) ⊆ Ici 0)
            )).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_M (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmono_M : (∫ t in Ioc 0 ((N + 1 : ℕ) : ℝ),
            ‖Q.yosidaApprox (rSeq (M + K)) (z t) - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) ≤
          ∫ t in Ioc 0 ((K + 1 : ℕ) : ℝ),
            ‖Q.yosidaApprox (rSeq (M + K)) (z t) - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2 :=
        setIntegral_mono_set
          (((((Q.yosidaApprox (rSeq (M + K)) -
            Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn
            (hctrl.2.1.mono (Icc_subset_Ici_self : Icc 0 ((K + 1 : ℕ) : ℝ) ⊆ Ici 0)
              )).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ ht ↦
            ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.succ_le_succ hNK)⟩)
      exact hmono_M.trans (hrSeq_cauchy (Nat.le_add_left K M))
    have hfatou := MeasureTheory.lintegral_liminf_le' (u := atTop) hfn_meas
    have hliminf_le : liminf (fun M ↦ ∫⁻ t, fn M t ∂μN) atTop ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ K) :=
      liminf_le_of_frequently_le' (Eventually.of_forall hfn_lint).frequently
    have hae_lim : ∀ᵐ t ∂μN,
        ENNReal.ofReal (‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) =
          liminf (fun M ↦ fn M t) atTop := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) ⊆ Ioi 0) hae_tendsto_g] with t ht_lim
      have hshift : Tendsto (fun M : ℕ ↦ Q.yosidaApprox (rSeq (M + K)) (z t)) atTop (nhds (g t)) :=
        ht_lim.comp (tendsto_add_atTop_nat K)
      have hnorm : Tendsto (fun M : ℕ ↦ fn M t) atTop
          (nhds (ENNReal.ofReal (‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((hshift.sub_const (Q.yosidaApprox (rSeq K) (z t))).norm).pow 2)
      exact hnorm.liminf_eq.symm
    have hlint_err : (∫⁻ t, ENNReal.ofReal (‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) ∂μN) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ K) :=
      (lintegral_congr_ae hae_lim).le.trans (hfatou.trans hliminf_le)
    have herr_aesm : AEStronglyMeasurable
        (fun t ↦ ‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) μN :=
      (((hg_aesm.mono_set Ioc_subset_Ioi_self).sub
        ((((Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn
          (hctrl.2.1.mono Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Icc).mono_set Ioc_subset_Icc_self)).norm).pow 2
    have herr_int : Integrable (fun t ↦ ‖g t - Q.yosidaApprox (rSeq K) (z t)‖ ^ 2) μN := by
      refine ⟨herr_aesm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hlint_err.trans_lt ENNReal.ofReal_lt_top
    refine ⟨herr_int, ?_⟩
    have hofReal := ofReal_integral_eq_lintegral_ofReal herr_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hofReal.le.trans hlint_err)
  have hg_l2 : MemL2Loc g := by
    refine ⟨hg_aesm, fun T hT ↦ ?_⟩
    let N : ℕ := ⌊T⌋₊
    obtain ⟨herr_int, _⟩ := hg_l2_err N N le_rfl
    have hbase_int : IntegrableOn
        (fun t ↦ ‖Q.yosidaApprox (rSeq N) (z t)‖ ^ 2) (Ioc 0 ((N + 1 : ℕ) : ℝ)) volume :=
      ((((Q.yosidaApprox (rSeq N)).continuous.comp_continuousOn
        (hctrl.2.1.mono Icc_subset_Ici_self)).norm.pow 2).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hg_N : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Ioc 0 ((N + 1 : ℕ) : ℝ)) volume := by
      refine ((herr_int.const_mul 2).add (hbase_int.const_mul 2)).mono'
        ((hg_aesm.mono_set Ioc_subset_Ioi_self).norm.pow 2) ?_
      filter_upwards with t
      dsimp only [Pi.pow_apply, Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_add_le (g t - Q.yosidaApprox (rSeq N) (z t))
        (Q.yosidaApprox (rSeq N) (z t))
      rw [sub_add_cancel] at htri
      nlinarith [norm_nonneg (g t), norm_nonneg (g t - Q.yosidaApprox (rSeq N) (z t)),
        norm_nonneg (Q.yosidaApprox (rSeq N) (z t)),
        sq_nonneg (‖g t - Q.yosidaApprox (rSeq N) (z t)‖ - ‖Q.yosidaApprox (rSeq N) (z t)‖)]
    exact hg_N.mono_set (Ioc_subset_Ioc_right (by push_cast; exact (Nat.lt_floor_add_one T).le))
  refine ⟨rSeq, g, hrSeq_atTop, hrSeq_base, hg_l2, fun {t} ht ↦ ?_⟩
  obtain ⟨hZ, hgenZ⟩ := integral_mem_domain_of_weak (z0 := z0) ctrl.semigroup ctrl.isComplexLinear
    hctrl.2.1 hf (fun s psi hs ↦ hctrl.2.2.2 s psi hs) ht
  refine ⟨hZ, hgenZ, ?_⟩
  have hlim_lhs : Tendsto (fun K : ℕ ↦ Q.yosidaApprox (rSeq K) (∫ s in Ioc 0 t, z s))
      atTop (nhds (Q.obsOp ⟨∫ s in Ioc 0 t, z s, hZ⟩)) :=
    (Q.tendsto_yosidaApprox_on_domain ⟨∫ s in Ioc 0 t, z s, hZ⟩).comp hrSeq_atTop
  have hint_zt : IntegrableOn z (Ioc 0 t) volume :=
    ((hctrl.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hlim_rhs : Tendsto (fun K : ℕ ↦ Q.yosidaApprox (rSeq K) (∫ s in Ioc 0 t, z s))
      atTop (nhds (∫ s in Ioc 0 t, g s)) := by
    let N : ℕ := ⌊t⌋₊
    have ht_le_N1 : t ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgeom0 : Tendsto (fun K : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ K) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          ((N + 1 : ℕ) : ℝ)
    filter_upwards [eventually_ge_atTop N,
      (Metric.tendsto_nhds.mp hgeom0) (ε ^ 2) (by positivity)] with K hNK hK_lt
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hK_lt
    have hi_Qr : IntegrableOn (fun s ↦ Q.yosidaApprox (rSeq K) (z s)) (Ioc 0 t) volume :=
      (Q.yosidaApprox (rSeq K)).integrable_comp hint_zt
    rw [dist_eq_norm, ← (Q.yosidaApprox (rSeq K)).integral_comp_comm hint_zt,
      ← integral_sub hi_Qr (hg_l2.integrableOn ht)]
    obtain ⟨herr_int, herr_b⟩ := hg_l2_err N K hNK
    have herr_rev : IntegrableOn (fun s ↦ ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2)
        (Ioc 0 ((N + 1 : ℕ) : ℝ)) volume :=
      herr_int.congr_fun (fun s _ ↦ by dsimp only; rw [norm_sub_rev]) measurableSet_Ioc
    have herr_t : IntegrableOn (fun s ↦ ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2)
        (Ioc 0 t) volume :=
      herr_rev.mono_set (Ioc_subset_Ioc_right ht_le_N1)
    have hcs := sq_integral_mul_le (volume.restrict (Ioc 0 t))
      (a := fun _ ↦ (1 : ℝ)) (b := fun s ↦ ‖Q.yosidaApprox (rSeq K) (z s) - g s‖)
      aestronglyMeasurable_const
      ((hi_Qr.sub (hg_l2.integrableOn ht)).aestronglyMeasurable.norm)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) herr_t
    simp only [one_mul, one_pow] at hcs
    have hconst : (∫ _ in Ioc 0 t, (1 : ℝ)) = t := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht, smul_eq_mul, mul_one]
    rw [hconst] at hcs
    have hmono : (∫ s in Ioc 0 t, ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2) ≤
        (1 / 4 : ℝ) ^ K := by
      have hm : (∫ s in Ioc 0 t, ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2) ≤
          ∫ s in Ioc 0 ((N + 1 : ℕ) : ℝ), ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2 :=
        setIntegral_mono_set herr_rev
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans ht_le_N1⟩)
      have hrev : (∫ s in Ioc 0 ((N + 1 : ℕ) : ℝ),
          ‖Q.yosidaApprox (rSeq K) (z s) - g s‖ ^ 2) =
          ∫ s in Ioc 0 ((N + 1 : ℕ) : ℝ), ‖g s - Q.yosidaApprox (rSeq K) (z s)‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [norm_sub_rev]
      exact hm.trans (hrev.le.trans herr_b)
    have hsq_lt : ‖∫ s in Ioc 0 t, (Q.yosidaApprox (rSeq K) (z s) - g s)‖ ^ 2 < ε ^ 2 := by
      calc ‖∫ s in Ioc 0 t, (Q.yosidaApprox (rSeq K) (z s) - g s)‖ ^ 2
          ≤ (∫ s in Ioc 0 t, ‖Q.yosidaApprox (rSeq K) (z s) - g s‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
        _ ≤ t * (1 / 4 : ℝ) ^ K := hcs.trans (mul_le_mul_of_nonneg_left hmono ht)
        _ ≤ ((N + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right ht_le_N1 (by positivity)
        _ < ε ^ 2 := hK_lt
    nlinarith [norm_nonneg (∫ s in Ioc 0 t, (Q.yosidaApprox (rSeq K) (z s) - g s))]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Weiss's Regularity Theorem with Integrated Output Identity (`[Wei94, Thm. 5.5]`,
`[TW09, Thm. 4.5.2]`)**: for any admissible output operator $Q \in \mathcal{L}(D(\mathcal{G}_1), V)$
of $\mathcal{T}_1(t)$ and any mild controller trajectory $z$ of $\dot{z} = \mathcal{G}_1 z +
\mathcal{G}_2 e$ driven by $e \in L^2_{\mathrm{loc}}(0, \infty; Y)$, there exists $v \in
L^2_{\mathrm{loc}}(0, \infty; V)$ such that $z(t) \in D(Q_\Lambda)$ with $v(t) = Q_\Lambda z(t)$
for a.e. $t > 0$, and for every $t \ge 0$, $\int_{Ioc\ 0\ t} z(s)\,ds \in D(\mathcal{G}_1)$ with
$Q(\int_{Ioc\ 0\ t} z(s)\,ds) = \int_{Ioc\ 0\ t} v(s)\,ds$. -/
theorem trajectory_obs_regular_with_integral {z0 : Z} {e : ℝ → Y} {z : ℝ → Z}
    (hctrl : ctrl.IsControllerTrajectory z0 e z) :
    ∃ v : ℝ → V, MemL2Loc v ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hz : z t ∈ Q.obsLambda.domain, v t = Q.obsLambda ⟨z t, hz⟩) ∧
      ∀ {t : ℝ}, 0 ≤ t →
        ∃ hZ : (∫ s in Ioc 0 t, z s) ∈ ctrl.generator.domain,
          ctrl.generator ⟨∫ s in Ioc 0 t, z s, hZ⟩ =
            z t - z0 - ∫ s in Ioc 0 t, ctrl.inputOp (e s) ∧
          Q.obsOp ⟨∫ s in Ioc 0 t, z s, hZ⟩ = ∫ s in Ioc 0 t, v s := by
  have he : MemL2Loc e := hctrl.1
  have hf : MemL2Loc (fun s ↦ ctrl.inputOp (e s)) := he.comp_clm ctrl.inputOp
  have hz_mild : EqOn z (ctrl.mildState z0 e) (Ici 0) :=
    ctrl.eq_mildState_of_isControllerTrajectory hctrl
  obtain ⟨ω0, M0, hb⟩ := ctrl.semigroup.existsGrowthBound
  obtain ⟨C_adm, _, hadm1⟩ := Q.admissible_unit
  obtain ⟨C_gr, hCgr_nn, hgr⟩ := Q.graph_bound
  let R_base : ℝ := 2 * (max ω0 0 + 1)
  obtain ⟨rSeq, g, hrSeq_atTop, hrSeq_base, hg_l2, hZ_dom_eq⟩ :=
    Q.exists_yosidaApprox_l2_limit hctrl hb
  refine ⟨g, hg_l2, ?_, hZ_dom_eq⟩
  have hae_ldt : ∀ᵐ t0 ∂volume, ∀ N : ℕ,
      t0 ∈ uIcc (0 : ℝ) ((N + 2 : ℕ) : ℝ) →
        ∀ c ∈ uIcc (0 : ℝ) ((N + 2 : ℕ) : ℝ),
          HasDerivAt (fun x ↦ ∫ s in c..x, g s) (g t0) t0 :=
    ae_all_iff.mpr fun N ↦ IntervalIntegrable.ae_hasDerivAt_integral
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg (N + 2))).mpr
        (hg_l2.integrableOn (Nat.cast_nonneg (N + 2))))
  filter_upwards [ae_restrict_of_ae hae_ldt, ae_restrict_mem measurableSet_Ioi]
    with t0 ht0_ldt ht0_mem
  have ht0_pos : 0 < t0 := ht0_mem
  have ht0_deriv : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t0) t0 := by
    let N : ℕ := ⌊t0⌋₊
    have hmem_t0 : t0 ∈ uIcc (0 : ℝ) ((N + 2 : ℕ) : ℝ) := by
      rw [uIcc_of_le (Nat.cast_nonneg (N + 2))]
      exact ⟨ht0_pos.le, by push_cast; linarith [Nat.lt_floor_add_one t0]⟩
    have hmem_0 : (0 : ℝ) ∈ uIcc (0 : ℝ) ((N + 2 : ℕ) : ℝ) := by
      rw [uIcc_of_le (Nat.cast_nonneg (N + 2))]
      exact ⟨le_rfl, Nat.cast_nonneg (N + 2)⟩
    exact ht0_ldt N hmem_t0 0 hmem_0
  let W : ℝ → Z := fun τ ↦ ∫ s in Ioc 0 τ, z (t0 + s)
  let Fg : ℝ → V := fun τ ↦ (∫ s in (0 : ℝ)..(t0 + τ), g s) - ∫ s in (0 : ℝ)..t0, g s
  have hFg_cont : ContinuousOn Fg (Icc 0 1) := by
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc t0 (t0 + 1)) := by
      have hi_on : IntegrableOn g (uIcc t0 (t0 + 1)) volume := by
        rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
        exact (hg_l2.integrableOn (by linarith : 0 ≤ t0 + 1)).mono_set
          (Ioc_subset_Ioc ht0_pos.le le_rfl)
      have hc : ContinuousOn (fun x : ℝ ↦ (∫ s in (0 : ℝ)..t0, g s) + ∫ s in t0..x, g s)
          (Icc t0 (t0 + 1)) :=
        continuousOn_const.add
          (by
            rw [← uIcc_of_le (by linarith : t0 ≤ t0 + 1)]
            exact intervalIntegral.continuousOn_primitive_interval hi_on)
      refine hc.congr fun x hx ↦ ?_
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_pos.le).mpr
          (hg_l2.integrableOn ht0_pos.le))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
          ((hg_l2.integrableOn (by linarith [hx.1])).mono_set
            (Ioc_subset_Ioc ht0_pos.le le_rfl)))).symm
    have ht0_shift : Continuous fun τ : ℝ ↦ t0 + τ := continuous_const.add continuous_id
    exact (hprim.comp ht0_shift.continuousOn
      (fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).sub continuousOn_const
  have hFg0 : Fg 0 = 0 := by dsimp [Fg]; rw [add_zero, sub_self]
  have hFg_deriv : HasDerivWithinAt Fg (g t0) (Ioi 0) 0 := by
    have hd : HasDerivAt Fg (g t0) 0 := by
      have ht0_eq : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t0) (t0 + 0) := by
        simpa only [add_zero] using ht0_deriv
      have h_in : HasDerivAt (fun x : ℝ ↦ t0 + x) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) t0).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
      have hsub := (ht0_eq.scomp (0 : ℝ) h_in).sub_const (∫ s in (0 : ℝ)..t0, g s)
      rw [one_smul] at hsub
      exact hsub
    exact hd.hasDerivWithinAt
  have hW_props : ∀ {τ : ℝ} (hτ : 0 ≤ τ),
      ∃ hW : W τ ∈ ctrl.generator.domain,
        ctrl.generator ⟨W τ, hW⟩ =
          z (t0 + τ) - z t0 - ∫ s in Ioc 0 τ, ctrl.inputOp (e (s + t0)) ∧
        Q.obsOp ⟨W τ, hW⟩ = Fg τ := by
    intro τ hτ
    obtain ⟨hZ1, hgen1, hQ1⟩ := hZ_dom_eq (add_nonneg ht0_pos.le hτ)
    obtain ⟨hZ0, hgen0, hQ0⟩ := hZ_dom_eq ht0_pos.le
    have hW_sub : W τ = (∫ s in Ioc 0 (t0 + τ), z s) - ∫ s in Ioc 0 t0, z s := by
      have hi1 : IntervalIntegrable z volume 0 t0 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_pos.le).mpr
          (((hctrl.2.1.mono (Icc_subset_Ici_self : Icc 0 t0 ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self)
      have hi2 : IntervalIntegrable z volume t0 (t0 + τ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (((hctrl.2.1.mono (Icc_subset_Ici_self : Icc 0 (t0 + τ) ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht0_pos.le le_rfl)))
      rw [← intervalIntegral.integral_of_le (add_nonneg ht0_pos.le hτ),
        ← intervalIntegral.integral_of_le ht0_pos.le,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      have hsh := intervalIntegral.integral_comp_add_right z t0 (a := 0) (b := τ)
      have hcomm_z : (fun s ↦ z (s + t0)) = fun s ↦ z (t0 + s) := funext fun s ↦ by rw [add_comm]
      rw [zero_add, add_comm τ t0, hcomm_z] at hsh
      rw [← hsh, intervalIntegral.integral_of_le hτ]
    have hW_mem : W τ ∈ ctrl.generator.domain := by
      rw [hW_sub]; exact ctrl.generator.domain.sub_mem hZ1 hZ0
    refine ⟨hW_mem, ?_, ?_⟩
    · have hsub_dom : (⟨W τ, hW_mem⟩ : ctrl.generator.domain) =
          ⟨∫ s in Ioc 0 (t0 + τ), z s, hZ1⟩ - ⟨∫ s in Ioc 0 t0, z s, hZ0⟩ := Subtype.ext hW_sub
      rw [hsub_dom, ctrl.generator.map_sub, hgen1, hgen0]
      have hf_sub : (∫ s in Ioc 0 (t0 + τ), ctrl.inputOp (e s)) -
            (∫ s in Ioc 0 t0, ctrl.inputOp (e s)) =
          ∫ s in Ioc 0 τ, ctrl.inputOp (e (s + t0)) := by
        rw [← intervalIntegral.integral_of_le (add_nonneg ht0_pos.le hτ),
          ← intervalIntegral.integral_of_le ht0_pos.le,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_pos.le).mpr
              (hf.integrableOn ht0_pos.le))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
              ((hf.integrableOn (add_nonneg ht0_pos.le hτ)).mono_set
                (Ioc_subset_Ioc ht0_pos.le le_rfl))),
          add_sub_cancel_left]
        have hsh := intervalIntegral.integral_comp_add_right
          (fun s ↦ ctrl.inputOp (e s)) t0 (a := 0) (b := τ)
        rw [zero_add, add_comm τ t0] at hsh
        rw [← hsh, intervalIntegral.integral_of_le hτ]
      rw [← hf_sub]; abel
    · have hsub_dom : (⟨W τ, hW_mem⟩ : ctrl.generator.domain) =
          ⟨∫ s in Ioc 0 (t0 + τ), z s, hZ1⟩ - ⟨∫ s in Ioc 0 t0, z s, hZ0⟩ := Subtype.ext hW_sub
      rw [hsub_dom, Q.obsOp.map_sub, hQ1, hQ0,
        ← intervalIntegral.integral_of_le (add_nonneg ht0_pos.le hτ),
        ← intervalIntegral.integral_of_le ht0_pos.le]
  let f_sh : ℝ → Z := fun u ↦ ctrl.inputOp (e (u + t0))
  have hf_sh : MemL2Loc f_sh := (he.shift ht0_pos.le).comp_clm ctrl.inputOp
  have hQr_formula : ∀ {r : ℝ}, R_base ≤ r →
      ∃ v_rem : V,
        ‖v_rem‖ ^ 2 ≤ 8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2 *
          ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2 ∧
        Q.yosidaApprox r (z t0) =
          Real.exp (-r) • Q.yosidaApprox r (ctrl.semigroup.realOperator 1 (z t0)) +
            (r * Real.exp (-r)) • Fg 1 +
            (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Fg τ) - v_rem := by
    intro r hr
    have hr_pos : 0 < r := by
      have : 0 < R_base := by dsimp [R_base]; linarith [le_max_right ω0 0]
      linarith
    obtain ⟨hmem_r, _⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr
    have hsplit_Z := yosidaId_split_unit ctrl hb hr (z t0)
    let Ir : Z := ∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) • ctrl.semigroup.realOperator τ (z t0)
    have hIr_eq : Ir = ctrl.yosidaId r (z t0) -
        Real.exp (-r) • ctrl.yosidaId r (ctrl.semigroup.realOperator 1 (z t0)) := by
      dsimp [Ir]; rw [hsplit_Z, add_sub_cancel_left]
    have hIr_mem : Ir ∈ ctrl.generator.domain := by
      rw [hIr_eq, ← ofReal_smul_eq]
      exact ctrl.generator.domain.sub_mem (ctrl.yosidaId_mem_domain hmem_r _)
        (ctrl.generator.domain.smul_mem _ (ctrl.yosidaId_mem_domain hmem_r _))
    have hQ_Ir : Q.obsOp ⟨Ir, hIr_mem⟩ =
        Q.yosidaApprox r (z t0) -
          Real.exp (-r) • Q.yosidaApprox r (ctrl.semigroup.realOperator 1 (z t0)) := by
      have hsub : (⟨Ir, hIr_mem⟩ : ctrl.generator.domain) =
          ⟨ctrl.yosidaId r (z t0), ctrl.yosidaId_mem_domain hmem_r _⟩ -
            (Real.exp (-r) : ℂ) •
              ⟨ctrl.yosidaId r (ctrl.semigroup.realOperator 1 (z t0)),
                ctrl.yosidaId_mem_domain hmem_r _⟩ :=
        Subtype.ext (by
          simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
          rw [hIr_eq, ofReal_smul_eq])
      rw [hsub, Q.obsOp.map_sub, Q.obsOp.map_smul,
        ← Q.yosidaApprox_apply_of_mem hmem_r (z t0),
        ← Q.yosidaApprox_apply_of_mem hmem_r (ctrl.semigroup.realOperator 1 (z t0)),
        ofReal_smul_eq]
    have horb_dec : ∀ τ : ℝ, 0 ≤ τ →
        ctrl.semigroup.realOperator τ (z t0) =
          z (t0 + τ) - duhamelIntegral ctrl.semigroup f_sh τ := by
      intro τ hτ
      have hc := duhamelIntegral_cocycle ctrl.semigroup hτ ht0_pos.le hf
      have hz1 := hz_mild (add_nonneg hτ ht0_pos.le)
      have hz0 := hz_mild ht0_pos.le
      rw [add_comm t0 τ, hz1, hz0, ctrl.mildState_eq_duhamel, ctrl.mildState_eq_duhamel,
        ctrl.semigroup.realOperator_add_apply τ t0 hτ ht0_pos.le z0, map_add, hc]
      abel
    have hIr_decomp : Ir =
        (r * Real.exp (-r)) • W 1 +
          (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • W τ) -
          ∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) • duhamelIntegral ctrl.semigroup f_sh τ := by
      have hz_sh_cont : ContinuousOn (fun s ↦ z (t0 + s)) (Icc 0 1) :=
        hctrl.2.1.comp (continuous_const.add continuous_id).continuousOn
          (fun s hs ↦ by change 0 ≤ t0 + s; linarith [hs.1, ht0_pos])
      have hi_z : IntegrableOn
          (fun τ ↦ (r * Real.exp (-r * τ)) • z (t0 + τ)) (Ioc 0 1) volume :=
        ((((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.smul hz_sh_cont)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi_v : IntegrableOn
          (fun τ ↦ (r * Real.exp (-r * τ)) • duhamelIntegral ctrl.semigroup f_sh τ)
          (Ioc 0 1) volume :=
        ((((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.smul
          ((duhamelIntegral_continuousOn ctrl.semigroup hf_sh).mono
            Icc_subset_Ici_self))).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hcongr_Ir : Ir = ∫ τ in Ioc 0 1,
          ((r * Real.exp (-r * τ)) • z (t0 + τ) -
            (r * Real.exp (-r * τ)) • duhamelIntegral ctrl.semigroup f_sh τ) :=
        setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
          rw [horb_dec τ hτ.1.le, smul_sub]
      rw [hcongr_Ir, integral_sub hi_z hi_v, laplace_fubini_on_unit hz_sh_cont r]
    have hW_cont : ContinuousOn W (Icc 0 1) := by
      have hz_sh_cont : ContinuousOn (fun s ↦ z (t0 + s)) (Icc 0 1) :=
        hctrl.2.1.comp (continuous_const.add continuous_id).continuousOn
          (fun s hs ↦ by change 0 ≤ t0 + s; linarith [hs.1, ht0_pos])
      have hi_z_on : IntegrableOn (fun s ↦ z (t0 + s)) (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hz_sh_cont.integrableOn_compact isCompact_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hi_z_on
      rw [uIcc_of_le zero_le_one] at hc
      exact hc.congr fun τ hτ ↦ (intervalIntegral.integral_of_le hτ.1).symm
    have hlim_LHS : Tendsto (fun K : ℕ ↦ Q.yosidaApprox (rSeq K) Ir)
        atTop (nhds (Q.obsOp ⟨Ir, hIr_mem⟩)) :=
      (Q.tendsto_yosidaApprox_on_domain ⟨Ir, hIr_mem⟩).comp hrSeq_atTop
    obtain ⟨hW1, _, hQW1⟩ := hW_props zero_le_one
    have hlim_T1 : Tendsto
        (fun K : ℕ ↦ Q.yosidaApprox (rSeq K) ((r * Real.exp (-r)) • W 1))
        atTop (nhds ((r * Real.exp (-r)) • Fg 1)) := by
      have hsmul_eq : ∀ K : ℕ, Q.yosidaApprox (rSeq K) ((r * Real.exp (-r)) • W 1) =
          (r * Real.exp (-r)) • Q.yosidaApprox (rSeq K) (W 1) := fun K ↦ by
        rw [← ofReal_smul_eq, map_smul, ofReal_smul_eq]
      simp_rw [hsmul_eq, ← hQW1]
      exact ((Q.tendsto_yosidaApprox_on_domain ⟨W 1, hW1⟩).comp hrSeq_atTop).const_smul _
    have hlim_T2 : Tendsto
        (fun K : ℕ ↦ Q.yosidaApprox (rSeq K)
          (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • W τ))
        atTop (nhds (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Fg τ)) := by
      have hint_W : IntegrableOn (fun τ ↦ (r ^ 2 * Real.exp (-r * τ)) • W τ) (Ioc 0 1) volume :=
        ((((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.smul hW_cont)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hcomm_K : ∀ K : ℕ, Q.yosidaApprox (rSeq K)
            (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • W τ) =
          ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Q.yosidaApprox (rSeq K) (W τ) := fun K ↦ by
        rw [← (Q.yosidaApprox (rSeq K)).integral_comp_comm hint_W]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
        rw [← ofReal_smul_eq, map_smul, ofReal_smul_eq]
      simp_rw [hcomm_K]
      let fz_map : C(Icc (0 : ℝ) 1, Z) :=
        ⟨(Icc 0 1).domRestrict (fun s ↦ z (t0 + s)),
          (hctrl.2.1.comp (continuous_const.add continuous_id).continuousOn
            (fun s hs ↦ by change 0 ≤ t0 + s; linarith [hs.1, ht0_pos])).domRestrict⟩
      let BW : ℝ := 3 * ‖fz_map‖ + ∫ s in Ioc 0 1, ‖f_sh s‖
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ r ^ 2 * (C_gr * (2 * M0) * BW))
        (fun K ↦ ((((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.smul
          ((Q.yosidaApprox (rSeq K)).continuous.comp_continuousOn hW_cont))).aestronglyMeasurable
          measurableSet_Icc).mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun K ↦ ?_)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          obtain ⟨hWτ, _, hQWτ⟩ := hW_props hτ.1.le
          rw [← hQWτ]
          exact ((Q.tendsto_yosidaApprox_on_domain ⟨W τ, hWτ⟩).comp hrSeq_atTop).const_smul _)
      obtain ⟨hmem_K, hJK_norm⟩ := ctrl.norm_yosidaId_le_of_growthBound hb
        (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) K]) (hrSeq_base K))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      obtain ⟨hWτ, hgenWτ, _⟩ := hW_props hτ.1.le
      have hW_norm_le : ‖W τ‖ ≤ ‖fz_map‖ := by
        have hm : (∫ s in Ioc 0 τ, ‖z (t0 + s)‖) ≤ ∫ _ in Ioc 0 τ, ‖fz_map‖ :=
          integral_mono_ae
            ((((hctrl.2.1.comp (continuous_const.add continuous_id).continuousOn
              (fun s hs ↦ by change 0 ≤ t0 + s; linarith [hs.1, ht0_pos])).norm
              ).integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)))
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact ContinuousMap.norm_coe_le_norm fz_map ⟨s, hs.1.le, hs.2.trans hτ.2⟩)
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hτ.1.le, smul_eq_mul] at hm
        exact (norm_integral_le_integral_norm _).trans
          (hm.trans (by nlinarith [hτ.2, norm_nonneg fz_map]))
      have hgen_norm_le : ‖ctrl.generator ⟨W τ, hWτ⟩‖ ≤
          2 * ‖fz_map‖ + ∫ s in Ioc 0 1, ‖f_sh s‖ := by
        rw [hgenWτ]
        have hz_tau : ‖z (t0 + τ)‖ ≤ ‖fz_map‖ :=
          ContinuousMap.norm_coe_le_norm fz_map ⟨τ, hτ.1.le, hτ.2⟩
        have hz_0 : ‖z t0‖ ≤ ‖fz_map‖ := by
          have h := ContinuousMap.norm_coe_le_norm fz_map ⟨0, le_rfl, zero_le_one⟩
          change ‖z (t0 + 0)‖ ≤ ‖fz_map‖ at h
          rwa [add_zero] at h
        have hf_mono : (∫ s in Ioc 0 τ, ‖f_sh s‖) ≤ ∫ s in Ioc 0 1, ‖f_sh s‖ :=
          setIntegral_mono_set (hf_sh.integrableOn zero_le_one).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans hτ.2⟩)
        have hf_tau : ‖∫ s in Ioc 0 τ, f_sh s‖ ≤ ∫ s in Ioc 0 1, ‖f_sh s‖ :=
          (norm_integral_le_integral_norm _).trans hf_mono
        calc ‖z (t0 + τ) - z t0 - ∫ s in Ioc 0 τ, f_sh s‖
            ≤ ‖z (t0 + τ) - z t0‖ + ‖∫ s in Ioc 0 τ, f_sh s‖ := norm_sub_le _ _
          _ ≤ (‖z (t0 + τ)‖ + ‖z t0‖) + ∫ s in Ioc 0 1, ‖f_sh s‖ :=
              add_le_add (norm_sub_le _ _) hf_tau
          _ ≤ 2 * ‖fz_map‖ + ∫ s in Ioc 0 1, ‖f_sh s‖ := by linarith
      have hQW_le : ‖Q.yosidaApprox (rSeq K) (W τ)‖ ≤ C_gr * (2 * M0) * BW := by
        have hsum_BW : ‖W τ‖ + ‖ctrl.generator ⟨W τ, hWτ⟩‖ ≤ BW := by
          dsimp [BW]; linarith
        calc ‖Q.yosidaApprox (rSeq K) (W τ)‖
            ≤ C_gr * (‖ctrl.yosidaId (rSeq K) (W τ)‖ +
                ‖ctrl.generator ⟨ctrl.yosidaId (rSeq K) (W τ),
                  ctrl.yosidaId_mem_domain hmem_K (W τ)⟩‖) := by
              rw [Q.yosidaApprox_apply_of_mem hmem_K (W τ)]
              exact hgr _
          _ = C_gr * (‖ctrl.yosidaId (rSeq K) (W τ)‖ +
                ‖ctrl.yosidaId (rSeq K) (ctrl.generator ⟨W τ, hWτ⟩)‖) := by
              rw [ctrl.generator_yosidaId_comm hmem_K ⟨W τ, hWτ⟩]
          _ ≤ C_gr * ((2 * M0) * ‖W τ‖ + (2 * M0) * ‖ctrl.generator ⟨W τ, hWτ⟩‖) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCgr_nn
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hJK_norm (norm_nonneg _))
              · exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hJK_norm (norm_nonneg _))
          _ = C_gr * (2 * M0) * (‖W τ‖ + ‖ctrl.generator ⟨W τ, hWτ⟩‖) := by ring
          _ ≤ C_gr * (2 * M0) * BW :=
              mul_le_mul_of_nonneg_left hsum_BW
                (mul_nonneg hCgr_nn (by linarith [zero_le_one.trans hb.one_le]))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hexp_le1 : Real.exp (-r * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hr_pos, hτ.1])
      calc r ^ 2 * Real.exp (-r * τ) * ‖Q.yosidaApprox (rSeq K) (W τ)‖
          ≤ r ^ 2 * 1 * (C_gr * (2 * M0) * BW) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 (sq_nonneg r)) hQW_le
              (norm_nonneg _) (by positivity)
        _ = r ^ 2 * (C_gr * (2 * M0) * BW) := by ring
    let v_rem : V :=
      (r * Real.exp (-r)) • Fg 1 +
        (∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Fg τ) - Q.obsOp ⟨Ir, hIr_mem⟩
    have hlim_T3 : Tendsto
        (fun K : ℕ ↦ ∫ τ in Ioc 0 1,
          (r * Real.exp (-r * τ)) • Q.yosidaApprox (rSeq K)
            (duhamelIntegral ctrl.semigroup f_sh τ))
        atTop (nhds v_rem) := by
      have hint_v : IntegrableOn
          (fun τ ↦ (r * Real.exp (-r * τ)) • duhamelIntegral ctrl.semigroup f_sh τ)
          (Ioc 0 1) volume :=
        ((((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.smul
          ((duhamelIntegral_continuousOn ctrl.semigroup hf_sh).mono
            Icc_subset_Ici_self))).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine ((hlim_T1.add hlim_T2).sub hlim_LHS).congr fun K ↦ ?_
      rw [hIr_decomp, map_sub, map_add, ← (Q.yosidaApprox (rSeq K)).integral_comp_comm hint_v]
      have hcomm : (∫ τ in Ioc 0 1, Q.yosidaApprox (rSeq K)
            ((r * Real.exp (-r * τ)) • duhamelIntegral ctrl.semigroup f_sh τ)) =
          ∫ τ in Ioc 0 1, (r * Real.exp (-r * τ)) •
            Q.yosidaApprox (rSeq K) (duhamelIntegral ctrl.semigroup f_sh τ) :=
        setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by
          rw [← ofReal_smul_eq, map_smul, ofReal_smul_eq]
      rw [← hcomm]
      abel
    have hv_rem_bound : ‖v_rem‖ ^ 2 ≤ 8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2 *
        ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2 := by
      have hK_bound : ∀ K : ℕ,
          ‖∫ τ in Ioc 0 1,
              (r * Real.exp (-r * τ)) • Q.yosidaApprox (rSeq K)
                (duhamelIntegral ctrl.semigroup f_sh τ)‖ ^ 2 ≤
            8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2 *
              ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2 := fun K ↦ by
        obtain ⟨hmem_K, hJK_norm⟩ := ctrl.norm_yosidaId_le_of_growthBound hb
          (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) K]) (hrSeq_base K))
        let LK : Z →L[ℂ] Z := ctrl.yosidaId (rSeq K)
        let GLK : Z →L[ℂ] Z :=
          (rSeq K : ℂ) • (ctrl.yosidaId (rSeq K) - ContinuousLinearMap.id ℂ Z)
        have hlap := Q.classicalOrbit_duhamel_laplace_bound LK GLK
          (ctrl.yosidaId_mem_domain hmem_K) (ctrl.generator_yosidaId_apply hmem_K)
          (Q.yosidaApprox (rSeq K))
          (Q.yosidaApprox_realOperator_eq_classicalOrbit hmem_K) hadm1 hr_pos hf_sh
        have hLK_sq : 2 * C_adm ^ 2 * ‖LK‖ ^ 2 ≤ 8 * C_adm ^ 2 * M0 ^ 2 := by
          have h1 : ‖LK‖ ^ 2 ≤ (2 * M0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hJK_norm 2
          nlinarith [sq_nonneg C_adm]
        have hint_fsh : (∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖f_sh u‖ ^ 2) ≤
            ‖ctrl.inputOp‖ ^ 2 * ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2 := by
          rw [← integral_const_mul]
          have hi_e : IntegrableOn
              (fun u ↦ Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2) (Ioc 0 1) volume := by
            refine ((he.shift ht0_pos.le).integrableOn_norm_sq zero_le_one).mono' ?_ ?_
            · exact ((Real.continuous_exp.comp
                ((continuous_const.mul continuous_id).div_const 2).neg).aestronglyMeasurable).mul
                ((he.shift ht0_pos.le).integrableOn_norm_sq zero_le_one).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              rw [Real.norm_of_nonneg (by positivity)]
              have hexp1 : Real.exp (-(r * u / 2)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [mul_pos hr_pos hu.1])
              nlinarith [sq_nonneg ‖e (u + t0)‖]
          have hi_f : IntegrableOn
              (fun u ↦ Real.exp (-(r * u / 2)) * ‖f_sh u‖ ^ 2) (Ioc 0 1) volume := by
            refine (hf_sh.integrableOn_norm_sq zero_le_one).mono' ?_ ?_
            · exact ((Real.continuous_exp.comp
                ((continuous_const.mul continuous_id).div_const 2).neg).aestronglyMeasurable).mul
                (hf_sh.integrableOn_norm_sq zero_le_one).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              rw [Real.norm_of_nonneg (by positivity)]
              have hexp1 : Real.exp (-(r * u / 2)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [mul_pos hr_pos hu.1])
              nlinarith [sq_nonneg ‖f_sh u‖]
          refine integral_mono_ae hi_f (hi_e.const_mul (‖ctrl.inputOp‖ ^ 2)) ?_
          filter_upwards with u
          have hop : ‖f_sh u‖ ^ 2 ≤ ‖ctrl.inputOp‖ ^ 2 * ‖e (u + t0)‖ ^ 2 := by
            simpa only [mul_pow] using
              pow_le_pow_left₀ (norm_nonneg _) (ctrl.inputOp.le_opNorm (e (u + t0))) 2
          calc Real.exp (-(r * u / 2)) * ‖f_sh u‖ ^ 2
              ≤ Real.exp (-(r * u / 2)) * (‖ctrl.inputOp‖ ^ 2 * ‖e (u + t0)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hop (Real.exp_nonneg _)
            _ = ‖ctrl.inputOp‖ ^ 2 * (Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2) := by ring
        calc ‖∫ τ in Ioc 0 1,
              (r * Real.exp (-r * τ)) • Q.yosidaApprox (rSeq K)
                (duhamelIntegral ctrl.semigroup f_sh τ)‖ ^ 2
            ≤ (8 * C_adm ^ 2 * M0 ^ 2) *
                ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖f_sh u‖ ^ 2 :=
              hlap.trans (mul_le_mul_of_nonneg_right hLK_sq
                (integral_nonneg fun _ ↦ by positivity))
          _ ≤ (8 * C_adm ^ 2 * M0 ^ 2) *
                (‖ctrl.inputOp‖ ^ 2 *
                  ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hint_fsh (by positivity)
          _ = 8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2 *
                ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2 := by ring
      exact le_of_tendsto ((hlim_T3.norm).pow 2) (Eventually.of_forall hK_bound)
    refine ⟨v_rem, hv_rem_bound, ?_⟩
    dsimp [v_rem]
    rw [hQ_Ir]
    abel
  have htend_tail1 : Tendsto
      (fun r : ℝ ↦ Real.exp (-r) • Q.yosidaApprox r (ctrl.semigroup.realOperator 1 (z t0)))
      atTop (nhds 0) := by
    have hdom_decay : Tendsto
        (fun r : ℝ ↦ C_gr * ‖ctrl.semigroup.realOperator 1 (z t0)‖ *
          (2 * M0 * Real.exp (-r) + (2 * M0 + 1) * (r * Real.exp (-r))))
        atTop (nhds 0) := by
      have he1 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * M0)
      have he2 : Tendsto (fun r : ℝ ↦ (2 * M0 + 1) * (r * Real.exp (-r))) atTop (nhds 0) := by
        have hr1 : Tendsto (fun r : ℝ ↦ r * Real.exp (-r)) atTop (nhds 0) :=
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).congr'
            (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
                rw [Real.rpow_one]; congr 1; congr 1; ring)
        simpa only [mul_zero] using hr1.const_mul (2 * M0 + 1)
      simpa using (he1.add he2).const_mul (C_gr * ‖ctrl.semigroup.realOperator 1 (z t0)‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom_decay)
    filter_upwards [eventually_ge_atTop R_base] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [R_base]; linarith [le_max_right ω0 0]) hr
    obtain ⟨hmem_r, hJr⟩ := ctrl.norm_yosidaId_le_of_growthBound hb hr
    let w1 : Z := ctrl.semigroup.realOperator 1 (z t0)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Q.yosidaApprox_apply_of_mem hmem_r w1]
    have hQr_le : ‖Q.obsOp ⟨ctrl.yosidaId r w1, ctrl.yosidaId_mem_domain hmem_r w1⟩‖ ≤
        C_gr * (2 * M0 * ‖w1‖ + r * (2 * M0 + 1) * ‖w1‖) := by
      calc ‖Q.obsOp ⟨ctrl.yosidaId r w1, ctrl.yosidaId_mem_domain hmem_r w1⟩‖
          ≤ C_gr * (‖ctrl.yosidaId r w1‖ +
              ‖ctrl.generator ⟨ctrl.yosidaId r w1, ctrl.yosidaId_mem_domain hmem_r w1⟩‖) :=
            hgr _
        _ = C_gr * (‖ctrl.yosidaId r w1‖ + ‖(r : ℂ) • (ctrl.yosidaId r w1 - w1)‖) := by
            rw [ctrl.generator_yosidaId_apply hmem_r w1]
        _ ≤ C_gr * (2 * M0 * ‖w1‖ + r * (2 * M0 * ‖w1‖ + ‖w1‖)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCgr_nn
            · exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hJr (norm_nonneg _))
            · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
              refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hr_pos.le
              exact add_le_add
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hJr (norm_nonneg _))) le_rfl
        _ = C_gr * (2 * M0 * ‖w1‖ + r * (2 * M0 + 1) * ‖w1‖) := by ring
    calc Real.exp (-r) * ‖Q.obsOp ⟨ctrl.yosidaId r w1, ctrl.yosidaId_mem_domain hmem_r w1⟩‖
        ≤ Real.exp (-r) * (C_gr * (2 * M0 * ‖w1‖ + r * (2 * M0 + 1) * ‖w1‖)) :=
          mul_le_mul_of_nonneg_left hQr_le (Real.exp_nonneg _)
      _ = C_gr * ‖w1‖ * (2 * M0 * Real.exp (-r) + (2 * M0 + 1) * (r * Real.exp (-r))) := by ring
  have htend_tail2 : Tendsto (fun r : ℝ ↦ (r * Real.exp (-r)) • Fg 1) atTop (nhds 0) := by
    have hr1 : Tendsto (fun r : ℝ ↦ r * Real.exp (-r)) atTop (nhds 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
            rw [Real.rpow_one]; congr 1; congr 1; ring)
    simpa only [zero_smul] using hr1.smul_const (Fg 1)
  have htend_main : Tendsto
      (fun r : ℝ ↦ ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Fg τ)
      atTop (nhds (g t0)) :=
    laplace_abelian_limit hFg_cont hFg0 hFg_deriv
  have htend_rem_sq : Tendsto
      (fun r : ℝ ↦ 8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2 *
        ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2)
      atTop (nhds 0) := by
    have hint0 : Tendsto
        (fun r : ℝ ↦ ∫ u in Ioc 0 1, Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2)
        atTop (nhds 0) := by
      have hdct :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (F := fun r u ↦ Real.exp (-(r * u / 2)) * ‖e (u + t0)‖ ^ 2)
          (bound := fun u ↦ ‖e (u + t0)‖ ^ 2)
          (Eventually.of_forall fun r ↦
            (((Real.continuous_exp.comp
              ((continuous_const.mul continuous_id).div_const 2).neg).aestronglyMeasurable).mul
              ((he.shift ht0_pos.le).integrableOn_norm_sq zero_le_one).aestronglyMeasurable))
          (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_of_nonneg (by positivity)]
            have hexp1 : Real.exp (-(r * u / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [mul_pos hr hu.1])
            nlinarith [sq_nonneg ‖e (u + t0)‖])
          ((he.shift ht0_pos.le).integrableOn_norm_sq zero_le_one)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hu_pos : 0 < u := hu.1
            have hdec : Tendsto (fun r : ℝ ↦ Real.exp (-(r * u / 2))) atTop (nhds 0) := by
              have hlin : Tendsto (fun r : ℝ ↦ (u / 2) * r) atTop atTop :=
                tendsto_id.const_mul_atTop (by positivity)
              refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun r ↦ ?_
              dsimp only [Function.comp_apply]; congr 1; ring
            simpa only [zero_mul] using hdec.mul_const (‖e (u + t0)‖ ^ 2))
      rwa [integral_zero] at hdct
    simpa only [mul_zero] using hint0.const_mul (8 * C_adm ^ 2 * M0 ^ 2 * ‖ctrl.inputOp‖ ^ 2)
  have htend_Qr : Tendsto (fun r : ℝ ↦ Q.yosidaApprox r (z t0)) atTop (nhds (g t0)) := by
    have hsum3 : Tendsto
        (fun r : ℝ ↦
          Real.exp (-r) • Q.yosidaApprox r (ctrl.semigroup.realOperator 1 (z t0)) +
            (r * Real.exp (-r)) • Fg 1 +
            ∫ τ in Ioc 0 1, (r ^ 2 * Real.exp (-r * τ)) • Fg τ)
        atTop (nhds (g t0)) := by
      simpa only [zero_add] using (htend_tail1.add htend_tail2).add htend_main
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop R_base,
      (Metric.tendsto_nhds.mp hsum3) (ε / 2) (by positivity),
      (Metric.tendsto_nhds.mp htend_rem_sq) ((ε / 2) ^ 2) (by positivity)]
      with r hr h1 h2
    obtain ⟨v_rem, hv_sq, hQr_eq⟩ := hQr_formula hr
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h2
    have hv_lt : ‖v_rem‖ < ε / 2 := by
      have hsq_lt : ‖v_rem‖ ^ 2 < (ε / 2) ^ 2 := hv_sq.trans_lt h2
      nlinarith [norm_nonneg v_rem]
    rw [dist_eq_norm] at h1 ⊢
    rw [hQr_eq, sub_right_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h1 hv_lt).trans_eq (add_halves ε))
  obtain ⟨hz_dom, hQ_eq⟩ := Q.obsLambda_spec htend_Qr
  exact ⟨hz_dom, hQ_eq.symm⟩

/-- **Weiss's Regularity Theorem (`[Wei94, Thm. 5.5]`, `Lemma 3.3`)**:
for any admissible output operator $Q \in \mathcal{L}(D(\mathcal{G}_1), V)$ of $\mathcal{T}_1(t)$
and any mild controller trajectory $z$ of $\dot{z} = \mathcal{G}_1 z + \mathcal{G}_2 e$ driven by
$e \in L^2_{\mathrm{loc}}(0, \infty; Y)$, $z(t) \in D(Q_\Lambda)$ for a.e. $t > 0$ and
$Q_\Lambda z(\cdot) \in L^2_{\mathrm{loc}}(0, \infty; V)$. -/
theorem trajectory_obs_regular {z0 : Z} {e : ℝ → Y} {z : ℝ → Z}
    (hctrl : ctrl.IsControllerTrajectory z0 e z) :
    ∃ v : ℝ → V, MemL2Loc v ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hz : z t ∈ Q.obsLambda.domain, v t = Q.obsLambda ⟨z t, hz⟩ := by
  obtain ⟨v, hv_l2, hae, _⟩ := Q.trajectory_obs_regular_with_integral hctrl
  exact ⟨v, hv_l2, hae⟩

end AdmissibleControllerOutput

end Papers.arxiv_2203_09871
