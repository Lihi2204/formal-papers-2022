module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2207_14110.ResolventComparison
public import Papers.arxiv_2207_14110.VolterraKernels

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fractional Beta-Iteration Gronwall Inequality and Linear Caputo–Volterra Bridge

Fractional Gronwall uniqueness tools and the linear Caputo/Riemann–Liouville mild-solution
equivalence for Jorge González-Camus (`arXiv:2207.14110v2`), in Lean with standard Lean axioms. We
establish the sharp scalar comparison bound $P_\beta^\rho(u) \le u^{\beta - 1} / \Gamma(\beta)$,
prove a fractional Beta-iteration Gronwall vanishing lemma on $[0, T]$, define the linear mild
solution formula `linearMild` on $\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$), prove the
Riemann–Liouville Volterra identity via Fubini's theorem and the resolvent equations, and derive
both forward and converse Caputo and classical ($\beta = 1$) differential-equation bridges,
including the coordinatewise $\ell^\infty(\mathbb{Z})$ formulation.

## Main declarations

* `scalarIntegralResolvent_le_rpow_div_gamma`, `volterra_rpow_gronwall_zero`.
* `linearMild`, `linearMild_def`, `linearMild_zero`, `continuousOn_linearMild`.
* `riemannLiouvilleIntegral_linearMild`, `riemannLiouvilleDeriv_linearMild_sub`,
  `caputoDeriv_linearMild_of_contDiffOn`, `hasDerivAt_linearMild_one`.
* `eq_linearMild_of_caputoDeriv`, `eq_linearMild_one_of_hasDerivAt`,
  `eq_linearMild_infty_of_coord_caputo`, `eq_linearMild_infty_one_of_coord_hasDerivAt`.

## Source correspondence

* `main.tex`: Section 1 (Eq. (1.2), lines 127–131; linear transport equation, line 138;
  linear mild formula, lines 154–156; Caputo derivative, lines 121–123) and Section 3
  (Eq. (1.1), lines 115–119; Gronwall uniqueness step in the proof of Theorem 3.3,
  lines 558–569).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Fractional Beta-Iteration Gronwall Lemma and Scalar Bound -/

/-- Upper bound $P_\beta^\rho(u) \le u^{\beta - 1} / \Gamma(\beta)$ for $0 < \beta \le 1$,
$\rho \ge 0$, and $u > 0$. -/
theorem scalarIntegralResolvent_le_rpow_div_gamma {β ρ u : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ : 0 ≤ ρ) (hu : 0 < u) :
    scalarIntegralResolvent β ρ u ≤ u ^ (β - 1) / Real.Gamma β := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [scalarIntegralResolvent_one, sub_self, Real.rpow_zero, Real.Gamma_one, div_one,
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hu.le
  · rw [scalarIntegralResolvent_def, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le _)
    rw [← integral_mul_mainardiWrightReal_mul_exp_Ioi hβ0 hlt (-ρ * u ^ β),
      ← Real.mittagLeffler_zero β β, ← integral_mul_mainardiWrightReal_mul_exp_Ioi hβ0 hlt 0]
    refine setIntegral_mono_on
      (integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hβ0 hlt)
      (integrableOn_mul_exp_mul_mainardiWrightReal_Ioi hβ0 hlt) measurableSet_Ioi fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg hβ0.le hτ.le) (mainardiWrightReal_nonneg hβ0 hlt hτ.le))
    rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) (Real.rpow_nonneg hu.le β)) hτ.le

/-- Fractional Beta-iteration Gronwall lemma: a bounded measurable nonnegative function
$\varphi : [0, T] \to \mathbb{R}$ satisfying $\varphi(t) \le C \int_0^t (t - s)^{\beta - 1}
\varphi(s)\,\mathrm{d}s$ vanishes identically on $[0, T]$. -/
theorem volterra_rpow_gronwall_zero {β C T M : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hM : 0 ≤ M) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 T)))
    (hφ_bound : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t ∧ φ t ≤ M)
    (hφ_ineq : ∀ t ∈ Set.Icc 0 T, φ t ≤ C * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t = 0 := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      φ t ≤ M * (C * Real.Gamma β) ^ n * t ^ (β * (n : ℝ)) / Real.Gamma (β * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, Real.rpow_zero, zero_add,
        Real.Gamma_one, div_one]
      exact (hφ_bound t ht).2
    | succ n ih =>
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · have hineq := hφ_ineq 0 ht
        rw [intervalIntegral.integral_same, mul_zero] at hineq
        have hbn : 0 < β * ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Real.zero_rpow hbn.ne', mul_zero, zero_div]
        exact hineq
      · have hφ_meas_t : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 t)) :=
          hφ_meas.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
        have hker_meas : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (β - 1))
            (volume.restrict (Set.Ioc 0 t)) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact (((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const
            fun _ hs ↦ Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo
        have hdom_M : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1) * M) volume 0 t :=
          (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).mul_const M
        have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1) * φ s) volume 0 t := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hdom_M ⊢
          refine hdom_M.mono' (hker_meas.mul hφ_meas_t) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (hφ_bound s hsT).1)]
          exact mul_le_mul_of_nonneg_left (hφ_bound s hsT).2
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        set K : ℝ := M * (C * Real.Gamma β) ^ n / Real.Gamma (β * (n : ℝ) + 1)
        have hq : 0 < β * (n : ℝ) + 1 := by positivity
        have hint_rhs : IntervalIntegrable
            (fun s : ℝ ↦ K * ((t - s) ^ (β - 1) * s ^ (β * (n : ℝ) + 1 - 1))) volume 0 t :=
          (intervalIntegrable_sub_rpow_mul_rpow hβ hq ht_pos).const_mul K
        have hmono : (∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * φ s) ≤
            ∫ s in (0 : ℝ)..t, K * ((t - s) ^ (β - 1) * s ^ (β * (n : ℝ) + 1 - 1)) := by
          refine intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦ ?_
          rw [add_sub_cancel_right]
          have hih : φ s ≤ K * s ^ (β * (n : ℝ)) := by
            simpa only [K, div_mul_eq_mul_div] using ih s ⟨hs.1, hs.2.trans ht.2⟩
          exact (mul_le_mul_of_nonneg_left hih
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq (by ring)
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow_mul_rpow hβ hq ht_pos] at hmono
        have hG : Real.Gamma (β * (n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
        have hsum_exp : β + (β * (n : ℝ) + 1) = β * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        refine (hφ_ineq t ht).trans ((mul_le_mul_of_nonneg_left hmono hC).trans_eq ?_)
        dsimp only [K]; rw [hsum_exp, add_sub_cancel_right]; field_simp [hG]; rw [pow_succ]; ring
  intro t ht
  have ht_pow : ∀ n : ℕ, t ^ (β * (n : ℝ)) ≤ (T ^ β) ^ n := fun n ↦ by
    rw [← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul hT]
    exact Real.rpow_le_rpow ht.1 ht.2 (by positivity)
  have hle_n : ∀ n : ℕ,
      φ t ≤ M * ((C * Real.Gamma β * T ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1)) := fun n ↦ by
    refine (hiter n t ht).trans ?_
    have hG : 0 < Real.Gamma (β * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hCΓ : 0 ≤ C * Real.Gamma β := mul_nonneg hC (Real.Gamma_pos_of_pos hβ).le
    rw [mul_assoc M ((C * Real.Gamma β) ^ n), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [div_le_div_iff_of_pos_right hG, mul_pow (C * Real.Gamma β) (T ^ β)]
    exact mul_le_mul_of_nonneg_left (ht_pow n) (pow_nonneg hCΓ n)
  have htend : Tendsto
      (fun n : ℕ ↦ M * ((C * Real.Gamma β * T ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.hasSum_mittagLeffler hβ 1
      (C * Real.Gamma β * T ^ β)).summable.tendsto_atTop_zero.const_mul M
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_n) (hφ_bound t ht).1

/-! ### 2. Linear Fractional Mild Solution Formula on $\ell^p(\mathbb{Z})$ -/

/-- Linear fractional variation-of-constants mild solution formula on $\ell^p(\mathbb{Z})$:
$$u(t) = S_\beta(t)\varphi + \int_0^t P_\beta(t - s) g(s)\,\mathrm{d}s.$$ -/
def linearMild (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) (β : ℝ) (φ : lpSeq p) (g : ℝ → lpSeq p)
    (t : ℝ) : lpSeq p :=
  convOp p (resolventKernel b β t) φ +
    ∫ s in (0 : ℝ)..t, convOp p (integralResolventKernel b β (t - s)) (g s)

/-- Definitional unfolding of `linearMild`. -/
lemma linearMild_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) (β : ℝ) (φ : lpSeq p)
    (g : ℝ → lpSeq p) (t : ℝ) :
    linearMild p b β φ g t = convOp p (resolventKernel b β t) φ +
      ∫ s in (0 : ℝ)..t, convOp p (integralResolventKernel b β (t - s)) (g s) := by rfl

/-- Evaluation of `linearMild` at $t = 0$ recovers the initial datum $\varphi$. -/
@[simp] theorem linearMild_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (φ : lpSeq p) (g : ℝ → lpSeq p) :
    linearMild p b β φ g 0 = φ := by
  rw [linearMild_def, resolventKernel_zero b hβ0 hβ1, map_one, intervalIntegral.integral_same,
    add_zero]; rfl

private lemma exists_continuous_eqOn_Icc_norm_le {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Set.Icc 0 T) ∧ ∃ M ≥ 0, ∀ t : ℝ, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hmem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 T := fun t ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcont : Continuous fun t : ℝ ↦ f (clamp t) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, hT⟩), fun t ↦ hM (clamp t) (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma norm_convOp_integralResolventKernel_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : ConvL1) {β T M u : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hu0 : 0 ≤ u) (huT : u ≤ T)
    {y : lpSeq p} (hy : ‖y‖ ≤ M) :
    ‖convOp p (integralResolventKernel b β u) y‖ ≤
      (Real.mittagLeffler β β (‖b‖ * T ^ β) * M) * u ^ (β - 1) := by
  have hker : ‖convOp p (integralResolventKernel b β u)‖ ≤
      u ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * T ^ β) :=
    (norm_convOp_le p _).trans ((norm_integralResolventKernel_le b hβ0 hβ1 hu0).trans
      (mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 b hu0 huT)
        (Real.rpow_nonneg hu0 _)))
  have hml0 : 0 ≤ Real.mittagLeffler β β (‖b‖ * T ^ β) :=
    (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg (hu0.trans huT) β))).le
  exact ((convOp p _).le_opNorm y).trans ((mul_le_mul hker hy (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hu0 _) hml0)).trans_eq (by ring))

private lemma intervalIntegrable_convOp_integralResolventKernel (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : ConvL1) {β T : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ convOp p (integralResolventKernel b β (t - s)) (g s))
      volume 0 t := by
  rcases ht.1.eq_or_lt with rfl | hpos
  · exact IntervalIntegrable.refl
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hcont1 : ContinuousOn (fun s : ℝ ↦ integralResolventKernel b β (t - s)) (Set.Ioo 0 t) :=
      (continuousOn_integralResolventKernel b hβ0 hβ1).comp
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ convOp p (integralResolventKernel b β (t - s)) (g s))
        (volume.restrict (Set.Ioc 0 t)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (((continuous_convOp p).comp_continuousOn hcont1).clm_apply
        (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))).aestronglyMeasurable
        measurableSet_Ioo
    let C : ℝ := Real.mittagLeffler β β (‖b‖ * t ^ β) * M
    have hdom : IntervalIntegrable (fun s : ℝ ↦ C * (t - s) ^ (β - 1)) volume 0 t :=
      (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le] at hdom ⊢
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact norm_convOp_integralResolventKernel_apply_le p b hβ0 hβ1
      (sub_nonneg.mpr hs.2) (sub_le_self t hs.1.le) (hM s ⟨hs.1.le, hs.2.trans ht.2⟩)

/-- Continuity of `linearMild p b β φ g` on $[0, T]$ when `g` is continuous on $[0, T]$. -/
theorem continuousOn_linearMild (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (linearMild p b β φ g) (Set.Icc 0 T) := by
  rcases lt_trichotomy T 0 with hneg | rfl | hpos
  · rw [Set.Icc_eq_empty (not_le.mpr hneg)]; exact continuousOn_empty _
  · simp [Set.Icc_self, continuousOn_singleton]
  · have h1 : ContinuousOn (fun t : ℝ ↦ convOp p (resolventKernel b β t) φ) (Set.Icc 0 T) :=
      ((continuous_convOp p).comp_continuousOn
        ((continuousOn_resolventKernel b hβ0 hβ1).mono Icc_subset_Ici_self)).clm_apply
        continuousOn_const
    obtain ⟨gext, hgext_cont, hgext_eq, M, hM_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le hpos.le hg
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
    let F : ℝ → ℝ → lpSeq p := fun t u ↦
      (Set.Ioo 0 t).indicator (fun u ↦ convOp p (integralResolventKernel b β u) (gext (t - u))) u
    let C : ℝ := Real.mittagLeffler β β (‖b‖ * T ^ β) * M
    have hC_nn : 0 ≤ C := mul_nonneg (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hpos.le β))).le hM_nn
    have hdom : Integrable (fun u : ℝ ↦ C * u ^ (β - 1)) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
    have hcont : Continuous (fun t : ℝ ↦ ∫ u, F t u ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · refine Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
        exact (((continuous_convOp p).comp_continuousOn
          ((continuousOn_integralResolventKernel b hβ0 hβ1).mono Ioo_subset_Ioi_self)).clm_apply
          (hgext_cont.comp
            (continuous_const.sub continuous_id)).continuousOn).aestronglyMeasurable
          measurableSet_Ioo
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hut : u ∈ Set.Ioo 0 t
        · simp only [F, indicator_of_mem hut]
          exact norm_convOp_integralResolventKernel_apply_le p b hβ0 hβ1 hu.1.le hu.2.le
            (hgext_le _)
        · simp only [F, indicator_of_notMem hut, norm_zero]
          exact mul_nonneg hC_nn (Real.rpow_nonneg hu.1.le _)
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · have hc_pt : ContinuousAt
              (fun t : ℝ ↦ convOp p (integralResolventKernel b β u) (gext (t - u))) t₀ :=
            ((convOp p (integralResolventKernel b β u)).continuous.continuousAt).comp
              (hgext_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const))
          refine hc_pt.congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          dsimp only [F]; rw [indicator_of_mem (s := Set.Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht⟩]
        · refine (continuousAt_const (y := (0 : lpSeq p))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          dsimp only [F]
          rw [indicator_of_notMem (s := Set.Ioo 0 t) (fun h ↦ by linarith [h.2, mem_Iio.mp ht])]
    have h2 : ContinuousOn
        (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, convOp p (integralResolventKernel b β (t - s)) (g s))
        (Set.Icc 0 T) := by
      refine hcont.continuousOn.congr fun t ht ↦ ?_
      dsimp only [F]
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ convOp p (integralResolventKernel b β u) (gext (t - u))) t
          (a := (0 : ℝ)) (b := t)
        simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le, ← hcomp]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht_pos.le] at hs
        rw [hgext_eq ⟨hs.1, hs.2.trans ht.2⟩]
    exact (h1.add h2).congr fun t _ ↦ (linearMild_def p b β φ g t).symm

/-! ### 3. Fractional Volterra and Caputo/Riemann–Liouville Bridges -/

private lemma intervalIntegrable_rpow_mul_b_integralResolventKernel (b : ConvL1) {β d : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hd : 0 < d) :
    IntervalIntegrable
      (fun u : ℝ ↦ ((d - u) ^ (β - 1) / Real.Gamma β) • (b * integralResolventKernel b β u))
      volume 0 d := by
  have hcont : ContinuousOn (fun u : ℝ ↦ b * integralResolventKernel b β u) (Set.Ioo 0 d) :=
    continuousOn_const.mul
      ((continuousOn_integralResolventKernel b hβ0 hβ1).mono Ioo_subset_Ioi_self)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((d - u) ^ (β - 1) / Real.Gamma β) • (b * integralResolventKernel b β u))
      (volume.restrict (Set.Ioc 0 d)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hc1 : ContinuousOn (fun u : ℝ ↦ (d - u) ^ (β - 1) / Real.Gamma β) (Set.Ioo 0 d) :=
      (((continuousOn_const (s := Set.Ioo 0 d)).sub continuousOn_id).rpow_const fun _ hu ↦
        Or.inl (sub_pos.mpr hu.2).ne').div_const _
    exact (hc1.smul hcont).aestronglyMeasurable measurableSet_Ioo
  let C : ℝ := (Real.Gamma β)⁻¹ * ‖b‖ * Real.mittagLeffler β β (‖b‖ * d ^ β)
  have hdom : IntervalIntegrable
      (fun u : ℝ ↦ C * ((d - u) ^ (β - 1) * u ^ (β - 1))) volume 0 d :=
    (intervalIntegrable_sub_rpow_mul_rpow hβ0 hβ0 hd).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le] at hdom ⊢
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hdu0 : 0 ≤ d - u := sub_nonneg.mpr hu.2
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hdu0 _) hG.le)]
  have hker : ‖b * integralResolventKernel b β u‖ ≤
      ‖b‖ * (u ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * d ^ β)) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_integralResolventKernel_le b hβ0 hβ1 hu.1.le).trans
        (mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 b hu.1.le hu.2)
          (Real.rpow_nonneg hu.1.le _))) (norm_nonneg b))
  exact (mul_le_mul_of_nonneg_left hker
    (div_nonneg (Real.rpow_nonneg hdu0 _) hG.le)).trans_eq
    (by dsimp only [C]; rw [div_eq_mul_inv]; ring)

/-- Fundamental Volterra integral identity satisfied by `linearMild p b β φ g` on $[0, T]$. -/
theorem riemannLiouvilleIntegral_linearMild (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : 0 ≤ T) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      riemannLiouvilleIntegral β 0 (fun r ↦ convOp p b (linearMild p b β φ g r) + g r) t =
        linearMild p b β φ g t - φ := by
  let u := linearMild p b β φ g
  let u₁ : ℝ → lpSeq p := fun r ↦ convOp p (resolventKernel b β r) φ
  let u₂ : ℝ → lpSeq p :=
    fun r ↦ ∫ s in (0 : ℝ)..r, convOp p (integralResolventKernel b β (r - s)) (g s)
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := continuousOn_linearMild p b hβ0 hβ1 φ hg
  have hu₁_cont : ContinuousOn u₁ (Set.Icc 0 T) :=
    ((continuous_convOp p).comp_continuousOn
      ((continuousOn_resolventKernel b hβ0 hβ1).mono Icc_subset_Ici_self)).clm_apply
      continuousOn_const
  have hu₂_cont : ContinuousOn u₂ (Set.Icc 0 T) :=
    (hu_cont.sub hu₁_cont).congr fun r _ ↦ by
      dsimp only [u, u₁, u₂]; rw [Pi.sub_apply, linearMild_def, add_sub_cancel_left]
  let convCLM : ConvL1 →L[ℝ] (lpSeq p →L[ℝ] lpSeq p) :=
    ⟨(convOp p).toLinearMap, continuous_convOp p⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same, linearMild_zero p b hβ0 hβ1 φ g, sub_self]
  · let f₁ : ℝ → lpSeq p := fun r ↦ convOp p b (u₁ r)
    let f₂ : ℝ → lpSeq p := fun r ↦ convOp p b (u₂ r)
    have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 t) :=
      (convOp p b).continuous.comp_continuousOn (hu₁_cont.mono (Icc_subset_Icc_right ht.2))
    have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 t) :=
      (convOp p b).continuous.comp_continuousOn (hu₂_cont.mono (Icc_subset_Icc_right ht.2))
    have hint₁ : RiemannLiouvilleIntegrable β 0 f₁ t := hf₁_cont.riemannLiouvilleIntegrable hβ0
    have hint₂ : RiemannLiouvilleIntegrable β 0 f₂ t := hf₂_cont.riemannLiouvilleIntegrable hβ0
    have hintg : RiemannLiouvilleIntegrable β 0 g t :=
      (hg.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hβ0
    have hsplit : riemannLiouvilleIntegral β 0 (fun r ↦ convOp p b (u r) + g r) t =
        riemannLiouvilleIntegral β 0 f₁ t +
          (riemannLiouvilleIntegral β 0 f₂ t + riemannLiouvilleIntegral β 0 g t) := by
      have heq : (fun r ↦ convOp p b (u r) + g r) = f₁ + (f₂ + g) := by
        ext r; dsimp only [Pi.add_apply, f₁, f₂, u, u₁, u₂]
        rw [linearMild_def, map_add, add_assoc]
      rw [heq, riemannLiouvilleIntegral_add hint₁ (hint₂.add hintg),
        riemannLiouvilleIntegral_add hint₂ hintg]
    have hpart1 : riemannLiouvilleIntegral β 0 f₁ t = u₁ t - φ := by
      let evφ : ConvL1 →L[ℝ] lpSeq p :=
        (ContinuousLinearMap.apply ℝ (lpSeq p) φ).comp convCLM
      have hint_ker : IntervalIntegrable
          (fun r : ℝ ↦ ((t - r) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β r))
          volume 0 t :=
        ((TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).div_const
          _).smul_continuousOn (by
            rw [uIcc_of_le ht_pos.le]
            exact continuousOn_const.mul
              ((continuousOn_resolventKernel b hβ0 hβ1).mono Icc_subset_Ici_self))
      have hres := congrArg evφ (resolventKernel_resolvent_eq b hβ0 hβ1 ht_pos.le)
      rw [map_add, ← evφ.intervalIntegral_comp_comm hint_ker] at hres
      have hev1 : evφ 1 = φ := by change convOp p 1 φ = φ; rw [map_one]; rfl
      have hint_eq : ∫ r in (0 : ℝ)..t,
            evφ (((t - r) ^ (β - 1) / Real.Gamma β) • (b * resolventKernel b β r)) =
          riemannLiouvilleIntegral β 0 f₁ t := by
        rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
          riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [map_smul]; congr 1; change convOp p (b * resolventKernel b β r) φ = f₁ r
        dsimp only [f₁, u₁]; rw [map_mul]; rfl
      rw [hev1, hint_eq] at hres
      exact eq_sub_of_add_eq' hres.symm
    obtain ⟨gext, hgext_cont, hgext_eq, M, hM_nn, hgext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le hT hg
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 t)
    let U : Set (ℝ × ℝ) := (Set.Ioo 0 t ×ˢ Set.Ioo 0 t) ∩ {q : ℝ × ℝ | q.2 < q.1}
    let K₀ : ℝ × ℝ → lpSeq p := fun q ↦ ((t - q.1) ^ (β - 1) / Real.Gamma β) •
      convOp p (b * integralResolventKernel b β (q.1 - q.2)) (gext q.2)
    let K : ℝ × ℝ → lpSeq p := U.indicator K₀
    have hU_open : IsOpen U :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
    have hK₀_cont : ContinuousOn K₀ U := by
      have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ (t - q.1) ^ (β - 1) / Real.Gamma β) U :=
        (((continuousOn_const (s := U)).sub continuousOn_fst).rpow_const fun _ hq ↦
          Or.inl (sub_pos.mpr hq.1.1.2).ne').div_const _
      have hc2 : ContinuousOn
          (fun q : ℝ × ℝ ↦ b * integralResolventKernel b β (q.1 - q.2)) U :=
        continuousOn_const.mul ((continuousOn_integralResolventKernel b hβ0 hβ1).comp
          (continuousOn_fst.sub continuousOn_snd) fun _ hq ↦ sub_pos.mpr hq.2)
      exact hc1.smul (((continuous_convOp p).comp_continuousOn hc2).clm_apply
        (hgext_cont.comp continuous_snd).continuousOn)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact ((aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
        (hK₀_cont.aestronglyMeasurable hU_open.measurableSet)).mono_measure
        Measure.restrict_le_self
    have hK_slice_r : ∀ r ∈ Set.Ioo 0 t, ∀ s ∈ Set.Ioo 0 t, K (r, s) = (Set.Ioo 0 r).indicator
        (fun s ↦ ((t - r) ^ (β - 1) / Real.Gamma β) •
          convOp p (b * integralResolventKernel b β (r - s)) (g s)) s := by
      intro r hr s hs
      by_cases hsr : s < r
      · dsimp only [K, K₀]
        rw [indicator_of_mem (show (r, s) ∈ U from ⟨⟨hr, hs⟩, hsr⟩),
          indicator_of_mem (show s ∈ Set.Ioo 0 r from ⟨hs.1, hsr⟩),
          hgext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      · dsimp only [K]
        rw [indicator_of_notMem (show (r, s) ∉ U from fun h ↦ hsr h.2),
          indicator_of_notMem (show s ∉ Set.Ioo 0 r from fun h ↦ hsr h.2)]
    have hK_int : IntegrableOn K (Set.Ioo 0 t ×ˢ Set.Ioo 0 t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hint_r : Integrable ((Set.Ioo 0 r).indicator (fun s ↦
            ((t - r) ^ (β - 1) / Real.Gamma β) •
              convOp p (b * integralResolventKernel b β (r - s)) (g s))) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2.le)]
          have hi := (intervalIntegrable_convOp_integralResolventKernel p b hβ0 hβ1 hg
            ⟨hr.1.le, hr.2.le.trans ht.2⟩).smul ((t - r) ^ (β - 1) / Real.Gamma β)
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le] at hi
          refine ((convOp p b).integrable_comp hi).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          rw [Pi.smul_apply, map_smul, map_mul]; rfl
        exact hint_r.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_r r hr s hs).symm)
      · have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
        have hml_nn : 0 ≤ Real.mittagLeffler β β (‖b‖ * T ^ β) :=
          (Real.mittagLeffler_pos hβ0 hβ0
            (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hT β))).le
        let C₀ : ℝ := ‖b‖ * (Real.mittagLeffler β β (‖b‖ * T ^ β) * M)
        let C₁ : ℝ := (Real.Gamma β)⁻¹ * (C₀ * (t ^ β / β))
        have hdom : Integrable (fun r : ℝ ↦ C₁ * (t - r) ^ (β - 1)) μ :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
            (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t)).const_mul C₁
        refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have htr : 0 < t - r := sub_pos.mpr hr.2
        let gdom : ℝ → ℝ := (Set.Ioo 0 r).indicator
          (fun s ↦ ((t - r) ^ (β - 1) / Real.Gamma β) * (C₀ * (r - s) ^ (β - 1)))
        have hgdom_int : Integrable gdom μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2.le)]
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp
            (((TauCeti.intervalIntegrable_sub_rpow (r := β - 1)
              (by linarith) 0 r).const_mul C₀).const_mul _)
        have hle_dom : ∀ᵐ s ∂μ, ‖K (r, s)‖ ≤ gdom s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [hK_slice_r r hr s hs]
          by_cases hsr : s ∈ Set.Ioo 0 r
          · dsimp only [gdom]
            rw [indicator_of_mem hsr, indicator_of_mem hsr, norm_smul,
              Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg htr.le _) hG.le)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg htr.le _) hG.le)
            have hgs : ‖g s‖ ≤ M := by
              rw [← hgext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]; exact hgext_le s
            have hbd_in := norm_convOp_integralResolventKernel_apply_le p b hβ0 hβ1
              (sub_nonneg.mpr hsr.2.le) (by linarith [hsr.1, hr.2, ht.2] : r - s ≤ T) hgs
            calc ‖convOp p (b * integralResolventKernel b β (r - s)) (g s)‖
                = ‖convOp p b (convOp p (integralResolventKernel b β (r - s)) (g s))‖ := by
                  rw [map_mul]; rfl
              _ ≤ ‖b‖ * ‖convOp p (integralResolventKernel b β (r - s)) (g s)‖ :=
                  ((convOp p b).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (norm_convOp_le p b) (norm_nonneg _))
              _ ≤ C₀ * (r - s) ^ (β - 1) := by
                  simpa only [C₀, mul_assoc] using mul_le_mul_of_nonneg_left hbd_in
                    (norm_nonneg b)
          · simp only [gdom, indicator_of_notMem hsr, norm_zero, le_rfl]
        have hint_dom : ∫ s, gdom s ∂μ =
            ((t - r) ^ (β - 1) / Real.Gamma β) * (C₀ * (r ^ β / β)) := by
          dsimp only [gdom]
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2.le),
            integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_const_mul,
            TauCeti.integral_sub_rpow (r := β - 1) (by linarith) 0 r, sub_zero, sub_add_cancel]
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          hgdom_int hle_dom).trans (hint_dom.trans_le ?_)
        have hC₀_nn : 0 ≤ C₀ := mul_nonneg (norm_nonneg b) (mul_nonneg hml_nn hM_nn)
        have hr_pow : r ^ β / β ≤ t ^ β / β :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.1.le hr.2.le hβ0.le) hβ0.le
        calc ((t - r) ^ (β - 1) / Real.Gamma β) * (C₀ * (r ^ β / β))
            ≤ ((t - r) ^ (β - 1) / Real.Gamma β) * (C₀ * (t ^ β / β)) := by gcongr
          _ = C₁ * (t - r) ^ (β - 1) := by dsimp only [C₁]; rw [div_eq_mul_inv]; ring
    have hK_prod : Integrable K (μ.prod μ) := by rw [Measure.prod_restrict]; exact hK_int
    have hf₂_fub : riemannLiouvilleIntegral β 0 f₂ t =
        ∫ s in Set.Ioo 0 t, ∫ r in Set.Ioo 0 t, K (r, s) := by
      have hf₂_eq : riemannLiouvilleIntegral β 0 f₂ t =
          ∫ r in Set.Ioo 0 t, ∫ s in Set.Ioo 0 t, K (r, s) := by
        rw [riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hslice : ∫ s in Set.Ioo 0 t, K (r, s) = ∫ s in Set.Ioo 0 t, (Set.Ioo 0 r).indicator
            (fun s ↦ ((t - r) ^ (β - 1) / Real.Gamma β) •
              convOp p (b * integralResolventKernel b β (r - s)) (g s)) s :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_r r hr s hs
        rw [hslice, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hr.2.le), integral_smul]
        congr 1
        have hi := intervalIntegrable_convOp_integralResolventKernel p b hβ0 hβ1 hg
          ⟨hr.1.le, hr.2.le.trans ht.2⟩
        dsimp only [f₂, u₂]
        rw [← (convOp p b).intervalIntegral_comp_comm hi, intervalIntegral.integral_of_le hr.1.le,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [map_mul]; rfl
      exact hf₂_eq.trans (integral_integral_swap hK_prod)
    have hK_slice_s : ∀ s ∈ Set.Ioo 0 t, ∫ r in Set.Ioo 0 t, K (r, s) =
        convOp p (integralResolventKernel b β (t - s)) (g s) -
          ((t - s) ^ (β - 1) / Real.Gamma β) • g s := by
      intro s hs
      have hslice : ∫ r in Set.Ioo 0 t, K (r, s) = ∫ r in Set.Ioo 0 t, (Set.Ioo s t).indicator
          (fun r ↦ ((t - r) ^ (β - 1) / Real.Gamma β) •
            convOp p (b * integralResolventKernel b β (r - s)) (g s)) r := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        by_cases hsr : s < r
        · dsimp only [K, K₀]
          rw [indicator_of_mem (show (r, s) ∈ U from ⟨⟨hr, hs⟩, hsr⟩),
            indicator_of_mem (show r ∈ Set.Ioo s t from ⟨hsr, hr.2⟩),
            hgext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
        · dsimp only [K]
          rw [indicator_of_notMem (show (r, s) ∉ U from fun h ↦ hsr h.2),
            indicator_of_notMem (show r ∉ Set.Ioo s t from fun h ↦ hsr h.1)]
      rw [hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_left hs.1.le)]
      let evg : ConvL1 →L[ℝ] lpSeq p :=
        (ContinuousLinearMap.apply ℝ (lpSeq p) (g s)).comp convCLM
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hres := congrArg evg (integralResolventKernel_resolvent_eq b hβ0 hβ1 hts)
      rw [map_add, ← evg.intervalIntegral_comp_comm
        (intervalIntegrable_rpow_mul_b_integralResolventKernel b hβ0 hβ1 hts)] at hres
      have hev1 : evg (((t - s) ^ (β - 1) / Real.Gamma β) • (1 : ConvL1)) =
          ((t - s) ^ (β - 1) / Real.Gamma β) • g s := by
        rw [map_smul]; congr 1; change convOp p 1 (g s) = g s; rw [map_one]; rfl
      have hshift : ∫ w in (0 : ℝ)..(t - s),
            evg (((t - s - w) ^ (β - 1) / Real.Gamma β) • (b * integralResolventKernel b β w)) =
          ∫ r in Set.Ioo s t, ((t - r) ^ (β - 1) / Real.Gamma β) •
            convOp p (b * integralResolventKernel b β (r - s)) (g s) := by
        have hc := intervalIntegral.integral_comp_sub_right (fun w : ℝ ↦
          evg (((t - s - w) ^ (β - 1) / Real.Gamma β) • (b * integralResolventKernel b β w))) s
          (a := s) (b := t)
        simp only [sub_self] at hc
        rw [← hc, intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [show t - s - (r - s) = t - r by ring, map_smul]; rfl
      rw [hev1, hshift] at hres
      exact eq_sub_of_add_eq' hres.symm
    have hpart23 :
        riemannLiouvilleIntegral β 0 f₂ t + riemannLiouvilleIntegral β 0 g t = u₂ t := by
      rw [hf₂_fub, riemannLiouvilleIntegral_def, ← integral_add hK_prod.integral_prod_right hintg]
      have hsum_fn : ∫ s in Set.Ioo 0 t, ((∫ r in Set.Ioo 0 t, K (r, s)) +
            ((t - s) ^ (β - 1) / Real.Gamma β) • g s) =
          ∫ s in Set.Ioo 0 t, convOp p (integralResolventKernel b β (t - s)) (g s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hK_slice_s s hs, sub_add_cancel]
      rw [hsum_fn, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le]
    rw [hsplit, hpart1, hpart23]
    dsimp only [u, u₁, u₂]; rw [linearMild_def]; abel

/-- Riemann–Liouville fractional derivative of `fun r ↦ linearMild p b β φ g r - φ` on $(0, T)$
for $0 < \beta < 1$. -/
theorem riemannLiouvilleDeriv_linearMild_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    riemannLiouvilleDeriv β 0 (fun r ↦ linearMild p b β φ g r - φ) t =
      convOp p b (linearMild p b β φ g t) + g t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  let F : ℝ → lpSeq p := fun r ↦ convOp p b (linearMild p b β φ g r) + g r
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    ((convOp p b).continuous.comp_continuousOn
      (continuousOn_linearMild p b hβ0 hβ1.le φ hg)).add hg
  have hvol := riemannLiouvilleIntegral_linearMild p b hβ0 hβ1.le hT φ hg
  have hev : riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ linearMild p b β φ g r - φ) =ᶠ[𝓝 t]
      riemannLiouvilleIntegral (1 - β) 0 (riemannLiouvilleIntegral β 0 F) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact riemannLiouvilleIntegral_congr fun r hr ↦ (hvol r ⟨hr.1.le, hr.2.le.trans hy.2.le⟩).symm
  rw [riemannLiouvilleDeriv_def, hev.deriv_eq]
  exact riemannLiouvilleDeriv_riemannLiouvilleIntegral hβ0 hβ1 hF_cont ht

/-- Caputo fractional derivative of `linearMild p b β φ g` on $(0, T)$ for $0 < \beta < 1$ when
`linearMild p b β φ g` is $C^1$ on $[0, T]$. -/
theorem caputoDeriv_linearMild_of_contDiffOn (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hu : ContDiffOn ℝ 1 (linearMild p b β φ g) (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    caputoDeriv β 0 (linearMild p b β φ g) t = convOp p b (linearMild p b β φ g t) + g t := by
  let v : ℝ → lpSeq p := fun r ↦ linearMild p b β φ g r - φ
  have hvC1 : ContDiffOn ℝ 1 v (Set.Icc 0 T) := hu.sub contDiffOn_const
  have hv0 : v 0 = 0 := by dsimp only [v]; rw [linearMild_zero p b hβ0 hβ1.le φ g, sub_self]
  have hbridge := riemannLiouvilleDeriv_eq_caputoDeriv_add hβ1 hvC1 ht
  rw [hv0, smul_zero, add_zero] at hbridge
  have hcap_eq : caputoDeriv β 0 v t = caputoDeriv β 0 (linearMild p b β φ g) t := by
    rw [caputoDeriv_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hdiff : DifferentiableAt ℝ (linearMild p b β φ g) s :=
      (hu.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 (hs.2.trans ht.2))
    exact (hdiff.hasDerivAt.sub_const φ).deriv
  rw [← hcap_eq, ← hbridge]
  exact riemannLiouvilleDeriv_linearMild_sub p b hβ0 hβ1 φ hg ht

/-- Classical derivative of `linearMild p b 1 φ g` on $(0, T)$ when `g` is continuous on
$[0, T]$. -/
theorem hasDerivAt_linearMild_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {T : ℝ} (φ : lpSeq p)
    {g : ℝ → lpSeq p} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (linearMild p b 1 φ g) (convOp p b (linearMild p b 1 φ g t) + g t) t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  let F : ℝ → lpSeq p := fun r ↦ convOp p b (linearMild p b 1 φ g r) + g r
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    ((convOp p b).continuous.comp_continuousOn
      (continuousOn_linearMild p b zero_lt_one le_rfl φ hg)).add hg
  obtain ⟨Fext, hFext_cont, hFext_eq, -⟩ := exists_continuous_eqOn_Icc_norm_le hT hF_cont
  have hvol := riemannLiouvilleIntegral_linearMild p b zero_lt_one le_rfl hT φ hg
  have hev : linearMild p b 1 φ g =ᶠ[𝓝 t] fun y ↦ φ + ∫ r in (0 : ℝ)..y, Fext r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hvy := hvol y ⟨hy.1.le, hy.2.le⟩
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1.le] at hvy
    have hint_eq : ∫ r in (0 : ℝ)..y, F r = ∫ r in (0 : ℝ)..y, Fext r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hy.1.le] at hr
      exact (hFext_eq ⟨hr.1, hr.2.trans hy.2.le⟩).symm
    rw [hint_eq] at hvy
    exact eq_add_of_sub_eq' hvy.symm
  have hd : HasDerivAt (fun y : ℝ ↦ φ + ∫ r in (0 : ℝ)..y, Fext r) (Fext t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hFext_cont.intervalIntegrable 0 t)
      hFext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hFext_cont.continuousAt).const_add φ
  rw [hFext_eq (Ioo_subset_Icc_self ht)] at hd
  exact hd.congr_of_eventuallyEq hev

private lemma eq_linearMild_of_riemannLiouvilleIntegral (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1)
    {β T : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : 0 ≤ T) {φ : lpSeq p} {u g : ℝ → lpSeq p}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hvol : ∀ t ∈ Set.Icc 0 T,
      riemannLiouvilleIntegral β 0 (fun s ↦ convOp p b (u s) + g s) t = u t - φ) :
    ∀ t ∈ Set.Icc 0 T, u t = linearMild p b β φ g t := by
  let v := linearMild p b β φ g
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := continuousOn_linearMild p b hβ0 hβ1 φ hg
  have hv_vol := riemannLiouvilleIntegral_linearMild p b hβ0 hβ1 hT φ hg
  let ψ : ℝ → ℝ := fun t ↦ ‖u t - v t‖
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) := (hu.sub hv_cont).norm
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hψ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hψ_bd : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ t ∧ ψ t ≤ M := fun t ht ↦
    ⟨norm_nonneg _, by simpa only [ψ, norm_norm] using hM t ht⟩
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hψ_ineq : ∀ t ∈ Set.Icc 0 T,
      ψ t ≤ (‖b‖ / Real.Gamma β) * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * ψ s := by
    intro t ht
    have hdiff : u t - v t = riemannLiouvilleIntegral β 0 (fun s ↦ convOp p b (u s - v s)) t := by
      have hint_u : RiemannLiouvilleIntegrable β 0 (fun s ↦ convOp p b (u s) + g s) t :=
        ((((convOp p b).continuous.comp_continuousOn hu).add hg).mono
          (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hβ0
      have hint_v : RiemannLiouvilleIntegrable β 0 (fun s ↦ convOp p b (v s) + g s) t :=
        ((((convOp p b).continuous.comp_continuousOn hv_cont).add hg).mono
          (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hβ0
      rw [show u t - v t = (u t - φ) - (v t - φ) by abel, ← hvol t ht, ← hv_vol t ht,
        ← riemannLiouvilleIntegral_sub hint_u hint_v]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by
        dsimp only [Pi.sub_apply]; rw [map_sub]; abel
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [ψ, hdiff]
    · have hdom_M : IntegrableOn
          (fun s : ℝ ↦ (‖b‖ / Real.Gamma β * M) * (t - s) ^ (β - 1)) (Set.Ioo 0 t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
          ((TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).const_mul _)
      have hdom : IntegrableOn
          (fun s : ℝ ↦ (‖b‖ / Real.Gamma β) * ((t - s) ^ (β - 1) * ψ s)) (Set.Ioo 0 t) := by
        refine hdom_M.mono' ((continuousOn_const.mul
          ((((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const fun _ hs ↦
            Or.inl (sub_pos.mpr hs.2).ne').mul (hψ_cont.mono (Ioo_subset_Icc_self.trans
              (Icc_subset_Icc_right ht.2))))).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hψs := hψ_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg b) hG.le)
          (mul_nonneg (Real.rpow_nonneg hts.le _) hψs.1))]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψs.2
          (Real.rpow_nonneg hts.le _)) (div_nonneg (norm_nonneg b) hG.le)).trans_eq (by ring)
      have hbd : ‖riemannLiouvilleIntegral β 0 (fun s ↦ convOp p b (u s - v s)) t‖ ≤
          ∫ s in Set.Ioo 0 t, (‖b‖ / Real.Gamma β) * ((t - s) ^ (β - 1) * ψ s) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)]
        refine (mul_le_mul_of_nonneg_left (((convOp p b).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_convOp_le p b) (norm_nonneg _)))
          (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)).trans_eq (by ring)
      dsimp only [ψ]; rw [hdiff]
      refine hbd.trans_eq ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1]
  have hzero := volterra_rpow_gronwall_zero hβ0 (div_nonneg (norm_nonneg b) hG.le) hT hM_nn
    hψ_meas hψ_bd hψ_ineq
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (hzero t ht))

/-- Uniqueness / mild-solution equivalence for the Banach-space Caputo Cauchy problem on
$[0, T]$ with $0 < \beta < 1$. -/
theorem eq_linearMild_of_caputoDeriv (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) {φ : lpSeq p} {u g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (heq : ∀ t ∈ Set.Ioo 0 T, caputoDeriv β 0 u t = convOp p b (u t) + g t) :
    ∀ t ∈ Set.Icc 0 T, u t = linearMild p b β φ g t := by
  refine eq_linearMild_of_riemannLiouvilleIntegral p b hβ0 hβ1.le hT hu.continuousOn hg
    fun t ht ↦ ?_
  have hcap := riemannLiouvilleIntegral_caputoDeriv hβ0 hβ1 hu ht
  rw [hu0] at hcap
  rw [← hcap]
  exact riemannLiouvilleIntegral_congr fun s hs ↦ (heq s ⟨hs.1, hs.2.trans_le ht.2⟩).symm

/-- Uniqueness / mild-solution equivalence for the classical ($\beta = 1$) Cauchy problem on
$[0, T]$. -/
theorem eq_linearMild_one_of_hasDerivAt (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {T : ℝ}
    (hT : 0 ≤ T) {φ : lpSeq p} {u g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (heq : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (convOp p b (u t) + g t) t) :
    ∀ t ∈ Set.Icc 0 T, u t = linearMild p b 1 φ g t := by
  refine eq_linearMild_of_riemannLiouvilleIntegral p b zero_lt_one le_rfl hT hu hg fun t ht ↦ ?_
  have hint : IntervalIntegrable (fun s : ℝ ↦ convOp p b (u s) + g s) volume 0 t :=
    ((((convOp p b).continuous.comp_continuousOn hu).add hg).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ heq s ⟨hs.1, hs.2.trans_le ht.2⟩) hint
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1, hftc, hu0]

/-- Coordinatewise $\ell^\infty(\mathbb{Z})$ Caputo mild-solution equivalence on $[0, T]$ for
$0 < \beta < 1$. -/
theorem eq_linearMild_infty_of_coord_caputo (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) {φ : lpSeq ∞} {u g : ℝ → lpSeq ∞}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (huC1 : ∀ n : ℤ, ContDiffOn ℝ 1 (fun t : ℝ ↦ u t n) (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      caputoDeriv β 0 (fun s : ℝ ↦ u s n) t = (convOp ∞ b (u t)) n + g t n) :
    ∀ t ∈ Set.Icc 0 T, u t = linearMild ∞ b β φ g t := by
  refine eq_linearMild_of_riemannLiouvilleIntegral ∞ b hβ0 hβ1.le hT hu hg fun t ht ↦ ?_
  have hint : RiemannLiouvilleIntegrable β 0 (fun s : ℝ ↦ convOp ∞ b (u s) + g s) t :=
    ((((convOp ∞ b).continuous.comp_continuousOn hu).add hg).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hβ0
  ext n
  let ev : lpSeq ∞ →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n
  have hcoord : (riemannLiouvilleIntegral β 0 (fun s : ℝ ↦ convOp ∞ b (u s) + g s) t) n =
      riemannLiouvilleIntegral β 0 (fun s : ℝ ↦ (convOp ∞ b (u s)) n + g s n) t := by
    change ev (∫ s in Set.Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) •
        (convOp ∞ b (u s) + g s)) = _
    rw [← ev.integral_comp_comm hint, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [map_smul]; rfl
  have hcap := riemannLiouvilleIntegral_caputoDeriv hβ0 hβ1 (huC1 n) ht
  have hcongr : riemannLiouvilleIntegral β 0 (fun s : ℝ ↦ (convOp ∞ b (u s)) n + g s n) t =
      riemannLiouvilleIntegral β 0 (caputoDeriv β 0 (fun s : ℝ ↦ u s n)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ (heq s ⟨hs.1, hs.2.trans_le ht.2⟩ n).symm
  rw [hcoord, hcongr, hcap, hu0]; rfl

/-- Coordinatewise $\ell^\infty(\mathbb{Z})$ classical ($\beta = 1$) mild-solution equivalence on
$[0, T]$. -/
theorem eq_linearMild_infty_one_of_coord_hasDerivAt (b : ConvL1) {T : ℝ} (hT : 0 ≤ T)
    {φ : lpSeq ∞} {u g : ℝ → lpSeq ∞} (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (hg : ContinuousOn g (Set.Icc 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      HasDerivAt (fun s : ℝ ↦ u s n) ((convOp ∞ b (u t)) n + g t n) t) :
    ∀ t ∈ Set.Icc 0 T, u t = linearMild ∞ b 1 φ g t := by
  refine eq_linearMild_of_riemannLiouvilleIntegral ∞ b zero_lt_one le_rfl hT hu hg fun t ht ↦ ?_
  have hint : IntervalIntegrable (fun s : ℝ ↦ convOp ∞ b (u s) + g s) volume 0 t :=
    ((((convOp ∞ b).continuous.comp_continuousOn hu).add hg).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  ext n
  let ev : lpSeq ∞ →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n
  have hcoord : (riemannLiouvilleIntegral 1 0 (fun s : ℝ ↦ convOp ∞ b (u s) + g s) t) n =
      ∫ s in (0 : ℝ)..t, ((convOp ∞ b (u s)) n + g s n) := by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1]
    change ev (∫ s in (0 : ℝ)..t, (convOp ∞ b (u s) + g s)) = _
    rw [← ev.intervalIntegral_comp_comm hint]
    rfl
  have hint_n : IntervalIntegrable (fun s : ℝ ↦ (convOp ∞ b (u s)) n + g s n) volume 0 t :=
    (ev.continuous.comp_continuousOn
      ((((convOp ∞ b).continuous.comp_continuousOn hu).add hg).mono
        (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hu_n : ContinuousOn (fun s : ℝ ↦ u s n) (Set.Icc 0 t) :=
    ev.continuous.comp_continuousOn (hu.mono (Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_n
    (fun s hs ↦ heq s ⟨hs.1, hs.2.trans_le ht.2⟩ n) hint_n
  rw [hcoord, hftc, hu0]; rfl

end Papers.arxiv_2207_14110
