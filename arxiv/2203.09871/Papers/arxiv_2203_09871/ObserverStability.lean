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

public import Papers.arxiv_2203_09871.ObserverGenerator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Exponential Stability for the Observer-Based Controller

Nominal closed-loop exponential stability (`generalObserverClosedLoop_isExponentiallyStable`,
Part (a) of Theorem 3.2 in Paunonen and Humaloja 2022, `arXiv:2203.09871v1`) for
`generalObserverController` under `FeedbackStabilizable`, the Sylvester frequency-domain regulator
identity, and exponential stability of $G_1 + B_1 K_1$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Exponential Convolution and Internal-Model ODE Helpers -/

private theorem mul_exp_two_le_exp_one {μ t : ℝ} (hμ : μ < 0) :
    t * Real.exp (2 * μ * t) ≤ (1 / (-μ)) * Real.exp (μ * t) := by
  have hpos : 0 < -μ := neg_pos.mpr hμ
  have h1 : (-μ) * t ≤ Real.exp ((-μ) * t) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((-μ) * t))
  have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.exp_nonneg (2 * μ * t)) hpos.le)
  have hlhs : ((-μ) * t) * (Real.exp (2 * μ * t) / (-μ)) = t * Real.exp (2 * μ * t) := by
    rw [← mul_div_assoc, mul_assoc (-μ) t, mul_div_cancel_left₀ _ hpos.ne']
  have hrhs : Real.exp ((-μ) * t) * (Real.exp (2 * μ * t) / (-μ)) =
      (1 / (-μ)) * Real.exp (μ * t) := by
    rw [div_eq_mul_one_div, ← mul_assoc, ← Real.exp_add]
    have hexp : (-μ) * t + 2 * μ * t = μ * t := by ring
    rw [hexp]; ring
  linarith

private theorem duhamel_exp_decay_bound {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup Z} {ω1 M1 ω2 Cf : ℝ}
    (hb : S.HasGrowthBound ω1 M1) (hω1 : ω1 < 0) (hω2 : ω2 < 0) (hCf : 0 ≤ Cf)
    (z0 : Z) {f : ℝ → Z} (hf : MemL2Loc f)
    (hf_le : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ Cf * Real.exp (ω2 * s)) :
    let μ := (1 / 2 : ℝ) * max ω1 ω2
    ∀ {t : ℝ}, 0 ≤ t →
      ‖S.realOperator t z0 + duhamelIntegral S f t‖ ≤
        (M1 * ‖z0‖ + M1 * Cf * (1 / (-μ))) * Real.exp (μ * t) := by
  intro μ t ht
  have hμ_neg : μ < 0 := by
    dsimp [μ]; linarith [max_lt hω1 hω2]
  have hM1_nn : 0 ≤ M1 := zero_le_one.trans hb.one_le
  have hω1_le : ω1 ≤ 2 * μ := by dsimp [μ]; linarith [le_max_left ω1 ω2]
  have hω2_le : ω2 ≤ 2 * μ := by dsimp [μ]; linarith [le_max_right ω1 ω2]
  have hω1_mu : ω1 ≤ μ := by dsimp [μ]; linarith [le_max_left ω1 ω2, max_lt hω1 hω2]
  have horb : ‖S.realOperator t z0‖ ≤ (M1 * ‖z0‖) * Real.exp (μ * t) := by
    calc ‖S.realOperator t z0‖
        ≤ M1 * Real.exp (ω1 * t) * ‖z0‖ :=
          ((S.realOperator t).le_opNorm z0).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z0))
      _ ≤ M1 * Real.exp (μ * t) * ‖z0‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω1_mu ht)) hM1_nn)
            (norm_nonneg z0)
      _ = (M1 * ‖z0‖) * Real.exp (μ * t) := by ring
  have hdu : ‖duhamelIntegral S f t‖ ≤
      (M1 * Cf * (1 / (-μ))) * Real.exp (μ * t) := by
    calc ‖duhamelIntegral S f t‖
        ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (f s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc 0 t, M1 * Cf * Real.exp (2 * μ * t) := by
          refine integral_mono_ae (integrableOn_duhamel_integrand S hf ht).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
          have hexp_le : Real.exp (ω1 * (t - s)) * Real.exp (ω2 * s) ≤
              Real.exp (2 * μ * t) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith [hs.1, hts, hω1_le, hω2_le]
          calc ‖S.realOperator (t - s) (f s)‖
              ≤ (M1 * Real.exp (ω1 * (t - s))) * (Cf * Real.exp (ω2 * s)) :=
                ((S.realOperator (t - s)).le_opNorm (f s)).trans
                  (mul_le_mul (hb.bound (t - s) hts) (hf_le s hs.1.le) (norm_nonneg _)
                    (mul_nonneg hM1_nn (Real.exp_nonneg _)))
            _ = M1 * Cf * (Real.exp (ω1 * (t - s)) * Real.exp (ω2 * s)) := by ring
            _ ≤ M1 * Cf * Real.exp (2 * μ * t) :=
                mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hM1_nn hCf)
      _ = M1 * Cf * (t * Real.exp (2 * μ * t)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht, smul_eq_mul]; ring
      _ ≤ M1 * Cf * ((1 / (-μ)) * Real.exp (μ * t)) :=
          mul_le_mul_of_nonneg_left (mul_exp_two_le_exp_one hμ_neg) (mul_nonneg hM1_nn hCf)
      _ = (M1 * Cf * (1 / (-μ))) * Real.exp (μ * t) := by ring
  calc ‖S.realOperator t z0 + duhamelIntegral S f t‖
      ≤ ‖S.realOperator t z0‖ + ‖duhamelIntegral S f t‖ := norm_add_le _ _
    _ ≤ (M1 * ‖z0‖) * Real.exp (μ * t) + (M1 * Cf * (1 / (-μ))) * Real.exp (μ * t) :=
        add_le_add horb hdu
    _ = (M1 * ‖z0‖ + M1 * Cf * (1 / (-μ))) * Real.exp (μ * t) := by ring

/-- First-component ODE integral identity for any controller trajectory of
`generalObserverController`. -/
theorem generalObserver_fst_ode {Z0 X U Y : Type*}
    [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    {z0 : GeneralObserverSpace Z0 X} {e : ℝ → Y} {z : ℝ → GeneralObserverSpace Z0 X}
    (hctrl : (generalObserverController stab G1 G2 K1 K2).IsControllerTrajectory z0 e z)
    {t : ℝ} (ht : 0 ≤ t) :
    (WithLp.ofLp (z t)).1 - (WithLp.ofLp z0).1 =
      ∫ s in Ioc 0 t, (G1 (WithLp.ofLp (z s)).1 + G2 (e s)) := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  have hz_eq : EqOn z (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) :=
    (ctrl.eq_mildState_of_isControllerTrajectory hctrl).trans
      (generalObserverController_mildState_eq_volterra stab G1 G2 K1 K2 z0 hctrl.1)
  obtain ⟨_, _, _, hode, _⟩ := observerVolterra_obs_weak stab G1 G2 K1 K2 z0 hctrl.1
  have h1 := hode t ht
  dsimp only at h1
  rw [← hz_eq ht] at h1
  refine h1.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
  rw [← hz_eq hs.1.le]

/-! ### 2. Stabilized State-Feedback Input Map $\Phi_{K, t}$ and Discrete Exponential Decay -/

section StateFeedbackInputMap

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y}
  (stab : FeedbackStabilizable sys)

private theorem stateFeedback_realOperator_eq_mild (x0 : X) {t : ℝ} (ht : 0 ≤ t) :
    stab.stateFeedbackSemigroup.realOperator t x0 =
      sys.semigroup.realOperator t x0 +
        sys.controlChannel.inputMap t
          (fun s ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0)) := by
  let xK : ℝ → X := fun s ↦ stab.stateFeedbackSemigroup.realOperator s x0
  have hxK_cont : ContinuousOn xK (Ici 0) :=
    stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0
  have huK_l2 : MemL2Loc (fun s ↦ stab.K0 (xK s)) :=
    (MemL2Loc.of_continuousOn hxK_cont).comp_clm stab.K0
  have h := weak_plant_eq_mild sys hxK_cont
    (show xK 0 = x0 by
      dsimp only [xK]
      rw [stab.stateFeedbackSemigroup.realOperator_zero, ContinuousLinearMap.id_apply])
    huK_l2 (MemL2Loc.zero : MemL2Loc 0)
    (fun s phi hs ↦ by
      have hmild := stab.stateFeedbackSemigroup.isMildSolution_realOperator x0
      have hmem_r := hmild.integral_mem_domain hs
      have hmap_r := hmild.map_integral_eq_sub hs
      have hmem_c : (∫ r in Ioc 0 s, xK r) ∈
          (stab.stateFeedbackSemigroup.complexGenerator
            stab.stateFeedback_isComplexLinear).domain := by
        rw [stab.stateFeedbackSemigroup.complexGenerator_domain,
          stab.stateFeedbackSemigroup.mem_complexDomain_iff,
          ← stab.stateFeedbackSemigroup.generator_domain]
        exact hmem_r
      have hmap_c :
          (stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear)
            ⟨∫ r in Ioc 0 s, xK r, hmem_c⟩ = xK s - x0 := by
        rw [stab.stateFeedbackSemigroup.complexGenerator_apply]
        exact hmap_r
      have hw := stab.stateFeedback_generator_weak ⟨∫ r in Ioc 0 s, xK r, hmem_c⟩ phi
      rw [hmap_c] at hw
      have hi_x : IntegrableOn xK (Ioc 0 s) volume :=
        ((hxK_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi_u : IntegrableOn (fun r ↦ stab.K0 (xK r)) (Ioc 0 s) volume :=
        stab.K0.integrable_comp hi_x
      have hK_comm : stab.K0 (∫ r in Ioc 0 s, xK r) = ∫ r in Ioc 0 s, stab.K0 (xK r) :=
        (stab.K0.integral_comp_comm hi_x).symm
      rw [hw, hK_comm, inner_integral_left hi_x, inner_integral_left hi_u,
        ← integral_add (integrable_inner_left hi_x _) (integrable_inner_left hi_u _)]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      simp only [Pi.zero_apply, inner_zero_left, add_zero]) ht
  simpa only [Pi.zero_apply, map_zero, integral_zero, add_zero] using h

private def stateFeedbackPsi (t : ℝ) (v : ℝ → X) : X :=
  sys.controlChannel.inputMap t (fun s ↦ stab.K0 (v s))

private theorem stateFeedbackPsi_volterra :
    (∀ N : ℕ, ∃ K_N : ℝ, 0 ≤ K_N ∧ ∀ {g0 v : ℝ → X},
      ContinuousOn g0 (Ici 0) → ContinuousOn v (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → v t = g0 t + stateFeedbackPsi stab t v) →
      ∀ {M0 : ℝ}, 0 ≤ M0 → (∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖g0 t‖ ≤ M0) →
      ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖v t‖ ≤ K_N * M0) ∧
    ∀ {g0 : ℝ → X}, ContinuousOn g0 (Ici 0) →
      ∃ v : ℝ → X, ContinuousOn v (Ici 0) ∧ (∀ t : ℝ, t ≤ 0 → v t = g0 0) ∧
        (∀ t : ℝ, 0 ≤ t → v t = g0 t + stateFeedbackPsi stab t v) ∧
        ∀ v' : ℝ → X, ContinuousOn v' (Ici 0) →
          (∀ t : ℝ, 0 ≤ t → v' t = g0 t + stateFeedbackPsi stab t v') → EqOn v' v (Ici 0) := by
  refine exists_volterraFixedPoint (stateFeedbackPsi stab)
    (fun v ↦ sys.controlChannel.inputMap_zero_time _)
    (fun {t v1 v2} ht _ _ heq ↦ sys.controlChannel.inputMap_congr ht (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact congrArg stab.K0 (heq ⟨hs.1.le, hs.2⟩)))
    (fun {t v1 v2} _ hv1 hv2 ↦ by
      have h1 := (MemL2Loc.of_continuousOn hv1).comp_clm stab.K0
      have h2 := (MemL2Loc.of_continuousOn hv2).comp_clm stab.K0
      dsimp only [stateFeedbackPsi]
      have hsub : (fun s ↦ stab.K0 (v1 s - v2 s)) =
          fun s ↦ stab.K0 (v1 s) - stab.K0 (v2 s) := funext fun s ↦ map_sub stab.K0 _ _
      rw [hsub, sys.controlChannel.inputMap_sub t h1 h2])
    (fun {v} hv ↦ sys.controlChannel.inputMap_continuousOn
      ((MemL2Loc.of_continuousOn hv).comp_clm stab.K0))
    (fun N ↦ ?_)
  obtain ⟨CN, hCN_nn, hbN⟩ := sys.controlChannel.inputMap_bound_nat N
  refine ⟨CN * ‖stab.K0‖, mul_nonneg hCN_nn (norm_nonneg _), fun {t v} ht htN hv ↦ ?_⟩
  have hv_l2 := MemL2Loc.of_continuousOn hv
  have hu_l2 := hv_l2.comp_clm stab.K0
  have hb := hbN ht htN hu_l2
  have hm : (∫ s in Ioc 0 t, ‖stab.K0 (v s)‖ ^ 2) ≤
      ‖stab.K0‖ ^ 2 * ∫ s in Ioc 0 t, ‖v s‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hu_l2.integrableOn_norm_sq ht)
      ((hv_l2.integrableOn_norm_sq ht).const_mul _) ?_
    filter_upwards with s
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (stab.K0.le_opNorm (v s)) 2
  calc ‖stateFeedbackPsi stab t v‖ ^ 2
      ≤ CN ^ 2 * (‖stab.K0‖ ^ 2 * ∫ s in Ioc 0 t, ‖v s‖ ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg CN))
    _ = (CN * ‖stab.K0‖) ^ 2 * ∫ s in Ioc 0 t, ‖v s‖ ^ 2 := by ring

private def stateFeedbackInputMap (u : ℝ → U) (t : ℝ) : X :=
  @dite (ℝ → X) (MemL2Loc u) (Classical.propDecidable _)
    (fun hu ↦ (stateFeedbackPsi_volterra stab).2
      (sys.controlChannel.inputMap_continuousOn hu) |>.choose)
    (fun _ ↦ 0) t

private theorem stateFeedbackInputMap_spec {u : ℝ → U} (hu : MemL2Loc u) :
    ContinuousOn (stateFeedbackInputMap stab u) (Ici 0) ∧
    (∀ t : ℝ, t ≤ 0 → stateFeedbackInputMap stab u t = 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      stateFeedbackInputMap stab u t =
        sys.controlChannel.inputMap t u +
          stateFeedbackPsi stab t (stateFeedbackInputMap stab u)) ∧
    ∀ v' : ℝ → X, ContinuousOn v' (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → v' t = sys.controlChannel.inputMap t u + stateFeedbackPsi stab t v') →
      EqOn v' (stateFeedbackInputMap stab u) (Ici 0) := by
  have heq : stateFeedbackInputMap stab u =
      ((stateFeedbackPsi_volterra stab).2
        (sys.controlChannel.inputMap_continuousOn hu)).choose := by
    funext t; exact congrFun (dite_eq_left_of_eq_true (eq_true hu)) t
  rw [heq]
  obtain ⟨hc, h0, hfp, hun⟩ :=
    ((stateFeedbackPsi_volterra stab).2 (sys.controlChannel.inputMap_continuousOn hu)).choose_spec
  refine ⟨hc, fun t ht ↦ ?_, hfp, hun⟩
  rw [h0 t ht, sys.controlChannel.inputMap_zero_time]

private theorem stateFeedbackInputMap_unit_bound :
    ∃ C_Kin : ℝ, 0 ≤ C_Kin ∧ ∀ {u : ℝ → U}, MemL2Loc u →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖stateFeedbackInputMap stab u t‖ ≤ C_Kin * Real.sqrt (∫ s in Ioc 0 1, ‖u s‖ ^ 2) := by
  obtain ⟨K0_v, hK0_nn, hap0⟩ := (stateFeedbackPsi_volterra stab).1 0
  obtain ⟨Cin, hCin_nn, hbin⟩ := sys.controlChannel.inputMap_bound_unit
  refine ⟨K0_v * Cin, mul_nonneg hK0_nn hCin_nn, fun {u} hu t ht ↦ ?_⟩
  obtain ⟨hv_cont, _, hv_fp, _⟩ := stateFeedbackInputMap_spec stab hu
  let M0 : ℝ := Cin * Real.sqrt (∫ s in Ioc 0 1, ‖u s‖ ^ 2)
  have hM0_nn : 0 ≤ M0 := mul_nonneg hCin_nn (Real.sqrt_nonneg _)
  have hg0_le : ∀ s ∈ Icc (0 : ℝ) ((0 : ℕ) + 1 : ℝ),
      ‖sys.controlChannel.inputMap s u‖ ≤ M0 := by
    intro s hs
    have hs1 : s ≤ 1 := by simpa using hs.2
    have hb1 := hbin hs.1 hs1 hu
    have hmono : (∫ r in Ioc 0 s, ‖u r‖ ^ 2) ≤ ∫ r in Ioc 0 1, ‖u r‖ ^ 2 :=
      setIntegral_mono_set (hu.integrableOn_norm_sq zero_le_one)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans hs1⟩)
    have hsq : ‖sys.controlChannel.inputMap s u‖ ^ 2 ≤ M0 ^ 2 := by
      dsimp only [M0]
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hb1.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg Cin))
    nlinarith [norm_nonneg (sys.controlChannel.inputMap s u)]
  have ht0 : t ∈ Icc (0 : ℝ) ((0 : ℕ) + 1 : ℝ) := by simpa using ht
  simpa only [M0, mul_assoc] using
    hap0 (sys.controlChannel.inputMap_continuousOn hu) hv_cont hv_fp hM0_nn hg0_le t ht0

private theorem stateFeedbackInputMap_cocycle {u : ℝ → U} (hu : MemL2Loc u)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stateFeedbackInputMap stab u (s + t) =
      stab.stateFeedbackSemigroup.realOperator s (stateFeedbackInputMap stab u t) +
        stateFeedbackInputMap stab (fun r ↦ u (r + t)) s := by
  obtain ⟨hv_cont, _, hv_fp, _⟩ := stateFeedbackInputMap_spec stab hu
  obtain ⟨hvsh_cont, _, hvsh_fp, _⟩ := stateFeedbackInputMap_spec stab (hu.shift ht)
  let vt := stateFeedbackInputMap stab u t
  let g_t : ℝ → X := fun q ↦
    sys.semigroup.realOperator q vt + sys.controlChannel.inputMap q (fun r ↦ u (r + t))
  have hgt_cont : ContinuousOn g_t (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici vt).add
      (sys.controlChannel.inputMap_continuousOn (hu.shift ht))
  obtain ⟨w_sol, _, _, _, hw_un⟩ := (stateFeedbackPsi_volterra stab).2 hgt_cont
  let w1 : ℝ → X := fun q ↦ stateFeedbackInputMap stab u (q + t)
  let w2 : ℝ → X := fun q ↦
    stab.stateFeedbackSemigroup.realOperator q vt +
      stateFeedbackInputMap stab (fun r ↦ u (r + t)) q
  have hw1_cont : ContinuousOn w1 (Ici 0) :=
    hv_cont.comp ((continuous_id.add continuous_const : Continuous fun q : ℝ ↦ q + t).continuousOn)
      (fun q (hq : 0 ≤ q) ↦ add_nonneg hq ht)
  have hw2_cont : ContinuousOn w2 (Ici 0) :=
    (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici vt).add hvsh_cont
  have hw1_eq : EqOn w1 w_sol (Ici 0) := hw_un w1 hw1_cont fun q hq ↦ by
    dsimp only [w1, g_t]
    rw [hv_fp (q + t) (add_nonneg hq ht)]
    dsimp only [stateFeedbackPsi]
    rw [sys.controlChannel.inputMap_cocycle hq ht hu,
      sys.controlChannel.inputMap_cocycle hq ht
        ((MemL2Loc.of_continuousOn hv_cont).comp_clm stab.K0)]
    have hvt_eq : vt = sys.controlChannel.inputMap t u +
        sys.controlChannel.inputMap t (fun r ↦ stab.K0 (stateFeedbackInputMap stab u r)) :=
      hv_fp t ht
    rw [hvt_eq, map_add]; abel
  have hw2_eq : EqOn w2 w_sol (Ici 0) := hw_un w2 hw2_cont fun q hq ↦ by
    dsimp only [w2, g_t, stateFeedbackPsi]
    have h1 := stateFeedback_realOperator_eq_mild stab vt hq
    have h2 := hvsh_fp q hq
    dsimp only [stateFeedbackPsi] at h2
    have hu1 := (MemL2Loc.of_continuousOn
      (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici vt)).comp_clm stab.K0
    have hu2 := (MemL2Loc.of_continuousOn hvsh_cont).comp_clm stab.K0
    have hadd_K : (fun r ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator r vt +
          stateFeedbackInputMap stab (fun τ ↦ u (τ + t)) r)) =
        fun r ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator r vt) +
          stab.K0 (stateFeedbackInputMap stab (fun τ ↦ u (τ + t)) r) :=
      funext fun r ↦ map_add stab.K0 _ _
    rw [hadd_K, sys.controlChannel.inputMap_add q hu1 hu2, h1, h2]
    abel
  exact (hw1_eq hs).trans (hw2_eq hs).symm

private theorem eq_stateFeedback_mild_of_weak {x0 : X} {x : ℝ → X} {u_tilde : ℝ → U}
    (hx_cont : ContinuousOn x (Ici 0)) (hx0 : x 0 = x0) (hu : MemL2Loc u_tilde)
    (hweak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪x t - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪x s, sys.generator.adjoint phi⟫_ℂ +
            ⟪stab.K0 (x s) + u_tilde s, sys.controlAdj phi⟫_ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    x t = stab.stateFeedbackSemigroup.realOperator t x0 +
      stateFeedbackInputMap stab u_tilde t := by
  let g0 : ℝ → X := fun s ↦ sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s u_tilde
  have hg0_cont : ContinuousOn g0 (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici x0).add
      (sys.controlChannel.inputMap_continuousOn hu)
  obtain ⟨w_sol, _, _, _, hw_un⟩ := (stateFeedbackPsi_volterra stab).2 hg0_cont
  have hx_K0_l2 := (MemL2Loc.of_continuousOn hx_cont).comp_clm stab.K0
  have hx_eq : EqOn x w_sol (Ici 0) := hw_un x hx_cont fun s hs ↦ by
    have hm := weak_plant_eq_mild sys hx_cont hx0 (hx_K0_l2.add hu)
      (MemL2Loc.zero : MemL2Loc 0)
      (fun r phi hr ↦ by simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hweak r phi hr)
      hs
    simp only [Pi.zero_apply, map_zero, integral_zero, add_zero] at hm
    rw [hm, sys.controlChannel.inputMap_add s hx_K0_l2 hu]
    dsimp only [g0, stateFeedbackPsi]; abel
  obtain ⟨hv_cont, _, hv_fp, _⟩ := stateFeedbackInputMap_spec stab hu
  let x_rhs : ℝ → X := fun s ↦
    stab.stateFeedbackSemigroup.realOperator s x0 + stateFeedbackInputMap stab u_tilde s
  have hxr_cont : ContinuousOn x_rhs (Ici 0) :=
    (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0).add hv_cont
  have hxr_eq : EqOn x_rhs w_sol (Ici 0) := hw_un x_rhs hxr_cont fun s hs ↦ by
    dsimp only [x_rhs, g0, stateFeedbackPsi]
    have h1 := stateFeedback_realOperator_eq_mild stab x0 hs
    have h2 := hv_fp s hs
    dsimp only [stateFeedbackPsi] at h2
    have hu1 := (MemL2Loc.of_continuousOn
      (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0)).comp_clm stab.K0
    have hu2 := (MemL2Loc.of_continuousOn hv_cont).comp_clm stab.K0
    have hadd_K : (fun r ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator r x0 +
          stateFeedbackInputMap stab u_tilde r)) =
        fun r ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator r x0) +
          stab.K0 (stateFeedbackInputMap stab u_tilde r) :=
      funext fun r ↦ map_add stab.K0 _ _
    rw [hadd_K, sys.controlChannel.inputMap_add s hu1 hu2, h1, h2]
    abel
  exact (hx_eq ht).trans (hxr_eq ht).symm

private theorem stateFeedbackInputMap_nat_sum {u : ℝ → U} (hu : MemL2Loc u) (N : ℕ) :
    stateFeedbackInputMap stab u (N : ℝ) =
      ∑ j ∈ Finset.range N,
        stab.stateFeedbackSemigroup.realOperator ((N - 1 - j : ℕ) : ℝ)
          (stateFeedbackInputMap stab (fun r ↦ u (r + (j : ℝ))) 1) := by
  induction N with
  | zero =>
    simpa using (stateFeedbackInputMap_spec stab hu).2.1 0 le_rfl
  | succ n ih =>
    have hn1 : ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) := by push_cast; ring
    rw [hn1, stateFeedbackInputMap_cocycle stab hu zero_le_one (Nat.cast_nonneg n), ih,
      map_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hcast : 1 + ((n - 1 - j : ℕ) : ℝ) = ((n + 1 - 1 - j : ℕ) : ℝ) := by
        have hnat : 1 + (n - 1 - j) = n + 1 - 1 - j := by omega
        exact_mod_cast hnat
      rw [← stab.stateFeedbackSemigroup.realOperator_add_apply 1 ((n - 1 - j : ℕ) : ℝ)
        zero_le_one (Nat.cast_nonneg _), hcast]
    · simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero,
        stab.stateFeedbackSemigroup.realOperator_zero, ContinuousLinearMap.id_apply]

end StateFeedbackInputMap

/-! ### 3. Part (a): Nominal Closed-Loop Exponential Stability -/

/-- **Part (a) of Theorem 3.2 (`generalObserverClosedLoop_isExponentiallyStable`)**: under
`FeedbackStabilizable`, the Sylvester frequency-domain identity for $(H_K, G_1, B_1, G_2)$, and
exponential stability of $G_1 + B_1 K_1$, the canonical closed-loop semigroup with
`generalObserverController stab G1 G2 K1 (stab.K0 + K1.comp HK)` is exponentially stable. -/
theorem generalObserverClosedLoop_isExponentiallyStable
    {Z0 X U U_d Y : Type*}
    [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (B1 : U →L[ℂ] Z0)
    (HK : X →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U)
    (h_sylv : ∀ (dx X_int : X) (U_int : U) (Y_int : Y),
      (∀ ω₀ : ℝ,
        stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) dx =
          ((ω₀ : ℂ) * Complex.I) • stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) X_int +
            stab.transferFunPK ((ω₀ : ℂ) * Complex.I) U_int - Y_int) →
      HK dx = G1 (HK X_int) + B1 U_int - G2 Y_int)
    (h_stab : IsExponentiallyStable
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((G1 + B1.comp K1).restrictScalars ℝ))) :
    let K2 := stab.K0 + K1.comp HK
    let ctrl := generalObserverController stab G1 G2 K1 K2
    IsExponentiallyStable (canonicalClosedLoop plant ctrl).semigroup := by
  intro K2 ctrl
  let cl := canonicalClosedLoop plant ctrl
  let S_GK := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
    ((G1 + B1.comp K1).restrictScalars ℝ)
  obtain ⟨hSGK_cl, hSGK_gen⟩ := ofBounded_complexLinear_and_generator (G1 + B1.comp K1)
  obtain ⟨MK, ωK, hMK_ge, hωK_neg, hbK⟩ := stab.stateFeedback_stable
  obtain ⟨ML, ωL, hML_ge, hωL_neg, hbL⟩ := stab.outputInjection_stable
  obtain ⟨MG, ωG, hMG_ge, hωG_neg, hbG⟩ := h_stab
  obtain ⟨CK_in, hCKin_nn, hKin_unit⟩ := stateFeedbackInputMap_unit_bound stab
  -- Exponential decay rates:
  let μ1 : ℝ := (1 / 2 : ℝ) * max ωG ωL
  have hμ1_neg : μ1 < 0 := by dsimp [μ1]; linarith [max_lt hωG_neg hωL_neg]
  have hωL_le_μ1 : ωL ≤ μ1 := by dsimp [μ1]; linarith [le_max_right ωG ωL, max_lt hωG_neg hωL_neg]
  let γ : ℝ := (1 / 2 : ℝ) * max ωK μ1
  have hγ_neg : γ < 0 := by dsimp [γ]; linarith [max_lt hωK_neg hμ1_neg]
  have hωK_le_2γ : ωK ≤ 2 * γ := by dsimp [γ]; linarith [le_max_left ωK μ1]
  have hμ1_le_2γ : μ1 ≤ 2 * γ := by dsimp [γ]; linarith [le_max_right ωK μ1]
  have hωK_le_γ : ωK ≤ γ := by dsimp [γ]; linarith [le_max_left ωK μ1, max_lt hωK_neg hμ1_neg]
  have hμ1_le_γ : μ1 ≤ γ := by dsimp [γ]; linarith [le_max_right ωK μ1, max_lt hωK_neg hμ1_neg]
  -- Explicit norm constants independent of `(x0, z0)` and `N`:
  have hMK_nn : 0 ≤ MK := zero_le_one.trans hMK_ge
  have hML_nn : 0 ≤ ML := zero_le_one.trans hML_ge
  have hMG_nn : 0 ≤ MG := zero_le_one.trans hMG_ge
  have hμ1_pos : 0 < -μ1 := neg_pos.mpr hμ1_neg
  have hγ_pos : 0 < -γ := neg_pos.mpr hγ_neg
  let C_err : ℝ := 2 * ML
  have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
  let C_z1 : ℝ := MG * (1 + ‖HK‖) + MG * (‖B1‖ * ‖K2‖ * C_err) * (1 / (-μ1))
  have hCz1_nn : 0 ≤ C_z1 := by dsimp only [C_z1]; positivity
  let C_u : ℝ := ‖K1‖ * C_z1 + ‖K2‖ * C_err
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  let C_sum : ℝ := MK * Real.exp (-2 * γ) * CK_in * C_u
  have hCsum_nn : 0 ≤ C_sum := by dsimp only [C_sum]; positivity
  -- Pointwise trajectory bound at every positive integer time `N`:
  have htraj_bound : ∀ (N : ℕ) (p : X × GeneralObserverSpace Z0 X),
      ‖cl.semigroup.realOperator (N : ℝ) p‖ ≤
        ((1 + ‖HK‖ + 1) * (MK + C_sum * (1 / (-γ))) + C_z1 + C_err) *
          Real.exp (γ * (N : ℝ)) * ‖p‖ := by
    intro N p
    obtain ⟨x, z, y, hp_tr, hc_tr, _, hunf_eq⟩ :=
      cl.closedLoop_wellPosed p.1 p.2 0 0 MemL2Loc.zero MemL2Loc.zero
    have hp_N : (x (N : ℝ), z (N : ℝ)) = cl.semigroup.realOperator (N : ℝ) p :=
      hunf_eq rfl rfl (N : ℝ) (Nat.cast_nonneg N)
    rw [← hp_N]
    let z1 : ℝ → Z0 := fun s ↦ (WithLp.ofLp (z s)).1
    let xhat : ℝ → X := fun s ↦ (WithLp.ofLp (z s)).2
    let u : ℝ → U := fun s ↦ ctrl.outputOp (z s)
    have hmild_tr := (plant.isPlantTrajectory_zero_dist_iff).mp hp_tr
    obtain ⟨hu_l2, hx_cont, hx0, hx_weak, hy_l2, hy_ae⟩ := hmild_tr
    have hz_cont : ContinuousOn z (Ici 0) := hc_tr.2.1
    have hz0 : z 0 = p.2 := hc_tr.2.2.1
    -- 1. Estimation error `ε_x(t) = x(t) - xhat(t) = T_L(t)(p.1 - (p.2).2)`:
    obtain ⟨⟨yhat, hyhat_l2, hyhat_ae⟩, hobs_weak⟩ :=
      generalObserver_mild_weak stab G1 G2 K1 K2 hc_tr
    have hobs_w := hobs_weak hyhat_l2 hyhat_ae
    let err_x : ℝ → X := fun s ↦ x s - xhat s
    have herr_cont : ContinuousOn err_x (Ici 0) :=
      hx_cont.sub ((WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont)
    have herr0 : err_x 0 = p.1 - (WithLp.ofLp p.2).2 := by
      dsimp only [err_x, xhat]; rw [hx0, hz0]
    have herr_eq : ∀ {t : ℝ}, 0 ≤ t →
        err_x t = stab.outputInjectionSemigroup.realOperator t (p.1 - (WithLp.ofLp p.2).2) := by
      intro t ht
      refine stab.outputInjection_weak_unique herr_cont herr0 (hy_l2.sub hyhat_l2)
        (by
          filter_upwards [hy_ae, hyhat_ae] with s ⟨hx_s, hy_s⟩ ⟨hxh_s, hyh_s⟩
          have hd_dom : err_x s ∈ plant.obsLambda.domain :=
            plant.obsLambda.domain.sub_mem hx_s hxh_s
          refine ⟨hd_dom, ?_⟩
          have hsub : (⟨err_x s, hd_dom⟩ : plant.obsLambda.domain) =
              ⟨x s, hx_s⟩ - ⟨xhat s, hxh_s⟩ := Subtype.ext rfl
          rw [hsub, plant.obsLambda.map_sub, hy_s, hyh_s]
          dsimp only [u, ctrl, generalObserverController_outputOp, generalObserverOutputOp_apply,
            xhat, z1]
          abel)
        (fun s phi hs ↦ by
          have hw1 := hx_weak s phi hs
          have hw2 := hobs_w s phi hs
          have hlhs : err_x s - (p.1 - (WithLp.ofLp p.2).2) =
              (x s - p.1) - (xhat s - (WithLp.ofLp p.2).2) := by dsimp [err_x]; abel
          rw [hlhs, inner_sub_left, hw1, hw2]
          have hix : IntegrableOn x (Ioc 0 s) volume :=
            ((hx_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self
          have hixh : IntegrableOn xhat (Ioc 0 s) volume :=
            ((((WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont).mono
              (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self
          have hi1 : IntegrableOn
              (fun r ↦ ⟪x r, plant.generator.adjoint phi⟫_ℂ +
                ⟪u r, plant.controlAdj phi⟫_ℂ) (Ioc 0 s) volume :=
            (integrable_inner_left hix _).add (integrable_inner_left (hu_l2.integrableOn hs) _)
          have hi2 : IntegrableOn
              (fun r ↦ ⟪xhat r, plant.generator.adjoint phi⟫_ℂ +
                ⟪K1 (WithLp.ofLp (z r)).1 + K2 (WithLp.ofLp (z r)).2, plant.controlAdj phi⟫_ℂ +
                ⟪stab.L (yhat r - (y r - (0 : ℝ → Y) r)), (phi : X)⟫_ℂ) (Ioc 0 s) volume :=
            ((integrable_inner_left hixh _).add
              (integrable_inner_left (hu_l2.integrableOn hs) _)).add
              (integrable_inner_left
                (((hyhat_l2.sub (hy_l2.sub MemL2Loc.zero)).comp_clm stab.L).integrableOn hs) _)
          rw [← integral_sub hi1 hi2]
          refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
          dsimp only [Pi.sub_apply, Pi.zero_apply, err_x, xhat, u, ctrl,
            generalObserverController_outputOp, generalObserverOutputOp_apply]
          rw [sub_zero, show y r - yhat r = -(yhat r - y r) by abel, map_neg, inner_neg_left,
            inner_sub_left]
          ring) ht
    have herr_norm : ∀ {s : ℝ}, 0 ≤ s →
        ‖err_x s‖ ≤ (C_err * ‖p‖) * Real.exp (ωL * s) := by
      intro s hs
      have hp0_le : ‖p.1 - (WithLp.ofLp p.2).2‖ ≤ 2 * ‖p‖ := by
        have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have h2 : ‖(WithLp.ofLp p.2).2‖ ≤ ‖p‖ := (withLp2_norm_snd_le p.2).trans (norm_snd_le p)
        linarith [norm_sub_le p.1 (WithLp.ofLp p.2).2]
      rw [herr_eq hs]
      calc ‖stab.outputInjectionSemigroup.realOperator s (p.1 - (WithLp.ofLp p.2).2)‖
          ≤ (ML * Real.exp (ωL * s)) * (2 * ‖p‖) :=
            ((stab.outputInjectionSemigroup.realOperator s).le_opNorm _).trans
              (mul_le_mul (hbL.bound s hs) hp0_le (norm_nonneg _)
                (mul_nonneg hML_nn (Real.exp_nonneg _)))
        _ = (C_err * ‖p‖) * Real.exp (ωL * s) := by dsimp [C_err]; ring
    -- 2. Transformed internal-model variable `z1_tilde(s) = z1(s) + HK (x(s))`:
    let z1_tilde : ℝ → Z0 := fun s ↦ z1 s + HK (x s)
    let u_tilde : ℝ → U := fun s ↦ K1 (z1_tilde s) - K2 (err_x s)
    have hu_split : ∀ s : ℝ, u s = stab.K0 (x s) + u_tilde s := fun s ↦ by
      dsimp only [u, u_tilde, z1_tilde, err_x, z1, xhat, K2, ctrl,
        generalObserverController_outputOp, generalObserverOutputOp_apply]
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]; abel
    have hz1t_cont : ContinuousOn z1_tilde (Ici 0) :=
      ((WithLp.fstL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont).add
        (HK.continuous.comp_continuousOn hx_cont)
    have hut_cont : ContinuousOn u_tilde (Ici 0) :=
      (K1.continuous.comp_continuousOn hz1t_cont).sub (K2.continuous.comp_continuousOn herr_cont)
    have hut_l2 : MemL2Loc u_tilde := MemL2Loc.of_continuousOn hut_cont
    -- Frequency-domain plant resolvent identity and ODE for `z1_tilde`:
    have hz1t_ode : ∀ {t : ℝ}, 0 ≤ t →
        z1_tilde t - z1_tilde 0 =
          ∫ s in Ioc 0 t, ((G1 + B1.comp K1) (z1_tilde s) - B1 (K2 (err_x s))) := by
      intro t ht
      have hix : IntegrableOn x (Ioc 0 t) volume :=
        ((hx_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hiz1 : IntegrableOn z1 (Ioc 0 t) volume :=
        ((((WithLp.fstL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont).mono
          (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hiut : IntegrableOn u_tilde (Ioc 0 t) volume := hut_l2.integrableOn ht
      have hiy : IntegrableOn y (Ioc 0 t) volume := hy_l2.integrableOn ht
      let X_int : X := ∫ s in Ioc 0 t, x s
      let Z1_int : Z0 := ∫ s in Ioc 0 t, z1 s
      let Ut_int : U := ∫ s in Ioc 0 t, u_tilde s
      let Y_int : Y := ∫ s in Ioc 0 t, y s
      have hHK_dx : HK (x t - p.1) = G1 (HK X_int) + B1 Ut_int - G2 Y_int := by
        refine h_sylv (x t - p.1) X_int Ut_int Y_int fun ω₀ ↦ ?_
        let lam : ℂ := (ω₀ : ℂ) * Complex.I
        have hlam : lam ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator :=
          stab.imaginary_mem_resolventSet_stateFeedback ω₀
        let q_lam : X := LinearPMap.resolvent stab.stateFeedbackGenerator lam
          (lam • X_int - (x t - p.1))
        have hq_domK : q_lam ∈ stab.stateFeedbackGenerator.domain :=
          LinearPMap.resolvent_mem_domain hlam _
        have hq_domC : q_lam ∈ plant.obsLambda.domain :=
          stab.stateFeedback_domain_le_obsLambda hq_domK
        have hq_eq : lam • q_lam - stab.stateFeedbackGenerator ⟨q_lam, hq_domK⟩ =
            lam • X_int - (x t - p.1) := by
          dsimp only [q_lam]; rw [LinearPMap.apply_resolvent hlam]; abel
        obtain ⟨hX_sub_dom, hPK_eq⟩ := stab.transferFunPK_spec hlam Ut_int (X_int - q_lam)
          (fun phi ↦ by
            have hwq : ⟪stab.stateFeedbackGenerator ⟨q_lam, hq_domK⟩, (phi : X)⟫_ℂ =
                ⟪q_lam, plant.generator.adjoint phi⟫_ℂ +
                  ⟪stab.K0 q_lam, plant.controlAdj phi⟫_ℂ :=
              stab.stateFeedback_generator_weak ⟨q_lam, hq_domK⟩ phi
            have hlhs_q :
                ⟪lam • q_lam - stab.stateFeedbackGenerator ⟨q_lam, hq_domK⟩, (phi : X)⟫_ℂ =
                  starRingEnd ℂ lam * ⟪q_lam, (phi : X)⟫_ℂ -
                    (⟪q_lam, plant.generator.adjoint phi⟫_ℂ +
                      ⟪stab.K0 q_lam, plant.controlAdj phi⟫_ℂ) := by
              rw [inner_sub_left, inner_smul_left, hwq]
            have hrhs_q : ⟪lam • X_int - (x t - p.1), (phi : X)⟫_ℂ =
                starRingEnd ℂ lam * ⟪X_int, (phi : X)⟫_ℂ - ⟪x t - p.1, (phi : X)⟫_ℂ := by
              rw [inner_sub_left, inner_smul_left]
            have hin_q :
                starRingEnd ℂ lam * ⟪q_lam, (phi : X)⟫_ℂ -
                    (⟪q_lam, plant.generator.adjoint phi⟫_ℂ +
                      ⟪stab.K0 q_lam, plant.controlAdj phi⟫_ℂ) =
                  starRingEnd ℂ lam * ⟪X_int, (phi : X)⟫_ℂ - ⟪x t - p.1, (phi : X)⟫_ℂ :=
              hlhs_q.symm.trans ((congrArg (fun v ↦ ⟪v, (phi : X)⟫_ℂ) hq_eq).trans hrhs_q)
            have hwx := hx_weak t phi ht
            have hi_Kx : IntegrableOn (fun s ↦ stab.K0 (x s)) (Ioc 0 t) volume :=
              stab.K0.integrable_comp hix
            have hu_int : (∫ s in Ioc 0 t, u s) = stab.K0 X_int + Ut_int := by
              have hcongr : (∫ s in Ioc 0 t, u s) =
                  ∫ s in Ioc 0 t, (stab.K0 (x s) + u_tilde s) :=
                setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hu_split s
              rw [hcongr, integral_add hi_Kx hiut, stab.K0.integral_comp_comm hix]
            have hwx_int : ⟪x t - p.1, (phi : X)⟫_ℂ =
                ⟪X_int, plant.generator.adjoint phi⟫_ℂ +
                  ⟪stab.K0 X_int + Ut_int, plant.controlAdj phi⟫_ℂ := by
              rw [hwx, integral_add (integrable_inner_left hix _)
                (integrable_inner_left (hu_l2.integrableOn ht) _),
                ← inner_integral_left hix _, ← inner_integral_left (hu_l2.integrableOn ht) _,
                hu_int]
            rw [hwx_int] at hin_q
            rw [inner_sub_left, inner_sub_left, map_sub,
              show Ut_int + (stab.K0 X_int - stab.K0 q_lam) =
                (stab.K0 X_int + Ut_int) - stab.K0 q_lam by abel, inner_sub_left]
            linear_combination -hin_q)
        have hX_dom : X_int ∈ plant.obsLambda.domain := by
          rw [show X_int = (X_int - q_lam) + q_lam from (sub_add_cancel X_int q_lam).symm]
          exact plant.obsLambda.domain.add_mem hX_sub_dom hq_domC
        have hx_mild : ∀ {s : ℝ}, 0 ≤ s →
            x s = plant.semigroup.realOperator s p.1 +
              plant.controlChannel.inputMap s u +
              ∫ r in Ioc 0 s, plant.semigroup.realOperator (s - r) ((0 : ℝ → X) r) := fun {s} hs ↦
          weak_plant_eq_mild plant.toRegularLinearSystem hx_cont hx0 hu_l2
            (MemL2Loc.zero : MemL2Loc 0)
            (fun r phi hr ↦ by
              simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hx_weak r phi hr) hs
        have hcongr_X : (∫ s in Ioc 0 t,
              (plant.semigroup.realOperator s p.1 + plant.controlChannel.inputMap s u +
                ∫ r in Ioc 0 s, plant.semigroup.realOperator (s - r) ((0 : ℝ → X) r))) = X_int :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hx_mild hs.1.le).symm
        have hX_dom' : (∫ s in Ioc 0 t,
            (plant.semigroup.realOperator s p.1 + plant.controlChannel.inputMap s u +
              ∫ r in Ioc 0 s, plant.semigroup.realOperator (s - r) ((0 : ℝ → X) r))) ∈
            plant.obsLambda.domain := by rwa [hcongr_X]
        have hobs_Y := plant.traj_obs_integral ht hu_l2 (MemL2Loc.zero : MemL2Loc 0) hy_l2
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi, hy_ae] with s hs_pos ⟨hxs, hys⟩
            have hms := hx_mild hs_pos.le
            exact ⟨hms ▸ hxs, hys.trans (congrArg (fun v ↦ v + plant.feedthrough (u s))
              (congrArg plant.obsLambda (Subtype.ext hms)))⟩) hX_dom'
        have hY_eq : plant.obsLambda ⟨X_int, hX_dom⟩ +
            plant.feedthrough (stab.K0 X_int + Ut_int) = Y_int := by
          have hi_Kx : IntegrableOn (fun s ↦ stab.K0 (x s)) (Ioc 0 t) volume :=
            stab.K0.integrable_comp hix
          have hu_int : (∫ s in Ioc 0 t, u s) = stab.K0 X_int + Ut_int := by
            rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hu_split s,
              integral_add hi_Kx hiut, stab.K0.integral_comp_comm hix]
          rw [← hu_int]
          exact (congrArg (fun v ↦ v + plant.feedthrough (∫ s in Ioc 0 t, u s))
            (congrArg plant.obsLambda (Subtype.ext hcongr_X.symm))).trans hobs_Y
        have hPKI_q : stab.transferFunPKI lam (lam • X_int - (x t - p.1)) =
            plant.obsLambda ⟨q_lam, hq_domC⟩ + plant.feedthrough (stab.K0 q_lam) := by
          have hspec := stab.transferFunPKI_spec hlam (lam • X_int - (x t - p.1))
          have hsub_q : (⟨LinearPMap.resolvent
                (stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear)
                lam (lam • X_int - (x t - p.1)),
              stab.stateFeedback_domain_le_obsLambda
                (LinearPMap.resolvent_mem_domain hlam _)⟩ : plant.obsLambda.domain) =
              ⟨q_lam, hq_domC⟩ := Subtype.ext rfl
          rw [hsub_q] at hspec
          exact hspec
        rw [map_sub, map_smul] at hPKI_q
        have hsub_C : plant.obsLambda ⟨X_int - q_lam, hX_sub_dom⟩ =
            plant.obsLambda ⟨X_int, hX_dom⟩ - plant.obsLambda ⟨q_lam, hq_domC⟩ :=
          plant.obsLambda.map_sub ⟨X_int, hX_dom⟩ ⟨q_lam, hq_domC⟩
        rw [hsub_C, map_sub,
          show stab.K0 X_int - stab.K0 q_lam + Ut_int = (stab.K0 X_int + Ut_int) - stab.K0 q_lam
            by abel, map_sub] at hPK_eq
        -- Combine `hPK_eq`, `hY_eq`, and `hPKI_q`:
        have hcomb : stab.transferFunPK lam Ut_int =
            Y_int -
              (lam • stab.transferFunPKI lam X_int - stab.transferFunPKI lam (x t - p.1)) := by
          rw [hPKI_q, ← hY_eq, hPK_eq]; abel
        dsimp only [lam] at hcomb ⊢
        rw [hcomb]; abel
      have hz1_ode := generalObserver_fst_ode stab G1 G2 K1 K2 hc_tr ht
      have he_eq_y : (∫ s in Ioc 0 t, (G1 (z1 s) + G2 (y s - (0 : ℝ → Y) s))) =
          G1 Z1_int + G2 Y_int := by
        have h1 : (fun s ↦ G1 (z1 s) + G2 (y s - (0 : ℝ → Y) s)) =
            fun s ↦ G1 (z1 s) + G2 (y s) := funext fun s ↦ by simp
        rw [h1, integral_add (G1.integrable_comp hiz1) (G2.integrable_comp hiy),
          G1.integral_comp_comm hiz1, G2.integral_comp_comm hiy]
      change z1 t - (WithLp.ofLp p.2).1 = _ at hz1_ode
      rw [he_eq_y] at hz1_ode
      have hdiff : z1_tilde t - z1_tilde 0 = (z1 t - (WithLp.ofLp p.2).1) + HK (x t - p.1) := by
        dsimp [z1_tilde, z1]; rw [hz0, hx0, map_sub]; abel
      rw [hdiff, hz1_ode, hHK_dx]
      have hHK_comm : HK X_int = ∫ s in Ioc 0 t, HK (x s) := (HK.integral_comp_comm hix).symm
      have hZ1t_int : Z1_int + HK X_int = ∫ s in Ioc 0 t, z1_tilde s := by
        rw [hHK_comm, ← integral_add hiz1 (HK.integrable_comp hix)]
      have hlhs_alg : (G1 Z1_int + G2 Y_int) + (G1 (HK X_int) + B1 Ut_int - G2 Y_int) =
          G1 (Z1_int + HK X_int) + B1 Ut_int := by rw [map_add]; abel
      have hiz1t : IntegrableOn z1_tilde (Ioc 0 t) volume :=
        hiz1.add (HK.integrable_comp hix)
      rw [hlhs_alg, hZ1t_int, ← G1.integral_comp_comm hiz1t,
        ← B1.integral_comp_comm hiut,
        ← integral_add (G1.integrable_comp hiz1t) (B1.integrable_comp hiut)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [u_tilde, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    have hz1t_mild : ∀ {t : ℝ}, 0 ≤ t →
        z1_tilde t = S_GK.realOperator t (z1_tilde 0) +
          duhamelIntegral S_GK (fun s ↦ -B1 (K2 (err_x s))) t := fun {t} ht ↦ by
      refine weak_solution_eq_duhamel S_GK hSGK_cl hz1t_cont rfl
        (((MemL2Loc.of_continuousOn herr_cont).comp_clm (B1.comp K2)).neg) (fun s psi hs ↦ ?_) ht
      have h1 := hz1t_ode hs
      have hi1 : IntegrableOn (fun r ↦ (G1 + B1.comp K1) (z1_tilde r)) (Ioc 0 s) volume :=
        (((G1 + B1.comp K1).continuous.comp_continuousOn hz1t_cont |>.mono
          (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun r ↦ B1 (K2 (err_x r))) (Ioc 0 s) volume :=
        (((B1.comp K2).continuous.comp_continuousOn herr_cont |>.mono
          (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi12 : IntegrableOn
          (fun r ↦ (G1 + B1.comp K1) (z1_tilde r) - B1 (K2 (err_x r))) (Ioc 0 s) volume :=
        hi1.sub hi2
      rw [h1, inner_integral_left hi12]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [inner_sub_left, inner_neg_left, ← sub_eq_add_neg]
      congr 1
      have hdom_r : z1_tilde r ∈ (S_GK.complexGenerator hSGK_cl).domain := by
        rw [hSGK_gen hSGK_cl]; trivial
      have hdense_GK : Dense ((S_GK.complexGenerator hSGK_cl).domain : Set Z0) := by
        rw [hSGK_gen hSGK_cl]; exact dense_univ
      have hadj := congrArg (starRingEnd ℂ)
        (LinearPMap.adjoint_isFormalAdjoint hdense_GK psi ⟨z1_tilde r, hdom_r⟩)
      simp only [inner_conj_symm] at hadj
      rw [ofBounded_complexGenerator_apply (G1 + B1.comp K1) hSGK_cl] at hadj
      exact hadj.symm
    have hz1t_norm : ∀ {s : ℝ}, 0 ≤ s →
        ‖z1_tilde s‖ ≤ (C_z1 * ‖p‖) * Real.exp (μ1 * s) := by
      intro s hs
      have hf_le : ∀ r : ℝ, 0 ≤ r →
          ‖-B1 (K2 (err_x r))‖ ≤ (‖B1‖ * ‖K2‖ * C_err * ‖p‖) * Real.exp (ωL * r) := by
        intro r hr
        rw [norm_neg]
        calc ‖B1 (K2 (err_x r))‖
            ≤ ‖B1‖ * (‖K2‖ * ‖err_x r‖) :=
              (B1.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (K2.le_opNorm _) (norm_nonneg B1))
          _ ≤ ‖B1‖ * (‖K2‖ * ((C_err * ‖p‖) * Real.exp (ωL * r))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (herr_norm hr) (norm_nonneg K2)) (norm_nonneg B1)
          _ = (‖B1‖ * ‖K2‖ * C_err * ‖p‖) * Real.exp (ωL * r) := by ring
      have hz0_le : ‖z1_tilde 0‖ ≤ (1 + ‖HK‖) * ‖p‖ := by
        dsimp only [z1_tilde, z1]; rw [hz0, hx0]
        have h1 : ‖(WithLp.ofLp p.2).1‖ ≤ ‖p‖ := (withLp2_norm_fst_le p.2).trans (norm_snd_le p)
        have h2 : ‖HK p.1‖ ≤ ‖HK‖ * ‖p‖ :=
          (HK.le_opNorm p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg HK))
        linarith [norm_add_le (WithLp.ofLp p.2).1 (HK p.1)]
      have hdu := duhamel_exp_decay_bound hbG hωG_neg hωL_neg
        (by positivity) (z1_tilde 0)
        (((MemL2Loc.of_continuousOn herr_cont).comp_clm (B1.comp K2)).neg) hf_le hs
      rw [hz1t_mild hs]
      refine hdu.trans ?_
      change (MG * ‖z1_tilde 0‖ + MG * (‖B1‖ * ‖K2‖ * C_err * ‖p‖) * (1 / (-μ1))) *
          Real.exp (μ1 * s) ≤ (C_z1 * ‖p‖) * Real.exp (μ1 * s)
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      dsimp only [C_z1]
      have hMG_z0 : MG * ‖z1_tilde 0‖ ≤ MG * ((1 + ‖HK‖) * ‖p‖) :=
        mul_le_mul_of_nonneg_left hz0_le (zero_le_one.trans hMG_ge)
      linarith
    have hut_norm : ∀ {s : ℝ}, 0 ≤ s →
        ‖u_tilde s‖ ≤ (C_u * ‖p‖) * Real.exp (μ1 * s) := by
      intro s hs
      have h1 : ‖K1 (z1_tilde s)‖ ≤ ‖K1‖ * ((C_z1 * ‖p‖) * Real.exp (μ1 * s)) :=
        (K1.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz1t_norm hs) (norm_nonneg K1))
      have h2 : ‖K2 (err_x s)‖ ≤ ‖K2‖ * ((C_err * ‖p‖) * Real.exp (μ1 * s)) := by
        have herr_mu : ‖err_x s‖ ≤ (C_err * ‖p‖) * Real.exp (μ1 * s) :=
          (herr_norm hs).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hωL_le_μ1 hs))
            (by dsimp [C_err]; positivity))
        exact (K2.le_opNorm _).trans (mul_le_mul_of_nonneg_left herr_mu (norm_nonneg K2))
      calc ‖u_tilde s‖
          ≤ ‖K1 (z1_tilde s)‖ + ‖K2 (err_x s)‖ := norm_sub_le _ _
        _ ≤ ‖K1‖ * ((C_z1 * ‖p‖) * Real.exp (μ1 * s)) +
              ‖K2‖ * ((C_err * ‖p‖) * Real.exp (μ1 * s)) := add_le_add h1 h2
        _ = (C_u * ‖p‖) * Real.exp (μ1 * s) := by dsimp [C_u]; ring
    -- 3. Bound `‖x(N)‖` via `eq_stateFeedback_mild_of_weak` + `stateFeedbackInputMap_nat_sum`:
    have hx_N_eq : x (N : ℝ) =
        stab.stateFeedbackSemigroup.realOperator (N : ℝ) p.1 +
          stateFeedbackInputMap stab u_tilde (N : ℝ) :=
      eq_stateFeedback_mild_of_weak stab hx_cont hx0 hut_l2
        (fun t phi ht ↦ by
          rw [hx_weak t phi ht]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
            congrArg₂ (· + ·) rfl
              (congrArg (fun v ↦ ⟪v, plant.controlAdj phi⟫_ℂ) (hu_split s)))
        (Nat.cast_nonneg N)
    have hx_N_norm : ‖x (N : ℝ)‖ ≤
        (MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
      rw [hx_N_eq, stateFeedbackInputMap_nat_sum stab hut_l2 N]
      have horb : ‖stab.stateFeedbackSemigroup.realOperator (N : ℝ) p.1‖ ≤
          MK * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
        calc ‖stab.stateFeedbackSemigroup.realOperator (N : ℝ) p.1‖
            ≤ MK * Real.exp (ωK * (N : ℝ)) * ‖p‖ :=
              ((stab.stateFeedbackSemigroup.realOperator (N : ℝ)).le_opNorm p.1).trans
                (mul_le_mul (hbK.bound (N : ℝ) (Nat.cast_nonneg N)) (norm_fst_le p)
                  (norm_nonneg _) (mul_nonneg hMK_nn (Real.exp_nonneg _)))
          _ ≤ MK * Real.exp (γ * (N : ℝ)) * ‖p‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hωK_le_γ (Nat.cast_nonneg N)))
                  hMK_nn)
                (norm_nonneg p)
      have hsum_le : ‖∑ j ∈ Finset.range N,
            stab.stateFeedbackSemigroup.realOperator ((N - 1 - j : ℕ) : ℝ)
              (stateFeedbackInputMap stab (fun r ↦ u_tilde (r + (j : ℝ))) 1)‖ ≤
          C_sum * (1 / (-γ)) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
        have hterm : ∀ j ∈ Finset.range N,
            ‖stab.stateFeedbackSemigroup.realOperator ((N - 1 - j : ℕ) : ℝ)
              (stateFeedbackInputMap stab (fun r ↦ u_tilde (r + (j : ℝ))) 1)‖ ≤
            C_sum * Real.exp (2 * γ * (N : ℝ)) * ‖p‖ := by
          intro j hj
          have hj_lt : j < N := Finset.mem_range.mp hj
          have hl2_j : (∫ r in Ioc (0 : ℝ) 1, ‖u_tilde (r + (j : ℝ))‖ ^ 2) ≤
              ((C_u * ‖p‖) * Real.exp (μ1 * (j : ℝ))) ^ 2 := by
            have hm : (∫ r in Ioc (0 : ℝ) 1, ‖u_tilde (r + (j : ℝ))‖ ^ 2) ≤
                ∫ _ in Ioc (0 : ℝ) 1, ((C_u * ‖p‖) * Real.exp (μ1 * (j : ℝ))) ^ 2 := by
              refine integral_mono_ae ((hut_l2.shift (Nat.cast_nonneg j)).integrableOn_norm_sq
                zero_le_one) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              have hrj : 0 ≤ r + (j : ℝ) := add_nonneg hr.1.le (Nat.cast_nonneg j)
              have hexp_rj : Real.exp (μ1 * (r + (j : ℝ))) ≤ Real.exp (μ1 * (j : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith [hr.1, hμ1_neg])
              have h1 := (hut_norm hrj).trans
                (mul_le_mul_of_nonneg_left hexp_rj (by positivity))
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
            simpa [Measure.real, Real.volume_Ioc] using hm
          have hsqrt_j : Real.sqrt (∫ r in Ioc (0 : ℝ) 1, ‖u_tilde (r + (j : ℝ))‖ ^ 2) ≤
              (C_u * ‖p‖) * Real.exp (μ1 * (j : ℝ)) := by
            refine (Real.sqrt_le_sqrt hl2_j).trans ?_
            rw [Real.sqrt_sq (by positivity)]
          have hphi_j : ‖stateFeedbackInputMap stab (fun r ↦ u_tilde (r + (j : ℝ))) 1‖ ≤
              CK_in * ((C_u * ‖p‖) * Real.exp (μ1 * (j : ℝ))) :=
            (hKin_unit (hut_l2.shift (Nat.cast_nonneg j)) 1 ⟨zero_le_one, le_rfl⟩).trans
              (mul_le_mul_of_nonneg_left hsqrt_j hCKin_nn)
          have hcast_sub : ((N - 1 - j : ℕ) : ℝ) + (j : ℝ) = (N : ℝ) - 1 := by
            have hnat : (N - 1 - j) + j + 1 = N := by omega
            have hR : (((N - 1 - j) + j + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hnat
            push_cast at hR; linarith
          have hexp_j : Real.exp (ωK * ((N - 1 - j : ℕ) : ℝ)) * Real.exp (μ1 * (j : ℝ)) ≤
              Real.exp (-2 * γ) * Real.exp (2 * γ * (N : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 : ωK * ((N - 1 - j : ℕ) : ℝ) ≤ 2 * γ * ((N - 1 - j : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hωK_le_2γ (Nat.cast_nonneg _)
            have h2 : μ1 * (j : ℝ) ≤ 2 * γ * (j : ℝ) :=
              mul_le_mul_of_nonneg_right hμ1_le_2γ (Nat.cast_nonneg _)
            calc ωK * ((N - 1 - j : ℕ) : ℝ) + μ1 * (j : ℝ)
                ≤ 2 * γ * ((N - 1 - j : ℕ) : ℝ) + 2 * γ * (j : ℝ) := add_le_add h1 h2
              _ = 2 * γ * (((N - 1 - j : ℕ) : ℝ) + (j : ℝ)) := by ring
              _ = -2 * γ + 2 * γ * (N : ℝ) := by rw [hcast_sub]; ring
          calc ‖stab.stateFeedbackSemigroup.realOperator ((N - 1 - j : ℕ) : ℝ)
                (stateFeedbackInputMap stab (fun r ↦ u_tilde (r + (j : ℝ))) 1)‖
              ≤ (MK * Real.exp (ωK * ((N - 1 - j : ℕ) : ℝ))) *
                  (CK_in * ((C_u * ‖p‖) * Real.exp (μ1 * (j : ℝ)))) :=
                ((stab.stateFeedbackSemigroup.realOperator _).le_opNorm _).trans
                  (mul_le_mul (hbK.bound _ (Nat.cast_nonneg _)) hphi_j (norm_nonneg _)
                    (mul_nonneg hMK_nn (Real.exp_nonneg _)))
            _ = (MK * CK_in * C_u * ‖p‖) *
                  (Real.exp (ωK * ((N - 1 - j : ℕ) : ℝ)) * Real.exp (μ1 * (j : ℝ))) := by ring
            _ ≤ (MK * CK_in * C_u * ‖p‖) *
                  (Real.exp (-2 * γ) * Real.exp (2 * γ * (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_j (by positivity)
            _ = C_sum * Real.exp (2 * γ * (N : ℝ)) * ‖p‖ := by dsimp [C_sum]; ring
        calc ‖∑ j ∈ Finset.range N,
              stab.stateFeedbackSemigroup.realOperator ((N - 1 - j : ℕ) : ℝ)
                (stateFeedbackInputMap stab (fun r ↦ u_tilde (r + (j : ℝ))) 1)‖
            ≤ ∑ j ∈ Finset.range N, (C_sum * Real.exp (2 * γ * (N : ℝ)) * ‖p‖) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = (C_sum * ‖p‖) * ((N : ℝ) * Real.exp (2 * γ * (N : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (C_sum * ‖p‖) * ((1 / (-γ)) * Real.exp (γ * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_exp_two_le_exp_one hγ_neg) (by positivity)
          _ = C_sum * (1 / (-γ)) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by ring
      calc ‖stab.stateFeedbackSemigroup.realOperator (N : ℝ) p.1 +
            ∑ j ∈ Finset.range N, _‖
          ≤ MK * Real.exp (γ * (N : ℝ)) * ‖p‖ +
              C_sum * (1 / (-γ)) * Real.exp (γ * (N : ℝ)) * ‖p‖ :=
            (norm_add_le _ _).trans (add_le_add horb hsum_le)
        _ = (MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by ring
    -- 4. Recover `‖(x(N), z(N))‖`:
    have hz1_N : ‖z1 (N : ℝ)‖ ≤
        (C_z1 + ‖HK‖ * (MK + C_sum * (1 / (-γ)))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
      have heq : z1 (N : ℝ) = z1_tilde (N : ℝ) - HK (x (N : ℝ)) := by dsimp [z1_tilde]; abel
      have hz1t_γ : ‖z1_tilde (N : ℝ)‖ ≤ C_z1 * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
        have h := (hz1t_norm (Nat.cast_nonneg N)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ1_le_γ (Nat.cast_nonneg N)))
          (by positivity))
        linarith
      have hHK_x : ‖HK (x (N : ℝ))‖ ≤
          ‖HK‖ * ((MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖) :=
        (HK.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_N_norm (norm_nonneg HK))
      rw [heq]
      calc ‖z1_tilde (N : ℝ) - HK (x (N : ℝ))‖
          ≤ ‖z1_tilde (N : ℝ)‖ + ‖HK (x (N : ℝ))‖ := norm_sub_le _ _
        _ ≤ C_z1 * Real.exp (γ * (N : ℝ)) * ‖p‖ +
              ‖HK‖ * ((MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖) :=
            add_le_add hz1t_γ hHK_x
        _ = (C_z1 + ‖HK‖ * (MK + C_sum * (1 / (-γ)))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by ring
    have hxhat_N : ‖xhat (N : ℝ)‖ ≤
        ((MK + C_sum * (1 / (-γ))) + C_err) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
      have heq : xhat (N : ℝ) = x (N : ℝ) - err_x (N : ℝ) := by dsimp [err_x]; abel
      have herr_γ : ‖err_x (N : ℝ)‖ ≤ C_err * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
        have h := (herr_norm (Nat.cast_nonneg N)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (hωL_le_μ1.trans hμ1_le_γ) (Nat.cast_nonneg N)))
          (by positivity))
        linarith
      rw [heq]
      calc ‖x (N : ℝ) - err_x (N : ℝ)‖
          ≤ ‖x (N : ℝ)‖ + ‖err_x (N : ℝ)‖ := norm_sub_le _ _
        _ ≤ (MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖ +
              C_err * Real.exp (γ * (N : ℝ)) * ‖p‖ := add_le_add hx_N_norm herr_γ
        _ = ((MK + C_sum * (1 / (-γ))) + C_err) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by ring
    have hz_N_norm : ‖z (N : ℝ)‖ ≤
        ((1 + ‖HK‖ + 1) * (MK + C_sum * (1 / (-γ))) + C_z1 + C_err) *
          Real.exp (γ * (N : ℝ)) * ‖p‖ := by
      have hlp : ‖z (N : ℝ)‖ ≤ ‖z1 (N : ℝ)‖ + ‖xhat (N : ℝ)‖ := by
        simpa using withLp2_norm_toLp_le (z1 (N : ℝ)) (xhat (N : ℝ))
      calc ‖z (N : ℝ)‖
          ≤ ‖z1 (N : ℝ)‖ + ‖xhat (N : ℝ)‖ := hlp
        _ ≤ (C_z1 + ‖HK‖ * (MK + C_sum * (1 / (-γ)))) * Real.exp (γ * (N : ℝ)) * ‖p‖ +
              ((MK + C_sum * (1 / (-γ))) + C_err) * Real.exp (γ * (N : ℝ)) * ‖p‖ :=
            add_le_add hz1_N hxhat_N
        _ ≤ ((1 + ‖HK‖ + 1) * (MK + C_sum * (1 / (-γ))) + C_z1 + C_err) *
              Real.exp (γ * (N : ℝ)) * ‖p‖ := by
            have hnn : 0 ≤ (MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by
              positivity
            linarith
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, hz_N_norm⟩
    refine hx_N_norm.trans ?_
    have hnn_x : 0 ≤ (MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by positivity
    have hcz_nn : 0 ≤ (C_z1 + C_err) * Real.exp (γ * (N : ℝ)) * ‖p‖ := by positivity
    have hHK_nn : 0 ≤ (1 + ‖HK‖) * ((MK + C_sum * (1 / (-γ))) * Real.exp (γ * (N : ℝ)) * ‖p‖) :=
      mul_nonneg (by positivity) hnn_x
    linarith
  -- Choose `N ≥ 1` so `C_all * exp(γ * N) ≤ 1 / 2`:
  let C_all : ℝ := (1 + ‖HK‖ + 1) * (MK + C_sum * (1 / (-γ))) + C_z1 + C_err
  have hCall_pos : 0 < C_all := by
    have h1 : 0 ≤ C_sum * (1 / (-γ)) := by positivity
    have h2 : 0 ≤ C_z1 + C_err := by positivity
    have h3 : 1 ≤ MK + C_sum * (1 / (-γ)) := by linarith [hMK_ge]
    have h4 : 2 ≤ (1 + ‖HK‖ + 1) * (MK + C_sum * (1 / (-γ))) := by
      nlinarith [norm_nonneg HK]
    dsimp only [C_all]; linarith
  let N_star : ℕ := ⌊(2 * C_all) / (-γ)⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N_star : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hnorm_half : ‖cl.semigroup.realOperator (N_star : ℝ)‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have hgt : (2 * C_all) / (-γ) < (N_star : ℝ) := by
      dsimp [N_star]; exact_mod_cast Nat.lt_floor_add_one _
    have hmul_γ : 2 * C_all < (-γ) * (N_star : ℝ) := by
      rw [mul_comm (-γ)]; exact (div_lt_iff₀ hγ_pos).mp hgt
    have hexp_gt : 2 * C_all < Real.exp ((-γ) * (N_star : ℝ)) :=
      hmul_γ.trans_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hexp_le_half : C_all * Real.exp (γ * (N_star : ℝ)) ≤ 1 / 2 := by
      have hprod : (2 * C_all) * Real.exp (γ * (N_star : ℝ)) ≤
          Real.exp ((-γ) * (N_star : ℝ)) * Real.exp (γ * (N_star : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_gt.le (Real.exp_nonneg _)
      rw [← Real.exp_add, show (-γ) * (N_star : ℝ) + γ * (N_star : ℝ) = 0 by ring,
        Real.exp_zero] at hprod
      linarith
    exact (htraj_bound N_star p).trans
      (mul_le_mul_of_nonneg_right hexp_le_half (norm_nonneg p))
  exact isExponentiallyStable_of_norm_lt_one cl.semigroup hN_pos (by linarith)

end Papers.arxiv_2203_09871
