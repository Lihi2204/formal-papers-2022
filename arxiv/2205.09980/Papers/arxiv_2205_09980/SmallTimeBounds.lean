module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09980.Defs
public import PaperLib.Probability.LevyProcess.BlumenthalGetoor

import PaperLib.Probability.LevyProcess.WienerHopf

/-!
# Small-Time Storage Workload Bounds `A(s)` and `B(s)`

Formalizes the small-time estimates entering Section 5 (`\ref{sec:clt}`) of Nieman, Mandjes, and
Ravner:
- Explicit `O(s)` bound for `A(s) = E|e^{-α V_x(s)} - e^{-α x}|`
  (`integral_abs_exp_neg_workload_sub_le`).
- Takács / Wiener–Hopf identity `P_0(V(s) > 0) = s⁻¹ E[min (J(s)) s]`
  (`probReal_storageWorkload_zero_pos_eq_div_integral`).
- Small-time zero-overflow bounds `B(s) = P_0(V(s) > 0)` in both the finite-intensity case
  (`probReal_storageWorkload_zero_pos_le_of_finiteIntensity`, `O(s)`) and the general
  Blumenthal–Getoor `β < ε ≤ 1` case (`probReal_storageWorkload_zero_pos_le_rpow`, `O(s^{1 - ε})`),
  avoiding the `(δ, ε) = (β₀, β₀²)` proof gap in `Input_estimation_arxiv.tex:405` via the direct
  Laplace-exponent bound `1 - e^{-y} ≤ y^ε`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_09980

private theorem abs_exp_neg_sub_exp_neg_le_mul {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-α * a) - Real.exp (-α * b)| ≤ α * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp _), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hdiff : 0 ≤ Real.exp (-α * a) - Real.exp (-α * b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  rw [abs_of_nonneg hdiff, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  calc Real.exp (-α * a) - Real.exp (-α * b)
      = Real.exp (-α * a) * (1 - Real.exp (-(α * (b - a)))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * (α * (b - a)) := mul_le_mul
        (Real.exp_le_one_iff.mpr (by nlinarith))
        (by linarith [Real.add_one_le_exp (-(α * (b - a)))])
        (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hα (sub_nonneg.mpr hab)])))
        zero_le_one
    _ = α * (b - a) := one_mul _

/-- Small-time `O(s)` bound for `A(s) = E|exp (-α V_x(s)) - exp (-α x)|` uniformly in `x ≥ 0`. -/
theorem integral_abs_exp_neg_workload_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q)
    {α x s : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    ∫ ω, |Real.exp (-α * workload x J s ω) - Real.exp (-α * x)| ∂P ≤
      (α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) * s := by
  let V := fun ω ↦ ProbabilityTheory.storageWorkload x J s ω
  have hV_m : Measurable V := h.1.1.measurable_storageWorkload x hs
  have hpt (ω : Ω) : |Real.exp (-α * V ω) - Real.exp (-α * x)| ≤
      α * s + (1 - Real.exp (-α * J s ω)) := by
    have hV_nn : 0 ≤ V ω := ProbabilityTheory.storageWorkload_nonneg (h.1.1.isCadlag ω) hs
    have hV_low : x - s ≤ V ω := ProbabilityTheory.sub_le_storageWorkload hs (h.1.nonneg ω hs)
    have hV_up : V ω ≤ x + J s ω :=
      ProbabilityTheory.storageWorkload_le_add hx hs fun r hr ↦ h.1.nonneg ω hr.1
    rcases le_total (V ω) x with hle | hge
    · have h1 : |Real.exp (-α * V ω) - Real.exp (-α * x)| ≤ α * (x - V ω) :=
        (abs_exp_neg_sub_exp_neg_le_mul hα hV_nn hx).trans_eq
          (by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub])
      have h2 : α * (x - V ω) ≤ α * s := mul_le_mul_of_nonneg_left (by linarith) hα
      have h3 : 0 ≤ 1 - Real.exp (-α * J s ω) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [h.1.nonneg ω hs]))
      linarith
    · have hdiff : 0 ≤ Real.exp (-α * x) - Real.exp (-α * V ω) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      rw [abs_sub_comm, abs_of_nonneg hdiff]
      have hfac : Real.exp (-α * x) - Real.exp (-α * V ω) =
          Real.exp (-α * x) * (1 - Real.exp (-α * (V ω - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hle_exp : 1 - Real.exp (-α * (V ω - x)) ≤ 1 - Real.exp (-α * J s ω) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
      have hexp_le1 : Real.exp (-α * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn1 : 0 ≤ 1 - Real.exp (-α * (V ω - x)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hprod : Real.exp (-α * x) * (1 - Real.exp (-α * (V ω - x))) ≤
          1 - Real.exp (-α * J s ω) :=
        (mul_le_of_le_one_left hnn1 hexp_le1).trans hle_exp
      linarith [mul_nonneg hα hs, hfac ▸ hprod]
  have hint_lhs : Integrable (fun ω ↦ |Real.exp (-α * V ω) - Real.exp (-α * x)|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hV_m)).sub
        measurable_const)).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have heV : |Real.exp (-α * V ω)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
          (ProbabilityTheory.storageWorkload_nonneg (h.1.1.isCadlag ω) hs))
      have hex : |Real.exp (-α * x)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hx)
      exact (abs_sub _ _).trans (by linarith))
  have hint_J : Integrable (fun ω ↦ Real.exp (-α * J s ω)) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_const.mul (h.1.1.measurable_eval hs))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [h.1.nonneg ω hs])
  have hint1m : Integrable (fun ω ↦ 1 - Real.exp (-α * J s ω)) P :=
    (integrable_const 1).sub hint_J
  have hint_rhs : Integrable (fun ω ↦ α * s + (1 - Real.exp (-α * J s ω))) P :=
    (integrable_const _).add hint1m
  have hcongr : ∫ ω, |Real.exp (-α * workload x J s ω) - Real.exp (-α * x)| ∂P =
      ∫ ω, |Real.exp (-α * V ω) - Real.exp (-α * x)| ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [V, workload_apply]
  rw [hcongr]
  calc ∫ ω, |Real.exp (-α * V ω) - Real.exp (-α * x)| ∂P
      ≤ ∫ ω, (α * s + (1 - Real.exp (-α * J s ω))) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = α * s + (1 - Real.exp (-s * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q)) := by
        rw [integral_add (integrable_const _) hint1m, integral_const, probReal_univ, smul_eq_mul,
          one_mul, integral_sub (integrable_const 1) hint_J, integral_const, probReal_univ,
          smul_eq_mul, one_mul, h.2.2 hs hα]
    _ ≤ (α + ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) * s := by
        have h1 : 1 - Real.exp (-s * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q) ≤
            s * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q := by
          linarith [Real.add_one_le_exp (-s * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-α * y)) ∂Q)]
        linarith

private theorem min_le_const_mul_one_sub_exp {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) :
    min y s ≤ (1 - Real.exp (-1))⁻¹ * s * (1 - Real.exp (-(s⁻¹ * y))) := by
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpref : 0 ≤ (1 - Real.exp (-1))⁻¹ * s := mul_nonneg (inv_nonneg.mpr hc_pos.le) hs.le
  rcases le_or_gt y s with hys | hsy
  · rw [min_eq_left hys]
    let θ : ℝ := y / s
    have hθ0 : 0 ≤ θ := div_nonneg hy hs.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hs).mpr hys)
    have hc := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) hθ0 hθ1 (add_sub_cancel θ 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    rw [show θ * (-1 : ℝ) = -(s⁻¹ * y) by simp only [θ]; ring] at hc
    have hbd : θ * (1 - Real.exp (-1)) ≤ 1 - Real.exp (-(s⁻¹ * y)) := by linarith
    have hy_eq : y = (1 - Real.exp (-1))⁻¹ * s * (θ * (1 - Real.exp (-1))) := by
      simp only [θ]; field_simp [hc_pos.ne', hs.ne']
    conv_lhs => rw [hy_eq]
    exact mul_le_mul_of_nonneg_left hbd hpref
  · rw [min_eq_right hsy.le]
    have h1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(s⁻¹ * y)) := by
      have hmul : 1 ≤ s⁻¹ * y := by rw [← inv_mul_cancel₀ hs.ne']; gcongr
      linarith [Real.exp_le_exp.mpr (by linarith : -(s⁻¹ * y) ≤ -1)]
    have hs_eq : s = (1 - Real.exp (-1))⁻¹ * s * (1 - Real.exp (-1)) := by
      field_simp [hc_pos.ne']
    conv_lhs => rw [hs_eq]
    exact mul_le_mul_of_nonneg_left h1 hpref

private theorem probReal_storageWorkload_zero_pos_eq_div_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q) {s : ℝ} (hs : 0 < s) :
    P.real {ω | 0 < workload 0 J s ω} = s⁻¹ * ∫ ω, min (J s ω) s ∂P := by
  have hsub := ProbabilityTheory.isLevyProcess_sub_id h.1.1
  have hrew : {ω | 0 < workload 0 J s ω} =
      {ω | 0 < sSup ((fun r ↦ (J s ω - s) - (J r ω - r)) '' Icc 0 s)} := by
    ext ω; simp only [mem_ofPred_eq, workload_apply, ProbabilityTheory.storageWorkload_apply]
    rw [ProbabilityTheory.skorokhodReflect_zero_init_eq_sSup (hsub.isCadlag ω)
      (by simp [h.1.1.zero_apply ω]) hs.le]
  have hid := (hsub.identDistrib_sSup_sub_eq_sSup hs.le).measure_preimage_eq
    (measurableSet_Ioi (a := (0 : ℝ)))
  have htakacs := ProbabilityTheory.prob_sSup_sub_id_pos_of_zeroDriftSubordinator h hs
  have hidR : P.real {ω | 0 < sSup ((fun r ↦ (J s ω - s) - (J r ω - r)) '' Icc 0 s)} =
      P.real {ω | 0 < sSup ((fun r ↦ J r ω - r) '' Icc 0 s)} := by
    rw [Measure.real_def, Measure.real_def]
    exact congrArg ENNReal.toReal hid
  have hP_eq : P.real {ω | 0 < workload 0 J s ω} =
      1 - s⁻¹ * ∫ x in (0 : ℝ)..s, P.real {ω | J s ω ≤ x} := by
    rw [← htakacs, hrew, hidR]
  let S : Set (ℝ × Ω) := {p | p.1 < J s p.2}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_fst ((h.1.1.measurable_eval hs.le).comp measurable_snd)
  have hS_x (x : ℝ) : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω)) =
      {ω | x < J s ω}.indicator (fun _ ↦ 1) :=
    funext fun ω ↦ by simp [S, Set.indicator_apply]
  have hS_ω (ω : Ω) : (fun x : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω)) =
      {x : ℝ | x < J s ω}.indicator (fun _ ↦ 1) :=
    funext fun x ↦ by simp [S, Set.indicator_apply]
  have htail_m : Measurable (fun x : ℝ ↦ P.real {ω | x < J s ω}) := by
    rw [show (fun x : ℝ ↦ P.real {ω | x < J s ω}) =
        fun x ↦ (∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, ω) ∂P).toReal from funext fun x ↦ by
      have hmx : MeasurableSet {ω | x < J s ω} :=
        measurableSet_lt measurable_const (h.1.1.measurable_eval hs.le)
      rw [hS_x x, lintegral_indicator hmx, setLIntegral_one, measureReal_def]]
    exact (((measurable_const (a := (1 : ℝ≥0∞))).indicator hSm).lintegral_prod_right'
      (ν := P)).ennreal_toReal
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) s)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have htail_int : IntervalIntegrable (fun x : ℝ ↦ P.real {ω | x < J s ω}) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr
      (Integrable.of_bound htail_m.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  have hcdf_eq (x : ℝ) : P.real {ω | J s ω ≤ x} = 1 - P.real {ω | x < J s ω} := by
    have hm : MeasurableSet {ω | x < J s ω} :=
      measurableSet_lt measurable_const (h.1.1.measurable_eval hs.le)
    rw [show {ω | J s ω ≤ x} = {ω | x < J s ω}ᶜ by ext ω; simp [not_lt],
      probReal_compl_eq_one_sub hm]
  have hsub_int : ∫ x in (0 : ℝ)..s, P.real {ω | J s ω ≤ x} =
      s - ∫ x in (0 : ℝ)..s, P.real {ω | x < J s ω} := by
    simp_rw [hcdf_eq]
    rw [intervalIntegral.integral_sub intervalIntegrable_const htail_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hP_eq, hsub_int, mul_sub, inv_mul_cancel₀ hs.ne', sub_sub_cancel]
  refine congrArg (s⁻¹ * ·) ?_
  rw [intervalIntegral.integral_of_le hs.le]
  have hmin_m : Measurable (fun ω ↦ min (J s ω) s) :=
    (h.1.1.measurable_eval hs.le).min measurable_const
  have hmin_int : Integrable (fun ω ↦ min (J s ω) s) P :=
    Integrable.of_bound hmin_m.aestronglyMeasurable s (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (h.1.nonneg ω hs.le) hs.le)]; exact min_le_right _ _)
  refine (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
    measureReal_nonneg) (integral_nonneg fun ω ↦ le_min (h.1.nonneg ω hs.le) hs.le)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp htail_int)
      (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hmin_int
      (ae_of_all _ fun ω ↦ le_min (h.1.nonneg ω hs.le) hs.le)]
  have hLHS_lint : ∫⁻ x in Ioc (0 : ℝ) s, ENNReal.ofReal (P.real {ω | x < J s ω}) =
      ∫⁻ x in Ioc (0 : ℝ) s, ∫⁻ ω, S.indicator (fun _ ↦ 1) (x, ω) ∂P := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hmx : MeasurableSet {ω | x < J s ω} :=
      measurableSet_lt measurable_const (h.1.1.measurable_eval hs.le)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _),
      hS_x x, lintegral_indicator hmx, setLIntegral_one]
  have hRHS_lint : ∫⁻ ω, ENNReal.ofReal (min (J s ω) s) ∂P =
      ∫⁻ ω, (∫⁻ x in Ioc (0 : ℝ) s, S.indicator (fun _ ↦ 1) (x, ω)) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    have hmx_ω : MeasurableSet {x : ℝ | x < J s ω} :=
      measurableSet_lt measurable_id measurable_const
    rw [hS_ω ω, lintegral_indicator hmx_ω, setLIntegral_one, Measure.restrict_apply hmx_ω]
    have hm_nn : 0 ≤ min (J s ω) s := le_min (h.1.nonneg ω hs.le) hs.le
    have hsub1 : Ioo (0 : ℝ) (min (J s ω) s) ⊆ {x | x < J s ω} ∩ Ioc 0 s :=
      fun x hx ↦ ⟨hx.2.trans_le (min_le_left _ _), hx.1, hx.2.le.trans (min_le_right _ _)⟩
    have hsub2 : {x | x < J s ω} ∩ Ioc (0 : ℝ) s ⊆ Ioc 0 (min (J s ω) s) :=
      fun x ⟨hx1, hx2, hx3⟩ ↦ ⟨hx2, le_min hx1.le hx3⟩
    refine le_antisymm ?_ ?_
    · rw [← sub_zero (min (J s ω) s), ← Real.volume_Ioo]
      exact measure_mono hsub1
    · exact (measure_mono hsub2).trans_eq (by rw [Real.volume_Ioc, sub_zero])
  rw [hLHS_lint, hRHS_lint]
  exact lintegral_lintegral_swap ((measurable_const (a := (1 : ℝ≥0∞))).indicator hSm).aemeasurable

private theorem probReal_storageWorkload_zero_pos_le_integral_one_sub_exp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q) {s : ℝ} (hs : 0 < s) :
    P.real {ω | 0 < workload 0 J s ω} ≤
      (1 - Real.exp (-1))⁻¹ * s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q := by
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [probReal_storageWorkload_zero_pos_eq_div_integral h hs]
  have hmin_m : Measurable (fun ω ↦ min (J s ω) s) :=
    (h.1.1.measurable_eval hs.le).min measurable_const
  have hmin_int : Integrable (fun ω ↦ min (J s ω) s) P :=
    Integrable.of_bound hmin_m.aestronglyMeasurable s (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (h.1.nonneg ω hs.le) hs.le)]; exact min_le_right _ _)
  have hexp_m : Measurable (fun ω ↦ Real.exp (-(s⁻¹ * J s ω))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (h.1.1.measurable_eval hs.le)).neg
  have hexp_int : Integrable (fun ω ↦ Real.exp (-(s⁻¹ * J s ω))) P :=
    Integrable.of_bound hexp_m.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hs.le) (h.1.nonneg ω hs.le)))
  have hrhs_int : Integrable (fun ω ↦ (1 - Real.exp (-1))⁻¹ * s *
      (1 - Real.exp (-(s⁻¹ * J s ω)))) P := ((integrable_const 1).sub hexp_int).const_mul _
  have hmono := integral_mono hmin_int hrhs_int fun ω ↦
    min_le_const_mul_one_sub_exp (h.1.nonneg ω hs.le) hs
  rw [integral_const_mul, integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hmono
  have hlap : ∫ ω, Real.exp (-(s⁻¹ * J s ω)) ∂P =
      Real.exp (-s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q) := by
    simpa [neg_mul] using h.2.2 hs.le (inv_pos.mpr hs).le
  rw [hlap] at hmono
  have h1 : 1 - Real.exp (-s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q) ≤
      s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q := by
    linarith [Real.add_one_le_exp (-s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q)]
  have hmul := mul_le_mul_of_nonneg_left
    (hmono.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (inv_nonneg.mpr hs.le)
  refine hmul.trans_eq ?_
  field_simp [hs.ne', hc_pos.ne']

private lemma one_sub_exp_neg_le_rpow {y ε : ℝ} (hy : 0 ≤ y) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - Real.exp (-y) ≤ y ^ ε := by
  have hmin : 1 - Real.exp (-y) ≤ min y 1 :=
    le_min (by linarith [Real.add_one_le_exp (-y)]) (by linarith [Real.exp_pos (-y)])
  have hu0 : 0 ≤ min y 1 := le_min hy zero_le_one
  have hu_le : min y 1 ≤ (min y 1) ^ ε := by
    rcases eq_or_lt_of_le hu0 with h0 | hu_pos
    · rw [← h0, Real.zero_rpow hε0.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hu_pos (min_le_right y 1) hε1
  exact hmin.trans (hu_le.trans (Real.rpow_le_rpow hu0 (min_le_left y 1) hε0.le))

/-- Finite-intensity small-time empty-to-nonempty bound `B(s) = O(s)` whenever `Q(Ioi 0) < ⊤`. -/
theorem probReal_storageWorkload_zero_pos_le_of_finiteIntensity {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q) (hfin : Q (Ioi (0 : ℝ)) < ⊤)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 0 < workload 0 J s ω} ≤ ((1 - Real.exp (-1))⁻¹ * (Q (Ioi (0 : ℝ))).toReal) * s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h0 : {ω | 0 < workload 0 J 0 ω} = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      rw [mem_ofPred_eq, workload_zero le_rfl (h.1.1.zero_apply ω)] at hω; exact lt_irrefl 0 hω
    simp [h0]
  have hbase := probReal_storageWorkload_zero_pos_le_integral_one_sub_exp h hs_pos
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hQfin : IsFiniteMeasure (Q.restrict (Ioi (0 : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hint_exp : IntegrableOn (fun z : ℝ ↦ 1 - Real.exp (-(s⁻¹ * z))) (Ioi (0 : ℝ)) Q :=
    (integrable_const (μ := Q.restrict (Ioi (0 : ℝ))) (1 : ℝ)).mono' (by fun_prop)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun z hz ↦ by
        have hnn : 0 ≤ 1 - Real.exp (-(s⁻¹ * z)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (inv_pos.mpr hs_pos).le (mem_Ioi.mp hz).le)))
        rw [Real.norm_of_nonneg hnn]; linarith [Real.exp_pos (-(s⁻¹ * z))])
  have hint_le :
      ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q ≤ (Q (Ioi (0 : ℝ))).toReal := by
    have h1 := setIntegral_mono_on hint_exp
      (integrable_const (μ := Q.restrict (Ioi (0 : ℝ))) (1 : ℝ))
      measurableSet_Ioi fun z _ ↦ by linarith [Real.exp_pos (-(s⁻¹ * z))]
    simpa [Measure.real_def] using h1
  refine hbase.trans ?_
  calc (1 - Real.exp (-1))⁻¹ * s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q
      ≤ (1 - Real.exp (-1))⁻¹ * s * (Q (Ioi (0 : ℝ))).toReal :=
        mul_le_mul_of_nonneg_left hint_le (mul_nonneg (inv_nonneg.mpr hc_pos.le) hs_pos.le)
    _ = ((1 - Real.exp (-1))⁻¹ * (Q (Ioi (0 : ℝ))).toReal) * s := by ring

/-- Small-time empty-to-nonempty transition bound `B(s) ≤ C * s^(1 - ε)` for `s ∈ [0, 1]` whenever
`blumenthalGetoorIndex Q < ε ≤ 1` (`0 < ε`). -/
theorem probReal_storageWorkload_zero_pos_le_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : ProbabilityTheory.HasZeroDriftSubordinatorLaw P J Q) {ε : ℝ}
    (hε : ProbabilityTheory.blumenthalGetoorIndex Q < ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | 0 < workload 0 J s ω} ≤ C * s ^ (1 - ε) := by
  have hQ := h.2.1
  have hIoo_int := hQ.integrableOn_Ioo_rpow hε hε0
  have hIci_lt : Q (Ici (1 : ℝ)) < ⊤ :=
    (measure_mono (show Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ ‖x‖} from fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
      (hQ.1.1.measure_norm_ge_lt_top one_pos)
  let M : ℝ := max ((∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q) + (Q (Ici (1 : ℝ))).toReal) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨M / (1 - Real.exp (-1)), div_pos hM_pos hc_pos, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · have h0 : {ω | 0 < workload 0 J 0 ω} = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      rw [mem_ofPred_eq, workload_zero le_rfl (h.1.1.zero_apply ω)] at hω; exact lt_irrefl 0 hω
    rw [h0, measureReal_empty]
    exact mul_nonneg (div_nonneg hM_pos.le hc_pos.le) (Real.rpow_nonneg le_rfl _)
  let lam : ℝ := s⁻¹
  have hlam_ge : 1 ≤ lam := (one_le_inv₀ hs_pos).mpr hs.2
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam_ge
  have hIoo_exp : IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ioo 0 1) Q := by
    refine (hIoo_int.const_mul (lam ^ ε)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hnn : 0 ≤ 1 - Real.exp (-lam * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    rw [Real.norm_of_nonneg hnn, neg_mul, ← Real.mul_rpow hlam0 hx.1.le]
    exact one_sub_exp_neg_le_rpow (mul_nonneg hlam0 hx.1.le) hε0 hε1
  have hIci_exp : IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ici 1) Q := by
    have hfin : IsFiniteMeasure (Q.restrict (Ici (1 : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIci_lt⟩
    refine (integrable_const (μ := Q.restrict (Ici (1 : ℝ))) (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hnn : 0 ≤ 1 - Real.exp (-lam * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [Real.norm_of_nonneg hnn]
    linarith [Real.exp_pos (-lam * x)]
  have hΦ_le : ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q ≤ M * lam ^ ε := by
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    simp_rw [show ∀ z : ℝ, -(s⁻¹ * z) = -lam * z from fun z ↦ by ring]
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
      setIntegral_union hdisj measurableSet_Ici hIoo_exp hIci_exp]
    have h1 : ∫ x in Ioo (0 : ℝ) 1, (1 - Real.exp (-lam * x)) ∂Q ≤
        lam ^ ε * ∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hIoo_exp (hIoo_int.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      rw [neg_mul, ← Real.mul_rpow hlam0 hx.1.le]
      exact one_sub_exp_neg_le_rpow (mul_nonneg hlam0 hx.1.le) hε0 hε1
    have h2 : ∫ x in Ici (1 : ℝ), (1 - Real.exp (-lam * x)) ∂Q ≤
        lam ^ ε * (Q (Ici (1 : ℝ))).toReal := by
      have hconst : lam ^ ε * (Q (Ici (1 : ℝ))).toReal =
          ∫ _ in Ici (1 : ℝ), lam ^ ε ∂Q := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [hconst]
      have hfin : IsFiniteMeasure (Q.restrict (Ici (1 : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hIci_lt⟩
      refine setIntegral_mono_on hIci_exp (integrable_const (μ := Q.restrict (Ici (1 : ℝ))) _)
        measurableSet_Ici fun x _ ↦ ?_
      have h1pow : 1 ≤ lam ^ ε := Real.one_le_rpow hlam_ge hε0.le
      linarith [Real.exp_pos (-lam * x)]
    calc (∫ x in Ioo (0 : ℝ) 1, (1 - Real.exp (-lam * x)) ∂Q) +
          ∫ x in Ici (1 : ℝ), (1 - Real.exp (-lam * x)) ∂Q
        ≤ lam ^ ε * ∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q + lam ^ ε * (Q (Ici (1 : ℝ))).toReal :=
          add_le_add h1 h2
      _ = ((∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q) + (Q (Ici (1 : ℝ))).toReal) * lam ^ ε := by ring
      _ ≤ M * lam ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam0 _)
  have hpow_eq : s * lam ^ ε = s ^ (1 - ε) := by
    calc s * lam ^ ε = s ^ (1 : ℝ) * (s ^ (-1 : ℝ)) ^ ε := by
          rw [Real.rpow_one, Real.rpow_neg_one]
      _ = s ^ (1 : ℝ) * s ^ (-ε) := by rw [← Real.rpow_mul hs_pos.le]; congr 2; ring
      _ = s ^ ((1 : ℝ) + -ε) := (Real.rpow_add hs_pos _ _).symm
      _ = s ^ (1 - ε) := by rw [sub_eq_add_neg]
  refine (probReal_storageWorkload_zero_pos_le_integral_one_sub_exp h hs_pos).trans ?_
  calc (1 - Real.exp (-1))⁻¹ * s * ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-(s⁻¹ * z))) ∂Q
      ≤ (1 - Real.exp (-1))⁻¹ * s * (M * lam ^ ε) :=
        mul_le_mul_of_nonneg_left hΦ_le (mul_nonneg (inv_nonneg.mpr hc_pos.le) hs_pos.le)
    _ = M / (1 - Real.exp (-1)) * (s * lam ^ ε) := by ring
    _ = M / (1 - Real.exp (-1)) * s ^ (1 - ε) := by rw [hpow_eq]

end Papers.arxiv_2205_09980
