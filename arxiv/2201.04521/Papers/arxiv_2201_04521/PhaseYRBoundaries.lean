module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04521.PhaseYRValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Boundary Values $C_\alpha$ and $C_\beta$

Formalizes the closed-form value function formulas $C_\alpha$ (`eq:c_alpha`) along
$(d_\alpha(v), v, t)$ and $C_\beta$ (`eq:c_beta`) along $(d_\beta(v, t), v, t)$ when
$d_\beta(v, t) < d_\alpha(v)$ from Section 2 (`problem_formulation.tex:134–166`) of Mallory E.
Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"*
(`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.sG`, `sAlpha`, `sHatAlpha`, `cAlpha`, `cBeta`.
* `Papers.arxiv_2201_04521.phaseYRValue_on_dAlpha_eq_cAlpha`,
  `phaseYRValue_le_yellowAccel_cost`, `phaseYRValue_on_dBeta_eq_cBeta`.

## Source correspondence

* `problem_formulation.tex` lines 134–166 (`eq:c_alpha`,
  `eq:c_beta`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Closed-Form Boundary Values $C_\alpha$ (`eq:c_alpha`) and $C_\beta$ (`eq:c_beta`) -/

/-- Remaining time until the green light $s_G = T_G - t$ (`problem_formulation.tex:135`). -/
def sG (S : TrafficSignal) (tY t : ℝ) : ℝ := tG S tY - t

/-- Full-stop braking time $s_\alpha = v / \alpha$ (`problem_formulation.tex:135`). -/
def sAlpha (S : TrafficSignal) (v : ℝ) : ℝ := v / S.alpha

/-- Effective braking duration $\hat{s}_\alpha = \min(s_\alpha, s_G)$ before $T_G$
(`problem_formulation.tex:136`). -/
def sHatAlpha (S : TrafficSignal) (tY v t : ℝ) : ℝ := min (sAlpha S v) (sG S tY t)

/-- Closed-form value $C_\alpha = \hat{s}_\alpha c_2 \alpha^2 + c_3 s_G + q(\y(T_G))$ along the
stopping parabola $(d_\alpha(v), v, t)$ (`eq:c_alpha`). -/
def cAlpha (S : TrafficSignal) (tY v t : ℝ) : ℝ :=
  sHatAlpha S tY v t * S.c2 * S.alpha ^ 2 + S.c3 * sG S tY t +
    phaseGValue S (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY))

/-- Closed-form value $C_\beta = (c_1 \beta + c_2 \beta^2)\hat{s}_\beta + c_3 s_R + u(\y(T_R), T_R)$
along the yellow acceleration boundary $(d_\beta(v, t), v, t)$ (`eq:c_beta`). -/
def cBeta (S : TrafficSignal) (tY v t : ℝ) : ℝ :=
  (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
    phaseYRValue S tY
      (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))
      (tR S tY)

lemma sG_def (S : TrafficSignal) (tY t : ℝ) : sG S tY t = tG S tY - t := by
  have _ := S; rw [sG]
lemma sAlpha_def (S : TrafficSignal) (v : ℝ) : sAlpha S v = v / S.alpha := by
  have _ := S; rw [sAlpha]
lemma sHatAlpha_def (S : TrafficSignal) (tY v t : ℝ) :
    sHatAlpha S tY v t = min (sAlpha S v) (sG S tY t) := by
  have _ := S; rw [sHatAlpha]
lemma cAlpha_def (S : TrafficSignal) (tY v t : ℝ) :
    cAlpha S tY v t =
      sHatAlpha S tY v t * S.c2 * S.alpha ^ 2 + S.c3 * sG S tY t +
        phaseGValue S (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY)) := by
  have _ := S; rw [cAlpha]
lemma cBeta_def (S : TrafficSignal) (tY v t : ℝ) :
    cBeta S tY v t =
      (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
        phaseYRValue S tY
          (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))
          (tR S tY) := by
  have _ := S; rw [cBeta]

@[simp, grind =] lemma sG_apply (S : TrafficSignal) (tY t : ℝ) :
    sG S tY t = tG S tY - t := by rw [sG]
@[simp, grind =] lemma sAlpha_apply (S : TrafficSignal) (v : ℝ) :
    sAlpha S v = v / S.alpha := by rw [sAlpha]
@[simp, grind =] lemma sHatAlpha_apply (S : TrafficSignal) (tY v t : ℝ) :
    sHatAlpha S tY v t = min (sAlpha S v) (sG S tY t) := by rw [sHatAlpha]
@[simp, grind =] lemma cAlpha_apply (S : TrafficSignal) (tY v t : ℝ) :
    cAlpha S tY v t =
      sHatAlpha S tY v t * S.c2 * S.alpha ^ 2 + S.c3 * sG S tY t +
        phaseGValue S (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY)) := by
  rw [cAlpha]
@[simp, grind =] lemma cBeta_apply (S : TrafficSignal) (tY v t : ℝ) :
    cBeta S tY v t =
      (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
        phaseYRValue S tY
          (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))
          (tR S tY) := by
  rw [cBeta]

private lemma eq_zero_of_continuousOn_nonneg_integral_zero {a b : ℝ} {f : ℝ → ℝ}
    (hlt : a < b) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ s ∈ Set.Icc a b, 0 ≤ f s) (hint : ∫ s in a..b, f s = 0) :
    ∀ s ∈ Set.Icc a b, f s = 0 := by
  intro s₀ hs₀
  by_contra hne
  have hpos : 0 < f s₀ := lt_of_le_of_ne (hf_nn s₀ hs₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont s₀ hs₀) (f s₀ / 2) (half_pos hpos)
  let u₁ := max a (s₀ - δ / 2)
  let u₂ := min b (s₀ + δ / 2)
  have hu₁_le_s₀ : u₁ ≤ s₀ := max_le hs₀.1 (by linarith)
  have hs₀_le_u₂ : s₀ ≤ u₂ := le_min hs₀.2 (by linarith)
  have hu₁_lt_u₂ : u₁ < u₂ :=
    max_lt (lt_min hlt (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have hlo_sub : ∀ s ∈ Set.Icc u₁ u₂, f s₀ / 2 ≤ f s := fun s hs ↦ by
    have hd := hball ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right a (s₀ - δ / 2), hs.1],
        by linarith [min_le_right b (s₀ + δ / 2), hs.2]⟩)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hi1 : IntervalIntegrable f volume a u₁ :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (hu₁_le_s₀.trans hs₀.2))).intervalIntegrable_of_Icc
      (le_max_left _ _)
  have hi2 : IntervalIntegrable f volume u₁ u₂ :=
    (hf_cont.mono (Set.Icc_subset_Icc (le_max_left _ _)
      (min_le_left _ _))).intervalIntegrable_of_Icc hu₁_lt_u₂.le
  have hi3 : IntervalIntegrable f volume u₂ b :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (hs₀.1.trans hs₀_le_u₂))).intervalIntegrable_of_Icc
      (min_le_left _ _)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  have hnn1 : 0 ≤ ∫ s in a..u₁, f s :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs ↦
      hf_nn s ⟨hs.1, hs.2.trans (hu₁_le_s₀.trans hs₀.2)⟩
  have hnn3 : 0 ≤ ∫ s in u₂..b, f s :=
    intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs ↦
      hf_nn s ⟨(hs₀.1.trans hs₀_le_u₂).trans hs.1, hs.2⟩
  have hm := intervalIntegral.integral_mono_on hu₁_lt_u₂.le intervalIntegrable_const hi2 hlo_sub
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hmid_pos : 0 < (u₂ - u₁) * (f s₀ / 2) := mul_pos (sub_pos.mpr hu₁_lt_u₂) (half_pos hpos)
  linarith

/-- **Exact Parabola-of-Last-Resort Value Formula (`eq:c_alpha`, `problem_formulation.tex:140`)**:
during the red phase $t \in [T_R, T_G)$, for every speed $v \in [0, \bar{v}]$ with
$d_\alpha(v) \le \bar{d}$, the value function on $(d_\alpha(v), v, t)$ equals $C_\alpha$. -/
theorem phaseYRValue_on_dAlpha_eq_cAlpha {S : TrafficSignal} {tY t v : ℝ}
    (ht : t ∈ Set.Ico (tR S tY) (tG S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_bar : dAlpha S v ≤ S.dBar) :
    phaseYRValue S tY (stateVec (dAlpha S v) v) t = cAlpha S tY v t := by
  let x₀ := stateVec (dAlpha S v) v
  let aB := brakingControl S t v
  have hx₀_lo : S.dStar ≤ dAlpha S v := (S.dStar_lt_dEll.trans_le (dEll_le_dAlpha S v)).le
  have hx₀ : x₀ ∈ spatialDomain S := by
    rw [mem_spatialDomain_iff]; simp only [x₀, dCoord_stateVec, vCoord_stateVec]
    exact ⟨⟨hx₀_lo, hd_bar⟩, hv⟩
  have hadmB : IsAdmissiblePhaseYR S tY t x₀ aB (tG S tY) := by
    have hw := (admissiblePhaseYR_waiting_of_dAlpha_le
      ⟨(tY_lt_tR S tY).le.trans ht.1, ht.2.le⟩ hx₀ (by simp [x₀])).1
    simpa [x₀, aB] using hw
  let tSw := t + sHatAlpha S tY v t
  have hsHat_nn : 0 ≤ sHatAlpha S tY v t := by
    rw [sHatAlpha_apply, sAlpha_apply, sG_apply]
    exact le_min (div_nonneg hv.1 S.alpha_pos.le) (by linarith [ht.2])
  have ht_sw : t ≤ tSw := by dsimp [tSw]; linarith
  have hsw_tG : tSw ≤ tG S tY := by
    have hle : sHatAlpha S tY v t ≤ sG S tY t := by rw [sHatAlpha_apply]; exact min_le_right _ _
    dsimp [tSw]; rw [sG_apply] at hle; linarith
  have haB_congr : ∀ s ∈ Set.Ico t (tG S tY),
      aB s = if s < tSw then -S.alpha else 0 := fun s hs ↦ by
    simp only [aB, brakingControl_apply]
    have hle_stop : sHatAlpha S tY v t ≤ v / S.alpha := by simp [sHatAlpha_apply, sAlpha_apply]
    by_cases hslt : s < tSw
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hslt h]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [tSw] at hslt; linarith) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hslt]
      have hhat_eq : sHatAlpha S tY v t = v / S.alpha := by
        have hlt_sG : sAlpha S v < sG S tY t := by
          by_contra hge; push Not at hge
          have heq : sHatAlpha S tY v t = sG S tY t := by
            rw [sHatAlpha_apply]; exact min_eq_right hge
          dsimp [tSw] at hslt; rw [heq, sG_apply] at hslt; linarith [hs.2]
        rw [sHatAlpha_apply, min_eq_left hlt_sG.le, sAlpha_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by dsimp [tSw] at hslt; linarith) hslt
  have hcostB : phaseYRCost S tY x₀ t (tG S tY) aB = cAlpha S tY v t := by
    rw [phaseYRCost_apply, cAlpha_apply]
    have hcongr : ∫ r in t..(tG S tY), runningCost S (odeTraj t x₀ aB r) (aB r) =
        ∫ r in t..(tG S tY),
          runningCost S (odeTraj t x₀ (fun s ↦ if s < tSw then -S.alpha else 0) r)
            (if r < tSw then -S.alpha else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (tG S tY))] with s hsG hs
      rw [Set.uIoc_of_le ht.2.le] at hs
      simp only [runningCost_apply, haB_congr s ⟨hs.1.le, hs.2.lt_of_ne hsG⟩]
    rw [hcongr, integral_runningCost_step_zero ht_sw hsw_tG (neg_alpha_mem_controlSet S) x₀,
      max_eq_right (neg_nonpos.mpr S.alpha_pos.le)]
    dsimp [tSw]; rw [sG_apply]; ring
  refine le_antisymm ((phaseYRValue_le_of_admissible hadmB).trans_eq hcostB) ?_
  rw [phaseYRValue_def]
  refine le_csInf ⟨_, aB, tG S tY, hadmB, rfl⟩ ?_
  rintro _ ⟨a, exitT, hadm, rfl⟩
  rcases isAdmissiblePhaseYR_iff.mp hadm with
    ⟨ha_m, ha_c, hle1, _, hexit, _, hsp, hbranch⟩
  have hnot_cr : ¬ IsCrossingPhaseYR S tY t x₀ a exitT := by
    rw [isCrossingPhaseYR_iff]
    rintro (⟨ht_le, hsub⟩ | ⟨_, hd_lt⟩)
    · rcases le_antisymm ht_le ht.1 with rfl
      rcases hsub with hmin | ⟨_, hdR, hvR⟩
      · rw [min_eq_right hle1, odeTraj_self, show dCoord x₀ = dAlpha S v by simp [x₀]] at hmin
        exact not_lt_of_ge (dEll_le_dAlpha S v) hmin
      · rw [odeTraj_self] at hdR hvR
        have hv_pos : 0 < v := by simpa [x₀] using hvR
        exact (dEll_lt_dAlpha_of_ne_zero S hv_pos.ne').ne'
          (by rwa [show dCoord x₀ = dAlpha S v by simp [x₀]] at hdR)
    · exact not_lt_of_ge (dEll_le_dAlpha S v)
        (by rwa [show dCoord x₀ = dAlpha S v by simp [x₀]] at hd_lt)
  have hwt := isWaitingPhaseYR_iff.mp (hbranch.resolve_left hnot_cr)
  have ht_lt_ex : t < exitT := by
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    subst heq
    have hd_st : dCoord x₀ = S.dStar := by
      have h := hexit.resolve_left ht.2.ne
      rwa [odeTraj_self] at h
    have hx₀_d : dCoord x₀ = dAlpha S v := by simp [x₀]
    linarith [S.dStar_lt_dEll, dEll_le_dAlpha S v]
  have hphi_cont : Continuous (fun r ↦ phiAlpha S (odeTraj t x₀ a r)) :=
    (continuous_phiAlpha S).comp (continuous_odeTraj_of_mem_controlSet ha_m ha_c)
  have hphi_ge_Ico : ∀ r ∈ Set.Ico t exitT, S.dEll ≤ phiAlpha S (odeTraj t x₀ a r) := fun r hr ↦
    (dAlpha_le_dCoord_iff_dEll_le_phiAlpha S _).mp
      (hwt r ⟨by rw [max_eq_left ht.1]; exact hr.1, hr.2⟩)
  have hphi_ge_ex : S.dEll ≤ phiAlpha S (odeTraj t x₀ a exitT) := by
    have hne : (𝓝[Set.Iio exitT] exitT).NeBot := nhdsWithin_Iio_neBot le_rfl
    refine ge_of_tendsto
      (hphi_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio exitT))) ?_
    filter_upwards [Ioo_mem_nhdsLT ht_lt_ex] with r hr
    exact hphi_ge_Ico r ⟨hr.1.le, hr.2⟩
  have hex_eq : exitT = tG S tY := by
    refine hexit.resolve_right fun hhit ↦ ?_
    have hsq : 0 ≤ (vCoord (odeTraj t x₀ a exitT)) ^ 2 / (2 * S.alpha) := by
      have := S.alpha_pos; positivity
    rw [phiAlpha_apply, hhit] at hphi_ge_ex; linarith [S.dStar_lt_dEll]
  subst hex_eq
  have hphi_x₀ : phiAlpha S x₀ = S.dEll := by
    simp only [x₀, phiAlpha_apply, dCoord_stateVec, vCoord_stateVec, dAlpha_apply]; ring
  have hphi_all : ∀ r ∈ Set.Icc t (tG S tY), phiAlpha S (odeTraj t x₀ a r) = S.dEll := by
    intro r hr
    have hhi := phiAlpha_odeTraj_le hr.1 ha_m ha_c
      fun s hs ↦ (mem_spatialDomain_iff.mp (hsp s ⟨hs.1, hs.2.trans hr.2⟩)).2.1
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · linarith [hphi_ge_ex, hphi_x₀]
    · linarith [hphi_ge_Ico r ⟨hr.1, hlt⟩, hphi_x₀]
  have hv_eq_sw : ∀ r ∈ Set.Icc t tSw, odeVel t v a r = v - S.alpha * (r - t) := by
    have hstep : ∀ r ∈ Set.Icc t tSw, r < t + v / S.alpha →
        odeVel t v a r = v - S.alpha * (r - t) := by
      intro r hr hr_lt
      let m := v - S.alpha * (r - t)
      have hm_pos : 0 < m := by
        have := (lt_div_iff₀ S.alpha_pos).mp (show r - t < v / S.alpha by linarith)
        dsimp [m]; linarith [mul_comm (r - t) S.alpha]
      have hv_ge : ∀ s ∈ Set.Icc t r, m ≤ vCoord (odeTraj t x₀ a s) := fun s hs ↦ by
        have hlo := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
          (intervalIntegrable_of_mem_controlSet ha_m ha_c t s)
          fun θ _ ↦ (mem_controlSet_iff.mp (ha_c θ)).1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
        have h1 : S.alpha * (s - t) ≤ S.alpha * (r - t) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) S.alpha_pos.le
        simp only [x₀, vCoord_odeTraj, vCoord_stateVec, odeVel_def]; dsimp [m]; linarith
      have hint_m : IntervalIntegrable (fun s ↦ m * (1 + a s / S.alpha)) volume t r :=
        (intervalIntegrable_const.add
          ((intervalIntegrable_of_mem_controlSet ha_m ha_c t r).div_const S.alpha)).const_mul m
      obtain ⟨hint_v, hsub⟩ := phiAlpha_odeTraj_sub_eq ha_m ha_c r (t := t) (x := x₀)
      have hint_z : ∫ s in t..r, vCoord (odeTraj t x₀ a s) * (1 + a s / S.alpha) = 0 := by
        linarith [hphi_all r ⟨hr.1, hr.2.trans hsw_tG⟩, hphi_x₀]
      have hmono := intervalIntegral.integral_mono_on hr.1 hint_m hint_v fun s hs ↦
        mul_le_mul_of_nonneg_right (hv_ge s hs) (by
          have hdiv : -1 ≤ a s / S.alpha :=
            (le_div_iff₀ S.alpha_pos).mpr (by linarith [(mem_controlSet_iff.mp (ha_c s)).1])
          linarith)
      rw [hint_z, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const
          ((intervalIntegrable_of_mem_controlSet ha_m ha_c t r).div_const S.alpha),
        intervalIntegral.integral_const, smul_eq_mul, mul_one,
        intervalIntegral.integral_div, show ∫ s in t..r, a s = odeVel t v a r - v by
          rw [odeVel_def]; ring] at hmono
      have hv_r_ge : v - S.alpha * (r - t) ≤ odeVel t v a r := by
        simpa [x₀, m] using hv_ge r ⟨hr.1, le_rfl⟩
      have hterm_nn : 0 ≤ r - t + (odeVel t v a r - v) / S.alpha := by
        have hdiv := (le_div_iff₀ S.alpha_pos).mpr
          (by linarith : -(r - t) * S.alpha ≤ odeVel t v a r - v)
        linarith
      have hzero : r - t + (odeVel t v a r - v) / S.alpha = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hmono hm_pos) hterm_nn
      have hmul := congrArg (· * S.alpha) hzero
      simp only [add_mul, div_mul_cancel₀ _ S.alpha_pos.ne', zero_mul] at hmul
      linarith
    intro r hr
    have hr_le : r ≤ t + v / S.alpha := by
      have : sHatAlpha S tY v t ≤ v / S.alpha := by simp [sHatAlpha_apply, sAlpha_apply]
      dsimp [tSw] at hr; linarith [hr.2]
    rcases lt_or_eq_of_le hr_le with hlt | heq
    · exact hstep r hr hlt
    · rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simp only [zero_div, add_zero] at heq; subst heq; simp
      · have ht_lt_r : t < r := by rw [heq]; linarith [div_pos hv_pos S.alpha_pos]
        have hvc := continuous_odeVel_of_bounded ha_m (control_norm_bound ha_c) (t := t) (v₀ := v)
        have hlin_c : Continuous (fun u ↦ v - S.alpha * (u - t)) := by fun_prop
        have hne : (𝓝[Set.Iio r] r).NeBot := nhdsWithin_Iio_neBot le_rfl
        refine tendsto_nhds_unique
          (hvc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r))) ?_
        refine (hlin_c.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio r))).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT ht_lt_r] with u hu
        exact (hstep u ⟨hu.1.le, hu.2.le.trans hr.2⟩ (heq ▸ hu.2)).symm
  obtain ⟨hB1, hB2, _⟩ := odeTraj_brakingControl_eq (S := S) (t := t) (x := x₀) (by simp [x₀, hv.1])
  rw [show vCoord x₀ = v by simp [x₀]] at hB1 hB2
  have hsw_le_stop : tSw ≤ t + v / S.alpha := by
    have : sHatAlpha S tY v t ≤ v / S.alpha := by simp [sHatAlpha_apply, sAlpha_apply]
    dsimp [tSw]; linarith
  have htraj_tG : odeTraj t x₀ a (tG S tY) = odeTraj t x₀ aB (tG S tY) := by
    have hsw_eq : odeTraj t x₀ a tSw = odeTraj t x₀ aB tSw := by
      have hd_eq : odePos t (dAlpha S v) v a tSw =
          dAlpha S v - v * (tSw - t) + S.alpha / 2 * (tSw - t) ^ 2 := by
        rw [odePos_def]
        have hcongr : ∫ s in t..tSw, odeVel t v a s = ∫ s in t..tSw, (v - S.alpha * (s - t)) :=
          intervalIntegral.integral_congr fun s hs ↦
            hv_eq_sw s (by rwa [Set.uIcc_of_le ht_sw] at hs)
        have hc_eq := odePos_const t (dAlpha S v) v (-S.alpha) tSw
        rw [odePos_def] at hc_eq
        have hc2 : ∫ s in t..tSw, odeVel t v (fun _ ↦ -S.alpha) s =
            ∫ s in t..tSw, (v - S.alpha * (s - t)) :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [odeVel_const]; ring
        rw [hcongr, ← hc2]; linarith
      rw [odeTraj_def, hB1 tSw ⟨ht_sw, hsw_le_stop⟩]
      simp only [x₀, dCoord_stateVec, vCoord_stateVec, hd_eq, hv_eq_sw tSw ⟨ht_sw, le_rfl⟩]
    rcases eq_or_lt_of_le hsw_tG with h_eq | h_lt
    · simpa [h_eq, aB] using hsw_eq
    · have hhat_eq : sHatAlpha S tY v t = v / S.alpha := by
        have hlt_sG : sAlpha S v < sG S tY t := by
          by_contra hge; push Not at hge
          have heq : sHatAlpha S tY v t = sG S tY t := by
            rw [sHatAlpha_apply]; exact min_eq_right hge
          dsimp [tSw] at h_lt; rw [heq, sG_apply] at h_lt; linarith
        rw [sHatAlpha_apply, min_eq_left hlt_sG.le, sAlpha_apply]
      have htSw_stop : tSw = t + v / S.alpha := by dsimp [tSw]; rw [hhat_eq]
      have ha_sw_stop : odeTraj t x₀ a tSw = stateVec S.dEll 0 := by
        rw [hsw_eq, htSw_stop, hB2 (t + v / S.alpha) le_rfl, hphi_x₀]
      have hd_le_tG : dCoord (odeTraj t x₀ a (tG S tY)) ≤ S.dEll := by
        have hant := odePos_antitoneOn ha_m ha_c (t := t) (t₁ := tSw) (t₂ := tG S tY) (x := x₀)
          (fun s hs ↦ (mem_spatialDomain_iff.mp (hsp s ⟨ht_sw.trans hs.1, hs.2⟩)).2.1)
          ⟨le_rfl, hsw_tG⟩ ⟨hsw_tG, le_rfl⟩ hsw_tG
        rwa [ha_sw_stop, dCoord_stateVec] at hant
      have hphi_tG := hphi_all (tG S tY) ⟨ht.2.le, le_rfl⟩
      rw [phiAlpha_apply] at hphi_tG
      have hsq_nn : 0 ≤ (vCoord (odeTraj t x₀ a (tG S tY))) ^ 2 / (2 * S.alpha) := by
        have := S.alpha_pos; positivity
      have hsq_zero : (vCoord (odeTraj t x₀ a (tG S tY))) ^ 2 / (2 * S.alpha) = 0 := by linarith
      have hv_tG_zero : vCoord (odeTraj t x₀ a (tG S tY)) = 0 :=
        sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq_zero).resolve_right (by linarith [S.alpha_pos]))
      have ha_tG : odeTraj t x₀ a (tG S tY) = stateVec S.dEll 0 := by
        rw [← stateVec_eta (odeTraj t x₀ a (tG S tY)), show dCoord (odeTraj t x₀ a (tG S tY)) =
          S.dEll by linarith, hv_tG_zero]
      rw [ha_tG, show aB = brakingControl S t v from rfl,
        hB2 (tG S tY) (htSw_stop ▸ hsw_tG), hphi_x₀]
  rw [phaseYRCost_apply, cAlpha_apply, htraj_tG,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c t tSw)
      (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c tSw (tG S tY))]
  have hint_a_sw : ∫ s in t..tSw, a s = -S.alpha * sHatAlpha S tY v t := by
    have hv_sw := hv_eq_sw tSw ⟨ht_sw, le_rfl⟩
    rw [odeVel_def] at hv_sw; dsimp [tSw] at hv_sw ⊢; linarith
  have hI1_ge : (S.c2 * S.alpha ^ 2 + S.c3) * sHatAlpha S tY v t ≤
      ∫ s in t..tSw, runningCost S (odeTraj t x₀ a s) (a s) := by
    have haff_int : IntervalIntegrable
        (fun s ↦ (-2 * S.c2 * S.alpha) * a s + (-S.c2 * S.alpha ^ 2 + S.c3)) volume t tSw :=
      ((intervalIntegrable_of_mem_controlSet ha_m ha_c t tSw).const_mul _).add
        intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on ht_sw haff_int
      (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c t tSw) fun s _ ↦ by
        rw [runningCost_apply]
        linarith [mul_nonneg S.c1_nonneg (le_max_right (a s) 0),
          mul_nonneg S.c2_nonneg (sq_nonneg (a s + S.alpha))]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_of_mem_controlSet ha_m ha_c t tSw).const_mul _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hint_a_sw, intervalIntegral.integral_const,
      smul_eq_mul] at hm
    dsimp [tSw] at hm; linarith
  have hI2_ge : S.c3 * (tG S tY - tSw) ≤
      ∫ s in tSw..(tG S tY), runningCost S (odeTraj t x₀ a s) (a s) := by
    have hm := intervalIntegral.integral_mono_on hsw_tG intervalIntegrable_const
      (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c tSw (tG S tY))
      fun s _ ↦ c3_le_runningCost S _ (a s)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
  have hsum_eq : (S.c2 * S.alpha ^ 2 + S.c3) * sHatAlpha S tY v t + S.c3 * (tG S tY - tSw) =
      sHatAlpha S tY v t * S.c2 * S.alpha ^ 2 + S.c3 * sG S tY t := by
    dsimp [tSw]; rw [sG_apply]; ring
  linarith

lemma dEll_le_dBeta {S : TrafficSignal} {tY t v : ℝ} (ht : t ≤ tR S tY)
    (hv : v ∈ Set.Icc 0 S.vBar) : S.dEll ≤ dBeta S tY v t := by
  have hsR_nn : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  have hsB_nn : 0 ≤ sBeta S v := by
    rw [sBeta_apply]; exact div_nonneg (sub_nonneg.mpr hv.2) S.beta_pos.le
  by_cases hvc : v ≤ vCrit S tY t
  · rw [dBeta_of_le_vCrit hvc]
    have : 0 ≤ S.beta / 2 * (sR S tY t) ^ 2 := by have := S.beta_pos; positivity
    linarith [mul_nonneg hv.1 hsR_nn]
  · push Not at hvc; rw [dBeta_of_vCrit_le hvc.le]
    have hsB_le : sBeta S v ≤ sR S tY t := by
      rw [vCrit_apply] at hvc; rw [sBeta_apply, div_le_iff₀ S.beta_pos]; linarith
    have : 0 ≤ S.beta / 2 * (sBeta S v) ^ 2 := by have := S.beta_pos; positivity
    linarith [mul_nonneg hv.1 hsB_nn, mul_nonneg S.vBar_pos.le (sub_nonneg.mpr hsB_le)]

/-- Upper bound on `phaseYRValue` for any yellow-phase state `(d₀, v, t)` with `d₀ ≤ dBeta(v, t)`
that stays upstream of `dStar` through `tR` under `yellowAccelControl`. -/
theorem phaseYRValue_le_yellowAccel_cost {S : TrafficSignal} {tY t d₀ v : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_hi : d₀ ≤ dBeta S tY v t) (hd_bar : d₀ ≤ S.dBar)
    (hd_lo : S.dStar < d₀ - (dBeta S tY v t - S.dEll)) :
    let xR := odeTraj t (stateVec d₀ v) (yellowAccelControl S tY t v) (tR S tY)
    phaseYRValue S tY xR (tR S tY) =
      phaseGValue S (stateVec (d₀ - (dBeta S tY v t - S.dEll))
        (min S.vBar (v + S.beta * sR S tY t))) ∧
    phaseYRValue S tY (stateVec d₀ v) t ≤
      (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t +
        phaseYRValue S tY xR (tR S tY) := by
  intro xR
  let x₀ := stateVec d₀ v
  let aY := yellowAccelControl S tY t v
  let dR := d₀ - (dBeta S tY v t - S.dEll)
  let vR := min S.vBar (v + S.beta * sR S tY t)
  have hsR_pos : 0 < sR S tY t := by rw [sR_apply]; linarith [ht.2]
  have hsB_nn : 0 ≤ sBeta S v := by
    rw [sBeta_apply]; exact div_nonneg (sub_nonneg.mpr hv.2) S.beta_pos.le
  obtain ⟨hv_aY, hend_aY, _⟩ :=
    odeTraj_yellowAccelControl_properties (S := S) (tY := tY) (d₀ := d₀) ht.2.le hv
  have hxR_eq : xR = stateVec dR vR := hend_aY
  have hvR_Ioc : vR ∈ Set.Ioc 0 S.vBar :=
    ⟨lt_min S.vBar_pos (by linarith [hv.1, mul_pos S.beta_pos hsR_pos]), min_le_left _ _⟩
  have hdR_le_dEll : dR ≤ S.dEll := by dsimp [dR]; linarith
  have haY_m : Measurable aY := measurable_yellowAccelControl S tY t v
  have haY_c : ∀ s, aY s ∈ controlSet S := yellowAccelControl_mem_controlSet S tY t v
  have hsp_aY : ∀ r ∈ Set.Icc t (tR S tY),
      S.dStar < dCoord (odeTraj t x₀ aY r) ∧ odeTraj t x₀ aY r ∈ spatialDomain S := fun r hr ↦ by
    have hant_lo := odePos_antitoneOn haY_m haY_c (t := t) (t₁ := t) (t₂ := tR S tY) (x := x₀)
      (fun s hs ↦ (hv_aY s hs).1) hr ⟨ht.2.le, le_rfl⟩ hr.2
    have hant_hi := odePos_antitoneOn haY_m haY_c (t := t) (t₁ := t) (t₂ := tR S tY) (x := x₀)
      (fun s hs ↦ (hv_aY s hs).1) ⟨le_rfl, ht.2.le⟩ hr hr.1
    have hd_ge : dR ≤ dCoord (odeTraj t x₀ aY r) := by
      have : dCoord xR = dR := by rw [hxR_eq, dCoord_stateVec]
      exact this ▸ hant_lo
    have hd_le : dCoord (odeTraj t x₀ aY r) ≤ S.dBar := by
      rw [odeTraj_self, show dCoord x₀ = d₀ by simp [x₀]] at hant_hi; exact hant_hi.trans hd_bar
    exact ⟨hd_lo.trans_le hd_ge,
      mem_spatialDomain_iff.mpr ⟨⟨(hd_lo.trans_le hd_ge).le, hd_le⟩, hv_aY r hr⟩⟩
  have hxR_sp : xR ∈ spatialDomain S := (hsp_aY (tR S tY) ⟨ht.2.le, le_rfl⟩).2
  have hxR_val : phaseYRValue S tY xR (tR S tY) = phaseGValue S (stateVec dR vR) := by
    rcases lt_or_eq_of_le hdR_le_dEll with hlt | heq
    · rw [← hxR_eq]
      exact phaseYRValue_downstream_eq_phaseGValue ⟨le_rfl, (tR_lt_tG S tY).le⟩ hxR_sp
        (by rw [hxR_eq, dCoord_stateVec]; exact hlt)
    · rw [hxR_eq, heq]; exact phaseYRValue_at_tR_dEll_pos_vel tY hvR_Ioc
  refine ⟨hxR_val, ?_⟩
  let tSw := t + sHatBeta S tY v t
  have ht_sw : t ≤ tSw := by
    have : 0 ≤ sHatBeta S tY v t := by rw [sHatBeta_apply]; exact le_min hsB_nn hsR_pos.le
    dsimp [tSw]; linarith
  have hsw_tR : tSw ≤ tR S tY := by
    have hle : sHatBeta S tY v t ≤ sR S tY t := by rw [sHatBeta_apply]; exact min_le_right _ _
    dsimp [tSw]; rw [sR_apply] at hle; linarith
  have hint_aY : ∫ r in t..(tR S tY), runningCost S (odeTraj t x₀ aY r) (aY r) =
      (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t := by
    have haY_eq : aY = fun s ↦ if s < tSw then S.beta else 0 := by
      ext s; rw [show aY = yellowAccelControl S tY t v from rfl, yellowAccelControl_def]
    rw [haY_eq, integral_runningCost_step_zero ht_sw hsw_tR (beta_mem_controlSet S) x₀,
      max_eq_left S.beta_pos.le]
    dsimp [tSw]; rw [sR_apply]; ring
  have hcr_at : ∀ z ex, tR S tY ≤ ex → z = xR →
      dCoord z < S.dEll ∨ (tR S tY ≤ ex ∧ dCoord z = S.dEll ∧ 0 < vCoord z) := by
    intro z ex hex hz; subst hz; rw [hxR_eq, dCoord_stateVec, vCoord_stateVec]
    rcases lt_or_eq_of_le hdR_le_dEll with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨hex, heq, hvR_Ioc.1⟩
  have hne_xR : {c : ℝ | ∃ b ex, IsAdmissiblePhaseYR S tY (tR S tY) xR b ex ∧
      c = phaseYRCost S tY xR (tR S tY) ex b}.Nonempty := by
    obtain ⟨aG, TG, hadmG⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hxR_sp (tR S tY)
    rcases isAdmissiblePhaseG_iff.mp hadmG with ⟨haG_m, haG_c, htR_TG, hspG, hhitG, hpreG⟩
    let ex := min TG (tG S tY)
    have htR_ex : tR S tY ≤ ex := le_min htR_TG (tR_lt_tG S tY).le
    refine ⟨_, aG, ex, isAdmissiblePhaseYR_mk haG_m haG_c htR_ex (min_le_right _ _) ?_
      (fun r hr ↦ hpreG r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩)
      (fun r hr ↦ hspG r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨le_rfl, ?_⟩))), rfl⟩
    · by_cases hle : TG ≤ tG S tY
      · exact Or.inr (by rw [show ex = TG from min_eq_left hle]; exact hhitG)
      · exact Or.inl (min_eq_right (le_of_not_ge hle))
    · rw [min_eq_right htR_ex, odeTraj_self]; exact hcr_at xR ex htR_ex rfl
  have hbdd_xR : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseYR S tY (tR S tY) xR b ex ∧
      c = phaseYRCost S tY xR (tR S tY) ex b} :=
    ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseYRCost_nonneg (isAdmissiblePhaseYR_iff.mp hb).2.2.1 b⟩
  rw [le_iff_forall_pos_lt_add]
  intro ε hε
  obtain ⟨_, ⟨a₁, ex₁, hadm₁, rfl⟩, hlt₁⟩ :=
    (csInf_lt_iff hbdd_xR hne_xR).mp (by rw [← phaseYRValue_def]; exact lt_add_of_pos_right _ hε)
  rcases isAdmissiblePhaseYR_iff.mp hadm₁ with
    ⟨ha₁_m, ha₁_c, htR_ex₁, hex₁_tG, hexit₁, hpre₁, hsp₁, _⟩
  obtain ⟨hsp_m, hsp_c, hsp_1, hsp_2⟩ := odeTraj_splice ht.2.le haY_m ha₁_m haY_c ha₁_c (x := x₀)
  let a_comb : ℝ → ℝ := fun s ↦ if s < tR S tY then aY s else a₁ s
  have hxR_comb : odeTraj t x₀ a_comb (tR S tY) = xR := hsp_1 (tR S tY) ⟨ht.2.le, le_rfl⟩
  have hadm_comb : IsAdmissiblePhaseYR S tY t x₀ a_comb ex₁ := by
    refine isAdmissiblePhaseYR_mk hsp_m hsp_c (ht.2.le.trans htR_ex₁) hex₁_tG ?_ ?_ ?_
      (Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨ht.2.le, ?_⟩)))
    · rcases hexit₁ with rfl | hd
      · exact Or.inl rfl
      · exact Or.inr (by dsimp only [a_comb]; rw [hsp_2 ex₁ htR_ex₁]; exact hd)
    · intro r hr; by_cases hrR : r ≤ tR S tY
      · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrR⟩]; exact (hsp_aY r ⟨hr.1, hrR⟩).1
      · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrR)]; exact hpre₁ r ⟨le_of_not_ge hrR, hr.2⟩
    · intro r hr; by_cases hrR : r ≤ tR S tY
      · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrR⟩]; exact (hsp_aY r ⟨hr.1, hrR⟩).2
      · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrR)]; exact hsp₁ r ⟨le_of_not_ge hrR, hr.2⟩
    · rw [min_eq_right htR_ex₁]; exact hcr_at _ ex₁ htR_ex₁ hxR_comb
  have hcost_comb : phaseYRCost S tY x₀ t ex₁ a_comb =
      (∫ r in t..(tR S tY), runningCost S (odeTraj t x₀ aY r) (aY r)) +
        phaseYRCost S tY xR (tR S tY) ex₁ a₁ := by
    rw [phaseYRCost_apply, phaseYRCost_apply]
    have hend : odeTraj t x₀ a_comb ex₁ = odeTraj (tR S tY) xR a₁ ex₁ := hsp_2 ex₁ htR_ex₁
    rw [hend, ← add_assoc,
      integral_runningCost_splice ht.2.le htR_ex₁ x₀ xR haY_m ha₁_m haY_c ha₁_c]
  have hval_le := phaseYRValue_le_of_admissible hadm_comb
  rw [hcost_comb, hint_aY] at hval_le
  exact lt_of_le_of_lt hval_le (by linarith)

lemma exitT_gt_tR_and_dCoord_ge {S : TrafficSignal} {tY t exitT : ℝ} {x : StateVec}
    {a : ℝ → ℝ} (ht : t ∈ Set.Ico tY (tR S tY)) (hx : x ∈ spatialDomain S)
    (hadm : IsAdmissiblePhaseYR S tY t x a exitT)
    (hd_lo : S.dStar < dCoord x - (dBeta S tY (vCoord x) t - S.dEll)) :
    tR S tY < exitT ∧
      dCoord x - (dBeta S tY (vCoord x) t - S.dEll) ≤ dCoord (odeTraj t x a (tR S tY)) := by
  rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, hle1, _, hexit, _, hsp, _⟩
  obtain ⟨_, _, hdom⟩ := odeTraj_yellowAccelControl_properties (S := S) (tY := tY)
    (d₀ := dCoord x) ht.2.le (mem_spatialDomain_iff.mp hx).2
  rw [stateVec_eta] at hdom
  have htR_lt_ex : tR S tY < exitT := by
    by_contra hex_le; push Not at hex_le
    have hd_ex : dCoord (odeTraj t x a exitT) = S.dStar :=
      hexit.resolve_left (lt_of_le_of_lt hex_le (tR_lt_tG S tY)).ne
    obtain ⟨hc_m, hc_c, hc_1, hc_2⟩ :=
      odeTraj_splice hle1 ha_m measurable_const ha_c (fun _ ↦ zero_mem_controlSet S) (x := x)
    let a_ext : ℝ → ℝ := fun s ↦ if s < exitT then a s else 0
    have hv_ext : ∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x a_ext r) ≤ S.vBar := fun r hr ↦ by
      by_cases hrex : r ≤ exitT
      · dsimp only [a_ext]; rw [hc_1 r ⟨hr.1, hrex⟩]
        exact (mem_spatialDomain_iff.mp (hsp r ⟨hr.1, hrex⟩)).2.2
      · dsimp only [a_ext]; rw [hc_2 r (le_of_not_ge hrex), ← stateVec_eta (odeTraj t x a exitT),
          odeTraj_const, vCoord_stateVec, zero_mul, add_zero]
        exact (mem_spatialDomain_iff.mp (hsp exitT ⟨hle1, le_rfl⟩)).2.2
    have hd_ge := (hdom a_ext hc_m hc_c hv_ext).2
    have hd_le_st : dCoord (odeTraj t x a_ext (tR S tY)) ≤ S.dStar := by
      dsimp only [a_ext]
      rw [hc_2 (tR S tY) hex_le, ← stateVec_eta (odeTraj t x a exitT), odeTraj_const,
        dCoord_stateVec, hd_ex]
      linarith [mul_nonneg (mem_spatialDomain_iff.mp (hsp exitT ⟨hle1, le_rfl⟩)).2.1
        (sub_nonneg.mpr hex_le)]
    linarith
  refine ⟨htR_lt_ex, (hdom a ha_m ha_c fun r hr ↦ ?_).2⟩
  exact (mem_spatialDomain_iff.mp (hsp r ⟨hr.1, hr.2.trans htR_lt_ex.le⟩)).2.2

/-- **Exact Yellow-Boundary Value Formula (`eq:c_beta`, `problem_formulation.tex:163`)**:
during the yellow phase $t \in [T_Y, T_R)$, for $v \in [0, \bar{v}]$ with
$d_\beta(v, t) \le \bar{d}$ and $d_\beta(v, t) < d_\alpha(v)$, the value function on
$(d_\beta(v, t), v, t)$ equals $C_\beta$. -/
theorem phaseYRValue_on_dBeta_eq_cBeta {S : TrafficSignal} {tY t v : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_bar : dBeta S tY v t ≤ S.dBar) (hd_lt_alpha : dBeta S tY v t < dAlpha S v) :
    phaseYRValue S tY (stateVec (dBeta S tY v t) v) t = cBeta S tY v t := by
  let x₀ := stateVec (dBeta S tY v t) v
  let aY := yellowAccelControl S tY t v
  let xR := odeTraj t x₀ aY (tR S tY)
  have hsR_pos : 0 < sR S tY t := by rw [sR_apply]; linarith [ht.2]
  have hsB_nn : 0 ≤ sBeta S v := by
    rw [sBeta_apply]; exact div_nonneg (sub_nonneg.mpr hv.2) S.beta_pos.le
  have hdB_ge_dEll : S.dEll ≤ dBeta S tY v t := dEll_le_dBeta ht.2.le hv
  obtain ⟨_, hend_aY, hdom_aY⟩ :=
    odeTraj_yellowAccelControl_properties (S := S) (tY := tY) (d₀ := dBeta S tY v t) ht.2.le hv
  let vR := min S.vBar (v + S.beta * sR S tY t)
  have hxR_eq : xR = stateVec S.dEll vR := by dsimp [xR, x₀, aY, vR]; rw [hend_aY]; congr 1; ring
  have hvR_Ioc : vR ∈ Set.Ioc 0 S.vBar :=
    ⟨lt_min S.vBar_pos (by linarith [hv.1, mul_pos S.beta_pos hsR_pos]), min_le_left _ _⟩
  have haY_m : Measurable aY := measurable_yellowAccelControl S tY t v
  have haY_c : ∀ s, aY s ∈ controlSet S := yellowAccelControl_mem_controlSet S tY t v
  let tSw := t + sHatBeta S tY v t
  have ht_sw : t ≤ tSw := by
    have : 0 ≤ sHatBeta S tY v t := by rw [sHatBeta_apply]; exact le_min hsB_nn hsR_pos.le
    dsimp [tSw]; linarith
  have hsw_tR : tSw ≤ tR S tY := by
    have hle : sHatBeta S tY v t ≤ sR S tY t := by rw [sHatBeta_apply]; exact min_le_right _ _
    dsimp [tSw]; rw [sR_apply] at hle; linarith
  refine le_antisymm ?_ ?_
  · rw [cBeta_apply]
    exact (phaseYRValue_le_yellowAccel_cost ht hv le_rfl hd_bar
      (by linarith [S.dStar_lt_dEll])).2
  · have hx₀_sp : x₀ ∈ spatialDomain S := by
      rw [mem_spatialDomain_iff]; simp only [x₀, dCoord_stateVec, vCoord_stateVec]
      exact ⟨⟨(S.dStar_lt_dEll.trans_le hdB_ge_dEll).le, hd_bar⟩, hv⟩
    obtain ⟨a₀, ex₀, hadm₀⟩ :=
      (admissiblePhaseYR_crossing_of_le_dBeta ht hx₀_sp (by simp [x₀])).1
    rw [phaseYRValue_def]
    refine le_csInf ⟨_, a₀, ex₀, hadm₀, rfl⟩ ?_
    rintro _ ⟨a, exitT, hadm, rfl⟩
    obtain ⟨htR_lt_ex, hd_R_ge⟩ := exitT_gt_tR_and_dCoord_ge ht hx₀_sp hadm
      (by simp [x₀, S.dStar_lt_dEll])
    rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, _, hle2, hexit, hpre, hsp, hbranch⟩
    have hnot_wt : ¬ IsWaitingPhaseYR S tY t x₀ a exitT := by
      rw [isWaitingPhaseYR_iff]; intro hwt
      have hphi_R := (dAlpha_le_dCoord_iff_dEll_le_phiAlpha S _).mp
        (hwt (tR S tY) ⟨max_le ht.2.le le_rfl, htR_lt_ex⟩)
      have hphi_le := phiAlpha_odeTraj_le ht.2.le ha_m ha_c
        fun s hs ↦ (mem_spatialDomain_iff.mp (hsp s ⟨hs.1, hs.2.trans htR_lt_ex.le⟩)).2.1
      have hphi_lt := (dCoord_lt_dAlpha_iff_phiAlpha_lt_dEll S x₀).mp
        (by simpa [x₀] using hd_lt_alpha)
      linarith
    have hcr := isCrossingPhaseYR_iff.mp (hbranch.resolve_right hnot_wt)
    obtain ⟨hv_dom, _⟩ := hdom_aY a ha_m ha_c
      fun r hr ↦ (mem_spatialDomain_iff.mp (hsp r ⟨hr.1, hr.2.trans htR_lt_ex.le⟩)).2.2
    have hd_R_le : dCoord (odeTraj t x₀ a (tR S tY)) ≤ S.dEll := by
      rcases hcr with ⟨_, hmin | ⟨_, hd_eq, _⟩⟩ | ⟨hgt, _⟩
      · rw [min_eq_right htR_lt_ex.le] at hmin; exact hmin.le
      · exact hd_eq.le
      · linarith [ht.2]
    have hd_R_eq : dCoord (odeTraj t x₀ a (tR S tY)) = S.dEll :=
      le_antisymm hd_R_le (by simpa [x₀] using hd_R_ge)
    have hvc_a := continuous_odeVel_of_bounded ha_m (control_norm_bound ha_c) (t := t) (v₀ := v)
    have hvc_aY := continuous_odeVel_of_bounded haY_m (control_norm_bound haY_c) (t := t) (v₀ := v)
    have hv_diff_zero : ∀ r ∈ Set.Icc t (tR S tY), odeVel t v aY r - odeVel t v a r = 0 := by
      refine eq_zero_of_continuousOn_nonneg_integral_zero ht.2 (hvc_aY.sub hvc_a).continuousOn
        (fun s hs ↦ sub_nonneg.mpr (by simpa [x₀] using hv_dom s hs)) ?_
      rw [intervalIntegral.integral_sub (hvc_aY.intervalIntegrable t (tR S tY))
        (hvc_a.intervalIntegrable t (tR S tY))]
      have hp1 : dCoord x₀ - ∫ s in t..(tR S tY), odeVel t v a s = S.dEll := by
        simpa [x₀, dCoord_odeTraj, odePos_def] using hd_R_eq
      have hp2 : dCoord x₀ - ∫ s in t..(tR S tY), odeVel t v aY s = S.dEll := by
        simpa [xR, x₀, dCoord_odeTraj, odePos_def] using congrArg dCoord hxR_eq
      linarith
    have hy_R_eq : odeTraj t x₀ a (tR S tY) = xR := by
      rw [← stateVec_eta (odeTraj t x₀ a (tR S tY)), hd_R_eq, hxR_eq]; congr 1
      have h0 := hv_diff_zero (tR S tY) ⟨ht.2.le, le_rfl⟩
      have hv_Y_R : odeVel t v aY (tR S tY) = vR := by
        simpa [xR, x₀, vCoord_odeTraj] using congrArg vCoord hxR_eq
      simp only [x₀, vCoord_odeTraj, vCoord_stateVec]; linarith
    have hcat : ∀ r, odeTraj (tR S tY) xR a r = odeTraj t x₀ a r := fun r ↦ by
      rw [← hy_R_eq]; exact odeTraj_concat ha_m ha_c
    have htail_adm : IsAdmissiblePhaseYR S tY (tR S tY) xR a exitT :=
      isAdmissiblePhaseYR_mk ha_m ha_c htR_lt_ex.le hle2 (hexit.imp id fun hd ↦ hcat exitT ▸ hd)
        (fun r hr ↦ hcat r ▸ hpre r ⟨ht.2.le.trans hr.1, hr.2⟩)
        (fun r hr ↦ hcat r ▸ hsp r ⟨ht.2.le.trans hr.1, hr.2⟩)
        (Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨le_rfl, Or.inr ⟨htR_lt_ex.le,
          by rw [odeTraj_self, hxR_eq, dCoord_stateVec],
          by rw [odeTraj_self, hxR_eq, vCoord_stateVec]; exact hvR_Ioc.1⟩⟩)))
    have htail_ge : phaseYRValue S tY xR (tR S tY) ≤
        (∫ r in (tR S tY)..exitT, runningCost S (odeTraj t x₀ a r) (a r)) +
          phaseGValue S (odeTraj t x₀ a exitT) := by
      have h1 := phaseYRValue_le_of_admissible htail_adm
      rw [phaseYRCost_apply, hcat exitT,
        intervalIntegral.integral_congr fun s _ ↦ by rw [hcat s]] at h1
      exact h1
    have hint_a_sw : ∫ s in t..tSw, a s = S.beta * sHatBeta S tY v t := by
      have h0 := hv_diff_zero tSw ⟨ht_sw, hsw_tR⟩
      have hc : ∫ s in t..tSw, aY s = ∫ _s in t..tSw, S.beta := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tSw)] with s hsSw hs
        rw [Set.uIoc_of_le ht_sw] at hs
        rw [show aY s = yellowAccelControl S tY t v s from rfl, yellowAccelControl_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.lt_of_ne hsSw) h
      rw [odeVel_def, odeVel_def, hc, intervalIntegral.integral_const, smul_eq_mul] at h0
      dsimp [tSw] at h0; linarith
    have hI1_ge : (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) * sHatBeta S tY v t ≤
        ∫ s in t..tSw, runningCost S (odeTraj t x₀ a s) (a s) := by
      have haff := ((intervalIntegrable_of_mem_controlSet ha_m ha_c t tSw).const_mul
        (S.c1 + 2 * S.c2 * S.beta)).add (intervalIntegrable_const (c := -S.c2 * S.beta ^ 2 + S.c3))
      have hm := intervalIntegral.integral_mono_on ht_sw haff
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c t tSw) fun s _ ↦ by
          rw [runningCost_apply]
          linarith [mul_le_mul_of_nonneg_left (le_max_left (a s) 0) S.c1_nonneg,
            mul_nonneg S.c2_nonneg (sq_nonneg (S.beta - a s))]
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_of_mem_controlSet ha_m ha_c t tSw).const_mul _)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hint_a_sw, intervalIntegral.integral_const,
        smul_eq_mul] at hm
      dsimp [tSw] at hm; linarith
    have hI2_ge : S.c3 * (tR S tY - tSw) ≤
        ∫ s in tSw..(tR S tY), runningCost S (odeTraj t x₀ a s) (a s) := by
      have hm := intervalIntegral.integral_mono_on hsw_tR intervalIntegrable_const
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c tSw (tR S tY))
        fun s _ ↦ c3_le_runningCost S _ (a s)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
    rw [phaseYRCost_apply, cBeta_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c t (tR S tY))
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c (tR S tY) exitT),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c t tSw)
        (intervalIntegrable_runningCost (t := t) (x := x₀) ha_m ha_c tSw (tR S tY))]
    have hsum_eq :
        (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) * sHatBeta S tY v t + S.c3 * (tR S tY - tSw) =
          (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t + S.c3 * sR S tY t := by
      dsimp [tSw]; rw [sR_apply]; ring
    dsimp only [xR, x₀, aY] at htail_ge; linarith


end Papers.arxiv_2201_04521
