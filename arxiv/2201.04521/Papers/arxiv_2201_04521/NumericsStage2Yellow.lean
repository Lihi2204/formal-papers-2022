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

public import Papers.arxiv_2201_04521.NumericsStage2

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Stage 2 Yellow Pass-2 & Two-Pass Sweeps

Formalizes the Stage-2 Pass-2 yellow-phase (`[T_Y, T_R)`) cut-cell time-slice solver and full
two-pass backward temporal sweep from Section 4.2 (`numerics.tex:104–116`, `eqn:sl_tHJB`) of
Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"*
(`arXiv:2201.04521`, CC BY 4.0):

* Explicit Lipschitz-in-$v$ (`dBeta_sub_abs_le`) and temporal Lipschitz-in-$t$
  (`dBeta_time_sub_mem`) estimates for the crossing boundary $d_\beta(v, t)$, plus the adaptive
  cut-cell step `adaptiveYellowStep` keeping $\tilde{d}^a \le d_\beta(\tilde{v}^a, t + s)$.
* Contraction-mapping slice fixed-point operator `stage2YellowSliceOp` on `SliceGrid G` combining
  `spaceTimeCutCellEval`, `gridYellowCutInterp`, and `yellowBoundaryFormula`.
* Unique fixed-point slice solver `stage2YellowSliceSolve` with sharp $\ell^\infty$-nonexpansiveness
  (constant $1$), monotonicity, nonnegativity, uncut-cell reduction, Pass-2 backward sweep
  `stage2YellowPass2Sweep`, and full two-pass yellow sweep `stage2YellowTwoPassSweep` via
  `yellowTwoPassSL`.

## Main declarations

* `Papers.arxiv_2201_04521.dBeta_sub_abs_le`, `dBeta_time_sub_mem`, `adaptiveYellowStep`,
  `adaptiveYellowStep_feasible`, `adaptiveYellowStep_eq_dtSlice_of_far`.
* `Papers.arxiv_2201_04521.stage2YellowSliceOp`, `contractingWith_stage2YellowSliceOp`,
  `stage2YellowSliceSolve`, `abs_stage2YellowSliceSolve_sub_le`,
  `stage2YellowSliceSolve_eq_slNodeUpdate_of_uncut`, `stage2YellowPass2Sweep`,
  `stage2YellowTwoPassSweep`.

## Source correspondence

* `numerics.tex` lines 104–116 (`eqn:sl_tHJB`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology
open scoped NNReal

/-! ### Yellow Boundary Regularity & Adaptive Cut-Cell Timestep -/

section AdaptiveYellowStep

private lemma dBeta_sub_le_of_le {S : TrafficSignal} {tY t a b : ℝ} (ht : t ≤ tR S tY)
    (hab : a ≤ b) (_hb : b ≤ S.vBar) :
    dBeta S tY b t - dBeta S tY a t ≤ sR S tY t * (b - a) := by
  have hs : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  rcases le_or_gt b (vCrit S tY t) with hbc | hcb
  · rw [dBeta_of_le_vCrit (hab.trans hbc), dBeta_of_le_vCrit hbc]
    linarith [show S.dEll + b * sR S tY t + S.beta / 2 * (sR S tY t) ^ 2 -
      (S.dEll + a * sR S tY t + S.beta / 2 * (sR S tY t) ^ 2) = sR S tY t * (b - a) by ring]
  · rcases le_or_gt (vCrit S tY t) a with hca | hac
    · have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hsa : S.vBar - a ≤ S.beta * sR S tY t := by rw [vCrit_apply] at hca; linarith
      have hsb : S.vBar - b ≤ S.beta * sR S tY t := by linarith
      have hdiff : dBeta S tY b t - dBeta S tY a t =
          (b - a) * ((S.vBar - a) + (S.vBar - b)) / (2 * S.beta) := by
        rw [dBeta_eq_sub_sq_of_vCrit_le hca, dBeta_eq_sub_sq_of_vCrit_le (hca.trans hab)]
        field_simp [S.beta_pos.ne']; ring
      have hnum : (b - a) * ((S.vBar - a) + (S.vBar - b)) ≤ (b - a) * (2 * S.beta * sR S tY t) :=
        mul_le_mul_of_nonneg_left (by linarith) hba
      have hle := div_le_div_of_nonneg_right hnum (by linarith [S.beta_pos] : 0 ≤ 2 * S.beta)
      have hr : (b - a) * (2 * S.beta * sR S tY t) / (2 * S.beta) = sR S tY t * (b - a) := by
        field_simp [S.beta_pos.ne']
      calc dBeta S tY b t - dBeta S tY a t
          = (b - a) * ((S.vBar - a) + (S.vBar - b)) / (2 * S.beta) := hdiff
        _ ≤ (b - a) * (2 * S.beta * sR S tY t) / (2 * S.beta) := hle
        _ = sR S tY t * (b - a) := hr
    · have h1 : dBeta S tY (vCrit S tY t) t - dBeta S tY a t ≤
          sR S tY t * (vCrit S tY t - a) := by
        rw [dBeta_of_le_vCrit hac.le, dBeta_of_le_vCrit le_rfl]
        linarith
      have h2 : dBeta S tY b t - dBeta S tY (vCrit S tY t) t ≤
          sR S tY t * (b - vCrit S tY t) := by
        have hba : 0 ≤ b - vCrit S tY t := sub_nonneg.mpr hcb.le
        have hsa : S.vBar - vCrit S tY t ≤ S.beta * sR S tY t := by rw [vCrit_apply]; linarith
        have hsb : S.vBar - b ≤ S.beta * sR S tY t := by linarith
        have hnum : (b - vCrit S tY t) * ((S.vBar - vCrit S tY t) + (S.vBar - b)) ≤
            (b - vCrit S tY t) * (2 * S.beta * sR S tY t) :=
          mul_le_mul_of_nonneg_left (by linarith) hba
        have h1' : dBeta S tY b t - dBeta S tY (vCrit S tY t) t =
            (b - vCrit S tY t) * ((S.vBar - vCrit S tY t) + (S.vBar - b)) / (2 * S.beta) := by
          rw [dBeta_eq_sub_sq_of_vCrit_le le_rfl, dBeta_eq_sub_sq_of_vCrit_le hcb.le]
          field_simp [S.beta_pos.ne']; ring
        have hle := div_le_div_of_nonneg_right hnum (by linarith [S.beta_pos] : 0 ≤ 2 * S.beta)
        have hr : (b - vCrit S tY t) * (2 * S.beta * sR S tY t) / (2 * S.beta) =
            sR S tY t * (b - vCrit S tY t) := by field_simp [S.beta_pos.ne']
        calc dBeta S tY b t - dBeta S tY (vCrit S tY t) t
            = (b - vCrit S tY t) * ((S.vBar - vCrit S tY t) + (S.vBar - b)) / (2 * S.beta) := h1'
          _ ≤ (b - vCrit S tY t) * (2 * S.beta * sR S tY t) / (2 * S.beta) := hle
          _ = sR S tY t * (b - vCrit S tY t) := hr
      linarith

/-- Spatial Lipschitz bound $|d_\beta(v_1, t) - d_\beta(v_2, t)| \le s_R(t) |v_1 - v_2|$ for
$t \le T_R$ and $v_1, v_2 \le \bar{v}$. -/
theorem dBeta_sub_abs_le {S : TrafficSignal} {tY t v₁ v₂ : ℝ} (ht : t ≤ tR S tY)
    (hv₁ : v₁ ≤ S.vBar) (hv₂ : v₂ ≤ S.vBar) :
    |dBeta S tY v₁ t - dBeta S tY v₂ t| ≤ sR S tY t * |v₁ - v₂| := by
  rcases le_total v₁ v₂ with h | h
  · have hmono := dBeta_monoOn_Iic ht hv₁ hv₂ h
    have hub := dBeta_sub_le_of_le ht h hv₂
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hub
  · have hmono := dBeta_monoOn_Iic ht hv₂ hv₁ h
    have hub := dBeta_sub_le_of_le ht h hv₁
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hub

/-- Temporal monotonicity and speed-limit Lipschitz bound for $d_\beta(v, t)$: for
$t \le t' \le T_R$ and $v \in [0, \bar{v}]$,
$0 \le d_\beta(v, t) - d_\beta(v, t') \le \bar{v}(t' - t)$. -/
theorem dBeta_time_sub_mem {S : TrafficSignal} {tY t t' v : ℝ} (htt' : t ≤ t')
    (ht' : t' ≤ tR S tY) (hv : v ∈ Set.Icc 0 S.vBar) :
    0 ≤ dBeta S tY v t - dBeta S tY v t' ∧
      dBeta S tY v t - dBeta S tY v t' ≤ S.vBar * (t' - t) := by
  have ht : t ≤ tR S tY := htt'.trans ht'
  have hsR_nn_t : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  have hsR_nn : 0 ≤ sR S tY t' := by rw [sR_apply]; linarith
  have hsR_diff : sR S tY t - sR S tY t' = t' - t := by rw [sR_apply, sR_apply]; ring
  have hdt_nn : 0 ≤ t' - t := sub_nonneg.mpr htt'
  have hvc_mono : vCrit S tY t ≤ vCrit S tY t' := by
    rw [vCrit_apply, vCrit_apply, sR_apply, sR_apply]
    linarith [mul_le_mul_of_nonneg_left htt' S.beta_pos.le]
  rcases le_or_gt v (vCrit S tY t) with h1 | h1
  · rw [dBeta_of_le_vCrit h1, dBeta_of_le_vCrit (h1.trans hvc_mono)]
    have hid : (S.dEll + v * sR S tY t + S.beta / 2 * (sR S tY t) ^ 2) -
        (S.dEll + v * sR S tY t' + S.beta / 2 * (sR S tY t') ^ 2) =
        (t' - t) * (v + S.beta / 2 * (sR S tY t + sR S tY t')) := by
      rw [← hsR_diff]; ring
    have hv_le : v ≤ S.vBar - S.beta * sR S tY t := by rwa [vCrit_apply] at h1
    have hfac_nn : 0 ≤ v + S.beta / 2 * (sR S tY t + sR S tY t') :=
      add_nonneg hv.1 (mul_nonneg (half_pos S.beta_pos).le (add_nonneg hsR_nn_t hsR_nn))
    have hfac_le : v + S.beta / 2 * (sR S tY t + sR S tY t') ≤ S.vBar := by
      nlinarith [S.beta_pos]
    rw [hid]
    exact ⟨mul_nonneg hdt_nn hfac_nn, by nlinarith⟩
  · rcases le_or_gt (vCrit S tY t') v with h2 | h2
    · rw [dBeta_eq_sub_sq_of_vCrit_le (hvc_mono.trans h2), dBeta_eq_sub_sq_of_vCrit_le h2]
      have hid : (S.dEll + S.vBar * sR S tY t - (S.vBar - v) ^ 2 / (2 * S.beta)) -
          (S.dEll + S.vBar * sR S tY t' - (S.vBar - v) ^ 2 / (2 * S.beta)) = S.vBar * (t' - t) := by
        rw [← hsR_diff]; ring
      rw [hid]
      exact ⟨mul_nonneg S.vBar_pos.le hdt_nn, le_rfl⟩
    · rw [dBeta_eq_sub_sq_of_vCrit_le h1.le, dBeta_of_le_vCrit h2.le]
      have hub_eq : S.vBar * (t' - t) -
          ((S.dEll + S.vBar * sR S tY t - (S.vBar - v) ^ 2 / (2 * S.beta)) -
            (S.dEll + v * sR S tY t' + S.beta / 2 * (sR S tY t') ^ 2)) =
          ((S.vBar - v) - S.beta * sR S tY t') ^ 2 / (2 * S.beta) := by
        rw [← hsR_diff]; field_simp [S.beta_pos.ne']; ring
      have hup_nn : 0 ≤ ((S.vBar - v) - S.beta * sR S tY t') ^ 2 / (2 * S.beta) := by
        have := S.beta_pos; positivity
      have hlo_eq : (S.dEll + S.vBar * sR S tY t - (S.vBar - v) ^ 2 / (2 * S.beta)) -
          (S.dEll + v * sR S tY t' + S.beta / 2 * (sR S tY t') ^ 2) =
          v * (t' - t) +
            ((S.vBar - v) * (2 * S.beta * sR S tY t - (S.vBar - v)) - (S.beta * sR S tY t') ^ 2) /
              (2 * S.beta) := by
        rw [← hsR_diff]; field_simp [S.beta_pos.ne']; ring
      have hu_ge : S.beta * sR S tY t' ≤ S.vBar - v := by rw [vCrit_apply] at h2; linarith
      have hu_le : S.vBar - v ≤ S.beta * sR S tY t := by rw [vCrit_apply] at h1; linarith
      have hrem_nn : S.beta * sR S tY t' ≤ 2 * S.beta * sR S tY t - (S.vBar - v) := by linarith
      have hprod_nn : 0 ≤ (S.vBar - v) * (2 * S.beta * sR S tY t - (S.vBar - v)) -
          (S.beta * sR S tY t') ^ 2 := by
        have h1_nn : 0 ≤ S.beta * sR S tY t' := mul_nonneg S.beta_pos.le hsR_nn
        have : (S.beta * sR S tY t') ^ 2 ≤
            (S.vBar - v) * (2 * S.beta * sR S tY t - (S.vBar - v)) := by nlinarith
        linarith
      have hlo_nn : 0 ≤ v * (t' - t) +
          ((S.vBar - v) * (2 * S.beta * sR S tY t - (S.vBar - v)) - (S.beta * sR S tY t') ^ 2) /
            (2 * S.beta) :=
        add_nonneg (mul_nonneg hv.1 hdt_nn)
          (div_nonneg hprod_nn (by linarith [S.beta_pos] : 0 ≤ 2 * S.beta))
      exact ⟨by linarith, by linarith⟩

/-- Adaptive yellow-phase Pass-2 cut-cell step size $\tau \in (0, \min(\Delta t_{\mathrm{slice}},
T_R - t)]$ keeping $\tilde{d}^a \le d_\beta(\tilde{v}^a, t + s)$ across all $a \in [-\alpha, \beta]$
and $s \in [0, \tau]$ whenever $d < d_\beta(v, t)$ and $v \in [0, \bar{v}]$. -/
def adaptiveYellowStep (S : TrafficSignal) (tY dtSlice t : ℝ) (x : StateVec) : ℝ :=
  min (min dtSlice (tR S tY - t))
    ((dBeta S tY (vCoord x) t - dCoord x) /
      (S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta))

lemma adaptiveYellowStep_def (S : TrafficSignal) (tY dtSlice t : ℝ) (x : StateVec) :
    adaptiveYellowStep S tY dtSlice t x = min (min dtSlice (tR S tY - t))
      ((dBeta S tY (vCoord x) t - dCoord x) /
        (S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta)) := by
  have _ := S; rw [adaptiveYellowStep]

@[simp, grind =] lemma adaptiveYellowStep_apply (S : TrafficSignal) (tY dtSlice t : ℝ)
    (x : StateVec) :
    adaptiveYellowStep S tY dtSlice t x = min (min dtSlice (tR S tY - t))
      ((dBeta S tY (vCoord x) t - dCoord x) /
        (S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta)) := by
  rw [adaptiveYellowStep]

theorem adaptiveYellowStep_mem_Ioc {S : TrafficSignal} {tY dtSlice t : ℝ} (hdt : 0 < dtSlice)
    (ht : t < tR S tY) {x : StateVec} (hd : dCoord x < dBeta S tY (vCoord x) t) :
    adaptiveYellowStep S tY dtSlice t x ∈ Set.Ioc 0 (min dtSlice (tR S tY - t)) := by
  have hsR : 0 < sR S tY t := by rw [sR_apply]; linarith
  have hmax : 0 < max S.alpha S.beta := lt_max_of_lt_left S.alpha_pos
  have hM : 0 < S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta := by
    have := S.vBar_pos; positivity
  rw [adaptiveYellowStep_def]
  exact ⟨lt_min (lt_min hdt (sub_pos.mpr ht)) (div_pos (sub_pos.mpr hd) hM), min_le_left _ _⟩

theorem adaptiveYellowStep_feasible {S : TrafficSignal} {tY dtSlice t : ℝ} (hdt : 0 < dtSlice)
    (ht : t < tR S tY) {x : StateVec} (hd : dCoord x < dBeta S tY (vCoord x) t)
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) {a : ℝ} (ha : a ∈ controlSet S) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (adaptiveYellowStep S tY dtSlice t x))
    (hvs : vCoord (slFoot x a s) ≤ S.vBar) :
    dCoord (slFoot x a s) ≤ dBeta S tY (vCoord (slFoot x a s)) (t + s) := by
  let M : ℝ := S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta
  have hsR_pos : 0 < sR S tY t := by rw [sR_apply]; linarith
  have hmax_pos : 0 < max S.alpha S.beta := lt_max_of_lt_left S.alpha_pos
  have hM_pos : 0 < M := by dsimp [M]; have := S.vBar_pos; positivity
  have hs_le_min : s ≤ min dtSlice (tR S tY - t) :=
    hs.2.trans (adaptiveYellowStep_mem_Ioc hdt ht hd).2
  have hs_dt : s ≤ dtSlice := hs_le_min.trans (min_le_left _ _)
  have hts_le : t + s ≤ tR S tY := by linarith [hs_le_min.trans (min_le_right _ _)]
  have hs_M : s * M ≤ dBeta S tY (vCoord x) t - dCoord x := by
    rw [adaptiveYellowStep_def] at hs
    exact (le_div_iff₀ hM_pos).mp (hs.2.trans (min_le_right _ _))
  have ha_abs : |a| ≤ max S.alpha S.beta := by
    simpa [Real.norm_eq_abs] using control_norm_bound (fun _ : ℝ ↦ ha) 0
  have hd_foot : dCoord (slFoot x a s) ≤ dCoord x + ((max S.alpha S.beta) / 2 * dtSlice) * s := by
    rw [dCoord_slFoot]
    have hv_nn : 0 ≤ vCoord x * s := mul_nonneg hv.1 hs.1
    have ha_neg : -a ≤ max S.alpha S.beta := (abs_le.mp ha_abs).1 |> fun h ↦ by linarith
    have hsq : -(a / 2) * s ^ 2 ≤ ((max S.alpha S.beta) / 2 * dtSlice) * s := by
      calc -(a / 2) * s ^ 2 = (-a / 2 * s) * s := by ring
        _ ≤ (max S.alpha S.beta / 2 * dtSlice) * s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) hs_dt hs.1 (by positivity)) hs.1
    linarith
  have htime := (dBeta_time_sub_mem (t := t) (t' := t + s) (by linarith [hs.1]) hts_le hv).2
  have hspace := dBeta_sub_abs_le hts_le hv.2 hvs
  have hv_diff : |vCoord x - vCoord (slFoot x a s)| ≤ max S.alpha S.beta * s := by
    rw [vCoord_slFoot, show vCoord x - (vCoord x + a * s) = -(a * s) by ring, abs_neg, abs_mul,
      abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right ha_abs hs.1
  have hsR_ts : sR S tY (t + s) ≤ sR S tY t := by rw [sR_apply, sR_apply]; linarith [hs.1]
  have hsR_ts_nn : 0 ≤ sR S tY (t + s) := by rw [sR_apply]; linarith
  have hdb_space : dBeta S tY (vCoord x) (t + s) - dBeta S tY (vCoord (slFoot x a s)) (t + s) ≤
      (sR S tY t * max S.alpha S.beta) * s := by
    calc dBeta S tY (vCoord x) (t + s) - dBeta S tY (vCoord (slFoot x a s)) (t + s)
        ≤ |dBeta S tY (vCoord x) (t + s) - dBeta S tY (vCoord (slFoot x a s)) (t + s)| :=
            le_abs_self _
      _ ≤ sR S tY (t + s) * |vCoord x - vCoord (slFoot x a s)| := hspace
      _ ≤ sR S tY (t + s) * (max S.alpha S.beta * s) :=
            mul_le_mul_of_nonneg_left hv_diff hsR_ts_nn
      _ ≤ sR S tY t * (max S.alpha S.beta * s) :=
            mul_le_mul_of_nonneg_right hsR_ts (mul_nonneg hmax_pos.le hs.1)
      _ = (sR S tY t * max S.alpha S.beta) * s := by ring
  have hsum : S.vBar * (t + s - t) + (sR S tY t * max S.alpha S.beta) * s +
      ((max S.alpha S.beta) / 2 * dtSlice) * s = s * M := by dsimp [M]; ring
  linarith

theorem adaptiveYellowStep_eq_dtSlice_of_far {S : TrafficSignal} {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (ht_dt : t + dtSlice ≤ tR S tY) {x : StateVec}
    (hfar : (S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta) * dtSlice ≤
      dBeta S tY (vCoord x) t - dCoord x) :
    adaptiveYellowStep S tY dtSlice t x = dtSlice := by
  have hsR_nn : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  have hmax : 0 < max S.alpha S.beta := lt_max_of_lt_left S.alpha_pos
  have hM : 0 < S.vBar + (sR S tY t + dtSlice / 2) * max S.alpha S.beta := by
    have := S.vBar_pos; positivity
  have hmin1 : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
  rw [adaptiveYellowStep_def, hmin1]
  exact min_eq_left ((le_div_iff₀ hM).mpr (by linarith))

end AdaptiveYellowStep

/-! ### Stage 2 Yellow Pass-2 Cut-Cell Fixed-Point Solver & Two-Pass Backward Sweep -/

section Stage2YellowSolver

private lemma yellowBoundaryFormula_bddBelow {S : TrafficSignal} (tY t dtSlice : ℝ)
    (ht : t + dtSlice ≤ tR S tY) (_hdt : 0 ≤ dtSlice) {UR_int : StateVec → ℝ}
    {m : ℝ} (hm : ∀ x, m ≤ UR_int x) :
    (∀ v ∈ Set.Icc 0 S.vBar, m ≤ yellowBoundaryFormula S tY UR_int v t) ∧
      (∀ v ∈ Set.Icc 0 S.vBar, m ≤ yellowBoundaryFormula S tY UR_int v (t + dtSlice)) := by
  have h1 : t ≤ tR S tY := by linarith
  have hge : ∀ s ≤ tR S tY, ∀ v ∈ Set.Icc 0 S.vBar,
      m ≤ yellowBoundaryFormula S tY UR_int v s := by
    intro s hs v hv
    rw [yellowBoundaryFormula_def]
    have hsR : 0 ≤ sR S tY s := by rw [sR_apply]; linarith
    have hsB : 0 ≤ sBeta S v := by
      rw [sBeta_apply]; exact div_nonneg (sub_nonneg.mpr hv.2) S.beta_pos.le
    have hsHat : 0 ≤ sHatBeta S tY v s := by rw [sHatBeta_apply]; exact le_min hsB hsR
    have h1' : 0 ≤ (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v s := by
      have := S.c1_nonneg; have := S.c2_nonneg; have := S.beta_pos; positivity
    have h2' : 0 ≤ S.c3 * sR S tY s := mul_nonneg S.c3_nonneg hsR
    linarith [hm (odeTraj s (stateVec (dBeta S tY v s) v) (yellowAccelControl S tY s v) (tR S tY))]
  exact ⟨hge t h1, hge (t + dtSlice) ht⟩

private lemma foot_mem_yellow {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)} (hi : i.val ≠ 0)
    (hd : G.gridPos i.val < dBeta S tY (G.gridVel j.val) t)
    {a : ℝ} (ha : a ∈ G.gridControlSet j.val) :
    let τ := adaptiveYellowStep S tY dtSlice t (G.gridState i.val j.val)
    let foot := slFoot (G.gridState i.val j.val) a τ
    let nextFoot :=
      stateVec (min (dCoord foot) (dBeta S tY (vCoord foot) (t + dtSlice))) (vCoord foot)
    τ ∈ Set.Ioc 0 dtSlice ∧ t + τ ≤ tR S tY ∧
      dCoord foot ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd) ∧
      vCoord foot ∈ Set.Icc 0 S.vBar ∧ dCoord foot ≤ dBeta S tY (vCoord foot) t ∧
      dCoord nextFoot ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd) ∧
      vCoord nextFoot ∈ Set.Icc 0 S.vBar ∧
      dCoord nextFoot ≤ dBeta S tY (vCoord nextFoot) (t + dtSlice) := by
  intro τ foot nextFoot
  have ht_lt : t < tR S tY := by linarith
  have hd_state : dCoord (G.gridState i.val j.val) <
      dBeta S tY (vCoord (G.gridState i.val j.val)) t := by
    rwa [dCoord_gridState, vCoord_gridState]
  have hτ_mem := adaptiveYellowStep_mem_Ioc hdt ht_lt hd_state
  have hmin_eq : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
  have hτ_Ioc : τ ∈ Set.Ioc 0 dtSlice := hmin_eq ▸ hτ_mem
  have hts_le : t + τ ≤ tR S tY := by linarith [hτ_Ioc.2]
  have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero hi
  have hi_le : i.val ≤ G.Nd := Nat.le_of_lt_succ i.isLt
  have hj_le : j.val ≤ G.Nv := Nat.le_of_lt_succ j.isLt
  obtain ⟨hv_foot, _, hd_foot⟩ :=
    slFoot_cfl_bounds G i.val hj_le ha ⟨hτ_Ioc.1.le, hτ_Ioc.2.trans hdt_le⟩
  have hd0 : G.gridPos 0 ≤ G.gridPos i.val - G.dd := by
    rw [G.gridPos_zero, G.gridPos_def]
    have hi_r : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi_pos
    nlinarith [G.dd_pos]
  have hdi : G.gridPos i.val ≤ G.gridPos G.Nd := by
    rw [G.gridPos_def, G.gridPos_def]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_le) G.dd_pos.le]
  have hfd : dCoord foot ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd) :=
    ⟨hd0.trans hd_foot.1, hd_foot.2.trans hdi⟩
  have hv_st : vCoord (G.gridState i.val j.val) ∈ Set.Icc 0 S.vBar := by
    rw [vCoord_gridState]; exact G.gridVel_mem_Icc hj_le
  have hfeas_ts : dCoord foot ≤ dBeta S tY (vCoord foot) (t + τ) :=
    adaptiveYellowStep_feasible hdt ht_lt hd_state hv_st
      (G.gridControlSet_subset_controlSet j.val ha) ⟨hτ_Ioc.1.le, le_rfl⟩ hv_foot.2
  have hfeas_t : dCoord foot ≤ dBeta S tY (vCoord foot) t :=
    hfeas_ts.trans (by
      linarith [(dBeta_time_sub_mem (t := t) (t' := t + τ)
        (by linarith [hτ_Ioc.1]) hts_le hv_foot).1])
  have hdb_ge : G.gridPos 0 ≤ dBeta S tY (vCoord foot) (t + dtSlice) := by
    rw [G.gridPos_zero]
    exact S.dStar_lt_dEll.le.trans (dEll_le_dBeta ht hv_foot)
  refine ⟨hτ_Ioc, hts_le, hfd, hv_foot, hfeas_t, ?_, ?_, ?_⟩
  · simp only [nextFoot, dCoord_stateVec, Set.mem_Icc]
    exact ⟨le_min hfd.1 hdb_ge, (min_le_left _ _).trans hfd.2⟩
  · dsimp only [nextFoot]; rw [vCoord_stateVec]; exact hv_foot
  · simp only [nextFoot, dCoord_stateVec, vCoord_stateVec]; exact min_le_right _ _

/-- Stage-2 Yellow Pass-2 time-slice Bellman operator `U_curr ↦ stage2YellowSliceOp ... U_curr`:
assigns `0` at target `i = 0`, `yellowBoundaryFormula` on $d \ge d_\beta(v, t)$, and solves
`eqn:sl_tHJB` on $d < d_\beta(v, t)$ ($i > 0$) using `adaptiveYellowStep`,
`spaceTimeCutCellEval`, and `gridYellowCutInterp` without crossing $d = d_\beta(v, t)$. -/
def stage2YellowSliceOp {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (UR_int : StateVec → ℝ) (U_next U_curr : SliceGrid G) : SliceGrid G :=
  fun p ↦
    let i := p.1.val
    let j := p.2.val
    if i = 0 then 0
    else if dBeta S tY (G.gridVel j) t ≤ G.gridPos i then
      yellowBoundaryFormula S tY UR_int (G.gridVel j) t
    else
      let τ := adaptiveYellowStep S tY dtSlice t (G.gridState i j)
      let bCurr := fun v ↦ yellowBoundaryFormula S tY UR_int v t
      let bNext := fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice)
      slNodeUpdate G τ
        (spaceTimeCutCellEval dtSlice τ
          (gridYellowCutInterp G tY t (toGridFun G U_curr) bCurr)
          (fun z ↦ gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next) bNext
            (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z))))
        i j

lemma stage2YellowSliceOp_def {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (UR_int : StateVec → ℝ) (U_next U_curr : SliceGrid G)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2YellowSliceOp G tY dtSlice t UR_int U_next U_curr p =
      if p.1.val = 0 then 0
      else if dBeta S tY (G.gridVel p.2.val) t ≤ G.gridPos p.1.val then
        yellowBoundaryFormula S tY UR_int (G.gridVel p.2.val) t
      else
        let τ := adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val)
        let bCurr := fun v ↦ yellowBoundaryFormula S tY UR_int v t
        let bNext := fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice)
        slNodeUpdate G τ
          (spaceTimeCutCellEval dtSlice τ
            (gridYellowCutInterp G tY t (toGridFun G U_curr) bCurr)
            (fun z ↦ gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next) bNext
              (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z))))
          p.1.val p.2.val := by
  rw [stage2YellowSliceOp]

/-- Uniform contraction factor $K_{\mathrm{yellow}} < 1$ for `stage2YellowSliceOp`. -/
def yellowSliceContractConst {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ) : ℝ≥0 :=
  Finset.univ.sup fun p : Fin (G.Nd + 1) × Fin (G.Nv + 1) ↦
    Real.toNNReal
      (if p.1.val ≠ 0 ∧ G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t then
        1 - adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) / dtSlice
      else 0)

theorem yellowSliceContractConst_lt_one {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (ht : t < tR S tY) :
    yellowSliceContractConst G tY dtSlice t < 1 := by
  rw [yellowSliceContractConst, Finset.sup_lt_iff zero_lt_one]
  intro p _
  split_ifs with h
  · have hd_st : dCoord (G.gridState p.1.val p.2.val) <
        dBeta S tY (vCoord (G.gridState p.1.val p.2.val)) t := by
      rw [dCoord_gridState, vCoord_gridState]; exact h.2
    have hτ := adaptiveYellowStep_mem_Ioc hdt ht hd_st
    have hle_dt : adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) ≤ dtSlice :=
      hτ.2.trans (min_le_left _ _)
    have hnn : 0 ≤ 1 - adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) / dtSlice :=
      sub_nonneg.mpr ((div_le_one hdt).mpr hle_dt)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hnn, NNReal.coe_one]
    linarith [div_pos hτ.1 hdt]
  · simp

private lemma bddBelow_yellowSlice {S : TrafficSignal} (G : SLGrid S) (tY dtSlice t : ℝ)
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} {m : ℝ} (hm : ∀ x, m ≤ UR_int x)
    (U_next U_curr : SliceGrid G) {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)}
    (hi : i.val ≠ 0) (hd : G.gridPos i.val < dBeta S tY (G.gridVel j.val) t) :
    let τ := adaptiveYellowStep S tY dtSlice t (G.gridState i.val j.val)
    let bCurr := fun v ↦ yellowBoundaryFormula S tY UR_int v t
    let bNext := fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice)
    BddBelow ((slControlObj S (G.gridState i.val j.val) τ
      (spaceTimeCutCellEval dtSlice τ
        (gridYellowCutInterp G tY t (toGridFun G U_curr) bCurr)
        (fun z ↦ gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next) bNext
          (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z))))) ''
        G.gridControlSet j.val) := by
  intro τ bCurr bNext
  let mC := Finset.univ.inf' Finset.univ_nonempty U_curr
  let mN := Finset.univ.inf' Finset.univ_nonempty U_next
  let m₀ := min m (min mC mN)
  obtain ⟨hbC, hbN⟩ := yellowBoundaryFormula_bddBelow tY t dtSlice ht hdt.le hm
  have ht_lt : t < tR S tY := by linarith
  have ht_le : t ≤ tR S tY := ht_lt.le
  have hd_st : dCoord (G.gridState i.val j.val) <
      dBeta S tY (vCoord (G.gridState i.val j.val)) t := by
    rwa [dCoord_gridState, vCoord_gridState]
  have hτ_mem := adaptiveYellowStep_mem_Ioc hdt ht_lt hd_st
  have hmin_eq : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
  have hτ_Ioc : τ ∈ Set.Ioc 0 dtSlice := hmin_eq ▸ hτ_mem
  refine bddBelow_slControlObj_of_bddBelow G hτ_Ioc.1.le (m := m₀) fun a ha ↦ ?_
  obtain ⟨_, _, hfd, hfv, hft, hnfd, hnfv, hnft⟩ := foot_mem_yellow G hdt hdt_le ht hi hd ha
  have hev : spaceTimeCutCellEval dtSlice τ (fun _ ↦ m₀) (fun _ ↦ m₀)
      (slFoot (G.gridState i.val j.val) a τ) = m₀ := by
    rw [spaceTimeCutCellEval_apply]; ring
  rw [← hev]
  refine spaceTimeCutCellEval_mono hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩ _ ?_ ?_
  · exact le_gridYellowCutInterp G ht_le hfd hfv hft
      (fun i' hi' j' hj' _ ↦ by
        rw [toGridFun_apply G U_curr hi' hj']
        exact (min_le_right _ _).trans ((min_le_left _ _).trans
          (Finset.inf'_le U_curr (Finset.mem_univ _))))
      fun v hv ↦ (min_le_left _ _).trans (hbC v hv)
  · exact le_gridYellowCutInterp G ht hnfd hnfv hnft
      (fun i' hi' j' hj' _ ↦ by
        rw [toGridFun_apply G U_next hi' hj']
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          (Finset.inf'_le U_next (Finset.mem_univ _))))
      fun v hv ↦ (min_le_left _ _).trans (hbN v hv)

theorem contractingWith_stage2YellowSliceOp {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next : SliceGrid G) :
    ContractingWith (yellowSliceContractConst G tY dtSlice t)
      (stage2YellowSliceOp G tY dtSlice t UR_int U_next) := by
  obtain ⟨m, hm⟩ := hm
  have ht_lt : t < tR S tY := by linarith
  have ht_le : t ≤ tR S tY := ht_lt.le
  refine ⟨yellowSliceContractConst_lt_one G hdt ht_lt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro U V
  refine (dist_sliceGrid_le_iff G
    (mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg)).mpr fun ⟨i, j⟩ ↦ ?_
  rw [stage2YellowSliceOp_def, stage2YellowSliceOp_def]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg
  · by_cases hd : dBeta S tY (G.gridVel j.val) t ≤ G.gridPos i.val
    · simp only [hi0, ↓reduceIte, hd, sub_self, abs_zero]
      exact mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg
    · have hd_lt : G.gridPos i.val < dBeta S tY (G.gridVel j.val) t := not_le.mp hd
      simp only [hi0, ↓reduceIte, hd]
      let τ := adaptiveYellowStep S tY dtSlice t (G.gridState i.val j.val)
      have hd_st : dCoord (G.gridState i.val j.val) <
          dBeta S tY (vCoord (G.gridState i.val j.val)) t := by
        rwa [dCoord_gridState, vCoord_gridState]
      have hmin_eq : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
      have hτ_Ioc : τ ∈ Set.Ioc 0 dtSlice :=
        hmin_eq ▸ adaptiveYellowStep_mem_Ioc hdt ht_lt hd_st
      have hbddU := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm U_next U hi0 hd_lt
      have hbddV := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm U_next V hi0 hd_lt
      have hsub := abs_slNodeUpdate_sub_le_of_bddBelow G τ hbddU hbddV
        (C := (1 - τ / dtSlice) * dist U V) fun a ha ↦ ?_
      · have hκ_le : 1 - τ / dtSlice ≤ (yellowSliceContractConst G tY dtSlice t : ℝ) := by
          have hle : Real.toNNReal
              (if i.val ≠ 0 ∧ G.gridPos i.val < dBeta S tY (G.gridVel j.val) t then
                1 - τ / dtSlice else 0) ≤ yellowSliceContractConst G tY dtSlice t := by
            rw [yellowSliceContractConst]
            exact Finset.le_sup (f := fun p : Fin (G.Nd + 1) × Fin (G.Nv + 1) ↦
              Real.toNNReal
                (if p.1.val ≠ 0 ∧ G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t then
                  1 - adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) / dtSlice
                else 0))
              (Finset.mem_univ (i, j))
          have hle_r : ((Real.toNNReal
              (if i.val ≠ 0 ∧ G.gridPos i.val < dBeta S tY (G.gridVel j.val) t then
                1 - τ / dtSlice else 0) : ℝ≥0) : ℝ) ≤
              (yellowSliceContractConst G tY dtSlice t : ℝ) := by exact_mod_cast hle
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hd_lt⟩ h] at hle_r
          rwa [Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one hdt).mpr hτ_Ioc.2))] at hle_r
        exact hsub.trans (mul_le_mul_of_nonneg_right hκ_le dist_nonneg)
      · obtain ⟨_, _, hfd, hfv, hft, _, _, _⟩ := foot_mem_yellow G hdt hdt_le ht hi0 hd_lt ha
        let bCurr : ℝ → ℝ := fun v ↦ yellowBoundaryFormula S tY UR_int v t
        have hU := abs_gridYellowCutInterp_sub_le G (b₁ := bCurr) (b₂ := bCurr) (C := dist U V)
          ht_le hfd hfv hft
          (fun i' hi' j' hj' _ ↦
            (dist_sliceGrid_le_iff_toGridFun G (U := U) (V := V)
              dist_nonneg).mp le_rfl i' hi' j' hj')
          (fun v _ ↦ by rw [sub_self, abs_zero]; exact dist_nonneg)
        let nextEval : StateVec → ℝ := fun z ↦
          gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next)
            (fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice))
            (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z))
        have hN : |nextEval (slFoot (G.gridState i.val j.val) a τ) -
            nextEval (slFoot (G.gridState i.val j.val) a τ)| ≤ 0 := by
          rw [sub_self, abs_zero]
        have hEval := abs_spaceTimeCutCellEval_sub_le_weighted hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩
          (slFoot (G.gridState i.val j.val) a τ) hU hN
        rw [mul_zero, add_zero] at hEval
        exact hEval

/-- Unique fixed-point time-slice solution for Yellow Pass 2 via `ContractingWith.fixedPoint`. -/
def stage2YellowSliceSolve {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next : SliceGrid G) : SliceGrid G :=
  (contractingWith_stage2YellowSliceOp G hdt hdt_le ht hm U_next).fixedPoint
    (stage2YellowSliceOp G tY dtSlice t UR_int U_next)

theorem stage2YellowSliceSolve_fixed {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next : SliceGrid G) :
    stage2YellowSliceOp G tY dtSlice t UR_int U_next
        (stage2YellowSliceSolve G hdt hdt_le ht hm U_next) =
      stage2YellowSliceSolve G hdt hdt_le ht hm U_next :=
  (contractingWith_stage2YellowSliceOp G hdt hdt_le ht hm U_next).fixedPoint_isFixedPt

theorem stage2YellowSliceSolve_unique {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next U : SliceGrid G)
    (hU : stage2YellowSliceOp G tY dtSlice t UR_int U_next U = U) :
    U = stage2YellowSliceSolve G hdt hdt_le ht hm U_next :=
  (contractingWith_stage2YellowSliceOp G hdt hdt_le ht hm U_next).fixedPoint_unique hU

theorem stage2YellowSliceSolve_tendsto_iterate {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next U₀ : SliceGrid G) :
    Tendsto (fun m ↦ (stage2YellowSliceOp G tY dtSlice t UR_int U_next)^[m] U₀) atTop
      (𝓝 (stage2YellowSliceSolve G hdt hdt_le ht hm U_next)) :=
  (contractingWith_stage2YellowSliceOp G hdt hdt_le ht hm U_next).tendsto_iterate_fixedPoint U₀

private lemma adaptiveYellowStep_mem_Ioc_grid {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice t : ℝ} (hdt : 0 < dtSlice) (ht : t + dtSlice ≤ tR S tY)
    {p : Fin (G.Nd + 1) × Fin (G.Nv + 1)}
    (hd : G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t) :
    adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) ∈ Set.Ioc 0 dtSlice := by
  have hd_st : dCoord (G.gridState p.1.val p.2.val) <
      dBeta S tY (vCoord (G.gridState p.1.val p.2.val)) t := by
    rwa [dCoord_gridState, vCoord_gridState]
  have hmin_eq : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
  have hτ := adaptiveYellowStep_mem_Ioc hdt (by linarith : t < tR S tY) hd_st
  rwa [hmin_eq] at hτ

private lemma stage2YellowSliceOp_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hUR : ∀ x, 0 ≤ UR_int x) {U_next U_curr : SliceGrid G}
    (hN : ∀ p, 0 ≤ U_next p) (hC : ∀ p, 0 ≤ U_curr p) (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    0 ≤ stage2YellowSliceOp G tY dtSlice t UR_int U_next U_curr p := by
  have ht_le : t ≤ tR S tY := by linarith
  rw [stage2YellowSliceOp_def]
  obtain ⟨hbC, hbN⟩ := yellowBoundaryFormula_bddBelow tY t dtSlice ht hdt.le hUR
  by_cases hi0 : p.1.val = 0
  · simp only [hi0, ↓reduceIte]; exact le_rfl
  · by_cases hd : dBeta S tY (G.gridVel p.2.val) t ≤ G.gridPos p.1.val
    · simp only [hi0, ↓reduceIte, hd]
      exact hbC (G.gridVel p.2.val) (G.gridVel_mem_Icc (Nat.le_of_lt_succ p.2.isLt))
    · have hd_lt : G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t := not_le.mp hd
      simp only [hi0, ↓reduceIte, hd]
      have hτ_Ioc := adaptiveYellowStep_mem_Ioc_grid G hdt ht hd_lt
      refine slNodeUpdate_nonneg_of_nonneg G hτ_Ioc.1.le fun a ha ↦ ?_
      obtain ⟨_, _, hfd, hfv, hft, hnfd, hnfv, hnft⟩ :=
        foot_mem_yellow G hdt hdt_le ht hi0 hd_lt ha
      refine spaceTimeCutCellEval_nonneg hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩ _ ?_ ?_
      · exact gridYellowCutInterp_nonneg G ht_le hfd hfv hft
          (fun i hi j hj _ ↦ by rw [toGridFun_apply G U_curr hi hj]; exact hC _) hbC
      · exact gridYellowCutInterp_nonneg G ht hnfd hnfv hnft
          (fun i hi j hj _ ↦ by rw [toGridFun_apply G U_next hi hj]; exact hN _) hbN

private lemma stage2YellowSliceOp_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hUR : ∀ x, UR₁ x ≤ UR₂ x)
    {N₁ N₂ C₁ C₂ : SliceGrid G} (hN : ∀ p, N₁ p ≤ N₂ p) (hC : ∀ p, C₁ p ≤ C₂ p)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2YellowSliceOp G tY dtSlice t UR₁ N₁ C₁ p ≤
      stage2YellowSliceOp G tY dtSlice t UR₂ N₂ C₂ p := by
  have ht_le : t ≤ tR S tY := by linarith
  rw [stage2YellowSliceOp_def, stage2YellowSliceOp_def]
  by_cases hi0 : p.1.val = 0
  · simp only [hi0, ↓reduceIte, le_rfl]
  · by_cases hd : dBeta S tY (G.gridVel p.2.val) t ≤ G.gridPos p.1.val
    · simp only [hi0, ↓reduceIte, hd]
      exact yellowBoundaryFormula_mono S tY (G.gridVel p.2.val) t hUR
    · have hd_lt : G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t := not_le.mp hd
      simp only [hi0, ↓reduceIte, hd]
      obtain ⟨m₁, hm₁⟩ := hm₁
      have hbdd₁ := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm₁ N₁ C₁ hi0 hd_lt
      have hτ_Ioc := adaptiveYellowStep_mem_Ioc_grid G hdt ht hd_lt
      refine slNodeUpdate_mono_of_bddBelow G _ hbdd₁ fun a ha ↦ ?_
      obtain ⟨_, _, hfd, hfv, hft, hnfd, hnfv, hnft⟩ :=
        foot_mem_yellow G hdt hdt_le ht hi0 hd_lt ha
      refine spaceTimeCutCellEval_mono hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩ _ ?_ ?_
      · exact gridYellowCutInterp_mono G ht_le hfd hfv hft
          (fun i hi j hj _ ↦ by
            rw [toGridFun_apply G C₁ hi hj, toGridFun_apply G C₂ hi hj]; exact hC _)
          fun v _ ↦ yellowBoundaryFormula_mono S tY v t hUR
      · exact gridYellowCutInterp_mono G ht hnfd hnfv hnft
          (fun i hi j hj _ ↦ by
            rw [toGridFun_apply G N₁ hi hj, toGridFun_apply G N₂ hi hj]; exact hN _)
          fun v _ ↦ yellowBoundaryFormula_mono S tY v (t + dtSlice) hUR

private lemma abs_stage2YellowSliceOp_sub_le {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice t C : ℝ} (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hm₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, |UR₁ x - UR₂ x| ≤ C) {N₁ N₂ C₁ C₂ : SliceGrid G}
    (hN : ∀ p, |N₁ p - N₂ p| ≤ C) (hC : ∀ p, |C₁ p - C₂ p| ≤ C)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    |stage2YellowSliceOp G tY dtSlice t UR₁ N₁ C₁ p -
        stage2YellowSliceOp G tY dtSlice t UR₂ N₂ C₂ p| ≤ C := by
  have ht_le : t ≤ tR S tY := by linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hUR (stateVec 0 0))
  rw [stage2YellowSliceOp_def, stage2YellowSliceOp_def]
  by_cases hi0 : p.1.val = 0
  · simpa [hi0] using hC0
  · by_cases hd : dBeta S tY (G.gridVel p.2.val) t ≤ G.gridPos p.1.val
    · simp only [hi0, ↓reduceIte, hd]
      exact abs_yellowBoundaryFormula_sub_le S tY (G.gridVel p.2.val) t hUR
    · have hd_lt : G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t := not_le.mp hd
      simp only [hi0, ↓reduceIte, hd]
      obtain ⟨m₁, hm₁⟩ := hm₁
      obtain ⟨m₂, hm₂⟩ := hm₂
      have hbdd₁ := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm₁ N₁ C₁ hi0 hd_lt
      have hbdd₂ := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm₂ N₂ C₂ hi0 hd_lt
      have hτ_Ioc := adaptiveYellowStep_mem_Ioc_grid G hdt ht hd_lt
      refine abs_slNodeUpdate_sub_le_of_bddBelow G _ hbdd₁ hbdd₂ fun a ha ↦ ?_
      obtain ⟨_, _, hfd, hfv, hft, hnfd, hnfv, hnft⟩ :=
        foot_mem_yellow G hdt hdt_le ht hi0 hd_lt ha
      refine abs_spaceTimeCutCellEval_sub_le hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩ _ ?_ ?_
      · exact abs_gridYellowCutInterp_sub_le G ht_le hfd hfv hft
          (fun i hi j hj _ ↦ by
            rw [toGridFun_apply G C₁ hi hj, toGridFun_apply G C₂ hi hj]; exact hC _)
          fun v _ ↦ abs_yellowBoundaryFormula_sub_le S tY v t hUR
      · exact abs_gridYellowCutInterp_sub_le G ht hnfd hnfv hnft
          (fun i hi j hj _ ↦ by
            rw [toGridFun_apply G N₁ hi hj, toGridFun_apply G N₂ hi hj]; exact hN _)
          fun v _ ↦ abs_yellowBoundaryFormula_sub_le S tY v (t + dtSlice) hUR

theorem stage2YellowSliceSolve_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hUR : ∀ x, 0 ≤ UR_int x)
    {U_next : SliceGrid G} (hN : ∀ p, 0 ≤ U_next p) :
    ∀ p, 0 ≤ stage2YellowSliceSolve G hdt hdt_le ht ⟨0, hUR⟩ U_next p := by
  have hit : ∀ m p, 0 ≤ ((stage2YellowSliceOp G tY dtSlice t UR_int U_next)^[m] 0) p := by
    intro m; induction m with
    | zero => intro p; simp
    | succ k ih =>
      intro p; rw [Function.iterate_succ_apply']
      exact stage2YellowSliceOp_nonneg G hdt hdt_le ht hUR hN ih p
  intro p
  have htend := ((continuous_apply p).tendsto _).comp
    (stage2YellowSliceSolve_tendsto_iterate G hdt hdt_le ht ⟨0, hUR⟩ U_next 0)
  exact ge_of_tendsto htend (Eventually.of_forall fun m ↦ hit m p)

theorem stage2YellowSliceSolve_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hm₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, UR₁ x ≤ UR₂ x) {N₁ N₂ : SliceGrid G} (hN : ∀ p, N₁ p ≤ N₂ p) :
    ∀ p, stage2YellowSliceSolve G hdt hdt_le ht hm₁ N₁ p ≤
      stage2YellowSliceSolve G hdt hdt_le ht hm₂ N₂ p := by
  let S₂ := stage2YellowSliceSolve G hdt hdt_le ht hm₂ N₂
  have hfix : stage2YellowSliceOp G tY dtSlice t UR₂ N₂ S₂ = S₂ :=
    stage2YellowSliceSolve_fixed G hdt hdt_le ht hm₂ N₂
  have hit : ∀ m p, ((stage2YellowSliceOp G tY dtSlice t UR₁ N₁)^[m] S₂) p ≤ S₂ p := by
    intro m; induction m with
    | zero => intro p; simp [S₂]
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply']
      calc stage2YellowSliceOp G tY dtSlice t UR₁ N₁
            ((stage2YellowSliceOp G tY dtSlice t UR₁ N₁)^[k] S₂) p
          ≤ stage2YellowSliceOp G tY dtSlice t UR₂ N₂ S₂ p :=
              stage2YellowSliceOp_mono G hdt hdt_le ht hm₁ hUR hN ih p
        _ = S₂ p := by rw [hfix]
  intro p
  have htend := ((continuous_apply p).tendsto _).comp
    (stage2YellowSliceSolve_tendsto_iterate G hdt hdt_le ht hm₁ N₁ S₂)
  exact le_of_tendsto htend (Eventually.of_forall fun m ↦ hit m p)

/-- **Sharp $\ell^\infty$ Stability of `stage2YellowSliceSolve`** (Lipschitz constant $1$). -/
theorem abs_stage2YellowSliceSolve_sub_le {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice t C : ℝ} (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hm₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, |UR₁ x - UR₂ x| ≤ C) {N₁ N₂ : SliceGrid G} (hN : ∀ p, |N₁ p - N₂ p| ≤ C) :
    ∀ p, |stage2YellowSliceSolve G hdt hdt_le ht hm₁ N₁ p -
        stage2YellowSliceSolve G hdt hdt_le ht hm₂ N₂ p| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hUR (stateVec 0 0))
  have hit : ∀ m p,
      |((stage2YellowSliceOp G tY dtSlice t UR₁ N₁)^[m] 0) p -
        ((stage2YellowSliceOp G tY dtSlice t UR₂ N₂)^[m] 0) p| ≤ C := by
    intro m; induction m with
    | zero => intro p; simpa using hC
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact abs_stage2YellowSliceOp_sub_le G hdt hdt_le ht hm₁ hm₂ hUR hN ih p
  intro p
  have ht1 := ((continuous_apply p).tendsto _).comp
    (stage2YellowSliceSolve_tendsto_iterate G hdt hdt_le ht hm₁ N₁ 0)
  have ht2 := ((continuous_apply p).tendsto _).comp
    (stage2YellowSliceSolve_tendsto_iterate G hdt hdt_le ht hm₂ N₂ 0)
  exact le_of_tendsto ((ht1.sub ht2).abs) (Eventually.of_forall fun m ↦ hit m p)

/-- **Uncut-Cell Reduction of `stage2YellowSliceSolve`**: when $i > 0$, $d_i < d_\beta(v_j, t)$,
`adaptiveYellowStep` takes the full step `dtSlice`, and all characteristic feet lie in uncut cells
for $d_\beta(\cdot, t + \Delta t)$, `stage2YellowSliceSolve` equals `slNodeUpdate` on the next
bilinear slice. -/
theorem stage2YellowSliceSolve_eq_slNodeUpdate_of_uncut {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice t : ℝ} (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next : SliceGrid G)
    {i : Fin (G.Nd + 1)} {j : Fin (G.Nv + 1)} (hi : i.val ≠ 0)
    (hd : G.gridPos i.val < dBeta S tY (G.gridVel j.val) t)
    (hfar : adaptiveYellowStep S tY dtSlice t (G.gridState i.val j.val) = dtSlice)
    (huncut : ∀ a ∈ G.gridControlSet j.val,
      let foot := slFoot (G.gridState i.val j.val) a dtSlice
      G.gridPos (G.cellIdxD (dCoord foot) + 1) ≤
        dBeta S tY (G.gridVel (G.cellIdxV (vCoord foot))) (t + dtSlice)) :
    stage2YellowSliceSolve G hdt hdt_le ht hm U_next (i, j) =
      slNodeUpdate G dtSlice (gridSpatialInterp G (toGridFun G U_next)) i.val j.val := by
  rw [← stage2YellowSliceSolve_fixed G hdt hdt_le ht hm U_next, stage2YellowSliceOp_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hi,
    ite_eq_right_iff.mpr fun h ↦ absurd hd (not_lt.mpr h)]
  dsimp only
  rw [hfar, slNodeUpdate_def, slNodeUpdate_def]
  refine congrArg sInf (Set.image_congr fun a ha ↦ ?_)
  rw [slControlObj_apply, slControlObj_apply]
  congr 1
  obtain ⟨_, _, hfd, hfv, _, _, _, _⟩ := foot_mem_yellow G hdt hdt_le ht hi hd ha
  rw [hfar] at hfd hfv
  let foot := slFoot (G.gridState i.val j.val) a dtSlice
  have hfoot_le : dCoord foot ≤ dBeta S tY (vCoord foot) (t + dtSlice) := by
    have hd_cell := (G.gridPos_cellIdxD_mem hfd).2
    have hv_cell := G.gridVel_cellIdxV_mem hfv
    have hdb_mono := dBeta_monoOn_Iic ht
      (G.gridVel_mem_Icc ((Nat.le_succ _).trans (G.cellIdxV_add_one_le _))).2 hfv.2 hv_cell.1
    exact hd_cell.trans ((huncut a ha).trans hdb_mono)
  have hproj : stateVec (min (dCoord foot) (dBeta S tY (vCoord foot) (t + dtSlice)))
      (vCoord foot) = foot := by
    rw [min_eq_left hfoot_le, stateVec_eta]
  have hstep := spaceTimeCutCellEval_dt hdt.ne'
    (gridYellowCutInterp G tY t (toGridFun G (stage2YellowSliceSolve G hdt hdt_le ht hm U_next))
      (fun v ↦ yellowBoundaryFormula S tY UR_int v t))
    (fun z ↦ gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next)
      (fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice))
      (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z)))
    foot
  rw [hstep, hproj,
    gridYellowCutInterp_eq_gridSpatialInterp_of_uncut G ht (toGridFun G U_next) _ hfd hfv
      (huncut a ha)]

/-- Stage-2 Yellow Pass-2 backward temporal sweep starting from terminal slice `U_term` at
`tEnd ≤ tR S tY` and stepping backward `k` slices of size `dtSlice` (`numerics.tex:111–116`). -/
def stage2YellowPass2Sweep {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    (U_term : SliceGrid G) {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) :
    ℕ → SliceGrid G
  | 0 => U_term
  | k + 1 =>
    let t := tEnd - ((k + 1 : ℕ) : ℝ) * dtSlice
    have ht : t + dtSlice ≤ tR S tY := by
      have hk : 0 ≤ ((k : ℕ) : ℝ) * dtSlice := mul_nonneg (Nat.cast_nonneg k) hdt.le
      dsimp [t]; push_cast; linarith
    stage2YellowSliceSolve G hdt hdt_le ht hm
      (stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_term hm k)

theorem stage2YellowPass2Sweep_zero {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    (U_term : SliceGrid G) {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) :
    stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_term hm 0 = U_term := by
  have _ := G; rw [stage2YellowPass2Sweep]

theorem stage2YellowPass2Sweep_succ {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    (U_term : SliceGrid G) {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (k : ℕ) :
    stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_term hm (k + 1) =
      stage2YellowSliceSolve G (tY := tY) (t := tEnd - ((k + 1 : ℕ) : ℝ) * dtSlice) hdt hdt_le
        (by
          have hk : 0 ≤ ((k : ℕ) : ℝ) * dtSlice := mul_nonneg (Nat.cast_nonneg k) hdt.le
          push_cast; linarith)
        hm (stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_term hm k) := by
  rw [stage2YellowPass2Sweep]

theorem stage2YellowPass2Sweep_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {U_term : SliceGrid G} (hT : ∀ p, 0 ≤ U_term p)
    {UR_int : StateVec → ℝ} (hUR : ∀ x, 0 ≤ UR_int x) (k : ℕ) :
    ∀ p, 0 ≤ stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_term ⟨0, hUR⟩ k p := by
  induction k with
  | zero => intro p; rw [stage2YellowPass2Sweep_zero]; exact hT p
  | succ k ih =>
    intro p; rw [stage2YellowPass2Sweep_succ]
    exact stage2YellowSliceSolve_nonneg G hdt hdt_le _ hUR ih p

theorem stage2YellowPass2Sweep_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {U_t1 U_t2 : SliceGrid G} (hT : ∀ p, U_t1 p ≤ U_t2 p)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hm₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, UR₁ x ≤ UR₂ x) (k : ℕ) :
    ∀ p, stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_t1 hm₁ k p ≤
      stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_t2 hm₂ k p := by
  induction k with
  | zero => intro p; rw [stage2YellowPass2Sweep_zero, stage2YellowPass2Sweep_zero]; exact hT p
  | succ k ih =>
    intro p; rw [stage2YellowPass2Sweep_succ, stage2YellowPass2Sweep_succ]
    exact stage2YellowSliceSolve_mono G hdt hdt_le _ hm₁ hm₂ hUR ih p

theorem abs_stage2YellowPass2Sweep_sub_le {S : TrafficSignal} (G : SLGrid S) {tY dtSlice C : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {U_t1 U_t2 : SliceGrid G} (hT : ∀ p, |U_t1 p - U_t2 p| ≤ C)
    {UR₁ UR₂ : StateVec → ℝ} (hm₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hm₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, |UR₁ x - UR₂ x| ≤ C) (k : ℕ) :
    ∀ p, |stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_t1 hm₁ k p -
        stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_t2 hm₂ k p| ≤ C := by
  induction k with
  | zero =>
    intro p; rw [stage2YellowPass2Sweep_zero, stage2YellowPass2Sweep_zero]; exact hT p
  | succ k ih =>
    intro p; rw [stage2YellowPass2Sweep_succ, stage2YellowPass2Sweep_succ]
    exact abs_stage2YellowSliceSolve_sub_le G hdt hdt_le _ hm₁ hm₂ hUR ih p

/-- **Full Stage-2 Yellow Two-Pass Backward Sweep (`numerics.tex:108–116`)**: merges Pass 1
(waiting/red-boundary backward sweep from `U_Rterm`) and Pass 2 (crossing backward sweep from
`U_Yterm` with cut-cell boundary `yellowBoundaryFormula`) via `yellowTwoPassSL` at
$t = t_{\mathrm{End}} - k \Delta t_{\mathrm{slice}}$. -/
def stage2YellowTwoPassSweep {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    (U_Rterm : ℕ → ℕ → ℝ) {Q_int : StateVec → ℝ} (hmQ : ∃ m, ∀ x, m ≤ Q_int x)
    (U_Yterm : SliceGrid G) {UR_int : StateVec → ℝ} (hmUR : ∃ m, ∀ x, m ≤ UR_int x)
    (k : ℕ) : SliceGrid G :=
  let pass1 := stage2RedSweep G hdt hdt_le tEnd (htEnd.trans (tR_lt_tG S tY).le) U_Rterm hmQ k
  let pass2 := stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_Yterm hmUR k
  ofGridFun G (yellowTwoPassSL G tY (tEnd - (k : ℝ) * dtSlice)
    (toGridFun G pass1) (toGridFun G pass2))

theorem stage2YellowTwoPassSweep_eq_yellowTwoPassSL {S : TrafficSignal} (G : SLGrid S)
    {tY dtSlice : ℝ} (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ)
    (htEnd : tEnd ≤ tR S tY) (U_Rterm : ℕ → ℕ → ℝ) {Q_int : StateVec → ℝ}
    (hmQ : ∃ m, ∀ x, m ≤ Q_int x) (U_Yterm : SliceGrid G) {UR_int : StateVec → ℝ}
    (hmUR : ∃ m, ∀ x, m ≤ UR_int x) (k : ℕ) (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd U_Rterm hmQ U_Yterm hmUR k p =
      yellowTwoPassSL G tY (tEnd - (k : ℝ) * dtSlice)
        (toGridFun G (stage2RedSweep G hdt hdt_le tEnd (htEnd.trans (tR_lt_tG S tY).le)
          U_Rterm hmQ k))
        (toGridFun G (stage2YellowPass2Sweep G hdt hdt_le tEnd htEnd U_Yterm hmUR k))
        p.1.val p.2.val := by
  rw [stage2YellowTwoPassSweep, ofGridFun_apply G]

theorem stage2YellowTwoPassSweep_nonneg {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {U_Rterm : ℕ → ℕ → ℝ} (hR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, 0 ≤ U_Rterm i j)
    {Q_int : StateVec → ℝ} (hQ : ∀ x, 0 ≤ Q_int x)
    {U_Yterm : SliceGrid G} (hY : ∀ p, 0 ≤ U_Yterm p)
    {UR_int : StateVec → ℝ} (hUR : ∀ x, 0 ≤ UR_int x) (k : ℕ)
    (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    0 ≤ stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd U_Rterm ⟨0, hQ⟩ U_Yterm ⟨0, hUR⟩ k p := by
  rw [stage2YellowTwoPassSweep_eq_yellowTwoPassSL]
  have h0 : yellowTwoPassSL G tY (tEnd - (k : ℝ) * dtSlice) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      p.1.val p.2.val = 0 := by
    rw [yellowTwoPassSL_def]; split_ifs <;> simp
  calc (0 : ℝ) = yellowTwoPassSL G tY (tEnd - (k : ℝ) * dtSlice)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) p.1.val p.2.val := h0.symm
    _ ≤ _ := yellowTwoPassSL_mono G tY _
        (by
          rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
          exact stage2RedSweep_nonneg G hdt hdt_le tEnd _ hR hQ k p)
        (by
          rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
          exact stage2YellowPass2Sweep_nonneg G hdt hdt_le tEnd htEnd hY hUR k p)

theorem stage2YellowTwoPassSweep_mono {S : TrafficSignal} (G : SLGrid S) {tY dtSlice : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {R₁ R₂ : ℕ → ℕ → ℝ} (hR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, R₁ i j ≤ R₂ i j)
    {Q₁ Q₂ : StateVec → ℝ} (hmQ₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hmQ₂ : ∃ m, ∀ x, m ≤ Q₂ x)
    (hQ : ∀ x, Q₁ x ≤ Q₂ x) {Y₁ Y₂ : SliceGrid G} (hY : ∀ p, Y₁ p ≤ Y₂ p)
    {UR₁ UR₂ : StateVec → ℝ} (hmUR₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hmUR₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, UR₁ x ≤ UR₂ x) (k : ℕ) (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd R₁ hmQ₁ Y₁ hmUR₁ k p ≤
      stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd R₂ hmQ₂ Y₂ hmUR₂ k p := by
  rw [stage2YellowTwoPassSweep_eq_yellowTwoPassSL, stage2YellowTwoPassSweep_eq_yellowTwoPassSL]
  refine yellowTwoPassSL_mono G tY _ ?_ ?_
  · rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt),
      toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
    exact stage2RedSweep_mono G hdt hdt_le tEnd _ hR hmQ₁ hmQ₂ hQ k p
  · rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt),
      toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
    exact stage2YellowPass2Sweep_mono G hdt hdt_le tEnd htEnd hY hmUR₁ hmUR₂ hUR k p

theorem abs_stage2YellowTwoPassSweep_sub_le {S : TrafficSignal} (G : SLGrid S) {tY dtSlice C : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (tEnd : ℝ) (htEnd : tEnd ≤ tR S tY)
    {R₁ R₂ : ℕ → ℕ → ℝ} (hR : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, |R₁ i j - R₂ i j| ≤ C)
    {Q₁ Q₂ : StateVec → ℝ} (hmQ₁ : ∃ m, ∀ x, m ≤ Q₁ x) (hmQ₂ : ∃ m, ∀ x, m ≤ Q₂ x)
    (hQ : ∀ x, |Q₁ x - Q₂ x| ≤ C) {Y₁ Y₂ : SliceGrid G} (hY : ∀ p, |Y₁ p - Y₂ p| ≤ C)
    {UR₁ UR₂ : StateVec → ℝ} (hmUR₁ : ∃ m, ∀ x, m ≤ UR₁ x) (hmUR₂ : ∃ m, ∀ x, m ≤ UR₂ x)
    (hUR : ∀ x, |UR₁ x - UR₂ x| ≤ C) (k : ℕ) (p : Fin (G.Nd + 1) × Fin (G.Nv + 1)) :
    |stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd R₁ hmQ₁ Y₁ hmUR₁ k p -
        stage2YellowTwoPassSweep G hdt hdt_le tEnd htEnd R₂ hmQ₂ Y₂ hmUR₂ k p| ≤ C := by
  rw [stage2YellowTwoPassSweep_eq_yellowTwoPassSL, stage2YellowTwoPassSweep_eq_yellowTwoPassSL]
  refine abs_yellowTwoPassSL_sub_le G tY _ ?_ ?_
  · rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt),
      toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
    exact abs_stage2RedSweep_sub_le G hdt hdt_le tEnd _ hR hmQ₁ hmQ₂ hQ k p
  · rw [toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt),
      toGridFun_apply G _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)]
    exact abs_stage2YellowPass2Sweep_sub_le G hdt hdt_le tEnd htEnd hY hmUR₁ hmUR₂ hUR k p

end Stage2YellowSolver

end Papers.arxiv_2201_04521
