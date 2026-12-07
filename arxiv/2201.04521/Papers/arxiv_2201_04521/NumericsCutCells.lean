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

public import Papers.arxiv_2201_04521.NumericsSweeps
public import Papers.arxiv_2201_04521.PhaseYRBoundaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Stage 2 Cut-Cell Interpolation

Formalizes the Stage-2 cut-cell interpolation machinery from Section 4.2 (`numerics.tex:85–116`)
of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal
Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0):

* Exact boundary-value links connecting `redBoundaryFormula` / `yellowBoundaryFormula` to `cAlpha`,
  `cBeta`, and `phaseYRValue`, together with monotonicity, nonnegativity, and $L^\infty$ bounds.
* Linear time interpolation `spaceTimeCutCellEval` between current and next time slices.
* Exact boundary inversions `dAlphaInv` and `dBetaInv`, plus monotone, feasible-only,
  $L^\infty$-nonexpansive 2D cut-cell interpolants `redCutCellInterp`, `gridRedCutInterp`,
  `yellowCutCellInterp`, and `gridYellowCutInterp`.

## Source correspondence

* `numerics.tex` lines 85–116 (`eqn:sl_tHJB`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology

/-! ### Stage 2 Boundary Formula Links (`redBoundaryFormula` & `yellowBoundaryFormula`) -/

section BoundaryFormulaLinks

theorem redBoundaryFormula_phaseGValue_eq_cAlpha (S : TrafficSignal) (tY v t : ℝ) :
    redBoundaryFormula S tY (phaseGValue S) v t = cAlpha S tY v t := by
  rw [redBoundaryFormula_def S, cAlpha_apply S, sHatAlpha_apply, sAlpha_apply, sG_apply]

theorem redBoundaryFormula_eq_phaseYRValue {S : TrafficSignal} {tY t v : ℝ}
    (ht : t ∈ Set.Ico (tR S tY) (tG S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_bar : dAlpha S v ≤ S.dBar) :
    redBoundaryFormula S tY (phaseGValue S) v t =
      phaseYRValue S tY (stateVec (dAlpha S v) v) t := by
  rw [redBoundaryFormula_phaseGValue_eq_cAlpha, phaseYRValue_on_dAlpha_eq_cAlpha ht hv hd_bar]

theorem redBoundaryFormula_mono (S : TrafficSignal) (tY v t : ℝ) {Q₁ Q₂ : StateVec → ℝ}
    (hle : ∀ x, Q₁ x ≤ Q₂ x) :
    redBoundaryFormula S tY Q₁ v t ≤ redBoundaryFormula S tY Q₂ v t := by
  rw [redBoundaryFormula_def, redBoundaryFormula_def]
  linarith [hle (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY))]

theorem redBoundaryFormula_nonneg {S : TrafficSignal} (tY : ℝ) {v t : ℝ} (hv : 0 ≤ v)
    (ht : t ≤ tG S tY) {Q_int : StateVec → ℝ} (hQ : ∀ x, 0 ≤ Q_int x) :
    0 ≤ redBoundaryFormula S tY Q_int v t := by
  rw [redBoundaryFormula_def]
  have h1 : 0 ≤ min (v / S.alpha) (tG S tY - t) :=
    le_min (div_nonneg hv S.alpha_pos.le) (sub_nonneg.mpr ht)
  have h2 : 0 ≤ min (v / S.alpha) (tG S tY - t) * S.c2 * S.alpha ^ 2 :=
    mul_nonneg (mul_nonneg h1 S.c2_nonneg) (sq_nonneg S.alpha)
  have h3 : 0 ≤ S.c3 * (tG S tY - t) := mul_nonneg S.c3_nonneg (sub_nonneg.mpr ht)
  linarith [hQ (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY))]

theorem abs_redBoundaryFormula_sub_le (S : TrafficSignal) (tY v t : ℝ) {C : ℝ}
    {Q₁ Q₂ : StateVec → ℝ} (hdiff : ∀ x, |Q₁ x - Q₂ x| ≤ C) :
    |redBoundaryFormula S tY Q₁ v t - redBoundaryFormula S tY Q₂ v t| ≤ C := by
  rw [redBoundaryFormula_def, redBoundaryFormula_def]
  simpa using hdiff (odeTraj t (stateVec (dAlpha S v) v) (brakingControl S t v) (tG S tY))

theorem yellowBoundaryFormula_phaseYRValue_eq_cBeta (S : TrafficSignal) (tY v t : ℝ) :
    yellowBoundaryFormula S tY (fun x ↦ phaseYRValue S tY x (tR S tY)) v t =
      cBeta S tY v t := by
  rw [yellowBoundaryFormula_def S, cBeta_apply S]

theorem yellowBoundaryFormula_eq_phaseYRValue {S : TrafficSignal} {tY t v : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_bar : dBeta S tY v t ≤ S.dBar) (hd_lt_alpha : dBeta S tY v t < dAlpha S v) :
    yellowBoundaryFormula S tY (fun x ↦ phaseYRValue S tY x (tR S tY)) v t =
      phaseYRValue S tY (stateVec (dBeta S tY v t) v) t := by
  rw [yellowBoundaryFormula_phaseYRValue_eq_cBeta,
    phaseYRValue_on_dBeta_eq_cBeta ht hv hd_bar hd_lt_alpha]

theorem yellowBoundaryFormula_mono (S : TrafficSignal) (tY v t : ℝ) {U₁ U₂ : StateVec → ℝ}
    (hle : ∀ x, U₁ x ≤ U₂ x) :
    yellowBoundaryFormula S tY U₁ v t ≤ yellowBoundaryFormula S tY U₂ v t := by
  rw [yellowBoundaryFormula_def, yellowBoundaryFormula_def]
  linarith [hle (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))]

theorem yellowBoundaryFormula_nonneg {S : TrafficSignal} (tY : ℝ) {v t : ℝ}
    (hv : v ∈ Set.Icc 0 S.vBar) (ht : t ≤ tR S tY) {UR_int : StateVec → ℝ}
    (hU : ∀ x, 0 ≤ UR_int x) :
    0 ≤ yellowBoundaryFormula S tY UR_int v t := by
  rw [yellowBoundaryFormula_def]
  have hsR : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  have hsB : 0 ≤ sBeta S v := by
    rw [sBeta_apply]; exact div_nonneg (sub_nonneg.mpr hv.2) S.beta_pos.le
  have hsHat : 0 ≤ sHatBeta S tY v t := by rw [sHatBeta_apply]; exact le_min hsB hsR
  have h1 : 0 ≤ (S.c1 * S.beta + S.c2 * S.beta ^ 2) * sHatBeta S tY v t := by
    have := S.c1_nonneg; have := S.c2_nonneg; have := S.beta_pos; positivity
  have h2 : 0 ≤ S.c3 * sR S tY t := mul_nonneg S.c3_nonneg hsR
  linarith [hU (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))]

theorem abs_yellowBoundaryFormula_sub_le (S : TrafficSignal) (tY v t : ℝ) {C : ℝ}
    {U₁ U₂ : StateVec → ℝ} (hdiff : ∀ x, |U₁ x - U₂ x| ≤ C) :
    |yellowBoundaryFormula S tY U₁ v t - yellowBoundaryFormula S tY U₂ v t| ≤ C := by
  rw [yellowBoundaryFormula_def, yellowBoundaryFormula_def]
  simpa using
    hdiff (odeTraj t (stateVec (dBeta S tY v t) v) (yellowAccelControl S tY t v) (tR S tY))

end BoundaryFormulaLinks

/-! ### Time-Slice Interpolation (`spaceTimeCutCellEval`) -/

section SpaceTimeCutCellEval

/-- Linear interpolation in time on `[0, dt]` between `evalCurr x` (at `t`) and `evalNext x` (at
`t + dt`) evaluated at `t + τ` (`numerics.tex:97`). -/
def spaceTimeCutCellEval (dt τ : ℝ) (evalCurr evalNext : StateVec → ℝ) (x : StateVec) : ℝ :=
  linearCellInterp 0 dt (evalCurr x) (evalNext x) τ

lemma spaceTimeCutCellEval_def (dt τ : ℝ) (evalCurr evalNext : StateVec → ℝ) (x : StateVec) :
    spaceTimeCutCellEval dt τ evalCurr evalNext x =
      linearCellInterp 0 dt (evalCurr x) (evalNext x) τ := by rw [spaceTimeCutCellEval]

@[simp, grind =] lemma spaceTimeCutCellEval_apply (dt τ : ℝ) (evalCurr evalNext : StateVec → ℝ)
    (x : StateVec) :
    spaceTimeCutCellEval dt τ evalCurr evalNext x =
      (1 - τ / dt) * evalCurr x + (τ / dt) * evalNext x := by
  rw [spaceTimeCutCellEval_def, linearCellInterp_apply, sub_zero, sub_zero]

theorem spaceTimeCutCellEval_dt {dt : ℝ} (hdt : dt ≠ 0) (evalCurr evalNext : StateVec → ℝ)
    (x : StateVec) :
    spaceTimeCutCellEval dt dt evalCurr evalNext x = evalNext x := by
  rw [spaceTimeCutCellEval_apply, div_self hdt]; ring

private lemma linearCellInterp_weights_mem_Icc {a b z : ℝ} (hab : a < b) (hz : z ∈ Set.Icc a b) :
    0 ≤ 1 - (z - a) / (b - a) ∧ 0 ≤ (z - a) / (b - a) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdiv : (z - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hz.2 a)
  exact ⟨sub_nonneg.mpr hdiv, div_nonneg (sub_nonneg.mpr hz.1) hpos.le⟩

theorem spaceTimeCutCellEval_mono {dt τ : ℝ} (hdt : 0 < dt) (hτ : τ ∈ Set.Icc 0 dt)
    {c₁ c₂ n₁ n₂ : StateVec → ℝ} (x : StateVec) (hc : c₁ x ≤ c₂ x) (hn : n₁ x ≤ n₂ x) :
    spaceTimeCutCellEval dt τ c₁ n₁ x ≤ spaceTimeCutCellEval dt τ c₂ n₂ x := by
  obtain ⟨hw0, hw1⟩ := linearCellInterp_weights_mem_Icc hdt hτ
  simp only [sub_zero] at hw0 hw1
  rw [spaceTimeCutCellEval_apply, spaceTimeCutCellEval_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left hc hw0) (mul_le_mul_of_nonneg_left hn hw1)

theorem spaceTimeCutCellEval_nonneg {dt τ : ℝ} (hdt : 0 < dt) (hτ : τ ∈ Set.Icc 0 dt)
    {c n : StateVec → ℝ} (x : StateVec) (hc : 0 ≤ c x) (hn : 0 ≤ n x) :
    0 ≤ spaceTimeCutCellEval dt τ c n x := by
  obtain ⟨hw0, hw1⟩ := linearCellInterp_weights_mem_Icc hdt hτ
  simp only [sub_zero] at hw0 hw1
  rw [spaceTimeCutCellEval_apply]
  exact add_nonneg (mul_nonneg hw0 hc) (mul_nonneg hw1 hn)

theorem abs_spaceTimeCutCellEval_sub_le_weighted {dt τ : ℝ} (hdt : 0 < dt)
    (hτ : τ ∈ Set.Icc 0 dt) {c₁ c₂ n₁ n₂ : StateVec → ℝ} (x : StateVec) {C₁ C₂ : ℝ}
    (hc : |c₁ x - c₂ x| ≤ C₁) (hn : |n₁ x - n₂ x| ≤ C₂) :
    |spaceTimeCutCellEval dt τ c₁ n₁ x - spaceTimeCutCellEval dt τ c₂ n₂ x| ≤
      (1 - τ / dt) * C₁ + (τ / dt) * C₂ := by
  obtain ⟨hw0, hw1⟩ := linearCellInterp_weights_mem_Icc hdt hτ
  simp only [sub_zero] at hw0 hw1
  rw [spaceTimeCutCellEval_apply, spaceTimeCutCellEval_apply]
  have hsub :
      (1 - τ / dt) * c₁ x + (τ / dt) * n₁ x - ((1 - τ / dt) * c₂ x + (τ / dt) * n₂ x) =
        (1 - τ / dt) * (c₁ x - c₂ x) + (τ / dt) * (n₁ x - n₂ x) := by ring
  rw [hsub]
  calc
    |(1 - τ / dt) * (c₁ x - c₂ x) + (τ / dt) * (n₁ x - n₂ x)|
      ≤ |(1 - τ / dt) * (c₁ x - c₂ x)| + |(τ / dt) * (n₁ x - n₂ x)| := abs_add_le _ _
    _ = (1 - τ / dt) * |c₁ x - c₂ x| + (τ / dt) * |n₁ x - n₂ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ (1 - τ / dt) * C₁ + (τ / dt) * C₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hc hw0) (mul_le_mul_of_nonneg_left hn hw1)

theorem abs_spaceTimeCutCellEval_sub_le {dt τ : ℝ} (hdt : 0 < dt) (hτ : τ ∈ Set.Icc 0 dt)
    {c₁ c₂ n₁ n₂ : StateVec → ℝ} (x : StateVec) {C : ℝ}
    (hc : |c₁ x - c₂ x| ≤ C) (hn : |n₁ x - n₂ x| ≤ C) :
    |spaceTimeCutCellEval dt τ c₁ n₁ x - spaceTimeCutCellEval dt τ c₂ n₂ x| ≤ C :=
  (abs_spaceTimeCutCellEval_sub_le_weighted hdt hτ x hc hn).trans_eq (by ring)

end SpaceTimeCutCellEval

/-! ### Exact Boundary Inversions `dAlphaInv` and `dBetaInv` -/

section BoundaryInversions

/-- Speed intersection $v = d_\alpha^{-1}(d) = \sqrt{2\alpha(d - d_\ell)}$ where a vertical grid
line crosses the red-phase stopping parabola $d = d_\alpha(v)$. -/
def dAlphaInv (S : TrafficSignal) (d : ℝ) : ℝ :=
  Real.sqrt (2 * S.alpha * (d - S.dEll))

lemma dAlphaInv_def (S : TrafficSignal) (d : ℝ) :
    dAlphaInv S d = Real.sqrt (2 * S.alpha * (d - S.dEll)) := by
  have _ := S; rw [dAlphaInv]

lemma dAlphaInv_nonneg (S : TrafficSignal) (d : ℝ) : 0 ≤ dAlphaInv S d := by
  rw [dAlphaInv_def S]; exact Real.sqrt_nonneg _

theorem dAlpha_mono {S : TrafficSignal} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    dAlpha S v₁ ≤ dAlpha S v₂ := by
  rw [dAlpha_apply, dAlpha_apply]
  have hsq : v₁ ^ 2 ≤ v₂ ^ 2 := by nlinarith
  linarith [div_le_div_of_nonneg_right hsq (by linarith [S.alpha_pos] : 0 ≤ 2 * S.alpha)]

theorem dAlpha_strictMono {S : TrafficSignal} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv : v₁ < v₂) :
    dAlpha S v₁ < dAlpha S v₂ := by
  rw [dAlpha_apply, dAlpha_apply]
  have hsq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith
  linarith [div_lt_div_of_pos_right hsq (by linarith [S.alpha_pos] : 0 < 2 * S.alpha)]

theorem dAlpha_dAlphaInv_eq {S : TrafficSignal} {d : ℝ} (hd : S.dEll ≤ d) :
    dAlpha S (dAlphaInv S d) = d := by
  rw [dAlpha_apply, dAlphaInv_def]
  have hnn : 0 ≤ 2 * S.alpha * (d - S.dEll) :=
    mul_nonneg (by linarith [S.alpha_pos]) (sub_nonneg.mpr hd)
  rw [Real.sq_sqrt hnn]
  field_simp [S.alpha_pos.ne']
  ring

theorem dAlphaInv_dAlpha_eq {S : TrafficSignal} {v : ℝ} (hv : 0 ≤ v) :
    dAlphaInv S (dAlpha S v) = v := by
  rw [dAlphaInv_def, dAlpha_apply]
  have hid : 2 * S.alpha * (S.dEll + v ^ 2 / (2 * S.alpha) - S.dEll) = v ^ 2 := by
    field_simp [S.alpha_pos.ne']; ring
  rw [hid, Real.sqrt_sq hv]

theorem dAlphaInv_mem_Icc {S : TrafficSignal} {y₀ y₁ d : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁)
    (hlo : dAlpha S y₀ ≤ d) (hhi : d ≤ dAlpha S y₁) :
    dAlphaInv S d ∈ Set.Icc y₀ y₁ := by
  have hEll : S.dEll ≤ d := (dEll_le_dAlpha S y₀).trans hlo
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [← dAlphaInv_dAlpha_eq hy₀, dAlphaInv_def, dAlphaInv_def]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hlo S.dEll)
      (by linarith [S.alpha_pos]))
  · rw [← dAlphaInv_dAlpha_eq hy₁, dAlphaInv_def, dAlphaInv_def]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hhi S.dEll)
      (by linarith [S.alpha_pos]))

theorem dBeta_strictMonoOn_Iic {S : TrafficSignal} {tY t : ℝ} (ht : t < tR S tY) :
    StrictMonoOn (fun v ↦ dBeta S tY v t) (Set.Iic S.vBar) := by
  have hsR : 0 < sR S tY t := by rw [sR_apply]; linarith
  intro v₁ hv₁ v₂ hv₂ hlt
  dsimp only
  rcases le_or_gt v₂ (vCrit S tY t) with h2 | h2
  · rw [dBeta_of_le_vCrit (hlt.le.trans h2), dBeta_of_le_vCrit h2]
    linarith [mul_lt_mul_of_pos_right hlt hsR]
  · rcases le_or_gt (vCrit S tY t) v₁ with h1 | h1
    · rw [dBeta_eq_sub_sq_of_vCrit_le h1, dBeta_eq_sub_sq_of_vCrit_le h2.le]
      have hsq : (S.vBar - v₂) ^ 2 < (S.vBar - v₁) ^ 2 := by
        have hv1_lt : S.vBar - v₂ < S.vBar - v₁ := by linarith
        have hv2_nn : 0 ≤ S.vBar - v₂ := sub_nonneg.mpr hv₂
        nlinarith
      linarith [div_lt_div_of_pos_right hsq (by linarith [S.beta_pos] : 0 < 2 * S.beta)]
    · have h12 : dBeta S tY v₁ t < dBeta S tY (vCrit S tY t) t := by
        rw [dBeta_of_le_vCrit h1.le, dBeta_of_le_vCrit le_rfl]
        linarith [mul_lt_mul_of_pos_right h1 hsR]
      have h23 : dBeta S tY (vCrit S tY t) t < dBeta S tY v₂ t := by
        rw [dBeta_eq_sub_sq_of_vCrit_le le_rfl, dBeta_eq_sub_sq_of_vCrit_le h2.le]
        have hsq : (S.vBar - v₂) ^ 2 < (S.vBar - vCrit S tY t) ^ 2 := by
          have hv2_nn : 0 ≤ S.vBar - v₂ := sub_nonneg.mpr hv₂
          nlinarith
        linarith [div_lt_div_of_pos_right hsq (by linarith [S.beta_pos] : 0 < 2 * S.beta)]
      exact h12.trans h23

theorem dBeta_monoOn_Iic {S : TrafficSignal} {tY t : ℝ} (ht : t ≤ tR S tY) :
    MonotoneOn (fun v ↦ dBeta S tY v t) (Set.Iic S.vBar) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · intro v₁ hv₁ v₂ hv₂ _
    dsimp only
    rw [dBeta_tR tY hv₁, dBeta_tR tY hv₂]
  · exact (dBeta_strictMonoOn_Iic hlt).monotoneOn

/-- Speed intersection $v = d_\beta^{-1}(d, t)$ solving $d_\beta(v, t) = d$ on $(-\infty, \bar{v}]$
when $t < T_R$. -/
def dBetaInv (S : TrafficSignal) (tY t d : ℝ) : ℝ :=
  let s := sR S tY t
  if d ≤ S.dEll + (S.vBar - S.beta / 2 * s) * s then
    (d - S.dEll) / s - (S.beta / 2) * s
  else
    S.vBar - Real.sqrt (2 * S.beta * (S.dEll + S.vBar * s - d))

lemma dBetaInv_def (S : TrafficSignal) (tY t d : ℝ) :
    dBetaInv S tY t d =
      let s := sR S tY t
      if d ≤ S.dEll + (S.vBar - S.beta / 2 * s) * s then
        (d - S.dEll) / s - (S.beta / 2) * s
      else
        S.vBar - Real.sqrt (2 * S.beta * (S.dEll + S.vBar * s - d)) := by
  rw [dBetaInv]

theorem dBeta_dBetaInv_eq {S : TrafficSignal} {tY t d : ℝ} (ht : t < tR S tY)
    (hd : d ≤ S.dEll + S.vBar * sR S tY t) :
    dBetaInv S tY t d ≤ S.vBar ∧ dBeta S tY (dBetaInv S tY t d) t = d := by
  have hs : 0 < sR S tY t := by rw [sR_apply]; linarith
  rw [dBetaInv_def]
  dsimp only
  split_ifs with hcut
  · have hvc : (d - S.dEll) / sR S tY t - (S.beta / 2) * sR S tY t ≤ vCrit S tY t := by
      rw [vCrit_apply, sub_le_iff_le_add, div_le_iff₀ hs]
      have hring : (S.vBar - S.beta * sR S tY t + S.beta / 2 * sR S tY t) * sR S tY t =
          (S.vBar - S.beta / 2 * sR S tY t) * sR S tY t := by ring
      linarith
    have hv_le : (d - S.dEll) / sR S tY t - (S.beta / 2) * sR S tY t ≤ S.vBar := by
      refine hvc.trans ?_; rw [vCrit_apply]; linarith [mul_nonneg S.beta_pos.le hs.le]
    refine ⟨hv_le, ?_⟩
    rw [dBeta_of_le_vCrit hvc]
    field_simp [hs.ne']
    ring
  · push Not at hcut
    set rad := Real.sqrt (2 * S.beta * (S.dEll + S.vBar * sR S tY t - d))
    have hnn : 0 ≤ 2 * S.beta * (S.dEll + S.vBar * sR S tY t - d) := by
      have := S.beta_pos; linarith [mul_nonneg (by linarith : 0 ≤ 2 * S.beta) (sub_nonneg.mpr hd)]
    have hlt_sq : 2 * S.beta * (S.dEll + S.vBar * sR S tY t - d) < (S.beta * sR S tY t) ^ 2 := by
      have h1 : S.dEll + S.vBar * sR S tY t - d < (S.beta / 2) * (sR S tY t) ^ 2 := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by linarith [S.beta_pos] : 0 < 2 * S.beta)
      linarith
    have hrad_lt : rad < S.beta * sR S tY t := by
      rw [← Real.sqrt_sq (mul_nonneg S.beta_pos.le hs.le)]
      exact Real.sqrt_lt_sqrt hnn hlt_sq
    have hvc : vCrit S tY t ≤ S.vBar - rad := by rw [vCrit_apply]; linarith
    refine ⟨by linarith [Real.sqrt_nonneg (2 * S.beta * (S.dEll + S.vBar * sR S tY t - d))], ?_⟩
    rw [dBeta_eq_sub_sq_of_vCrit_le hvc, show S.vBar - (S.vBar - rad) = rad by ring,
      Real.sq_sqrt hnn]
    field_simp [S.beta_pos.ne']
    ring

theorem dBetaInv_mem_Icc {S : TrafficSignal} {tY t y₀ y₁ d : ℝ} (ht : t < tR S tY)
    (hy₀ : y₀ ≤ y₁) (hy₁ : y₁ ≤ S.vBar)
    (hlo : dBeta S tY y₀ t ≤ d) (hhi : d ≤ dBeta S tY y₁ t) :
    dBetaInv S tY t d ∈ Set.Icc y₀ y₁ := by
  have hs : 0 < sR S tY t := by rw [sR_apply]; linarith
  have hd_vBar : d ≤ S.dEll + S.vBar * sR S tY t := by
    have hv : S.vBar ∈ Set.Iic S.vBar := le_rfl
    have hy : y₁ ∈ Set.Iic S.vBar := hy₁
    have hmono := dBeta_monoOn_Iic ht.le hy hv hy₁
    have htop : dBeta S tY S.vBar t = S.dEll + S.vBar * sR S tY t := by
      rw [dBeta_eq_sub_sq_of_vCrit_le
        (by rw [vCrit_apply]; linarith [mul_nonneg S.beta_pos.le hs.le])]
      simp
    linarith
  obtain ⟨hv_le, hinv⟩ := dBeta_dBetaInv_eq ht hd_vBar
  have hy₀_le : y₀ ≤ S.vBar := hy₀.trans hy₁
  have hsm := dBeta_strictMonoOn_Iic ht
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have := hsm hv_le hy₀_le hlt
    linarith
  · by_contra hlt; push Not at hlt
    have := hsm hy₁ hv_le hlt
    linarith

end BoundaryInversions

/-! ### Two-Dimensional Cut-Cell Interpolants (`redCutCellInterp` & `yellowCutCellInterp`) -/

section CutCellInterpolants

private lemma linearCellInterp_mono {x₀ x₁ v₀ v₁ w₀ w₁ x : ℝ} (hx01 : x₀ < x₁)
    (hx : x ∈ Set.Icc x₀ x₁) (h0 : v₀ ≤ w₀) (h1 : v₁ ≤ w₁) :
    linearCellInterp x₀ x₁ v₀ v₁ x ≤ linearCellInterp x₀ x₁ w₀ w₁ x := by
  obtain ⟨hw0, hw1⟩ := linearCellInterp_weights_mem_Icc hx01 hx
  rw [linearCellInterp_apply, linearCellInterp_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 hw0) (mul_le_mul_of_nonneg_left h1 hw1)

private lemma linearCellInterp_nonneg {x₀ x₁ v₀ v₁ x : ℝ} (hx01 : x₀ < x₁)
    (hx : x ∈ Set.Icc x₀ x₁) (h0 : 0 ≤ v₀) (h1 : 0 ≤ v₁) :
    0 ≤ linearCellInterp x₀ x₁ v₀ v₁ x := by
  have heq : linearCellInterp x₀ x₁ 0 0 x = 0 := by rw [linearCellInterp_apply]; ring
  exact heq ▸ linearCellInterp_mono hx01 hx h0 h1

private lemma abs_linearCellInterp_sub_le {x₀ x₁ v₀ v₁ w₀ w₁ x C : ℝ} (hx01 : x₀ < x₁)
    (hx : x ∈ Set.Icc x₀ x₁) (h0 : |v₀ - w₀| ≤ C) (h1 : |v₁ - w₁| ≤ C) :
    |linearCellInterp x₀ x₁ v₀ v₁ x - linearCellInterp x₀ x₁ w₀ w₁ x| ≤ C := by
  obtain ⟨hw0, hw1⟩ := linearCellInterp_weights_mem_Icc hx01 hx
  rw [linearCellInterp_apply, linearCellInterp_apply]
  have hsub :
      ((1 - (x - x₀) / (x₁ - x₀)) * v₀ + (x - x₀) / (x₁ - x₀) * v₁) -
        ((1 - (x - x₀) / (x₁ - x₀)) * w₀ + (x - x₀) / (x₁ - x₀) * w₁) =
        (1 - (x - x₀) / (x₁ - x₀)) * (v₀ - w₀) + (x - x₀) / (x₁ - x₀) * (v₁ - w₁) := by ring
  rw [hsub]
  calc
    |(1 - (x - x₀) / (x₁ - x₀)) * (v₀ - w₀) + (x - x₀) / (x₁ - x₀) * (v₁ - w₁)|
      ≤ |(1 - (x - x₀) / (x₁ - x₀)) * (v₀ - w₀)| + |(x - x₀) / (x₁ - x₀) * (v₁ - w₁)| :=
        abs_add_le _ _
    _ = (1 - (x - x₀) / (x₁ - x₀)) * |v₀ - w₀| + (x - x₀) / (x₁ - x₀) * |v₁ - w₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ (1 - (x - x₀) / (x₁ - x₀)) * C + (x - x₀) / (x₁ - x₀) * C :=
        add_le_add (mul_le_mul_of_nonneg_left h0 hw0) (mul_le_mul_of_nonneg_left h1 hw1)
    _ = C := by ring

/-- Red-phase cell interpolant on `[x₀, x₁] × [y₀, y₁]` (`d ≥ dAlpha v`) using `bilinearCellInterp`
when uncut (`dAlpha S y₁ ≤ x₀`) and exact parabolic cut-cell interpolation with boundary profile `b`
along `d = dAlpha S v` when intersected, never accessing infeasible corners `x_c < dAlpha S y_c`.
-/
def redCutCellInterp (S : TrafficSignal) (x₀ x₁ y₀ y₁ U00 U10 U01 U11 : ℝ)
    (b : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if dAlpha S y₁ ≤ x₀ then
    bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
  else if x₁ ≤ dAlpha S y then
    b y
  else
    let rightVal :=
      if dAlpha S y₁ ≤ x₁ then linearCellInterp y₀ y₁ U10 U11 y
      else
        let yCut₁ := dAlphaInv S x₁
        if yCut₁ ≤ y₀ then b y else linearCellInterp y₀ yCut₁ U10 (b yCut₁) y
    if x₀ < dAlpha S y then
      linearCellInterp (dAlpha S y) x₁ (b y) rightVal x
    else
      let yCut₀ := dAlphaInv S x₀
      let leftVal :=
        if yCut₀ ≤ y₀ then b y₀ else linearCellInterp y₀ yCut₀ U00 (b yCut₀) y
      linearCellInterp x₀ x₁ leftVal rightVal x

lemma redCutCellInterp_def (S : TrafficSignal) (x₀ x₁ y₀ y₁ U00 U10 U01 U11 : ℝ)
    (b : ℝ → ℝ) (x y : ℝ) :
    redCutCellInterp S x₀ x₁ y₀ y₁ U00 U10 U01 U11 b x y =
      if dAlpha S y₁ ≤ x₀ then
        bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
      else if x₁ ≤ dAlpha S y then
        b y
      else
        let rightVal :=
          if dAlpha S y₁ ≤ x₁ then linearCellInterp y₀ y₁ U10 U11 y
          else
            let yCut₁ := dAlphaInv S x₁
            if yCut₁ ≤ y₀ then b y else linearCellInterp y₀ yCut₁ U10 (b yCut₁) y
        if x₀ < dAlpha S y then
          linearCellInterp (dAlpha S y) x₁ (b y) rightVal x
        else
          let yCut₀ := dAlphaInv S x₀
          let leftVal :=
            if yCut₀ ≤ y₀ then b y₀ else linearCellInterp y₀ yCut₀ U00 (b yCut₀) y
          linearCellInterp x₀ x₁ leftVal rightVal x := by
  rw [redCutCellInterp]

theorem redCutCellInterp_eq_bilinearCellInterp_of_uncut {S : TrafficSignal}
    {x₀ x₁ y₀ y₁ : ℝ} (huncut : dAlpha S y₁ ≤ x₀) (U00 U10 U01 U11 : ℝ) (b : ℝ → ℝ) (x y : ℝ) :
    redCutCellInterp S x₀ x₁ y₀ y₁ U00 U10 U01 U11 b x y =
      bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y := by
  rw [redCutCellInterp_def, ite_eq_left_iff.mpr fun h ↦ absurd huncut h]

theorem redCutCellInterp_on_dAlpha {S : TrafficSignal} {x₀ x₁ y₀ y₁ y : ℝ}
    (hy₀ : 0 ≤ y₀) (hy : y ∈ Set.Icc y₀ y₁)
    (hcut : x₀ < dAlpha S y₁) (hd : dAlpha S y ∈ Set.Icc x₀ x₁)
    (U00 U10 U01 U11 : ℝ) (b : ℝ → ℝ) :
    redCutCellInterp S x₀ x₁ y₀ y₁ U00 U10 U01 U11 b (dAlpha S y) y = b y := by
  rw [redCutCellInterp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcut)]
  by_cases hx1 : x₁ ≤ dAlpha S y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
  · push Not at hx1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1)]
    by_cases hx0 : x₀ < dAlpha S y
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, linearCellInterp_apply, sub_self, zero_div,
        sub_zero, one_mul, zero_mul, add_zero]
    · have heq : dAlpha S y = x₀ := le_antisymm (not_lt.mp hx0) hd.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
      dsimp only
      have hyCut₀ : dAlphaInv S x₀ = y := by
        rw [← heq, dAlphaInv_dAlpha_eq (hy₀.trans hy.1)]
      rw [heq, hyCut₀, linearCellInterp_apply, sub_self, zero_div, sub_zero, one_mul, zero_mul,
        add_zero]
      split_ifs with hy_le
      · rw [le_antisymm hy_le hy.1]
      · have hne : y - y₀ ≠ 0 := sub_ne_zero.mpr (lt_of_not_ge hy_le).ne'
        rw [linearCellInterp_apply, div_self hne]; ring

private theorem redCutCellInterp_rel {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {P : ℝ → ℝ → Prop}
    (hconv : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ a₁ a₂ b₁ b₂ : ℝ,
      P a₁ a₂ → P b₁ b₂ → P ((1 - w) * a₁ + w * b₁) ((1 - w) * a₂ + w * b₂))
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → P u00 v00) (h10 : dAlpha S y₀ ≤ x₁ → P u10 v10)
    (h01 : dAlpha S y₁ ≤ x₀ → P u01 v01) (h11 : dAlpha S y₁ ≤ x₁ → P u11 v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, P (b₁ v) (b₂ v)) :
    P (redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y)
      (redCutCellInterp S x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y) := by
  have hlin : ∀ {a b a1 a2 c1 c2 z : ℝ}, a < b → z ∈ Set.Icc a b →
      P a1 a2 → P c1 c2 → P (linearCellInterp a b a1 c1 z) (linearCellInterp a b a2 c2 z) := by
    intro a b a1 a2 c1 c2 z hab hz ha hc
    rw [linearCellInterp_apply, linearCellInterp_apply]
    exact hconv ((z - a) / (b - a))
      ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hz.2 a)⟩
      a1 a2 c1 c2 ha hc
  have hy_nn : 0 ≤ y := hy₀.trans hy.1
  have hy1_nn : 0 ≤ y₁ := hy₀.trans hy01.le
  rw [redCutCellInterp_def, redCutCellInterp_def]
  by_cases huncut : dAlpha S y₁ ≤ x₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huncut h,
      ite_eq_left_iff.mpr fun h ↦ absurd huncut h]
    have hda0 : dAlpha S y₀ ≤ x₀ := (dAlpha_mono hy₀ hy01.le).trans huncut
    rw [bilinearCellInterp_eq_linearCellInterp_y_x, bilinearCellInterp_eq_linearCellInterp_y_x]
    exact hlin hy01 hy (hlin hx01 hx (h00 hda0) (h10 (hda0.trans hx01.le)))
      (hlin hx01 hx (h01 huncut) (h11 (huncut.trans hx01.le)))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huncut,
      ite_eq_right_iff.mpr fun h ↦ absurd h huncut]
    by_cases hx1 : x₁ ≤ dAlpha S y
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
      exact hb y hy
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
      dsimp only
      have hx1_lt : dAlpha S y < x₁ := not_le.mp hx1
      have hda_y0_x1 : dAlpha S y₀ ≤ x₁ := (dAlpha_mono hy₀ hy.1).trans hx1_lt.le
      have hp_right :
          P (if dAlpha S y₁ ≤ x₁ then linearCellInterp y₀ y₁ u10 u11 y
              else if dAlphaInv S x₁ ≤ y₀ then b₁ y
              else linearCellInterp y₀ (dAlphaInv S x₁) u10 (b₁ (dAlphaInv S x₁)) y)
            (if dAlpha S y₁ ≤ x₁ then linearCellInterp y₀ y₁ v10 v11 y
              else if dAlphaInv S x₁ ≤ y₀ then b₂ y
              else linearCellInterp y₀ (dAlphaInv S x₁) v10 (b₂ (dAlphaInv S x₁)) y) := by
        by_cases h11_ok : dAlpha S y₁ ≤ x₁
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h11_ok h,
            ite_eq_left_iff.mpr fun h ↦ absurd h11_ok h]
          exact hlin hy01 hy (h10 hda_y0_x1) (h11 h11_ok)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h11_ok,
            ite_eq_right_iff.mpr fun h ↦ absurd h h11_ok]
          by_cases hyc1 : dAlphaInv S x₁ ≤ y₀
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyc1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd hyc1 h]
            exact hb y hy
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyc1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hyc1]
            have hy_lt : y₀ < dAlphaInv S x₁ := lt_of_not_ge hyc1
            have hyc1_mem : dAlphaInv S x₁ ∈ Set.Icc y₀ y₁ :=
              dAlphaInv_mem_Icc hy₀ hy1_nn hda_y0_x1 (not_le.mp h11_ok).le
            have hy_le : y ≤ dAlphaInv S x₁ :=
              (dAlphaInv_mem_Icc hy_nn hy1_nn hx1_lt.le (not_le.mp h11_ok).le).1
            exact hlin hy_lt ⟨hy.1, hy_le⟩ (h10 hda_y0_x1) (hb _ hyc1_mem)
      by_cases hx0 : x₀ < dAlpha S y
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        exact hlin hx1_lt ⟨hd, hx.2⟩ (hb y hy) hp_right
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        have hda_y_x0 : dAlpha S y ≤ x₀ := not_lt.mp hx0
        have hda_y0_x0 : dAlpha S y₀ ≤ x₀ := (dAlpha_mono hy₀ hy.1).trans hda_y_x0
        have hx0_lt_y1 : x₀ < dAlpha S y₁ := not_le.mp huncut
        have hyc0_mem : dAlphaInv S x₀ ∈ Set.Icc y₀ y₁ :=
          dAlphaInv_mem_Icc hy₀ hy1_nn hda_y0_x0 hx0_lt_y1.le
        have hp_left :
            P (if dAlphaInv S x₀ ≤ y₀ then b₁ y₀
                else linearCellInterp y₀ (dAlphaInv S x₀) u00 (b₁ (dAlphaInv S x₀)) y)
              (if dAlphaInv S x₀ ≤ y₀ then b₂ y₀
                else linearCellInterp y₀ (dAlphaInv S x₀) v00 (b₂ (dAlphaInv S x₀)) y) := by
          by_cases hyc0 : dAlphaInv S x₀ ≤ y₀
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyc0 h,
              ite_eq_left_iff.mpr fun h ↦ absurd hyc0 h]
            exact hb y₀ ⟨le_rfl, hy01.le⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyc0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hyc0]
            have hy0_lt : y₀ < dAlphaInv S x₀ := lt_of_not_ge hyc0
            have hy_le : y ≤ dAlphaInv S x₀ :=
              (dAlphaInv_mem_Icc hy_nn hy1_nn hda_y_x0 hx0_lt_y1.le).1
            exact hlin hy0_lt ⟨hy.1, hy_le⟩ (h00 hda_y0_x0) (hb _ hyc0_mem)
        exact hlin hx01 hx hp_left hp_right

theorem redCutCellInterp_congr_feasible {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → u00 = v00) (h10 : dAlpha S y₀ ≤ x₁ → u10 = v10)
    (h01 : dAlpha S y₁ ≤ x₀ → u01 = v01) (h11 : dAlpha S y₁ ≤ x₁ → u11 = v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, b₁ v = b₂ v) :
    redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y =
      redCutCellInterp S x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y :=
  redCutCellInterp_rel hx01 hy₀ hy01 hx hy hd
    (fun w _ a₁ a₂ b₁ b₂ ha hbb ↦ by rw [ha, hbb]) h00 h10 h01 h11 hb

theorem redCutCellInterp_mono {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → u00 ≤ v00) (h10 : dAlpha S y₀ ≤ x₁ → u10 ≤ v10)
    (h01 : dAlpha S y₁ ≤ x₀ → u01 ≤ v01) (h11 : dAlpha S y₁ ≤ x₁ → u11 ≤ v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, b₁ v ≤ b₂ v) :
    redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y ≤
      redCutCellInterp S x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y :=
  redCutCellInterp_rel hx01 hy₀ hy01 hx hy hd
    (fun _ hw _ _ _ _ ha hbb ↦
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left hbb hw.1))
    h00 h10 h01 h11 hb

theorem redCutCellInterp_nonneg {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {u00 u10 u01 u11 : ℝ} {b : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → 0 ≤ u00) (h10 : dAlpha S y₀ ≤ x₁ → 0 ≤ u10)
    (h01 : dAlpha S y₁ ≤ x₀ → 0 ≤ u01) (h11 : dAlpha S y₁ ≤ x₁ → 0 ≤ u11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, 0 ≤ b v) :
    0 ≤ redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b x y :=
  redCutCellInterp_rel (P := fun a _ ↦ 0 ≤ a)
    (v00 := u00) (v10 := u10) (v01 := u01) (v11 := u11) (b₂ := b)
    hx01 hy₀ hy01 hx hy hd
    (fun _ hw _ _ _ _ ha hbb ↦
      add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) ha) (mul_nonneg hw.1 hbb))
    h00 h10 h01 h11 hb

theorem le_redCutCellInterp {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y m : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {u00 u10 u01 u11 : ℝ} {b : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → m ≤ u00) (h10 : dAlpha S y₀ ≤ x₁ → m ≤ u10)
    (h01 : dAlpha S y₁ ≤ x₀ → m ≤ u01) (h11 : dAlpha S y₁ ≤ x₁ → m ≤ u11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, m ≤ b v) :
    m ≤ redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b x y :=
  redCutCellInterp_rel (P := fun a _ ↦ m ≤ a)
    (v00 := u00) (v10 := u10) (v01 := u01) (v11 := u11) (b₂ := b)
    hx01 hy₀ hy01 hx hy hd
    (fun w hw a₁ _ b₁ _ ha hbb ↦ by nlinarith [hw.1, hw.2])
    h00 h10 h01 h11 hb

theorem abs_redCutCellInterp_sub_le {S : TrafficSignal} {x₀ x₁ y₀ y₁ x y C : ℝ}
    (hx01 : x₀ < x₁) (hy₀ : 0 ≤ y₀) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : dAlpha S y ≤ x)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : dAlpha S y₀ ≤ x₀ → |u00 - v00| ≤ C) (h10 : dAlpha S y₀ ≤ x₁ → |u10 - v10| ≤ C)
    (h01 : dAlpha S y₁ ≤ x₀ → |u01 - v01| ≤ C) (h11 : dAlpha S y₁ ≤ x₁ → |u11 - v11| ≤ C)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, |b₁ v - b₂ v| ≤ C) :
    |redCutCellInterp S x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y -
        redCutCellInterp S x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y| ≤ C := by
  refine redCutCellInterp_rel (P := fun p q ↦ |p - q| ≤ C) hx01 hy₀ hy01 hx hy hd
    (fun w hw a₁ a₂ b₁ b₂ ha hbb ↦ ?_) h00 h10 h01 h11 hb
  have hsub : ((1 - w) * a₁ + w * b₁) - ((1 - w) * a₂ + w * b₂) =
      (1 - w) * (a₁ - a₂) + w * (b₁ - b₂) := by ring
  rw [hsub]
  calc |(1 - w) * (a₁ - a₂) + w * (b₁ - b₂)|
      ≤ |(1 - w) * (a₁ - a₂)| + |w * (b₁ - b₂)| := abs_add_le _ _
    _ = (1 - w) * |a₁ - a₂| + w * |b₁ - b₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
    _ ≤ (1 - w) * C + w * C := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left hbb hw.1)
    _ = C := by ring

/-! #### Grid-Level Red Cut-Cell Interpolant (`gridRedCutInterp`) -/

/-- Spatial cell index in `{0, ..., G.Nd - 1}` clamping the right boundary `d = G.gridPos G.Nd`
into the final grid cell `[G.gridPos (G.Nd - 1), G.gridPos G.Nd]`. -/
def SLGrid.cellIdxD {S : TrafficSignal} (G : SLGrid S) (d : ℝ) : ℕ :=
  min (Int.toNat (gridCellIndex G.dd (d - S.dStar))) (G.Nd - 1)

/-- Velocity cell index in `{0, ..., G.Nv - 1}` clamping `v = G.gridVel G.Nv` into the final
velocity cell `[G.gridVel (G.Nv - 1), G.gridVel G.Nv]`. -/
def SLGrid.cellIdxV {S : TrafficSignal} (G : SLGrid S) (v : ℝ) : ℕ :=
  min (Int.toNat (gridCellIndex G.dv v)) (G.Nv - 1)

lemma SLGrid.cellIdxD_def {S : TrafficSignal} (G : SLGrid S) (d : ℝ) :
    G.cellIdxD d = min (Int.toNat (gridCellIndex G.dd (d - S.dStar))) (G.Nd - 1) := by
  have _ := G; rw [SLGrid.cellIdxD]

lemma SLGrid.cellIdxV_def {S : TrafficSignal} (G : SLGrid S) (v : ℝ) :
    G.cellIdxV v = min (Int.toNat (gridCellIndex G.dv v)) (G.Nv - 1) := by
  have _ := G; rw [SLGrid.cellIdxV]

lemma SLGrid.cellIdxD_add_one_le {S : TrafficSignal} (G : SLGrid S) (d : ℝ) :
    G.cellIdxD d + 1 ≤ G.Nd := by
  have h1 : G.cellIdxD d ≤ G.Nd - 1 := min_le_right _ _
  have h2 := G.hNd
  omega

lemma SLGrid.cellIdxV_add_one_le {S : TrafficSignal} (G : SLGrid S) (v : ℝ) :
    G.cellIdxV v + 1 ≤ G.Nv := by
  have h1 : G.cellIdxV v ≤ G.Nv - 1 := min_le_right _ _
  have h2 := G.hNv
  omega

private lemma cellIdx_mem_Icc {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N) {z : ℝ}
    (hz : z ∈ Set.Icc 0 ((N : ℝ) * h)) :
    let idx := min (Int.toNat (gridCellIndex h z)) (N - 1)
    z ∈ Set.Icc ((idx : ℝ) * h) (((idx + 1 : ℕ) : ℝ) * h) := by
  intro idx
  set k : ℤ := gridCellIndex h z
  have hk_eq : k = Int.floor (z / h) := gridCellIndex_apply h z
  have hk_nn : 0 ≤ k := by rw [hk_eq]; exact Int.floor_nonneg.mpr (div_nonneg hz.1 hh.le)
  have hfl : (k : ℝ) ≤ z / h ∧ z / h < (k : ℝ) + 1 := by
    rw [hk_eq]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hk_le_z : (k : ℝ) * h ≤ z := (le_div_iff₀ hh).mp hfl.1
  have hz_lt_k1 : z < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hfl.2
  have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
  by_cases hlt : k.toNat < N
  · have hidx : idx = k.toNat := min_eq_left (Nat.le_sub_one_of_lt hlt)
    rw [hidx]
    refine ⟨?_, ?_⟩
    · rwa [hk_cast]
    · push_cast; rw [hk_cast]; exact hz_lt_k1.le
  · have hk_ge : (N : ℤ) ≤ k := by omega
    have hidx : idx = N - 1 := min_eq_right (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hN
    have hz_eq : z = (N : ℝ) * h := by
      have h1 : (N : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge) hh.le
      linarith [hz.2]
    rw [hidx, hz_eq, Nat.sub_add_cancel hN]
    exact ⟨by nlinarith [hN1, hh], le_rfl⟩

theorem SLGrid.gridPos_cellIdxD_mem {S : TrafficSignal} (G : SLGrid S) {d : ℝ}
    (hd : d ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) :
    d ∈ Set.Icc (G.gridPos (G.cellIdxD d)) (G.gridPos (G.cellIdxD d + 1)) := by
  have hd0 : d - S.dStar ∈ Set.Icc 0 ((G.Nd : ℝ) * G.dd) := by
    rw [SLGrid.gridPos_zero, SLGrid.gridPos_def] at hd
    exact ⟨sub_nonneg.mpr hd.1, by linarith [hd.2]⟩
  have hm := cellIdx_mem_Icc G.dd_pos G.hNd hd0
  rw [SLGrid.cellIdxD_def]
  rw [SLGrid.gridPos_def, SLGrid.gridPos_def]
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

theorem SLGrid.gridVel_cellIdxV_mem {S : TrafficSignal} (G : SLGrid S) {v : ℝ}
    (hv : v ∈ Set.Icc 0 S.vBar) :
    v ∈ Set.Icc (G.gridVel (G.cellIdxV v)) (G.gridVel (G.cellIdxV v + 1)) := by
  have hv0 : v ∈ Set.Icc 0 ((G.Nv : ℝ) * G.dv) := ⟨hv.1, by linarith [hv.2, G.Nv_mul_dv]⟩
  have hm := cellIdx_mem_Icc G.dv_pos G.hNv hv0
  rw [SLGrid.cellIdxV_def, SLGrid.gridVel_def, SLGrid.gridVel_def]
  exact hm

theorem SLGrid.gridPos_lt_succ {S : TrafficSignal} (G : SLGrid S) (i : ℕ) :
    G.gridPos i < G.gridPos (i + 1) := by
  simpa [Nat.succ_sub_one] using G.gridPos_prev_lt (Nat.succ_pos i)

/-- Grid-level red-phase cut-cell interpolant evaluating `redCutCellInterp` on the cell
`[d_{ic}, d_{ic + 1}] × [v_{jc}, v_{jc + 1}]` enclosing `(dCoord x, vCoord x)`. -/
def gridRedCutInterp {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) (b : ℝ → ℝ)
    (x : StateVec) : ℝ :=
  let ic := G.cellIdxD (dCoord x)
  let jc := G.cellIdxV (vCoord x)
  redCutCellInterp S (G.gridPos ic) (G.gridPos (ic + 1)) (G.gridVel jc) (G.gridVel (jc + 1))
    (U ic jc) (U (ic + 1) jc) (U ic (jc + 1)) (U (ic + 1) (jc + 1)) b (dCoord x) (vCoord x)

lemma gridRedCutInterp_def {S : TrafficSignal} (G : SLGrid S) (U : ℕ → ℕ → ℝ) (b : ℝ → ℝ)
    (x : StateVec) :
    gridRedCutInterp G U b x =
      let ic := G.cellIdxD (dCoord x)
      let jc := G.cellIdxV (vCoord x)
      redCutCellInterp S (G.gridPos ic) (G.gridPos (ic + 1)) (G.gridVel jc) (G.gridVel (jc + 1))
        (U ic jc) (U (ic + 1) jc) (U ic (jc + 1)) (U (ic + 1) (jc + 1))
        b (dCoord x) (vCoord x) := by
  rw [gridRedCutInterp]

private lemma linearGridInterp_eq_linearCellInterp_clamped {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hN : 0 < N) (f : ℤ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 ((N : ℝ) * h)) :
    let idx := min (Int.toNat (gridCellIndex h z)) (N - 1)
    linearGridInterp h (fun k ↦ f (min k (N : ℤ))) z =
      linearCellInterp ((idx : ℝ) * h) (((idx + 1 : ℕ) : ℝ) * h) (f idx) (f (idx + 1)) z := by
  intro idx
  set k : ℤ := gridCellIndex h z
  have hk_eq : k = Int.floor (z / h) := gridCellIndex_apply h z
  have hk_nn : 0 ≤ k := by rw [hk_eq]; exact Int.floor_nonneg.mpr (div_nonneg hz.1 hh.le)
  have hfl : (k : ℝ) ≤ z / h ∧ z / h < (k : ℝ) + 1 := by
    rw [hk_eq]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  by_cases hlt : k.toNat < N
  · have hidx : idx = k.toNat := min_eq_left (Nat.le_sub_one_of_lt hlt)
    have hk_cast : (idx : ℤ) = k := by rw [hidx]; exact Int.toNat_of_nonneg hk_nn
    have hk_r : (idx : ℝ) = (k : ℝ) := by exact_mod_cast hk_cast
    have hk_le_N : k ≤ (N : ℤ) := by omega
    have hk1_le_N : k + 1 ≤ (N : ℤ) := by omega
    rw [linearGridInterp_apply, linearCellInterp_apply, gridLocalCoord_apply]
    have hcoord : (z - (idx : ℝ) * h) / ((((idx + 1 : ℕ) : ℝ) * h) - (idx : ℝ) * h) =
        z / h - (k : ℝ) := by
      push_cast; rw [hk_r]; field_simp [hh.ne']; ring
    rw [hcoord, min_eq_left hk_le_N, min_eq_left hk1_le_N, ← hk_cast, Int.cast_natCast,
      show (gridCellIndex h z : ℝ) = (idx : ℝ) from hk_r.symm]
  · have hk_ge : (N : ℤ) ≤ k := by omega
    have hz_eq : z = (N : ℝ) * h := by
      have h1 : (N : ℝ) * h ≤ (k : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge) hh.le
      have h2 : (k : ℝ) * h ≤ z := (le_div_iff₀ hh).mp hfl.1
      linarith [hz.2]
    have hidx : idx = N - 1 := min_eq_right (by omega)
    have hk_eq_N : k = (N : ℤ) := by
      have h1 : k = Int.floor ((N : ℝ) * h / h) := by rw [hk_eq, hz_eq]
      rw [mul_div_cancel_right₀ _ hh.ne', Int.floor_natCast] at h1; exact h1
    have hloc0 : gridLocalCoord h z = 0 := by
      rw [gridLocalCoord_apply, hz_eq, mul_div_cancel_right₀ _ hh.ne', gridCellIndex_apply,
        mul_div_cancel_right₀ _ hh.ne', Int.floor_natCast, Int.cast_natCast, sub_self]
    have hidx1 : ((idx + 1 : ℕ) : ℝ) * h = z := by
      rw [hidx, Nat.sub_add_cancel hN, hz_eq]
    have hsub_ne : (((idx + 1 : ℕ) : ℝ) * h) - (idx : ℝ) * h ≠ 0 := by
      push_cast; linarith [hh]
    rw [linearGridInterp_apply, hloc0, min_eq_right hk_ge,
      min_eq_right (le_trans hk_ge (by omega)), linearCellInterp_apply, hidx1,
      div_self (by
        have : z - (idx : ℝ) * h = h := by
          rw [hz_eq, hidx]
          have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hN
          rw [hN1]; ring
        rw [← hidx1] at this; linarith [hh])]
    have hidx_succ : (idx : ℤ) + 1 = (N : ℤ) := by rw [hidx]; omega
    simp [hidx_succ]

theorem gridSpatialInterp_eq_bilinearCellInterp {S : TrafficSignal} (G : SLGrid S)
    (U : ℕ → ℕ → ℝ) {x : StateVec} (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd))
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) :
    let ic := G.cellIdxD (dCoord x)
    let jc := G.cellIdxV (vCoord x)
    gridSpatialInterp G U x =
      bilinearCellInterp (G.gridPos ic) (G.gridPos (ic + 1)) (G.gridVel jc) (G.gridVel (jc + 1))
        (U ic jc) (U (ic + 1) jc) (U ic (jc + 1)) (U (ic + 1) (jc + 1))
        (dCoord x) (vCoord x) := by
  intro ic jc
  rw [gridSpatialInterp_def, bilinearGridInterp_eq_linearGridInterp_y_x,
    bilinearCellInterp_eq_linearCellInterp_y_x]
  have hv0 : vCoord x ∈ Set.Icc 0 ((G.Nv : ℝ) * G.dv) := ⟨hv.1, by linarith [hv.2, G.Nv_mul_dv]⟩
  have hd0 : dCoord x - S.dStar ∈ Set.Icc 0 ((G.Nd : ℝ) * G.dd) := by
    rw [SLGrid.gridPos_zero, SLGrid.gridPos_def] at hd
    exact ⟨sub_nonneg.mpr hd.1, by linarith [hd.2]⟩
  have hjc_eq : jc = min (Int.toNat (gridCellIndex G.dv (vCoord x))) (G.Nv - 1) :=
    G.cellIdxV_def (vCoord x)
  have hic_eq : ic = min (Int.toNat (gridCellIndex G.dd (dCoord x - S.dStar))) (G.Nd - 1) :=
    G.cellIdxD_def (dCoord x)
  have htoNat_succ : ∀ n : ℕ, Int.toNat ((n : ℤ) + 1) = n + 1 := fun n ↦ by omega
  have hy_lin := linearGridInterp_eq_linearCellInterp_clamped G.dv_pos G.hNv
    (fun j ↦ linearGridInterp G.dd
      (fun i ↦ U (Int.toNat (min i (G.Nd : ℤ))) (Int.toNat j)) (dCoord x - S.dStar)) hv0
  dsimp only at hy_lin
  rw [← hjc_eq, Int.toNat_natCast, htoNat_succ jc] at hy_lin
  rw [hy_lin, ← G.gridVel_def jc, ← G.gridVel_def (jc + 1)]
  have hx0 := linearGridInterp_eq_linearCellInterp_clamped G.dd_pos G.hNd
    (fun i ↦ U (Int.toNat i) jc) hd0
  have hx1 := linearGridInterp_eq_linearCellInterp_clamped G.dd_pos G.hNd
    (fun i ↦ U (Int.toNat i) (jc + 1)) hd0
  dsimp only at hx0 hx1
  rw [← hic_eq, Int.toNat_natCast, htoNat_succ ic] at hx0 hx1
  have hsh0 : linearCellInterp ((ic : ℝ) * G.dd) (((ic + 1 : ℕ) : ℝ) * G.dd)
      (U ic jc) (U (ic + 1) jc) (dCoord x - S.dStar) =
      linearCellInterp (G.gridPos ic) (G.gridPos (ic + 1))
        (U ic jc) (U (ic + 1) jc) (dCoord x) := by
    simp only [linearCellInterp_apply, G.gridPos_def]
    congr 2 <;> ring
  have hsh1 : linearCellInterp ((ic : ℝ) * G.dd) (((ic + 1 : ℕ) : ℝ) * G.dd)
      (U ic (jc + 1)) (U (ic + 1) (jc + 1)) (dCoord x - S.dStar) =
      linearCellInterp (G.gridPos ic) (G.gridPos (ic + 1))
        (U ic (jc + 1)) (U (ic + 1) (jc + 1)) (dCoord x) := by
    simp only [linearCellInterp_apply, G.gridPos_def]
    congr 2 <;> ring
  rw [hx0, hx1, hsh0, hsh1]

theorem gridRedCutInterp_eq_gridSpatialInterp_of_uncut {S : TrafficSignal} (G : SLGrid S)
    (U : ℕ → ℕ → ℝ) (b : ℝ → ℝ) {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (huncut : dAlpha S (G.gridVel (G.cellIdxV (vCoord x) + 1)) ≤
      G.gridPos (G.cellIdxD (dCoord x))) :
    gridRedCutInterp G U b x = gridSpatialInterp G U x := by
  rw [gridRedCutInterp_def, redCutCellInterp_eq_bilinearCellInterp_of_uncut huncut,
    gridSpatialInterp_eq_bilinearCellInterp G U hd hv]

private lemma gridRedCutInterp_cell_facts {S : TrafficSignal} (G : SLGrid S) {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar) :
    let ic := G.cellIdxD (dCoord x); let jc := G.cellIdxV (vCoord x)
    G.gridPos ic < G.gridPos (ic + 1) ∧ 0 ≤ G.gridVel jc ∧ G.gridVel jc < G.gridVel (jc + 1) ∧
      dCoord x ∈ Set.Icc (G.gridPos ic) (G.gridPos (ic + 1)) ∧
      vCoord x ∈ Set.Icc (G.gridVel jc) (G.gridVel (jc + 1)) := by
  have hjc := G.cellIdxV_add_one_le (vCoord x)
  exact ⟨G.gridPos_lt_succ _, (G.gridVel_mem_Icc (by omega)).1, G.gridVel_lt_succ _,
    G.gridPos_cellIdxD_mem hd, G.gridVel_cellIdxV_mem hv⟩

private lemma gridVel_cell_mem_Icc {S : TrafficSignal} (G : SLGrid S) (v : ℝ) :
    Set.Icc (G.gridVel (G.cellIdxV v)) (G.gridVel (G.cellIdxV v + 1)) ⊆ Set.Icc 0 S.vBar := by
  have hjc := G.cellIdxV_add_one_le v
  exact fun _ hw ↦ ⟨(G.gridVel_mem_Icc (by omega)).1.trans hw.1,
    hw.2.trans (G.gridVel_mem_Icc hjc).2⟩

private lemma gridCell_corner_eval {S : TrafficSignal} (G : SLGrid S) (x : StateVec)
    {P : ℕ → ℕ → Prop} (hP : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → P i j) :
    let ic := G.cellIdxD (dCoord x); let jc := G.cellIdxV (vCoord x)
    (dAlpha S (G.gridVel jc) ≤ G.gridPos ic → P ic jc) ∧
    (dAlpha S (G.gridVel jc) ≤ G.gridPos (ic + 1) → P (ic + 1) jc) ∧
    (dAlpha S (G.gridVel (jc + 1)) ≤ G.gridPos ic → P ic (jc + 1)) ∧
    (dAlpha S (G.gridVel (jc + 1)) ≤ G.gridPos (ic + 1) → P (ic + 1) (jc + 1)) := by
  have hic := G.cellIdxD_add_one_le (dCoord x); have hjc := G.cellIdxV_add_one_le (vCoord x)
  exact ⟨hP _ (by omega) _ (by omega), hP _ hic _ (by omega),
    hP _ (by omega) _ hjc, hP _ hic _ hjc⟩

theorem gridRedCutInterp_congr_feasible {S : TrafficSignal} (G : SLGrid S) {U V : ℕ → ℕ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {x : StateVec} (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd))
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) (hfeas : dAlpha S (vCoord x) ≤ dCoord x)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → U i j = V i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, b₁ v = b₂ v) :
    gridRedCutInterp G U b₁ x = gridRedCutInterp G V b₂ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridRedCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridCell_corner_eval G x hUV
  rw [gridRedCutInterp_def, gridRedCutInterp_def]
  exact redCutCellInterp_congr_feasible h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem gridRedCutInterp_mono {S : TrafficSignal} (G : SLGrid S) {U V : ℕ → ℕ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {x : StateVec} (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd))
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) (hfeas : dAlpha S (vCoord x) ≤ dCoord x)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → U i j ≤ V i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, b₁ v ≤ b₂ v) :
    gridRedCutInterp G U b₁ x ≤ gridRedCutInterp G V b₂ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridRedCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridCell_corner_eval G x hUV
  rw [gridRedCutInterp_def, gridRedCutInterp_def]
  exact redCutCellInterp_mono h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem le_gridRedCutInterp {S : TrafficSignal} (G : SLGrid S) {U : ℕ → ℕ → ℝ}
    {b : ℝ → ℝ} {x : StateVec} {m : ℝ} (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd))
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) (hfeas : dAlpha S (vCoord x) ≤ dCoord x)
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → m ≤ U i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, m ≤ b v) :
    m ≤ gridRedCutInterp G U b x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridRedCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridCell_corner_eval G x hU
  rw [gridRedCutInterp_def]
  exact le_redCutCellInterp h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem gridRedCutInterp_nonneg {S : TrafficSignal} (G : SLGrid S) {U : ℕ → ℕ → ℝ}
    {b : ℝ → ℝ} {x : StateVec} (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd))
    (hv : vCoord x ∈ Set.Icc 0 S.vBar) (hfeas : dAlpha S (vCoord x) ≤ dCoord x)
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → 0 ≤ U i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, 0 ≤ b v) :
    0 ≤ gridRedCutInterp G U b x :=
  le_gridRedCutInterp G hd hv hfeas hU hb

theorem abs_gridRedCutInterp_sub_le {S : TrafficSignal} (G : SLGrid S) {U V : ℕ → ℕ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {x : StateVec} {C : ℝ}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dAlpha S (vCoord x) ≤ dCoord x)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, dAlpha S (G.gridVel j) ≤ G.gridPos i → |U i j - V i j| ≤ C)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, |b₁ v - b₂ v| ≤ C) :
    |gridRedCutInterp G U b₁ x - gridRedCutInterp G V b₂ x| ≤ C := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridRedCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridCell_corner_eval G x hUV
  rw [gridRedCutInterp_def, gridRedCutInterp_def]
  exact abs_redCutCellInterp_sub_le h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

/-! #### Yellow-Phase Cut-Cell Interpolant (`yellowCutCellInterp` & `gridYellowCutInterp`) -/

/-- Yellow-phase Pass-2 cut-cell interpolant on `[x₀, x₁] × [y₀, y₁]` (`d ≤ dBeta v t`) using
`bilinearCellInterp` when uncut (`x₁ ≤ dBeta S tY y₀ t`) and exact cut-cell boundary interpolation
with `b` along `d = dBeta S tY v t` when intersected (`t < tR`), or vertical cut at `S.dEll` when
`t = tR S tY`, never accessing infeasible corners `dBeta S tY y_c t < x_c`. -/
def yellowCutCellInterp (S : TrafficSignal) (tY t x₀ x₁ y₀ y₁ U00 U10 U01 U11 : ℝ)
    (b : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if tR S tY ≤ t then
    if x₁ ≤ S.dEll then
      bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
    else if S.dEll ≤ x₀ then
      b y
    else
      linearCellInterp x₀ S.dEll (linearCellInterp y₀ y₁ U00 U01 y) (b y) x
  else if x₁ ≤ dBeta S tY y₀ t then
    bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
  else if dBeta S tY y t ≤ x₀ then
    b y
  else
    let leftVal :=
      if x₀ ≤ dBeta S tY y₀ t then linearCellInterp y₀ y₁ U00 U01 y
      else
        let yCut₀ := dBetaInv S tY t x₀
        if y₁ ≤ yCut₀ then b y else linearCellInterp yCut₀ y₁ (b yCut₀) U01 y
    if dBeta S tY y t < x₁ then
      linearCellInterp x₀ (dBeta S tY y t) leftVal (b y) x
    else
      let yCut₁ := dBetaInv S tY t x₁
      let rightVal :=
        if y₁ ≤ yCut₁ then b y₁ else linearCellInterp yCut₁ y₁ (b yCut₁) U11 y
      linearCellInterp x₀ x₁ leftVal rightVal x

lemma yellowCutCellInterp_def (S : TrafficSignal) (tY t x₀ x₁ y₀ y₁ U00 U10 U01 U11 : ℝ)
    (b : ℝ → ℝ) (x y : ℝ) :
    yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ U00 U10 U01 U11 b x y =
      if tR S tY ≤ t then
        if x₁ ≤ S.dEll then
          bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
        else if S.dEll ≤ x₀ then
          b y
        else
          linearCellInterp x₀ S.dEll (linearCellInterp y₀ y₁ U00 U01 y) (b y) x
      else if x₁ ≤ dBeta S tY y₀ t then
        bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y
      else if dBeta S tY y t ≤ x₀ then
        b y
      else
        let leftVal :=
          if x₀ ≤ dBeta S tY y₀ t then linearCellInterp y₀ y₁ U00 U01 y
          else
            let yCut₀ := dBetaInv S tY t x₀
            if y₁ ≤ yCut₀ then b y else linearCellInterp yCut₀ y₁ (b yCut₀) U01 y
        if dBeta S tY y t < x₁ then
          linearCellInterp x₀ (dBeta S tY y t) leftVal (b y) x
        else
          let yCut₁ := dBetaInv S tY t x₁
          let rightVal :=
            if y₁ ≤ yCut₁ then b y₁ else linearCellInterp yCut₁ y₁ (b yCut₁) U11 y
          linearCellInterp x₀ x₁ leftVal rightVal x := by
  rw [yellowCutCellInterp]

theorem yellowCutCellInterp_eq_bilinearCellInterp_of_uncut {S : TrafficSignal}
    {tY t x₀ x₁ y₀ y₁ : ℝ} (ht : t ≤ tR S tY) (hy₀ : y₀ ≤ S.vBar)
    (huncut : x₁ ≤ dBeta S tY y₀ t) (U00 U10 U01 U11 : ℝ) (b : ℝ → ℝ) (x y : ℝ) :
    yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ U00 U10 U01 U11 b x y =
      bilinearCellInterp x₀ x₁ y₀ y₁ U00 U10 U01 U11 x y := by
  rw [yellowCutCellInterp_def]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    rw [dBeta_tR tY hy₀] at huncut
    rw [ite_eq_left_iff.mpr fun h ↦ absurd huncut h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd huncut h]

theorem yellowCutCellInterp_on_dBeta {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ y : ℝ}
    (ht : t ≤ tR S tY) (hy01 : y₀ < y₁) (hy : y ∈ Set.Icc y₀ y₁) (hy₁ : y₁ ≤ S.vBar)
    (hcut : dBeta S tY y₀ t < x₁) (hd : dBeta S tY y t ∈ Set.Icc x₀ x₁)
    (U00 U10 U01 U11 : ℝ) (b : ℝ → ℝ) :
    yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ U00 U10 U01 U11 b (dBeta S tY y t) y = b y := by
  rw [yellowCutCellInterp_def]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hy_le : y ≤ S.vBar := hy.2.trans hy₁
    rw [dBeta_tR tY hy_le] at hd ⊢
    rw [dBeta_tR tY (hy01.le.trans hy₁)] at hcut
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcut)]
    by_cases hx0 : S.dEll ≤ x₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    · have hne : S.dEll - x₀ ≠ 0 := sub_ne_zero.mpr (lt_of_not_ge hx0).ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0, linearCellInterp_apply, div_self hne]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcut)]
    by_cases hx0 : dBeta S tY y t ≤ x₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    · push Not at hx0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0)]
      dsimp only
      by_cases hx1 : dBeta S tY y t < x₁
      · have hne : dBeta S tY y t - x₀ ≠ 0 := sub_ne_zero.mpr hx0.ne'
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, linearCellInterp_apply, div_self hne]; ring
      · have heq : dBeta S tY y t = x₁ := le_antisymm hd.2 (not_lt.mp hx1)
        have hx01 : x₀ < x₁ := heq ▸ hx0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
        have hyCut₁ : dBetaInv S tY t x₁ = y := by
          have hd_vBar : x₁ ≤ S.dEll + S.vBar * sR S tY t := by
            have hs : 0 < sR S tY t := by rw [sR_apply]; linarith
            have htop : dBeta S tY S.vBar t = S.dEll + S.vBar * sR S tY t := by
              rw [dBeta_eq_sub_sq_of_vCrit_le
                (by rw [vCrit_apply]; linarith [mul_nonneg S.beta_pos.le hs.le])]; simp
            exact heq.symm.trans_le ((dBeta_monoOn_Iic ht (hy.2.trans hy₁) le_rfl
              (hy.2.trans hy₁)).trans_eq htop)
          obtain ⟨hv_le, hinv⟩ := dBeta_dBetaInv_eq hlt hd_vBar
          exact (dBeta_strictMonoOn_Iic hlt).injOn hv_le (hy.2.trans hy₁) (hinv.trans heq.symm)
        have hne_x : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
        rw [heq, hyCut₁, linearCellInterp_apply, div_self hne_x, sub_self, zero_mul, zero_add,
          one_mul]
        split_ifs with hy_le
        · rw [le_antisymm hy_le hy.2]
        · rw [linearCellInterp_apply, sub_self, zero_div]; ring

private theorem yellowCutCellInterp_rel {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {P : ℝ → ℝ → Prop}
    (hconv : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ a₁ a₂ b₁ b₂ : ℝ,
      P a₁ a₂ → P b₁ b₂ → P ((1 - w) * a₁ + w * b₁) ((1 - w) * a₂ + w * b₂))
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → P u00 v00) (h10 : x₁ ≤ dBeta S tY y₀ t → P u10 v10)
    (h01 : x₀ ≤ dBeta S tY y₁ t → P u01 v01) (h11 : x₁ ≤ dBeta S tY y₁ t → P u11 v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, P (b₁ v) (b₂ v)) :
    P (yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y)
      (yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y) := by
  have hlin : ∀ {a b a1 a2 c1 c2 z : ℝ}, a < b → z ∈ Set.Icc a b →
      P a1 a2 → P c1 c2 → P (linearCellInterp a b a1 c1 z) (linearCellInterp a b a2 c2 z) := by
    intro a b a1 a2 c1 c2 z hab hz ha hc
    rw [linearCellInterp_apply, linearCellInterp_apply]
    exact hconv ((z - a) / (b - a))
      ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hz.2 a)⟩
      a1 a2 c1 c2 ha hc
  rw [yellowCutCellInterp_def, yellowCutCellInterp_def]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hd0 : dBeta S tY y₀ (tR S tY) = S.dEll := dBeta_tR tY (hy01.le.trans hy₁)
    have hd1 : dBeta S tY y₁ (tR S tY) = S.dEll := dBeta_tR tY hy₁
    have hdy : dBeta S tY y (tR S tY) = S.dEll := dBeta_tR tY (hy.2.trans hy₁)
    rw [hdy] at hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    by_cases hx1 : x₁ ≤ S.dEll
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
      rw [bilinearCellInterp_eq_linearCellInterp_y_x, bilinearCellInterp_eq_linearCellInterp_y_x]
      exact hlin hy01 hy
        (hlin hx01 hx (h00 (hd0 ▸ (hx01.le.trans hx1))) (h10 (hd0 ▸ hx1)))
        (hlin hx01 hx (h01 (hd1 ▸ (hx01.le.trans hx1))) (h11 (hd1 ▸ hx1)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
      by_cases hx0 : S.dEll ≤ x₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        exact hb y hy
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        have hx0_lt : x₀ < S.dEll := not_le.mp hx0
        have hp_left := hlin hy01 hy (h00 (hd0 ▸ hx0_lt.le)) (h01 (hd1 ▸ hx0_lt.le))
        exact hlin hx0_lt ⟨hx.1, hd⟩ hp_left (hb y hy)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    by_cases huncut : x₁ ≤ dBeta S tY y₀ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huncut h,
        ite_eq_left_iff.mpr fun h ↦ absurd huncut h]
      have hdb1 : x₁ ≤ dBeta S tY y₁ t :=
        huncut.trans (dBeta_monoOn_Iic ht (hy01.le.trans hy₁) hy₁ hy01.le)
      rw [bilinearCellInterp_eq_linearCellInterp_y_x, bilinearCellInterp_eq_linearCellInterp_y_x]
      exact hlin hy01 hy
        (hlin hx01 hx (h00 (hx01.le.trans huncut)) (h10 huncut))
        (hlin hx01 hx (h01 (hx01.le.trans hdb1)) (h11 hdb1))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huncut,
        ite_eq_right_iff.mpr fun h ↦ absurd h huncut]
      by_cases hx0 : dBeta S tY y t ≤ x₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        exact hb y hy
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        dsimp only
        have hx0_lt : x₀ < dBeta S tY y t := not_le.mp hx0
        have hdb_y_y1 : dBeta S tY y t ≤ dBeta S tY y₁ t :=
          dBeta_monoOn_Iic ht (hy.2.trans hy₁) hy₁ hy.2
        have hx0_le_y1 : x₀ ≤ dBeta S tY y₁ t := hx0_lt.le.trans hdb_y_y1
        have hp_left :
            P (if x₀ ≤ dBeta S tY y₀ t then linearCellInterp y₀ y₁ u00 u01 y
                else if y₁ ≤ dBetaInv S tY t x₀ then b₁ y
                else linearCellInterp (dBetaInv S tY t x₀) y₁ (b₁ (dBetaInv S tY t x₀)) u01 y)
              (if x₀ ≤ dBeta S tY y₀ t then linearCellInterp y₀ y₁ v00 v01 y
                else if y₁ ≤ dBetaInv S tY t x₀ then b₂ y
                else linearCellInterp (dBetaInv S tY t x₀) y₁ (b₂ (dBetaInv S tY t x₀)) v01 y) := by
          by_cases h00_ok : x₀ ≤ dBeta S tY y₀ t
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h00_ok h,
              ite_eq_left_iff.mpr fun h ↦ absurd h00_ok h]
            exact hlin hy01 hy (h00 h00_ok) (h01 hx0_le_y1)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h00_ok,
              ite_eq_right_iff.mpr fun h ↦ absurd h h00_ok]
            by_cases hyc0 : y₁ ≤ dBetaInv S tY t x₀
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyc0 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hyc0 h]
              exact hb y hy
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyc0,
                ite_eq_right_iff.mpr fun h ↦ absurd h hyc0]
              have hy_lt1 : dBetaInv S tY t x₀ < y₁ := lt_of_not_ge hyc0
              have hyc0_mem : dBetaInv S tY t x₀ ∈ Set.Icc y₀ y₁ :=
                dBetaInv_mem_Icc hlt hy01.le hy₁ (not_le.mp h00_ok).le hx0_le_y1
              have hyc0_le_y : dBetaInv S tY t x₀ ≤ y :=
                (dBetaInv_mem_Icc hlt hy.1 (hy.2.trans hy₁) (not_le.mp h00_ok).le hx0_lt.le).2
              exact hlin hy_lt1 ⟨hyc0_le_y, hy.2⟩ (hb _ hyc0_mem) (h01 hx0_le_y1)
        by_cases hx1 : dBeta S tY y t < x₁
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          exact hlin hx0_lt ⟨hx.1, hd⟩ hp_left (hb y hy)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
          have hx1_le : x₁ ≤ dBeta S tY y t := not_lt.mp hx1
          have hx1_le_y1 : x₁ ≤ dBeta S tY y₁ t := hx1_le.trans hdb_y_y1
          have hdb_y0_x1 : dBeta S tY y₀ t < x₁ := not_le.mp huncut
          have hyc1_mem : dBetaInv S tY t x₁ ∈ Set.Icc y₀ y₁ :=
            dBetaInv_mem_Icc hlt hy01.le hy₁ hdb_y0_x1.le hx1_le_y1
          have hp_right :
              P (if y₁ ≤ dBetaInv S tY t x₁ then b₁ y₁
                  else linearCellInterp (dBetaInv S tY t x₁) y₁ (b₁ (dBetaInv S tY t x₁)) u11 y)
                (if y₁ ≤ dBetaInv S tY t x₁ then b₂ y₁
                  else
                    linearCellInterp (dBetaInv S tY t x₁) y₁ (b₂ (dBetaInv S tY t x₁)) v11 y) := by
            by_cases hyc1 : y₁ ≤ dBetaInv S tY t x₁
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyc1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hyc1 h]
              exact hb y₁ ⟨hy01.le, le_rfl⟩
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyc1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hyc1]
              have hyc1_lt : dBetaInv S tY t x₁ < y₁ := lt_of_not_ge hyc1
              have hyc1_le_y : dBetaInv S tY t x₁ ≤ y :=
                (dBetaInv_mem_Icc hlt hy.1 (hy.2.trans hy₁) hdb_y0_x1.le hx1_le).2
              exact hlin hyc1_lt ⟨hyc1_le_y, hy.2⟩ (hb _ hyc1_mem) (h11 hx1_le_y1)
          exact hlin hx01 hx hp_left hp_right

theorem yellowCutCellInterp_congr_feasible {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → u00 = v00) (h10 : x₁ ≤ dBeta S tY y₀ t → u10 = v10)
    (h01 : x₀ ≤ dBeta S tY y₁ t → u01 = v01) (h11 : x₁ ≤ dBeta S tY y₁ t → u11 = v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, b₁ v = b₂ v) :
    yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y =
      yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y :=
  yellowCutCellInterp_rel ht hx01 hy01 hy₁ hx hy hd
    (fun _ _ _ _ _ _ ha hbb ↦ by rw [ha, hbb]) h00 h10 h01 h11 hb

theorem yellowCutCellInterp_mono {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → u00 ≤ v00) (h10 : x₁ ≤ dBeta S tY y₀ t → u10 ≤ v10)
    (h01 : x₀ ≤ dBeta S tY y₁ t → u01 ≤ v01) (h11 : x₁ ≤ dBeta S tY y₁ t → u11 ≤ v11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, b₁ v ≤ b₂ v) :
    yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y ≤
      yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y :=
  yellowCutCellInterp_rel ht hx01 hy01 hy₁ hx hy hd
    (fun _ hw _ _ _ _ ha hbb ↦
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left hbb hw.1))
    h00 h10 h01 h11 hb

theorem yellowCutCellInterp_nonneg {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {u00 u10 u01 u11 : ℝ} {b : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → 0 ≤ u00) (h10 : x₁ ≤ dBeta S tY y₀ t → 0 ≤ u10)
    (h01 : x₀ ≤ dBeta S tY y₁ t → 0 ≤ u01) (h11 : x₁ ≤ dBeta S tY y₁ t → 0 ≤ u11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, 0 ≤ b v) :
    0 ≤ yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b x y :=
  yellowCutCellInterp_rel (P := fun a _ ↦ 0 ≤ a)
    (v00 := u00) (v10 := u10) (v01 := u01) (v11 := u11) (b₂ := b) ht hx01 hy01 hy₁ hx hy hd
    (fun _ hw _ _ _ _ ha hbb ↦
      add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) ha) (mul_nonneg hw.1 hbb))
    h00 h10 h01 h11 hb

theorem le_yellowCutCellInterp {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y m : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {u00 u10 u01 u11 : ℝ} {b : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → m ≤ u00) (h10 : x₁ ≤ dBeta S tY y₀ t → m ≤ u10)
    (h01 : x₀ ≤ dBeta S tY y₁ t → m ≤ u01) (h11 : x₁ ≤ dBeta S tY y₁ t → m ≤ u11)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, m ≤ b v) :
    m ≤ yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b x y :=
  yellowCutCellInterp_rel (P := fun a _ ↦ m ≤ a)
    (v00 := u00) (v10 := u10) (v01 := u01) (v11 := u11) (b₂ := b) ht hx01 hy01 hy₁ hx hy hd
    (fun w hw a₁ _ b₁ _ ha hbb ↦ by nlinarith [hw.1, hw.2])
    h00 h10 h01 h11 hb

theorem abs_yellowCutCellInterp_sub_le {S : TrafficSignal} {tY t x₀ x₁ y₀ y₁ x y C : ℝ}
    (ht : t ≤ tR S tY) (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hy₁ : y₁ ≤ S.vBar)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hd : x ≤ dBeta S tY y t)
    {u00 u10 u01 u11 v00 v10 v01 v11 : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h00 : x₀ ≤ dBeta S tY y₀ t → |u00 - v00| ≤ C) (h10 : x₁ ≤ dBeta S tY y₀ t → |u10 - v10| ≤ C)
    (h01 : x₀ ≤ dBeta S tY y₁ t → |u01 - v01| ≤ C) (h11 : x₁ ≤ dBeta S tY y₁ t → |u11 - v11| ≤ C)
    (hb : ∀ v ∈ Set.Icc y₀ y₁, |b₁ v - b₂ v| ≤ C) :
    |yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ u00 u10 u01 u11 b₁ x y -
        yellowCutCellInterp S tY t x₀ x₁ y₀ y₁ v00 v10 v01 v11 b₂ x y| ≤ C := by
  refine yellowCutCellInterp_rel (P := fun p q ↦ |p - q| ≤ C) ht hx01 hy01 hy₁ hx hy hd
    (fun w hw a₁ a₂ b₁ b₂ ha hbb ↦ ?_) h00 h10 h01 h11 hb
  have hsub : ((1 - w) * a₁ + w * b₁) - ((1 - w) * a₂ + w * b₂) =
      (1 - w) * (a₁ - a₂) + w * (b₁ - b₂) := by ring
  rw [hsub]
  calc |(1 - w) * (a₁ - a₂) + w * (b₁ - b₂)|
      ≤ |(1 - w) * (a₁ - a₂)| + |w * (b₁ - b₂)| := abs_add_le _ _
    _ = (1 - w) * |a₁ - a₂| + w * |b₁ - b₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
    _ ≤ (1 - w) * C + w * C := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left hbb hw.1)
    _ = C := by ring

/-- Grid-level yellow-phase Pass-2 cut-cell interpolant evaluating `yellowCutCellInterp` on the
cell `[d_{ic}, d_{ic + 1}] × [v_{jc}, v_{jc + 1}]` enclosing `(dCoord x, vCoord x)`. -/
def gridYellowCutInterp {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ) (U : ℕ → ℕ → ℝ)
    (b : ℝ → ℝ) (x : StateVec) : ℝ :=
  let ic := G.cellIdxD (dCoord x)
  let jc := G.cellIdxV (vCoord x)
  yellowCutCellInterp S tY t (G.gridPos ic) (G.gridPos (ic + 1))
    (G.gridVel jc) (G.gridVel (jc + 1))
    (U ic jc) (U (ic + 1) jc) (U ic (jc + 1)) (U (ic + 1) (jc + 1)) b (dCoord x) (vCoord x)

lemma gridYellowCutInterp_def {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ) (U : ℕ → ℕ → ℝ)
    (b : ℝ → ℝ) (x : StateVec) :
    gridYellowCutInterp G tY t U b x =
      let ic := G.cellIdxD (dCoord x)
      let jc := G.cellIdxV (vCoord x)
      yellowCutCellInterp S tY t (G.gridPos ic) (G.gridPos (ic + 1))
        (G.gridVel jc) (G.gridVel (jc + 1))
        (U ic jc) (U (ic + 1) jc) (U ic (jc + 1)) (U (ic + 1) (jc + 1))
        b (dCoord x) (vCoord x) := by
  rw [gridYellowCutInterp]

theorem gridYellowCutInterp_eq_gridSpatialInterp_of_uncut {S : TrafficSignal} (G : SLGrid S)
    {tY t : ℝ} (ht : t ≤ tR S tY) (U : ℕ → ℕ → ℝ) (b : ℝ → ℝ) {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (huncut : G.gridPos (G.cellIdxD (dCoord x) + 1) ≤
      dBeta S tY (G.gridVel (G.cellIdxV (vCoord x))) t) :
    gridYellowCutInterp G tY t U b x = gridSpatialInterp G U x := by
  let jc := G.cellIdxV (vCoord x)
  have hjc_le : jc ≤ G.Nv := (Nat.le_succ jc).trans (G.cellIdxV_add_one_le (vCoord x))
  rw [gridYellowCutInterp_def,
    yellowCutCellInterp_eq_bilinearCellInterp_of_uncut ht (G.gridVel_mem_Icc hjc_le).2 huncut,
    gridSpatialInterp_eq_bilinearCellInterp G U hd hv]

private lemma gridYellowCutInterp_cell_facts {S : TrafficSignal} (G : SLGrid S) {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar) :
    let ic := G.cellIdxD (dCoord x); let jc := G.cellIdxV (vCoord x)
    G.gridPos ic < G.gridPos (ic + 1) ∧ G.gridVel jc < G.gridVel (jc + 1) ∧
      G.gridVel (jc + 1) ≤ S.vBar ∧ dCoord x ∈ Set.Icc (G.gridPos ic) (G.gridPos (ic + 1)) ∧
      vCoord x ∈ Set.Icc (G.gridVel jc) (G.gridVel (jc + 1)) := by
  have hjc := G.cellIdxV_add_one_le (vCoord x)
  exact ⟨G.gridPos_lt_succ _, G.gridVel_lt_succ _, (G.gridVel_mem_Icc hjc).2,
    G.gridPos_cellIdxD_mem hd, G.gridVel_cellIdxV_mem hv⟩

private lemma gridYellowCell_corner_eval {S : TrafficSignal} (G : SLGrid S) (tY t : ℝ)
    (x : StateVec) {P : ℕ → ℕ → Prop}
    (hP : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → P i j) :
    let ic := G.cellIdxD (dCoord x); let jc := G.cellIdxV (vCoord x)
    (G.gridPos ic ≤ dBeta S tY (G.gridVel jc) t → P ic jc) ∧
    (G.gridPos (ic + 1) ≤ dBeta S tY (G.gridVel jc) t → P (ic + 1) jc) ∧
    (G.gridPos ic ≤ dBeta S tY (G.gridVel (jc + 1)) t → P ic (jc + 1)) ∧
    (G.gridPos (ic + 1) ≤ dBeta S tY (G.gridVel (jc + 1)) t → P (ic + 1) (jc + 1)) := by
  have hic := G.cellIdxD_add_one_le (dCoord x); have hjc := G.cellIdxV_add_one_le (vCoord x)
  exact ⟨hP _ (by omega) _ (by omega), hP _ hic _ (by omega),
    hP _ (by omega) _ hjc, hP _ hic _ hjc⟩

theorem gridYellowCutInterp_congr_feasible {S : TrafficSignal} (G : SLGrid S) {tY t : ℝ}
    (ht : t ≤ tR S tY) {U V : ℕ → ℕ → ℝ} {b₁ b₂ : ℝ → ℝ} {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dCoord x ≤ dBeta S tY (vCoord x) t)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → U i j = V i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, b₁ v = b₂ v) :
    gridYellowCutInterp G tY t U b₁ x = gridYellowCutInterp G tY t V b₂ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridYellowCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridYellowCell_corner_eval G tY t x hUV
  rw [gridYellowCutInterp_def, gridYellowCutInterp_def]
  exact yellowCutCellInterp_congr_feasible ht h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem gridYellowCutInterp_mono {S : TrafficSignal} (G : SLGrid S) {tY t : ℝ}
    (ht : t ≤ tR S tY) {U V : ℕ → ℕ → ℝ} {b₁ b₂ : ℝ → ℝ} {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dCoord x ≤ dBeta S tY (vCoord x) t)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → U i j ≤ V i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, b₁ v ≤ b₂ v) :
    gridYellowCutInterp G tY t U b₁ x ≤ gridYellowCutInterp G tY t V b₂ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridYellowCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridYellowCell_corner_eval G tY t x hUV
  rw [gridYellowCutInterp_def, gridYellowCutInterp_def]
  exact yellowCutCellInterp_mono ht h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem le_gridYellowCutInterp {S : TrafficSignal} (G : SLGrid S) {tY t : ℝ}
    (ht : t ≤ tR S tY) {U : ℕ → ℕ → ℝ} {b : ℝ → ℝ} {x : StateVec} {m : ℝ}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dCoord x ≤ dBeta S tY (vCoord x) t)
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → m ≤ U i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, m ≤ b v) :
    m ≤ gridYellowCutInterp G tY t U b x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridYellowCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridYellowCell_corner_eval G tY t x hU
  rw [gridYellowCutInterp_def]
  exact le_yellowCutCellInterp ht h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

theorem gridYellowCutInterp_nonneg {S : TrafficSignal} (G : SLGrid S) {tY t : ℝ}
    (ht : t ≤ tR S tY) {U : ℕ → ℕ → ℝ} {b : ℝ → ℝ} {x : StateVec}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dCoord x ≤ dBeta S tY (vCoord x) t)
    (hU : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → 0 ≤ U i j)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, 0 ≤ b v) :
    0 ≤ gridYellowCutInterp G tY t U b x :=
  le_gridYellowCutInterp G ht hd hv hfeas hU hb

theorem abs_gridYellowCutInterp_sub_le {S : TrafficSignal} (G : SLGrid S) {tY t : ℝ}
    (ht : t ≤ tR S tY) {U V : ℕ → ℕ → ℝ} {b₁ b₂ : ℝ → ℝ} {x : StateVec} {C : ℝ}
    (hd : dCoord x ∈ Set.Icc (G.gridPos 0) (G.gridPos G.Nd)) (hv : vCoord x ∈ Set.Icc 0 S.vBar)
    (hfeas : dCoord x ≤ dBeta S tY (vCoord x) t)
    (hUV : ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, G.gridPos i ≤ dBeta S tY (G.gridVel j) t → |U i j - V i j| ≤ C)
    (hb : ∀ v ∈ Set.Icc 0 S.vBar, |b₁ v - b₂ v| ≤ C) :
    |gridYellowCutInterp G tY t U b₁ x - gridYellowCutInterp G tY t V b₂ x| ≤ C := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gridYellowCutInterp_cell_facts G hd hv
  obtain ⟨c00, c10, c01, c11⟩ := gridYellowCell_corner_eval G tY t x hUV
  rw [gridYellowCutInterp_def, gridYellowCutInterp_def]
  exact abs_yellowCutCellInterp_sub_le ht h1 h2 h3 h4 h5 hfeas c00 c10 c01 c11
    fun v hvm ↦ hb v (gridVel_cell_mem_Icc G (vCoord x) hvm)

end CutCellInterpolants

end Papers.arxiv_2201_04521
