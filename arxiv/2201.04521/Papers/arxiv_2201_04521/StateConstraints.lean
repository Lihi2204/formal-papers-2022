module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (see https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04521.Defs

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Red and Yellow Phase State Constraints

Formalizes the stopping parabola $d_\alpha(v)$, the braking Lyapunov invariant
$\Phi_\alpha(d, v) = d - v^2 / (2\alpha)$, the red-phase disallowed region $\mathcal{I}_R$, the
yellow-phase piecewise maximum-acceleration boundary $d_\beta(v, t)$, the yellow-phase dilemma zone
$\mathcal{I}_Y(t)$, the dilemma-free characterization $\mathcal{I}_Y(T_Y) = \emptyset \iff
\bar{v}/(2\alpha) < D_Y$, and the $t \to T_R$ boundary limits from Section 2
(`problem_formulation.tex:118–186`) of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal
Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.phiAlpha`, `phiAlpha_odeTraj_sub_eq`, `phiAlpha_odeTraj_le`: braking
  energy $d - v^2 / (2\alpha)$ and its exact integral dissipation along measurable controls.
* `Papers.arxiv_2201_04521.dAlpha`, `disallowedR`, `brakingControl`,
  `exists_stop_before_dEll_iff`: parabola of last resort $d_\alpha(v) = d_\ell + v^2 / (2\alpha)$
  and exact stopping feasibility.
* `Papers.arxiv_2201_04521.sR`, `sBeta`, `vCrit`, `sHatBeta`, `dBeta`, `disallowedY`,
  `yellowAccelControl`, `exists_cross_by_tR_iff`: yellow-phase piecewise boundary
  (`eqn:pw_max_accel_bd`) and exact intersection-crossing feasibility.
* `Papers.arxiv_2201_04521.disallowedY_tY_eq_empty_iff`,
  `disallowedY_benchmarkSignal_tY_eq_empty`: exact dilemma-free yellow-duration criterion.
* `Papers.arxiv_2201_04521.tendsto_dBeta_tR`, `disallowedY_tR_eq_closure_disallowedR`: limit of
  $d_\beta$ and $\mathcal{I}_Y(t)$ as $t \to T_R$ (Figure 1).

## Source correspondence

* `problem_formulation.tex` lines 118–186 (`eqn:pw_max_accel_bd`,
  Figure 1).
* `examples.tex` lines 6–7 (`benchmarkSignal` dilemma-free property).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter MeasureTheory Metric Set Topology

/-! ### Braking Lyapunov Energy and Kinetic Integral Identity -/

/-- Braking stopping-position invariant $\Phi_\alpha(d, v) = d - \frac{v^2}{2\alpha}$, representing
the position reached if full braking $a = -\alpha$ is applied until stopping. -/
def phiAlpha (S : TrafficSignal) (x : StateVec) : ℝ :=
  dCoord x - (vCoord x) ^ 2 / (2 * S.alpha)

lemma phiAlpha_def (S : TrafficSignal) (x : StateVec) :
    phiAlpha S x = dCoord x - (vCoord x) ^ 2 / (2 * S.alpha) := by
  have _ := S; rw [phiAlpha]

@[simp, grind =] lemma phiAlpha_apply (S : TrafficSignal) (x : StateVec) :
    phiAlpha S x = dCoord x - (vCoord x) ^ 2 / (2 * S.alpha) := by
  rw [phiAlpha]

lemma continuous_phiAlpha (S : TrafficSignal) : Continuous (phiAlpha S) := by
  rw [show phiAlpha S = fun x ↦ dCoord x - (vCoord x) ^ 2 / (2 * S.alpha) from
    funext (phiAlpha_def S)]
  exact continuous_dCoord.sub ((continuous_vCoord.pow 2).div_const _)

/-- Kinetic-energy fundamental theorem of calculus for `odeVel`: for any bounded measurable
acceleration `a`, $\int_t^r v(s)\,a(s)\,ds = \frac{1}{2}(v(r)^2 - v_0^2)$. -/
theorem integral_odeVel_mul_eq_half_sq_sub {a : ℝ → ℝ} (ha_meas : Measurable a)
    {M : ℝ} (ha_bdd : ∀ s, ‖a s‖ ≤ M) (t v₀ r : ℝ) :
    IntervalIntegrable (fun s ↦ odeVel t v₀ a s * a s) volume t r ∧
      (∫ s in t..r, odeVel t v₀ a s * a s) = ((odeVel t v₀ a r) ^ 2 - v₀ ^ 2) / 2 := by
  let V : ℝ → ℝ := odeVel t v₀ a
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have ha_bdd' : ∀ s, ‖a s‖ ≤ max M 0 := fun s ↦ (ha_bdd s).trans (le_max_left M 0)
  have ha_int : IntervalIntegrable a volume t r :=
    intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t r
  have hLip : LipschitzWith (Real.toNNReal (max M 0)) V := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.coe_toNNReal _ hM0, Real.dist_eq, Real.dist_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' t r₁)
      (intervalIntegrable_of_measurable_bounded ha_meas ha_bdd' r₁ r₂)
    have hdiff : V r₁ - V r₂ = -(∫ s in r₁..r₂, a s) := by
      simp only [V, odeVel_def]
      linarith
    rw [hdiff, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := r₁) (b := r₂) (C := max M 0) fun s _ ↦ ha_bdd' s
    simpa [Real.norm_eq_abs, abs_sub_comm] using hnorm
  have hAC : AbsolutelyContinuousOnInterval V t r :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hae_deriv : ∀ᵐ s ∂volume, s ∈ Set.uIcc t r → deriv V s = a s := by
    filter_upwards [ha_int.ae_hasDerivAt_integral] with s hs hmem
    have hd : HasDerivAt V (a s) s := by
      rw [show V = fun x ↦ v₀ + ∫ u in t..x, a u from funext (odeVel_def t v₀ a)]
      exact (hs hmem t Set.left_mem_uIcc).const_add v₀
    exact hd.deriv
  have hv_cont : Continuous V := continuous_odeVel_of_bounded ha_meas ha_bdd'
  have hint_prod : IntervalIntegrable (fun s ↦ V s * a s) volume t r := by
    let B : ℝ := ‖v₀‖ + max M 0 * |r - t|
    refine (intervalIntegrable_const (c := B * max M 0)).mono_fun'
      (hv_cont.measurable.mul ha_meas).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
    have hs_Icc : s ∈ Set.uIcc t r := Set.uIoc_subset_uIcc hs
    have hst : |s - t| ≤ |r - t| := by
      rcases le_total t r with htr | hrt
      · rw [Set.uIcc_of_le htr] at hs_Icc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_Icc.1), abs_of_nonneg (sub_nonneg.mpr htr)]
        linarith [hs_Icc.2]
      · rw [Set.uIcc_of_ge hrt] at hs_Icc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_Icc.2), abs_of_nonpos (sub_nonpos.mpr hrt)]
        linarith [hs_Icc.1]
    have hV_le : ‖V s‖ ≤ B := by
      have hd := hLip.dist_le_mul s t
      dsimp only [V] at hd
      rw [Real.coe_toNNReal _ hM0, odeVel_self, dist_eq_norm, Real.dist_eq] at hd
      have htri : ‖odeVel t v₀ a s‖ ≤ ‖v₀‖ + ‖odeVel t v₀ a s - v₀‖ := by
        simpa using norm_add_le v₀ (odeVel t v₀ a s - v₀)
      dsimp only [B, V]
      linarith [mul_le_mul_of_nonneg_left hst hM0]
    dsimp only
    rw [norm_mul]
    exact mul_le_mul hV_le (ha_bdd' s) (norm_nonneg _) (le_trans (norm_nonneg _) hV_le)
  refine ⟨hint_prod, ?_⟩
  have hibp := hAC.integral_deriv_mul_eq_sub hAC
  have hcongr : (∫ s in t..r, deriv V s * V s + V s * deriv V s) =
      ∫ s in t..r, 2 * (V s * a s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_deriv] with s hs hmem
    rw [hs (Set.uIoc_subset_uIcc hmem)]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul] at hibp
  have hVt : V t = v₀ := odeVel_self t v₀ a
  rw [hVt] at hibp
  linarith

/-- Exact braking-energy dissipation formula along any controlled trajectory:
$\Phi_\alpha(\y(r)) - \Phi_\alpha(\x) = -\int_t^r v(s)\,(1 + a(s)/\alpha)\,ds$. -/
theorem phiAlpha_odeTraj_sub_eq {S : TrafficSignal} {t : ℝ} {x : StateVec} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S) (r : ℝ) :
    IntervalIntegrable (fun s ↦ vCoord (odeTraj t x a s) * (1 + a s / S.alpha)) volume t r ∧
      phiAlpha S (odeTraj t x a r) - phiAlpha S x =
        -∫ s in t..r, vCoord (odeTraj t x a s) * (1 + a s / S.alpha) := by
  have hvc : Continuous (odeVel t (vCoord x) a) :=
    continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
  obtain ⟨hint_va, hva_eq⟩ :=
    integral_odeVel_mul_eq_half_sq_sub ha_meas (control_norm_bound ha_mem) t (vCoord x) r
  have hint_v : IntervalIntegrable (odeVel t (vCoord x) a) volume t r :=
    hvc.intervalIntegrable t r
  have hint_comb : IntervalIntegrable
      (fun s ↦ odeVel t (vCoord x) a s + (1 / S.alpha) * (odeVel t (vCoord x) a s * a s))
      volume t r :=
    hint_v.add (hint_va.const_mul (1 / S.alpha))
  have hfun : (fun s ↦ vCoord (odeTraj t x a s) * (1 + a s / S.alpha)) =
      fun s ↦ odeVel t (vCoord x) a s + (1 / S.alpha) * (odeVel t (vCoord x) a s * a s) := by
    ext s
    rw [vCoord_odeTraj]
    ring
  refine ⟨hfun ▸ hint_comb, ?_⟩
  rw [hfun, intervalIntegral.integral_add hint_v (hint_va.const_mul (1 / S.alpha)),
    intervalIntegral.integral_const_mul, hva_eq]
  simp only [phiAlpha_apply, dCoord_odeTraj, vCoord_odeTraj, odePos_def]
  field_simp [S.alpha_pos.ne']
  ring

/-- Along any measurable control in `controlSet S = [-α, β]` with nonnegative velocity on `[t, r]`,
`phiAlpha S` is nonincreasing (`phiAlpha S (odeTraj t x a r) ≤ phiAlpha S x`). -/
theorem phiAlpha_odeTraj_le {S : TrafficSignal} {t r : ℝ} (htr : t ≤ r) {x : StateVec}
    {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_mem : ∀ s, a s ∈ controlSet S)
    (hv_nn : ∀ s ∈ Set.Icc t r, 0 ≤ vCoord (odeTraj t x a s)) :
    phiAlpha S (odeTraj t x a r) ≤ phiAlpha S x := by
  obtain ⟨_, hsub⟩ := phiAlpha_odeTraj_sub_eq ha_meas ha_mem r
  have hint_nn : 0 ≤ ∫ s in t..r, vCoord (odeTraj t x a s) * (1 + a s / S.alpha) := by
    refine intervalIntegral.integral_nonneg htr fun s hs ↦ mul_nonneg (hv_nn s hs) ?_
    have ha_lo : -S.alpha ≤ a s := (mem_controlSet_iff.mp (ha_mem s)).1
    have hdiv : -1 ≤ a s / S.alpha := by
      rw [le_div_iff₀ S.alpha_pos]
      linarith
    linarith
  linarith

/-! ### Parabola of Last Resort & Red-Phase Obstacle (`problem_formulation.tex:131–133`) -/

/-- Critical stopping position ("parabola of last resort")
$d_\alpha(v) = d_\ell + \frac{v^2}{2\alpha}$ (`problem_formulation.tex:131`). -/
def dAlpha (S : TrafficSignal) (v : ℝ) : ℝ :=
  S.dEll + v ^ 2 / (2 * S.alpha)

lemma dAlpha_def (S : TrafficSignal) (v : ℝ) :
    dAlpha S v = S.dEll + v ^ 2 / (2 * S.alpha) := by
  have _ := S; rw [dAlpha]

@[simp, grind =] lemma dAlpha_apply (S : TrafficSignal) (v : ℝ) :
    dAlpha S v = S.dEll + v ^ 2 / (2 * S.alpha) := by
  rw [dAlpha]

lemma dAlpha_zero (S : TrafficSignal) : dAlpha S 0 = S.dEll := by
  have _ := S; simp

theorem dEll_le_dAlpha (S : TrafficSignal) (v : ℝ) : S.dEll ≤ dAlpha S v := by
  rw [dAlpha_apply]
  have : 0 ≤ v ^ 2 / (2 * S.alpha) := by have := S.alpha_pos; positivity
  linarith

theorem dEll_lt_dAlpha_of_ne_zero (S : TrafficSignal) {v : ℝ} (hv : v ≠ 0) :
    S.dEll < dAlpha S v := by
  rw [dAlpha_apply]
  have hpos : 0 < v ^ 2 / (2 * S.alpha) :=
    div_pos (sq_pos_of_ne_zero hv) (by linarith [S.alpha_pos])
  linarith

lemma continuous_dAlpha (S : TrafficSignal) : Continuous (dAlpha S) := by
  rw [show dAlpha S = fun v ↦ S.dEll + v ^ 2 / (2 * S.alpha) from funext (dAlpha_def S)]
  exact continuous_const.add ((continuous_id.pow 2).div_const _)

theorem dAlpha_le_dCoord_iff_dEll_le_phiAlpha (S : TrafficSignal) (x : StateVec) :
    dAlpha S (vCoord x) ≤ dCoord x ↔ S.dEll ≤ phiAlpha S x := by
  rw [dAlpha_apply S, phiAlpha_apply S]
  constructor <;> intro h <;> linarith

theorem dCoord_lt_dAlpha_iff_phiAlpha_lt_dEll (S : TrafficSignal) (x : StateVec) :
    dCoord x < dAlpha S (vCoord x) ↔ phiAlpha S x < S.dEll := by
  rw [dAlpha_apply S, phiAlpha_apply S]
  constructor <;> intro h <;> linarith

/-- Red-phase disallowed region $\mathcal{I}_R = \{(d, v) \mid d_\ell \le d < d_\alpha(v),
0 \le v \le \bar{v}\}$ (`problem_formulation.tex:132`). -/
def disallowedR (S : TrafficSignal) : Set StateVec :=
  {x | dCoord x ∈ Set.Ico S.dEll (dAlpha S (vCoord x)) ∧ vCoord x ∈ Set.Icc 0 S.vBar}

lemma disallowedR_def (S : TrafficSignal) :
    disallowedR S =
      {x | dCoord x ∈ Set.Ico S.dEll (dAlpha S (vCoord x)) ∧ vCoord x ∈ Set.Icc 0 S.vBar} := by
  have _ := S; rw [disallowedR]

@[simp, grind =] lemma mem_disallowedR_iff {S : TrafficSignal} {x : StateVec} :
    x ∈ disallowedR S ↔
      dCoord x ∈ Set.Ico S.dEll (dAlpha S (vCoord x)) ∧ vCoord x ∈ Set.Icc 0 S.vBar := by
  rw [disallowedR_def]; rfl

/-- Canonical full-braking control applying $a = -\alpha$ until velocity reaches $0$ at
$t + v_0 / \alpha$ and coasting at $a = 0$ thereafter (`problem_formulation.tex:134–136`). -/
def brakingControl (S : TrafficSignal) (t v₀ : ℝ) : ℝ → ℝ :=
  fun s ↦ if s < t + v₀ / S.alpha then -S.alpha else 0

lemma brakingControl_def (S : TrafficSignal) (t v₀ s : ℝ) :
    brakingControl S t v₀ s = if s < t + v₀ / S.alpha then -S.alpha else 0 := by
  have _ := S; rw [brakingControl]

@[simp, grind =] lemma brakingControl_apply (S : TrafficSignal) (t v₀ s : ℝ) :
    brakingControl S t v₀ s = if s < t + v₀ / S.alpha then -S.alpha else 0 := by
  rw [brakingControl]

lemma measurable_brakingControl (S : TrafficSignal) (t v₀ : ℝ) :
    Measurable (brakingControl S t v₀) := by
  rw [show brakingControl S t v₀ = fun s ↦ if s < t + v₀ / S.alpha then -S.alpha else 0 from
    funext (brakingControl_def S t v₀)]
  exact Measurable.ite (measurableSet_Iio (a := t + v₀ / S.alpha))
    measurable_const measurable_const

lemma brakingControl_mem_controlSet (S : TrafficSignal) (t v₀ s : ℝ) :
    brakingControl S t v₀ s ∈ controlSet S := by
  rw [brakingControl_apply]
  split_ifs
  · exact neg_alpha_mem_controlSet S
  · exact zero_mem_controlSet S

/-- Exact trajectory of `brakingControl S t (vCoord x)` for `vCoord x ≥ 0`: velocity decreases
linearly to `0` at `t + vCoord x / S.alpha`, remains `0` thereafter, and `phiAlpha S` stays
identically equal to `phiAlpha S x`. -/
theorem odeTraj_brakingControl_eq {S : TrafficSignal} {t : ℝ} {x : StateVec}
    (hv₀ : 0 ≤ vCoord x) :
    let tStop := t + vCoord x / S.alpha
    (∀ r ∈ Set.Icc t tStop,
      odeTraj t x (brakingControl S t (vCoord x)) r =
        stateVec (dCoord x - vCoord x * (r - t) + (S.alpha / 2) * (r - t) ^ 2)
          (vCoord x - S.alpha * (r - t))) ∧
    (∀ r, tStop ≤ r →
      odeTraj t x (brakingControl S t (vCoord x)) r = stateVec (phiAlpha S x) 0) ∧
    (∀ r, t ≤ r → phiAlpha S (odeTraj t x (brakingControl S t (vCoord x)) r) = phiAlpha S x) := by
  intro tStop
  have ht_le : t ≤ tStop := by
    dsimp [tStop]
    have : 0 ≤ vCoord x / S.alpha := div_nonneg hv₀ S.alpha_pos.le
    linarith
  have hsp := odeTraj_splice ht_le (x := x) (a₁ := fun _ ↦ -S.alpha) (a₂ := fun _ ↦ 0)
    measurable_const measurable_const (fun _ ↦ neg_alpha_mem_controlSet S)
    (fun _ ↦ zero_mem_controlSet S)
  have hfun : (fun s ↦ if s < tStop then -S.alpha else 0) = brakingControl S t (vCoord x) := by
    ext s; simp [brakingControl_apply, tStop]
  rw [hfun] at hsp
  rcases hsp with ⟨_, _, hfirst, hsecond⟩
  have h1 : ∀ r ∈ Set.Icc t tStop,
      odeTraj t x (brakingControl S t (vCoord x)) r =
        stateVec (dCoord x - vCoord x * (r - t) + (S.alpha / 2) * (r - t) ^ 2)
          (vCoord x - S.alpha * (r - t)) := by
    intro r hr
    rw [hfirst r hr, ← stateVec_eta x, odeTraj_const]
    congr 1 <;> simp <;> ring
  have hstop_eq : odeTraj t x (brakingControl S t (vCoord x)) tStop =
      stateVec (phiAlpha S x) 0 := by
    rw [h1 tStop ⟨ht_le, le_rfl⟩, phiAlpha_apply]
    congr 1
    · simp only [tStop]; field_simp [S.alpha_pos.ne']; ring
    · simp only [tStop]; field_simp [S.alpha_pos.ne']; ring
  have h2 : ∀ r, tStop ≤ r →
      odeTraj t x (brakingControl S t (vCoord x)) r = stateVec (phiAlpha S x) 0 := by
    intro r hr
    rw [hsecond r hr, ← hfirst tStop ⟨ht_le, le_rfl⟩, hstop_eq, odeTraj_const]
    congr 1 <;> ring
  refine ⟨h1, h2, fun r htr ↦ ?_⟩
  by_cases hrt : r ≤ tStop
  · rw [h1 r ⟨htr, hrt⟩, phiAlpha_apply, phiAlpha_apply, dCoord_stateVec, vCoord_stateVec]
    field_simp [S.alpha_pos.ne']
    ring
  · rw [h2 r (le_of_not_ge hrt), phiAlpha_apply, dCoord_stateVec, vCoord_stateVec]
    simp

/-- **Parabola-of-Last-Resort Stopping Characterization (`problem_formulation.tex:125–133`)**:
from `x ∈ spatialDomain S`, there exists a measurable control in `controlSet S` keeping
`v(r) ∈ [0, vBar]` and `d(r) ≥ dEll` for all `r ≥ t` while coming to a complete stop (`v(T) = 0`)
at some `T ≥ t` if and only if `dAlpha S (vCoord x) ≤ dCoord x`. -/
theorem exists_stop_before_dEll_iff {S : TrafficSignal} {t : ℝ} {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    (∃ a T, Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧ t ≤ T ∧
      (∀ r, t ≤ r → vCoord (odeTraj t x a r) ∈ Set.Icc 0 S.vBar ∧
        S.dEll ≤ dCoord (odeTraj t x a r)) ∧
      vCoord (odeTraj t x a T) = 0) ↔
      dAlpha S (vCoord x) ≤ dCoord x := by
  rcases mem_spatialDomain_iff.mp hx with ⟨_, ⟨hv_lo, hv_hi⟩⟩
  rw [dAlpha_le_dCoord_iff_dEll_le_phiAlpha]
  constructor
  · rintro ⟨a, T, ha_meas, ha_mem, htT, hinv, hvT⟩
    have hphi := phiAlpha_odeTraj_le htT ha_meas ha_mem fun s hs ↦ (hinv s hs.1).1.1
    have hphi_T : phiAlpha S (odeTraj t x a T) = dCoord (odeTraj t x a T) := by
      rw [phiAlpha_apply, hvT]
      simp
    exact (hinv T htT).2.trans (hphi_T.symm.trans_le hphi)
  · intro hphi
    obtain ⟨h1, h2, hinv_phi⟩ := odeTraj_brakingControl_eq (S := S) (t := t) hv_lo
    let tStop := t + vCoord x / S.alpha
    have ht_le : t ≤ tStop := by
      dsimp [tStop]
      have : 0 ≤ vCoord x / S.alpha := div_nonneg hv_lo S.alpha_pos.le
      linarith
    refine ⟨brakingControl S t (vCoord x), tStop, measurable_brakingControl S t (vCoord x),
      brakingControl_mem_controlSet S t (vCoord x), ht_le, fun r htr ↦ ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · by_cases hrt : r ≤ tStop
        · rw [h1 r ⟨htr, hrt⟩, vCoord_stateVec]
          have hnn : 0 ≤ S.alpha * (r - t) := mul_nonneg S.alpha_pos.le (sub_nonneg.mpr htr)
          have hle : S.alpha * (r - t) ≤ vCoord x := by
            have hsub : r - t ≤ vCoord x / S.alpha := by dsimp [tStop] at hrt; linarith
            calc S.alpha * (r - t) ≤ S.alpha * (vCoord x / S.alpha) :=
                mul_le_mul_of_nonneg_left hsub S.alpha_pos.le
              _ = vCoord x := mul_div_cancel₀ _ S.alpha_pos.ne'
          exact ⟨by linarith, by linarith⟩
        · rw [h2 r (le_of_not_ge hrt), vCoord_stateVec]
          exact ⟨le_rfl, S.vBar_pos.le⟩
      · have heq := hinv_phi r htr
        rw [phiAlpha_apply] at heq
        have hsq : 0 ≤ (vCoord (odeTraj t x (brakingControl S t (vCoord x)) r)) ^ 2 /
            (2 * S.alpha) := by
          have := S.alpha_pos; positivity
        linarith
    · rw [h2 tStop le_rfl, vCoord_stateVec]

/-! ### Yellow-Phase Piecewise Acceleration Boundary (`eqn:pw_max_accel_bd`) -/

/-- Remaining yellow-phase duration $s_R = T_R - t$ (`problem_formulation.tex:146`). -/
def sR (S : TrafficSignal) (tY t : ℝ) : ℝ := tR S tY - t

/-- Time required to accelerate to the speed limit $s_\beta = (\bar{v} - v)/\beta$
(`problem_formulation.tex:146`). -/
def sBeta (S : TrafficSignal) (v : ℝ) : ℝ := (S.vBar - v) / S.beta

/-- Critical starting speed $v_c = \bar{v} - \beta s_R$ separating uncapped and speed-capped yellow
acceleration (`problem_formulation.tex:147`). -/
def vCrit (S : TrafficSignal) (tY t : ℝ) : ℝ := S.vBar - S.beta * sR S tY t

/-- Effective acceleration time $\hat{s}_\beta = \min(s_\beta, s_R)$ during yellow
(`problem_formulation.tex:165`). -/
def sHatBeta (S : TrafficSignal) (tY v t : ℝ) : ℝ := min (sBeta S v) (sR S tY t)

lemma sR_def (S : TrafficSignal) (tY t : ℝ) : sR S tY t = tR S tY - t := by
  have _ := S; rw [sR]
lemma sBeta_def (S : TrafficSignal) (v : ℝ) : sBeta S v = (S.vBar - v) / S.beta := by
  have _ := S; rw [sBeta]
lemma vCrit_def (S : TrafficSignal) (tY t : ℝ) :
    vCrit S tY t = S.vBar - S.beta * sR S tY t := by
  have _ := S; rw [vCrit]
lemma sHatBeta_def (S : TrafficSignal) (tY v t : ℝ) :
    sHatBeta S tY v t = min (sBeta S v) (sR S tY t) := by
  have _ := S; rw [sHatBeta]

@[simp, grind =] lemma sR_apply (S : TrafficSignal) (tY t : ℝ) :
    sR S tY t = tR S tY - t := by rw [sR]
@[simp, grind =] lemma sBeta_apply (S : TrafficSignal) (v : ℝ) :
    sBeta S v = (S.vBar - v) / S.beta := by rw [sBeta]
@[simp, grind =] lemma vCrit_apply (S : TrafficSignal) (tY t : ℝ) :
    vCrit S tY t = S.vBar - S.beta * sR S tY t := by rw [vCrit]
@[simp, grind =] lemma sHatBeta_apply (S : TrafficSignal) (tY v t : ℝ) :
    sHatBeta S tY v t = min (sBeta S v) (sR S tY t) := by rw [sHatBeta]

theorem v_le_vCrit_iff_sR_le_sBeta (S : TrafficSignal) (tY v t : ℝ) :
    v ≤ vCrit S tY t ↔ sR S tY t ≤ sBeta S v := by
  rw [vCrit_apply, sBeta_apply, le_div_iff₀ S.beta_pos]
  constructor <;> intro h <;> linarith

/-- Piecewise maximum-acceleration yellow-phase boundary $d_\beta(v, t)$ (`eqn:pw_max_accel_bd`). -/
def dBeta (S : TrafficSignal) (tY v t : ℝ) : ℝ :=
  if v ≤ vCrit S tY t then
    S.dEll + v * sR S tY t + (S.beta / 2) * (sR S tY t) ^ 2
  else
    S.dEll + v * sBeta S v + (S.beta / 2) * (sBeta S v) ^ 2 +
      S.vBar * (sR S tY t - sBeta S v)

lemma dBeta_def (S : TrafficSignal) (tY v t : ℝ) :
    dBeta S tY v t =
      if v ≤ vCrit S tY t then
        S.dEll + v * sR S tY t + (S.beta / 2) * (sR S tY t) ^ 2
      else
        S.dEll + v * sBeta S v + (S.beta / 2) * (sBeta S v) ^ 2 +
          S.vBar * (sR S tY t - sBeta S v) := by
  have _ := S; rw [dBeta]

theorem dBeta_of_le_vCrit {S : TrafficSignal} {tY v t : ℝ} (hv : v ≤ vCrit S tY t) :
    dBeta S tY v t = S.dEll + v * sR S tY t + (S.beta / 2) * (sR S tY t) ^ 2 := by
  rw [dBeta_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- High-speed branch formula matching `eqn:pw_max_accel_bd` for all `v ≥ vCrit S tY t` (including
agreement of the two branches at `v = vCrit S tY t`). -/
theorem dBeta_of_vCrit_le {S : TrafficSignal} {tY v t : ℝ} (hv : vCrit S tY t ≤ v) :
    dBeta S tY v t =
      S.dEll + v * sBeta S v + (S.beta / 2) * (sBeta S v) ^ 2 +
        S.vBar * (sR S tY t - sBeta S v) := by
  rw [dBeta_def]
  split_ifs with hle
  · have heq : v = vCrit S tY t := le_antisymm hle hv
    rw [heq, vCrit_apply, sBeta_apply]
    field_simp [S.beta_pos.ne']
    ring
  · rfl

/-- Simplified quadratic form of the high-speed branch `v ≥ vCrit S tY t`:
$d_\beta(v, t) = d_\ell + \bar{v} s_R - \frac{(\bar{v} - v)^2}{2\beta}$. -/
theorem dBeta_eq_sub_sq_of_vCrit_le {S : TrafficSignal} {tY v t : ℝ} (hv : vCrit S tY t ≤ v) :
    dBeta S tY v t = S.dEll + S.vBar * sR S tY t - (S.vBar - v) ^ 2 / (2 * S.beta) := by
  rw [dBeta_of_vCrit_le hv, sBeta_apply]
  field_simp [S.beta_pos.ne']
  ring

theorem dBeta_tR {S : TrafficSignal} (tY : ℝ) {v : ℝ} (hv : v ≤ S.vBar) :
    dBeta S tY v (tR S tY) = S.dEll := by
  have hvc : v ≤ vCrit S tY (tR S tY) := by simpa [vCrit_apply, sR_apply] using hv
  rw [dBeta_of_le_vCrit hvc, sR_apply, sub_self]
  ring

/-- Joint continuity of the yellow-phase piecewise boundary $(v, t) \mapsto d_\beta(v, t)$. -/
theorem continuous_dBeta_uncurried (S : TrafficSignal) (tY : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dBeta S tY p.1 p.2) := by
  have hcond : IsClosed {p : ℝ × ℝ | p.1 ≤ vCrit S tY p.2} :=
    isClosed_le continuous_fst
      (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_snd)))
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      S.dEll + p.1 * sR S tY p.2 + (S.beta / 2) * (sR S tY p.2) ^ 2) := by
    simp only [sR_apply]
    fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      S.dEll + p.1 * sBeta S p.1 + (S.beta / 2) * (sBeta S p.1) ^ 2 +
        S.vBar * (sR S tY p.2 - sBeta S p.1)) := by
    simp only [sR_apply, sBeta_apply]
    exact ((continuous_const.add
      (continuous_fst.mul ((continuous_const.sub continuous_fst).div_const _))).add
      (continuous_const.mul (((continuous_const.sub continuous_fst).div_const _).pow 2))).add
      (continuous_const.mul ((continuous_const.sub continuous_snd).sub
        ((continuous_const.sub continuous_fst).div_const _)))
  have hfrontier : ∀ p ∈ frontier {p : ℝ × ℝ | p.1 ≤ vCrit S tY p.2},
      S.dEll + p.1 * sR S tY p.2 + (S.beta / 2) * (sR S tY p.2) ^ 2 =
        S.dEll + p.1 * sBeta S p.1 + (S.beta / 2) * (sBeta S p.1) ^ 2 +
          S.vBar * (sR S tY p.2 - sBeta S p.1) := by
    intro p hp
    have hcl_mem : p ∈ {q : ℝ × ℝ | q.1 ≤ vCrit S tY q.2} := by
      have h1' := hp.1
      rwa [hcond.closure_eq] at h1'
    have hcl : p.1 ≤ vCrit S tY p.2 := hcl_mem
    have hge : vCrit S tY p.2 ≤ p.1 := by
      by_contra hlt
      push Not at hlt
      have hop : IsOpen {q : ℝ × ℝ | q.1 < vCrit S tY q.2} :=
        isOpen_lt continuous_fst
          (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_snd)))
      have hsub : {q : ℝ × ℝ | q.1 < vCrit S tY q.2} ⊆ {q : ℝ × ℝ | q.1 ≤ vCrit S tY q.2} :=
        fun q (hq : q.1 < vCrit S tY q.2) ↦ show q.1 ≤ vCrit S tY q.2 from le_of_lt hq
      exact hp.2 (interior_maximal hsub hop hlt)
    have heq : p.1 = vCrit S tY p.2 := le_antisymm hcl hge
    rw [heq, vCrit_apply, sBeta_apply]
    field_simp [S.beta_pos.ne']
    ring
  classical
  rw [show (fun p : ℝ × ℝ ↦ dBeta S tY p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p ∈ {q : ℝ × ℝ | q.1 ≤ vCrit S tY q.2} then
        S.dEll + p.1 * sR S tY p.2 + (S.beta / 2) * (sR S tY p.2) ^ 2
      else
        S.dEll + p.1 * sBeta S p.1 + (S.beta / 2) * (sBeta S p.1) ^ 2 +
          S.vBar * (sR S tY p.2 - sBeta S p.1) from funext fun p ↦ dBeta_def S tY p.1 p.2]
  exact continuous_if hfrontier h1.continuousOn h2.continuousOn

/-- Limit $d_\beta(v, t) \to d_\ell$ as $t \to T_R$ for every legal speed $v \le \bar{v}$
(Figure 1 caption, `problem_formulation.tex:185`). -/
theorem tendsto_dBeta_tR {S : TrafficSignal} (tY : ℝ) {v : ℝ} (hv : v ≤ S.vBar) :
    Tendsto (dBeta S tY v) (𝓝 (tR S tY)) (𝓝 S.dEll) := by
  have hc : Continuous (dBeta S tY v) :=
    (continuous_dBeta_uncurried S tY).comp (continuous_const.prodMk continuous_id)
  exact dBeta_tR tY hv ▸ hc.continuousAt

/-- Canonical yellow-phase maximum-acceleration control applying $a = \beta$ until
$t + \hat{s}_\beta$ and $a = 0$ thereafter (`problem_formulation.tex:144–165`). -/
def yellowAccelControl (S : TrafficSignal) (tY t v₀ : ℝ) : ℝ → ℝ :=
  fun s ↦ if s < t + sHatBeta S tY v₀ t then S.beta else 0

lemma yellowAccelControl_def (S : TrafficSignal) (tY t v₀ s : ℝ) :
    yellowAccelControl S tY t v₀ s = if s < t + sHatBeta S tY v₀ t then S.beta else 0 := by
  have _ := S; rw [yellowAccelControl]

@[simp, grind =] lemma yellowAccelControl_apply (S : TrafficSignal) (tY t v₀ s : ℝ) :
    yellowAccelControl S tY t v₀ s = if s < t + sHatBeta S tY v₀ t then S.beta else 0 := by
  rw [yellowAccelControl]

lemma measurable_yellowAccelControl (S : TrafficSignal) (tY t v₀ : ℝ) :
    Measurable (yellowAccelControl S tY t v₀) := by
  rw [show yellowAccelControl S tY t v₀ =
      fun s ↦ if s < t + sHatBeta S tY v₀ t then S.beta else 0 from
    funext (yellowAccelControl_def S tY t v₀)]
  exact Measurable.ite (measurableSet_Iio (a := t + sHatBeta S tY v₀ t))
    measurable_const measurable_const

lemma yellowAccelControl_mem_controlSet (S : TrafficSignal) (tY t v₀ s : ℝ) :
    yellowAccelControl S tY t v₀ s ∈ controlSet S := by
  rw [yellowAccelControl_apply]
  split_ifs
  · exact beta_mem_controlSet S
  · exact zero_mem_controlSet S

/-- Exact kinematics of `yellowAccelControl` on `[t, tR S tY]`: velocity stays in `[0, vBar]`,
pointwise dominates every admissible control on `[t, tR S tY]`, and reaches position
`d₀ - (dBeta S tY v₀ t - S.dEll)` and speed `min S.vBar (v₀ + S.beta * sR S tY t)` at `tR S tY`. -/
theorem odeTraj_yellowAccelControl_properties {S : TrafficSignal} {tY t d₀ v₀ : ℝ}
    (ht : t ≤ tR S tY) (hv₀ : v₀ ∈ Set.Icc 0 S.vBar) :
    let aY := yellowAccelControl S tY t v₀
    let x₀ := stateVec d₀ v₀
    (∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x₀ aY r) ∈ Set.Icc 0 S.vBar) ∧
    odeTraj t x₀ aY (tR S tY) =
      stateVec (d₀ - (dBeta S tY v₀ t - S.dEll)) (min S.vBar (v₀ + S.beta * sR S tY t)) ∧
    (∀ a : ℝ → ℝ, Measurable a → (∀ s, a s ∈ controlSet S) →
      (∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x₀ a r) ≤ S.vBar) →
      (∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x₀ a r) ≤ vCoord (odeTraj t x₀ aY r)) ∧
        d₀ - (dBeta S tY v₀ t - S.dEll) ≤ dCoord (odeTraj t x₀ a (tR S tY))) := by
  intro aY x₀
  have hsR_nn : 0 ≤ sR S tY t := by rw [sR_apply]; linarith
  have hsB_nn : 0 ≤ sBeta S v₀ := div_nonneg (sub_nonneg.mpr hv₀.2) S.beta_pos.le
  have hsHat_nn : 0 ≤ sHatBeta S tY v₀ t := le_min hsB_nn hsR_nn
  let tSw := t + sHatBeta S tY v₀ t
  have ht_sw : t ≤ tSw := by dsimp [tSw]; linarith
  have hsw_tR : tSw ≤ tR S tY := by
    have hle : sHatBeta S tY v₀ t ≤ sR S tY t := min_le_right _ _
    dsimp [tSw]
    rw [sR_apply] at hle
    linarith
  have hsp := odeTraj_splice ht_sw (x := x₀) (a₁ := fun _ ↦ S.beta) (a₂ := fun _ ↦ 0)
    measurable_const measurable_const (fun _ ↦ beta_mem_controlSet S)
    (fun _ ↦ zero_mem_controlSet S)
  have hfun : (fun s ↦ if s < tSw then S.beta else 0) = aY := by
    ext s; simp [aY, yellowAccelControl_apply, tSw]
  rw [hfun] at hsp
  rcases hsp with ⟨haY_meas, haY_mem, hfirst, hsecond⟩
  have h1 : ∀ r ∈ Set.Icc t tSw,
      odeTraj t x₀ aY r =
        stateVec (d₀ - v₀ * (r - t) - (S.beta / 2) * (r - t) ^ 2) (v₀ + S.beta * (r - t)) := by
    intro r hr
    rw [hfirst r hr, odeTraj_const]
  have hv_bounds : ∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x₀ aY r) ∈ Set.Icc 0 S.vBar := by
    intro r hr
    by_cases hrt : r ≤ tSw
    · rw [h1 r ⟨hr.1, hrt⟩, vCoord_stateVec]
      have hnn : 0 ≤ S.beta * (r - t) := mul_nonneg S.beta_pos.le (sub_nonneg.mpr hr.1)
      have hsub_le : r - t ≤ sBeta S v₀ := by
        have h1' : r - t ≤ sHatBeta S tY v₀ t := by dsimp [tSw] at hrt; linarith
        exact h1'.trans (min_le_left _ _)
      have hle_vBar : v₀ + S.beta * (r - t) ≤ S.vBar := by
        have hmul := mul_le_mul_of_nonneg_left hsub_le S.beta_pos.le
        rw [sBeta_apply, mul_div_cancel₀ _ S.beta_pos.ne'] at hmul
        linarith
      exact ⟨by linarith [hv₀.1], hle_vBar⟩
    · have hsw_le : tSw ≤ r := le_of_not_ge hrt
      rw [hsecond r hsw_le, ← hfirst tSw ⟨ht_sw, le_rfl⟩, h1 tSw ⟨ht_sw, le_rfl⟩, odeTraj_const,
        vCoord_stateVec]
      have hsB_lt : sBeta S v₀ < sR S tY t := by
        by_contra hge
        push Not at hge
        have heq : sHatBeta S tY v₀ t = sR S tY t := min_eq_right hge
        dsimp [tSw] at hrt
        rw [heq, sR_apply] at hrt
        linarith [hr.2]
      have heq_hat : tSw - t = sBeta S v₀ := by
        dsimp [tSw]
        rw [sHatBeta_apply, min_eq_left hsB_lt.le]
        ring
      rw [heq_hat, sBeta_apply, zero_mul, add_zero, mul_div_cancel₀ _ S.beta_pos.ne']
      exact ⟨by linarith [S.vBar_pos], by linarith⟩
  have hend : odeTraj t x₀ aY (tR S tY) =
      stateVec (d₀ - (dBeta S tY v₀ t - S.dEll)) (min S.vBar (v₀ + S.beta * sR S tY t)) := by
    by_cases hvc : v₀ ≤ vCrit S tY t
    · have hsR_le : sR S tY t ≤ sBeta S v₀ := (v_le_vCrit_iff_sR_le_sBeta S tY v₀ t).mp hvc
      have hsw_eq : tSw = tR S tY := by
        dsimp [tSw]
        rw [sHatBeta_apply, min_eq_right hsR_le, sR_apply]
        ring
      have hr_mem : tR S tY ∈ Set.Icc t tSw := ⟨ht, hsw_eq.symm.le⟩
      rw [h1 (tR S tY) hr_mem, dBeta_of_le_vCrit hvc]
      have hv_le : v₀ + S.beta * sR S tY t ≤ S.vBar := by rw [vCrit_apply] at hvc; linarith
      rw [min_eq_right hv_le]
      congr 1
      simp only [sR_apply]
      ring
    · push Not at hvc
      rw [hsecond (tR S tY) hsw_tR, ← hfirst tSw ⟨ht_sw, le_rfl⟩, h1 tSw ⟨ht_sw, le_rfl⟩,
        odeTraj_const, dBeta_of_vCrit_le hvc.le]
      have hsB_lt : sBeta S v₀ < sR S tY t := by
        rw [vCrit_apply] at hvc
        rw [sBeta_apply, div_lt_iff₀ S.beta_pos]
        linarith
      have hhat : sHatBeta S tY v₀ t = sBeta S v₀ := min_eq_left hsB_lt.le
      have hv_ge : S.vBar ≤ v₀ + S.beta * sR S tY t := by rw [vCrit_apply] at hvc; linarith
      rw [min_eq_left hv_ge]
      congr 1
      · dsimp [tSw]
        rw [hhat, sR_apply, sBeta_apply]
        field_simp [S.beta_pos.ne']
        ring
      · dsimp [tSw]
        rw [hhat, sBeta_apply]
        field_simp [S.beta_pos.ne']
        ring
  refine ⟨hv_bounds, hend, fun a ha_meas ha_mem ha_vBar ↦ ?_⟩
  have hv_dom : ∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x₀ a r) ≤
      vCoord (odeTraj t x₀ aY r) := by
    intro r hr
    by_cases hrt : r ≤ tSw
    · dsimp only [x₀]
      rw [h1 r ⟨hr.1, hrt⟩, vCoord_stateVec, vCoord_odeTraj, vCoord_stateVec, odeVel_def]
      have hle := intervalIntegral.integral_mono_on hr.1
        (intervalIntegrable_of_mem_controlSet ha_meas ha_mem t r) intervalIntegrable_const
        fun s _ ↦ (mem_controlSet_iff.mp (ha_mem s)).2
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
    · have hsw_le : tSw ≤ r := le_of_not_ge hrt
      have hsB_lt : sBeta S v₀ < sR S tY t := by
        by_contra hge
        push Not at hge
        have heq : sHatBeta S tY v₀ t = sR S tY t := min_eq_right hge
        dsimp [tSw] at hrt
        rw [heq, sR_apply] at hrt
        linarith [hr.2]
      have hv_eq : vCoord (odeTraj t x₀ aY r) = S.vBar := by
        rw [hsecond r hsw_le, ← hfirst tSw ⟨ht_sw, le_rfl⟩, h1 tSw ⟨ht_sw, le_rfl⟩, odeTraj_const,
          vCoord_stateVec]
        dsimp [tSw]
        rw [sHatBeta_apply, min_eq_left hsB_lt.le, sBeta_apply]
        field_simp [S.beta_pos.ne']
        ring
      rw [hv_eq]
      exact ha_vBar r hr
  refine ⟨hv_dom, ?_⟩
  have hvc_a := continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
    (t := t) (v₀ := vCoord x₀)
  have hvc_aY := continuous_odeVel_of_bounded haY_meas (control_norm_bound haY_mem)
    (t := t) (v₀ := vCoord x₀)
  have hint_le := intervalIntegral.integral_mono_on ht
    (hvc_a.intervalIntegrable (μ := volume) t (tR S tY))
    (hvc_aY.intervalIntegrable (μ := volume) t (tR S tY))
    fun r hr ↦ by simpa [vCoord_odeTraj] using hv_dom r hr
  have hend_d := congrArg dCoord hend
  simp only [dCoord_odeTraj, odePos_def, dCoord_stateVec] at hend_d ⊢
  linarith

/-- **Yellow-Phase Intersection-Crossing Feasibility (`problem_formulation.tex:143–153`)**:
for `t ≤ tR S tY` and `x ∈ spatialDomain S`, there exists a measurable control in `controlSet S`
keeping `v(r) ∈ [0, vBar]` on `[t, tR S tY]` and reaching `d(tR S tY) ≤ dEll` if and only if
`dCoord x ≤ dBeta S tY (vCoord x) t`. -/
theorem exists_cross_by_tR_iff {S : TrafficSignal} {tY t : ℝ} (ht : t ≤ tR S tY) {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    (∃ a, Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
      (∀ r ∈ Set.Icc t (tR S tY), vCoord (odeTraj t x a r) ∈ Set.Icc 0 S.vBar) ∧
      dCoord (odeTraj t x a (tR S tY)) ≤ S.dEll) ↔
      dCoord x ≤ dBeta S tY (vCoord x) t := by
  rcases mem_spatialDomain_iff.mp hx with ⟨_, hv⟩
  obtain ⟨hv_aY, hend_aY, hdom_aY⟩ :=
    odeTraj_yellowAccelControl_properties (S := S) (tY := tY) (d₀ := dCoord x) ht hv
  rw [stateVec_eta] at hv_aY hend_aY hdom_aY
  constructor
  · rintro ⟨a, ha_meas, ha_mem, ha_v, hd_le⟩
    have hlo := (hdom_aY a ha_meas ha_mem fun r hr ↦ (ha_v r hr).2).2
    linarith
  · intro hd_le
    refine ⟨yellowAccelControl S tY t (vCoord x),
      measurable_yellowAccelControl S tY t (vCoord x),
      yellowAccelControl_mem_controlSet S tY t (vCoord x), hv_aY, ?_⟩
    rw [hend_aY, dCoord_stateVec]
    linarith

/-! ### Yellow Dilemma Zone, Dilemma-Free Criterion, and $t \to T_R$ Limit -/

/-- Yellow-phase disallowed region $\mathcal{I}_Y(t) = \{(d, v) \mid d_\beta(v, t) \le d \le
d_\alpha(v), v \in [0, \bar{v}]\}$ (`problem_formulation.tex:155–157`). -/
def disallowedY (S : TrafficSignal) (tY t : ℝ) : Set StateVec :=
  {x | dCoord x ∈ Set.Icc (dBeta S tY (vCoord x) t) (dAlpha S (vCoord x)) ∧
    vCoord x ∈ Set.Icc 0 S.vBar}

lemma disallowedY_def (S : TrafficSignal) (tY t : ℝ) :
    disallowedY S tY t =
      {x | dCoord x ∈ Set.Icc (dBeta S tY (vCoord x) t) (dAlpha S (vCoord x)) ∧
        vCoord x ∈ Set.Icc 0 S.vBar} := by
  have _ := S; rw [disallowedY]

@[simp, grind =] lemma mem_disallowedY_iff {S : TrafficSignal} {tY t : ℝ} {x : StateVec} :
    x ∈ disallowedY S tY t ↔
      dCoord x ∈ Set.Icc (dBeta S tY (vCoord x) t) (dAlpha S (vCoord x)) ∧
        vCoord x ∈ Set.Icc 0 S.vBar := by
  rw [disallowedY_def]; rfl

/-- **Dilemma-Free Yellow Duration Characterization (`problem_formulation.tex:166–167`)**:
$\mathcal{I}_Y(T_Y) = \emptyset$ holds if and only if $\bar{v} / (2\alpha) < D_Y$. -/
theorem disallowedY_tY_eq_empty_iff (S : TrafficSignal) (tY : ℝ) :
    disallowedY S tY tY = ∅ ↔ S.vBar / (2 * S.alpha) < S.DY := by
  have hsR_tY : sR S tY tY = S.DY := by simp [sR_apply]
  constructor
  · intro hemp
    by_contra hge
    push Not at hge
    have hvc_le_vBar : vCrit S tY tY ≤ S.vBar := by
      rw [vCrit_apply, hsR_tY]
      have : 0 ≤ S.beta * S.DY := mul_nonneg S.beta_pos.le S.dy_pos.le
      linarith
    have hdB_vBar : dBeta S tY S.vBar tY = S.dEll + S.vBar * S.DY := by
      rw [dBeta_eq_sub_sq_of_vCrit_le hvc_le_vBar, hsR_tY]
      ring
    have hle : dBeta S tY S.vBar tY ≤ dAlpha S S.vBar := by
      rw [hdB_vBar, dAlpha_apply]
      have hmul : S.DY * (2 * S.alpha) ≤ S.vBar := (le_div_iff₀ (by linarith [S.alpha_pos])).mp hge
      have hmul2 := mul_le_mul_of_nonneg_left hmul S.vBar_pos.le
      have hdiv : S.vBar * S.DY ≤ S.vBar ^ 2 / (2 * S.alpha) := by
        rw [le_div_iff₀ (by linarith [S.alpha_pos])]
        nlinarith
      linarith
    have hmem : stateVec (dAlpha S S.vBar) S.vBar ∈ disallowedY S tY tY :=
      mem_disallowedY_iff.mpr ⟨⟨by simpa using hle, by simp⟩, ⟨by simp [S.vBar_pos.le], by simp⟩⟩
    rw [hemp] at hmem
    exact hmem
  · intro hlt
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rcases mem_disallowedY_iff.mp hx with ⟨⟨hd_lo, hd_hi⟩, ⟨hv_lo, hv_hi⟩⟩
    have h2a_gt : S.vBar < 2 * S.alpha * S.DY := by
      have h1 := (div_lt_iff₀ (by linarith [S.alpha_pos])).mp hlt
      linarith
    have hgap : dAlpha S (vCoord x) < dBeta S tY (vCoord x) tY := by
      by_cases hvc : vCoord x ≤ vCrit S tY tY
      · rw [dBeta_of_le_vCrit hvc, hsR_tY, dAlpha_apply]
        have hv_lt_2a : vCoord x < 2 * S.alpha * S.DY := lt_of_le_of_lt hv_hi h2a_gt
        have hterm1 : 0 ≤ vCoord x * (2 * S.alpha * S.DY - vCoord x) :=
          mul_nonneg hv_lo (by linarith)
        have hterm2 : 0 < (S.beta / 2) * S.DY ^ 2 := by
          have := S.beta_pos; have := S.dy_pos; positivity
        have hdiv : (vCoord x) ^ 2 / (2 * S.alpha) ≤ vCoord x * S.DY := by
          rw [div_le_iff₀ (by linarith [S.alpha_pos])]
          nlinarith
        linarith
      · push Not at hvc
        rw [dBeta_eq_sub_sq_of_vCrit_le hvc.le, hsR_tY, dAlpha_apply]
        let vPos : ℝ := max 0 (vCrit S tY tY)
        have hvPos_le_v : vPos ≤ vCoord x := max_le hv_lo hvc.le
        have hvPos_lt_vBar : vPos < S.vBar := by
          refine max_lt S.vBar_pos ?_
          rw [vCrit_apply, hsR_tY]
          have : 0 < S.beta * S.DY := mul_pos S.beta_pos S.dy_pos
          linarith
        let Q : ℝ → ℝ := fun u ↦
          S.vBar * S.DY - (S.vBar - u) ^ 2 / (2 * S.beta) - u ^ 2 / (2 * S.alpha)
        have hQ_vBar : 0 < Q S.vBar := by
          dsimp [Q]
          have hdiv : S.vBar ^ 2 / (2 * S.alpha) < S.vBar * S.DY := by
            rw [div_lt_iff₀ (by linarith [S.alpha_pos])]
            nlinarith [S.vBar_pos, h2a_gt]
          simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
          exact sub_pos.mpr hdiv
        have hQ_vPos : 0 < Q vPos := by
          by_cases hvc_nn : 0 ≤ vCrit S tY tY
          · have hvPos_eq : vPos = vCrit S tY tY := max_eq_right hvc_nn
            rw [hvPos_eq]
            dsimp [Q]
            rw [vCrit_apply, hsR_tY]
            have hvc_val_nn : 0 ≤ S.vBar - S.beta * S.DY := by
              rw [vCrit_apply, hsR_tY] at hvc_nn
              exact hvc_nn
            have hvc_lt : S.vBar - S.beta * S.DY < 2 * S.alpha * S.DY := by
              have : 0 < S.beta * S.DY := mul_pos S.beta_pos S.dy_pos
              linarith
            have h1 : (S.vBar - S.beta * S.DY) ^ 2 / (2 * S.alpha) ≤
                (S.vBar - S.beta * S.DY) * S.DY := by
              rw [div_le_iff₀ (by linarith [S.alpha_pos])]
              nlinarith
            have h2 : S.vBar * S.DY - (S.vBar - (S.vBar - S.beta * S.DY)) ^ 2 / (2 * S.beta) =
                (S.vBar - S.beta * S.DY) * S.DY + (S.beta / 2) * S.DY ^ 2 := by
              field_simp [S.beta_pos.ne']
              ring
            have h3 : 0 < (S.beta / 2) * S.DY ^ 2 := by
              have := S.beta_pos; have := S.dy_pos; positivity
            linarith
          · push Not at hvc_nn
            have hvPos_eq : vPos = 0 := max_eq_left hvc_nn.le
            rw [hvPos_eq]
            dsimp [Q]
            rw [vCrit_apply, hsR_tY] at hvc_nn
            have hdiv : S.vBar ^ 2 / (2 * S.beta) < S.vBar * S.DY := by
              rw [div_lt_iff₀ (by linarith [S.beta_pos])]
              nlinarith [S.vBar_pos, hvc_nn]
            simpa using sub_pos.mpr hdiv
        have hconc : (S.vBar - vPos) * Q (vCoord x) -
            (S.vBar - vCoord x) * Q vPos - (vCoord x - vPos) * Q S.vBar =
            (1 / (2 * S.beta) + 1 / (2 * S.alpha)) *
              (S.vBar - vPos) * (vCoord x - vPos) * (S.vBar - vCoord x) := by
          dsimp [Q]
          ring
        have hrhs_nn : 0 ≤ (1 / (2 * S.beta) + 1 / (2 * S.alpha)) *
            (S.vBar - vPos) * (vCoord x - vPos) * (S.vBar - vCoord x) := by
          have hA : 0 ≤ 1 / (2 * S.beta) + 1 / (2 * S.alpha) := by
            have := S.beta_pos; have := S.alpha_pos; positivity
          exact mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hvPos_lt_vBar.le))
            (sub_nonneg.mpr hvPos_le_v)) (sub_nonneg.mpr hv_hi)
        have hlin_pos : 0 < (S.vBar - vCoord x) * Q vPos + (vCoord x - vPos) * Q S.vBar := by
          rcases eq_or_lt_of_le hv_hi with hv_eq | hv_lt
          · rw [hv_eq, sub_self, zero_mul, zero_add]
            exact mul_pos (sub_pos.mpr hvPos_lt_vBar) hQ_vBar
          · have t1 : 0 < (S.vBar - vCoord x) * Q vPos := mul_pos (sub_pos.mpr hv_lt) hQ_vPos
            have t2 : 0 ≤ (vCoord x - vPos) * Q S.vBar :=
              mul_nonneg (sub_nonneg.mpr hvPos_le_v) hQ_vBar.le
            linarith
        have hQv_pos : 0 < Q (vCoord x) := by
          have hprod : 0 < (S.vBar - vPos) * Q (vCoord x) := by linarith
          exact (mul_pos_iff_of_pos_left (sub_pos.mpr hvPos_lt_vBar)).mp hprod
        dsimp [Q] at hQv_pos
        linarith
    linarith

/-- On the Section 5 benchmark signal ($\bar{v} = 20.12$, $\alpha = 3.8$, $D_Y = 3$), the yellow
duration satisfies $\bar{v} / (2\alpha) = 503 / 190 < 3 = D_Y$, so
$\mathcal{I}_Y(T_Y) = \emptyset$. -/
theorem disallowedY_benchmarkSignal_tY_eq_empty (c1 c2 c3 : ℝ)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (tY : ℝ) :
    disallowedY (benchmarkSignal c1 c2 c3 h1 h2 h3) tY tY = ∅ := by
  rw [disallowedY_tY_eq_empty_iff]
  norm_num

/-- Limit of the yellow-phase disallowed region at $t = T_R$:
$\mathcal{I}_Y(T_R) = \overline{\mathcal{I}_R}$ (Figure 1 caption, `problem_formulation.tex:185`).
-/
theorem disallowedY_tR_eq_closure_disallowedR (S : TrafficSignal) (tY : ℝ) :
    disallowedY S tY (tR S tY) = closure (disallowedR S) := by
  have hdB_eq : ∀ x : StateVec, vCoord x ≤ S.vBar →
      dBeta S tY (vCoord x) (tR S tY) = S.dEll := fun x hv ↦ by
    have hvc : vCoord x ≤ vCrit S tY (tR S tY) := by simpa [vCrit_apply, sR_apply] using hv
    rw [dBeta_of_le_vCrit hvc, sR_apply, sub_self]
    ring
  have hY_eq : disallowedY S tY (tR S tY) =
      {x | dCoord x ∈ Set.Icc S.dEll (dAlpha S (vCoord x)) ∧ vCoord x ∈ Set.Icc 0 S.vBar} := by
    ext x
    rw [mem_disallowedY_iff]
    constructor
    · rintro ⟨hd, hv⟩
      rw [hdB_eq x hv.2] at hd
      exact ⟨hd, hv⟩
    · rintro ⟨hd, hv⟩
      rw [hdB_eq x hv.2]
      exact ⟨hd, hv⟩
  rw [hY_eq]
  have hcl : IsClosed
      {x : StateVec | dCoord x ∈ Set.Icc S.dEll (dAlpha S (vCoord x)) ∧
        vCoord x ∈ Set.Icc 0 S.vBar} :=
    ((isClosed_le continuous_const continuous_dCoord).inter
      (isClosed_le continuous_dCoord ((continuous_dAlpha S).comp continuous_vCoord))).inter
      ((isClosed_le continuous_const continuous_vCoord).inter
        (isClosed_le continuous_vCoord continuous_const))
  have hsub : disallowedR S ⊆
      {x | dCoord x ∈ Set.Icc S.dEll (dAlpha S (vCoord x)) ∧ vCoord x ∈ Set.Icc 0 S.vBar} :=
    fun _ hx ↦ by
      rcases mem_disallowedR_iff.mp hx with ⟨⟨h1, h2⟩, hv⟩
      exact ⟨⟨h1, h2.le⟩, hv⟩
  refine Set.Subset.antisymm ?_ (closure_minimal hsub hcl)
  intro x ⟨⟨hd_lo, hd_hi⟩, ⟨hv_lo, hv_hi⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le hv_lo with hv_zero | hv_pos
  · -- At `v = 0`, `dAlpha S 0 = S.dEll`, so `x = stateVec S.dEll 0`; approximate by `(S.dEll, δ)`.
    have hd_eq : dCoord x = S.dEll := by
      rw [← hv_zero, dAlpha_zero] at hd_hi
      exact le_antisymm hd_hi hd_lo
    let δ := min S.vBar (ε / 2)
    have hδ_pos : 0 < δ := lt_min S.vBar_pos (half_pos hε)
    let y := stateVec S.dEll δ
    refine ⟨y, mem_disallowedR_iff.mpr ⟨⟨by simp [y], ?_⟩, ⟨by simp [y, hδ_pos.le],
      by simp [y, δ]⟩⟩, ?_⟩
    · simp only [y, dCoord_stateVec, vCoord_stateVec]
      exact dEll_lt_dAlpha_of_ne_zero S hδ_pos.ne'
    · have hx_eq : x = stateVec S.dEll 0 := by
        rw [← stateVec_eta x, hd_eq, ← hv_zero]
      rw [hx_eq, dist_eq_norm, stateVec_sub, sub_self, zero_sub, EuclideanSpace.norm_eq]
      have hnorm : Real.sqrt (∑ i : Fin 2, ‖(stateVec 0 (-δ)) i‖ ^ 2) = δ := by
        simp [stateVec_def, Fin.sum_univ_two, Real.sqrt_sq hδ_pos.le]
      rw [hnorm]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · -- When `v > 0`, `S.dEll < dAlpha S v`; pull `d` slightly below `dAlpha S v` if needed.
    have hgap : S.dEll < dAlpha S (vCoord x) := dEll_lt_dAlpha_of_ne_zero S hv_pos.ne'
    let η := min ((dAlpha S (vCoord x) - S.dEll) / 2) (ε / 2)
    let d' := min (dCoord x) (dAlpha S (vCoord x) - η)
    let y := stateVec d' (vCoord x)
    have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr hgap)) (half_pos hε)
    have hη_le1 : η ≤ (dAlpha S (vCoord x) - S.dEll) / 2 := min_le_left _ _
    have hd'_lo : S.dEll ≤ d' := le_min hd_lo (by linarith)
    have hd'_lt : d' < dAlpha S (vCoord x) :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨y, mem_disallowedR_iff.mpr ⟨⟨by simp [y, hd'_lo], by simpa [y] using hd'_lt⟩,
      by simp [y, hv_lo, hv_hi]⟩, ?_⟩
    have hx_eq : x = stateVec (dCoord x) (vCoord x) := (stateVec_eta x).symm
    have hd'_le_x : d' ≤ dCoord x := min_le_left _ _
    have hx_sub_le : dCoord x - d' ≤ ε / 2 := by
      have h1 : dAlpha S (vCoord x) - η ≤ d' ∨ d' = dCoord x := by
        by_cases h : dCoord x ≤ dAlpha S (vCoord x) - η
        · exact Or.inr (min_eq_left h)
        · exact Or.inl (min_eq_right (le_of_not_ge h)).ge
      rcases h1 with h1 | h1
      · have hle_eps : dCoord x - d' ≤ η := by linarith [hd_hi]
        exact hle_eps.trans (min_le_right _ _)
      · rw [h1, sub_self]; exact (half_pos hε).le
    rw [hx_eq, dist_eq_norm, stateVec_sub, sub_self, EuclideanSpace.norm_eq]
    have hnn : 0 ≤ dCoord x - d' := sub_nonneg.mpr hd'_le_x
    have hnorm : Real.sqrt (∑ i : Fin 2, ‖(stateVec (dCoord x - d') 0) i‖ ^ 2) =
        dCoord x - d' := by
      simp [stateVec_def, Fin.sum_univ_two, Real.sqrt_sq hnn]
    rw [hnorm]
    exact hx_sub_le.trans_lt (half_lt_self hε)

end Papers.arxiv_2201_04521
