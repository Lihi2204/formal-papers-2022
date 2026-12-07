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

public import PaperLib.Analysis.Viscosity.DiscontinuousHJ
public import Papers.arxiv_2201_04521.PhaseYRBoundaries

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Discontinuous HJB and Yellow Jumps

Formalizes the discontinuous backward-time Hamilton–Jacobi–Bellman viscosity characterization
(`eqn:hjb_timedep`) on the feasible yellow/red open domains `openFeasiblePhaseY` and
`openFeasiblePhaseR`, together with the yellow-phase jump discontinuity theorem along
$d = d_\beta(v, t)$ and Example 3 separation (`examples.tex:53–80`) from Mallory E. Gaspard and
Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`,
CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.openFeasiblePhaseR`, `openFeasiblePhaseY`,
  `isDiscontinuousBackwardHJSolutionOnSet_traffic_of_dpp`,
  `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue`,
  `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue_Y`,
  `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue_R`.
* `Papers.arxiv_2201_04521.phaseYRValue_ge_waitingLowerBound_of_gt_dBeta`,
  `not_continuousAt_phaseYRValue_on_dBeta`, `dBeta_equalWeightSignal_example3`,
  `example3_cost_separation`, `not_continuousAt_phaseYRValue_example3`.

## Source correspondence

* `problem_formulation.tex` lines 108–170 (`eqn:hjb_timedep`).
* `examples.tex` lines 52–81 (Example 3).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

/-! ### Discontinuous Time-Dependent HJB Viscosity Solution (`eqn:hjb_timedep`) -/

private lemma uscEnvelopeOn_le_of_eventually_le {X : Type*} [TopologicalSpace X] {Q : Set X}
    {v : X → ℝ} {q₀ : X} (hq₀ : q₀ ∈ Q) {M : ℝ} (hev : ∀ᶠ q in 𝓝[Q] q₀, v q ≤ M) :
    Viscosity.uscEnvelopeOn Q v q₀ ≤ M := by
  have hne : (𝓝[Q] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hq₀)
  have hpure : pure q₀ ≤ 𝓝[Q] q₀ := le_inf (pure_le_nhds q₀) (le_principal_iff.mpr hq₀)
  have hlo : (v q₀ : EReal) ≤ Viscosity.uscEnvelopeERealOn Q v q₀ := by
    rw [Viscosity.uscEnvelopeERealOn_def]
    calc (v q₀ : EReal) = Filter.limsup (fun y ↦ (v y : EReal)) (pure q₀) := by simp
      _ ≤ Filter.limsup (fun y ↦ (v y : EReal)) (𝓝[Q] q₀) :=
        Filter.limsup_le_limsup_of_le hpure (by isBoundedDefault) (by isBoundedDefault)
  have hhi : Viscosity.uscEnvelopeERealOn Q v q₀ ≤ (M : EReal) := by
    rw [Viscosity.uscEnvelopeERealOn_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault)
      (hev.mono fun _ hy ↦ EReal.coe_le_coe_iff.mpr hy)
  have hne_top : Viscosity.uscEnvelopeERealOn Q v q₀ ≠ ⊤ :=
    (lt_of_le_of_lt hhi (EReal.coe_lt_top M)).ne
  have hne_bot : Viscosity.uscEnvelopeERealOn Q v q₀ ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe (v q₀)) hlo).ne'
  rw [Viscosity.uscEnvelopeOn_def]
  exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hne_top hne_bot).trans_le hhi)

private lemma exists_near_lt_lscEnvelopeOn_add {X : Type*} [PseudoMetricSpace X] {Q : Set X}
    (_hQ : IsOpen Q) {v : X → ℝ} {q₀ : X} (hq₀ : q₀ ∈ Q) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ q ∈ Q, dist q q₀ < ρ ∧ v q < Viscosity.lscEnvelopeOn Q v q₀ + δ := by
  by_contra hnot; push Not at hnot
  have hev : ∀ᶠ q in 𝓝[Q] q₀, -v q ≤ -(Viscosity.lscEnvelopeOn Q v q₀ + δ) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀ hρ), self_mem_nhdsWithin]
      with q hq_ball hq_Q
    linarith [hnot q hq_Q (Metric.mem_ball.mp hq_ball)]
  have hle := uscEnvelopeOn_le_of_eventually_le hq₀ hev
  linarith [Viscosity.lscEnvelopeOn_eq_neg_uscEnvelopeOn Q v q₀]

private lemma fderiv_uncurry_apply_pair {φ : ℝ → StateVec → ℝ} {t₀ : ℝ} {x₀ : StateVec}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) (dt : ℝ) (dx : StateVec) :
    fderiv ℝ (Function.uncurry φ) (t₀, x₀) (dt, dx) =
      dt * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, dx⟫_ℝ := by
  have hsplit : (dt, dx) = dt • ((1 : ℝ), (0 : StateVec)) + ((0 : ℝ), dx) := by simp
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hd_t : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hφ.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv
  have hd_x : ⟪gradient (φ t₀) x₀, dx⟫_ℝ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (0, dx) := by
    have hinr : HasFDerivAt (fun x : StateVec ↦ (t₀, x))
        (ContinuousLinearMap.inr ℝ ℝ StateVec) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hs : HasFDerivAt (φ t₀)
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ StateVec)) x₀ :=
      hφ.hasFDerivAt.comp x₀ hinr
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hs.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hd_t, hd_x]

private lemma norm_dynField_sub_le (y x₀ : StateVec) (b : ℝ) :
    ‖dynField y b - dynField x₀ b‖ ≤ ‖y - x₀‖ := by
  have hsq : ‖dynField y b - dynField x₀ b‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    conv_lhs =>
      rw [dynField_apply, dynField_apply, stateVec_sub, inner_stateVec]
    conv_rhs =>
      rw [← stateVec_eta y, ← stateVec_eta x₀, stateVec_sub, inner_stateVec]
    nlinarith [sq_nonneg (dCoord y - dCoord x₀)]
  nlinarith [norm_nonneg (dynField y b - dynField x₀ b), norm_nonneg (y - x₀)]

/-- Reusable discontinuous backward-time HJB dynamic-programming bridge for traffic-signal value
functions `(t, x) ↦ u t x` on any open space-time region `Q ⊆ ℝ × StateVec`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_traffic_of_dpp {S : TrafficSignal}
    {Q : Set (ℝ × StateVec)} (hQ_open : IsOpen Q) {u : ℝ → StateVec → ℝ}
    (hbdd : Viscosity.IsLocallyBoundedOn Q (Function.uncurry u))
    (hdpp_sub : ∀ t x τ, 0 < τ → ∀ a ∈ controlSet S,
      (∀ s ∈ Set.Icc 0 τ, (t + s, odeTraj t x (fun _ ↦ a) (t + s)) ∈ Q) →
      u t x ≤ runningCost S x a * τ + u (t + τ) (odeTraj t x (fun _ ↦ a) (t + τ)))
    (hdpp_sup : ∀ t x τ, 0 < τ →
      (∀ z, dist z (t, x) ≤ (1 + S.vBar + max S.alpha S.beta) * τ → z ∈ Q) →
      ∀ ε > 0, ∃ a : ℝ → ℝ, Measurable a ∧ (∀ s, a s ∈ controlSet S) ∧
        (∀ s ∈ Set.Icc t (t + τ), |vCoord (odeTraj t x a s)| ≤ S.vBar) ∧
        (∫ s in t..(t + τ), runningCost S (odeTraj t x a s) (a s)) +
          u (t + τ) (odeTraj t x a (t + τ)) ≤ u t x + ε) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S)) Q u := by
  rw [Viscosity.isDiscontinuousBackwardHJSolutionOnSet_iff]
  refine ⟨hbdd, ?_, ?_⟩
  · refine Viscosity.isBackwardHJSubsolutionOnSet_of_suboptimality (controlSet_nonempty S)
      fun t₀ x₀ hq₀ a ha ↦ ?_
    let Φ : ℝ × (ℝ × StateVec) → ℝ × StateVec := fun p ↦
      (p.2.1 + p.1, stateVec (dCoord p.2.2 - vCoord p.2.2 * p.1 - a / 2 * p.1 ^ 2)
        (vCoord p.2.2 + a * p.1))
    have hΦ_eq : ∀ s q, Φ (s, q) = (q.1 + s, odeTraj q.1 q.2 (fun _ ↦ a) (q.1 + s)) :=
      fun s q ↦ by
        dsimp [Φ]
        congr 1
        conv_rhs => rw [← stateVec_eta q.2, odeTraj_const]
        simp
    have hΦ_cont : Continuous Φ := by
      have hc_t : Continuous (fun p : ℝ × (ℝ × StateVec) ↦ p.2.1 + p.1) :=
        (continuous_fst.comp continuous_snd).add continuous_fst
      have hc_d : Continuous (fun p : ℝ × (ℝ × StateVec) ↦ dCoord p.2.2) :=
        continuous_dCoord.comp (continuous_snd.comp continuous_snd)
      have hc_v : Continuous (fun p : ℝ × (ℝ × StateVec) ↦ vCoord p.2.2) :=
        continuous_vCoord.comp (continuous_snd.comp continuous_snd)
      have hc_coord1 : Continuous (fun p : ℝ × (ℝ × StateVec) ↦
          dCoord p.2.2 - vCoord p.2.2 * p.1 - a / 2 * p.1 ^ 2) :=
        (hc_d.sub (hc_v.mul continuous_fst)).sub (continuous_const.mul (continuous_fst.pow 2))
      have hc_coord2 : Continuous (fun p : ℝ × (ℝ × StateVec) ↦ vCoord p.2.2 + a * p.1) :=
        hc_v.add (continuous_const.mul continuous_fst)
      exact hc_t.prodMk (continuous_stateVec.comp (hc_coord1.prodMk hc_coord2))
    have h0_mem : (0, (t₀, x₀)) ∈ Φ ⁻¹' Q := by
      simpa [hΦ_eq 0 (t₀, x₀), odeTraj_self] using hq₀
    obtain ⟨r₀, hr₀, hball_Φ⟩ := Metric.isOpen_iff.mp (hQ_open.preimage hΦ_cont) _ h0_mem
    refine ⟨odeTraj 0 x₀ (fun _ ↦ a), odeTraj_self 0 x₀ (fun _ ↦ a),
      by simpa [odeTraj_self] using (hasDerivAt_odeTraj_const 0 x₀ a 0).hasDerivWithinAt,
      by simp only [runningCost_apply]; exact continuous_const.continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with τ hτ
    have hγ_eq : ∀ q : ℝ × StateVec, Φ (τ, q) =
        (q.1 + τ, odeTraj q.1 q.2 (fun _ ↦ a) (q.1 + τ)) := hΦ_eq τ
    have hγ0_eq : odeTraj t₀ x₀ (fun _ ↦ a) (t₀ + τ) = odeTraj 0 x₀ (fun _ ↦ a) τ := by
      have hs := odeTraj_shift 0 t₀ τ x₀ (fun _ ↦ a)
      simpa [zero_add, add_comm] using hs
    have hΦτ_mem : ∀ q, dist q (t₀, x₀) < r₀ → ∀ s ∈ Set.Icc 0 τ, Φ (s, q) ∈ Q :=
      fun q hq s hs ↦ hball_Φ (Metric.mem_ball.mpr (by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact max_lt (lt_of_le_of_lt hs.2 hτ.2) hq))
    have hq₀_ΦQ : (t₀ + τ, odeTraj 0 x₀ (fun _ ↦ a) τ) ∈ Q := by
      have h1 := hΦτ_mem (t₀, x₀) (by simp [hr₀]) τ ⟨hτ.1.le, le_rfl⟩
      rwa [hγ_eq, hγ0_eq] at h1
    refine ⟨hq₀_ΦQ, intervalIntegrable_runningCost (t := 0) (x := x₀) measurable_const
      (fun _ ↦ ha) 0 τ, ?_⟩
    have hint_eq : ∫ r in (0 : ℝ)..τ, runningCost S (odeTraj 0 x₀ (fun _ ↦ a) r) a =
        runningCost S x₀ a * τ := by
      simp [runningCost_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hint_eq]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have husc := Viscosity.upperSemicontinuousOn_uscEnvelopeOn hbdd _ hq₀_ΦQ
      (Viscosity.uscEnvelopeOn Q (Function.uncurry u) (t₀ + τ, odeTraj 0 x₀ (fun _ ↦ a) τ) + ε)
      (lt_add_of_pos_right _ hε)
    have hΦτ_cont : Continuous (fun q ↦ Φ (τ, q)) :=
      hΦ_cont.comp (continuous_const.prodMk continuous_id)
    have hΦτ_tend : Tendsto (fun q ↦ Φ (τ, q)) (𝓝[Q] (t₀, x₀))
        (𝓝[Q] (t₀ + τ, odeTraj 0 x₀ (fun _ ↦ a) τ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun q ↦ Φ (τ, q)) (𝓝[Q] (t₀, x₀)) (𝓝 (Φ (τ, (t₀, x₀)))) :=
          hΦτ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Q))
        rwa [hγ_eq, hγ0_eq] at hc
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (t₀, x₀) hr₀)] with q hq
        exact hΦτ_mem q (Metric.mem_ball.mp hq) τ ⟨hτ.1.le, le_rfl⟩
    refine uscEnvelopeOn_le_of_eventually_le hq₀ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (t₀, x₀) hr₀),
      hΦτ_tend.eventually husc] with q hq_ball hq_usc
    have hstep := hdpp_sub q.1 q.2 τ hτ.1 a ha fun s hs ↦ by
      simpa [hΦ_eq s q] using hΦτ_mem q (Metric.mem_ball.mp hq_ball) s hs
    have hself := Viscosity.le_uscEnvelopeOn_self hbdd
      (by simpa [hγ_eq] using hΦτ_mem q (Metric.mem_ball.mp hq_ball) τ ⟨hτ.1.le, le_rfl⟩)
    change u (q.1 + τ) (odeTraj q.1 q.2 (fun _ ↦ a) (q.1 + τ)) ≤
      Viscosity.uscEnvelopeOn Q (Function.uncurry u)
        (q.1 + τ, odeTraj q.1 q.2 (fun _ ↦ a) (q.1 + τ)) at hself
    rw [runningCost_apply] at hstep ⊢
    rw [← runningCost_apply S x₀ a] at *
    rw [hγ_eq] at hq_usc
    change u q.1 q.2 ≤ _
    linarith
  · rw [Viscosity.isBackwardHJSupersolutionOnSet_iff]
    intro t₀ x₀ φ hφ ht
    rcases TauCeti.PDE.touchesFromBelowOn_iff.mp ht with ⟨hq₀, heq, hle⟩
    set b₀ : ℝ := deriv (fun t ↦ φ t x₀) t₀
    set p₀ : StateVec := gradient (φ t₀) x₀
    by_contra hlt; push Not at hlt
    set η₀ : ℝ :=
      (b₀ - Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S) x₀ p₀) / 3
    have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
    have hslice_cont : Continuous (fun b : ℝ ↦ -⟪p₀, dynField x₀ b⟫_ℝ - runningCost S x₀ b) :=
      (((innerSL ℝ p₀).continuous.comp
        (continuous_dynField.comp (continuous_const.prodMk continuous_id))).neg).sub
        ((continuous_runningCost S).comp (continuous_const.prodMk continuous_id))
    have hbdd_U :
        BddAbove ((fun b ↦ -⟪p₀, dynField x₀ b⟫_ℝ - runningCost S x₀ b) '' controlSet S) :=
      ((isCompact_controlSet S).image hslice_cont).bddAbove
    have hall_3η : ∀ b ∈ controlSet S, 3 * η₀ ≤ b₀ + runningCost S x₀ b + ⟪p₀, dynField x₀ b⟫_ℝ :=
      fun b hb ↦ by
        have hs : -⟪p₀, dynField x₀ b⟫_ℝ - runningCost S x₀ b ≤
            Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S) x₀ p₀ := by
          rw [Viscosity.bellmanHamiltonian_def]; exact le_csSup hbdd_U ⟨b, hb, rfl⟩
        dsimp [η₀]; linarith
    obtain ⟨r_Q, hr_Q, hball_Q⟩ := Metric.isOpen_iff.mp hQ_open (t₀, x₀) hq₀
    obtain ⟨W_t, hWt_open, hq₀Wt, hWt_sub⟩ := mem_nhdsWithin.mp hle
    obtain ⟨r_t, hr_t, hball_t⟩ := Metric.isOpen_iff.mp hWt_open (t₀, x₀) hq₀Wt
    let M : ℝ := 1 + S.vBar + max S.alpha S.beta
    have hM_pos : 0 < M := by
      have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
      dsimp [M]; positivity
    have h1M_pos : 0 < 1 + M := by linarith
    let c_err : ℝ := η₀ / (4 * (1 + M))
    have hc_pos : 0 < c_err := div_pos hη₀ (by positivity)
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    obtain ⟨r_φ, hr_φ, hball_φ⟩ :=
      Metric.eventually_nhds_iff.mp (hφ_diff.hasFDerivAt.isLittleO.bound hc_pos)
    let r_x : ℝ := η₀ / (‖p₀‖ + 1)
    have hr_x : 0 < r_x := div_pos hη₀ (by positivity)
    let r_all : ℝ := min (r_Q / 2) (min r_t (min r_φ r_x))
    have hr_all : 0 < r_all :=
      lt_min (half_pos hr_Q) (lt_min hr_t (lt_min hr_φ hr_x))
    let τ : ℝ := r_all / (2 * (1 + M))
    have hτ_pos : 0 < τ := div_pos hr_all (by positivity)
    have h1Mτ_lt : (1 + M) * τ < r_all := by
      have h1 : (1 + M) * τ = r_all / 2 := by dsimp [τ]; field_simp [h1M_pos.ne']
      linarith
    let L_φ := fderiv ℝ (Function.uncurry φ) (t₀, x₀)
    let ρ : ℝ := min τ ((η₀ / 4) * τ / (‖L_φ‖ + 1))
    have hρ_pos : 0 < ρ := lt_min hτ_pos (div_pos (by positivity) (by positivity))
    obtain ⟨qk, hqk_Q, hqk_dist, hqk_val⟩ :=
      exists_near_lt_lscEnvelopeOn_add hQ_open (v := Function.uncurry u) hq₀ hρ_pos
        (show 0 < (η₀ / 4) * τ by positivity)
    have hqk_ball_M : ∀ z, dist z qk ≤ M * τ → z ∈ Q := fun z hz ↦ hball_Q (Metric.mem_ball.mpr (by
      have hd : dist z (t₀, x₀) < (1 + M) * τ := by
        calc dist z (t₀, x₀) ≤ dist z qk + dist qk (t₀, x₀) := dist_triangle _ _ _
          _ < M * τ + ρ := add_lt_add_of_le_of_lt hz hqk_dist
          _ ≤ M * τ + τ := add_le_add_right (min_le_left _ _) _
          _ = (1 + M) * τ := by ring
      exact hd.trans (h1Mτ_lt.trans_le ((min_le_left _ _).trans (half_lt_self hr_Q).le))))
    obtain ⟨a, ha_m, ha_c, hv_bdd, hdpp_le⟩ :=
      hdpp_sup qk.1 qk.2 τ hτ_pos hqk_ball_M ((η₀ / 4) * τ) (by positivity)
    let y : ℝ → StateVec := odeTraj qk.1 qk.2 a
    have hdist_seg : ∀ s ∈ Set.Icc qk.1 (qk.1 + τ),
        dist (s, y s) qk ≤ M * τ ∧ dist (s, y s) (t₀, x₀) < r_all := fun s hs ↦ by
      have hd_y := dist_odeTraj_sub_le ha_m ha_c hs.1 fun θ hθ ↦
        hv_bdd θ ⟨hθ.1, hθ.2.trans hs.2⟩
      have hd_qk : dist (s, y s) qk ≤ M * τ := by
        rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        refine max_le (by dsimp [M]; nlinarith [hs.2, S.vBar_pos,
          S.alpha_pos.le.trans (le_max_left S.alpha S.beta)]) ?_
        have hle1 : (S.vBar + max S.alpha S.beta) * (s - qk.1) ≤ M * τ := by
          have hnn : 0 ≤ S.vBar + max S.alpha S.beta := by
            have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
            positivity
          calc (S.vBar + max S.alpha S.beta) * (s - qk.1)
              ≤ (S.vBar + max S.alpha S.beta) * τ :=
                mul_le_mul_of_nonneg_left (by linarith [hs.2]) hnn
            _ ≤ M * τ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hτ_pos.le
        exact hd_y.trans hle1
      refine ⟨hd_qk, ?_⟩
      calc dist (s, y s) (t₀, x₀) ≤ dist (s, y s) qk + dist qk (t₀, x₀) := dist_triangle _ _ _
        _ < M * τ + ρ := add_lt_add_of_le_of_lt hd_qk hqk_dist
        _ ≤ (1 + M) * τ := by linarith [min_le_left τ ((η₀ / 4) * τ / (‖L_φ‖ + 1))]
        _ < r_all := h1Mτ_lt
    let q₁ : ℝ × StateVec := (qk.1 + τ, y (qk.1 + τ))
    have hq₁_seg := hdist_seg (qk.1 + τ) ⟨by linarith, le_rfl⟩
    have hq₁_Q : q₁ ∈ Q := hqk_ball_M q₁ hq₁_seg.1
    have hφ_le_u : φ (qk.1 + τ) (y (qk.1 + τ)) ≤ u (qk.1 + τ) (y (qk.1 + τ)) := by
      have h1 : φ q₁.1 q₁.2 ≤ Viscosity.lscEnvelopeOn Q (Function.uncurry u) q₁ :=
        hWt_sub ⟨hball_t (hq₁_seg.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hq₁_Q⟩
      exact h1.trans (Viscosity.lscEnvelopeOn_le_self hbdd hq₁_Q)
    have hfrechet := hball_φ (hq₁_seg.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hL_split : L_φ (q₁ - (t₀, x₀)) =
        τ * b₀ + ⟪p₀, y (qk.1 + τ) - qk.2⟫_ℝ + L_φ (qk - (t₀, x₀)) := by
      have hsub : q₁ - (t₀, x₀) = (τ, y (qk.1 + τ) - qk.2) + (qk - (t₀, x₀)) := by
        ext <;> simp [q₁]; ring
      rw [hsub, map_add, fderiv_uncurry_apply_pair hφ_diff]
    have hL_qk_le : |L_φ (qk - (t₀, x₀))| ≤ (η₀ / 4) * τ := by
      rw [← Real.norm_eq_abs]
      calc ‖L_φ (qk - (t₀, x₀))‖ ≤ ‖L_φ‖ * ‖qk - (t₀, x₀)‖ := L_φ.le_opNorm _
        _ ≤ (‖L_φ‖ + 1) * ρ := by
          rw [← dist_eq_norm]
          exact mul_le_mul (by linarith) hqk_dist.le dist_nonneg (by positivity)
        _ ≤ (‖L_φ‖ + 1) * ((η₀ / 4) * τ / (‖L_φ‖ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (η₀ / 4) * τ := mul_div_cancel₀ _ (by positivity)
    have herr_le : c_err * ‖q₁ - (t₀, x₀)‖ ≤ (η₀ / 4) * τ := by
      have hn : ‖q₁ - (t₀, x₀)‖ ≤ (1 + M) * τ := by
        rw [← dist_eq_norm]
        calc dist q₁ (t₀, x₀) ≤ dist q₁ qk + dist qk (t₀, x₀) := dist_triangle _ _ _
          _ ≤ M * τ + τ := add_le_add hq₁_seg.1 (hqk_dist.le.trans (min_le_left _ _))
          _ = (1 + M) * τ := by ring
      calc c_err * ‖q₁ - (t₀, x₀)‖ ≤ c_err * ((1 + M) * τ) :=
          mul_le_mul_of_nonneg_left hn hc_pos.le
        _ = (η₀ / 4) * τ := by dsimp [c_err]; field_simp [h1M_pos.ne']
    rw [Real.norm_eq_abs, hL_split] at hfrechet
    have hφ_lower : τ * b₀ + ⟪p₀, y (qk.1 + τ) - qk.2⟫_ℝ - (η₀ / 2) * τ ≤
        φ (qk.1 + τ) (y (qk.1 + τ)) - φ t₀ x₀ := by
      have h1 := (abs_le.mp hfrechet).1
      have h2 := (abs_le.mp hL_qk_le).1
      change -(c_err * ‖q₁ - (t₀, x₀)‖) ≤
        φ (qk.1 + τ) (y (qk.1 + τ)) - φ t₀ x₀ -
          (τ * b₀ + ⟪p₀, y (qk.1 + τ) - qk.2⟫_ℝ + L_φ (qk - (t₀, x₀))) at h1
      linarith
    obtain ⟨hf_int, hode⟩ := odeTraj_sub_eq_integral ha_m ha_c (qk.1 + τ) (t := qk.1) (x := qk.2)
    have hinner_eq : ⟪p₀, y (qk.1 + τ) - qk.2⟫_ℝ =
        ∫ s in qk.1..(qk.1 + τ), ⟪p₀, dynField (y s) (a s)⟫_ℝ := by
      dsimp [y]; rw [hode]
      exact ((innerSL ℝ p₀).intervalIntegral_comp_comm hf_int).symm
    have hpf_int : IntervalIntegrable (fun s ↦ ⟪p₀, dynField (y s) (a s)⟫_ℝ)
        volume qk.1 (qk.1 + τ) := by
      rw [intervalIntegrable_iff] at hf_int ⊢
      exact (innerSL ℝ p₀).integrableOn_comp hf_int
    have hL_int := intervalIntegrable_runningCost (t := qk.1) (x := qk.2) ha_m ha_c qk.1 (qk.1 + τ)
    have hpt_ge : ∀ s ∈ Set.Icc qk.1 (qk.1 + τ),
        2 * η₀ ≤ b₀ + runningCost S (y s) (a s) + ⟪p₀, dynField (y s) (a s)⟫_ℝ := fun s hs ↦ by
      have hdx : ‖y s - x₀‖ < r_x := by
        rw [← dist_eq_norm]
        exact (le_max_right _ _).trans_lt ((hdist_seg s hs).2.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hdiff : |⟪p₀, dynField (y s) (a s)⟫_ℝ - ⟪p₀, dynField x₀ (a s)⟫_ℝ| ≤ η₀ := by
        rw [← inner_sub_right]
        calc |⟪p₀, dynField (y s) (a s) - dynField x₀ (a s)⟫_ℝ|
            ≤ ‖p₀‖ * ‖dynField (y s) (a s) - dynField x₀ (a s)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖p₀‖ + 1) * r_x :=
            mul_le_mul (by linarith) ((norm_dynField_sub_le _ _ _).trans hdx.le)
              (norm_nonneg _) (by positivity)
          _ = η₀ := mul_div_cancel₀ _ (by positivity)
      have hbase := hall_3η (a s) (ha_c s)
      rw [runningCost_apply] at hbase ⊢
      linarith [(abs_le.mp hdiff).1]
    have hint_ge := intervalIntegral.integral_mono_on (by linarith : qk.1 ≤ qk.1 + τ)
      intervalIntegrable_const ((intervalIntegrable_const.add hL_int).add hpf_int) hpt_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_add (intervalIntegrable_const.add hL_int) hpf_int,
      intervalIntegral.integral_add intervalIntegrable_const hL_int,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, ← hinner_eq] at hint_ge
    change Viscosity.lscEnvelopeOn Q (Function.uncurry u) (t₀, x₀) = φ t₀ x₀ at heq
    change u qk.1 qk.2 <
      Viscosity.lscEnvelopeOn Q (Function.uncurry u) (t₀, x₀) + (η₀ / 4) * τ at hqk_val
    nlinarith [hη₀, hτ_pos, hint_ge, hφ_lower, hφ_le_u, hdpp_le, hqk_val, heq]

/-- Open feasible space-time region during Phase $R$: `(t, x)` with `t ∈ (T_R, T_G)`,
`x ∈ openSpatialDomain S`, and either `d < d_ℓ` or `d_α(v) < d`. -/
def openFeasiblePhaseR (S : TrafficSignal) (tY : ℝ) : Set (ℝ × StateVec) :=
  {p | p.1 ∈ Set.Ioo (tR S tY) (tG S tY) ∧ p.2 ∈ openSpatialDomain S ∧
    (dCoord p.2 < S.dEll ∨ dAlpha S (vCoord p.2) < dCoord p.2)}

/-- Open feasible space-time region during Phase $Y$: `(t, x)` with `t ∈ (T_Y, T_R)`,
`x ∈ openSpatialDomain S`, and `x ∉ disallowedY S tY t` (includes the jump curve `d = d_β(v, t)`
whenever `d_α(v) < d_β(v, t)`). -/
def openFeasiblePhaseY (S : TrafficSignal) (tY : ℝ) : Set (ℝ × StateVec) :=
  {p | p.1 ∈ Set.Ioo tY (tR S tY) ∧ p.2 ∈ openSpatialDomain S ∧ p.2 ∉ disallowedY S tY p.1}

lemma openFeasiblePhaseR_def (S : TrafficSignal) (tY : ℝ) :
    openFeasiblePhaseR S tY =
      {p | p.1 ∈ Set.Ioo (tR S tY) (tG S tY) ∧ p.2 ∈ openSpatialDomain S ∧
        (dCoord p.2 < S.dEll ∨ dAlpha S (vCoord p.2) < dCoord p.2)} := by
  have _ := S; rw [openFeasiblePhaseR]

lemma openFeasiblePhaseY_def (S : TrafficSignal) (tY : ℝ) :
    openFeasiblePhaseY S tY =
      {p | p.1 ∈ Set.Ioo tY (tR S tY) ∧ p.2 ∈ openSpatialDomain S ∧
        p.2 ∉ disallowedY S tY p.1} := by
  have _ := S; rw [openFeasiblePhaseY]

@[simp, grind =] lemma mem_openFeasiblePhaseR_iff {S : TrafficSignal} {tY : ℝ}
    {p : ℝ × StateVec} :
    p ∈ openFeasiblePhaseR S tY ↔
      p.1 ∈ Set.Ioo (tR S tY) (tG S tY) ∧ p.2 ∈ openSpatialDomain S ∧
        (dCoord p.2 < S.dEll ∨ dAlpha S (vCoord p.2) < dCoord p.2) := by
  rw [openFeasiblePhaseR_def]; rfl

@[simp, grind =] lemma mem_openFeasiblePhaseY_iff {S : TrafficSignal} {tY : ℝ}
    {p : ℝ × StateVec} :
    p ∈ openFeasiblePhaseY S tY ↔
      p.1 ∈ Set.Ioo tY (tR S tY) ∧ p.2 ∈ openSpatialDomain S ∧ p.2 ∉ disallowedY S tY p.1 := by
  rw [openFeasiblePhaseY_def]; rfl

theorem isOpen_openFeasiblePhaseR (S : TrafficSignal) (tY : ℝ) :
    IsOpen (openFeasiblePhaseR S tY) := by
  have heq : openFeasiblePhaseR S tY =
      (Prod.fst ⁻¹' Set.Ioo (tR S tY) (tG S tY)) ∩
        ((Prod.snd ⁻¹' openSpatialDomain S) ∩
          {p : ℝ × StateVec | dCoord p.2 < S.dEll ∨ dAlpha S (vCoord p.2) < dCoord p.2}) := by
    ext p; rfl
  rw [heq]
  refine ((isOpen_Ioo : IsOpen (Set.Ioo (tR S tY) (tG S tY))).preimage continuous_fst).inter
    (((isOpen_openSpatialDomain S).preimage continuous_snd).inter ?_)
  exact (isOpen_lt (continuous_dCoord.comp continuous_snd) continuous_const).union
    (isOpen_lt ((continuous_dAlpha S).comp (continuous_vCoord.comp continuous_snd))
      (continuous_dCoord.comp continuous_snd))

theorem isOpen_openFeasiblePhaseY (S : TrafficSignal) (tY : ℝ) :
    IsOpen (openFeasiblePhaseY S tY) := by
  have heq : openFeasiblePhaseY S tY =
      (Prod.fst ⁻¹' Set.Ioo tY (tR S tY)) ∩
        ((Prod.snd ⁻¹' openSpatialDomain S) ∩
          {p : ℝ × StateVec |
            dCoord p.2 < dBeta S tY (vCoord p.2) p.1 ∨
              dAlpha S (vCoord p.2) < dCoord p.2}) := by
    ext p
    simp only [mem_openFeasiblePhaseY_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, mem_disallowedY_iff, Set.mem_Icc]
    refine and_congr_right fun _ ↦ and_congr_right fun hp2 ↦ ?_
    have hv := Set.Ioo_subset_Icc_self (mem_openSpatialDomain_iff.mp hp2).2
    constructor
    · intro hnot
      by_contra hcon
      push Not at hcon
      exact hnot ⟨⟨hcon.1, hcon.2⟩, hv⟩
    · rintro (hlt | hgt) ⟨⟨hlo, hhi⟩, _⟩
      · exact hlt.not_ge hlo
      · exact hgt.not_ge hhi
  rw [heq]
  refine ((isOpen_Ioo : IsOpen (Set.Ioo tY (tR S tY))).preimage continuous_fst).inter
    (((isOpen_openSpatialDomain S).preimage continuous_snd).inter ?_)
  have hc_dB : Continuous (fun p : ℝ × StateVec ↦ dBeta S tY (vCoord p.2) p.1) :=
    (continuous_dBeta_uncurried S tY).comp ((continuous_vCoord.comp continuous_snd).prodMk
      continuous_fst)
  exact (isOpen_lt (continuous_dCoord.comp continuous_snd) hc_dB).union
    (isOpen_lt ((continuous_dAlpha S).comp (continuous_vCoord.comp continuous_snd))
      (continuous_dCoord.comp continuous_snd))

private lemma phaseYR_feasible_nonempty_and_bound {S : TrafficSignal} {tY : ℝ}
    {q : ℝ × StateVec} (hq : q ∈ openFeasiblePhaseY S tY ∪ openFeasiblePhaseR S tY) :
    (∃ a exitT, IsAdmissiblePhaseYR S tY q.1 q.2 a exitT) ∧
      phaseYRValue S tY q.2 q.1 ≤ phaseYRUniformBound S := by
  rcases hq with hqY | hqR
  · rcases mem_openFeasiblePhaseY_iff.mp hqY with ⟨ht, hx_op, hnd⟩
    have hx := openSpatialDomain_subset_spatialDomain S hx_op
    by_cases hdB : dCoord q.2 ≤ dBeta S tY (vCoord q.2) q.1
    · exact admissiblePhaseYR_crossing_of_le_dBeta ⟨ht.1.le, ht.2⟩ hx hdB
    · have hdA : dAlpha S (vCoord q.2) ≤ dCoord q.2 := by
        by_contra hlt
        exact hnd (mem_disallowedY_iff.mpr ⟨⟨le_of_not_ge hdB, le_of_not_ge hlt⟩,
          (mem_spatialDomain_iff.mp hx).2⟩)
      obtain ⟨hadm, hbd⟩ := admissiblePhaseYR_waiting_of_dAlpha_le
        ⟨ht.1.le, ht.2.le.trans (tR_lt_tG S tY).le⟩ hx hdA
      exact ⟨⟨_, _, hadm⟩, hbd⟩
  · rcases mem_openFeasiblePhaseR_iff.mp hqR with ⟨ht, hx_op, hdisj⟩
    have hx := openSpatialDomain_subset_spatialDomain S hx_op
    rcases hdisj with hd_lt | hdA_lt
    · obtain ⟨aG, TG, hadmG⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hx q.1
      rcases isAdmissiblePhaseG_iff.mp hadmG with ⟨hm, hc, htTG, hspG, hhitG, hpreG⟩
      let ex := min TG (tG S tY)
      have hadm : IsAdmissiblePhaseYR S tY q.1 q.2 aG ex :=
        isAdmissiblePhaseYR_mk hm hc (le_min htTG ht.2.le) (min_le_right _ _)
          (by by_cases h : TG ≤ tG S tY
              · exact Or.inr (by rw [show ex = TG from min_eq_left h]; exact hhitG)
              · exact Or.inl (min_eq_right (le_of_not_ge h)))
          (fun r hr ↦ hpreG r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩)
          (fun r hr ↦ hspG r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
          (Or.inl (isCrossingPhaseYR_iff.mpr (Or.inr ⟨ht.1, hd_lt⟩)))
      exact ⟨⟨aG, ex, hadm⟩,
        phaseYRValue_le_uniformBound_of_admissible ((tY_lt_tR S tY).le.trans ht.1.le) hadm⟩
    · obtain ⟨hadm, hbd⟩ := admissiblePhaseYR_waiting_of_dAlpha_le
        ⟨(tY_lt_tR S tY).le.trans ht.1.le, ht.2.le⟩ hx hdA_lt.le
      exact ⟨⟨_, _, hadm⟩, hbd⟩

/-- **Time-Dependent Discontinuous HJB Viscosity Theorem (`eqn:hjb_timedep`,
`problem_formulation.tex:112–116`)**: `(t, x) ↦ phaseYRValue S tY x t` is a discontinuous
backward-time Hamilton–Jacobi viscosity solution of
$-\partial_t u + H_{\mathrm{B}}(\x, \nabla_{\x} u) = 0$ on
`openFeasiblePhaseY S tY ∪ openFeasiblePhaseR S tY` (including across the yellow discontinuity
curve $d = d_\beta(v, t)$). -/
theorem isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue (S : TrafficSignal) (tY : ℝ) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (openFeasiblePhaseY S tY ∪ openFeasiblePhaseR S tY)
      (fun t x ↦ phaseYRValue S tY x t) := by
  let Q := openFeasiblePhaseY S tY ∪ openFeasiblePhaseR S tY
  have hQ_open : IsOpen Q := (isOpen_openFeasiblePhaseY S tY).union (isOpen_openFeasiblePhaseR S tY)
  have hQ_sub : ∀ q ∈ Q, q.1 < tG S tY ∧ q.2 ∈ openSpatialDomain S := by
    rintro q (hqY | hqR)
    · exact ⟨(mem_openFeasiblePhaseY_iff.mp hqY).1.2.trans (tR_lt_tG S tY),
        (mem_openFeasiblePhaseY_iff.mp hqY).2.1⟩
    · exact ⟨(mem_openFeasiblePhaseR_iff.mp hqR).1.2, (mem_openFeasiblePhaseR_iff.mp hqR).2.1⟩
  have hbdd : Viscosity.IsLocallyBoundedOn Q
      (Function.uncurry fun t x ↦ phaseYRValue S tY x t) := by
    rw [Viscosity.isLocallyBoundedOn_iff]
    refine fun q _ ↦ ⟨Q, self_mem_nhdsWithin, ⟨0, ?_⟩, ⟨phaseYRUniformBound S, ?_⟩⟩
    · rintro _ ⟨z, _, rfl⟩; exact phaseYRValue_nonneg S tY z.2 z.1
    · rintro _ ⟨z, hz, rfl⟩; exact (phaseYR_feasible_nonempty_and_bound hz).2
  refine isDiscontinuousBackwardHJSolutionOnSet_traffic_of_dpp hQ_open hbdd ?_ ?_
  · intro t x τ hτ a ha hseg
    have h0 := hseg 0 ⟨le_rfl, hτ.le⟩; simp only [add_zero, odeTraj_self] at h0
    have hτQ := hseg τ ⟨hτ.le, le_rfl⟩
    let yτ := odeTraj t x (fun _ ↦ a) (t + τ)
    obtain ⟨⟨a₀, ex₀, hadm₀⟩, _⟩ := phaseYR_feasible_nonempty_and_bound hτQ
    have hbdd_τ : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseYR S tY (t + τ) yτ b ex ∧
        c = phaseYRCost S tY yτ (t + τ) ex b} :=
      ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseYRCost_nonneg (isAdmissiblePhaseYR_iff.mp hb).2.2.1 b⟩
    rw [le_iff_forall_pos_lt_add]
    intro ε hε
    obtain ⟨_, ⟨a₁, ex₁, hadm₁, rfl⟩, hlt₁⟩ :=
      (csInf_lt_iff hbdd_τ ⟨_, a₀, ex₀, hadm₀, rfl⟩).mp
        (by rw [← phaseYRValue_def]; exact lt_add_of_pos_right _ hε)
    rcases isAdmissiblePhaseYR_iff.mp hadm₁ with
      ⟨ha₁_m, ha₁_c, htτ_ex₁, hex₁_tG, hexit₁, hpre₁, hsp₁, hbr₁⟩
    obtain ⟨hsp_m, hsp_c, hsp_1, hsp_2⟩ := odeTraj_splice (by linarith : t ≤ t + τ)
      measurable_const ha₁_m (fun _ ↦ ha) ha₁_c (x := x)
    let a_comb : ℝ → ℝ := fun s ↦ if s < t + τ then a else a₁ s
    have hadm_comb : IsAdmissiblePhaseYR S tY t x a_comb ex₁ := by
      refine isAdmissiblePhaseYR_mk hsp_m hsp_c (by linarith) hex₁_tG ?_ ?_ ?_ ?_
      · rcases hexit₁ with rfl | hd
        · exact Or.inl rfl
        · exact Or.inr (by dsimp only [a_comb]; rw [hsp_2 ex₁ htτ_ex₁]; exact hd)
      · intro r hr; by_cases hrτ : r ≤ t + τ
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrτ⟩]
          have hqr := hseg (r - t) ⟨by linarith [hr.1], by linarith⟩
          rw [show t + (r - t) = r by ring] at hqr
          exact (mem_openSpatialDomain_iff.mp (hQ_sub _ hqr).2).1.1
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrτ)]
          exact hpre₁ r ⟨le_of_not_ge hrτ, hr.2⟩
      · intro r hr; by_cases hrτ : r ≤ t + τ
        · dsimp only [a_comb]; rw [hsp_1 r ⟨hr.1, hrτ⟩]
          have hqr := hseg (r - t) ⟨by linarith [hr.1], by linarith⟩
          rw [show t + (r - t) = r by ring] at hqr
          exact openSpatialDomain_subset_spatialDomain S (hQ_sub _ hqr).2
        · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrτ)]
          exact hsp₁ r ⟨le_of_not_ge hrτ, hr.2⟩
      · rcases hτQ with hτY | hτR
        · have htτ_lt_R := (mem_openFeasiblePhaseY_iff.mp hτY).1.2
          rcases hbr₁ with hcr₁ | hwt₁
          · refine Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨by linarith, ?_⟩))
            rcases isCrossingPhaseYR_iff.mp hcr₁ with ⟨_, hmin | ⟨hleR, hdR, hvR⟩⟩ | ⟨hgt, _⟩
            · left; dsimp only [a_comb]
              rw [hsp_2 (min ex₁ (tR S tY)) (le_min htτ_ex₁ htτ_lt_R.le)]; exact hmin
            · right; dsimp only [a_comb]; rw [hsp_2 (tR S tY) htτ_lt_R.le]
              exact ⟨hleR, hdR, hvR⟩
            · linarith
          · refine Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ ?_)
            have hr_ge : tR S tY ≤ r := (le_max_right _ _).trans hr.1
            dsimp only [a_comb]; rw [hsp_2 r (htτ_lt_R.le.trans hr_ge)]
            exact isWaitingPhaseYR_iff.mp hwt₁ r ⟨max_le (htτ_lt_R.le.trans hr_ge) hr_ge, hr.2⟩
        · have ht_gt_R : tR S tY < t := by
            rcases h0 with h0Y | h0R
            · have ht_lt_R := (mem_openFeasiblePhaseY_iff.mp h0Y).1.2
              have htτ_gt_R := (mem_openFeasiblePhaseR_iff.mp hτR).1.1
              have hc : ContinuousOn (fun s : ℝ ↦ t + s) (Set.Icc 0 τ) := by fun_prop
              obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc hτ.le hc
                ⟨by simpa using ht_lt_R.le, htτ_gt_R.le⟩
              rcases hseg s hs_Icc with hsY | hsR
              · linarith [(mem_openFeasiblePhaseY_iff.mp hsY).1.2]
              · linarith [(mem_openFeasiblePhaseR_iff.mp hsR).1.1]
            · exact (mem_openFeasiblePhaseR_iff.mp h0R).1.1
          rcases h0.resolve_left fun h0Y ↦
              not_lt_of_ge (mem_openFeasiblePhaseY_iff.mp h0Y).1.2.le ht_gt_R with h0R
          rcases (mem_openFeasiblePhaseR_iff.mp h0R).2.2 with hd_lt | hd_A
          · exact Or.inl (isCrossingPhaseYR_iff.mpr (Or.inr ⟨ht_gt_R, hd_lt⟩))
          · have hyτ_nlt : ¬ dCoord yτ < S.dEll := by
              rcases (mem_openFeasiblePhaseR_iff.mp hτR).2.2 with hdτ_lt | hdτ_A
              · have hc_d : Continuous (fun s ↦ dCoord (odeTraj t x (fun _ ↦ a) (t + s))) :=
                  (continuous_dCoord.comp (continuous_odeTraj_of_mem_controlSet measurable_const
                    (fun _ ↦ ha))).comp (continuous_const.add continuous_id)
                have hd0_ge : S.dEll ≤ dCoord (odeTraj t x (fun _ ↦ a) (t + 0)) := by
                  rw [add_zero, odeTraj_self]
                  exact (dEll_le_dAlpha S _).trans hd_A.le
                obtain ⟨s, hs_Icc, hs_eq⟩ :=
                  intermediate_value_Icc' hτ.le hc_d.continuousOn ⟨hdτ_lt.le, hd0_ge⟩
                rcases hseg s hs_Icc with hsY | hsR
                · linarith [(mem_openFeasiblePhaseY_iff.mp hsY).1.2, ht_gt_R, hs_Icc.1]
                · rcases (mem_openFeasiblePhaseR_iff.mp hsR).2.2 with h1 | h2
                  · linarith
                  · linarith [dEll_le_dAlpha S (vCoord (odeTraj t x (fun _ ↦ a) (t + s)))]
              · exact not_lt_of_ge ((dEll_le_dAlpha S _).trans hdτ_A.le)
            have hnot_cr₁ : ¬ IsCrossingPhaseYR S tY (t + τ) yτ a₁ ex₁ := by
              rw [isCrossingPhaseYR_iff]
              rintro (⟨hle, _⟩ | ⟨_, hd⟩)
              · linarith
              · exact hyτ_nlt hd
            have hwt₁ := isWaitingPhaseYR_iff.mp (hbr₁.resolve_left hnot_cr₁)
            refine Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ ?_)
            have htr : t ≤ r := (le_max_left _ _).trans hr.1
            by_cases hrτ : r ≤ t + τ
            · dsimp only [a_comb]; rw [hsp_1 r ⟨htr, hrτ⟩]
              have hs_mem := hseg (r - t) ⟨by linarith, by linarith⟩
              rw [show t + (r - t) = r by ring] at hs_mem
              rcases hs_mem with hsY | hsR
              · linarith [(mem_openFeasiblePhaseY_iff.mp hsY).1.2, ht_gt_R]
              · rcases (mem_openFeasiblePhaseR_iff.mp hsR).2.2 with h1 | h2
                · exfalso
                  have hc_d : Continuous (fun s ↦ dCoord (odeTraj t x (fun _ ↦ a) (t + s))) :=
                    (continuous_dCoord.comp (continuous_odeTraj_of_mem_controlSet measurable_const
                      (fun _ ↦ ha))).comp (continuous_const.add continuous_id)
                  obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith : r - t ≤ τ)
                    hc_d.continuousOn ⟨(by simpa [show t + (r - t) = r by ring] using h1.le),
                      not_lt.mp hyτ_nlt⟩
                  rcases hseg s ⟨by linarith [hs_Icc.1], hs_Icc.2⟩ with hY' | hR'
                  · linarith [(mem_openFeasiblePhaseY_iff.mp hY').1.2, ht_gt_R, hs_Icc.1]
                  · rcases (mem_openFeasiblePhaseR_iff.mp hR').2.2 with h1' | h2'
                    · linarith
                    · linarith [dEll_le_dAlpha S (vCoord (odeTraj t x (fun _ ↦ a) (t + s)))]
                · exact h2.le
            · dsimp only [a_comb]; rw [hsp_2 r (le_of_not_ge hrτ)]
              exact hwt₁ r ⟨max_le (le_of_not_ge hrτ) (ht_gt_R.le.trans htr), hr.2⟩
    have hcost_comb : phaseYRCost S tY x t ex₁ a_comb =
        runningCost S x a * τ + phaseYRCost S tY yτ (t + τ) ex₁ a₁ := by
      rw [phaseYRCost_apply, phaseYRCost_apply]
      have hend : odeTraj t x a_comb ex₁ = odeTraj (t + τ) yτ a₁ ex₁ := hsp_2 ex₁ htτ_ex₁
      rw [hend, ← add_assoc, integral_runningCost_splice (by linarith : t ≤ t + τ) htτ_ex₁
        x yτ measurable_const ha₁_m (fun _ ↦ ha) ha₁_c]
      simp [runningCost_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hval := phaseYRValue_le_of_admissible hadm_comb
    rw [hcost_comb] at hval; linarith
  · intro t x τ hτ hball ε hε
    have h0 : (t, x) ∈ Q := hball (t, x) (by
      rw [dist_self]
      have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta); positivity)
    obtain ⟨⟨a₀, ex₀, hadm₀⟩, _⟩ := phaseYR_feasible_nonempty_and_bound h0
    have hbdd_t : BddBelow {c : ℝ | ∃ b ex, IsAdmissiblePhaseYR S tY t x b ex ∧
        c = phaseYRCost S tY x t ex b} :=
      ⟨0, fun _ ⟨b, _, hb, hc⟩ ↦ hc ▸ phaseYRCost_nonneg (isAdmissiblePhaseYR_iff.mp hb).2.2.1 b⟩
    obtain ⟨_, ⟨a, ex, hadm, rfl⟩, hlt⟩ :=
      (csInf_lt_iff hbdd_t ⟨_, a₀, ex₀, hadm₀, rfl⟩).mp
        (by rw [← phaseYRValue_def]; exact lt_add_of_pos_right _ hε)
    rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, ht_ex, hex_tG, hexit, hpre, hsp, hbr⟩
    have hv_abs : ∀ r ∈ Set.Icc t ex, |vCoord (odeTraj t x a r)| ≤ S.vBar := fun r hr ↦ by
      rcases (mem_spatialDomain_iff.mp (hsp r hr)).2 with ⟨hv0, hv1⟩
      exact abs_le.mpr ⟨by linarith [S.vBar_pos], hv1⟩
    have htτ_lt_ex : t + τ < ex := by
      by_contra hex_le; push Not at hex_le
      have hd_ex := dist_odeTraj_sub_le ha_m ha_c ht_ex fun s hs ↦ hv_abs s hs
      have hmem_ex : (ex, odeTraj t x a ex) ∈ Q := hball _ (by
        rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ex)]
        refine max_le ?_ ?_
        · have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
          nlinarith
        · have hnn : 0 ≤ S.vBar + max S.alpha S.beta := by
            have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta)
            positivity
          calc dist (odeTraj t x a ex) x ≤ (S.vBar + max S.alpha S.beta) * (ex - t) := hd_ex
            _ ≤ (S.vBar + max S.alpha S.beta) * τ :=
              mul_le_mul_of_nonneg_left (by linarith) hnn
            _ ≤ (1 + S.vBar + max S.alpha S.beta) * τ :=
              mul_le_mul_of_nonneg_right (by linarith) hτ.le)
      obtain ⟨hex_lt_tG, hex_op⟩ := hQ_sub _ hmem_ex
      rcases hexit with rfl | hd_st
      · exact hex_lt_tG.ne rfl
      · exact (mem_openSpatialDomain_iff.mp hex_op).1.1.ne' hd_st
    have hseg_Q : ∀ s ∈ Set.Icc t (t + τ), (s, odeTraj t x a s) ∈ Q := fun s hs ↦ hball _ (by
      have hd_s := dist_odeTraj_sub_le ha_m ha_c hs.1 fun θ hθ ↦
        hv_abs θ ⟨hθ.1, hθ.2.trans (hs.2.trans htτ_lt_ex.le)⟩
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hnn : 0 ≤ S.vBar + max S.alpha S.beta := by
        have := S.vBar_pos; have := S.alpha_pos.le.trans (le_max_left S.alpha S.beta); positivity
      exact max_le (by nlinarith [hs.2]) (hd_s.trans
        ((mul_le_mul_of_nonneg_left (by linarith [hs.2]) hnn).trans
          (mul_le_mul_of_nonneg_right (by linarith) hτ.le))))
    let yτ := odeTraj t x a (t + τ)
    have hcat : ∀ r, odeTraj (t + τ) yτ a r = odeTraj t x a r := fun _ ↦ odeTraj_concat ha_m ha_c
    have htail_adm : IsAdmissiblePhaseYR S tY (t + τ) yτ a ex := by
      refine isAdmissiblePhaseYR_mk ha_m ha_c htτ_lt_ex.le hex_tG
        (hexit.imp id fun hd ↦ hcat ex ▸ hd)
        (fun r hr ↦ hcat r ▸ hpre r ⟨(by linarith : t ≤ t + τ).trans hr.1, hr.2⟩)
        (fun r hr ↦ hcat r ▸ hsp r ⟨(by linarith : t ≤ t + τ).trans hr.1, hr.2⟩) ?_
      rcases h0 with h0Y | h0R
      · have htτ_Q := hseg_Q (t + τ) ⟨by linarith, le_rfl⟩
        have htτ_lt_R : t + τ < tR S tY := by
          rcases htτ_Q with hY | hR
          · exact (mem_openFeasiblePhaseY_iff.mp hY).1.2
          · exfalso
            have ht_lt_R := (mem_openFeasiblePhaseY_iff.mp h0Y).1.2
            have htτ_gt_R := (mem_openFeasiblePhaseR_iff.mp hR).1.1
            obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith : t ≤ t + τ)
              continuousOn_id ⟨ht_lt_R.le, htτ_gt_R.le⟩
            rcases hseg_Q s hs_Icc with hsY | hsR
            · linarith [(mem_openFeasiblePhaseY_iff.mp hsY).1.2, show id s = s from rfl]
            · linarith [(mem_openFeasiblePhaseR_iff.mp hsR).1.1, show id s = s from rfl]
        rcases hbr with hcr | hwt
        · refine Or.inl (isCrossingPhaseYR_iff.mpr (Or.inl ⟨htτ_lt_R.le, ?_⟩))
          rcases isCrossingPhaseYR_iff.mp hcr with ⟨_, hmin | ⟨hleR, hdR, hvR⟩⟩ | ⟨hgt, _⟩
          · exact Or.inl (by rw [hcat]; exact hmin)
          · exact Or.inr ⟨hleR, by rw [hcat]; exact hdR, by rw [hcat]; exact hvR⟩
          · linarith [(mem_openFeasiblePhaseY_iff.mp h0Y).1.2]
        · refine Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ ?_)
          rw [hcat]; exact isWaitingPhaseYR_iff.mp hwt r
            ⟨max_le ((by linarith : t ≤ t + τ).trans ((le_max_left _ _).trans hr.1))
              ((le_max_right _ _).trans hr.1), hr.2⟩
      · have ht_gt_R := (mem_openFeasiblePhaseR_iff.mp h0R).1.1
        rcases hbr with hcr | hwt
        · rcases isCrossingPhaseYR_iff.mp hcr with ⟨hle, _⟩ | ⟨_, hd_lt⟩
          · linarith
          · have hant := odePos_antitoneOn ha_m ha_c (t := t) (t₁ := t) (t₂ := t + τ) (x := x)
              (fun s hs ↦ (mem_spatialDomain_iff.mp
                (hsp s ⟨hs.1, hs.2.trans htτ_lt_ex.le⟩)).2.1)
              ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
            rw [odeTraj_self] at hant
            exact Or.inl (isCrossingPhaseYR_iff.mpr (Or.inr ⟨by linarith, hant.trans_lt hd_lt⟩))
        · refine Or.inr (isWaitingPhaseYR_iff.mpr fun r hr ↦ ?_)
          rw [hcat]; exact isWaitingPhaseYR_iff.mp hwt r
            ⟨max_le ((by linarith : t ≤ t + τ).trans ((le_max_left _ _).trans hr.1))
              ((le_max_right _ _).trans hr.1), hr.2⟩
    have htail_le := phaseYRValue_le_of_admissible htail_adm
    rw [phaseYRCost_apply, hcat ex,
      intervalIntegral.integral_congr fun s _ ↦ by rw [hcat s]] at htail_le
    rw [phaseYRCost_apply,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c t (t + τ))
        (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c (t + τ) ex)] at hlt
    exact ⟨a, ha_m, ha_c, fun s hs ↦ hv_abs s ⟨hs.1, hs.2.trans htτ_lt_ex.le⟩,
      by linarith⟩

/-- Specialization of `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue` to
`openFeasiblePhaseY`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue_Y (S : TrafficSignal) (tY : ℝ) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (openFeasiblePhaseY S tY) (fun t x ↦ phaseYRValue S tY x t) :=
  (isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue S tY).mono
    (isOpen_openFeasiblePhaseY S tY) Set.subset_union_left

/-- Specialization of `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue` to
`openFeasiblePhaseR`. -/
theorem isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue_R (S : TrafficSignal) (tY : ℝ) :
    Viscosity.IsDiscontinuousBackwardHJSolutionOnSet
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (openFeasiblePhaseR S tY) (fun t x ↦ phaseYRValue S tY x t) :=
  (isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue S tY).mono
    (isOpen_openFeasiblePhaseR S tY) Set.subset_union_right

/-! ### Yellow-Phase Jump Discontinuity & Example 3 (`examples.tex:53–80`) -/

/-- Every yellow-phase state `x ∈ spatialDomain S` strictly upstream of `d_β(v, t)` with
`d_α(v) ≤ d` must wait out the red phase and incur cost at least
`c₃ (T_G - t + (d_ℓ - d*) / v̄)`. -/
theorem phaseYRValue_ge_waitingLowerBound_of_gt_dBeta {S : TrafficSignal} {tY t : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) {x : StateVec} (hx : x ∈ spatialDomain S)
    (hdB : dBeta S tY (vCoord x) t < dCoord x) (hdA : dAlpha S (vCoord x) ≤ dCoord x) :
    S.c3 * (tG S tY - t + (S.dEll - S.dStar) / S.vBar) ≤ phaseYRValue S tY x t := by
  obtain ⟨hadm₀, _⟩ := admissiblePhaseYR_waiting_of_dAlpha_le
    ⟨ht.1, ht.2.le.trans (tR_lt_tG S tY).le⟩ hx hdA
  rw [phaseYRValue_def]
  refine le_csInf ⟨_, _, _, hadm₀, rfl⟩ ?_
  rintro _ ⟨a, exitT, hadm, rfl⟩
  obtain ⟨htR_lt_ex, hd_R_ge⟩ :=
    exitT_gt_tR_and_dCoord_ge ht hx hadm (by linarith [S.dStar_lt_dEll])
  rcases isAdmissiblePhaseYR_iff.mp hadm with ⟨ha_m, ha_c, hle1, _, hexit, _, hsp, hbranch⟩
  have hnot_cr : ¬ IsCrossingPhaseYR S tY t x a exitT := by
    rw [isCrossingPhaseYR_iff]
    rintro (⟨_, hmin | ⟨_, hd_eq, _⟩⟩ | ⟨hgt, _⟩)
    · rw [min_eq_right htR_lt_ex.le] at hmin; linarith
    · linarith
    · linarith [ht.2]
  have hwt := isWaitingPhaseYR_iff.mp (hbranch.resolve_left hnot_cr)
  have hd_ge_Ico : ∀ r ∈ Set.Ico (tR S tY) exitT, S.dEll ≤ dCoord (odeTraj t x a r) :=
    fun r hr ↦ (dEll_le_dAlpha S _).trans (hwt r ⟨max_le (ht.2.le.trans hr.1) hr.1, hr.2⟩)
  have hd_cont : Continuous (fun r ↦ dCoord (odeTraj t x a r)) :=
    continuous_dCoord.comp (continuous_odeTraj_of_mem_controlSet ha_m ha_c)
  have hd_ge_ex : S.dEll ≤ dCoord (odeTraj t x a exitT) := by
    have hne : (𝓝[Set.Iio exitT] exitT).NeBot := nhdsWithin_Iio_neBot le_rfl
    refine ge_of_tendsto
      (hd_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio exitT))) ?_
    filter_upwards [Ioo_mem_nhdsLT htR_lt_ex] with r hr
    exact hd_ge_Ico r ⟨hr.1.le, hr.2⟩
  rcases hexit.resolve_right fun hhit ↦ (S.dStar_lt_dEll.trans_le hd_ge_ex).ne' hhit with rfl
  rw [phaseYRCost_apply]
  have hI_ge : S.c3 * (tG S tY - t) ≤
      ∫ r in t..(tG S tY), runningCost S (odeTraj t x a r) (a r) := by
    have hm := intervalIntegral.integral_mono_on hle1 intervalIntegrable_const
      (intervalIntegrable_runningCost (t := t) (x := x) ha_m ha_c t (tG S tY))
      fun s _ ↦ c3_le_runningCost S _ (a s)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
  have hG_ge : S.c3 * ((S.dEll - S.dStar) / S.vBar) ≤
      phaseGValue S (odeTraj t x a (tG S tY)) := by
    have hdiv_le : (S.dEll - S.dStar) / S.vBar ≤
        (dCoord (odeTraj t x a (tG S tY)) - S.dStar) / S.vBar :=
      div_le_div_of_nonneg_right
        (by linarith [hd_ge_ex] :
          S.dEll - S.dStar ≤ dCoord (odeTraj t x a (tG S tY)) - S.dStar) S.vBar_pos.le
    exact (mul_le_mul_of_nonneg_left hdiv_le S.c3_nonneg).trans
      (phaseGValue_ge_minTimeCost (hsp (tG S tY) ⟨hle1, le_rfl⟩))
  linarith

/-- General yellow-phase jump theorem: whenever `d_α(v) ≤ d_β(v, t) < d̄` and `u((d_β(v, t), v), t)`
is strictly below the red-waiting lower bound, `x ↦ u(x, t)` is discontinuous at `(d_β(v, t), v)`
(`problem_formulation.tex:168–169`). -/
theorem not_continuousAt_phaseYRValue_on_dBeta {S : TrafficSignal} {tY t v : ℝ}
    (ht : t ∈ Set.Ico tY (tR S tY)) (hv : v ∈ Set.Icc 0 S.vBar)
    (hd_ov : dAlpha S v ≤ dBeta S tY v t) (hd_lt_bar : dBeta S tY v t < S.dBar)
    (hjump : phaseYRValue S tY (stateVec (dBeta S tY v t) v) t <
      S.c3 * (tG S tY - t + (S.dEll - S.dStar) / S.vBar)) :
    ¬ ContinuousAt (fun x ↦ phaseYRValue S tY x t) (stateVec (dBeta S tY v t) v) := by
  intro hcont
  let d₀ := dBeta S tY v t
  let seq : ℕ → StateVec := fun n ↦ stateVec (min S.dBar (d₀ + ((n : ℝ) + 1)⁻¹)) v
  have hseq_lim : Tendsto seq atTop (𝓝 (stateVec d₀ v)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hd_lim : Tendsto (fun n : ℕ ↦ min S.dBar (d₀ + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 d₀) := by
      have hmin : Tendsto (fun n : ℕ ↦ min S.dBar (d₀ + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (min S.dBar (d₀ + 0))) :=
        (tendsto_const_nhds (x := S.dBar)).min ((tendsto_const_nhds (x := d₀)).add hinv)
      rwa [add_zero, min_eq_right hd_lt_bar.le] at hmin
    exact continuous_stateVec.continuousAt.tendsto.comp
      (hd_lim.prodMk_nhds (tendsto_const_nhds (x := v)))
  have hge_all : ∀ n, S.c3 * (tG S tY - t + (S.dEll - S.dStar) / S.vBar) ≤
      phaseYRValue S tY (seq n) t := fun n ↦ by
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hgt : d₀ < min S.dBar (d₀ + ((n : ℝ) + 1)⁻¹) :=
      lt_min hd_lt_bar (lt_add_of_pos_right d₀ hinv_pos)
    have hsp : seq n ∈ spatialDomain S := by
      rw [mem_spatialDomain_iff]
      simp only [seq, dCoord_stateVec, vCoord_stateVec]
      exact ⟨⟨(S.dStar_lt_dEll.trans_le (dEll_le_dBeta ht.2.le hv)).le.trans hgt.le,
        min_le_left _ _⟩, hv⟩
    exact phaseYRValue_ge_waitingLowerBound_of_gt_dBeta ht hsp
      (by simpa [seq, d₀] using hgt)
      (by simp only [seq, dCoord_stateVec, vCoord_stateVec]; linarith)
  have hlim_ge := ge_of_tendsto (hcont.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hge_all)
  linarith

/-- Exact yellow acceleration boundary $d_\beta(10, T_Y) = 222701 / 4750 \approx 46.88\text{ m}$
in Example 3 (`equalWeightSignal`, $v_0 = 10$, $t = T_Y$, straddling $d = 43$ and $d = 48$). -/
theorem dBeta_equalWeightSignal_example3 (tY : ℝ) :
    dBeta equalWeightSignal tY 10 tY = 222701 / 4750 := by
  have hvc : vCrit equalWeightSignal tY tY ≤ 10 := by
    simp [vCrit_apply, sR_apply]; norm_num
  rw [dBeta_eq_sub_sq_of_vCrit_le hvc]
  simp [sR_apply]; norm_num

private lemma phaseYRValue_example3_upper (tY : ℝ) {d₀ : ℝ}
    (hd : d₀ ∈ Set.Icc (0 : ℝ) (222701 / 4750)) :
    phaseYRValue equalWeightSignal tY (stateVec d₀ 10) tY < 19 := by
  have ht : tY ∈ Set.Ico tY (tR equalWeightSignal tY) :=
    ⟨le_rfl, tY_lt_tR equalWeightSignal tY⟩
  have hv : (10 : ℝ) ∈ Set.Icc 0 equalWeightSignal.vBar := by simp; norm_num
  have hdB := dBeta_equalWeightSignal_example3 tY
  obtain ⟨hxR_val, hle⟩ := phaseYRValue_le_yellowAccel_cost (S := equalWeightSignal) ht hv
    (hdB ▸ hd.2) (by simp; linarith [hd.2])
    (by rw [hdB]; simp; linarith [hd.1])
  rw [hxR_val] at hle
  have hmin_v :
      min equalWeightSignal.vBar (10 + equalWeightSignal.beta * sR equalWeightSignal tY tY) =
        equalWeightSignal.vBar := min_eq_left (by simp [sR_apply]; norm_num)
  rw [hmin_v, phaseGValue_at_vBar (by rw [hdB]; simp; constructor <;> linarith [hd.1, hd.2])] at hle
  have hsHat : sHatBeta equalWeightSignal tY 10 tY = 253 / 95 := by
    rw [sHatBeta_apply, sBeta_apply, sR_apply]; simp; norm_num
  rw [hsHat, hdB] at hle
  simp only [sR_apply, tR_apply, equalWeightSignal_c1, equalWeightSignal_c2, equalWeightSignal_c3,
    equalWeightSignal_beta, equalWeightSignal_dy, equalWeightSignal_dEll, equalWeightSignal_dStar,
    equalWeightSignal_vBar] at hle
  linarith [hd.2]

/-- **Example 3 Cost Separation (`examples.tex:53–80`)**: on `equalWeightSignal` at $v = 10$ and
$t = T_Y$, starting at $d = 43 < d_\beta(10, T_Y)$ achieves cost $< 19$ by beating the red light,
whereas starting at $d = 48 > d_\beta(10, T_Y)$ incurs cost $> 22$ due to waiting out red. -/
theorem example3_cost_separation (tY : ℝ) :
    phaseYRValue equalWeightSignal tY (stateVec 43 10) tY < 19 ∧
      22 < phaseYRValue equalWeightSignal tY (stateVec 48 10) tY := by
  refine ⟨phaseYRValue_example3_upper tY ⟨by norm_num, by norm_num⟩, ?_⟩
  have ht : tY ∈ Set.Ico tY (tR equalWeightSignal tY) :=
    ⟨le_rfl, tY_lt_tR equalWeightSignal tY⟩
  have hsp : stateVec 48 10 ∈ spatialDomain equalWeightSignal := by
    rw [mem_spatialDomain_iff]; simp; norm_num
  have hdB : dBeta equalWeightSignal tY 10 tY < 48 := by
    rw [dBeta_equalWeightSignal_example3]; norm_num
  have hdA : dAlpha equalWeightSignal 10 ≤ 48 := by
    rw [dAlpha_apply]; simp; norm_num
  have hge := phaseYRValue_ge_waitingLowerBound_of_gt_dBeta ht hsp
    (by simpa using hdB) (by simpa using hdA)
  simp only [tG_apply, equalWeightSignal_c3, equalWeightSignal_dy, equalWeightSignal_dr,
    equalWeightSignal_dEll, equalWeightSignal_dStar, equalWeightSignal_vBar] at hge
  linarith

/-- **Example 3 Jump Discontinuity (`problem_formulation.tex:168–169`, `examples.tex:77–80`)**:
on `equalWeightSignal` at $t = T_Y$, `x ↦ phaseYRValue equalWeightSignal tY x tY` is genuinely
discontinuous at `(222701 / 4750, 10)`. -/
theorem not_continuousAt_phaseYRValue_example3 (tY : ℝ) :
    ¬ ContinuousAt (fun x ↦ phaseYRValue equalWeightSignal tY x tY)
      (stateVec (222701 / 4750) 10) := by
  have hdB := dBeta_equalWeightSignal_example3 tY
  rw [← hdB]
  refine not_continuousAt_phaseYRValue_on_dBeta
    ⟨le_rfl, tY_lt_tR equalWeightSignal tY⟩ (by simp; norm_num)
    (by rw [hdB, dAlpha_apply]; simp; norm_num) (by rw [hdB]; simp; norm_num) ?_
  have hlt := phaseYRValue_example3_upper tY ⟨by norm_num, le_rfl⟩
  rw [hdB]
  simp only [tG_apply, equalWeightSignal_c3, equalWeightSignal_dy, equalWeightSignal_dr,
    equalWeightSignal_dEll, equalWeightSignal_dStar, equalWeightSignal_vBar]
  linarith

end Papers.arxiv_2201_04521
