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
public import Papers.arxiv_2201_04521.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Phase $G$ Exit-Time Problem and Stationary HJB

Formalizes the unlimited-duration final green phase $G$ (`eqn:cost_functional`,
`eqn:oc_problem_stationary`, `eqn:hjb_stationary`) from Section 2 (`problem_formulation.tex:71–95`)
and the non-deceleration reduction (`numerics.tex:37–38`) and speed-limit boundary formula
(`numerics.tex:48`) of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under
Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.IsAdmissiblePhaseG`, `phaseGCost`, `phaseGValue`: exit-time admissible
  controls, cost functional $\mathcal{J}_G(\x, a(\cdot))$, and value function $q(\x)$.
* `Papers.arxiv_2201_04521.admissiblePhaseG_nonempty_of_mem_spatialDomain`,
  `phaseGValue_le_uniformBound`: feasibility and uniform upper bound across $[d^*, \bar{d}] \times
  [0, \bar{v}]$.
* `Papers.arxiv_2201_04521.phaseGValue_target_eq_zero`: target boundary condition
  $q(d^*, v) = 0$.
* `Papers.arxiv_2201_04521.phaseGValue_at_vBar`: exact speed-limit value
  $q(d, \bar{v}) = c_3 (d - d^*) / \bar{v}$ for $d \in [d^*, \bar{d}]$.
* `Papers.arxiv_2201_04521.isStationaryHJSolutionOn_phaseGValue`: stationary Hamilton–Jacobi–
  Bellman viscosity solution theorem on $(d^*, \bar{d}) \times (0, \bar{v})$.
* `Papers.arxiv_2201_04521.exists_nonneg_control_le_phaseGCost`,
  `phaseGValue_eq_sInf_nonneg_controls`: non-deceleration theorem restricting Phase-$G$ controls to
  $[0, \beta]$.

## Source correspondence

* `problem_formulation.tex` lines 71–95 (`eqn:cost_functional`,
  `eqn:oc_problem_stationary`, `eqn:hjb_stationary`).
* `numerics.tex` lines 37–38, 48 (`eqn:standard_stationary_SL`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Phase $G$ Exit-Time Value Function & Boundary Formulas -/

/-- Admissibility of `(a, T)` for Phase-$G$ exit-time planning starting at `(t, x)`
(`eqn:cost_functional`): `a` is measurable in `controlSet S`, `t ≤ T`, the trajectory remains in
`spatialDomain S` over `[t, T]`, and `T` is the first hitting time of `S.dStar`. -/
def IsAdmissiblePhaseG (S : TrafficSignal) (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (T : ℝ) : Prop :=
  Measurable a ∧ (∀ r, a r ∈ controlSet S) ∧ t ≤ T ∧
    (∀ r ∈ Set.Icc t T, odeTraj t x a r ∈ spatialDomain S) ∧
    dCoord (odeTraj t x a T) = S.dStar ∧
    ∀ r ∈ Set.Ico t T, S.dStar < dCoord (odeTraj t x a r)

lemma isAdmissiblePhaseG_def (S : TrafficSignal) (t : ℝ) (x : StateVec) (a : ℝ → ℝ) (T : ℝ) :
    IsAdmissiblePhaseG S t x a T =
      (Measurable a ∧ (∀ r, a r ∈ controlSet S) ∧ t ≤ T ∧
        (∀ r ∈ Set.Icc t T, odeTraj t x a r ∈ spatialDomain S) ∧
        dCoord (odeTraj t x a T) = S.dStar ∧
        ∀ r ∈ Set.Ico t T, S.dStar < dCoord (odeTraj t x a r)) := by
  have _ := S; rw [IsAdmissiblePhaseG]

@[simp, grind =] lemma isAdmissiblePhaseG_iff {S : TrafficSignal} {t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {T : ℝ} :
    IsAdmissiblePhaseG S t x a T ↔
      Measurable a ∧ (∀ r, a r ∈ controlSet S) ∧ t ≤ T ∧
        (∀ r ∈ Set.Icc t T, odeTraj t x a r ∈ spatialDomain S) ∧
        dCoord (odeTraj t x a T) = S.dStar ∧
        ∀ r ∈ Set.Ico t T, S.dStar < dCoord (odeTraj t x a r) := by
  rw [isAdmissiblePhaseG_def]

/-- Phase-$G$ control-specific cost functional
$\mathcal{J}_G(\x, a(\cdot)) = \int_t^{T^*} K(\y(r), a(r))\,dr$ (`eqn:cost_functional`). -/
def phaseGCost (S : TrafficSignal) (x : StateVec) (t T : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ r in t..T, runningCost S (odeTraj t x a r) (a r)

/-- Value function $q(\x) = \inf_{a(\cdot)} \mathcal{J}_G(\x, a(\cdot))$ for Phase $G$
(`eqn:oc_problem_stationary`). -/
def phaseGValue (S : TrafficSignal) (x : StateVec) : ℝ :=
  sInf {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a}

lemma phaseGCost_def (S : TrafficSignal) (x : StateVec) (t T : ℝ) (a : ℝ → ℝ) :
    phaseGCost S x t T a = ∫ r in t..T, runningCost S (odeTraj t x a r) (a r) := by
  have _ := S; rw [phaseGCost]

lemma phaseGValue_def (S : TrafficSignal) (x : StateVec) :
    phaseGValue S x =
      sInf {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a} := by
  have _ := S; rw [phaseGValue]

@[simp, grind =] lemma phaseGCost_apply (S : TrafficSignal) (x : StateVec) (t T : ℝ)
    (a : ℝ → ℝ) :
    phaseGCost S x t T a = ∫ r in t..T, runningCost S (odeTraj t x a r) (a r) := by
  rw [phaseGCost]

theorem phaseGCost_nonneg {S : TrafficSignal} {x : StateVec} {t T : ℝ} (htT : t ≤ T)
    (a : ℝ → ℝ) :
    0 ≤ phaseGCost S x t T a := by
  rw [phaseGCost_apply]
  exact intervalIntegral.integral_nonneg htT fun r _ ↦ runningCost_nonneg S _ _

private lemma phaseG_coast_admissible {S : TrafficSignal} {x : StateVec} {t : ℝ}
    (hx : x ∈ spatialDomain S) (hd_lt : S.dStar < dCoord x) (hv_pos : 0 < vCoord x) :
    IsAdmissiblePhaseG S t x (fun _ ↦ 0) (t + (dCoord x - S.dStar) / vCoord x) ∧
      phaseGCost S x t (t + (dCoord x - S.dStar) / vCoord x) (fun _ ↦ 0) =
        S.c3 * ((dCoord x - S.dStar) / vCoord x) := by
  rcases mem_spatialDomain_iff.mp hx with ⟨⟨_, hd_hi⟩, ⟨hv_lo, hv_hi⟩⟩
  let T : ℝ := t + (dCoord x - S.dStar) / vCoord x
  have hT_gt : t < T := by dsimp [T]; linarith [div_pos (sub_pos.mpr hd_lt) hv_pos]
  refine ⟨⟨measurable_const, fun _ ↦ zero_mem_controlSet S, hT_gt.le, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [← stateVec_eta x, odeTraj_const, mem_spatialDomain_iff, dCoord_stateVec, vCoord_stateVec]
    have hdr : dCoord x - vCoord x * (r - t) - 0 / 2 * (r - t) ^ 2 =
        dCoord x - vCoord x * (r - t) := by ring
    rw [hdr, zero_mul, add_zero]
    have hstep_le : vCoord x * (r - t) ≤ dCoord x - S.dStar := by
      calc vCoord x * (r - t) ≤ vCoord x * (T - t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t) hv_pos.le
        _ = dCoord x - S.dStar := by dsimp [T]; field_simp [hv_pos.ne']; ring
    have hstep_nn : 0 ≤ vCoord x * (r - t) := mul_nonneg hv_pos.le (sub_nonneg.mpr hr.1)
    exact ⟨⟨by linarith, by linarith⟩, ⟨hv_lo, hv_hi⟩⟩
  · rw [← stateVec_eta x, odeTraj_const]
    simp only [dCoord_stateVec, vCoord_stateVec]
    field_simp [hv_pos.ne']
    ring
  · intro r hr
    rw [← stateVec_eta x, odeTraj_const]
    simp only [dCoord_stateVec]
    have hlt : vCoord x * (r - t) < dCoord x - S.dStar := by
      calc vCoord x * (r - t) < vCoord x * (T - t) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right hr.2 t) hv_pos
        _ = dCoord x - S.dStar := by simp only [T]; field_simp [hv_pos.ne']; ring
    linarith
  · rw [phaseGCost_apply]
    simp only [runningCost_apply, max_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Uniform upper bound constant for `phaseGValue S` across `spatialDomain S`. -/
def phaseGUniformBound (S : TrafficSignal) : ℝ :=
  let L := S.dBar - S.dStar
  let Kmax := S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3
  let Tmax := S.vBar / S.beta + 2 * L / S.vBar + 4 * Real.sqrt (L / S.beta)
  Kmax * Tmax

lemma phaseGUniformBound_def (S : TrafficSignal) :
    phaseGUniformBound S =
      (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) *
        (S.vBar / S.beta + 2 * (S.dBar - S.dStar) / S.vBar +
          4 * Real.sqrt ((S.dBar - S.dStar) / S.beta)) := by
  have _ := S; rw [phaseGUniformBound]

theorem phaseGUniformBound_nonneg (S : TrafficSignal) : 0 ≤ phaseGUniformBound S := by
  rw [phaseGUniformBound_def]
  have hL : 0 ≤ S.dBar - S.dStar := sub_nonneg.mpr (dStar_lt_dBar S).le
  have hK : 0 ≤ S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3 := by
    have := S.c1_nonneg; have := S.c2_nonneg; have := S.c3_nonneg; have := S.beta_pos; positivity
  have hT : 0 ≤ S.vBar / S.beta + 2 * (S.dBar - S.dStar) / S.vBar +
      4 * Real.sqrt ((S.dBar - S.dStar) / S.beta) := by
    have := S.vBar_pos; have := S.beta_pos; positivity
  exact mul_nonneg hK hT

/-- Every state in `spatialDomain S` admits a valid Phase-$G$ trajectory reaching `S.dStar` with
cost bounded uniformly by `phaseGUniformBound S`. -/
theorem admissiblePhaseG_nonempty_with_bound {S : TrafficSignal} {x : StateVec}
    (hx : x ∈ spatialDomain S) (t : ℝ) :
    ∃ a T, IsAdmissiblePhaseG S t x a T ∧ phaseGCost S x t T a ≤ phaseGUniformBound S := by
  classical
  rcases mem_spatialDomain_iff.mp hx with ⟨⟨hd_lo, hd_hi⟩, ⟨hv_lo, hv_hi⟩⟩
  have hL_ge : dCoord x - S.dStar ≤ S.dBar - S.dStar := sub_le_sub_right hd_hi S.dStar
  have hLb : 0 ≤ S.dBar - S.dStar := sub_nonneg.mpr (dStar_lt_dBar S).le
  have hK_nn : 0 ≤ S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3 := by
    have := S.c1_nonneg; have := S.c2_nonneg; have := S.c3_nonneg; have := S.beta_pos; positivity
  have hK_ge_c3 : S.c3 ≤ S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3 := by
    have h1 : 0 ≤ S.c1 * S.beta := mul_nonneg S.c1_nonneg S.beta_pos.le
    have h2 : 0 ≤ S.c2 * S.beta ^ 2 := mul_nonneg S.c2_nonneg (sq_nonneg _)
    linarith
  rcases eq_or_lt_of_le hd_lo with hd_eq | hd_lt
  · refine ⟨fun _ ↦ 0, t, ⟨measurable_const, fun _ ↦ zero_mem_controlSet S, le_rfl, ?_, ?_, ?_⟩,
      ?_⟩
    · intro r hr
      rw [le_antisymm hr.2 hr.1, odeTraj_self]
      exact hx
    · simp [odeTraj_self, hd_eq]
    · intro r hr; linarith [hr.1, hr.2]
    · simp [phaseGCost_apply, phaseGUniformBound_nonneg S]
  · have hdx_pos : 0 < dCoord x - S.dStar := sub_pos.mpr hd_lt
    by_cases hv_half : S.vBar / 2 ≤ vCoord x
    · have hv_pos : 0 < vCoord x := lt_of_lt_of_le (half_pos S.vBar_pos) hv_half
      obtain ⟨hadm, hcost⟩ := phaseG_coast_admissible hx hd_lt hv_pos (t := t)
      refine ⟨fun _ ↦ 0, t + (dCoord x - S.dStar) / vCoord x, hadm, ?_⟩
      rw [hcost, phaseGUniformBound_def]
      have h1 : (dCoord x - S.dStar) / vCoord x ≤ 2 * (S.dBar - S.dStar) / S.vBar := by
        rw [div_le_div_iff₀ hv_pos S.vBar_pos]
        nlinarith
      have hnn1 : 0 ≤ S.vBar / S.beta := by have := S.vBar_pos; have := S.beta_pos; positivity
      have hnn2 : 0 ≤ 4 * Real.sqrt ((S.dBar - S.dStar) / S.beta) := by positivity
      calc S.c3 * ((dCoord x - S.dStar) / vCoord x)
          ≤ (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) *
              ((dCoord x - S.dStar) / vCoord x) :=
            mul_le_mul_of_nonneg_right hK_ge_c3 (div_nonneg hdx_pos.le hv_pos.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK_nn
    · push Not at hv_half
      by_cases hv_sqrt : Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) ≤ vCoord x
      · have hsq_pos : 0 < Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) :=
          Real.sqrt_pos.mpr (by have := S.beta_pos; positivity)
        have hv_pos : 0 < vCoord x := lt_of_lt_of_le hsq_pos hv_sqrt
        obtain ⟨hadm, hcost⟩ := phaseG_coast_admissible hx hd_lt hv_pos (t := t)
        refine ⟨fun _ ↦ 0, t + (dCoord x - S.dStar) / vCoord x, hadm, ?_⟩
        rw [hcost, phaseGUniformBound_def]
        have h1 : (dCoord x - S.dStar) / vCoord x ≤
            (dCoord x - S.dStar) / Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) :=
          div_le_div_of_nonneg_left hdx_pos.le hsq_pos hv_sqrt
        have hmon : Real.sqrt ((dCoord x - S.dStar) / S.beta) ≤
            Real.sqrt ((S.dBar - S.dStar) / S.beta) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL_ge S.beta_pos.le)
        have hsq_lhs : ((dCoord x - S.dStar) /
            Real.sqrt (S.beta * (dCoord x - S.dStar) / 2)) ^ 2 =
            2 * ((dCoord x - S.dStar) / S.beta) := by
          rw [div_pow, Real.sq_sqrt (by have := S.beta_pos; positivity)]
          field_simp [S.beta_pos.ne', hdx_pos.ne']
        have hsq_rhs : (2 * Real.sqrt ((dCoord x - S.dStar) / S.beta)) ^ 2 =
            4 * ((dCoord x - S.dStar) / S.beta) := by
          rw [mul_pow, Real.sq_sqrt (by have := S.beta_pos; positivity)]
          ring
        have hle_two : (dCoord x - S.dStar) /
            Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) ≤
            2 * Real.sqrt ((dCoord x - S.dStar) / S.beta) := by
          nlinarith [hsq_lhs, hsq_rhs, div_pos hdx_pos S.beta_pos,
            Real.sqrt_nonneg ((dCoord x - S.dStar) / S.beta), div_pos hdx_pos hsq_pos]
        have hnn1 : 0 ≤ S.vBar / S.beta := by have := S.vBar_pos; have := S.beta_pos; positivity
        have hnn2 : 0 ≤ 2 * (S.dBar - S.dStar) / S.vBar := by have := S.vBar_pos; positivity
        calc S.c3 * ((dCoord x - S.dStar) / vCoord x)
            ≤ (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) *
                ((dCoord x - S.dStar) / vCoord x) :=
              mul_le_mul_of_nonneg_right hK_ge_c3 (div_nonneg hdx_pos.le hv_pos.le)
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (by linarith [Real.sqrt_nonneg ((S.dBar - S.dStar) / S.beta)]) hK_nn
      · push Not at hv_sqrt
        let dt₁ : ℝ := min (S.vBar / (2 * S.beta)) (Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)))
        have hdt₁_pos : 0 < dt₁ := lt_min (by have := S.vBar_pos; have := S.beta_pos; positivity)
          (Real.sqrt_pos.mpr (by have := S.beta_pos; positivity))
        let t₁ : ℝ := t + dt₁
        let v₁ : ℝ := vCoord x + S.beta * dt₁
        have hv₁_pos : 0 < v₁ := by dsimp [v₁]; linarith [mul_pos S.beta_pos hdt₁_pos]
        have hdt₁_le_v : S.beta * dt₁ ≤ S.vBar / 2 := by
          calc S.beta * dt₁ ≤ S.beta * (S.vBar / (2 * S.beta)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) S.beta_pos.le
            _ = S.vBar / 2 := by field_simp [S.beta_pos.ne']
        have hv₁_le_vBar : v₁ ≤ S.vBar := by dsimp [v₁]; linarith
        have hdt₁_le_sq : dt₁ ≤ Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)) := min_le_right _ _
        have hdt₁_sq : dt₁ ^ 2 ≤ (dCoord x - S.dStar) / (8 * S.beta) := by
          calc dt₁ ^ 2 ≤ (Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta))) ^ 2 :=
              sq_le_sq' (by linarith [hdt₁_pos]) hdt₁_le_sq
            _ = (dCoord x - S.dStar) / (8 * S.beta) :=
              Real.sq_sqrt (by have := S.beta_pos; positivity)
        have hvdt₁_le : vCoord x * dt₁ ≤ (dCoord x - S.dStar) / 4 := by
          have hprod_sq : (Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) *
              Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta))) ^ 2 =
              ((dCoord x - S.dStar) / 4) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by have := S.beta_pos; positivity),
              Real.sq_sqrt (by have := S.beta_pos; positivity)]
            field_simp [S.beta_pos.ne']
            ring
          have hprod_eq : Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) *
              Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)) = (dCoord x - S.dStar) / 4 := by
            have hnn_l : 0 ≤ Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) *
                Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)) := by positivity
            nlinarith [hprod_sq, hdx_pos]
          calc vCoord x * dt₁
              ≤ Real.sqrt (S.beta * (dCoord x - S.dStar) / 2) *
                  Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)) :=
                mul_le_mul hv_sqrt.le hdt₁_le_sq hdt₁_pos.le (Real.sqrt_nonneg _)
            _ = (dCoord x - S.dStar) / 4 := hprod_eq
        have hacc_drop : vCoord x * dt₁ + S.beta / 2 * dt₁ ^ 2 ≤ (dCoord x - S.dStar) / 2 := by
          have h2 : S.beta / 2 * dt₁ ^ 2 ≤ (dCoord x - S.dStar) / 16 := by
            calc S.beta / 2 * dt₁ ^ 2 ≤ S.beta / 2 * ((dCoord x - S.dStar) / (8 * S.beta)) :=
                mul_le_mul_of_nonneg_left hdt₁_sq (by have := S.beta_pos; positivity)
              _ = (dCoord x - S.dStar) / 16 := by field_simp [S.beta_pos.ne']; ring
          linarith
        let d₁ : ℝ := dCoord x - vCoord x * dt₁ - S.beta / 2 * dt₁ ^ 2
        have hd₁_gt : S.dStar < d₁ := by dsimp [d₁]; linarith
        have hd₁_le_x : d₁ ≤ dCoord x := by
          dsimp [d₁]
          have : 0 ≤ vCoord x * dt₁ := mul_nonneg hv_lo hdt₁_pos.le
          have : 0 ≤ S.beta / 2 * dt₁ ^ 2 := by have := S.beta_pos; positivity
          linarith
        let T : ℝ := t₁ + (d₁ - S.dStar) / v₁
        have ht₁_lt_T : t₁ < T := by dsimp [T]; linarith [div_pos (sub_pos.mpr hd₁_gt) hv₁_pos]
        let a : ℝ → ℝ := fun s ↦ if s < t₁ then S.beta else 0
        have hmeas : Measurable a := Measurable.ite (measurableSet_Iio (a := t₁))
          measurable_const measurable_const
        have hmem : ∀ s, a s ∈ controlSet S := fun s ↦ by
          dsimp [a]; split_ifs
          · exact beta_mem_controlSet S
          · exact zero_mem_controlSet S
        have ha_first : ∀ r ∈ Set.Icc t t₁, odeTraj t x a r =
            stateVec (dCoord x - vCoord x * (r - t) - S.beta / 2 * (r - t) ^ 2)
              (vCoord x + S.beta * (r - t)) := by
          intro r hr
          rw [odeTraj_congr_Ico (t₀ := t) (b := t₁) (x := x)
            (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h) r hr,
            ← stateVec_eta x, odeTraj_const]
          simp
        have hx₁_eq : odeTraj t x a t₁ = stateVec d₁ v₁ := by
          rw [ha_first t₁ ⟨by dsimp [t₁]; linarith, le_rfl⟩]
          congr 1 <;> dsimp [d₁, v₁, t₁] <;> ring
        have ha_second : ∀ r, t₁ ≤ r → odeTraj t x a r = stateVec (d₁ - v₁ * (r - t₁)) v₁ := by
          intro r hr
          rw [← odeTraj_concat hmeas hmem (t₁ := t₁), hx₁_eq]
          rw [odeTraj_congr_Ico (t₀ := t₁) (b := r)
            (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1)) r
            ⟨hr, le_rfl⟩, odeTraj_const]
          congr 1 <;> ring
        refine ⟨a, T, ⟨hmeas, hmem, by linarith [hdt₁_pos, ht₁_lt_T], ?_, ?_, ?_⟩, ?_⟩
        · intro r hr
          by_cases hrt₁ : r ≤ t₁
          · rw [ha_first r ⟨hr.1, hrt₁⟩, mem_spatialDomain_iff, dCoord_stateVec, vCoord_stateVec]
            have hrt_nn : 0 ≤ r - t := sub_nonneg.mpr hr.1
            have hrt_le : r - t ≤ dt₁ := by dsimp [t₁] at hrt₁; linarith
            have hv_step : vCoord x * (r - t) ≤ vCoord x * dt₁ :=
              mul_le_mul_of_nonneg_left hrt_le hv_lo
            have hsq_step : S.beta / 2 * (r - t) ^ 2 ≤ S.beta / 2 * dt₁ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt_nn hrt_le 2)
                (half_pos S.beta_pos).le
            have hnn_sq : 0 ≤ S.beta / 2 * (r - t) ^ 2 := by have := S.beta_pos; positivity
            have hnn_v : 0 ≤ vCoord x * (r - t) := mul_nonneg hv_lo hrt_nn
            have hb_step : S.beta * (r - t) ≤ S.beta * dt₁ :=
              mul_le_mul_of_nonneg_left hrt_le S.beta_pos.le
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [mul_nonneg S.beta_pos.le hrt_nn],
              by dsimp [v₁] at hv₁_le_vBar; linarith⟩⟩
          · have ht₁_le : t₁ ≤ r := le_of_not_ge hrt₁
            rw [ha_second r ht₁_le, mem_spatialDomain_iff, dCoord_stateVec, vCoord_stateVec]
            have hstep_nn : 0 ≤ v₁ * (r - t₁) := mul_nonneg hv₁_pos.le (sub_nonneg.mpr ht₁_le)
            have hstep_le : v₁ * (r - t₁) ≤ d₁ - S.dStar := by
              calc v₁ * (r - t₁) ≤ v₁ * (T - t₁) :=
                  mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t₁) hv₁_pos.le
                _ = d₁ - S.dStar := by simp only [T]; field_simp [hv₁_pos.ne']; ring
            exact ⟨⟨by linarith, by linarith⟩, ⟨hv₁_pos.le, hv₁_le_vBar⟩⟩
        · rw [ha_second T ht₁_lt_T.le, dCoord_stateVec]
          simp only [T]; field_simp [hv₁_pos.ne']; ring
        · intro r hr
          by_cases hrt₁ : r ≤ t₁
          · rw [ha_first r ⟨hr.1, hrt₁⟩, dCoord_stateVec]
            have hrt_nn : 0 ≤ r - t := sub_nonneg.mpr hr.1
            have hrt_le : r - t ≤ dt₁ := by dsimp [t₁] at hrt₁; linarith
            have hv_step : vCoord x * (r - t) ≤ vCoord x * dt₁ :=
              mul_le_mul_of_nonneg_left hrt_le hv_lo
            have hsq_step : S.beta / 2 * (r - t) ^ 2 ≤ S.beta / 2 * dt₁ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt_nn hrt_le 2)
                (half_pos S.beta_pos).le
            linarith
          · have ht₁_le : t₁ ≤ r := le_of_not_ge hrt₁
            rw [ha_second r ht₁_le, dCoord_stateVec]
            have hstep_lt : v₁ * (r - t₁) < d₁ - S.dStar := by
              calc v₁ * (r - t₁) < v₁ * (T - t₁) :=
                  mul_lt_mul_of_pos_left (sub_lt_sub_right hr.2 t₁) hv₁_pos
                _ = d₁ - S.dStar := by simp only [T]; field_simp [hv₁_pos.ne']; ring
            linarith
        · rw [phaseGCost_apply, phaseGUniformBound_def]
          have hcost_le : ∫ r in t..T, runningCost S (odeTraj t x a r) (a r) ≤
              (S.c1 * S.beta + S.c2 * S.beta ^ 2 + S.c3) * (T - t) := by
            have hle := intervalIntegral.integral_mono_on (by linarith [hdt₁_pos, ht₁_lt_T])
              (intervalIntegrable_runningCost (t := t) (x := x) hmeas hmem t T)
              intervalIntegrable_const fun s _ ↦ by
                rw [runningCost_apply]
                dsimp [a]
                split_ifs
                · rw [max_eq_left S.beta_pos.le]
                · simp only [max_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
                  exact hK_ge_c3
            rw [intervalIntegral.integral_const, smul_eq_mul] at hle
            linarith
          have hT_le : T - t ≤ S.vBar / S.beta + 2 * (S.dBar - S.dStar) / S.vBar +
              4 * Real.sqrt ((S.dBar - S.dStar) / S.beta) := by
            have hdt₁_le_vbar : dt₁ ≤ S.vBar / S.beta := by
              have h1 : dt₁ ≤ S.vBar / (2 * S.beta) := min_le_left _ _
              have h2 : S.vBar / (2 * S.beta) ≤ S.vBar / S.beta := by
                rw [div_le_div_iff₀ (by have := S.beta_pos; positivity) S.beta_pos]
                nlinarith [S.vBar_pos, S.beta_pos]
              exact h1.trans h2
            have hv₁_ge : S.beta * dt₁ ≤ v₁ := by dsimp [v₁]; linarith
            have hbdt_pos : 0 < S.beta * dt₁ := mul_pos S.beta_pos hdt₁_pos
            have hcoast_le : (d₁ - S.dStar) / v₁ ≤ (dCoord x - S.dStar) / (S.beta * dt₁) := by
              calc (d₁ - S.dStar) / v₁ ≤ (dCoord x - S.dStar) / v₁ :=
                  div_le_div_of_nonneg_right (by linarith) hv₁_pos.le
                _ ≤ (dCoord x - S.dStar) / (S.beta * dt₁) :=
                  div_le_div_of_nonneg_left hdx_pos.le hbdt_pos hv₁_ge
            have hcoast_le2 : (dCoord x - S.dStar) / (S.beta * dt₁) ≤
                2 * (S.dBar - S.dStar) / S.vBar + 4 * Real.sqrt ((S.dBar - S.dStar) / S.beta) := by
              by_cases hmin_b :
                  S.vBar / (2 * S.beta) ≤ Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta))
              · have hdt_eq : dt₁ = S.vBar / (2 * S.beta) := min_eq_left hmin_b
                have hbdt_eq : S.beta * dt₁ = S.vBar / 2 := by
                  rw [hdt_eq]; field_simp [S.beta_pos.ne']
                rw [hbdt_eq]
                have h1 : (dCoord x - S.dStar) / (S.vBar / 2) ≤
                    2 * (S.dBar - S.dStar) / S.vBar := by
                  rw [div_le_div_iff₀ (half_pos S.vBar_pos) S.vBar_pos]
                  nlinarith [hL_ge, S.vBar_pos]
                linarith [Real.sqrt_nonneg ((S.dBar - S.dStar) / S.beta)]
              · push Not at hmin_b
                have hdt_eq : dt₁ = Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)) :=
                  min_eq_right hmin_b.le
                rw [hdt_eq]
                have hmon : Real.sqrt ((dCoord x - S.dStar) / S.beta) ≤
                    Real.sqrt ((S.dBar - S.dStar) / S.beta) :=
                  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL_ge S.beta_pos.le)
                have hsq_lhs : ((dCoord x - S.dStar) /
                    (S.beta * Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta)))) ^ 2 =
                    8 * ((dCoord x - S.dStar) / S.beta) := by
                  rw [div_pow, mul_pow, Real.sq_sqrt (by have := S.beta_pos; positivity)]
                  field_simp [S.beta_pos.ne', hdx_pos.ne']
                have hsq_rhs : (4 * Real.sqrt ((dCoord x - S.dStar) / S.beta)) ^ 2 =
                    16 * ((dCoord x - S.dStar) / S.beta) := by
                  rw [mul_pow, Real.sq_sqrt (by have := S.beta_pos; positivity)]
                  ring
                have hle4 : (dCoord x - S.dStar) /
                    (S.beta * Real.sqrt ((dCoord x - S.dStar) / (8 * S.beta))) ≤
                    4 * Real.sqrt ((dCoord x - S.dStar) / S.beta) :=
                  le_of_sq_le_sq (by linarith [hsq_lhs, hsq_rhs, div_pos hdx_pos S.beta_pos])
                    (by positivity)
                have hnn : 0 ≤ 2 * (S.dBar - S.dStar) / S.vBar := by have := S.vBar_pos; positivity
                linarith
            have hT_split : T - t = dt₁ + (d₁ - S.dStar) / v₁ := by dsimp [T, t₁]; ring
            linarith
          exact hcost_le.trans (mul_le_mul_of_nonneg_left hT_le hK_nn)

/-- Every state in `spatialDomain S` admits a valid Phase-$G$ trajectory reaching `S.dStar`. -/
theorem admissiblePhaseG_nonempty_of_mem_spatialDomain {S : TrafficSignal} {x : StateVec}
    (hx : x ∈ spatialDomain S) (t : ℝ) :
    ∃ a T, IsAdmissiblePhaseG S t x a T := by
  obtain ⟨a, T, hadm, _⟩ := admissiblePhaseG_nonempty_with_bound hx t
  exact ⟨a, T, hadm⟩

theorem phaseGValue_nonneg (S : TrafficSignal) (x : StateVec) : 0 ≤ phaseGValue S x := by
  rw [phaseGValue_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, T, hadm, rfl⟩
  exact phaseGCost_nonneg hadm.2.2.1 a

theorem phaseGValue_le_of_admissible {S : TrafficSignal} {x : StateVec} {a : ℝ → ℝ} {T : ℝ}
    (hadm : IsAdmissiblePhaseG S 0 x a T) :
    phaseGValue S x ≤ phaseGCost S x 0 T a := by
  rw [phaseGValue_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, T, hadm, rfl⟩
  rintro _ ⟨a', T', hadm', rfl⟩
  exact phaseGCost_nonneg hadm'.2.2.1 a'

/-- `phaseGValue S x` is uniformly bounded above by `phaseGUniformBound S` on `spatialDomain S`. -/
theorem phaseGValue_le_uniformBound {S : TrafficSignal} {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    phaseGValue S x ≤ phaseGUniformBound S := by
  obtain ⟨a, T, hadm, hle⟩ := admissiblePhaseG_nonempty_with_bound hx 0
  exact (phaseGValue_le_of_admissible hadm).trans hle

/-- Boundary condition $q(d^*, v) = 0$ for the stationary Phase-$G$ HJB equation
(`problem_formulation.tex:93`). -/
theorem phaseGValue_target_eq_zero {S : TrafficSignal} {x : StateVec} (hx : dCoord x = S.dStar) :
    phaseGValue S x = 0 := by
  refine le_antisymm ?_ (phaseGValue_nonneg S x)
  by_cases hx_sp : x ∈ spatialDomain S
  · have hadm : IsAdmissiblePhaseG S 0 x (fun _ ↦ 0) 0 :=
      ⟨measurable_const, fun _ ↦ zero_mem_controlSet S, le_rfl,
        fun r hr ↦ by rw [le_antisymm hr.2 hr.1, odeTraj_self]; exact hx_sp,
        by simp [odeTraj_self, hx], fun r hr ↦ by linarith [hr.1, hr.2]⟩
    have hle := phaseGValue_le_of_admissible hadm
    simpa [phaseGCost_apply] using hle
  · have hempty : {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a T hadm _
      exact hx_sp (by simpa [odeTraj_self] using hadm.2.2.2.1 0 ⟨le_rfl, hadm.2.2.1⟩)
    rw [phaseGValue_def, hempty, Real.sInf_empty]

/-- Exact speed-limit value formula $q(d, \bar{v}) = c_3 (d - d^*) / \bar{v}$ for $d \in
[d^*, \bar{d}]$, confirming that coasting $a = 0$ is globally optimal at maximum speed
(`numerics.tex:48`). -/
theorem phaseGValue_at_vBar {S : TrafficSignal} {d : ℝ} (hd : d ∈ Set.Icc S.dStar S.dBar) :
    phaseGValue S (stateVec d S.vBar) = S.c3 * ((d - S.dStar) / S.vBar) := by
  rcases eq_or_lt_of_le hd.1 with rfl | hd_lt
  · simp [phaseGValue_target_eq_zero]
  · have hx_sp : stateVec d S.vBar ∈ spatialDomain S := by
      simp [hd, S.vBar_pos.le]
    obtain ⟨hadm_coast, hcost_coast⟩ :=
      phaseG_coast_admissible hx_sp (by simpa using hd_lt) (by simpa using S.vBar_pos) (t := 0)
    rw [zero_add, dCoord_stateVec, vCoord_stateVec] at hadm_coast hcost_coast
    refine le_antisymm ?_ ?_
    · exact (phaseGValue_le_of_admissible hadm_coast).trans_eq hcost_coast
    · rw [phaseGValue_def]
      refine le_csInf ⟨_, _, _, hadm_coast, rfl⟩ ?_
      rintro _ ⟨a, T, hadm, rfl⟩
      have hT_nn : 0 ≤ T := hadm.2.2.1
      have hv_cont := continuous_odeVel_of_bounded hadm.1 (control_norm_bound hadm.2.1)
        (t := 0) (v₀ := S.vBar)
      have hv_le : ∀ s ∈ Set.Icc 0 T, odeVel 0 S.vBar a s ≤ S.vBar := fun s hs ↦ by
        have hsp := mem_spatialDomain_iff.mp (hadm.2.2.2.1 s hs)
        simpa using hsp.2.2
      have hint_le : ∫ s in (0 : ℝ)..T, odeVel 0 S.vBar a s ≤ S.vBar * T := by
        have h1 := intervalIntegral.integral_mono_on hT_nn
          (hv_cont.intervalIntegrable (μ := volume) 0 T) intervalIntegrable_const hv_le
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
      have hd_hit : d - ∫ s in (0 : ℝ)..T, odeVel 0 S.vBar a s = S.dStar := by
        simpa [odePos_def] using hadm.2.2.2.2.1
      have hT_ge : (d - S.dStar) / S.vBar ≤ T := by
        rw [div_le_iff₀ S.vBar_pos]
        linarith
      have hcost_ge : S.c3 * T ≤ phaseGCost S (stateVec d S.vBar) 0 T a := by
        rw [phaseGCost_apply]
        have h1 := intervalIntegral.integral_mono_on hT_nn intervalIntegrable_const
          (intervalIntegrable_runningCost (t := 0) (x := stateVec d S.vBar) hadm.1 hadm.2.1 0 T)
          fun s _ ↦ c3_le_runningCost S (odeTraj 0 (stateVec d S.vBar) a s) (a s)
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
      exact (mul_le_mul_of_nonneg_left hT_ge S.c3_nonneg).trans hcost_ge

theorem phaseGValue_eq_sInf_at (S : TrafficSignal) (x : StateVec) (t : ℝ) :
    phaseGValue S x =
      sInf {c : ℝ | ∃ a T, IsAdmissiblePhaseG S t x a T ∧ c = phaseGCost S x t T a} := by
  have heq : {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a} =
      {c : ℝ | ∃ a T, IsAdmissiblePhaseG S t x a T ∧ c = phaseGCost S x t T a} := by
    ext c
    constructor
    · rintro ⟨a, T, hadm, rfl⟩
      let a' : ℝ → ℝ := fun r ↦ a (r - t)
      have hm' : Measurable a' := hadm.1.comp (measurable_id.sub_const t)
      have hmem' : ∀ r, a' r ∈ controlSet S := fun r ↦ hadm.2.1 (r - t)
      have hshift : ∀ r, odeTraj t x a' r = odeTraj 0 x a (r - t) := fun r ↦ by
        have hs := odeTraj_shift 0 t (r - t) x a
        simpa [zero_add, sub_add_cancel] using hs
      refine ⟨a', T + t, ⟨hm', hmem', by linarith [hadm.2.2.1], ?_, ?_, ?_⟩, ?_⟩
      · intro r hr
        rw [hshift r]
        exact hadm.2.2.2.1 (r - t) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [hshift (T + t), add_sub_cancel_right]
        exact hadm.2.2.2.2.1
      · intro r hr
        rw [hshift r]
        exact hadm.2.2.2.2.2 (r - t) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [phaseGCost_apply, phaseGCost_apply]
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun u ↦ runningCost S (odeTraj 0 x a u) (a u)) t (a := t) (b := T + t)
        simpa [sub_self, add_sub_cancel_right, runningCost_apply, a'] using hcomp.symm
    · rintro ⟨a', T', hadm', rfl⟩
      let a : ℝ → ℝ := fun r ↦ a' (r + t)
      have hm : Measurable a := hadm'.1.comp (measurable_id.add_const t)
      have hmem : ∀ r, a r ∈ controlSet S := fun r ↦ hadm'.2.1 (r + t)
      have hshift : ∀ r, odeTraj 0 x a r = odeTraj t x a' (r + t) := fun r ↦ by
        have hs := odeTraj_shift 0 t r x (fun u ↦ a' (u + t))
        simpa [zero_add, a] using hs.symm
      refine ⟨a, T' - t, ⟨hm, hmem, by linarith [hadm'.2.2.1], ?_, ?_, ?_⟩, ?_⟩
      · intro r hr
        rw [hshift r]
        exact hadm'.2.2.2.1 (r + t) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [hshift (T' - t), sub_add_cancel]
        exact hadm'.2.2.2.2.1
      · intro r hr
        rw [hshift r]
        exact hadm'.2.2.2.2.2 (r + t) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [phaseGCost_apply, phaseGCost_apply]
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u ↦ runningCost S (odeTraj t x a' u) (a' u)) t (a := 0) (b := T' - t)
        simpa [zero_add, sub_add_cancel, runningCost_apply, a] using hcomp.symm
  rw [phaseGValue_def, heq]

/-! ### Dynamic Programming Principle & Stationary HJB Characterization -/

/-- Sub-optimality dynamic programming inequality for Phase $G$ on `openSpatialDomain S`. -/
theorem phaseGValue_dpp_sub {S : TrafficSignal} {x₀ : StateVec}
    (hx₀ : x₀ ∈ openSpatialDomain S) {a₀ : ℝ} (ha₀ : a₀ ∈ controlSet S) :
    ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
      odeTraj 0 x₀ (fun _ ↦ a₀) τ ∈ openSpatialDomain S ∧
      IntervalIntegrable (fun s ↦ runningCost S (odeTraj 0 x₀ (fun _ ↦ a₀) s) a₀) volume 0 τ ∧
      phaseGValue S x₀ ≤
        (∫ s in (0 : ℝ)..τ, runningCost S (odeTraj 0 x₀ (fun _ ↦ a₀) s) a₀) +
          phaseGValue S (odeTraj 0 x₀ (fun _ ↦ a₀) τ) := by
  have hc : Continuous (odeTraj 0 x₀ (fun _ ↦ a₀)) :=
    continuous_odeTraj_of_mem_controlSet measurable_const (fun _ ↦ ha₀)
  have hnhds : ∀ᶠ τ in 𝓝 (0 : ℝ), odeTraj 0 x₀ (fun _ ↦ a₀) τ ∈ openSpatialDomain S := by
    have h0 : odeTraj 0 x₀ (fun _ ↦ a₀) 0 ∈ openSpatialDomain S := by
      simpa [odeTraj_self] using hx₀
    exact hc.continuousAt.eventually_mem ((isOpen_openSpatialDomain S).mem_nhds h0)
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hmem_Icc : ∀ s ∈ Set.Icc 0 τ, odeTraj 0 x₀ (fun _ ↦ a₀) s ∈ openSpatialDomain S :=
    fun s hs ↦ hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hτ.2))
  have hxτ_open : odeTraj 0 x₀ (fun _ ↦ a₀) τ ∈ openSpatialDomain S :=
    hmem_Icc τ ⟨hτ.1.le, le_rfl⟩
  have hint : IntervalIntegrable
      (fun s ↦ runningCost S (odeTraj 0 x₀ (fun _ ↦ a₀) s) a₀) volume 0 τ :=
    intervalIntegrable_runningCost measurable_const (fun _ ↦ ha₀) 0 τ
  refine ⟨hxτ_open, hint, ?_⟩
  have hτ_sp : odeTraj 0 x₀ (fun _ ↦ a₀) τ ∈ spatialDomain S :=
    openSpatialDomain_subset_spatialDomain S hxτ_open
  obtain ⟨a_tail, T_tail, h_tail⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hτ_sp 0
  have hbdd_tail : BddBelow {c : ℝ | ∃ a T,
      IsAdmissiblePhaseG S 0 (odeTraj 0 x₀ (fun _ ↦ a₀) τ) a T ∧
      c = phaseGCost S (odeTraj 0 x₀ (fun _ ↦ a₀) τ) 0 T a} := ⟨0, by
    rintro _ ⟨a', T', hadm', rfl⟩; exact phaseGCost_nonneg hadm'.2.2.1 a'⟩
  rw [le_iff_forall_pos_lt_add]
  intro ε hε
  have hne_tail : {c : ℝ | ∃ a T,
      IsAdmissiblePhaseG S 0 (odeTraj 0 x₀ (fun _ ↦ a₀) τ) a T ∧
      c = phaseGCost S (odeTraj 0 x₀ (fun _ ↦ a₀) τ) 0 T a}.Nonempty :=
    ⟨phaseGCost S (odeTraj 0 x₀ (fun _ ↦ a₀) τ) 0 T_tail a_tail, a_tail, T_tail, h_tail, rfl⟩
  obtain ⟨_, ⟨a₁, T₁, hadm₁, rfl⟩, hlt₁⟩ := (csInf_lt_iff hbdd_tail hne_tail).mp
    (lt_add_of_pos_right (phaseGValue S (odeTraj 0 x₀ (fun _ ↦ a₀) τ)) hε)
  let a₁_shift : ℝ → ℝ := fun s ↦ a₁ (s - τ)
  have ha₁_meas : Measurable a₁_shift := hadm₁.1.comp (measurable_id.sub_const τ)
  have ha₁_mem : ∀ s, a₁_shift s ∈ controlSet S := fun s ↦ hadm₁.2.1 (s - τ)
  obtain ⟨hsp_meas, hsp_mem, hsp_first, hsp_second⟩ :=
    odeTraj_splice hτ.1.le measurable_const ha₁_meas (fun _ ↦ ha₀) ha₁_mem
  let a_comb : ℝ → ℝ := fun s ↦ if s < τ then a₀ else a₁_shift s
  have h_traj_shift : ∀ r, τ ≤ r →
      odeTraj 0 x₀ a_comb r = odeTraj 0 (odeTraj 0 x₀ (fun _ ↦ a₀) τ) a₁ (r - τ) := by
    intro r hr
    rw [hsp_second r hr]
    have hs := odeTraj_shift 0 τ (r - τ) (odeTraj 0 x₀ (fun _ ↦ a₀) τ) a₁
    simpa [zero_add, sub_add_cancel, a₁_shift] using hs
  have hadm_comb : IsAdmissiblePhaseG S 0 x₀ a_comb (τ + T₁) := by
    refine ⟨hsp_meas, hsp_mem, by linarith [hτ.1, hadm₁.2.2.1], ?_, ?_, ?_⟩
    · intro r hr
      by_cases hrτ : r ≤ τ
      · rw [hsp_first r ⟨hr.1, hrτ⟩]
        exact openSpatialDomain_subset_spatialDomain S (hmem_Icc r ⟨hr.1, hrτ⟩)
      · have hτr : τ ≤ r := le_of_not_ge hrτ
        rw [h_traj_shift r hτr]
        exact hadm₁.2.2.2.1 (r - τ) ⟨by linarith, by linarith [hr.2]⟩
    · rw [h_traj_shift (τ + T₁) (by linarith [hadm₁.2.2.1]), add_sub_cancel_left]
      exact hadm₁.2.2.2.2.1
    · intro r hr
      by_cases hrτ : r < τ
      · rw [hsp_first r ⟨hr.1, hrτ.le⟩]
        exact ((mem_openSpatialDomain_iff.mp (hmem_Icc r ⟨hr.1, hrτ.le⟩)).1).1
      · have hτr : τ ≤ r := not_lt.mp hrτ
        rw [h_traj_shift r hτr]
        exact hadm₁.2.2.2.2.2 (r - τ) ⟨by linarith, by linarith [hr.2]⟩
  have hcost_comb : phaseGCost S x₀ 0 (τ + T₁) a_comb =
      (∫ s in (0 : ℝ)..τ, runningCost S (odeTraj 0 x₀ (fun _ ↦ a₀) s) a₀) +
        phaseGCost S (odeTraj 0 x₀ (fun _ ↦ a₀) τ) 0 T₁ a₁ := by
    rw [phaseGCost_apply, phaseGCost_apply]
    have hi1 : IntervalIntegrable (fun s ↦ runningCost S (odeTraj 0 x₀ a_comb s) (a_comb s))
        volume 0 τ := intervalIntegrable_runningCost hsp_meas hsp_mem 0 τ
    have hi2 : IntervalIntegrable (fun s ↦ runningCost S (odeTraj 0 x₀ a_comb s) (a_comb s))
        volume τ (τ + T₁) := intervalIntegrable_runningCost hsp_meas hsp_mem τ (τ + T₁)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ)] with s hsτ hs
      rw [Set.uIoc_of_le hτ.1.le] at hs
      simp only [runningCost_apply, a_comb]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.lt_of_ne hsτ) h]
    · have hcongr : ∫ s in τ..(τ + T₁), runningCost S (odeTraj 0 x₀ a_comb s) (a_comb s) =
          ∫ s in τ..(τ + T₁), runningCost S (odeTraj 0 x₀ a_comb s) (a₁ (s - τ)) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
        rw [Set.uIoc_of_le (by linarith [hadm₁.2.2.1])] at hs
        simp only [runningCost_apply, a_comb]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)]
      rw [hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun u ↦ runningCost S (odeTraj 0 (odeTraj 0 x₀ (fun _ ↦ a₀) τ) a₁ u) (a₁ u)) τ
        (a := τ) (b := τ + T₁)
      simpa [sub_self, add_sub_cancel_left, runningCost_apply] using hcomp
  have hle_q := phaseGValue_le_of_admissible hadm_comb
  rw [hcost_comb] at hle_q
  linarith

/-- Super-optimality dynamic programming inequality for Phase $G$ on `openSpatialDomain S`. -/
theorem phaseGValue_dpp_super {S : TrafficSignal} {x₀ : StateVec}
    (hx₀ : x₀ ∈ openSpatialDomain S) :
    ∀ ε > 0, ∀ δ > 0, ∃ τ ∈ Set.Ioo 0 δ, ∃ (γ : ℝ → StateVec) (a : ℝ → ℝ),
      ContinuousOn γ (Set.Icc 0 τ) ∧ γ 0 = x₀ ∧
      (∀ s ∈ Set.Icc 0 τ, γ s ∈ openSpatialDomain S ∧ a s ∈ controlSet S) ∧
      IntervalIntegrable (fun s ↦ dynField (γ s) (a s)) volume 0 τ ∧
      IntervalIntegrable (fun s ↦ runningCost S (γ s) (a s)) volume 0 τ ∧
      (∀ s ∈ Set.Icc 0 τ, γ s - x₀ = ∫ θ in (0 : ℝ)..s, dynField (γ θ) (a θ)) ∧
      (∫ s in (0 : ℝ)..τ, runningCost S (γ s) (a s)) + phaseGValue S (γ τ) ≤
        phaseGValue S x₀ + ε * τ := by
  intro ε hε δ hδ
  have hx₀_box := mem_openSpatialDomain_iff.mp hx₀
  have hτ_pos_cap : 0 < min (δ / 2)
      (min ((dCoord x₀ - S.dStar) / (2 * S.vBar))
        (min (vCoord x₀ / (2 * S.alpha)) ((S.vBar - vCoord x₀) / (2 * S.beta)))) := by
    have h1 := hx₀_box.1.1
    have h2 := hx₀_box.2.1
    have h3 := hx₀_box.2.2
    have h4 := S.vBar_pos
    have h5 := S.alpha_pos
    have h6 := S.beta_pos
    positivity
  set τ : ℝ := min (δ / 2)
      (min ((dCoord x₀ - S.dStar) / (2 * S.vBar))
        (min (vCoord x₀ / (2 * S.alpha)) ((S.vBar - vCoord x₀) / (2 * S.beta))))
  have hτ_pos : 0 < τ := hτ_pos_cap
  have hτ_lt_δ : τ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hbdd : BddBelow {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x₀ a T ∧ c = phaseGCost S x₀ 0 T a} :=
    ⟨0, by rintro _ ⟨a, T, hadm, rfl⟩; exact phaseGCost_nonneg hadm.2.2.1 a⟩
  obtain ⟨a₀, T₀, hadm₀⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain
    (openSpatialDomain_subset_spatialDomain S hx₀) 0
  have hne : {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x₀ a T ∧ c = phaseGCost S x₀ 0 T a}.Nonempty :=
    ⟨phaseGCost S x₀ 0 T₀ a₀, a₀, T₀, hadm₀, rfl⟩
  obtain ⟨_, ⟨a, T, hadm, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne).mp
    (lt_add_of_pos_right (phaseGValue S x₀) (mul_pos hε hτ_pos))
  have ha_meas : Measurable a := hadm.1
  have ha_mem : ∀ s, a s ∈ controlSet S := hadm.2.1
  have hT_nn : 0 ≤ T := hadm.2.2.1
  have hvel_Icc : ∀ s ∈ Set.Icc 0 τ, vCoord (odeTraj 0 x₀ a s) ∈ Set.Ioo 0 S.vBar := by
    intro s hs
    have ha_int : IntervalIntegrable a volume 0 s :=
      intervalIntegrable_of_mem_controlSet ha_meas ha_mem 0 s
    have hlo : -S.alpha * s ≤ ∫ θ in (0 : ℝ)..s, a θ := by
      have h1 := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const ha_int
        fun θ _ ↦ (mem_controlSet_iff.mp (ha_mem θ)).1
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hhi : (∫ θ in (0 : ℝ)..s, a θ) ≤ S.beta * s := by
      have h1 := intervalIntegral.integral_mono_on hs.1 ha_int intervalIntegrable_const
        fun θ _ ↦ (mem_controlSet_iff.mp (ha_mem θ)).2
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hτ_v1 : τ < vCoord x₀ / S.alpha := by
      have h1 : τ ≤ vCoord x₀ / (2 * S.alpha) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : vCoord x₀ / (2 * S.alpha) < vCoord x₀ / S.alpha := by
        have hpos : 0 < vCoord x₀ := hx₀_box.2.1
        have ha : 0 < S.alpha := S.alpha_pos
        rw [div_lt_div_iff₀ (by positivity) ha]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    have hτ_v2 : τ < (S.vBar - vCoord x₀) / S.beta := by
      have h1 : τ ≤ (S.vBar - vCoord x₀) / (2 * S.beta) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (S.vBar - vCoord x₀) / (2 * S.beta) < (S.vBar - vCoord x₀) / S.beta := by
        have hpos : 0 < S.vBar - vCoord x₀ := sub_pos.mpr hx₀_box.2.2
        have hb : 0 < S.beta := S.beta_pos
        rw [div_lt_div_iff₀ (by positivity) hb]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    have hsa : S.alpha * s < vCoord x₀ := by
      have hs1 : s < vCoord x₀ / S.alpha := lt_of_le_of_lt hs.2 hτ_v1
      rw [mul_comm]
      exact (lt_div_iff₀ S.alpha_pos).mp hs1
    have hsb : S.beta * s < S.vBar - vCoord x₀ := by
      have hs1 : s < (S.vBar - vCoord x₀) / S.beta := lt_of_le_of_lt hs.2 hτ_v2
      rw [mul_comm]
      exact (lt_div_iff₀ S.beta_pos).mp hs1
    simp only [vCoord_odeTraj, odeVel_def, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hpos_gt_dStar : ∀ s ∈ Set.Icc 0 τ, S.dStar < dCoord (odeTraj 0 x₀ a s) := by
    intro s hs
    have hvc := continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
      (t := 0) (v₀ := vCoord x₀)
    have hint : IntervalIntegrable (odeVel 0 (vCoord x₀) a) volume 0 s :=
      hvc.intervalIntegrable 0 s
    have hle_vBar : ∫ θ in (0 : ℝ)..s, odeVel 0 (vCoord x₀) a θ ≤ S.vBar * s := by
      have h1 := intervalIntegral.integral_mono_on hs.1 hint intervalIntegrable_const fun θ hθ ↦ by
        simpa [vCoord_odeTraj] using (hvel_Icc θ ⟨hθ.1, hθ.2.trans hs.2⟩).2.le
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hτ_d : τ < (dCoord x₀ - S.dStar) / S.vBar := by
      have h1 : τ ≤ (dCoord x₀ - S.dStar) / (2 * S.vBar) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : (dCoord x₀ - S.dStar) / (2 * S.vBar) < (dCoord x₀ - S.dStar) / S.vBar := by
        have hpos : 0 < dCoord x₀ - S.dStar := sub_pos.mpr hx₀_box.1.1
        have hv : 0 < S.vBar := S.vBar_pos
        rw [div_lt_div_iff₀ (by positivity) hv]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    have hvs : S.vBar * s < dCoord x₀ - S.dStar := by
      have hs1 : s < (dCoord x₀ - S.dStar) / S.vBar := lt_of_le_of_lt hs.2 hτ_d
      rw [mul_comm]
      exact (lt_div_iff₀ S.vBar_pos).mp hs1
    simp only [dCoord_odeTraj, odePos_def]
    linarith
  have hτ_lt_T : τ < T := by
    by_contra hT_le
    push Not at hT_le
    have hgt := hpos_gt_dStar T ⟨hT_nn, hT_le⟩
    linarith [hadm.2.2.2.2.1]
  have hpos_lt_dBar : ∀ s ∈ Set.Icc 0 τ, dCoord (odeTraj 0 x₀ a s) < S.dBar := by
    intro s hs
    have hant := odePos_antitoneOn ha_meas ha_mem (t := 0) (t₁ := 0) (t₂ := τ) (x := x₀)
      (fun θ hθ ↦ (hvel_Icc θ hθ).1.le) ⟨le_rfl, hτ_pos.le⟩ hs hs.1
    rw [odeTraj_self] at hant
    exact hant.trans_lt hx₀_box.1.2
  have hopen : ∀ s ∈ Set.Icc 0 τ, odeTraj 0 x₀ a s ∈ openSpatialDomain S := fun s hs ↦
    mem_openSpatialDomain_iff.mpr ⟨⟨hpos_gt_dStar s hs, hpos_lt_dBar s hs⟩, hvel_Icc s hs⟩
  have hcont : ContinuousOn (odeTraj 0 x₀ a) (Set.Icc 0 τ) :=
    (continuous_odeTraj_of_mem_controlSet ha_meas ha_mem).continuousOn
  have htail_eq : ∀ r, odeTraj 0 (odeTraj 0 x₀ a τ) (fun u ↦ a (u + τ)) r =
      odeTraj 0 x₀ a (r + τ) := by
    intro r
    have h1 := odeTraj_shift 0 τ r (odeTraj 0 x₀ a τ) (fun u ↦ a (u + τ))
    simp only [zero_add, sub_add_cancel] at h1
    exact h1.symm.trans (odeTraj_concat ha_meas ha_mem (t₀ := 0) (t₁ := τ) (r := r + τ) (x := x₀))
  have htail_adm : IsAdmissiblePhaseG S 0 (odeTraj 0 x₀ a τ) (fun r ↦ a (r + τ)) (T - τ) := by
    refine ⟨ha_meas.comp (measurable_id.add_const τ), fun r ↦ ha_mem (r + τ), by linarith,
      ?_, ?_, ?_⟩
    · intro r hr
      rw [htail_eq r]
      exact hadm.2.2.2.1 (r + τ) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [htail_eq (T - τ), sub_add_cancel]
      exact hadm.2.2.2.2.1
    · intro r hr
      rw [htail_eq r]
      exact hadm.2.2.2.2.2 (r + τ) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcost_split :
      phaseGCost S x₀ 0 T a =
        (∫ s in (0 : ℝ)..τ, runningCost S (odeTraj 0 x₀ a s) (a s)) +
          phaseGCost S (odeTraj 0 x₀ a τ) 0 (T - τ) (fun r ↦ a (r + τ)) := by
    rw [phaseGCost_apply, phaseGCost_apply]
    have hi1 := intervalIntegrable_runningCost ha_meas ha_mem (t := 0) (x := x₀) 0 τ
    have hi2 := intervalIntegrable_runningCost ha_meas ha_mem (t := 0) (x := x₀) τ T
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ runningCost S (odeTraj 0 x₀ a u) (a u)) τ (a := 0) (b := T - τ)
    simpa [zero_add, sub_add_cancel, runningCost_apply] using hcomp.symm
  have hq_tail : phaseGValue S (odeTraj 0 x₀ a τ) ≤
      phaseGCost S (odeTraj 0 x₀ a τ) 0 (T - τ) (fun r ↦ a (r + τ)) :=
    phaseGValue_le_of_admissible htail_adm
  refine ⟨τ, ⟨hτ_pos, hτ_lt_δ⟩, odeTraj 0 x₀ a, a, hcont, odeTraj_self 0 x₀ a,
    fun s hs ↦ ⟨hopen s hs, ha_mem s⟩,
    (odeTraj_sub_eq_integral ha_meas ha_mem τ).1,
    intervalIntegrable_runningCost ha_meas ha_mem 0 τ,
    fun s _ ↦ (odeTraj_sub_eq_integral ha_meas ha_mem s).2, ?_⟩
  linarith [hq_tail, hcost_split, hlt]

/-- Duality identifying `-Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S)`
with the explicit pointwise minimum $\min_{a \in [-\alpha, \beta]} \{K(\x, a) + \nabla q \cdot
\boldsymbol{f}(\x, a)\}$ from `eqn:hjb_stationary` / `eqn:hjb_timedep`. -/
theorem bellmanHamiltonian_traffic_eq_neg_inf (S : TrafficSignal) (x p : StateVec) :
    -Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S) x p =
      sInf ((fun a ↦ runningCost S x a + ⟪p, dynField x a⟫_ℝ) '' controlSet S) ∧
    (∃ a_star ∈ controlSet S,
      IsLeast ((fun a ↦ runningCost S x a + ⟪p, dynField x a⟫_ℝ) '' controlSet S)
        (runningCost S x a_star + ⟪p, dynField x a_star⟫_ℝ)) := by
  refine ⟨Viscosity.neg_bellmanHamiltonian (controlSet S) dynField (runningCost S) x p, ?_⟩
  have hc : Continuous (fun a : ℝ ↦ runningCost S x a + ⟪p, dynField x a⟫_ℝ) := by
    have h1 : Continuous (fun a : ℝ ↦ runningCost S x a) :=
      (continuous_runningCost S).comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun a : ℝ ↦ dynField x a) :=
      continuous_dynField.comp (continuous_const.prodMk continuous_id)
    exact h1.add ((innerSL ℝ p).continuous.comp h2)
  obtain ⟨y, hy_mem, hy_lb⟩ :=
    ((isCompact_controlSet S).image_of_continuousOn hc.continuousOn).exists_isLeast
      ((controlSet_nonempty S).image _)
  rcases hy_mem with ⟨a_star, ha_star, rfl⟩
  exact ⟨a_star, ha_star, ⟨⟨a_star, ha_star, rfl⟩, hy_lb⟩⟩

/-- **Stationary HJB Viscosity Theorem (`eqn:hjb_stationary`)**: `phaseGValue S` is a stationary
Hamilton–Jacobi viscosity solution of $0 = \min_{a \in A} \{K(\x, a) + \nabla q(\x) \cdot
\boldsymbol{f}(\x, a)\}$ on `openSpatialDomain S`. -/
theorem isStationaryHJSolutionOn_phaseGValue (S : TrafficSignal) :
    Viscosity.IsStationaryHJSolutionOn
      (Viscosity.bellmanHamiltonian (controlSet S) dynField (runningCost S))
      (openSpatialDomain S) (phaseGValue S) := by
  rw [Viscosity.isStationaryHJSolutionOn_iff]
  refine ⟨?_, ?_⟩
  · refine Viscosity.isStationaryHJSubsolutionOn_of_suboptimality (controlSet_nonempty S)
      fun x₀ hx₀ a ha ↦ ?_
    obtain ⟨τ₀, hτ₀, hsub⟩ := phaseGValue_dpp_sub hx₀ ha
    refine ⟨odeTraj 0 x₀ (fun _ ↦ a), odeTraj_self 0 x₀ (fun _ ↦ a), ?_, ?_, ?_⟩
    · simpa [odeTraj_self] using (hasDerivAt_odeTraj_const 0 x₀ a 0).hasDerivWithinAt
    · have hc : Continuous (fun r ↦ runningCost S (odeTraj 0 x₀ (fun _ ↦ a) r) a) := by
        simp only [runningCost_apply]
        exact continuous_const
      exact hc.continuousWithinAt
    · filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
      obtain ⟨hmem, hint, hle⟩ := hsub τ hτ
      exact ⟨hmem, hint, hle⟩
  · have hf : ContinuousOn (fun p : StateVec × ℝ ↦ dynField p.1 p.2)
        (openSpatialDomain S ×ˢ controlSet S) := continuous_dynField.continuousOn
    have hL : ContinuousOn (fun p : StateVec × ℝ ↦ runningCost S p.1 p.2)
        (openSpatialDomain S ×ˢ controlSet S) := (continuous_runningCost S).continuousOn
    exact Viscosity.isStationaryHJSupersolutionOn_of_superoptimality
      (isCompact_controlSet S) (controlSet_nonempty S) hf hL fun x₀ hx₀ ε hε δ hδ ↦
      phaseGValue_dpp_super hx₀ ε hε δ hδ

/-! ### Phase $G$ Non-Deceleration Reduction (`numerics.tex:37–38`) -/

/-- Replacing negative accelerations by coasting (clamped at the speed limit $\bar{v}$) produces a
nonnegative Phase-$G$ control $a_1 : \mathbb{R} \to [0, \beta]$ reaching $d^*$ no later and with
weakly smaller cumulative cost (`numerics.tex:37–38`). -/
theorem exists_nonneg_control_le_phaseGCost {S : TrafficSignal} {t : ℝ} {x : StateVec}
    {a : ℝ → ℝ} {T : ℝ} (hadm : IsAdmissiblePhaseG S t x a T) :
    ∃ a₁ T₁, (∀ s, a₁ s ∈ Set.Icc 0 S.beta) ∧ IsAdmissiblePhaseG S t x a₁ T₁ ∧
      T₁ ≤ T ∧ phaseGCost S x t T₁ a₁ ≤ phaseGCost S x t T a := by
  classical
  rcases hadm with ⟨ha_meas, ha_mem, htT, hdom, hhit, hpre⟩
  have hx0 : x ∈ spatialDomain S := by simpa [odeTraj_self] using hdom t ⟨le_rfl, htT⟩
  rcases mem_spatialDomain_iff.mp hx0 with ⟨⟨hd0_lo, hd0_hi⟩, ⟨hv0_lo, hv0_hi⟩⟩
  let aPos : ℝ → ℝ := fun s ↦ max (a s) 0
  have haPos_meas : Measurable aPos := ha_meas.max measurable_const
  have haPos_Icc : ∀ s, aPos s ∈ Set.Icc 0 S.beta := fun s ↦
    ⟨le_max_right _ _, max_le (mem_controlSet_iff.mp (ha_mem s)).2 S.beta_pos.le⟩
  have haPos_mem : ∀ s, aPos s ∈ controlSet S := fun s ↦
    mem_controlSet_iff.mpr ⟨(neg_nonpos.mpr S.alpha_pos.le).trans (haPos_Icc s).1, (haPos_Icc s).2⟩
  let Vpos : ℝ → ℝ := odeVel t (vCoord x) aPos
  have hVpos_cont : Continuous Vpos :=
    continuous_odeVel_of_bounded haPos_meas (control_norm_bound haPos_mem)
  have hVpos_mono : MonotoneOn Vpos (Set.Ici t) := by
    intro r₁ hr₁ r₂ _ hr₁₂
    have hint := intervalIntegral.integral_nonneg (μ := volume) hr₁₂ fun s _ ↦ (haPos_Icc s).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_controlSet haPos_meas haPos_mem t r₁)
      (intervalIntegrable_of_mem_controlSet haPos_meas haPos_mem r₁ r₂)
    simp only [Vpos, odeVel_def]
    linarith
  have hvel_le_Vpos : ∀ s, t ≤ s → vCoord (odeTraj t x a s) ≤ Vpos s := by
    intro s hts
    simp only [Vpos, vCoord_odeTraj, odeVel_def]
    have hle := intervalIntegral.integral_mono_on hts
      (intervalIntegrable_of_mem_controlSet ha_meas ha_mem t s)
      (intervalIntegrable_of_mem_controlSet haPos_meas haPos_mem t s)
      fun u _ ↦ le_max_left (a u) 0
    linarith
  have hex_t₁ : ∃ t₁ ∈ Set.Icc t T,
      (∀ s ∈ Set.Icc t t₁, Vpos s ≤ S.vBar) ∧ (t₁ < T → Vpos t₁ = S.vBar) := by
    by_cases hcap : Vpos T ≤ S.vBar
    · refine ⟨T, ⟨htT, le_rfl⟩, fun s hs ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl T)⟩
      exact (hVpos_mono hs.1 htT hs.2).trans hcap
    · push Not at hcap
      have hv_t : Vpos t = vCoord x := odeVel_self t (vCoord x) aPos
      have hmem_vBar : S.vBar ∈ Set.Icc (Vpos t) (Vpos T) := ⟨hv_t.symm ▸ hv0_hi, hcap.le⟩
      obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ :=
        intermediate_value_Icc htT hVpos_cont.continuousOn hmem_vBar
      refine ⟨t₁, ht₁_Icc, fun s hs ↦ ?_, fun _ ↦ ht₁_eq⟩
      exact (hVpos_mono hs.1 ht₁_Icc.1 hs.2).trans ht₁_eq.le
  obtain ⟨t₁, ht₁_Icc, hV_le, ht₁_cap⟩ := hex_t₁
  let a₁ : ℝ → ℝ := fun s ↦ if s < t₁ then aPos s else 0
  have ha₁_Icc : ∀ s, a₁ s ∈ Set.Icc 0 S.beta := fun s ↦ by
    dsimp [a₁]; split_ifs
    · exact haPos_Icc s
    · exact ⟨le_rfl, S.beta_pos.le⟩
  have ha₁_mem : ∀ s, a₁ s ∈ controlSet S := fun s ↦
    mem_controlSet_iff.mpr ⟨(neg_nonpos.mpr S.alpha_pos.le).trans (ha₁_Icc s).1, (ha₁_Icc s).2⟩
  obtain ⟨ha₁_meas, _, hfirst, hsecond⟩ := odeTraj_splice ht₁_Icc.1 (x := x)
    haPos_meas measurable_const haPos_mem (fun _ ↦ zero_mem_controlSet S)
  have hv₁_bounds : ∀ s ∈ Set.Icc t T,
      vCoord (odeTraj t x a s) ≤ vCoord (odeTraj t x a₁ s) ∧
        vCoord (odeTraj t x a₁ s) ≤ S.vBar := by
    intro s hs
    by_cases hst₁ : s ≤ t₁
    · have heq := congrArg vCoord (hfirst s ⟨hs.1, hst₁⟩)
      simp only [vCoord_odeTraj] at heq
      have hvl := hvel_le_Vpos s hs.1
      simp only [vCoord_odeTraj, a₁]
      rw [heq]
      exact ⟨by simpa [vCoord_odeTraj] using hvl, hV_le s ⟨hs.1, hst₁⟩⟩
    · push Not at hst₁
      have ht₁_lt_T : t₁ < T := lt_of_lt_of_le hst₁ hs.2
      have heq := congrArg vCoord (hsecond s hst₁.le)
      have hcap_eq : odeVel t (vCoord x) aPos t₁ = S.vBar := ht₁_cap ht₁_lt_T
      simp only [vCoord_odeTraj, odeVel_const, zero_mul, add_zero] at heq
      simp only [vCoord_odeTraj, a₁]
      rw [heq, hcap_eq]
      exact ⟨by simpa [vCoord_odeTraj] using (mem_spatialDomain_iff.mp (hdom s hs)).2.2, le_rfl⟩
  have hv₁_nonneg : ∀ s ∈ Set.Icc t T, 0 ≤ vCoord (odeTraj t x a₁ s) := fun s hs ↦
    (mem_spatialDomain_iff.mp (hdom s hs)).2.1.trans (hv₁_bounds s hs).1
  have hd₁_T_le : dCoord (odeTraj t x a₁ T) ≤ S.dStar := by
    have hvc_a := continuous_odeVel_of_bounded ha_meas (control_norm_bound ha_mem)
      (t := t) (v₀ := vCoord x)
    have hvc_a₁ := continuous_odeVel_of_bounded ha₁_meas (control_norm_bound ha₁_mem)
      (t := t) (v₀ := vCoord x)
    have hint_le := intervalIntegral.integral_mono_on htT
      (hvc_a.intervalIntegrable (μ := volume) t T)
      (hvc_a₁.intervalIntegrable (μ := volume) t T)
      fun s hs ↦ by simpa [vCoord_odeTraj] using (hv₁_bounds s hs).1
    have hhit_eq : dCoord x - ∫ s in t..T, odeVel t (vCoord x) a s = S.dStar := by
      simpa [dCoord_odeTraj, odePos_def] using hhit
    simp only [dCoord_odeTraj, odePos_def]
    linarith
  let d₁ : ℝ → ℝ := fun s ↦ dCoord (odeTraj t x a₁ s)
  have hd₁_cont : Continuous d₁ :=
    continuous_dCoord.comp (continuous_odeTraj_of_mem_controlSet ha₁_meas ha₁_mem)
  have hd₁_t : d₁ t = dCoord x := by simp [d₁]
  let H : Set ℝ := {s ∈ Set.Icc t T | d₁ s = S.dStar}
  have hH_nonempty : H.Nonempty := by
    have hmem_dStar : S.dStar ∈ Set.Icc (d₁ T) (d₁ t) := ⟨hd₁_T_le, hd₁_t.symm ▸ hd0_lo⟩
    obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' htT hd₁_cont.continuousOn hmem_dStar
    exact ⟨s, hs_Icc, hs_eq⟩
  have hH_compact : IsCompact H :=
    isCompact_Icc.inter_right (isClosed_eq hd₁_cont continuous_const)
  obtain ⟨T₁, ⟨hT₁_Icc, hT₁_eq⟩, hT₁_lb⟩ := hH_compact.exists_isLeast hH_nonempty
  have hT₁_pre : ∀ r ∈ Set.Ico t T₁, S.dStar < d₁ r := by
    intro r hr
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hmem : r ∈ H := ⟨⟨hr.1, hr.2.le.trans hT₁_Icc.2⟩, heq⟩
      exact absurd (hT₁_lb hmem) (not_le.mpr hr.2)
    · have hmem_d : S.dStar ∈ Set.Icc (d₁ r) (d₁ t) := ⟨hlt.le, hd₁_t.symm ▸ hd0_lo⟩
      obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc' hr.1 hd₁_cont.continuousOn hmem_d
      have hu_H : u ∈ H := ⟨⟨hu_Icc.1, (hu_Icc.2.trans hr.2.le).trans hT₁_Icc.2⟩, hu_eq⟩
      exact absurd (hT₁_lb hu_H) (not_le.mpr (lt_of_le_of_lt hu_Icc.2 hr.2))
  have hadm₁ : IsAdmissiblePhaseG S t x a₁ T₁ := by
    refine ⟨ha₁_meas, ha₁_mem, hT₁_Icc.1, ?_, hT₁_eq, hT₁_pre⟩
    intro r hr
    have hr_T : r ∈ Set.Icc t T := ⟨hr.1, hr.2.trans hT₁_Icc.2⟩
    have hd_lo : S.dStar ≤ d₁ r := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hT₁_eq.ge
      · exact (hT₁_pre r ⟨hr.1, hlt⟩).le
    have hd_hi : d₁ r ≤ S.dBar := by
      have hant := odePos_antitoneOn ha₁_meas ha₁_mem (t := t) (t₁ := t) (t₂ := T) (x := x)
        hv₁_nonneg ⟨le_rfl, htT⟩ hr_T hr.1
      rw [odeTraj_self] at hant
      exact hant.trans hd0_hi
    exact mem_spatialDomain_iff.mpr ⟨⟨hd_lo, hd_hi⟩, ⟨hv₁_nonneg r hr_T, (hv₁_bounds r hr_T).2⟩⟩
  have hcost_pt : ∀ s, runningCost S (odeTraj t x a₁ s) (a₁ s) ≤
      runningCost S (odeTraj t x a s) (a s) := by
    intro s
    simp only [runningCost_apply]
    dsimp [a₁]
    split_ifs
    · dsimp [aPos]
      have hmax : max (max (a s) 0) 0 = max (a s) 0 := max_eq_left (le_max_right _ _)
      have hsq : (max (a s) 0) ^ 2 ≤ (a s) ^ 2 := by
        rcases le_or_gt 0 (a s) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h.le]; simpa using sq_nonneg (a s)
      have := mul_le_mul_of_nonneg_left hsq S.c2_nonneg
      rw [hmax]; linarith
    · simp only [max_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      have h1 : 0 ≤ S.c1 * max (a s) 0 := mul_nonneg S.c1_nonneg (le_max_right _ _)
      have h2 : 0 ≤ S.c2 * (a s) ^ 2 := mul_nonneg S.c2_nonneg (sq_nonneg _)
      linarith
  have hcost_le : phaseGCost S x t T₁ a₁ ≤ phaseGCost S x t T a := by
    rw [phaseGCost_apply, phaseGCost_apply]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_runningCost (t := t) (x := x) ha₁_meas ha₁_mem t T₁)
      (intervalIntegrable_runningCost (t := t) (x := x) ha₁_meas ha₁_mem T₁ T)
    have htail_nn : 0 ≤ ∫ s in T₁..T, runningCost S (odeTraj t x a₁ s) (a₁ s) :=
      intervalIntegral.integral_nonneg hT₁_Icc.2 fun s _ ↦ runningCost_nonneg S _ _
    have hmono := intervalIntegral.integral_mono_on htT
      (intervalIntegrable_runningCost (t := t) (x := x) ha₁_meas ha₁_mem t T)
      (intervalIntegrable_runningCost (t := t) (x := x) ha_meas ha_mem t T)
      fun s _ ↦ hcost_pt s
    linarith
  exact ⟨a₁, T₁, ha₁_Icc, hadm₁, hT₁_Icc.2, hcost_le⟩

/-- **Phase-$G$ Non-Deceleration Theorem (`numerics.tex:37–38`)**: for every starting state
`x ∈ spatialDomain S`, `phaseGValue S x` equals the infimum of `phaseGCost` restricted to
nonnegative controls taking values in $[0, \beta]$. -/
theorem phaseGValue_eq_sInf_nonneg_controls {S : TrafficSignal} {x : StateVec}
    (hx : x ∈ spatialDomain S) :
    phaseGValue S x =
      sInf {c : ℝ | ∃ a T, (∀ s, a s ∈ Set.Icc 0 S.beta) ∧
        IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a} := by
  let S_all : Set ℝ := {c : ℝ | ∃ a T, IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a}
  let S_nn : Set ℝ := {c : ℝ | ∃ a T, (∀ s, a s ∈ Set.Icc 0 S.beta) ∧
    IsAdmissiblePhaseG S 0 x a T ∧ c = phaseGCost S x 0 T a}
  change sInf S_all = sInf S_nn
  obtain ⟨a₀, T₀, hadm₀⟩ := admissiblePhaseG_nonempty_of_mem_spatialDomain hx 0
  obtain ⟨a₁, T₁, ha₁_nn, hadm₁, _, _⟩ := exists_nonneg_control_le_phaseGCost hadm₀
  have hall_ne : S_all.Nonempty := ⟨phaseGCost S x 0 T₀ a₀, a₀, T₀, hadm₀, rfl⟩
  have hnn_ne : S_nn.Nonempty := ⟨phaseGCost S x 0 T₁ a₁, a₁, T₁, ha₁_nn, hadm₁, rfl⟩
  have hall_bdd : BddBelow S_all :=
    ⟨0, fun _ ⟨a, _, hadm, hc⟩ ↦ hc ▸ phaseGCost_nonneg (S := S) (x := x) hadm.2.2.1 a⟩
  have hnn_bdd : BddBelow S_nn :=
    ⟨0, fun _ ⟨a, _, _, hadm, hc⟩ ↦ hc ▸ phaseGCost_nonneg (S := S) (x := x) hadm.2.2.1 a⟩
  have hsub : S_nn ⊆ S_all := fun _ ⟨a, T, _, hadm, hc⟩ ↦ ⟨a, T, hadm, hc⟩
  refine le_antisymm (csInf_le_csInf hall_bdd hnn_ne hsub) ?_
  refine le_csInf hall_ne ?_
  rintro _ ⟨a, T, hadm, rfl⟩
  obtain ⟨a', T', ha'_nn, hadm', _, hle⟩ := exists_nonneg_control_le_phaseGCost hadm
  exact (csInf_le hnn_bdd ⟨a', T', ha'_nn, hadm', rfl⟩).trans hle

end Papers.arxiv_2201_04521
