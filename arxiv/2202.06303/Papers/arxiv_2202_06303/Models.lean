module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Energy-Efficient Train Control Optimization Formulations

Lean 4 formalization of the nonconvex and relaxed convex energy-efficient train control (EETC)
optimization formulations from Shaofeng Lu, Minling Feng, and Kunpeng Wu,
*On the Exactness of an Energy-efficient Train Control model based on Convex Optimization*
(`arXiv:2202.06303v1`), covering Section 2.1, Section 2.2, and the Section 3 relaxation sandwich
and attainment foundations.

## Main declarations

* **Physical parameters and segment mechanics**: `Papers.arxiv_2202_06303.TrainParams`,
  `Papers.arxiv_2202_06303.TrainParams.IsPhysical`,
  `Papers.arxiv_2202_06303.TrainParams.totalDistance`,
  `Papers.arxiv_2202_06303.TrainParams.davisDrag`,
  `Papers.arxiv_2202_06303.TrainParams.relaxedDavisDrag`,
  `Papers.arxiv_2202_06303.TrainParams.segmentWork`,
  `Papers.arxiv_2202_06303.TrainParams.relaxedSegmentWork`,
  `Papers.arxiv_2202_06303.TrainParams.minSegmentEnergy`.
* **Nonconvex trajectory and problem**: `Papers.arxiv_2202_06303.NonconvexTraj`,
  `Papers.arxiv_2202_06303.NonconvexTraj.objective`,
  `Papers.arxiv_2202_06303.NonconvexTraj.objectiveLinearMap`,
  `Papers.arxiv_2202_06303.IsNonconvexFeasible`, `Papers.arxiv_2202_06303.IsNonconvexOptimal`,
  `Papers.arxiv_2202_06303.NonconvexTraj.ofSpeeds`.
* **Relaxed trajectory and problems**: `Papers.arxiv_2202_06303.RelaxedTraj`,
  `Papers.arxiv_2202_06303.RelaxedTraj.objective`,
  `Papers.arxiv_2202_06303.RelaxedTraj.objectiveLinearMap`,
  `Papers.arxiv_2202_06303.IsRelaxedFeasible`, `Papers.arxiv_2202_06303.IsFullRelaxedFeasible`,
  `Papers.arxiv_2202_06303.IsRelaxedOptimal`, `Papers.arxiv_2202_06303.IsFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.RelaxedTraj.ofVars`.
* **Lifting, projection, relaxation sandwich, and compactness attainment**:
  `Papers.arxiv_2202_06303.NonconvexTraj.toRelaxedTraj`,
  `Papers.arxiv_2202_06303.RelaxedTraj.toNonconvexTraj`,
  `Papers.arxiv_2202_06303.relaxedOptimal_objective_le_nonconvex`,
  `Papers.arxiv_2202_06303.fullRelaxedOptimal_objective_le_nonconvex`,
  `Papers.arxiv_2202_06303.isNonconvexOptimal_toNonconvexTraj_of_relaxedOptimal`,
  `Papers.arxiv_2202_06303.isNonconvexOptimal_toNonconvexTraj_of_fullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.exists_isNonconvexOptimal_of_feasible`,
  `Papers.arxiv_2202_06303.exists_isFullRelaxedOptimal_of_feasible`,
  `Papers.arxiv_2202_06303.exists_isRelaxedOptimal_of_feasible`.

## Source correspondence

* `arXiv:2202.06303v1`, Section 2.1 (Equations (1)–(9), lines 111–186):
  `TrainParams.totalDistance`, `TrainParams.davisDrag`, `TrainParams.segmentWork`,
  `TrainParams.minSegmentEnergy`, `NonconvexTraj`, `IsNonconvexFeasible`, `IsNonconvexOptimal`.
* `arXiv:2202.06303v1`, Section 2.2 (Equations (10)–(17), lines 187–248):
  `TrainParams.relaxedDavisDrag`, `TrainParams.relaxedSegmentWork`, `RelaxedTraj`,
  `IsRelaxedFeasible`, `IsFullRelaxedFeasible`, `IsRelaxedOptimal`, `IsFullRelaxedOptimal`.
* `arXiv:2202.06303v1`, Section 3 (Theorem 1, lines 307–318):
  `NonconvexTraj.toRelaxedTraj`, `RelaxedTraj.toNonconvexTraj`,
  `relaxedOptimal_objective_le_nonconvex`, `fullRelaxedOptimal_objective_le_nonconvex`,
  `isNonconvexOptimal_toNonconvexTraj_of_relaxedOptimal`,
  `isNonconvexOptimal_toNonconvexTraj_of_fullRelaxedOptimal`, and attainment of optima via
  compactness.

## Formalization Notes

In `arXiv:2202.06303v1` Section 2.2, Equation (11) (line 201) literally states
`v_i^2 \le \beta_i` only for `i = 1, \dots, N - 1`, leaving `v_N^2 \le \beta_N` unconstrained in
the literal formulation (while Assumption 2 at line 335 later assumes `v_N^2 < \beta_N` and the
text around Theorem 1 at lines 316–320 asserts exactness across all `i`). We represent the literal
horizon bound in `Papers.arxiv_2202_06303.IsRelaxedFeasible` and the full-horizon bound (`1 \le i
\le N`) in
`Papers.arxiv_2202_06303.IsFullRelaxedFeasible`.
-/

public section

namespace Papers.arxiv_2202_06303

/-! ### Physical train parameters and segment mechanics -/

/-- Physical and route parameters for an `N`-segment energy-efficient train control problem. -/
@[ext]
structure TrainParams (N : ℕ) where
  /-- Uniform segment length $\Delta d$. -/
  segLen : ℝ
  /-- Total journey duration $T$. -/
  totalTime : ℝ
  /-- Total train mass $M$ (including rotary mass allowance). -/
  mass : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Altitude change $\Delta H_i$ across segment $i$ (positive uphill). -/
  altDiff : Fin N → ℝ
  /-- Constant Davis resistance coefficient $A$. -/
  davisA : ℝ
  /-- Linear Davis resistance coefficient $B$. -/
  davisB : ℝ
  /-- Quadratic Davis resistance coefficient $C$. -/
  davisC : ℝ
  /-- Maximum tractive and braking force bound $F_{\max}$. -/
  maxForce : ℝ
  /-- Maximum regenerative braking power $P_{b,\max}$. -/
  maxBrakePower : ℝ
  /-- Maximum traction power $P_{t,\max}$. -/
  maxTractPower : ℝ
  /-- Traction efficiency $\eta_t \in (0, 1]$. -/
  tractEff : ℝ
  /-- Regenerative braking efficiency $\eta_b \in (0, 1]$. -/
  brakeEff : ℝ
  /-- Segmentwise speed limits $V_{i,\lim}$. -/
  speedLimit : Fin N → ℝ

namespace TrainParams

/-- Physical positivity and efficiency-range conditions on `TrainParams`. -/
@[expose] def IsPhysical {N : ℕ} (P : TrainParams N) : Prop :=
  0 < P.segLen ∧ 0 < P.totalTime ∧ 0 < P.mass ∧ 0 ≤ P.gravity ∧
    0 ≤ P.davisA ∧ 0 < P.davisB ∧ 0 < P.davisC ∧
    0 < P.maxForce ∧ 0 < P.maxBrakePower ∧ 0 < P.maxTractPower ∧
    0 < P.tractEff ∧ P.tractEff ≤ 1 ∧ 0 < P.brakeEff ∧ P.brakeEff ≤ 1 ∧
    (∀ i : Fin N, 0 < P.speedLimit i)

/-- Definitional equation for `TrainParams.IsPhysical`. -/
theorem isPhysical_def {N : ℕ} (P : TrainParams N) : P.IsPhysical =
    (0 < P.segLen ∧ 0 < P.totalTime ∧ 0 < P.mass ∧ 0 ≤ P.gravity ∧ 0 ≤ P.davisA ∧
      0 < P.davisB ∧ 0 < P.davisC ∧ 0 < P.maxForce ∧ 0 < P.maxBrakePower ∧
      0 < P.maxTractPower ∧ 0 < P.tractEff ∧ P.tractEff ≤ 1 ∧ 0 < P.brakeEff ∧
      P.brakeEff ≤ 1 ∧ (∀ i : Fin N, 0 < P.speedLimit i)) := by rfl

@[grind =]
theorem isPhysical_iff {N : ℕ} (P : TrainParams N) : P.IsPhysical ↔
    0 < P.segLen ∧ 0 < P.totalTime ∧ 0 < P.mass ∧ 0 ≤ P.gravity ∧ 0 ≤ P.davisA ∧
      0 < P.davisB ∧ 0 < P.davisC ∧ 0 < P.maxForce ∧ 0 < P.maxBrakePower ∧
      0 < P.maxTractPower ∧ 0 < P.tractEff ∧ P.tractEff ≤ 1 ∧ 0 < P.brakeEff ∧
      P.brakeEff ≤ 1 ∧ (∀ i : Fin N, 0 < P.speedLimit i) := by
  exact iff_of_eq (isPhysical_def P)

namespace IsPhysical

/-- Segment length is strictly positive under `P.IsPhysical`. -/
theorem segLen_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.segLen := h.1
/-- Total journey time is strictly positive under `P.IsPhysical`. -/
theorem totalTime_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.totalTime := h.2.1
/-- Train mass is strictly positive under `P.IsPhysical`. -/
theorem mass_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.mass := h.2.2.1
/-- Half the train mass `0.5 * P.mass` is strictly positive under `P.IsPhysical`. -/
theorem half_mass_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < 0.5 * P.mass := by
  have hm := h.mass_pos; linarith
/-- Gravitational acceleration is nonnegative under `P.IsPhysical`. -/
theorem gravity_nonneg {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 ≤ P.gravity := h.2.2.2.1
/-- Constant Davis resistance `davisA` is nonnegative under `P.IsPhysical`. -/
theorem davisA_nonneg {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 ≤ P.davisA := h.2.2.2.2.1
/-- Linear Davis resistance `davisB` is strictly positive under `P.IsPhysical`. -/
theorem davisB_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.davisB := h.2.2.2.2.2.1
/-- Quadratic Davis resistance `davisC` is strictly positive under `P.IsPhysical`. -/
theorem davisC_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.davisC :=
  h.2.2.2.2.2.2.1
/-- Maximum force bound `maxForce` is strictly positive under `P.IsPhysical`. -/
theorem maxForce_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.maxForce :=
  h.2.2.2.2.2.2.2.1
/-- Maximum braking power `maxBrakePower` is strictly positive under `P.IsPhysical`. -/
theorem maxBrakePower_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) :
    0 < P.maxBrakePower := h.2.2.2.2.2.2.2.2.1
/-- Maximum traction power `maxTractPower` is strictly positive under `P.IsPhysical`. -/
theorem maxTractPower_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) :
    0 < P.maxTractPower := h.2.2.2.2.2.2.2.2.2.1
/-- Traction efficiency `tractEff` is strictly positive under `P.IsPhysical`. -/
theorem tractEff_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.tractEff :=
  h.2.2.2.2.2.2.2.2.2.2.1
/-- Traction efficiency `tractEff` is at most `1` under `P.IsPhysical`. -/
theorem tractEff_le_one {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : P.tractEff ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Regenerative braking efficiency `brakeEff` is strictly positive under `P.IsPhysical`. -/
theorem brakeEff_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : 0 < P.brakeEff :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Regenerative braking efficiency `brakeEff` is at most `1` under `P.IsPhysical`. -/
theorem brakeEff_le_one {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) : P.brakeEff ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Every segment speed limit `speedLimit i` is strictly positive under `P.IsPhysical`. -/
theorem speedLimit_pos {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) (i : Fin N) :
    0 < P.speedLimit i := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i
/-- Efficiency comparison `brakeEff ≤ tractEff⁻¹` under `P.IsPhysical`. -/
theorem brakeEff_le_inv_tractEff {N : ℕ} {P : TrainParams N} (h : P.IsPhysical) :
    P.brakeEff ≤ P.tractEff⁻¹ :=
  h.brakeEff_le_one.trans ((one_le_inv₀ h.tractEff_pos).mpr h.tractEff_le_one)

end IsPhysical

/-- Total journey distance $D = \sum_{i=1}^N \Delta d$. -/
def totalDistance {N : ℕ} (P : TrainParams N) : ℝ := ∑ _i : Fin N, P.segLen
/-- Definitional equation for `TrainParams.totalDistance`. -/
theorem totalDistance_def {N : ℕ} (P : TrainParams N) :
    P.totalDistance = ∑ _i : Fin N, P.segLen := by rfl
@[simp, grind =]
theorem totalDistance_eq {N : ℕ} (P : TrainParams N) : P.totalDistance = (N : ℝ) * P.segLen := by
  simp [totalDistance_def P, Finset.sum_const, nsmul_eq_mul]

/-- Davis aerodynamic and mechanical drag force $A + B v + C v^2$. -/
def davisDrag {N : ℕ} (P : TrainParams N) (v : ℝ) : ℝ :=
  P.davisA + P.davisB * v + P.davisC * v ^ 2
/-- Definitional equation for `TrainParams.davisDrag`. -/
theorem davisDrag_def {N : ℕ} (P : TrainParams N) (v : ℝ) :
    P.davisDrag v = P.davisA + P.davisB * v + P.davisC * v ^ 2 := by rfl

/-- Relaxed Davis drag force $A + B v + C \beta$ with $\beta$ replacing $v^2$. -/
def relaxedDavisDrag {N : ℕ} (P : TrainParams N) (v β : ℝ) : ℝ :=
  P.davisA + P.davisB * v + P.davisC * β
/-- Definitional equation for `TrainParams.relaxedDavisDrag`. -/
theorem relaxedDavisDrag_def {N : ℕ} (P : TrainParams N) (v β : ℝ) :
    P.relaxedDavisDrag v β = P.davisA + P.davisB * v + P.davisC * β := by rfl
@[simp] theorem relaxedDavisDrag_sq {N : ℕ} (P : TrainParams N) (v : ℝ) :
    P.relaxedDavisDrag v (v ^ 2) = P.davisDrag v := by rfl

/-- Mechanical work $F_i \Delta d$ across segment `i` in the nonconvex formulation. -/
def segmentWork {N : ℕ} (P : TrainParams N) (vPrev vCurr : ℝ) (i : Fin N) : ℝ :=
  0.5 * P.mass * (vCurr ^ 2 - vPrev ^ 2) + P.davisDrag vCurr * P.segLen +
    P.mass * P.gravity * P.altDiff i
/-- Definitional equation for `TrainParams.segmentWork`. -/
theorem segmentWork_def {N : ℕ} (P : TrainParams N) (vPrev vCurr : ℝ) (i : Fin N) :
    P.segmentWork vPrev vCurr i =
      0.5 * P.mass * (vCurr ^ 2 - vPrev ^ 2) + P.davisDrag vCurr * P.segLen +
        P.mass * P.gravity * P.altDiff i := by rfl

/-- Mechanical work $F_i \Delta d$ across segment `i` in the relaxed formulation. -/
def relaxedSegmentWork {N : ℕ} (P : TrainParams N) (vCurr βPrev βCurr : ℝ) (i : Fin N) : ℝ :=
  0.5 * P.mass * (βCurr - βPrev) + P.relaxedDavisDrag vCurr βCurr * P.segLen +
    P.mass * P.gravity * P.altDiff i
/-- Definitional equation for `TrainParams.relaxedSegmentWork`. -/
theorem relaxedSegmentWork_def {N : ℕ} (P : TrainParams N) (vCurr βPrev βCurr : ℝ) (i : Fin N) :
    P.relaxedSegmentWork vCurr βPrev βCurr i =
      0.5 * P.mass * (βCurr - βPrev) + P.relaxedDavisDrag vCurr βCurr * P.segLen +
        P.mass * P.gravity * P.altDiff i := by rfl
@[simp] theorem relaxedSegmentWork_sq {N : ℕ} (P : TrainParams N) (vPrev vCurr : ℝ) (i : Fin N) :
    P.relaxedSegmentWork vCurr (vPrev ^ 2) (vCurr ^ 2) i = P.segmentWork vPrev vCurr i := by rfl

/-- Tight electrical energy `max (W / η_t) (W * η_b)` associated with mechanical work `W`. -/
noncomputable def minSegmentEnergy {N : ℕ} (P : TrainParams N) (W : ℝ) : ℝ :=
  max (W / P.tractEff) (W * P.brakeEff)
/-- Definitional equation for `TrainParams.minSegmentEnergy`. -/
theorem minSegmentEnergy_def {N : ℕ} (P : TrainParams N) (W : ℝ) :
    P.minSegmentEnergy W = max (W / P.tractEff) (W * P.brakeEff) := by rfl

private theorem mul_brakeEff_le_div_tractEff_of_nonneg {N : ℕ} (P : TrainParams N)
    (ht : 0 < P.tractEff) (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) {W : ℝ} (hW : 0 ≤ W) :
    W * P.brakeEff ≤ W / P.tractEff := by
  have h1 : W * P.brakeEff ≤ W * 1 := mul_le_mul_of_nonneg_left hb1 hW
  have h2 : W ≤ W / P.tractEff := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hW ht1)
  linarith

private theorem div_tractEff_le_mul_brakeEff_of_nonpos {N : ℕ} (P : TrainParams N)
    (ht : 0 < P.tractEff) (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) {W : ℝ} (hW : W ≤ 0) :
    W / P.tractEff ≤ W * P.brakeEff := by
  have h1 : W / P.tractEff ≤ W := (div_le_iff₀ ht).mpr (le_mul_of_le_one_right hW ht1)
  have h2 : W * 1 ≤ W * P.brakeEff := mul_le_mul_of_nonpos_left hb1 hW
  linarith

/-- On nonnegative work `0 ≤ W`, `minSegmentEnergy` reduces to `W / tractEff`. -/
theorem minSegmentEnergy_eq_div_of_nonneg {N : ℕ} (P : TrainParams N) (ht : 0 < P.tractEff)
    (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) {W : ℝ} (hW : 0 ≤ W) :
    P.minSegmentEnergy W = W / P.tractEff :=
  max_eq_left (P.mul_brakeEff_le_div_tractEff_of_nonneg ht ht1 hb1 hW)

/-- On nonpositive work `W ≤ 0`, `minSegmentEnergy` reduces to `W * brakeEff`. -/
theorem minSegmentEnergy_eq_mul_of_nonpos {N : ℕ} (P : TrainParams N) (ht : 0 < P.tractEff)
    (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) {W : ℝ} (hW : W ≤ 0) :
    P.minSegmentEnergy W = W * P.brakeEff :=
  max_eq_right (P.div_tractEff_le_mul_brakeEff_of_nonpos ht ht1 hb1 hW)

/-- `minSegmentEnergy` is strictly monotone when both motor efficiencies are positive. -/
theorem strictMono_minSegmentEnergy {N : ℕ} (P : TrainParams N) (ht : 0 < P.tractEff)
    (hb : 0 < P.brakeEff) : StrictMono P.minSegmentEnergy := by
  intro W₁ W₂ hW; rw [minSegmentEnergy_def P, minSegmentEnergy_def P]
  exact max_lt_max (div_lt_div_of_pos_right hW ht) (mul_lt_mul_of_pos_right hW hb)

/-- `minSegmentEnergy` is continuous on `ℝ`. -/
theorem continuous_minSegmentEnergy {N : ℕ} (P : TrainParams N) :
    Continuous P.minSegmentEnergy := by
  unfold minSegmentEnergy
  exact (continuous_id.div_const P.tractEff).max (continuous_id.mul_const P.brakeEff)

/-- `minSegmentEnergy` is convex on `ℝ`. -/
theorem convexOn_minSegmentEnergy {N : ℕ} (P : TrainParams N) :
    ConvexOn ℝ Set.univ P.minSegmentEnergy := by
  have h1 : ConvexOn ℝ Set.univ (fun W : ℝ ↦ W / P.tractEff) := by
    let f : ℝ →ₗ[ℝ] ℝ := (P.tractEff⁻¹) • LinearMap.id
    have hf : (fun W : ℝ ↦ W / P.tractEff) = f := by ext W; simp [f, div_eq_inv_mul]
    rw [hf]; exact f.convexOn convex_univ
  have h2 : ConvexOn ℝ Set.univ (fun W : ℝ ↦ W * P.brakeEff) := by
    let g : ℝ →ₗ[ℝ] ℝ := P.brakeEff • LinearMap.id
    have hg : (fun W : ℝ ↦ W * P.brakeEff) = g := by ext W; simp [g, mul_comm]
    rw [hg]; exact g.convexOn convex_univ
  exact (h1.sup h2).congr fun _ _ ↦ rfl

/-- Upper bound on the forward energy increment when mechanical work increases by `0 ≤ h`. -/
theorem minSegmentEnergy_add_le {N : ℕ} (P : TrainParams N) (ht : 0 < P.tractEff)
    (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) (W : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P.minSegmentEnergy (W + h) - P.minSegmentEnergy W ≤ h / P.tractEff := by
  have hSlope : P.brakeEff ≤ P.tractEff⁻¹ := hb1.trans ((one_le_inv₀ ht).mpr ht1)
  have hb_le : h * P.brakeEff ≤ h / P.tractEff := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSlope hh
  rw [minSegmentEnergy_def, minSegmentEnergy_def]
  rcases max_cases ((W + h) / P.tractEff) ((W + h) * P.brakeEff) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; have hW : W / P.tractEff ≤ max (W / P.tractEff) (W * P.brakeEff) := le_max_left _ _
    linarith [show (W + h) / P.tractEff = W / P.tractEff + h / P.tractEff by ring]
  · rw [hmax]; have hW : W * P.brakeEff ≤ max (W / P.tractEff) (W * P.brakeEff) := le_max_right _ _
    linarith [show (W + h) * P.brakeEff = W * P.brakeEff + h * P.brakeEff by ring]

/-- Upper bound on the backward energy change when mechanical work decreases by `0 ≤ h`. -/
theorem minSegmentEnergy_sub_le {N : ℕ} (P : TrainParams N) (ht : 0 < P.tractEff)
    (ht1 : P.tractEff ≤ 1) (hb1 : P.brakeEff ≤ 1) (W : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P.minSegmentEnergy (W - h) - P.minSegmentEnergy W ≤ -P.brakeEff * h := by
  have hSlope : P.brakeEff ≤ P.tractEff⁻¹ := hb1.trans ((one_le_inv₀ ht).mpr ht1)
  have hb_le : h * P.brakeEff ≤ h / P.tractEff := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSlope hh
  rw [minSegmentEnergy_def, minSegmentEnergy_def]
  rcases max_cases ((W - h) / P.tractEff) ((W - h) * P.brakeEff) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; have hW : W / P.tractEff ≤ max (W / P.tractEff) (W * P.brakeEff) := le_max_left _ _
    linarith [show (W - h) / P.tractEff = W / P.tractEff - h / P.tractEff by ring]
  · rw [hmax]; have hW : W * P.brakeEff ≤ max (W / P.tractEff) (W * P.brakeEff) := le_max_right _ _
    linarith [show (W - h) * P.brakeEff = W * P.brakeEff - h * P.brakeEff by ring]

end TrainParams

/-! ### Nonconvex EETC trajectories, feasibility, and optimality -/

/-- Decision-variable trajectory for the nonconvex EETC problem on `N` segments. -/
@[ext]
structure NonconvexTraj (N : ℕ) where
  /-- Node speeds $v_0, v_1, \dots, v_N$. -/
  v : Fin (N + 1) → ℝ
  /-- Segment Davis drag forces $f_{i,d}$. -/
  fd : Fin N → ℝ
  /-- Segment tractive/braking forces $F_i$. -/
  F : Fin N → ℝ
  /-- Segment electrical energies $E_i$. -/
  E : Fin N → ℝ

namespace NonconvexTraj

section

variable {N : ℕ}

/-- Zero element of `NonconvexTraj N`. -/
instance : Zero (NonconvexTraj N) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Pointwise addition of `NonconvexTraj N`. -/
instance : Add (NonconvexTraj N) :=
  ⟨fun S T ↦ ⟨S.v + T.v, S.fd + T.fd, S.F + T.F, S.E + T.E⟩⟩
/-- Pointwise negation of `NonconvexTraj N`. -/
instance : Neg (NonconvexTraj N) := ⟨fun S ↦ ⟨-S.v, -S.fd, -S.F, -S.E⟩⟩
/-- Pointwise subtraction of `NonconvexTraj N`. -/
instance : Sub (NonconvexTraj N) :=
  ⟨fun S T ↦ ⟨S.v - T.v, S.fd - T.fd, S.F - T.F, S.E - T.E⟩⟩
/-- Pointwise real scalar multiplication on `NonconvexTraj N`. -/
instance : SMul ℝ (NonconvexTraj N) :=
  ⟨fun c S ↦ ⟨c • S.v, c • S.fd, c • S.F, c • S.E⟩⟩

@[simp] theorem zero_v : (0 : NonconvexTraj N).v = 0 := by rfl
@[simp] theorem zero_fd : (0 : NonconvexTraj N).fd = 0 := by rfl
@[simp] theorem zero_F : (0 : NonconvexTraj N).F = 0 := by rfl
@[simp] theorem zero_E : (0 : NonconvexTraj N).E = 0 := by rfl
@[simp] theorem add_v (S T : NonconvexTraj N) : (S + T).v = S.v + T.v := by rfl
@[simp] theorem add_fd (S T : NonconvexTraj N) : (S + T).fd = S.fd + T.fd := by rfl
@[simp] theorem add_F (S T : NonconvexTraj N) : (S + T).F = S.F + T.F := by rfl
@[simp] theorem add_E (S T : NonconvexTraj N) : (S + T).E = S.E + T.E := by rfl
@[simp] theorem neg_v (S : NonconvexTraj N) : (-S).v = -S.v := by rfl
@[simp] theorem neg_fd (S : NonconvexTraj N) : (-S).fd = -S.fd := by rfl
@[simp] theorem neg_F (S : NonconvexTraj N) : (-S).F = -S.F := by rfl
@[simp] theorem neg_E (S : NonconvexTraj N) : (-S).E = -S.E := by rfl
@[simp] theorem sub_v (S T : NonconvexTraj N) : (S - T).v = S.v - T.v := by rfl
@[simp] theorem sub_fd (S T : NonconvexTraj N) : (S - T).fd = S.fd - T.fd := by rfl
@[simp] theorem sub_F (S T : NonconvexTraj N) : (S - T).F = S.F - T.F := by rfl
@[simp] theorem sub_E (S T : NonconvexTraj N) : (S - T).E = S.E - T.E := by rfl
@[simp] theorem smul_v (c : ℝ) (S : NonconvexTraj N) : (c • S).v = c • S.v := by rfl
@[simp] theorem smul_fd (c : ℝ) (S : NonconvexTraj N) : (c • S).fd = c • S.fd := by rfl
@[simp] theorem smul_F (c : ℝ) (S : NonconvexTraj N) : (c • S).F = c • S.F := by rfl
@[simp] theorem smul_E (c : ℝ) (S : NonconvexTraj N) : (c • S).E = c • S.E := by rfl

/-- Additive commutative group structure on `NonconvexTraj N`. -/
instance : AddCommGroup (NonconvexTraj N) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `NonconvexTraj N`. -/
instance : Module ℝ (NonconvexTraj N) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [smul_eq_mul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_eq_mul, mul_add]
  add_smul c d a := by ext <;> simp [smul_eq_mul, add_mul]
  zero_smul a := by ext <;> simp

/-- Total net electrical energy objective $\sum_{i=1}^N E_i$ of a `NonconvexTraj`. -/
def objective (S : NonconvexTraj N) : ℝ := ∑ i : Fin N, S.E i
/-- Definitional equation for `NonconvexTraj.objective`. -/
theorem objective_def (S : NonconvexTraj N) : S.objective = ∑ i : Fin N, S.E i := by rfl
@[simp] theorem objective_zero : (0 : NonconvexTraj N).objective = 0 := by simp [objective_def]
@[simp] theorem objective_add (S T : NonconvexTraj N) :
    (S + T).objective = S.objective + T.objective := by simp [objective_def, Finset.sum_add_distrib]
@[simp] theorem objective_neg (S : NonconvexTraj N) : (-S).objective = -S.objective := by
  simp [objective_def, Finset.sum_neg_distrib]
@[simp] theorem objective_sub (S T : NonconvexTraj N) :
    (S - T).objective = S.objective - T.objective := by simp [objective_def, Finset.sum_sub_distrib]
@[simp] theorem objective_smul (c : ℝ) (S : NonconvexTraj N) :
    (c • S).objective = c * S.objective := by simp [objective_def, Finset.mul_sum]

/-- `NonconvexTraj.objective` bundled as an `ℝ`-linear functional. -/
def objectiveLinearMap : NonconvexTraj N →ₗ[ℝ] ℝ where
  toFun := objective; map_add' := objective_add; map_smul' := fun c S ↦ by simp [smul_eq_mul]

@[simp]
theorem objectiveLinearMap_apply (S : NonconvexTraj N) :
    objectiveLinearMap S = S.objective := by rfl

end

end NonconvexTraj

/-- Feasibility predicate for the nonconvex EETC optimization problem. -/
@[expose] def IsNonconvexFeasible {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) : Prop :=
  S.v 0 = 0 ∧
    (∀ i : Fin N, 0 < S.v i.succ ∧ S.v i.succ ≤ P.speedLimit i) ∧
    (∑ i : Fin N, P.segLen / S.v i.succ) = P.totalTime ∧
    (∀ i : Fin N, S.fd i = P.davisDrag (S.v i.succ)) ∧
    (∀ i : Fin N, S.F i * P.segLen =
      0.5 * P.mass * (S.v i.succ ^ 2 - S.v i.castSucc ^ 2) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
    (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
    (∀ i : Fin N, -P.maxBrakePower / S.v i.succ ≤ S.F i ∧ S.F i ≤ P.maxTractPower / S.v i.succ) ∧
    (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
      S.F i * P.segLen * P.brakeEff ≤ S.E i)

/-- Definitional equation for `IsNonconvexFeasible`. -/
theorem isNonconvexFeasible_def {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) :
    IsNonconvexFeasible P S = (S.v 0 = 0 ∧
      (∀ i : Fin N, 0 < S.v i.succ ∧ S.v i.succ ≤ P.speedLimit i) ∧
      (∑ i : Fin N, P.segLen / S.v i.succ) = P.totalTime ∧
      (∀ i : Fin N, S.fd i = P.davisDrag (S.v i.succ)) ∧
      (∀ i : Fin N, S.F i * P.segLen = 0.5 * P.mass * (S.v i.succ ^ 2 - S.v i.castSucc ^ 2) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
      (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
      (∀ i : Fin N, -P.maxBrakePower / S.v i.succ ≤ S.F i ∧ S.F i ≤ P.maxTractPower / S.v i.succ) ∧
      (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
        S.F i * P.segLen * P.brakeEff ≤ S.E i)) := by rfl

@[grind =]
theorem isNonconvexFeasible_iff {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) :
    IsNonconvexFeasible P S ↔ S.v 0 = 0 ∧
      (∀ i : Fin N, 0 < S.v i.succ ∧ S.v i.succ ≤ P.speedLimit i) ∧
      (∑ i : Fin N, P.segLen / S.v i.succ) = P.totalTime ∧
      (∀ i : Fin N, S.fd i = P.davisDrag (S.v i.succ)) ∧
      (∀ i : Fin N, S.F i * P.segLen = 0.5 * P.mass * (S.v i.succ ^ 2 - S.v i.castSucc ^ 2) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
      (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
      (∀ i : Fin N, -P.maxBrakePower / S.v i.succ ≤ S.F i ∧ S.F i ≤ P.maxTractPower / S.v i.succ) ∧
      (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
        S.F i * P.segLen * P.brakeEff ≤ S.E i) := by
  exact iff_of_eq (isNonconvexFeasible_def P S)

/-- Global optimality predicate for the nonconvex EETC problem. -/
@[expose] def IsNonconvexOptimal {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) : Prop :=
  IsNonconvexFeasible P S ∧ ∀ T, IsNonconvexFeasible P T → S.objective ≤ T.objective
/-- Definitional equation for `IsNonconvexOptimal`. -/
theorem isNonconvexOptimal_def {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) :
    IsNonconvexOptimal P S =
      (IsNonconvexFeasible P S ∧ ∀ T, IsNonconvexFeasible P T → S.objective ≤ T.objective) := by rfl
@[grind =]
theorem isNonconvexOptimal_iff {N : ℕ} (P : TrainParams N) (S : NonconvexTraj N) :
    IsNonconvexOptimal P S ↔
      IsNonconvexFeasible P S ∧ ∀ T, IsNonconvexFeasible P T → S.objective ≤ T.objective := by
  exact iff_of_eq (isNonconvexOptimal_def P S)

namespace NonconvexTraj

/-- Construct the tight nonconvex trajectory induced by segment speeds `u : Fin N → ℝ` with
initial speed `0`. -/
noncomputable def ofSpeeds {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) : NonconvexTraj N where
  v := Fin.cases 0 u
  fd i := P.davisDrag (u i)
  F i := P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen
  E i := P.minSegmentEnergy (P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i)

@[simp] theorem ofSpeeds_v_zero {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) :
    (ofSpeeds P u).v 0 = 0 := by rfl
@[simp] theorem ofSpeeds_v_succ {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) (i : Fin N) :
    (ofSpeeds P u).v i.succ = u i := by simp [show (ofSpeeds P u).v = Fin.cases 0 u from rfl]
@[simp] theorem ofSpeeds_fd {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) (i : Fin N) :
    (ofSpeeds P u).fd i = P.davisDrag (u i) := by rfl
@[simp] theorem ofSpeeds_F {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) (i : Fin N) :
    (ofSpeeds P u).F i = P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen := by rfl
@[simp] theorem ofSpeeds_E {N : ℕ} (P : TrainParams N) (u : Fin N → ℝ) (i : Fin N) :
    (ofSpeeds P u).E i =
      P.minSegmentEnergy (P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i) := by rfl

end NonconvexTraj

/-- Equivalence between feasibility of `NonconvexTraj.ofSpeeds P u` and the reduced speed-only
constraints on `u` when `0 < P.segLen`. -/
theorem isNonconvexFeasible_ofSpeeds_iff {N : ℕ} {P : TrainParams N} (hSeg : 0 < P.segLen)
    (u : Fin N → ℝ) :
    IsNonconvexFeasible P (NonconvexTraj.ofSpeeds P u) ↔
      (∀ i : Fin N, 0 < u i ∧ u i ≤ P.speedLimit i) ∧
        (∑ i : Fin N, P.segLen / u i) = P.totalTime ∧
        (∀ i : Fin N,
          -P.maxForce ≤ P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen ∧
            P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen ≤ P.maxForce) ∧
        (∀ i : Fin N,
          -P.maxBrakePower / u i ≤
              P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen ∧
            P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen ≤
              P.maxTractPower / u i) := by
  have hSegNe : P.segLen ≠ 0 := hSeg.ne'
  rw [isNonconvexFeasible_iff]
  constructor
  · rintro ⟨_, hlim, htime, _, _, hF, hP, _⟩
    exact ⟨by simpa using hlim, by simpa using htime,
      fun i ↦ by simpa [NonconvexTraj.ofSpeeds] using hF i,
      fun i ↦ by simpa [NonconvexTraj.ofSpeeds] using hP i⟩
  · rintro ⟨hlim, htime, hF, hP⟩
    refine ⟨rfl, by simpa using hlim, by simpa using htime, fun _ ↦ by simp, ?_, hF,
      by simpa using hP, ?_⟩
    · intro i
      simp only [NonconvexTraj.ofSpeeds_F, NonconvexTraj.ofSpeeds_v_succ, NonconvexTraj.ofSpeeds_fd,
        TrainParams.segmentWork_def]
      change (P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i / P.segLen) * P.segLen = _
      rw [div_mul_cancel₀ _ hSegNe, TrainParams.segmentWork_def]; rfl
    · intro i
      simp only [NonconvexTraj.ofSpeeds_F, NonconvexTraj.ofSpeeds_E,
        TrainParams.minSegmentEnergy_def]
      rw [div_mul_cancel₀ _ hSegNe]; exact ⟨le_max_left _ _, le_max_right _ _⟩

private theorem fin_cases_zero_succ {N : ℕ} (f : Fin (N + 1) → ℝ) (hf0 : f 0 = 0)
    (k : Fin (N + 1)) :
    Fin.cases (0 : ℝ) (fun j : Fin N ↦ f j.succ) k = f k := by
  cases k using Fin.cases with | zero => exact hf0.symm | succ i => rfl

/-- Every feasible `NonconvexTraj` has objective at least that of
`ofSpeeds P (fun i ↦ S.v i.succ)`. -/
theorem ofSpeeds_objective_le {N : ℕ} {P : TrainParams N} {S : NonconvexTraj N}
    (hS : IsNonconvexFeasible P S) :
    (NonconvexTraj.ofSpeeds P (fun i ↦ S.v i.succ)).objective ≤ S.objective := by
  rcases hS with ⟨hv0, _, _, hfd, hwork, _, _, hE⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hWorkEq :
      P.segmentWork (Fin.cases 0 (fun j : Fin N ↦ S.v j.succ) i.castSucc) (S.v i.succ) i =
        S.F i * P.segLen := by
    rw [fin_cases_zero_succ S.v hv0, TrainParams.segmentWork_def, ← hfd i, (hwork i).symm]
  simp only [NonconvexTraj.ofSpeeds_E, hWorkEq, TrainParams.minSegmentEnergy_def]
  exact max_le (hE i).1 (hE i).2

/-- At any nonconvex optimum `S`, electrical energy is tight:
`S.E i = P.minSegmentEnergy (S.F i * P.segLen)`. -/
theorem E_eq_minSegmentEnergy_of_isNonconvexOptimal {N : ℕ} {P : TrainParams N}
    (hSeg : 0 < P.segLen) {S : NonconvexTraj N} (hopt : IsNonconvexOptimal P S) (i : Fin N) :
    S.E i = P.minSegmentEnergy (S.F i * P.segLen) := by
  rcases hopt with ⟨hS, hmin⟩
  rcases hS with ⟨hv0, hlim, htime, hfd, hwork, hF, hP, hE⟩
  let u : Fin N → ℝ := fun j ↦ S.v j.succ
  have hWorkEq : ∀ j : Fin N,
      P.segmentWork (Fin.cases 0 u j.castSucc) (u j) j = S.F j * P.segLen := fun j ↦ by
    rw [fin_cases_zero_succ S.v hv0, TrainParams.segmentWork_def, ← hfd j, (hwork j).symm]
  have hT_feas : IsNonconvexFeasible P (NonconvexTraj.ofSpeeds P u) := by
    rw [isNonconvexFeasible_ofSpeeds_iff hSeg u]
    refine ⟨hlim, htime, ?_, ?_⟩
    · intro j; rw [hWorkEq j, mul_div_cancel_right₀ _ hSeg.ne']; exact hF j
    · intro j; rw [hWorkEq j, mul_div_cancel_right₀ _ hSeg.ne']; exact hP j
  have hterm_le : ∀ j : Fin N, (NonconvexTraj.ofSpeeds P u).E j ≤ S.E j := fun j ↦ by
    rw [NonconvexTraj.ofSpeeds_E, hWorkEq j, TrainParams.minSegmentEnergy_def]
    exact max_le (hE j).1 (hE j).2
  have hsum_eq : (∑ j : Fin N, (NonconvexTraj.ofSpeeds P u).E j) = ∑ j : Fin N, S.E j :=
    le_antisymm (Finset.sum_le_sum fun j _ ↦ hterm_le j) (hmin _ hT_feas)
  have hi_eq : (NonconvexTraj.ofSpeeds P u).E i = S.E i := by
    by_contra hne
    have hlt : (NonconvexTraj.ofSpeeds P u).E i < S.E i := lt_of_le_of_ne (hterm_le i) hne
    exact (Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hlt⟩).ne hsum_eq
  rw [← hi_eq, NonconvexTraj.ofSpeeds_E, hWorkEq i]

/-! ### Relaxed EETC trajectories, feasibility, and optimality -/

/-- Decision-variable trajectory for the relaxed convex EETC problem on `N` segments. -/
@[ext]
structure RelaxedTraj (N : ℕ) where
  /-- Node speeds $v_0, v_1, \dots, v_N$. -/
  v : Fin (N + 1) → ℝ
  /-- Reciprocal-speed auxiliary variables $\alpha_i$. -/
  α : Fin N → ℝ
  /-- Squared-speed auxiliary variables $\beta_0, \beta_1, \dots, \beta_N$. -/
  β : Fin (N + 1) → ℝ
  /-- Segment Davis drag forces $f_{i,d}$. -/
  fd : Fin N → ℝ
  /-- Segment tractive/braking forces $F_i$. -/
  F : Fin N → ℝ
  /-- Segment electrical energies $E_i$. -/
  E : Fin N → ℝ

namespace RelaxedTraj

section

variable {N : ℕ}

/-- Zero element of `RelaxedTraj N`. -/
instance : Zero (RelaxedTraj N) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- Pointwise addition of `RelaxedTraj N`. -/
instance : Add (RelaxedTraj N) :=
  ⟨fun S T ↦ ⟨S.v + T.v, S.α + T.α, S.β + T.β, S.fd + T.fd, S.F + T.F, S.E + T.E⟩⟩
/-- Pointwise negation of `RelaxedTraj N`. -/
instance : Neg (RelaxedTraj N) := ⟨fun S ↦ ⟨-S.v, -S.α, -S.β, -S.fd, -S.F, -S.E⟩⟩
/-- Pointwise subtraction of `RelaxedTraj N`. -/
instance : Sub (RelaxedTraj N) :=
  ⟨fun S T ↦ ⟨S.v - T.v, S.α - T.α, S.β - T.β, S.fd - T.fd, S.F - T.F, S.E - T.E⟩⟩
/-- Pointwise real scalar multiplication on `RelaxedTraj N`. -/
instance : SMul ℝ (RelaxedTraj N) :=
  ⟨fun c S ↦ ⟨c • S.v, c • S.α, c • S.β, c • S.fd, c • S.F, c • S.E⟩⟩

@[simp] theorem zero_v : (0 : RelaxedTraj N).v = 0 := by rfl
@[simp] theorem zero_alpha : (0 : RelaxedTraj N).α = 0 := by rfl
@[simp] theorem zero_beta : (0 : RelaxedTraj N).β = 0 := by rfl
@[simp] theorem zero_fd : (0 : RelaxedTraj N).fd = 0 := by rfl
@[simp] theorem zero_F : (0 : RelaxedTraj N).F = 0 := by rfl
@[simp] theorem zero_E : (0 : RelaxedTraj N).E = 0 := by rfl
@[simp] theorem add_v (S T : RelaxedTraj N) : (S + T).v = S.v + T.v := by rfl
@[simp] theorem add_alpha (S T : RelaxedTraj N) : (S + T).α = S.α + T.α := by rfl
@[simp] theorem add_beta (S T : RelaxedTraj N) : (S + T).β = S.β + T.β := by rfl
@[simp] theorem add_fd (S T : RelaxedTraj N) : (S + T).fd = S.fd + T.fd := by rfl
@[simp] theorem add_F (S T : RelaxedTraj N) : (S + T).F = S.F + T.F := by rfl
@[simp] theorem add_E (S T : RelaxedTraj N) : (S + T).E = S.E + T.E := by rfl
@[simp] theorem neg_v (S : RelaxedTraj N) : (-S).v = -S.v := by rfl
@[simp] theorem neg_alpha (S : RelaxedTraj N) : (-S).α = -S.α := by rfl
@[simp] theorem neg_beta (S : RelaxedTraj N) : (-S).β = -S.β := by rfl
@[simp] theorem neg_fd (S : RelaxedTraj N) : (-S).fd = -S.fd := by rfl
@[simp] theorem neg_F (S : RelaxedTraj N) : (-S).F = -S.F := by rfl
@[simp] theorem neg_E (S : RelaxedTraj N) : (-S).E = -S.E := by rfl
@[simp] theorem sub_v (S T : RelaxedTraj N) : (S - T).v = S.v - T.v := by rfl
@[simp] theorem sub_alpha (S T : RelaxedTraj N) : (S - T).α = S.α - T.α := by rfl
@[simp] theorem sub_beta (S T : RelaxedTraj N) : (S - T).β = S.β - T.β := by rfl
@[simp] theorem sub_fd (S T : RelaxedTraj N) : (S - T).fd = S.fd - T.fd := by rfl
@[simp] theorem sub_F (S T : RelaxedTraj N) : (S - T).F = S.F - T.F := by rfl
@[simp] theorem sub_E (S T : RelaxedTraj N) : (S - T).E = S.E - T.E := by rfl
@[simp] theorem smul_v (c : ℝ) (S : RelaxedTraj N) : (c • S).v = c • S.v := by rfl
@[simp] theorem smul_alpha (c : ℝ) (S : RelaxedTraj N) : (c • S).α = c • S.α := by rfl
@[simp] theorem smul_beta (c : ℝ) (S : RelaxedTraj N) : (c • S).β = c • S.β := by rfl
@[simp] theorem smul_fd (c : ℝ) (S : RelaxedTraj N) : (c • S).fd = c • S.fd := by rfl
@[simp] theorem smul_F (c : ℝ) (S : RelaxedTraj N) : (c • S).F = c • S.F := by rfl
@[simp] theorem smul_E (c : ℝ) (S : RelaxedTraj N) : (c • S).E = c • S.E := by rfl

/-- Additive commutative group structure on `RelaxedTraj N`. -/
instance : AddCommGroup (RelaxedTraj N) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `RelaxedTraj N`. -/
instance : Module ℝ (RelaxedTraj N) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [smul_eq_mul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_eq_mul, mul_add]
  add_smul c d a := by ext <;> simp [smul_eq_mul, add_mul]
  zero_smul a := by ext <;> simp

/-- Total net electrical energy objective $\sum_{i=1}^N E_i$ of a `RelaxedTraj`. -/
def objective (S : RelaxedTraj N) : ℝ := ∑ i : Fin N, S.E i
/-- Definitional equation for `RelaxedTraj.objective`. -/
theorem objective_def (S : RelaxedTraj N) : S.objective = ∑ i : Fin N, S.E i := by rfl
@[simp] theorem objective_zero : (0 : RelaxedTraj N).objective = 0 := by simp [objective_def]
@[simp] theorem objective_add (S T : RelaxedTraj N) :
    (S + T).objective = S.objective + T.objective := by simp [objective_def, Finset.sum_add_distrib]
@[simp] theorem objective_neg (S : RelaxedTraj N) : (-S).objective = -S.objective := by
  simp [objective_def, Finset.sum_neg_distrib]
@[simp] theorem objective_sub (S T : RelaxedTraj N) :
    (S - T).objective = S.objective - T.objective := by simp [objective_def, Finset.sum_sub_distrib]
@[simp] theorem objective_smul (c : ℝ) (S : RelaxedTraj N) :
    (c • S).objective = c * S.objective := by simp [objective_def, Finset.mul_sum]

/-- `RelaxedTraj.objective` bundled as an `ℝ`-linear functional. -/
def objectiveLinearMap : RelaxedTraj N →ₗ[ℝ] ℝ where
  toFun := objective; map_add' := objective_add; map_smul' := fun c S ↦ by simp [smul_eq_mul]

@[simp]
theorem objectiveLinearMap_apply (S : RelaxedTraj N) : objectiveLinearMap S = S.objective := by rfl

end

end RelaxedTraj

/-- Literal Section 2.2 feasibility predicate for the relaxed convex EETC problem.
Note that the quadratic constraint $v_i^2 \le \beta_i$ is imposed on `i.val + 1 < N`
(corresponding to $i = 1, \dots, N - 1$). -/
@[expose] def IsRelaxedFeasible {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) : Prop :=
  S.v 0 = 0 ∧ S.β 0 = 0 ∧
    (∀ i : Fin N, 0 < S.v i.succ) ∧
    (∀ i : Fin N, 0 ≤ S.β i.succ) ∧
    (∀ i : Fin N, 1 / S.v i.succ ≤ S.α i) ∧
    (∀ i : Fin N, i.val + 1 < N → S.v i.succ ^ 2 ≤ S.β i.succ) ∧
    (∀ i : Fin N, S.β i.succ ≤ P.speedLimit i ^ 2) ∧
    (∑ i : Fin N, P.segLen * S.α i) = P.totalTime ∧
    (∀ i : Fin N, S.fd i = P.relaxedDavisDrag (S.v i.succ) (S.β i.succ)) ∧
    (∀ i : Fin N, S.F i * P.segLen =
      0.5 * P.mass * (S.β i.succ - S.β i.castSucc) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
    (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
    (∀ i : Fin N, -P.maxBrakePower * S.α i ≤ S.F i ∧ S.F i ≤ P.maxTractPower * S.α i) ∧
    (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
      S.F i * P.segLen * P.brakeEff ≤ S.E i)

/-- Definitional equation for `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsRelaxedFeasible P S = (S.v 0 = 0 ∧ S.β 0 = 0 ∧ (∀ i : Fin N, 0 < S.v i.succ) ∧
      (∀ i : Fin N, 0 ≤ S.β i.succ) ∧ (∀ i : Fin N, 1 / S.v i.succ ≤ S.α i) ∧
      (∀ i : Fin N, i.val + 1 < N → S.v i.succ ^ 2 ≤ S.β i.succ) ∧
      (∀ i : Fin N, S.β i.succ ≤ P.speedLimit i ^ 2) ∧
      (∑ i : Fin N, P.segLen * S.α i) = P.totalTime ∧
      (∀ i : Fin N, S.fd i = P.relaxedDavisDrag (S.v i.succ) (S.β i.succ)) ∧
      (∀ i : Fin N, S.F i * P.segLen = 0.5 * P.mass * (S.β i.succ - S.β i.castSucc) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
      (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
      (∀ i : Fin N, -P.maxBrakePower * S.α i ≤ S.F i ∧ S.F i ≤ P.maxTractPower * S.α i) ∧
      (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
        S.F i * P.segLen * P.brakeEff ≤ S.E i)) := by rfl

@[grind =]
theorem isRelaxedFeasible_iff {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsRelaxedFeasible P S ↔ S.v 0 = 0 ∧ S.β 0 = 0 ∧ (∀ i : Fin N, 0 < S.v i.succ) ∧
      (∀ i : Fin N, 0 ≤ S.β i.succ) ∧ (∀ i : Fin N, 1 / S.v i.succ ≤ S.α i) ∧
      (∀ i : Fin N, i.val + 1 < N → S.v i.succ ^ 2 ≤ S.β i.succ) ∧
      (∀ i : Fin N, S.β i.succ ≤ P.speedLimit i ^ 2) ∧
      (∑ i : Fin N, P.segLen * S.α i) = P.totalTime ∧
      (∀ i : Fin N, S.fd i = P.relaxedDavisDrag (S.v i.succ) (S.β i.succ)) ∧
      (∀ i : Fin N, S.F i * P.segLen = 0.5 * P.mass * (S.β i.succ - S.β i.castSucc) +
        S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
      (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
      (∀ i : Fin N, -P.maxBrakePower * S.α i ≤ S.F i ∧ S.F i ≤ P.maxTractPower * S.α i) ∧
      (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
        S.F i * P.segLen * P.brakeEff ≤ S.E i) := by exact iff_of_eq (isRelaxedFeasible_def P S)

/-- Full-horizon feasibility predicate for the relaxed convex EETC problem, enforcing
$v_i^2 \le \beta_i$ across all `i : Fin N` (including the terminal node `i = N`). -/
@[expose] def IsFullRelaxedFeasible {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) : Prop :=
  IsRelaxedFeasible P S ∧ ∀ i : Fin N, S.v i.succ ^ 2 ≤ S.β i.succ
/-- Definitional equation for `IsFullRelaxedFeasible`. -/
theorem isFullRelaxedFeasible_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsFullRelaxedFeasible P S =
      (IsRelaxedFeasible P S ∧ ∀ i : Fin N, S.v i.succ ^ 2 ≤ S.β i.succ) := by rfl
@[grind =]
theorem isFullRelaxedFeasible_iff {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsFullRelaxedFeasible P S ↔
      IsRelaxedFeasible P S ∧ ∀ i : Fin N, S.v i.succ ^ 2 ≤ S.β i.succ := by
  exact iff_of_eq (isFullRelaxedFeasible_def P S)

/-- Expanded equivalence for `IsFullRelaxedFeasible` merging the partial and terminal quadratic
constraints. -/
theorem isFullRelaxedFeasible_iff_all {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsFullRelaxedFeasible P S ↔
      S.v 0 = 0 ∧ S.β 0 = 0 ∧
        (∀ i : Fin N, 0 < S.v i.succ) ∧
        (∀ i : Fin N, 1 / S.v i.succ ≤ S.α i) ∧
        (∀ i : Fin N, S.v i.succ ^ 2 ≤ S.β i.succ) ∧
        (∀ i : Fin N, S.β i.succ ≤ P.speedLimit i ^ 2) ∧
        (∑ i : Fin N, P.segLen * S.α i) = P.totalTime ∧
        (∀ i : Fin N, S.fd i = P.relaxedDavisDrag (S.v i.succ) (S.β i.succ)) ∧
        (∀ i : Fin N, S.F i * P.segLen =
          0.5 * P.mass * (S.β i.succ - S.β i.castSucc) +
            S.fd i * P.segLen + P.mass * P.gravity * P.altDiff i) ∧
        (∀ i : Fin N, -P.maxForce ≤ S.F i ∧ S.F i ≤ P.maxForce) ∧
        (∀ i : Fin N, -P.maxBrakePower * S.α i ≤ S.F i ∧ S.F i ≤ P.maxTractPower * S.α i) ∧
        (∀ i : Fin N, S.F i * P.segLen / P.tractEff ≤ S.E i ∧
          S.F i * P.segLen * P.brakeEff ≤ S.E i) := by
  rw [isFullRelaxedFeasible_iff, isRelaxedFeasible_iff]
  constructor
  · rintro ⟨⟨hv0, hβ0, hvpos, _, hα, _, hβlim, htime, hfd, hwork, hF, hP, hE⟩, hβall⟩
    exact ⟨hv0, hβ0, hvpos, hα, hβall, hβlim, htime, hfd, hwork, hF, hP, hE⟩
  · rintro ⟨hv0, hβ0, hvpos, hα, hβall, hβlim, htime, hfd, hwork, hF, hP, hE⟩
    refine ⟨⟨hv0, hβ0, hvpos, fun i ↦ (sq_nonneg _).trans (hβall i), hα,
      fun i _ ↦ hβall i, hβlim, htime, hfd, hwork, hF, hP, hE⟩, hβall⟩

/-- Every segment variable `α i` is strictly positive in a relaxed feasible trajectory. -/
theorem IsRelaxedFeasible.alpha_pos {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (i : Fin N) : 0 < S.α i :=
  lt_of_lt_of_le (one_div_pos.mpr (hS.2.2.1 i)) (hS.2.2.2.2.1 i)

/-- The product `S.α i * S.v i.succ` is at least `1` in any relaxed feasible trajectory. -/
theorem IsRelaxedFeasible.one_le_alpha_mul_vel {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (i : Fin N) : 1 ≤ S.α i * S.v i.succ :=
  (div_le_iff₀ (hS.2.2.1 i)).mp (hS.2.2.2.2.1 i)

/-- In a full-horizon relaxed feasible trajectory, every speed obeys the segment speed limit
when speed limits are nonnegative. -/
theorem IsFullRelaxedFeasible.vel_le_speedLimit {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsFullRelaxedFeasible P S) (hlim : ∀ i : Fin N, 0 ≤ P.speedLimit i) (i : Fin N) :
    S.v i.succ ≤ P.speedLimit i := by
  rw [isFullRelaxedFeasible_iff_all] at hS
  exact le_of_sq_le_sq ((hS.2.2.2.2.1 i).trans (hS.2.2.2.2.2.1 i)) (hlim i)

/-- Global optimality predicate for the literal Section 2.2 relaxed EETC problem. -/
@[expose] def IsRelaxedOptimal {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) : Prop :=
  IsRelaxedFeasible P S ∧ ∀ T, IsRelaxedFeasible P T → S.objective ≤ T.objective
/-- Definitional equation for `IsRelaxedOptimal`. -/
theorem isRelaxedOptimal_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsRelaxedOptimal P S =
      (IsRelaxedFeasible P S ∧ ∀ T, IsRelaxedFeasible P T → S.objective ≤ T.objective) := by rfl
@[grind =]
theorem isRelaxedOptimal_iff {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsRelaxedOptimal P S ↔
      IsRelaxedFeasible P S ∧ ∀ T, IsRelaxedFeasible P T → S.objective ≤ T.objective := by
  exact iff_of_eq (isRelaxedOptimal_def P S)

/-- Global optimality predicate for the full-horizon relaxed EETC problem. -/
@[expose] def IsFullRelaxedOptimal {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) : Prop :=
  IsFullRelaxedFeasible P S ∧ ∀ T, IsFullRelaxedFeasible P T → S.objective ≤ T.objective
/-- Definitional equation for `IsFullRelaxedOptimal`. -/
theorem isFullRelaxedOptimal_def {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsFullRelaxedOptimal P S =
      (IsFullRelaxedFeasible P S ∧
        ∀ T, IsFullRelaxedFeasible P T → S.objective ≤ T.objective) := by rfl
@[grind =]
theorem isFullRelaxedOptimal_iff {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N) :
    IsFullRelaxedOptimal P S ↔
      IsFullRelaxedFeasible P S ∧
        ∀ T, IsFullRelaxedFeasible P T → S.objective ≤ T.objective := by
  exact iff_of_eq (isFullRelaxedOptimal_def P S)

namespace RelaxedTraj

/-- Construct the tight relaxed trajectory induced by decision triples `(u, α, β)` with
initial `v 0 = 0` and `β 0 = 0`. -/
noncomputable def ofVars {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) : RelaxedTraj N where
  v := Fin.cases 0 u
  α := α
  β := Fin.cases 0 β
  fd i := P.relaxedDavisDrag (u i) (β i)
  F i := P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen
  E i := P.minSegmentEnergy
    (P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i)

@[simp] theorem ofVars_v_zero {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) :
    (ofVars P u α β).v 0 = 0 := by rfl
@[simp] theorem ofVars_v_succ {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) (i : Fin N) :
    (ofVars P u α β).v i.succ = u i := by simp [show (ofVars P u α β).v = Fin.cases 0 u from rfl]
@[simp] theorem ofVars_alpha {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) :
    (ofVars P u α β).α = α := by rfl
@[simp] theorem ofVars_beta_zero {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) :
    (ofVars P u α β).β 0 = 0 := by rfl
@[simp] theorem ofVars_beta_succ {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) (i : Fin N) :
    (ofVars P u α β).β i.succ = β i := by simp [show (ofVars P u α β).β = Fin.cases 0 β from rfl]
@[simp] theorem ofVars_fd {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) (i : Fin N) :
    (ofVars P u α β).fd i = P.relaxedDavisDrag (u i) (β i) := by rfl
@[simp] theorem ofVars_F {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) (i : Fin N) :
    (ofVars P u α β).F i =
      P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen := by rfl
@[simp] theorem ofVars_E {N : ℕ} (P : TrainParams N) (u α β : Fin N → ℝ) (i : Fin N) :
    (ofVars P u α β).E i =
      P.minSegmentEnergy
        (P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i) := by rfl

end RelaxedTraj

/-- Equivalence between `IsRelaxedFeasible P (RelaxedTraj.ofVars P u α β)` and the reduced
constraints on `(u, α, β)` when `0 < P.segLen`. -/
theorem isRelaxedFeasible_ofVars_iff {N : ℕ} {P : TrainParams N} (hSeg : 0 < P.segLen)
    (u α β : Fin N → ℝ) :
    IsRelaxedFeasible P (RelaxedTraj.ofVars P u α β) ↔
      (∀ i : Fin N, 0 < u i) ∧
        (∀ i : Fin N, 0 ≤ β i) ∧
        (∀ i : Fin N, 1 / u i ≤ α i) ∧
        (∀ i : Fin N, i.val + 1 < N → u i ^ 2 ≤ β i) ∧
        (∀ i : Fin N, β i ≤ P.speedLimit i ^ 2) ∧
        (∑ i : Fin N, P.segLen * α i) = P.totalTime ∧
        (∀ i : Fin N,
          -P.maxForce ≤
              P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ∧
            P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ≤
              P.maxForce) ∧
        (∀ i : Fin N,
          -P.maxBrakePower * α i ≤
              P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ∧
            P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ≤
              P.maxTractPower * α i) := by
  have hSegNe : P.segLen ≠ 0 := hSeg.ne'
  rw [isRelaxedFeasible_iff]
  constructor
  · rintro ⟨_, _, hupos, hβnonneg, hα, hβpart, hβlim, htime, _, _, hF, hP, _⟩
    exact ⟨by simpa using hupos, by simpa using hβnonneg, by simpa using hα,
      by simpa using hβpart, by simpa using hβlim, htime,
      fun i ↦ by simpa [RelaxedTraj.ofVars] using hF i,
      fun i ↦ by simpa [RelaxedTraj.ofVars] using hP i⟩
  · rintro ⟨hupos, hβnonneg, hα, hβpart, hβlim, htime, hF, hP⟩
    refine ⟨rfl, rfl, by simpa using hupos, by simpa using hβnonneg, by simpa using hα,
      by simpa using hβpart, by simpa using hβlim, htime, fun _ ↦ by simp, ?_, hF, hP, ?_⟩
    · intro i
      simp only [RelaxedTraj.ofVars_F, RelaxedTraj.ofVars_beta_succ, RelaxedTraj.ofVars_fd,
        TrainParams.relaxedSegmentWork_def]
      change (P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen) *
        P.segLen = _
      rw [div_mul_cancel₀ _ hSegNe, TrainParams.relaxedSegmentWork_def]; rfl
    · intro i
      simp only [RelaxedTraj.ofVars_F, RelaxedTraj.ofVars_E, TrainParams.minSegmentEnergy_def]
      rw [div_mul_cancel₀ _ hSegNe]; exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- Equivalence between `IsFullRelaxedFeasible P (RelaxedTraj.ofVars P u α β)` and the reduced
full-horizon constraints on `(u, α, β)` when `0 < P.segLen`. -/
theorem isFullRelaxedFeasible_ofVars_iff {N : ℕ} {P : TrainParams N} (hSeg : 0 < P.segLen)
    (u α β : Fin N → ℝ) :
    IsFullRelaxedFeasible P (RelaxedTraj.ofVars P u α β) ↔
      (∀ i : Fin N, 0 < u i) ∧
        (∀ i : Fin N, 1 / u i ≤ α i) ∧
        (∀ i : Fin N, u i ^ 2 ≤ β i) ∧
        (∀ i : Fin N, β i ≤ P.speedLimit i ^ 2) ∧
        (∑ i : Fin N, P.segLen * α i) = P.totalTime ∧
        (∀ i : Fin N,
          -P.maxForce ≤
              P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ∧
            P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ≤
              P.maxForce) ∧
        (∀ i : Fin N,
          -P.maxBrakePower * α i ≤
              P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ∧
            P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ≤
              P.maxTractPower * α i) := by
  rw [isFullRelaxedFeasible_iff, isRelaxedFeasible_ofVars_iff hSeg]
  simp only [RelaxedTraj.ofVars_v_succ, RelaxedTraj.ofVars_beta_succ]
  constructor
  · rintro ⟨⟨hupos, _, hα, _, hβlim, htime, hF, hP⟩, hβall⟩
    exact ⟨hupos, hα, hβall, hβlim, htime, hF, hP⟩
  · rintro ⟨hupos, hα, hβall, hβlim, htime, hF, hP⟩
    exact ⟨⟨hupos, fun i ↦ (sq_nonneg _).trans (hβall i), hα,
      fun i _ ↦ hβall i, hβlim, htime, hF, hP⟩, hβall⟩

private theorem relaxedWork_eq_mul {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (j : Fin N) :
    P.relaxedSegmentWork (S.v j.succ) (Fin.cases 0 (fun k : Fin N ↦ S.β k.succ) j.castSucc)
        (S.β j.succ) j = S.F j * P.segLen := by
  rw [fin_cases_zero_succ S.β hS.2.1, TrainParams.relaxedSegmentWork_def,
    ← hS.2.2.2.2.2.2.2.2.1 j, (hS.2.2.2.2.2.2.2.2.2.1 j).symm]

private theorem isRelaxedFeasible_ofVars_self {N : ℕ} {P : TrainParams N} (hSeg : 0 < P.segLen)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) :
    IsRelaxedFeasible P (RelaxedTraj.ofVars P (fun j ↦ S.v j.succ) S.α (fun j ↦ S.β j.succ)) := by
  rw [isRelaxedFeasible_ofVars_iff hSeg]
  refine ⟨hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [relaxedWork_eq_mul hS j, mul_div_cancel_right₀ _ hSeg.ne']
    exact hS.2.2.2.2.2.2.2.2.2.2.1 j
  · rw [relaxedWork_eq_mul hS j, mul_div_cancel_right₀ _ hSeg.ne']
    exact hS.2.2.2.2.2.2.2.2.2.2.2.1 j

/-- Every relaxed feasible trajectory has objective at least that of the tight `ofVars`
trajectory constructed from its `(v, α, β)` components. -/
theorem ofVars_objective_le {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) :
    (RelaxedTraj.ofVars P (fun i ↦ S.v i.succ) S.α (fun i ↦ S.β i.succ)).objective ≤
      S.objective := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RelaxedTraj.ofVars_E, relaxedWork_eq_mul hS i, TrainParams.minSegmentEnergy_def]
  exact max_le (hS.2.2.2.2.2.2.2.2.2.2.2.2 i).1 (hS.2.2.2.2.2.2.2.2.2.2.2.2 i).2

private theorem relaxed_E_eq_minSegmentEnergy_core {N : ℕ} {P : TrainParams N}
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    (hmin : S.objective ≤
      (RelaxedTraj.ofVars P (fun j ↦ S.v j.succ) S.α (fun j ↦ S.β j.succ)).objective)
    (i : Fin N) :
    S.E i = P.minSegmentEnergy (S.F i * P.segLen) := by
  let T := RelaxedTraj.ofVars P (fun j ↦ S.v j.succ) S.α (fun j ↦ S.β j.succ)
  have hterm_le : ∀ j : Fin N, T.E j ≤ S.E j := fun j ↦ by
    simp only [T, RelaxedTraj.ofVars_E, relaxedWork_eq_mul hS j, TrainParams.minSegmentEnergy_def]
    exact max_le (hS.2.2.2.2.2.2.2.2.2.2.2.2 j).1 (hS.2.2.2.2.2.2.2.2.2.2.2.2 j).2
  have hsum_eq : (∑ j : Fin N, T.E j) = ∑ j : Fin N, S.E j :=
    le_antisymm (Finset.sum_le_sum fun j _ ↦ hterm_le j) hmin
  have hi_eq : T.E i = S.E i := by
    by_contra hne
    have hlt : T.E i < S.E i := lt_of_le_of_ne (hterm_le i) hne
    exact (Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hlt⟩).ne hsum_eq
  simpa [T, RelaxedTraj.ofVars_E, relaxedWork_eq_mul hS i] using hi_eq.symm

/-- At any optimal solution of the literal relaxed problem, electrical energy is tight:
`S.E i = P.minSegmentEnergy (S.F i * P.segLen)`. -/
theorem E_eq_minSegmentEnergy_of_isRelaxedOptimal {N : ℕ} {P : TrainParams N} (hSeg : 0 < P.segLen)
    {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S) (i : Fin N) :
    S.E i = P.minSegmentEnergy (S.F i * P.segLen) :=
  relaxed_E_eq_minSegmentEnergy_core hopt.1
    (hopt.2 _ (isRelaxedFeasible_ofVars_self hSeg hopt.1)) i

/-- At any optimal solution of the full-horizon relaxed problem, electrical energy is tight:
`S.E i = P.minSegmentEnergy (S.F i * P.segLen)`. -/
theorem E_eq_minSegmentEnergy_of_isFullRelaxedOptimal {N : ℕ} {P : TrainParams N}
    (hSeg : 0 < P.segLen) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S) (i : Fin N) :
    S.E i = P.minSegmentEnergy (S.F i * P.segLen) :=
  relaxed_E_eq_minSegmentEnergy_core hopt.1.1
    (hopt.2 _ ⟨isRelaxedFeasible_ofVars_self hSeg hopt.1.1, hopt.1.2⟩) i

/-! ### Lifting, projection, and relaxation sandwich -/

/-- Lift a nonconvex trajectory to a relaxed trajectory via $\alpha_i = 1 / v_i$ and
$\beta_k = v_k^2$. -/
noncomputable def NonconvexTraj.toRelaxedTraj {N : ℕ} (S : NonconvexTraj N) : RelaxedTraj N where
  v := S.v; α i := 1 / S.v i.succ; β k := S.v k ^ 2; fd := S.fd; F := S.F; E := S.E

namespace NonconvexTraj

@[simp] theorem toRelaxedTraj_v {N : ℕ} (S : NonconvexTraj N) : S.toRelaxedTraj.v = S.v := by rfl
@[simp] theorem toRelaxedTraj_alpha {N : ℕ} (S : NonconvexTraj N) (i : Fin N) :
    S.toRelaxedTraj.α i = 1 / S.v i.succ := by rfl
@[simp] theorem toRelaxedTraj_beta {N : ℕ} (S : NonconvexTraj N) (k : Fin (N + 1)) :
    S.toRelaxedTraj.β k = S.v k ^ 2 := by rfl
@[simp] theorem toRelaxedTraj_fd {N : ℕ} (S : NonconvexTraj N) : S.toRelaxedTraj.fd = S.fd := by rfl
@[simp] theorem toRelaxedTraj_F {N : ℕ} (S : NonconvexTraj N) : S.toRelaxedTraj.F = S.F := by rfl
@[simp] theorem toRelaxedTraj_E {N : ℕ} (S : NonconvexTraj N) : S.toRelaxedTraj.E = S.E := by rfl
@[simp] theorem toRelaxedTraj_objective {N : ℕ} (S : NonconvexTraj N) :
    S.toRelaxedTraj.objective = S.objective := by rfl

end NonconvexTraj

/-- Every nonconvex feasible trajectory lifts to a full-horizon relaxed feasible trajectory. -/
theorem IsNonconvexFeasible.isFullRelaxedFeasible_toRelaxedTraj {N : ℕ} {P : TrainParams N}
    {S : NonconvexTraj N} (hS : IsNonconvexFeasible P S) :
    IsFullRelaxedFeasible P S.toRelaxedTraj := by
  rcases hS with ⟨hv0, hlim, htime, hfd, hwork, hF, hP, hE⟩
  rw [isFullRelaxedFeasible_iff_all]
  refine ⟨hv0, by simp [hv0], fun i ↦ (hlim i).1, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_, ?_,
    ?_, hF, ?_, hE⟩
  · intro i; exact pow_le_pow_left₀ (hlim i).1.le (hlim i).2 2
  · convert htime using 2 with i; simp [div_eq_mul_inv]
  · intro i; simpa [TrainParams.relaxedDavisDrag_def, TrainParams.davisDrag_def] using hfd i
  · intro i; simpa using hwork i
  · intro i; simpa [div_eq_mul_inv] using hP i

/-- Every nonconvex feasible trajectory lifts to a literal relaxed feasible trajectory. -/
theorem IsNonconvexFeasible.isRelaxedFeasible_toRelaxedTraj {N : ℕ} {P : TrainParams N}
    {S : NonconvexTraj N} (hS : IsNonconvexFeasible P S) :
    IsRelaxedFeasible P S.toRelaxedTraj :=
  hS.isFullRelaxedFeasible_toRelaxedTraj.1

/-- Project a relaxed trajectory back to a nonconvex trajectory by forgetting `α` and `β`. -/
def RelaxedTraj.toNonconvexTraj {N : ℕ} (S : RelaxedTraj N) : NonconvexTraj N where
  v := S.v; fd := S.fd; F := S.F; E := S.E

namespace RelaxedTraj

@[simp] theorem toNonconvexTraj_v {N : ℕ} (S : RelaxedTraj N) : S.toNonconvexTraj.v = S.v := by rfl
@[simp] theorem toNonconvexTraj_fd {N : ℕ} (S : RelaxedTraj N) :
    S.toNonconvexTraj.fd = S.fd := by rfl
@[simp] theorem toNonconvexTraj_F {N : ℕ} (S : RelaxedTraj N) : S.toNonconvexTraj.F = S.F := by rfl
@[simp] theorem toNonconvexTraj_E {N : ℕ} (S : RelaxedTraj N) : S.toNonconvexTraj.E = S.E := by rfl
@[simp] theorem toNonconvexTraj_objective {N : ℕ} (S : RelaxedTraj N) :
    S.toNonconvexTraj.objective = S.objective := by rfl

end RelaxedTraj

/-- When the relaxed constraints `α_i * v_i = 1` and `β_i = v_i^2` hold with equality, a
relaxed feasible trajectory projects to a nonconvex feasible trajectory. -/
theorem isNonconvexFeasible_toNonconvexTraj {N : ℕ} {P : TrainParams N}
    (hlim : ∀ i : Fin N, 0 ≤ P.speedLimit i) {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S)
    (hαeq : ∀ i : Fin N, S.α i * S.v i.succ = 1)
    (hβeq : ∀ i : Fin N, S.β i.succ = S.v i.succ ^ 2) :
    IsNonconvexFeasible P S.toNonconvexTraj := by
  rcases hS with ⟨hv0, hβ0, hvpos, _, _, _, hβlim, htime, hfd, hwork, hF, hP, hE⟩
  have hαdiv : ∀ i : Fin N, S.α i = 1 / S.v i.succ := fun i ↦
    eq_one_div_of_mul_eq_one_left (hαeq i)
  have hβall : ∀ k : Fin (N + 1), S.β k = S.v k ^ 2 := fun k ↦ by
    cases k using Fin.cases with | zero => rw [hβ0, hv0]; norm_num | succ i => exact hβeq i
  refine ⟨hv0, ?_, ?_, ?_, ?_, hF, ?_, hE⟩
  · intro i; refine ⟨hvpos i, ?_⟩
    have hsq : S.v i.succ ^ 2 ≤ P.speedLimit i ^ 2 := by rw [← hβeq i]; exact hβlim i
    exact le_of_sq_le_sq hsq (hlim i)
  · rw [← htime]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [hαdiv i, div_eq_mul_inv]
  · intro i; simpa [hβeq i, TrainParams.relaxedDavisDrag_def, TrainParams.davisDrag_def] using hfd i
  · intro i; simpa [hβall i.succ, hβall i.castSucc] using hwork i
  · intro i; have hi := hP i; rw [hαdiv i] at hi; simpa [div_eq_mul_inv] using hi

/-- Relaxation lower bound: any literal relaxed optimum has objective at most every nonconvex
feasible trajectory. -/
theorem relaxedOptimal_objective_le_nonconvex {N : ℕ} {P : TrainParams N}
    {S₂ : RelaxedTraj N} (hopt : IsRelaxedOptimal P S₂)
    {S₁ : NonconvexTraj N} (hfeas : IsNonconvexFeasible P S₁) :
    S₂.objective ≤ S₁.objective := by
  simpa using hopt.2 S₁.toRelaxedTraj hfeas.isRelaxedFeasible_toRelaxedTraj

/-- Relaxation lower bound: any full-horizon relaxed optimum has objective at most every
nonconvex feasible trajectory. -/
theorem fullRelaxedOptimal_objective_le_nonconvex {N : ℕ} {P : TrainParams N}
    {S₂ : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S₂)
    {S₁ : NonconvexTraj N} (hfeas : IsNonconvexFeasible P S₁) :
    S₂.objective ≤ S₁.objective := by
  simpa using hopt.2 S₁.toRelaxedTraj hfeas.isFullRelaxedFeasible_toRelaxedTraj

/-- Exactness sandwich for the literal relaxed problem: if a relaxed optimum `S₂` satisfies
equality in both relaxation constraints, then `S₂.toNonconvexTraj` is optimal for the nonconvex
problem and achieves the same optimal objective as any nonconvex optimum. -/
theorem isNonconvexOptimal_toNonconvexTraj_of_relaxedOptimal {N : ℕ} {P : TrainParams N}
    (hlim : ∀ i : Fin N, 0 ≤ P.speedLimit i) {S₂ : RelaxedTraj N}
    (hopt : IsRelaxedOptimal P S₂)
    (hαeq : ∀ i : Fin N, S₂.α i * S₂.v i.succ = 1)
    (hβeq : ∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) :
    IsNonconvexOptimal P S₂.toNonconvexTraj ∧
      ∀ S₁ : NonconvexTraj N, IsNonconvexOptimal P S₁ → S₂.objective = S₁.objective := by
  have hfeas₁ : IsNonconvexFeasible P S₂.toNonconvexTraj :=
    isNonconvexFeasible_toNonconvexTraj hlim hopt.1 hαeq hβeq
  refine ⟨⟨hfeas₁, fun T hT ↦ ?_⟩, fun S₁ hS₁ ↦ ?_⟩
  · simpa using relaxedOptimal_objective_le_nonconvex hopt hT
  · exact le_antisymm (relaxedOptimal_objective_le_nonconvex hopt hS₁.1)
      (by simpa using hS₁.2 _ hfeas₁)

/-- Exactness sandwich for the full-horizon relaxed problem: if a full-horizon relaxed optimum
`S₂` satisfies equality in both relaxation constraints, then `S₂.toNonconvexTraj` is optimal for
the nonconvex problem and achieves the same optimal objective as any nonconvex optimum. -/
theorem isNonconvexOptimal_toNonconvexTraj_of_fullRelaxedOptimal {N : ℕ} {P : TrainParams N}
    (hlim : ∀ i : Fin N, 0 ≤ P.speedLimit i) {S₂ : RelaxedTraj N}
    (hopt : IsFullRelaxedOptimal P S₂)
    (hαeq : ∀ i : Fin N, S₂.α i * S₂.v i.succ = 1)
    (hβeq : ∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) :
    IsNonconvexOptimal P S₂.toNonconvexTraj ∧
      ∀ S₁ : NonconvexTraj N, IsNonconvexOptimal P S₁ → S₂.objective = S₁.objective := by
  have hfeas₁ : IsNonconvexFeasible P S₂.toNonconvexTraj :=
    isNonconvexFeasible_toNonconvexTraj hlim hopt.1.1 hαeq hβeq
  refine ⟨⟨hfeas₁, fun T hT ↦ ?_⟩, fun S₁ hS₁ ↦ ?_⟩
  · simpa using fullRelaxedOptimal_objective_le_nonconvex hopt hT
  · exact le_antisymm (fullRelaxedOptimal_objective_le_nonconvex hopt hS₁.1)
      (by simpa using hS₁.2 _ hfeas₁)

/-! ### Existence of global optima via compactness -/

section Attainment

private theorem continuous_finCases_zero {N : ℕ} (k : Fin (N + 1)) :
    Continuous (fun x : Fin N → ℝ ↦ Fin.cases (motive := fun _ ↦ ℝ) (0 : ℝ) x k) := by
  by_cases hk : k = 0
  · subst hk; exact continuous_const
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
    exact continuous_apply i

private theorem vel_lower_bound_of_nonconvex {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {u : Fin N → ℝ} (hu : ∀ i, 0 < u i) (htime : (∑ i : Fin N, P.segLen / u i) = P.totalTime)
    (i : Fin N) : P.segLen / P.totalTime ≤ u i := by
  have hle : P.segLen / u i ≤ ∑ j : Fin N, P.segLen / u j :=
    Finset.single_le_sum (fun j _ ↦ div_nonneg hP.segLen_pos.le (hu j).le) (Finset.mem_univ i)
  rw [htime] at hle
  exact (div_le_iff₀ hP.totalTime_pos).mpr (by linarith [(div_le_iff₀ (hu i)).mp hle])

private theorem vel_lower_bound_of_relaxed {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {u α : Fin N → ℝ} (hu : ∀ i, 0 < u i) (hα : ∀ i, 1 / u i ≤ α i)
    (htime : (∑ i : Fin N, P.segLen * α i) = P.totalTime) (i : Fin N) :
    P.segLen / P.totalTime ≤ u i := by
  have hle : P.segLen * α i ≤ ∑ j : Fin N, P.segLen * α j := Finset.single_le_sum (fun j _ ↦
    mul_nonneg hP.segLen_pos.le (lt_of_lt_of_le (one_div_pos.mpr (hu j)) (hα j)).le)
    (Finset.mem_univ i)
  rw [htime] at hle
  have h1 : P.segLen / u i ≤ P.totalTime := by
    have hdiv : P.segLen / u i ≤ P.segLen * α i := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hα i) hP.segLen_pos.le
    exact hdiv.trans hle
  exact (div_le_iff₀ hP.totalTime_pos).mpr (by linarith [(div_le_iff₀ (hu i)).mp h1])

private theorem alpha_upper_bound_of_relaxed {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {u α : Fin N → ℝ} (hu : ∀ i, 0 < u i) (hα : ∀ i, 1 / u i ≤ α i)
    (htime : (∑ i : Fin N, P.segLen * α i) = P.totalTime) (i : Fin N) :
    α i ≤ P.totalTime / P.segLen := by
  have hle : P.segLen * α i ≤ ∑ j : Fin N, P.segLen * α j := Finset.single_le_sum (fun j _ ↦
    mul_nonneg hP.segLen_pos.le (lt_of_lt_of_le (one_div_pos.mpr (hu j)) (hα j)).le)
    (Finset.mem_univ i)
  rw [htime] at hle; exact (le_div_iff₀' hP.segLen_pos).mpr hle

private theorem relaxed_vel_upper_bound {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {u β : Fin N → ℝ} (hβ_nn : ∀ i, 0 ≤ β i) (hβlim : ∀ i, β i ≤ P.speedLimit i ^ 2)
    (hF : ∀ i, -P.maxForce ≤
        P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ∧
      P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i / P.segLen ≤ P.maxForce)
    (i : Fin N) :
    u i ≤ (P.maxForce * P.segLen + 0.5 * P.mass * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
        (fun j : Fin N ↦ P.speedLimit j ^ 2)) +
      P.mass * P.gravity * |P.altDiff i|) / (P.davisB * P.segLen) := by
  have hWork := (div_le_iff₀ hP.segLen_pos).mp (hF i).2
  let f : Fin N → ℝ := fun j ↦ P.speedLimit j ^ 2
  let M : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ f
  have hPrev : Fin.cases (0 : ℝ) β i.castSucc ≤ M := by
    cases h : i.castSucc using Fin.cases with
    | zero => exact (sq_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ i))
    | succ j => exact (hβlim j).trans (Finset.le_sup' f (Finset.mem_univ j))
  have hA : 0 ≤ P.davisA * P.segLen := mul_nonneg hP.davisA_nonneg hP.segLen_pos.le
  have hC : 0 ≤ P.davisC * β i * P.segLen :=
    mul_nonneg (mul_nonneg hP.davisC_pos.le (hβ_nn i)) hP.segLen_pos.le
  have hmg : 0 ≤ P.mass * P.gravity := mul_nonneg hP.mass_pos.le hP.gravity_nonneg
  have hAlt : -P.mass * P.gravity * |P.altDiff i| ≤ P.mass * P.gravity * P.altDiff i := by
    nlinarith [neg_abs_le (P.altDiff i)]
  have hM : -0.5 * P.mass * M ≤ 0.5 * P.mass * (β i - Fin.cases 0 β i.castSucc) := by
    nlinarith [hβ_nn i, hP.half_mass_pos]
  rw [TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def] at hWork
  exact (le_div_iff₀ (mul_pos hP.davisB_pos hP.segLen_pos)).mpr (by linarith)

private theorem continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {t : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) t)
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_nonconvex_work {N : ℕ} (P : TrainParams N) (i : Fin N) :
    Continuous (fun u : Fin N → ℝ ↦ P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i) := by
  unfold TrainParams.segmentWork TrainParams.davisDrag
  have hprev : Continuous (fun u : Fin N → ℝ ↦ Fin.cases (motive := fun _ ↦ ℝ) 0 u i.castSucc) :=
    continuous_finCases_zero i.castSucc
  have hcurr : Continuous (fun u : Fin N → ℝ ↦ u i) := continuous_apply i
  exact (((continuous_const.mul ((hcurr.pow 2).sub (hprev.pow 2))).add
    (((continuous_const.add (continuous_const.mul hcurr)).add
      (continuous_const.mul (hcurr.pow 2))).mul continuous_const)).add continuous_const)

private theorem continuous_nonconvex_obj {N : ℕ} (P : TrainParams N) :
    Continuous (fun u : Fin N → ℝ ↦ (NonconvexTraj.ofSpeeds P u).objective) := by
  simp only [NonconvexTraj.objective_def, NonconvexTraj.ofSpeeds_E]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    P.continuous_minSegmentEnergy.comp (continuous_nonconvex_work P i)

private theorem continuous_relaxed_work {N : ℕ} (P : TrainParams N) (i : Fin N) :
    Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i) := by
  unfold TrainParams.relaxedSegmentWork TrainParams.relaxedDavisDrag
  have hu := (continuous_apply i).comp (continuous_fst :
    Continuous fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ x.1)
  have hβp : Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      Fin.cases (motive := fun _ ↦ ℝ) 0 x.2.2 i.castSucc) :=
    (continuous_finCases_zero i.castSucc).comp (continuous_snd.comp continuous_snd)
  have hβc := (continuous_apply i).comp (continuous_snd.comp (continuous_snd :
    Continuous fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2))
  exact (((continuous_const.mul (hβc.sub hβp)).add (((continuous_const.add
    (continuous_const.mul hu)).add (continuous_const.mul hβc)).mul continuous_const)).add
      continuous_const)

private theorem continuous_relaxed_obj {N : ℕ} (P : TrainParams N) :
    Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      (RelaxedTraj.ofVars P x.1 x.2.1 x.2.2).objective) := by
  simp only [RelaxedTraj.objective_def, RelaxedTraj.ofVars_E]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    P.continuous_minSegmentEnergy.comp (continuous_relaxed_work P i)

private theorem isClosed_set_between {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (lo hi : ℝ) : IsClosed {x : X | lo ≤ f x ∧ f x ≤ hi} :=
  (isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)

/-- Every feasible nonconvex EETC instance under physical parameters attains a global optimum. -/
theorem exists_isNonconvexOptimal_of_feasible {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    (hfeas : ∃ S : NonconvexTraj N, IsNonconvexFeasible P S) :
    ∃ S : NonconvexTraj N, IsNonconvexOptimal P S := by
  let a : ℝ := P.segLen / P.totalTime
  have ha_pos : 0 < a := div_pos hP.segLen_pos hP.totalTime_pos
  let K : Set (Fin N → ℝ) := Set.univ.pi fun i ↦ Set.Icc a (P.speedLimit i)
  let F : Set (Fin N → ℝ) := {u | (∀ i : Fin N, a ≤ u i ∧ u i ≤ P.speedLimit i) ∧
    (∑ i : Fin N, P.segLen / u i) = P.totalTime ∧
    (∀ i : Fin N, -P.maxForce * P.segLen ≤ P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i ∧
      P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i ≤ P.maxForce * P.segLen) ∧
    (∀ i : Fin N, -P.maxBrakePower * P.segLen ≤
        P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i * u i ∧
      P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i * u i ≤ P.maxTractPower * P.segLen)}
  have hF_closed : IsClosed F := by
    have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have htime_cont : ContinuousOn (fun u : Fin N → ℝ ↦ ∑ i : Fin N, P.segLen / u i) K :=
      continuousOn_finset_sum_real Finset.univ fun i _ ↦ ContinuousOn.div continuousOn_const
        (continuous_apply i).continuousOn fun u hu ↦ (ha_pos.trans_le (hu i (Set.mem_univ i)).1).ne'
    have hF_eq : F = (K ∩ {u | u ∈ K ∧ (∑ i : Fin N, P.segLen / u i) = P.totalTime}) ∩
        (⋂ i : Fin N, {u | -P.maxForce * P.segLen ≤
            P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i ∧
          P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i ≤ P.maxForce * P.segLen}) ∩
        (⋂ i : Fin N, {u | -P.maxBrakePower * P.segLen ≤
            P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i * u i ∧
          P.segmentWork (Fin.cases 0 u i.castSucc) (u i) i * u i ≤
            P.maxTractPower * P.segLen}) := by
      ext u; simp only [F, K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_univ_pi, Set.mem_Icc]; tauto
    rw [hF_eq]
    exact ((hK_closed.inter (hK_closed.isClosed_eq htime_cont continuousOn_const)).inter
      (isClosed_iInter fun i ↦ isClosed_set_between (continuous_nonconvex_work P i) _ _)).inter
      (isClosed_iInter fun i ↦ isClosed_set_between
        ((continuous_nonconvex_work P i).mul (continuous_apply i)) _ _)
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hF_closed (fun _ hu i _ ↦ hu.1 i)
  have hF_iff : ∀ u : Fin N → ℝ, u ∈ F ↔ IsNonconvexFeasible P (NonconvexTraj.ofSpeeds P u) := by
    intro u; rw [isNonconvexFeasible_ofSpeeds_iff hP.segLen_pos u]
    constructor
    · rintro ⟨hlim, htime, hF, hP_bd⟩
      refine ⟨fun i ↦ ⟨ha_pos.trans_le (hlim i).1, (hlim i).2⟩, htime,
        fun i ↦ ⟨(le_div_iff₀ hP.segLen_pos).mpr (hF i).1,
          (div_le_iff₀ hP.segLen_pos).mpr (hF i).2⟩, fun i ↦ ?_⟩
      have hu_pos : 0 < u i := ha_pos.trans_le (hlim i).1
      exact ⟨(div_le_div_iff₀ hu_pos hP.segLen_pos).mpr (by linarith [(hP_bd i).1]),
        (div_le_div_iff₀ hP.segLen_pos hu_pos).mpr (by linarith [(hP_bd i).2])⟩
    · rintro ⟨hlim, htime, hF, hP_bd⟩
      refine ⟨fun i ↦ ⟨vel_lower_bound_of_nonconvex hP (fun j ↦ (hlim j).1) htime i,
          (hlim i).2⟩, htime,
        fun i ↦ ⟨(le_div_iff₀ hP.segLen_pos).mp (hF i).1,
          (div_le_iff₀ hP.segLen_pos).mp (hF i).2⟩, fun i ↦ ?_⟩
      have hu_pos : 0 < u i := (hlim i).1
      exact ⟨by linarith [(div_le_div_iff₀ hu_pos hP.segLen_pos).mp (hP_bd i).1],
        by linarith [(div_le_div_iff₀ hP.segLen_pos hu_pos).mp (hP_bd i).2]⟩
  have hmem_of_feas : ∀ S : NonconvexTraj N, IsNonconvexFeasible P S →
      (fun i : Fin N ↦ S.v i.succ) ∈ F := by
    intro S hS; rw [hF_iff, isNonconvexFeasible_ofSpeeds_iff hP.segLen_pos]
    rcases hS with ⟨hv0, hlim, htime, hfd, hwork, hF, hP_bd, _⟩
    have hW : ∀ i : Fin N, P.segmentWork (Fin.cases 0 (fun j : Fin N ↦ S.v j.succ) i.castSucc)
        (S.v i.succ) i / P.segLen = S.F i := fun i ↦ by
      rw [fin_cases_zero_succ S.v hv0, TrainParams.segmentWork_def, ← hfd i, (hwork i).symm,
        mul_div_cancel_right₀ _ hP.segLen_pos.ne']
    exact ⟨hlim, htime, fun i ↦ by rw [hW i]; exact hF i, fun i ↦ by rw [hW i]; exact hP_bd i⟩
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨ustar, hustar_mem, hustar_min⟩ :=
    hF_compact.exists_isMinOn ⟨_, hmem_of_feas S₀ hS₀⟩ (continuous_nonconvex_obj P).continuousOn
  exact ⟨NonconvexTraj.ofSpeeds P ustar, (hF_iff ustar).mp hustar_mem,
    fun T hT ↦ (hustar_min (hmem_of_feas T hT)).trans (ofSpeeds_objective_le hT)⟩

private noncomputable def relaxedFeasibleSet {N : ℕ} (P : TrainParams N) :
    Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | (∀ i : Fin N, P.segLen / P.totalTime ≤ x.1 i ∧
        x.1 i ≤ (P.maxForce * P.segLen + 0.5 * P.mass * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
          (fun j : Fin N ↦ P.speedLimit j ^ 2)) +
          P.mass * P.gravity * |P.altDiff i|) / (P.davisB * P.segLen)) ∧
      (∀ i : Fin N, 0 ≤ x.2.1 i ∧ x.2.1 i ≤ P.totalTime / P.segLen) ∧
      (∀ i : Fin N, 0 ≤ x.2.2 i ∧ x.2.2 i ≤ P.speedLimit i ^ 2) ∧
      (∀ i : Fin N, 1 ≤ x.2.1 i * x.1 i) ∧
      (∀ i : Fin N, i.val + 1 < N → x.1 i ^ 2 ≤ x.2.2 i) ∧
      (∑ i : Fin N, P.segLen * x.2.1 i) = P.totalTime ∧
      (∀ i : Fin N, -P.maxForce * P.segLen ≤
          P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ∧
        P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ≤
          P.maxForce * P.segLen) ∧
      (∀ i : Fin N, -P.maxBrakePower * P.segLen * x.2.1 i ≤
          P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ∧
        P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ≤
          P.maxTractPower * P.segLen * x.2.1 i)}

private theorem isCompact_relaxedFeasibleSet {N : ℕ} (P : TrainParams N) :
    IsCompact (relaxedFeasibleSet P) := by
  let a : ℝ := P.segLen / P.totalTime
  let b : ℝ := P.totalTime / P.segLen
  let uMax : Fin N → ℝ := fun i ↦
    (P.maxForce * P.segLen + 0.5 * P.mass * (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
      (fun j : Fin N ↦ P.speedLimit j ^ 2)) +
      P.mass * P.gravity * |P.altDiff i|) / (P.davisB * P.segLen)
  let K : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    (Set.univ.pi fun i ↦ Set.Icc a (uMax i)) ×ˢ
      ((Set.univ.pi fun _ ↦ Set.Icc 0 b) ×ˢ (Set.univ.pi fun i ↦ Set.Icc 0 (P.speedLimit i ^ 2)))
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hK_closed : IsClosed K := (isClosed_set_pi fun _ _ ↦ isClosed_Icc).prod
    ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).prod (isClosed_set_pi fun _ _ ↦ isClosed_Icc))
  have hu_cont : ∀ i : Fin N, Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      x.1 i) := fun i ↦ (continuous_apply i).comp continuous_fst
  have hα_cont : ∀ i : Fin N, Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      x.2.1 i) := fun i ↦ (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hβ_cont : ∀ i : Fin N, Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      x.2.2 i) := fun i ↦ (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hEq : relaxedFeasibleSet P =
      K ∩ (⋂ i : Fin N, {x | 1 ≤ x.2.1 i * x.1 i}) ∩
        (⋂ i : Fin N, {x | i.val + 1 < N → x.1 i ^ 2 ≤ x.2.2 i}) ∩
        {x | (∑ i : Fin N, P.segLen * x.2.1 i) = P.totalTime} ∩
        (⋂ i : Fin N, {x | -P.maxForce * P.segLen ≤
            P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ∧
          P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ≤
            P.maxForce * P.segLen}) ∩
        (⋂ i : Fin N, {x | -P.maxBrakePower * P.segLen * x.2.1 i ≤
            P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ∧
          P.relaxedSegmentWork (x.1 i) (Fin.cases 0 x.2.2 i.castSucc) (x.2.2 i) i ≤
            P.maxTractPower * P.segLen * x.2.1 i}) := by
    ext ⟨u, α, β⟩; simp only [relaxedFeasibleSet, K, a, b, uMax, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
  have hClosed : IsClosed (relaxedFeasibleSet P) := by
    rw [hEq]
    refine ((((hK_closed.inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((hα_cont i).mul (hu_cont i))
    · refine isClosed_iInter fun i ↦ ?_
      by_cases hi : i.val + 1 < N
      · simp only [hi, forall_true_left]; exact isClosed_le ((hu_cont i).pow 2) (hβ_cont i)
      · have heq : {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
            i.val + 1 < N → x.1 i ^ 2 ≤ x.2.2 i} = Set.univ := by ext x; simp [hi]
        rw [heq]; exact isClosed_univ
    · exact isClosed_eq (continuous_finset_sum_real Finset.univ fun i _ ↦
        continuous_const.mul (hα_cont i)) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_set_between (continuous_relaxed_work P i) _ _
    · exact isClosed_iInter fun i ↦
        (isClosed_le (continuous_const.mul (hα_cont i)) (continuous_relaxed_work P i)).inter
          (isClosed_le (continuous_relaxed_work P i) (continuous_const.mul (hα_cont i)))
  exact hK_compact.of_isClosed_subset hClosed fun _ ⟨hu, hα, hβ, _⟩ ↦
    ⟨fun i _ ↦ hu i, fun i _ ↦ hα i, fun i _ ↦ hβ i⟩

private theorem mem_relaxedFeasibleSet_iff {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    (x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    x ∈ relaxedFeasibleSet P ↔ IsRelaxedFeasible P (RelaxedTraj.ofVars P x.1 x.2.1 x.2.2) := by
  rcases x with ⟨u, α, β⟩
  have ha_pos : 0 < P.segLen / P.totalTime := div_pos hP.segLen_pos hP.totalTime_pos
  rw [isRelaxedFeasible_ofVars_iff hP.segLen_pos]
  constructor
  · rintro ⟨hu, _, hβ, hαu, hβpart, htime, hF, hP_bd⟩
    exact ⟨fun i ↦ ha_pos.trans_le (hu i).1, fun i ↦ (hβ i).1,
      fun i ↦ (div_le_iff₀ (ha_pos.trans_le (hu i).1)).mpr (hαu i), hβpart,
      fun i ↦ (hβ i).2, htime,
      fun i ↦ ⟨(le_div_iff₀ hP.segLen_pos).mpr (hF i).1,
        (div_le_iff₀ hP.segLen_pos).mpr (hF i).2⟩,
      fun i ↦ ⟨(le_div_iff₀ hP.segLen_pos).mpr (by linarith [(hP_bd i).1]),
        (div_le_iff₀ hP.segLen_pos).mpr (by linarith [(hP_bd i).2])⟩⟩
  · rintro ⟨hupos, hβnonneg, hα, hβpart, hβlim, htime, hF, hP_bd⟩
    exact ⟨fun i ↦ ⟨vel_lower_bound_of_relaxed hP hupos hα htime i,
        relaxed_vel_upper_bound hP hβnonneg hβlim hF i⟩,
      fun i ↦ ⟨(lt_of_lt_of_le (one_div_pos.mpr (hupos i)) (hα i)).le,
        alpha_upper_bound_of_relaxed hP hupos hα htime i⟩,
      fun i ↦ ⟨hβnonneg i, hβlim i⟩, fun i ↦ (div_le_iff₀ (hupos i)).mp (hα i),
      hβpart, htime,
      fun i ↦ ⟨(le_div_iff₀ hP.segLen_pos).mp (hF i).1,
        (div_le_iff₀ hP.segLen_pos).mp (hF i).2⟩,
      fun i ↦ ⟨by linarith [(le_div_iff₀ hP.segLen_pos).mp (hP_bd i).1],
        by linarith [(div_le_iff₀ hP.segLen_pos).mp (hP_bd i).2]⟩⟩

private theorem vars_mem_relaxedFeasibleSet {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) :
    (fun i : Fin N ↦ S.v i.succ, S.α, fun i : Fin N ↦ S.β i.succ) ∈ relaxedFeasibleSet P := by
  rw [mem_relaxedFeasibleSet_iff hP, isRelaxedFeasible_ofVars_iff hP.segLen_pos]
  have hW : ∀ i : Fin N, P.relaxedSegmentWork (S.v i.succ)
      (Fin.cases 0 (fun j : Fin N ↦ S.β j.succ) i.castSucc) (S.β i.succ) i / P.segLen =
      S.F i := fun i ↦ by
    rw [fin_cases_zero_succ S.β hS.2.1, TrainParams.relaxedSegmentWork_def,
      ← hS.2.2.2.2.2.2.2.2.1 i, (hS.2.2.2.2.2.2.2.2.2.1 i).symm,
      mul_div_cancel_right₀ _ hP.segLen_pos.ne']
  rcases hS with ⟨_, _, hvpos, hβnonneg, hα, hβpart, hβlim, htime, _, _, hF, hP_bd, _⟩
  exact ⟨hvpos, hβnonneg, hα, hβpart, hβlim, htime,
    fun i ↦ by rw [hW i]; exact hF i, fun i ↦ by rw [hW i]; exact hP_bd i⟩

/-- Every feasible literal Section 2.2 relaxed EETC instance under physical parameters attains a
global optimum. -/
theorem exists_isRelaxedOptimal_of_feasible {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    (hfeas : ∃ S : RelaxedTraj N, IsRelaxedFeasible P S) :
    ∃ S : RelaxedTraj N, IsRelaxedOptimal P S := by
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := (isCompact_relaxedFeasibleSet P).exists_isMinOn
    ⟨_, vars_mem_relaxedFeasibleSet hP hS₀⟩ (continuous_relaxed_obj P).continuousOn
  exact ⟨RelaxedTraj.ofVars P xstar.1 xstar.2.1 xstar.2.2,
    (mem_relaxedFeasibleSet_iff hP xstar).mp hxstar_mem,
    fun T hT ↦ (hxstar_min (vars_mem_relaxedFeasibleSet hP hT)).trans (ofVars_objective_le hT)⟩

/-- Every feasible full-horizon relaxed EETC instance under physical parameters attains a global
optimum. -/
theorem exists_isFullRelaxedOptimal_of_feasible {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    (hfeas : ∃ S : RelaxedTraj N, IsFullRelaxedFeasible P S) :
    ∃ S : RelaxedTraj N, IsFullRelaxedOptimal P S := by
  let F₁ : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    relaxedFeasibleSet P ∩ ⋂ i : Fin N, {x | x.1 i ^ 2 ≤ x.2.2 i}
  have hF₁_closed :
      IsClosed (⋂ i : Fin N, {x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) | x.1 i ^ 2 ≤ x.2.2 i}) :=
    isClosed_iInter fun i ↦ isClosed_le (((continuous_apply i).comp continuous_fst).pow 2)
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hF₁_iff : ∀ x, x ∈ F₁ ↔ IsFullRelaxedFeasible P (RelaxedTraj.ofVars P x.1 x.2.1 x.2.2) :=
    fun x ↦ by simp only [F₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_relaxedFeasibleSet_iff hP, isFullRelaxedFeasible_iff, RelaxedTraj.ofVars_v_succ,
      RelaxedTraj.ofVars_beta_succ]
  have hmem₁ : ∀ S : RelaxedTraj N, IsFullRelaxedFeasible P S →
      (fun i : Fin N ↦ S.v i.succ, S.α, fun i : Fin N ↦ S.β i.succ) ∈ F₁ := fun S hS ↦
    ⟨vars_mem_relaxedFeasibleSet hP hS.1, Set.mem_iInter.mpr fun i ↦ hS.2 i⟩
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    ((isCompact_relaxedFeasibleSet P).inter_right hF₁_closed).exists_isMinOn
      ⟨_, hmem₁ S₀ hS₀⟩ (continuous_relaxed_obj P).continuousOn
  exact ⟨RelaxedTraj.ofVars P xstar.1 xstar.2.1 xstar.2.2, (hF₁_iff xstar).mp hxstar_mem,
    fun T hT ↦ (hxstar_min (hmem₁ T hT)).trans (ofVars_objective_le hT.1)⟩

end Attainment

end Papers.arxiv_2202_06303
