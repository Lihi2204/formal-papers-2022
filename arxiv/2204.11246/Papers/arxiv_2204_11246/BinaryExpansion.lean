module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junesoo Shin, Yannick Werner, Jalal
   Kazempour, "Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility
   to Power Systems?", arXiv:2204.11246 (v1), https://arxiv.org/abs/2204.11246v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11246.Formulation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tightened Gas Flow Constraints, Binary Expansion Exactness, and Weymouth Direction Consistency

Formalization under standard Lean axioms of the tightened unidirectional and bidirectional gas
flow constraints, the Big-$M$ binary-expansion linearization of pressure-indicator products, the
node-indexed versus per-pipeline auxiliary-variable discrepancy analysis with a concrete three-node
radial counterexample, and the exact steady-state Weymouth flow-direction consistency theorems.

## Main declarations

- **Tightened unidirectional constraints and physics restoration**:
  `IsTightenedUni`, `IsLiteralTightenedUni`, `convex_isTightenedUni`,
  `convex_isLiteralTightenedUni`, `tightenedUni_eq_zero_of_pr_eq`, `tightenedUni_pr_lt_of_q_pos`,
  `tightenedUni_weymouthFlow_pos_of_q_pos`, `tightenedUni_weymouthFlow_nonneg`,
  `tightenedUni_zero_flow_pos_weymouth_witness`.
- **Bilinear tightened bidirectional constraints**:
  `IsBilinearTightenedEdge`, `isBilinearTightenedEdge_one_iff`, `isBilinearTightenedEdge_zero_iff`,
  `IsBilinearTightenedBi`, `IsLiteralBilinearTightenedBi`, `toBidirectional_isBilinearTightenedBi`.
- **Single-pipeline binary expansion exactness and uniqueness**:
  `IsMcCormickBinaryEnvelope`, `isMcCormickBinaryEnvelope_iff_eq_mul`,
  `IsMcCormickBinaryEnvelope.phi_nonneg`, `isMcCormickBinaryEnvelope_fractional_slack`,
  `IsLinearTightenedEdge`, `IsLinearTightenedEdge.phi_eq`, `isLinearTightenedEdge_iff_bilinear`,
  `exists_isLinearTightenedEdge_iff`, `exists_nonneg_isLinearTightenedEdge_iff`,
  `existsUnique_isLinearTightenedEdge`.
- **Node-indexed versus per-pipeline auxiliary variables**:
  `IsNodeLinearTightenedBi`, `IsLiteralNodeLinearTightenedBi`,
  `nodeLinearTightened_eq_y_of_shared_node`, `literalNodeLinearTightened_y_eq_on_connected`,
  `nodeLinearTightened_y_eq_on_connected`, `threeNodePhiGasNetwork`, `threeNodePhiSchedule`,
  `threeNodePhiSchedule_feasible`, `threeNodePhiSchedule_not_nodeLinearTightened`,
  `TightenedBiSchedule`, `BidirectionalGasSchedule.toTightened`, `IsEdgeLinearTightenedBi`,
  `IsEdgeLinearTightenedBi.phi_eq`, `isEdgeLinearTightenedBi_toTightened_iff`,
  `exists_isEdgeLinearTightenedBi_iff`, `toBidirectional_isEdgeLinearTightenedBi`,
  `threeNodePhiSchedule_edgeLinearTightened`.
- **Exact Weymouth flow-direction consistency**:
  `tightenedBi_y_one_props`, `tightenedBi_y_zero_props`, `tightenedBi_weymouthFlow_pos_of_q_pos`,
  `tightenedBi_weymouthFlow_neg_of_q_neg`, `tightenedBi_q_eq_zero_of_pr_eq`,
  `tightenedBi_flow_direction_consistent`.

## Source correspondence

Corresponds to `3-Tight_approx.tex` (lines 16--117),
`1-Intro.tex` (lines 65--68), and
`5-Conclusion.tex` (lines 5--7):
- Tightened unidirectional linear constraints: `\label{LP_additional_constraints}`,
  `\label{LP_issue2}`.
- Bilinear bidirectional pressure-direction constraints: `\label{MILP_issue1}`,
  `\label{MILP_issue10}`.
- Binary-expansion Big-$M$ linearization: `\label{MILP_additional_constraints}`,
  `\label{MILP_issue3}`--`\label{MILP_issue8}`,
  `\label{MILP_issue11}`--`\label{MILP_issue12}`, `\label{Table:LPvsMILP}`.
- Weymouth flow-direction consistency under recalculated pressures: `1-Intro.tex` (line 67) and
  `5-Conclusion.tex` (line 6).

## Formalization Notes

In `3-Tight_approx.tex` (`\label{MILP_issue3}`--`\label{MILP_issue8}`,
`\label{MILP_issue11}`--`\label{MILP_issue12}`, and `\label{Table:LPvsMILP}`) of
`arXiv:2204.11246v1`, the binary-expansion auxiliary variables representing
`pr_{m, t} y_{m, u, t}` and `pr_{u, t} y_{m, u, t}` are written with node-only subscripts
`\phi_{m, t}` and `\phi_{u, t}`. Whenever two passive pipelines share a gas node `m` with nonzero
pressure `pr_{m, t} ≠ 0`, the Big-$M$ envelopes force `\phi_{m, t} = pr_{m, t} y_{e, t}` on both
pipelines and hence equate their binary flow-direction indicators
(`nodeLinearTightened_eq_y_of_shared_node`, `literalNodeLinearTightened_y_eq_on_connected`). Both
the literal node-indexed predicate `IsNodeLinearTightenedBi` (with its three-node radial
counterexample `threeNodePhiGasNetwork`) and the per-pipeline formulation `TightenedBiSchedule` /
`IsEdgeLinearTightenedBi` are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

/-! ### 1. Tightened Unidirectional Constraints and Flow-Direction Consistency -/

section TightenedUnidirectional
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ}

/-- Tightened unidirectional pressure-ordering and Big-$M$ zero-head-loss flow bounds on passive
pipelines (`net.gamma e = 1`), enforcing `pr u t ≤ pr m t` and
`0 ≤ q e t ≤ M * (pr m t - pr u t)`. -/
def IsTightenedUni (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
    (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t))
lemma isTightenedUni_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsTightenedUni net M s =
      ((∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
          0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t))) := rfl
@[simp, grind =] lemma isTightenedUni_iff (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsTightenedUni net M s ↔
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
          0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t)) := Iff.rfl

/-- Literal tightened unidirectional pressure-ordering and Big-$M$ flow bounds quantified over all
pipelines `e ∈ net.pipelines`. -/
def IsLiteralTightenedUni (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, 0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t))
lemma isLiteralTightenedUni_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsLiteralTightenedUni net M s =
      ((∀ e ∈ net.pipelines, ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
        (∀ e ∈ net.pipelines, ∀ t : Fin T,
          0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t))) := rfl
@[simp, grind =] lemma isLiteralTightenedUni_iff (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsLiteralTightenedUni net M s ↔
      (∀ e ∈ net.pipelines, ∀ t : Fin T, s.pr e.2 t ≤ s.pr e.1 t) ∧
        (∀ e ∈ net.pipelines, ∀ t : Fin T,
          0 ≤ s.q e t ∧ s.q e t ≤ M * (s.pr e.1 t - s.pr e.2 t)) := Iff.rfl

/-- Restriction of `IsLiteralTightenedUni` to passive pipelines yields `IsTightenedUni`. -/
theorem IsLiteralTightenedUni.toPassive {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (h : IsLiteralTightenedUni net M s) :
    IsTightenedUni net M s :=
  ⟨fun e he _ t ↦ h.1 e he t, fun e he _ t ↦ h.2 e he t⟩

/-- The set of unidirectional gas schedules satisfying `IsTightenedUni net M` is convex over `ℝ`. -/
theorem convex_isTightenedUni (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ) :
    Convex ℝ {s : UnidirectionalGasSchedule GNode GSupp T | IsTightenedUni net M s} := by
  rintro s₁ ⟨hpr₁, hq₁⟩ s₂ ⟨hpr₂, hq₂⟩ a b ha hb _
  refine ⟨fun e he hGam t ↦ ?_, fun e he hGam t ↦ ?_⟩
  · have hp₁ := hpr₁ e he hGam t; have hp₂ := hpr₂ e he hGam t
    simp only [UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · obtain ⟨hq10, hq1M⟩ := hq₁ e he hGam t; obtain ⟨hq20, hq2M⟩ := hq₂ e he hGam t
    simp only [UnidirectionalGasSchedule.add_q, UnidirectionalGasSchedule.smul_q,
      UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_left hq1M ha,
      mul_le_mul_of_nonneg_left hq2M hb]⟩

/-- The set of unidirectional gas schedules satisfying `IsLiteralTightenedUni net M` is convex over
`ℝ`. -/
theorem convex_isLiteralTightenedUni (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ) :
    Convex ℝ {s : UnidirectionalGasSchedule GNode GSupp T | IsLiteralTightenedUni net M s} := by
  rintro s₁ ⟨hpr₁, hq₁⟩ s₂ ⟨hpr₂, hq₂⟩ a b ha hb _
  refine ⟨fun e he t ↦ ?_, fun e he t ↦ ?_⟩
  · have hp₁ := hpr₁ e he t; have hp₂ := hpr₂ e he t
    simp only [UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · obtain ⟨hq10, hq1M⟩ := hq₁ e he t; obtain ⟨hq20, hq2M⟩ := hq₂ e he t
    simp only [UnidirectionalGasSchedule.add_q, UnidirectionalGasSchedule.smul_q,
      UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_left hq1M ha,
      mul_le_mul_of_nonneg_left hq2M hb]⟩

/-- Zero-pressure-difference flow elimination: under `IsTightenedUni`, if adjacent pressures on a
passive pipeline coincide (`s.pr e.1 t = s.pr e.2 t`), both the scheduled pipeline flow `s.q e t`
and the recalculated steady-state Weymouth flow vanish. -/
theorem tightenedUni_eq_zero_of_pr_eq {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s)
    {e : GNode × GNode} (he : e ∈ net.pipelines) (hGam : net.gamma e = 1) {t : Fin T}
    (hEq : s.pr e.1 t = s.pr e.2 t) :
    s.q e t = 0 ∧ weymouthFlow (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) = 0 := by
  obtain ⟨hq0, hqM⟩ := hT.2 e he hGam t
  rw [hEq, sub_self, mul_zero] at hqM
  exact ⟨by linarith, by rw [weymouthFlow_apply, hEq]; simp⟩

/-- Strict upstream-to-downstream pressure drop: under `IsTightenedUni` with `0 < M`, any strictly
positive scheduled flow `0 < s.q e t` on a passive pipeline implies `s.pr e.2 t < s.pr e.1 t`. -/
theorem tightenedUni_pr_lt_of_q_pos {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s) (hM : 0 < M)
    {e : GNode × GNode} (he : e ∈ net.pipelines) (hGam : net.gamma e = 1) {t : Fin T}
    (hq : 0 < s.q e t) : s.pr e.2 t < s.pr e.1 t := by
  have hDiffPos := pos_of_mul_pos_right (lt_of_lt_of_le hq (hT.2 e he hGam t).2) hM.le
  linarith

/-- Positive Weymouth flow-direction consistency for `IsTightenedUni`: when `0 < M`,
`0 < net.weymouthConst e`, `0 ≤ s.pr e.2 t`, and `0 < s.q e t` on a passive pipeline `e`, the
recalculated steady-state Weymouth flow is strictly positive. -/
theorem tightenedUni_weymouthFlow_pos_of_q_pos {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s) (hM : 0 < M)
    {e : GNode × GNode} (he : e ∈ net.pipelines) (hGam : net.gamma e = 1)
    (hK : 0 < net.weymouthConst e) {t : Fin T} (hPr : 0 ≤ s.pr e.2 t) (hq : 0 < s.q e t) :
    0 < weymouthFlow (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) := by
  have hLt := tightenedUni_pr_lt_of_q_pos hT hM he hGam hq
  exact (weymouthFlow_pos_iff hK (by linarith) hPr).mpr hLt

/-- Nonnegativity of recalculated Weymouth flow across the entire tightened unidirectional feasible
region on passive pipelines with `0 ≤ net.weymouthConst e` and `0 ≤ s.pr e.2 t`, eliminating
reverse-pressure points altogether. -/
theorem tightenedUni_weymouthFlow_nonneg {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s)
    {e : GNode × GNode} (he : e ∈ net.pipelines) (hGam : net.gamma e = 1)
    (hK : 0 ≤ net.weymouthConst e) {t : Fin T} (hPr : 0 ≤ s.pr e.2 t) :
    0 ≤ weymouthFlow (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) := by
  have hLe := hT.1 e he hGam t
  have hSq : s.pr e.2 t ^ 2 ≤ s.pr e.1 t ^ 2 := by nlinarith
  rw [weymouthFlow_apply, ite_eq_left_iff.mpr fun hNot ↦ (hNot hSq).elim]
  exact mul_nonneg hK (Real.sqrt_nonneg _)

/-- Sharpness witness for unidirectional convex relaxation along the pressure-drop axis: there
exists a passive two-node gas network and a schedule satisfying `IsTightenedUni` with `0 < M`,
`0 < weymouthConst`, and positive pressure drop (`0 < weymouthFlow`) whose scheduled pipeline flow
is zero (`s.q e t = 0`), showing the converse of `tightenedUni_weymouthFlow_pos_of_q_pos` fails. -/
theorem tightenedUni_zero_flow_pos_weymouth_witness :
    ∃ (net : GasNetwork (Fin 2) Unit Unit Empty 1)
      (s : UnidirectionalGasSchedule (Fin 2) Unit 1),
      (0, 1) ∈ net.pipelines ∧ net.gamma (0, 1) = 1 ∧ 0 < net.weymouthConst (0, 1) ∧
        0 ≤ s.pr 1 0 ∧ IsTightenedUni net 10 s ∧ s.q (0, 1) 0 = 0 ∧
        0 < weymouthFlow (net.weymouthConst (0, 1)) (s.pr 0 0) (s.pr 1 0) := by
  let net : GasNetwork (Fin 2) Unit Unit Empty 1 :=
    ⟨{(0, 1)}, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 6,
      fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4, Empty.elim, fun _ _ ↦ 0⟩
  let s : UnidirectionalGasSchedule (Fin 2) Unit 1 :=
    ⟨fun _ _ ↦ 0, fun m _ ↦ if m = 0 then 5 else 3, fun _ _ ↦ 4, fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun _ _ ↦ 0⟩
  refine ⟨net, s, by decide, rfl, by norm_num [net], by norm_num [s],
    ⟨fun e he _ t ↦ by rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [s],
      fun e he _ t ↦ by rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [s]⟩, rfl, ?_⟩
  exact (weymouthFlow_pos_iff (by norm_num [net]) (by norm_num [s]) (by norm_num [s])).mpr
    (by norm_num [s])
end TightenedUnidirectional

/-! ### 2. Bilinear Tightened Bidirectional Constraints -/

section BilinearTightened
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ}

/-- Scalar/edge-level bilinear tightened bidirectional constraints coupling adjacent nodal
pressures `pr_m, pr_u`, nonnegative directional flows `qPos, qNeg`, Big-$M$ constant `M`, and
direction indicator `y`. -/
def IsBilinearTightenedEdge (M pr_m pr_u qPos qNeg y : ℝ) : Prop :=
  0 ≤ (pr_m - pr_u) * y ∧ 0 ≤ (pr_u - pr_m) * (1 - y) ∧
    (0 ≤ qPos ∧ qPos ≤ M * (pr_m - pr_u) * y) ∧ (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m) * (1 - y))
lemma isBilinearTightenedEdge_def (M pr_m pr_u qPos qNeg y : ℝ) :
    IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y =
      (0 ≤ (pr_m - pr_u) * y ∧ 0 ≤ (pr_u - pr_m) * (1 - y) ∧
        (0 ≤ qPos ∧ qPos ≤ M * (pr_m - pr_u) * y) ∧
        (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m) * (1 - y))) := rfl
@[simp, grind =] lemma isBilinearTightenedEdge_iff (M pr_m pr_u qPos qNeg y : ℝ) :
    IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y ↔
      0 ≤ (pr_m - pr_u) * y ∧ 0 ≤ (pr_u - pr_m) * (1 - y) ∧
        (0 ≤ qPos ∧ qPos ≤ M * (pr_m - pr_u) * y) ∧
        (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m) * (1 - y)) := Iff.rfl

/-- At forward binary indicator `y = 1`, `IsBilinearTightenedEdge` reduces to `pr_u ≤ pr_m`,
`0 ≤ qPos ≤ M * (pr_m - pr_u)`, and `qNeg = 0`. -/
theorem isBilinearTightenedEdge_one_iff (M pr_m pr_u qPos qNeg : ℝ) :
    IsBilinearTightenedEdge M pr_m pr_u qPos qNeg 1 ↔
      pr_u ≤ pr_m ∧ (0 ≤ qPos ∧ qPos ≤ M * (pr_m - pr_u)) ∧ qNeg = 0 := by
  simp only [isBilinearTightenedEdge_iff, mul_one, sub_self, mul_zero]
  exact ⟨fun ⟨h1, _, hPos, hNeg0, hNegM⟩ ↦ ⟨by linarith, hPos, by linarith⟩,
    fun ⟨h1, hPos, hNeg⟩ ↦ ⟨by linarith, le_rfl, hPos, by linarith, by linarith⟩⟩

/-- At reverse binary indicator `y = 0`, `IsBilinearTightenedEdge` reduces to `pr_m ≤ pr_u`,
`qPos = 0`, and `0 ≤ qNeg ≤ M * (pr_u - pr_m)`. -/
theorem isBilinearTightenedEdge_zero_iff (M pr_m pr_u qPos qNeg : ℝ) :
    IsBilinearTightenedEdge M pr_m pr_u qPos qNeg 0 ↔
      pr_m ≤ pr_u ∧ qPos = 0 ∧ (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m)) := by
  simp only [isBilinearTightenedEdge_iff, mul_zero, sub_zero, mul_one]
  exact ⟨fun ⟨_, h2, ⟨hPos0, hPosM⟩, hNeg⟩ ↦ ⟨by linarith, by linarith, hNeg⟩,
    fun ⟨h2, hPos, hNeg⟩ ↦ ⟨le_rfl, by linarith, ⟨by linarith, by linarith⟩, hNeg⟩⟩

/-- Network-level bilinear tightened bidirectional constraints on passive pipelines
(`net.gamma e = 1`). -/
def IsBilinearTightenedBi (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
lemma isBilinearTightenedBi_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsBilinearTightenedBi net M s =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t)
          (s.y e t)) := rfl
@[simp, grind =] lemma isBilinearTightenedBi_iff (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsBilinearTightenedBi net M s ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t)
          (s.y e t) := Iff.rfl

/-- Literal network-level bilinear tightened bidirectional constraints quantified over all pipelines
`e ∈ net.pipelines`. -/
def IsLiteralBilinearTightenedBi (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, ∀ t : Fin T,
    IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
lemma isLiteralBilinearTightenedBi_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsLiteralBilinearTightenedBi net M s =
      (∀ e ∈ net.pipelines, ∀ t : Fin T,
        IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t)
          (s.y e t)) := rfl
@[simp, grind =] lemma isLiteralBilinearTightenedBi_iff (net : GasNetwork GNode GSupp GLoad Gen T)
    (M : ℝ) (s : BidirectionalGasSchedule GNode GSupp T) : IsLiteralBilinearTightenedBi net M s ↔
      ∀ e ∈ net.pipelines, ∀ t : Fin T,
        IsBilinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t)
          (s.y e t) := Iff.rfl

/-- Restriction of `IsLiteralBilinearTightenedBi` to passive pipelines yields
`IsBilinearTightenedBi`. -/
theorem IsLiteralBilinearTightenedBi.toPassive {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} (h : IsLiteralBilinearTightenedBi net M s) :
    IsBilinearTightenedBi net M s :=
  fun e he _ t ↦ h e he t

/-- Embedding a unidirectional schedule satisfying `IsTightenedUni` via `toBidirectional` preserves
tightened bounds as `IsBilinearTightenedBi`. -/
theorem toBidirectional_isBilinearTightenedBi [DecidableEq GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s) :
    IsBilinearTightenedBi net M (s.toBidirectional net.pipelines) := by
  intro e he hGam t
  rw [isBilinearTightenedEdge_iff]
  simp only [UnidirectionalGasSchedule.toBidirectional_pr,
    UnidirectionalGasSchedule.toBidirectional_qPos, UnidirectionalGasSchedule.toBidirectional_qNeg,
    UnidirectionalGasSchedule.toBidirectional_y, Pi.zero_apply, mul_one, sub_self, mul_zero]
  obtain ⟨hq0, hqM⟩ := hT.2 e he hGam t
  have hLe := hT.1 e he hGam t
  exact ⟨by linarith, le_rfl, ⟨hq0, hqM⟩, le_rfl, le_rfl⟩

end BilinearTightened

/-! ### 3. Single-Pipeline Binary Expansion Exactness and Uniqueness -/

section SinglePipelineBinaryExpansion

/-- Four-inequality Big-$M$ McCormick envelope linearizing the product `phi = pr * y` of a
continuous pressure variable `pr` and a binary indicator `y` with bound `M`:
`-y * M ≤ phi ≤ y * M` and `-(1 - y) * M ≤ phi - pr ≤ (1 - y) * M`. -/
def IsMcCormickBinaryEnvelope (M pr y phi : ℝ) : Prop :=
  -y * M ≤ phi ∧ phi ≤ y * M ∧ -(1 - y) * M ≤ phi - pr ∧ phi - pr ≤ (1 - y) * M
lemma isMcCormickBinaryEnvelope_def (M pr y phi : ℝ) : IsMcCormickBinaryEnvelope M pr y phi =
    (-y * M ≤ phi ∧ phi ≤ y * M ∧ -(1 - y) * M ≤ phi - pr ∧ phi - pr ≤ (1 - y) * M) := rfl
@[simp, grind =] lemma isMcCormickBinaryEnvelope_iff (M pr y phi : ℝ) :
    IsMcCormickBinaryEnvelope M pr y phi ↔
      -y * M ≤ phi ∧ phi ≤ y * M ∧ -(1 - y) * M ≤ phi - pr ∧ phi - pr ≤ (1 - y) * M := Iff.rfl

/-- Exactness of the Big-$M$ binary envelope: for any binary indicator `y`, the four linear
inequalities `IsMcCormickBinaryEnvelope M pr y phi` hold if and only if `phi = pr * y` and
`|pr| ≤ M`. -/
theorem isMcCormickBinaryEnvelope_iff_eq_mul {M pr y phi : ℝ} (hy : Optimization.IsBinary y) :
    IsMcCormickBinaryEnvelope M pr y phi ↔ phi = pr * y ∧ |pr| ≤ M := by
  rw [isMcCormickBinaryEnvelope_iff, abs_le]
  rcases hy with rfl | rfl <;>
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨hphi, hL, hU⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Under `Optimization.IsBinary y`, `IsMcCormickBinaryEnvelope M pr y phi` uniquely determines
`phi = pr * y`. -/
theorem IsMcCormickBinaryEnvelope.phi_eq {M pr y phi : ℝ} (hy : Optimization.IsBinary y)
    (hEnv : IsMcCormickBinaryEnvelope M pr y phi) : phi = pr * y :=
  ((isMcCormickBinaryEnvelope_iff_eq_mul hy).mp hEnv).1

/-- Under `Optimization.IsBinary y`, `IsMcCormickBinaryEnvelope M pr y phi` enforces `|pr| ≤ M`
(and hence `0 ≤ M`). -/
theorem IsMcCormickBinaryEnvelope.abs_pr_le {M pr y phi : ℝ} (hy : Optimization.IsBinary y)
    (hEnv : IsMcCormickBinaryEnvelope M pr y phi) : |pr| ≤ M :=
  ((isMcCormickBinaryEnvelope_iff_eq_mul hy).mp hEnv).2

/-- When `y` is binary and pressure `pr` is nonnegative (`0 ≤ pr`), any `phi` satisfying
`IsMcCormickBinaryEnvelope M pr y phi` is automatically nonnegative (`0 ≤ phi`). -/
theorem IsMcCormickBinaryEnvelope.phi_nonneg {M pr y phi : ℝ} (hy : Optimization.IsBinary y)
    (hpr : 0 ≤ pr) (hEnv : IsMcCormickBinaryEnvelope M pr y phi) : 0 ≤ phi :=
  (hEnv.phi_eq hy).symm ▸ mul_nonneg hpr hy.nonneg

/-- Fractional relaxation slack of `IsMcCormickBinaryEnvelope`: at `y = 1 / 2` with `|pr| < M`,
both `phi = pr / 2` and `phi = pr / 2 + (M - |pr|) / 2 ≠ pr / 2` satisfy the linear envelope,
demonstrating that `Optimization.IsBinary y` is indispensable for uniqueness of `phi = pr * y`. -/
theorem isMcCormickBinaryEnvelope_fractional_slack {M pr : ℝ} (hpr : |pr| < M) :
    let δ := (M - |pr|) / 2
    0 < δ ∧ IsMcCormickBinaryEnvelope M pr (1 / 2) (pr * (1 / 2)) ∧
      IsMcCormickBinaryEnvelope M pr (1 / 2) (pr * (1 / 2) + δ) := by
  dsimp only; have hδ : 0 < (M - |pr|) / 2 := by linarith
  rw [abs_lt] at hpr
  refine ⟨hδ, (isMcCormickBinaryEnvelope_iff _ _ _ _).mpr ⟨by linarith, by linarith,
    by linarith, by linarith⟩, (isMcCormickBinaryEnvelope_iff _ _ _ _).mpr ?_⟩
  rcases le_or_gt 0 pr with hp | hp
  · rw [abs_of_nonneg hp]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_of_neg hp]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Full single-pipeline linearized tightened bidirectional constraint system in `(pr_m, pr_u,
qPos, qNeg, y, phi_m, phi_u)`, combining linearized pressure-direction inequalities, McCormick
binary envelopes on both endpoints, and linearized Big-$M$ flow-difference bounds. -/
def IsLinearTightenedEdge (M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ) : Prop :=
  0 ≤ phi_m - phi_u ∧ 0 ≤ pr_u - pr_m - phi_u + phi_m ∧
    IsMcCormickBinaryEnvelope M pr_m y phi_m ∧ IsMcCormickBinaryEnvelope M pr_u y phi_u ∧
    (0 ≤ qPos ∧ qPos ≤ M * (phi_m - phi_u)) ∧ (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m - phi_u + phi_m))
lemma isLinearTightenedEdge_def (M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ) :
    IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u =
      (0 ≤ phi_m - phi_u ∧ 0 ≤ pr_u - pr_m - phi_u + phi_m ∧
        IsMcCormickBinaryEnvelope M pr_m y phi_m ∧ IsMcCormickBinaryEnvelope M pr_u y phi_u ∧
        (0 ≤ qPos ∧ qPos ≤ M * (phi_m - phi_u)) ∧
        (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m - phi_u + phi_m))) := rfl
@[simp, grind =] lemma isLinearTightenedEdge_iff (M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ) :
    IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u ↔
      0 ≤ phi_m - phi_u ∧ 0 ≤ pr_u - pr_m - phi_u + phi_m ∧
        IsMcCormickBinaryEnvelope M pr_m y phi_m ∧ IsMcCormickBinaryEnvelope M pr_u y phi_u ∧
        (0 ≤ qPos ∧ qPos ≤ M * (phi_m - phi_u)) ∧
        (0 ≤ qNeg ∧ qNeg ≤ M * (pr_u - pr_m - phi_u + phi_m)) := Iff.rfl

/-- Uniqueness of auxiliary variables on a single pipeline: under `Optimization.IsBinary y`,
`IsLinearTightenedEdge` forces `phi_m = pr_m * y` and `phi_u = pr_u * y`. -/
theorem IsLinearTightenedEdge.phi_eq {M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ}
    (hy : Optimization.IsBinary y)
    (hLin : IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u) :
    phi_m = pr_m * y ∧ phi_u = pr_u * y :=
  ⟨hLin.2.2.1.phi_eq hy, hLin.2.2.2.1.phi_eq hy⟩

/-- Under `Optimization.IsBinary y`, `IsLinearTightenedEdge` forces `|pr_m| ≤ M` and
`|pr_u| ≤ M`. -/
theorem IsLinearTightenedEdge.abs_pr_le {M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ}
    (hy : Optimization.IsBinary y)
    (hLin : IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u) :
    |pr_m| ≤ M ∧ |pr_u| ≤ M :=
  ⟨hLin.2.2.1.abs_pr_le hy, hLin.2.2.2.1.abs_pr_le hy⟩

/-- Under `Optimization.IsBinary y` and nonnegative endpoint pressures `0 ≤ pr_m`, `0 ≤ pr_u`,
`IsLinearTightenedEdge` forces `0 ≤ phi_m` and `0 ≤ phi_u`. -/
theorem IsLinearTightenedEdge.phi_nonneg {M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ}
    (hy : Optimization.IsBinary y) (hm : 0 ≤ pr_m) (hu : 0 ≤ pr_u)
    (hLin : IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u) :
    0 ≤ phi_m ∧ 0 ≤ phi_u :=
  ⟨hLin.2.2.1.phi_nonneg hy hm, hLin.2.2.2.1.phi_nonneg hy hu⟩

/-- Pointwise equivalence between `IsLinearTightenedEdge` and `IsBilinearTightenedEdge` together
with `phi_m = pr_m * y`, `phi_u = pr_u * y`, `|pr_m| ≤ M`, and `|pr_u| ≤ M` when `y` is binary. -/
theorem isLinearTightenedEdge_iff_bilinear {M pr_m pr_u qPos qNeg y phi_m phi_u : ℝ}
    (hy : Optimization.IsBinary y) :
    IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u ↔
      phi_m = pr_m * y ∧ phi_u = pr_u * y ∧
        IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y ∧ |pr_m| ≤ M ∧ |pr_u| ≤ M := by
  rw [isLinearTightenedEdge_iff, isMcCormickBinaryEnvelope_iff_eq_mul hy,
    isMcCormickBinaryEnvelope_iff_eq_mul hy, isBilinearTightenedEdge_iff]
  have hDiff1 : pr_m * y - pr_u * y = (pr_m - pr_u) * y := by ring
  have hDiff2 : pr_u - pr_m - pr_u * y + pr_m * y = (pr_u - pr_m) * (1 - y) := by ring
  have hM1 : M * (pr_m * y - pr_u * y) = M * (pr_m - pr_u) * y := by ring
  have hM2 : M * (pr_u - pr_m - pr_u * y + pr_m * y) = M * (pr_u - pr_m) * (1 - y) := by ring
  constructor
  · rintro ⟨h3, h4, ⟨rfl, hmM⟩, ⟨rfl, huM⟩, h11, h12⟩
    rw [hDiff1] at h3; rw [hDiff2] at h4; rw [hM1] at h11; rw [hM2] at h12
    exact ⟨rfl, rfl, ⟨h3, h4, h11, h12⟩, hmM, huM⟩
  · rintro ⟨rfl, rfl, ⟨h1, h2, h9, h10⟩, hmM, huM⟩
    rw [← hDiff1] at h1; rw [← hDiff2] at h2; rw [← hM1] at h9; rw [← hM2] at h10
    exact ⟨h1, h2, ⟨rfl, hmM⟩, ⟨rfl, huM⟩, h9, h10⟩

/-- Exact projection equivalence of the single-pipeline binary expansion: for binary `y`, auxiliary
scalars `phi_m, phi_u` satisfying `IsLinearTightenedEdge` exist if and only if
`IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y`, `|pr_m| ≤ M`, and `|pr_u| ≤ M`. -/
theorem exists_isLinearTightenedEdge_iff {M pr_m pr_u qPos qNeg y : ℝ}
    (hy : Optimization.IsBinary y) :
    (∃ phi_m phi_u : ℝ, IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u) ↔
      IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y ∧ |pr_m| ≤ M ∧ |pr_u| ≤ M :=
  ⟨fun ⟨_, _, hLin⟩ ↦
      let ⟨_, _, hBi, hmM, huM⟩ := (isLinearTightenedEdge_iff_bilinear hy).mp hLin
      ⟨hBi, hmM, huM⟩,
    fun ⟨hBi, hmM, huM⟩ ↦
      ⟨pr_m * y, pr_u * y, (isLinearTightenedEdge_iff_bilinear hy).mpr ⟨rfl, rfl, hBi, hmM, huM⟩⟩⟩

/-- On nonnegative pressures `0 ≤ pr_m` and `0 ≤ pr_u` with binary `y`, nonnegative auxiliary
variables `0 ≤ phi_m, 0 ≤ phi_u` satisfying `IsLinearTightenedEdge` exist if and only if
`IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y`, `pr_m ≤ M`, and `pr_u ≤ M`. -/
theorem exists_nonneg_isLinearTightenedEdge_iff {M pr_m pr_u qPos qNeg y : ℝ}
    (hy : Optimization.IsBinary y) (hm : 0 ≤ pr_m) (hu : 0 ≤ pr_u) :
    (∃ phi_m phi_u : ℝ,
        0 ≤ phi_m ∧ 0 ≤ phi_u ∧ IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi_m phi_u) ↔
      IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y ∧ pr_m ≤ M ∧ pr_u ≤ M := by
  constructor
  · rintro ⟨_, _, _, _, hLin⟩
    obtain ⟨_, _, hBi, hmM, huM⟩ := (isLinearTightenedEdge_iff_bilinear hy).mp hLin
    rw [abs_of_nonneg hm] at hmM; rw [abs_of_nonneg hu] at huM
    exact ⟨hBi, hmM, huM⟩
  · rintro ⟨hBi, hmM, huM⟩
    exact ⟨pr_m * y, pr_u * y, mul_nonneg hm hy.nonneg, mul_nonneg hu hy.nonneg,
      (isLinearTightenedEdge_iff_bilinear hy).mpr
        ⟨rfl, rfl, hBi, (abs_of_nonneg hm).symm ▸ hmM, (abs_of_nonneg hu).symm ▸ huM⟩⟩

/-- Existence and uniqueness of the auxiliary pair `(phi_m, phi_u)` solving `IsLinearTightenedEdge`
for any binary `y` and feasible bilinear edge state with `|pr_m| ≤ M` and `|pr_u| ≤ M`. -/
theorem existsUnique_isLinearTightenedEdge {M pr_m pr_u qPos qNeg y : ℝ}
    (hy : Optimization.IsBinary y) (hBi : IsBilinearTightenedEdge M pr_m pr_u qPos qNeg y)
    (hmM : |pr_m| ≤ M) (huM : |pr_u| ≤ M) :
    ∃! phi : ℝ × ℝ, IsLinearTightenedEdge M pr_m pr_u qPos qNeg y phi.1 phi.2 := by
  refine ⟨(pr_m * y, pr_u * y),
    (isLinearTightenedEdge_iff_bilinear hy).mpr ⟨rfl, rfl, hBi, hmM, huM⟩, ?_⟩
  rintro ⟨phi_m, phi_u⟩ hLin
  exact Prod.ext (hLin.phi_eq hy).1 (hLin.phi_eq hy).2
end SinglePipelineBinaryExpansion

/-! ### 4. Node-Indexed Auxiliary Variable Obstruction and Per-Pipeline Formulation -/

section NodeVsEdgeAuxiliary
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ}

/-- Literal node-indexed linearized tightened bidirectional constraints on passive pipelines
(`net.gamma e = 1`), using a single node-time auxiliary family `phi : GNode → Fin T → ℝ`. -/
def IsNodeLinearTightenedBi (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
      (phi e.1 t) (phi e.2 t)
lemma isNodeLinearTightenedBi_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) :
    IsNodeLinearTightenedBi net M s phi =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
          (phi e.1 t) (phi e.2 t)) := rfl
@[simp, grind =] lemma isNodeLinearTightenedBi_iff (net : GasNetwork GNode GSupp GLoad Gen T)
    (M : ℝ) (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) :
    IsNodeLinearTightenedBi net M s phi ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
          (phi e.1 t) (phi e.2 t) := Iff.rfl

/-- Literal node-indexed linearized tightened bidirectional constraints quantified over all
pipelines `e ∈ net.pipelines`. -/
def IsLiteralNodeLinearTightenedBi (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) : Prop :=
  ∀ e ∈ net.pipelines, ∀ t : Fin T,
    IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
      (phi e.1 t) (phi e.2 t)
lemma isLiteralNodeLinearTightenedBi_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) :
    IsLiteralNodeLinearTightenedBi net M s phi =
      (∀ e ∈ net.pipelines, ∀ t : Fin T,
        IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
          (phi e.1 t) (phi e.2 t)) := rfl
@[simp, grind =] lemma isLiteralNodeLinearTightenedBi_iff
    (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) (phi : GNode → Fin T → ℝ) :
    IsLiteralNodeLinearTightenedBi net M s phi ↔
      ∀ e ∈ net.pipelines, ∀ t : Fin T,
        IsLinearTightenedEdge M (s.pr e.1 t) (s.pr e.2 t) (s.qPos e t) (s.qNeg e t) (s.y e t)
          (phi e.1 t) (phi e.2 t) := Iff.rfl

/-- Restriction of `IsLiteralNodeLinearTightenedBi` to passive pipelines yields
`IsNodeLinearTightenedBi`. -/
theorem IsLiteralNodeLinearTightenedBi.toPassive {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} {phi : GNode → Fin T → ℝ}
    (h : IsLiteralNodeLinearTightenedBi net M s phi) : IsNodeLinearTightenedBi net M s phi :=
  fun e he _ t ↦ h e he t

/-- At any endpoint `m` (`m = e.1 ∨ m = e.2`) of a passive pipeline `e ∈ net.pipelines` with binary
direction indicator `s.y e t`, `IsNodeLinearTightenedBi` forces `phi m t = s.pr m t * s.y e t`. -/
theorem nodeLinearTightened_phi_eq_of_incident {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} {phi : GNode → Fin T → ℝ}
    (hLin : IsNodeLinearTightenedBi net M s phi) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) {m : GNode} (hm : m = e.1 ∨ m = e.2) {t : Fin T}
    (hy : Optimization.IsBinary (s.y e t)) : phi m t = s.pr m t * s.y e t := by
  obtain ⟨h1, h2⟩ := (hLin e he hGam t).phi_eq hy
  rcases hm with rfl | rfl <;> assumption

/-- Shared-endpoint indicator lock-in: if two passive pipelines `e₁, e₂ ∈ net.pipelines` share a
common gas node `m` with `s.pr m t ≠ 0` and binary indicators `s.y e₁ t`, `s.y e₂ t`, then
`IsNodeLinearTightenedBi` forces `s.y e₁ t = s.y e₂ t` regardless of how `e₁` and `e₂` are
oriented at `m`. -/
theorem nodeLinearTightened_eq_y_of_shared_node {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} {phi : GNode → Fin T → ℝ}
    (hLin : IsNodeLinearTightenedBi net M s phi) {e₁ e₂ : GNode × GNode}
    (he₁ : e₁ ∈ net.pipelines) (he₂ : e₂ ∈ net.pipelines)
    (hGam₁ : net.gamma e₁ = 1) (hGam₂ : net.gamma e₂ = 1) {m : GNode}
    (hm : (m = e₁.1 ∨ m = e₁.2) ∧ (m = e₂.1 ∨ m = e₂.2)) {t : Fin T}
    (hPr : s.pr m t ≠ 0) (hy₁ : Optimization.IsBinary (s.y e₁ t))
    (hy₂ : Optimization.IsBinary (s.y e₂ t)) : s.y e₁ t = s.y e₂ t := by
  have hphi₁ := nodeLinearTightened_phi_eq_of_incident hLin he₁ hGam₁ hm.1 hy₁
  have hphi₂ := nodeLinearTightened_phi_eq_of_incident hLin he₂ hGam₂ hm.2 hy₂
  exact mul_left_cancel₀ hPr (hphi₁.symm.trans hphi₂)

/-- Connected-network global indicator collapse under `IsLiteralNodeLinearTightenedBi`: if
`underlyingGraph net.pipelines` is connected, every pipeline indicator `s.y e t` is binary, and
every nodal pressure `s.pr m t` is nonzero at time `t`, then all pipelines `e₁, e₂ ∈ net.pipelines`
are forced to share the exact same binary indicator `s.y e₁ t = s.y e₂ t`. -/
theorem literalNodeLinearTightened_y_eq_on_connected {net : GasNetwork GNode GSupp GLoad Gen T}
    {M : ℝ} {s : BidirectionalGasSchedule GNode GSupp T} {phi : GNode → Fin T → ℝ}
    (hConn : (underlyingGraph net.pipelines).Connected)
    (hLin : IsLiteralNodeLinearTightenedBi net M s phi) {t : Fin T}
    (hBin : ∀ e ∈ net.pipelines, Optimization.IsBinary (s.y e t))
    (hPr : ∀ m : GNode, s.pr m t ≠ 0) {e₁ e₂ : GNode × GNode}
    (he₁ : e₁ ∈ net.pipelines) (he₂ : e₂ ∈ net.pipelines) : s.y e₁ t = s.y e₂ t := by
  have hEdgeRatio : ∀ e ∈ net.pipelines,
      phi e.1 t / s.pr e.1 t = s.y e t ∧ phi e.2 t / s.pr e.2 t = s.y e t := fun e he ↦ by
    obtain ⟨h1, h2⟩ := (hLin e he t).phi_eq (hBin e he)
    exact ⟨by rw [h1, mul_div_cancel_left₀ _ (hPr e.1)],
      by rw [h2, mul_div_cancel_left₀ _ (hPr e.2)]⟩
  have hAdjRatio : ∀ {a b : GNode}, (underlyingGraph net.pipelines).Adj a b →
      phi a t / s.pr a t = phi b t / s.pr b t := fun hAdj ↦ by
    rcases (underlyingGraph_adj net.pipelines _ _).mp hAdj with ⟨_, hab | hba⟩
    · exact (hEdgeRatio _ hab).1.trans (hEdgeRatio _ hab).2.symm
    · exact (hEdgeRatio _ hba).2.trans (hEdgeRatio _ hba).1.symm
  have hWalkRatio : ∀ {a b : GNode} (_ : (underlyingGraph net.pipelines).Walk a b),
      phi a t / s.pr a t = phi b t / s.pr b t := by
    intro a b w; induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hAdjRatio hadj).trans ih
  obtain ⟨w⟩ := hConn.preconnected e₁.1 e₂.1
  exact (hEdgeRatio e₁ he₁).1.symm.trans ((hWalkRatio w).trans (hEdgeRatio e₂ he₂).1)

/-- Connected-network global indicator collapse on all-passive networks under
`IsNodeLinearTightenedBi`: when `(underlyingGraph net.pipelines).Connected`, every pipeline in
`net.pipelines` has `net.gamma e = 1` and binary `s.y e t`, and `∀ m, s.pr m t ≠ 0`, any two
pipelines `e₁, e₂ ∈ net.pipelines` satisfy `s.y e₁ t = s.y e₂ t`. -/
theorem nodeLinearTightened_y_eq_on_connected {net : GasNetwork GNode GSupp GLoad Gen T}
    {M : ℝ} {s : BidirectionalGasSchedule GNode GSupp T} {phi : GNode → Fin T → ℝ}
    (hConn : (underlyingGraph net.pipelines).Connected)
    (hLin : IsNodeLinearTightenedBi net M s phi)
    (hGam : ∀ e ∈ net.pipelines, net.gamma e = 1) {t : Fin T}
    (hBin : ∀ e ∈ net.pipelines, Optimization.IsBinary (s.y e t))
    (hPr : ∀ m : GNode, s.pr m t ≠ 0) {e₁ e₂ : GNode × GNode}
    (he₁ : e₁ ∈ net.pipelines) (he₂ : e₂ ∈ net.pipelines) : s.y e₁ t = s.y e₂ t :=
  literalNodeLinearTightened_y_eq_on_connected hConn
    (fun e he t' ↦ hLin e he (hGam e he) t') hBin hPr he₁ he₂

/-- Concrete single-period three-node (`Fin 3`, `T = 1`) radial path gas network with passive
pipelines `(0, 1)` and `(1, 2)`, gas suppliers at leaf nodes `0` and `2`, gas load `3` at interior
node `1`, and strictly positive pressure bounds `0 < prMin = 5 < prMax = 15`. -/
noncomputable def threeNodePhiGasNetwork : GasNetwork (Fin 3) (Fin 2) Unit Empty 1 :=
  ⟨{(0, 1), (1, 2)}, fun m ↦ if m = 0 then {0} else if m = 2 then {1} else ∅, fun _ ↦ ∅,
    fun m ↦ if m = 1 then {()} else ∅, fun _ ↦ 1, fun _ ↦ 10, fun _ ↦ 5, fun _ ↦ 15, fun _ ↦ 1,
    fun e ↦ if e = (0, 1) then 1 / Real.sqrt 11 else 1 / Real.sqrt 69, fun _ ↦ 1,
    fun e ↦ if e = (0, 1) then 11 else 23 / 2, Empty.elim, fun _ _ ↦ 3⟩

/-- Concrete bidirectional gas schedule on `threeNodePhiGasNetwork` with nodal pressures
`pr 0 0 = 12`, `pr 1 0 = 10`, `pr 2 0 = 13`, routing forward Weymouth flow `q (0, 1) 0 = 2`
(`y (0, 1) 0 = 1`) from node `0` to node `1` and reverse Weymouth flow `q (1, 2) 0 = -1`
(`y (1, 2) 0 = 0`) from node `2` to node `1`. -/
noncomputable def threeNodePhiSchedule : BidirectionalGasSchedule (Fin 3) (Fin 2) 1 :=
  ⟨fun k _ ↦ if k = 0 then 2 else 1, fun m _ ↦ if m = 0 then 12 else if m = 1 then 10 else 13,
    fun e _ ↦ if e = (0, 1) then 11 else 23 / 2, fun e _ ↦ if e = (0, 1) then 2 else -1,
    fun e _ ↦ if e = (0, 1) then 2 else 0, fun e _ ↦ if e = (0, 1) then 0 else 1,
    fun e _ ↦ if e = (0, 1) then 2 else if e = (2, 1) then 1 else 0,
    fun e _ ↦ if e = (0, 1) then 2 else if e = (2, 1) then 1 else 0,
    fun e _ ↦ if e = (0, 1) then 1 else 0⟩

private lemma mem_threeNodePipelines {e : Fin 3 × Fin 3} :
    e ∈ threeNodePhiGasNetwork.pipelines ↔ e = (0, 1) ∨ e = (1, 2) := by
  simp [threeNodePhiGasNetwork]

/-- `threeNodePhiGasNetwork` has a one-way pipeline orientation whose underlying undirected graph
is connected (`0 — 1 — 2`). -/
theorem threeNodePhiGasNetwork_oneWay_and_connected :
    IsOneWayOrientation threeNodePhiGasNetwork.pipelines ∧
      (underlyingGraph threeNodePhiGasNetwork.pipelines).Connected := by
  refine ⟨(isOneWayOrientation_iff _).mpr ⟨fun e he ↦ ?_, fun m u hmu hum ↦ ?_⟩, ?_⟩
  · rcases mem_threeNodePipelines.mp he with rfl | rfl <;> decide
  · fin_cases m <;> fin_cases u <;> simp [threeNodePhiGasNetwork] at hmu hum
  · have h01 : (underlyingGraph threeNodePhiGasNetwork.pipelines).Adj 0 1 := by
      rw [underlyingGraph_adj]; simp [threeNodePhiGasNetwork]
    have h12 : (underlyingGraph threeNodePhiGasNetwork.pipelines).Adj 1 2 := by
      rw [underlyingGraph_adj]; simp [threeNodePhiGasNetwork]
    refine ⟨fun u v ↦ ?_⟩; fin_cases u <;> fin_cases v
    all_goals first
      | exact SimpleGraph.Reachable.refl _
      | exact h01.reachable | exact h01.symm.reachable
      | exact h12.reachable | exact h12.symm.reachable
      | exact h01.reachable.trans h12.reachable
      | exact h12.symm.reachable.trans h01.symm.reachable

/-- `threeNodePhiSchedule` satisfies all bidirectional physical, operational, Big-$M$
flow-splitting, linepack, nodal balance, and bilinear tightened constraints on
`threeNodePhiGasNetwork` with `M = 20` and `|pr m t| ≤ 20`. -/
theorem threeNodePhiSchedule_feasible :
    IsSupplyPressureBounded threeNodePhiGasNetwork
        threeNodePhiSchedule.g threeNodePhiSchedule.pr ∧
      IsActiveCompressorBounded threeNodePhiGasNetwork threeNodePhiSchedule.pr ∧
      IsWeymouthBi threeNodePhiGasNetwork threeNodePhiSchedule ∧
      IsFlowSplitBi threeNodePhiGasNetwork 20 threeNodePhiSchedule ∧
      IsLinepackBi threeNodePhiGasNetwork threeNodePhiSchedule ∧
      IsGasBalanceBi threeNodePhiGasNetwork Empty.elim threeNodePhiSchedule ∧
      IsBilinearTightenedBi threeNodePhiGasNetwork 20 threeNodePhiSchedule ∧
      (∀ (m : Fin 3) (t : Fin 1),
        0 ≤ threeNodePhiSchedule.pr m t ∧ |threeNodePhiSchedule.pr m t| ≤ 20) := by
  refine ⟨(isSupplyPressureBounded_iff _ _ _).mpr
      ⟨fun k _ ↦ by fin_cases k <;> norm_num [threeNodePhiGasNetwork, threeNodePhiSchedule],
        fun m _ ↦ by fin_cases m <;> norm_num [threeNodePhiGasNetwork, threeNodePhiSchedule]⟩,
    (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim, ?_, ?_, ?_, ?_, ?_,
    fun m t ↦ by fin_cases m <;> fin_cases t <;> norm_num [threeNodePhiSchedule]⟩
  · rw [isWeymouthBi_iff]; intro e he _ t; fin_cases t
    rcases mem_threeNodePipelines.mp he with rfl | rfl <;>
      (simp [threeNodePhiGasNetwork, threeNodePhiSchedule]; norm_num)
  · rw [isFlowSplitBi_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ hGam ↦ (hGam rfl).elim, ?_⟩ <;>
      intro e he t <;> rcases mem_threeNodePipelines.mp he with rfl | rfl <;> fin_cases t <;>
        first | (simp [threeNodePhiSchedule, Prod.swap]; done) |
          (simp [threeNodePhiSchedule]; norm_num)
  · rw [isLinepackBi_iff]; refine ⟨?_, ?_, ?_⟩
    · intro e he t; rcases mem_threeNodePipelines.mp he with rfl | rfl <;> fin_cases t <;>
        (simp [threeNodePhiGasNetwork, threeNodePhiSchedule]; norm_num)
    · intro e he t; rcases mem_threeNodePipelines.mp he with rfl | rfl <;> fin_cases t <;>
        (rw [prevLinepack_zero _ _ _ Nat.one_pos];
          simp [threeNodePhiGasNetwork, threeNodePhiSchedule, Prod.swap])
    · intro e he _; rcases mem_threeNodePipelines.mp he with rfl | rfl <;>
        simp [threeNodePhiGasNetwork, threeNodePhiSchedule]
  · rw [isGasBalanceBi_iff]; intro m t; fin_cases t; rw [netPipelineOutflowBi_apply]
    (fin_cases m <;>
      simp [threeNodePhiGasNetwork, threeNodePhiSchedule, Prod.swap, Finset.filter_insert,
        Finset.filter_singleton]); norm_num
  · rw [isBilinearTightenedBi_iff]
    intro e he _ t; rcases mem_threeNodePipelines.mp he with rfl | rfl <;> fin_cases t <;>
      (rw [isBilinearTightenedEdge_iff]; simp [threeNodePhiSchedule]; norm_num)

/-- Node-indexed binary-expansion infeasibility on `threeNodePhiGasNetwork`: for every Big-$M$
constant `M : ℝ`, there is NO node-indexed family `phi : Fin 3 → Fin 1 → ℝ` satisfying
`IsNodeLinearTightenedBi threeNodePhiGasNetwork M threeNodePhiSchedule phi`. -/
theorem threeNodePhiSchedule_not_nodeLinearTightened (M : ℝ) :
    ¬∃ phi : Fin 3 → Fin 1 → ℝ,
      IsNodeLinearTightenedBi threeNodePhiGasNetwork M threeNodePhiSchedule phi := by
  rintro ⟨phi, hLin⟩
  have hEq := nodeLinearTightened_eq_y_of_shared_node (t := 0) hLin
    (mem_threeNodePipelines.mpr (Or.inl rfl)) (mem_threeNodePipelines.mpr (Or.inr rfl))
    rfl rfl ⟨Or.inr rfl, Or.inl rfl⟩ (by simp [threeNodePhiSchedule])
    (by simp [threeNodePhiSchedule]) (by simp [threeNodePhiSchedule])
  simp [threeNodePhiSchedule] at hEq

/-- Extended bidirectional gas schedule augmenting a `BidirectionalGasSchedule` with per-pipeline
nonnegative binary-expansion auxiliary variables `phiSrc` (`\phi_{m, u, t}^{\mathrm{src}}`) and
`phiDst` (`\phi_{m, u, t}^{\mathrm{dst}}`). -/
@[ext]
structure TightenedBiSchedule (GNode GSupp : Type*) (T : ℕ) where
  /-- Underlying primal bidirectional gas schedule `(g, pr, h, q, qPos, qNeg, qIn, qOut, y)`. -/
  base : BidirectionalGasSchedule GNode GSupp T
  /-- Per-pipeline sending-node auxiliary variable representing `pr e.1 t * y e t`. -/
  phiSrc : GNode × GNode → Fin T → ℝ
  /-- Per-pipeline receiving-node auxiliary variable representing `pr e.2 t * y e t`. -/
  phiDst : GNode × GNode → Fin T → ℝ

/-- Canonical lifting of a `BidirectionalGasSchedule` to a `TightenedBiSchedule` setting
`phiSrc e t = s.pr e.1 t * s.y e t` and `phiDst e t = s.pr e.2 t * s.y e t`. -/
def BidirectionalGasSchedule.toTightened (s : BidirectionalGasSchedule GNode GSupp T) :
    TightenedBiSchedule GNode GSupp T :=
  ⟨s, fun e t ↦ s.pr e.1 t * s.y e t, fun e t ↦ s.pr e.2 t * s.y e t⟩
lemma BidirectionalGasSchedule.toTightened_def (s : BidirectionalGasSchedule GNode GSupp T) :
    s.toTightened = ⟨s, fun e t ↦ s.pr e.1 t * s.y e t, fun e t ↦ s.pr e.2 t * s.y e t⟩ := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toTightened_base
    (s : BidirectionalGasSchedule GNode GSupp T) : s.toTightened.base = s := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toTightened_phiSrc
    (s : BidirectionalGasSchedule GNode GSupp T) (e : GNode × GNode) (t : Fin T) :
    s.toTightened.phiSrc e t = s.pr e.1 t * s.y e t := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toTightened_phiDst
    (s : BidirectionalGasSchedule GNode GSupp T) (e : GNode × GNode) (t : Fin T) :
    s.toTightened.phiDst e t = s.pr e.2 t * s.y e t := rfl

/-- Per-pipeline linearized tightened bidirectional constraints on passive pipelines
(`net.gamma e = 1`), enforcing nonnegativity `0 ≤ phiSrc e t`, `0 ≤ phiDst e t` and
`IsLinearTightenedEdge` with `(phiSrc e t, phiDst e t)` on each passive pipeline. -/
def IsEdgeLinearTightenedBi (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (ts : TightenedBiSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    0 ≤ ts.phiSrc e t ∧ 0 ≤ ts.phiDst e t ∧
      IsLinearTightenedEdge M (ts.base.pr e.1 t) (ts.base.pr e.2 t)
        (ts.base.qPos e t) (ts.base.qNeg e t) (ts.base.y e t) (ts.phiSrc e t) (ts.phiDst e t)
lemma isEdgeLinearTightenedBi_def (net : GasNetwork GNode GSupp GLoad Gen T) (M : ℝ)
    (ts : TightenedBiSchedule GNode GSupp T) : IsEdgeLinearTightenedBi net M ts =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        0 ≤ ts.phiSrc e t ∧ 0 ≤ ts.phiDst e t ∧
          IsLinearTightenedEdge M (ts.base.pr e.1 t) (ts.base.pr e.2 t)
            (ts.base.qPos e t) (ts.base.qNeg e t) (ts.base.y e t)
            (ts.phiSrc e t) (ts.phiDst e t)) := rfl
@[simp, grind =] lemma isEdgeLinearTightenedBi_iff (net : GasNetwork GNode GSupp GLoad Gen T)
    (M : ℝ) (ts : TightenedBiSchedule GNode GSupp T) : IsEdgeLinearTightenedBi net M ts ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        0 ≤ ts.phiSrc e t ∧ 0 ≤ ts.phiDst e t ∧
          IsLinearTightenedEdge M (ts.base.pr e.1 t) (ts.base.pr e.2 t)
            (ts.base.qPos e t) (ts.base.qNeg e t) (ts.base.y e t)
            (ts.phiSrc e t) (ts.phiDst e t) := Iff.rfl

/-- Under `IsFlowSplitBi net M ts.base`, `IsEdgeLinearTightenedBi` uniquely pins
`ts.phiSrc e t = ts.base.pr e.1 t * ts.base.y e t` and
`ts.phiDst e t = ts.base.pr e.2 t * ts.base.y e t` on every passive pipeline `e ∈ net.pipelines`. -/
theorem IsEdgeLinearTightenedBi.phi_eq {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (t : Fin T) :
    ts.phiSrc e t = ts.base.pr e.1 t * ts.base.y e t ∧
      ts.phiDst e t = ts.base.pr e.2 t * ts.base.y e t := by
  rw [isFlowSplitBi_iff] at hSplit
  exact (hEdge e he hGam t).2.2.phi_eq (hSplit.2.2.2.2.2.2 e he t)

/-- Under `IsFlowSplitBi net M s` and `0 ≤ s.pr ≤ M` on passive pipeline endpoints, the canonical
lift `s.toTightened` satisfies `IsEdgeLinearTightenedBi net M` if and only if `s` satisfies
`IsBilinearTightenedBi net M`. -/
theorem isEdgeLinearTightenedBi_toTightened_iff {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M s)
    (hPr : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      (0 ≤ s.pr e.1 t ∧ s.pr e.1 t ≤ M) ∧ (0 ≤ s.pr e.2 t ∧ s.pr e.2 t ≤ M)) :
    IsEdgeLinearTightenedBi net M s.toTightened ↔ IsBilinearTightenedBi net M s := by
  have hBin := (isFlowSplitBi_iff net M s).mp hSplit |>.2.2.2.2.2.2
  refine ⟨fun hEdge e he hGam t ↦
      ((isLinearTightenedEdge_iff_bilinear (hBin e he t)).mp (hEdge e he hGam t).2.2).2.2.1,
    fun hBi e he hGam t ↦ ?_⟩
  have hy := hBin e he t; obtain ⟨⟨hm0, hmM⟩, ⟨hu0, huM⟩⟩ := hPr e he hGam t
  exact ⟨mul_nonneg hm0 hy.nonneg, mul_nonneg hu0 hy.nonneg,
    (isLinearTightenedEdge_iff_bilinear hy).mpr
      ⟨rfl, rfl, hBi e he hGam t, (abs_of_nonneg hm0).symm ▸ hmM, (abs_of_nonneg hu0).symm ▸ huM⟩⟩

/-- Exact multi-pipeline binary-expansion equivalence: under `IsFlowSplitBi net M s` and
`0 ≤ s.pr ≤ M` on passive pipeline endpoints, per-pipeline auxiliary variables `phiSrc, phiDst`
satisfying `IsEdgeLinearTightenedBi net M ⟨s, phiSrc, phiDst⟩` exist if and only if
`IsBilinearTightenedBi net M s` holds. -/
theorem exists_isEdgeLinearTightenedBi_iff {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M s)
    (hPr : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      (0 ≤ s.pr e.1 t ∧ s.pr e.1 t ≤ M) ∧ (0 ≤ s.pr e.2 t ∧ s.pr e.2 t ≤ M)) :
    (∃ phiSrc phiDst : GNode × GNode → Fin T → ℝ,
        IsEdgeLinearTightenedBi net M ⟨s, phiSrc, phiDst⟩) ↔
      IsBilinearTightenedBi net M s := by
  have hBin := (isFlowSplitBi_iff net M s).mp hSplit |>.2.2.2.2.2.2
  exact ⟨fun ⟨_, _, hEdge⟩ e he hGam t ↦
      ((isLinearTightenedEdge_iff_bilinear (hBin e he t)).mp (hEdge e he hGam t).2.2).2.2.1,
    fun hBi ↦ ⟨s.toTightened.phiSrc, s.toTightened.phiDst,
      (isEdgeLinearTightenedBi_toTightened_iff hSplit hPr).mpr hBi⟩⟩

/-- Canonical unidirectional-to-bidirectional tightened MILP embedding: if `s` satisfies
`IsTightenedUni net M s` and `0 ≤ s.pr ≤ M` on passive pipeline endpoints, then
`(s.toBidirectional net.pipelines).toTightened` satisfies `IsEdgeLinearTightenedBi net M`. -/
theorem toBidirectional_isEdgeLinearTightenedBi [DecidableEq GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : IsTightenedUni net M s)
    (hPr : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      (0 ≤ s.pr e.1 t ∧ s.pr e.1 t ≤ M) ∧ (0 ≤ s.pr e.2 t ∧ s.pr e.2 t ≤ M)) :
    IsEdgeLinearTightenedBi net M (s.toBidirectional net.pipelines).toTightened := by
  have hBi := toBidirectional_isBilinearTightenedBi hT
  intro e he hGam t; obtain ⟨⟨hm0, hmM⟩, ⟨hu0, huM⟩⟩ := hPr e he hGam t
  simp only [BidirectionalGasSchedule.toTightened_phiSrc,
    BidirectionalGasSchedule.toTightened_phiDst, BidirectionalGasSchedule.toTightened_base,
    UnidirectionalGasSchedule.toBidirectional_pr, UnidirectionalGasSchedule.toBidirectional_y,
    mul_one]
  exact ⟨hm0, hu0, (isLinearTightenedEdge_iff_bilinear Optimization.isBinary_one).mpr
    ⟨(mul_one _).symm, (mul_one _).symm, hBi e he hGam t,
      (abs_of_nonneg hm0).symm ▸ hmM, (abs_of_nonneg hu0).symm ▸ huM⟩⟩

/-- Feasibility of the per-pipeline binary-expansion formulation on `threeNodePhiGasNetwork`:
unlike node-indexed `IsNodeLinearTightenedBi`, `threeNodePhiSchedule.toTightened` satisfies
`IsEdgeLinearTightenedBi threeNodePhiGasNetwork 20`. -/
theorem threeNodePhiSchedule_edgeLinearTightened :
    IsEdgeLinearTightenedBi threeNodePhiGasNetwork 20 threeNodePhiSchedule.toTightened := by
  obtain ⟨_, _, _, hSplit, _, _, hBi, hPr⟩ := threeNodePhiSchedule_feasible
  refine (isEdgeLinearTightenedBi_toTightened_iff hSplit ?_).mpr hBi
  intro e _ _ t
  obtain ⟨h10, h1M⟩ := hPr e.1 t; obtain ⟨h20, h2M⟩ := hPr e.2 t
  rw [abs_of_nonneg h10] at h1M; rw [abs_of_nonneg h20] at h2M
  exact ⟨⟨h10, h1M⟩, ⟨h20, h2M⟩⟩
end NodeVsEdgeAuxiliary

/-! ### 5. Exact Steady-State Weymouth Flow-Direction Consistency -/

section WeymouthDirectionConsistency
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ}

/-- Helper lemma extracting `IsBilinearTightenedBi` from `IsFlowSplitBi` and
`IsEdgeLinearTightenedBi`. -/
theorem IsEdgeLinearTightenedBi.toBilinear {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) : IsBilinearTightenedBi net M ts.base :=
  fun e he hGam t ↦
    ((isLinearTightenedEdge_iff_bilinear
      ((isFlowSplitBi_iff net M ts.base).mp hSplit |>.2.2.2.2.2.2 e he t)).mp
      (hEdge e he hGam t).2.2).2.2.1

/-- Forward binary indicator regime (`y = 1`) on a passive pipeline under `IsFlowSplitBi` and
`IsEdgeLinearTightenedBi`: downstream pressure does not exceed upstream pressure, `qNeg = 0`,
`0 ≤ q`, and for `0 ≤ K` and `0 ≤ pr e.2`, the recalculated Weymouth flow is nonnegative. -/
theorem tightenedBi_y_one_props {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (hK : 0 ≤ net.weymouthConst e) {t : Fin T}
    (hPr2 : 0 ≤ ts.base.pr e.2 t) (hy1 : ts.base.y e t = 1) :
    ts.base.pr e.2 t ≤ ts.base.pr e.1 t ∧ ts.base.qNeg e t = 0 ∧ 0 ≤ ts.base.q e t ∧
      0 ≤ weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) := by
  have hBi := (hEdge.toBilinear hSplit) e he hGam t
  rw [hy1, isBilinearTightenedEdge_one_iff] at hBi
  obtain ⟨hLe, ⟨hqPos0, _⟩, hqNeg0⟩ := hBi
  have hq := ((isFlowSplitBi_iff net M ts.base).mp hSplit).1 e he t
  have hSq : ts.base.pr e.2 t ^ 2 ≤ ts.base.pr e.1 t ^ 2 := by nlinarith
  refine ⟨hLe, hqNeg0, by linarith, ?_⟩
  rw [weymouthFlow_apply, ite_eq_left_iff.mpr fun hNot ↦ (hNot hSq).elim]
  exact mul_nonneg hK (Real.sqrt_nonneg _)

/-- Reverse binary indicator regime (`y = 0`) on a passive pipeline under `IsFlowSplitBi` and
`IsEdgeLinearTightenedBi`: upstream pressure does not exceed downstream pressure, `qPos = 0`,
`q ≤ 0`, and for `0 ≤ K` and `0 ≤ pr e.1`, the recalculated Weymouth flow is nonpositive. -/
theorem tightenedBi_y_zero_props {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (hK : 0 ≤ net.weymouthConst e) {t : Fin T}
    (hPr1 : 0 ≤ ts.base.pr e.1 t) (hy0 : ts.base.y e t = 0) :
    ts.base.pr e.1 t ≤ ts.base.pr e.2 t ∧ ts.base.qPos e t = 0 ∧ ts.base.q e t ≤ 0 ∧
      weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) ≤ 0 := by
  have hBi := (hEdge.toBilinear hSplit) e he hGam t
  rw [hy0, isBilinearTightenedEdge_zero_iff] at hBi
  obtain ⟨hLe, hqPos0, hqNeg0, _⟩ := hBi
  have hq := ((isFlowSplitBi_iff net M ts.base).mp hSplit).1 e he t
  refine ⟨hLe, hqPos0, by linarith, ?_⟩
  rw [weymouthFlow_apply]; split_ifs with hSq
  · have hEqSq : ts.base.pr e.1 t ^ 2 - ts.base.pr e.2 t ^ 2 = 0 := by nlinarith
    simp [hEqSq]
  · exact neg_nonpos.mpr (mul_nonneg hK (Real.sqrt_nonneg _))

/-- Forward Weymouth flow-direction consistency for the linearized tightened bidirectional model:
whenever `0 < ts.base.q e t` on a passive pipeline with `0 < M`, `0 < net.weymouthConst e`, and
`0 ≤ ts.base.pr e.2 t`, the binary direction indicator equals `1`, adjacent pressures satisfy
`ts.base.pr e.2 t < ts.base.pr e.1 t`, and the recalculated steady-state Weymouth flow is strictly
positive. -/
theorem tightenedBi_weymouthFlow_pos_of_q_pos {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (hM : 0 < M) (hK : 0 < net.weymouthConst e) {t : Fin T}
    (hPr2 : 0 ≤ ts.base.pr e.2 t) (hqPos : 0 < ts.base.q e t) :
    ts.base.y e t = 1 ∧ ts.base.pr e.2 t < ts.base.pr e.1 t ∧
      0 < weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) := by
  obtain ⟨hqDecomp, _, hNegBdd, _, _, _, hBin⟩ := (isFlowSplitBi_iff net M ts.base).mp hSplit
  have hq := hqDecomp e he t; have hNeg0 := (hNegBdd e he t).1
  have hPos : 0 < ts.base.qPos e t := by linarith
  have hBi := (hEdge.toBilinear hSplit) e he hGam t
  rcases hBin e he t with hy0 | hy1
  · rw [hy0, isBilinearTightenedEdge_zero_iff] at hBi; linarith [hBi.2.1]
  · rw [hy1, isBilinearTightenedEdge_one_iff] at hBi
    have hDiffPos := pos_of_mul_pos_right (lt_of_lt_of_le hPos hBi.2.1.2) hM.le
    have hLt : ts.base.pr e.2 t < ts.base.pr e.1 t := by linarith
    exact ⟨hy1, hLt, (weymouthFlow_pos_iff hK (by linarith) hPr2).mpr hLt⟩

/-- Reverse Weymouth flow-direction consistency for the linearized tightened bidirectional model:
whenever `ts.base.q e t < 0` on a passive pipeline with `0 < M`, `0 < net.weymouthConst e`, and
`0 ≤ ts.base.pr e.1 t`, the binary direction indicator equals `0`, adjacent pressures satisfy
`ts.base.pr e.1 t < ts.base.pr e.2 t`, and the recalculated steady-state Weymouth flow is strictly
negative. -/
theorem tightenedBi_weymouthFlow_neg_of_q_neg {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (hM : 0 < M) (hK : 0 < net.weymouthConst e) {t : Fin T}
    (hPr1 : 0 ≤ ts.base.pr e.1 t) (hqNeg : ts.base.q e t < 0) :
    ts.base.y e t = 0 ∧ ts.base.pr e.1 t < ts.base.pr e.2 t ∧
      weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) < 0 := by
  obtain ⟨hqDecomp, hPosBdd, _, _, _, _, hBin⟩ := (isFlowSplitBi_iff net M ts.base).mp hSplit
  have hq := hqDecomp e he t; have hPos0 := (hPosBdd e he t).1
  have hNeg : 0 < ts.base.qNeg e t := by linarith
  have hBi := (hEdge.toBilinear hSplit) e he hGam t
  rcases hBin e he t with hy0 | hy1
  · rw [hy0, isBilinearTightenedEdge_zero_iff] at hBi
    have hDiffPos := pos_of_mul_pos_right (lt_of_lt_of_le hNeg hBi.2.2.2) hM.le
    have hLt : ts.base.pr e.1 t < ts.base.pr e.2 t := by linarith
    exact ⟨hy0, hLt, (weymouthFlow_neg_iff hK hPr1 (by linarith)).mpr hLt⟩
  · rw [hy1, isBilinearTightenedEdge_one_iff] at hBi; linarith [hBi.2.2]

/-- Zero-pressure-difference flow elimination for the linearized tightened bidirectional model:
whenever `ts.base.pr e.1 t = ts.base.pr e.2 t` on a passive pipeline under `IsFlowSplitBi` and
`IsEdgeLinearTightenedBi`, both the scheduled signed flow `ts.base.q e t` and the recalculated
steady-state Weymouth flow vanish. -/
theorem tightenedBi_q_eq_zero_of_pr_eq {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) {t : Fin T} (hEq : ts.base.pr e.1 t = ts.base.pr e.2 t) :
    ts.base.q e t = 0 ∧
      weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) = 0 := by
  have hq := ((isFlowSplitBi_iff net M ts.base).mp hSplit).1 e he t
  have hBi := (hEdge.toBilinear hSplit) e he hGam t
  rw [isBilinearTightenedEdge_iff, hEq, sub_self] at hBi
  obtain ⟨_, _, ⟨hqPos0, hqPosM⟩, ⟨hqNeg0, hqNegM⟩⟩ := hBi
  simp only [mul_zero, zero_mul] at hqPosM hqNegM
  exact ⟨by linarith, by rw [weymouthFlow_apply, hEq]; simp⟩

/-- Unified bidirectional flow-direction consistency theorem: on any passive pipeline with `0 < M`,
`0 < net.weymouthConst e`, and nonnegative nodal pressures `0 ≤ ts.base.pr e.1 t`,
`0 ≤ ts.base.pr e.2 t`, positive scheduled MILP flow implies positive recalculated Weymouth flow,
negative scheduled MILP flow implies negative recalculated Weymouth flow, equal nodal pressures
imply zero scheduled and recalculated flows, and the product of scheduled flow and recalculated
Weymouth flow is always nonnegative (`0 ≤ q * weymouthFlow`). -/
theorem tightenedBi_flow_direction_consistent {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ts : TightenedBiSchedule GNode GSupp T} (hSplit : IsFlowSplitBi net M ts.base)
    (hEdge : IsEdgeLinearTightenedBi net M ts) {e : GNode × GNode} (he : e ∈ net.pipelines)
    (hGam : net.gamma e = 1) (hM : 0 < M) (hK : 0 < net.weymouthConst e) {t : Fin T}
    (hPr1 : 0 ≤ ts.base.pr e.1 t) (hPr2 : 0 ≤ ts.base.pr e.2 t) :
    (0 < ts.base.q e t →
        0 < weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t)) ∧
      (ts.base.q e t < 0 →
        weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) < 0) ∧
      (ts.base.pr e.1 t = ts.base.pr e.2 t →
        ts.base.q e t = 0 ∧
          weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) = 0) ∧
      0 ≤ ts.base.q e t *
        weymouthFlow (net.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) := by
  have hPos := fun hq ↦
    (tightenedBi_weymouthFlow_pos_of_q_pos hSplit hEdge he hGam hM hK hPr2 hq).2.2
  have hNeg := fun hq ↦
    (tightenedBi_weymouthFlow_neg_of_q_neg hSplit hEdge he hGam hM hK hPr1 hq).2.2
  refine ⟨hPos, hNeg, tightenedBi_q_eq_zero_of_pr_eq hSplit hEdge he hGam, ?_⟩
  rcases lt_trichotomy (ts.base.q e t) 0 with hlt | hZero | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos hlt.le (hNeg hlt).le
  · simp [hZero]
  · exact mul_nonneg hgt.le (hPos hgt).le
end WeymouthDirectionConsistency

end Papers.arxiv_2204_11246
