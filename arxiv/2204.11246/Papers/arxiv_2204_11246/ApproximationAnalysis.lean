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

public import Papers.arxiv_2204_11246.WeymouthApproximation
public import Papers.arxiv_2204_11246.BinaryExpansion
public import Papers.arxiv_2204_11246.FormulationDiscrepancies

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrated Approximated Power-Gas Co-Optimization, Rolling-Horizon, Linepack, and Error Analysis

Formalization under standard Lean axioms of the complete integrated electricity and natural gas
approximated co-optimization programs (unidirectional linear program and bidirectional mixed-integer
linear program), optimal operational cost dominance and strict power-system flexibility savings,
two-stage rolling-horizon decomposition with linepack handoff, pipeline linepack charging and
discharging dynamics, and post-solve Weymouth relative approximation error and normalized root mean
square error (NRMSE) analysis.

## Main declarations

- **Integrated approximated co-optimization models**:
  `IsLiteralWeymouthOuterUni`, `IsApproxUniFeasible`, `IsLiteralApproxUniFeasible`,
  `IsApproxBiFeasible`, `IsLiteralApproxBiFeasible`, `convex_isApproxUniFeasible`,
  `IsApproxUniFeasible.toApproxBiFeasible`, `approxUniCostSet`, `approxBiCostSet`,
  `approxUniCostSet_bddBelow`, `approxBiCostSet_bddBelow`, `approxUniFeasible_q_le_of_tangent`,
  `sInf_approxBiCostSet_le_sInf_approxUniCostSet`, `approxBi_weymouthFlow_direction_consistent`,
  `coupledFlexNetwork`, `coupledFlexNetwork_sInf_bi_lt_uni`.
- **Two-stage rolling-horizon decomposition**:
  `concatHorizon`, `PowerSchedule.concat`, `BidirectionalGasSchedule.concat`,
  `TightenedBiSchedule.concat`, `IntegratedNetwork.stageOne`, `IntegratedNetwork.stageTwo`,
  `totalOperationalCost_concat`, `concat_isApproxBiFeasible`.
- **Linepack charging and discharging dynamics**:
  `linepackCharge`, `linepackDischarge`, `pipelineLinepackCharge`, `pipelineLinepackDischarge`,
  `totalLinepackCharge`, `totalLinepackDischarge`, `linepackCharge_sub_linepackDischarge`,
  `pipelineLinepackCharge_sub_discharge`, `pipelineLinepackDischarge_le_charge_iff`,
  `totalLinepackDischarge_le_totalLinepackCharge_of_uni`,
  `totalLinepackDischarge_le_totalLinepackCharge_of_bi`.
- **Weymouth approximation error and NRMSE**:
  `literalWeymouthRelError`, `signedWeymouthRelError`, `weymouthNRMSE`,
  `literalWeymouthRelError_eq_signed_of_forward`,
  `literalWeymouthRelError_eq_zero_iff_of_forward`, `signedWeymouthRelError_nonneg`,
  `signedWeymouthRelError_eq_zero_iff`, `weymouthNRMSE_nonneg`, `weymouthNRMSE_eq_zero_iff`,
  `weymouthNRMSE_bounds`, `literalWeymouthRelError_eq_neg_two_of_exact_reverse`,
  `twoNodeReverse_weymouthNRMSE_discrepancy`.

## Source correspondence

Corresponds to `3-Tight_approx.tex` (lines 72--117) and
`4-Analysis.tex` (lines 1--116):
- Summary of approximated unidirectional LP and bidirectional MILP co-optimization models:
  `3-Tight_approx.tex`.
- Two-stage 12-hour + 12-hour rolling-horizon split with terminal-to-initial linepack handoff:
  `4-Analysis.tex` (`\label{Section 4}`, line 5).
- Operational cost reduction and GFPP dispatch flexibility under bidirectional gas flows:
  `4-Analysis.tex` (Subsections 4.1--4.2).
- Pipeline linepack charging, discharging, and terminal non-depletion balance:
  `4-Analysis.tex` (Subsection 4.3).
- Post-solve relative Weymouth approximation error `\Delta_{m, u, t}` and NRMSE `\Xi`:
  `4-Analysis.tex` (Subsection 4.4).

## Formalization Notes

In `4-Analysis.tex` of `arXiv:2204.11246v1`, the post-solve Weymouth relative
error formula is written with unsigned flow square `q_{m, u, t}^{*2}` in the numerator and signed
pressure-square difference `K_{m, u}^2 (pr_{m, t}^{*2} - pr_{u, t}^{*2})` without absolute value in
the denominator. On any passive pipeline operating in exact steady-state reverse Weymouth flow
(`q < 0`, `0 ≤ pr_m < pr_u`, `q |q| = K^2 (pr_m^2 - pr_u^2)`), `\label{eq:Delta}` evaluates to `-2`
(`literalWeymouthRelError_eq_neg_two_of_exact_reverse`), producing a spurious NRMSE `\Xi = 2 > 0`
on an exact bidirectional solution (`twoNodeReverse_weymouthNRMSE_discrepancy`), whereas the signed
relative error `signedWeymouthRelError` vanishes identically.
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

/-! ### 1. Integrated Approximated Co-Optimization Models and Optimal Cost Dominance -/

section IntegratedApproximatedModels
variable {Bus Gen Wind ELoad GNode GSupp GLoad : Type*} {T : ℕ}

private lemma toBidirectional_qIn_apply [DecidableEq GNode] (Z : Finset (GNode × GNode))
    (s : UnidirectionalGasSchedule GNode GSupp T) (e : GNode × GNode) (t : Fin T) :
    (s.toBidirectional Z).qIn e t = if e ∈ Z then s.qIn e t else 0 := rfl
private lemma toBidirectional_qOut_apply [DecidableEq GNode] (Z : Finset (GNode × GNode))
    (s : UnidirectionalGasSchedule GNode GSupp T) (e : GNode × GNode) (t : Fin T) :
    (s.toBidirectional Z).qOut e t = if e ∈ Z then s.qOut e t else 0 := rfl

/-- Literal unidirectional polyhedral Taylor outer approximation of the Weymouth equation
quantified across all pipelines `e ∈ net.pipelines`. -/
def IsLiteralWeymouthOuterUni (net : GasNetwork GNode GSupp GLoad Gen T)
    (pts : GNode × GNode → Finset PressurePoint)
    (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, ∀ pt ∈ pts e, ∀ t : Fin T,
    s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t)
lemma isLiteralWeymouthOuterUni_def (net : GasNetwork GNode GSupp GLoad Gen T)
    (pts : GNode × GNode → Finset PressurePoint) (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthOuterUni net pts s = (∀ e ∈ net.pipelines, ∀ pt ∈ pts e, ∀ t : Fin T,
      s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t)) := rfl
@[simp, grind =] lemma isLiteralWeymouthOuterUni_iff (net : GasNetwork GNode GSupp GLoad Gen T)
    (pts : GNode × GNode → Finset PressurePoint) (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthOuterUni net pts s ↔ ∀ e ∈ net.pipelines, ∀ pt ∈ pts e, ∀ t : Fin T,
      s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) := Iff.rfl

/-- Joint feasibility predicate for the physically repaired approximated unidirectional power-gas
linear program, coupling DC lossless power constraints with passive-compressor gas bounds,
unidirectional flow and linepack laws, incidence nodal gas balance, tightened pressure-drop cuts,
and polyhedral Weymouth outer linearizations. -/
def IsApproxUniFeasible [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas sg.g sg.pr ∧
    IsActiveCompressorBounded net.gas sg.pr ∧ IsFlowUni net.gas sg ∧
    IsLinepackUni net.gas sg ∧ IsGasBalanceUni net.gas sp.p sg ∧
    IsTightenedUni net.gas M sg ∧ IsWeymouthOuterUni net.gas pts sg
lemma isApproxUniFeasible_def [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    IsApproxUniFeasible net pts M sp sg =
      (IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas sg.g sg.pr ∧
        IsActiveCompressorBounded net.gas sg.pr ∧ IsFlowUni net.gas sg ∧
        IsLinepackUni net.gas sg ∧ IsGasBalanceUni net.gas sp.p sg ∧
        IsTightenedUni net.gas M sg ∧ IsWeymouthOuterUni net.gas pts sg) := rfl
@[simp, grind =] lemma isApproxUniFeasible_iff [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    IsApproxUniFeasible net pts M sp sg ↔
      IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas sg.g sg.pr ∧
        IsActiveCompressorBounded net.gas sg.pr ∧ IsFlowUni net.gas sg ∧
        IsLinepackUni net.gas sg ∧ IsGasBalanceUni net.gas sp.p sg ∧
        IsTightenedUni net.gas M sg ∧ IsWeymouthOuterUni net.gas pts sg := Iff.rfl

/-- Literal approximated unidirectional power-gas linear program assembling `IsCommonGasFeasible`,
`IsFlowUni`, `IsLinepackUni`, `IsLiteralGasBalanceUni`, `IsLiteralTightenedUni`, and
`IsLiteralWeymouthOuterUni`. -/
def IsLiteralApproxUniFeasible [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sg.g sg.pr ∧
    IsFlowUni net.gas sg ∧ IsLinepackUni net.gas sg ∧
    IsLiteralGasBalanceUni net.gas sp.p sg ∧ IsLiteralTightenedUni net.gas M sg ∧
    IsLiteralWeymouthOuterUni net.gas pts sg
lemma isLiteralApproxUniFeasible_def [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralApproxUniFeasible net pts M sp sg =
      (IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sg.g sg.pr ∧
        IsFlowUni net.gas sg ∧ IsLinepackUni net.gas sg ∧
        IsLiteralGasBalanceUni net.gas sp.p sg ∧ IsLiteralTightenedUni net.gas M sg ∧
        IsLiteralWeymouthOuterUni net.gas pts sg) := rfl
@[simp, grind =] lemma isLiteralApproxUniFeasible_iff [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralApproxUniFeasible net pts M sp sg ↔
      IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sg.g sg.pr ∧
        IsFlowUni net.gas sg ∧ IsLinepackUni net.gas sg ∧
        IsLiteralGasBalanceUni net.gas sp.p sg ∧ IsLiteralTightenedUni net.gas M sg ∧
        IsLiteralWeymouthOuterUni net.gas pts sg := Iff.rfl

/-- Joint feasibility predicate for the physically repaired approximated bidirectional power-gas
mixed-integer linear program, coupling DC lossless power constraints with passive-compressor gas
bounds, Big-$M$ bidirectional flow splitting, bidirectional linepack and incidence nodal gas
balance, per-pipeline binary-expansion tightening, and directional Weymouth outer linearizations. -/
def IsApproxBiFeasible [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T) : Prop :=
  IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas ts.base.g ts.base.pr ∧
    IsActiveCompressorBounded net.gas ts.base.pr ∧ IsFlowSplitBi net.gas M ts.base ∧
    IsLinepackBi net.gas ts.base ∧ IsGasBalanceBi net.gas sp.p ts.base ∧
    IsEdgeLinearTightenedBi net.gas M ts ∧ IsWeymouthOuterBi net.gas M ptsFwd ptsRev ts.base
lemma isApproxBiFeasible_def [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T) :
    IsApproxBiFeasible net ptsFwd ptsRev M sp ts =
      (IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas ts.base.g ts.base.pr ∧
        IsActiveCompressorBounded net.gas ts.base.pr ∧ IsFlowSplitBi net.gas M ts.base ∧
        IsLinepackBi net.gas ts.base ∧ IsGasBalanceBi net.gas sp.p ts.base ∧
        IsEdgeLinearTightenedBi net.gas M ts ∧
        IsWeymouthOuterBi net.gas M ptsFwd ptsRev ts.base) := rfl
@[simp, grind =] lemma isApproxBiFeasible_iff [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T) :
    IsApproxBiFeasible net ptsFwd ptsRev M sp ts ↔
      IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas ts.base.g ts.base.pr ∧
        IsActiveCompressorBounded net.gas ts.base.pr ∧ IsFlowSplitBi net.gas M ts.base ∧
        IsLinepackBi net.gas ts.base ∧ IsGasBalanceBi net.gas sp.p ts.base ∧
        IsEdgeLinearTightenedBi net.gas M ts ∧
        IsWeymouthOuterBi net.gas M ptsFwd ptsRev ts.base := Iff.rfl

/-- Literal approximated bidirectional power-gas mixed-integer linear program assembling
`IsCommonGasFeasible`, `IsFlowSplitBi`, `IsLinepackBi`, `IsLiteralGasBalanceBi`,
`IsNodeLinearTightenedBi`, and `IsLiteralWeymouthOuterBi`. -/
def IsLiteralApproxBiFeasible [DecidableEq Bus] [DecidableEq GNode] [LT GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sb : BidirectionalGasSchedule GNode GSupp T)
    (phi : GNode → Fin T → ℝ) : Prop :=
  IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sb.g sb.pr ∧
    IsFlowSplitBi net.gas M sb ∧ IsLinepackBi net.gas sb ∧
    IsLiteralGasBalanceBi net.gas sp.p sb ∧ IsNodeLinearTightenedBi net.gas M sb phi ∧
    IsLiteralWeymouthOuterBi net.gas M pts sb
lemma isLiteralApproxBiFeasible_def [DecidableEq Bus] [DecidableEq GNode] [LT GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sb : BidirectionalGasSchedule GNode GSupp T)
    (phi : GNode → Fin T → ℝ) :
    IsLiteralApproxBiFeasible net pts M sp sb phi =
      (IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sb.g sb.pr ∧
        IsFlowSplitBi net.gas M sb ∧ IsLinepackBi net.gas sb ∧
        IsLiteralGasBalanceBi net.gas sp.p sb ∧ IsNodeLinearTightenedBi net.gas M sb phi ∧
        IsLiteralWeymouthOuterBi net.gas M pts sb) := rfl
@[simp, grind =] lemma isLiteralApproxBiFeasible_iff [DecidableEq Bus] [DecidableEq GNode]
    [LT GNode] (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (sp : PowerSchedule Bus Gen Wind T) (sb : BidirectionalGasSchedule GNode GSupp T)
    (phi : GNode → Fin T → ℝ) :
    IsLiteralApproxBiFeasible net pts M sp sb phi ↔
      IsPowerFeasible net.power sp ∧ IsCommonGasFeasible net.gas sb.g sb.pr ∧
        IsFlowSplitBi net.gas M sb ∧ IsLinepackBi net.gas sb ∧
        IsLiteralGasBalanceBi net.gas sp.p sb ∧ IsNodeLinearTightenedBi net.gas M sb phi ∧
        IsLiteralWeymouthOuterBi net.gas M pts sb := Iff.rfl

private lemma prevLinepack_convex_comb (H0 : GNode × GNode → ℝ)
    (h₁ h₂ : GNode × GNode → Fin T → ℝ) {a b : ℝ} (hab : a + b = 1)
    (e : GNode × GNode) (t : Fin T) :
    prevLinepack H0 (a • h₁ + b • h₂) e t =
      a * prevLinepack H0 h₁ e t + b * prevLinepack H0 h₂ e t := by
  rw [prevLinepack_def, prevLinepack_def, prevLinepack_def]; split_ifs
  · linear_combination -H0 e * hab
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Convexity over `ℝ` of the joint feasible region of the approximated unidirectional power-gas
linear program `IsApproxUniFeasible`. -/
theorem convex_isApproxUniFeasible [DecidableEq Bus] [DecidableEq GNode]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ) :
    Convex ℝ {p : PowerSchedule Bus Gen Wind T × UnidirectionalGasSchedule GNode GSupp T |
      IsApproxUniFeasible net pts M p.1 p.2} := by
  rintro ⟨sp₁, sg₁⟩ h₁ ⟨sp₂, sg₂⟩ h₂ a b ha hb hab
  obtain ⟨hPow₁, hSP₁, hComp₁, hFlow₁, hLP₁, hBal₁, hTight₁, hOut₁⟩ :=
    (isApproxUniFeasible_iff net pts M sp₁ sg₁).mp h₁
  obtain ⟨hPow₂, hSP₂, hComp₂, hFlow₂, hLP₂, hBal₂, hTight₂, hOut₂⟩ :=
    (isApproxUniFeasible_iff net pts M sp₂ sg₂).mp h₂
  rw [Set.mem_ofPred_eq, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, isApproxUniFeasible_iff]
  refine ⟨convex_isPowerFeasible net.power hPow₁ hPow₂ ha hb hab, ?_, ?_, ?_, ?_, ?_,
    convex_isTightenedUni net.gas M hTight₁ hTight₂ ha hb hab,
    convex_isWeymouthOuterUni net.gas pts hOut₁ hOut₂ ha hb hab⟩
  · rw [isSupplyPressureBounded_iff] at hSP₁ hSP₂ ⊢
    refine ⟨fun k t ↦ ?_, fun m t ↦ ?_⟩
    · obtain ⟨hg10, hg1M⟩ := hSP₁.1 k t; obtain ⟨hg20, hg2M⟩ := hSP₂.1 k t
      simp only [UnidirectionalGasSchedule.add_g, UnidirectionalGasSchedule.smul_g, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨hp10, hp1M⟩ := hSP₁.2 m t; obtain ⟨hp20, hp2M⟩ := hSP₂.2 m t
      simp only [UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · calc net.gas.prMin m = (a + b) * net.gas.prMin m := by rw [hab, one_mul]
          _ = a * net.gas.prMin m + b * net.gas.prMin m := add_mul a b _
          _ ≤ a * sg₁.pr m t + b * sg₂.pr m t :=
              add_le_add (mul_le_mul_of_nonneg_left hp10 ha) (mul_le_mul_of_nonneg_left hp20 hb)
      · calc a * sg₁.pr m t + b * sg₂.pr m t
            ≤ a * net.gas.prMax m + b * net.gas.prMax m :=
              add_le_add (mul_le_mul_of_nonneg_left hp1M ha) (mul_le_mul_of_nonneg_left hp2M hb)
          _ = (a + b) * net.gas.prMax m := (add_mul a b _).symm
          _ = net.gas.prMax m := by rw [hab, one_mul]
  · rw [isActiveCompressorBounded_iff] at hComp₁ hComp₂ ⊢
    intro e he hGam t
    have hc₁ := hComp₁ e he hGam t; have hc₂ := hComp₂ e he hGam t
    simp only [UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination a * hc₁ + b * hc₂
  · rw [isFlowUni_iff] at hFlow₁ hFlow₂ ⊢
    refine ⟨fun e he t ↦ ?_, fun e he t ↦ ?_⟩
    · have hq₁ := hFlow₁.1 e he t; have hq₂ := hFlow₂.1 e he t
      simp only [UnidirectionalGasSchedule.add_q, UnidirectionalGasSchedule.smul_q, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      nlinarith
    · have hq₁ := hFlow₁.2 e he t; have hq₂ := hFlow₂.2 e he t
      simp only [UnidirectionalGasSchedule.add_q, UnidirectionalGasSchedule.smul_q,
        UnidirectionalGasSchedule.add_qIn, UnidirectionalGasSchedule.smul_qIn,
        UnidirectionalGasSchedule.add_qOut, UnidirectionalGasSchedule.smul_qOut,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hq₁, hq₂]; ring
  · rw [isLinepackUni_iff] at hLP₁ hLP₂ ⊢
    refine ⟨fun e he t ↦ ?_, fun e he t ↦ ?_, fun e he hT ↦ ?_⟩
    · have hl₁ := hLP₁.1 e he t; have hl₂ := hLP₂.1 e he t
      simp only [UnidirectionalGasSchedule.add_h, UnidirectionalGasSchedule.smul_h,
        UnidirectionalGasSchedule.add_pr, UnidirectionalGasSchedule.smul_pr, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hl₁, hl₂]; ring
    · have hl₁ := hLP₁.2.1 e he t; have hl₂ := hLP₂.2.1 e he t
      simp only [UnidirectionalGasSchedule.add_h, UnidirectionalGasSchedule.smul_h,
        UnidirectionalGasSchedule.add_qIn, UnidirectionalGasSchedule.smul_qIn,
        UnidirectionalGasSchedule.add_qOut, UnidirectionalGasSchedule.smul_qOut,
        prevLinepack_convex_comb _ _ _ hab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hl₁, hl₂]; ring
    · have hl₁ := mul_le_mul_of_nonneg_left (hLP₁.2.2 e he hT) ha
      have hl₂ := mul_le_mul_of_nonneg_left (hLP₂.2.2 e he hT) hb
      simp only [UnidirectionalGasSchedule.add_h, UnidirectionalGasSchedule.smul_h, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      calc net.gas.initLinepack e
          = (a + b) * net.gas.initLinepack e := by rw [hab, one_mul]
        _ = a * net.gas.initLinepack e + b * net.gas.initLinepack e := add_mul a b _
        _ ≤ a * sg₁.h e ⟨T - 1, by omega⟩ + b * sg₂.h e ⟨T - 1, by omega⟩ := add_le_add hl₁ hl₂
  · rw [isGasBalanceUni_iff] at hBal₁ hBal₂ ⊢
    intro m t
    have hb₁ := hBal₁ m t; have hb₂ := hBal₂ m t
    rw [netPipelineOutflowUni_apply] at hb₁ hb₂
    simp only [UnidirectionalGasSchedule.add_g, UnidirectionalGasSchedule.smul_g,
      UnidirectionalGasSchedule.add_qIn, UnidirectionalGasSchedule.smul_qIn,
      UnidirectionalGasSchedule.add_qOut, UnidirectionalGasSchedule.smul_qOut,
      PowerSchedule.add_p, PowerSchedule.smul_p, netPipelineOutflowUni_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hGFPP :
        (∑ i ∈ net.gas.gfppsAtNode m, net.gas.convFactor i * (a * sp₁.p i t + b * sp₂.p i t)) =
          a * (∑ i ∈ net.gas.gfppsAtNode m, net.gas.convFactor i * sp₁.p i t) +
            b * (∑ i ∈ net.gas.gfppsAtNode m, net.gas.convFactor i * sp₂.p i t) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hGFPP,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc _ = a * ((∑ k ∈ net.gas.suppsAtNode m, sg₁.g k t) -
            (∑ i ∈ net.gas.gfppsAtNode m, net.gas.convFactor i * sp₁.p i t) -
            ((∑ e ∈ net.gas.pipelines with e.1 = m, sg₁.qIn e t) -
              ∑ e ∈ net.gas.pipelines with e.2 = m, sg₁.qOut e t)) +
          b * ((∑ k ∈ net.gas.suppsAtNode m, sg₂.g k t) -
            (∑ i ∈ net.gas.gfppsAtNode m, net.gas.convFactor i * sp₂.p i t) -
            ((∑ e ∈ net.gas.pipelines with e.1 = m, sg₂.qIn e t) -
              ∑ e ∈ net.gas.pipelines with e.2 = m, sg₂.qOut e t)) := by ring
      _ = a * (∑ d ∈ net.gas.gLoadsAtNode m, net.gas.gasDemand d t) +
          b * (∑ d ∈ net.gas.gLoadsAtNode m, net.gas.gasDemand d t) := by rw [hb₁, hb₂]
      _ = (a + b) * (∑ d ∈ net.gas.gLoadsAtNode m, net.gas.gasDemand d t) := (add_mul _ _ _).symm
      _ = ∑ d ∈ net.gas.gLoadsAtNode m, net.gas.gasDemand d t := by rw [hab, one_mul]

/-- Canonical unidirectional-to-bidirectional feasibility and cost-preservation embedding for the
approximated co-optimization models: on a one-way pipeline network under Big-$M$ dominance, every
`IsApproxUniFeasible` schedule embeds via `(sg.toBidirectional net.gas.pipelines).toTightened` into
`IsApproxBiFeasible` with identical total operational cost and identical pipeline linepack. -/
theorem IsApproxUniFeasible.toApproxBiFeasible [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint} {M : ℝ}
    {sp : PowerSchedule Bus Gen Wind T} {sg : UnidirectionalGasSchedule GNode GSupp T}
    (hOneWay : IsOneWayOrientation net.gas.pipelines)
    (hUni : IsApproxUniFeasible net ptsFwd M sp sg)
    (hqM : ∀ e ∈ net.gas.pipelines, ∀ t : Fin T, sg.q e t ≤ M)
    (hPrM : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ t : Fin T,
      (0 ≤ sg.pr e.1 t ∧ sg.pr e.1 t ≤ M) ∧ (0 ≤ sg.pr e.2 t ∧ sg.pr e.2 t ≤ M))
    (hRevM : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ pt ∈ ptsRev e, ∀ t : Fin T,
      0 ≤ weymouthTangentRHS (net.gas.weymouthConst e) pt (sg.pr e.2 t) (sg.pr e.1 t) + M) :
    IsApproxBiFeasible net ptsFwd ptsRev M sp
        (sg.toBidirectional net.gas.pipelines).toTightened ∧
      totalOperationalCost net sp
        (sg.toBidirectional net.gas.pipelines).toTightened.base.g =
        totalOperationalCost net sp sg.g ∧
      (sg.toBidirectional net.gas.pipelines).toTightened.base.h = sg.h := by
  obtain ⟨hPow, hSP, hComp, hFlow, hLP, hBal, hTight, hOut⟩ :=
    (isApproxUniFeasible_iff net ptsFwd M sp sg).mp hUni
  rw [isFlowUni_iff] at hFlow; rw [isLinepackUni_iff] at hLP
  rw [isGasBalanceUni_iff] at hBal; rw [isWeymouthOuterUni_iff] at hOut
  refine ⟨(isApproxBiFeasible_iff _ _ _ _ _ _).mpr ⟨hPow, hSP, hComp, ?_, ?_, ?_,
    toBidirectional_isEdgeLinearTightenedBi hTight hPrM, ?_⟩, rfl, rfl⟩
  · rw [BidirectionalGasSchedule.toTightened_base, isFlowSplitBi_iff]
    exact ⟨fun _ _ _ ↦ by simp, fun e he t ↦ by simp [hFlow.1 e he t, hqM e he t],
      fun _ _ _ ↦ by simp,
      fun e he t ↦ by
        simp [toBidirectional_qIn_apply, toBidirectional_qOut_apply, he, hFlow.2 e he t],
      fun e he _ ↦ by
        simp [toBidirectional_qIn_apply, toBidirectional_qOut_apply, hOneWay.swap_notMem he],
      fun e he _ t ↦ by simp [hFlow.1 e he t], fun _ _ _ ↦ Optimization.isBinary_one⟩
  · rw [BidirectionalGasSchedule.toTightened_base, isLinepackBi_iff]
    exact ⟨hLP.1, fun e he t ↦ by simp [toBidirectional_qIn_apply, toBidirectional_qOut_apply,
      he, hOneWay.swap_notMem he, hLP.2.1 e he t], hLP.2.2⟩
  · rw [BidirectionalGasSchedule.toTightened_base, isGasBalanceBi_iff]
    intro m t
    have hOutEq : netPipelineOutflowBi net.gas.pipelines (sg.toBidirectional net.gas.pipelines).qIn
          (sg.toBidirectional net.gas.pipelines).qOut m t =
        netPipelineOutflowUni net.gas.pipelines sg.qIn sg.qOut m t := by
      rw [netPipelineOutflowBi_apply, netPipelineOutflowUni_apply]
      have h1 : (∑ e ∈ net.gas.pipelines with e.1 = m,
            ((sg.toBidirectional net.gas.pipelines).qIn e t -
              (sg.toBidirectional net.gas.pipelines).qOut e.swap t)) =
          ∑ e ∈ net.gas.pipelines with e.1 = m, sg.qIn e t :=
        Finset.sum_congr rfl fun e he ↦ by
          have heZ := (Finset.mem_filter.mp he).1
          simp [toBidirectional_qIn_apply, toBidirectional_qOut_apply, heZ,
            hOneWay.swap_notMem heZ]
      have h2 : (∑ e ∈ net.gas.pipelines with e.2 = m,
            ((sg.toBidirectional net.gas.pipelines).qIn e.swap t -
              (sg.toBidirectional net.gas.pipelines).qOut e t)) =
          -∑ e ∈ net.gas.pipelines with e.2 = m, sg.qOut e t := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heZ := (Finset.mem_filter.mp he).1
        simp [toBidirectional_qIn_apply, toBidirectional_qOut_apply, heZ,
          hOneWay.swap_notMem heZ]
      rw [h1, h2, sub_eq_add_neg]
    rw [UnidirectionalGasSchedule.toBidirectional_g, hOutEq]; exact hBal m t
  · rw [BidirectionalGasSchedule.toTightened_base, isWeymouthOuterBi_iff]
    refine ⟨fun e he hGam pt hpt t ↦ ?_, fun e he hGam pt hpt t ↦ ?_⟩
    · simp only [UnidirectionalGasSchedule.toBidirectional_qPos,
        UnidirectionalGasSchedule.toBidirectional_pr, UnidirectionalGasSchedule.toBidirectional_y,
        sub_self, mul_zero, add_zero]
      exact hOut e he hGam pt hpt t
    · simp only [UnidirectionalGasSchedule.toBidirectional_qNeg, Pi.zero_apply,
        UnidirectionalGasSchedule.toBidirectional_pr, UnidirectionalGasSchedule.toBidirectional_y,
        mul_one]
      exact hRevM e he hGam pt hpt t

/-- Set of total operational costs achieved by feasible schedules of the approximated unidirectional
power-gas linear program. -/
def approxUniCostSet [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T),
    IsApproxUniFeasible net pts M sp sg ∧ totalOperationalCost net sp sg.g = v}
lemma approxUniCostSet_def [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ) :
    approxUniCostSet net pts M =
      {v : ℝ | ∃ (sp : PowerSchedule Bus Gen Wind T)
        (sg : UnidirectionalGasSchedule GNode GSupp T),
        IsApproxUniFeasible net pts M sp sg ∧ totalOperationalCost net sp sg.g = v} := rfl
@[simp, grind =] lemma mem_approxUniCostSet_iff [DecidableEq Bus] [DecidableEq GNode]
    [Fintype GSupp] (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ) (v : ℝ) :
    v ∈ approxUniCostSet net pts M ↔
      ∃ (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T),
        IsApproxUniFeasible net pts M sp sg ∧ totalOperationalCost net sp sg.g = v := Iff.rfl

/-- Set of total operational costs achieved by feasible schedules of the approximated bidirectional
power-gas mixed-integer linear program. -/
def approxBiCostSet [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T),
    IsApproxBiFeasible net ptsFwd ptsRev M sp ts ∧ totalOperationalCost net sp ts.base.g = v}
lemma approxBiCostSet_def [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ) :
    approxBiCostSet net ptsFwd ptsRev M =
      {v : ℝ | ∃ (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T),
        IsApproxBiFeasible net ptsFwd ptsRev M sp ts ∧
          totalOperationalCost net sp ts.base.g = v} := rfl
@[simp, grind =] lemma mem_approxBiCostSet_iff [DecidableEq Bus] [DecidableEq GNode]
    [Fintype GSupp] (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ) (v : ℝ) :
    v ∈ approxBiCostSet net ptsFwd ptsRev M ↔
      ∃ (sp : PowerSchedule Bus Gen Wind T) (ts : TightenedBiSchedule GNode GSupp T),
        IsApproxBiFeasible net ptsFwd ptsRev M sp ts ∧
          totalOperationalCost net sp ts.base.g = v := Iff.rfl

private lemma totalOperationalCost_nonneg_of_bounds [DecidableEq Bus] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {sp : PowerSchedule Bus Gen Wind T} {g : GSupp → Fin T → ℝ} {pr : GNode → Fin T → ℝ}
    (hCostGen : ∀ i ∈ net.power.nonGFPP, 0 ≤ net.power.costGen i)
    (hCostSupp : ∀ k : GSupp, 0 ≤ net.gas.costSupp k)
    (hPow : IsPowerFeasible net.power sp) (hSP : IsSupplyPressureBounded net.gas g pr) :
    0 ≤ totalOperationalCost net sp g := by
  rw [isPowerFeasible_iff] at hPow; rw [isSupplyPressureBounded_iff] at hSP
  rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hCostGen i hi) (hPow.1 i t).1)
    (Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCostSupp k) (hSP.1 k t).1)

/-- Under nonnegative marginal non-GFPP generation costs and nonnegative gas supply costs,
`approxUniCostSet` is bounded below by `0`. -/
theorem approxUniCostSet_bddBelow [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    (pts : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (hCostGen : ∀ i ∈ net.power.nonGFPP, 0 ≤ net.power.costGen i)
    (hCostSupp : ∀ k : GSupp, 0 ≤ net.gas.costSupp k) :
    BddBelow (approxUniCostSet net pts M) :=
  ⟨0, fun _ ⟨sp, sg, hFeas, hEq⟩ ↦
    hEq ▸ totalOperationalCost_nonneg_of_bounds hCostGen hCostSupp
      ((isApproxUniFeasible_iff net pts M sp sg).mp hFeas).1
      ((isApproxUniFeasible_iff net pts M sp sg).mp hFeas).2.1⟩

/-- Under nonnegative marginal non-GFPP generation costs and nonnegative gas supply costs,
`approxBiCostSet` is bounded below by `0`. -/
theorem approxBiCostSet_bddBelow [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint) (M : ℝ)
    (hCostGen : ∀ i ∈ net.power.nonGFPP, 0 ≤ net.power.costGen i)
    (hCostSupp : ∀ k : GSupp, 0 ≤ net.gas.costSupp k) :
    BddBelow (approxBiCostSet net ptsFwd ptsRev M) :=
  ⟨0, fun _ ⟨sp, ts, hFeas, hEq⟩ ↦
    hEq ▸ totalOperationalCost_nonneg_of_bounds hCostGen hCostSupp
      ((isApproxBiFeasible_iff net ptsFwd ptsRev M sp ts).mp hFeas).1
      ((isApproxBiFeasible_iff net ptsFwd ptsRev M sp ts).mp hFeas).2.1⟩

private lemma tangent_slopes_nonneg {K : ℝ} {pt : PressurePoint} (hK : 0 ≤ K)
    (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc) :
    0 ≤ K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) ∧
      0 ≤ K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by
  have hSqrt : 0 ≤ Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_nonneg _
  exact ⟨div_nonneg (mul_nonneg hK (hDst.trans hLt.le)) hSqrt,
    div_nonneg (mul_nonneg hK hDst) hSqrt⟩

/-- On any passive pipeline equipped with a valid forward Taylor linearization point `pt ∈ ptsFwd e`
whose upstream slope times `prMax e.1` is at most `M`, every `IsApproxUniFeasible` schedule
automatically satisfies the flow Big-$M$ bound `sg.q e t ≤ M`. -/
theorem approxUniFeasible_q_le_of_tangent [DecidableEq Bus] [DecidableEq GNode]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {ptsFwd : GNode × GNode → Finset PressurePoint} {M : ℝ}
    {sp : PowerSchedule Bus Gen Wind T} {sg : UnidirectionalGasSchedule GNode GSupp T}
    (hUni : IsApproxUniFeasible net ptsFwd M sp sg)
    {e : GNode × GNode} (he : e ∈ net.gas.pipelines) (hGam : net.gas.gamma e = 1)
    (hK : 0 ≤ net.gas.weymouthConst e) (hPrMin2 : 0 ≤ net.gas.prMin e.2)
    {pt : PressurePoint} (hpt : pt ∈ ptsFwd e) (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc)
    (hMFwd : (net.gas.weymouthConst e * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
      net.gas.prMax e.1 ≤ M)
    (t : Fin T) : sg.q e t ≤ M := by
  have hSP := (isSupplyPressureBounded_iff net.gas sg.g sg.pr).mp
    ((isApproxUniFeasible_iff net ptsFwd M sp sg).mp hUni).2.1
  have hOut := (isWeymouthOuterUni_iff net.gas ptsFwd sg).mp
    ((isApproxUniFeasible_iff net ptsFwd M sp sg).mp hUni).2.2.2.2.2.2.2 e he hGam pt hpt t
  obtain ⟨hCSrc, hCDst⟩ := tangent_slopes_nonneg hK hDst hLt
  have hU := (mul_le_mul_of_nonneg_left (hSP.2 e.1 t).2 hCSrc).trans hMFwd
  have hL := mul_nonneg hCDst (hPrMin2.trans (hSP.2 e.2 t).1)
  rw [weymouthTangentRHS_apply] at hOut; linarith

/-- Optimal operational cost dominance of the approximated bidirectional MILP over the approximated
unidirectional LP: when `approxUniCostSet` is nonempty, generation and gas supply unit costs are
nonnegative, and Big-$M$ dominates `[0, prMax]`, reverse tangent slopes, and unidirectional pipeline
flows, the bidirectional MILP is feasible and its optimal operational cost never exceeds that of the
unidirectional LP. -/
theorem sInf_approxBiCostSet_le_sInf_approxUniCostSet
    [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint} {M : ℝ}
    (hOneWay : IsOneWayOrientation net.gas.pipelines)
    (hCostGen : ∀ i ∈ net.power.nonGFPP, 0 ≤ net.power.costGen i)
    (hCostSupp : ∀ k : GSupp, 0 ≤ net.gas.costSupp k)
    (hNonempty : (approxUniCostSet net ptsFwd M).Nonempty)
    (hPrMin : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 →
      0 ≤ net.gas.prMin e.1 ∧ 0 ≤ net.gas.prMin e.2)
    (hPrMax : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 →
      net.gas.prMax e.1 ≤ M ∧ net.gas.prMax e.2 ≤ M)
    (hK : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → 0 ≤ net.gas.weymouthConst e)
    (hPtsRev : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ pt ∈ ptsRev e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hMRev : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ pt ∈ ptsRev e,
      (net.gas.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.gas.prMax e.1 ≤ M)
    (hqM : ∀ sp sg, IsApproxUniFeasible net ptsFwd M sp sg →
      ∀ e ∈ net.gas.pipelines, ∀ t : Fin T, sg.q e t ≤ M) :
    (approxBiCostSet net ptsFwd ptsRev M).Nonempty ∧
      sInf (approxBiCostSet net ptsFwd ptsRev M) ≤ sInf (approxUniCostSet net ptsFwd M) := by
  have hEmbed : ∀ {v : ℝ}, v ∈ approxUniCostSet net ptsFwd M →
      v ∈ approxBiCostSet net ptsFwd ptsRev M := by
    rintro v ⟨sp, sg, hUni, rfl⟩
    have hSP := (isSupplyPressureBounded_iff net.gas sg.g sg.pr).mp
      ((isApproxUniFeasible_iff net ptsFwd M sp sg).mp hUni).2.1
    have hPrM : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ t : Fin T,
        (0 ≤ sg.pr e.1 t ∧ sg.pr e.1 t ≤ M) ∧ (0 ≤ sg.pr e.2 t ∧ sg.pr e.2 t ≤ M) := by
      intro e he hGam t
      obtain ⟨hm1, hm2⟩ := hPrMin e he hGam; obtain ⟨hM1, hM2⟩ := hPrMax e he hGam
      exact ⟨⟨hm1.trans (hSP.2 e.1 t).1, (hSP.2 e.1 t).2.trans hM1⟩,
        ⟨hm2.trans (hSP.2 e.2 t).1, (hSP.2 e.2 t).2.trans hM2⟩⟩
    have hRevBound : ∀ e ∈ net.gas.pipelines, net.gas.gamma e = 1 → ∀ pt ∈ ptsRev e, ∀ t : Fin T,
        0 ≤ weymouthTangentRHS (net.gas.weymouthConst e) pt (sg.pr e.2 t) (sg.pr e.1 t) + M := by
      intro e he hGam pt hpt t
      obtain ⟨hDst, hLt⟩ := hPtsRev e he hGam pt hpt
      obtain ⟨hCSrc, hCDst⟩ := tangent_slopes_nonneg (hK e he hGam) hDst hLt
      have hT1 := mul_nonneg hCSrc ((hPrMin e he hGam).2.trans (hSP.2 e.2 t).1)
      have hT2 := (mul_le_mul_of_nonneg_left (hSP.2 e.1 t).2 hCDst).trans (hMRev e he hGam pt hpt)
      rw [weymouthTangentRHS_apply]; linarith
    obtain ⟨hBi, hCost, _⟩ := hUni.toApproxBiFeasible hOneWay (hqM sp sg hUni) hPrM hRevBound
    exact ⟨sp, (sg.toBidirectional net.gas.pipelines).toTightened, hBi, hCost⟩
  have hBdd := approxBiCostSet_bddBelow ptsFwd ptsRev M hCostGen hCostSupp
  refine ⟨let ⟨v₀, hv₀⟩ := hNonempty; ⟨v₀, hEmbed hv₀⟩,
    le_csInf hNonempty fun v hv ↦ csInf_le hBdd (hEmbed hv)⟩

/-- Master steady-state Weymouth flow-direction consistency for the integrated approximated
bidirectional MILP: for any feasible `(sp, ts)` with `0 < M`, positive Weymouth constant, and
nonnegative minimum pressures on a passive pipeline `e`, positive scheduled gas flow implies
strictly positive recalculated Weymouth flow, negative scheduled gas flow implies strictly negative
recalculated Weymouth flow, and equal endpoint pressures imply both scheduled and recalculated flows
vanish. -/
theorem approxBi_weymouthFlow_direction_consistent [DecidableEq Bus] [DecidableEq GNode]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint} {M : ℝ}
    {sp : PowerSchedule Bus Gen Wind T} {ts : TightenedBiSchedule GNode GSupp T}
    (hFeas : IsApproxBiFeasible net ptsFwd ptsRev M sp ts) (hM : 0 < M)
    {e : GNode × GNode} (he : e ∈ net.gas.pipelines) (hGam : net.gas.gamma e = 1)
    (hK : 0 < net.gas.weymouthConst e)
    (hPrMin1 : 0 ≤ net.gas.prMin e.1) (hPrMin2 : 0 ≤ net.gas.prMin e.2) (t : Fin T) :
    (0 < ts.base.q e t →
        0 < weymouthFlow (net.gas.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t)) ∧
      (ts.base.q e t < 0 →
        weymouthFlow (net.gas.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) < 0) ∧
      (ts.base.pr e.1 t = ts.base.pr e.2 t →
        ts.base.q e t = 0 ∧
          weymouthFlow (net.gas.weymouthConst e) (ts.base.pr e.1 t) (ts.base.pr e.2 t) = 0) := by
  obtain ⟨_, hSP, _, hSplit, _, _, hEdge, _⟩ :=
    (isApproxBiFeasible_iff net ptsFwd ptsRev M sp ts).mp hFeas
  rw [isSupplyPressureBounded_iff] at hSP
  obtain ⟨hPos, hNeg, hEq, _⟩ := tightenedBi_flow_direction_consistent hSplit hEdge he hGam hM hK
    (hPrMin1.trans (hSP.2 e.1 t).1) (hPrMin2.trans (hSP.2 e.2 t).1)
  exact ⟨hPos, hNeg, hEq⟩

/-! #### Concrete Coupled Power-Gas Network Witnessing Strict Flexibility Cost Savings -/

/-- Coupled two-bus DC power and two-node passive natural gas co-optimization network: bus `0` hosts
an expensive non-GFPP generator (`0`, marginal cost `10`), bus `1` has electricity demand `4` and a
GFPP (`1`, `convFactor = 1`) withdrawing fuel at gas node `0`, and gas supplier (`costSupp = 1`) is
located at gas node `1` across one-way passive pipeline `(0, 1)`. -/
def coupledFlexNetwork : IntegratedNetwork (Fin 2) (Fin 2) Empty Unit (Fin 2) Unit Empty 1 :=
  ⟨⟨{0}, {(0, 1), (1, 0)}, fun n ↦ if n = 0 then {0} else {1}, fun _ ↦ ∅,
      fun n ↦ if n = 1 then {()} else ∅, fun n ↦ n = 0, fun i ↦ if i = 0 then 10 else 0,
      fun _ ↦ 10, Empty.elim, fun _ ↦ 4, fun _ ↦ 10, fun _ _ ↦ 4⟩,
    ⟨{(0, 1)}, fun m ↦ if m = 1 then {()} else ∅, fun m ↦ if m = 0 then {1} else ∅, fun _ ↦ ∅,
      fun _ ↦ 1, fun _ ↦ 10, fun _ ↦ 1, fun _ ↦ 6, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4,
      fun _ ↦ 1, Empty.elim⟩⟩

private lemma sqrt_sixteen_val : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Strict operational cost reduction from modeling gas flow directions as state variables: on
`coupledFlexNetwork` with Taylor point `⟨5, 3⟩` and `M = 10`, both `approxUniCostSet` and
`approxBiCostSet` are nonempty, the optimal unidirectional LP cost equals `40`, and the optimal
bidirectional MILP cost equals `4 < 40`. -/
theorem coupledFlexNetwork_sInf_bi_lt_uni :
    let pts : Fin 2 × Fin 2 → Finset PressurePoint := fun _ ↦ {⟨5, 3⟩}
    (approxUniCostSet coupledFlexNetwork pts 10).Nonempty ∧
      (approxBiCostSet coupledFlexNetwork pts pts 10).Nonempty ∧
      sInf (approxUniCostSet coupledFlexNetwork pts 10) = 40 ∧
      sInf (approxBiCostSet coupledFlexNetwork pts pts 10) = 4 ∧
      sInf (approxBiCostSet coupledFlexNetwork pts pts 10) <
        sInf (approxUniCostSet coupledFlexNetwork pts 10) := by
  intro pts
  have hPi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  let spU : PowerSchedule (Fin 2) (Fin 2) Empty 1 :=
    ⟨fun i _ ↦ if i = 0 then 4 else 0, Empty.elim, fun n _ ↦ if n = 0 then 0 else -1,
      fun e _ ↦ if e = (0, 1) then 4 else if e = (1, 0) then -4 else 0⟩
  let sgU : UnidirectionalGasSchedule (Fin 2) Unit 1 :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 4, fun _ _ ↦ 4, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  let spB : PowerSchedule (Fin 2) (Fin 2) Empty 1 :=
    ⟨fun i _ ↦ if i = 1 then 4 else 0, Empty.elim, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  let sbB : BidirectionalGasSchedule (Fin 2) Unit 1 :=
    ⟨fun _ _ ↦ 4, fun m _ ↦ if m = 0 then 3 else 5, fun _ _ ↦ 4, fun _ _ ↦ -4, fun _ _ ↦ 0,
      fun _ _ ↦ 4, fun e _ ↦ if e = (1, 0) then 4 else 0, fun e _ ↦ if e = (1, 0) then 4 else 0,
      fun _ _ ↦ 0⟩
  have hUniFeas : IsApproxUniFeasible coupledFlexNetwork pts 10 spU sgU := by
    rw [isApproxUniFeasible_iff]
    refine ⟨(isPowerFeasible_iff _ _).mpr ⟨fun i t ↦ by
          fin_cases i <;> fin_cases t <;> norm_num [coupledFlexNetwork, spU],
        fun j ↦ j.elim,
        fun e he t ↦ by
          fin_cases t; rcases Finset.mem_insert.mp he with rfl | he'
          · norm_num [coupledFlexNetwork, spU]
          · rw [Finset.mem_singleton.mp he']; norm_num [coupledFlexNetwork, spU],
        fun e he t ↦ by
          fin_cases t; rcases Finset.mem_insert.mp he with rfl | he'
          · norm_num [coupledFlexNetwork, spU]
          · rw [Finset.mem_singleton.mp he']; norm_num [coupledFlexNetwork, spU],
        fun _ _ ↦ by dsimp only [spU]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
        fun n hn _ ↦ by have hn0 : n = 0 := hn; subst hn0; simp [spU],
        fun n t ↦ by
          fin_cases n <;> fin_cases t <;>
            simp [coupledFlexNetwork, spU, Finset.filter_insert, Finset.filter_singleton]⟩,
      (isSupplyPressureBounded_iff _ _ _).mpr ⟨fun _ _ ↦ by norm_num [coupledFlexNetwork, sgU],
        fun _ _ ↦ by norm_num [coupledFlexNetwork, sgU]⟩,
      (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim,
      (isFlowUni_iff _ _).mpr ⟨fun _ _ _ ↦ by norm_num [sgU], fun _ _ _ ↦ by norm_num [sgU]⟩,
      (isLinepackUni_iff _ _).mpr ⟨fun _ _ _ ↦ by norm_num [coupledFlexNetwork, sgU],
        fun e he t ↦ by
          rw [Finset.mem_singleton.mp he]; fin_cases t
          rw [prevLinepack_zero _ _ _ Nat.one_pos]; norm_num [coupledFlexNetwork, sgU],
        fun _ _ _ ↦ by norm_num [coupledFlexNetwork, sgU]⟩,
      (isGasBalanceUni_iff _ _ _).mpr fun m t ↦ by
        fin_cases m <;> fin_cases t <;>
          simp [netPipelineOutflowUni_apply, coupledFlexNetwork, spU, sgU,
            Finset.filter_singleton],
      (isTightenedUni_iff _ _ _).mpr ⟨fun _ _ _ _ ↦ by norm_num [sgU],
        fun _ _ _ _ ↦ by norm_num [sgU]⟩,
      (isWeymouthOuterUni_iff _ _ _).mpr fun e he _ pt hpt t ↦ by
        rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hpt]; fin_cases t
        norm_num [weymouthTangentRHS_apply, coupledFlexNetwork, sgU, sqrt_sixteen_val]⟩
  have hBiFeas : IsApproxBiFeasible coupledFlexNetwork pts pts 10 spB sbB.toTightened := by
    have hSplit : IsFlowSplitBi coupledFlexNetwork.gas 10 sbB := by
      rw [isFlowSplitBi_iff]
      exact ⟨fun _ _ _ ↦ by norm_num [sbB], fun _ _ _ ↦ by norm_num [sbB],
        fun _ _ _ ↦ by norm_num [sbB],
        fun e he t ↦ by rw [Finset.mem_singleton.mp he]; fin_cases t; simp [sbB],
        fun e he t ↦ by rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [sbB],
        fun _ _ hGam ↦ (hGam rfl).elim, fun _ _ _ ↦ Optimization.isBinary_zero⟩
    rw [isApproxBiFeasible_iff]
    refine ⟨(isPowerFeasible_iff _ _).mpr ⟨fun i t ↦ by
          fin_cases i <;> fin_cases t <;> norm_num [coupledFlexNetwork, spB],
        fun j ↦ j.elim, fun _ _ _ ↦ by norm_num [coupledFlexNetwork, spB],
        fun _ _ _ ↦ by norm_num [coupledFlexNetwork, spB],
        fun _ _ ↦ by dsimp only [spB]; exact ⟨by linarith, by linarith⟩,
        fun _ _ _ ↦ rfl, fun n t ↦ by
          fin_cases n <;> fin_cases t <;>
            simp [coupledFlexNetwork, spB, Finset.filter_insert, Finset.filter_singleton]⟩,
      (isSupplyPressureBounded_iff _ _ _).mpr ⟨fun _ _ ↦ by norm_num [coupledFlexNetwork, sbB],
        fun m _ ↦ by fin_cases m <;> norm_num [coupledFlexNetwork, sbB]⟩,
      (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim, hSplit,
      (isLinepackBi_iff _ _).mpr ⟨fun e he t ↦ by
          rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [coupledFlexNetwork, sbB],
        fun e he t ↦ by
          rw [Finset.mem_singleton.mp he]; fin_cases t
          rw [prevLinepack_zero _ _ _ Nat.one_pos]; norm_num [coupledFlexNetwork, sbB],
        fun _ _ _ ↦ by norm_num [coupledFlexNetwork, sbB]⟩,
      (isGasBalanceBi_iff _ _ _).mpr fun m t ↦ by
        fin_cases m <;> fin_cases t <;>
          simp [netPipelineOutflowBi_apply, coupledFlexNetwork, spB, sbB,
            Finset.filter_singleton],
      (isEdgeLinearTightenedBi_toTightened_iff hSplit (fun e he _ t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [sbB])).mpr
        ((isBilinearTightenedBi_iff _ _ _).mpr fun e he _ t ↦ by
          rw [Finset.mem_singleton.mp he]; fin_cases t; rw [isBilinearTightenedEdge_iff]
          norm_num [sbB]),
      (isWeymouthOuterBi_iff _ _ _ _ _).mpr ⟨fun e he _ pt hpt t ↦ by
          rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hpt]; fin_cases t
          norm_num [weymouthTangentRHS_apply, coupledFlexNetwork, sbB, sqrt_sixteen_val],
        fun e he _ pt hpt t ↦ by
          rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hpt]; fin_cases t
          norm_num [weymouthTangentRHS_apply, coupledFlexNetwork, sbB, sqrt_sixteen_val]⟩⟩
  have hMemUni : (40 : ℝ) ∈ approxUniCostSet coupledFlexNetwork pts 10 :=
    ⟨spU, sgU, hUniFeas, by
      rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
      simp [coupledFlexNetwork, spU, sgU]; norm_num⟩
  have hMemBi : (4 : ℝ) ∈ approxBiCostSet coupledFlexNetwork pts pts 10 :=
    ⟨spB, sbB.toTightened, hBiFeas, by
      rw [BidirectionalGasSchedule.toTightened_base, totalOperationalCost_apply, powerCost_apply,
        gasSupplyCost_apply]
      simp [coupledFlexNetwork, spB, sbB]⟩
  have hLowerUni : ∀ v ∈ approxUniCostSet coupledFlexNetwork pts 10, 40 ≤ v := by
    rintro v ⟨sp, sg, hFeas, rfl⟩
    obtain ⟨hPow, hSP, _, hFlow, hLP, hBal, _, _⟩ :=
      (isApproxUniFeasible_iff _ _ _ _ _).mp hFeas
    have hSumP := sum_bus_power_balance hPow
      (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 0
    simp only [Fin.sum_univ_two, coupledFlexNetwork, Fin.isValue, ↓reduceIte, one_ne_zero,
      zero_ne_one, Finset.sum_singleton, Finset.sum_empty, add_zero] at hSumP
    rw [isPowerFeasible_iff] at hPow; rw [isSupplyPressureBounded_iff] at hSP
    rw [isFlowUni_iff] at hFlow; rw [isLinepackUni_iff] at hLP; rw [isGasBalanceUni_iff] at hBal
    have hp10 : 0 ≤ sp.p 1 0 := (hPow.1 1 0).1
    have hq0 : 0 ≤ sg.q (0, 1) 0 := hFlow.1 (0, 1) (by decide) 0
    have hqAvg : sg.q (0, 1) 0 = (sg.qIn (0, 1) 0 + sg.qOut (0, 1) 0) / 2 :=
      hFlow.2 (0, 1) (by decide) 0
    have hDyn := hLP.2.1 (0, 1) (by decide) ⟨0, Nat.one_pos⟩
    rw [prevLinepack_zero _ _ _ Nat.one_pos] at hDyn
    change sg.h (0, 1) 0 = 4 + sg.qIn (0, 1) 0 - sg.qOut (0, 1) 0 at hDyn
    have hTerm : 4 ≤ sg.h (0, 1) 0 := hLP.2.2 (0, 1) (by decide) Nat.one_pos
    have hBal0 := hBal 0 0
    have hF1 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.1 = 0) {(0, 1)} = {(0, 1)} := by decide
    have hF2 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.2 = 0) {(0, 1)} = ∅ := by decide
    simp only [netPipelineOutflowUni_apply, coupledFlexNetwork, hF1, hF2, Fin.isValue, zero_ne_one,
      ↓reduceIte, Finset.sum_empty, Finset.sum_singleton, one_mul, sub_zero, zero_sub] at hBal0
    have hp0Val : sp.p 0 0 = 4 := by linarith
    have hg0 : 0 ≤ sg.g () 0 := (hSP.1 () 0).1
    rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, PUnit.default_eq_unit, Fin.isValue,
      Finset.sum_singleton, coupledFlexNetwork, ↓reduceIte, hp0Val, one_mul]
    linarith
  have hLowerBi : ∀ v ∈ approxBiCostSet coupledFlexNetwork pts pts 10, 4 ≤ v := by
    rintro v ⟨sp, ts, hFeas, rfl⟩
    obtain ⟨hPow, _, _, _, hLP, hBal, _, _⟩ :=
      (isApproxBiFeasible_iff _ _ _ _ _ _).mp hFeas
    have hSumP := sum_bus_power_balance hPow
      (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 0
    simp only [Fin.sum_univ_two, coupledFlexNetwork, Fin.isValue, ↓reduceIte, one_ne_zero,
      zero_ne_one, Finset.sum_singleton, Finset.sum_empty, add_zero] at hSumP
    have hSumG := sum_node_gasBalanceBi hBal hLP 0
    have hPrev0 : prevLinepack (fun _ : Fin 2 × Fin 2 ↦ (4 : ℝ)) ts.base.h (0, 1) 0 = 4 :=
      prevLinepack_zero _ _ _ Nat.one_pos
    simp only [Fin.sum_univ_two, coupledFlexNetwork, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, Finset.sum_empty, Finset.sum_singleton, one_mul, sub_zero, zero_sub,
      hPrev0] at hSumG
    rw [isPowerFeasible_iff] at hPow; rw [isLinepackBi_iff] at hLP
    have hp00 : 0 ≤ sp.p 0 0 := (hPow.1 0 0).1
    have hTerm : 4 ≤ ts.base.h (0, 1) 0 := hLP.2.2 (0, 1) (by decide) Nat.one_pos
    rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, PUnit.default_eq_unit, Fin.isValue,
      Finset.sum_singleton, coupledFlexNetwork, ↓reduceIte, one_mul]
    linarith
  have hEqUni : sInf (approxUniCostSet coupledFlexNetwork pts 10) = 40 :=
    le_antisymm (csInf_le ⟨40, hLowerUni⟩ hMemUni) (le_csInf ⟨40, hMemUni⟩ hLowerUni)
  have hEqBi : sInf (approxBiCostSet coupledFlexNetwork pts pts 10) = 4 :=
    le_antisymm (csInf_le ⟨4, hLowerBi⟩ hMemBi) (le_csInf ⟨4, hMemBi⟩ hLowerBi)
  exact ⟨⟨40, hMemUni⟩, ⟨4, hMemBi⟩, hEqUni, hEqBi, by linarith⟩

end IntegratedApproximatedModels

/-! ### 2. Two-Stage Rolling-Horizon Decomposition -/

section RollingHorizonDecomposition
variable {Bus Gen Wind ELoad GNode GSupp GLoad : Type*} {T₁ T₂ : ℕ}

/-- Temporal concatenation of two finite-horizon trajectories `f₁ : Fin T₁ → α` and
`f₂ : Fin T₂ → α` across the combined horizon `Fin (T₁ + T₂)`. -/
def concatHorizon {α : Type*} (f₁ : Fin T₁ → α) (f₂ : Fin T₂ → α) (t : Fin (T₁ + T₂)) : α :=
  if ht : t.1 < T₁ then f₁ ⟨t.1, ht⟩ else f₂ ⟨t.1 - T₁, by omega⟩
lemma concatHorizon_def {α : Type*} (f₁ : Fin T₁ → α) (f₂ : Fin T₂ → α) (t : Fin (T₁ + T₂)) :
    concatHorizon f₁ f₂ t =
      (if ht : t.1 < T₁ then f₁ ⟨t.1, ht⟩ else f₂ ⟨t.1 - T₁, by omega⟩) := rfl
@[simp, grind =] lemma concatHorizon_left {α : Type*} (f₁ : Fin T₁ → α) (f₂ : Fin T₂ → α)
    (t : Fin T₁) : concatHorizon f₁ f₂ (Fin.castAdd T₂ t) = f₁ t := by
  rw [concatHorizon_def]; split_ifs with ht <;> [rfl; exact absurd t.2 ht]
@[simp, grind =] lemma concatHorizon_right {α : Type*} (f₁ : Fin T₁ → α) (f₂ : Fin T₂ → α)
    (t : Fin T₂) : concatHorizon f₁ f₂ (Fin.natAdd T₁ t) = f₂ t := by
  rw [concatHorizon_def]; split_ifs with ht
  · simp only [Fin.val_natAdd] at ht; omega
  · congr 1; ext; simp

private lemma fin_add_cases {P : Fin (T₁ + T₂) → Prop}
    (h₁ : ∀ t₁ : Fin T₁, P (Fin.castAdd T₂ t₁))
    (h₂ : ∀ t₂ : Fin T₂, P (Fin.natAdd T₁ t₂)) (t : Fin (T₁ + T₂)) : P t := by
  by_cases ht : t.1 < T₁
  · exact (Fin.ext rfl : t = Fin.castAdd T₂ ⟨t.1, ht⟩) ▸ h₁ ⟨t.1, ht⟩
  · have hEq : t = Fin.natAdd T₁ ⟨t.1 - T₁, by omega⟩ := by ext; simp; omega
    exact hEq ▸ h₂ ⟨t.1 - T₁, by omega⟩

/-- Two-stage horizon concatenation of DC power schedules across `T₁ + T₂`. -/
def PowerSchedule.concat (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) : PowerSchedule Bus Gen Wind (T₁ + T₂) :=
  ⟨fun i ↦ concatHorizon (sp₁.p i) (sp₂.p i), fun j ↦ concatHorizon (sp₁.w j) (sp₂.w j),
    fun n ↦ concatHorizon (sp₁.theta n) (sp₂.theta n),
    fun e ↦ concatHorizon (sp₁.f e) (sp₂.f e)⟩
lemma PowerSchedule.concat_def (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) :
    sp₁.concat sp₂ = ⟨fun i ↦ concatHorizon (sp₁.p i) (sp₂.p i),
      fun j ↦ concatHorizon (sp₁.w j) (sp₂.w j),
      fun n ↦ concatHorizon (sp₁.theta n) (sp₂.theta n),
      fun e ↦ concatHorizon (sp₁.f e) (sp₂.f e)⟩ := rfl
@[simp, grind =] lemma PowerSchedule.concat_p (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) :
    (sp₁.concat sp₂).p = fun i ↦ concatHorizon (sp₁.p i) (sp₂.p i) := rfl
@[simp, grind =] lemma PowerSchedule.concat_w (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) :
    (sp₁.concat sp₂).w = fun j ↦ concatHorizon (sp₁.w j) (sp₂.w j) := rfl
@[simp, grind =] lemma PowerSchedule.concat_theta (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) :
    (sp₁.concat sp₂).theta = fun n ↦ concatHorizon (sp₁.theta n) (sp₂.theta n) := rfl
@[simp, grind =] lemma PowerSchedule.concat_f (sp₁ : PowerSchedule Bus Gen Wind T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) :
    (sp₁.concat sp₂).f = fun e ↦ concatHorizon (sp₁.f e) (sp₂.f e) := rfl

/-- Two-stage horizon concatenation of primal bidirectional gas schedules across `T₁ + T₂`. -/
def BidirectionalGasSchedule.concat (s₁ : BidirectionalGasSchedule GNode GSupp T₁)
    (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    BidirectionalGasSchedule GNode GSupp (T₁ + T₂) :=
  ⟨fun k ↦ concatHorizon (s₁.g k) (s₂.g k), fun m ↦ concatHorizon (s₁.pr m) (s₂.pr m),
    fun e ↦ concatHorizon (s₁.h e) (s₂.h e), fun e ↦ concatHorizon (s₁.q e) (s₂.q e),
    fun e ↦ concatHorizon (s₁.qPos e) (s₂.qPos e), fun e ↦ concatHorizon (s₁.qNeg e) (s₂.qNeg e),
    fun e ↦ concatHorizon (s₁.qIn e) (s₂.qIn e), fun e ↦ concatHorizon (s₁.qOut e) (s₂.qOut e),
    fun e ↦ concatHorizon (s₁.y e) (s₂.y e)⟩
lemma BidirectionalGasSchedule.concat_def (s₁ : BidirectionalGasSchedule GNode GSupp T₁)
    (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    s₁.concat s₂ = ⟨fun k ↦ concatHorizon (s₁.g k) (s₂.g k),
      fun m ↦ concatHorizon (s₁.pr m) (s₂.pr m), fun e ↦ concatHorizon (s₁.h e) (s₂.h e),
      fun e ↦ concatHorizon (s₁.q e) (s₂.q e), fun e ↦ concatHorizon (s₁.qPos e) (s₂.qPos e),
      fun e ↦ concatHorizon (s₁.qNeg e) (s₂.qNeg e), fun e ↦ concatHorizon (s₁.qIn e) (s₂.qIn e),
      fun e ↦ concatHorizon (s₁.qOut e) (s₂.qOut e),
      fun e ↦ concatHorizon (s₁.y e) (s₂.y e)⟩ := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_g
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).g = fun k ↦ concatHorizon (s₁.g k) (s₂.g k) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_pr
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).pr = fun m ↦ concatHorizon (s₁.pr m) (s₂.pr m) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_h
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).h = fun e ↦ concatHorizon (s₁.h e) (s₂.h e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_q
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).q = fun e ↦ concatHorizon (s₁.q e) (s₂.q e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_qPos
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).qPos = fun e ↦ concatHorizon (s₁.qPos e) (s₂.qPos e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_qNeg
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).qNeg = fun e ↦ concatHorizon (s₁.qNeg e) (s₂.qNeg e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_qIn
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).qIn = fun e ↦ concatHorizon (s₁.qIn e) (s₂.qIn e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_qOut
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).qOut = fun e ↦ concatHorizon (s₁.qOut e) (s₂.qOut e) := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.concat_y
    (s₁ : BidirectionalGasSchedule GNode GSupp T₁) (s₂ : BidirectionalGasSchedule GNode GSupp T₂) :
    (s₁.concat s₂).y = fun e ↦ concatHorizon (s₁.y e) (s₂.y e) := rfl

/-- Two-stage horizon concatenation of extended `TightenedBiSchedule`s across `T₁ + T₂`. -/
def TightenedBiSchedule.concat (ts₁ : TightenedBiSchedule GNode GSupp T₁)
    (ts₂ : TightenedBiSchedule GNode GSupp T₂) : TightenedBiSchedule GNode GSupp (T₁ + T₂) :=
  ⟨ts₁.base.concat ts₂.base, fun e ↦ concatHorizon (ts₁.phiSrc e) (ts₂.phiSrc e),
    fun e ↦ concatHorizon (ts₁.phiDst e) (ts₂.phiDst e)⟩
lemma TightenedBiSchedule.concat_def (ts₁ : TightenedBiSchedule GNode GSupp T₁)
    (ts₂ : TightenedBiSchedule GNode GSupp T₂) :
    ts₁.concat ts₂ = ⟨ts₁.base.concat ts₂.base,
      fun e ↦ concatHorizon (ts₁.phiSrc e) (ts₂.phiSrc e),
      fun e ↦ concatHorizon (ts₁.phiDst e) (ts₂.phiDst e)⟩ := rfl
@[simp, grind =] lemma TightenedBiSchedule.concat_base
    (ts₁ : TightenedBiSchedule GNode GSupp T₁) (ts₂ : TightenedBiSchedule GNode GSupp T₂) :
    (ts₁.concat ts₂).base = ts₁.base.concat ts₂.base := rfl
@[simp, grind =] lemma TightenedBiSchedule.concat_phiSrc
    (ts₁ : TightenedBiSchedule GNode GSupp T₁) (ts₂ : TightenedBiSchedule GNode GSupp T₂) :
    (ts₁.concat ts₂).phiSrc = fun e ↦ concatHorizon (ts₁.phiSrc e) (ts₂.phiSrc e) := rfl
@[simp, grind =] lemma TightenedBiSchedule.concat_phiDst
    (ts₁ : TightenedBiSchedule GNode GSupp T₁) (ts₂ : TightenedBiSchedule GNode GSupp T₂) :
    (ts₁.concat ts₂).phiDst = fun e ↦ concatHorizon (ts₁.phiDst e) (ts₂.phiDst e) := rfl

/-- First-stage sub-network of horizon `T₁` extracted from an `IntegratedNetwork` over `T₁ + T₂`,
retaining `net.gas.initLinepack` and restricting wind forecasts and loads to `Fin.castAdd T₂`. -/
def IntegratedNetwork.stageOne (T₁ T₂ : ℕ)
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂)) :
    IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T₁ where
  power :=
    { net.power with
      windForecast := fun j t ↦ net.power.windForecast j (Fin.castAdd T₂ t)
      elecDemand := fun l t ↦ net.power.elecDemand l (Fin.castAdd T₂ t) }
  gas := { net.gas with gasDemand := fun d t ↦ net.gas.gasDemand d (Fin.castAdd T₂ t) }
lemma IntegratedNetwork.stageOne_def (T₁ T₂ : ℕ)
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂)) :
    net.stageOne T₁ T₂ =
      ⟨{ net.power with
          windForecast := fun j t ↦ net.power.windForecast j (Fin.castAdd T₂ t)
          elecDemand := fun l t ↦ net.power.elecDemand l (Fin.castAdd T₂ t) },
        { net.gas with gasDemand := fun d t ↦ net.gas.gasDemand d (Fin.castAdd T₂ t) }⟩ := rfl

/-- Second-stage sub-network of horizon `T₂` extracted from an `IntegratedNetwork` over `T₁ + T₂`,
replacing `initLinepack` by `handoffLinepack` and restricting wind forecasts and loads to
`Fin.natAdd T₁`. -/
def IntegratedNetwork.stageTwo (T₁ T₂ : ℕ)
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂))
    (handoffLinepack : GNode × GNode → ℝ) :
    IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T₂ where
  power :=
    { net.power with
      windForecast := fun j t ↦ net.power.windForecast j (Fin.natAdd T₁ t)
      elecDemand := fun l t ↦ net.power.elecDemand l (Fin.natAdd T₁ t) }
  gas :=
    { net.gas with
      initLinepack := handoffLinepack
      gasDemand := fun d t ↦ net.gas.gasDemand d (Fin.natAdd T₁ t) }
lemma IntegratedNetwork.stageTwo_def (T₁ T₂ : ℕ)
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂))
    (handoffLinepack : GNode × GNode → ℝ) :
    net.stageTwo T₁ T₂ handoffLinepack =
      ⟨{ net.power with
          windForecast := fun j t ↦ net.power.windForecast j (Fin.natAdd T₁ t)
          elecDemand := fun l t ↦ net.power.elecDemand l (Fin.natAdd T₁ t) },
        { net.gas with
          initLinepack := handoffLinepack
          gasDemand := fun d t ↦ net.gas.gasDemand d (Fin.natAdd T₁ t) }⟩ := rfl

private lemma prevLinepack_concat_left (H0 : GNode × GNode → ℝ)
    (h₁ : GNode × GNode → Fin T₁ → ℝ) (h₂ : GNode × GNode → Fin T₂ → ℝ)
    (e : GNode × GNode) (t₁ : Fin T₁) :
    prevLinepack H0 (fun e' ↦ concatHorizon (h₁ e') (h₂ e')) e (Fin.castAdd T₂ t₁) =
      prevLinepack H0 h₁ e t₁ := by
  rw [prevLinepack_def, prevLinepack_def]; simp only [Fin.val_castAdd]
  split_ifs with h0
  · rfl
  · rw [concatHorizon_def]; split_ifs with ht
    · rfl
    · simp only at ht; omega

private lemma prevLinepack_concat_right (hT₁ : 0 < T₁) (H0 : GNode × GNode → ℝ)
    (h₁ : GNode × GNode → Fin T₁ → ℝ) (h₂ : GNode × GNode → Fin T₂ → ℝ)
    (e : GNode × GNode) (t₂ : Fin T₂) :
    prevLinepack H0 (fun e' ↦ concatHorizon (h₁ e') (h₂ e')) e (Fin.natAdd T₁ t₂) =
      prevLinepack (fun e' ↦ h₁ e' ⟨T₁ - 1, by omega⟩) h₂ e t₂ := by
  rw [prevLinepack_def, prevLinepack_def]; simp only [Fin.val_natAdd]
  split_ifs with hSum0 ht₂0
  · omega
  · omega
  · rw [concatHorizon_def]; split_ifs with hLt
    · congr 1; ext; simp only; omega
    · simp only at hLt; omega
  · rw [concatHorizon_def]; split_ifs with hLt
    · simp only at hLt; omega
    · congr 1; ext; simp only; omega

/-- Additivity of `totalOperationalCost` across a two-stage horizon concatenation `(T₁ + T₂)` for
any stage schedules `(sp₁, ts₁)` and `(sp₂, ts₂)` and any handoff linepack vector. -/
theorem totalOperationalCost_concat [Fintype GSupp]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂))
    (handoffLinepack : GNode × GNode → ℝ)
    (sp₁ : PowerSchedule Bus Gen Wind T₁) (ts₁ : TightenedBiSchedule GNode GSupp T₁)
    (sp₂ : PowerSchedule Bus Gen Wind T₂) (ts₂ : TightenedBiSchedule GNode GSupp T₂) :
    totalOperationalCost net (sp₁.concat sp₂) (ts₁.concat ts₂).base.g =
      totalOperationalCost (net.stageOne T₁ T₂) sp₁ ts₁.base.g +
        totalOperationalCost (net.stageTwo T₁ T₂ handoffLinepack) sp₂ ts₂.base.g := by
  simp only [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply,
    IntegratedNetwork.stageOne_def, IntegratedNetwork.stageTwo_def, Fin.sum_univ_add,
    PowerSchedule.concat_p, TightenedBiSchedule.concat_base, BidirectionalGasSchedule.concat_g,
    concatHorizon_left, concatHorizon_right]
  ring

/-- Two-stage rolling-horizon feasibility and cost decomposition for `IsApproxBiFeasible`: when
`0 < T₁`, `0 < T₂`, `(sp₁, ts₁)` is feasible on `net.stageOne T₁ T₂`, and `(sp₂, ts₂)` is feasible
on `net.stageTwo T₁ T₂` initialized at the stage-one terminal linepack
`ts₁.base.h e ⟨T₁ - 1, by omega⟩`, their concatenation `(sp₁.concat sp₂, ts₁.concat ts₂)` is
feasible on the full `(T₁ + T₂)` horizon and its total operational cost equals the sum of the two
stage operational costs. -/
theorem concat_isApproxBiFeasible [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad (T₁ + T₂)}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint} {M : ℝ}
    {sp₁ : PowerSchedule Bus Gen Wind T₁} {ts₁ : TightenedBiSchedule GNode GSupp T₁}
    {sp₂ : PowerSchedule Bus Gen Wind T₂} {ts₂ : TightenedBiSchedule GNode GSupp T₂}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hFeas₁ : IsApproxBiFeasible (net.stageOne T₁ T₂) ptsFwd ptsRev M sp₁ ts₁)
    (hFeas₂ : IsApproxBiFeasible
      (net.stageTwo T₁ T₂ (fun e ↦ ts₁.base.h e ⟨T₁ - 1, by omega⟩)) ptsFwd ptsRev M sp₂ ts₂) :
    IsApproxBiFeasible net ptsFwd ptsRev M (sp₁.concat sp₂) (ts₁.concat ts₂) ∧
      totalOperationalCost net (sp₁.concat sp₂) (ts₁.concat ts₂).base.g =
        totalOperationalCost (net.stageOne T₁ T₂) sp₁ ts₁.base.g +
          totalOperationalCost (net.stageTwo T₁ T₂ (fun e ↦ ts₁.base.h e ⟨T₁ - 1, by omega⟩))
            sp₂ ts₂.base.g := by
  obtain ⟨hPow₁, hSP₁, hComp₁, hSplit₁, hLP₁, hBal₁, hEdge₁, hOut₁⟩ :=
    (isApproxBiFeasible_iff _ _ _ _ _ _).mp hFeas₁
  obtain ⟨hPow₂, hSP₂, hComp₂, hSplit₂, hLP₂, hBal₂, hEdge₂, hOut₂⟩ :=
    (isApproxBiFeasible_iff _ _ _ _ _ _).mp hFeas₂
  simp only [IntegratedNetwork.stageOne_def] at hPow₁ hSP₁ hComp₁ hSplit₁ hLP₁ hBal₁ hEdge₁ hOut₁
  simp only [IntegratedNetwork.stageTwo_def] at hPow₂ hSP₂ hComp₂ hSplit₂ hLP₂ hBal₂ hEdge₂ hOut₂
  refine ⟨(isApproxBiFeasible_iff _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    totalOperationalCost_concat net _ sp₁ ts₁ sp₂ ts₂⟩
  · rw [isPowerFeasible_iff] at hPow₁ hPow₂ ⊢
    exact ⟨fun i ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.1 i t₁)
        (fun t₂ ↦ by simpa using hPow₂.1 i t₂),
      fun j ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.1 j t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.1 j t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.2.1 e he t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.2.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.2.2.1 e he t₂),
      fun n ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.2.2.2.1 n t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.2.2.2.1 n t₂),
      fun n hn ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.2.2.2.2.1 n hn t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.2.2.2.2.1 n hn t₂),
      fun n ↦ fin_add_cases (fun t₁ ↦ by simpa using hPow₁.2.2.2.2.2.2 n t₁)
        (fun t₂ ↦ by simpa using hPow₂.2.2.2.2.2.2 n t₂)⟩
  · rw [isSupplyPressureBounded_iff] at hSP₁ hSP₂ ⊢
    exact ⟨fun k ↦ fin_add_cases (fun t₁ ↦ by simpa using hSP₁.1 k t₁)
        (fun t₂ ↦ by simpa using hSP₂.1 k t₂),
      fun m ↦ fin_add_cases (fun t₁ ↦ by simpa using hSP₁.2 m t₁)
        (fun t₂ ↦ by simpa using hSP₂.2 m t₂)⟩
  · rw [isActiveCompressorBounded_iff] at hComp₁ hComp₂ ⊢
    exact fun e he hGam ↦ fin_add_cases (fun t₁ ↦ by simpa using hComp₁ e he hGam t₁)
      (fun t₂ ↦ by simpa using hComp₂ e he hGam t₂)
  · rw [isFlowSplitBi_iff] at hSplit₁ hSplit₂ ⊢
    exact ⟨fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.1 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.1 e he t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.1 e he t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.2.1 e he t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.2.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.2.2.1 e he t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.2.2.2.1 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.2.2.2.1 e he t₂),
      fun e he hGam ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.2.2.2.2.1 e he hGam t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.2.2.2.2.1 e he hGam t₂),
      fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hSplit₁.2.2.2.2.2.2 e he t₁)
        (fun t₂ ↦ by simpa using hSplit₂.2.2.2.2.2.2 e he t₂)⟩
  · rw [isLinepackBi_iff] at hLP₁ hLP₂ ⊢
    refine ⟨fun e he ↦ fin_add_cases (fun t₁ ↦ by simpa using hLP₁.1 e he t₁)
        (fun t₂ ↦ by simpa using hLP₂.1 e he t₂),
      fun e he ↦ fin_add_cases ?_ ?_, fun e he _ ↦ ?_⟩
    · intro t₁; simpa [prevLinepack_concat_left] using hLP₁.2.1 e he t₁
    · intro t₂; simpa [prevLinepack_concat_right hT₁] using hLP₂.2.1 e he t₂
    · have hLastEq : (⟨T₁ + T₂ - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.natAdd T₁ ⟨T₂ - 1, by omega⟩ := by ext; simp; omega
      simp only [TightenedBiSchedule.concat_base, BidirectionalGasSchedule.concat_h, hLastEq,
        concatHorizon_right]
      exact (hLP₁.2.2 e he hT₁).trans (hLP₂.2.2 e he hT₂)
  · rw [isGasBalanceBi_iff] at hBal₁ hBal₂ ⊢
    exact fun m ↦ fin_add_cases
      (fun t₁ ↦ by simpa [netPipelineOutflowBi_apply] using hBal₁ m t₁)
      (fun t₂ ↦ by simpa [netPipelineOutflowBi_apply] using hBal₂ m t₂)
  · rw [isEdgeLinearTightenedBi_iff] at hEdge₁ hEdge₂ ⊢
    exact fun e he hGam ↦ fin_add_cases (fun t₁ ↦ by simpa using hEdge₁ e he hGam t₁)
      (fun t₂ ↦ by simpa using hEdge₂ e he hGam t₂)
  · rw [isWeymouthOuterBi_iff] at hOut₁ hOut₂ ⊢
    exact ⟨fun e he hGam pt hpt ↦ fin_add_cases
        (fun t₁ ↦ by simpa using hOut₁.1 e he hGam pt hpt t₁)
        (fun t₂ ↦ by simpa using hOut₂.1 e he hGam pt hpt t₂),
      fun e he hGam pt hpt ↦ fin_add_cases
        (fun t₁ ↦ by simpa using hOut₁.2 e he hGam pt hpt t₁)
        (fun t₂ ↦ by simpa using hOut₂.2 e he hGam pt hpt t₂)⟩

end RollingHorizonDecomposition

/-! ### 3. Pipeline Linepack Charging and Discharging Dynamics -/

section LinepackChargeDischarge
variable {GNode : Type*} {T : ℕ}

/-- Positive linepack charging increment `max (h e t - prevLinepack H0 h e t) 0` on pipeline `e`
at period `t`. -/
def linepackCharge (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) : ℝ :=
  max (h e t - prevLinepack H0 h e t) 0
lemma linepackCharge_def (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) :
    linepackCharge H0 h e t = max (h e t - prevLinepack H0 h e t) 0 := rfl
@[simp, grind =] lemma linepackCharge_apply (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) (t : Fin T) :
    linepackCharge H0 h e t = max (h e t - prevLinepack H0 h e t) 0 := rfl

/-- Positive linepack discharging decrement `max (prevLinepack H0 h e t - h e t) 0` on pipeline `e`
at period `t`. -/
def linepackDischarge (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) : ℝ :=
  max (prevLinepack H0 h e t - h e t) 0
lemma linepackDischarge_def (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) :
    linepackDischarge H0 h e t = max (prevLinepack H0 h e t - h e t) 0 := rfl
@[simp, grind =] lemma linepackDischarge_apply (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) (t : Fin T) :
    linepackDischarge H0 h e t = max (prevLinepack H0 h e t - h e t) 0 := rfl

/-- Cumulative linepack charge on pipeline `e` summed over the planning horizon `Fin T`. -/
def pipelineLinepackCharge (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) : ℝ :=
  ∑ t : Fin T, linepackCharge H0 h e t
lemma pipelineLinepackCharge_def (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) : pipelineLinepackCharge H0 h e = ∑ t : Fin T, linepackCharge H0 h e t :=
  rfl
@[simp, grind =] lemma pipelineLinepackCharge_apply (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) :
    pipelineLinepackCharge H0 h e = ∑ t : Fin T, linepackCharge H0 h e t := rfl

/-- Cumulative linepack discharge on pipeline `e` summed over the planning horizon `Fin T`. -/
def pipelineLinepackDischarge (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) : ℝ :=
  ∑ t : Fin T, linepackDischarge H0 h e t
lemma pipelineLinepackDischarge_def (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) :
    pipelineLinepackDischarge H0 h e = ∑ t : Fin T, linepackDischarge H0 h e t := rfl
@[simp, grind =] lemma pipelineLinepackDischarge_apply (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) :
    pipelineLinepackDischarge H0 h e = ∑ t : Fin T, linepackDischarge H0 h e t := rfl

/-- Network-wide cumulative linepack charge across all pipelines in `Z` over `Fin T`. -/
def totalLinepackCharge (Z : Finset (GNode × GNode)) (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) : ℝ :=
  ∑ e ∈ Z, pipelineLinepackCharge H0 h e
lemma totalLinepackCharge_def (Z : Finset (GNode × GNode)) (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) :
    totalLinepackCharge Z H0 h = ∑ e ∈ Z, pipelineLinepackCharge H0 h e := rfl
@[simp, grind =] lemma totalLinepackCharge_apply (Z : Finset (GNode × GNode))
    (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ) :
    totalLinepackCharge Z H0 h = ∑ e ∈ Z, pipelineLinepackCharge H0 h e := rfl

/-- Network-wide cumulative linepack discharge across all pipelines in `Z` over `Fin T`. -/
def totalLinepackDischarge (Z : Finset (GNode × GNode)) (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) : ℝ :=
  ∑ e ∈ Z, pipelineLinepackDischarge H0 h e
lemma totalLinepackDischarge_def (Z : Finset (GNode × GNode)) (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) :
    totalLinepackDischarge Z H0 h = ∑ e ∈ Z, pipelineLinepackDischarge H0 h e := rfl
@[simp, grind =] lemma totalLinepackDischarge_apply (Z : Finset (GNode × GNode))
    (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ) :
    totalLinepackDischarge Z H0 h = ∑ e ∈ Z, pipelineLinepackDischarge H0 h e := rfl

/-- Orthogonal positive/negative part decomposition of period-by-period linepack change:
`linepackCharge - linepackDischarge = h e t - prevLinepack H0 h e t`, both components are
nonnegative, and their product vanishes identically. -/
theorem linepackCharge_sub_linepackDischarge (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) (t : Fin T) :
    linepackCharge H0 h e t - linepackDischarge H0 h e t = h e t - prevLinepack H0 h e t ∧
      0 ≤ linepackCharge H0 h e t ∧
      0 ≤ linepackDischarge H0 h e t ∧
      linepackCharge H0 h e t * linepackDischarge H0 h e t = 0 := by
  rw [linepackCharge_apply, linepackDischarge_apply]
  rcases le_or_gt (prevLinepack H0 h e t) (h e t) with hle | hlt
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
    exact ⟨by ring, sub_nonneg.mpr hle, le_rfl, mul_zero _⟩
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), max_eq_left (sub_nonneg.mpr hlt.le)]
    exact ⟨by ring, le_rfl, sub_nonneg.mpr hlt.le, zero_mul _⟩

/-- Horizon telescoping of per-pipeline cumulative linepack charge minus cumulative linepack
discharge to terminal minus initial linepack `h e ⟨T - 1, by omega⟩ - H0 e`. -/
theorem pipelineLinepackCharge_sub_discharge (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) (hT : 0 < T) :
    pipelineLinepackCharge H0 h e - pipelineLinepackDischarge H0 h e =
      h e ⟨T - 1, by omega⟩ - H0 e := by
  rw [pipelineLinepackCharge_apply, pipelineLinepackDischarge_apply, ← Finset.sum_sub_distrib]
  simp_rw [(linepackCharge_sub_linepackDischarge H0 h e _).1]
  let net₀ : GasNetwork GNode Unit Unit Empty T :=
    ⟨∅, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ ∅, 0, 0, 0, 0, 0, 0, 0, H0, Empty.elim, 0⟩
  let s₀ : UnidirectionalGasSchedule GNode Unit T :=
    ⟨0, 0, h, 0, fun e' t ↦ h e' t - prevLinepack H0 h e' t, 0⟩
  have hTel := (linepackUni_telescope_last (net := net₀) (s := s₀) (e := e)
    (fun t ↦ by dsimp only [net₀, s₀, Pi.zero_apply]; ring) hT).1
  simpa [net₀, s₀] using hTel.symm

/-- On a positive horizon `0 < T`, cumulative linepack discharge on pipeline `e` is at most
cumulative linepack charge if and only if terminal linepack is at least initial linepack `H0 e`. -/
theorem pipelineLinepackDischarge_le_charge_iff (H0 : GNode × GNode → ℝ)
    (h : GNode × GNode → Fin T → ℝ) (e : GNode × GNode) (hT : 0 < T) :
    pipelineLinepackDischarge H0 h e ≤ pipelineLinepackCharge H0 h e ↔
      H0 e ≤ h e ⟨T - 1, by omega⟩ := by
  have hTel := pipelineLinepackCharge_sub_discharge H0 h e hT
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Under `IsLinepackUni` on a positive planning horizon `0 < T`, network-wide total linepack
discharge never exceeds network-wide total linepack charge. -/
theorem totalLinepackDischarge_le_totalLinepackCharge_of_uni {GSupp GLoad Gen : Type*}
    {net : GasNetwork GNode GSupp GLoad Gen T} {s : UnidirectionalGasSchedule GNode GSupp T}
    (hLP : IsLinepackUni net s) (hT : 0 < T) :
    totalLinepackDischarge net.pipelines net.initLinepack s.h ≤
      totalLinepackCharge net.pipelines net.initLinepack s.h := by
  rw [isLinepackUni_iff] at hLP
  rw [totalLinepackDischarge_apply, totalLinepackCharge_apply]
  exact Finset.sum_le_sum fun e he ↦
    (pipelineLinepackDischarge_le_charge_iff net.initLinepack s.h e hT).mpr (hLP.2.2 e he hT)

/-- Under `IsLinepackBi` on a positive planning horizon `0 < T`, network-wide total linepack
discharge never exceeds network-wide total linepack charge. -/
theorem totalLinepackDischarge_le_totalLinepackCharge_of_bi {GSupp GLoad Gen : Type*}
    {net : GasNetwork GNode GSupp GLoad Gen T} {s : BidirectionalGasSchedule GNode GSupp T}
    (hLP : IsLinepackBi net s) (hT : 0 < T) :
    totalLinepackDischarge net.pipelines net.initLinepack s.h ≤
      totalLinepackCharge net.pipelines net.initLinepack s.h := by
  rw [isLinepackBi_iff] at hLP
  rw [totalLinepackDischarge_apply, totalLinepackCharge_apply]
  exact Finset.sum_le_sum fun e he ↦
    (pipelineLinepackDischarge_le_charge_iff net.initLinepack s.h e hT).mpr (hLP.2.2 e he hT)

end LinepackChargeDischarge

/-! ### 4. Weymouth Relative Approximation Error, NRMSE, and Reverse-Flow Sign Discrepancy -/

section WeymouthApproximationError

/-- Literal post-solve Weymouth relative error formula
`|q ^ 2 - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * (pr_m ^ 2 - pr_u ^ 2))`. -/
noncomputable def literalWeymouthRelError (K q pr_m pr_u : ℝ) : ℝ :=
  |q ^ 2 - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * (pr_m ^ 2 - pr_u ^ 2))
lemma literalWeymouthRelError_def (K q pr_m pr_u : ℝ) :
    literalWeymouthRelError K q pr_m pr_u =
      |q ^ 2 - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) := rfl
@[simp, grind =] lemma literalWeymouthRelError_apply (K q pr_m pr_u : ℝ) :
    literalWeymouthRelError K q pr_m pr_u =
      |q ^ 2 - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) := rfl

/-- Physically signed post-solve Weymouth relative error formula
`|q * |q| - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * |pr_m ^ 2 - pr_u ^ 2|)`. -/
noncomputable def signedWeymouthRelError (K q pr_m pr_u : ℝ) : ℝ :=
  |q * |q| - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * |pr_m ^ 2 - pr_u ^ 2|)
lemma signedWeymouthRelError_def (K q pr_m pr_u : ℝ) :
    signedWeymouthRelError K q pr_m pr_u =
      |q * |q| - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * |pr_m ^ 2 - pr_u ^ 2|) := rfl
@[simp, grind =] lemma signedWeymouthRelError_apply (K q pr_m pr_u : ℝ) :
    signedWeymouthRelError K q pr_m pr_u =
      |q * |q| - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)| / (K ^ 2 * |pr_m ^ 2 - pr_u ^ 2|) := rfl

/-- Normalized root mean square error (NRMSE) of a pipeline-time error field `err` over pipeline
set `Z` and horizon `T`. -/
noncomputable def weymouthNRMSE {GNode : Type*} (Z : Finset (GNode × GNode)) (T : ℕ)
    (err : GNode × GNode → Fin T → ℝ) : ℝ :=
  Real.sqrt ((∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) / ((T : ℝ) * (Z.card : ℝ)))
lemma weymouthNRMSE_def {GNode : Type*} (Z : Finset (GNode × GNode)) (T : ℕ)
    (err : GNode × GNode → Fin T → ℝ) :
    weymouthNRMSE Z T err =
      Real.sqrt ((∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) / ((T : ℝ) * (Z.card : ℝ))) := rfl
@[simp, grind =] lemma weymouthNRMSE_apply {GNode : Type*} (Z : Finset (GNode × GNode)) (T : ℕ)
    (err : GNode × GNode → Fin T → ℝ) :
    weymouthNRMSE Z T err =
      Real.sqrt ((∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) / ((T : ℝ) * (Z.card : ℝ))) := rfl

/-- In the forward-flow regime (`0 < K`, `0 ≤ q`, `0 ≤ pr_u`, `pr_u < pr_m`),
`literalWeymouthRelError` coincides with `signedWeymouthRelError` and has strictly positive
denominator. -/
theorem literalWeymouthRelError_eq_signed_of_forward {K q pr_m pr_u : ℝ}
    (hK : 0 < K) (hq : 0 ≤ q) (hu : 0 ≤ pr_u) (hLt : pr_u < pr_m) :
    literalWeymouthRelError K q pr_m pr_u = signedWeymouthRelError K q pr_m pr_u ∧
      0 < K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by
  have hDiffPos : 0 < pr_m ^ 2 - pr_u ^ 2 := by nlinarith
  rw [literalWeymouthRelError_apply, signedWeymouthRelError_apply, abs_of_nonneg hq, ← sq,
    abs_of_pos hDiffPos]
  exact ⟨rfl, mul_pos (sq_pos_of_pos hK) hDiffPos⟩

/-- In the forward-flow regime (`0 < K`, `0 ≤ q`, `0 ≤ pr_u`, `pr_u < pr_m`),
`literalWeymouthRelError` vanishes if and only if `q = weymouthFlow K pr_m pr_u`. -/
theorem literalWeymouthRelError_eq_zero_iff_of_forward {K q pr_m pr_u : ℝ}
    (hK : 0 < K) (hq : 0 ≤ q) (hu : 0 ≤ pr_u) (hLt : pr_u < pr_m) :
    literalWeymouthRelError K q pr_m pr_u = 0 ↔ q = weymouthFlow K pr_m pr_u := by
  obtain ⟨_, hDenPos⟩ := literalWeymouthRelError_eq_signed_of_forward hK hq hu hLt
  rw [literalWeymouthRelError_apply, div_eq_zero_iff, or_iff_left hDenPos.ne', abs_eq_zero,
    sub_eq_zero, ← weymouth_signed_sq_iff hK.le, abs_of_nonneg hq, ← sq]

/-- Nonnegativity of `signedWeymouthRelError` for all real arguments. -/
theorem signedWeymouthRelError_nonneg (K q pr_m pr_u : ℝ) :
    0 ≤ signedWeymouthRelError K q pr_m pr_u := by
  rw [signedWeymouthRelError_apply]
  exact div_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg K) (abs_nonneg _))

/-- Exactness characterization of `signedWeymouthRelError`: for `K ≠ 0` and `pr_m ^ 2 ≠ pr_u ^ 2`,
`signedWeymouthRelError K q pr_m pr_u = 0` if and only if `(q, pr_m, pr_u)` satisfies the exact
signed Weymouth equation `q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)`. -/
theorem signedWeymouthRelError_eq_zero_iff {K q pr_m pr_u : ℝ}
    (hK : K ≠ 0) (hPr : pr_m ^ 2 ≠ pr_u ^ 2) :
    signedWeymouthRelError K q pr_m pr_u = 0 ↔ q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by
  have hDenNe : K ^ 2 * |pr_m ^ 2 - pr_u ^ 2| ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hK) (abs_ne_zero.mpr (sub_ne_zero.mpr hPr))
  rw [signedWeymouthRelError_apply, div_eq_zero_iff, or_iff_left hDenNe, abs_eq_zero, sub_eq_zero]

/-- Nonnegativity of `weymouthNRMSE`. -/
theorem weymouthNRMSE_nonneg {GNode : Type*} (Z : Finset (GNode × GNode)) (T : ℕ)
    (err : GNode × GNode → Fin T → ℝ) : 0 ≤ weymouthNRMSE Z T err := by
  rw [weymouthNRMSE_apply]; exact Real.sqrt_nonneg _

/-- Zero-error characterization of `weymouthNRMSE`: on a positive horizon `0 < T` and nonempty
pipeline set `Z.Nonempty`, `weymouthNRMSE Z T err = 0` if and only if `err e t = 0` for every
`e ∈ Z` and `t : Fin T`. -/
theorem weymouthNRMSE_eq_zero_iff {GNode : Type*} {Z : Finset (GNode × GNode)} {T : ℕ}
    {err : GNode × GNode → Fin T → ℝ} (hT : 0 < T) (hZ : Z.Nonempty) :
    weymouthNRMSE Z T err = 0 ↔ ∀ e ∈ Z, ∀ t : Fin T, err e t = 0 := by
  have hDenPos : 0 < (T : ℝ) * (Z.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr (Finset.card_pos.mpr hZ))
  have hNumNonneg : 0 ≤ ∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [weymouthNRMSE_apply, Real.sqrt_eq_zero (div_nonneg hNumNonneg hDenPos.le),
    div_eq_zero_iff, or_iff_left hDenPos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro hAll e he t
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hAll t (Finset.mem_univ t)) e he
    exact sq_eq_zero_iff.mp ht
  · intro hZero t _
    exact Finset.sum_eq_zero fun e he ↦ by simp [hZero e he t]

/-- Uniform pointwise magnitude bounds propagate directly to `weymouthNRMSE`: if `0 ≤ c`, `0 < T`,
`Z.Nonempty`, and `c ≤ |err e t| ≤ C` on `Z × Fin T`, then `c ≤ weymouthNRMSE Z T err ≤ C`. -/
theorem weymouthNRMSE_bounds {GNode : Type*} {Z : Finset (GNode × GNode)} {T : ℕ}
    {err : GNode × GNode → Fin T → ℝ} {c C : ℝ}
    (hc : 0 ≤ c) (hT : 0 < T) (hZ : Z.Nonempty)
    (hErr : ∀ e ∈ Z, ∀ t : Fin T, c ≤ |err e t| ∧ |err e t| ≤ C) :
    c ≤ weymouthNRMSE Z T err ∧ weymouthNRMSE Z T err ≤ C := by
  have hDenPos : 0 < (T : ℝ) * (Z.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr (Finset.card_pos.mpr hZ))
  obtain ⟨e₀, he₀⟩ := hZ
  have hCNonneg : 0 ≤ C := hc.trans ((hErr e₀ he₀ ⟨0, hT⟩).1.trans (hErr e₀ he₀ ⟨0, hT⟩).2)
  have hLowSum : ((T : ℝ) * (Z.card : ℝ)) * c ^ 2 ≤ ∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2 := by
    calc ((T : ℝ) * (Z.card : ℝ)) * c ^ 2
        = ∑ _t : Fin T, ∑ _e ∈ Z, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun e he ↦ by
            rw [← sq_abs (err e t)]; exact pow_le_pow_left₀ hc (hErr e he t).1 2
  have hHighSum : (∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) ≤ ((T : ℝ) * (Z.card : ℝ)) * C ^ 2 := by
    calc (∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2)
        ≤ ∑ _t : Fin T, ∑ _e ∈ Z, C ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun e he ↦ by
            rw [← sq_abs (err e t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hErr e he t).2 2
      _ = ((T : ℝ) * (Z.card : ℝ)) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hLowDiv : c ^ 2 ≤ (∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) / ((T : ℝ) * (Z.card : ℝ)) := by
    rw [le_div_iff₀ hDenPos]; linarith
  have hHighDiv : (∑ t : Fin T, ∑ e ∈ Z, err e t ^ 2) / ((T : ℝ) * (Z.card : ℝ)) ≤ C ^ 2 := by
    rw [div_le_iff₀ hDenPos]; linarith
  rw [weymouthNRMSE_apply]
  exact ⟨(Real.sqrt_sq hc).symm.trans_le (Real.sqrt_le_sqrt hLowDiv),
    (Real.sqrt_le_sqrt hHighDiv).trans_eq (Real.sqrt_sq hCNonneg)⟩

/-- Exact-reverse-flow sign discrepancy of `literalWeymouthRelError`: whenever `(q, pr_m, pr_u)`
satisfies the exact signed bidirectional Weymouth equation `q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)`
with `0 < K`, `q < 0`, and `0 ≤ pr_m < pr_u`, `literalWeymouthRelError` evaluates to `-2` whereas
`signedWeymouthRelError` evaluates to `0`. -/
theorem literalWeymouthRelError_eq_neg_two_of_exact_reverse {K q pr_m pr_u : ℝ}
    (hK : 0 < K) (hq : q < 0) (hm : 0 ≤ pr_m) (hLt : pr_m < pr_u)
    (hWey : q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) :
    literalWeymouthRelError K q pr_m pr_u = -2 ∧
      signedWeymouthRelError K q pr_m pr_u = 0 := by
  have hDenNeg : K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hK) (by nlinarith)
  have hSqEq : q ^ 2 = -(K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) := by rw [abs_of_neg hq] at hWey; linarith
  refine ⟨?_, ?_⟩
  · rw [literalWeymouthRelError_apply, hSqEq]
    have hSub : -(K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) - K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) =
        (-2) * (K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)) := by ring
    rw [hSub, abs_of_pos (by linarith), mul_div_cancel_right₀ (-2) hDenNeg.ne]
  · rw [signedWeymouthRelError_apply, hWey, sub_self, abs_zero, zero_div]

/-- Concrete network counterexample on `twoNodeReverseGasNetwork` and `twoNodeReverseSchedule`:
although `twoNodeReverseSchedule` satisfies all bidirectional physical, linepack, nodal balance,
and exact signed Weymouth constraints with strict reverse flow `q (0, 1) 0 = -4 < 0`, the literal
post-solve NRMSE of `literalWeymouthRelError` equals `2 > 0`, whereas the NRMSE of
`signedWeymouthRelError` equals `0`. -/
theorem twoNodeReverse_weymouthNRMSE_discrepancy :
    twoNodeReverseSchedule.q (0, 1) 0 < 0 ∧
      IsSupplyPressureBounded twoNodeReverseGasNetwork
        twoNodeReverseSchedule.g twoNodeReverseSchedule.pr ∧
      IsActiveCompressorBounded twoNodeReverseGasNetwork twoNodeReverseSchedule.pr ∧
      IsWeymouthBi twoNodeReverseGasNetwork twoNodeReverseSchedule ∧
      IsFlowSplitBi twoNodeReverseGasNetwork 10 twoNodeReverseSchedule ∧
      IsLinepackBi twoNodeReverseGasNetwork twoNodeReverseSchedule ∧
      IsGasBalanceBi twoNodeReverseGasNetwork Empty.elim twoNodeReverseSchedule ∧
      weymouthNRMSE twoNodeReverseGasNetwork.pipelines 1
        (fun e t ↦ literalWeymouthRelError (twoNodeReverseGasNetwork.weymouthConst e)
          (twoNodeReverseSchedule.q e t) (twoNodeReverseSchedule.pr e.1 t)
          (twoNodeReverseSchedule.pr e.2 t)) = 2 ∧
      weymouthNRMSE twoNodeReverseGasNetwork.pipelines 1
        (fun e t ↦ signedWeymouthRelError (twoNodeReverseGasNetwork.weymouthConst e)
          (twoNodeReverseSchedule.q e t) (twoNodeReverseSchedule.pr e.1 t)
          (twoNodeReverseSchedule.pr e.2 t)) = 0 := by
  obtain ⟨hqNeg, hSP, hComp, hWey, hSplit, hLP, hBal⟩ := twoNodeReverse_activeBi_feasible
  have hZ : twoNodeReverseGasNetwork.pipelines = {(0, 1)} := rfl
  have hK : twoNodeReverseGasNetwork.weymouthConst (0, 1) = 1 := rfl
  have hq : twoNodeReverseSchedule.q (0, 1) 0 = -4 := rfl
  have hpr0 : twoNodeReverseSchedule.pr 0 0 = 3 := rfl
  have hpr1 : twoNodeReverseSchedule.pr 1 0 = 5 := rfl
  have hWey01 : (-4 : ℝ) * |(-4 : ℝ)| = 1 ^ 2 * (3 ^ 2 - 5 ^ 2) := by norm_num
  obtain ⟨hLitErr, hSignErr⟩ := literalWeymouthRelError_eq_neg_two_of_exact_reverse
    (K := 1) (q := -4) (pr_m := 3) (pr_u := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hWey01
  refine ⟨hqNeg, hSP, hComp, hWey, hSplit, hLP, hBal, ?_, ?_⟩
  · rw [weymouthNRMSE_apply, hZ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Finset.card_singleton, Nat.cast_one, mul_one, div_one, hK, hq, hpr0, hpr1, hLitErr]
    rw [show ((-2 : ℝ) ^ 2) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [weymouthNRMSE_apply, hZ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Finset.card_singleton, Nat.cast_one, mul_one, div_one, hK, hq, hpr0, hpr1, hSignErr]
    norm_num

end WeymouthApproximationError

end Papers.arxiv_2204_11246
