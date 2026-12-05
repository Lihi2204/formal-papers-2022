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

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_11246.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weymouth Cone Relaxation, Taylor Outer Approximation, and Physics Obstructions

Formalization under standard Lean axioms of the second-order cone relaxation of the steady-state
Weymouth gas-flow equation, its first-order Taylor supporting-hyperplane outer approximation,
the physical and convex-hull obstructions of untightened outer approximations, and the
bidirectional Big-$M$ Taylor outer approximation together with the node-ordering discrepancy
analysis on `arXiv:2204.11246v1`.

## Main declarations

- **Weymouth split cone relaxation and Lorentz second-order cone**:
  `weymouthConeBound`, `IsWeymouthRelaxedFwd`, `IsWeymouthUni.isWeymouthRelaxedFwd`,
  `IsWeymouthSplitRelaxed`, `IsWeymouthBi.isWeymouthSplitRelaxed`, `weymouthSOCVec`,
  `weymouth_relaxed_iff_mem_secondOrderCone`, `convex_weymouthHypograph`,
  `not_convex_exactWeymouthUni`, `not_convex_exactWeymouthBi`.
- **First-order Taylor linearization and unidirectional outer approximation**:
  `PressurePoint`, `weymouthTangentRHS`, `hasDerivAt_weymouthConeBound_fst`,
  `hasDerivAt_weymouthConeBound_snd`, `weymouthTangentRHS_self`,
  `weymouth_firstOrderTaylor_eq_tangentRHS`, `weymouth_cauchySchwarz_identity`,
  `weymouthConeBound_le_weymouthTangentRHS`, `weymouthConeBound_eq_weymouthTangentRHS_iff`,
  `IsWeymouthOuterUni`, `convex_isWeymouthOuterUni`, `IsWeymouthRelaxedFwd.isWeymouthOuterUni`,
  `IsWeymouthUni.isWeymouthOuterUni`.
- **Physics violations of untightened outer approximation and convexity obstructions**:
  `untightened_exists_reversePressure_posFlow`, `untightened_exists_equalPressure_posFlow`,
  `convex_relaxation_contains_zeroFlow_posPressureDiff`,
  `exists_smallPressureDiff_gt_linearSlope`, `weymouthConeBound_le_linearSlope_of_gap`.
- **Bidirectional Big-$M$ Taylor outer approximation and node-ordering discrepancy**:
  `IsLiteralWeymouthOuterBi`, `not_both_radicands_pos`,
  `literalWeymouthOuterBi_unconstrained_qPos_of_lt`,
  `literalWeymouthOuterBi_unconstrained_qNeg_of_gt`, `IsWeymouthOuterBi`,
  `IsWeymouthSplitRelaxed.isWeymouthOuterBi`, `IsWeymouthBi.isWeymouthOuterBi`,
  `IsWeymouthOuterUni.toBidirectional_isWeymouthOuterBi`, `twoNodeOrderGasNetwork`,
  `twoNodeOrderCounterexample`, `twoNodeOrderCounterexample_literalOuterBi_and_violates_weymouth`,
  `twoNodeOrderRepairedSchedule`, `twoNodeOrderRepairedSchedule_outerBi_feasible`.

## Source correspondence

Corresponds to `6-Appendix.tex` (Appendix C),
`3-Tight_approx.tex` (first part of `\label{Section 3}`), and
`2-Model.tex` (non-convexity remark):
- Non-convexity of exact unidirectional and bidirectional Weymouth equations:
  `2-Model.tex`.
- Directional Weymouth cone-relaxation split: `\label{Appendix:Weymouth}`, `\label{eq:q_um}`.
- First-order Taylor outer approximation for unidirectional flow: `\label{eq:LP_weymouth}`.
- Physics violations of untightened Taylor relaxation (reverse-pressure green region, equal-pressure
  positive flow on the vertical axis, zero-flow positive-pressure-difference convex combinations on
  the horizontal axis, and unbounded boundary slope near zero pressure difference):
  `\label{Section 3}`, `\label{LP_issue2}`.
- Bidirectional Big-$M$ Taylor outer approximation: `\label{MILP_flow_approx}`, `\label{MILP7}`.

## Formalization Notes

In `\label{MILP_flow_approx}` of `arXiv:2204.11246v1`, equation `\label{MILP6}` restricts forward
flow `q_{m, u, t}^{+}` to pipelines `\{(m, u) \in \mathcal{Z} \mid m > u\}` with radicand
`PR_{m, v}^2 - PR_{u, v}^2`, whereas equation `\label{MILP7}` restricts reverse flow
`q_{m, u, t}^{-}` to `\{(m, u) \in \mathcal{Z} \mid m < u\}` with opposite radicand
`PR_{u, v}^2 - PR_{m, v}^2`. No single pressure pair `(PR_{m, v}, PR_{u, v})` makes both radicands
strictly positive (`not_both_radicands_pos`), and on any one-way pipeline `(m, u) \in \mathcal{Z}`
with `m < u` (respectively `m > u`), `\label{MILP6}` (respectively `\label{MILP7}`) is vacuous and
leaves `q_{m, u, t}^{+}` (respectively `q_{m, u, t}^{-}`) unbounded by the Weymouth Taylor planes
(`literalWeymouthOuterBi_unconstrained_qPos_of_lt`,
`twoNodeOrderCounterexample_literalOuterBi_and_violates_weymouth`). The physically repaired
formulation `IsWeymouthOuterBi` applies separate forward and reverse linearization point sets across
all passive pipelines `(m, u) \in \mathcal{Z}`.
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

/-! ### 1. Weymouth Split Cone Relaxation, Second-Order Cone, and Exact Non-Convexity -/

/-- Upper Weymouth cone-relaxation bound `K * √(pr_m ^ 2 - pr_u ^ 2)` on directional pipeline gas
flow from upstream pressure `pr_m` to downstream pressure `pr_u` with flow constant `K`. On the
physical domain `pr_u ^ 2 ≤ pr_m ^ 2`, its square equals `K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)`. -/
noncomputable def weymouthConeBound (K pr_m pr_u : ℝ) : ℝ :=
  K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2)

/-- Definitional unfolding of `weymouthConeBound`. -/
lemma weymouthConeBound_def (K pr_m pr_u : ℝ) :
    weymouthConeBound K pr_m pr_u = K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2) := rfl

/-- Evaluation formula for `weymouthConeBound`. -/
@[simp, grind =]
lemma weymouthConeBound_apply (K pr_m pr_u : ℝ) :
    weymouthConeBound K pr_m pr_u = K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2) := rfl

/-- Nonnegativity of `weymouthConeBound K pr_m pr_u` for nonnegative flow constant `0 ≤ K`. -/
theorem weymouthConeBound_nonneg {K : ℝ} (hK : 0 ≤ K) (pr_m pr_u : ℝ) :
    0 ≤ weymouthConeBound K pr_m pr_u :=
  mul_nonneg hK (Real.sqrt_nonneg _)

/-- At equal adjacent pressures `pr_m = pr_u`, the Weymouth cone bound vanishes. -/
theorem weymouthConeBound_self (K pr : ℝ) : weymouthConeBound K pr pr = 0 := by simp

/-- When `pr_u ^ 2 ≤ pr_m ^ 2`, `weymouthConeBound K pr_m pr_u` coincides with the closed-form
signed Weymouth flow `weymouthFlow K pr_m pr_u`. -/
theorem weymouthConeBound_eq_weymouthFlow {K pr_m pr_u : ℝ} (hSq : pr_u ^ 2 ≤ pr_m ^ 2) :
    weymouthConeBound K pr_m pr_u = weymouthFlow K pr_m pr_u := by
  rw [weymouthFlow_apply, weymouthConeBound_apply]
  split_ifs; rfl

/-- Squaring identity for `weymouthConeBound` on the physical domain `pr_u ^ 2 ≤ pr_m ^ 2`. -/
theorem sq_weymouthConeBound {K pr_m pr_u : ℝ} (hSq : pr_u ^ 2 ≤ pr_m ^ 2) :
    weymouthConeBound K pr_m pr_u ^ 2 = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by
  rw [weymouthConeBound_apply, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hSq)]

section SplitConePredicates
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ} (net : GasNetwork GNode GSupp GLoad Gen T)

/-- Unidirectional Weymouth cone relaxation on passive pipelines (`net.gamma e = 1`), bounding
`s.q e t` above by `weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t)`. -/
def IsWeymouthRelaxedFwd (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    s.q e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t)

/-- Definitional unfolding of `IsWeymouthRelaxedFwd`. -/
lemma isWeymouthRelaxedFwd_def (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthRelaxedFwd net s =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        s.q e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t)) := rfl

/-- Characterization of `IsWeymouthRelaxedFwd`. -/
@[simp, grind =]
lemma isWeymouthRelaxedFwd_iff (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthRelaxedFwd net s ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        s.q e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) := Iff.rfl

/-- Every exact unidirectional Weymouth schedule with nonnegative pipeline flow constants satisfies
the forward cone relaxation `IsWeymouthRelaxedFwd`. -/
theorem IsWeymouthUni.isWeymouthRelaxedFwd {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hWey : IsWeymouthUni net s)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e) :
    IsWeymouthRelaxedFwd net s := by
  intro e he hGam t
  have hEq := isWeymouthUni_iff net s |>.mp hWey e he hGam t
  have hKe := hK e he hGam
  rcases eq_or_lt_of_le hKe with hK0 | hKPos
  · rw [← hK0] at hEq ⊢
    have hq0 : s.q e t = 0 := sq_eq_zero_iff.mp (by linear_combination hEq)
    simp [hq0]
  · have hDiffNonneg : 0 ≤ s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2 :=
      nonneg_of_mul_nonneg_right (hEq ▸ sq_nonneg (s.q e t)) (sq_pos_of_pos hKPos)
    have hSqEq : s.q e t ^ 2 =
        weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) ^ 2 := by
      rw [hEq, sq_weymouthConeBound (sub_nonneg.mp hDiffNonneg)]
    have hAbs : |s.q e t| =
        weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) := by
      have := congrArg Real.sqrt hSqEq
      rwa [Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (weymouthConeBound_nonneg hKe (s.pr e.1 t) (s.pr e.2 t))] at this
    exact (le_abs_self (s.q e t)).trans_eq hAbs

/-- Bidirectional split Weymouth cone relaxation on passive pipelines (`net.gamma e = 1`),
bounding both forward flow `s.qPos e t` and reverse flow `s.qNeg e t` by the directional Weymouth
cone bounds. -/
def IsWeymouthSplitRelaxed (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    s.qPos e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) ∧
      s.qNeg e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.2 t) (s.pr e.1 t)

/-- Definitional unfolding of `IsWeymouthSplitRelaxed`. -/
lemma isWeymouthSplitRelaxed_def (s : BidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthSplitRelaxed net s =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        s.qPos e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) ∧
          s.qNeg e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.2 t) (s.pr e.1 t)) := rfl

/-- Characterization of `IsWeymouthSplitRelaxed`. -/
@[simp, grind =]
lemma isWeymouthSplitRelaxed_iff (s : BidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthSplitRelaxed net s ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
        s.qPos e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) ∧
          s.qNeg e t ≤ weymouthConeBound (net.weymouthConst e) (s.pr e.2 t) (s.pr e.1 t) :=
  Iff.rfl

/-- Every exact bidirectional Weymouth schedule satisfying `IsFlowSplitBi` with nonnegative
pipeline flow constants satisfies `IsWeymouthSplitRelaxed`. -/
theorem IsWeymouthBi.isWeymouthSplitRelaxed {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} (hWey : IsWeymouthBi net s)
    (hSplit : IsFlowSplitBi net M s)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e) :
    IsWeymouthSplitRelaxed net s := by
  intro e he hGam t
  have hKe := hK e he hGam
  have hqEq : s.q e t = weymouthFlow (net.weymouthConst e) (s.pr e.1 t) (s.pr e.2 t) :=
    (weymouth_signed_sq_iff hKe).mp (isWeymouthBi_iff net s |>.mp hWey e he hGam t)
  rw [flowSplitBi_qPos_eq_max hSplit he t, flowSplitBi_qNeg_eq_max hSplit he t]
  refine ⟨max_le ?_ (weymouthConeBound_nonneg hKe _ _),
    max_le ?_ (weymouthConeBound_nonneg hKe _ _)⟩
  · rw [hqEq, weymouthFlow_apply]
    split_ifs with hSq
    · simp
    · exact (neg_nonpos.mpr (mul_nonneg hKe (Real.sqrt_nonneg _))).trans
        (weymouthConeBound_nonneg hKe _ _)
  · have hSwap : -s.q e t = weymouthFlow (net.weymouthConst e) (s.pr e.2 t) (s.pr e.1 t) := by
      rw [hqEq, weymouthFlow_swap, neg_neg]
    rw [hSwap, weymouthFlow_apply]
    split_ifs with hSq
    · simp
    · exact (neg_nonpos.mpr (mul_nonneg hKe (Real.sqrt_nonneg _))).trans
        (weymouthConeBound_nonneg hKe _ _)

end SplitConePredicates

/-- Planar Lorentz second-order cone vector `(pr_m, !₂[q / K, pr_u])` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` associated with Weymouth constant `K`, gas flow `q`, and
adjacent pressures `pr_m, pr_u`. -/
noncomputable def weymouthSOCVec (K q pr_m pr_u : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (pr_m, !₂[q / K, pr_u])

/-- Definitional unfolding of `weymouthSOCVec`. -/
lemma weymouthSOCVec_def (K q pr_m pr_u : ℝ) :
    weymouthSOCVec K q pr_m pr_u = WithLp.toLp 2 (pr_m, !₂[q / K, pr_u]) := rfl

/-- Evaluation formula for `weymouthSOCVec`. -/
@[simp, grind =]
lemma weymouthSOCVec_apply (K q pr_m pr_u : ℝ) :
    weymouthSOCVec K q pr_m pr_u = WithLp.toLp 2 (pr_m, !₂[q / K, pr_u]) := rfl

private lemma norm_fin_two_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- Second-order cone characterization of the relaxed Weymouth inequality: for `0 < K`, `0 ≤ q`,
`0 ≤ pr_u`, and `pr_u ≤ pr_m`, the bound `q ≤ weymouthConeBound K pr_m pr_u` holds if and only if
`weymouthSOCVec K q pr_m pr_u` lies in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem weymouth_relaxed_iff_mem_secondOrderCone {K q pr_m pr_u : ℝ} (hK : 0 < K) (hq : 0 ≤ q)
    (hu : 0 ≤ pr_u) (hmu : pr_u ≤ pr_m) :
    q ≤ weymouthConeBound K pr_m pr_u ↔
      weymouthSOCVec K q pr_m pr_u ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  have hm : 0 ≤ pr_m := hu.trans hmu
  have hDiff : 0 ≤ pr_m ^ 2 - pr_u ^ 2 := by nlinarith
  have hqK : 0 ≤ q / K := div_nonneg hq hK.le
  rw [ProperCone.mem_secondOrderCone_iff, weymouthSOCVec_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_fin_two_pair, Real.sqrt_le_left hm, weymouthConeBound_apply]
  calc
    q ≤ K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2)
      ↔ q / K ≤ Real.sqrt (pr_m ^ 2 - pr_u ^ 2) := by
        rw [div_le_iff₀ hK, mul_comm]
    _ ↔ (q / K) ^ 2 ≤ pr_m ^ 2 - pr_u ^ 2 := Real.le_sqrt hqK hDiff
    _ ↔ (q / K) ^ 2 + pr_u ^ 2 ≤ pr_m ^ 2 := by constructor <;> intro h <;> linarith

/-- For `0 < K`, the relaxed unidirectional Weymouth hypograph
`{(q, pr_m, pr_u) | 0 ≤ q ∧ 0 ≤ pr_u ∧ pr_u ≤ pr_m ∧ q ≤ weymouthConeBound K pr_m pr_u}` is convex
over `ℝ`. -/
theorem convex_weymouthHypograph {K : ℝ} (hK : 0 < K) :
    Convex ℝ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ q ∧ 0 ≤ pr_u ∧ pr_u ≤ pr_m ∧ q ≤ weymouthConeBound K pr_m pr_u} := by
  rintro ⟨q₁, m₁, u₁⟩ ⟨hq₁, hu₁, hmu₁, hB₁⟩ ⟨q₂, m₂, u₂⟩ ⟨hq₂, hu₂, hmu₂, hB₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hq : 0 ≤ a * q₁ + b * q₂ := by nlinarith
  have hu : 0 ≤ a * u₁ + b * u₂ := by nlinarith
  have hmu : a * u₁ + b * u₂ ≤ a * m₁ + b * m₂ := by nlinarith
  refine ⟨hq, hu, hmu, (weymouth_relaxed_iff_mem_secondOrderCone hK hq hu hmu).mpr ?_⟩
  have hMem₁ := (weymouth_relaxed_iff_mem_secondOrderCone hK hq₁ hu₁ hmu₁).mp hB₁
  have hMem₂ := (weymouth_relaxed_iff_mem_secondOrderCone hK hq₂ hu₂ hmu₂).mp hB₂
  have hConv :=
    (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).convex hMem₁ hMem₂ ha hb hab
  have hEq : a • weymouthSOCVec K q₁ m₁ u₁ + b • weymouthSOCVec K q₂ m₂ u₂ =
      weymouthSOCVec K (a * q₁ + b * q₂) (a * m₁ + b * m₂) (a * u₁ + b * u₂) := by
    refine (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective ?_
    ext
    · simp
    · rename_i i
      fin_cases i <;> simp [add_div, mul_div_assoc]
  rwa [← hEq]

/-- Non-convexity of the exact unidirectional Weymouth feasible surface for `0 < K`. -/
theorem not_convex_exactWeymouthUni {K : ℝ} (hK : 0 < K) :
    ¬ Convex ℝ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ q ∧ 0 ≤ pr_u ∧ pr_u ≤ pr_m ∧ q ^ 2 = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} := by
  intro hConv
  have hp₁ : ((0 : ℝ), (5 : ℝ), (5 : ℝ)) ∈ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ q ∧ 0 ≤ pr_u ∧ pr_u ≤ pr_m ∧ q ^ 2 = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} := by simp
  have hp₂ : (4 * K, (5 : ℝ), (3 : ℝ)) ∈ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ q ∧ 0 ≤ pr_u ∧ pr_u ≤ pr_m ∧ q ^ 2 = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} :=
    ⟨by positivity, by norm_num, by norm_num, by ring⟩
  have hMid := hConv hp₁ hp₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hMid
  nlinarith [hMid.2.2.2, sq_pos_of_pos hK]

/-- Non-convexity of the exact signed bidirectional Weymouth feasible surface for `0 < K`. -/
theorem not_convex_exactWeymouthBi {K : ℝ} (hK : 0 < K) :
    ¬ Convex ℝ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ pr_m ∧ 0 ≤ pr_u ∧ q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} := by
  intro hConv
  have hp₁ : ((0 : ℝ), (5 : ℝ), (5 : ℝ)) ∈ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ pr_m ∧ 0 ≤ pr_u ∧ q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} := by simp
  have hp₂ : (4 * K, (5 : ℝ), (3 : ℝ)) ∈ {(q, pr_m, pr_u) : ℝ × ℝ × ℝ |
      0 ≤ pr_m ∧ 0 ≤ pr_u ∧ q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)} := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [abs_of_pos (by positivity)]; ring
  have hMid := hConv hp₁ hp₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
    zero_add] at hMid
  have hEq := hMid.2.2
  rw [abs_of_pos (by positivity)] at hEq
  nlinarith [sq_pos_of_pos hK]

/-! ### 2. First-Order Taylor Linearization and Exact Outer Approximation -/

/-- Fixed Taylor linearization pressure pair `(prSrc, prDst)` representing upstream and downstream
reference pressures along a directed pipeline. -/
@[ext]
structure PressurePoint where
  /-- Upstream (sending-node) linearization pressure. -/
  prSrc : ℝ
  /-- Downstream (receiving-node) linearization pressure. -/
  prDst : ℝ

namespace PressurePoint

/-- Endpoint-reversed pressure point `(pt.prDst, pt.prSrc)`. -/
def swap (pt : PressurePoint) : PressurePoint := ⟨pt.prDst, pt.prSrc⟩

/-- Definitional unfolding of `PressurePoint.swap`. -/
lemma swap_def (pt : PressurePoint) : pt.swap = ⟨pt.prDst, pt.prSrc⟩ := rfl

/-- Upstream coordinate of `pt.swap`. -/
@[simp, grind =]
lemma swap_prSrc (pt : PressurePoint) : pt.swap.prSrc = pt.prDst := rfl

/-- Downstream coordinate of `pt.swap`. -/
@[simp, grind =]
lemma swap_prDst (pt : PressurePoint) : pt.swap.prDst = pt.prSrc := rfl

end PressurePoint

/-- Supporting-hyperplane right-hand side of the first-order Taylor outer approximation of
`weymouthConeBound K` at reference point `pt : PressurePoint`, evaluated at `(pr_m, pr_u)`. -/
noncomputable def weymouthTangentRHS (K : ℝ) (pt : PressurePoint) (pr_m pr_u : ℝ) : ℝ :=
  (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_m -
    (K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_u

/-- Definitional unfolding of `weymouthTangentRHS`. -/
lemma weymouthTangentRHS_def (K : ℝ) (pt : PressurePoint) (pr_m pr_u : ℝ) :
    weymouthTangentRHS K pt pr_m pr_u =
      (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_m -
        (K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_u := rfl

/-- Evaluation formula for `weymouthTangentRHS`. -/
@[simp, grind =]
lemma weymouthTangentRHS_apply (K : ℝ) (pt : PressurePoint) (pr_m pr_u : ℝ) :
    weymouthTangentRHS K pt pr_m pr_u =
      (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_m -
        (K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_u := rfl

/-- Additivity of `weymouthTangentRHS K pt` in the pressure pair `(pr_m, pr_u)`. -/
theorem weymouthTangentRHS_add (K : ℝ) (pt : PressurePoint) (m₁ u₁ m₂ u₂ : ℝ) :
    weymouthTangentRHS K pt (m₁ + m₂) (u₁ + u₂) =
      weymouthTangentRHS K pt m₁ u₁ + weymouthTangentRHS K pt m₂ u₂ := by
  simp only [weymouthTangentRHS_apply]; ring

/-- Scalar homogeneity of `weymouthTangentRHS K pt` in the pressure pair `(pr_m, pr_u)`. -/
theorem weymouthTangentRHS_smul (K : ℝ) (pt : PressurePoint) (c pr_m pr_u : ℝ) :
    weymouthTangentRHS K pt (c * pr_m) (c * pr_u) = c * weymouthTangentRHS K pt pr_m pr_u := by
  simp only [weymouthTangentRHS_apply]; ring

/-- Partial derivative of `weymouthConeBound K` with respect to the upstream pressure `pr_m` at a
valid reference point `0 ≤ pt.prDst < pt.prSrc`. -/
theorem hasDerivAt_weymouthConeBound_fst (K : ℝ) {pt : PressurePoint}
    (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc) :
    HasDerivAt (fun pr_m ↦ weymouthConeBound K pr_m pt.prDst)
      (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) pt.prSrc := by
  have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hQuad : HasDerivAt (fun pr_m : ℝ ↦ pr_m ^ 2 - pt.prDst ^ 2) (2 * pt.prSrc) pt.prSrc := by
    simpa using (hasDerivAt_pow 2 pt.prSrc).sub_const (pt.prDst ^ 2)
  convert (hQuad.sqrt hDiffPos.ne').const_mul K using 1
  · rfl
  · ring

/-- Partial derivative of `weymouthConeBound K` with respect to the downstream pressure `pr_u` at a
valid reference point `0 ≤ pt.prDst < pt.prSrc`. -/
theorem hasDerivAt_weymouthConeBound_snd (K : ℝ) {pt : PressurePoint}
    (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc) :
    HasDerivAt (fun pr_u ↦ weymouthConeBound K pt.prSrc pr_u)
      (-(K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2))) pt.prDst := by
  have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hQuad : HasDerivAt (fun pr_u : ℝ ↦ pt.prSrc ^ 2 - pr_u ^ 2) (-(2 * pt.prDst)) pt.prDst := by
    simpa using (hasDerivAt_pow 2 pt.prDst).const_sub (pt.prSrc ^ 2)
  convert (hQuad.sqrt hDiffPos.ne').const_mul K using 1
  · rfl
  · ring

/-- Euler homogeneity of the Weymouth tangent hyperplane: at any valid reference point
`0 ≤ pt.prDst < pt.prSrc`, `weymouthTangentRHS` touches `weymouthConeBound` exactly at
`(pt.prSrc, pt.prDst)`. -/
theorem weymouthTangentRHS_self (K : ℝ) {pt : PressurePoint}
    (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc) :
    weymouthTangentRHS K pt pt.prSrc pt.prDst = weymouthConeBound K pt.prSrc pt.prDst := by
  have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hSqrtNe : Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hDiffPos).ne'
  rw [weymouthTangentRHS_apply, weymouthConeBound_apply]
  have hSq : pt.prSrc ^ 2 - pt.prDst ^ 2 = Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) ^ 2 :=
    (Real.sq_sqrt hDiffPos.le).symm
  calc
    K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) * pt.prSrc -
        K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) * pt.prDst
      = K * (pt.prSrc ^ 2 - pt.prDst ^ 2) / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by ring
    _ = K * Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) ^ 2 /
          Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by rw [← hSq]
    _ = K * Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by field_simp [hSqrtNe]

/-- First-order Taylor expansion identity: because `weymouthConeBound K` is positively homogeneous
of degree `1`, its first-order Taylor affine polynomial around `(pt.prSrc, pt.prDst)` collapses to
the homogeneous linear form `weymouthTangentRHS K pt pr_m pr_u` with zero constant term. -/
theorem weymouth_firstOrderTaylor_eq_tangentRHS (K : ℝ) {pt : PressurePoint}
    (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc) (pr_m pr_u : ℝ) :
    weymouthConeBound K pt.prSrc pt.prDst +
        (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * (pr_m - pt.prSrc) +
        (-(K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2))) * (pr_u - pt.prDst) =
      weymouthTangentRHS K pt pr_m pr_u := by
  rw [← weymouthTangentRHS_self K hDst hLt, weymouthTangentRHS_apply, weymouthTangentRHS_apply]
  ring

/-- Hyperbolic Lagrange identity underlying outer-approximation soundness and collinearity
tightness of the Weymouth tangent hyperplane. -/
theorem weymouth_cauchySchwarz_identity (pt : PressurePoint) (pr_m pr_u : ℝ) :
    (pt.prSrc * pr_m - pt.prDst * pr_u) ^ 2 -
        (pt.prSrc ^ 2 - pt.prDst ^ 2) * (pr_m ^ 2 - pr_u ^ 2) =
      (pt.prSrc * pr_u - pt.prDst * pr_m) ^ 2 := by
  ring

/-- **Master Outer Linear Approximation Inequality**: for `0 ≤ K`, any valid Taylor point
`0 ≤ pt.prDst < pt.prSrc`, and any physical pressure pair `0 ≤ pr_u ≤ pr_m`, the supporting
hyperplane `weymouthTangentRHS K pt pr_m pr_u` upper-bounds `weymouthConeBound K pr_m pr_u`. -/
theorem weymouthConeBound_le_weymouthTangentRHS {K : ℝ} {pt : PressurePoint} {pr_m pr_u : ℝ}
    (hK : 0 ≤ K) (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc)
    (hu : 0 ≤ pr_u) (hmu : pr_u ≤ pr_m) :
    weymouthConeBound K pr_m pr_u ≤ weymouthTangentRHS K pt pr_m pr_u := by
  have hDiffPt : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hDiffPr : 0 ≤ pr_m ^ 2 - pr_u ^ 2 := by nlinarith
  have hSqrtPos : 0 < Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_pos.mpr hDiffPt
  have hNumNonneg : 0 ≤ pt.prSrc * pr_m - pt.prDst * pr_u := by
    have := mul_le_mul hLt.le hmu hu (hDst.trans hLt.le)
    linarith
  have hProdSq :
      (Real.sqrt (pr_m ^ 2 - pr_u ^ 2) * Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) ^ 2 ≤
        (pt.prSrc * pr_m - pt.prDst * pr_u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDiffPr, Real.sq_sqrt hDiffPt.le]
    nlinarith [weymouth_cauchySchwarz_identity pt pr_m pr_u,
      sq_nonneg (pt.prSrc * pr_u - pt.prDst * pr_m)]
  have hProd :
      Real.sqrt (pr_m ^ 2 - pr_u ^ 2) * Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) ≤
        pt.prSrc * pr_m - pt.prDst * pr_u :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hSqrtPos.le) hNumNonneg).mp hProdSq
  have hDiv : Real.sqrt (pr_m ^ 2 - pr_u ^ 2) ≤
      (pt.prSrc * pr_m - pt.prDst * pr_u) / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) :=
    (le_div_iff₀ hSqrtPos).mpr hProd
  calc
    weymouthConeBound K pr_m pr_u = K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2) := rfl
    _ ≤ K * ((pt.prSrc * pr_m - pt.prDst * pr_u) / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) :=
      mul_le_mul_of_nonneg_left hDiv hK
    _ = weymouthTangentRHS K pt pr_m pr_u := by
      rw [weymouthTangentRHS_apply]; ring

/-- **Exact Ray-Collinearity Tightness**: for `0 < K`, `0 ≤ pt.prDst < pt.prSrc`, and
`0 ≤ pr_u ≤ pr_m`, the Taylor hyperplane `weymouthTangentRHS K pt pr_m pr_u` equals
`weymouthConeBound K pr_m pr_u` if and only if `(pr_m, pr_u)` lies on the ray through
`(pt.prSrc, pt.prDst)`, i.e., `pt.prSrc * pr_u = pt.prDst * pr_m`. -/
theorem weymouthConeBound_eq_weymouthTangentRHS_iff {K : ℝ} {pt : PressurePoint} {pr_m pr_u : ℝ}
    (hK : 0 < K) (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc)
    (hu : 0 ≤ pr_u) (hmu : pr_u ≤ pr_m) :
    weymouthConeBound K pr_m pr_u = weymouthTangentRHS K pt pr_m pr_u ↔
      pt.prSrc * pr_u = pt.prDst * pr_m := by
  have hDiffPt : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hDiffPr : 0 ≤ pr_m ^ 2 - pr_u ^ 2 := by nlinarith
  have hSqrtPos : 0 < Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_pos.mpr hDiffPt
  have hNumNonneg : 0 ≤ pt.prSrc * pr_m - pt.prDst * pr_u := by
    have := mul_le_mul hLt.le hmu hu (hDst.trans hLt.le)
    linarith
  have hRhs : weymouthTangentRHS K pt pr_m pr_u =
      K * ((pt.prSrc * pr_m - pt.prDst * pr_u) / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) := by
    rw [weymouthTangentRHS_apply]; ring
  rw [weymouthConeBound_apply, hRhs, mul_right_inj' hK.ne', eq_div_iff hSqrtPos.ne',
    ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hSqrtPos.le) hNumNonneg,
    mul_pow, Real.sq_sqrt hDiffPr, Real.sq_sqrt hDiffPt.le]
  constructor
  · intro hEq
    have hZeroSq : (pt.prSrc * pr_u - pt.prDst * pr_m) ^ 2 = 0 := by
      linarith [weymouth_cauchySchwarz_identity pt pr_m pr_u]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hZeroSq)
  · intro hCol
    have hZeroSq : (pt.prSrc * pr_u - pt.prDst * pr_m) ^ 2 = 0 := by
      rw [sub_eq_zero.mpr hCol, zero_pow two_ne_zero]
    linarith [weymouth_cauchySchwarz_identity pt pr_m pr_u]

section UniOuterApprox
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ} (net : GasNetwork GNode GSupp GLoad Gen T)

/-- Unidirectional polyhedral Taylor outer approximation of the Weymouth equation on passive
pipelines (`net.gamma e = 1`) over a finite family `pts e` of reference pressure points per
pipeline. -/
def IsWeymouthOuterUni (pts : GNode × GNode → Finset PressurePoint)
    (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ pts e, ∀ t : Fin T,
    s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t)

/-- Definitional unfolding of `IsWeymouthOuterUni`. -/
lemma isWeymouthOuterUni_def (pts : GNode × GNode → Finset PressurePoint)
    (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthOuterUni net pts s =
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ pts e, ∀ t : Fin T,
        s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t)) := rfl

/-- Characterization of `IsWeymouthOuterUni`. -/
@[simp, grind =]
lemma isWeymouthOuterUni_iff (pts : GNode × GNode → Finset PressurePoint)
    (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthOuterUni net pts s ↔
      ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ pts e, ∀ t : Fin T,
        s.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) := Iff.rfl

/-- Convexity of the polyhedral unidirectional Weymouth outer-approximation feasible set over
`ℝ`. -/
theorem convex_isWeymouthOuterUni (pts : GNode × GNode → Finset PressurePoint) :
    Convex ℝ {s : UnidirectionalGasSchedule GNode GSupp T | IsWeymouthOuterUni net pts s} := by
  rintro s₁ hs₁ s₂ hs₂ a b ha hb _ e he hGam pt hpt t
  change a * s₁.q e t + b * s₂.q e t ≤ weymouthTangentRHS (net.weymouthConst e) pt
    (a * s₁.pr e.1 t + b * s₂.pr e.1 t) (a * s₁.pr e.2 t + b * s₂.pr e.2 t)
  rw [weymouthTangentRHS_add, weymouthTangentRHS_smul, weymouthTangentRHS_smul]
  nlinarith [hs₁ e he hGam pt hpt t, hs₂ e he hGam pt hpt t]

/-- Any schedule satisfying the forward Weymouth cone relaxation `IsWeymouthRelaxedFwd` with
`0 ≤ s.pr e.2 t ≤ s.pr e.1 t` and `0 ≤ net.weymouthConst e` satisfies `IsWeymouthOuterUni` for
every valid family of Taylor reference points `0 ≤ pt.prDst < pt.prSrc`. -/
theorem IsWeymouthRelaxedFwd.isWeymouthOuterUni {net : GasNetwork GNode GSupp GLoad Gen T}
    {pts : GNode × GNode → Finset PressurePoint} {s : UnidirectionalGasSchedule GNode GSupp T}
    (hRel : IsWeymouthRelaxedFwd net s)
    (hPr : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      0 ≤ s.pr e.2 t ∧ s.pr e.2 t ≤ s.pr e.1 t)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e)
    (hPts : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ pts e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc) :
    IsWeymouthOuterUni net pts s := by
  intro e he hGam pt hpt t
  obtain ⟨hu, hmu⟩ := hPr e he hGam t
  obtain ⟨hDst, hLt⟩ := hPts e he hGam pt hpt
  exact (hRel e he hGam t).trans
    (weymouthConeBound_le_weymouthTangentRHS (hK e he hGam) hDst hLt hu hmu)

/-- **Unidirectional Outer Relaxation Soundness**: any exact unidirectional Weymouth schedule
(`IsWeymouthUni`) with nonnegative nodal pressures and nonnegative flow constants satisfies the
polyhedral outer approximation `IsWeymouthOuterUni` for every valid family of Taylor points
`0 ≤ pt.prDst < pt.prSrc`. -/
theorem IsWeymouthUni.isWeymouthOuterUni {net : GasNetwork GNode GSupp GLoad Gen T}
    {pts : GNode × GNode → Finset PressurePoint} {s : UnidirectionalGasSchedule GNode GSupp T}
    (hWey : IsWeymouthUni net s)
    (hPr : ∀ (m : GNode) (t : Fin T), 0 ≤ s.pr m t)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e)
    (hPts : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ pts e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc) :
    IsWeymouthOuterUni net pts s := by
  intro e he hGam pt hpt t
  have hEq := isWeymouthUni_iff net s |>.mp hWey e he hGam t
  have hKe := hK e he hGam
  rcases eq_or_lt_of_le hKe with hK0 | hKPos
  · rw [← hK0] at hEq ⊢
    have hq0 : s.q e t = 0 := sq_eq_zero_iff.mp (by linear_combination hEq)
    simp [hq0]
  · have hSqLe : s.pr e.2 t ^ 2 ≤ s.pr e.1 t ^ 2 := by
      have := nonneg_of_mul_nonneg_right (hEq ▸ sq_nonneg (s.q e t)) (sq_pos_of_pos hKPos)
      linarith
    have hmu : s.pr e.2 t ≤ s.pr e.1 t :=
      (sq_le_sq₀ (hPr e.2 t) (hPr e.1 t)).mp hSqLe
    obtain ⟨hDst, hLt⟩ := hPts e he hGam pt hpt
    exact (hWey.isWeymouthRelaxedFwd hK e he hGam t).trans
      (weymouthConeBound_le_weymouthTangentRHS hKe hDst hLt (hPr e.2 t) hmu)

end UniOuterApprox

/-! ### 3. Physics Violations of Untightened Outer Approximation and Convexity Obstructions -/

/-- **Reverse-Pressure Green-Region Violation**: for `0 < K`, any finite nonempty set `pts` of
valid Taylor points `0 < pt.prDst < pt.prSrc`, and any downstream pressure `0 < pr_u`, there exist
an upstream pressure `0 < pr_m < pr_u` (so `pr_m ^ 2 - pr_u ^ 2 < 0` has flipped sign) and a
strictly positive gas flow `0 < q` satisfying all untightened Taylor hyperplanes in `pts`. -/
theorem untightened_exists_reversePressure_posFlow {K pr_u : ℝ} {pts : Finset PressurePoint}
    (hK : 0 < K) (hNonempty : pts.Nonempty)
    (hPts : ∀ pt ∈ pts, 0 < pt.prDst ∧ pt.prDst < pt.prSrc) (hu : 0 < pr_u) :
    ∃ pr_m q : ℝ, 0 < pr_m ∧ pr_m < pr_u ∧ pr_m ^ 2 - pr_u ^ 2 < 0 ∧ 0 < q ∧
      ∀ pt ∈ pts, q ≤ weymouthTangentRHS K pt pr_m pr_u := by
  let rMax : ℝ := pts.sup' hNonempty (fun pt ↦ pt.prDst / pt.prSrc)
  have hrMaxLt : rMax < 1 :=
    (Finset.sup'_lt_iff hNonempty).mpr fun pt hpt ↦ by
      obtain ⟨hDst, hLt⟩ := hPts pt hpt
      exact (div_lt_one (hDst.trans hLt)).mpr hLt
  have hrMaxPos : 0 < rMax := by
    obtain ⟨pt₀, hpt₀⟩ := hNonempty
    obtain ⟨hDst₀, hLt₀⟩ := hPts pt₀ hpt₀
    exact (div_pos hDst₀ (hDst₀.trans hLt₀)).trans_le
      (Finset.le_sup' (fun pt : PressurePoint ↦ pt.prDst / pt.prSrc) hpt₀)
  let pr_m : ℝ := ((rMax + 1) / 2) * pr_u
  have hmPos : 0 < pr_m := mul_pos (by linarith) hu
  have hmLt : pr_m < pr_u := mul_lt_of_lt_one_left hu (by linarith)
  have hRhsPos : ∀ pt ∈ pts, 0 < weymouthTangentRHS K pt pr_m pr_u := by
    intro pt hpt
    obtain ⟨hDst, hLt⟩ := hPts pt hpt
    have hSrcPos : 0 < pt.prSrc := hDst.trans hLt
    have hRatioLe : pt.prDst / pt.prSrc ≤ rMax :=
      Finset.le_sup' (fun p : PressurePoint ↦ p.prDst / p.prSrc) hpt
    have hRatioLt : pt.prDst / pt.prSrc < (rMax + 1) / 2 := by linarith
    have hCross : pt.prDst * pr_u < pt.prSrc * pr_m := by
      have hMul := mul_lt_mul_of_pos_right hRatioLt hu
      have hLhs : pt.prSrc * ((pt.prDst / pt.prSrc) * pr_u) = pt.prDst * pr_u := by
        field_simp [hSrcPos.ne']
      have hMulSrc := mul_lt_mul_of_pos_left hMul hSrcPos
      rwa [hLhs] at hMulSrc
    have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
    have hSqrtPos : 0 < Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_pos.mpr hDiffPos
    rw [weymouthTangentRHS_apply]
    have : weymouthTangentRHS K pt pr_m pr_u =
        K * (pt.prSrc * pr_m - pt.prDst * pr_u) / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by
      rw [weymouthTangentRHS_apply]; ring
    rw [← weymouthTangentRHS_apply, this]
    exact div_pos (mul_pos hK (sub_pos.mpr hCross)) hSqrtPos
  let q : ℝ := pts.inf' hNonempty (fun pt ↦ weymouthTangentRHS K pt pr_m pr_u)
  have hqPos : 0 < q := (Finset.lt_inf'_iff hNonempty).mpr hRhsPos
  exact ⟨pr_m, q, hmPos, hmLt, by nlinarith, hqPos,
    fun pt hpt ↦ Finset.inf'_le (fun p ↦ weymouthTangentRHS K p pr_m pr_u) hpt⟩

/-- **Equal-Pressure Vertical-Axis Violation**: for `0 < K`, any finite nonempty set `pts` of valid
Taylor points `0 ≤ pt.prDst < pt.prSrc`, and any positive nodal pressure `0 < pr`, there exists a
strictly positive flow `0 < q` feasible for all Taylor hyperplanes at `(pr, pr)` despite zero
pressure difference `pr ^ 2 - pr ^ 2 = 0`. -/
theorem untightened_exists_equalPressure_posFlow {K pr : ℝ} {pts : Finset PressurePoint}
    (hK : 0 < K) (hNonempty : pts.Nonempty)
    (hPts : ∀ pt ∈ pts, 0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc) (hpr : 0 < pr) :
    ∃ q : ℝ, 0 < q ∧ ∀ pt ∈ pts, q ≤ weymouthTangentRHS K pt pr pr := by
  have hRhsPos : ∀ pt ∈ pts, 0 < weymouthTangentRHS K pt pr pr := by
    intro pt hpt
    obtain ⟨hDst, hLt⟩ := hPts pt hpt
    have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
    have hSqrtPos : 0 < Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_pos.mpr hDiffPos
    have hEq : weymouthTangentRHS K pt pr pr =
        K * (pt.prSrc - pt.prDst) * pr / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := by
      rw [weymouthTangentRHS_apply]; ring
    rw [hEq]
    exact div_pos (mul_pos (mul_pos hK (sub_pos.mpr hLt)) hpr) hSqrtPos
  refine ⟨pts.inf' hNonempty (fun pt ↦ weymouthTangentRHS K pt pr pr),
    (Finset.lt_inf'_iff hNonempty).mpr hRhsPos,
    fun pt hpt ↦ Finset.inf'_le (fun p ↦ weymouthTangentRHS K p pr pr) hpt⟩

/-- **Convex-Hull Zero-Flow Horizontal-Axis Obstruction**: for any `0 < K`, every convex set
`S ⊆ ℝ × ℝ × ℝ` containing all exact bidirectional Weymouth triples `(q, pr_m, pr_u)` on the
pressure box `[5, 15] × [5, 15]` necessarily contains `(0, 11, 10)`, which has zero gas flow `q = 0`
at strictly positive pressure difference `11 > 10` and violates the exact Weymouth equation. -/
theorem convex_relaxation_contains_zeroFlow_posPressureDiff {K : ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hK : 0 < K) (hConv : Convex ℝ S)
    (hContains : ∀ q pr_m pr_u : ℝ, 5 ≤ pr_m → pr_m ≤ 15 → 5 ≤ pr_u → pr_u ≤ 15 →
      q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) → (q, pr_m, pr_u) ∈ S) :
    ((0 : ℝ), (11 : ℝ), (10 : ℝ)) ∈ S ∧
      (0 : ℝ) * |(0 : ℝ)| ≠ K ^ 2 * ((11 : ℝ) ^ 2 - (10 : ℝ) ^ 2) := by
  have hp₁ : (12 * K, (13 : ℝ), (5 : ℝ)) ∈ S := by
    refine hContains (12 * K) 13 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [abs_of_pos (by positivity)]
    ring
  have hp₂ : (-(12 * K), (9 : ℝ), (15 : ℝ)) ∈ S := by
    refine hContains (-(12 * K)) 9 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [abs_neg, abs_of_pos (by positivity)]
    ring
  have hMid := hConv hp₁ hp₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hMidEq : (1 / 2 : ℝ) • (12 * K, (13 : ℝ), (5 : ℝ)) +
      (1 / 2 : ℝ) • (-(12 * K), (9 : ℝ), (15 : ℝ)) = ((0 : ℝ), (11 : ℝ), (10 : ℝ)) := by
    ext <;> simp <;> ring
  rw [hMidEq] at hMid
  refine ⟨hMid, ?_⟩
  intro hFalse
  nlinarith [sq_pos_of_pos hK]

/-- **Unbounded Weymouth Slope Near Zero Pressure Difference**: for any `0 < K`, `0 < pr_u`, finite
slope `0 < M`, and tolerance `0 < ε`, there exists `pr_m ∈ (pr_u, pr_u + ε)` such that the linear
bound `M * (pr_m - pr_u)` strictly underestimates the true Weymouth flow
`weymouthConeBound K pr_m pr_u`. -/
theorem exists_smallPressureDiff_gt_linearSlope {K pr_u M ε : ℝ}
    (hK : 0 < K) (hu : 0 < pr_u) (hM : 0 < M) (hε : 0 < ε) :
    ∃ pr_m : ℝ, pr_u < pr_m ∧ pr_m < pr_u + ε ∧
      M * (pr_m - pr_u) < weymouthConeBound K pr_m pr_u := by
  let d : ℝ := min (ε / 2) (K ^ 2 * pr_u / M ^ 2)
  have hdPos : 0 < d := lt_min (by positivity) (by positivity)
  have hdLtEps : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdBound : M ^ 2 * d ≤ K ^ 2 * pr_u := by
    have hLe : d ≤ K ^ 2 * pr_u / M ^ 2 := min_le_right _ _
    have hMul := mul_le_mul_of_nonneg_left hLe (sq_nonneg M)
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos hM).ne'] at hMul
  refine ⟨pr_u + d, by linarith, by linarith, ?_⟩
  have hSub : pr_u + d - pr_u = d := by ring
  rw [hSub]
  have hDiffEq : (pr_u + d) ^ 2 - pr_u ^ 2 = d * (2 * pr_u + d) := by ring
  have hSqLt : (M * d) ^ 2 < weymouthConeBound K (pr_u + d) pr_u ^ 2 := by
    rw [sq_weymouthConeBound (by nlinarith), hDiffEq]
    have hStrict : M ^ 2 * d < K ^ 2 * (2 * pr_u + d) := by nlinarith [sq_pos_of_pos hK]
    have hMulD := mul_lt_mul_of_pos_right hStrict hdPos
    linarith [show M ^ 2 * d * d = (M * d) ^ 2 by ring,
      show K ^ 2 * (2 * pr_u + d) * d = K ^ 2 * (d * (2 * pr_u + d)) by ring]
  by_contra hNotLt
  push Not at hNotLt
  have hSqGe := pow_le_pow_left₀ (weymouthConeBound_nonneg hK.le _ _) hNotLt 2
  linarith

/-- **Uniform Linear Slope Bound Above a Positive Pressure-Difference Threshold**: once
`pr_u + δ ≤ pr_m ≤ prMax` for `0 < δ`, any constant `M ≥ K * √(2 * prMax / δ)` satisfies
`weymouthConeBound K pr_m pr_u ≤ M * (pr_m - pr_u)`. -/
theorem weymouthConeBound_le_linearSlope_of_gap {K pr_u pr_m prMax δ M : ℝ}
    (hK : 0 ≤ K) (hu : 0 ≤ pr_u) (hδ : 0 < δ) (hGap : pr_u + δ ≤ pr_m) (hMax : pr_m ≤ prMax)
    (hM : K * Real.sqrt (2 * prMax / δ) ≤ M) :
    weymouthConeBound K pr_m pr_u ≤ M * (pr_m - pr_u) := by
  have hd : δ ≤ pr_m - pr_u := by linarith
  have hdPos : 0 < pr_m - pr_u := hδ.trans_le hd
  have hMaxNonneg : 0 ≤ prMax := (hu.trans (by linarith)).trans hMax
  have hSumLe : pr_m + pr_u ≤ 2 * prMax := by linarith
  have hRatioGeOne : 1 ≤ (pr_m - pr_u) / δ := (one_le_div hδ).mpr hd
  have hQuadLe : pr_m ^ 2 - pr_u ^ 2 ≤ (2 * prMax / δ) * (pr_m - pr_u) ^ 2 := by
    calc
      pr_m ^ 2 - pr_u ^ 2 = (pr_m - pr_u) * (pr_m + pr_u) := by ring
      _ ≤ (pr_m - pr_u) * (2 * prMax) :=
        mul_le_mul_of_nonneg_left hSumLe hdPos.le
      _ = (pr_m - pr_u) * (2 * prMax) * 1 := by ring
      _ ≤ (pr_m - pr_u) * (2 * prMax) * ((pr_m - pr_u) / δ) :=
        mul_le_mul_of_nonneg_left hRatioGeOne (by positivity)
      _ = (2 * prMax / δ) * (pr_m - pr_u) ^ 2 := by ring
  have hSqrtLe : Real.sqrt (pr_m ^ 2 - pr_u ^ 2) ≤
      Real.sqrt (2 * prMax / δ) * (pr_m - pr_u) := by
    calc
      Real.sqrt (pr_m ^ 2 - pr_u ^ 2) ≤ Real.sqrt ((2 * prMax / δ) * (pr_m - pr_u) ^ 2) :=
        Real.sqrt_le_sqrt hQuadLe
      _ = Real.sqrt (2 * prMax / δ) * Real.sqrt ((pr_m - pr_u) ^ 2) :=
        Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * prMax / δ) * (pr_m - pr_u) := by rw [Real.sqrt_sq hdPos.le]
  calc
    weymouthConeBound K pr_m pr_u = K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2) := rfl
    _ ≤ K * (Real.sqrt (2 * prMax / δ) * (pr_m - pr_u)) := mul_le_mul_of_nonneg_left hSqrtLe hK
    _ = (K * Real.sqrt (2 * prMax / δ)) * (pr_m - pr_u) := by ring
    _ ≤ M * (pr_m - pr_u) := mul_le_mul_of_nonneg_right hM hdPos.le

/-! ### 4. Bidirectional Big-$M$ Taylor Outer Approximation and Node-Ordering Discrepancy -/

section BiOuterApprox
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ} (net : GasNetwork GNode GSupp GLoad Gen T)

/-- Literal bidirectional Big-$M$ Taylor outer approximation from the compiled source: restricts the
forward `qPos` Taylor planes to pipelines `e` with `e.2 < e.1` (`m > u`) and the reverse `qNeg`
Taylor planes to pipelines `e` with `e.1 < e.2` (`m < u`), using a single shared point family `pts`
with swapped radicands `pt.swap`. -/
def IsLiteralWeymouthOuterBi [LT GNode] (M : ℝ) (pts : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, net.gamma e = 1 → e.2 < e.1 → ∀ pt ∈ pts e, ∀ t : Fin T,
    s.qPos e t ≤
      weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) + M * (1 - s.y e t)) ∧
    (∀ e ∈ net.pipelines, net.gamma e = 1 → e.1 < e.2 → ∀ pt ∈ pts e, ∀ t : Fin T,
      s.qNeg e t ≤
        weymouthTangentRHS (net.weymouthConst e) pt.swap (s.pr e.2 t) (s.pr e.1 t) + M * s.y e t)

/-- Definitional unfolding of `IsLiteralWeymouthOuterBi`. -/
lemma isLiteralWeymouthOuterBi_def [LT GNode] (M : ℝ) (pts : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthOuterBi net M pts s =
      ((∀ e ∈ net.pipelines, net.gamma e = 1 → e.2 < e.1 → ∀ pt ∈ pts e, ∀ t : Fin T,
          s.qPos e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) +
            M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → e.1 < e.2 → ∀ pt ∈ pts e, ∀ t : Fin T,
          s.qNeg e t ≤ weymouthTangentRHS (net.weymouthConst e) pt.swap (s.pr e.2 t) (s.pr e.1 t) +
            M * s.y e t)) := rfl

/-- Characterization of `IsLiteralWeymouthOuterBi`. -/
@[simp, grind =]
lemma isLiteralWeymouthOuterBi_iff [LT GNode] (M : ℝ) (pts : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthOuterBi net M pts s ↔
      (∀ e ∈ net.pipelines, net.gamma e = 1 → e.2 < e.1 → ∀ pt ∈ pts e, ∀ t : Fin T,
          s.qPos e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) +
            M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → e.1 < e.2 → ∀ pt ∈ pts e, ∀ t : Fin T,
          s.qNeg e t ≤ weymouthTangentRHS (net.weymouthConst e) pt.swap (s.pr e.2 t) (s.pr e.1 t) +
            M * s.y e t) := Iff.rfl

/-- No single `PressurePoint` can simultaneously give strictly positive forward and reverse square
radicands `0 < pt.prSrc ^ 2 - pt.prDst ^ 2` and `0 < pt.prDst ^ 2 - pt.prSrc ^ 2`. -/
theorem not_both_radicands_pos (pt : PressurePoint) :
    ¬ (0 < pt.prSrc ^ 2 - pt.prDst ^ 2 ∧ 0 < pt.prDst ^ 2 - pt.prSrc ^ 2) := by
  rintro ⟨h₁, h₂⟩
  linarith

/-- In any `Preorder GNode`, on a pipeline `e = (m, u)` with `e.1 < e.2` (`m < u`),
`IsLiteralWeymouthOuterBi` places zero upper bound on `s.qPos e t`: replacing `s.qPos e t` by any
arbitrary real value `v : ℝ` preserves `IsLiteralWeymouthOuterBi`. -/
theorem literalWeymouthOuterBi_unconstrained_qPos_of_lt [Preorder GNode] [DecidableEq GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ} {pts : GNode × GNode → Finset PressurePoint}
    {s : BidirectionalGasSchedule GNode GSupp T} (hLit : IsLiteralWeymouthOuterBi net M pts s)
    {e : GNode × GNode} (he : e.1 < e.2) (t : Fin T) (v : ℝ) :
    IsLiteralWeymouthOuterBi net M pts
      { s with qPos := fun e' t' ↦ if e' = e ∧ t' = t then v else s.qPos e' t' } := by
  refine ⟨fun e' he' hGam hGt pt hpt t' ↦ ?_, hLit.2⟩
  have hNe : e' ≠ e := fun hEq ↦ lt_asymm he (hEq ▸ hGt)
  simp only [hNe, false_and, ↓reduceIte]
  exact hLit.1 e' he' hGam hGt pt hpt t'

/-- Symmetrically, in any `Preorder GNode`, on a pipeline `e = (m, u)` with `e.2 < e.1` (`m > u`),
`IsLiteralWeymouthOuterBi` places zero upper bound on `s.qNeg e t`: replacing `s.qNeg e t` by any
arbitrary real value `v : ℝ` preserves `IsLiteralWeymouthOuterBi`. -/
theorem literalWeymouthOuterBi_unconstrained_qNeg_of_gt [Preorder GNode] [DecidableEq GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ} {pts : GNode × GNode → Finset PressurePoint}
    {s : BidirectionalGasSchedule GNode GSupp T} (hLit : IsLiteralWeymouthOuterBi net M pts s)
    {e : GNode × GNode} (he : e.2 < e.1) (t : Fin T) (v : ℝ) :
    IsLiteralWeymouthOuterBi net M pts
      { s with qNeg := fun e' t' ↦ if e' = e ∧ t' = t then v else s.qNeg e' t' } := by
  refine ⟨hLit.1, fun e' he' hGam hLt pt hpt t' ↦ ?_⟩
  have hNe : e' ≠ e := fun hEq ↦ lt_asymm he (hEq ▸ hLt)
  simp only [hNe, false_and, ↓reduceIte]
  exact hLit.2 e' he' hGam hLt pt hpt t'

/-- Physically repaired bidirectional Big-$M$ Taylor outer approximation of the Weymouth equation:
across **all** passive pipelines `e ∈ net.pipelines` (`net.gamma e = 1`), `ptsFwd e` bounds forward
flow `s.qPos e t` at `(s.pr e.1 t, s.pr e.2 t)` relaxed by `M * (1 - s.y e t)`, and `ptsRev e`
bounds reverse flow `s.qNeg e t` at `(s.pr e.2 t, s.pr e.1 t)` relaxed by `M * s.y e t`. -/
def IsWeymouthOuterBi (M : ℝ) (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e, ∀ t : Fin T,
    s.qPos e t ≤
      weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) + M * (1 - s.y e t)) ∧
    (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e, ∀ t : Fin T,
      s.qNeg e t ≤
        weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.2 t) (s.pr e.1 t) + M * s.y e t)

/-- Definitional unfolding of `IsWeymouthOuterBi`. -/
lemma isWeymouthOuterBi_def (M : ℝ) (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthOuterBi net M ptsFwd ptsRev s =
      ((∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e, ∀ t : Fin T,
          s.qPos e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) +
            M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e, ∀ t : Fin T,
          s.qNeg e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.2 t) (s.pr e.1 t) +
            M * s.y e t)) := rfl

/-- Characterization of `IsWeymouthOuterBi`. -/
@[simp, grind =]
lemma isWeymouthOuterBi_iff (M : ℝ) (ptsFwd ptsRev : GNode × GNode → Finset PressurePoint)
    (s : BidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthOuterBi net M ptsFwd ptsRev s ↔
      (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e, ∀ t : Fin T,
          s.qPos e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.1 t) (s.pr e.2 t) +
            M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e, ∀ t : Fin T,
          s.qNeg e t ≤ weymouthTangentRHS (net.weymouthConst e) pt (s.pr e.2 t) (s.pr e.1 t) +
            M * s.y e t) := Iff.rfl

private lemma inactive_tangent_bigM_nonneg {K pr_hi pr_lo prMax M : ℝ} {pt : PressurePoint}
    (hK : 0 ≤ K) (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc)
    (hHi : 0 ≤ pr_hi) (hLoMax : pr_lo ≤ prMax)
    (hM : (K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * prMax ≤ M) :
    0 ≤ weymouthTangentRHS K pt pr_hi pr_lo + M := by
  have hDiffPos : 0 < pt.prSrc ^ 2 - pt.prDst ^ 2 := by nlinarith
  have hSqrtPos : 0 < Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) := Real.sqrt_pos.mpr hDiffPos
  have hCoeffSrc : 0 ≤ K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) :=
    div_nonneg (mul_nonneg hK (hDst.trans hLt.le)) hSqrtPos.le
  have hCoeffDst : 0 ≤ K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2) :=
    div_nonneg (mul_nonneg hK hDst) hSqrtPos.le
  have hTerm1 : 0 ≤ (K * pt.prSrc / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_hi :=
    mul_nonneg hCoeffSrc hHi
  have hTerm2 : (K * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) * pr_lo ≤ M :=
    (mul_le_mul_of_nonneg_left hLoMax hCoeffDst).trans hM
  rw [weymouthTangentRHS_apply]
  linarith

private lemma active_sq_le_tangent {K qDir pr_hi pr_lo : ℝ} {pt : PressurePoint}
    (hK : 0 ≤ K) (hSq : qDir ^ 2 = K ^ 2 * (pr_hi ^ 2 - pr_lo ^ 2))
    (hHi : 0 ≤ pr_hi) (hLo : 0 ≤ pr_lo) (hDst : 0 ≤ pt.prDst) (hLt : pt.prDst < pt.prSrc)
    (hRel : qDir ≤ weymouthConeBound K pr_hi pr_lo) :
    qDir ≤ weymouthTangentRHS K pt pr_hi pr_lo := by
  rcases eq_or_lt_of_le hK with hK0 | hKPos
  · rw [← hK0] at hSq ⊢
    have hq0 : qDir = 0 := sq_eq_zero_iff.mp (by linear_combination hSq)
    simp [hq0]
  · have hSqLe : pr_lo ^ 2 ≤ pr_hi ^ 2 := by
      have := nonneg_of_mul_nonneg_right (hSq ▸ sq_nonneg qDir) (sq_pos_of_pos hKPos)
      linarith
    exact hRel.trans
      (weymouthConeBound_le_weymouthTangentRHS hK hDst hLt hLo ((sq_le_sq₀ hLo hHi).mp hSqLe))

/-- Any bidirectional schedule satisfying the split cone relaxation `IsWeymouthSplitRelaxed`,
`IsFlowSplitBi`, directional pressure ordering (`s.y e t = 1 → s.pr e.2 t ≤ s.pr e.1 t` and
`s.y e t = 0 → s.pr e.1 t ≤ s.pr e.2 t`), and `0 ≤ s.pr m t ≤ net.prMax m` satisfies
`IsWeymouthOuterBi` whenever `M` dominates the negative tangent terms on `[0, prMax]`. -/
theorem IsWeymouthSplitRelaxed.isWeymouthOuterBi {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hRel : IsWeymouthSplitRelaxed net s) (hSplit : IsFlowSplitBi net M s)
    (hOrder : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      (s.y e t = 1 → s.pr e.2 t ≤ s.pr e.1 t) ∧ (s.y e t = 0 → s.pr e.1 t ≤ s.pr e.2 t))
    (hPr : ∀ (m : GNode) (t : Fin T), 0 ≤ s.pr m t ∧ s.pr m t ≤ net.prMax m)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e)
    (hPtsFwd : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hPtsRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hMFwd : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e,
      (net.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.prMax e.2 ≤ M)
    (hMRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      (net.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.prMax e.1 ≤ M) :
    IsWeymouthOuterBi net M ptsFwd ptsRev s := by
  have hSplitIff := isFlowSplitBi_iff net M s |>.mp hSplit
  refine ⟨fun e he hGam pt hpt t ↦ ?_, fun e he hGam pt hpt t ↦ ?_⟩
  · obtain ⟨hDst, hLt⟩ := hPtsFwd e he hGam pt hpt
    rcases hSplitIff.2.2.2.2.2.2 e he t with hy0 | hy1
    · obtain ⟨hp0, hpM⟩ := hSplitIff.2.1 e he t
      rw [hy0, mul_zero] at hpM
      rw [le_antisymm hpM hp0, hy0, sub_zero, mul_one]
      exact inactive_tangent_bigM_nonneg (hK e he hGam) hDst hLt (hPr e.1 t).1 (hPr e.2 t).2
        (hMFwd e he hGam pt hpt)
    · rw [hy1, sub_self, mul_zero, add_zero]
      exact (hRel e he hGam t).1.trans (weymouthConeBound_le_weymouthTangentRHS (hK e he hGam)
        hDst hLt (hPr e.2 t).1 ((hOrder e he hGam t).1 hy1))
  · obtain ⟨hDst, hLt⟩ := hPtsRev e he hGam pt hpt
    rcases hSplitIff.2.2.2.2.2.2 e he t with hy0 | hy1
    · rw [hy0, mul_zero, add_zero]
      exact (hRel e he hGam t).2.trans (weymouthConeBound_le_weymouthTangentRHS (hK e he hGam)
        hDst hLt (hPr e.1 t).1 ((hOrder e he hGam t).2 hy0))
    · obtain ⟨hn0, hnM⟩ := hSplitIff.2.2.1 e he t
      rw [hy1, sub_self, mul_zero] at hnM
      rw [le_antisymm hnM hn0, hy1, mul_one]
      exact inactive_tangent_bigM_nonneg (hK e he hGam) hDst hLt (hPr e.2 t).1 (hPr e.1 t).2
        (hMRev e he hGam pt hpt)

/-- **Bidirectional Outer Relaxation Soundness**: every exact bidirectional Weymouth schedule
(`IsWeymouthBi` and `IsFlowSplitBi`) with `0 ≤ s.pr m t ≤ net.prMax m` and `0 ≤ net.weymouthConst e`
satisfies the repaired Big-$M$ Taylor outer approximation `IsWeymouthOuterBi` for all valid forward
and reverse Taylor points whenever `M` dominates the negative tangent terms on `[0, prMax]`. -/
theorem IsWeymouthBi.isWeymouthOuterBi {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hWey : IsWeymouthBi net s) (hSplit : IsFlowSplitBi net M s)
    (hPr : ∀ (m : GNode) (t : Fin T), 0 ≤ s.pr m t ∧ s.pr m t ≤ net.prMax m)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e)
    (hPtsFwd : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hPtsRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hMFwd : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsFwd e,
      (net.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.prMax e.2 ≤ M)
    (hMRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      (net.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.prMax e.1 ≤ M) :
    IsWeymouthOuterBi net M ptsFwd ptsRev s := by
  have hSplitIff := isFlowSplitBi_iff net M s |>.mp hSplit
  have hRel := hWey.isWeymouthSplitRelaxed hSplit hK
  refine ⟨fun e he hGam pt hpt t ↦ ?_, fun e he hGam pt hpt t ↦ ?_⟩
  · obtain ⟨hDst, hLt⟩ := hPtsFwd e he hGam pt hpt
    have hKe := hK e he hGam
    rcases hSplitIff.2.2.2.2.2.2 e he t with hy0 | hy1
    · obtain ⟨hp0, hpM⟩ := hSplitIff.2.1 e he t
      rw [hy0, mul_zero] at hpM
      rw [le_antisymm hpM hp0, hy0, sub_zero, mul_one]
      exact inactive_tangent_bigM_nonneg hKe hDst hLt (hPr e.1 t).1 (hPr e.2 t).2
        (hMFwd e he hGam pt hpt)
    · rw [hy1, sub_self, mul_zero, add_zero]
      obtain ⟨hn0, hnM⟩ := hSplitIff.2.2.1 e he t
      rw [hy1, sub_self, mul_zero] at hnM
      have hqEq : s.q e t = s.qPos e t := by linarith [hSplitIff.1 e he t, le_antisymm hnM hn0]
      have hp0 := (hSplitIff.2.1 e he t).1
      have hWeyEq := isWeymouthBi_iff net s |>.mp hWey e he hGam t
      rw [hqEq, abs_of_nonneg hp0, ← sq] at hWeyEq
      exact active_sq_le_tangent hKe hWeyEq (hPr e.1 t).1 (hPr e.2 t).1 hDst hLt
        (hRel e he hGam t).1
  · obtain ⟨hDst, hLt⟩ := hPtsRev e he hGam pt hpt
    have hKe := hK e he hGam
    rcases hSplitIff.2.2.2.2.2.2 e he t with hy0 | hy1
    · rw [hy0, mul_zero, add_zero]
      obtain ⟨hp0, hpM⟩ := hSplitIff.2.1 e he t
      rw [hy0, mul_zero] at hpM
      have hqEq : s.q e t = -s.qNeg e t := by linarith [hSplitIff.1 e he t, le_antisymm hpM hp0]
      have hn0 := (hSplitIff.2.2.1 e he t).1
      have hWeyEq := isWeymouthBi_iff net s |>.mp hWey e he hGam t
      rw [hqEq, abs_neg, abs_of_nonneg hn0] at hWeyEq
      have hRevSq : s.qNeg e t ^ 2 =
          net.weymouthConst e ^ 2 * (s.pr e.2 t ^ 2 - s.pr e.1 t ^ 2) := by
        linear_combination -hWeyEq
      exact active_sq_le_tangent hKe hRevSq (hPr e.2 t).1 (hPr e.1 t).1 hDst hLt
        (hRel e he hGam t).2
    · obtain ⟨hn0, hnM⟩ := hSplitIff.2.2.1 e he t
      rw [hy1, sub_self, mul_zero] at hnM
      rw [le_antisymm hnM hn0, hy1, mul_one]
      exact inactive_tangent_bigM_nonneg hKe hDst hLt (hPr e.2 t).1 (hPr e.1 t).2
        (hMRev e he hGam pt hpt)

/-- Canonical unidirectional-to-bidirectional embedding for polyhedral Taylor outer approximations:
if `s` satisfies `IsWeymouthOuterUni net ptsFwd s` and `M` dominates the deactivated reverse tangent
terms on `[0, prMax]`, then `s.toBidirectional Z` satisfies
`IsWeymouthOuterBi net M ptsFwd ptsRev`. -/
theorem IsWeymouthOuterUni.toBidirectional_isWeymouthOuterBi [DecidableEq GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {ptsFwd ptsRev : GNode × GNode → Finset PressurePoint}
    {s : UnidirectionalGasSchedule GNode GSupp T} (Z : Finset (GNode × GNode))
    (hOuter : IsWeymouthOuterUni net ptsFwd s)
    (hPr : ∀ (m : GNode) (t : Fin T), 0 ≤ s.pr m t ∧ s.pr m t ≤ net.prMax m)
    (hK : ∀ e ∈ net.pipelines, net.gamma e = 1 → 0 ≤ net.weymouthConst e)
    (hPtsRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc)
    (hMRev : ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ pt ∈ ptsRev e,
      (net.weymouthConst e * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        net.prMax e.1 ≤ M) :
    IsWeymouthOuterBi net M ptsFwd ptsRev (s.toBidirectional Z) := by
  refine ⟨fun e he hGam pt hpt t ↦ ?_, fun e he hGam pt hpt t ↦ ?_⟩
  · simp only [UnidirectionalGasSchedule.toBidirectional_qPos,
      UnidirectionalGasSchedule.toBidirectional_pr, UnidirectionalGasSchedule.toBidirectional_y,
      sub_self, mul_zero, add_zero]
    exact hOuter e he hGam pt hpt t
  · obtain ⟨hDst, hLt⟩ := hPtsRev e he hGam pt hpt
    simp only [UnidirectionalGasSchedule.toBidirectional_qNeg, Pi.zero_apply,
      UnidirectionalGasSchedule.toBidirectional_pr, UnidirectionalGasSchedule.toBidirectional_y,
      mul_one]
    exact inactive_tangent_bigM_nonneg (hK e he hGam) hDst hLt (hPr e.2 t).1 (hPr e.1 t).2
      (hMRev e he hGam pt hpt)

end BiOuterApprox

/-! ### Concrete Two-Node Counterexample and Repaired Non-Vacuity Witness -/

/-- Concrete single-period two-node (`Fin 2`, `T = 1`) gas network with one-way passive pipeline
`(0, 1)` (`0 < 1`, `Γ = 1`, `K = 1`, `S = 1`, `H0 = 4`, `1 ≤ pr ≤ 6`), supplier at node `0`
(`gMax = 20`), and gas demand `9` at node `1`. -/
def twoNodeOrderGasNetwork : GasNetwork (Fin 2) Unit Unit Empty 1 :=
  ⟨{(0, 1)}, fun m ↦ if m = 0 then {()} else ∅, fun _ ↦ ∅, fun m ↦ if m = 1 then {()} else ∅,
    fun _ ↦ 1, fun _ ↦ 20, fun _ ↦ 1, fun _ ↦ 6, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4,
    Empty.elim, fun _ _ ↦ 9⟩

/-- Concrete bidirectional gas schedule on `twoNodeOrderGasNetwork` with pressures `pr 0 = 5`,
`pr 1 = 3` (whose true Weymouth flow and forward tangent bound at `⟨5, 3⟩` equal `4`), yet routing
unphysical forward flow `qPos (0, 1) 0 = 9 > 4` because `(0 : Fin 2) < 1` leaves forward flow
unconstrained under `IsLiteralWeymouthOuterBi`. -/
def twoNodeOrderCounterexample : BidirectionalGasSchedule (Fin 2) Unit 1 :=
  ⟨fun _ _ ↦ 9, fun m _ ↦ if m = 0 then 5 else 3, fun _ _ ↦ 4, fun _ _ ↦ 9, fun _ _ ↦ 9,
    fun _ _ ↦ 0, fun e _ ↦ if e = (0, 1) then 9 else 0,
    fun e _ ↦ if e = (0, 1) then 9 else 0, fun _ _ ↦ 1⟩

private lemma sqrt_sixteen : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `twoNodeOrderCounterexample` satisfies `IsOneWayOrientation`, `IsSupplyPressureBounded`,
`IsActiveCompressorBounded`, `IsFlowSplitBi`, `IsLinepackBi`, `IsGasBalanceBi`, and
`IsLiteralWeymouthOuterBi` (with strictly positive active radicand at `pt = ⟨3, 5⟩`), yet strictly
violates both the Weymouth cone bound `weymouthConeBound` and the repaired outer approximation
`IsWeymouthOuterBi` at forward tangent point `⟨5, 3⟩`. -/
theorem twoNodeOrderCounterexample_literalOuterBi_and_violates_weymouth :
    IsOneWayOrientation twoNodeOrderGasNetwork.pipelines ∧
      IsSupplyPressureBounded twoNodeOrderGasNetwork
        twoNodeOrderCounterexample.g twoNodeOrderCounterexample.pr ∧
      IsActiveCompressorBounded twoNodeOrderGasNetwork twoNodeOrderCounterexample.pr ∧
      IsFlowSplitBi twoNodeOrderGasNetwork 10 twoNodeOrderCounterexample ∧
      IsLinepackBi twoNodeOrderGasNetwork twoNodeOrderCounterexample ∧
      IsGasBalanceBi twoNodeOrderGasNetwork Empty.elim twoNodeOrderCounterexample ∧
      IsLiteralWeymouthOuterBi twoNodeOrderGasNetwork 10 (fun _ ↦ {⟨3, 5⟩})
        twoNodeOrderCounterexample ∧
      weymouthConeBound 1 (twoNodeOrderCounterexample.pr 0 0)
        (twoNodeOrderCounterexample.pr 1 0) < twoNodeOrderCounterexample.qPos (0, 1) 0 ∧
      ¬ IsWeymouthOuterBi twoNodeOrderGasNetwork 10 (fun _ ↦ {⟨5, 3⟩}) (fun _ ↦ {⟨5, 3⟩})
        twoNodeOrderCounterexample := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOneWayOrientation_iff]
    exact ⟨by decide, by decide⟩
  · rw [isSupplyPressureBounded_iff]
    exact ⟨fun _ _ ↦ by norm_num [twoNodeOrderGasNetwork, twoNodeOrderCounterexample],
      fun m _ ↦ by fin_cases m <;> norm_num [twoNodeOrderGasNetwork, twoNodeOrderCounterexample]⟩
  · rw [isActiveCompressorBounded_iff]
    exact fun _ _ hGam ↦ (hGam rfl).elim
  · rw [isFlowSplitBi_iff]
    exact ⟨fun _ _ _ ↦ by norm_num [twoNodeOrderCounterexample],
      fun _ _ _ ↦ by norm_num [twoNodeOrderCounterexample],
      fun _ _ _ ↦ by norm_num [twoNodeOrderCounterexample],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [twoNodeOrderCounterexample],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; simp [twoNodeOrderCounterexample],
      fun _ _ hGam ↦ (hGam rfl).elim,
      fun _ _ _ ↦ Optimization.isBinary_one⟩
  · rw [isLinepackBi_iff]
    refine ⟨fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        norm_num [twoNodeOrderGasNetwork, twoNodeOrderCounterexample],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        simpa [twoNodeOrderGasNetwork, twoNodeOrderCounterexample] using
          (prevLinepack_zero (fun _ ↦ 4) (fun _ _ ↦ 4) (0, 1) Nat.one_pos).symm,
      fun _ _ _ ↦ by norm_num [twoNodeOrderGasNetwork, twoNodeOrderCounterexample]⟩
  · rw [isGasBalanceBi_iff]
    intro m t
    fin_cases m <;> fin_cases t <;>
      simp [netPipelineOutflowBi_apply, twoNodeOrderGasNetwork, twoNodeOrderCounterexample,
        Finset.filter_singleton]
  · rw [isLiteralWeymouthOuterBi_iff]
    refine ⟨fun e he _ hGt ↦ ?_, fun e he _ _ pt hpt t ↦ ?_⟩
    · rw [Finset.mem_singleton.mp he] at hGt
      exact absurd hGt (by decide)
    · rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hpt]
      fin_cases t
      norm_num [weymouthTangentRHS_apply, twoNodeOrderGasNetwork, twoNodeOrderCounterexample,
        sqrt_sixteen]
  · norm_num [weymouthConeBound_apply, twoNodeOrderCounterexample, sqrt_sixteen]
  · intro hOuter
    have hFwd := (isWeymouthOuterBi_iff _ _ _ _ _).mp hOuter |>.1
      (0, 1) (by decide) rfl ⟨5, 3⟩ (by simp) 0
    norm_num [weymouthTangentRHS_apply, twoNodeOrderGasNetwork, twoNodeOrderCounterexample,
      sqrt_sixteen] at hFwd

/-- Concrete physically feasible bidirectional gas schedule on the two-node passive pipeline
`{(0, 1)}` (`K = 1`, `pr 0 = 5`, `pr 1 = 3`, `q = qPos = 4`) witnessing joint non-vacuity of
`IsWeymouthBi`, `IsFlowSplitBi`, and `IsWeymouthOuterBi`. -/
def twoNodeOrderRepairedSchedule : BidirectionalGasSchedule (Fin 2) Unit 1 :=
  ⟨fun _ _ ↦ 4, fun m _ ↦ if m = 0 then 5 else 3, fun _ _ ↦ 4, fun _ _ ↦ 4, fun _ _ ↦ 4,
    fun _ _ ↦ 0, fun e _ ↦ if e = (0, 1) then 4 else 0,
    fun e _ ↦ if e = (0, 1) then 4 else 0, fun _ _ ↦ 1⟩

/-- Non-vacuity witness for `IsWeymouthBi.isWeymouthOuterBi` on a genuine two-node passive gas
network: `twoNodeOrderRepairedSchedule` simultaneously satisfies `IsWeymouthBi`, `IsFlowSplitBi`,
`IsWeymouthSplitRelaxed`, and `IsWeymouthOuterBi` with strict positive flow `q (0, 1) 0 = 4 > 0`. -/
theorem twoNodeOrderRepairedSchedule_outerBi_feasible :
    0 < twoNodeOrderRepairedSchedule.q (0, 1) 0 ∧
      IsWeymouthBi twoNodeOrderGasNetwork twoNodeOrderRepairedSchedule ∧
      IsFlowSplitBi twoNodeOrderGasNetwork 10 twoNodeOrderRepairedSchedule ∧
      IsWeymouthSplitRelaxed twoNodeOrderGasNetwork twoNodeOrderRepairedSchedule ∧
      IsWeymouthOuterBi twoNodeOrderGasNetwork 10 (fun _ ↦ {⟨5, 3⟩}) (fun _ ↦ {⟨5, 3⟩})
        twoNodeOrderRepairedSchedule := by
  have hWey : IsWeymouthBi twoNodeOrderGasNetwork twoNodeOrderRepairedSchedule := by
    rw [isWeymouthBi_iff]
    intro e he _ t
    rw [Finset.mem_singleton.mp he]; fin_cases t
    norm_num [twoNodeOrderGasNetwork, twoNodeOrderRepairedSchedule]
  have hSplit : IsFlowSplitBi twoNodeOrderGasNetwork 10 twoNodeOrderRepairedSchedule := by
    rw [isFlowSplitBi_iff]
    exact ⟨fun _ _ _ ↦ by norm_num [twoNodeOrderRepairedSchedule],
      fun _ _ _ ↦ by norm_num [twoNodeOrderRepairedSchedule],
      fun _ _ _ ↦ by norm_num [twoNodeOrderRepairedSchedule],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [twoNodeOrderRepairedSchedule],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; simp [twoNodeOrderRepairedSchedule],
      fun _ _ hGam ↦ (hGam rfl).elim,
      fun _ _ _ ↦ Optimization.isBinary_one⟩
  have hK : ∀ e ∈ twoNodeOrderGasNetwork.pipelines, twoNodeOrderGasNetwork.gamma e = 1 →
      0 ≤ twoNodeOrderGasNetwork.weymouthConst e :=
    fun _ _ _ ↦ by norm_num [twoNodeOrderGasNetwork]
  have hPr : ∀ (m : Fin 2) (t : Fin 1),
      0 ≤ twoNodeOrderRepairedSchedule.pr m t ∧
        twoNodeOrderRepairedSchedule.pr m t ≤ twoNodeOrderGasNetwork.prMax m :=
    fun m _ ↦ by fin_cases m <;> norm_num [twoNodeOrderGasNetwork, twoNodeOrderRepairedSchedule]
  have hPts : ∀ e ∈ twoNodeOrderGasNetwork.pipelines, twoNodeOrderGasNetwork.gamma e = 1 →
      ∀ pt ∈ ({⟨5, 3⟩} : Finset PressurePoint), 0 ≤ pt.prDst ∧ pt.prDst < pt.prSrc := by
    intro _ _ _ pt hpt
    rw [Finset.mem_singleton.mp hpt]
    norm_num
  have hMBound : ∀ (m : Fin 2) (pt : PressurePoint), pt ∈ ({⟨5, 3⟩} : Finset PressurePoint) →
      (1 * pt.prDst / Real.sqrt (pt.prSrc ^ 2 - pt.prDst ^ 2)) *
        twoNodeOrderGasNetwork.prMax m ≤ 10 := by
    intro m pt hpt
    rw [Finset.mem_singleton.mp hpt]
    norm_num [sqrt_sixteen, twoNodeOrderGasNetwork]
  refine ⟨by norm_num [twoNodeOrderRepairedSchedule], hWey, hSplit,
    hWey.isWeymouthSplitRelaxed hSplit hK,
    hWey.isWeymouthOuterBi hSplit hPr hK hPts hPts
      (fun e _ _ pt hpt ↦ hMBound e.2 pt hpt) (fun e _ _ pt hpt ↦ hMBound e.1 pt hpt)⟩

end Papers.arxiv_2204_11246
