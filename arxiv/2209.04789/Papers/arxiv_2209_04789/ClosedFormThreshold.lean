module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose I. Caiza, Ian Walter, Jitesh H.
   Panchal, Junjie Qin, Philip E. Pare, "Optimal Ordering Policies for Multi-Echelon Supply
   Networks", arXiv:2209.04789 (v1), https://arxiv.org/abs/2209.04789. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04789.BellmanOptimality
public import Papers.arxiv_2209_04789.MappingRecursion
public import Papers.arxiv_2209_04789.SupplyNetwork

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

/-!
# Closed-Form Optimal Policy, Multi-Stage Optimality, and Boundary Counterexamples

This module formalizes Theorem 1 of Caiza, Walter, Panchal, Qin, and Paré
(`arXiv:2209.04789v1`) under standard Lean axioms, connects the closed-form threshold recursion to
the multi-stage stochastic control objective `\eqref{eq:cost_function_N}` and firm-level
`SupplyNetwork` model, verifies joint non-vacuity on the 15-firm Kodak supply chain network, and
proves interior-regime equivalence together with compiling counterexamples for the three statement
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2209_04789.closedForm_optimalRequest_and_bellmanCostToGo`,
  `Papers.arxiv_2209_04789.closedForm_isLeast_multiStageExpectedCost`,
  `Papers.arxiv_2209_04789.SupplyNetwork.firmClosedFormOptimalPolicy`,
  `Papers.arxiv_2209_04789.SupplyNetwork.firmClosedFormMultiStageOptimal`, and
  `Papers.arxiv_2209_04789.exists_kodakClosedFormOptimalPolicy_witness`.
* `Papers.arxiv_2209_04789.paperGlobalThreshold`, `Papers.arxiv_2209_04789.paperSublevelStepF`,
  `Papers.arxiv_2209_04789.paperSublevelStepG`, `Papers.arxiv_2209_04789.uniformUnitMeasure`,
  `Papers.arxiv_2209_04789.twoPointUniformMeasure`,
  `Papers.arxiv_2209_04789.paperSublevel_eq_repaired_of_interior`,
  `Papers.arxiv_2209_04789.errata_counterexample_global_extrema`,
  `Papers.arxiv_2209_04789.errata_counterexample_sublevel_indicator`, and
  `Papers.arxiv_2209_04789.errata_counterexample_pmf_nondifferentiable`.

## Source correspondence and errata

* `\label{theo:J}`, `\eqref{eq:threshold_policy}`, `\eqref{eq:general_cost_to_go}` (`main.tex`
  lines 744–763 and Appendix lines 1228–1234): `closedForm_optimalRequest_and_bellmanCostToGo`,
  `closedForm_isLeast_multiStageExpectedCost`, `SupplyNetwork.firmClosedFormOptimalPolicy`,
  `SupplyNetwork.firmClosedFormMultiStageOptimal`, `exists_kodakClosedFormOptimalPolicy_witness`.
* Errata (`arXiv:2209.04789v1`): (1) feasible-interval vs. global extrema (`main.tex` lines 710–717,
  737 vs. Appendix line 1202): `errata_counterexample_global_extrema`; (2) state-threshold vs.
  sublevel indicator (`main.tex` lines 705–706, 724–726, Appendix lines 1211–1217):
  `paperSublevel_eq_repaired_of_interior` and `errata_counterexample_sublevel_indicator`;
  (3) atomless demand vs. discrete PMF (`main.tex` line 358 vs. lines 735–736, 743):
  `errata_counterexample_pmf_nondifferentiable`.
-/

public section

namespace Papers.arxiv_2209_04789

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Closed-Form Optimal Policy and Multi-Stage Optimality -/

section ClosedFormOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma stateAction_and_costToGo_induction {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    let Qk := stateActionCost (μ k) c (newsvendorPenalty s h)
      (bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D (k + 1)) (ω k)
    let Mtilde := stageThreshold T μ c s h ω xL xU D k
    (∀ y ≤ xU, Qk y = c * y + mappingG T μ c s h ω xL xU D k y) ∧
    IsMinOn Qk (Set.Icc (xL + D k) xU) Mtilde ∧
    (∀ x ≤ xU, ∀ y, bellmanFeasible xL xU (D k) x y → Qk (max Mtilde x) ≤ Qk y) ∧
    (∀ x ≤ xU, bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D k x =
      if x ≤ Mtilde then c * (Mtilde - x) + mappingG T μ c s h ω xL xU D k Mtilde
      else mappingG T μ c s h ω xL xU D k x) := by
  induction hm : T - k generalizing k with
  | zero => omega
  | succ n ih =>
    intro Qk Mtilde
    have hQ : ∀ y ≤ xU, Qk y = c * y + mappingG T μ c s h ω xL xU D k y := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · obtain rfl : k = T - 1 := by omega
        intro y _; dsimp [Qk]
        rw [stateActionCost_def, show T - 1 + 1 = T by omega, mappingG_last (by omega)]; simp
      · have hk1 : k + 1 < T := by omega
        have hJnext := (ih hk1 (by omega)).2.2.2
        intro y hy; dsimp [Qk]; rw [stateActionCost_def, mappingG_step hk1]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hsupp k hk] with z hz
        rw [hJnext (y - ω k z) (by linarith [(hbounds k hk).1.trans hz.1])]
    obtain ⟨hderG, _, hcontF⟩ := hasDerivAt_mappingG hc hs hh hProb hAtomless hωm hbounds hsupp hk
    obtain ⟨hmonoF, _, _⟩ :=
      monotoneOn_and_extrema_mappingF hc hs hh hProb hAtomless hωm hbounds hsupp hk
    obtain ⟨hMmem, _⟩ := stageThreshold_wellDefined hc hs hh hProb hAtomless hωm hbounds hsupp hk
    obtain ⟨hmin_left, hmono_right⟩ :=
      linear_add_minimizer_of_hasDerivAt (c := c) (hbounds k hk).2.2 hderG hcontF hmonoF
    rw [← stageThreshold_eq hk μ c s h ω xL xU D] at hmin_left hmono_right
    have hisMin : IsMinOn Qk (Set.Icc (xL + D k) xU) Mtilde := fun y hy ↦ by
      change Qk Mtilde ≤ Qk y; rw [hQ Mtilde hMmem.2, hQ y hy.2]
      rcases le_total y Mtilde with hyM | hMy
      · exact hmin_left y ⟨hy.1, hyM⟩
      · exact hmono_right Mtilde y le_rfl hMy hy.2
    have hfeas_le : ∀ x ≤ xU, ∀ y, bellmanFeasible xL xU (D k) x y →
        Qk (max Mtilde x) ≤ Qk y := fun x hx y hy ↦ by
      obtain ⟨hxy, hLy, hyU⟩ := bellmanFeasible_iff.1 hy
      rcases le_total x Mtilde with hxM | hMx
      · rw [max_eq_left hxM]; exact hisMin ⟨hLy, hyU⟩
      · rw [max_eq_right hMx, hQ x hx, hQ y hyU]; exact hmono_right x y hMx hxy hyU
    refine ⟨hQ, hisMin, hfeas_le, fun x hx ↦ ?_⟩
    have hystar : bellmanFeasible xL xU (D k) x (max Mtilde x) :=
      bellmanFeasible_iff.2 ⟨le_max_right _ _, hMmem.1.trans (le_max_left _ _), max_le hMmem.2 hx⟩
    have hisLeast : IsLeast (Qk '' {y | bellmanFeasible xL xU (D k) x y}) (Qk (max Mtilde x)) :=
      ⟨⟨max Mtilde x, hystar, rfl⟩, fun _ ⟨y, hy, he⟩ ↦ he ▸ hfeas_le x hx y hy⟩
    rw [bellmanCostToGo_step T μ c (newsvendorPenalty s h) ω xL xU D hk x, hisLeast.csInf_eq]
    by_cases hxM : x ≤ Mtilde
    · rw [ite_eq_left_iff.2 fun hn ↦ (hn hxM).elim, max_eq_left hxM, hQ Mtilde hMmem.2]; ring
    · rw [ite_eq_right_iff.2 fun hle ↦ (hxM hle).elim, max_eq_right (le_of_not_ge hxM), hQ x hx]
      ring

/-- **Closed-form single-stage optimal ordering policy and Bellman cost-to-go.**
Under positive cost parameters `(c, s, h)` and atomless bounded-support stage demands, at each
stage `k < T` and state `x ≤ xU`, the state-action cost satisfies `Qk y = c * y + Gk y` on
`Set.Iic xU`, `Mtilde = stageThreshold ... k` minimizes `Qk` on `[xL + D k, xU]`, the clamped
optimal request reduces to `(Mtilde - x)_+`, solves the feasible stage minimization, and yields the
piecewise closed-form `bellmanCostToGo` expression. -/
theorem closedForm_optimalRequest_and_bellmanCostToGo {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k))
    {k : ℕ} (hk : k < T) {x : ℝ} (hx : x ≤ xU) :
    let Mtilde := stageThreshold T μ c s h ω xL xU D k
    let Gk := mappingG T μ c s h ω xL xU D k
    let Qk := stateActionCost (μ k) c (newsvendorPenalty s h)
      (bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D (k + 1)) (ω k)
    (∀ y ≤ xU, Qk y = c * y + Gk y) ∧
    IsMinOn Qk (Set.Icc (xL + D k) xU) Mtilde ∧
    optimalRequestOfThreshold xL xU (D k) Mtilde x = max (Mtilde - x) 0 ∧
    (let Nstar := max (Mtilde - x) 0;
      (0 ≤ Nstar ∧ bellmanFeasible xL xU (D k) x (x + Nstar)) ∧
      IsLeast ((fun N ↦ Qk (x + N) - c * x) ''
        {N | 0 ≤ N ∧ bellmanFeasible xL xU (D k) x (x + N)}) (Qk (x + Nstar) - c * x)) ∧
    bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D k x =
      if x ≤ Mtilde then c * (Mtilde - x) + Gk Mtilde else Gk x := by
  intro Mtilde Gk Qk
  obtain ⟨hQ, hisMin, hfeas_le, hJ⟩ :=
    stateAction_and_costToGo_induction hc hs hh hProb hAtomless hωm hbounds hsupp hk
  obtain ⟨hMmem, _⟩ := stageThreshold_wellDefined hc hs hh hProb hAtomless hωm hbounds hsupp hk
  refine ⟨hQ, hisMin, by rw [optimalRequestOfThreshold_eq_clamped_sub hx (hbounds k hk).2.2,
    clampInterval_of_mem_Icc hMmem], ?_, hJ x hx⟩
  intro Nstar
  have hxN : x + Nstar = max Mtilde x := by
    dsimp [Nstar]; rcases le_total x Mtilde with hxM | hMx
    · rw [max_eq_left (sub_nonneg.2 hxM), max_eq_left hxM]; ring
    · rw [max_eq_right (sub_nonpos.2 hMx), max_eq_right hMx]; ring
  have hfeasN : 0 ≤ Nstar ∧ bellmanFeasible xL xU (D k) x (x + Nstar) := ⟨le_max_right _ _,
    bellmanFeasible_iff.2 (hxN ▸ ⟨le_max_right _ _, hMmem.1.trans (le_max_left _ _),
      max_le hMmem.2 hx⟩)⟩
  refine ⟨hfeasN, ⟨⟨Nstar, hfeasN, rfl⟩, fun _ ⟨N, ⟨_, hfeas'⟩, he⟩ ↦ ?_⟩⟩
  rw [← he]; linarith [hxN ▸ hfeas_le x hx (x + N) hfeas']

/-- **End-to-end closed-form multi-stage optimality.**
Under mutually independent atomless bounded-support stage demands over a positive horizon `0 < T`
and positive cost parameters `(c, s, h)`, for every initial inventory `x0 ∈ [xL, xU]`, the
closed-form base-stock policy using `stageThreshold` is admissible, reduces to
`max (stageThreshold ... k - x) 0` on `x ≤ xU`, globally minimizes `multiStageExpectedCost` over
all admissible Markov policies, and achieves the closed-form value
`if x0 ≤ Mtilde0 then c * (Mtilde0 - x0) + G0 Mtilde0 else G0 x0`. -/
theorem closedForm_isLeast_multiStageExpectedCost {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : 0 < T) {c s h : ℝ} {ω : ℕ → Ω → ℝ} {xL xU x0 : ℝ} {d D : ℕ → ℝ}
    (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hIndep : iIndepFun ω P) (hAtomless : ∀ k < T, NullSingletonClass (P.map (ω k)))
    (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hx0 : x0 ∈ Set.Icc xL xU) :
    let M : ℕ → ℝ := stageThreshold T (fun _ ↦ P) c s h ω xL xU D
    let G0 := mappingG T (fun _ ↦ P) c s h ω xL xU D 0
    let πstar : ℕ → ℝ → ℝ := fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x
    IsAdmissiblePolicy T xL xU D πstar ∧
    (∀ k < T, ∀ x ≤ xU, πstar k x = max (M k - x) 0) ∧
    multiStageExpectedCost T P c (newsvendorPenalty s h) ω x0 πstar =
      (if x0 ≤ M 0 then c * (M 0 - x0) + G0 (M 0) else G0 x0) ∧
    IsLeast (multiStageExpectedCost T P c (newsvendorPenalty s h) ω x0 ''
        {π | IsAdmissiblePolicy T xL xU D π})
      (if x0 ≤ M 0 then c * (M 0 - x0) + G0 (M 0) else G0 x0) := by
  intro M G0 πstar
  have hProb : ∀ k < T, IsProbabilityMeasure P := fun _ _ ↦ inferInstance
  have hM : ∀ k < T, M k ∈ Set.Icc (xL + D k) xU ∧
      IsMinOn (stateActionCost P c (newsvendorPenalty s h)
        (bellmanCostToGo T (fun _ ↦ P) c (newsvendorPenalty s h) ω xL xU D (k + 1)) (ω k))
        (Set.Icc (xL + D k) xU) (M k) := fun k hk ↦ by
    have hMmem := (stageThreshold_wellDefined (μ := fun _ ↦ P) hc hs hh hProb hAtomless
      (fun j _ ↦ hωm j) hbounds hsupp hk).1
    have hMin := (closedForm_optimalRequest_and_bellmanCostToGo (μ := fun _ ↦ P) hc hs hh hProb
      hAtomless (fun j _ ↦ hωm j) hbounds hsupp hk hx0.2).2.1
    exact ⟨hMmem, hMin⟩
  have hf : ConvexOn ℝ Set.univ (newsvendorPenalty s h) := convexOn_newsvendorPenalty hs.le hh.le
  obtain ⟨hAdm, hAtt⟩ :=
    multiStageExpectedCost_optimalRequestOfThreshold hIndep hωm hbounds hsupp hf hx0 hM
  have hLeast := isLeast_multiStageExpectedCost (c := c) hIndep hωm hbounds hsupp hf hx0
  have hJ0 := (closedForm_optimalRequest_and_bellmanCostToGo (μ := fun _ ↦ P) hc hs hh hProb
    hAtomless (fun j _ ↦ hωm j) hbounds hsupp hT hx0.2).2.2.2.2
  have hπ_eq : ∀ k < T, ∀ x ≤ xU, πstar k x = max (M k - x) 0 := fun k hk x hx ↦
    (closedForm_optimalRequest_and_bellmanCostToGo (μ := fun _ ↦ P) hc hs hh hProb hAtomless
      (fun j _ ↦ hωm j) hbounds hsupp hk hx).2.2.1
  rw [hJ0] at hAtt hLeast
  exact ⟨hAdm, hπ_eq, hAtt, hLeast⟩

/-- Firm-level specialization of the single-stage closed-form threshold policy and Bellman
cost-to-go to any firm `i : V` of `net : SupplyNetwork V`. -/
theorem SupplyNetwork.firmClosedFormOptimalPolicy {V : Type*} (net : SupplyNetwork V) (i : V)
    {T : ℕ} {μ : ℕ → Measure Ω} {ω : ℕ → Ω → ℝ} {d D : ℕ → ℝ}
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ net.invLower i i + D k ≤ net.invUpper i i)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k))
    {k : ℕ} (hk : k < T) {x : ℝ} (hx : x ≤ net.invUpper i i) :
    let c := net.prodCost i; let s := net.shortagePenalty i; let h := net.holdingCost i
    let xL := net.invLower i i; let xU := net.invUpper i i
    let Mtilde := stageThreshold T μ c s h ω xL xU D k
    let Gk := mappingG T μ c s h ω xL xU D k
    let Qk := stateActionCost (μ k) c (newsvendorPenalty s h)
      (bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D (k + 1)) (ω k)
    Mtilde ∈ Set.Icc (xL + D k) xU ∧
    optimalRequestOfThreshold xL xU (D k) Mtilde x = max (Mtilde - x) 0 ∧
    (bellmanCostToGo T μ c (newsvendorPenalty s h) ω xL xU D k x =
      if x ≤ Mtilde then c * (Mtilde - x) + Gk Mtilde else Gk x) ∧
    IsMinOn Qk (Set.Icc (xL + D k) xU) Mtilde := by
  intro c s h xL xU Mtilde Gk Qk
  have hM := (stageThreshold_wellDefined (net.prodCost_pos i) (net.shortagePenalty_pos i)
    (net.holdingCost_pos i) hProb hAtomless hωm hbounds hsupp hk).1
  have hThm := closedForm_optimalRequest_and_bellmanCostToGo (net.prodCost_pos i)
    (net.shortagePenalty_pos i) (net.holdingCost_pos i) hProb hAtomless hωm hbounds hsupp hk hx
  exact ⟨hM, hThm.2.2.1, hThm.2.2.2.2, hThm.2.1⟩

/-- Firm-level multi-stage closed-form optimality for any firm `i : V` of `net : SupplyNetwork V`:
the closed-form threshold policy globally minimizes `multiStageExpectedCost` over all admissible
Markov policies and achieves the closed-form optimal cost. -/
theorem SupplyNetwork.firmClosedFormMultiStageOptimal {V : Type*} (net : SupplyNetwork V) (i : V)
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) {ω : ℕ → Ω → ℝ}
    {x0 : ℝ} {d D : ℕ → ℝ} (hIndep : iIndepFun ω P)
    (hAtomless : ∀ k < T, NullSingletonClass (P.map (ω k))) (hωm : ∀ k, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ net.invLower i i + D k ≤ net.invUpper i i)
    (hsupp : ∀ k < T, ∀ᵐ z ∂P, ω k z ∈ Set.Icc (d k) (D k))
    (hx0 : x0 ∈ Set.Icc (net.invLower i i) (net.invUpper i i)) :
    let c := net.prodCost i; let s := net.shortagePenalty i; let h := net.holdingCost i
    let xL := net.invLower i i; let xU := net.invUpper i i
    let M := stageThreshold T (fun _ ↦ P) c s h ω xL xU D
    let G0 := mappingG T (fun _ ↦ P) c s h ω xL xU D 0
    let πstar : ℕ → ℝ → ℝ := fun k x ↦ optimalRequestOfThreshold xL xU (D k) (M k) x
    IsAdmissiblePolicy T xL xU D πstar ∧
    (∀ k < T, ∀ x ≤ xU, πstar k x = max (M k - x) 0) ∧
    IsLeast (multiStageExpectedCost T P c (newsvendorPenalty s h) ω x0 ''
        {π | IsAdmissiblePolicy T xL xU D π})
      (if x0 ≤ M 0 then c * (M 0 - x0) + G0 (M 0) else G0 x0) := by
  intro c s h xL xU M G0 πstar
  obtain ⟨hAdm, hπ_eq, _, hLeast⟩ := closedForm_isLeast_multiStageExpectedCost hT
    (net.prodCost_pos i) (net.shortagePenalty_pos i) (net.holdingCost_pos i) hIndep hAtomless hωm
    hbounds hsupp hx0
  exact ⟨hAdm, hπ_eq, hLeast⟩

/-- Joint non-vacuity witness on the 15-node Kodak supply chain network (`Fin 15`, distributor
`13 : Fin 15` / $v_{14}$, horizon `T = 2`), simultaneously inhabiting `SupplyNetwork`,
`HasMonotoneValueCosts`, `IsDistributorDemandProcess`, temporal stage independence `iIndepFun`,
differentiability of `mappingG`, single-stage closed-form optimality, and multi-stage `IsLeast`
optimality of `multiStageExpectedCost`. -/
theorem exists_kodakClosedFormOptimalPolicy_witness :
    ∃ (net : SupplyNetwork (Fin 15)) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ω : Fin 15 → ℕ → Ω → ℝ) (d D : Fin 15 → ℕ → ℝ),
      net.graph = kodakSupplyNetwork.graph ∧ net.echelon = kodakSupplyNetwork.echelon ∧
      net.bom = kodakSupplyNetwork.bom ∧ net.prodCost = kodakSupplyNetwork.prodCost ∧
      net.shortagePenalty = kodakSupplyNetwork.shortagePenalty ∧
      net.holdingCost = kodakSupplyNetwork.holdingCost ∧
      net.distributors = ({13, 14} : Set (Fin 15)) ∧ net.HasMonotoneValueCosts ∧
      net.IsDistributorDemandProcess P ω d D ∧ iIndepFun (ω 13) P ∧
      (∀ k < 2, 0 ≤ d 13 k ∧ d 13 k ≤ D 13 k ∧
        net.invLower 13 13 + D 13 k ≤ net.invUpper 13 13 ∧
        NullSingletonClass (P.map (ω 13 k))) ∧
      (∀ x0 ∈ Set.Icc (net.invLower 13 13) (net.invUpper 13 13),
        let c := net.prodCost 13; let s := net.shortagePenalty 13; let h := net.holdingCost 13
        let xL := net.invLower 13 13; let xU := net.invUpper 13 13
        let M := stageThreshold 2 (fun _ ↦ P) c s h (ω 13) xL xU (D 13)
        let G0 := mappingG 2 (fun _ ↦ P) c s h (ω 13) xL xU (D 13) 0
        IsLeast (multiStageExpectedCost 2 P c (newsvendorPenalty s h) (ω 13) x0 ''
            {π | IsAdmissiblePolicy 2 xL xU (D 13) π})
          (if x0 ≤ M 0 then c * (M 0 - x0) + G0 (M 0) else G0 x0)) ∧
      (∀ k < 2, ∀ x ∈ Set.Icc (net.invLower 13 13) (net.invUpper 13 13),
        let c := net.prodCost 13; let s := net.shortagePenalty 13; let h := net.holdingCost 13
        let xL := net.invLower 13 13; let xU := net.invUpper 13 13
        let Mtilde := stageThreshold 2 (fun _ ↦ P) c s h (ω 13) xL xU (D 13) k
        let Gk := mappingG 2 (fun _ ↦ P) c s h (ω 13) xL xU (D 13) k
        Mtilde ∈ Set.Icc (xL + D 13 k) xU ∧ Differentiable ℝ Gk ∧
        optimalRequestOfThreshold xL xU (D 13 k) Mtilde x = max (Mtilde - x) 0 ∧
        bellmanCostToGo 2 (fun _ ↦ P) c (newsvendorPenalty s h) (ω 13) xL xU (D 13) k x =
          if x ≤ Mtilde then c * (Mtilde - x) + Gk Mtilde else Gk x) := by
  obtain ⟨Ω, mΩ, P, hP, ω, d, D, hproc, hind_time, hdist_props⟩ :=
    exists_kodakDistributorDemandProcess
  let net : SupplyNetwork (Fin 15) :=
    { kodakSupplyNetwork with
      invLower := fun _ _ ↦ 0, invUpper := fun _ _ ↦ 100, invBounds_le := fun _ _ ↦ by norm_num }
  have hdist_eq : net.distributors = kodakSupplyNetwork.distributors := by
    rw [SupplyNetwork.distributors_def, SupplyNetwork.distributors_def]
  have hdist13 : (13 : Fin 15) ∈ net.distributors := by
    rw [hdist_eq, kodakSupplyNetwork_distributors]; simp
  have hmono : net.HasMonotoneValueCosts := (SupplyNetwork.hasMonotoneValueCosts_iff net).2
    ((SupplyNetwork.hasMonotoneValueCosts_iff kodakSupplyNetwork).1
      kodakSupplyNetwork_hasMonotoneValueCosts)
  let emb : net.distributors → kodakSupplyNetwork.distributors := fun i ↦ ⟨i.1, hdist_eq ▸ i.2⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congr_arg (Subtype.val : kodakSupplyNetwork.distributors → Fin 15) hab)
  have hproc_net : net.IsDistributorDemandProcess P ω d D := by
    rw [SupplyNetwork.isDistributorDemandProcess_iff]
    obtain ⟨hind, hsupp⟩ :=
      (SupplyNetwork.isDistributorDemandProcess_iff kodakSupplyNetwork).1 hproc
    exact ⟨fun k ↦ (hind k).precomp hemb_inj, fun i hi k ↦ hsupp i (hdist_eq ▸ hi) k⟩
  have hproc13 := ((SupplyNetwork.isDistributorDemandProcess_iff net).1 hproc_net).2 13 hdist13
  have hdD13 : ∀ k, d 13 k = 0 ∧ D 13 k = 2 ∧ NullSingletonClass (P.map (ω 13 k)) :=
    fun k ↦ hdist_props 13 (hdist_eq ▸ hdist13) k
  have hbounds13 : ∀ k < 2, 0 ≤ d 13 k ∧ d 13 k ≤ D 13 k ∧
      net.invLower 13 13 + D 13 k ≤ net.invUpper 13 13 := fun k _ ↦ by
    obtain ⟨hd0, hD2, _⟩ := hdD13 k
    change 0 ≤ d 13 k ∧ d 13 k ≤ D 13 k ∧ (0 : ℝ) + D 13 k ≤ 100; rw [hd0, hD2]; norm_num
  refine ⟨net, Ω, mΩ, P, hP, ω, d, D, rfl, rfl, rfl, rfl, rfl, rfl,
    hdist_eq.trans kodakSupplyNetwork_distributors, hmono, hproc_net, (hind_time 13).1,
    fun k hk ↦ ⟨(hbounds13 k hk).1, (hbounds13 k hk).2.1, (hbounds13 k hk).2.2, (hdD13 k).2.2⟩,
    fun x0 hx0 ↦ ?_, fun k hk x hx ↦ ?_⟩
  · exact (net.firmClosedFormMultiStageOptimal 13 (P := P) (by decide : 0 < 2) (hind_time 13).1
      (fun j _ ↦ (hdD13 j).2.2) (hind_time 13).2 hbounds13
      (fun j _ ↦ (hproc13 j).2.2.2) hx0).2.2
  · have hfirm := net.firmClosedFormOptimalPolicy 13 (T := 2) (μ := fun _ ↦ P) (fun _ _ ↦ hP)
      (fun j _ ↦ (hdD13 j).2.2) (fun j _ ↦ (hproc13 j).1) hbounds13
      (fun j _ ↦ (hproc13 j).2.2.2) hk hx.2
    have hconvG := convexOn_and_differentiable_mappingG (net.prodCost_pos 13)
      (net.shortagePenalty_pos 13) (net.holdingCost_pos 13) (μ := fun _ ↦ P) (fun _ _ ↦ hP)
      (fun j _ ↦ (hdD13 j).2.2) (fun j _ ↦ (hproc13 j).1) hbounds13
      (fun j _ ↦ (hproc13 j).2.2.2) hk
    exact ⟨hfirm.1, hconvG.2.1, hfirm.2.1, hfirm.2.2.1⟩

end ClosedFormOptimality

/-! ### 2. Interior-Regime Equivalence and Boundary-Regime Counterexamples -/

section ErrataAndEquivalence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Threshold formula using global `ℝ`-extrema `sInf (Set.range F)` and `sSup (Set.range F)` in
place of feasible-interval extrema on `[xL + Dk, xU]`. -/
noncomputable def paperGlobalThreshold (c xL xU Dk : ℝ) (F : ℝ → ℝ) : ℝ :=
  if sInf (Set.range F) < -c ∧ -c < sSup (Set.range F) then pseudoInv F (-c)
  else if -c ≤ sInf (Set.range F) then xL + Dk else xU

/-- Definitional unfolding of `paperGlobalThreshold`. -/
lemma paperGlobalThreshold_def (c xL xU Dk : ℝ) (F : ℝ → ℝ) :
    paperGlobalThreshold c xL xU Dk F =
      if sInf (Set.range F) < -c ∧ -c < sSup (Set.range F) then pseudoInv F (-c)
      else if -c ≤ sInf (Set.range F) then xL + Dk else xU := by rfl

/-- Single-step mapping update for `F` branching on the sublevel condition `Fnext (y - ω) ≤ -c`. -/
noncomputable def paperSublevelStepF (ν : Measure Ω) (c s h : ℝ) (ω : Ω → ℝ)
    (Fnext : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z, (newsvendorDeriv s h (y - ω z) + if Fnext (y - ω z) ≤ -c then -c else Fnext (y - ω z)) ∂ν

/-- Definitional unfolding of `paperSublevelStepF`. -/
lemma paperSublevelStepF_def (ν : Measure Ω) (c s h : ℝ) (ω : Ω → ℝ) (Fnext : ℝ → ℝ) (y : ℝ) :
    paperSublevelStepF ν c s h ω Fnext y =
      ∫ z, (newsvendorDeriv s h (y - ω z) +
        if Fnext (y - ω z) ≤ -c then -c else Fnext (y - ω z)) ∂ν := by rfl

/-- Single-step mapping update for `G` branching on the sublevel condition `Fnext (y - ω) ≤ -c`. -/
noncomputable def paperSublevelStepG (ν : Measure Ω) (c s h : ℝ) (ω : Ω → ℝ)
    (Fnext Gnext : ℝ → ℝ) (Mnext y : ℝ) : ℝ :=
  ∫ z, (newsvendorPenalty s h (y - ω z) +
    if Fnext (y - ω z) ≤ -c then c * (Mnext - (y - ω z)) + Gnext Mnext else Gnext (y - ω z)) ∂ν

/-- Definitional unfolding of `paperSublevelStepG`. -/
lemma paperSublevelStepG_def (ν : Measure Ω) (c s h : ℝ) (ω : Ω → ℝ)
    (Fnext Gnext : ℝ → ℝ) (Mnext y : ℝ) :
    paperSublevelStepG ν c s h ω Fnext Gnext Mnext y =
      ∫ z, (newsvendorPenalty s h (y - ω z) +
        if Fnext (y - ω z) ≤ -c then c * (Mnext - (y - ω z)) + Gnext Mnext
        else Gnext (y - ω z)) ∂ν := by rfl

/-- **Interior-regime equivalence between sublevel and state-threshold indicators.**
Whenever `-c` lies strictly inside `(F_{k+1}(xL + D_{k+1}), F_{k+1}(xU))`, the sublevel-indicator
steps `paperSublevelStepF` and `paperSublevelStepG` agree identically with `mappingF` and
`mappingG` for every `y ≤ xU`. -/
theorem paperSublevel_eq_repaired_of_interior {T k : ℕ} (hk : k + 1 < T)
    {μ : ℕ → Measure Ω} {c s h : ℝ} {ω : ℕ → Ω → ℝ} {xL xU : ℝ} {d D : ℕ → ℝ}
    (hc : 0 < c) (hs : 0 < s) (hh : 0 < h) (hProb : ∀ j < T, IsProbabilityMeasure (μ j))
    (hAtomless : ∀ j < T, NullSingletonClass ((μ j).map (ω j))) (hωm : ∀ j < T, Measurable (ω j))
    (hbounds : ∀ j < T, 0 ≤ d j ∧ d j ≤ D j ∧ xL + D j ≤ xU)
    (hsupp : ∀ j < T, ∀ᵐ z ∂(μ j), ω j z ∈ Set.Icc (d j) (D j))
    (hInt : mappingF T μ c s h ω xL xU D (k + 1) (xL + D (k + 1)) < -c ∧
      -c < mappingF T μ c s h ω xL xU D (k + 1) xU) {y : ℝ} (hy : y ≤ xU) :
    let Fnext := mappingF T μ c s h ω xL xU D (k + 1)
    let Gnext := mappingG T μ c s h ω xL xU D (k + 1)
    let Mnext := stageThreshold T μ c s h ω xL xU D (k + 1)
    paperSublevelStepF (μ k) c s h (ω k) Fnext y = mappingF T μ c s h ω xL xU D k y ∧
    paperSublevelStepG (μ k) c s h (ω k) Fnext Gnext Mnext y =
      mappingG T μ c s h ω xL xU D k y := by
  intro Fnext Gnext Mnext
  have hk0 : k < T := by omega
  obtain ⟨hmonoNext, hminNext, hmaxNext⟩ :=
    monotoneOn_and_extrema_mappingF hc hs hh hProb hAtomless hωm hbounds hsupp hk
  obtain ⟨hMmem, hMint⟩ :=
    stageThreshold_wellDefined hc hs hh hProb hAtomless hωm hbounds hsupp hk
  obtain ⟨hderNext, _, _⟩ := hasDerivAt_mappingG hc hs hh hProb hAtomless hωm hbounds hsupp hk
  have hFM : Fnext Mnext = -c :=
    (hMint ⟨hminNext.trans_lt hInt.1, hInt.2.trans_eq hmaxNext.symm⟩).2.2
  have hpt : ∀ u ≤ xU,
      (if Fnext u ≤ -c then -c else Fnext u) = (if u ≤ Mnext then -c else Fnext u) ∧
      (if Fnext u ≤ -c then c * (Mnext - u) + Gnext Mnext else Gnext u) =
        (if u ≤ Mnext then c * (Mnext - u) + Gnext Mnext else Gnext u) := fun u huU ↦ by
    by_cases huM : u ≤ Mnext
    · have hFu : Fnext u ≤ -c := by rw [← hFM]; exact hmonoNext huU hMmem.2 huM
      simp [huM, hFu]
    · have hMu : Mnext < u := not_le.1 huM
      by_cases hFu : Fnext u ≤ -c
      · have hFeq : Fnext u = -c :=
          le_antisymm hFu (by rw [← hFM]; exact hmonoNext hMmem.2 huU hMu.le)
        have hGeq : c * (Mnext - u) + Gnext Mnext = Gnext u := by
          have hdiffG : Differentiable ℝ Gnext := fun v ↦ (hderNext v).differentiableAt
          obtain ⟨ξ, hξ, hslope⟩ :=
            exists_deriv_eq_slope Gnext hMu hdiffG.continuous.continuousOn hdiffG.differentiableOn
          rw [(hderNext ξ).deriv] at hslope
          change Fnext ξ = (Gnext u - Gnext Mnext) / (u - Mnext) at hslope
          have hFξ : Fnext ξ = -c := le_antisymm
            (by rw [← hFeq]; exact hmonoNext (hξ.2.le.trans huU) huU hξ.2.le)
            (by rw [← hFM]; exact hmonoNext hMmem.2 (hξ.2.le.trans huU) hξ.1.le)
          rw [hFξ] at hslope
          have hmul := congr_arg (· * (u - Mnext)) hslope
          rw [div_mul_cancel₀ _ (sub_pos.2 hMu).ne'] at hmul; linarith
        rw [ite_eq_left_iff.2 fun hn ↦ (hn hFu).elim, ite_eq_left_iff.2 fun hn ↦ (hn hFu).elim,
          ite_eq_right_iff.2 fun hle ↦ (huM hle).elim,
          ite_eq_right_iff.2 fun hle ↦ (huM hle).elim, hFeq, hGeq]; exact ⟨rfl, rfl⟩
      · simp [huM, hFu]
  rw [paperSublevelStepF_def, mappingF_step hk, paperSublevelStepG_def, mappingG_step hk]
  refine ⟨integral_congr_ae ?_, integral_congr_ae ?_⟩
  · filter_upwards [hsupp k hk0] with z hz
    exact congr_arg (newsvendorDeriv s h (y - ω k z) + ·)
      (hpt (y - ω k z) (by linarith [(hbounds k hk0).1.trans hz.1])).1
  · filter_upwards [hsupp k hk0] with z hz
    exact congr_arg (newsvendorPenalty s h (y - ω k z) + ·)
      (hpt (y - ω k z) (by linarith [(hbounds k hk0).1.trans hz.1])).2

/-- Continuous uniform probability measure on `[0, 1]`. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitMeasure`. -/
lemma uniformUnitMeasure_def :
    uniformUnitMeasure = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) := by rfl

private lemma uniformUnitMeasure_props :
    IsProbabilityMeasure uniformUnitMeasure ∧ NullSingletonClass uniformUnitMeasure ∧
    NullSingletonClass (uniformUnitMeasure.map id) ∧
    (∀ᵐ z ∂uniformUnitMeasure, z ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ y : ℝ, uniformUnitMeasure.real {z : ℝ | z ≤ y} = clampInterval 0 1 y) := by
  have hvol1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hprob : IsProbabilityMeasure uniformUnitMeasure :=
    MeasureTheory.pdf.IsUniform.isProbabilityMeasure (by rw [hvol1]; exact one_ne_zero)
      (by rw [hvol1]; exact ENNReal.one_ne_top) MeasureTheory.pdf.IsUniform.cond
  have hnull : NullSingletonClass uniformUnitMeasure := ⟨fun x ↦ by
    rw [uniformUnitMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, mul_eq_zero]
    exact Or.inr (measure_mono_null Set.inter_subset_right (measure_singleton x))⟩
  have hsupp : ∀ᵐ z ∂uniformUnitMeasure, z ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; change uniformUnitMeasure ((Set.Icc (0 : ℝ) 1)ᶜ) = 0
    simp [uniformUnitMeasure_def, ProbabilityTheory.cond_apply, measurableSet_Icc]
  refine ⟨hprob, hnull, by rwa [Measure.map_id], hsupp, fun y ↦ ?_⟩
  change (uniformUnitMeasure (Set.Iic y)).toReal = clampInterval 0 1 y
  rw [uniformUnitMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, hvol1, inv_one,
    one_mul]
  rcases lt_trichotomy y 0 with hy0 | rfl | hypos
  · have hempty : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = ∅ := Set.eq_empty_iff_forall_notMem.2
      fun z hz ↦ by have h1 := hz.1.1; have h2 : z ≤ y := hz.2; linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero, clampInterval_of_le_left zero_le_one hy0.le]
  · have hsing : Set.Icc (0 : ℝ) 1 ∩ Set.Iic 0 = {0} := Set.ext fun z ↦
      ⟨fun hz ↦ le_antisymm hz.2 hz.1.1,
       fun hz ↦ by subst hz; exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl⟩⟩
    rw [hsing, measure_singleton, ENNReal.toReal_zero, clampInterval_of_le_left zero_le_one le_rfl]
  · rcases le_or_gt y 1 with hy1 | hygt1
    · have hicc : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = Set.Icc 0 y := Set.ext fun z ↦
        ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy1⟩, h.2⟩⟩
      rw [hicc, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hypos.le,
        clampInterval_of_mem_Icc ⟨hypos.le, hy1⟩]
    · have hicc : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y = Set.Icc 0 1 :=
        Set.inter_eq_left.2 fun _ hz ↦ hz.2.trans hygt1.le
      rw [hicc, hvol1, ENNReal.toReal_one, clampInterval_of_right_le zero_le_one hygt1.le]

private lemma unif_terminal_F_and_M {T : ℕ} (hT : 0 < T) :
    let μ : ℕ → Measure ℝ := fun _ ↦ uniformUnitMeasure
    let ω : ℕ → ℝ → ℝ := fun _ ↦ id
    (∀ y, mappingF T μ 1 2 1 ω 0 2 (fun _ ↦ 1) (T - 1) y = -2 + 3 * clampInterval 0 1 y) ∧
    stageThreshold T μ 1 2 1 ω 0 2 (fun _ ↦ 1) (T - 1) = 1 := by
  obtain ⟨hprob, _, hnull_map, hsupp, hcdf⟩ := uniformUnitMeasure_props
  let _ := hprob; let _ := hnull_map
  intro μ ω
  have hFeq : ∀ y, mappingF T μ 1 2 1 ω 0 2 (fun _ ↦ 1) (T - 1) y =
      -2 + 3 * clampInterval 0 1 y := fun y ↦ by
    have hl := mappingF_last_eq_cdf hT μ 1 2 1 ω 0 2 (fun _ ↦ 1) measurable_id y
    change _ = -2 + (2 + 1) * uniformUnitMeasure.real {z : ℝ | z ≤ y} at hl
    rw [hl, hcdf y]; ring
  have hkT : T - 1 < T := by omega
  obtain ⟨_, hmin, _⟩ := monotoneOn_and_extrema_mappingF (T := T) (μ := μ) (ω := ω)
    (d := fun _ ↦ 0) (D := fun _ ↦ 1) (xL := 0) (xU := 2) zero_lt_one (by norm_num : (0 : ℝ) < 2)
    zero_lt_one (fun _ _ ↦ hprob) (fun _ _ ↦ hnull_map) (fun _ _ ↦ measurable_id)
    (fun _ _ ↦ ⟨le_rfl, zero_le_one, by norm_num⟩) (fun _ _ ↦ hsupp) hkT
  refine ⟨hFeq, ?_⟩
  rw [stageThreshold_eq hkT, thresholdOfMapping_def, hmin, zero_add, hFeq 1,
    clampInterval_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; split_ifs <;> norm_num at *

/-- **Counterexample to global `ℝ`-extrema in `paperGlobalThreshold`.**
Under atomless `uniformUnitMeasure` on `[0, 1]` with `c = 1, s = 2, h = 1`, `xL = 0, xU = 2`,
`d = 0, D = 1`, and `T = 1`, `sInf (Set.range F0) = -2 ≠ 1 = F0 (0 + 1)` and the global-extrema
threshold produces an infeasible request `1 / 3 < 1` at `x0 = 0` disagreeing with
`optimalRequestOfThreshold`. -/
theorem errata_counterexample_global_extrema :
    let μ : ℕ → Measure ℝ := fun _ ↦ uniformUnitMeasure; let ω : ℕ → ℝ → ℝ := fun _ ↦ id
    let F0 := mappingF 1 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0
    let Mtilde0 := stageThreshold 1 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0
    let Mglob0 := paperGlobalThreshold 1 0 2 1 F0
    IsProbabilityMeasure uniformUnitMeasure ∧ NullSingletonClass uniformUnitMeasure ∧
    sInf (Set.range F0) ≠ F0 (0 + 1) ∧
    max (Mglob0 - 0) 0 ≠ optimalRequestOfThreshold 0 2 1 Mtilde0 0 ∧
    0 + max (Mglob0 - 0) 0 < 0 + 1 := by
  obtain ⟨hprob, hnull, _, _, _⟩ := uniformUnitMeasure_props
  obtain ⟨hF0_eq, hMtilde⟩ := unif_terminal_F_and_M Nat.one_pos
  intro μ ω F0 Mtilde0 Mglob0
  change (∀ y, F0 y = -2 + 3 * clampInterval 0 1 y) at hF0_eq; change Mtilde0 = 1 at hMtilde
  have hInf : sInf (Set.range F0) = -2 := IsLeast.csInf_eq
    ⟨⟨-1, by rw [hF0_eq (-1), clampInterval_of_le_left zero_le_one (by norm_num)]; norm_num⟩,
     by rintro _ ⟨y, rfl⟩; rw [hF0_eq y]; linarith [(clampInterval_mem_Icc zero_le_one y).1]⟩
  have hSup : sSup (Set.range F0) = 1 := IsGreatest.csSup_eq
    ⟨⟨1, by rw [hF0_eq 1, clampInterval_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; norm_num⟩,
     by rintro _ ⟨y, rfl⟩; rw [hF0_eq y]; linarith [(clampInterval_mem_Icc zero_le_one y).2]⟩
  have hF0_one : F0 (0 + 1) = 1 := by
    rw [zero_add, hF0_eq 1, clampInterval_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; norm_num
  have hpinv : pseudoInv F0 (-1) = 1 / 3 := by
    rw [pseudoInv_def]; refine IsLeast.csInf_eq ⟨?_, fun y hy ↦ ?_⟩
    · change -1 ≤ F0 (1 / 3)
      rw [hF0_eq (1 / 3), clampInterval_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
    · change -1 ≤ F0 y at hy; rw [hF0_eq y] at hy; by_contra hlt; push Not at hlt
      rcases le_or_gt y 0 with hy0 | hypos
      · rw [clampInterval_of_le_left zero_le_one hy0] at hy; norm_num at hy
      · rw [clampInterval_of_mem_Icc ⟨hypos.le, by linarith⟩] at hy; linarith
  have hMglob : Mglob0 = 1 / 3 := by
    dsimp [Mglob0]; rw [paperGlobalThreshold_def, hInf, hSup,
      ite_eq_left_iff.2 fun hn ↦ (hn ⟨by norm_num, by norm_num⟩).elim, hpinv]
  have hopt : optimalRequestOfThreshold 0 2 1 Mtilde0 0 = 1 := by
    rw [hMtilde, optimalRequestOfThreshold_eq_clamped_sub (by norm_num) (by norm_num),
      clampInterval_of_mem_Icc ⟨by norm_num, by norm_num⟩]; norm_num
  exact ⟨hprob, hnull, by rw [hInf, hF0_one]; norm_num, by rw [hMglob, hopt]; norm_num,
    by rw [hMglob]; norm_num⟩

private lemma integrable_uniformUnit_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g uniformUnitMeasure := by
  obtain ⟨_, _, _, hsupp, _⟩ := uniformUnitMeasure_props
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hg.norm.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine Integrable.of_bound hg.measurable.aestronglyMeasurable B ?_
  filter_upwards [hsupp] with z hz; exact hB ⟨z, hz, rfl⟩

/-- **Counterexample to the sublevel indicator in the lower-boundary clamping regime.**
Under `uniformUnitMeasure` on `[0, 1]` with `c = 1, s = 2, h = 1`, `xL = 0, xU = 2`,
`d = 0, D = 1`, and `T = 2`, at `x0 = 3 / 2 > Mtilde0 = 1`, `paperSublevelStepG` strictly
underestimates the true `bellmanCostToGo` value. -/
theorem errata_counterexample_sublevel_indicator :
    let μ : ℕ → Measure ℝ := fun _ ↦ uniformUnitMeasure; let ω : ℕ → ℝ → ℝ := fun _ ↦ id
    let F1 := mappingF 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 1
    let G1 := mappingG 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 1
    let Mtilde1 := stageThreshold 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 1
    let Mtilde0 := stageThreshold 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0
    Mtilde1 = 1 ∧ Mtilde0 = 1 ∧
    paperSublevelStepG uniformUnitMeasure 1 2 1 id F1 G1 Mtilde1 (3 / 2) <
      bellmanCostToGo 2 μ 1 (newsvendorPenalty 2 1) ω 0 2 (fun _ ↦ 1) 0 (3 / 2) := by
  obtain ⟨hprob, _, hnull_map, hsupp, _⟩ := uniformUnitMeasure_props
  let _ := hprob; let _ := hnull_map; intro μ ω F1 G1 Mtilde1 Mtilde0
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hbounds : ∀ k < 2, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) + 1 ≤ 2 :=
    fun _ _ ↦ ⟨le_rfl, zero_le_one, by norm_num⟩
  have h1lt2 : 1 < 2 := by decide
  have h0lt2 : 0 < 2 := by decide
  obtain ⟨hF1_eq, hM1⟩ := unif_terminal_F_and_M h0lt2
  change ∀ y, F1 y = -2 + 3 * clampInterval 0 1 y at hF1_eq; change Mtilde1 = 1 at hM1
  have hF0_one : mappingF 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0 (0 + 1) = 0 := by
    rw [zero_add, mappingF_step h1lt2]
    change ∫ z, (newsvendorDeriv 2 1 (1 - z) +
      if 1 - z ≤ Mtilde1 then -1 else F1 (1 - z)) ∂uniformUnitMeasure = 0
    rw [hM1]
    have hzero_ae : (fun z : ℝ ↦ newsvendorDeriv 2 1 (1 - z) +
        if 1 - z ≤ 1 then -1 else F1 (1 - z)) =ᵐ[uniformUnitMeasure] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hsupp] with z hz
      rw [newsvendorDeriv_of_nonneg (by linarith [hz.2]),
        ite_eq_left_iff.2 fun hn ↦ (hn (by linarith [hz.1])).elim]; norm_num
    rw [integral_congr_ae hzero_ae, integral_zero]
  obtain ⟨_, hmin0, _⟩ := monotoneOn_and_extrema_mappingF (T := 2) (μ := μ) (ω := ω)
    (d := fun _ ↦ 0) (D := fun _ ↦ 1) (xL := 0) (xU := 2) zero_lt_one h2pos zero_lt_one
    (fun _ _ ↦ hprob) (fun _ _ ↦ hnull_map) (fun _ _ ↦ measurable_id) hbounds (fun _ _ ↦ hsupp)
    h0lt2
  have hM0 : Mtilde0 = 1 := by
    dsimp [Mtilde0]; rw [stageThreshold_eq h0lt2, thresholdOfMapping_def, hmin0, hF0_one]
    split_ifs <;> norm_num at *
  have hJ0 : bellmanCostToGo 2 μ 1 (newsvendorPenalty 2 1) ω 0 2 (fun _ ↦ 1) 0 (3 / 2) =
      mappingG 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0 (3 / 2) := by
    have hthm := (closedForm_optimalRequest_and_bellmanCostToGo (T := 2) (μ := μ) (ω := ω)
      (d := fun _ ↦ 0) (D := fun _ ↦ 1) (xL := 0) (xU := 2) zero_lt_one h2pos zero_lt_one
      (fun _ _ ↦ hprob) (fun _ _ ↦ hnull_map) (fun _ _ ↦ measurable_id) hbounds (fun _ _ ↦ hsupp)
      h0lt2 (show (3 / 2 : ℝ) ≤ 2 by norm_num)).2.2.2.2
    change bellmanCostToGo 2 μ 1 (newsvendorPenalty 2 1) ω 0 2 (fun _ ↦ 1) 0 (3 / 2) =
      if (3 / 2 : ℝ) ≤ Mtilde0 then 1 * (Mtilde0 - 3 / 2) +
        mappingG 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0 Mtilde0
      else mappingG 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0 (3 / 2) at hthm
    rw [hthm, hM0]; norm_num
  obtain ⟨hderG1, _, hcontF1⟩ := hasDerivAt_mappingG (T := 2) (μ := μ) (ω := ω) (d := fun _ ↦ 0)
    (D := fun _ ↦ 1) (xL := 0) (xU := 2) zero_lt_one h2pos zero_lt_one (fun _ _ ↦ hprob)
    (fun _ _ ↦ hnull_map) (fun _ _ ↦ measurable_id) hbounds (fun _ _ ↦ hsupp) h1lt2
  change ∀ y : ℝ, HasDerivAt G1 (F1 y) y at hderG1; change Continuous F1 at hcontF1
  have hdiffG1 : Differentiable ℝ G1 := fun y ↦ (hderG1 y).differentiableAt
  let φ : ℝ → ℝ := fun z ↦ newsvendorPenalty 2 1 (3 / 2 - z) +
    if F1 (3 / 2 - z) ≤ -1 then 1 * (Mtilde1 - (3 / 2 - z)) + G1 Mtilde1 else G1 (3 / 2 - z)
  let ψ : ℝ → ℝ := fun z ↦ newsvendorPenalty 2 1 (3 / 2 - z) +
    if 3 / 2 - z ≤ Mtilde1 then 1 * (Mtilde1 - (3 / 2 - z)) + G1 Mtilde1 else G1 (3 / 2 - z)
  have hIntP : Integrable (fun z ↦ newsvendorPenalty 2 1 (3 / 2 - z)) uniformUnitMeasure :=
    integrable_uniformUnit_of_continuous ((lipschitzWith_newsvendorPenalty (by norm_num)
      zero_le_one).continuous.comp (continuous_const.sub continuous_id))
  have hIntG : Integrable (fun z ↦ G1 (3 / 2 - z)) uniformUnitMeasure :=
    integrable_uniformUnit_of_continuous (hdiffG1.continuous.comp
      (continuous_const.sub continuous_id))
  have hIntLin : Integrable (fun z ↦ 1 * (Mtilde1 - (3 / 2 - z)) + G1 Mtilde1)
      uniformUnitMeasure := integrable_uniformUnit_of_continuous (by fun_prop)
  have hm_sub : MeasurableSet {z : ℝ | F1 (3 / 2 - z) ≤ -1} :=
    (hcontF1.measurable.comp (measurable_const.sub measurable_id)) measurableSet_Iic
  have hm_thr : MeasurableSet {z : ℝ | 3 / 2 - z ≤ Mtilde1} :=
    (measurable_const.sub measurable_id) measurableSet_Iic
  have hite_eq : ∀ (P : ℝ → Prop) [DecidablePred P] (a b : ℝ → ℝ),
      (fun z ↦ if P z then a z else b z) =
        fun z ↦ ({z | P z}).indicator a z + ({z | P z}ᶜ).indicator b z := fun P _ a b ↦ by
    funext z; by_cases hz : P z <;> simp [hz]
  have hIntφ : Integrable φ uniformUnitMeasure := hIntP.add (by
    rw [hite_eq]; exact (hIntLin.indicator hm_sub).add (hIntG.indicator hm_sub.compl))
  have hIntψ : Integrable ψ uniformUnitMeasure := hIntP.add (by
    rw [hite_eq]; exact (hIntLin.indicator hm_thr).add (hIntG.indicator hm_thr.compl))
  have hdiff_bounds : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ψ z - φ z ∧ (z ∈ Set.Icc (3 / 4 : ℝ) 1 → (1 / 8 : ℝ) ≤ ψ z - φ z) := fun z hz ↦ by
    have hF1_gt : -1 < F1 (3 / 2 - z) := by
      rw [hF1_eq (3 / 2 - z)]; rcases le_or_gt (3 / 2 - z) 1 with hu1 | hugt1
      · rw [clampInterval_of_mem_Icc ⟨by linarith [hz.2], hu1⟩]; linarith [hz.2]
      · rw [clampInterval_of_right_le zero_le_one hugt1.le]; norm_num
    have hφz : φ z = newsvendorPenalty 2 1 (3 / 2 - z) + G1 (3 / 2 - z) := by
      dsimp [φ]; rw [ite_eq_right_iff.2 fun hle ↦ (not_le.2 hF1_gt hle).elim]
    by_cases hle1 : 3 / 2 - z ≤ 1
    · have hψz : ψ z = newsvendorPenalty 2 1 (3 / 2 - z) + (1 - (3 / 2 - z)) + G1 1 := by
        dsimp [ψ]; rw [hM1, ite_eq_left_iff.2 fun hn ↦ (hn hle1).elim]; ring
      have hmvt : -(1 / 2) * (1 - (3 / 2 - z)) ≤ G1 1 - G1 (3 / 2 - z) := by
        rcases eq_or_lt_of_le hle1 with heq | hlt
        · rw [heq]; norm_num
        · obtain ⟨ξ, hξ, hslope⟩ :=
            exists_deriv_eq_slope G1 hlt hdiffG1.continuous.continuousOn hdiffG1.differentiableOn
          rw [(hderG1 ξ).deriv] at hslope
          have hFξ : -(1 / 2 : ℝ) ≤ F1 ξ := by
            rw [hF1_eq ξ, clampInterval_of_mem_Icc ⟨by linarith [hξ.1, hz.2], hξ.2.le⟩]
            linarith [hξ.1, hz.2]
          have hpos : 0 < 1 - (3 / 2 - z) := sub_pos.2 hlt
          have hmul := mul_le_mul_of_nonneg_right (hFξ.trans_eq hslope) hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
      refine ⟨by rw [hψz, hφz]; linarith, fun hzS ↦ by rw [hψz, hφz]; linarith [hzS.1]⟩
    · have hψz : ψ z = newsvendorPenalty 2 1 (3 / 2 - z) + G1 (3 / 2 - z) := by
        dsimp [ψ]; rw [hM1, ite_eq_right_iff.2 fun hle ↦ (hle1 hle).elim]
      exact ⟨by rw [hψz, hφz]; norm_num, fun hzS ↦ (hle1 (by linarith [hzS.1])).elim⟩
  have hS_meas : uniformUnitMeasure.real (Set.Icc (3 / 4 : ℝ) 1) = 1 / 4 := by
    have hvol1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
    have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (3 / 4 : ℝ) 1 = Set.Icc (3 / 4 : ℝ) 1 :=
      Set.inter_eq_right.2 fun _ hz ↦ ⟨by linarith [hz.1], hz.2⟩
    rw [Measure.real_def, uniformUnitMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc,
      hvol1, inv_one, one_mul, hsub, Real.volume_Icc]; norm_num
  have hpos_int : 0 < ∫ z, (ψ z - φ z) ∂uniformUnitMeasure := by
    have hle_int : ∫ z, (Set.Icc (3 / 4 : ℝ) 1).indicator (fun _ ↦ (1 / 8 : ℝ)) z
        ∂uniformUnitMeasure ≤ ∫ z, (ψ z - φ z) ∂uniformUnitMeasure := by
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_Icc)
        (hIntψ.sub hIntφ) ?_; filter_upwards [hsupp] with z hz
      by_cases hzS : z ∈ Set.Icc (3 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem hzS]; exact (hdiff_bounds z hz).2 hzS
      · rw [Set.indicator_of_notMem hzS]; exact (hdiff_bounds z hz).1
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, hS_meas] at hle_int
    linarith
  rw [integral_sub hIntψ hIntφ] at hpos_int
  have hpap_eq : ∫ z, φ z ∂uniformUnitMeasure =
      paperSublevelStepG uniformUnitMeasure 1 2 1 id F1 G1 Mtilde1 (3 / 2) := by rfl
  have hrep_eq : ∫ z, ψ z ∂uniformUnitMeasure =
      mappingG 2 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0 (3 / 2) := by rw [mappingG_step h1lt2]; rfl
  exact ⟨hM1, hM0, by rw [hJ0, ← hpap_eq, ← hrep_eq]; linarith⟩

/-- Non-degenerate two-point uniform discrete probability measure `(1 / 2) δ_0 + (1 / 2) δ_1`. -/
noncomputable def twoPointUniformMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `twoPointUniformMeasure`. -/
lemma twoPointUniformMeasure_def : twoPointUniformMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by rfl

private lemma integral_twoPointUniformMeasure {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂twoPointUniformMeasure = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hint0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp [eNorm_lt_top])).smul_measure h12
  have hint1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp [eNorm_lt_top])).smul_measure h12
  rw [twoPointUniformMeasure_def, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_dirac' g 0 hg.stronglyMeasurable,
    integral_dirac' g 1 hg.stronglyMeasurable]; norm_num

/-- **Counterexample to differentiability of `mappingG` under a discrete PMF.**
Under the non-degenerate two-point uniform discrete distribution `twoPointUniformMeasure` on
`{0, 1} ⊆ [0, 1]` with `c = 1, s = 2, h = 1`, `xL = 0, xU = 2`, `d = 0, D = 1`, and `T = 1`,
`mappingG` has left slope `-2` and right slope `-1 / 2` at `y = 0`, so `mappingG` is not
differentiable at `0` and `deriv G0 0 ≠ F0 0`. -/
theorem errata_counterexample_pmf_nondifferentiable :
    let μ : ℕ → Measure ℝ := fun _ ↦ twoPointUniformMeasure; let ω : ℕ → ℝ → ℝ := fun _ ↦ id
    let F0 := mappingF 1 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0
    let G0 := mappingG 1 μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0
    IsProbabilityMeasure twoPointUniformMeasure ∧
    (∀ᵐ z ∂twoPointUniformMeasure, z ∈ Set.Icc (0 : ℝ) 1) ∧
    ¬ DifferentiableAt ℝ G0 0 ∧ deriv G0 0 ≠ F0 0 := by
  intro μ ω F0 G0
  have hprob : IsProbabilityMeasure twoPointUniformMeasure := ⟨by
    rw [twoPointUniformMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simpa using ENNReal.add_halves 1⟩
  have hsupp : ∀ᵐ z ∂twoPointUniformMeasure, z ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; change twoPointUniformMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [twoPointUniformMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [show (0 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ by simp, show (1 : ℝ) ∉ (Set.Icc (0 : ℝ) 1)ᶜ by simp]
  have hG0_eval : ∀ y : ℝ, G0 y = (1 / 2 : ℝ) * newsvendorPenalty 2 1 y +
      (1 / 2 : ℝ) * newsvendorPenalty 2 1 (y - 1) := fun y ↦ by
    rw [show G0 y = _ from mappingG_last Nat.one_pos μ 1 2 1 ω 0 2 (fun _ ↦ 1) y]
    simpa [μ, ω, sub_zero] using integral_twoPointUniformMeasure
      (g := fun z ↦ newsvendorPenalty 2 1 (y - z))
      ((lipschitzWith_newsvendorPenalty (by norm_num) zero_le_one).continuous.measurable.comp
        (measurable_const.sub measurable_id))
  have hnot_diff : ¬ DifferentiableAt ℝ G0 0 := fun hd ↦ by
    have h0 := hd.hasDerivAt
    let gL : ℝ → ℝ := fun y ↦ 1 - 2 * y; let gR : ℝ → ℝ := fun y ↦ 1 - (1 / 2 : ℝ) * y
    have hgL_eq : ∀ y ∈ Set.Iic (0 : ℝ), G0 y = gL y := fun y hy ↦ by
      rw [hG0_eval y, newsvendorPenalty_of_nonpos hy,
        newsvendorPenalty_of_nonpos (by linarith [hy.out] : y - 1 ≤ 0)]; dsimp [gL]; ring
    have hgR_eq : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), G0 y = gR y := fun y hy ↦ by
      rw [hG0_eval y, newsvendorPenalty_of_nonneg hy.1,
        newsvendorPenalty_of_nonpos (by linarith [hy.2] : y - 1 ≤ 0)]; dsimp [gR]; ring
    have hdL_G : HasDerivWithinAt gL (deriv G0 0) (Set.Iic 0) 0 :=
      h0.hasDerivWithinAt.congr (fun y hy ↦ (hgL_eq y hy).symm) (hgL_eq 0 le_rfl).symm
    have hdL : HasDerivWithinAt gL (-2) (Set.Iic 0) 0 := by
      have h1 : HasDerivAt gL (0 - 2 * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      rw [show (0 : ℝ) - 2 * 1 = -2 by ring] at h1; exact h1.hasDerivWithinAt
    have heqL : deriv G0 0 = -2 := by
      simpa using DFunLike.congr_fun ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq hdL_G hdL) 1
    have hdR_G : HasDerivWithinAt gR (deriv G0 0) (Set.Icc 0 (1 / 2)) 0 :=
      h0.hasDerivWithinAt.congr (fun y h ↦ (hgR_eq y h).symm) (hgR_eq 0 ⟨le_rfl, by norm_num⟩).symm
    have hdR : HasDerivWithinAt gR (-(1 / 2 : ℝ)) (Set.Icc 0 (1 / 2)) 0 := by
      have h1 : HasDerivAt gR (0 - (1 / 2 : ℝ) * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ))
      rw [show (0 : ℝ) - (1 / 2 : ℝ) * 1 = -(1 / 2 : ℝ) by ring] at h1; exact h1.hasDerivWithinAt
    have heqR : deriv G0 0 = -(1 / 2 : ℝ) := by
      simpa using DFunLike.congr_fun
        ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 ⟨le_rfl, by norm_num⟩).eq hdR_G hdR) 1
    linarith
  have hF0_zero : F0 0 = -(1 / 2 : ℝ) := by
    rw [show F0 0 = _ from mappingF_last Nat.one_pos μ 1 2 1 ω 0 2 (fun _ ↦ 1) 0]
    have hint := integral_twoPointUniformMeasure (g := fun z ↦ newsvendorDeriv 2 1 (0 - z))
      ((measurable_newsvendorDeriv 2 1).comp (measurable_const.sub measurable_id))
    simp only [sub_zero, zero_sub, newsvendorDeriv_of_nonneg le_rfl,
      newsvendorDeriv_of_neg (by norm_num : (-1 : ℝ) < 0)] at hint
    simpa [μ, ω] using hint.trans (by norm_num)
  refine ⟨hprob, hsupp, hnot_diff, ?_⟩
  rw [deriv_zero_of_not_differentiableAt hnot_diff, hF0_zero]; norm_num

end ErrataAndEquivalence

end Papers.arxiv_2209_04789
