module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_03731.PerronLimits
public import Papers.arxiv_2205_03731.WordValuedKL

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Optimal Type-I and Type-II Shaping Bounds (`arXiv:2205.03731v1`, Section IV)

This module formalizes Section IV (`paper.tex:701-804`) of Liu–Li–Huang–Siegel
(`arXiv:2205.03731v1`):
1. Type-I optimization Problem (29) (`type1MinAvgCostOpt`), the Gibbs lower bound and uniqueness
   of the inverse temperature `S > 0` on cost-diverse graphs, the Case-1 literal counterexample
   `div2Channel` to Theorem 5 (`type1_shaping_literal_counterexample`), the sharp repaired
   Theorem 5 (`type1_shaping_bound`, `type1_shaping_bound_at_zero`, plus cost-uniform
   `type1_shaping_costUniform`), and Remark 2 (`type1_shaping_optimal_markov_approx`).
2. Type-II optimization Problem (33) (`type2MinTotalCostOpt`, `type2MinTotalCostAtFactor`),
   Theorem 6 (`type2_shaping_bound`) establishing `T_min = H₂(X) / S⋆` with expansion factor
   `f⋆ = H₂(X) / H(S⋆)` when no cost-0 cycle exists, and the cost-0-cycle monotonicity theorem
   (`type2MinTotalCost_antitone_of_hasCostZeroCycle`) via concavity of `edgeFlowEntropyRate`.

## Main declarations

- `type1MinAvgCostOpt`, `maxentropicEntropyRateInf`, `existsUnique_type1_exp_of_isCostDiverse`,
  `type1_shaping_bound`, `type1_shaping_costUniform`, `type1_shaping_optimal_markov_approx`.
- `div2Channel`, `div2Channel_isCostDiverse`, `div2ZeroCostCode`,
  `type1_shaping_literal_counterexample`.
- `type2MinTotalCostAtFactor`, `type2MinTotalCostOpt`, `type2_shaping_flow_bound`,
  `type2MinTotalCostOpt_eq`, `type2_shaping_bound`, `edgeFlowEntropyRate_concavity`,
  `type2MinTotalCost_antitone_of_hasCostZeroCycle`.

## Source correspondence

- `paper.tex:701-804`: Problems (29) and (33), Theorem 5
  (`state::thm::type1_shaping`), Remark 2 (`state::rmk::approxiamatemarkov`), and Theorem 6
  (`state::thm::type2_shaping`).

## Formalization Notes

- Theorem 5 (`state::thm::type1_shaping`, `paper.tex:724-747`) omits the feasibility interval
  `H_∞ < H₂(X)/f ≤ H(0)` on cost-diverse graphs (`div2Channel` achieves `A(φ) = 0` at
  `H₂(X)/f = 1/2 < log₂((1+√5)/2)`). Formalized via `type1_shaping_literal_counterexample` and
  sharp `type1_shaping_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open Filter InformationTheory ProbabilityTheory TauCeti
open scoped BigOperators Matrix Topology

section Type1OptimizationAndTheorem4

variable {V : Type*} [Fintype V]

/-- Type-I shaping optimization problem (Eq. (29), `paper.tex:710-720`): minimum average cost
over stationary edge flows with entropy rate at least `R`. -/
def type1MinAvgCostOpt (ch : CostlyChannel V) (R : ℝ) : ℝ :=
  sInf {edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : R ≤ edgeFlowEntropyRate P_e)}

lemma type1MinAvgCostOpt_def (ch : CostlyChannel V) (R : ℝ) :
    type1MinAvgCostOpt ch R =
      sInf {edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
        (_ : R ≤ edgeFlowEntropyRate P_e)} := by
  simp only [type1MinAvgCostOpt]

/-- Every stationary edge flow has entropy rate at most `log₂ λ(0) = H(0)`. -/
theorem edgeFlowEntropyRate_le_logb_perronRootS_zero [Nonempty V] (ch : CostlyChannel V)
    {P_e : V × V → ℝ} (hP : IsStationaryEdgeFlow ch P_e) :
    edgeFlowEntropyRate P_e ≤ Real.logb 2 (perronRootS ch 0) := by
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP 0
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP 0
  rw [zero_mul, zero_add] at hid
  linarith

lemma maxentropicEntropyRate_zero [Nonempty V] (ch : CostlyChannel V) :
    maxentropicEntropyRate ch 0 = Real.logb 2 (perronRootS ch 0) := by
  rw [maxentropicEntropyRate_eq ch 0, zero_mul, add_zero]

/-- Necessary expansion-factor lower bound `H₂(X) / log₂ λ(0) ≤ f` for any finite-state code
when `1 < λ(0)` and `1 ≤ q`. -/
theorem expansionFactor_ge_of_fscode {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (hq : 1 ≤ q) (hlt : 1 < perronRootS ch 0) :
    InformationTheory.pmfEntropyBase 2 src.pmf / Real.logb 2 (perronRootS ch 0) ≤
      expansionFactor φ src hVG := by
  have : Nonempty V := ⟨φ.startState⟩
  have hlog : 0 < Real.logb 2 (perronRootS ch 0) :=
    Real.logb_pos (by norm_num) hlt
  have hfeas := shaping_feasibility_entropy_bound φ src hVG hq
  have hcap := edgeFlowEntropyRate_le_logb_perronRootS_zero ch
    (isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG)
  have hf_pos : 0 < expansionFactor φ src hVG := expansionFactor_pos φ src hVG hq
  rw [div_le_iff₀ hlog, ← div_le_iff₀' hf_pos]
  exact hfeas.trans hcap

/-- Core Gibbs comparison for Type-I shaping: if `0 < S` and `H(S) ≤ H(P_e)`, then
`W(S) ≤ W(P_e)`. -/
theorem maxentropicAvgCost_le_of_le_entropyRate [Nonempty V] (ch : CostlyChannel V) {S : ℝ}
    (hS : 0 < S) {P_e : V × V → ℝ} (hP : IsStationaryEdgeFlow ch P_e)
    (hR : maxentropicEntropyRate ch S ≤ edgeFlowEntropyRate P_e) :
    maxentropicAvgCost ch S ≤ edgeFlowAvgCost ch P_e := by
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP S
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP S
  rw [maxentropicEntropyRate_eq ch S] at hR
  exact le_of_mul_le_mul_left (by linarith) hS

/-- Equality characterization in the Type-I Gibbs bound: achieving `W(P_e) = W(S)` with
`H(S) ≤ H(P_e)` forces `D(P_e ‖ P(S)) = 0`, `H(P_e) = H(S)`, and `P_e = P_e(S)`. -/
theorem eq_maxentropicEdgeDist_of_entropyRate_le_of_avgCost_eq [Nonempty V] (ch : CostlyChannel V)
    (S : ℝ) {P_e : V × V → ℝ} (hP : IsStationaryEdgeFlow ch P_e)
    (hR : maxentropicEntropyRate ch S ≤ edgeFlowEntropyRate P_e)
    (hW : edgeFlowAvgCost ch P_e = maxentropicAvgCost ch S) :
    edgeFlowCondKL P_e (maxentropicKernel ch S) = 0 ∧
      edgeFlowEntropyRate P_e = maxentropicEntropyRate ch S ∧
      P_e = maxentropicEdgeDist ch S := by
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP S
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP S
  have hH_eq := maxentropicEntropyRate_eq ch S
  rw [hW] at hid
  have hkl0 : edgeFlowCondKL P_e (maxentropicKernel ch S) = 0 := by linarith
  have hH : edgeFlowEntropyRate P_e = maxentropicEntropyRate ch S := by linarith
  exact ⟨hkl0, hH, (edgeFlowCondKL_maxentropicKernel_eq_zero_iff ch hP S).mp hkl0⟩

/-- Exact solution to Problem (29) at `R = H(S)` for any `S ≥ 0`. -/
theorem type1MinAvgCostOpt_eq_maxentropicAvgCost [Nonempty V] (ch : CostlyChannel V) {S : ℝ}
    (hS : 0 ≤ S) :
    type1MinAvgCostOpt ch (maxentropicEntropyRate ch S) = maxentropicAvgCost ch S := by
  rw [type1MinAvgCostOpt_def]
  let E := {edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : maxentropicEntropyRate ch S ≤ edgeFlowEntropyRate P_e)}
  have hmem : maxentropicAvgCost ch S ∈ E := ⟨maxentropicEdgeDist ch S,
    isStationaryEdgeFlow_maxentropicEdgeDist ch S,
    (maxentropicEntropyRate_eq_edgeFlowEntropyRate ch S).le,
    (maxentropicAvgCost_eq_edgeFlowAvgCost ch S).symm⟩
  have hlower : ∀ x ∈ E, maxentropicAvgCost ch S ≤ x := by
    rintro x ⟨P_e, hP, hR, rfl⟩
    rcases eq_or_lt_of_le hS with rfl | hS_pos
    · have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP 0
      have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP 0
      rw [maxentropicEntropyRate_zero] at hR
      rw [zero_mul, zero_add] at hid
      have hkl0 : edgeFlowCondKL P_e (maxentropicKernel ch 0) = 0 := by linarith
      have hPe := (edgeFlowCondKL_maxentropicKernel_eq_zero_iff ch hP 0).mp hkl0
      rw [hPe, ← maxentropicAvgCost_eq_edgeFlowAvgCost ch 0]
    · exact maxentropicAvgCost_le_of_le_entropyRate ch hS_pos hP hR
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

/-- Formula `(R - log₂ λ(S)) / S = W(S)` whenever `H(S) = R` and `S ≠ 0`. -/
lemma maxentropicAvgCost_eq_sub_logb_div [Nonempty V] (ch : CostlyChannel V) {S R : ℝ}
    (hS : S ≠ 0) (hR : maxentropicEntropyRate ch S = R) :
    maxentropicAvgCost ch S = R / S - Real.logb 2 (perronRootS ch S) / S := by
  have hid := maxentropicEntropyRate_eq ch S
  rw [hR] at hid
  field_simp [hS]
  linarith

/-- Limiting infimum `H_∞ = inf_{S ≥ 0} H(S)` of the maxentropic entropy rate as `S → ∞`. -/
def maxentropicEntropyRateInf [Nonempty V] (ch : CostlyChannel V) : ℝ :=
  sInf (maxentropicEntropyRate ch '' Set.Ici 0)

lemma maxentropicEntropyRateInf_def [Nonempty V] (ch : CostlyChannel V) :
    maxentropicEntropyRateInf ch = sInf (maxentropicEntropyRate ch '' Set.Ici 0) := by
  simp only [maxentropicEntropyRateInf]

/-- On a cost-diverse graph, for any target entropy rate `R` strictly between `H_∞` and `H(0)`,
there exists a unique `S ≥ 0` (necessarily `0 < S`) solving `H(S) = R`. -/
theorem existsUnique_type1_exp_of_isCostDiverse [Nonempty V] (ch : CostlyChannel V)
    (hdiv : IsCostDiverse ch) {R : ℝ}
    (hinf : maxentropicEntropyRateInf ch < R) (hzero : R < maxentropicEntropyRate ch 0) :
    ∃! S : ℝ, 0 ≤ S ∧ maxentropicEntropyRate ch S = R := by
  have hbdd : BddBelow (maxentropicEntropyRate ch '' Set.Ici 0) :=
    ⟨0, by rintro y ⟨S, _, rfl⟩; exact maxentropicEntropyRate_nonneg ch S⟩
  have hne : (maxentropicEntropyRate ch '' Set.Ici 0).Nonempty := ⟨_, ⟨0, le_rfl, rfl⟩⟩
  obtain ⟨y, ⟨S₁, hS₁_nn, rfl⟩, hy_lt⟩ := (csInf_lt_iff hbdd hne).mp hinf
  have hivt := intermediate_value_Icc' hS₁_nn (continuous_maxentropicEntropyRate ch).continuousOn
  obtain ⟨S, hS_mem, hS_eq⟩ := hivt ⟨hy_lt.le, hzero.le⟩
  refine ⟨S, ⟨hS_mem.1, hS_eq⟩, fun S' ⟨hS'_nn, hS'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_maxentropicEntropyRate_of_isCostDiverse ch hdiv).injOn hS'_nn hS_mem.1
    (hS'_eq.trans hS_eq.symm)

/-- **Theorem 5 (`state::thm::type1_shaping`, `paper.tex:724-747`), sharp repaired statement**:
whenever `0 < S` solves `H(S) = H₂(X) / f`, every `FSCode` with `1 ≤ q` satisfies
`A_min(f) = W(S) = H₂(X) / (S * f) - log₂ λ(S) / S ≤ A(φ)`. -/
theorem type1_shaping_bound [Nonempty V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (hq : 1 ≤ q) {S : ℝ} (hS : 0 < S)
    (hH : maxentropicEntropyRate ch S =
      InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG) :
    type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf /
        expansionFactor φ src hVG) =
        maxentropicAvgCost ch S ∧
      maxentropicAvgCost ch S =
        InformationTheory.pmfEntropyBase 2 src.pmf / (S * expansionFactor φ src hVG) -
          Real.logb 2 (perronRootS ch S) / S ∧
      maxentropicAvgCost ch S ≤ asymptoticAvgCost φ src hVG := by
  have hfeas := shaping_feasibility_entropy_bound φ src hVG hq
  rw [← hH] at hfeas
  have hflow := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
  refine ⟨?_, ?_, ?_⟩
  · rw [← hH]
    exact type1MinAvgCostOpt_eq_maxentropicAvgCost ch hS.le
  · rw [maxentropicAvgCost_eq_sub_logb_div ch hS.ne' hH, div_div,
      mul_comm (expansionFactor _ _ _) S]
  · rw [asymptoticAvgCost_def]
    exact maxentropicAvgCost_le_of_le_entropyRate ch hS hflow hfeas

/-- **Theorem 5 (`S = 0` boundary case)**: when `H₂(X) / f = H(0) = log₂ λ(0)`, every `FSCode`
with `1 ≤ q` achieves `asymptoticEdgeProb = maxentropicEdgeDist ch 0` and
`A(φ) = W(0) = type1MinAvgCostOpt ch (H(0))`. -/
theorem type1_shaping_bound_at_zero [Nonempty V] {ch : CostlyChannel V} {X : Type*} [Fintype X]
    {q : ℕ} (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q)
    (hH : maxentropicEntropyRate ch 0 =
      InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG) :
    asymptoticEdgeProb φ src hVG = maxentropicEdgeDist ch 0 ∧
      asymptoticAvgCost φ src hVG = maxentropicAvgCost ch 0 ∧
      type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf /
        expansionFactor φ src hVG) = maxentropicAvgCost ch 0 := by
  have hfeas := shaping_feasibility_entropy_bound φ src hVG hq
  rw [← hH, maxentropicEntropyRate_zero] at hfeas
  have hflow := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hflow 0
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hflow 0
  rw [zero_mul, zero_add] at hid
  have hkl0 : edgeFlowCondKL (asymptoticEdgeProb φ src hVG) (maxentropicKernel ch 0) = 0 := by
    linarith
  have hPe := (edgeFlowCondKL_maxentropicKernel_eq_zero_iff ch hflow 0).mp hkl0
  refine ⟨hPe, ?_, ?_⟩
  · rw [asymptoticAvgCost_def, hPe, ← maxentropicAvgCost_eq_edgeFlowAvgCost ch 0]
  · rw [← hH]
    exact type1MinAvgCostOpt_eq_maxentropicAvgCost ch le_rfl

/-- **Theorem 5, cost-uniform branch (`paper.tex:745`)**: on a cost-uniform graph with potential
representation `w(e_{ij}) = -μ_i + μ_j - α`, every stationary edge flow has average cost `-α`,
and every shaping code has constant average cost `A(φ) = -α`. -/
theorem type1_shaping_costUniform [Nonempty V] (ch : CostlyChannel V) (hunif : IsCostUniform ch) :
    ∃ α : ℝ, α ≤ 0 ∧
      (∀ P_e : V × V → ℝ, IsStationaryEdgeFlow ch P_e → edgeFlowAvgCost ch P_e = -α) ∧
      (∀ {X : Type*} [Fintype X] {q : ℕ} (φ : FSCode ch X q) (src : IIDSource X)
        {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG),
        asymptoticAvgCost φ src hVG = -α) := by
  obtain ⟨μ, α, hα, hpot⟩ := exists_nonpos_potential_of_isCostUniform ch hunif
  have hflow_eq : ∀ P_e : V × V → ℝ, IsStationaryEdgeFlow ch P_e →
      edgeFlowAvgCost ch P_e = -α := by
    intro P_e hP
    rw [edgeFlowAvgCost_def]
    have hterm : ∀ i j : V, P_e (i, j) * ch.cost i j =
        P_e (i, j) * (-μ i + μ j) + P_e (i, j) * (-α) := fun i j ↦ by
      by_cases hij : ch.graph.Adj i j
      · rw [hpot i j hij]; ring
      · rw [hP.eq_zero_of_not_adj hij]; simp
    simp_rw [hterm, Finset.sum_add_distrib]
    have htel : ∑ i : V, ∑ j : V, P_e (i, j) * (-μ i + μ j) = 0 := by
      have hsplit : ∀ i j : V, P_e (i, j) * (-μ i + μ j) =
          -(P_e (i, j) * μ i) + P_e (i, j) * μ j := fun i j ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hL : ∑ i : V, ∑ j : V, P_e (i, j) * μ i =
          ∑ i : V, (∑ j : V, P_e (i, j)) * μ i :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      have hR : ∑ i : V, ∑ j : V, P_e (i, j) * μ j =
          ∑ j : V, (∑ i : V, P_e (j, i)) * μ j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, (isStationaryEdgeFlow_def ch _).mp hP |>.2.2 j]
      rw [hL, hR, neg_add_cancel]
    have hsum1 : ∑ i : V, ∑ j : V, P_e (i, j) = 1 := by
      simpa [Fintype.sum_prod_type] using hP.isProbDist.sum_eq_one
    have hconst : ∑ i : V, ∑ j : V, P_e (i, j) * (-α) = -α := by
      simp_rw [← Finset.sum_mul, hsum1, one_mul]
    rw [htel, hconst, zero_add]
  refine ⟨α, hα, hflow_eq, fun φ src _ hVG ↦ ?_⟩
  rw [asymptoticAvgCost_def]
  exact hflow_eq _ (isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG)

/-- **Remark 2 (`state::rmk::approxiamatemarkov`, `paper.tex:748-752`)**:
when the Type-I minimum average cost `W(S)` is achieved (`H(S) = H₂(X) / f`), we have
`H(Ê) = H(E)`, the empirical edge/state/transition parameters equal the maxentropic Markov chain
`(P_e(S), P_v(S), P(S))`, and the normalized prefix KL divergence vanishes as `n → ∞`. -/
theorem type1_shaping_optimal_markov_approx [Nonempty V]
    {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (hq : 1 ≤ q) (S : ℝ)
    (hH : maxentropicEntropyRate ch S =
      InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG)
    (hopt : asymptoticAvgCost φ src hVG = maxentropicAvgCost ch S) :
    edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
        InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG ∧
      asymptoticEdgeProb φ src hVG = maxentropicEdgeDist ch S ∧
      asymptoticStateProb φ src hVG = maxentropicDist ch S ∧
      hatEdgeKernel φ src hVG = maxentropicKernel ch S ∧
      Tendsto (fun n : ℕ ↦ prefixKLDiv φ src hVG n / (n : ℝ)) atTop (𝓝 0) := by
  classical
  have hfeas := shaping_feasibility_entropy_bound φ src hVG hq
  rw [← hH] at hfeas
  have hflow := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
  rw [asymptoticAvgCost_def] at hopt
  obtain ⟨_, hH_eq, hPe⟩ := eq_maxentropicEdgeDist_of_entropyRate_le_of_avgCost_eq ch S hflow
    hfeas hopt
  have hrate_eq : edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
      InformationTheory.pmfEntropyBase 2 src.pmf / expansionFactor φ src hVG :=
    hH_eq.trans hH
  have hPv : asymptoticStateProb φ src hVG = maxentropicDist ch S := by
    rw [asymptoticStateProb_def, hPe, edgeFlowVertexMarginal_maxentropicEdgeDist]
  have hker : hatEdgeKernel φ src hVG = maxentropicKernel ch S := by
    ext i j
    have hm_pos : 0 < asymptoticStateProb φ src hVG i := by
      rw [hPv]; exact maxentropicDist_pos ch S i
    rw [hatEdgeKernel_apply_of_pos φ src hVG hm_pos j, hPe, hPv, maxentropicEdgeDist_apply,
      mul_div_cancel_left₀ _ (maxentropicDist_pos ch S i).ne']
  exact ⟨hrate_eq, hPe, hPv, hker, tendsto_asymptoticNormalizedKL_eq_zero φ src hVG hq hrate_eq⟩

end Type1OptimizationAndTheorem4

section Theorem4Counterexample

/-- Two-state complete directed graph on `Fin 2`. -/
@[expose] def completeFin2Graph : Digraph (Fin 2) where
  Adj _ _ := True

lemma completeFin2Graph_irreducible : (completeFin2Graph.adjMatrix ℝ).IsIrreducible := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num)]
  intro i j
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, Digraph.adjMatrix_apply_of_adj (show completeFin2Graph.Adj i j from trivial)]
  exact zero_lt_one

/-- Costly 2-state channel `div2Channel` on `completeFin2Graph` with `cost 1 1 = 1` and all other
edge costs `0`. This satisfies all standing assumptions (`CostlyChannel`, `IsCostDiverse`), yet
refutes literal Theorem 5 (`state::thm::type1_shaping`) when
`H₂(X) / f = 1/2 < log₂((1 + √5)/2)`. -/
@[expose] def div2Channel : CostlyChannel (Fin 2) where
  graph := completeFin2Graph
  cost i j := if i = 1 ∧ j = 1 then 1 else 0
  cost_nonneg i j := by split_ifs <;> norm_num
  irreducible := completeFin2Graph_irreducible

lemma div2Channel_cost_apply (i j : Fin 2) :
    div2Channel.cost i j = if i = 1 ∧ j = 1 then 1 else 0 := rfl

lemma div2Channel_isCostDiverse : IsCostDiverse div2Channel := by
  let e00 : div2Channel.graph.Adj 0 0 := trivial
  let e01 : div2Channel.graph.Adj 0 1 := trivial
  let e11 : div2Channel.graph.Adj 1 1 := trivial
  let p : ArrowWalk div2Channel.graph.AdjHom 0 1 :=
    ((ArrowWalk.nil 0).cons (PLift.up e00)).cons (PLift.up e01)
  let q : ArrowWalk div2Channel.graph.AdjHom 0 1 :=
    ((ArrowWalk.nil 0).cons (PLift.up e01)).cons (PLift.up e11)
  rw [isCostDiverse_def]
  refine ⟨0, 1, p, q, rfl, ?_⟩
  simp [p, q, div2Channel_cost_apply]

private lemma fibMatrix_mulVec_phi :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]) *ᵥ ![phi, 1] = phi • ![phi, 1] := by
  intro phi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, phi]; linarith
  · simp [Matrix.mulVec, dotProduct, phi]

private lemma fibMatrix_perronRoot :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]).perronRoot = (1 + Real.sqrt 5) / 2 := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  have hphi_pos : 0 < phi := by positivity
  have hu : ∀ i : Fin 2, 0 < (![phi, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [hphi_pos]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec Matrix.isIrreducible_fin_two_primitive
    hphi_pos.le hu fibMatrix_mulVec_phi

lemma perronRootS_div2Channel_ge_phi {S : ℝ} (_hS : 0 ≤ S) :
    (1 + Real.sqrt 5) / 2 ≤ perronRootS div2Channel S := by
  rw [← fibMatrix_perronRoot, perronRootS_def]
  simpa only [one_mul] using perronRoot_le_mul_of_le (fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num) (costEnumMatrix_isIrreducible div2Channel S)
    (c := 1) fun i j ↦ by
      have hadj : div2Channel.graph.Adj i j := trivial
      rw [one_mul, costEnumMatrix_apply_of_adj div2Channel hadj]
      fin_cases i <;> fin_cases j
      · norm_num [div2Channel_cost_apply]
      · norm_num [div2Channel_cost_apply]
      · norm_num [div2Channel_cost_apply]
      · have h0 : Matrix.of ![![(1 : ℝ), 1], ![1, 0]] 1 1 = 0 := by norm_num
        rw [Fin.mk_one, h0]
        exact (Real.rpow_pos_of_pos zero_lt_two _).le

lemma one_div_two_lt_logb_phi : 1 / 2 < Real.logb 2 ((1 + Real.sqrt 5) / 2) := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  have h1lt : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have h2lt : (2 : ℝ) < phi ^ 2 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp only [phi]
    nlinarith
  have hlog : Real.logb 2 2 < Real.logb 2 (phi ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) h2lt
  have hphi_pos : 0 < phi := by positivity
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
  norm_num at hlog
  linarith

lemma one_div_two_lt_maxentropicEntropyRate_div2Channel {S : ℝ} (hS : 0 ≤ S) :
    1 / 2 < maxentropicEntropyRate div2Channel S := by
  have hlam : (1 + Real.sqrt 5) / 2 ≤ perronRootS div2Channel S :=
    perronRootS_div2Channel_ge_phi hS
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have hlog : Real.logb 2 ((1 + Real.sqrt 5) / 2) ≤ Real.logb 2 (perronRootS div2Channel S) :=
    Real.logb_le_logb_of_le (by norm_num) hphi_pos hlam
  have hW : 0 ≤ S * maxentropicAvgCost div2Channel S :=
    mul_nonneg hS (maxentropicAvgCost_nonneg div2Channel S)
  rw [maxentropicEntropyRate_eq]
  linarith [one_div_two_lt_logb_phi]

lemma maxentropicAvgCost_div2Channel_pos (S : ℝ) : 0 < maxentropicAvgCost div2Channel S := by
  have h11 : div2Channel.graph.Adj 1 1 := trivial
  have hker : 0 < maxentropicKernel div2Channel S 1 1 := maxentropicKernel_pos_of_adj _ h11
  have he : 0 < maxentropicEdgeDist div2Channel S (1, 1) := by
    rw [maxentropicEdgeDist_apply]
    exact mul_pos (maxentropicDist_pos div2Channel S 1) hker
  have hterm : 0 < maxentropicEdgeDist div2Channel S (1, 1) * div2Channel.cost 1 1 := by
    simpa [div2Channel_cost_apply] using he
  have hrow : maxentropicEdgeDist div2Channel S (1, 1) * div2Channel.cost 1 1 ≤
      ∑ j : Fin 2, maxentropicEdgeDist div2Channel S (1, j) * div2Channel.cost 1 j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (maxentropicEdgeDist_nonneg div2Channel S (1, j))
      (div2Channel.cost_nonneg 1 j)) (Finset.mem_univ (1 : Fin 2))
  have htot : (∑ j : Fin 2, maxentropicEdgeDist div2Channel S (1, j) * div2Channel.cost 1 j) ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        maxentropicEdgeDist div2Channel S (i, j) * div2Channel.cost i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (maxentropicEdgeDist_nonneg div2Channel S (i, j)) (div2Channel.cost_nonneg i j))
      (Finset.mem_univ (1 : Fin 2))
  rw [maxentropicAvgCost_def]
  exact hterm.trans_le (hrow.trans htot)

/-- Binary length-2 zero-cost finite-state code on `div2Channel` (`f = 2`, `A(φ) = 0`):
`false ↦ v → 0 → 0`, `true ↦ v → 0 → 1`. -/
@[expose] def div2ZeroCostCode : FSCode div2Channel Bool 1 where
  endState _ w := if w 0 then 1 else 0
  codewalk v w :=
    let step1 := (ArrowWalk.nil v).cons (PLift.up (show div2Channel.graph.Adj v 0 from trivial))
    if h : w 0 then
      step1.cons (PLift.up (show div2Channel.graph.Adj 0 1 from trivial))
    else
      step1.cons (PLift.up (show div2Channel.graph.Adj 0 0 from trivial))
  pos_length _ w := by dsimp only; split_ifs <;> simp
  prefix_free v := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun w₁ w₂ hpref ↦ by
    dsimp only at hpref
    by_cases h1 : w₁ 0 <;> by_cases h2 : w₂ 0
    · ext i; rw [Fin.eq_zero i, h1, h2]
    · simp only [h1, ↓reduceDIte, h2, Bool.false_eq_true] at hpref
      rw [walkEdges_cons, walkEdges_cons, walkEdges_nil, List.nil_append,
        walkEdges_cons, walkEdges_cons, walkEdges_nil, List.nil_append] at hpref
      obtain ⟨t, ht⟩ := hpref
      simp [h1, h2] at ht
    · simp only [h1, ↓reduceDIte, Bool.false_eq_true, h2] at hpref
      rw [walkEdges_cons, walkEdges_cons, walkEdges_nil, List.nil_append,
        walkEdges_cons, walkEdges_cons, walkEdges_nil, List.nil_append] at hpref
      obtain ⟨t, ht⟩ := hpref
      simp [h1, h2] at ht
    · ext i; rw [Fin.eq_zero i]
      exact (Bool.eq_false_iff.mpr h1).trans (Bool.eq_false_iff.mpr h2).symm
  startState := 0

lemma div2ZeroCostCode_walkCost (v : Fin 2) (w : Fin 1 → Bool) :
    walkCost div2Channel (div2ZeroCostCode.codewalk v w) = 0 := by
  dsimp only [div2ZeroCostCode]
  split_ifs <;> simp [walkCost_cons, walkCost_nil, div2Channel_cost_apply]

lemma div2ZeroCostCode_length (v : Fin 2) (w : Fin 1 → Bool) :
    (div2ZeroCostCode.codewalk v w).length = 2 := by
  dsimp only [div2ZeroCostCode]
  split_ifs <;> rfl

lemma isClosedIrredStateSet_div2ZeroCostCode :
    IsClosedIrredStateSet div2ZeroCostCode Finset.univ := by
  classical
  have : Nonempty (StateSub (Finset.univ : Finset (Fin 2))) := ⟨⟨0, Finset.mem_univ _⟩⟩
  rw [isClosedIrredStateSet_def]
  refine ⟨Finset.mem_univ _, fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
  have hnn : ∀ a b : StateSub (Finset.univ : Finset (Fin 2)),
      0 ≤ (stateGraph div2ZeroCostCode Finset.univ).adjMatrix ℝ a b := fun a b ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro u v
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, Digraph.adjMatrix_apply_of_adj]
  · exact zero_lt_one
  · rw [stateGraph_adj]
    fin_cases v
    · refine ⟨fun _ ↦ false, ?_⟩; simp [div2ZeroCostCode]
    · refine ⟨fun _ ↦ true, ?_⟩; simp [div2ZeroCostCode]

/-- **Case-1 literal Theorem 5 (`state::thm::type1_shaping`) counterexample (`paper.tex:724-747`)**:
`div2Channel` is a valid cost-diverse finite-state costly channel, and `div2ZeroCostCode` with
`uniformSource Bool` (`H₂(X) = 1`, `f = 2`, `H₂(X) / f = 1 / 2`) satisfies:
1. No `S ≥ 0` solves `H(S) = H₂(X) / f` (since `H(S) > 1 / 2` for all `S ≥ 0`).
2. Every `S < 0` gives `A(φ) = 0 < W(S)`, reversing the claimed lower bound `W(S) ≤ A(φ)`. -/
theorem type1_shaping_literal_counterexample :
    IsCostDiverse div2Channel ∧
      IsClosedIrredStateSet div2ZeroCostCode Finset.univ ∧
      expansionFactor div2ZeroCostCode (uniformSource Bool)
        isClosedIrredStateSet_div2ZeroCostCode = 2 ∧
      InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf /
          expansionFactor div2ZeroCostCode (uniformSource Bool)
            isClosedIrredStateSet_div2ZeroCostCode = 1 / 2 ∧
      asymptoticAvgCost div2ZeroCostCode (uniformSource Bool)
        isClosedIrredStateSet_div2ZeroCostCode = 0 ∧
      (∀ S : ℝ, 0 ≤ S → maxentropicEntropyRate div2Channel S ≠
        InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf /
          expansionFactor div2ZeroCostCode (uniformSource Bool)
            isClosedIrredStateSet_div2ZeroCostCode) ∧
      (∀ S : ℝ, S < 0 →
        asymptoticAvgCost div2ZeroCostCode (uniformSource Bool)
          isClosedIrredStateSet_div2ZeroCostCode < maxentropicAvgCost div2Channel S) := by
  have hVG := isClosedIrredStateSet_div2ZeroCostCode
  have hlen : expectedCodewordLength div2ZeroCostCode (uniformSource Bool) hVG = 2 := by
    rw [expectedCodewordLength_def]
    simp_rw [div2ZeroCostCode_length, Nat.cast_ofNat, ← Finset.sum_mul,
      (codewordStationaryDist_isProbDist div2ZeroCostCode (uniformSource Bool) hVG).sum_eq_one,
      one_mul]
  have hf : expansionFactor div2ZeroCostCode (uniformSource Bool) hVG = 2 := by
    rw [expansionFactor_def, hlen, Nat.cast_one, div_one]
  have hrate : InformationTheory.pmfEntropyBase 2 (uniformSource Bool).pmf /
      expansionFactor div2ZeroCostCode (uniformSource Bool) hVG = 1 / 2 := by
    rw [hf, pmfEntropyBase_uniformSource, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num)]
  have hcost : asymptoticAvgCost div2ZeroCostCode (uniformSource Bool) hVG = 0 := by
    rw [asymptoticAvgCost_eq_expectedWalkCost_div]
    simp [div2ZeroCostCode_walkCost]
  refine ⟨div2Channel_isCostDiverse, hVG, hf, hrate, hcost, ?_, ?_⟩
  · intro S hS
    rw [hrate]
    exact (one_div_two_lt_maxentropicEntropyRate_div2Channel hS).ne'
  · intro S _
    rw [hcost]
    exact maxentropicAvgCost_div2Channel_pos S

end Theorem4Counterexample

section Type2OptimizationAndTheorem5

variable {V : Type*} [Fintype V]

/-- Minimum Type-II total cost at fixed expansion factor `f`: `f * A_min(f)`. -/
def type2MinTotalCostAtFactor (ch : CostlyChannel V) (H_X f : ℝ) : ℝ :=
  f * type1MinAvgCostOpt ch (H_X / f)

lemma type2MinTotalCostAtFactor_def (ch : CostlyChannel V) (H_X f : ℝ) :
    type2MinTotalCostAtFactor ch H_X f = f * type1MinAvgCostOpt ch (H_X / f) := by
  simp only [type2MinTotalCostAtFactor]

/-- Type-II shaping optimization problem (Eq. (33), `paper.tex:769-779`): minimum total cost over
`0 < f` and stationary edge flows `P_e` with `H(P_e) ≥ H_X / f`. -/
def type2MinTotalCostOpt (ch : CostlyChannel V) (H_X : ℝ) : ℝ :=
  sInf {f * edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (f : ℝ) (_ : 0 < f)
    (_ : IsStationaryEdgeFlow ch P_e) (_ : H_X / f ≤ edgeFlowEntropyRate P_e)}

lemma type2MinTotalCostOpt_def (ch : CostlyChannel V) (H_X : ℝ) :
    type2MinTotalCostOpt ch H_X =
      sInf {f * edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (f : ℝ) (_ : 0 < f)
        (_ : IsStationaryEdgeFlow ch P_e) (_ : H_X / f ≤ edgeFlowEntropyRate P_e)} := by
  simp only [type2MinTotalCostOpt]

/-- Core Type-II flow lower bound: under `NoCostZeroCycle ch` and `1 < λ(0)`, every stationary
edge flow `P_e` and `f > 0` with `H_X / f ≤ H(P_e)` satisfies `H_X / S⋆ ≤ f * W(P_e)`. -/
theorem type2_shaping_flow_bound [Nonempty V] (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    (hlt : 1 < perronRootS ch 0) {H_X f : ℝ} (hf : 0 < f) {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) (hR : H_X / f ≤ edgeFlowEntropyRate P_e) :
    H_X / type2ExpStar ch ≤ f * edgeFlowAvgCost ch P_e := by
  let SStar := type2ExpStar ch
  have hS_pos : 0 < SStar := type2ExpStar_pos ch hno hlt
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP SStar
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP SStar
  rw [perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one, add_zero] at hid
  have hmul : H_X / f ≤ SStar * edgeFlowAvgCost ch P_e := by linarith
  have hf_mul : H_X ≤ SStar * (f * edgeFlowAvgCost ch P_e) := by
    calc H_X = f * (H_X / f) := by field_simp [hf.ne']
      _ ≤ f * (SStar * edgeFlowAvgCost ch P_e) := mul_le_mul_of_nonneg_left hmul hf.le
      _ = SStar * (f * edgeFlowAvgCost ch P_e) := by ring
  exact (div_le_iff₀' hS_pos).mpr hf_mul

/-- Exact Type-II optimization value `T_min = H_X / S⋆` for any `0 ≤ H_X` under
`NoCostZeroCycle ch` and `1 < λ(0)`. -/
theorem type2MinTotalCostOpt_eq [Nonempty V] (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    (hlt : 1 < perronRootS ch 0) {H_X : ℝ} (hHX : 0 ≤ H_X) :
    type2MinTotalCostOpt ch H_X = H_X / type2ExpStar ch := by
  rw [type2MinTotalCostOpt_def]
  let SStar := type2ExpStar ch
  have hS_pos : 0 < SStar := type2ExpStar_pos ch hno hlt
  let E := {f * edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (f : ℝ) (_ : 0 < f)
    (_ : IsStationaryEdgeFlow ch P_e) (_ : H_X / f ≤ edgeFlowEntropyRate P_e)}
  have hlower : ∀ x ∈ E, H_X / SStar ≤ x := by
    rintro x ⟨P_e, f, hf, hP, hR, rfl⟩
    exact type2_shaping_flow_bound ch hno hlt hf hP hR
  have hH_pos : 0 < maxentropicEntropyRate ch SStar :=
    maxentropicEntropyRate_type2ExpStar_pos ch hno hlt
  have hW_pos : 0 < maxentropicAvgCost ch SStar :=
    maxentropicAvgCost_pos_of_noCostZeroCycle ch hno SStar
  rcases eq_or_lt_of_le hHX with rfl | hHX_pos
  · have hne : E.Nonempty := ⟨1 * maxentropicAvgCost ch SStar, maxentropicEdgeDist ch SStar,
      1, zero_lt_one, isStationaryEdgeFlow_maxentropicEdgeDist ch SStar, by
        rw [zero_div, ← maxentropicEntropyRate_eq_edgeFlowEntropyRate]; exact hH_pos.le,
      by rw [maxentropicAvgCost_eq_edgeFlowAvgCost]⟩
    have hle : sInf E ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let f := ε / (2 * maxentropicAvgCost ch SStar)
      have hf : 0 < f := div_pos hε (by positivity)
      have hmem : f * edgeFlowAvgCost ch (maxentropicEdgeDist ch SStar) ∈ E :=
        ⟨maxentropicEdgeDist ch SStar, f, hf, isStationaryEdgeFlow_maxentropicEdgeDist ch SStar,
          by rw [zero_div, ← maxentropicEntropyRate_eq_edgeFlowEntropyRate]; exact hH_pos.le, rfl⟩
      refine (csInf_le ⟨_, hlower⟩ hmem).trans ?_
      rw [← maxentropicAvgCost_eq_edgeFlowAvgCost ch SStar]
      dsimp only [f]
      field_simp [hW_pos.ne']
      linarith
    rw [zero_div] at hlower ⊢
    exact le_antisymm hle (le_csInf hne hlower)
  · let fStar := H_X / maxentropicEntropyRate ch SStar
    have hfStar_pos : 0 < fStar := div_pos hHX_pos hH_pos
    have hH_star_eq : maxentropicEntropyRate ch SStar = SStar * maxentropicAvgCost ch SStar := by
      rw [maxentropicEntropyRate_eq ch SStar, perronRootS_type2ExpStar_eq_one ch hno hlt,
        Real.logb_one, zero_add]
    have hval : fStar * edgeFlowAvgCost ch (maxentropicEdgeDist ch SStar) = H_X / SStar := by
      dsimp only [fStar]
      rw [← maxentropicAvgCost_eq_edgeFlowAvgCost ch SStar, hH_star_eq]
      field_simp [hS_pos.ne', hW_pos.ne']
    have hmem : H_X / SStar ∈ E :=
      ⟨maxentropicEdgeDist ch SStar, fStar, hfStar_pos,
        isStationaryEdgeFlow_maxentropicEdgeDist ch SStar, by
          dsimp only [fStar]
          rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch SStar]
          have : H_X / (H_X / maxentropicEntropyRate ch SStar) =
              maxentropicEntropyRate ch SStar := by
            field_simp [hHX_pos.ne', hH_pos.ne']
          exact this.le, hval⟩
    exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

/-- **Theorem 6 (`state::thm::type2_shaping`, `paper.tex:783-801`), no cost-0 cycle**:
every finite-state code `φ` (`1 ≤ q`, `2 ≤ |X|`) satisfies `T_min = H₂(X) / S⋆ ≤ T(φ)`, with
optimal expansion factor `f⋆ = H₂(X) / H(S⋆) = H₂(X) / (S⋆ W(S⋆))` and equality iff
`asymptoticEdgeProb φ src hVG = maxentropicEdgeDist ch S⋆` and `expansionFactor φ src hVG = f⋆`. -/
theorem type2_shaping_bound [Nonempty V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (hno : NoCostZeroCycle ch) (hq : 1 ≤ q) (hX : 2 ≤ Fintype.card X) :
    let SStar := type2ExpStar ch
    let PStar := maxentropicEdgeDist ch SStar
    let fStar := InformationTheory.pmfEntropyBase 2 src.pmf / maxentropicEntropyRate ch SStar
    1 < perronRootS ch 0 ∧
      0 < SStar ∧
      type2MinTotalCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf) =
        InformationTheory.pmfEntropyBase 2 src.pmf / SStar ∧
      fStar * edgeFlowAvgCost ch PStar = InformationTheory.pmfEntropyBase 2 src.pmf / SStar ∧
      fStar = InformationTheory.pmfEntropyBase 2 src.pmf / (SStar * edgeFlowAvgCost ch PStar) ∧
      InformationTheory.pmfEntropyBase 2 src.pmf / SStar ≤ totalCost φ src hVG ∧
      (totalCost φ src hVG = InformationTheory.pmfEntropyBase 2 src.pmf / SStar ↔
        asymptoticEdgeProb φ src hVG = PStar ∧ expansionFactor φ src hVG = fStar) := by
  have hlt : 1 < perronRootS ch 0 := by
    rw [perronRootS_def, costEnumMatrix_zero]
    exact one_lt_perronRoot_of_fscode φ hX hq
  have hS_pos : 0 < type2ExpStar ch := type2ExpStar_pos ch hno hlt
  have hH_nn : 0 ≤ InformationTheory.pmfEntropyBase 2 src.pmf :=
    InformationTheory.pmfEntropyBase_nonneg 2 src.pmf
  have hH_ne : InformationTheory.pmfEntropyBase 2 src.pmf ≠ 0 := by
    intro h0
    have hsh : InformationTheory.pmfShannonEntropyReal src.pmf = 0 := by
      rw [InformationTheory.pmfEntropyBase_def] at h0
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | hlog0
      · simpa [InformationTheory.pmfShannonEntropyReal_def] using h0
      · exact absurd hlog0 (by simpa using hlog2)
    obtain ⟨a, ha⟩ := (InformationTheory.pmfShannonEntropyReal_eq_zero_iff src.pmf).mp hsh
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b, hab⟩ := exists_ne a
    have hpos := src.pos_prob b
    rw [ha, PMF.pure_apply, ite_eq_right hab] at hpos
    exact lt_irrefl 0 hpos
  have hHX_pos : 0 < InformationTheory.pmfEntropyBase 2 src.pmf :=
    lt_of_le_of_ne hH_nn (Ne.symm hH_ne)
  have hH_star_pos : 0 < maxentropicEntropyRate ch (type2ExpStar ch) :=
    maxentropicEntropyRate_type2ExpStar_pos ch hno hlt
  have hW_star_pos : 0 < maxentropicAvgCost ch (type2ExpStar ch) :=
    maxentropicAvgCost_pos_of_noCostZeroCycle ch hno (type2ExpStar ch)
  have hH_star_eq : maxentropicEntropyRate ch (type2ExpStar ch) =
      type2ExpStar ch * maxentropicAvgCost ch (type2ExpStar ch) := by
    rw [maxentropicEntropyRate_eq ch _, perronRootS_type2ExpStar_eq_one ch hno hlt,
      Real.logb_one, zero_add]
  have hf_pos : 0 < expansionFactor φ src hVG := expansionFactor_pos φ src hVG hq
  have hflow := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
  have hfeas := shaping_feasibility_entropy_bound φ src hVG hq
  have hbd := type2_shaping_flow_bound ch hno hlt hf_pos hflow hfeas
  dsimp only
  refine ⟨hlt, hS_pos, type2MinTotalCostOpt_eq ch hno hlt hH_nn, ?_, ?_, ?_, ?_⟩
  · rw [← maxentropicAvgCost_eq_edgeFlowAvgCost ch _, hH_star_eq]
    field_simp [hS_pos.ne', hW_star_pos.ne']
  · rw [← maxentropicAvgCost_eq_edgeFlowAvgCost ch _, hH_star_eq]
  · rw [totalCost_def, asymptoticAvgCost_def]; exact hbd
  · constructor
    · intro heq
      rw [totalCost_def, asymptoticAvgCost_def] at heq
      have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hflow (type2ExpStar ch)
      have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hflow (type2ExpStar ch)
      rw [perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one, add_zero] at hid
      have hmul_eq : expansionFactor φ src hVG *
          (type2ExpStar ch * edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG)) =
          InformationTheory.pmfEntropyBase 2 src.pmf := by
        calc expansionFactor φ src hVG *
              (type2ExpStar ch * edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG))
            = type2ExpStar ch *
                (expansionFactor φ src hVG * edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG)) :=
              by ring
          _ = type2ExpStar ch * (InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch) :=
              by rw [heq]
          _ = InformationTheory.pmfEntropyBase 2 src.pmf := mul_div_cancel₀ _ hS_pos.ne'
      have hkl0 : edgeFlowCondKL (asymptoticEdgeProb φ src hVG)
          (maxentropicKernel ch (type2ExpStar ch)) = 0 := by
        have h1 : expansionFactor φ src hVG *
            (edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) +
              edgeFlowCondKL (asymptoticEdgeProb φ src hVG)
                (maxentropicKernel ch (type2ExpStar ch))) =
            InformationTheory.pmfEntropyBase 2 src.pmf := by rw [hid, hmul_eq]
        have h2 : InformationTheory.pmfEntropyBase 2 src.pmf ≤
            expansionFactor φ src hVG * edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) :=
          (div_le_iff₀' hf_pos).mp hfeas
        nlinarith
      have hPe := (edgeFlowCondKL_maxentropicKernel_eq_zero_iff ch hflow _).mp hkl0
      have hH_rate : edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
          maxentropicEntropyRate ch (type2ExpStar ch) := by
        rw [hPe, ← maxentropicEntropyRate_eq_edgeFlowEntropyRate]
      have hf_eq : expansionFactor φ src hVG =
          InformationTheory.pmfEntropyBase 2 src.pmf /
            maxentropicEntropyRate ch (type2ExpStar ch) := by
        have hid' : edgeFlowEntropyRate (asymptoticEdgeProb φ src hVG) =
            type2ExpStar ch * edgeFlowAvgCost ch (asymptoticEdgeProb φ src hVG) := by
          linarith
        have hmul_H : expansionFactor φ src hVG *
            maxentropicEntropyRate ch (type2ExpStar ch) =
            InformationTheory.pmfEntropyBase 2 src.pmf := by
          rw [← hH_rate, hid', hmul_eq]
        exact eq_div_of_mul_eq hH_star_pos.ne' hmul_H
      exact ⟨hPe, hf_eq⟩
    · rintro ⟨hPe, hf_eq⟩
      rw [totalCost_def, asymptoticAvgCost_def, hPe, hf_eq,
        ← maxentropicAvgCost_eq_edgeFlowAvgCost ch _, hH_star_eq]
      field_simp [hS_pos.ne', hW_star_pos.ne']

private lemma row_entropy_concavity {P₁ P₂ : V × V → ℝ}
    (h1 : ∀ i j, 0 ≤ P₁ (i, j)) (h2 : ∀ i j, 0 ≤ P₂ (i, j))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : V) :
    let Pθ : V × V → ℝ := fun e ↦ θ * P₁ e + (1 - θ) * P₂ e
    θ * (-∑ j : V, P₁ (i, j) * Real.logb 2 (P₁ (i, j) / edgeFlowVertexMarginal P₁ i)) +
        (1 - θ) * (-∑ j : V, P₂ (i, j) * Real.logb 2 (P₂ (i, j) / edgeFlowVertexMarginal P₂ i)) ≤
      -∑ j : V, Pθ (i, j) * Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) := by
  intro Pθ
  have hm_eq : edgeFlowVertexMarginal Pθ i =
      θ * edgeFlowVertexMarginal P₁ i + (1 - θ) * edgeFlowVertexMarginal P₂ i := by
    simp only [edgeFlowVertexMarginal_apply, Pθ, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hm1_nn : 0 ≤ edgeFlowVertexMarginal P₁ i := Finset.sum_nonneg fun j _ ↦ h1 i j
  have hm2_nn : 0 ≤ edgeFlowVertexMarginal P₂ i := Finset.sum_nonneg fun j _ ↦ h2 i j
  have hmθ_nn : 0 ≤ edgeFlowVertexMarginal Pθ i := by rw [hm_eq]; positivity
  have hbranch : ∀ (Q : V × V → ℝ) (hQ : ∀ i j, 0 ≤ Q (i, j)) (w : ℝ) (hw : 0 ≤ w)
      (hdom : ∀ j : V, Pθ (i, j) = 0 → w * Q (i, j) = 0),
      w * (-∑ j : V, Q (i, j) * Real.logb 2 (Q (i, j) / edgeFlowVertexMarginal Q i)) ≤
        -∑ j : V, (w * Q (i, j)) * Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) := by
    intro Q hQ w hw hdom
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    by_cases hmQ0 : edgeFlowVertexMarginal Q i = 0
    · have hQ0 : ∀ j : V, Q (i, j) = 0 := fun j ↦ le_antisymm
        ((Finset.single_le_sum (fun k _ ↦ hQ i k) (Finset.mem_univ j)).trans hmQ0.le) (hQ i j)
      simp [hQ0]
    have hmQ_nn : 0 ≤ edgeFlowVertexMarginal Q i := Finset.sum_nonneg fun j _ ↦ hQ i j
    have hmQ_pos : 0 < edgeFlowVertexMarginal Q i := lt_of_le_of_ne hmQ_nn (Ne.symm hmQ0)
    have hsum_dom : 0 < edgeFlowVertexMarginal Pθ i := by
      by_contra! hle
      have hmθ0 : edgeFlowVertexMarginal Pθ i = 0 := le_antisymm hle hmθ_nn
      have hPθ0 : ∀ j : V, Pθ (i, j) = 0 := fun j ↦ by
        have hj_nn : 0 ≤ Pθ (i, j) := by
          dsimp only [Pθ]
          exact add_nonneg (mul_nonneg hθ0 (h1 i j)) (mul_nonneg (sub_nonneg.mpr hθ1) (h2 i j))
        exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ by
          dsimp only [Pθ]
          exact add_nonneg (mul_nonneg hθ0 (h1 i k)) (mul_nonneg (sub_nonneg.mpr hθ1) (h2 i k)))
          (Finset.mem_univ j)).trans hmθ0.le) hj_nn
      have hQ0 : ∀ j : V, Q (i, j) = 0 := fun j ↦
        (mul_eq_zero.mp (hdom j (hPθ0 j))).resolve_left hw_pos.ne'
      have hsumQ0 : edgeFlowVertexMarginal Q i = 0 := by
        simp [edgeFlowVertexMarginal_apply, hQ0]
      exact hmQ0 hsumQ0
    let p : V → ℝ := fun j ↦ Q (i, j) / edgeFlowVertexMarginal Q i
    let q : V → ℝ := fun j ↦ Pθ (i, j) / edgeFlowVertexMarginal Pθ i
    have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ div_nonneg (hQ i j) hmQ_pos.le
    have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ by
      refine div_nonneg ?_ hsum_dom.le
      dsimp only [Pθ]
      exact add_nonneg (mul_nonneg hθ0 (h1 i j)) (mul_nonneg (sub_nonneg.mpr hθ1) (h2 i j))
    have hp1 : ∑ j : V, p j = 1 := by
      simp_rw [p, ← Finset.sum_div]; exact div_self hmQ_pos.ne'
    have hq1 : ∑ j : V, q j = 1 := by
      simp_rw [q, ← Finset.sum_div]; exact div_self hsum_dom.ne'
    have hsupp : ∀ j : V, q j = 0 → p j = 0 := fun j hqj ↦ by
      have hP0 : Pθ (i, j) = 0 := (div_eq_zero_iff.mp hqj).resolve_right hsum_dom.ne'
      have hQ0 : Q (i, j) = 0 := (mul_eq_zero.mp (hdom j hP0)).resolve_left hw_pos.ne'
      simp [p, hQ0]
    have hkl := discreteKLDiv_nonneg hp_nn hq_nn hp1 hq1 hsupp
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hscaled : 0 ≤ (w * edgeFlowVertexMarginal Q i / Real.log 2) * discreteKLDiv p q :=
      mul_nonneg (div_nonneg (mul_nonneg hw_pos.le hmQ_pos.le) hlog2.le) hkl
    rw [discreteKLDiv_eq_sum, Finset.mul_sum] at hscaled
    have hterm : ∀ j : V,
        (w * edgeFlowVertexMarginal Q i / Real.log 2) * (p j * Real.log (p j / q j)) =
          (w * Q (i, j)) * Real.logb 2 (Q (i, j) / edgeFlowVertexMarginal Q i) -
            (w * Q (i, j)) * Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) := fun j ↦ by
      by_cases hj : Q (i, j) = 0
      · simp [p, hj]
      · have hj_pos : 0 < Q (i, j) := lt_of_le_of_ne (hQ i j) (Ne.symm hj)
        have hp_pos : 0 < p j := div_pos hj_pos hmQ_pos
        have hq_pos : 0 < q j := by
          by_contra! hle
          have hq0 : q j = 0 := le_antisymm hle (hq_nn j)
          exact absurd (hsupp j hq0) hp_pos.ne'
        rw [Real.log_div hp_pos.ne' hq_pos.ne']
        dsimp only [p, q]
        rw [Real.logb, Real.logb]
        field_simp [hmQ_pos.ne', hlog2.ne']
    simp_rw [hterm, Finset.sum_sub_distrib] at hscaled
    have hscaled' : 0 ≤ ∑ j : V,
        (w * Q (i, j)) * Real.logb 2 (Q (i, j) / edgeFlowVertexMarginal Q i) -
          ∑ j : V, (w * Q (i, j)) * Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) :=
      hscaled
    have hfactor : ∑ j : V, (w * Q (i, j)) * Real.logb 2 (Q (i, j) / edgeFlowVertexMarginal Q i) =
        w * ∑ j : V, Q (i, j) * Real.logb 2 (Q (i, j) / edgeFlowVertexMarginal Q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hdom1 : ∀ j : V, Pθ (i, j) = 0 → θ * P₁ (i, j) = 0 := fun j h0 ↦ by
    dsimp only [Pθ] at h0
    have ha : 0 ≤ θ * P₁ (i, j) := mul_nonneg hθ0 (h1 i j)
    have hb : 0 ≤ (1 - θ) * P₂ (i, j) := mul_nonneg (sub_nonneg.mpr hθ1) (h2 i j)
    linarith
  have hdom2 : ∀ j : V, Pθ (i, j) = 0 → (1 - θ) * P₂ (i, j) = 0 := fun j h0 ↦ by
    dsimp only [Pθ] at h0
    have ha : 0 ≤ θ * P₁ (i, j) := mul_nonneg hθ0 (h1 i j)
    have hb : 0 ≤ (1 - θ) * P₂ (i, j) := mul_nonneg (sub_nonneg.mpr hθ1) (h2 i j)
    linarith
  have hb1 := hbranch P₁ h1 θ hθ0 hdom1
  have hb2 := hbranch P₂ h2 (1 - θ) (sub_nonneg.mpr hθ1) hdom2
  have hsum_rhs : -∑ j : V, (θ * P₁ (i, j)) *
        Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) +
      (-∑ j : V, ((1 - θ) * P₂ (i, j)) *
        Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i)) =
      -∑ j : V, Pθ (i, j) * Real.logb 2 (Pθ (i, j) / edgeFlowVertexMarginal Pθ i) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by dsimp only [Pθ]; ring)
  linarith

/-- Concavity of the edge-flow entropy rate `edgeFlowEntropyRate` under convex combinations of
nonnegative edge distributions. -/
theorem edgeFlowEntropyRate_concavity {P₁ P₂ : V × V → ℝ}
    (h1 : ∀ i j, 0 ≤ P₁ (i, j)) (h2 : ∀ i j, 0 ≤ P₂ (i, j))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * edgeFlowEntropyRate P₁ + (1 - θ) * edgeFlowEntropyRate P₂ ≤
      edgeFlowEntropyRate (fun e ↦ θ * P₁ e + (1 - θ) * P₂ e) := by
  have h1' : θ * edgeFlowEntropyRate P₁ =
      ∑ i : V, θ * (-∑ j : V, P₁ (i, j) *
        Real.logb 2 (P₁ (i, j) / edgeFlowVertexMarginal P₁ i)) := by
    rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have h2' : (1 - θ) * edgeFlowEntropyRate P₂ = ∑ i : V, (1 - θ) *
      (-∑ j : V, P₂ (i, j) * Real.logb 2 (P₂ (i, j) / edgeFlowVertexMarginal P₂ i)) := by
    rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have hR' : edgeFlowEntropyRate (fun e ↦ θ * P₁ e + (1 - θ) * P₂ e) = ∑ i : V, -∑ j : V,
      (θ * P₁ (i, j) + (1 - θ) * P₂ (i, j)) * Real.logb 2 ((θ * P₁ (i, j) + (1 - θ) * P₂ (i, j)) /
        edgeFlowVertexMarginal (fun e ↦ θ * P₁ e + (1 - θ) * P₂ e) i) := by
    rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib]
  rw [h1', h2', hR', ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ row_entropy_concavity h1 h2 hθ0 hθ1 i

private lemma arrowWalk_in_out_count_sb [DecidableEq V] (ch : CostlyChannel V) (i : V) :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t),
      (∑ j : V, countEdgeOcc (j, i) (walkEdges ch p)) + (if s = i then 1 else 0) =
        (∑ j : V, countEdgeOcc (i, j) (walkEdges ch p)) + (if t = i then 1 else 0) := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => simp [countEdgeOcc_def]
  | @cons x y p' e ih =>
    rw [walkEdges_cons]
    simp_rw [countEdgeOcc_append, Finset.sum_add_distrib]
    have hin : (∑ j : V, countEdgeOcc (j, i) [(x, y)]) = if y = i then 1 else 0 := by
      by_cases hy : y = i
      · subst hy
        rw [Finset.sum_eq_single x]
        · simp [countEdgeOcc_def]
        · intro j _ hne; simp [countEdgeOcc_def, Prod.ext_iff, Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp [countEdgeOcc_def, hy]
    have hout : (∑ j : V, countEdgeOcc (i, j) [(x, y)]) = if x = i then 1 else 0 := by
      by_cases hx : x = i
      · subst hx
        rw [Finset.sum_eq_single y]
        · simp [countEdgeOcc_def]
        · intro j _ hne; simp [countEdgeOcc_def, Prod.ext_iff, Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp [countEdgeOcc_def, hx]
    rw [hin, hout]
    omega

private lemma exists_zeroCost_stationaryEdgeFlow (ch : CostlyChannel V)
    (hcyc : HasCostZeroCycle ch) :
    ∃ P_cyc : V × V → ℝ, IsStationaryEdgeFlow ch P_cyc ∧ edgeFlowAvgCost ch P_cyc = 0 := by
  classical
  obtain ⟨v, c, hc_len, hc_cost⟩ := (hasCostZeroCycle_def ch).mp hcyc
  let P_cyc : V × V → ℝ := fun e ↦ (countEdgeOcc e (walkEdges ch c) : ℝ) / (c.length : ℝ)
  have hc_pos : (0 : ℝ) < c.length := Nat.cast_pos.mpr hc_len
  refine ⟨P_cyc, (isStationaryEdgeFlow_def ch P_cyc).mpr ⟨isProbDist_iff.mpr
      ⟨fun e ↦ div_nonneg (Nat.cast_nonneg _) hc_pos.le, ?_⟩,
      fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp_rw [P_cyc, ← Finset.sum_div, ← Nat.cast_sum]
    rw [sum_countEdgeOcc, length_walkEdges]
    exact div_self hc_pos.ne'
  · have hval := ((isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_walkEdges ch c)).1
    have hcnt : countEdgeOcc (i, j) (walkEdges ch c) = 0 := by
      rw [countEdgeOcc_def, List.count_eq_zero]
      exact fun hmem ↦ hij (hval (i, j) hmem)
    simp [P_cyc, hcnt]
  · simp_rw [P_cyc, ← Finset.sum_div, ← Nat.cast_sum]
    have hio := arrowWalk_in_out_count_sb ch i c
    have hsum_eq : (∑ j : V, countEdgeOcc (j, i) (walkEdges ch c)) =
        ∑ j : V, countEdgeOcc (i, j) (walkEdges ch c) := by omega
    rw [hsum_eq]
  · rw [edgeFlowAvgCost_eq_sum_prod]
    simp_rw [P_cyc, div_mul_eq_mul_div, ← Finset.sum_div,
      ← edgeSeqCost_eq_sum_countEdgeOcc ch (walkEdges ch c), edgeSeqCost_walkEdges, hc_cost,
      zero_div]

private lemma isStationaryEdgeFlow_mix (ch : CostlyChannel V) {P₁ P₂ : V × V → ℝ}
    (h1 : IsStationaryEdgeFlow ch P₁) (h2 : IsStationaryEdgeFlow ch P₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsStationaryEdgeFlow ch (fun e ↦ θ * P₁ e + (1 - θ) * P₂ e) := by
  let Pθ : V × V → ℝ := fun e ↦ θ * P₁ e + (1 - θ) * P₂ e
  rw [isStationaryEdgeFlow_def]
  refine ⟨isProbDist_iff.mpr ⟨fun e ↦ by
      have := h1.isProbDist.nonneg e
      have := h2.isProbDist.nonneg e
      exact add_nonneg (mul_nonneg hθ0 (h1.isProbDist.nonneg e))
        (mul_nonneg (sub_nonneg.mpr hθ1) (h2.isProbDist.nonneg e)), ?_⟩,
      fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1.isProbDist.sum_eq_one,
      h2.isProbDist.sum_eq_one]
    ring
  · rw [h1.eq_zero_of_not_adj hij, h2.eq_zero_of_not_adj hij]
    ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      (isStationaryEdgeFlow_def ch _).mp h1 |>.2.2 i,
      (isStationaryEdgeFlow_def ch _).mp h2 |>.2.2 i]

/-- **Theorem 6 (`state::thm::type2_shaping`, `paper.tex:802`), cost-0 cycle branch**:
when the channel graph contains a cost-0 cycle, the optimal Type-II total cost
`f ↦ type2MinTotalCostAtFactor ch H_X f = f * type1MinAvgCostOpt ch (H_X / f)` is a decreasing
(antitone) function of `f` on the feasible expansion-factor domain `0 < f` with
`H_X / f ≤ log₂ λ(0)`. -/
theorem type2MinTotalCost_antitone_of_hasCostZeroCycle [Nonempty V] (ch : CostlyChannel V)
    (hcyc : HasCostZeroCycle ch) (H_X : ℝ) :
    AntitoneOn (type2MinTotalCostAtFactor ch H_X)
      {f : ℝ | 0 < f ∧ H_X / f ≤ Real.logb 2 (perronRootS ch 0)} := by
  obtain ⟨P_cyc, hP_cyc, hW_cyc⟩ := exists_zeroCost_stationaryEdgeFlow ch hcyc
  intro f₁ ⟨hf₁_pos, hf₁_cap⟩ f₂ ⟨hf₂_pos, _⟩ hle
  rw [type2MinTotalCostAtFactor_def, type2MinTotalCostAtFactor_def, type1MinAvgCostOpt_def,
    type1MinAvgCostOpt_def]
  let E₁ := {edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : H_X / f₁ ≤ edgeFlowEntropyRate P_e)}
  let E₂ := {edgeFlowAvgCost ch P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : H_X / f₂ ≤ edgeFlowEntropyRate P_e)}
  have hne₁ : E₁.Nonempty := ⟨edgeFlowAvgCost ch (maxentropicEdgeDist ch 0),
    maxentropicEdgeDist ch 0, isStationaryEdgeFlow_maxentropicEdgeDist ch 0, by
      rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch 0, maxentropicEntropyRate_zero]
      exact hf₁_cap, rfl⟩
  have hbd₂ : BddBelow E₂ := ⟨0, by rintro y ⟨P_e, hP, _, rfl⟩; exact hP.avgCost_nonneg⟩
  have hθ0 : 0 ≤ f₁ / f₂ := div_nonneg hf₁_pos.le hf₂_pos.le
  have hθ1 : f₁ / f₂ ≤ 1 := (div_le_one hf₂_pos).mpr hle
  have hbound : ∀ x ∈ E₁, f₂ * sInf E₂ ≤ f₁ * x := by
    rintro x ⟨P₁, hP₁, hR₁, rfl⟩
    let θ : ℝ := f₁ / f₂
    let Pθ : V × V → ℝ := fun e ↦ θ * P₁ e + (1 - θ) * P_cyc e
    have hPθ : IsStationaryEdgeFlow ch Pθ :=
      isStationaryEdgeFlow_mix ch hP₁ hP_cyc hθ0 hθ1
    have hRθ : H_X / f₂ ≤ edgeFlowEntropyRate Pθ := by
      have hconc := edgeFlowEntropyRate_concavity (fun i j ↦ hP₁.isProbDist.nonneg (i, j))
        (fun i j ↦ hP_cyc.isProbDist.nonneg (i, j)) hθ0 hθ1
      have hH_cyc : 0 ≤ edgeFlowEntropyRate P_cyc :=
        edgeFlowEntropyRate_nonneg fun i j ↦ hP_cyc.isProbDist.nonneg (i, j)
      have hmul_R : H_X / f₂ ≤ θ * edgeFlowEntropyRate P₁ := by
        calc H_X / f₂ = θ * (H_X / f₁) := by dsimp only [θ]; field_simp [hf₁_pos.ne', hf₂_pos.ne']
          _ ≤ θ * edgeFlowEntropyRate P₁ := mul_le_mul_of_nonneg_left hR₁ hθ0
      have hcyc_term : 0 ≤ (1 - θ) * edgeFlowEntropyRate P_cyc :=
        mul_nonneg (sub_nonneg.mpr hθ1) hH_cyc
      dsimp only [Pθ]
      linarith
    have hWθ : edgeFlowAvgCost ch Pθ = θ * edgeFlowAvgCost ch P₁ := by
      simp only [edgeFlowAvgCost_def, Pθ, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [← edgeFlowAvgCost_def ch P₁, ← edgeFlowAvgCost_def ch P_cyc, hW_cyc, mul_zero, add_zero]
    have hmem₂ : edgeFlowAvgCost ch Pθ ∈ E₂ := ⟨Pθ, hPθ, hRθ, rfl⟩
    have hinf₂ : sInf E₂ ≤ edgeFlowAvgCost ch Pθ := csInf_le hbd₂ hmem₂
    calc f₂ * sInf E₂ ≤ f₂ * edgeFlowAvgCost ch Pθ := mul_le_mul_of_nonneg_left hinf₂ hf₂_pos.le
      _ = f₁ * edgeFlowAvgCost ch P₁ := by
          rw [hWθ]; dsimp only [θ]; field_simp [hf₂_pos.ne']
  have hle_div : ∀ x ∈ E₁, (f₂ / f₁) * sInf E₂ ≤ x := fun x hx ↦ by
    have h := hbound x hx
    rw [div_mul_eq_mul_div, div_le_iff₀' hf₁_pos]
    linarith
  have hinf₁ : (f₂ / f₁) * sInf E₂ ≤ sInf E₁ := le_csInf hne₁ hle_div
  have hmul₁ := mul_le_mul_of_nonneg_left hinf₁ hf₁_pos.le
  calc f₂ * sInf E₂ = f₁ * ((f₂ / f₁) * sInf E₂) := by field_simp [hf₁_pos.ne']
    _ ≤ f₁ * sInf E₁ := hmul₁

end Type2OptimizationAndTheorem5

end Papers.arxiv_2205_03731

end
