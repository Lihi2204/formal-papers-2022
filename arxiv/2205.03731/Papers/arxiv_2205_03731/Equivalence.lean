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

public import Papers.arxiv_2205_03731.GeneralizedVarnExamples
public import Papers.arxiv_2205_03731.ShapingBounds

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Equivalence Between Type-I and Type-II Shaping Codes (`arXiv:2205.03731v1`, Section V.A)

This module formalizes Section V.A (`paper.tex:813-878`) of Liu–Li–Huang–Siegel
(`arXiv:2205.03731v1`):
1. Bridge between `codeTotalCost` and `totalCost`, the modified cost `w'(e_{ij})` at `S⋆`
   (`modifiedCost_maxentropicKernel_type2ExpStar`), positivity of `H(S)` whenever `1 < λ(0)`,
   and **Lemma 7** (`state::lemma::equivalence_type2`: `equivalence_type2`).
2. Compactness of `{P_e | IsStationaryEdgeFlow ch P_e}`, continuity of `edgeFlowEntropyRate` via
   `Real.negMulLog`, and uniform KL-to-cost/entropy stability (`exists_delta_condKL_lt`).
3. Case-1 counterexample on `flashMemoryChannel` (`equivalence_type1_literal_counterexample`)
   showing that the literal `S⋆`-weighted modified cost in Theorem 8
   (`state::thm::equivalence_type1`, `paper.tex:845-861`) does not force `|f' - f| < η` for a
   general Type-I pair `(S, f)` (`S = 10`), together with the sharp repaired **Theorem 8**
   (`equivalence_type1`, `equivalence_type1_pos`) using the `S`-dependent modified cost
   `modifiedCostChannel ch (maxentropicKernel ch S)`.
4. **Theorem 9** (`state::thm::equivalence_type1to2`: `equivalence_type1to2`), covering both
   cost-uniform and cost-diverse channels without cost-0 cycles.

## Main declarations

- `codeTotalCost_eq_totalCost`, `maxentropicEntropyRate_pos_of_one_lt_perronRootS_zero`,
  `modifiedCost_maxentropicKernel_type2ExpStar`, `equivalence_type2`.
- `isCompact_isStationaryEdgeFlow`, `continuousOn_edgeFlowEntropyRate`, `exists_delta_condKL_lt`.
- `one_fourth_le_type2ExpStar_flashMemoryChannel`,
  `maxentropicEntropyRate_ten_flashMemoryChannel_lt`,
  `equivalence_type1_literal_counterexample`, `equivalence_type1`, `equivalence_type1_pos`.
- `equivalence_type1to2`, `flashMemoryChannel_equivalence_witness`.

## Source correspondence

- `paper.tex:813-878`: Eq. (36), Lemma 7
  (`state::lemma::equivalence_type2`), Theorem 8 (`state::thm::equivalence_type1`), and Theorem 9
  (`state::thm::equivalence_type1to2`).

## Formalization Notes

- Theorem 8 (`state::thm::equivalence_type1`, `paper.tex:845-861`) evaluates `w'(e_{ij})` at the
  fixed Type-II constant `S⋆` instead of the Type-I inverse temperature `S` solving
  `H(S) = H₂(X) / f`. `equivalence_type1_literal_counterexample` refutes the literal `S⋆`
  statement on `flashMemoryChannel`, and `equivalence_type1` proves the sharp `S`-dependent form.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open Filter InformationTheory ProbabilityTheory TauCeti
open scoped BigOperators Matrix Topology

section Type2EquivalenceLemma7

variable {V : Type*} [Fintype V]

/-- `codeTotalCost ch` on the original channel equals `totalCost` (`paper.tex:760, 837`). -/
lemma codeTotalCost_eq_totalCost {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost ch φ src hVG = totalCost φ src hVG := by
  rw [codeTotalCost_eq_expansionFactor_mul_edgeFlowAvgCost, totalCost_def, asymptoticAvgCost_def,
    asymptoticEdgeProb_def]

/-- Whenever `1 < λ(0)`, the maxentropic Markov chain has strictly positive entropy rate `H(S) > 0`
at every `S : ℝ`. -/
theorem maxentropicEntropyRate_pos_of_one_lt_perronRootS_zero [Nonempty V] (ch : CostlyChannel V)
    (hlt : 1 < perronRootS ch 0) (S : ℝ) :
    0 < maxentropicEntropyRate ch S := by
  classical
  refine lt_of_le_of_ne (maxentropicEntropyRate_nonneg ch S) fun heq ↦ ?_
  have heq0 : maxentropicEntropyRate ch S = 0 := heq.symm
  rw [maxentropicEntropyRate_def, neg_eq_zero] at heq0
  have hrow_np : ∀ i : V, ∑ j : V,
      maxentropicDist ch S i * maxentropicKernel ch S i j *
        Real.logb 2 (maxentropicKernel ch S i j) ≤ 0 := fun i ↦
    Finset.sum_nonpos fun j _ ↦ by
      have hnn := mul_nonneg (maxentropicDist_pos ch S i).le (maxentropicKernel_nonneg ch S i j)
      have hle1 : maxentropicKernel ch S i j ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ maxentropicKernel_nonneg ch S i k)
          (Finset.mem_univ j)).trans_eq ((isStochasticMatrix_maxentropicKernel ch S).row_sum i)
      by_cases hij : maxentropicKernel ch S i j = 0
      · rw [hij, mul_zero, zero_mul]
      · have hpos : 0 < maxentropicKernel ch S i j :=
          lt_of_le_of_ne (maxentropicKernel_nonneg ch S i j) (Ne.symm hij)
        have hlog_np : Real.logb 2 (maxentropicKernel ch S i j) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le hle1)
            (Real.log_pos (by norm_num)).le
        exact mul_nonpos_of_nonneg_of_nonpos hnn hlog_np
  have hterm_zero : ∀ i j : V, maxentropicDist ch S i * maxentropicKernel ch S i j *
      Real.logb 2 (maxentropicKernel ch S i j) = 0 := fun i j ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonpos fun i' _ ↦ hrow_np i').mp heq0 i
      (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j' _ ↦ by
      have hnn := mul_nonneg (maxentropicDist_pos ch S i).le (maxentropicKernel_nonneg ch S i j')
      have hle1 : maxentropicKernel ch S i j' ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ maxentropicKernel_nonneg ch S i k)
          (Finset.mem_univ j')).trans_eq ((isStochasticMatrix_maxentropicKernel ch S).row_sum i)
      by_cases hij : maxentropicKernel ch S i j' = 0
      · rw [hij, mul_zero, zero_mul]
      · have hpos : 0 < maxentropicKernel ch S i j' :=
          lt_of_le_of_ne (maxentropicKernel_nonneg ch S i j') (Ne.symm hij)
        have hlog_np : Real.logb 2 (maxentropicKernel ch S i j') ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le hle1)
            (Real.log_pos (by norm_num)).le
        exact mul_nonpos_of_nonneg_of_nonpos hnn hlog_np).mp hi j (Finset.mem_univ j)
  have h01 : ∀ i j : V, maxentropicKernel ch S i j = 0 ∨ maxentropicKernel ch S i j = 1 := by
    intro i j
    have h := hterm_zero i j
    rcases mul_eq_zero.mp h with h1 | hlog
    · left
      exact (mul_eq_zero.mp h1).resolve_left (maxentropicDist_pos ch S i).ne'
    · rw [Real.logb, div_eq_zero_iff, Real.log_eq_zero] at hlog
      rcases hlog with (h0 | h1 | hm1) | hlog2
      · exact Or.inl h0
      · exact Or.inr h1
      · linarith [maxentropicKernel_nonneg ch S i j]
      · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hrow_one : ∀ i : V, ∃! j : V, maxentropicKernel ch S i j = 1 := fun i ↦ by
    have hex : ∃ j : V, maxentropicKernel ch S i j = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ j : V, maxentropicKernel ch S i j = 0 := fun j ↦
        (h01 i j).resolve_right (hnone j)
      have hsum := (isStochasticMatrix_maxentropicKernel ch S).row_sum i
      simp_rw [hzero, Finset.sum_const_zero] at hsum
      norm_num at hsum
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
    by_contra hne
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, j₀} : Finset V))
      (fun k _ _ ↦ maxentropicKernel_nonneg ch S i k)
    rw [Finset.sum_pair hne, hj, hj₀, (isStochasticMatrix_maxentropicKernel ch S).row_sum i]
      at hsum
    linarith
  choose f hf1 hfunq using hrow_one
  have hmul : costEnumMatrix ch 0 *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (f i)]
    · have hadj : ch.graph.Adj i (f i) :=
        (maxentropicKernel_pos_iff_adj ch).mp (by rw [hf1 i]; exact zero_lt_one)
      rw [costEnumMatrix_apply_of_adj ch hadj, neg_zero, zero_mul, Real.rpow_zero]
    · intro j _ hne
      have hnot : ¬ ch.graph.Adj i j := fun hadj ↦ by
        have hpos := maxentropicKernel_pos_of_adj ch (S := S) hadj
        rcases h01 i j with hz | h1
        · linarith
        · exact hne (hfunq i j h1)
      exact costEnumMatrix_apply_of_not_adj ch hnot
    · intro hn; exact False.elim (hn (Finset.mem_univ _))
  have hroot : perronRootS ch 0 = 1 := by
    rw [perronRootS_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible ch 0)
      zero_le_one (fun _ ↦ zero_lt_one) hmul
  linarith

/-- Formula for the modified edge cost `w'(e_{ij}) = -log₂(P_e(S⋆)_{ij} / P_v(S⋆)_i)` at `S⋆`
(`paper.tex:817, 833`), reducing to `S⋆ * w(e_{ij}) + log₂ ρ_i - log₂ ρ_j`. -/
lemma modifiedCost_maxentropicKernel_type2ExpStar [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) {i j : V} (hij : ch.graph.Adj i j) :
    let SStar := type2ExpStar ch
    modifiedCost ch (maxentropicKernel ch SStar) i j =
        -Real.logb 2 (maxentropicEdgeDist ch SStar (i, j) / maxentropicDist ch SStar i) ∧
      modifiedCost ch (maxentropicKernel ch SStar) i j =
        SStar * ch.cost i j + Real.logb 2 (rightPerronVec ch SStar i) -
          Real.logb 2 (rightPerronVec ch SStar j) := by
  intro SStar
  have hpi : maxentropicDist ch SStar i ≠ 0 := (maxentropicDist_pos ch SStar i).ne'
  refine ⟨?_, ?_⟩
  · rw [modifiedCost_apply_of_adj hij, maxentropicEdgeDist_apply, mul_div_cancel_left₀ _ hpi]
  · rw [modifiedCost_maxentropicKernel ch SStar hij, perronRootS_type2ExpStar_eq_one ch hno hlt,
      Real.logb_one, add_zero]

/-- **Lemma 7 (`state::lemma::equivalence_type2`, `paper.tex:825-842`)**:
for any channel without cost-0 cycles (`1 < λ(0)`), if `φ` satisfies
`T_{w'⋆}(φ) - H₂(X) < δ`, then its original total cost satisfies
`T(φ) - H₂(X) / S⋆ < δ / S⋆` (and `0 ≤ T(φ) - H₂(X) / S⋆` when `2 ≤ |X|`). -/
theorem equivalence_type2 [Nonempty V] (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    (hlt : 1 < perronRootS ch 0) {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (_hq : 1 ≤ q) {δ : ℝ}
    (hmod : codeTotalCost (modifiedCostChannel ch (maxentropicKernel ch (type2ExpStar ch))
        (isStochasticMatrix_maxentropicKernel ch (type2ExpStar ch))
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) φ src hVG -
      InformationTheory.pmfEntropyBase 2 src.pmf < δ) :
    totalCost φ src hVG - InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch <
      δ / type2ExpStar ch := by
  have hS_pos : 0 < type2ExpStar ch := type2ExpStar_pos ch hno hlt
  have hbridge := codeTotalCost_modifiedCostChannel_type2ExpStar ch hno hlt φ src hVG
  rw [codeTotalCost_eq_totalCost] at hbridge
  rw [hbridge] at hmod
  have hmul : type2ExpStar ch *
      (totalCost φ src hVG - InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch) < δ := by
    calc type2ExpStar ch *
          (totalCost φ src hVG - InformationTheory.pmfEntropyBase 2 src.pmf / type2ExpStar ch)
        = type2ExpStar ch * totalCost φ src hVG -
            InformationTheory.pmfEntropyBase 2 src.pmf := by
          rw [mul_sub, mul_div_cancel₀ _ hS_pos.ne']
      _ < δ := hmod
  exact (lt_div_iff₀' hS_pos).mpr hmul

end Type2EquivalenceLemma7

section CompactnessAndKLStability

variable {V : Type*} [Fintype V]

/-- Algebraic `Real.negMulLog` reformulation of `edgeFlowEntropyRate P_e` valid on all nonnegative
edge distributions (avoiding the `0 / 0` discontinuity at zero vertex marginals). -/
lemma edgeFlowEntropyRate_eq_negMulLog {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j)) :
    edgeFlowEntropyRate P_e =
      (∑ i : V, ((∑ j : V, Real.negMulLog (P_e (i, j))) -
        Real.negMulLog (edgeFlowVertexMarginal P_e i))) / Real.log 2 := by
  rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmi : edgeFlowVertexMarginal P_e i = 0
  · have hzero : ∀ j : V, P_e (i, j) = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j)).trans hmi.le)
        (hnn i j)
    simp [hzero]
  · have hmi_pos : 0 < edgeFlowVertexMarginal P_e i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn i j) (Ne.symm hmi)
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ j : V, -(P_e (i, j) * Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i)) =
        (Real.negMulLog (P_e (i, j)) + P_e (i, j) * Real.log (edgeFlowVertexMarginal P_e i)) /
          Real.log 2 := fun j ↦ by
      by_cases hij : P_e (i, j) = 0
      · simp [hij]
      · have hij_pos : 0 < P_e (i, j) := lt_of_le_of_ne (hnn i j) (Ne.symm hij)
        rw [Real.logb, Real.log_div hij_pos.ne' hmi_pos.ne', Real.negMulLog_def]
        ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← edgeFlowVertexMarginal_apply P_e i]
    rw [Real.negMulLog_def]
    congr 1
    ring

/-- `edgeFlowEntropyRate` is continuous on the nonnegative orthant `{P_e | ∀ e, 0 ≤ P_e e}`. -/
theorem continuousOn_edgeFlowEntropyRate :
    ContinuousOn (edgeFlowEntropyRate (V := V)) {P_e : V × V → ℝ | ∀ e, 0 ≤ P_e e} := by
  let g : (V × V → ℝ) → ℝ := fun P_e ↦
    (∑ i : V, ((∑ j : V, Real.negMulLog (P_e (i, j))) -
      Real.negMulLog (∑ k : V, P_e (i, k)))) / Real.log 2
  have hg_cont : Continuous g := by
    refine Continuous.div_const (continuous_finsetSum Finset.univ fun i _ ↦ ?_) _
    refine (continuous_finsetSum Finset.univ fun j _ ↦
      Real.continuous_negMulLog.comp (continuous_apply (i, j))).sub ?_
    exact Real.continuous_negMulLog.comp
      (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply (i, k))
  refine hg_cont.continuousOn.congr fun P_e hP ↦ ?_
  simpa [g, edgeFlowVertexMarginal_apply] using
    edgeFlowEntropyRate_eq_negMulLog fun i j ↦ hP (i, j)

private lemma isCompact_isProbDist_local {α : Type*} [Fintype α] :
    IsCompact {p : α → ℝ | IsProbDist p} := by
  have hset : {p : α → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ α ↦ (t.weights : α → ℝ)) :=
    Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex
  rw [hset]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ α).continuous

/-- The set `{P_e : V × V → ℝ | IsStationaryEdgeFlow ch P_e}` is compact in the product
topology. -/
theorem isCompact_isStationaryEdgeFlow (ch : CostlyChannel V) :
    IsCompact {P_e : V × V → ℝ | IsStationaryEdgeFlow ch P_e} := by
  classical
  have hset : {P_e : V × V → ℝ | IsStationaryEdgeFlow ch P_e} =
      {P_e : V × V → ℝ | IsProbDist P_e} ∩
        ({P_e : V × V → ℝ | ∀ i j, ¬ ch.graph.Adj i j → P_e (i, j) = 0} ∩
          {P_e : V × V → ℝ | ∀ i, ∑ j : V, P_e (j, i) = ∑ j : V, P_e (i, j)}) := by
    ext P_e
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isStationaryEdgeFlow_def]
  rw [hset]
  refine isCompact_isProbDist_local.inter_right (IsClosed.inter ?_ ?_)
  · have heq : {P_e : V × V → ℝ | ∀ i j, ¬ ch.graph.Adj i j → P_e (i, j) = 0} =
        ⋂ i : V, ⋂ j : V, if ch.graph.Adj i j then Set.univ else {P_e | P_e (i, j) = 0} := by
      ext P_e
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i j; split_ifs with hij
        · exact Set.mem_univ _
        · exact h i j hij
      · intro h i j hij
        simpa [hij] using h i j
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    split_ifs
    · exact isClosed_univ
    · exact isClosed_eq (continuous_apply (i, j)) continuous_const
  · have heq : {P_e : V × V → ℝ | ∀ i, ∑ j : V, P_e (j, i) = ∑ j : V, P_e (i, j)} =
        ⋂ i : V, {P_e | ∑ j : V, P_e (j, i) = ∑ j : V, P_e (i, j)} := by
      ext P_e
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply (j, i))
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply (i, j))

/-- Uniform continuity-via-compactness stability: on `{P_e | IsStationaryEdgeFlow ch P_e}`, small
conditional KL divergence `D(P_e ‖ P(S)) < δ₀` simultaneously forces `|W(P_e) - W(S)| < γ` and
`|H(P_e) - H(S)| < εH`. -/
theorem exists_delta_condKL_lt [Nonempty V] (ch : CostlyChannel V) (S : ℝ) {γ εH : ℝ}
    (hγ : 0 < γ) (hε : 0 < εH) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {P_e : V × V → ℝ}, IsStationaryEdgeFlow ch P_e →
      edgeFlowCondKL P_e (maxentropicKernel ch S) < δ₀ →
        |edgeFlowAvgCost ch P_e - maxentropicAvgCost ch S| < γ ∧
          |edgeFlowEntropyRate P_e - maxentropicEntropyRate ch S| < εH := by
  let K : Set (V × V → ℝ) := {P_e | IsStationaryEdgeFlow ch P_e}
  have hK_cpt : IsCompact K := isCompact_isStationaryEdgeFlow ch
  have hK_sub : K ⊆ {P_e : V × V → ℝ | ∀ e, 0 ≤ P_e e} := fun _ hP e ↦ hP.isProbDist.nonneg e
  have hW_cont : Continuous (edgeFlowAvgCost ch) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply (i, j)).mul continuous_const
  have hH_cont : ContinuousOn (edgeFlowEntropyRate (V := V)) K :=
    continuousOn_edgeFlowEntropyRate.mono hK_sub
  have hW_diff_cont : Continuous fun P_e ↦ |edgeFlowAvgCost ch P_e - maxentropicAvgCost ch S| :=
    (hW_cont.sub continuous_const).abs
  have hH_diff_cont : ContinuousOn
      (fun P_e ↦ |edgeFlowEntropyRate P_e - maxentropicEntropyRate ch S|) K :=
    (hH_cont.sub continuousOn_const).abs
  let F₁ : Set (V × V → ℝ) :=
    K ∩ (fun P_e ↦ |edgeFlowAvgCost ch P_e - maxentropicAvgCost ch S|) ⁻¹' Set.Ici γ
  let F₂ : Set (V × V → ℝ) :=
    K ∩ (fun P_e ↦ |edgeFlowEntropyRate P_e - maxentropicEntropyRate ch S|) ⁻¹' Set.Ici εH
  let F : Set (V × V → ℝ) := F₁ ∪ F₂
  have hF₁_closed : IsClosed F₁ :=
    hK_cpt.isClosed.inter (isClosed_Ici.preimage hW_diff_cont)
  have hF₂_closed : IsClosed F₂ :=
    hH_diff_cont.preimage_isClosed_of_isClosed hK_cpt.isClosed isClosed_Ici
  have hF_sub : F ⊆ K := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hF_cpt : IsCompact F := hK_cpt.of_isClosed_subset (hF₁_closed.union hF₂_closed) hF_sub
  have hKL_cont : ContinuousOn (fun P_e ↦ edgeFlowCondKL P_e (maxentropicKernel ch S)) F := by
    have heq : Set.EqOn (fun P_e ↦ edgeFlowCondKL P_e (maxentropicKernel ch S))
        (fun P_e ↦ S * edgeFlowAvgCost ch P_e + Real.logb 2 (perronRootS ch S) -
          edgeFlowEntropyRate P_e) K := fun P_e hP ↦ by
      have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP S
      linarith
    have hcontK : ContinuousOn (fun P_e ↦ S * edgeFlowAvgCost ch P_e +
        Real.logb 2 (perronRootS ch S) - edgeFlowEntropyRate P_e) K :=
      (((continuous_const.mul hW_cont).add continuous_const).continuousOn).sub hH_cont
    exact (hcontK.congr heq).mono hF_sub
  by_cases hF_ne : F.Nonempty
  · obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := hF_cpt.exists_isMinOn hF_ne hKL_cont
    have hP₀_flow : IsStationaryEdgeFlow ch P₀ := hF_sub hP₀_mem
    have hP₀_ne : P₀ ≠ maxentropicEdgeDist ch S := by
      rintro rfl
      rcases hP₀_mem with ⟨_, hW_ge⟩ | ⟨_, hH_ge⟩
      · simp only [Set.mem_preimage, Set.mem_Ici, ← maxentropicAvgCost_eq_edgeFlowAvgCost,
          sub_self, abs_zero] at hW_ge
        linarith
      · simp only [Set.mem_preimage, Set.mem_Ici, ← maxentropicEntropyRate_eq_edgeFlowEntropyRate,
          sub_self, abs_zero] at hH_ge
        linarith
    have hkl_pos : 0 < edgeFlowCondKL P₀ (maxentropicKernel ch S) := by
      refine lt_of_le_of_ne (edgeFlowCondKL_maxentropicKernel_nonneg ch hP₀_flow S) fun h0 ↦ ?_
      exact hP₀_ne ((edgeFlowCondKL_maxentropicKernel_eq_zero_iff ch hP₀_flow S).mp h0.symm)
    refine ⟨edgeFlowCondKL P₀ (maxentropicKernel ch S), hkl_pos, fun {P_e} hP hkl ↦ ?_⟩
    have hnot : P_e ∉ F := fun hmem ↦ by
      have hle : edgeFlowCondKL P₀ (maxentropicKernel ch S) ≤
          edgeFlowCondKL P_e (maxentropicKernel ch S) := hP₀_min hmem
      linarith
    refine ⟨by_contra fun hge ↦ hnot (Or.inl ⟨hP, not_lt.mp hge⟩),
      by_contra fun hge ↦ hnot (Or.inr ⟨hP, not_lt.mp hge⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    refine ⟨1, zero_lt_one, fun {P_e} hP _ ↦ ?_⟩
    have hnot : P_e ∉ F := by rw [hF_ne]; simp
    refine ⟨by_contra fun hge ↦ hnot (Or.inl ⟨hP, not_lt.mp hge⟩),
      by_contra fun hge ↦ hnot (Or.inr ⟨hP, not_lt.mp hge⟩)⟩

end CompactnessAndKLStability

section Type1EquivalenceCounterexampleAndRepair

variable {V : Type*} [Fintype V]

/-- On `flashMemoryChannel`, every row sum of `D(1/4)` is at least `1`, so `1/4 ≤ S⋆`. -/
theorem one_fourth_le_type2ExpStar_flashMemoryChannel :
    (1 / 4 : ℝ) ≤ type2ExpStar flashMemoryChannel := by
  have hrow : ∀ i : Bool × Bool, 1 ≤ ∑ j : Bool × Bool,
      costEnumMatrix flashMemoryChannel (1 / 4) i j := fun i ↦ by
    have h12 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * 1) := by simpa using h12
    have hpow2' : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * 2) := by
      rw [show -(1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by norm_num]
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow3' : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * 3) := by
      rw [show -(1 / 4 : ℝ) * 3 = -(3 / 4 : ℝ) by norm_num]
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hD_na : ∀ {a b c d : Bool}, b ≠ c →
        costEnumMatrix flashMemoryChannel (1 / 4) (a, b) (c, d) = 0 :=
      fun h ↦ costEnumMatrix_apply_of_not_adj flashMemoryChannel fun ha ↦ h ha
    have hD_a : ∀ {a b c d : Bool}, b = c →
        costEnumMatrix flashMemoryChannel (1 / 4) (a, b) (c, d) =
          (2 : ℝ) ^ (-(1 / 4 : ℝ) * flashMemoryChannel.cost (a, b) (c, d)) :=
      fun h ↦ costEnumMatrix_apply_of_adj flashMemoryChannel h
    have hc0000 : flashMemoryChannel.cost (false, false) (false, false) = 1 := rfl
    have hc0001 : flashMemoryChannel.cost (false, false) (false, true) = 2 := rfl
    have hc0110 : flashMemoryChannel.cost (false, true) (true, false) = 4 := rfl
    have hc0111 : flashMemoryChannel.cost (false, true) (true, true) = 4 := rfl
    have hc1000 : flashMemoryChannel.cost (true, false) (false, false) = 2 := rfl
    have hc1001 : flashMemoryChannel.cost (true, false) (false, true) = 3 := rfl
    have hc1110 : flashMemoryChannel.cost (true, true) (true, false) = 4 := rfl
    have hc1111 : flashMemoryChannel.cost (true, true) (true, true) = 4 := rfl
    rcases i with ⟨a, b⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b
    · rw [hD_na (by decide), hD_na (by decide), hD_a rfl, hD_a rfl, hc0001, hc0000]
      linarith
    · rw [hD_a rfl, hD_a rfl, hD_na (by decide), hD_na (by decide), hc0111, hc0110,
        show -(1 / 4 : ℝ) * 4 = -(1 : ℝ) by norm_num]
      norm_num
    · rw [hD_na (by decide), hD_na (by decide), hD_a rfl, hD_a rfl, hc1001, hc1000]
      linarith
    · rw [hD_a rfl, hD_a rfl, hD_na (by decide), hD_na (by decide), hc1111, hc1110,
        show -(1 / 4 : ℝ) * 4 = -(1 : ℝ) by norm_num]
      norm_num
  have hlam : 1 ≤ perronRootS flashMemoryChannel (1 / 4) := by
    rw [perronRootS_def]
    exact Matrix.le_perronRoot_of_le_rowSum (costEnumMatrix_nonneg flashMemoryChannel (1 / 4))
      zero_le_one hrow
  have h1 := flashMemoryChannel_type2_witness.1
  have hS_eq : perronRootS flashMemoryChannel (type2ExpStar flashMemoryChannel) = 1 :=
    perronRootS_type2ExpStar_eq_one flashMemoryChannel flashMemoryChannel_noCostZeroCycle h1
  by_contra! hlt
  have hstrict := strictAnti_perronRootS_of_noCostZeroCycle flashMemoryChannel
    flashMemoryChannel_noCostZeroCycle hlt
  linarith

private lemma neg_mul_log_le_two_mul_sqrt {p : ℝ} (hp : 0 < p) :
    -(p * Real.log p) ≤ 2 * Real.sqrt p := by
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hinv_pos : 0 < 1 / Real.sqrt p := one_div_pos.mpr hs_pos
  have hlog : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  have hlogp : -Real.log p = 2 * Real.log (1 / Real.sqrt p) := by
    have hsq : (1 / Real.sqrt p) ^ 2 = p⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt hp.le, one_div]
    rw [← Real.log_inv, ← hsq, Real.log_pow]; norm_num
  have hle : 2 * p * Real.log (1 / Real.sqrt p) ≤ 2 * p * (1 / Real.sqrt p - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have heq : 2 * p * (1 / Real.sqrt p) = 2 * Real.sqrt p := by
    calc 2 * p * (1 / Real.sqrt p) = 2 * (Real.sqrt p * Real.sqrt p) * (1 / Real.sqrt p) := by
          rw [Real.mul_self_sqrt hp.le]
      _ = 2 * Real.sqrt p := by field_simp [hs_pos.ne']
  calc -(p * Real.log p) = p * (-Real.log p) := by ring
    _ = 2 * p * Real.log (1 / Real.sqrt p) := by rw [hlogp]; ring
    _ ≤ 2 * p * (1 / Real.sqrt p - 1) := hle
    _ = 2 * p * (1 / Real.sqrt p) - 2 * p := by ring
    _ ≤ 2 * Real.sqrt p := by rw [heq]; linarith

private lemma neg_one_sub_mul_log_le {p : ℝ} (hp1 : p < 1) :
    -((1 - p) * Real.log (1 - p)) ≤ p := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hq_pos)
  rw [one_div, Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
  have heq : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
    field_simp [hq_pos.ne']; ring
  linarith

private lemma two_rpow_neg_ten_le : (2 : ℝ) ^ (-(10 : ℝ)) = 1 / 1024 := by
  rw [show -(10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

private lemma two_rpow_neg_twenty_le : (2 : ℝ) ^ (-(20 : ℝ)) = 1 / 1048576 := by
  rw [show -(20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

private lemma two_rpow_neg_thirty_le : (2 : ℝ) ^ (-(30 : ℝ)) = 1 / 1073741824 := by
  rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

private lemma two_rpow_neg_forty_le : (2 : ℝ) ^ (-(40 : ℝ)) = 1 / 1099511627776 := by
  rw [show -(40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

private lemma row_entropy_le_logb_four {p : (Bool × Bool) → ℝ} (hp : IsProbDist p) :
    -∑ j : Bool × Bool, p j * Real.logb 2 (p j) ≤ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  have hkl : 0 ≤ discreteKLDiv p (fun _ ↦ 1 / 4) :=
    discreteKLDiv_nonneg hp.nonneg (fun _ ↦ by norm_num) hp.sum_eq_one
      (by simp) (fun _ h ↦ by norm_num at h)
  rw [discreteKLDiv_eq_sum] at hkl
  have hterm : ∀ j : Bool × Bool, p j * Real.log (p j / (1 / 4)) =
      p j * Real.log (p j) + p j * (2 * Real.log 2) := fun j ↦ by
    by_cases hj : p j = 0
    · simp [hj]
    · have hj_pos : 0 < p j := lt_of_le_of_ne (hp.nonneg j) (Ne.symm hj)
      rw [Real.log_div hj_pos.ne' (by norm_num), one_div, Real.log_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul] at hkl
  have hlog_eq : (-∑ j : Bool × Bool, p j * Real.logb 2 (p j)) =
      (-∑ j : Bool × Bool, p j * Real.log (p j)) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div, neg_div]
  rw [hlog_eq, div_le_iff₀ hlog2]
  linarith

/-- On `flashMemoryChannel`, `H(10) < 1 / 10`, so the Type-I expansion factor `f = 1 / H(10) > 10`
solving `H(10) = H₂(Bool) / f` stays strictly separated from any code approximating `P(S⋆)`. -/
theorem maxentropicEntropyRate_ten_flashMemoryChannel_lt :
    maxentropicEntropyRate flashMemoryChannel 10 < 1 / 10 := by
  let S : ℝ := 10
  let ch := flashMemoryChannel
  let u := rightPerronVec ch S
  let v := leftPerronVec ch S
  let lam := perronRootS ch S
  have hu_pos : ∀ i, 0 < u i := rightPerronVec_pos ch S
  have hu_le1 : ∀ i, u i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ (hu_pos k).le) (Finset.mem_univ i)).trans_eq
      (sum_rightPerronVec ch S)
  have hv_pos : ∀ i, 0 < v i := leftPerronVec_pos ch S
  have hDu := mulVec_rightPerronVec ch S
  have hvD := vecMul_leftPerronVec ch S
  have hadj : ∀ a b c d : Bool, ch.graph.Adj (a, b) (c, d) ↔ b = c := fun _ _ _ _ ↦ Iff.rfl
  have hc0000 : ch.cost (false, false) (false, false) = 1 := rfl
  have hc0001 : ch.cost (false, false) (false, true) = 2 := rfl
  have hc0110 : ch.cost (false, true) (true, false) = 4 := rfl
  have hc0111 : ch.cost (false, true) (true, true) = 4 := rfl
  have hc1000 : ch.cost (true, false) (false, false) = 2 := rfl
  have hc1001 : ch.cost (true, false) (false, true) = 3 := rfl
  have hc1110 : ch.cost (true, true) (true, false) = 4 := rfl
  have hc1111 : ch.cost (true, true) (true, true) = 4 := rfl
  have hD_na : ∀ {a b c d : Bool}, b ≠ c → costEnumMatrix ch S (a, b) (c, d) = 0 :=
    fun h ↦ costEnumMatrix_apply_of_not_adj ch fun ha ↦ h ((hadj _ _ _ _).mp ha)
  have hD_a : ∀ {a b c d : Bool}, b = c →
      costEnumMatrix ch S (a, b) (c, d) = (2 : ℝ) ^ (-S * ch.cost (a, b) (c, d)) :=
    fun h ↦ costEnumMatrix_apply_of_adj ch ((hadj _ _ _ _).mpr h)
  have hrow00_eq : (2 : ℝ) ^ (-(20 : ℝ)) * u (false, true) +
      (2 : ℝ) ^ (-(10 : ℝ)) * u (false, false) = lam * u (false, false) := by
    have h00 := congrFun hDu (false, false)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at h00
    rw [hD_na (by decide), hD_na (by decide), hD_a rfl, hD_a rfl, hc0001, hc0000] at h00
    have he1 : -S * 2 = -(20 : ℝ) := by norm_num [S]
    have he2 : -S * 1 = -(10 : ℝ) := by norm_num [S]
    rw [he1, he2] at h00
    change 0 * u (true, true) + 0 * u (true, false) +
      ((2 : ℝ) ^ (-(20 : ℝ)) * u (false, true) + (2 : ℝ) ^ (-(10 : ℝ)) * u (false, false)) =
      lam * u (false, false) at h00
    linarith
  have hrow01_eq : (2 : ℝ) ^ (-(40 : ℝ)) * u (true, true) +
      (2 : ℝ) ^ (-(40 : ℝ)) * u (true, false) = lam * u (false, true) := by
    have h01 := congrFun hDu (false, true)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at h01
    rw [hD_a rfl, hD_a rfl, hD_na (by decide), hD_na (by decide), hc0111, hc0110] at h01
    have he : -S * 4 = -(40 : ℝ) := by norm_num [S]
    rw [he] at h01
    change (2 : ℝ) ^ (-(40 : ℝ)) * u (true, true) + (2 : ℝ) ^ (-(40 : ℝ)) * u (true, false) +
      (0 * u (false, true) + 0 * u (false, false)) = lam * u (false, true) at h01
    linarith
  have hrow11_eq : (2 : ℝ) ^ (-(40 : ℝ)) * u (true, true) +
      (2 : ℝ) ^ (-(40 : ℝ)) * u (true, false) = lam * u (true, true) := by
    have h11 := congrFun hDu (true, true)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at h11
    rw [hD_a rfl, hD_a rfl, hD_na (by decide), hD_na (by decide), hc1111, hc1110] at h11
    have he : -S * 4 = -(40 : ℝ) := by norm_num [S]
    rw [he] at h11
    change (2 : ℝ) ^ (-(40 : ℝ)) * u (true, true) + (2 : ℝ) ^ (-(40 : ℝ)) * u (true, false) +
      (0 * u (false, true) + 0 * u (false, false)) = lam * u (true, true) at h11
    linarith
  have hrow10_eq : (2 : ℝ) ^ (-(30 : ℝ)) * u (false, true) +
      (2 : ℝ) ^ (-(20 : ℝ)) * u (false, false) = lam * u (true, false) := by
    have h10 := congrFun hDu (true, false)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at h10
    rw [hD_na (by decide), hD_na (by decide), hD_a rfl, hD_a rfl, hc1001, hc1000] at h10
    have he1 : -S * 3 = -(30 : ℝ) := by norm_num [S]
    have he2 : -S * 2 = -(20 : ℝ) := by norm_num [S]
    rw [he1, he2] at h10
    change 0 * u (true, true) + 0 * u (true, false) +
      ((2 : ℝ) ^ (-(30 : ℝ)) * u (false, true) + (2 : ℝ) ^ (-(20 : ℝ)) * u (false, false)) =
      lam * u (true, false) at h10
    linarith
  have hcol10_eq : v (true, true) * (2 : ℝ) ^ (-(40 : ℝ)) +
      v (false, true) * (2 : ℝ) ^ (-(40 : ℝ)) = lam * v (true, false) := by
    have c10 := congrFun hvD (true, false)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at c10
    rw [hD_a rfl, hD_na (by decide), hD_a rfl, hD_na (by decide), hc1110, hc0110] at c10
    have he : -S * 4 = -(40 : ℝ) := by norm_num [S]
    rw [he] at c10
    change (v (true, true) * (2 : ℝ) ^ (-(40 : ℝ)) + v (true, false) * 0) +
      (v (false, true) * (2 : ℝ) ^ (-(40 : ℝ)) + v (false, false) * 0) =
      lam * v (true, false) at c10
    linarith
  have hcol11_eq : v (true, true) * (2 : ℝ) ^ (-(40 : ℝ)) +
      v (false, true) * (2 : ℝ) ^ (-(40 : ℝ)) = lam * v (true, true) := by
    have c11 := congrFun hvD (true, true)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at c11
    rw [hD_a rfl, hD_na (by decide), hD_a rfl, hD_na (by decide), hc1111, hc0111] at c11
    have he : -S * 4 = -(40 : ℝ) := by norm_num [S]
    rw [he] at c11
    change (v (true, true) * (2 : ℝ) ^ (-(40 : ℝ)) + v (true, false) * 0) +
      (v (false, true) * (2 : ℝ) ^ (-(40 : ℝ)) + v (false, false) * 0) =
      lam * v (true, true) at c11
    linarith
  have hcol01_eq : v (true, false) * (2 : ℝ) ^ (-(30 : ℝ)) +
      v (false, false) * (2 : ℝ) ^ (-(20 : ℝ)) = lam * v (false, true) := by
    have c01 := congrFun hvD (false, true)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      Pi.smul_apply, smul_eq_mul] at c01
    rw [hD_na (by decide), hD_a rfl, hD_na (by decide), hD_a rfl, hc1001, hc0001] at c01
    have he1 : -S * 3 = -(30 : ℝ) := by norm_num [S]
    have he2 : -S * 2 = -(20 : ℝ) := by norm_num [S]
    rw [he1, he2] at c01
    change (v (true, true) * 0 + v (true, false) * (2 : ℝ) ^ (-(30 : ℝ))) +
      (v (false, true) * 0 + v (false, false) * (2 : ℝ) ^ (-(20 : ℝ))) =
      lam * v (false, true) at c01
    linarith
  have hlam_ge : (2 : ℝ) ^ (-(10 : ℝ)) ≤ lam := by
    have hterm_pos : 0 ≤ (2 : ℝ) ^ (-(20 : ℝ)) * u (false, true) :=
      mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (hu_pos _).le
    have hle : (2 : ℝ) ^ (-(10 : ℝ)) * u (false, false) ≤ lam * u (false, false) := by linarith
    exact le_of_mul_le_mul_right hle (hu_pos (false, false))
  have hlam_pos : 0 < lam := perronRootS_pos ch S
  have hu01_le : u (false, true) ≤ 2 * (2 : ℝ) ^ (-(30 : ℝ)) := by
    have hpos40 : (0 : ℝ) < (2 : ℝ) ^ (-(40 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hle1 : (2 : ℝ) ^ (-(40 : ℝ)) * u (true, true) ≤ (2 : ℝ) ^ (-(40 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (hu_le1 (true, true)) hpos40.le
    have hle2 : (2 : ℝ) ^ (-(40 : ℝ)) * u (true, false) ≤ (2 : ℝ) ^ (-(40 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (hu_le1 (true, false)) hpos40.le
    have hlam_u : (2 : ℝ) ^ (-(10 : ℝ)) * u (false, true) ≤ lam * u (false, true) :=
      mul_le_mul_of_nonneg_right hlam_ge (hu_pos _).le
    have hcomb : (2 : ℝ) ^ (-(10 : ℝ)) * u (false, true) ≤ (2 : ℝ) ^ (-(40 : ℝ)) * 2 := by
      linarith
    rw [two_rpow_neg_ten_le, two_rpow_neg_forty_le] at hcomb
    rw [two_rpow_neg_thirty_le]
    linarith
  have hu11_eq : u (true, true) = u (false, true) :=
    mul_left_cancel₀ hlam_pos.ne' (hrow11_eq.symm.trans hrow01_eq)
  have hu10_le : u (true, false) ≤ 2 * (2 : ℝ) ^ (-(10 : ℝ)) := by
    have hpos30 : (0 : ℝ) < (2 : ℝ) ^ (-(30 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hpos20 : (0 : ℝ) < (2 : ℝ) ^ (-(20 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have h30_le_20 : (2 : ℝ) ^ (-(30 : ℝ)) ≤ (2 : ℝ) ^ (-(20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hle1 : (2 : ℝ) ^ (-(30 : ℝ)) * u (false, true) ≤ (2 : ℝ) ^ (-(20 : ℝ)) * 1 := by
      calc (2 : ℝ) ^ (-(30 : ℝ)) * u (false, true)
          ≤ (2 : ℝ) ^ (-(30 : ℝ)) * 1 := mul_le_mul_of_nonneg_left (hu_le1 (false, true)) hpos30.le
        _ ≤ (2 : ℝ) ^ (-(20 : ℝ)) * 1 := by linarith
    have hle2 : (2 : ℝ) ^ (-(20 : ℝ)) * u (false, false) ≤ (2 : ℝ) ^ (-(20 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (hu_le1 (false, false)) hpos20.le
    have hlam_u : (2 : ℝ) ^ (-(10 : ℝ)) * u (true, false) ≤ lam * u (true, false) :=
      mul_le_mul_of_nonneg_right hlam_ge (hu_pos _).le
    have hcomb : (2 : ℝ) ^ (-(10 : ℝ)) * u (true, false) ≤ (2 : ℝ) ^ (-(20 : ℝ)) * 2 := by
      linarith
    rw [two_rpow_neg_ten_le, two_rpow_neg_twenty_le] at hcomb
    rw [two_rpow_neg_ten_le]
    linarith
  have hu00_ge : (1 / 2 : ℝ) ≤ u (false, false) := by
    have hsum := sum_rightPerronVec ch S
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    change u (true, true) + u (true, false) + (u (false, true) + u (false, false)) = 1 at hsum
    rw [two_rpow_neg_thirty_le] at hu01_le
    rw [two_rpow_neg_ten_le] at hu10_le
    linarith [hu11_eq]
  have hv00_le : v (false, false) ≤ 2 := by
    have hprob := (isProbDist_maxentropicDist ch S).nonneg
    have hsum := (isProbDist_maxentropicDist ch S).sum_eq_one
    have hle1 : v (false, false) * u (false, false) ≤ 1 := by
      have h0 := Finset.single_le_sum (fun k _ ↦ hprob k) (Finset.mem_univ (false, false))
      rw [hsum, maxentropicDist_apply] at h0
      exact h0
    nlinarith [hu00_ge, hv_pos (false, false)]
  have hv10_eq_hv11 : v (true, false) = v (true, true) :=
    mul_left_cancel₀ hlam_pos.ne' (hcol10_eq.symm.trans hcol11_eq)
  have hv01_le : v (false, true) ≤ 2 * (2 : ℝ) ^ (-(10 : ℝ)) * v (false, false) := by
    have hlam_v10 : (2 : ℝ) ^ (-(10 : ℝ)) * v (true, false) ≤ lam * v (true, false) :=
      mul_le_mul_of_nonneg_right hlam_ge (hv_pos _).le
    have hv10_bd : (2 : ℝ) ^ (-(10 : ℝ)) * v (true, false) ≤
        (2 : ℝ) ^ (-(40 : ℝ)) * v (true, false) + (2 : ℝ) ^ (-(40 : ℝ)) * v (false, true) := by
      rw [← hv10_eq_hv11] at hcol10_eq
      linarith
    have hv10_bd2 : v (true, false) ≤ 2 * (2 : ℝ) ^ (-(30 : ℝ)) * v (false, true) := by
      rw [two_rpow_neg_ten_le, two_rpow_neg_forty_le] at hv10_bd
      rw [two_rpow_neg_thirty_le]
      linarith [hv_pos (false, true), hv_pos (true, false)]
    have hlam_v01 : (2 : ℝ) ^ (-(10 : ℝ)) * v (false, true) ≤ lam * v (false, true) :=
      mul_le_mul_of_nonneg_right hlam_ge (hv_pos _).le
    have hc01_bd : (2 : ℝ) ^ (-(10 : ℝ)) * v (false, true) ≤
        v (true, false) * (2 : ℝ) ^ (-(30 : ℝ)) + v (false, false) * (2 : ℝ) ^ (-(20 : ℝ)) := by
      linarith
    rw [two_rpow_neg_ten_le, two_rpow_neg_thirty_le, two_rpow_neg_twenty_le] at hc01_bd
    rw [two_rpow_neg_ten_le]
    rw [two_rpow_neg_thirty_le] at hv10_bd2
    linarith [hv_pos (false, true), hv_pos (false, false)]
  have hv10_le : v (true, false) ≤ 1 / 1000 := by
    have hlam_v10 : (2 : ℝ) ^ (-(10 : ℝ)) * v (true, false) ≤ lam * v (true, false) :=
      mul_le_mul_of_nonneg_right hlam_ge (hv_pos _).le
    have hv10_bd : (2 : ℝ) ^ (-(10 : ℝ)) * v (true, false) ≤
        (2 : ℝ) ^ (-(40 : ℝ)) * v (true, false) + (2 : ℝ) ^ (-(40 : ℝ)) * v (false, true) := by
      rw [← hv10_eq_hv11] at hcol10_eq
      linarith
    rw [two_rpow_neg_ten_le, two_rpow_neg_forty_le] at hv10_bd
    rw [two_rpow_neg_ten_le] at hv01_le
    linarith [hv_pos (false, false), hv_pos (true, false)]
  have hPv_tail : maxentropicDist ch S (false, true) + maxentropicDist ch S (true, false) +
      maxentropicDist ch S (true, true) ≤ 1 / 100 := by
    simp only [maxentropicDist_apply]
    change v (false, true) * u (false, true) + v (true, false) * u (true, false) +
      v (true, true) * u (true, true) ≤ 1 / 100
    rw [two_rpow_neg_ten_le] at hv01_le hu10_le
    rw [two_rpow_neg_thirty_le] at hu01_le
    have hv01_bound : v (false, true) ≤ 1 / 256 := by linarith
    have hp01 : v (false, true) * u (false, true) ≤ 1 / 1000 :=
      (mul_le_mul hv01_bound hu01_le (hu_pos _).le (by positivity)).trans (by norm_num)
    have hp10 : v (true, false) * u (true, false) ≤ 1 / 1000 :=
      (mul_le_mul hv10_le hu10_le (hu_pos _).le (by positivity)).trans (by norm_num)
    have hp11 : v (true, true) * u (true, true) ≤ 1 / 1000 := by
      rw [← hv10_eq_hv11, hu11_eq]
      exact (mul_le_mul hv10_le hu01_le (hu_pos _).le (by positivity)).trans (by norm_num)
    linarith
  have hP0001_le : maxentropicKernel ch S (false, false) (false, true) ≤
      4 * (2 : ℝ) ^ (-(40 : ℝ)) := by
    rw [maxentropicKernel_apply, costEnumMatrix_apply_of_adj ch (show ch.graph.Adj (false, false)
      (false, true) from rfl)]
    have hnum : (2 : ℝ) ^ (-S * ch.cost (false, false) (false, true)) * u (false, true) ≤
        (2 : ℝ) ^ (-(20 : ℝ)) * (2 * (2 : ℝ) ^ (-(30 : ℝ))) := by
      rw [hc0001, show -S * 2 = -(20 : ℝ) by norm_num [S]]
      exact mul_le_mul_of_nonneg_left hu01_le (Real.rpow_pos_of_pos zero_lt_two _).le
    have hden : (2 : ℝ) ^ (-(10 : ℝ)) * (1 / 2) ≤ lam * u (false, false) :=
      mul_le_mul hlam_ge hu00_ge (by positivity) hlam_pos.le
    have hden_pos : 0 < (2 : ℝ) ^ (-(10 : ℝ)) * (1 / 2) := by positivity
    refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans ?_
    rw [two_rpow_neg_twenty_le, two_rpow_neg_thirty_le, two_rpow_neg_ten_le, two_rpow_neg_forty_le]
    norm_num
  have hrow00 : -(maxentropicKernel ch S (false, false) (false, false) *
        Real.logb 2 (maxentropicKernel ch S (false, false) (false, false)) +
      maxentropicKernel ch S (false, false) (false, true) *
        Real.logb 2 (maxentropicKernel ch S (false, false) (false, true))) ≤ 1 / 50 := by
    let p : ℝ := maxentropicKernel ch S (false, false) (false, true)
    have hp_pos : 0 < p := maxentropicKernel_pos_of_adj ch (show ch.graph.Adj (false, false)
      (false, true) from rfl)
    have hsum_row : maxentropicKernel ch S (false, false) (false, false) + p = 1 := by
      have hsum := (isStochasticMatrix_maxentropicKernel ch S).row_sum (false, false)
      simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
      have hz1 : maxentropicKernel ch S (false, false) (true, false) = 0 :=
        maxentropicKernel_eq_zero_of_not_adj ch (by simp [hadj])
      have hz2 : maxentropicKernel ch S (false, false) (true, true) = 0 :=
        maxentropicKernel_eq_zero_of_not_adj ch (by simp [hadj])
      rw [hz1, hz2] at hsum
      dsimp only [p]
      linarith
    have h00_eq : maxentropicKernel ch S (false, false) (false, false) = 1 - p := by linarith
    have hp_lt1 : p < 1 := by
      rw [two_rpow_neg_forty_le] at hP0001_le
      linarith
    have h1 := neg_mul_log_le_two_mul_sqrt hp_pos
    have h2 := neg_one_sub_mul_log_le hp_lt1
    have hsqrt_le : Real.sqrt p ≤ 1 / 10000 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [two_rpow_neg_forty_le] at hP0001_le
      linarith
    have hp_le_tiny : p ≤ 1 / 10000 := by
      rw [two_rpow_neg_forty_le] at hP0001_le; linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    have hnum_le : -((1 - p) * Real.log (1 - p) + p * Real.log p) ≤ 1 / 100 := by linarith
    rw [h00_eq, Real.logb, Real.logb]
    calc -((1 - p) * (Real.log (1 - p) / Real.log 2) + p * (Real.log p / Real.log 2))
        = -((1 - p) * Real.log (1 - p) + p * Real.log p) / Real.log 2 := by ring
      _ ≤ (1 / 100) / (1 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) hlog2
      _ = 1 / 50 := by norm_num
  have hsum_rows : maxentropicEntropyRate ch S =
      ∑ i : Bool × Bool, maxentropicDist ch S i *
        (-∑ j : Bool × Bool, maxentropicKernel ch S i j *
          Real.logb 2 (maxentropicKernel ch S i j)) := by
    rw [maxentropicEntropyRate_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∀ j : Bool × Bool, maxentropicDist ch S i * maxentropicKernel ch S i j *
        Real.logb 2 (maxentropicKernel ch S i j) =
        maxentropicDist ch S i *
          (maxentropicKernel ch S i j * Real.logb 2 (maxentropicKernel ch S i j)) :=
      fun j ↦ mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum, mul_neg]
  have hsum4 : maxentropicEntropyRate ch S =
      maxentropicDist ch S (false, false) *
          (-∑ j : Bool × Bool, maxentropicKernel ch S (false, false) j *
            Real.logb 2 (maxentropicKernel ch S (false, false) j)) +
        maxentropicDist ch S (false, true) *
          (-∑ j : Bool × Bool, maxentropicKernel ch S (false, true) j *
            Real.logb 2 (maxentropicKernel ch S (false, true) j)) +
        maxentropicDist ch S (true, false) *
          (-∑ j : Bool × Bool, maxentropicKernel ch S (true, false) j *
            Real.logb 2 (maxentropicKernel ch S (true, false) j)) +
        maxentropicDist ch S (true, true) *
          (-∑ j : Bool × Bool, maxentropicKernel ch S (true, true) j *
            Real.logb 2 (maxentropicKernel ch S (true, true) j)) := by
    rw [hsum_rows, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  have hrow_eq00 : (-∑ j : Bool × Bool, maxentropicKernel ch S (false, false) j *
        Real.logb 2 (maxentropicKernel ch S (false, false) j)) =
      -(maxentropicKernel ch S (false, false) (false, false) *
          Real.logb 2 (maxentropicKernel ch S (false, false) (false, false)) +
        maxentropicKernel ch S (false, false) (false, true) *
          Real.logb 2 (maxentropicKernel ch S (false, false) (false, true))) := by
    have hz1 : maxentropicKernel ch S (false, false) (true, false) = 0 :=
      maxentropicKernel_eq_zero_of_not_adj ch (by simp [hadj])
    have hz2 : maxentropicKernel ch S (false, false) (true, true) = 0 :=
      maxentropicKernel_eq_zero_of_not_adj ch (by simp [hadj])
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [hz1, hz2]
    ring
  have hrow_prob : ∀ i : Bool × Bool, IsProbDist (maxentropicKernel ch S i) := fun i ↦
    ⟨(isStochasticMatrix_maxentropicKernel ch S).nonneg i,
      (isStochasticMatrix_maxentropicKernel ch S).row_sum i⟩
  have h00_le1 : maxentropicDist ch S (false, false) ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ (maxentropicDist_pos ch S i).le)
      (Finset.mem_univ (false, false))).trans_eq (isProbDist_maxentropicDist ch S).sum_eq_one
  have h00_term : maxentropicDist ch S (false, false) *
      (-∑ j : Bool × Bool, maxentropicKernel ch S (false, false) j *
        Real.logb 2 (maxentropicKernel ch S (false, false) j)) ≤ 1 / 50 := by
    rw [hrow_eq00]
    have hnn : 0 ≤ -(maxentropicKernel ch S (false, false) (false, false) *
        Real.logb 2 (maxentropicKernel ch S (false, false) (false, false)) +
      maxentropicKernel ch S (false, false) (false, true) *
        Real.logb 2 (maxentropicKernel ch S (false, false) (false, true))) := by
      rw [← hrow_eq00, ← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hj : maxentropicKernel ch S (false, false) j = 0
      · rw [hj, zero_mul, neg_zero]
      · have hj_pos : 0 < maxentropicKernel ch S (false, false) j :=
          lt_of_le_of_ne ((hrow_prob _).nonneg j) (Ne.symm hj)
        have hj_le1 : maxentropicKernel ch S (false, false) j ≤ 1 :=
          (Finset.single_le_sum (fun k _ ↦ (hrow_prob _).nonneg k) (Finset.mem_univ j)).trans_eq
            (hrow_prob _).sum_eq_one
        have hlog : Real.logb 2 (maxentropicKernel ch S (false, false) j) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hj_pos.le hj_le1)
            (Real.log_pos (by norm_num)).le
        nlinarith
    exact (mul_le_mul h00_le1 hrow00 hnn zero_le_one).trans (by norm_num)
  have hb01 := row_entropy_le_logb_four (hrow_prob (false, true))
  have hb10 := row_entropy_le_logb_four (hrow_prob (true, false))
  have hb11 := row_entropy_le_logb_four (hrow_prob (true, true))
  have hm01 : maxentropicDist ch S (false, true) *
      (-∑ j : Bool × Bool, maxentropicKernel ch S (false, true) j *
        Real.logb 2 (maxentropicKernel ch S (false, true) j)) ≤
      maxentropicDist ch S (false, true) * 2 :=
    mul_le_mul_of_nonneg_left (by simpa [← Finset.sum_neg_distrib] using hb01)
      (maxentropicDist_pos ch S _).le
  have hm10 : maxentropicDist ch S (true, false) *
      (-∑ j : Bool × Bool, maxentropicKernel ch S (true, false) j *
        Real.logb 2 (maxentropicKernel ch S (true, false) j)) ≤
      maxentropicDist ch S (true, false) * 2 :=
    mul_le_mul_of_nonneg_left (by simpa [← Finset.sum_neg_distrib] using hb10)
      (maxentropicDist_pos ch S _).le
  have hm11 : maxentropicDist ch S (true, true) *
      (-∑ j : Bool × Bool, maxentropicKernel ch S (true, true) j *
        Real.logb 2 (maxentropicKernel ch S (true, true) j)) ≤
      maxentropicDist ch S (true, true) * 2 :=
    mul_le_mul_of_nonneg_left (by simpa [← Finset.sum_neg_distrib] using hb11)
      (maxentropicDist_pos ch S _).le
  linarith [hsum4]

/-- **Case-1 counterexample to literal Theorem 8 (`state::thm::equivalence_type1`,
`paper.tex:845-861`)**: on `flashMemoryChannel` (`NoCostZeroCycle`, `IsCostDiverse`, `1 < λ(0)`)
with `uniformSource Bool` (`H₂(Bool) = 1`), taking `S = 10` and `f = 1 / H(10) > 10`, for every
`δ > 0` there exists a generalized Varn code `φ` whose fixed `S⋆`-modified total cost satisfies
`T_{w'⋆}(φ) - H₂(Bool) < δ`, yet `|f' - f| ≥ 1` (since `f' < 8 < 10 < f`). -/
theorem equivalence_type1_literal_counterexample :
    let ch := flashMemoryChannel
    let src := uniformSource Bool
    let SStar := type2ExpStar ch
    let PStar := maxentropicKernel ch SStar
    let hP_stoch := isStochasticMatrix_maxentropicKernel ch SStar
    let hP_supp := fun _ _ ↦ maxentropicKernel_pos_iff_adj ch (S := SStar)
    let f : ℝ := InformationTheory.pmfEntropyBase 2 src.pmf / maxentropicEntropyRate ch 10
    NoCostZeroCycle ch ∧ IsCostDiverse ch ∧ 1 < perronRootS ch 0 ∧
      0 < (10 : ℝ) ∧ 0 < f ∧
      maxentropicEntropyRate ch 10 = InformationTheory.pmfEntropyBase 2 src.pmf / f ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (φ : FSCode ch Bool q) (hVG : IsClosedIrredStateSet φ Finset.univ),
          1 ≤ q ∧
          codeTotalCost (modifiedCostChannel ch PStar hP_stoch hP_supp) φ src hVG -
            InformationTheory.pmfEntropyBase 2 src.pmf < δ ∧
          ¬ (|expansionFactor φ src hVG - f| < 1) := by
  intro ch src SStar PStar hP_stoch hP_supp f
  have hlt := flashMemoryChannel_type2_witness.1
  have hH10_pos : 0 < maxentropicEntropyRate ch 10 :=
    maxentropicEntropyRate_pos_of_one_lt_perronRootS_zero ch hlt 10
  have hH10_lt : maxentropicEntropyRate ch 10 < 1 / 10 :=
    maxentropicEntropyRate_ten_flashMemoryChannel_lt
  have hHX1 : InformationTheory.pmfEntropyBase 2 src.pmf = 1 := by
    dsimp only [src]
    rw [pmfEntropyBase_uniformSource]
    simp
  have hf_gt : (10 : ℝ) < f := by
    dsimp only [f]; rw [hHX1]
    exact (lt_div_iff₀ hH10_pos).mpr (by linarith)
  have hf_pos : 0 < f := by positivity
  have hf_eq : maxentropicEntropyRate ch 10 = InformationTheory.pmfEntropyBase 2 src.pmf / f := by
    dsimp only [f]; rw [hHX1]; field_simp [hH10_pos.ne']
  refine ⟨flashMemoryChannel_noCostZeroCycle, flashMemoryChannel_isCostDiverse, hlt,
    by norm_num, hf_pos, hf_eq, fun δ hδ ↦ ?_⟩
  have hlim := (flashMemoryChannel_completeExtend_bool_witness (false, false)).1
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ' hδ'
  let q : ℕ := max N 2
  have hq2 : 2 ≤ q := le_max_right N 2
  have hq1 : 1 ≤ q := by omega
  have hcard : Fintype.card (Bool × Bool) ≤ (Fintype.card Bool) ^ q := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact (by decide : 2 * 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (n := 2) (by norm_num) hq2)
  let φ := completeExtendFSCode (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q (false, false))
    hcard
  let hVG := isClosedIrredStateSet_completeExtendFSCode
    (generalizedVarnCode ch hP_stoch hP_supp hlt Bool q (false, false)) hcard
  have hdist := hN q (le_max_left N 2)
  simp only [hq2, ↓reduceDIte, Real.dist_eq] at hdist
  have hmod_lt : codeTotalCost (modifiedCostChannel ch PStar hP_stoch hP_supp) φ src hVG -
      InformationTheory.pmfEntropyBase 2 src.pmf < δ' := by
    rw [hHX1]
    exact (abs_lt.mp hdist).2
  have hmod_lt_δ : codeTotalCost (modifiedCostChannel ch PStar hP_stoch hP_supp) φ src hVG -
      InformationTheory.pmfEntropyBase 2 src.pmf < δ := hmod_lt.trans_le (min_le_left _ _)
  have hmod_lt_2 : codeTotalCost (modifiedCostChannel ch PStar hP_stoch hP_supp) φ src hVG < 2 := by
    have h1 : δ' ≤ 1 := min_le_right _ _
    rw [hHX1] at hmod_lt
    linarith
  have hA_ge1 : 1 ≤ asymptoticAvgCost φ src hVG := by
    rw [asymptoticAvgCost_def, edgeFlowAvgCost_eq_sum_prod]
    have hflow := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
    calc (1 : ℝ) = ∑ e : (Bool × Bool) × (Bool × Bool), asymptoticEdgeProb φ src hVG e :=
          hflow.isProbDist.sum_eq_one.symm
      _ ≤ ∑ e : (Bool × Bool) × (Bool × Bool),
            asymptoticEdgeProb φ src hVG e * ch.cost e.1 e.2 := by
          refine Finset.sum_le_sum fun ⟨a, b⟩ _ ↦ ?_
          by_cases hadj : ch.graph.Adj a b
          · exact le_mul_of_one_le_right (hflow.isProbDist.nonneg (a, b))
              (one_le_flashCost_of_adj hadj)
          · rw [hflow.eq_zero_of_not_adj hadj, zero_mul]
  have hbridge := codeTotalCost_modifiedCostChannel_type2ExpStar ch
    flashMemoryChannel_noCostZeroCycle hlt φ src hVG
  rw [codeTotalCost_eq_totalCost, totalCost_def] at hbridge
  have hS_ge : (1 / 4 : ℝ) ≤ SStar := one_fourth_le_type2ExpStar_flashMemoryChannel
  have hf'_pos : 0 < expansionFactor φ src hVG := expansionFactor_pos φ src hVG hq1
  have hf'_lt8 : expansionFactor φ src hVG < 8 := by
    have h1 : (1 / 4 : ℝ) * expansionFactor φ src hVG ≤
        SStar * (expansionFactor φ src hVG * asymptoticAvgCost φ src hVG) := by
      have h2 : expansionFactor φ src hVG ≤
          expansionFactor φ src hVG * asymptoticAvgCost φ src hVG :=
        le_mul_of_one_le_right hf'_pos.le hA_ge1
      have h3 : (1 / 4 : ℝ) * expansionFactor φ src hVG ≤ SStar * expansionFactor φ src hVG :=
        mul_le_mul_of_nonneg_right hS_ge hf'_pos.le
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    linarith
  refine ⟨q, φ, hVG, hq1, hmod_lt_δ, fun habs ↦ ?_⟩
  linarith [(abs_lt.mp habs).1]

/-- **Theorem 8 (`state::thm::equivalence_type1`, `paper.tex:845-861`), sharp repaired form**:
using the `S`-dependent modified cost channel
`w'_S = modifiedCostChannel ch (maxentropicKernel ch S)`
at `0 ≤ S`, `0 < f` with `H(S) = H₂(X) / f`, for any `γ, η > 0` there exists `δ > 0` (independent
of the block length `q` and code `φ`) such that `T_{w'_S}(φ) - H₂(X) < δ` implies both
`|A(φ) - W(S)| < γ` and `|f' - f| < η`. -/
theorem equivalence_type1 [Nonempty V] (ch : CostlyChannel V) {X : Type*} [Fintype X]
    (src : IIDSource X) (hHX : 0 < InformationTheory.pmfEntropyBase 2 src.pmf)
    {S f : ℝ} (_hS : 0 ≤ S) (hf : 0 < f)
    (hH : maxentropicEntropyRate ch S = InformationTheory.pmfEntropyBase 2 src.pmf / f)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℕ} (φ : FSCode ch X q) {VG : Finset V}
      (hVG : IsClosedIrredStateSet φ VG), 1 ≤ q →
      codeTotalCost (modifiedCostChannel ch (maxentropicKernel ch S)
          (isStochasticMatrix_maxentropicKernel ch S)
          (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) φ src hVG -
        InformationTheory.pmfEntropyBase 2 src.pmf < δ →
      |asymptoticAvgCost φ src hVG - maxentropicAvgCost ch S| < γ ∧
        |expansionFactor φ src hVG - f| < η := by
  have hHS_pos : 0 < maxentropicEntropyRate ch S := by rw [hH]; exact div_pos hHX hf
  have hlam0_pos : 0 < Real.logb 2 (perronRootS ch 0) := by
    have h0 := edgeFlowEntropyRate_le_logb_perronRootS_zero ch
      (isStationaryEdgeFlow_maxentropicEdgeDist ch S)
    rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate] at h0
    linarith
  let f_min : ℝ := InformationTheory.pmfEntropyBase 2 src.pmf / Real.logb 2 (perronRootS ch 0)
  have hf_min_pos : 0 < f_min := div_pos hHX hlam0_pos
  let εH : ℝ := min (maxentropicEntropyRate ch S / 2)
    (η * (maxentropicEntropyRate ch S) ^ 2 / (4 * InformationTheory.pmfEntropyBase 2 src.pmf))
  have hεH_pos : 0 < εH :=
    lt_min (div_pos hHS_pos zero_lt_two)
      (div_pos (mul_pos hη (sq_pos_of_pos hHS_pos)) (by positivity))
  obtain ⟨δ₀, hδ₀_pos, hstab⟩ := exists_delta_condKL_lt ch S hγ hεH_pos
  let δ : ℝ := min (f_min * δ₀) (η * maxentropicEntropyRate ch S / 4)
  have hδ_pos : 0 < δ := lt_min (mul_pos hf_min_pos hδ₀_pos) (by positivity)
  refine ⟨δ, hδ_pos, fun {q} φ {VG} hVG hq hmod ↦ ?_⟩
  let P_e := asymptoticEdgeProb φ src hVG
  let f' := expansionFactor φ src hVG
  have hflow : IsStationaryEdgeFlow ch P_e := isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG
  have hf'_pos : 0 < f' := expansionFactor_pos φ src hVG hq
  have hfeas : InformationTheory.pmfEntropyBase 2 src.pmf / f' ≤ edgeFlowEntropyRate P_e :=
    shaping_feasibility_entropy_bound φ src hVG hq
  have hcap : edgeFlowEntropyRate P_e ≤ Real.logb 2 (perronRootS ch 0) :=
    edgeFlowEntropyRate_le_logb_perronRootS_zero ch hflow
  have hf'_ge : f_min ≤ f' := by
    dsimp only [f_min]
    rw [div_le_iff₀ hlam0_pos, ← div_le_iff₀' hf'_pos]
    exact hfeas.trans hcap
  have hbridge : codeTotalCost (modifiedCostChannel ch (maxentropicKernel ch S)
      (isStochasticMatrix_maxentropicKernel ch S)
      (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) φ src hVG =
      f' * (S * edgeFlowAvgCost ch P_e + Real.logb 2 (perronRootS ch S)) := by
    rw [codeTotalCost_eq_expansionFactor_mul_edgeFlowAvgCost, ← asymptoticEdgeProb_def,
      edgeFlowAvgCost_modifiedCostChannel_maxentropic ch S hflow]
  have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hflow S
  rw [hbridge, ← hid] at hmod
  have hsplit : f' * edgeFlowCondKL P_e (maxentropicKernel ch S) +
      (f' * edgeFlowEntropyRate P_e - InformationTheory.pmfEntropyBase 2 src.pmf) < δ := by
    linarith
  have hkl_nn : 0 ≤ edgeFlowCondKL P_e (maxentropicKernel ch S) :=
    edgeFlowCondKL_maxentropicKernel_nonneg ch hflow S
  have hent_nn : 0 ≤ f' * edgeFlowEntropyRate P_e - InformationTheory.pmfEntropyBase 2 src.pmf := by
    have hmul := (div_le_iff₀' hf'_pos).mp hfeas
    linarith
  have hkl_prod_lt : f' * edgeFlowCondKL P_e (maxentropicKernel ch S) < f_min * δ₀ := by
    have h1 := hsplit.trans_le (min_le_left _ _)
    linarith
  have hkl_lt : edgeFlowCondKL P_e (maxentropicKernel ch S) < δ₀ := by
    have hle : f_min * edgeFlowCondKL P_e (maxentropicKernel ch S) ≤
        f' * edgeFlowCondKL P_e (maxentropicKernel ch S) :=
      mul_le_mul_of_nonneg_right hf'_ge hkl_nn
    exact lt_of_mul_lt_mul_left (hle.trans_lt hkl_prod_lt) hf_min_pos.le
  obtain ⟨hW_abs, hH_abs⟩ := hstab hflow hkl_lt
  have hH'_ge : maxentropicEntropyRate ch S / 2 ≤ edgeFlowEntropyRate P_e := by
    have h1 := (abs_lt.mp hH_abs).1
    have h2 : εH ≤ maxentropicEntropyRate ch S / 2 := min_le_left _ _
    linarith
  have hH'_pos : 0 < edgeFlowEntropyRate P_e := by linarith
  have hf_eq' : f = InformationTheory.pmfEntropyBase 2 src.pmf / maxentropicEntropyRate ch S := by
    rw [hH]; field_simp [hHS_pos.ne']
  have hdiff_eq : f' - f =
      (f' * edgeFlowEntropyRate P_e - InformationTheory.pmfEntropyBase 2 src.pmf) /
          edgeFlowEntropyRate P_e +
        InformationTheory.pmfEntropyBase 2 src.pmf *
          (maxentropicEntropyRate ch S - edgeFlowEntropyRate P_e) /
          (edgeFlowEntropyRate P_e * maxentropicEntropyRate ch S) := by
    rw [hf_eq']
    field_simp [hH'_pos.ne', hHS_pos.ne']
    ring
  have hterm1 : |f' * edgeFlowEntropyRate P_e - InformationTheory.pmfEntropyBase 2 src.pmf| /
      edgeFlowEntropyRate P_e < η / 2 := by
    rw [abs_of_nonneg hent_nn, div_lt_iff₀ hH'_pos]
    have h1 : f' * edgeFlowEntropyRate P_e - InformationTheory.pmfEntropyBase 2 src.pmf <
        η * maxentropicEntropyRate ch S / 4 := by
      have hmul_nn : 0 ≤ f' * edgeFlowCondKL P_e (maxentropicKernel ch S) :=
        mul_nonneg hf'_pos.le hkl_nn
      exact (by linarith : f' * edgeFlowEntropyRate P_e -
        InformationTheory.pmfEntropyBase 2 src.pmf < δ).trans_le (min_le_right _ _)
    nlinarith
  have hterm2 : InformationTheory.pmfEntropyBase 2 src.pmf *
      |maxentropicEntropyRate ch S - edgeFlowEntropyRate P_e| /
      (edgeFlowEntropyRate P_e * maxentropicEntropyRate ch S) < η / 2 := by
    rw [div_lt_iff₀ (mul_pos hH'_pos hHS_pos), abs_sub_comm]
    have h2 : εH ≤ η * (maxentropicEntropyRate ch S) ^ 2 /
        (4 * InformationTheory.pmfEntropyBase 2 src.pmf) := min_le_right _ _
    have hlt_eps : |edgeFlowEntropyRate P_e - maxentropicEntropyRate ch S| <
        η * (maxentropicEntropyRate ch S) ^ 2 / (4 * InformationTheory.pmfEntropyBase 2 src.pmf) :=
      hH_abs.trans_le h2
    have hmul_lt : InformationTheory.pmfEntropyBase 2 src.pmf *
        |edgeFlowEntropyRate P_e - maxentropicEntropyRate ch S| <
        η * (maxentropicEntropyRate ch S) ^ 2 / 4 := by
      have hm := mul_lt_mul_of_pos_left hlt_eps hHX
      have hsimp : InformationTheory.pmfEntropyBase 2 src.pmf *
          (η * (maxentropicEntropyRate ch S) ^ 2 /
            (4 * InformationTheory.pmfEntropyBase 2 src.pmf)) =
          η * (maxentropicEntropyRate ch S) ^ 2 / 4 := by
        field_simp [hHX.ne']
      linarith
    have hden_ge : (maxentropicEntropyRate ch S) ^ 2 / 2 ≤
        edgeFlowEntropyRate P_e * maxentropicEntropyRate ch S := by
      nlinarith
    nlinarith
  have hf_abs : |f' - f| < η := by
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_div, abs_of_pos hH'_pos, abs_div, abs_mul, abs_of_pos hHX,
      abs_of_pos (mul_pos hH'_pos hHS_pos)]
    linarith
  refine ⟨?_, hf_abs⟩
  rw [asymptoticAvgCost_def]
  exact hW_abs

/-- **Theorem 8 (`state::thm::equivalence_type1`, `0 < S` display)**: specializes
`equivalence_type1` to `0 < S` so `W(S)` appears explicitly as `H₂(X) / (S * f) - log₂ λ(S) / S`
(`paper.tex:856`). -/
theorem equivalence_type1_pos [Nonempty V] (ch : CostlyChannel V) {X : Type*} [Fintype X]
    (src : IIDSource X) (hHX : 0 < InformationTheory.pmfEntropyBase 2 src.pmf)
    {S f : ℝ} (hS : 0 < S) (hf : 0 < f)
    (hH : maxentropicEntropyRate ch S = InformationTheory.pmfEntropyBase 2 src.pmf / f)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℕ} (φ : FSCode ch X q) {VG : Finset V}
      (hVG : IsClosedIrredStateSet φ VG), 1 ≤ q →
      codeTotalCost (modifiedCostChannel ch (maxentropicKernel ch S)
          (isStochasticMatrix_maxentropicKernel ch S)
          (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) φ src hVG -
        InformationTheory.pmfEntropyBase 2 src.pmf < δ →
      |asymptoticAvgCost φ src hVG - (InformationTheory.pmfEntropyBase 2 src.pmf / (S * f) -
          Real.logb 2 (perronRootS ch S) / S)| < γ ∧
        |expansionFactor φ src hVG - f| < η := by
  have hW : maxentropicAvgCost ch S =
      InformationTheory.pmfEntropyBase 2 src.pmf / (S * f) -
        Real.logb 2 (perronRootS ch S) / S := by
    rw [maxentropicAvgCost_eq_sub_logb_div ch hS.ne' hH, div_div, mul_comm f S]
  simpa only [← hW] using equivalence_type1 ch src hHX hS.le hf hH hγ hη

end Type1EquivalenceCounterexampleAndRepair

section Type1ToType2EquivalenceTheorem9

variable {V : Type*} [Fintype V]

/-- **Theorem 9 (`state::thm::equivalence_type1to2`, `paper.tex:863-878`)**:
on a channel with no cost-0 cycle (`1 < λ(0)`), for any `γ > 0`, there exist `δ, η > 0` such that
any `FSCode` (`1 ≤ q`) satisfying `A(φ) - A_min(f') < δ` and `|f' - f⋆| < η` satisfies
`T(φ) - H₂(X) / S⋆ < γ` (valid for both cost-uniform and cost-diverse channels). -/
theorem equivalence_type1to2 [Nonempty V] (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    (hlt : 1 < perronRootS ch 0) {X : Type*} [Fintype X] (src : IIDSource X)
    {γ : ℝ} (hγ : 0 < γ) :
    let SStar := type2ExpStar ch
    let fStar := InformationTheory.pmfEntropyBase 2 src.pmf / maxentropicEntropyRate ch SStar
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ {q : ℕ} (φ : FSCode ch X q) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG),
        1 ≤ q →
        asymptoticAvgCost φ src hVG -
          type1MinAvgCostOpt ch (InformationTheory.pmfEntropyBase 2 src.pmf /
            expansionFactor φ src hVG) < δ →
        |expansionFactor φ src hVG - fStar| < η →
        totalCost φ src hVG - InformationTheory.pmfEntropyBase 2 src.pmf / SStar < γ := by
  classical
  intro SStar fStar
  have hS_pos : 0 < SStar := type2ExpStar_pos ch hno hlt
  have hHS_pos : 0 < maxentropicEntropyRate ch SStar :=
    maxentropicEntropyRate_type2ExpStar_pos ch hno hlt
  have hWS_pos : 0 < maxentropicAvgCost ch SStar :=
    maxentropicAvgCost_pos_of_noCostZeroCycle ch hno SStar
  have hH_star_eq : maxentropicEntropyRate ch SStar = SStar * maxentropicAvgCost ch SStar := by
    rw [maxentropicEntropyRate_eq ch SStar, perronRootS_type2ExpStar_eq_one ch hno hlt,
      Real.logb_one, zero_add]
  by_cases hunif : IsCostUniform ch
  · obtain ⟨α, _, hflow_eq, hcode_eq⟩ := type1_shaping_costUniform ch hunif
    have hWS_eq : maxentropicAvgCost ch SStar = -α := by
      rw [maxentropicAvgCost_eq_edgeFlowAvgCost]
      exact hflow_eq _ (isStationaryEdgeFlow_maxentropicEdgeDist ch SStar)
    have hHX_nn : 0 ≤ InformationTheory.pmfEntropyBase 2 src.pmf :=
      InformationTheory.pmfEntropyBase_nonneg 2 src.pmf
    have hT_eq : InformationTheory.pmfEntropyBase 2 src.pmf / SStar = fStar * (-α) := by
      have hα_ne : α ≠ 0 := by linarith
      dsimp only [fStar]
      rw [hH_star_eq, hWS_eq]
      field_simp [hS_pos.ne', hα_ne]
    refine ⟨1, zero_lt_one, γ / (maxentropicAvgCost ch SStar + 1), by positivity,
      fun {q} φ {VG} hVG _ _ hf_abs ↦ ?_⟩
    rw [totalCost_def, hcode_eq φ src hVG, hT_eq, ← sub_mul]
    have h1 : |expansionFactor φ src hVG - fStar| < γ / (maxentropicAvgCost ch SStar + 1) := hf_abs
    have h2 : expansionFactor φ src hVG - fStar < γ / (maxentropicAvgCost ch SStar + 1) :=
      (abs_lt.mp h1).2
    have hα_pos : 0 < -α := hWS_eq ▸ hWS_pos
    calc (expansionFactor φ src hVG - fStar) * (-α)
        < (γ / (maxentropicAvgCost ch SStar + 1)) * (-α) :=
          mul_lt_mul_of_pos_right h2 hα_pos
      _ = γ * ((-α) / (maxentropicAvgCost ch SStar + 1)) := by ring
      _ < γ * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hγ
          rw [div_lt_one (by positivity), hWS_eq]
          linarith
      _ = γ := mul_one γ
  · have hdiv : IsCostDiverse ch := (isCostDiverse_iff_not_isCostUniform ch).mpr hunif
    rcases eq_or_lt_of_le (InformationTheory.pmfEntropyBase_nonneg 2 src.pmf) with hHX0 | hHX_pos
    · have hfStar0 : fStar = 0 := by simp [fStar, ← hHX0]
      let η : ℝ := γ / (2 * (maxentropicAvgCost ch SStar + 1))
      refine ⟨1, zero_lt_one, η, by positivity, fun {q} φ {VG} hVG _ hA_lt hf_abs ↦ ?_⟩
      rw [← hHX0, zero_div, sub_zero]
      rw [hfStar0, sub_zero, abs_of_pos (expansionFactor_pos φ src hVG (by omega))] at hf_abs
      have hA_min_le : type1MinAvgCostOpt ch (0 / expansionFactor φ src hVG) ≤
          maxentropicAvgCost ch SStar := by
        rw [zero_div, type1MinAvgCostOpt_def]
        refine csInf_le ⟨0, by rintro _ ⟨P_e, hP, _, rfl⟩; exact hP.avgCost_nonneg⟩
          ⟨maxentropicEdgeDist ch SStar, isStationaryEdgeFlow_maxentropicEdgeDist ch SStar,
            edgeFlowEntropyRate_nonneg fun _ _ ↦ maxentropicEdgeDist_nonneg ch SStar _,
            (maxentropicAvgCost_eq_edgeFlowAvgCost ch SStar).symm⟩
      rw [← hHX0] at hA_lt
      have hA_lt' : asymptoticAvgCost φ src hVG < maxentropicAvgCost ch SStar + 1 := by linarith
      have hA_nn : 0 ≤ asymptoticAvgCost φ src hVG := by
        rw [asymptoticAvgCost_def]
        exact (isStationaryEdgeFlow_asymptoticEdgeProb φ src hVG).avgCost_nonneg
      rw [totalCost_def]
      calc expansionFactor φ src hVG * asymptoticAvgCost φ src hVG
          ≤ η * (maxentropicAvgCost ch SStar + 1) :=
            mul_le_mul hf_abs.le hA_lt'.le hA_nn (by positivity)
        _ = γ / 2 := by dsimp only [η]; field_simp
        _ < γ := by linarith
    · have hfStar_pos : 0 < fStar := div_pos hHX_pos hHS_pos
      have hfStar_W : InformationTheory.pmfEntropyBase 2 src.pmf / SStar =
          fStar * maxentropicAvgCost ch SStar := by
        dsimp only [fStar]
        rw [hH_star_eq]
        field_simp [hS_pos.ne', hWS_pos.ne']
      let δ : ℝ := γ / (4 * (fStar + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨εS, hεS_pos, hW_cont⟩ := Metric.continuousAt_iff.mp
        ((continuous_maxentropicAvgCost ch).continuousAt (x := SStar)) δ hδ_pos
      let εS' : ℝ := min (εS / 2) (SStar / 2)
      have hεS'_pos : 0 < εS' := lt_min (div_pos hεS_pos zero_lt_two) (div_pos hS_pos zero_lt_two)
      let S_lo : ℝ := SStar - εS'
      let S_hi : ℝ := SStar + εS'
      have hS_lo_pos : 0 < S_lo := by
        dsimp only [S_lo]; linarith [min_le_right (εS / 2) (SStar / 2)]
      have hlo_lt_star : S_lo < SStar := by dsimp only [S_lo]; linarith
      have hstar_lt_hi : SStar < S_hi := by dsimp only [S_hi]; linarith
      have hH_hi_lt : maxentropicEntropyRate ch S_hi < maxentropicEntropyRate ch SStar :=
        strictAntiOn_maxentropicEntropyRate_of_isCostDiverse ch hdiv hS_pos.le
          (by linarith : 0 ≤ S_hi) hstar_lt_hi
      have hH_star_lt : maxentropicEntropyRate ch SStar < maxentropicEntropyRate ch S_lo :=
        strictAntiOn_maxentropicEntropyRate_of_isCostDiverse ch hdiv hS_lo_pos.le hS_pos.le
          hlo_lt_star
      let μH : ℝ := min (maxentropicEntropyRate ch SStar - maxentropicEntropyRate ch S_hi)
        (maxentropicEntropyRate ch S_lo - maxentropicEntropyRate ch SStar)
      have hμH_pos : 0 < μH := lt_min (sub_pos.mpr hH_hi_lt) (sub_pos.mpr hH_star_lt)
      have hcont_rate : ContinuousAt (fun f : ℝ ↦ InformationTheory.pmfEntropyBase 2 src.pmf / f)
          fStar :=
        continuousAt_const.div continuousAt_id hfStar_pos.ne'
      obtain ⟨η₁, hη₁_pos, hη₁_spec⟩ := Metric.continuousAt_iff.mp hcont_rate μH hμH_pos
      let η : ℝ := min (min η₁ (fStar / 2)) (min 1 (γ / (4 * (maxentropicAvgCost ch SStar + 1))))
      have hη_pos : 0 < η := lt_min (lt_min hη₁_pos (div_pos hfStar_pos zero_lt_two))
        (lt_min zero_lt_one (by positivity))
      refine ⟨δ, hδ_pos, η, hη_pos, fun {q} φ {VG} hVG hq hA_lt hf_abs ↦ ?_⟩
      let f' := expansionFactor φ src hVG
      have hf'_pos : 0 < f' := expansionFactor_pos φ src hVG hq
      have hf'_lt1 : f' < fStar + 1 := by
        have h1 : f' - fStar < η := (abs_lt.mp hf_abs).2
        have h2 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hrate_dist : |InformationTheory.pmfEntropyBase 2 src.pmf / f' -
          maxentropicEntropyRate ch SStar| < μH := by
        have h1 : dist f' fStar < η₁ := by
          rw [Real.dist_eq]
          exact hf_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hη₁_spec h1
        rw [Real.dist_eq] at h2
        have hstar_rate : InformationTheory.pmfEntropyBase 2 src.pmf / fStar =
            maxentropicEntropyRate ch SStar := by
          dsimp only [fStar]
          field_simp [hHX_pos.ne', hHS_pos.ne']
        rwa [hstar_rate] at h2
      have hrate_mem : InformationTheory.pmfEntropyBase 2 src.pmf / f' ∈
          Set.Icc (maxentropicEntropyRate ch S_hi) (maxentropicEntropyRate ch S_lo) := by
        have hlt := abs_lt.mp hrate_dist
        have hm1 : μH ≤ maxentropicEntropyRate ch SStar - maxentropicEntropyRate ch S_hi :=
          min_le_left _ _
        have hm2 : μH ≤ maxentropicEntropyRate ch S_lo - maxentropicEntropyRate ch SStar :=
          min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hivt := intermediate_value_Icc' (show S_lo ≤ S_hi by linarith)
        (continuous_maxentropicEntropyRate ch).continuousOn
      obtain ⟨S', hS'_mem, hS'_eq⟩ := hivt hrate_mem
      have hS'_nn : 0 ≤ S' := hS_lo_pos.le.trans hS'_mem.1
      have hS'_dist : dist S' SStar < εS := by
        rw [Real.dist_eq, abs_lt]
        have h1 : εS' ≤ εS / 2 := min_le_left _ _
        dsimp only [S_lo, S_hi] at hS'_mem
        exact ⟨by linarith [hS'_mem.1], by linarith [hS'_mem.2]⟩
      have hW_diff : |maxentropicAvgCost ch S' - maxentropicAvgCost ch SStar| < δ := by
        simpa only [Real.dist_eq] using hW_cont hS'_dist
      have hA_min_eq : type1MinAvgCostOpt ch
          (InformationTheory.pmfEntropyBase 2 src.pmf / f') = maxentropicAvgCost ch S' := by
        rw [← hS'_eq]
        exact type1MinAvgCostOpt_eq_maxentropicAvgCost ch hS'_nn
      rw [hA_min_eq] at hA_lt
      have hf_sub_lt : (f' - fStar) * maxentropicAvgCost ch SStar < γ / 4 := by
        have h1 : f' - fStar < γ / (4 * (maxentropicAvgCost ch SStar + 1)) :=
          (abs_lt.mp hf_abs).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hW1_ne : maxentropicAvgCost ch SStar + 1 ≠ 0 := by positivity
        calc (f' - fStar) * maxentropicAvgCost ch SStar
            < (γ / (4 * (maxentropicAvgCost ch SStar + 1))) * maxentropicAvgCost ch SStar :=
              mul_lt_mul_of_pos_right h1 hWS_pos
          _ = (γ / 4) * (maxentropicAvgCost ch SStar / (maxentropicAvgCost ch SStar + 1)) := by
              field_simp [hW1_ne]
          _ < (γ / 4) * 1 := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              rw [div_lt_one (by positivity)]; linarith
          _ = γ / 4 := mul_one _
      have hterm_A : f' * (asymptoticAvgCost φ src hVG - maxentropicAvgCost ch S') < γ / 4 := by
        calc f' * (asymptoticAvgCost φ src hVG - maxentropicAvgCost ch S')
            < f' * δ := mul_lt_mul_of_pos_left hA_lt hf'_pos
          _ < (fStar + 1) * δ := mul_lt_mul_of_pos_right hf'_lt1 hδ_pos
          _ = γ / 4 := by dsimp only [δ]; field_simp
      have hterm_W : f' * (maxentropicAvgCost ch S' - maxentropicAvgCost ch SStar) < γ / 4 := by
        have hW' := (abs_lt.mp hW_diff).2
        calc f' * (maxentropicAvgCost ch S' - maxentropicAvgCost ch SStar)
            < f' * δ := mul_lt_mul_of_pos_left hW' hf'_pos
          _ < (fStar + 1) * δ := mul_lt_mul_of_pos_right hf'_lt1 hδ_pos
          _ = γ / 4 := by dsimp only [δ]; field_simp
      rw [totalCost_def, hfStar_W]
      have hid_sum : f' * asymptoticAvgCost φ src hVG - fStar * maxentropicAvgCost ch SStar =
          f' * (asymptoticAvgCost φ src hVG - maxentropicAvgCost ch S') +
            f' * (maxentropicAvgCost ch S' - maxentropicAvgCost ch SStar) +
            (f' - fStar) * maxentropicAvgCost ch SStar := by ring
      linarith

/-- Non-vacuity witness on `flashMemoryChannel` showing that the joint hypotheses of Lemma 7
(`equivalence_type2`), repaired Theorem 8 (`equivalence_type1`), and Theorem 9
(`equivalence_type1to2`) are inhabited at `S⋆ = type2ExpStar flashMemoryChannel` and `uniformSource
Bool`. -/
theorem flashMemoryChannel_equivalence_witness :
    let ch := flashMemoryChannel
    let src := uniformSource Bool
    let SStar := type2ExpStar ch
    let fStar := InformationTheory.pmfEntropyBase 2 src.pmf / maxentropicEntropyRate ch SStar
    NoCostZeroCycle ch ∧ 1 < perronRootS ch 0 ∧
      0 < InformationTheory.pmfEntropyBase 2 src.pmf ∧ 0 ≤ SStar ∧ 0 < fStar ∧
      maxentropicEntropyRate ch SStar = InformationTheory.pmfEntropyBase 2 src.pmf / fStar := by
  intro ch src SStar fStar
  have h1 := flashMemoryChannel_type2_witness.1
  have hS_pos : 0 < SStar := type2ExpStar_pos ch flashMemoryChannel_noCostZeroCycle h1
  have hHS_pos : 0 < maxentropicEntropyRate ch SStar :=
    maxentropicEntropyRate_type2ExpStar_pos ch flashMemoryChannel_noCostZeroCycle h1
  have hHX1 : InformationTheory.pmfEntropyBase 2 src.pmf = 1 := by
    dsimp only [src]
    rw [pmfEntropyBase_uniformSource]
    simp
  have hf_pos : 0 < fStar := by dsimp only [fStar]; rw [hHX1]; positivity
  refine ⟨flashMemoryChannel_noCostZeroCycle, h1, by linarith, hS_pos.le, hf_pos, ?_⟩
  dsimp only [fStar]
  field_simp [hHS_pos.ne']

end Type1ToType2EquivalenceTheorem9

end Papers.arxiv_2205_03731

end
