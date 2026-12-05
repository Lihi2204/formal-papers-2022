module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Jana, Partha Sarathi Mandal,
   "Approximation Algorithms for Drone Delivery Packing Problem", arXiv:2208.14304,
   https://arxiv.org/abs/2208.14304. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14304.ColouringApprox
public import Papers.arxiv_2208_14304.Defs
public import Papers.arxiv_2208_14304.GreedyApprox
public import Papers.arxiv_2208_14304.Hardness
public import Papers.arxiv_2208_14304.IntervalColouring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Concrete Witnesses for `arXiv:2208.14304`

This module constructs concrete, non-degenerate intended-domain witnesses certifying joint
non-vacuity of all definitions and headline theorems in `Papers.arxiv_2208_14304`:

* `sampleDDP : DDPInstance 4 ℕ ℝ`: a `4`-delivery real-cost DDP instance (`B = 10`, intervals
  `[0, 4], [2, 6], [5, 8], [7, 10]`, costs `6, 4, 4, 6`) whose interval graph is the path `P_4`
  with `Δ = 2`, `n_e = 3`, `ω = 2 < Δ + 1`, and `OPT = 2`.
* `sampleSchedule`: explicit optimal `2`-drone all-used schedule `({0, 2}, {1, 3})`, plus an
  explicit optimal binary ILP witness (`ilpObjective = 2`).
* `sampleBPYes` and `sampleBPNo`: non-degenerate positive and negative witnesses for
  `BinPackingDecision` and `DDPDecision` under the `bpToDDP` reduction (certifying that neither
  decision language is trivial).

## Main definitions

* `Papers.arxiv_2208_14304.sampleDDP`: concrete `4`-delivery DDP instance.
* `Papers.arxiv_2208_14304.sampleSchedule`: optimal `2`-drone schedule for `sampleDDP`.
* `Papers.arxiv_2208_14304.sampleBPYes`, `sampleBPNo`: positive and negative `BPInstance`s.

## Main results

* `Papers.arxiv_2208_14304.sampleDDP_params`: `ω = 2`, `Δ = 2`, `n_e = 3`, `OPT = 2`.
* `Papers.arxiv_2208_14304.sampleDDP_algorithms_witness`: joint instantiation of Theorems 2 and 3,
  Lemmas 1–4, interval-graph perfection, ILP equivalence, and 3-approximation on `sampleDDP`.
* `Papers.arxiv_2208_14304.sampleBP_decision_witnesses`: positive and negative decision witnesses
  for `BinPackingDecision` and `DDPDecision`.
-/

public section

namespace Papers.arxiv_2208_14304

open Cslib.Algorithms.Lean.BinPacking

/-- Concrete `4`-delivery DDP instance with budget `B = 10`, intervals
`[0, 4], [2, 6], [5, 8], [7, 10]`, and costs `6, 4, 4, 6` (interval graph `P_4`). -/
def sampleDDP : DDPInstance 4 ℕ ℝ where
  deliveries
    | 0 => ⟨0, 4, 6⟩
    | 1 => ⟨2, 6, 4⟩
    | 2 => ⟨5, 8, 4⟩
    | 3 => ⟨7, 10, 6⟩
  budget := 10
  budget_pos := by norm_num
  launch_le_rendezvous j := by fin_cases j <;> simp
  cost_pos j := by fin_cases j <;> norm_num
  cost_le_budget j := by fin_cases j <;> norm_num

/-- Optimal `2`-drone schedule for `sampleDDP`: drone `0` serves `{0, 2}` and drone `1` serves
`{1, 3}`. -/
def sampleSchedule : Fin 2 → Finset (Fin 4)
  | 0 => {0, 2}
  | 1 => {1, 3}

/-- `sampleSchedule` is a feasible all-used `2`-drone schedule for `sampleDDP`. -/
theorem sampleDDP_isUsedSchedule : sampleDDP.IsUsedSchedule sampleSchedule := by
  rw [DDPInstance.isUsedSchedule_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨0, by simp [sampleSchedule]⟩
    · exact ⟨1, by simp [sampleSchedule]⟩
    · exact ⟨0, by simp [sampleSchedule]⟩
    · exact ⟨1, by simp [sampleSchedule]⟩
  · intro i₁ i₂ hne
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [sampleSchedule]
  · intro i
    rw [DDPInstance.isFeasibleSet_iff, DDPInstance.isCompatibleSet_iff,
      DDPInstance.setWeight_eq_sum]
    fin_cases i
    · refine ⟨?_, ?_⟩
      · intro j hj k hk hne
        simp only [sampleSchedule, Finset.mem_insert, Finset.mem_singleton] at hj hk
        rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
        · exact absurd rfl hne
        · rw [DDPInstance.compatible_iff]; decide
        · rw [DDPInstance.compatible_iff]; decide
        · exact absurd rfl hne
      · simp only [sampleSchedule, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
        change (sampleDDP.deliveries 0).cost + (sampleDDP.deliveries 2).cost ≤ sampleDDP.budget
        simp only [sampleDDP]
        norm_num
    · refine ⟨?_, ?_⟩
      · intro j hj k hk hne
        simp only [sampleSchedule, Finset.mem_insert, Finset.mem_singleton] at hj hk
        rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
        · exact absurd rfl hne
        · rw [DDPInstance.compatible_iff]; decide
        · rw [DDPInstance.compatible_iff]; decide
        · exact absurd rfl hne
      · simp only [sampleSchedule, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
        change (sampleDDP.deliveries 1).cost + (sampleDDP.deliveries 3).cost ≤ sampleDDP.budget
        simp only [sampleDDP]
        norm_num
  · intro i
    fin_cases i <;> simp [sampleSchedule]

private theorem sampleDDP_adj_iff (j k : Fin 4) :
    sampleDDP.intervalGraph.Adj j k ↔
      (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨
        (j = 2 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) := by
  rw [DDPInstance.intervalGraph_adj, DDPInstance.conflicts_iff]
  fin_cases j <;> fin_cases k <;> decide

/-- Exact graph and optimization parameters of `sampleDDP`: `ω = 2`, `Δ = 2`, `n_e = 3`,
`OPT = 2`, and `2 * OPT + ω < 2 * OPT + (Δ + 1)`. -/
theorem sampleDDP_params :
    sampleDDP.cliqueNum = 2 ∧
      sampleDDP.maxDegree = 2 ∧
      sampleDDP.edgeCount = 3 ∧
      sampleDDP.opt = 2 ∧
      2 * sampleDDP.opt + sampleDDP.cliqueNum <
        2 * sampleDDP.opt + (sampleDDP.maxDegree + 1) := by
  have hcl_ge : 2 ≤ sampleDDP.cliqueNum := by
    let K : Finset (Fin 4) := {0, 1}
    have hK : sampleDDP.intervalGraph.IsClique (K : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact (sampleDDP_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
      · exact (sampleDDP_adj_iff 1 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact absurd rfl hne
    have hcard : K.card = 2 := by decide
    exact hcard ▸ hK.card_le_cliqueNum
  have hcol2 : sampleDDP.intervalGraph.Colorable 2 := by
    refine ⟨⟨fun j => ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
    intro u v hadj heq
    have hcases := (sampleDDP_adj_iff u v).mp hadj
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at heq
  have hcl_le : sampleDDP.cliqueNum ≤ 2 := by
    obtain ⟨K, hK⟩ := sampleDDP.intervalGraph.exists_isNClique_cliqueNum
    change sampleDDP.intervalGraph.cliqueNum ≤ 2
    exact hK.card_eq ▸ hK.isClique.card_le_of_colorable hcol2
  have hω : sampleDDP.cliqueNum = 2 := le_antisymm hcl_le hcl_ge
  have hopt_le : sampleDDP.opt ≤ 2 :=
    sampleDDP.opt_le_of_hasFeasibleSchedule
      sampleDDP_isUsedSchedule.isFeasibleSchedule.hasFeasibleSchedule
  have hopt_ge : 2 ≤ sampleDDP.opt := hω ▸ sampleDDP.cliqueNum_le_opt
  have hopt : sampleDDP.opt = 2 := le_antisymm hopt_le hopt_ge
  have hdeg_val : ∀ j : Fin 4, sampleDDP.intervalGraph.degree j =
      if j = 1 ∨ j = 2 then 2 else 1 := by
    intro j
    have hnf : sampleDDP.intervalGraph.neighborFinset j =
        Finset.univ.filter (fun k : Fin 4 =>
          (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨
            (j = 2 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)) := by
      ext k
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact sampleDDP_adj_iff j k
    rw [SimpleGraph.degree, hnf]
    fin_cases j <;> decide
  have hΔ : sampleDDP.maxDegree = 2 := by
    apply le_antisymm
    · refine sampleDDP.maxDegree_le_of_forall_degree_le fun j => ?_
      rw [hdeg_val j]
      split_ifs <;> omega
    · have h1 := sampleDDP.degree_le_maxDegree 1
      rw [hdeg_val 1] at h1
      simpa using h1
  have hne : sampleDDP.edgeCount = 3 := by
    have hsum := sampleDDP.sum_degrees_eq_two_mul_edgeCount
    have hvals : ∑ j : Fin 4, sampleDDP.intervalGraph.degree j = 6 := by
      simp_rw [hdeg_val]
      decide
    omega
  exact ⟨hω, hΔ, hne, hopt, by omega⟩

/-- Joint non-vacuity witness instantiating the ILP equivalence, Lemmas 1–4, Theorems 2–3,
interval-graph perfection, and 3-approximation on `sampleDDP`. -/
theorem sampleDDP_algorithms_witness :
    (∃ y x, IsILPFeasible sampleDDP y x ∧ ilpObjective y = (sampleDDP.opt : ℤ)) ∧
      sampleDDP.intervalGraph.chromaticNumber = 2 ∧
      (sampleDDP.IsUsedSchedule (greedyAlgoForDDP sampleDDP).ret.assignments ∧
        (greedyAlgoForDDP sampleDDP).ret.numDrones ≤ 7 ∧
        (greedyAlgoForDDP sampleDDP).time ≤ 16 * (4 * Nat.clog 2 4 + 3)) ∧
      (sampleDDP.IsUsedSchedule (apprxAlgoWithColouring sampleDDP).ret.assignments ∧
        (apprxAlgoWithColouring sampleDDP).ret.numDrones < 6 ∧
        (apprxAlgoWithColouring sampleDDP).ret.numDrones ≤ 6 ∧
        (apprxAlgoWithColouring sampleDDP).time ≤ 40 * (4 * Nat.clog 2 4 + 3)) := by
  obtain ⟨hω, hΔ, hne, hopt, _⟩ := sampleDDP_params
  have hilp : ∃ y x, IsILPFeasible sampleDDP y x ∧ ilpObjective y = (sampleDDP.opt : ℤ) :=
    exists_ilp_of_hasFeasibleSchedule (by omega) sampleDDP.hasFeasibleSchedule_opt
  have hchr : sampleDDP.intervalGraph.chromaticNumber = 2 := by
    rw [intervalGraph_chromaticNumber_eq_cliqueNum, hω]
    rfl
  have ht2 := theorem2_greedy_approx sampleDDP
  have ht2_bigO := lemma1_compl_bigO (by decide) sampleDDP
  have ht3 := theorem3_colouring_approx sampleDDP
  have ht3_bigO := lemma4_colouring_compl_bigO (by decide) sampleDDP
  have ht3_3 := colouring_three_approx sampleDDP
  refine ⟨hilp, hchr, ⟨ht2.1, ?_, ?_⟩, ⟨ht3.1, ?_, ?_, ?_⟩⟩
  · have h := ht2.2.2; omega
  · rwa [hne] at ht2_bigO
  · have h := ht3.2.2.2 (by decide); omega
  · omega
  · rwa [hne] at ht3_bigO

/-- Concrete positive `BPInstance`: items `[6, 4, 4, 6]`, bin capacity `10`, `2` bins. -/
def sampleBPYes : BPInstance := ⟨[6, 4, 4, 6], 10, 2⟩

/-- Concrete negative `BPInstance`: items `[6, 6, 6]`, bin capacity `10`, `2` bins. -/
def sampleBPNo : BPInstance := ⟨[6, 6, 6], 10, 2⟩

/-- Non-degenerate positive and negative witnesses for `BinPackingDecision` and `DDPDecision`
under `bpToDDP`. -/
theorem sampleBP_decision_witnesses :
    (sampleBPYes ∈ BinPackingDecision ∧ bpToDDP sampleBPYes ∈ DDPDecision) ∧
      (sampleBPNo ∉ BinPackingDecision ∧ bpToDDP sampleBPNo ∉ DDPDecision) := by
  have hyes_bp : sampleBPYes ∈ BinPackingDecision := by
    rw [mem_binPackingDecision_iff]
    refine ⟨by decide, ?_, [[6, 4], [4, 6]], ?_, by decide⟩
    · intro s hs
      simp only [sampleBPYes, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> decide
    · refine ⟨List.Perm.refl _, ?_⟩
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
  have hyes_ddp : bpToDDP sampleBPYes ∈ DDPDecision := (bpToDDP_mem_iff sampleBPYes).mpr hyes_bp
  have hno_bp : sampleBPNo ∉ BinPackingDecision := by
    rw [mem_binPackingDecision_iff]
    rintro ⟨_, _, bins, hpack, hlen⟩
    have hsum := hpack.sum_le_mul_length
    simp only [sampleBPNo, List.sum_cons, List.sum_nil, add_zero] at hsum hlen
    have h18 : 18 ≤ 10 * bins.length := hsum
    have hle : bins.length ≤ 2 := hlen
    have hge3 : ∀ b ∈ bins, b.length ≤ 1 := fun b hb => by
      by_contra hgt
      push Not at hgt
      have hcap := hpack.2 b hb
      rcases b with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · simp at hgt
      · simp at hgt
      · have hmem : ∀ z ∈ x :: y :: tl, z ∈ ([6, 6, 6] : List ℕ) := fun z hz =>
          hpack.1.mem_iff.mp (List.mem_flatten.mpr ⟨x :: y :: tl, hb, hz⟩)
        have hx : x = 6 := by simpa using hmem x List.mem_cons_self
        have hy : y = 6 := by simpa using hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [sampleBPNo, List.sum_cons, hx, hy] at hcap
        omega
    have htot_len : 3 = (bins.map List.length).sum := by
      have hlen_eq : ([6, 6, 6] : List ℕ).length = bins.flatten.length := hpack.1.length_eq.symm
      rw [List.length_flatten] at hlen_eq
      exact hlen_eq
    have hsum_le : (bins.map List.length).sum ≤ bins.length := by
      clear hsum htot_len hpack h18 hle hlen
      induction bins with
      | nil => simp
      | cons b bs ih =>
        have hb1 : b.length ≤ 1 := hge3 b List.mem_cons_self
        have hbs : (bs.map List.length).sum ≤ bs.length :=
          ih (fun b' hb' => hge3 b' (List.mem_cons_of_mem _ hb'))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    omega
  have hno_ddp : bpToDDP sampleBPNo ∉ DDPDecision := fun h =>
    hno_bp ((bpToDDP_mem_iff sampleBPNo).mp h)
  exact ⟨⟨hyes_bp, hyes_ddp⟩, ⟨hno_bp, hno_ddp⟩⟩

end Papers.arxiv_2208_14304
