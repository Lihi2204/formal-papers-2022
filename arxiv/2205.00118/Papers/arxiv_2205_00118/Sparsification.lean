module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00118.Circuit
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Sparsification, Sparse QAOA, and Random Sparse QAOA (`arXiv:2205.00118`, §2.4, §3.1–3.2)

This module formalizes the graph-sparsification theory behind Sections 2.4, 3.1, and 3.2 of
`arXiv:2205.00118`:

* Cut-sparsifier guarantees (`IsCutSparsifier`, `main.tex:104-106, 131`): preserving all cuts
  within `1 ± ε` preserves `C_max` within `1 ± ε`, and every optimal cut of an unweighted
  sparsifier `Gₛ ≤ G₀` achieves cut value at least `(1 - ε) C_max(G₀)` on `G₀`.
* Algorithm 1 (Sparse QAOA, `alg:sparse_qaoa`, `main.tex:160-169`) and gradual non-cut edge
  deletion (`main.tex:147`): `cutSubgraph G x₀` is bipartite (`2`-colorable) with
  `C_max(cutSubgraph G x₀) = cutValue G x₀`; when `x₀` is optimal for `G`, any intermediate
  spanning subgraph `cutSubgraph G x₀ ≤ G' ≤ G` preserves `C_max(G') = C_max(G)`, keeps `x₀`
  optimal, and satisfies ground-state inclusion `optimalCuts G' ⊆ optimalCuts G`.
* Suboptimal initialization (`main.tex:171`): when `cutValue G x₀ < maxCutValue G`,
  `cutSubgraph G x₀` strictly decreases `C_max`, introduces a suboptimal ground state
  (`¬ optimalCuts (cutSubgraph G x₀) ⊆ optimalCuts G`), and inevitably deletes at least
  `C_max(G) - cutValue G x₀ ≥ 1` edges from every optimal cut `y*` of `G`.
* Algorithm 2 (Random Sparse QAOA, `alg:random_sparse_qaoa`, `main.tex:182-192`): independent
  Bernoulli removal of non-cut edges with probability `p_e ∈ [0, 1]`, with exact normalization
  (`∑ w = 1`), exact expected removed/remaining edge counts and expected CNOT count, deterministic
  boundary limits at `p_e = 0` (Standard QAOA) and `p_e = 1` (Sparse QAOA), and probability-`1`
  optimal-cut preservation under optimal initialization.
-/

public section

namespace Papers.arxiv_2205_00118

open Matrix Finset Cslib.Quantum

section CutSparsification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unweighted `ε`-cut-sparsifier predicate (`main.tex:104-106, 131`): `Gₛ ≤ G₀` preserves every
cut value within a `(1 ± ε)` multiplicative factor. -/
def IsCutSparsifier (ε : ℝ) (G₀ Gₛ : SimpleGraph V) [DecidableRel G₀.Adj]
    [DecidableRel Gₛ.Adj] : Prop :=
  Gₛ ≤ G₀ ∧ ∀ x : V → Bool,
    (1 - ε) * (cutValue G₀ x : ℝ) ≤ (cutValue Gₛ x : ℝ) ∧
      (cutValue Gₛ x : ℝ) ≤ (1 + ε) * (cutValue G₀ x : ℝ)

/-- An `ε`-cut-sparsifier preserves `C_max` within `(1 ± ε)` (`main.tex:105`). -/
theorem isCutSparsifier_maxCutValue_bounds {ε : ℝ} {G₀ Gₛ : SimpleGraph V}
    [DecidableRel G₀.Adj] [DecidableRel Gₛ.Adj] (hε : 0 ≤ ε) (hsp : IsCutSparsifier ε G₀ Gₛ) :
    (1 - ε) * (maxCutValue G₀ : ℝ) ≤ (maxCutValue Gₛ : ℝ) ∧
      (maxCutValue Gₛ : ℝ) ≤ (1 + ε) * (maxCutValue G₀ : ℝ) := by
  constructor
  · obtain ⟨x₀, hx₀⟩ := exists_cutValue_eq_maxCutValue G₀
    calc
      (1 - ε) * (maxCutValue G₀ : ℝ) = (1 - ε) * (cutValue G₀ x₀ : ℝ) := by rw [hx₀]
      _ ≤ (cutValue Gₛ x₀ : ℝ) := (hsp.2 x₀).1
      _ ≤ (maxCutValue Gₛ : ℝ) := Nat.cast_le.mpr (cutValue_le_maxCutValue Gₛ x₀)
  · obtain ⟨xₛ, hxₛ⟩ := exists_cutValue_eq_maxCutValue Gₛ
    calc
      (maxCutValue Gₛ : ℝ) = (cutValue Gₛ xₛ : ℝ) := by rw [hxₛ]
      _ ≤ (1 + ε) * (cutValue G₀ xₛ : ℝ) := (hsp.2 xₛ).2
      _ ≤ (1 + ε) * (maxCutValue G₀ : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (cutValue_le_maxCutValue G₀ xₛ)) (by linarith)

/-- Every optimal cut of an unweighted `ε`-cut-sparsifier `Gₛ ≤ G₀` achieves cut value at least
`(1 - ε) C_max(G₀)` in `G₀` (`main.tex:105, 131`). -/
theorem isCutSparsifier_optimalCut_approx {ε : ℝ} {G₀ Gₛ : SimpleGraph V}
    [DecidableRel G₀.Adj] [DecidableRel Gₛ.Adj] (hε : 0 ≤ ε) (hsp : IsCutSparsifier ε G₀ Gₛ)
    {xₛ : V → Bool} (hxₛ : xₛ ∈ optimalCuts Gₛ) :
    (1 - ε) * (maxCutValue G₀ : ℝ) ≤ (cutValue G₀ xₛ : ℝ) := by
  calc
    (1 - ε) * (maxCutValue G₀ : ℝ) ≤ (maxCutValue Gₛ : ℝ) :=
      (isCutSparsifier_maxCutValue_bounds hε hsp).1
    _ = (cutValue Gₛ xₛ : ℝ) := by rw [(mem_optimalCuts_iff Gₛ xₛ).mp hxₛ]
    _ ≤ (cutValue G₀ xₛ : ℝ) := Nat.cast_le.mpr (cutValue_mono hsp.1 xₛ)

omit [DecidableEq V] in
/-- An `ε`-cut-sparsifier satisfies the general `IsEpsSparsifier` inequality (`main.tex:105`) for
any single-cut functional `G ↦ cutValue G x` on the classical edge-decidable graph domain. -/
theorem isEpsSparsifier_of_isCutSparsifier {ε : ℝ} {G₀ Gₛ : SimpleGraph V}
    [inst₀ : DecidableRel G₀.Adj] [instₛ : DecidableRel Gₛ.Adj]
    (hsp : IsCutSparsifier ε G₀ Gₛ) (x : V → Bool) :
    IsEpsSparsifier (fun G ↦ by classical exact (cutValue G x : ℝ)) ε G₀ Gₛ := by
  have heq : ∀ (G : SimpleGraph V) (i₁ i₂ : DecidableRel G.Adj),
      @cutValue V _ G i₁ x = @cutValue V _ G i₂ x := by
    intro G i₁ i₂
    congr 1
  refine ⟨hsp.1, ?_, ?_⟩
  · have h1 := (hsp.2 x).1
    dsimp only
    rwa [heq G₀ _ inst₀, heq Gₛ _ instₛ]
  · have h2 := (hsp.2 x).2
    dsimp only
    rwa [heq G₀ _ inst₀, heq Gₛ _ instₛ]

end CutSparsification

section SparseQAOA

variable {V : Type*}

/-- Every cut subgraph `cutSubgraph G x₀` is `2`-colorable (bipartite), with proper coloring `x₀`
(`alg:sparse_qaoa`, `main.tex:165`). -/
def cutSubgraphColoring (G : SimpleGraph V) (x₀ : V → Bool) :
    SimpleGraph.Coloring (cutSubgraph G x₀) Bool :=
  SimpleGraph.Coloring.mk x₀ fun h ↦ ((cutSubgraph_adj G x₀ _ _).mp h).2

/-- Every cut subgraph `cutSubgraph G x₀` is `2`-colorable (`alg:sparse_qaoa`, `main.tex:165`). -/
theorem cutSubgraph_colorable (G : SimpleGraph V) (x₀ : V → Bool) :
    (cutSubgraph G x₀).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun v ↦ if x₀ v then (1 : Fin 2) else 0) fun {u v} h ↦ by
    have hne : x₀ u ≠ x₀ v := ((cutSubgraph_adj G x₀ u v).mp h).2
    cases hu : x₀ u <;> cases hv : x₀ v <;> simp_all⟩

variable [Fintype V]

theorem card_edgeFinset_cutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) :
    (cutSubgraph G x₀).edgeFinset.card = cutValue G x₀ := by
  rw [cutValue_eq_card_cutEdges, cutEdges_eq_edgeFinset_cutSubgraph]

theorem card_edgeFinset_cutSubgraph_add_nonCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) :
    (cutSubgraph G x₀).edgeFinset.card + (nonCutSubgraph G x₀).edgeFinset.card =
      G.edgeFinset.card := by
  classical
  have hunion : (cutSubgraph G x₀).edgeFinset ∪ (nonCutSubgraph G x₀).edgeFinset =
      G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeSet, cutSubgraph_adj, nonCutSubgraph_adj]
      by_cases h : x₀ u = x₀ v <;> simp [h]
  have hdisj : Disjoint (cutSubgraph G x₀).edgeFinset (nonCutSubgraph G x₀).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := (cutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp he₁)
      have h2 := (nonCutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp he₂)
      exact h1.2 h2.2
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

theorem card_edgeFinset_nonCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) :
    (nonCutSubgraph G x₀).edgeFinset.card = G.edgeFinset.card - cutValue G x₀ := by
  have h := card_edgeFinset_cutSubgraph_add_nonCutSubgraph G x₀
  rw [card_edgeFinset_cutSubgraph] at h
  omega

theorem cutValue_cutSubgraph_self (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) :
    cutValue (cutSubgraph G x₀) x₀ = cutValue G x₀ := by
  have h : cutEdges (cutSubgraph G x₀) x₀ = (cutSubgraph G x₀).edgeFinset := by
    ext e
    rw [mem_cutEdges_iff]
    refine ⟨fun he ↦ he.1, fun he ↦ ⟨he, ?_⟩⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj := (cutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp he)
      exact (isCutEdge_eq_true_iff x₀ u v).mpr hadj.2
  rw [cutValue_eq_card_cutEdges, h, card_edgeFinset_cutSubgraph]

variable [DecidableEq V]

/-- The maximum cut of `cutSubgraph G x₀` equals `cutValue G x₀` (every edge is cut by `x₀`). -/
theorem maxCutValue_cutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) :
    maxCutValue (cutSubgraph G x₀) = cutValue G x₀ := by
  apply le_antisymm
  · calc
      maxCutValue (cutSubgraph G x₀) ≤ (cutSubgraph G x₀).edgeFinset.card :=
        maxCutValue_le_card_edgeFinset _
      _ = cutValue G x₀ := card_edgeFinset_cutSubgraph G x₀
  · rw [← cutValue_cutSubgraph_self G x₀]
    exact cutValue_le_maxCutValue (cutSubgraph G x₀) x₀

/-- The initial cut `x₀` is always an optimal MaxCut of its own cut subgraph `cutSubgraph G x₀`.
-/
theorem self_mem_optimalCuts_cutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) : x₀ ∈ optimalCuts (cutSubgraph G x₀) := by
  rw [mem_optimalCuts_iff, cutValue_cutSubgraph_self, maxCutValue_cutSubgraph]

/-- Core optimal-cut preservation theorem (§3.1, §3.4, `main.tex:52, 147, 227`): if `x₀` is an
optimal MaxCut of `G` and `G'` is obtained from `G` by deleting any subset of edges not in the
cut of `x₀` (`cutSubgraph G x₀ ≤ G' ≤ G`), then `C_max(G') = C_max(G)`. -/
theorem maxCutValue_eq_of_optimal_nonCut_deleted {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] {x₀ : V → Bool} (hopt : x₀ ∈ optimalCuts G)
    (hlo : cutSubgraph G x₀ ≤ G') (hhi : G' ≤ G) : maxCutValue G' = maxCutValue G := by
  apply le_antisymm
  · exact maxCutValue_mono hhi
  · rw [← (mem_optimalCuts_iff G x₀).mp hopt, ← maxCutValue_cutSubgraph G x₀]
    exact maxCutValue_mono hlo

/-- Under optimal initialization `x₀ ∈ optimalCuts G` and non-cut edge deletion
`cutSubgraph G x₀ ≤ G' ≤ G`, `x₀` remains optimal for `G'`. -/
theorem self_mem_optimalCuts_of_optimal_nonCut_deleted {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {x₀ : V → Bool} (hopt : x₀ ∈ optimalCuts G)
    (hlo : cutSubgraph G x₀ ≤ G') (hhi : G' ≤ G) : x₀ ∈ optimalCuts G' := by
  rw [mem_optimalCuts_iff, maxCutValue_eq_of_optimal_nonCut_deleted hopt hlo hhi]
  apply le_antisymm
  · exact (cutValue_mono hhi x₀).trans (cutValue_le_maxCutValue G x₀)
  · rw [← (mem_optimalCuts_iff G x₀).mp hopt, ← cutValue_cutSubgraph_self G x₀]
    exact cutValue_mono hlo x₀

/-- Ground-state inclusion theorem (§3.1, §3.4, `main.tex:52, 147, 227, 231`): when `x₀` is an
optimal MaxCut of `G` and `G'` removes only edges not in the cut of `x₀`, EVERY optimal solution
of `G'` is also an optimal solution of `G` (`optimalCuts G' ⊆ optimalCuts G`). -/
theorem optimalCuts_subset_of_optimal_nonCut_deleted {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {x₀ : V → Bool} (hopt : x₀ ∈ optimalCuts G)
    (hlo : cutSubgraph G x₀ ≤ G') (hhi : G' ≤ G) : optimalCuts G' ⊆ optimalCuts G := by
  intro x hx
  rw [mem_optimalCuts_iff] at hx ⊢
  rw [maxCutValue_eq_of_optimal_nonCut_deleted hopt hlo hhi] at hx
  exact le_antisymm (cutValue_le_maxCutValue G x) (hx ▸ cutValue_mono hhi x)

/-- Suboptimal initialization strictly reduces `C_max` under Algorithm 1 (`main.tex:171`). -/
theorem maxCutValue_cutSubgraph_lt_of_suboptimal {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ : V → Bool} (hsub : cutValue G x₀ < maxCutValue G) :
    maxCutValue (cutSubgraph G x₀) < maxCutValue G := by
  rw [maxCutValue_cutSubgraph]
  exact hsub

/-- Suboptimal initialization breaks ground-state inclusion `optimalCuts G' ⊆ optimalCuts G` under
Algorithm 1 (`main.tex:171`). -/
theorem not_optimalCuts_cutSubgraph_subset_of_suboptimal {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ : V → Bool} (hsub : cutValue G x₀ < maxCutValue G) :
    ¬(optimalCuts (cutSubgraph G x₀) ⊆ optimalCuts G) := by
  intro hsub_set
  have hx₀ := hsub_set (self_mem_optimalCuts_cutSubgraph G x₀)
  rw [mem_optimalCuts_iff] at hx₀
  omega

/-- Quantitative optimal-cut edge loss (`main.tex:171`): when `x₀` is suboptimal, Algorithm 1
removes at least `C_max(G) - cutValue G x₀` edges from EVERY optimal cut `y*` of `G`. -/
theorem card_removed_optimalCut_edges_ge_gap {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ y : V → Bool} (hy : y ∈ optimalCuts G) :
    maxCutValue G - cutValue G x₀ ≤ (cutEdges G y \ (cutSubgraph G x₀).edgeFinset).card := by
  have hpart : (cutEdges G y ∩ (cutSubgraph G x₀).edgeFinset).card +
      (cutEdges G y \ (cutSubgraph G x₀).edgeFinset).card = (cutEdges G y).card :=
    Finset.card_inter_add_card_sdiff _ _
  have hinter : (cutEdges G y ∩ (cutSubgraph G x₀).edgeFinset).card ≤ cutValue G x₀ := by
    calc
      (cutEdges G y ∩ (cutSubgraph G x₀).edgeFinset).card ≤ (cutSubgraph G x₀).edgeFinset.card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = cutValue G x₀ := card_edgeFinset_cutSubgraph G x₀
  have hy_card : (cutEdges G y).card = maxCutValue G := (mem_optimalCuts_iff G y).mp hy
  omega

/-- Qualitative optimal-cut edge loss (`main.tex:171`): *"when the initial solution is not
optimal, we inevitably remove edges that are in the optimal cut."* -/
theorem exists_optimalCut_edge_removed_of_suboptimal {G : SimpleGraph V} [DecidableRel G.Adj]
    {x₀ y : V → Bool} (hsub : cutValue G x₀ < maxCutValue G) (hy : y ∈ optimalCuts G) :
    ∃ e ∈ cutEdges G y, e ∉ (cutSubgraph G x₀).edgeFinset := by
  have hpos : 0 < (cutEdges G y \ (cutSubgraph G x₀).edgeFinset).card := by
    have hgap := card_removed_optimalCut_edges_ge_gap (x₀ := x₀) hy
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at he
  exact ⟨e, he.1, he.2⟩

end SparseQAOA

section RandomSparseQAOA

variable {α : Type*}

/-- Independent Bernoulli edge-selection probability `p^{|S|} (1 - p)^{|E| - |S|}` on subsets
`S ⊆ E` (Algorithm 2 `alg:random_sparse_qaoa` & Algorithm 4 `alg:random_cut_qaoa`,
`main.tex:187, 259`). -/
def bernoulliSubsetWeight (E : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

theorem bernoulliSubsetWeight_nonneg (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) : 0 ≤ bernoulliSubsetWeight E p S := by
  rw [bernoulliSubsetWeight]
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- The Bernoulli subset weights over `E.powerset` form a valid probability distribution summing
to `1`. -/
theorem sum_powerset_bernoulliSubsetWeight (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, bernoulliSubsetWeight E p S = 1 := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp [bernoulliSubsetWeight]
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rw [Finset.mem_powerset] at hT₁
      rw [Finset.mem_image] at hT₂
      obtain ⟨U, _, rfl⟩ := hT₂
      exact ha (hT₁ (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U hU W hW hEq
      have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
      have haW : a ∉ W := fun h ↦ ha (Finset.mem_powerset.mp hW h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [haU, haW]
      · have := Finset.ext_iff.mp hEq x
        simpa [Finset.mem_insert, hx] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hleft :
        ∑ S ∈ s.powerset, bernoulliSubsetWeight (insert a s) p S =
          (1 - p) * ∑ S ∈ s.powerset, bernoulliSubsetWeight s p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      simp only [bernoulliSubsetWeight, hcard_ins]
      have hsub : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hright :
        ∑ S ∈ s.powerset, bernoulliSubsetWeight (insert a s) p (insert a S) =
          p * ∑ S ∈ s.powerset, bernoulliSubsetWeight s p S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      simp only [bernoulliSubsetWeight, hcard_ins, Finset.card_insert_of_notMem haS,
        Nat.add_sub_add_right, pow_succ]
      ring
    rw [hleft, hright, ih]
    ring

/-- Expected cardinality of a `p`-Bernoulli random subset of `E` equals `p * |E|`. -/
theorem expected_card_bernoulliSubset (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, bernoulliSubsetWeight E p S * (S.card : ℝ) = p * (E.card : ℝ) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp [bernoulliSubsetWeight]
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rw [Finset.mem_powerset] at hT₁
      rw [Finset.mem_image] at hT₂
      obtain ⟨U, _, rfl⟩ := hT₂
      exact ha (hT₁ (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U hU W hW hEq
      have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
      have haW : a ∉ W := fun h ↦ ha (Finset.mem_powerset.mp hW h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [haU, haW]
      · have := Finset.ext_iff.mp hEq x
        simpa [Finset.mem_insert, hx] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hleft :
        ∑ S ∈ s.powerset, bernoulliSubsetWeight (insert a s) p S * (S.card : ℝ) =
          (1 - p) * ∑ S ∈ s.powerset, bernoulliSubsetWeight s p S * (S.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      simp only [bernoulliSubsetWeight, hcard_ins]
      have hsub : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hright :
        ∑ S ∈ s.powerset, bernoulliSubsetWeight (insert a s) p (insert a S) *
            ((insert a S).card : ℝ) =
          p * (∑ S ∈ s.powerset, bernoulliSubsetWeight s p S * (S.card : ℝ)) +
            p * (∑ S ∈ s.powerset, bernoulliSubsetWeight s p S) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      simp only [bernoulliSubsetWeight, hcard_ins, Finset.card_insert_of_notMem haS,
        Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hleft, hright, ih, sum_powerset_bernoulliSubsetWeight, hcard_ins, Nat.cast_add,
      Nat.cast_one]
    ring

theorem bernoulliSubsetWeight_zero [DecidableEq α] (E : Finset α) {S : Finset α} (hS : S ⊆ E) :
    bernoulliSubsetWeight E 0 S = if S = ∅ then 1 else 0 := by
  rw [bernoulliSubsetWeight]
  by_cases h : S = ∅
  · subst h; simp
  · have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    simp [h, zero_pow hpos]

theorem bernoulliSubsetWeight_one [DecidableEq α] (E : Finset α) {S : Finset α} (hS : S ⊆ E) :
    bernoulliSubsetWeight E 1 S = if S = E then 1 else 0 := by
  rw [bernoulliSubsetWeight]
  by_cases h : S = E
  · subst h; simp
  · have hlt : S.card < E.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, h⟩)
    have hpos : E.card - S.card ≠ 0 := by omega
    simp [h, zero_pow hpos]

/-- At `p = 0`, averaging over `E.powerset` evaluates deterministically at `S = ∅`. -/
theorem sum_powerset_bernoulliSubsetWeight_zero (E : Finset α) (f : Finset α → ℝ) :
    ∑ S ∈ E.powerset, bernoulliSubsetWeight E 0 S * f S = f ∅ := by
  classical
  rw [Finset.sum_eq_single ∅]
  · simp [bernoulliSubsetWeight]
  · intro S hS hne
    rw [bernoulliSubsetWeight_zero E (Finset.mem_powerset.mp hS), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.empty_mem_powerset E) h

/-- At `p = 1`, averaging over `E.powerset` evaluates deterministically at `S = E`. -/
theorem sum_powerset_bernoulliSubsetWeight_one (E : Finset α) (f : Finset α → ℝ) :
    ∑ S ∈ E.powerset, bernoulliSubsetWeight E 1 S * f S = f E := by
  classical
  rw [Finset.sum_eq_single E]
  · simp [bernoulliSubsetWeight]
  · intro S hS hne
    rw [bernoulliSubsetWeight_one E (Finset.mem_powerset.mp hS), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset_self E) h

variable {V : Type*}

theorem removeEdgeFinset_empty (G : SimpleGraph V) : removeEdgeFinset G ∅ = G := by
  ext u v
  simp

variable [Fintype V]

/-- Every realization `S ⊆ E(nonCutSubgraph G x₀)` of Algorithm 2 (`alg:random_sparse_qaoa`)
lies between `cutSubgraph G x₀` and `G`. -/
theorem cutSubgraph_le_removeEdgeFinset_of_subset_nonCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) {S : Finset (Sym2 V)} (hS : S ⊆ (nonCutSubgraph G x₀).edgeFinset) :
    cutSubgraph G x₀ ≤ removeEdgeFinset G S := by
  intro u v huv
  refine ⟨huv.1, fun hmem ↦ ?_⟩
  have hnc := (nonCutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp (hS hmem))
  exact huv.2 hnc.2

theorem removeEdgeFinset_nonCut_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) :
    removeEdgeFinset G (nonCutSubgraph G x₀).edgeFinset = cutSubgraph G x₀ := by
  ext u v
  simp only [removeEdgeFinset_adj, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    nonCutSubgraph_adj, cutSubgraph_adj]
  tauto

variable [DecidableEq V]

/-- Probability-`1` optimal-cut preservation under Algorithm 2 (`alg:random_sparse_qaoa`,
`main.tex:182-192`): if `x₀` is optimal for `G`, then EVERY realization `S ⊆ E_nc` preserves
`C_max` and satisfies `optimalCuts (removeEdgeFinset G S) ⊆ optimalCuts G`. -/
theorem randomSparseQAOA_preserves_optimalCuts (G : SimpleGraph V) [DecidableRel G.Adj]
    {x₀ : V → Bool} (hopt : x₀ ∈ optimalCuts G) {S : Finset (Sym2 V)}
    (hS : S ⊆ (nonCutSubgraph G x₀).edgeFinset) :
    maxCutValue (removeEdgeFinset G S) = maxCutValue G ∧
      optimalCuts (removeEdgeFinset G S) ⊆ optimalCuts G := by
  have hlo := cutSubgraph_le_removeEdgeFinset_of_subset_nonCut G x₀ hS
  have hhi := removeEdgeFinset_le G S
  exact ⟨maxCutValue_eq_of_optimal_nonCut_deleted hopt hlo hhi,
    optimalCuts_subset_of_optimal_nonCut_deleted hopt hlo hhi⟩

/-- Exact expected remaining edge count in Algorithm 2 (`alg:random_sparse_qaoa`,
`main.tex:187-189`): `E[|E(G \ S)|] = |E(G)| - p_e (|E(G)| - cutValue G x₀)`. -/
theorem expected_remainingEdges_randomSparse (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (p_e : ℝ) :
    ∑ S ∈ (nonCutSubgraph G x₀).edgeFinset.powerset,
        bernoulliSubsetWeight (nonCutSubgraph G x₀).edgeFinset p_e S *
          ((removeEdgeFinset G S).edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - p_e * ((G.edgeFinset.card - cutValue G x₀ : ℕ) : ℝ) := by
  set E_nc := (nonCutSubgraph G x₀).edgeFinset
  have hcard_each : ∀ S ∈ E_nc.powerset,
      ((removeEdgeFinset G S).edgeFinset.card : ℝ) =
        (G.edgeFinset.card : ℝ) - (S.card : ℝ) := by
    intro S hS
    have hsub : S ⊆ G.edgeFinset :=
      (Finset.mem_powerset.mp hS).trans (SimpleGraph.edgeFinset_mono (nonCutSubgraph_le G x₀))
    rw [edgeFinset_removeEdgeFinset, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  calc
    ∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S *
        ((removeEdgeFinset G S).edgeFinset.card : ℝ)
      = ∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S *
          ((G.edgeFinset.card : ℝ) - (S.card : ℝ)) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hcard_each S hS]
    _ = (∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S) * (G.edgeFinset.card : ℝ) -
        ∑ S ∈ E_nc.powerset, bernoulliSubsetWeight E_nc p_e S * (S.card : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
    _ = (G.edgeFinset.card : ℝ) - p_e * (E_nc.card : ℝ) := by
        rw [sum_powerset_bernoulliSubsetWeight, one_mul, expected_card_bernoulliSubset]
    _ = (G.edgeFinset.card : ℝ) - p_e * ((G.edgeFinset.card - cutValue G x₀ : ℕ) : ℝ) := by
        rw [card_edgeFinset_nonCutSubgraph]

/-- Exact expected CNOT count of a `p`-level Algorithm 2 (Random Sparse QAOA) circuit
(`main.tex:187-190, 202`). -/
theorem expected_cnotCount_randomSparse {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) (p_e : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    ∑ S ∈ (nonCutSubgraph G x₀).edgeFinset.powerset,
        bernoulliSubsetWeight (nonCutSubgraph G x₀).edgeFinset p_e S *
          (cnotCount (maxCutQAOACircuit (removeEdgeFinset G S) γ β) : ℝ) =
      (2 * p : ℝ) *
        ((G.edgeFinset.card : ℝ) - p_e * ((G.edgeFinset.card - cutValue G x₀ : ℕ) : ℝ)) := by
  simp_rw [cnotCount_maxCutQAOACircuit, Nat.cast_mul, Nat.cast_ofNat]
  rw [← expected_remainingEdges_randomSparse G x₀ p_e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

end RandomSparseQAOA

end Papers.arxiv_2205_00118
