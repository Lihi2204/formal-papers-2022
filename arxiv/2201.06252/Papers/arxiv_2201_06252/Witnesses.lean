module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrong Zhou, Kun He, Jiongzhi Zheng,
   Chu-Min Li, Yanli Liu, "A Strengthened Branch and Bound Algorithm for the Maximum Common
   (Connected) Subgraph Problem", arXiv:2201.06252, https://arxiv.org/abs/2201.06252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2201_06252.DirectedLUM
public import Papers.arxiv_2201_06252.LeafUnionMatch

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses (Figures 1–2, Theorem 1, LSM, and `McSplit+LL`)

This module provides unconditional, non-degenerate intended-domain witnesses (strictly under
standard Lean axioms) certifying joint satisfiability of the hypotheses and exact numerical
behavior of the definitions and main theorems formalized from `arXiv:2201.06252`:

1. **Figure 1 bidomain & label-class witness (`main.tex:263-274`)**: an 8-vertex graph `fig1G0`
   and 7-vertex graph `fig1G1` with three matched pairs `⟨1, a⟩, ⟨2, b⟩, ⟨3, c⟩`, yielding the
   exact three valid bidomains `D("000") = ⟨{6}, {f}⟩`, `D("100") = ⟨{7, 8}, {d}⟩`, and
   `D("110") = ⟨{4}, {e}⟩` with `overEstimate = 3` (discarding invalid `D("011")` and `D("111")`).
2. **Theorem 1 & `McSplit+LL` multi-leaf witness (`main.tex:437-443`)**: a 5-vertex graph `lumG0`
   (triangle with 2 leaves on vertex `0`) and 6-vertex graph `lumG1` (triangle with 3 leaves on
   vertex `0`), verifying `IsLeafOf`, non-leaf separation, `IsBidomainPartition`,
   `IsValidLeafPairing`, `mcsSize = mccsSize = 5`, and `(mcSplitLLSolve lumG0 lumG1).size = 5`.
3. **LSM threshold-decay witness (`main.tex:426-428`)**: concrete short-term halving on `S₀` and
   independent row halving on `S_t(0, ·)` leaving `S_t(1, ·)` invariant.
4. **Figure 2 directed labelled LUM witness (`main.tex:445-458`)**: concrete 6-vertex directed
   vertex-labelled graphs with multiple leaf attribute groups `(A, +)`, `(A, -)`, `(B, +)`,
   `(B, -)` yielding an exact maximal union match of `3` leaf pairs across attribute groups.
-/

public section

namespace Papers.arxiv_2201_06252

/-! ### Witness 1: Figure 1 Bidomain Partition and Label Classes (`main.tex:263-274`) -/

section Fig1Witness

/-- Undirected 8-vertex graph `G₀` from Figure 1 (`0..7` correspond to paper vertices `1..8`). -/
@[expose]
def fig1G0 : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.1 v.1
    let b := max u.1 v.1
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨
    (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨
    (a = 0 ∧ b = 6) ∨ (a = 0 ∧ b = 7)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have : min u.1 u.1 = max u.1 u.1 := by simp
    omega⟩

instance : DecidableRel fig1G0.Adj := fun u v ↦ by
  unfold fig1G0
  dsimp only
  infer_instance

/-- Undirected 7-vertex graph `G₁` from Figure 1 (`0..6` correspond to paper vertices `a..g`). -/
@[expose]
def fig1G1 : SimpleGraph (Fin 7) where
  Adj u v :=
    let a := min u.1 v.1
    let b := max u.1 v.1
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 3) ∨
    (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) ∨
    (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 6) ∨ (a = 2 ∧ b = 6)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have : min u.1 u.1 = max u.1 u.1 := by simp
    omega⟩

instance : DecidableRel fig1G1.Adj := fun u v ↦ by
  unfold fig1G1
  dsimp only
  infer_instance

/-- Figure 1 witness (`main.tex:263-274`): dividing `{⟨V(G₀), V(G₁)⟩}` sequentially by `⟨1, a⟩`,
`⟨2, b⟩`, and `⟨3, c⟩` produces a valid bidomain partition consisting of the three valid bidomains
`D("000") = ⟨{6}, {f}⟩`, `D("100") = ⟨{7, 8}, {d}⟩`, and `D("110") = ⟨{4}, {e}⟩` (dropping invalid
`D("011")` and `D("111")`), with `overEstimate = 3` and matching `"000"`/`"100"`/`"110"` label
strings. -/
theorem fig1_bidomain_partition_witness :
    let D0 := initBidomains (Fin 8) (Fin 7)
    let D1 := divideBidomains fig1G0 fig1G1 D0 0 0
    let D2 := divideBidomains fig1G0 fig1G1 D1 1 1
    let D3 := divideBidomains fig1G0 fig1G1 D2 2 2
    let matched : List (Fin 8 × Fin 7) := [(0, 0), (1, 1), (2, 2)]
    D3 = [⟨{5}, {5}⟩, ⟨{6, 7}, {3}⟩, ⟨{3}, {4}⟩] ∧
      overEstimate D3 = 3 ∧
      leftLabel fig1G0 matched 5 = [false, false, false] ∧
      rightLabel fig1G1 matched 5 = [false, false, false] ∧
      leftLabel fig1G0 matched 6 = [true, false, false] ∧
      leftLabel fig1G0 matched 7 = [true, false, false] ∧
      rightLabel fig1G1 matched 3 = [true, false, false] ∧
      leftLabel fig1G0 matched 3 = [true, true, false] ∧
      rightLabel fig1G1 matched 4 = [true, true, false] ∧
      leftLabel fig1G0 matched 4 = [false, true, true] ∧
      rightLabel fig1G1 matched 6 = [true, true, true] := by
  dsimp only
  have hD3 : divideBidomains fig1G0 fig1G1
      (divideBidomains fig1G0 fig1G1
        (divideBidomains fig1G0 fig1G1 (initBidomains (Fin 8) (Fin 7)) 0 0) 1 1) 2 2 =
      [⟨{5}, {5}⟩, ⟨{6, 7}, {3}⟩, ⟨{3}, {4}⟩] := by
    have hD1 : divideBidomains fig1G0 fig1G1 (initBidomains (Fin 8) (Fin 7)) 0 0 =
        [⟨{4, 5}, {5}⟩, ⟨{1, 2, 3, 6, 7}, {1, 2, 3, 4, 6}⟩] := by
      rw [initBidomains_eq_of_nonempty, divideBidomains_cons, divideBidomains_nil, List.append_nil]
      rw [divideBidomain_eq_of_splits (l₀ := {4, 5}) (r₀ := {5}) (l₁ := {1, 2, 3, 6, 7})
        (r₁ := {1, 2, 3, 4, 6}) (by decide) (by decide) (by decide) (by decide)]
      simp [Bidomain.isValid_iff]
    have hD2 : divideBidomains fig1G0 fig1G1
        [⟨{4, 5}, {5}⟩, ⟨{1, 2, 3, 6, 7}, {1, 2, 3, 4, 6}⟩] 1 1 =
        [⟨{5}, {5}⟩, ⟨{6, 7}, {3}⟩, ⟨{2, 3}, {2, 4, 6}⟩] := by
      rw [divideBidomains_cons, divideBidomains_cons, divideBidomains_nil, List.append_nil]
      rw [divideBidomain_eq_of_splits (l₀ := {5}) (r₀ := {5}) (l₁ := {4}) (r₁ := ∅)
        (by decide) (by decide) (by decide) (by decide)]
      rw [divideBidomain_eq_of_splits (l₀ := {6, 7}) (r₀ := {3}) (l₁ := {2, 3}) (r₁ := {2, 4, 6})
        (by decide) (by decide) (by decide) (by decide)]
      simp [Bidomain.isValid_iff]
    rw [hD1, hD2, divideBidomains_cons, divideBidomains_cons, divideBidomains_cons,
      divideBidomains_nil, List.append_nil]
    rw [divideBidomain_eq_of_splits (l₀ := {5}) (r₀ := {5}) (l₁ := ∅) (r₁ := ∅)
      (by decide) (by decide) (by decide) (by decide)]
    rw [divideBidomain_eq_of_splits (l₀ := {6, 7}) (r₀ := {3}) (l₁ := ∅) (r₁ := ∅)
      (by decide) (by decide) (by decide) (by decide)]
    rw [divideBidomain_eq_of_splits (l₀ := {3}) (r₀ := {4}) (l₁ := ∅) (r₁ := {6})
      (by decide) (by decide) (by decide) (by decide)]
    simp [Bidomain.isValid_iff]
  refine ⟨hD3, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  rw [hD3]
  decide

end Fig1Witness

/-! ### Witness 2: Theorem 1 & `McSplit+LL` Multi-Leaf Undirected Graphs (`main.tex:437-443`) -/

section LUMUndirectedWitness

/-- 5-vertex simple graph consisting of a triangle `{0, 1, 2}` with two leaves `3, 4` attached to
vertex `0`. -/
@[expose]
def lumG0 : SimpleGraph (Fin 5) where
  Adj u v :=
    let a := min u.1 v.1
    let b := max u.1 v.1
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have : min u.1 u.1 = max u.1 u.1 := by simp
    omega⟩

instance : DecidableRel lumG0.Adj := fun u v ↦ by
  unfold lumG0
  dsimp only
  infer_instance

/-- 6-vertex simple graph consisting of a triangle `{0, 1, 2}` with three leaves `3, 4, 5`
attached to vertex `0`. -/
@[expose]
def lumG1 : SimpleGraph (Fin 6) where
  Adj u v :=
    let a := min u.1 v.1
    let b := max u.1 v.1
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
    (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 0 ∧ b = 5)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have : min u.1 u.1 = max u.1 u.1 := by simp
    omega⟩

instance : DecidableRel lumG1.Adj := fun u v ↦ by
  unfold lumG1
  dsimp only
  infer_instance

/-- Joint non-vacuity and exactness witness for Theorem 1 (`theorem1_lum_optimality`,
`theorem1_lum_bnb_optimality`) and `McSplit+LL` (`mcSplitLLSolve_isMCS`):
1. Vertices `3, 4` are leaves of `0` in `lumG0`, vertices `3, 4, 5` are leaves of `0` in `lumG1`,
   while `0, 1, 2` are non-leaves.
2. Matching `(0, 0)` and applying LUM matches `min(2, 3) = 2` leaf pairs `[(3, 3), (4, 4)]`
   without splitting any bidomain, preserving both MCS and MCCS optimality.
3. Both `mcsSize lumG0 lumG1` and `mccsSize lumG0 lumG1` equal `5`, and
   `mcSplitLLSolve lumG0 lumG1` attains exact MCS size `5`. -/
theorem lum_undirected_nonvacuity_witness :
    IsLeafOf lumG0 0 3 ∧ IsLeafOf lumG0 0 4 ∧ ¬ IsLeaf lumG0 0 ∧
    IsLeafOf lumG1 0 3 ∧ IsLeafOf lumG1 0 4 ∧ IsLeafOf lumG1 0 5 ∧ ¬ IsLeaf lumG1 0 ∧
    (∃ (S : CommonSubgraph lumG0 lumG1) (D : List (Bidomain (Fin 5) (Fin 6)))
      (hpq : ((0 : Fin 5), (0 : Fin 6)) ∈ S.pairs) (M : List (Fin 5 × Fin 6))
      (hM : IsValidLeafPairing lumG0 lumG1 S 0 0 M),
      IsBidomainPartition lumG0 lumG1 S D ∧
      M.length = 2 ∧
      (insertLeafPairs S hpq M hM).size = 3 ∧
      divideBidomains lumG0 lumG1 D 3 3 = erasePairFromBidomains D 3 3) ∧
    CommonSubgraph.mcsSize lumG0 lumG1 = 5 ∧
    CommonSubgraph.mccsSize lumG0 lumG1 = 5 ∧
    (mcSplitLLSolve lumG0 lumG1 LSMParams.default).size = 5 := by
  have hl03 : IsLeafOf lumG0 0 3 :=
    ⟨by decide, (isLeaf_iff_degree_eq_one (G := lumG0) 3).mpr (by decide)⟩
  have hl04 : IsLeafOf lumG0 0 4 :=
    ⟨by decide, (isLeaf_iff_degree_eq_one (G := lumG0) 4).mpr (by decide)⟩
  have hnl00 : ¬ IsLeaf lumG0 0 := by
    rw [isLeaf_iff_degree_eq_one]
    decide
  have hl13 : IsLeafOf lumG1 0 3 :=
    ⟨by decide, (isLeaf_iff_degree_eq_one (G := lumG1) 3).mpr (by decide)⟩
  have hl14 : IsLeafOf lumG1 0 4 :=
    ⟨by decide, (isLeaf_iff_degree_eq_one (G := lumG1) 4).mpr (by decide)⟩
  have hl15 : IsLeafOf lumG1 0 5 :=
    ⟨by decide, (isLeaf_iff_degree_eq_one (G := lumG1) 5).mpr (by decide)⟩
  have hnl10 : ¬ IsLeaf lumG1 0 := by
    rw [isLeaf_iff_degree_eq_one]
    decide
  have hD0 := isBidomainPartition_initBidomains lumG0 lumG1
  have h0_mem : (⟨Finset.univ, Finset.univ⟩ : Bidomain (Fin 5) (Fin 6)) ∈
      initBidomains (Fin 5) (Fin 6) := by
    rw [initBidomains_eq_of_nonempty]
    exact List.mem_singleton_self _
  have hD1 := isBidomainPartition_divideBidomains hD0 h0_mem (Finset.mem_univ (0 : Fin 5))
    (Finset.mem_univ (0 : Fin 6))
  set S1 := (CommonSubgraph.empty lumG0 lumG1).insertPair 0 0
    (canExtend_of_mem_bidomain hD0 h0_mem (Finset.mem_univ 0) (Finset.mem_univ 0))
  set D1 := divideBidomains lumG0 lumG1 (initBidomains (Fin 5) (Fin 6)) 0 0
  have h00_mem : ((0 : Fin 5), (0 : Fin 6)) ∈ S1.pairs := by
    rw [CommonSubgraph.insertPair_pairs]
    exact Finset.mem_insert_self _ _
  have hM : IsValidLeafPairing lumG0 lumG1 S1 0 0 [(3, 3), (4, 4)] := by
    refine ⟨by decide, by decide, fun x y hxy ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hl03, hl13, ?_, ?_⟩
      · simp [S1, CommonSubgraph.insertPair_dom]
      · simp [S1, CommonSubgraph.insertPair_ran]
    · refine ⟨hl04, hl14, ?_, ?_⟩
      · simp [S1, CommonSubgraph.insertPair_dom]
      · simp [S1, CommonSubgraph.insertPair_ran]
  let S5 : CommonSubgraph lumG0 lumG1 :=
    { pairs := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)}
      left_unique := by decide
      right_unique := by decide
      adj_iff := by decide }
  have hS5_size : S5.size = 5 := by
    rw [CommonSubgraph.size_eq_card]
    decide
  have hS5_mcs : CommonSubgraph.IsMCS lumG0 lumG1 S5 := by
    rw [CommonSubgraph.isMCS_iff]
    intro T
    rw [hS5_size]
    exact T.size_le_card_left
  have hS5_conn : S5.IsConnected := by
    rw [CommonSubgraph.isConnected_iff]
    have hdom : S5.dom = Finset.univ := by
      ext u
      rw [CommonSubgraph.mem_dom_iff]
      simp only [S5, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Finset.mem_univ,
        iff_true]
      fin_cases u
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    rw [hdom]
    have hne : Nonempty ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) :=
      ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0)⟩⟩
    refine SimpleGraph.Connected.mk (nonempty := hne) (preconnected := fun u v ↦ ?_)
    have h_to_0 : ∀ z : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)),
        (lumG0.induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5))).Reachable
          z ⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0)⟩ := by
      intro z
      rcases z with ⟨z, hz⟩
      fin_cases z
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide : lumG0.Adj 1 0)
      · exact SimpleGraph.Adj.reachable (by decide : lumG0.Adj 2 0)
      · exact SimpleGraph.Adj.reachable (by decide : lumG0.Adj 3 0)
      · exact SimpleGraph.Adj.reachable (by decide : lumG0.Adj 4 0)
    exact (h_to_0 u).trans (h_to_0 v).symm
  have hS5_mccs : CommonSubgraph.IsMCCS lumG0 lumG1 S5 := by
    rw [CommonSubgraph.isMCCS_iff]
    exact ⟨hS5_conn, fun T _ ↦ by rw [hS5_size]; exact T.size_le_card_left⟩
  have hmcs_eq : CommonSubgraph.mcsSize lumG0 lumG1 = 5 :=
    ((CommonSubgraph.isMCS_iff_size_eq_mcsSize S5).mp hS5_mcs).symm.trans hS5_size
  have hmccs_eq : CommonSubgraph.mccsSize lumG0 lumG1 = 5 :=
    ((CommonSubgraph.isMCCS_iff_size_eq_mccsSize hS5_conn).mp hS5_mccs).symm.trans hS5_size
  have hll_size : (mcSplitLLSolve lumG0 lumG1 LSMParams.default).size = 5 :=
    ((CommonSubgraph.isMCS_iff_size_eq_mcsSize _).mp
      (mcSplitLLSolve_isMCS lumG0 lumG1 LSMParams.default)).trans hmcs_eq
  refine ⟨hl03, hl04, hnl00, hl13, hl14, hl15, hnl10, ?_, hmcs_eq, hmccs_eq, hll_size⟩
  refine ⟨S1, D1, h00_mem, [(3, 3), (4, 4)], hM, hD1, rfl, ?_, ?_⟩
  · rw [insertLeafPairs_size, CommonSubgraph.insertPair_size]
    simp
  · exact divideBidomains_leaf_eq_erasePair hD1 h00_mem hl03 hl13

end LUMUndirectedWitness

/-! ### Witness 3: LSM Short-Term & Independent Long-Term Row Decay (`main.tex:426-428`) -/

section LSMWitness

/-- Concrete numerical witness for `lsmUpdate`: exceeding `T_s` halves the entire `S₀` list,
exceeding `T_l` halves row `S_t(0, ·)`, and row `S_t(1, ·)` remains strictly unchanged
(`main.tex:426-428`). -/
theorem lsm_decay_witness :
    let params : LSMParams := ⟨10, 100⟩
    let state : LSMState (Fin 2) (Fin 2) :=
      { s0 := fun u ↦ if u = 0 then 8 else 6
        st := fun u v ↦
          if u = 0 then (if v = 1 then 96 else 20)
          else (if v = 0 then 50 else 30) }
    let next := lsmUpdate params state 0 1 6
    next.s0 0 = 7 ∧ next.s0 1 = 3 ∧
      next.st 0 0 = 10 ∧ next.st 0 1 = 51 ∧
      next.st 1 0 = 50 ∧ next.st 1 1 = 30 := by
  dsimp only
  simp only [lsmUpdate_s0_eq, lsmUpdate_st_eq]
  norm_num

end LSMWitness

/-! ### Witness 4: Figure 2 Directed Vertex-Labelled LUM (`main.tex:445-458`) -/

section Fig2DirectedWitness

/-- 6-vertex directed vertex-labelled graph `G₀` illustrating Figure 2 (`main.tex:445-458`):
vertex `0` is the matched root; leaves `1, 2` have attribute `(A, +)`, leaf `3` has `(A, -)`,
leaf `4` has `(B, +)`, and leaf `5` has `(B, -)` (`false` = label `A`, `true` = label `B`). -/
def fig2G0 : LabelledDigraph (Fin 6) Bool Unit where
  toDigraph :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨
        (u = 0 ∧ v = 4) ∨ (u = 5 ∧ v = 0) }
  loopless := by
    intro v h
    fin_cases v <;> simp at h
  vLabel u := if u.1 ≤ 3 then false else true
  eLabel _ _ := ()

/-- 6-vertex directed vertex-labelled graph `G₁` illustrating Figure 2 (`main.tex:445-458`):
vertex `0` is the matched root; leaf `1` has attribute `(A, +)`, leaves `2, 3` have `(A, -)`,
and leaves `4, 5` have `(B, +)`. Across the four attribute groups, `G₀` and `G₁` yield
`min(2, 1) + min(1, 2) + min(1, 2) + min(1, 0) = 3` leaf pairs, matching Figure 2's caption. -/
def fig2G1 : LabelledDigraph (Fin 6) Bool Unit where
  toDigraph :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨
        (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) }
  loopless := by
    intro v h
    fin_cases v <;> simp at h
  vLabel u := if u.1 ≤ 3 then false else true
  eLabel _ _ := ()

/-- Joint non-vacuity witness for directed vertex-labelled LUM (`directed_lum_optimality` and
`exists_maximal_attributed_leaf_pairing`, `main.tex:445-458`): partitioning leaves of root `(0, 0)`
by attributes `(A, +)`, `(A, -)`, `(B, +)`, `(B, -)` produces a maximal attributed union matching
of exact size `min(2, 1) + min(1, 2) + min(1, 2) + min(1, 0) = 3` preserving MCS optimality. -/
theorem fig2_directed_lum_nonvacuity_witness :
    let attrAPlus : LeafAttr Bool Unit := ⟨false, .head, ()⟩
    let attrAMinus : LeafAttr Bool Unit := ⟨false, .tail, ()⟩
    let attrBPlus : LeafAttr Bool Unit := ⟨true, .head, ()⟩
    let attrBMinus : LeafAttr Bool Unit := ⟨true, .tail, ()⟩
    IsDirectedLeafOf fig2G0 0 1 attrAPlus ∧
    IsDirectedLeafOf fig2G0 0 2 attrAPlus ∧
    IsDirectedLeafOf fig2G0 0 3 attrAMinus ∧
    IsDirectedLeafOf fig2G0 0 4 attrBPlus ∧
    IsDirectedLeafOf fig2G0 0 5 attrBMinus ∧
    IsDirectedLeafOf fig2G1 0 1 attrAPlus ∧
    IsDirectedLeafOf fig2G1 0 2 attrAMinus ∧
    IsDirectedLeafOf fig2G1 0 3 attrAMinus ∧
    IsDirectedLeafOf fig2G1 0 4 attrBPlus ∧
    IsDirectedLeafOf fig2G1 0 5 attrBPlus ∧
    ∃ (S : CommonLabelledDigraph fig2G0 fig2G1) (hpq : ((0 : Fin 6), (0 : Fin 6)) ∈ S.pairs)
      (M : List (Fin 6 × Fin 6)) (hM : IsValidDirectedLeafPairing fig2G0 fig2G1 S 0 0 M),
      M.length = 3 ∧
      (insertDirectedLeafPairs S hpq M hM).size = 4 ∧
      ∀ T : CommonLabelledDigraph fig2G0 fig2G1, S.Extends T →
        ∃ T' : CommonLabelledDigraph fig2G0 fig2G1,
          (insertDirectedLeafPairs S hpq M hM).Extends T' ∧ T.size ≤ T'.size := by
  let attrAPlus : LeafAttr Bool Unit := ⟨false, .head, ()⟩
  let attrAMinus : LeafAttr Bool Unit := ⟨false, .tail, ()⟩
  let attrBPlus : LeafAttr Bool Unit := ⟨true, .head, ()⟩
  let attrBMinus : LeafAttr Bool Unit := ⟨true, .tail, ()⟩
  have h01 : IsDirectedLeafOf fig2G0 0 1 attrAPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G0]
  have h02 : IsDirectedLeafOf fig2G0 0 2 attrAPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G0]
  have h03 : IsDirectedLeafOf fig2G0 0 3 attrAMinus := by
    rw [isDirectedLeafOf_tail_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G0]
  have h04 : IsDirectedLeafOf fig2G0 0 4 attrBPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G0]
  have h05 : IsDirectedLeafOf fig2G0 0 5 attrBMinus := by
    rw [isDirectedLeafOf_tail_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G0]
  have h11 : IsDirectedLeafOf fig2G1 0 1 attrAPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G1]
  have h12 : IsDirectedLeafOf fig2G1 0 2 attrAMinus := by
    rw [isDirectedLeafOf_tail_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G1]
  have h13 : IsDirectedLeafOf fig2G1 0 3 attrAMinus := by
    rw [isDirectedLeafOf_tail_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G1]
  have h14 : IsDirectedLeafOf fig2G1 0 4 attrBPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G1]
  have h15 : IsDirectedLeafOf fig2G1 0 5 attrBPlus := by
    rw [isDirectedLeafOf_head_iff]
    refine ⟨rfl, fun w ↦ ?_, fun w ↦ ?_, rfl⟩ <;> fin_cases w <;> simp [fig2G1]
  let S0 : CommonLabelledDigraph fig2G0 fig2G1 :=
    { pairs := {(0, 0)}
      left_unique := by intro _ _ _ h₁ h₂; simp_all
      right_unique := by intro _ _ _ h₁ h₂; simp_all
      vLabel_eq := by simp [fig2G0, fig2G1]
      adj_iff := by
        intro u₁ u₂ v₁ v₂ h₁ h₂
        simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩
        rcases h₂ with ⟨rfl, rfl⟩
        simp [fig2G0, fig2G1]
      eLabel_eq := by simp }
  have hpq : ((0 : Fin 6), (0 : Fin 6)) ∈ S0.pairs := Finset.mem_singleton_self _
  let attrs : List (LeafAttr Bool Unit) := [attrAPlus, attrAMinus, attrBPlus, attrBMinus]
  have hattrs : attrs.Nodup := by
    simp [attrs, attrAPlus, attrAMinus, attrBPlus, attrBMinus]
  let L₀ : LeafAttr Bool Unit → Finset (Fin 6) := fun a ↦
    if a = attrAPlus then {1, 2}
    else if a = attrAMinus then {3}
    else if a = attrBPlus then {4}
    else if a = attrBMinus then {5}
    else ∅
  let L₁ : LeafAttr Bool Unit → Finset (Fin 6) := fun a ↦
    if a = attrAPlus then {1}
    else if a = attrAMinus then {2, 3}
    else if a = attrBPlus then {4, 5}
    else ∅
  have hL₀ : ∀ a ∈ attrs, ∀ x ∈ L₀ a, IsDirectedLeafOf fig2G0 0 x a ∧ x ∉ S0.dom := by
    intro a ha x hx
    simp only [attrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [L₀, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨h01, by simp [S0, CommonLabelledDigraph.mem_dom_iff]⟩
      · exact ⟨h02, by simp [S0, CommonLabelledDigraph.mem_dom_iff]⟩
    · simp only [L₀, attrAMinus, attrAPlus, LeafAttr.mk.injEq, reduceCtorEq, and_false, and_true,
        ↓reduceIte, Finset.mem_singleton] at hx
      subst hx
      exact ⟨h03, by simp [S0, CommonLabelledDigraph.mem_dom_iff]⟩
    · simp only [L₀, attrBPlus, attrAPlus, attrAMinus, LeafAttr.mk.injEq, Bool.true_eq_false,
        reduceCtorEq, false_and, ↓reduceIte, Finset.mem_singleton] at hx
      subst hx
      exact ⟨h04, by simp [S0, CommonLabelledDigraph.mem_dom_iff]⟩
    · simp only [L₀, attrBMinus, attrAPlus, attrAMinus, attrBPlus, LeafAttr.mk.injEq,
        Bool.true_eq_false, reduceCtorEq, false_and, and_false, ↓reduceIte,
        Finset.mem_singleton] at hx
      subst hx
      exact ⟨h05, by simp [S0, CommonLabelledDigraph.mem_dom_iff]⟩
  have hL₁ : ∀ a ∈ attrs, ∀ y ∈ L₁ a, IsDirectedLeafOf fig2G1 0 y a ∧ y ∉ S0.ran := by
    intro a ha y hy
    simp only [attrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [L₁, ↓reduceIte, Finset.mem_singleton] at hy
      subst hy
      exact ⟨h11, by simp [S0, CommonLabelledDigraph.mem_ran_iff]⟩
    · simp only [L₁, attrAMinus, attrAPlus, LeafAttr.mk.injEq, reduceCtorEq, and_false, and_true,
        ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨h12, by simp [S0, CommonLabelledDigraph.mem_ran_iff]⟩
      · exact ⟨h13, by simp [S0, CommonLabelledDigraph.mem_ran_iff]⟩
    · simp only [L₁, attrBPlus, attrAPlus, attrAMinus, LeafAttr.mk.injEq, Bool.true_eq_false,
        reduceCtorEq, false_and, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨h14, by simp [S0, CommonLabelledDigraph.mem_ran_iff]⟩
      · exact ⟨h15, by simp [S0, CommonLabelledDigraph.mem_ran_iff]⟩
    · simp only [L₁, attrBMinus, attrAPlus, attrAMinus, attrBPlus, LeafAttr.mk.injEq,
        Bool.true_eq_false, reduceCtorEq, false_and, and_false, ↓reduceIte,
        Finset.notMem_empty] at hy
  obtain ⟨M, hM, hMlen⟩ :=
    exists_maximal_attributed_leaf_pairing attrs hattrs L₀ L₁ hL₀ hL₁
  have hlen3 : M.length = 3 := by
    rw [hMlen]
    simp [attrs, L₀, L₁, attrAPlus, attrAMinus, attrBPlus, attrBMinus]
  refine ⟨h01, h02, h03, h04, h05, h11, h12, h13, h14, h15, S0, hpq, M, hM, hlen3, ?_,
    fun T hST ↦ directed_lum_optimality hST hpq M hM⟩
  rw [insertDirectedLeafPairs_size, hlen3, CommonLabelledDigraph.size_eq_card]
  decide

end Fig2DirectedWitness

end Papers.arxiv_2201_06252
