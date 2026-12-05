module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.CPFLReduction
public import Papers.arxiv_2202_06262.ConCapCombine
public import Papers.arxiv_2202_06262.ConCapPrize
public import Papers.arxiv_2202_06262.ConPFLLP
public import Papers.arxiv_2202_06262.Defs
public import Papers.arxiv_2202_06262.Steiner

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Table 1–2 Factor Identities

Concrete, non-degenerate intended-domain joint-hypothesis witnesses on a 4-point Euclidean line
metric (`LineLoc`) instantiating Theorems 1–5 and Lemma 1, together with exact arithmetic
verifications of the concrete approximation
ratios reported in Tables 1 and 2 of Dabas and Gupta (`arXiv:2202.06262`).

## Main definitions

- `Papers.arxiv_2202_06262.LineLoc`: 4-point location space `{0, 1, 2, 3}` equipped with the
  Euclidean line metric `|a - b|`.

## Main results

- `Papers.arxiv_2202_06262.witness_thm_ConCFL`: joint-hypothesis non-vacuity witness for
  Theorem 1 (`ConCFL` / `ConCkFL`) on `LineLoc` with non-uniform capacities and a 2-edge Steiner
  tree.
- `Papers.arxiv_2202_06262.witness_thm_ConCkC`: joint-hypothesis non-vacuity witness for
  Theorem 2 (`ConCkC`) on `LineLoc`.
- `Papers.arxiv_2202_06262.witness_thm_ConCPFL`: joint-hypothesis non-vacuity witness for
  Theorem 3 (`ConCPFL`) with disjoint per-subproblem penalty clients.
- `Papers.arxiv_2202_06262.witness_lemma_fs_confl`: strictly fractional LP witness
  (`z*_1 = 1/4, z*_2 = 0, z*_3 = 3/4`) instantiating Lemma 1.
- `Papers.arxiv_2202_06262.witness_thm_ConPFL`: joint-hypothesis non-vacuity witness for
  Theorem 4.
- `Papers.arxiv_2202_06262.witness_thm_CPFL`: joint-hypothesis non-vacuity witness for
  Theorem 5 exercising a genuinely misaligned dummy-facility swap.
- `Papers.arxiv_2202_06262.table_factor_identities`: exact factor arithmetic from Tables 1 & 2.
-/

public section

namespace Papers.arxiv_2202_06262

open SimpleGraph

/-! ### Four-point Euclidean line metric `LineLoc` -/

/-- Four-point location space `{0, 1, 2, 3}` with the Euclidean line distance `|a - b|`. -/
@[ext]
structure LineLoc where
  /-- Coordinate in `Fin 4`. -/
  idx : Fin 4
  deriving DecidableEq

instance : Fintype LineLoc :=
  Fintype.ofEquiv (Fin 4) ⟨LineLoc.mk, LineLoc.idx, fun _ => rfl, fun _ => rfl⟩

/-- Real coordinate embedding `LineLoc → ℝ`. -/
def LineLoc.coord (x : LineLoc) : ℝ :=
  (x.idx.val : ℝ)

instance : PseudoMetricSpace LineLoc :=
  PseudoMetricSpace.induced LineLoc.coord inferInstance

theorem LineLoc.dist_eq (a b : LineLoc) :
    dist a b = |(a.idx.val : ℝ) - (b.idx.val : ℝ)| := by
  change dist a.coord b.coord = _
  exact Real.dist_eq a.coord b.coord

private lemma lineTree012_disj :
    Disjoint (({⟨0⟩, ⟨2⟩} : Finset LineLoc) : Set LineLoc)
      ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨1⟩ : LineLoc)).verts := by
  rw [Set.disjoint_left]
  intro x hx hmem
  rw [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hmem
  subst hmem
  simp at hx

private lemma lineTree012_attach :
    ∀ i ∈ ({⟨0⟩, ⟨2⟩} : Finset LineLoc),
      (fun _ : LineLoc => (⟨1⟩ : LineLoc)) i ∈
        ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨1⟩ : LineLoc)).verts :=
  fun _ _ => by simp

/-- Two-edge path Steiner tree `0 — 1 — 2` on `LineLoc` spanning `{0, 1, 2}`. -/
private def lineTree012 : (⊤ : SimpleGraph LineLoc).Subgraph :=
  attachLeaves ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨1⟩ : LineLoc))
    ({⟨0⟩, ⟨2⟩} : Finset LineLoc) (fun _ => ⟨1⟩) lineTree012_disj lineTree012_attach

private lemma lineTree012_isSteinerTree :
    IsSteinerTree ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Finset LineLoc) lineTree012 := by
  have hT0 := isSteinerTree_singleton (⟨1⟩ : LineLoc)
  have hst := attachLeaves_isSteinerTree hT0 ({⟨0⟩, ⟨2⟩} : Finset LineLoc) (fun _ => ⟨1⟩)
    lineTree012_disj lineTree012_attach
  have hu : ({⟨1⟩} : Finset LineLoc) ∪ {⟨0⟩, ⟨2⟩} = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by decide
  rwa [hu] at hst

private lemma lineTree012_sumCost : steinerSumCost lineTree012 = 2 := by
  unfold lineTree012
  rw [steinerSumCost_attachLeaves, steinerSumCost_singleton (⟨1⟩ : LineLoc), zero_add,
    Finset.sum_pair (by decide), LineLoc.dist_eq, LineLoc.dist_eq]
  norm_num

private lemma lineTree012_maxCost : steinerMaxCost lineTree012 ≤ 1 := by
  unfold lineTree012
  apply steinerMaxCost_attachLeaves_le
  · rw [steinerMaxCost_le_iff (by norm_num)]
    intro e he
    induction e using Sym2.ind with
    | _ u v => simp [SimpleGraph.singletonSubgraph] at he
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> (rw [LineLoc.dist_eq]; norm_num)

/-! ### Non-vacuity witnesses for Theorems 1–5 and Lemma 1 -/

/-- Joint-hypothesis non-vacuity witness for **Theorem 1 (`thm_ConCFL` and `thm_ConCkFL`)** on
`LineLoc` with non-uniform capacities (`u 0 = 2, u 1 = 1, u 2 = 2`), positive opening costs,
`k = 2`, distinct subproblem solutions (`S₁` opening `{0, 1, 2}` with 2-edge Steiner tree,
`S₂` opening `{0, 2}`), and positive optimal cost. -/
theorem witness_thm_ConCFL :
    ∃ (I : CkFLInstance LineLoc) (S₁ : ConFLSolution LineLoc) (S₂ : FLSolution LineLoc)
      (hS₁ : S₁.IsConFLFeasible I.toFLInstance),
      I.facilities.card = 3 ∧ I.clients.card = 3 ∧ I.cardBound = 2 ∧
      S₂.IsCkFLFeasible I ∧
      (∀ T : ConFLSolution LineLoc, T.IsConFLFeasible I.toFLInstance →
        S₁.cost I.toFLInstance ≤ 10 * T.cost I.toFLInstance) ∧
      (∀ T : FLSolution LineLoc, T.IsCkFLFeasible I →
        S₂.cost I.toFLInstance ≤ 10 * T.cost I.toFLInstance) ∧
      (combineConCap I.clients S₁ S₂ hS₁.toFL.assign_mem hS₁.isSteinerTree).IsConCkFLFeasible I ∧
      ∀ opt : ConFLSolution LineLoc, opt.IsConCkFLFeasible I →
        (combineConCap I.clients S₁ S₂ hS₁.toFL.assign_mem hS₁.isSteinerTree).cost I.toFLInstance ≤
          (10 + 2 * 10) * opt.cost I.toFLInstance := by
  let I : CkFLInstance LineLoc :=
    { facilities := {⟨0⟩, ⟨1⟩, ⟨2⟩}
      clients := {⟨1⟩, ⟨2⟩, ⟨3⟩}
      openCost := fun x => if x = ⟨0⟩ then 2 else if x = ⟨1⟩ then 3 else 4
      openCost_nonneg := fun x _ => by split_ifs <;> norm_num
      capacity := fun x => if x = ⟨1⟩ then 1 else 2
      cardBound := 2 }
  let S₁ : ConFLSolution LineLoc :=
    { opened := {⟨0⟩, ⟨1⟩, ⟨2⟩}
      assign := fun j => if j = ⟨1⟩ then ⟨1⟩ else ⟨2⟩
      tree := lineTree012 }
  let S₂ : FLSolution LineLoc :=
    { opened := {⟨0⟩, ⟨2⟩}
      assign := fun j => if j = ⟨1⟩ then ⟨0⟩ else ⟨2⟩ }
  have hS₁ : S₁.IsConFLFeasible I.toFLInstance := by
    refine ⟨⟨Finset.Subset.rfl, ?_⟩, lineTree012_isSteinerTree⟩
    intro j hj
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [S₁]
  have hS₂ : S₂.IsCkFLFeasible I := by
    refine ⟨⟨⟨by decide, ?_⟩, ?_⟩, ?_⟩
    · intro j hj
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [S₂]
    · intro i hi
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hc : clientLoad I.clients S₂.assign ⟨0⟩ = 1 := by
          rw [clientLoad_eq]; decide
        rw [hc]; simp [I]
      · have hc : clientLoad I.clients S₂.assign ⟨2⟩ = 2 := by
          rw [clientLoad_eq]; decide
        rw [hc]; simp [I]
    · have hc : S₂.opened.card = 2 := by decide
      rw [hc]; simp [I]
  -- Every feasible FL solution on `I` opens at least one facility (`clients` is nonempty), so
  -- its cost is at least `2`.
  have hfl_ge_two : ∀ T : FLSolution LineLoc, T.IsFLFeasible I.toFLInstance →
      2 ≤ T.cost I.toFLInstance := by
    intro T hT
    have hmem : T.assign ⟨1⟩ ∈ T.opened := hT.assign_mem ⟨1⟩ (by simp [I])
    have hfac_ge : 2 ≤ I.openCost (T.assign ⟨1⟩) := by
      dsimp [I]; split_ifs <;> norm_num
    rw [FLSolution.cost_eq, facilityCost_eq]
    have hsum_ge : I.openCost (T.assign ⟨1⟩) ≤ ∑ i ∈ T.opened, I.openCost i :=
      Finset.single_le_sum (fun i hi => I.openCost_nonneg i (hT.opened_subset hi)) hmem
    linarith [serviceCost_nonneg I.clients T.assign]
  have hS₁_cost : S₁.cost I.toFLInstance = 12 := by
    rw [ConFLSolution.cost_eq, FLSolution.cost_eq, facilityCost_eq, serviceCost_eq,
      lineTree012_sumCost]
    have hf : ∑ i ∈ S₁.opened, I.openCost i = 9 := by
      dsimp only [S₁]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [I]; norm_num
    have hs : ∑ j ∈ I.clients, dist (S₁.assign j) j = 1 := by
      dsimp only [I]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [S₁, LineLoc.dist_eq]
      norm_num
    linarith
  have hS₂_cost : S₂.cost I.toFLInstance = 8 := by
    rw [FLSolution.cost_eq, facilityCost_eq, serviceCost_eq]
    have hf : ∑ i ∈ S₂.opened, I.openCost i = 6 := by
      dsimp only [S₂]
      rw [Finset.sum_pair (by decide)]
      simp [I]; norm_num
    have hs : ∑ j ∈ I.clients, dist (S₂.assign j) j = 2 := by
      dsimp only [I]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [S₂, LineLoc.dist_eq]
      norm_num
    linarith
  have hS₁_approx : ∀ T : ConFLSolution LineLoc, T.IsConFLFeasible I.toFLInstance →
      S₁.cost I.toFLInstance ≤ 10 * T.cost I.toFLInstance := by
    intro T hT
    have h2 : 2 ≤ T.cost I.toFLInstance := by
      rw [ConFLSolution.cost_eq]
      linarith [hfl_ge_two T.toFLSolution hT.toFL, steinerSumCost_nonneg T.tree]
    linarith
  have hS₂_approx : ∀ T : FLSolution LineLoc, T.IsCkFLFeasible I →
      S₂.cost I.toFLInstance ≤ 10 * T.cost I.toFLInstance := by
    intro T hT
    have h2 := hfl_ge_two T hT.toCFL.toFL
    linarith
  have hthm := thm_ConCkFL I (by norm_num) S₁ S₂ hS₁ hS₁_approx hS₂ hS₂_approx
  exact ⟨I, S₁, S₂, hS₁, by decide, by decide, rfl, hS₂, hS₁_approx, hS₂_approx,
    hthm.1, hthm.2⟩

/-- Joint-hypothesis non-vacuity witness for **Theorem 2 (`thm_ConCkC`)** on `LineLoc` with
`k = 2`, non-uniform capacities, and positive optimal bottleneck cost `≥ 1`. -/
theorem witness_thm_ConCkC :
    ∃ (I : KCenterInstance LineLoc) (S_ckc : FLSolution LineLoc) (S_conkc : ConFLSolution LineLoc)
      (hS_conkc : S_conkc.IsConkCFeasible I),
      S_ckc.IsCkCFeasible I ∧
      (∀ T : FLSolution LineLoc, T.IsCkCFeasible I →
        S_ckc.kCenterCost I ≤ 2 * T.kCenterCost I) ∧
      (∀ T : ConFLSolution LineLoc, T.IsConkCFeasible I →
        S_conkc.kCenterBottleneckCost I ≤ 3 * T.kCenterBottleneckCost I) ∧
      (combineConCap I.clients S_conkc S_ckc
        hS_conkc.assign_mem hS_conkc.isSteinerTree).IsConCkCFeasible I ∧
      ∀ opt : ConFLSolution LineLoc, opt.IsConCkCFeasible I →
        (combineConCap I.clients S_conkc S_ckc
          hS_conkc.assign_mem hS_conkc.isSteinerTree).kCenterBottleneckCost I ≤
          (2 * 2 + 3) * opt.kCenterBottleneckCost I := by
  let I : KCenterInstance LineLoc :=
    { facilities := {⟨0⟩, ⟨1⟩, ⟨2⟩}
      clients := {⟨1⟩, ⟨2⟩, ⟨3⟩}
      capacity := fun x => if x = ⟨1⟩ then 1 else 2
      cardBound := 2 }
  let S_ckc : FLSolution LineLoc :=
    { opened := {⟨0⟩, ⟨2⟩}
      assign := fun j => if j = ⟨1⟩ then ⟨0⟩ else ⟨2⟩ }
  let S_conkc : ConFLSolution LineLoc :=
    { opened := {⟨1⟩, ⟨2⟩}
      assign := fun j => if j = ⟨1⟩ then ⟨1⟩ else ⟨2⟩
      tree := lineTree012 }
  have hS_ckc : S_ckc.IsCkCFeasible I := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro j hj
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [S_ckc]
    · intro i hi
      simp only [S_ckc, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hc : clientLoad I.clients S_ckc.assign ⟨0⟩ = 1 := by rw [clientLoad_eq]; decide
        rw [hc]; simp [I]
      · have hc : clientLoad I.clients S_ckc.assign ⟨2⟩ = 2 := by rw [clientLoad_eq]; decide
        rw [hc]; simp [I]
    · have hc : S_ckc.opened.card = 2 := by decide
      rw [hc]; simp [I]
  have hS_conkc : S_conkc.IsConkCFeasible I := by
    refine ⟨by decide, ?_, by decide,
      lineTree012_isSteinerTree.mono_terminals (by decide)⟩
    intro j hj
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [S_conkc]
  -- Client `⟨3⟩` is not in `I.facilities = {0, 1, 2}`, so every feasible assignment has radius ≥ 1.
  have hrad_ge_one : ∀ T : FLSolution LineLoc, T.opened ⊆ I.facilities →
      (∀ j ∈ I.clients, T.assign j ∈ T.opened) → 1 ≤ serviceRadius I.clients T.assign := by
    intro T hsub hass
    have hmem : T.assign ⟨3⟩ ∈ I.facilities := hsub (hass ⟨3⟩ (by simp [I]))
    have hle := dist_le_serviceRadius (clients := I.clients) (assign := T.assign) (j := ⟨3⟩)
      (by simp [I])
    have hd : 1 ≤ dist (T.assign ⟨3⟩) ⟨3⟩ := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> (rw [h, LineLoc.dist_eq]; norm_num)
    linarith
  have hS_ckc_rad : S_ckc.kCenterCost I ≤ 1 := by
    rw [FLSolution.kCenterCost_eq, serviceRadius_le_iff (by norm_num)]
    intro j hj
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> (simp only [S_ckc, LineLoc.dist_eq]; norm_num)
  have hS_conkc_cost : S_conkc.kCenterBottleneckCost I ≤ 2 := by
    rw [ConFLSolution.kCenterBottleneckCost_eq]
    have hrad : serviceRadius I.clients S_conkc.assign ≤ 1 := by
      rw [serviceRadius_le_iff (by norm_num)]
      intro j hj
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> (simp only [S_conkc, LineLoc.dist_eq]; norm_num)
    linarith [lineTree012_maxCost]
  have hS_ckc_approx : ∀ T : FLSolution LineLoc, T.IsCkCFeasible I →
      S_ckc.kCenterCost I ≤ 2 * T.kCenterCost I := by
    intro T hT
    have h1 := hrad_ge_one T hT.opened_subset hT.assign_mem
    rw [FLSolution.kCenterCost_eq] at hS_ckc_rad ⊢
    rw [FLSolution.kCenterCost_eq]
    linarith
  have hS_conkc_approx : ∀ T : ConFLSolution LineLoc, T.IsConkCFeasible I →
      S_conkc.kCenterBottleneckCost I ≤ 3 * T.kCenterBottleneckCost I := by
    intro T hT
    have h1 := hrad_ge_one T.toFLSolution hT.opened_subset hT.assign_mem
    have h2 := steinerMaxCost_nonneg T.tree
    rw [ConFLSolution.kCenterBottleneckCost_eq] at hS_conkc_cost ⊢
    rw [ConFLSolution.kCenterBottleneckCost_eq]
    linarith
  have hthm := thm_ConCkC I (by norm_num) S_ckc S_conkc hS_ckc hS_ckc_approx
    hS_conkc hS_conkc_approx
  exact ⟨I, S_ckc, S_conkc, hS_conkc, hS_ckc, hS_ckc_approx, hS_conkc_approx,
    hthm.1, hthm.2⟩

/-- Joint-hypothesis non-vacuity witness for **Theorem 3 (`thm_ConCPFL`)** on `LineLoc` with
disjoint penalty-paying clients (`{3}` in `S₁`, `{2}` in `S₂`) and jointly served client `1`. -/
theorem witness_thm_ConCPFL :
    ∃ (I : CPFLInstance LineLoc) (S₁ : ConPFLSolution LineLoc) (S₂ : PFLSolution LineLoc)
      (hS₁ : S₁.IsConPFLFeasible I.toPFLInstance),
      S₁.penaltyClients ≠ S₂.penaltyClients ∧
      S₂.IsCPFLFeasible I ∧
      (∀ T : ConPFLSolution LineLoc, T.IsConPFLFeasible I.toPFLInstance →
        S₁.cost I.toPFLInstance ≤ 12 * T.cost I.toPFLInstance) ∧
      (∀ T : PFLSolution LineLoc, T.IsCPFLFeasible I →
        S₂.cost I.toPFLInstance ≤ 12 * T.cost I.toPFLInstance) ∧
      (combineConCapPrize I.clients S₁ S₂ hS₁.toPFL.assign_mem hS₁.isSteinerTree).IsConCPFLFeasible
        I ∧
      ∀ opt : ConPFLSolution LineLoc, opt.IsConCPFLFeasible I →
        (combineConCapPrize I.clients S₁ S₂ hS₁.toPFL.assign_mem hS₁.isSteinerTree).cost
          I.toPFLInstance ≤ (12 + 2 * 12) * opt.cost I.toPFLInstance := by
  let I : CPFLInstance LineLoc :=
    { facilities := {⟨0⟩, ⟨1⟩, ⟨2⟩}
      clients := {⟨1⟩, ⟨2⟩, ⟨3⟩}
      openCost := fun _ => 2
      openCost_nonneg := fun _ _ => by norm_num
      penalty := fun x => if x = ⟨3⟩ then 1 else 5
      penalty_nonneg := fun x _ => by split_ifs <;> norm_num
      capacity := fun _ => 2 }
  let S₁ : ConPFLSolution LineLoc :=
    { opened := {⟨1⟩, ⟨2⟩}
      penaltyClients := {⟨3⟩}
      assign := id
      tree := lineTree012 }
  let S₂ : PFLSolution LineLoc :=
    { opened := {⟨0⟩}
      penaltyClients := {⟨2⟩}
      assign := fun _ => ⟨0⟩ }
  have hS₁ : S₁.IsConPFLFeasible I.toPFLInstance := by
    refine ⟨⟨by decide, by decide, ?_⟩, lineTree012_isSteinerTree.mono_terminals (by decide)⟩
    intro j hj hjP
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · simp [S₁]
    · simp [S₁]
    · exact False.elim (hjP (by simp [S₁]))
  have hS₂ : S₂.IsCPFLFeasible I := by
    refine ⟨⟨by decide, by decide, fun _ _ _ => by simp [S₂]⟩, ?_⟩
    intro i hi
    simp only [S₂, Finset.mem_singleton] at hi
    subst hi
    have hserv : servedClients I.clients S₂.penaltyClients = {⟨1⟩, ⟨3⟩} := by
      rw [servedClients_eq_sdiff]; dsimp only [I, S₂]; decide
    rw [hserv, clientLoad_eq]
    have hc : (({⟨1⟩, ⟨3⟩} : Finset LineLoc).filter
        fun _ => (⟨0⟩ : LineLoc) = ⟨0⟩).card = 2 := by decide
    dsimp [S₂]; rw [hc]; simp [I]
  -- Every feasible PFL solution on `I` has cost ≥ 1 (client `3` either pays penalty 1 or is
  -- served at distance ≥ 1 from `{0, 1, 2}`).
  have hpfl_ge_one : ∀ T : PFLSolution LineLoc, T.IsPFLFeasible I.toPFLInstance →
      1 ≤ T.cost I.toPFLInstance := by
    intro T hT
    rw [PFLSolution.cost_eq, facilityCost_eq, serviceCost_eq, penaltyCost_eq]
    have hfac0 : 0 ≤ ∑ i ∈ T.opened, I.openCost i :=
      Finset.sum_nonneg fun i hi => I.openCost_nonneg i (hT.opened_subset hi)
    have hserv0 : 0 ≤ ∑ j ∈ servedClients I.clients T.penaltyClients, dist (T.assign j) j :=
      Finset.sum_nonneg fun _ _ => dist_nonneg
    have hpen0 : 0 ≤ ∑ j ∈ T.penaltyClients, I.penalty j :=
      Finset.sum_nonneg fun j hj => I.penalty_nonneg j (hT.penalty_subset hj)
    by_cases h3P : (⟨3⟩ : LineLoc) ∈ T.penaltyClients
    · have hle : I.penalty ⟨3⟩ ≤ ∑ j ∈ T.penaltyClients, I.penalty j :=
        Finset.single_le_sum (fun j hj => I.penalty_nonneg j (hT.penalty_subset hj)) h3P
      have hp3 : I.penalty ⟨3⟩ = 1 := by simp [I]
      linarith
    · have h3serv : (⟨3⟩ : LineLoc) ∈ servedClients I.clients T.penaltyClients :=
        mem_servedClients_iff.2 ⟨by simp [I], h3P⟩
      have h3fac : T.assign ⟨3⟩ ∈ I.facilities :=
        hT.opened_subset (hT.assign_mem ⟨3⟩ (by simp [I]) h3P)
      have hd : 1 ≤ dist (T.assign ⟨3⟩) ⟨3⟩ := by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at h3fac
        rcases h3fac with h | h | h <;> (rw [h, LineLoc.dist_eq]; norm_num)
      have hle : dist (T.assign ⟨3⟩) ⟨3⟩ ≤
          ∑ j ∈ servedClients I.clients T.penaltyClients, dist (T.assign j) j :=
        Finset.single_le_sum (f := fun j => dist (T.assign j) j)
          (fun _ _ => dist_nonneg) h3serv
      linarith
  have hS₁_cost : S₁.cost I.toPFLInstance = 7 := by
    rw [ConPFLSolution.cost_eq, PFLSolution.cost_eq, facilityCost_eq, serviceCost_eq,
      penaltyCost_eq, lineTree012_sumCost]
    have hf : ∑ i ∈ S₁.opened, I.openCost i = 4 := by
      dsimp only [S₁]; rw [Finset.sum_pair (by decide)]; simp [I]; norm_num
    have hserv_eq : servedClients I.clients S₁.penaltyClients = {⟨1⟩, ⟨2⟩} := by
      rw [servedClients_eq_sdiff]; dsimp only [I, S₁]; decide
    have hs : ∑ j ∈ servedClients I.clients S₁.penaltyClients, dist (S₁.assign j) j = 0 := by
      rw [hserv_eq, Finset.sum_pair (by decide)]; simp [S₁]
    have hp : ∑ j ∈ S₁.penaltyClients, I.penalty j = 1 := by simp [S₁, I]
    linarith
  have hS₂_cost : S₂.cost I.toPFLInstance = 11 := by
    rw [PFLSolution.cost_eq, facilityCost_eq, serviceCost_eq, penaltyCost_eq]
    have hf : ∑ i ∈ S₂.opened, I.openCost i = 2 := by simp [S₂, I]
    have hserv_eq : servedClients I.clients S₂.penaltyClients = {⟨1⟩, ⟨3⟩} := by
      rw [servedClients_eq_sdiff]; dsimp only [I, S₂]; decide
    have hs : ∑ j ∈ servedClients I.clients S₂.penaltyClients, dist (S₂.assign j) j = 4 := by
      rw [hserv_eq, Finset.sum_pair (by decide)]
      simp only [S₂, LineLoc.dist_eq]; norm_num
    have hp : ∑ j ∈ S₂.penaltyClients, I.penalty j = 5 := by simp [S₂, I]
    linarith
  have hS₁_approx : ∀ T : ConPFLSolution LineLoc, T.IsConPFLFeasible I.toPFLInstance →
      S₁.cost I.toPFLInstance ≤ 12 * T.cost I.toPFLInstance := by
    intro T hT
    have hT_ge : 1 ≤ T.cost I.toPFLInstance := by
      rw [ConPFLSolution.cost_eq]
      linarith [hpfl_ge_one T.toPFLSolution hT.toPFL, steinerSumCost_nonneg T.tree]
    linarith
  have hS₂_approx : ∀ T : PFLSolution LineLoc, T.IsCPFLFeasible I →
      S₂.cost I.toPFLInstance ≤ 12 * T.cost I.toPFLInstance := by
    intro T hT
    linarith [hpfl_ge_one T hT.toPFL]
  have hthm := thm_ConCPFL I (by norm_num) S₁ S₂ hS₁ hS₁_approx hS₂ hS₂_approx
  exact ⟨I, S₁, S₂, hS₁, by decide, hS₂, hS₁_approx, hS₂_approx, hthm.1, hthm.2⟩

/-- Joint-hypothesis non-vacuity witness for **Lemma 1 (`lemma_fs_confl`)**: a strictly fractional
`ConPFLLPSol` on `LineLoc` (`z*_1 = 1/4, z*_2 = 0, z*_3 = 3/4`, `x*_{0,1} = 1/2, x*_{1,1} = 1/4`)
with nonempty thresholded penalty set `{3}` and nonempty surviving client set `{1, 2}`. -/
theorem witness_lemma_fs_confl :
    ∃ (I : PFLInstance LineLoc) (ρ : ConPFLLPSol LineLoc),
      (⟨0⟩ : LineLoc) ∈ I.facilities ∧
      ρ.IsFeasible I ⟨0⟩ ∧
      (⟨3⟩ : LineLoc) ∈ thresholdPenaltyClients I ρ ∧
      (⟨1⟩ : LineLoc) ∈ (reducedConFLInstance I ρ).clients ∧
      (⟨2⟩ : LineLoc) ∈ (reducedConFLInstance I ρ).clients ∧
      (roundedConFLLPSol I ρ).IsFeasible (reducedConFLInstance I ρ) ⟨0⟩ ∧
      (roundedConFLLPSol I ρ).cost (reducedConFLInstance I ρ) ≤
        2 * ((∑ i ∈ I.facilities, I.openCost i * ρ.w i) +
          (∑ i ∈ I.facilities, ∑ j ∈ (reducedConFLInstance I ρ).clients, dist i j * ρ.x i j) +
          (∑ e ∈ completeEdges (V := LineLoc), edgeDist e * ρ.y e)) := by
  let I : PFLInstance LineLoc :=
    { facilities := {⟨0⟩, ⟨1⟩}
      clients := {⟨1⟩, ⟨2⟩, ⟨3⟩}
      openCost := fun _ => 2
      openCost_nonneg := fun _ _ => by norm_num
      penalty := fun _ => 4
      penalty_nonneg := fun _ _ => by norm_num }
  let ρ : ConPFLLPSol LineLoc :=
    { w := fun i => if i = ⟨0⟩ then 1 else 1
      x := fun i j =>
        if j = ⟨1⟩ then (if i = ⟨0⟩ then (1 : ℝ) / 2 else 1 / 4)
        else if j = ⟨2⟩ then (if i = ⟨0⟩ then 1 / 2 else 1 / 2)
        else (if i = ⟨0⟩ then 1 / 4 else 0)
      y := fun e => if e = s(⟨0⟩, ⟨1⟩) then 1 / 2 else 0
      z := fun j => if j = ⟨1⟩ then 1 / 4 else if j = ⟨2⟩ then 0 else 3 / 4 }
  have hρ : ρ.IsFeasible I ⟨0⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      dsimp only [I]
      rw [Finset.sum_pair (by decide)]
      rcases hj with rfl | rfl | rfl <;> (simp only [ρ]; norm_num)
    · intro i _ j _
      dsimp only [ρ]
      split_ifs <;> norm_num
    · simp [ρ]
    · intro S h0S j hj
      by_cases h1S : (⟨1⟩ : LineLoc) ∈ S
      · have hcut : s((⟨0⟩ : LineLoc), ⟨1⟩) ∈ cutEdges S :=
          mem_cutEdges_mk_iff.2 (Or.inr ⟨h1S, h0S⟩)
        have hrhs : (1 : ℝ) / 2 ≤ ∑ e ∈ cutEdges S, ρ.y e := by
          have hy_eq : (1 : ℝ) / 2 = ρ.y s(⟨0⟩, ⟨1⟩) := by simp [ρ]
          rw [hy_eq]
          exact Finset.single_le_sum (fun e _ => by dsimp [ρ]; split_ifs <;> norm_num) hcut
        have hsub : interFinset I.facilities S = {⟨1⟩} := by
          ext x
          simp only [mem_interFinset_iff, I, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxS⟩
            · exact False.elim (h0S hxS)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1S⟩
        rw [hsub, Finset.sum_singleton]
        have hlhs : ρ.x ⟨1⟩ j ≤ 1 / 2 := by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> (simp only [ρ]; norm_num)
        exact hlhs.trans hrhs
      · have hemp : interFinset I.facilities S = ∅ := by
          ext x
          simp only [mem_interFinset_iff, I, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hxS⟩
          · exact h0S hxS
          · exact h1S hxS
        rw [hemp, Finset.sum_empty]
        exact Finset.sum_nonneg fun e _ => by dsimp [ρ]; split_ifs <;> norm_num
    · intro i _; dsimp [ρ]; split_ifs <;> norm_num
    · intro i _ j _; dsimp [ρ]; split_ifs <;> norm_num
    · intro e _; dsimp [ρ]; split_ifs <;> norm_num
    · intro j _; dsimp [ρ]; split_ifs <;> norm_num
  have hlem := lemma_fs_confl I ρ hρ
  refine ⟨I, ρ, by simp [I], hρ, ?_, ?_, ?_, hlem.1, hlem.2⟩
  · rw [mem_thresholdPenaltyClients_iff]
    exact ⟨by simp [I], by simp only [ρ]; norm_num⟩
  · rw [reducedConFLInstance_clients, mem_servedClients_iff]
    refine ⟨by simp [I], ?_⟩
    rw [mem_thresholdPenaltyClients_iff]
    simp only [ρ]; norm_num
  · rw [reducedConFLInstance_clients, mem_servedClients_iff]
    refine ⟨by simp [I], ?_⟩
    rw [mem_thresholdPenaltyClients_iff]
    simp only [ρ]; norm_num

/-- Joint-hypothesis non-vacuity witness for **Theorem 4 (`thm_ConPFL`)** on `LineLoc` with an
explicit LP-based `α = 4` `ConFL` solver. -/
theorem witness_thm_ConPFL :
    ∃ (I : PFLInstance LineLoc) (S : ConPFLSolution LineLoc),
      I.facilities.card = 2 ∧ I.clients.card = 2 ∧
      S.IsConPFLFeasible I ∧
      ∀ opt : ConPFLSolution LineLoc, opt.IsConPFLFeasible I →
        S.cost I ≤ 2 * (4 : ℝ) * opt.cost I := by
  let I : PFLInstance LineLoc :=
    { facilities := {⟨0⟩, ⟨1⟩}
      clients := {⟨1⟩, ⟨2⟩}
      openCost := fun _ => 1
      openCost_nonneg := fun _ _ => by norm_num
      penalty := fun _ => 5
      penalty_nonneg := fun _ _ => by norm_num }
  have hT01_disj : Disjoint (({⟨1⟩} : Finset LineLoc) : Set LineLoc)
      ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨0⟩ : LineLoc)).verts := by
    rw [Set.disjoint_left]
    intro x hx hmem
    rw [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hmem
    subst hmem; simp at hx
  have hT01_att : ∀ i ∈ ({⟨1⟩} : Finset LineLoc),
      (fun _ : LineLoc => (⟨0⟩ : LineLoc)) i ∈
        ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨0⟩ : LineLoc)).verts :=
    fun _ _ => by simp
  let T01 : (⊤ : SimpleGraph LineLoc).Subgraph :=
    attachLeaves ((⊤ : SimpleGraph LineLoc).singletonSubgraph (⟨0⟩ : LineLoc)) {⟨1⟩}
      (fun _ => ⟨0⟩) hT01_disj hT01_att
  have hT01 : IsSteinerTree ({⟨0⟩, ⟨1⟩} : Finset LineLoc) T01 := by
    have hst := attachLeaves_isSteinerTree (isSteinerTree_singleton (⟨0⟩ : LineLoc)) {⟨1⟩}
      (fun _ => ⟨0⟩) hT01_disj hT01_att
    have hu : ({⟨0⟩} : Finset LineLoc) ∪ {⟨1⟩} = {⟨0⟩, ⟨1⟩} := by decide
    rwa [hu] at hst
  have hT01_cost : steinerSumCost T01 = 1 := by
    dsimp only [T01]
    rw [steinerSumCost_attachLeaves, steinerSumCost_singleton (⟨0⟩ : LineLoc), zero_add,
      Finset.sum_singleton, LineLoc.dist_eq]
    norm_num
  let solveConFL : ∀ (v : LineLoc) (clients' : Finset LineLoc),
      v ∈ I.facilities → clients' ⊆ I.clients → ConFLSolution LineLoc :=
    fun _ _ _ _ => { opened := {⟨0⟩, ⟨1⟩}, assign := fun _ => ⟨1⟩, tree := T01 }
  have hfeas : ∀ (v : LineLoc) (clients' : Finset LineLoc) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients),
      (solveConFL v clients' hv hc).IsConFLFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } := by
    intro _ _ _ _
    exact ⟨⟨Finset.Subset.rfl, fun _ _ => by simp [solveConFL]⟩, hT01⟩
  have happrox : ∀ (v : LineLoc) (clients' : Finset LineLoc) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients) (ρ' : ConFLLPSol LineLoc),
      ρ'.IsFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } v →
      (solveConFL v clients' hv hc).cost
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } ≤
        (4 : ℝ) * ρ'.cost
          { facilities := I.facilities
            clients := clients'
            openCost := I.openCost
            openCost_nonneg := I.openCost_nonneg } := by
    intro v clients' hv hc ρ' hρ'
    have hcost_le_four : (solveConFL v clients' hv hc).cost
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } ≤ 4 := by
      rw [ConFLSolution.cost_eq, FLSolution.cost_eq, facilityCost_eq, serviceCost_eq]
      dsimp only [solveConFL]
      rw [hT01_cost]
      have hf : ∑ i ∈ ({⟨0⟩, ⟨1⟩} : Finset LineLoc), I.openCost i = 2 := by
        rw [Finset.sum_pair (by decide)]; simp [I]; norm_num
      have hs : ∑ j ∈ clients', dist (⟨1⟩ : LineLoc) j ≤ 1 := by
        calc
          ∑ j ∈ clients', dist (⟨1⟩ : LineLoc) j
              ≤ ∑ j ∈ I.clients, dist (⟨1⟩ : LineLoc) j :=
            Finset.sum_le_sum_of_subset_of_nonneg hc fun _ _ _ => dist_nonneg
          _ = 1 := by
            dsimp only [I]
            rw [Finset.sum_pair (by decide), LineLoc.dist_eq, LineLoc.dist_eq]
            norm_num
      linarith
    have hlp_ge_one : 1 ≤ ρ'.cost
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } := by
      rw [ConFLLPSol.cost_eq]
      have hfac_ge : 1 ≤ ∑ i ∈ I.facilities, I.openCost i * ρ'.w i := by
        have hv_val : (1 : ℝ) = I.openCost v * ρ'.w v := by
          rw [hρ'.root_open]; simp [I]
        rw [hv_val]
        exact Finset.single_le_sum
          (fun i hi => mul_nonneg (I.openCost_nonneg i hi) (hρ'.w_bounds i hi).1) hv
      have hserv_ge : 0 ≤ ∑ i ∈ I.facilities, ∑ j ∈ clients', dist i j * ρ'.x i j :=
        Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
          mul_nonneg dist_nonneg (hρ'.x_bounds i hi j hj).1
      have hconn_ge : 0 ≤ ∑ e ∈ completeEdges (V := LineLoc), edgeDist e * ρ'.y e :=
        Finset.sum_nonneg fun e he => mul_nonneg (edgeDist_nonneg e) (hρ'.y_bounds e he).1
      linarith
    linarith
  obtain ⟨S, hS_feas, hS_approx⟩ := thm_ConPFL I (by norm_num) solveConFL hfeas happrox
  exact ⟨I, S, by decide, by decide, hS_feas, hS_approx⟩

/-- Joint-hypothesis non-vacuity witness for **Theorem 5 (`thm_CPFL`)** on `LineLoc`, exercising a
genuinely misaligned dummy-facility `CFL` solution (`dummy 1` is opened and serves `orig 2`, while
`orig 1` is served by `orig 0`). -/
theorem witness_thm_CPFL :
    ∃ (I : CPFLInstance LineLoc) (S_cfl : FLSolution (DummyLoc LineLoc)) (S : PFLSolution LineLoc),
      DummyLoc.dummy ⟨1⟩ ∈ S_cfl.opened ∧
      S_cfl.assign (DummyLoc.orig ⟨1⟩) ≠ DummyLoc.dummy ⟨1⟩ ∧
      S_cfl.IsCFLFeasible I.toCFLInstance ∧
      S.IsCPFLFeasible I ∧
      ∀ opt : PFLSolution LineLoc, opt.IsCPFLFeasible I →
        S.cost I.toPFLInstance ≤ 8 * opt.cost I.toPFLInstance := by
  let I : CPFLInstance LineLoc :=
    { facilities := {⟨0⟩}
      clients := {⟨1⟩, ⟨2⟩}
      openCost := fun _ => 2
      openCost_nonneg := fun _ _ => by norm_num
      penalty := fun _ => 3
      penalty_nonneg := fun _ _ => by norm_num
      capacity := fun _ => 1 }
  -- Misaligned feasible CFL solution on `I.toCFLInstance`: opens `orig 0` and `dummy 1`,
  -- assigns `orig 1 ↦ orig 0` (dist 1) and `orig 2 ↦ dummy 1` (dist 1); cost = 2 + 3 + 1 + 1 = 7.
  let S_cfl : FLSolution (DummyLoc LineLoc) :=
    { opened := {DummyLoc.orig ⟨0⟩, DummyLoc.dummy ⟨1⟩}
      assign := fun x => if x = DummyLoc.orig ⟨1⟩ then DummyLoc.orig ⟨0⟩ else DummyLoc.dummy ⟨1⟩ }
  have hS_feas : S_cfl.IsCFLFeasible I.toCFLInstance := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f hf
      simp only [S_cfl, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact mem_toCFLInstance_facilities_orig.2 (by simp [I])
      · exact mem_toCFLInstance_facilities_dummy.2 (by simp [I])
    · intro x hx
      rcases mem_toCFLInstance_clients_iff.1 hx with ⟨j, hj, rfl⟩
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [S_cfl]
    · intro f hf
      simp only [S_cfl, Finset.mem_insert, Finset.mem_singleton] at hf
      have hcli : I.toCFLInstance.clients = {DummyLoc.orig ⟨1⟩, DummyLoc.orig ⟨2⟩} := by
        ext x
        simp only [mem_toCFLInstance_clients_iff, I, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨⟨1⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
      have hne12 : DummyLoc.orig (⟨1⟩ : LineLoc) ≠ DummyLoc.orig ⟨2⟩ := by
        intro h; exact (by decide : (⟨1⟩ : LineLoc) ≠ ⟨2⟩) (DummyLoc.orig_injective h)
      have hne_od : DummyLoc.orig (⟨0⟩ : LineLoc) ≠ DummyLoc.dummy ⟨1⟩ := by
        intro h; cases h
      rcases hf with rfl | rfl
      · rw [toCFLInstance_capacity_orig, hcli, clientLoad_eq]
        have hfilt : (({DummyLoc.orig ⟨1⟩, DummyLoc.orig ⟨2⟩} : Finset (DummyLoc LineLoc)).filter
            fun x => S_cfl.assign x = DummyLoc.orig ⟨0⟩) = {DummyLoc.orig ⟨1⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S_cfl]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · rfl
            · simp [hne12.symm, hne_od.symm] at h
          · rintro rfl; simp
        rw [hfilt, Finset.card_singleton]; simp [I]
      · rw [toCFLInstance_capacity_dummy, hcli, clientLoad_eq]
        have hfilt : (({DummyLoc.orig ⟨1⟩, DummyLoc.orig ⟨2⟩} : Finset (DummyLoc LineLoc)).filter
            fun x => S_cfl.assign x = DummyLoc.dummy ⟨1⟩) = {DummyLoc.orig ⟨2⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S_cfl]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · simp [hne_od] at h
            · rfl
          · rintro rfl; simp [hne12.symm]
        rw [hfilt, Finset.card_singleton]; norm_num
  -- Every feasible CFL solution on `I.toCFLInstance` opens at least one facility (cost ≥ 2).
  have hS_approx : ∀ T : FLSolution (DummyLoc LineLoc), T.IsCFLFeasible I.toCFLInstance →
      S_cfl.cost I.toCFLInstance.toFLInstance ≤ 8 * T.cost I.toCFLInstance.toFLInstance := by
    intro T hT
    have hS_cost : S_cfl.cost I.toCFLInstance.toFLInstance = 7 := by
      rw [FLSolution.cost_eq, facilityCost_eq, serviceCost_eq]
      have hne_od : DummyLoc.orig (⟨0⟩ : LineLoc) ≠ DummyLoc.dummy ⟨1⟩ := by
        intro h; cases h
      have hne12 : DummyLoc.orig (⟨1⟩ : LineLoc) ≠ DummyLoc.orig ⟨2⟩ := by
        intro h; exact (by decide : (⟨1⟩ : LineLoc) ≠ ⟨2⟩) (DummyLoc.orig_injective h)
      have hf : ∑ f ∈ S_cfl.opened, I.toCFLInstance.toFLInstance.openCost f = 5 := by
        dsimp only [S_cfl]
        rw [Finset.sum_pair hne_od, toCFLInstance_openCost_orig, toCFLInstance_openCost_dummy]
        simp [I]; norm_num
      have hcli :
          I.toCFLInstance.toFLInstance.clients = {DummyLoc.orig ⟨1⟩, DummyLoc.orig ⟨2⟩} := by
        ext x
        simp only [mem_toCFLInstance_clients_iff, I, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨⟨1⟩, Or.inl rfl, rfl⟩
          · exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
      have hs : ∑ x ∈ I.toCFLInstance.toFLInstance.clients, dist (S_cfl.assign x) x = 2 := by
        rw [hcli, Finset.sum_pair hne12]
        simp only [S_cfl, hne12.symm, ↓reduceIte, DummyLoc.dist_eq, DummyLoc.proj_orig,
          DummyLoc.proj_dummy, LineLoc.dist_eq]
        norm_num
      linarith
    have hT_ge : 2 ≤ T.cost I.toCFLInstance.toFLInstance := by
      have hmem : T.assign (DummyLoc.orig ⟨1⟩) ∈ T.opened :=
        hT.toFL.assign_mem (DummyLoc.orig ⟨1⟩)
          (mem_toCFLInstance_clients_iff.2 ⟨⟨1⟩, by simp [I], rfl⟩)
      have hopen_ge : 2 ≤ I.toCFLInstance.toFLInstance.openCost (T.assign (DummyLoc.orig ⟨1⟩)) := by
        cases hval : T.assign (DummyLoc.orig ⟨1⟩) with
        | orig i => rw [toCFLInstance_openCost_orig]
        | dummy j => rw [toCFLInstance_openCost_dummy]; dsimp only [I]; norm_num
      rw [FLSolution.cost_eq, facilityCost_eq]
      have hle := Finset.single_le_sum
        (fun f hf => I.toCFLInstance.openCost_nonneg f (hT.toFL.opened_subset hf)) hmem
      linarith [serviceCost_nonneg I.toCFLInstance.clients T.assign]
    linarith
  obtain ⟨S, hS_cpfl, hS_bound⟩ := thm_CPFL I S_cfl hS_feas hS_approx
  exact ⟨I, S_cfl, S, by simp [S_cfl], by simp [S_cfl], hS_feas, hS_cpfl, hS_bound⟩

/-- Exact verification of the numerical approximation ratios reported in Tables 1 and 2 of
Dabas and Gupta (`arXiv:2202.06262`). -/
theorem table_factor_identities :
    ((3.19 : ℝ) + 2 * 3 = 9.19) ∧
    ((3.19 : ℝ) + 2 * 5 = 13.19) ∧
    ((2 : ℝ) * 6 + 6 = 18) ∧
    ((2 : ℝ) * 9 + 6 = 24) ∧
    ((2 : ℝ) * 10.66 = 21.32) ∧
    ((21.32 : ℝ) + 2 * 5 = 31.32) := by
  norm_num

end Papers.arxiv_2202_06262
