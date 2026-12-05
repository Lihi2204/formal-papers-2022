module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12777.Switching
public import PaperLib.Combinatorics.Graph.Tree

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Parallel-Edge Counterexample, Mixed Trees, Fundamental Cycle Bases, and Switching Criteria

Parallel-edge multigraph counterexample to the reverse implication of Definition 3.1, three-way
switching on mixed trees and spanning forests, fundamental cycle bases with respect to a spanning
tree, the fundamental-cycle and cycle-weight characterizations of three-way switching, and
positivity, adapted from Sections 3 and 4 of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang,
*Hermitian adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.parallelSwitchCounterexampleGraph`,
  `Papers.arxiv_2206_12777.parallelSwitchCounterexampleLeft`,
  `Papers.arxiv_2206_12777.parallelSwitchCounterexampleRight`,
  `Papers.arxiv_2206_12777.areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching`: concrete
  3-vertex connected parallel-edge counterexample refuting the reverse implication of
  Definition 3.1 on multigraphs.
* `Papers.arxiv_2206_12777.MixedMultigraph.exists_switchingFn_of_isSpanningForest`,
  `Papers.arxiv_2206_12777.MixedMultigraph.IsForest.areThreeWaySwitching`,
  `Papers.arxiv_2206_12777.MixedMultigraph.IsTree.areThreeWaySwitching`: spanning-forest
  switching lemma and Lemma 3.4 without finiteness assumptions.
* `Papers.arxiv_2206_12777.fundamentalCycle`,
  `Papers.arxiv_2206_12777.fundamentalCycleBasis`,
  `Papers.arxiv_2206_12777.fundamentalCycle_injective`: fundamental cycle basis with respect to
  a spanning tree.
* `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_iff_forall_fundamentalCycle`:
  Lemma 4.2.
* `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq`:
  Theorem 3.3 (both connected and general multigraph versions).
* `Papers.arxiv_2206_12777.MixedMultigraph.IsPositiveCycle`,
  `Papers.arxiv_2206_12777.MixedMultigraph.IsPositive`,
  `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_ofGraph_iff_isPositive`,
  `Papers.arxiv_2206_12777.MixedMultigraph.areThreeWaySwitching_to_ofGraph_iff_isPositive`:
  positivity and Corollary 3.5.

## Source correspondence

* Section 3, Definition 3.1 `\label{sixm}` (lines 315–320):
  `parallelSwitchCounterexampleGraph`, `parallelSwitchCounterexampleLeft`,
  `parallelSwitchCounterexampleRight`, `areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching`.
* Section 3, Theorem 3.3 `\label{judge}` (lines 340–343):
  `MixedMultigraph.areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected`,
  `MixedMultigraph.areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq`.
* Section 3, Lemma 3.4 `\label{mtree}` (lines 376–386):
  `MixedMultigraph.exists_switchingFn_of_isSpanningForest`,
  `MixedMultigraph.IsForest.areThreeWaySwitching`,
  `MixedMultigraph.IsTree.areThreeWaySwitching`.
* Section 3, Corollary 3.5 `\label{cosunder}` (lines 422–427):
  `MixedMultigraph.IsPositiveCycle`, `MixedMultigraph.IsPositive`,
  `MixedMultigraph.areThreeWaySwitching_ofGraph_iff_isPositive`,
  `MixedMultigraph.areThreeWaySwitching_to_ofGraph_iff_isPositive`.
* Section 4, Fundamental cycle basis & Lemma 4.2 `\label{multijudge}` (lines 683–705):
  `fundamentalCycleStart`, `fundamentalCycle`, `fundamentalCycle_isCycle`,
  `mem_edges_fundamentalCycle`, `mem_edgeSet_tree_of_mem_edges_fundamentalCycle`,
  `fundamentalCycleBasis`, `mem_fundamentalCycleBasis_iff`,
  `fundamentalCycle_mem_fundamentalCycleBasis`, `fundamentalCycleBasis_isCycle`,
  `fundamentalCycle_injective`,
  `MixedMultigraph.areThreeWaySwitching_iff_forall_fundamentalCycle`.

## Formalization Notes

* Definition 3.1 `\label{sixm}` (lines 315–320) claims equivalence between matrix conjugation
  $N(M'') = D^{-1} N(M') D$ and edge-wise switching
  $N_{e''_{uv}} = D_{uu}^{-1} N_{e'_{uv}} D_{vv}$ for corresponding edges. While this holds for
  simple mixed graphs (`MixedMultigraph.IsSimple.areMatrixThreeWaySwitching_iff` in
  `Switching`), it fails on multigraphs with parallel mixed edges
  (`areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching`): swapping two parallel edges (one
  undirected and one directed) between vertices `0` and `1` in a `Fin 3` multigraph leaves
  $N(M'') = N(M')$ (witnessed by $D = I$), yet no diagonal matrix $D$ satisfies the edge-wise
  condition or preserves the weight of the 3-cycle through the swapped edge.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph

universe u v

section Counterexample

private def cExIsLink (e : Fin 4) (u v : Fin 3) : Prop :=
  ((e = 0 ∨ e = 1) ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
  (e = 2 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
  (e = 3 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)))

private theorem cExIsLink_symm : ∀ ⦃e : Fin 4⦄, e ∈ (Set.univ : Set (Fin 4)) →
    Std.Symm (cExIsLink e) := fun _ _ ↦ ⟨fun _ _ h ↦ by
  rcases h with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all [cExIsLink]⟩

/-- Underlying 3-vertex connected loopless multigraph on `Fin 3` with two parallel edges
(`0` and `1`) between vertices `0` and `1`, edge `2` between `1` and `2`, and edge `3` between
`2` and `0`. -/
def parallelSwitchCounterexampleGraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := cExIsLink
  isLink_symm := cExIsLink_symm
  eq_or_eq_of_isLink_of_isLink e u v w z h1 h2 := by
    fin_cases e <;> fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;>
      simp_all [cExIsLink]
  edge_mem_iff_exists_isLink e := by
    fin_cases e
    · exact ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, fun _ ↦ Set.mem_univ _⟩
    · exact ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, fun _ ↦ Set.mem_univ _⟩
    · exact ⟨fun _ ↦ ⟨1, 2, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩, fun _ ↦ Set.mem_univ _⟩
    · exact ⟨fun _ ↦ ⟨2, 0, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private theorem parallelSwitchCounterexampleGraph_loopless :
    parallelSwitchCounterexampleGraph.Loopless where
  not_isLoopAt e x h := by
    have hl : cExIsLink e x x := (Graph.isLink_self_iff).mp h
    fin_cases e <;> fin_cases x <;> simp [cExIsLink] at hl

/-- Mixed multigraph on `parallelSwitchCounterexampleGraph` where `0` is undirected, `1` is
directed `0 → 1`, and `2, 3` are undirected. -/
def parallelSwitchCounterexampleLeft : MixedMultigraph (Fin 3) (Fin 4) where
  underlyingGraph := parallelSwitchCounterexampleGraph
  isArc e u v := e = 1 ∧ u = 0 ∧ v = 1
  loopless := parallelSwitchCounterexampleGraph_loopless
  isArc_isLink _ _ _ h := by
    rcases h with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
  no_digon _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨_, h0, _⟩
    exact absurd h0 (by decide)

/-- Mixed multigraph on `parallelSwitchCounterexampleGraph` obtained by swapping the orientations
of the parallel edges `0` and `1`: `0` is directed `0 → 1`, while `1, 2, 3` are undirected. -/
def parallelSwitchCounterexampleRight : MixedMultigraph (Fin 3) (Fin 4) where
  underlyingGraph := parallelSwitchCounterexampleGraph
  isArc e u v := e = 0 ∧ u = 0 ∧ v = 1
  loopless := parallelSwitchCounterexampleGraph_loopless
  isArc_isLink _ _ _ h := by
    rcases h with ⟨rfl, rfl, rfl⟩
    exact Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  no_digon _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨_, h0, _⟩
    exact absurd h0 (by decide)

private theorem parallelSwitchCounterexample_connected :
    parallelSwitchCounterexampleGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have h01 : parallelSwitchCounterexampleGraph.IsLink 0 0 1 :=
    Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : parallelSwitchCounterexampleGraph.IsLink 2 1 2 :=
    Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  have h20 : parallelSwitchCounterexampleGraph.IsLink 3 2 0 :=
    Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (Set.mem_univ _)
    | exact h01.reachable | exact h01.symm.reachable
    | exact h12.reachable | exact h12.symm.reachable
    | exact h20.reachable | exact h20.symm.reachable

private theorem parallelSwitchCounterexample_hermitian_eq :
    ∀ u v : Fin 3,
      (parallelSwitchCounterexampleLeft.undirEdgeCount u v =
          parallelSwitchCounterexampleRight.undirEdgeCount u v) ∧
        (parallelSwitchCounterexampleLeft.arcCount u v =
          parallelSwitchCounterexampleRight.arcCount u v) := by
  intro a b
  rw [MixedMultigraph.undirEdgeCount_def, MixedMultigraph.undirEdgeCount_def,
    MixedMultigraph.arcCount_def, MixedMultigraph.arcCount_def]
  constructor
  · by_cases hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hL : {e | parallelSwitchCounterexampleLeft.isUndir e 0 1} = ({0} : Set (Fin 4)) := by
          ext e; fin_cases e <;> simp [MixedMultigraph.isUndir_iff,
            parallelSwitchCounterexampleLeft, parallelSwitchCounterexampleGraph, cExIsLink]
        have hR : {e | parallelSwitchCounterexampleRight.isUndir e 0 1} = ({1} : Set (Fin 4)) := by
          ext e; fin_cases e <;> simp [MixedMultigraph.isUndir_iff,
            parallelSwitchCounterexampleRight, parallelSwitchCounterexampleGraph, cExIsLink]
        rw [hL, hR, Set.ncard_singleton, Set.ncard_singleton]
      · have hL : {e | parallelSwitchCounterexampleLeft.isUndir e 1 0} = ({0} : Set (Fin 4)) := by
          ext e; fin_cases e <;> simp [MixedMultigraph.isUndir_iff,
            parallelSwitchCounterexampleLeft, parallelSwitchCounterexampleGraph, cExIsLink]
        have hR : {e | parallelSwitchCounterexampleRight.isUndir e 1 0} = ({1} : Set (Fin 4)) := by
          ext e; fin_cases e <;> simp [MixedMultigraph.isUndir_iff,
            parallelSwitchCounterexampleRight, parallelSwitchCounterexampleGraph, cExIsLink]
        rw [hL, hR, Set.ncard_singleton, Set.ncard_singleton]
    · have hLR : {e | parallelSwitchCounterexampleLeft.isUndir e a b} =
          {e | parallelSwitchCounterexampleRight.isUndir e a b} := by
        ext e
        fin_cases e <;> simp [MixedMultigraph.isUndir_iff, parallelSwitchCounterexampleLeft,
          parallelSwitchCounterexampleRight, parallelSwitchCounterexampleGraph, cExIsLink, hab]
      rw [hLR]
  · by_cases hab : a = 0 ∧ b = 1
    · rcases hab with ⟨rfl, rfl⟩
      have hL : {e | parallelSwitchCounterexampleLeft.isArc e 0 1} = ({1} : Set (Fin 4)) := by
        ext e; simp [parallelSwitchCounterexampleLeft]
      have hR : {e | parallelSwitchCounterexampleRight.isArc e 0 1} = ({0} : Set (Fin 4)) := by
        ext e; simp [parallelSwitchCounterexampleRight]
      rw [hL, hR, Set.ncard_singleton, Set.ncard_singleton]
    · have hL : {e | parallelSwitchCounterexampleLeft.isArc e a b} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ by
          simp only [Set.mem_ofPred_eq, parallelSwitchCounterexampleLeft] at he
          exact hab ⟨he.2.1, he.2.2⟩
      have hR : {e | parallelSwitchCounterexampleRight.isArc e a b} = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ by
          simp only [Set.mem_ofPred_eq, parallelSwitchCounterexampleRight] at he
          exact hab ⟨he.2.1, he.2.2⟩
      rw [hL, hR]

/-- Concrete 3-vertex connected parallel-edge counterexample to the claimed reverse equivalence of
Definition 3.1: `parallelSwitchCounterexampleLeft` and
`parallelSwitchCounterexampleRight` satisfy `AreMatrixThreeWaySwitching` (indeed their Hermitian
adjacency matrices are identical, witnessed by `D = I`), yet fail `AreThreeWaySwitching`. -/
theorem areMatrixThreeWaySwitching_not_iff_areThreeWaySwitching :
    parallelSwitchCounterexampleGraph.Connected ∧
      parallelSwitchCounterexampleLeft.underlyingGraph =
        parallelSwitchCounterexampleRight.underlyingGraph ∧
      parallelSwitchCounterexampleLeft.AreMatrixThreeWaySwitching
        parallelSwitchCounterexampleRight ∧
      ¬ parallelSwitchCounterexampleLeft.AreThreeWaySwitching
        parallelSwitchCounterexampleRight := by
  refine ⟨parallelSwitchCounterexample_connected, rfl,
    (MixedMultigraph.areMatrixThreeWaySwitching_def _ _).mpr ⟨rfl, fun _ ↦ 1, fun u v ↦ ?_⟩, ?_⟩
  · have hc1 := parallelSwitchCounterexample_hermitian_eq u.1 v.1
    have hc2 := parallelSwitchCounterexample_hermitian_eq v.1 u.1
    rw [MixedMultigraph.hermitianAdjMatrix_apply, MixedMultigraph.hermitianAdjMatrix_apply,
      hc1.1, hc1.2, hc2.2]
    simp
  · intro hsw
    rcases (MixedMultigraph.areThreeWaySwitching_def _ _).mp hsw with ⟨_, f, hf⟩
    have hlink0 : parallelSwitchCounterexampleLeft.underlyingGraph.IsLink 0 0 1 :=
      Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hlink1 : parallelSwitchCounterexampleLeft.underlyingGraph.IsLink 1 0 1 :=
      Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
    have h0 := hf hlink0
    have h1 := hf hlink1
    have huL0 : parallelSwitchCounterexampleLeft.isUndir 0 0 1 :=
      (parallelSwitchCounterexampleLeft.isUndir_iff 0 0 1).mpr
        ⟨hlink0, fun hmem ↦ by
          rcases (parallelSwitchCounterexampleLeft.mem_arcSet_iff 0).mp hmem with ⟨u, v, hu⟩
          simp [parallelSwitchCounterexampleLeft] at hu⟩
    have huR1 : parallelSwitchCounterexampleRight.isUndir 1 0 1 :=
      (parallelSwitchCounterexampleRight.isUndir_iff 1 0 1).mpr
        ⟨hlink1, fun hmem ↦ by
          rcases (parallelSwitchCounterexampleRight.mem_arcSet_iff 1).mp hmem with ⟨u, v, hu⟩
          simp [parallelSwitchCounterexampleRight] at hu⟩
    have hwL0 : parallelSwitchCounterexampleLeft.edgeWeight 0 0 1 = 1 :=
      parallelSwitchCounterexampleLeft.edgeWeight_of_isUndir huL0
    have hwL1 : parallelSwitchCounterexampleLeft.edgeWeight 1 0 1 = sixthRootOmega :=
      parallelSwitchCounterexampleLeft.edgeWeight_of_isArc ⟨rfl, rfl, rfl⟩
    have hwR0 : parallelSwitchCounterexampleRight.edgeWeight 0 0 1 = sixthRootOmega :=
      parallelSwitchCounterexampleRight.edgeWeight_of_isArc ⟨rfl, rfl, rfl⟩
    have hwR1 : parallelSwitchCounterexampleRight.edgeWeight 1 0 1 = 1 :=
      parallelSwitchCounterexampleRight.edgeWeight_of_isUndir huR1
    rw [hwL0, hwR0, mul_one] at h0
    rw [hwL1, hwR1] at h1
    have hmul : sixthRootOmega ^ 2 = 1 := by
      rw [show ((f 0 : ℂˣ) : ℂ)⁻¹ * sixthRootOmega * ((f 1 : ℂˣ) : ℂ) =
          sixthRootOmega * (((f 0 : ℂˣ) : ℂ)⁻¹ * ((f 1 : ℂˣ) : ℂ)) by ring, h0] at h1
      simpa [pow_two] using h1
    have him : (sixthRootOmega ^ 2).im = (1 : ℂ).im := congrArg Complex.im hmul
    rw [sixthRootOmega_sq] at him
    simp only [Complex.sub_im, sixthRootOmega_im, Complex.one_im, sub_zero] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    linarith

end Counterexample

namespace MixedMultigraph

section ForestSwitching

variable {α : Type u} {β : Type v}

private theorem sixthRootsSubgroup_coe_ne_zero (w : sixthRootsSubgroup) :
    ((w : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _

/-! ### Mixed Trees and Spanning Forests -/

private theorem walkWeight_mapLe_forest_step {F : Graph α β} (hF : F.IsForest)
    {M : MixedMultigraph α β} (hFM : F ≤ M.underlyingGraph) {r u x : α}
    (pu : F.Walk r u) (hpu : pu.IsPath) (px : F.Walk r x) (hpx : px.IsPath)
    {e : β} (he : F.IsLink e u x) :
    M.walkWeight (px.mapLe hFM) = M.walkWeight (pu.mapLe hFM) * M.edgeWeight e u x := by
  classical
  by_cases hmem : x ∈ pu.support
  · let q : F.Walk r x := pu.takeUntil x hmem
    let tail : F.Walk x u := pu.dropUntil x hmem
    have hq : q.IsPath := hpu.takeUntil hmem
    have hpx_eq : q = px := hF.eq_of_isPath hq hpx
    have htail_eq : tail = he.symm.toWalk := by
      have htail_path : tail.IsPath := hpu.dropUntil hmem
      have hne : x ≠ u := fun heq ↦
        hF.loopless.not_isLoopAt e u (Graph.isLink_self_iff.mp (heq ▸ he))
      exact hF.eq_of_isPath htail_path (he.symm.isPath_toWalk_iff.mpr hne)
    have hpu_eq : pu = px.append he.symm.toWalk := by
      rw [← hpx_eq, ← htail_eq]; exact (pu.takeUntil_append_dropUntil hmem).symm
    have hmul : M.edgeWeight e x u * M.edgeWeight e u x = 1 :=
      M.edgeWeight_mul_symm (he.symm.mono hFM)
    rw [hpu_eq, Graph.Walk.mapLe_append, Graph.IsLink.mapLe_toWalk, walkWeight_append,
      walkWeight_toWalk, mul_assoc, hmul, mul_one]
  · have hstep : (pu.append he.toWalk).IsPath := by
      have hrev : (he.symm.toWalk.append pu.reverse).IsPath := by
        rw [he.symm.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append]
        exact (Graph.Walk.isPath_cons e he.symm pu.reverse).mpr
          ⟨(Graph.Walk.isPath_reverse pu).mpr hpu, fun hm ↦
            hmem (by simpa [Graph.Walk.support_reverse] using hm)⟩
      simpa [Graph.Walk.reverse_append, Graph.IsLink.reverse_toWalk] using
        (Graph.Walk.isPath_reverse (he.symm.toWalk.append pu.reverse)).mpr hrev
    have hpx_eq : px = pu.append he.toWalk := hF.eq_of_isPath hpx hstep
    rw [hpx_eq, Graph.Walk.mapLe_append, Graph.IsLink.mapLe_toWalk, walkWeight_append,
      walkWeight_toWalk]

private noncomputable def forestRoot (F : Graph α β) (x : α) : α := by
  classical
  exact if hx : x ∈ V(F) then Classical.choose ((F.connectedComponentOf x hx).property.nonempty)
    else x

private theorem reachable_forestRoot {F : Graph α β} {x : α} (hx : x ∈ V(F)) :
    F.Reachable (forestRoot F x) x := by
  classical
  have hne : V((F.connectedComponentOf x hx).1).Nonempty :=
    (F.connectedComponentOf x hx).property.nonempty
  have hr : Classical.choose hne ∈ V((F.connectedComponentOf x hx).1) := Classical.choose_spec hne
  have hreach : F.Reachable x (Classical.choose hne) :=
    (F.mem_vertexSet_connectedComponentOf_iff hx).mp hr
  have hroot : forestRoot F x = Classical.choose hne := by simp [forestRoot, hx]
  exact hroot ▸ hreach.symm

private noncomputable def forestSwitchingFn (F : Graph α β)
    (M' M'' : MixedMultigraph α β) (hFM' : F ≤ M'.underlyingGraph)
    (hFM'' : F ≤ M''.underlyingGraph) (x : α) : sixthRootsSubgroup := by
  classical
  by_cases hx : x ∈ V(F)
  · let p : F.Walk (forestRoot F x) x := Classical.choose (reachable_forestRoot hx).exists_isPath
    let z : ℂ := (M'.walkWeight (p.mapLe hFM'))⁻¹ * M''.walkWeight (p.mapLe hFM'')
    have hz : z ∈ sixthRootsSet :=
      mul_mem_sixthRootsSet (inv_mem_sixthRootsSet (M'.walkWeight_mem_sixthRootsSet _))
        (M''.walkWeight_mem_sixthRootsSet _)
    exact ⟨Units.mk0 z (ne_zero_of_mem_sixthRootsSet hz),
      (mem_sixthRootsSubgroup_iff).mpr hz⟩
  · exact 1

private theorem forestRoot_eq_of_isLink {F : Graph α β} {e : β} {u x : α}
    (he : F.IsLink e u x) : forestRoot F u = forestRoot F x := by
  classical
  have hu : u ∈ V(F) := he.left_mem
  have hx : x ∈ V(F) := he.right_mem
  have hcomp : F.connectedComponentOf u hu = F.connectedComponentOf x hx :=
    (F.connectedComponentOf_eq_connectedComponentOf_iff hu hx).mpr he.reachable
  simp only [forestRoot, hu, hx, ↓reduceDIte, hcomp]

private theorem walkWeight_mapLe_copy {M : MixedMultigraph α β} {F : Graph α β}
    (hFM : F ≤ M.underlyingGraph) {a b a' : α} (p : F.Walk a b) (ha : a = a') :
    M.walkWeight ((p.copy ha rfl).mapLe hFM) = M.walkWeight (p.mapLe hFM) := by
  subst ha
  simp

private theorem forestSwitchingFn_isLink {F : Graph α β} (hF : F.IsForest)
    (M' M'' : MixedMultigraph α β) (hFM' : F ≤ M'.underlyingGraph)
    (hFM'' : F ≤ M''.underlyingGraph) {e : β} {u x : α} (he : F.IsLink e u x) :
    ((forestSwitchingFn F M' M'' hFM' hFM'' u : ℂˣ) : ℂ)⁻¹ *
        M'.edgeWeight e u x *
        ((forestSwitchingFn F M' M'' hFM' hFM'' x : ℂˣ) : ℂ) =
      M''.edgeWeight e u x := by
  classical
  have hu : u ∈ V(F) := he.left_mem
  have hx : x ∈ V(F) := he.right_mem
  let pu : F.Walk (forestRoot F u) u := Classical.choose (reachable_forestRoot hu).exists_isPath
  let px : F.Walk (forestRoot F x) x := Classical.choose (reachable_forestRoot hx).exists_isPath
  have hpu : pu.IsPath := Classical.choose_spec (reachable_forestRoot hu).exists_isPath
  have hpx : px.IsPath := Classical.choose_spec (reachable_forestRoot hx).exists_isPath
  have hroot : forestRoot F u = forestRoot F x := forestRoot_eq_of_isLink he
  let px' : F.Walk (forestRoot F u) x := px.copy hroot.symm rfl
  have hpx' : px'.IsPath := (Graph.Walk.isPath_copy px hroot.symm rfl).mpr hpx
  have hw1 : M'.walkWeight (px'.mapLe hFM') =
      M'.walkWeight (pu.mapLe hFM') * M'.edgeWeight e u x :=
    walkWeight_mapLe_forest_step hF hFM' pu hpu px' hpx' he
  have hw2 : M''.walkWeight (px'.mapLe hFM'') =
      M''.walkWeight (pu.mapLe hFM'') * M''.edgeWeight e u x :=
    walkWeight_mapLe_forest_step hF hFM'' pu hpu px' hpx' he
  have hpx1 : M'.walkWeight (px.mapLe hFM') = M'.walkWeight (px'.mapLe hFM') :=
    (walkWeight_mapLe_copy hFM' px hroot.symm).symm
  have hpx2 : M''.walkWeight (px.mapLe hFM'') = M''.walkWeight (px'.mapLe hFM'') :=
    (walkWeight_mapLe_copy hFM'' px hroot.symm).symm
  have hfu : ((forestSwitchingFn F M' M'' hFM' hFM'' u : ℂˣ) : ℂ) =
      (M'.walkWeight (pu.mapLe hFM'))⁻¹ * M''.walkWeight (pu.mapLe hFM'') := by
    simp [forestSwitchingFn, hu, pu]
  have hfx : ((forestSwitchingFn F M' M'' hFM' hFM'' x : ℂˣ) : ℂ) =
      (M'.walkWeight (px.mapLe hFM'))⁻¹ * M''.walkWeight (px.mapLe hFM'') := by
    simp [forestSwitchingFn, hx, px]
  rw [hfu, hfx, hpx1, hpx2, hw1, hw2]
  have hne1 : M'.walkWeight (pu.mapLe hFM') ≠ 0 := M'.walkWeight_ne_zero _
  have hne2 : M''.walkWeight (pu.mapLe hFM'') ≠ 0 := M''.walkWeight_ne_zero _
  have hne3 : M'.edgeWeight e u x ≠ 0 := M'.edgeWeight_ne_zero (he.mono hFM')
  field_simp [hne1, hne2, hne3]

/-- Spanning-forest switching lemma: for any spanning forest `F` of `M'.underlyingGraph =
M''.underlyingGraph`, there is a vertex switching function `f : α → sixthRootsSubgroup` matching
`M'` to `M''` on every edge of `F`. -/
theorem exists_switchingFn_of_isSpanningForest {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) {F : Graph α β}
    (hF : F.IsSpanningForest M'.underlyingGraph) :
    ∃ f : α → sixthRootsSubgroup,
      ∀ ⦃e : β⦄ ⦃u v : α⦄, F.IsLink e u v →
        ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v :=
  ⟨forestSwitchingFn F M' M'' hF.le (hg ▸ hF.le),
    fun _ _ _ he ↦ forestSwitchingFn_isLink hF.isForest M' M'' hF.le (hg ▸ hF.le) he⟩

/-- Mixed-forest version of Lemma 3.4: any two mixed multigraphs sharing the same underlying forest
are related by an edge-wise three-way switching. -/
theorem IsForest.areThreeWaySwitching {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) (hF : M'.underlyingGraph.IsForest) :
    M'.AreThreeWaySwitching M'' :=
  (areThreeWaySwitching_def _ _).mpr
    ⟨hg, forestSwitchingFn M'.underlyingGraph M' M'' le_rfl hg.le,
      fun _ _ _ he ↦ forestSwitchingFn_isLink hF M' M'' le_rfl hg.le he⟩

/-- Lemma 3.4: Any two mixed trees with the same underlying graph are related by
a three-way switching (proved without finiteness assumptions via
`IsForest.areThreeWaySwitching`). -/
theorem IsTree.areThreeWaySwitching {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) (hT : M'.underlyingGraph.IsTree) :
    M'.AreThreeWaySwitching M'' :=
  IsForest.areThreeWaySwitching hg hT.isForest

end ForestSwitching

end MixedMultigraph

section FundamentalCycleBasis

variable {α : Type u} {β : Type v}

private noncomputable def coTreeStart (G : Graph α β) {e : β} (he : e ∈ E(G)) : α :=
  (G.exists_isLink_of_mem_edgeSet he).choose

private noncomputable def coTreeEnd (G : Graph α β) {e : β} (he : e ∈ E(G)) : α :=
  (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose

private theorem coTree_isLink (G : Graph α β) {e : β} (he : e ∈ E(G)) :
    G.IsLink e (coTreeStart G he) (coTreeEnd G he) :=
  (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec

/-- Canonical chosen start/base vertex of the fundamental cycle `C_T(e)` for `e ∈ E(G) \ E(T)`. -/
noncomputable def fundamentalCycleStart {G T : Graph α β} (_hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) : α :=
  coTreeStart G he.1

private theorem fundamentalCycleStart_eq {G T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) : fundamentalCycleStart hT he = coTreeStart G he.1 := by
  simp [fundamentalCycleStart]

private theorem fundamentalCycle_isLink {G T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) :
    G.IsLink e (fundamentalCycleStart hT he) (coTreeEnd G he.1) := by
  rw [fundamentalCycleStart_eq]
  exact coTree_isLink G he.1

/-- Canonical chosen path in the spanning tree `T` between the endpoints of `e ∈ E(G) \ E(T)`. -/
private noncomputable def fundamentalCycleTreePath {G T : Graph α β} (hT : T.IsSpanningTree G)
    {e : β} (he : e ∈ E(G) \ E(T)) :
    T.Walk (coTreeEnd G he.1) (fundamentalCycleStart hT he) := by
  classical
  have hl := fundamentalCycle_isLink hT he
  have hu : coTreeEnd G he.1 ∈ V(T) := hT.vertexSet_eq.symm ▸ hl.right_mem
  have hv : fundamentalCycleStart hT he ∈ V(T) := hT.vertexSet_eq.symm ▸ hl.left_mem
  exact Classical.choose (hT.isTree.existsUnique_isPath hu hv)

private theorem fundamentalCycleTreePath_isPath {G T : Graph α β} (hT : T.IsSpanningTree G)
    {e : β} (he : e ∈ E(G) \ E(T)) :
    (fundamentalCycleTreePath hT he).IsPath :=
  (Classical.choose_spec (hT.isTree.existsUnique_isPath
    (hT.vertexSet_eq.symm ▸ (fundamentalCycle_isLink hT he).right_mem)
    (hT.vertexSet_eq.symm ▸ (fundamentalCycle_isLink hT he).left_mem))).1

/-- The fundamental cycle $C_T(e)$ of `G` with respect to a spanning tree `T` and co-tree edge
`e ∈ E(G) \ E(T)`, formed by traversing `e` followed by the unique path in `T` back to the start
vertex. -/
noncomputable def fundamentalCycle {G T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) :
    G.Walk (fundamentalCycleStart hT he) (fundamentalCycleStart hT he) :=
  Graph.Walk.cons e (fundamentalCycle_isLink hT he)
    ((fundamentalCycleTreePath hT he).mapLe hT.le)

/-- Every fundamental cycle `fundamentalCycle hT he` is a cycle in `G`. -/
theorem fundamentalCycle_isCycle {G T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) : (fundamentalCycle hT he).IsCycle := by
  rw [fundamentalCycle, Graph.Walk.cons_isCycle_iff]
  refine ⟨(Graph.Walk.isPath_mapLe hT.le _).mpr (fundamentalCycleTreePath_isPath hT he),
    fun hm ↦ ?_⟩
  rw [Graph.Walk.edges_mapLe_eq_edges] at hm
  exact he.2 ((fundamentalCycleTreePath hT he).edges_subset_edgeSet hm)

/-- The co-tree edge `e` belongs to `fundamentalCycle hT he`. -/
theorem mem_edges_fundamentalCycle {G T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (he : e ∈ E(G) \ E(T)) : e ∈ (fundamentalCycle hT he).edges := by
  rw [fundamentalCycle, Graph.Walk.edges_cons]
  exact List.mem_cons_self

/-- Every edge of `fundamentalCycle hT he` other than `e` belongs to the spanning tree `T`. -/
theorem mem_edgeSet_tree_of_mem_edges_fundamentalCycle {G T : Graph α β} (hT : T.IsSpanningTree G)
    {e f : β} (he : e ∈ E(G) \ E(T)) (hf : f ∈ (fundamentalCycle hT he).edges) (hfe : f ≠ e) :
    f ∈ E(T) := by
  rw [fundamentalCycle, Graph.Walk.edges_cons, List.mem_cons,
    Graph.Walk.edges_mapLe_eq_edges] at hf
  exact (fundamentalCycleTreePath hT he).edges_subset_edgeSet (hf.resolve_left hfe)

/-- The fundamental cycle basis $\mathbf{B}_T(G) = \{C_T(e) \mid e \in E(G) \setminus E(T)\}$
of a multigraph `G` with respect to a spanning tree `T`, packaged as pointed closed walks. -/
def fundamentalCycleBasis {G T : Graph α β} (hT : T.IsSpanningTree G) :
    Set (Σ v : α, G.Walk v v) :=
  {C | ∃ (e : β) (he : e ∈ E(G) \ E(T)), C = ⟨fundamentalCycleStart hT he, fundamentalCycle hT he⟩}

theorem mem_fundamentalCycleBasis_iff {G T : Graph α β} (hT : T.IsSpanningTree G)
    (C : Σ v : α, G.Walk v v) :
    C ∈ fundamentalCycleBasis hT ↔
      ∃ (e : β) (he : e ∈ E(G) \ E(T)), C = ⟨fundamentalCycleStart hT he, fundamentalCycle hT he⟩ :=
  Iff.rfl

theorem fundamentalCycle_mem_fundamentalCycleBasis {G T : Graph α β} (hT : T.IsSpanningTree G)
    {e : β} (he : e ∈ E(G) \ E(T)) :
    (⟨fundamentalCycleStart hT he, fundamentalCycle hT he⟩ : Σ v : α, G.Walk v v) ∈
      fundamentalCycleBasis hT :=
  ⟨e, he, rfl⟩

theorem fundamentalCycleBasis_isCycle {G T : Graph α β} (hT : T.IsSpanningTree G)
    {C : Σ v : α, G.Walk v v} (hC : C ∈ fundamentalCycleBasis hT) : C.2.IsCycle := by
  rcases hC with ⟨e, he, rfl⟩
  exact fundamentalCycle_isCycle hT he

private theorem walk_edges_eq_of_sigma_eq {G : Graph α β} {u v : α}
    {p : G.Walk u u} {q : G.Walk v v}
    (h : (⟨u, p⟩ : Σ w : α, G.Walk w w) = ⟨v, q⟩) : p.edges = q.edges := by
  cases h
  rfl

/-- Distinct co-tree edges produce distinct elements of `fundamentalCycleBasis`. -/
theorem fundamentalCycle_injective {G T : Graph α β} (hT : T.IsSpanningTree G) :
    Function.Injective (fun e : (E(G) \ E(T) : Set β) ↦
      (⟨fundamentalCycleStart hT e.2, fundamentalCycle hT e.2⟩ : Σ v : α, G.Walk v v)) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
  have hmem : e₁ ∈ (fundamentalCycle hT he₁).edges := mem_edges_fundamentalCycle hT he₁
  have hmem₂ : e₁ ∈ (fundamentalCycle hT he₂).edges := by
    rw [← walk_edges_eq_of_sigma_eq heq]
    exact hmem
  by_contra hne
  have he12 : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext h)
  exact he₁.2 (mem_edgeSet_tree_of_mem_edges_fundamentalCycle hT he₂ hmem₂ he12)

end FundamentalCycleBasis

namespace MixedMultigraph

section Characterizations

variable {α : Type u} {β : Type v}

private theorem walkWeight_mapLe_of_walk_edges {M' M'' : MixedMultigraph α β}
    {H : Graph α β} (hHM' : H ≤ M'.underlyingGraph) (hg : M'.underlyingGraph = M''.underlyingGraph)
    (f : α → sixthRootsSubgroup)
    (hf : ∀ ⦃e : β⦄ ⦃u v : α⦄, H.IsLink e u v →
      ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v)
    {u v : α} (p : H.Walk u v) :
    ((f u : ℂˣ) : ℂ)⁻¹ * M'.walkWeight (p.mapLe hHM') * ((f v : ℂˣ) : ℂ) =
      M''.walkWeight ((p.mapLe hHM').mapLe hg.le) := by
  induction p with
  | nil =>
    rw [Graph.Walk.mapLe_nil, Graph.Walk.mapLe_nil, walkWeight_nil, walkWeight_nil, mul_one,
      inv_mul_cancel₀ (sixthRootsSubgroup_coe_ne_zero _)]
  | @cons x y z e h p ih =>
    rw [Graph.Walk.mapLe_cons, Graph.Walk.mapLe_cons, walkWeight_cons, walkWeight_cons, ← hf h,
      ← ih]
    have hy : ((f y : ℂˣ) : ℂ) * ((f y : ℂˣ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (sixthRootsSubgroup_coe_ne_zero _)
    calc
      ((f x : ℂˣ) : ℂ)⁻¹ * (M'.edgeWeight e x y * M'.walkWeight (p.mapLe hHM')) *
          ((f z : ℂˣ) : ℂ)
          = (((f x : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e x y) *
              (((f y : ℂˣ) : ℂ) * ((f y : ℂˣ) : ℂ)⁻¹) *
              (M'.walkWeight (p.mapLe hHM') * ((f z : ℂˣ) : ℂ)) := by rw [hy]; ring
      _ = (((f x : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e x y * ((f y : ℂˣ) : ℂ)) *
              (((f y : ℂˣ) : ℂ)⁻¹ * M'.walkWeight (p.mapLe hHM') * ((f z : ℂˣ) : ℂ)) := by ring

private theorem edgeWeight_switching_symm {M' M'' : MixedMultigraph α β}
    {f : α → sixthRootsSubgroup} {e : β} {u v : α}
    (h : ((f u : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e u v * ((f v : ℂˣ) : ℂ) = M''.edgeWeight e u v) :
    ((f v : ℂˣ) : ℂ)⁻¹ * M'.edgeWeight e v u * ((f u : ℂˣ) : ℂ) = M''.edgeWeight e v u := by
  rw [M'.edgeWeight_symm e u v, M''.edgeWeight_symm e u v, ← h, star_mul, star_mul]
  have hsu : star ((f u : ℂˣ) : ℂ)⁻¹ = ((f u : ℂˣ) : ℂ) := by
    have hinv := inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f u).2)
    rw [hinv, star_star]
  have hsv : star ((f v : ℂˣ) : ℂ) = ((f v : ℂˣ) : ℂ)⁻¹ :=
    (inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f v).2)).symm
  rw [hsu, hsv]
  ring

private theorem edgeWeight_switching_cancel {w' w'' wq au av : ℂ}
    (hwq : wq ≠ 0) (hau : au ≠ 0) (hav : av ≠ 0)
    (h : w' * wq = w'' * (av⁻¹ * wq * au)) :
    au⁻¹ * w' * av = w'' := by
  have hnz : av⁻¹ * wq * au ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hav) hwq) hau
  apply mul_right_cancel₀ hnz
  calc
    (au⁻¹ * w' * av) * (av⁻¹ * wq * au)
        = w' * wq * (au⁻¹ * au) * (av * av⁻¹) := by ring
    _ = w'' * (av⁻¹ * wq * au) := by
        rw [inv_mul_cancel₀ hau, mul_inv_cancel₀ hav, mul_one, mul_one, h]

/-- Lemma 4.2: For two mixed multigraphs `M'` and `M''` with the same
underlying graph `G` and a spanning tree `T` of `G`, `M'.AreThreeWaySwitching M''` holds if and
only if every fundamental cycle `C_T(e)` (`e ∈ E(G) \ E(T)`) has the same weight in `M'` and
`M''`. -/
theorem areThreeWaySwitching_iff_forall_fundamentalCycle {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) {T : Graph α β}
    (hT : T.IsSpanningTree M'.underlyingGraph) :
    M'.AreThreeWaySwitching M'' ↔
      ∀ ⦃e : β⦄ (he : e ∈ E(M'.underlyingGraph) \ E(T)),
        M'.walkWeight (fundamentalCycle hT he) =
          M''.walkWeight ((fundamentalCycle hT he).mapLe hg.le) := by
  refine ⟨fun hsw e he ↦ (hsw.walkWeight_mapLe_eq (fundamentalCycle hT he)).symm, fun hfc ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_switchingFn_of_isSpanningForest hg hT.isSpanningForest
  refine (areThreeWaySwitching_def _ _).mpr ⟨hg, f, fun e u v he ↦ ?_⟩
  classical
  by_cases heT : e ∈ E(T)
  · exact hf ((hT.le.isLink_iff heT).mpr he)
  · have hco : e ∈ E(M'.underlyingGraph) \ E(T) := ⟨he.edge_mem, heT⟩
    have hcycle := hfc hco
    let q := fundamentalCycleTreePath hT hco
    have hq_walk := walkWeight_mapLe_of_walk_edges hT.le hg f hf q
    have hfc_eq1 : M'.walkWeight (fundamentalCycle hT hco) =
        M'.edgeWeight e (fundamentalCycleStart hT hco)
          (coTreeEnd M'.underlyingGraph hco.1) * M'.walkWeight (q.mapLe hT.le) := by
      rw [fundamentalCycle, walkWeight_cons]
    have hfc_eq2 : M''.walkWeight ((fundamentalCycle hT hco).mapLe hg.le) =
        M''.edgeWeight e (fundamentalCycleStart hT hco)
          (coTreeEnd M'.underlyingGraph hco.1) *
          M''.walkWeight ((q.mapLe hT.le).mapLe hg.le) := by
      rw [fundamentalCycle, Graph.Walk.mapLe_cons, walkWeight_cons]
    rw [hfc_eq1, hfc_eq2, ← hq_walk] at hcycle
    have hcs := edgeWeight_switching_cancel (M'.walkWeight_ne_zero _)
      (sixthRootsSubgroup_coe_ne_zero _) (sixthRootsSubgroup_coe_ne_zero _) hcycle
    rcases he.eq_and_eq_or_eq_and_eq (fundamentalCycle_isLink hT hco) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcs
    · exact edgeWeight_switching_symm hcs

/-- Theorem 3.3 (`\label{judge}`, connected case): Let `M'` and `M''` be connected mixed
multigraphs with the same underlying graph `G`. Then `M'.AreThreeWaySwitching M''` if and only if
every mixed cycle has the same weight in `M'` and `M''`. -/
theorem areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph)
    (hconn : M'.underlyingGraph.Connected) :
    M'.AreThreeWaySwitching M'' ↔
      ∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = M''.walkWeight (c.mapLe hg.le) := by
  refine ⟨fun hsw v c _ ↦ (hsw.walkWeight_mapLe_eq c).symm, fun hc ↦ ?_⟩
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  exact (areThreeWaySwitching_iff_forall_fundamentalCycle hg hT).mpr
    fun e he ↦ hc (fundamentalCycle hT he) (fundamentalCycle_isCycle hT he)

/-- General-multigraph cycle-weight characterization (extending Theorem 3.3 without assuming
connectedness, via spanning forests): `M'.AreThreeWaySwitching M''` holds iff `M'` and `M''`
share the same underlying graph and assign equal weights to all mixed cycles. -/
theorem areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph) :
    M'.AreThreeWaySwitching M'' ↔
      ∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = M''.walkWeight (c.mapLe hg.le) := by
  refine ⟨fun hsw v c _ ↦ (hsw.walkWeight_mapLe_eq c).symm, fun hc ↦ ?_⟩
  obtain ⟨F, hF⟩ := M'.underlyingGraph.exists_isSpanningForest
  obtain ⟨f, hf⟩ := exists_switchingFn_of_isSpanningForest hg hF
  refine (areThreeWaySwitching_def _ _).mpr ⟨hg, f, fun e u v he ↦ ?_⟩
  classical
  by_cases heF : e ∈ E(F)
  · exact hf ((hF.le.isLink_iff heF).mpr he)
  · obtain ⟨q, hq⟩ := (hF.reachable_iff.mpr he.symm.reachable).exists_isPath
    have hq_not : e ∉ (q.mapLe hF.le).edges := by
      rw [Graph.Walk.edges_mapLe_eq_edges]
      exact fun hm ↦ heF (q.edges_subset_edgeSet hm)
    let c : M'.underlyingGraph.Walk u u := Graph.Walk.cons e he (q.mapLe hF.le)
    have hcyc : c.IsCycle :=
      (Graph.Walk.cons_isCycle_iff e he (q.mapLe hF.le)).mpr
        ⟨(Graph.Walk.isPath_mapLe hF.le _).mpr hq, hq_not⟩
    have hwt := hc c hcyc
    have hq_walk := walkWeight_mapLe_of_walk_edges hF.le hg f hf q
    have hwt1 : M'.walkWeight c = M'.edgeWeight e u v * M'.walkWeight (q.mapLe hF.le) := by
      rw [walkWeight_cons]
    have hwt2 : M''.walkWeight (c.mapLe hg.le) =
        M''.edgeWeight e u v * M''.walkWeight ((q.mapLe hF.le).mapLe hg.le) := by
      rw [show c.mapLe hg.le =
        Graph.Walk.cons e (he.mono hg.le) ((q.mapLe hF.le).mapLe hg.le) by
          simp [c, Graph.Walk.mapLe_cons], walkWeight_cons]
    rw [hwt1, hwt2, ← hq_walk] at hwt
    exact edgeWeight_switching_cancel (M'.walkWeight_ne_zero _)
      (sixthRootsSubgroup_coe_ne_zero _) (sixthRootsSubgroup_coe_ne_zero _) hwt

/-! ### Positivity and Corollary 3.5 -/

/-- A mixed cycle `c` is positive if `wt(c) = 1`. -/
def IsPositiveCycle (M : MixedMultigraph α β) {v : α}
    (c : M.underlyingGraph.Walk v v) : Prop :=
  M.walkWeight c = 1

theorem isPositiveCycle_def (M : MixedMultigraph α β) {v : α}
    (c : M.underlyingGraph.Walk v v) : M.IsPositiveCycle c ↔ M.walkWeight c = 1 := Iff.rfl

/-- A mixed multigraph `M` is positive if every mixed cycle in `M` has weight `1`. -/
def IsPositive (M : MixedMultigraph α β) : Prop :=
  ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → M.IsPositiveCycle c

theorem isPositive_def (M : MixedMultigraph α β) :
    M.IsPositive ↔ ∀ ⦃v : α⦄ (c : M.underlyingGraph.Walk v v), c.IsCycle → M.walkWeight c = 1 :=
  Iff.rfl

/-- Corollary 3.5: A mixed multigraph `M` (not necessarily connected) can be
obtained from its underlying graph `ofGraph M.underlyingGraph` by a three-way switching if and
only if `M` is positive. -/
theorem areThreeWaySwitching_ofGraph_iff_isPositive (M : MixedMultigraph α β) :
    (ofGraph M.underlyingGraph).AreThreeWaySwitching M ↔ M.IsPositive := by
  have hg : (ofGraph M.underlyingGraph).underlyingGraph = M.underlyingGraph :=
    ofGraph_underlyingGraph M.underlyingGraph
  rw [areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq hg, isPositive_def]
  refine ⟨fun h v c hc ↦ ?_, fun h v c hc ↦ ?_⟩
  · have hc' : (c.mapLe hg.symm.le).IsCycle := (Graph.Walk.isCycle_mapLe hg.symm.le c).mpr hc
    have hw := h (c.mapLe hg.symm.le) hc'
    rw [ofGraph_walkWeight, Graph.Walk.mapLe_mapLe, Graph.Walk.mapLe_rfl] at hw
    exact hw.symm
  · rw [ofGraph_walkWeight]
    have hc' : (c.mapLe hg.le).IsCycle := (Graph.Walk.isCycle_mapLe hg.le c).mpr hc
    exact (h (c.mapLe hg.le) hc').symm

/-- Symmetric phrasing of Corollary 3.5: `M` can be obtained by three-way switching to
`ofGraph M.underlyingGraph` iff `M` is positive. -/
theorem areThreeWaySwitching_to_ofGraph_iff_isPositive (M : MixedMultigraph α β) :
    M.AreThreeWaySwitching (ofGraph M.underlyingGraph) ↔ M.IsPositive :=
  ⟨fun h ↦ (areThreeWaySwitching_ofGraph_iff_isPositive M).mp h.symm,
    fun h ↦ ((areThreeWaySwitching_ofGraph_iff_isPositive M).mpr h).symm⟩

end Characterizations

end MixedMultigraph

end Papers.arxiv_2206_12777
