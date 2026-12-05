module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro O. Pinheiro, Alexsandro Oliveira
   Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias, "Algorithms for the Maximum
   Eulerian Cycle Decomposition Problem", arXiv:2203.05446, https://arxiv.org/abs/2203.05446.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2203_05446.Defs
public import Papers.arxiv_2203_05446.ILPModel
public import Papers.arxiv_2203_05446.Heuristics
public import Papers.arxiv_2203_05446.InstanceGen
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Concrete Non-Degenerate Witnesses

This module formalizes Figure 1 (`\label{fig:example}`, `main.tex:299-408`) of Pinheiro,
Alexandrino, Oliveira, de Souza, and Dias, *Algorithms for the Maximum Eulerian Cycle Decomposition
Problem* (`arXiv:2203.05446`), together with concrete non-degenerate witnesses exercising every main
theorem and algorithm in the paper:

## Main definitions

- `fig1Graph`: the 8-vertex, 12-edge Eulerian graph of Figure 1(a) (`main.tex:299-334`).
- `fig1DecompTwo`, `fig1DecompFour`: the 2-cycle decomposition of Figure 1(b) (`main.tex:336-370`)
  and the optimal 4-cycle decomposition of Figure 1(c) (`main.tex:372-406`).
- `octahedronGraph`: the 6-vertex, 12-edge octahedron graph `K_{2,2,2}` witnessing the non-covering
  restricted ILP behavior discussed in Section 4 (`main.tex:518`).
- `twoTrianglesGraph`: the disconnected 2-regular 6-vertex graph `C_3 ⊔ C_3` witnessing
  connectedness restoration via `twoSwitch` and `connectEvenGraph` (`main.tex:544`).

## Main results

- `fig1Graph_hasEulerianCircuit`, `fig1DecompTwo_isCycleDecomposition`,
  `fig1DecompFour_isCycleDecomposition`, `fig1Graph_maxECD`: Figure 1(a) is Eulerian, admits the
  explicit 2-cycle and 4-cycle decompositions of Figures 1(b)–(c), and has `maxECD fig1Graph = 4`.
- `fig1Graph_minimumCycleWeightAlg_unit`, `fig1Graph_forbiddenPricing_triangles`: concrete
  non-degenerate witnesses for Algorithm 1 (`MINIMUM-CYCLE`, `main.tex:467-487`) and
  branch-and-bound forbidden-cycle pricing (`main.tex:465`) on `fig1Graph` (unit weight min cycle
  = `3`; after forbidding all 4 triangles, min remaining cycle = `4` attained by `(0, 2, 4, 6)`).
- `octahedron_restrictedILP_noncovering_witness`: exhibits three 3-cycle decompositions
  `H_A, H_B, H_C` of `octahedronGraph` whose union `C'` has restricted ILP optimum `3` attained by
  a non-covering packing `{A, B, C}` (`¬ IsCycleDecomposition`), while `ilpHeuristicPostProcess`
  strictly improves it to an optimal 4-cycle decomposition attaining `maxECD = 4` (`main.tex:518`).
- `fig1_randomEvenDegreeSeq_witness`, `twoTriangles_twoSwitch_connected_witness`,
  `twoTriangles_connectEvenGraph_witness`: concrete witnesses for Algorithm 3 (`main.tex:528-542`)
  and the connectedness-restoring 2-switch procedure (`main.tex:544`).
-/

public section

namespace Papers.arxiv_2203_05446

open SimpleGraph

section CycleBuilders

private def mkCycle3 {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (htrail : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).edges.Nodup)
    (hnd : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).support.tail.Nodup) :
    CycleOf G :=
  let p : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  CycleOf.ofWalk p ⟨⟨⟨htrail⟩, by simp [p]⟩, hnd⟩

private lemma mkCycle3_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (htrail : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).edges.Nodup)
    (hnd : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).support.tail.Nodup) :
    (mkCycle3 hab hbc hca htrail hnd).edges = {s(a, b), s(b, c), s(c, a)} := by
  ext e
  simp [mkCycle3, CycleOf.edges_ofWalk, Walk.IsTrail.edgesFinset]

private def mkCycle4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (htrail : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).edges.Nodup)
    (hnd : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 Walk.nil)))).support.tail.Nodup) :
    CycleOf G :=
  let p : G.Walk a a := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
  CycleOf.ofWalk p ⟨⟨⟨htrail⟩, by simp [p]⟩, hnd⟩

private lemma mkCycle4_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (htrail : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).edges.Nodup)
    (hnd : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 Walk.nil)))).support.tail.Nodup) :
    (mkCycle4 h1 h2 h3 h4 htrail hnd).edges = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  ext e
  simp [mkCycle4, CycleOf.edges_ofWalk, Walk.IsTrail.edgesFinset]

private def mkCycle5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (htrail : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))).edges.Nodup)
    (hnd : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))).support.tail.Nodup) :
    CycleOf G :=
  let p : G.Walk a a :=
    Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))
  CycleOf.ofWalk p ⟨⟨⟨htrail⟩, by simp [p]⟩, hnd⟩

private lemma mkCycle5_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (htrail : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))).edges.Nodup)
    (hnd : (Walk.cons h1 (Walk.cons h2
      (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))).support.tail.Nodup) :
    (mkCycle5 h1 h2 h3 h4 h5 htrail hnd).edges =
      {s(a, b), s(b, c), s(c, d), s(d, e), s(e, a)} := by
  ext x
  simp [mkCycle5, CycleOf.edges_ofWalk, Walk.IsTrail.edgesFinset]

end CycleBuilders

section FigureOne

/-- **Figure 1(a) (`\label{fig:example}`, `main.tex:299-334`)**: the 8-vertex, 12-edge Eulerian
graph formed by the outer 8-cycle `(0,1,2,3,4,5,6,7)` together with the inner 4-cycle
`(0,2,4,6)`. -/
@[expose]
def fig1Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val) ∨
    (u.val % 2 = 0 ∧ v.val % 2 = 0 ∧ ((u.val + 2) % 8 = v.val ∨ (v.val + 2) % 8 = u.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with (h1 | h2) | ⟨he1, he2, h3 | h4⟩
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h2)
    · exact Or.inr ⟨he2, he1, Or.inr h3⟩
    · exact Or.inr ⟨he2, he1, Or.inl h4⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with (h1 | h1) | ⟨_, _, h1 | h1⟩ <;> omega⟩

/-- Decidability of adjacency for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val) ∨
      (u.val % 2 = 0 ∧ v.val % 2 = 0 ∧ ((u.val + 2) % 8 = v.val ∨ (v.val + 2) % 8 = u.val))))

/-- `fig1Graph` has exactly `12` edges (`main.tex:318-330`). -/
theorem fig1Graph_card_edges : fig1Graph.edgeFinset.card = 12 := by
  decide

/-- Every vertex of `fig1Graph` has even degree (`4` on `{0,2,4,6}`, `2` on `{1,3,5,7}`). -/
theorem fig1Graph_even_degree (v : Fin 8) : Even (fig1Graph.degree v) := by
  fin_cases v <;> decide

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hstep : ∀ k : ℕ, (hk : k < 8) → fig1Graph.Reachable 0 ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero => exact Reachable.refl 0
    | succ k ih =>
      have hprev : fig1Graph.Reachable 0 ⟨k, by omega⟩ := ih (by omega)
      have hadj : fig1Graph.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl (Or.inl (by simp; omega))
      exact hprev.trans hadj.reachable
  exact (hstep u.val u.isLt).symm.trans (hstep v.val v.isLt)

/-- **Figure 1(a) (`main.tex:406`)**: `fig1Graph` is Eulerian (`HasEulerianCircuit`). -/
theorem fig1Graph_hasEulerianCircuit : HasEulerianCircuit fig1Graph :=
  hasEulerianCircuit_of_connected_even_degree fig1Graph_connected fig1Graph_even_degree

/-- Inner 4-cycle `C_1 = (0, 2, 4, 6)` of Figure 1(b) (`main.tex:406`). -/
def fig1CycleInner : CycleOf fig1Graph :=
  mkCycle4 (a := 0) (b := 2) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma fig1CycleInner_edges :
    fig1CycleInner.edges = {s(0, 2), s(2, 4), s(4, 6), s(6, 0)} :=
  mkCycle4_edges _ _ _ _ _ _

/-- Outer 8-cycle `C_2 = (0, 1, 2, 3, 4, 5, 6, 7)` of Figure 1(b) (`main.tex:406`). -/
def fig1CycleOuter : CycleOf fig1Graph :=
  let p : fig1Graph.Walk 0 0 :=
    Walk.cons (v := 1) (by decide)
      (Walk.cons (v := 2) (by decide)
        (Walk.cons (v := 3) (by decide)
          (Walk.cons (v := 4) (by decide)
            (Walk.cons (v := 5) (by decide)
              (Walk.cons (v := 6) (by decide)
                (Walk.cons (v := 7) (by decide)
                  (Walk.cons (v := 0) (by decide) Walk.nil)))))))
  CycleOf.ofWalk p ⟨⟨⟨by decide⟩, by simp [p]⟩, by decide⟩

private lemma fig1CycleOuter_edges :
    fig1CycleOuter.edges =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 0)} := by
  ext e
  simp [fig1CycleOuter, CycleOf.edges_ofWalk, Walk.IsTrail.edgesFinset]

/-- **Figure 1(b) (`main.tex:336-370, 406`)**: the 2-cycle decomposition `{C_1, C_2}` of
`fig1Graph`. -/
def fig1DecompTwo : Finset (CycleOf fig1Graph) :=
  {fig1CycleInner, fig1CycleOuter}

/-- `fig1DecompTwo` is a valid cycle decomposition of `fig1Graph` of cardinality `2`. -/
theorem fig1DecompTwo_isCycleDecomposition :
    IsCycleDecomposition fig1Graph fig1DecompTwo ∧ fig1DecompTwo.card = 2 := by
  have hne : fig1CycleInner ≠ fig1CycleOuter := by
    intro h
    have he := congrArg CycleOf.edges h
    rw [fig1CycleInner_edges, fig1CycleOuter_edges] at he
    have : s((0 : Fin 8), (2 : Fin 8)) ∈
        ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 0)} :
          Finset (Sym2 (Fin 8))) := by
      rw [← he]; decide
    exact absurd this (by decide)
  refine ⟨?_, by rw [fig1DecompTwo, Finset.card_pair hne]⟩
  rw [isCycleDecomposition_iff_biUnion]
  refine ⟨?_, ?_⟩
  · rw [isCyclePacking_iff]
    intro C₁ h₁ C₂ h₂ hne12
    simp only [fig1DecompTwo, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hne12 rfl).elim
    · rw [Function.onFun, fig1CycleInner_edges, fig1CycleOuter_edges]; decide
    · rw [Function.onFun, fig1CycleInner_edges, fig1CycleOuter_edges]; decide
    · exact (hne12 rfl).elim
  · rw [fig1DecompTwo, Finset.biUnion_insert, Finset.singleton_biUnion,
      fig1CycleInner_edges, fig1CycleOuter_edges]
    decide

/-- Triangle `C'_1 = (0, 1, 2)` of Figure 1(c) (`main.tex:406`). -/
def fig1Tri1 : CycleOf fig1Graph :=
  mkCycle3 (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `C'_2 = (2, 3, 4)` of Figure 1(c) (`main.tex:406`). -/
def fig1Tri2 : CycleOf fig1Graph :=
  mkCycle3 (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `C'_3 = (4, 5, 6)` of Figure 1(c) (`main.tex:406`). -/
def fig1Tri3 : CycleOf fig1Graph :=
  mkCycle3 (a := 4) (b := 5) (c := 6) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `C'_4 = (0, 6, 7)` of Figure 1(c) (`main.tex:406`). -/
def fig1Tri4 : CycleOf fig1Graph :=
  mkCycle3 (a := 0) (b := 6) (c := 7) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma fig1Tri1_edges : fig1Tri1.edges = {s(0, 1), s(1, 2), s(2, 0)} :=
  mkCycle3_edges _ _ _ _ _

private lemma fig1Tri2_edges : fig1Tri2.edges = {s(2, 3), s(3, 4), s(4, 2)} :=
  mkCycle3_edges _ _ _ _ _

private lemma fig1Tri3_edges : fig1Tri3.edges = {s(4, 5), s(5, 6), s(6, 4)} :=
  mkCycle3_edges _ _ _ _ _

private lemma fig1Tri4_edges : fig1Tri4.edges = {s(0, 6), s(6, 7), s(7, 0)} :=
  mkCycle3_edges _ _ _ _ _

/-- **Figure 1(c) (`main.tex:372-406`)**: the optimal 4-cycle decomposition
`{C'_1, C'_2, C'_3, C'_4}` of `fig1Graph`. -/
def fig1DecompFour : Finset (CycleOf fig1Graph) :=
  {fig1Tri1, fig1Tri2, fig1Tri3, fig1Tri4}

private lemma ne_of_disjoint_edges {V : Type*} {G : SimpleGraph V} {C₁ C₂ : CycleOf G}
    (h : Disjoint C₁.edges C₂.edges) : C₁ ≠ C₂ := by
  intro heq
  subst heq
  obtain ⟨e, he⟩ := C₁.edges_nonempty
  exact Finset.disjoint_left.mp h he he

/-- `fig1DecompFour` is a valid cycle decomposition of `fig1Graph` of cardinality `4`. -/
theorem fig1DecompFour_isCycleDecomposition :
    IsCycleDecomposition fig1Graph fig1DecompFour ∧ fig1DecompFour.card = 4 := by
  have hd12 : Disjoint fig1Tri1.edges fig1Tri2.edges := by
    rw [fig1Tri1_edges, fig1Tri2_edges]; decide
  have hd13 : Disjoint fig1Tri1.edges fig1Tri3.edges := by
    rw [fig1Tri1_edges, fig1Tri3_edges]; decide
  have hd14 : Disjoint fig1Tri1.edges fig1Tri4.edges := by
    rw [fig1Tri1_edges, fig1Tri4_edges]; decide
  have hd23 : Disjoint fig1Tri2.edges fig1Tri3.edges := by
    rw [fig1Tri2_edges, fig1Tri3_edges]; decide
  have hd24 : Disjoint fig1Tri2.edges fig1Tri4.edges := by
    rw [fig1Tri2_edges, fig1Tri4_edges]; decide
  have hd34 : Disjoint fig1Tri3.edges fig1Tri4.edges := by
    rw [fig1Tri3_edges, fig1Tri4_edges]; decide
  have hcard : fig1DecompFour.card = 4 := by
    rw [fig1DecompFour]
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges hd12, ne_of_disjoint_edges hd13, ne_of_disjoint_edges hd14])]
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges hd23, ne_of_disjoint_edges hd24])]
    rw [Finset.card_pair (ne_of_disjoint_edges hd34)]
  refine ⟨?_, hcard⟩
  rw [isCycleDecomposition_iff_biUnion]
  refine ⟨?_, ?_⟩
  · rw [isCyclePacking_iff]
    intro C₁ h₁ C₂ h₂ hne
    simp only [fig1DecompFour, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hd12
    · exact hd13
    · exact hd14
    · exact hd12.symm
    · exact (hne rfl).elim
    · exact hd23
    · exact hd24
    · exact hd13.symm
    · exact hd23.symm
    · exact (hne rfl).elim
    · exact hd34
    · exact hd14.symm
    · exact hd24.symm
    · exact hd34.symm
    · exact (hne rfl).elim
  · simp only [fig1DecompFour, Finset.biUnion_insert, Finset.singleton_biUnion,
      fig1Tri1_edges, fig1Tri2_edges, fig1Tri3_edges, fig1Tri4_edges]
    decide

/-- **Figure 1(c) (`main.tex:406`)**: the maximum Eulerian cycle decomposition size of `fig1Graph`
is `4`, attained by `fig1DecompFour`. -/
theorem fig1Graph_maxECD : maxECD fig1Graph = 4 := by
  have hge : 4 ≤ maxECD fig1Graph := by
    have ⟨hdec, hcard⟩ := fig1DecompFour_isCycleDecomposition
    exact hcard ▸ hdec.card_le_maxECD
  have hle : maxECD fig1Graph ≤ 4 := by
    have h := maxECD_le_card_edgeFinset_div_three (G := fig1Graph)
    rw [fig1Graph_card_edges] at h
    omega
  omega

/-- Concrete non-degenerate witness for Algorithm 1 (`MINIMUM-CYCLE`, `main.tex:467-487`) on
`fig1Graph` with unit edge weights: the minimum cycle weight equals `3`. -/
theorem fig1Graph_minimumCycleWeightAlg_unit :
    minimumCycleWeightAlg fig1Graph (fun _ ↦ ((1 : ℝ) : WithTop ℝ))
      (fun _ ↦ WithTop.coe_nonneg.mpr zero_le_one) = (3 : WithTop ℝ) := by
  rw [minimumCycleWeightAlg_eq_minCycleWeight]
  refine le_antisymm ?_ ?_
  · calc
      minCycleWeight fig1Graph (fun _ ↦ ((1 : ℝ) : WithTop ℝ))
          ≤ cycleWeight (fun _ ↦ ((1 : ℝ) : WithTop ℝ)) fig1Tri1 :=
        minCycleWeight_le _ fig1Tri1
      _ = (3 : WithTop ℝ) := by
        rw [cycleWeight_const]
        have hcard : fig1Tri1.edges.card = 3 := by rw [fig1Tri1_edges]; decide
        rw [hcard]
        norm_num
  · rw [le_minCycleWeight_iff]
    intro C
    rw [cycleWeight_const]
    have h3 : 3 ≤ C.edges.card := C.three_le_card_edges
    have h3r : (3 : ℝ) ≤ (C.edges.card : ℝ) * 1 := by
      rw [mul_one]
      exact_mod_cast h3
    exact WithTop.coe_le_coe.mpr h3r

private lemma fig1Graph_eq_tri_of_card_eq_three {C : CycleOf fig1Graph} (hc3 : C.edges.card = 3) :
    C = fig1Tri1 ∨ C = fig1Tri2 ∨ C = fig1Tri3 ∨ C = fig1Tri4 := by
  obtain ⟨u, w, hw, hwe⟩ := isCycleEdgeSet_iff.mp C.isCycle
  have hfe : hw.isTrail.edgesFinset = C.edges := by
    ext e
    have := Set.ext_iff.mp hwe e
    simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using this
  have hlen : w.length = 3 := by
    have hcard : hw.isTrail.edgesFinset.card = w.length := by
      change Multiset.card (Multiset.ofList w.edges) = w.length
      simp
    rw [hfe] at hcard
    omega
  -- Unpack the 3-step closed walk `u - a - b - u`.
  cases w with
  | nil => simp at hlen
  | cons hab w1 =>
    rename_i a
    cases w1 with
    | nil => simp at hlen
    | cons hbc w2 =>
      rename_i b
      cases w2 with
      | nil => simp at hlen
      | cons hca w3 =>
        cases w3 with
        | cons _ _ => simp at hlen
        | nil =>
          have hCedges : C.edges = {s(u, a), s(a, b), s(b, u)} := by
            rw [← hfe]
            ext e
            simp [Walk.IsTrail.edgesFinset]
          have htri_all : ∀ u a b : Fin 8,
              fig1Graph.Adj u a → fig1Graph.Adj a b → fig1Graph.Adj b u →
              ({s(u, a), s(a, b), s(b, u)} : Finset (Sym2 (Fin 8))) = {s(0, 1), s(1, 2), s(2, 0)} ∨
              ({s(u, a), s(a, b), s(b, u)} : Finset (Sym2 (Fin 8))) = {s(2, 3), s(3, 4), s(4, 2)} ∨
              ({s(u, a), s(a, b), s(b, u)} : Finset (Sym2 (Fin 8))) = {s(4, 5), s(5, 6), s(6, 4)} ∨
              ({s(u, a), s(a, b), s(b, u)} : Finset (Sym2 (Fin 8))) =
                {s(0, 6), s(6, 7), s(7, 0)} := by
            decide
          rcases htri_all u a b hab hbc hca with h1 | h2 | h3 | h4
          · left; exact CycleOf.ext (hCedges.trans (h1.trans fig1Tri1_edges.symm))
          · right; left; exact CycleOf.ext (hCedges.trans (h2.trans fig1Tri2_edges.symm))
          · right; right; left; exact CycleOf.ext (hCedges.trans (h3.trans fig1Tri3_edges.symm))
          · right; right; right; exact CycleOf.ext (hCedges.trans (h4.trans fig1Tri4_edges.symm))

/-- Concrete non-degenerate witness for branch-and-bound forbidden-cycle pricing (`main.tex:465`):
forbidding the four triangles `![fig1Tri1, fig1Tri2, fig1Tri3, fig1Tri4]` in `fig1Graph` with unit
weights yields minimum remaining cycle weight `4`, attained by `fig1CycleInner = (0, 2, 4, 6)`. -/
theorem fig1Graph_forbiddenPricing_triangles :
    let F : Fin 4 → CycleOf fig1Graph := ![fig1Tri1, fig1Tri2, fig1Tri3, fig1Tri4]
    Finset.univ.inf (fun z : ForbiddenChoice F ↦
        minimumCycleWeightAlg fig1Graph
          (forbiddenCopyWeight (fun _ ↦ ((1 : ℝ) : WithTop ℝ)) F z)
          (forbiddenCopyWeight_nonneg
            (fun _ ↦ WithTop.coe_nonneg.mpr zero_le_one) F z)) = (4 : WithTop ℝ) := by
  intro F
  rw [forbiddenPricing_eq_minCycleWeight_sdiff fig1Graph F (fun _ ↦ zero_le_one)]
  refine le_antisymm ?_ ?_
  · have hmem : fig1CycleInner ∈
        Finset.univ.filter (fun C : CycleOf fig1Graph ↦ ∀ i : Fin 4, C ≠ F i) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i heq ↦ ?_⟩
      have hcard_in : fig1CycleInner.edges.card = 4 := by rw [fig1CycleInner_edges]; decide
      have hcard_tri : (F i).edges.card = 3 := by
        fin_cases i
        · change fig1Tri1.edges.card = 3; rw [fig1Tri1_edges]; decide
        · change fig1Tri2.edges.card = 3; rw [fig1Tri2_edges]; decide
        · change fig1Tri3.edges.card = 3; rw [fig1Tri3_edges]; decide
        · change fig1Tri4.edges.card = 3; rw [fig1Tri4_edges]; decide
      rw [heq] at hcard_in
      omega
    calc
      (Finset.univ.filter (fun C : CycleOf fig1Graph ↦ ∀ i : Fin 4, C ≠ F i)).inf
          (cycleWeight (fun _ ↦ ((1 : ℝ) : WithTop ℝ)))
          ≤ cycleWeight (fun _ ↦ ((1 : ℝ) : WithTop ℝ)) fig1CycleInner := Finset.inf_le hmem
      _ = (4 : WithTop ℝ) := by
        rw [cycleWeight_const]
        have hcard : fig1CycleInner.edges.card = 4 := by rw [fig1CycleInner_edges]; decide
        rw [hcard]
        norm_num
  · rw [Finset.le_inf_iff]
    intro C hC
    have hnotF : ∀ i : Fin 4, C ≠ F i := (Finset.mem_filter.mp hC).2
    have h4 : 4 ≤ C.edges.card := by
      have h3 := C.three_le_card_edges
      by_contra! hlt
      have heq3 : C.edges.card = 3 := by omega
      rcases fig1Graph_eq_tri_of_card_eq_three heq3 with rfl | rfl | rfl | rfl
      · exact hnotF 0 rfl
      · exact hnotF 1 rfl
      · exact hnotF 2 rfl
      · exact hnotF 3 rfl
    rw [cycleWeight_const]
    have h4r : (4 : ℝ) ≤ (C.edges.card : ℝ) * 1 := by
      rw [mul_one]
      exact_mod_cast h4
    exact WithTop.coe_le_coe.mpr h4r

/-- Concrete witness for Algorithm 2 (`GREEDY`, `main.tex:498-512`) on `fig1Graph`: for every
`GreedySelector`, `greedyDecomp` produces a valid cycle decomposition of `fig1Graph` of size `≤ 4`
using at most `144` BFS-edge steps. -/
theorem fig1Graph_greedy_witness (sel : GreedySelector (Fin 8)) :
    IsCycleDecomposition fig1Graph (greedyDecomp sel fig1Graph fig1Graph_even_degree) ∧
    (greedyDecomp sel fig1Graph fig1Graph_even_degree).card ≤ 4 ∧
    greedyWork sel fig1Graph fig1Graph_even_degree ≤ 144 := by
  have hspec := greedyRun_spec sel fig1Graph fig1Graph_even_degree
  rw [fig1Graph_card_edges] at hspec
  exact ⟨hspec.1, by omega, by omega⟩

end FigureOne

section OctahedronWitness

/-- **Section 4 (`main.tex:518`) witness graph**: the 6-vertex, 12-edge octahedron graph
`K_{2,2,2}` on `Fin 6` (pairs `(0, 3)`, `(1, 4)`, `(2, 5)` are the three non-edges). -/
@[expose]
def octahedronGraph : SimpleGraph (Fin 6) where
  Adj u v := u.val ≠ v.val ∧ u.val % 3 ≠ v.val % 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `octahedronGraph`. -/
instance instDecidableRelOctahedronGraphAdj : DecidableRel octahedronGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val ≠ v.val ∧ u.val % 3 ≠ v.val % 3))

/-- `octahedronGraph` has `12` edges. -/
theorem octahedronGraph_card_edges : octahedronGraph.edgeFinset.card = 12 := by
  decide

/-- Every vertex of `octahedronGraph` has even degree (`4`). -/
theorem octahedronGraph_even_degree (v : Fin 6) : Even (octahedronGraph.degree v) := by
  fin_cases v <;> decide

/-- `octahedronGraph` is connected. -/
theorem octahedronGraph_connected : octahedronGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 6, octahedronGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact (show octahedronGraph.Adj 0 1 by decide).reachable
    · exact (show octahedronGraph.Adj 0 2 by decide).reachable
    · exact (show octahedronGraph.Adj 0 1 by decide).reachable.trans
        (show octahedronGraph.Adj 1 3 by decide).reachable
    · exact (show octahedronGraph.Adj 0 4 by decide).reachable
    · exact (show octahedronGraph.Adj 0 5 by decide).reachable
  exact (h0 u).symm.trans (h0 v)

/-- `octahedronGraph` is Eulerian (`HasEulerianCircuit`). -/
theorem octahedronGraph_hasEulerianCircuit : HasEulerianCircuit octahedronGraph :=
  hasEulerianCircuit_of_connected_even_degree octahedronGraph_connected octahedronGraph_even_degree

/-- Triangle `A = (0, 1, 2)` in `octahedronGraph`. -/
def octTriA : CycleOf octahedronGraph :=
  mkCycle3 (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `B = (0, 4, 5)` in `octahedronGraph`. -/
def octTriB : CycleOf octahedronGraph :=
  mkCycle3 (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `C = (3, 1, 5)` in `octahedronGraph`. -/
def octTriC : CycleOf octahedronGraph :=
  mkCycle3 (a := 3) (b := 1) (c := 5) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Triangle `D = (3, 4, 2)` in `octahedronGraph`. -/
def octTriD : CycleOf octahedronGraph :=
  mkCycle3 (a := 3) (b := 4) (c := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octQuadA : CycleOf octahedronGraph :=
  mkCycle4 (a := 0) (b := 4) (c := 3) (d := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octPentA : CycleOf octahedronGraph :=
  mkCycle5 (a := 4) (b := 5) (c := 1) (d := 3) (e := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octQuadB : CycleOf octahedronGraph :=
  mkCycle4 (a := 0) (b := 1) (c := 3) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octPentB : CycleOf octahedronGraph :=
  mkCycle5 (a := 1) (b := 2) (c := 4) (d := 3) (e := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octQuadC : CycleOf octahedronGraph :=
  mkCycle4 (a := 3) (b := 4) (c := 0) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def octPentC : CycleOf octahedronGraph :=
  mkCycle5 (a := 4) (b := 2) (c := 1) (d := 0) (e := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma octTriA_edges : octTriA.edges = {s(0, 1), s(1, 2), s(2, 0)} :=
  mkCycle3_edges _ _ _ _ _

private lemma octTriB_edges : octTriB.edges = {s(0, 4), s(4, 5), s(5, 0)} :=
  mkCycle3_edges _ _ _ _ _

private lemma octTriC_edges : octTriC.edges = {s(3, 1), s(1, 5), s(5, 3)} :=
  mkCycle3_edges _ _ _ _ _

private lemma octTriD_edges : octTriD.edges = {s(3, 4), s(4, 2), s(2, 3)} :=
  mkCycle3_edges _ _ _ _ _

private lemma octQuadA_edges : octQuadA.edges = {s(0, 4), s(4, 3), s(3, 5), s(5, 0)} :=
  mkCycle4_edges _ _ _ _ _ _

private lemma octPentA_edges :
    octPentA.edges = {s(4, 5), s(5, 1), s(1, 3), s(3, 2), s(2, 4)} :=
  mkCycle5_edges _ _ _ _ _ _ _

private lemma octQuadB_edges : octQuadB.edges = {s(0, 1), s(1, 3), s(3, 2), s(2, 0)} :=
  mkCycle4_edges _ _ _ _ _ _

private lemma octPentB_edges :
    octPentB.edges = {s(1, 2), s(2, 4), s(4, 3), s(3, 5), s(5, 1)} :=
  mkCycle5_edges _ _ _ _ _ _ _

private lemma octQuadC_edges : octQuadC.edges = {s(3, 4), s(4, 0), s(0, 2), s(2, 3)} :=
  mkCycle4_edges _ _ _ _ _ _

private lemma octPentC_edges :
    octPentC.edges = {s(4, 2), s(2, 1), s(1, 0), s(0, 5), s(5, 4)} :=
  mkCycle5_edges _ _ _ _ _ _ _

private lemma isCycleDecomposition_of_three_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C₁ C₂ C₃ : CycleOf G}
    (h12 : Disjoint C₁.edges C₂.edges) (h13 : Disjoint C₁.edges C₃.edges)
    (h23 : Disjoint C₂.edges C₃.edges)
    (hun : C₁.edges ∪ C₂.edges ∪ C₃.edges = G.edgeFinset) :
    IsCycleDecomposition G {C₁, C₂, C₃} ∧ ({C₁, C₂, C₃} : Finset (CycleOf G)).card = 3 := by
  have hcard : ({C₁, C₂, C₃} : Finset (CycleOf G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges h12, ne_of_disjoint_edges h13])]
    rw [Finset.card_pair (ne_of_disjoint_edges h23)]
  refine ⟨?_, hcard⟩
  rw [isCycleDecomposition_iff_biUnion]
  refine ⟨?_, ?_⟩
  · rw [isCyclePacking_iff]
    intro X hX Y hY hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact h12
    · exact h13
    · exact h12.symm
    · exact (hne rfl).elim
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact (hne rfl).elim
  · simp only [Finset.biUnion_insert, Finset.singleton_biUnion]
    rw [← Finset.union_assoc]
    exact hun

/-- `maxECD octahedronGraph = 4`, attained by the four edge-disjoint triangles `{A, B, C, D}`. -/
theorem octahedronGraph_maxECD : maxECD octahedronGraph = 4 := by
  have hAB : Disjoint octTriA.edges octTriB.edges := by rw [octTriA_edges, octTriB_edges]; decide
  have hAC : Disjoint octTriA.edges octTriC.edges := by rw [octTriA_edges, octTriC_edges]; decide
  have hAD : Disjoint octTriA.edges octTriD.edges := by rw [octTriA_edges, octTriD_edges]; decide
  have hBC : Disjoint octTriB.edges octTriC.edges := by rw [octTriB_edges, octTriC_edges]; decide
  have hBD : Disjoint octTriB.edges octTriD.edges := by rw [octTriB_edges, octTriD_edges]; decide
  have hCD : Disjoint octTriC.edges octTriD.edges := by rw [octTriC_edges, octTriD_edges]; decide
  let S : Finset (CycleOf octahedronGraph) := {octTriA, octTriB, octTriC, octTriD}
  have hScard : S.card = 4 := by
    rw [show S = {octTriA, octTriB, octTriC, octTriD} from rfl]
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges hAB, ne_of_disjoint_edges hAC, ne_of_disjoint_edges hAD])]
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges hBC, ne_of_disjoint_edges hBD])]
    rw [Finset.card_pair (ne_of_disjoint_edges hCD)]
  have hSdec : IsCycleDecomposition octahedronGraph S := by
    rw [isCycleDecomposition_iff_biUnion]
    refine ⟨?_, ?_⟩
    · rw [isCyclePacking_iff]
      intro C₁ h₁ C₂ h₂ hne
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hAB
      · exact hAC
      · exact hAD
      · exact hAB.symm
      · exact (hne rfl).elim
      · exact hBC
      · exact hBD
      · exact hAC.symm
      · exact hBC.symm
      · exact (hne rfl).elim
      · exact hCD
      · exact hAD.symm
      · exact hBD.symm
      · exact hCD.symm
      · exact (hne rfl).elim
    · simp only [S, Finset.biUnion_insert, Finset.singleton_biUnion,
        octTriA_edges, octTriB_edges, octTriC_edges, octTriD_edges]
      decide
  have hge : 4 ≤ maxECD octahedronGraph := hScard ▸ hSdec.card_le_maxECD
  have hle : maxECD octahedronGraph ≤ 4 := by
    have h := maxECD_le_card_edgeFinset_div_three (G := octahedronGraph)
    rw [octahedronGraph_card_edges] at h
    omega
  omega

/-- **Section 4 (`main.tex:518`) non-covering restricted ILP witness**: on `octahedronGraph`,
there exist three valid 3-cycle decompositions `Hs 0, Hs 1, Hs 2` whose union
`C' = Hs 0 ∪ Hs 1 ∪ Hs 2` admits an optimal restricted-ILP solution `H = {octTriA, octTriB,
octTriC}` of size `3` that **does not cover all edges** (`¬ IsCycleDecomposition`), and for every
`GreedySelector`, `ilpHeuristicPostProcess` strictly improves `H` to an optimal 4-cycle
decomposition attaining `maxECD octahedronGraph = 4`. -/
theorem octahedron_restrictedILP_noncovering_witness :
    ∃ (Hs : Fin 3 → Finset (CycleOf octahedronGraph))
      (C' H : Finset (CycleOf octahedronGraph))
      (hopt : IsRestrictedILPOptimal octahedronGraph C' H),
      (∀ j : Fin 3, IsCycleDecomposition octahedronGraph (Hs j) ∧ (Hs j).card = 3) ∧
      C' = Hs 0 ∪ Hs 1 ∪ Hs 2 ∧
      H.card = 3 ∧
      ¬ IsCycleDecomposition octahedronGraph H ∧
      ∀ (sel : GreedySelector (Fin 6)),
        let post := ilpHeuristicPostProcess sel octahedronGraph_even_degree hopt.packing
        IsCycleDecomposition octahedronGraph post ∧ post.card = 4 := by
  -- Use explicit packing proof so the final quantifier does not depend on `‹_›`.
  have hAB : Disjoint octTriA.edges octTriB.edges := by rw [octTriA_edges, octTriB_edges]; decide
  have hAC : Disjoint octTriA.edges octTriC.edges := by rw [octTriA_edges, octTriC_edges]; decide
  have hBC : Disjoint octTriB.edges octTriC.edges := by rw [octTriB_edges, octTriC_edges]; decide
  let HA : Finset (CycleOf octahedronGraph) := {octTriA, octQuadA, octPentA}
  let HB : Finset (CycleOf octahedronGraph) := {octTriB, octQuadB, octPentB}
  let HC : Finset (CycleOf octahedronGraph) := {octTriC, octQuadC, octPentC}
  have hHA : IsCycleDecomposition octahedronGraph HA ∧ HA.card = 3 :=
    isCycleDecomposition_of_three_cycles
      (by rw [octTriA_edges, octQuadA_edges]; decide)
      (by rw [octTriA_edges, octPentA_edges]; decide)
      (by rw [octQuadA_edges, octPentA_edges]; decide)
      (by rw [octTriA_edges, octQuadA_edges, octPentA_edges]; decide)
  have hHB : IsCycleDecomposition octahedronGraph HB ∧ HB.card = 3 :=
    isCycleDecomposition_of_three_cycles
      (by rw [octTriB_edges, octQuadB_edges]; decide)
      (by rw [octTriB_edges, octPentB_edges]; decide)
      (by rw [octQuadB_edges, octPentB_edges]; decide)
      (by rw [octTriB_edges, octQuadB_edges, octPentB_edges]; decide)
  have hHC : IsCycleDecomposition octahedronGraph HC ∧ HC.card = 3 :=
    isCycleDecomposition_of_three_cycles
      (by rw [octTriC_edges, octQuadC_edges]; decide)
      (by rw [octTriC_edges, octPentC_edges]; decide)
      (by rw [octQuadC_edges, octPentC_edges]; decide)
      (by rw [octTriC_edges, octQuadC_edges, octPentC_edges]; decide)
  let Hs : Fin 3 → Finset (CycleOf octahedronGraph) := ![HA, HB, HC]
  let C' : Finset (CycleOf octahedronGraph) := HA ∪ HB ∪ HC
  let H : Finset (CycleOf octahedronGraph) := {octTriA, octTriB, octTriC}
  have hHcard : H.card = 3 := by
    rw [show H = {octTriA, octTriB, octTriC} from rfl]
    rw [Finset.card_insert_of_notMem (by
      simp [ne_of_disjoint_edges hAB, ne_of_disjoint_edges hAC])]
    rw [Finset.card_pair (ne_of_disjoint_edges hBC)]
  have hHpack : IsCyclePacking octahedronGraph H := by
    rw [isCyclePacking_iff]
    intro C₁ h₁ C₂ h₂ hne
    simp only [H, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact (hne rfl).elim
  have hHsub : H ⊆ C' := by
    intro c hc
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [HA]))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [HB]))
    · exact Finset.mem_union_right _ (by simp [HC])
  -- Every cycle in `C' \ H` has at least `4` edges, so no packing in `C'` can have `≥ 4` cycles.
  have hfour_of_not_H : ∀ c ∈ C', c ∉ H → 4 ≤ c.edges.card := by
    intro c hcC' hcH
    simp only [C', HA, HB, HC, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcC'
    have hnotA : c ≠ octTriA := fun h ↦ hcH (by simp [H, h])
    have hnotB : c ≠ octTriB := fun h ↦ hcH (by simp [H, h])
    have hnotC : c ≠ octTriC := fun h ↦ hcH (by simp [H, h])
    rcases hcC' with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact (hnotA rfl).elim
    · rw [octQuadA_edges]; decide
    · rw [octPentA_edges]; decide
    · exact (hnotB rfl).elim
    · rw [octQuadB_edges]; decide
    · rw [octPentB_edges]; decide
    · exact (hnotC rfl).elim
    · rw [octQuadC_edges]; decide
    · rw [octPentC_edges]; decide
  have hopt : IsRestrictedILPOptimal octahedronGraph C' H := by
    rw [isRestrictedILPOptimal_iff]
    refine ⟨isRestrictedILPFeasible_iff.mpr ⟨hHsub, hHpack⟩, fun H' hH' ↦ ?_⟩
    obtain ⟨hH'sub, hH'pack⟩ := isRestrictedILPFeasible_iff.mp hH'
    by_contra! hgt
    have h4le : 4 ≤ H'.card := by omega
    have hnot_sub : ¬ H' ⊆ H := fun hsub ↦ by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨c₀, hc₀H', hc₀notH⟩ := Finset.not_subset.mp hnot_sub
    have hc₀_ge4 : 4 ≤ c₀.edges.card := hfour_of_not_H c₀ (hH'sub hc₀H') hc₀notH
    have hdisj : Set.PairwiseDisjoint (H' : Set (CycleOf octahedronGraph)) CycleOf.edges :=
      isCyclePacking_iff.mp hH'pack
    have hsum_eq : (H'.biUnion CycleOf.edges).card = ∑ c ∈ H', c.edges.card :=
      Finset.card_biUnion hdisj
    have hsub_edges : H'.biUnion CycleOf.edges ⊆ octahedronGraph.edgeFinset := by
      intro e he
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
      exact c.edges_subset_edgeFinset hec
    have hsum_le12 : ∑ c ∈ H', c.edges.card ≤ 12 := by
      rw [← hsum_eq, ← octahedronGraph_card_edges]
      exact Finset.card_le_card hsub_edges
    have hsum_ge13 : 13 ≤ ∑ c ∈ H', c.edges.card := by
      rw [← Finset.add_sum_erase H' (fun c ↦ c.edges.card) hc₀H']
      have herase_ge : (H'.erase c₀).card * 3 ≤ ∑ c ∈ H'.erase c₀, c.edges.card := by
        calc
          (H'.erase c₀).card * 3 = ∑ _c ∈ H'.erase c₀, 3 := by simp
          _ ≤ ∑ c ∈ H'.erase c₀, c.edges.card :=
            Finset.sum_le_sum fun c _ ↦ c.three_le_card_edges
      have herase_card : (H'.erase c₀).card = H'.card - 1 := Finset.card_erase_of_mem hc₀H'
      omega
    omega
  have hnot_dec : ¬ IsCycleDecomposition octahedronGraph H := by
    intro hdec
    have hbi := (isCycleDecomposition_iff_biUnion.mp hdec).2
    have hmem : s((3 : Fin 6), (4 : Fin 6)) ∈ octahedronGraph.edgeFinset := by decide
    rw [← hbi] at hmem
    simp only [H, Finset.biUnion_insert, Finset.singleton_biUnion,
      octTriA_edges, octTriB_edges, octTriC_edges] at hmem
    exact absurd hmem (by decide)
  refine ⟨Hs, C', H, hopt, ?_, rfl, hHcard, hnot_dec, fun sel ↦ ?_⟩
  · intro j
    fin_cases j
    · exact hHA
    · exact hHB
    · exact hHC
  · have hspec := ilpHeuristicPostProcess_spec sel octahedronGraph_even_degree hopt.packing
    have hlt := card_lt_ilpHeuristicPostProcess_of_not_decomp sel octahedronGraph_even_degree
      hopt.packing hnot_dec
    have hle : (ilpHeuristicPostProcess sel octahedronGraph_even_degree hopt.packing).card ≤ 4 := by
      have h := hspec.1.card_le_maxECD
      rw [octahedronGraph_maxECD] at h
      exact h
    exact ⟨hspec.1, by omega⟩

end OctahedronWitness

section InstanceGenWitnesses

/-- Concrete witness for Algorithm 3 (`\label{alg:random_sequence}`, `main.tex:528-542`):
with `n = 8`, `m = 12`, and the 4 increments `[0, 2, 4, 6]`, Algorithm 3 outputs the exact degree
sequence `(4, 2, 4, 2, 4, 2, 4, 2)` of Figure 1's Eulerian graph, summing to `24 = 2 * 12`. -/
theorem fig1_randomEvenDegreeSeq_witness :
    (∀ i : Fin 8, randomEvenDegreeSeq 8 [0, 2, 4, 6] i = fig1Graph.degree i) ∧
    (∑ i : Fin 8, randomEvenDegreeSeq 8 [0, 2, 4, 6] i = 24) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> decide
  · exact sum_randomEvenDegreeSeq 8 12 (by omega) [0, 2, 4, 6] rfl

/-- Disconnected 6-vertex 2-regular graph `C_3 ⊔ C_3` (disjoint triangles `{0,1,2}` and `{3,4,5}`)
witnessing connectedness restoration via `twoSwitch` and `connectEvenGraph` (`main.tex:544`). -/
@[expose]
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u.val ≠ v.val ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `twoTrianglesGraph`. -/
instance instDecidableRelTwoTrianglesGraphAdj : DecidableRel twoTrianglesGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val ≠ v.val ∧ u.val / 3 = v.val / 3))

/-- Every vertex of `twoTrianglesGraph` has degree `2` (positive and even). -/
theorem twoTrianglesGraph_degree (w : Fin 6) : twoTrianglesGraph.degree w = 2 := by
  fin_cases w <;> decide

private lemma twoTrianglesGraph_reachable_iff (a b : Fin 6) :
    twoTrianglesGraph.Reachable a b ↔ a.val / 3 = b.val / 3 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  · intro hdiv
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact (show twoTrianglesGraph.Adj a b from ⟨Fin.val_ne_of_ne hab, hdiv⟩).reachable

/-- `twoTrianglesGraph` has exactly `2` connected components. -/
theorem twoTrianglesGraph_natCard_components :
    Nat.card twoTrianglesGraph.ConnectedComponent = 2 := by
  have : Fintype twoTrianglesGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let e : twoTrianglesGraph.ConnectedComponent ≃ Bool :=
    { toFun := Quot.lift (fun v : Fin 6 ↦ decide (v.val / 3 = 0)) (fun a b hab ↦ by
        have h := (twoTrianglesGraph_reachable_iff a b).mp hab
        simp [h])
      invFun := fun b ↦ if b then twoTrianglesGraph.connectedComponentMk 0
        else twoTrianglesGraph.connectedComponentMk 3
      left_inv := fun C ↦ by
        induction C using ConnectedComponent.ind with
        | _ v =>
          fin_cases v <;>
            exact ConnectedComponent.sound ((twoTrianglesGraph_reachable_iff _ _).mpr (by decide))
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- Concrete witness for a single `twoSwitch` (`main.tex:544`): rewiring edges `(0, 1)` and
`(3, 4)` of `C_3 ⊔ C_3` yields a connected Eulerian 2-regular graph (`C_6`) with `1` component. -/
theorem twoTriangles_twoSwitch_connected_witness :
    let G' := twoSwitch twoTrianglesGraph 0 1 3 4
    G'.Connected ∧
    HasEulerianCircuit G' ∧
    (∀ [DecidableRel G'.Adj] (w : Fin 6), G'.degree w = 2) ∧
    Nat.card G'.ConnectedComponent = 1 := by
  have huv : twoTrianglesGraph.Adj 0 1 := by decide
  have hxy : twoTrianglesGraph.Adj 3 4 := by decide
  have hcomp : ¬ twoTrianglesGraph.Reachable 0 3 := by
    rw [twoTrianglesGraph_reachable_iff]; decide
  have hev : ∀ w : Fin 6, Even (twoTrianglesGraph.degree w) := fun w ↦
    ⟨1, by rw [twoTrianglesGraph_degree w]⟩
  have hdrop := twoSwitch_natCard_connectedComponent_add_one hev huv hxy hcomp
  rw [twoTrianglesGraph_natCard_components] at hdrop
  have hcard1 : Nat.card (twoSwitch twoTrianglesGraph 0 1 3 4).ConnectedComponent = 1 := by omega
  have : Fintype (twoSwitch twoTrianglesGraph 0 1 3 4).ConnectedComponent := Fintype.ofFinite _
  have hfcard1 : Fintype.card (twoSwitch twoTrianglesGraph 0 1 3 4).ConnectedComponent = 1 := by
    rwa [Nat.card_eq_fintype_card] at hcard1
  have hsub : Subsingleton (twoSwitch twoTrianglesGraph 0 1 3 4).ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hfcard1)
  have hconn : (twoSwitch twoTrianglesGraph 0 1 3 4).Connected :=
    { preconnected := fun a b ↦
        ConnectedComponent.exact (Subsingleton.elim _ _)
      nonempty := ⟨0⟩ }
  have hdeg : ∀ [DecidableRel (twoSwitch twoTrianglesGraph 0 1 3 4).Adj] (w : Fin 6),
      (twoSwitch twoTrianglesGraph 0 1 3 4).degree w = 2 := fun w ↦ by
    rw [twoSwitch_degree_eq huv hxy hcomp w, twoTrianglesGraph_degree w]
  have heul : HasEulerianCircuit (twoSwitch twoTrianglesGraph 0 1 3 4) := by
    classical
    exact hasEulerianCircuit_of_connected_even_degree hconn
      (fun w ↦ ⟨1, by rw [hdeg w]⟩)
  exact ⟨hconn, heul, hdeg, hcard1⟩

/-- Concrete witness for `connectEvenGraph` (`main.tex:544`): on `twoTrianglesGraph`, every
`TwoSwitchSelector` terminates in exactly `1` 2-switch with a connected Eulerian 2-regular graph. -/
theorem twoTriangles_connectEvenGraph_witness (sel : TwoSwitchSelector (Fin 6)) :
    let hdeg : ∀ w : Fin 6, Even (twoTrianglesGraph.degree w) ∧ 0 < twoTrianglesGraph.degree w :=
      fun w ↦ ⟨⟨1, by rw [twoTrianglesGraph_degree w]⟩, by rw [twoTrianglesGraph_degree w]; omega⟩
    let res := connectEvenGraph sel twoTrianglesGraph hdeg
    res.1.Connected ∧
    (∀ [DecidableRel res.1.Adj] (w : Fin 6), res.1.degree w = 2) ∧
    HasEulerianCircuit res.1 ∧
    res.2 = 1 := by
  intro hdeg res
  have hspec := connectEvenGraph_spec sel twoTrianglesGraph hdeg
  rw [twoTrianglesGraph_natCard_components] at hspec
  have hsteps : res.2 + 1 = 2 := hspec.2.2.2
  refine ⟨hspec.1, fun w ↦ ?_, hspec.2.2.1, by omega⟩
  rw [hspec.2.1 w, twoTrianglesGraph_degree w]

end InstanceGenWitnesses

end Papers.arxiv_2203_05446
