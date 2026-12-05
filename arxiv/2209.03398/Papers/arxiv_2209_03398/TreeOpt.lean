module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.CGraph
public import CslibFrontier.Algorithms.Lean.Dijkstra.Client

import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Proof Tree Size (`TreeOpt`) and Shortest-Path Bridge

This module formalizes Section 4 (Definitions 7–8 and the `TreeOpt` algorithm of Figure 4,
`main.tex:1136-1266`) of Flatt et al., *Small Proofs from Congruence Closure* (`arXiv:2209.03398`).

## Main definitions

* `Papers.arxiv_2209_03398.CWalk`: weighted edge walks in a c-graph with `CWalk.weight`.
* `Papers.arxiv_2209_03398.CGraph.weightedDist`: shortest-path distance in `ℕ∞` under an edge
  weight function `w : E → ℕ∞`.
* `Papers.arxiv_2209_03398.CGraph.IsMinTreeSize`: the Minimum Tree Size Problem
  (Definition 8, `main.tex:1182-1186`).
* `Papers.arxiv_2209_03398.CGraph.treeOptWeights` and `CGraph.optimalTreeSize`: the bottom-up
  multi-pass `TreeOpt` algorithm (Figure 4, `main.tex:1222-1248`).
* `Papers.arxiv_2209_03398.CGraph.toDijkstraListInstance`: translation of a finite weighted
  c-graph pass into `Cslib.Algorithms.Dijkstra.ListInstance`.

## Main results

* `Papers.arxiv_2209_03398.CGraph.treeOptWeights_antitone`: edge weight upper bounds decrease
  monotonically across passes (`main.tex:1212-1213`).
* `Papers.arxiv_2209_03398.CGraph.weightedDist_treeOptWeights_eq_depth`: pass `k` computes the
  exact minimum tree size over proofs with congruence depth at most `k` (`main.tex:1209-1211`).
* `Papers.arxiv_2209_03398.CGraph.treeOptWeights_fixedPoint`: fixed point is reached after
  `|C|` iterations (`main.tex:1254-1257`).
* `Papers.arxiv_2209_03398.CGraph.optimalTreeSize_eq_minTreeSize`: exact optimality of
  `TreeOpt` (`main.tex:1214-1216`).
* `Papers.arxiv_2209_03398.CGraph.exists_minTreeSize_solution`: extraction of an optimal
  acyclic proof tree and valid sub-c-graph solving Definition 8 (`main.tex:1182-1186, 1218-1219`).
* `Papers.arxiv_2209_03398.CGraph.toDijkstraListInstance_dist_eq_weightedDist` and
  `CGraph.dijkstra_computes_weightedDist`: verified bridge to
  `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct` and `sum_rate_dijkstra_le`.
* `Papers.arxiv_2209_03398.treeOpt_apsp_bound_n5`, `treeOpt_sparse_bound_n3`, and
  `treeOpt_dense_product_ge_cubic`: complexity analysis (`main.tex:1258-1265`).
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-! ### Weighted Walks and Shortest Paths in a C-graph -/

/-- A walk of undirected edges in a c-graph `G`. -/
inductive CWalk {V : Type u} {E : Type v} (G : CGraph V E) : V → V → Type (max u v)
  /-- Empty walk at vertex `u`. -/
  | nil (u : V) : CWalk G u u
  /-- Prepend edge `e` linking `u` to `v` onto a walk from `v` to `w`. -/
  | cons {u v w : V} (e : E) (hl : G.Links e u v) (rest : CWalk G v w) : CWalk G u w

namespace CWalk

variable {V : Type u} {E : Type v} {G : CGraph V E}

/-- Total weight of a c-graph walk under edge weights `w : E → ℕ∞`. -/
def weight (w : E → ℕ∞) : {u v : V} → CWalk G u v → ℕ∞
  | _, _, .nil _ => 0
  | _, _, .cons e _ rest => w e + rest.weight w

@[simp]
theorem weight_nil (w : E → ℕ∞) (u : V) : (CWalk.nil (G := G) u).weight w = 0 := by rfl

@[simp]
theorem weight_cons (w : E → ℕ∞) {u v x : V} (e : E) (hl : G.Links e u v)
    (rest : CWalk G v x) : (CWalk.cons e hl rest).weight w = w e + rest.weight w := by rfl

/-- Concatenation of two c-graph walks. -/
def append : {a b c : V} → CWalk G a b → CWalk G b c → CWalk G a c
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e hl rest, q => .cons e hl (rest.append q)

@[simp]
theorem weight_append (w : E → ℕ∞) {a b c : V} (p : CWalk G a b) (q : CWalk G b c) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil _ => simp [append]
  | cons e hl rest ih => simp [append, ih, add_assoc]

/-- Reverse of an undirected c-graph walk. -/
def reverse : {a b : V} → CWalk G a b → CWalk G b a
  | _, _, .nil a => .nil a
  | _, _, .cons e hl rest => rest.reverse.append (.cons e hl.symm (.nil _))

@[simp]
theorem weight_reverse (w : E → ℕ∞) {a b : V} (p : CWalk G a b) :
    p.reverse.weight w = p.weight w := by
  induction p with
  | nil _ => simp [reverse]
  | cons e hl rest ih => simp [reverse, ih, add_comm]

/-- Single-edge walk. -/
def single {u v : V} (e : E) (hl : G.Links e u v) : CWalk G u v :=
  .cons e hl (.nil v)

@[simp]
theorem weight_single (w : E → ℕ∞) {u v : V} (e : E) (hl : G.Links e u v) :
    (CWalk.single e hl).weight w = w e := by
  simp [single]

/-- Monotonicity of walk weight in the edge-weight function. -/
theorem weight_mono {w₁ w₂ : E → ℕ∞} (hle : ∀ e, w₁ e ≤ w₂ e) {u v : V} (p : CWalk G u v) :
    p.weight w₁ ≤ p.weight w₂ := by
  induction p with
  | nil _ => simp
  | cons e _ _ ih => exact add_le_add (hle e) ih

/-- List of edges traversed by a walk. -/
def edgeList : {u v : V} → CWalk G u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ rest => e :: rest.edgeList

@[simp]
theorem edgeList_nil (u : V) : (CWalk.nil (G := G) u).edgeList = [] := by rfl

@[simp]
theorem edgeList_cons {u v w : V} (e : E) (hl : G.Links e u v) (rest : CWalk G v w) :
    (CWalk.cons e hl rest).edgeList = e :: rest.edgeList := by rfl

@[simp]
theorem edgeList_single {u v : V} (e : E) (hl : G.Links e u v) :
    (CWalk.single e hl).edgeList = [e] := by rfl

@[simp]
theorem edgeList_append {a b c : V} (p : CWalk G a b) (q : CWalk G b c) :
    (p.append q).edgeList = p.edgeList ++ q.edgeList := by
  induction p with
  | nil _ => rfl
  | cons e hl rest ih => simp [append, ih]

@[simp]
theorem edgeList_reverse {a b : V} (p : CWalk G a b) :
    p.reverse.edgeList = p.edgeList.reverse := by
  induction p with
  | nil _ => rfl
  | cons e hl rest ih => simp [reverse, ih]

end CWalk

namespace CGraph

variable {V : Type u} {E : Type v}

/-- Shortest-path distance between `u` and `v` in `G` under nonnegative extended edge weights
`w : E → ℕ∞` (`⊤` if no finite-weight walk exists). -/
noncomputable def weightedDist (G : CGraph V E) (w : E → ℕ∞) (u v : V) : ℕ∞ :=
  ⨅ (p : CWalk G u v), p.weight w

/-- Every walk upper-bounds `weightedDist`. -/
theorem weightedDist_le (G : CGraph V E) (w : E → ℕ∞) {u v : V} (p : CWalk G u v) :
    G.weightedDist w u v ≤ p.weight w :=
  iInf_le _ p

/-- Lower-bound characterization of `weightedDist`. -/
theorem le_weightedDist_iff (G : CGraph V E) (w : E → ℕ∞) {u v : V} {d : ℕ∞} :
    d ≤ G.weightedDist w u v ↔ ∀ p : CWalk G u v, d ≤ p.weight w :=
  le_iInf_iff

@[simp]
theorem weightedDist_self (G : CGraph V E) (w : E → ℕ∞) (u : V) :
    G.weightedDist w u u = 0 :=
  le_antisymm (by simpa using G.weightedDist_le w (.nil u)) zero_le

/-- Symmetry of undirected weighted shortest-path distance. -/
theorem weightedDist_symm (G : CGraph V E) (w : E → ℕ∞) (u v : V) :
    G.weightedDist w u v = G.weightedDist w v u := by
  refine le_antisymm ?_ ?_
  · rw [le_weightedDist_iff]
    intro p
    simpa [CWalk.weight_reverse] using G.weightedDist_le w p.reverse
  · rw [le_weightedDist_iff]
    intro p
    simpa [CWalk.weight_reverse] using G.weightedDist_le w p.reverse

/-- Triangle inequality for `weightedDist`. -/
theorem weightedDist_triangle (G : CGraph V E) (w : E → ℕ∞) (u v x : V) :
    G.weightedDist w u x ≤ G.weightedDist w u v + G.weightedDist w v x := by
  change G.weightedDist w u x ≤ (⨅ p : CWalk G u v, p.weight w) + (⨅ q : CWalk G v x, q.weight w)
  rw [ENat.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q ↦ ?_
  simpa [CWalk.weight_append] using G.weightedDist_le w (p.append q)

/-- Monotonicity of `weightedDist` in the edge weights. -/
theorem weightedDist_mono (G : CGraph V E) {w₁ w₂ : E → ℕ∞} (hle : ∀ e, w₁ e ≤ w₂ e) (u v : V) :
    G.weightedDist w₁ u v ≤ G.weightedDist w₂ u v := by
  rw [le_weightedDist_iff]
  intro p
  exact (G.weightedDist_le w₁ p).trans (p.weight_mono hle)

/-! ### Definition 8 and the `TreeOpt` Algorithm (Figure 4, `main.tex:1182-1265`) -/

/-- **The Minimum Tree Size Problem** (Definition 8, `main.tex:1182-1186`): `G'` is a valid
sub-c-graph of `G` e-connecting `s` and `t` whose minimum proof tree size is minimal among all
such valid sub-c-graphs. -/
def IsMinTreeSize [DecidableEq E] (G G' : CGraph V E) (s t : V) : Prop :=
  G'.IsSubCGraph G ∧ G'.EConnected s t ∧
    ∀ G'' : CGraph V E, G''.IsSubCGraph G → G''.EConnected s t →
      G'.minTreeSize s t ≤ G''.minTreeSize s t

/-- Iterative edge weights maintained by `TreeOpt` (Figure 4, `main.tex:1222-1257`):
* Pass `0`: non-congruence edges have weight `1`; congruence edges have weight `⊤`.
* Pass `k + 1`: each congruence edge `e` with `j(e) = (c₁ = c₂)` receives weight
  `weightedDist G (treeOptWeights G k) c₁ c₂`. -/
noncomputable def treeOptWeights (G : CGraph V E) : ℕ → E → ℕ∞
  | 0, e =>
    @ite _ (e ∈ G.edges ∧ G.just e = .eq) (Classical.propDecidable _) 1 ⊤
  | k + 1, e =>
    @ite _ (e ∈ G.edges) (Classical.propDecidable _)
      (match G.just e with
      | .eq => 1
      | .cong c₁ c₂ => G.weightedDist (G.treeOptWeights k) c₁ c₂)
      ⊤

/-- Output of `TreeOpt` (`optimal_tree_size`, Figure 4, `main.tex:1229-1240`): shortest-path
distance from `s` to `t` after `|C|` bottom-up congruence passes. -/
noncomputable def optimalTreeSize (G : CGraph V E) (s t : V) : ℕ∞ :=
  G.weightedDist (G.treeOptWeights G.congEdges.card) s t

/-- Pass-0 weight of a direct equality edge is `1`. -/
theorem treeOptWeights_zero_eq {G : CGraph V E} {e : E} (he : e ∈ G.edges) (hj : G.just e = .eq) :
    G.treeOptWeights 0 e = 1 := by
  simp [treeOptWeights, he, hj]

/-- Pass-`k` weight of a direct equality edge is always `1`. -/
@[simp]
theorem treeOptWeights_eq {G : CGraph V E} (k : ℕ) {e : E} (he : e ∈ G.edges)
    (hj : G.just e = .eq) : G.treeOptWeights k e = 1 := by
  cases k <;> simp [treeOptWeights, he, hj]

/-- Pass-0 weight of a congruence edge is `⊤`. -/
theorem treeOptWeights_zero_cong {G : CGraph V E} {e : E} {c₁ c₂ : V}
    (hj : G.just e = .cong c₁ c₂) : G.treeOptWeights 0 e = ⊤ := by
  simp [treeOptWeights, hj]

/-- Pass-`(k + 1)` weight of a congruence edge is the pass-`k` shortest-path distance between its
justification children. -/
theorem treeOptWeights_succ_cong {G : CGraph V E} (k : ℕ) {e : E} {c₁ c₂ : V}
    (he : e ∈ G.edges) (hj : G.just e = .cong c₁ c₂) :
    G.treeOptWeights (k + 1) e = G.weightedDist (G.treeOptWeights k) c₁ c₂ := by
  simp [treeOptWeights, he, hj]

/-- Monotonicity across consecutive passes (`main.tex:1212-1213`): edge weights are
non-increasing at every pass. -/
theorem treeOptWeights_succ_le (G : CGraph V E) (k : ℕ) (e : E) :
    G.treeOptWeights (k + 1) e ≤ G.treeOptWeights k e := by
  induction k generalizing e with
  | zero =>
    by_cases he : e ∈ G.edges
    · cases hj : G.just e with
      | eq => simp [he, hj]
      | cong c₁ c₂ => rw [treeOptWeights_zero_cong hj]; exact le_top
    · simp [treeOptWeights, he]
  | succ k ih =>
    by_cases he : e ∈ G.edges
    · cases hj : G.just e with
      | eq => simp [he, hj]
      | cong c₁ c₂ =>
        simp only [treeOptWeights_succ_cong _ he hj]
        exact G.weightedDist_mono ih c₁ c₂
    · simp [treeOptWeights, he]

/-- Antitonicity of `treeOptWeights` in the pass index (`main.tex:1212-1213`). -/
theorem treeOptWeights_antitone (G : CGraph V E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (e : E) :
    G.treeOptWeights k₂ e ≤ G.treeOptWeights k₁ e := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (G.treeOptWeights_succ_le _ e).trans ih

/-- Minimum tree size over all proof trees of congruence depth at most `k`. -/
noncomputable def minTreeSizeDepth (G : CGraph V E) (k : ℕ) (u v : V) : ℕ∞ :=
  ⨅ (p : ProofTree G u v) (_ : p.depth ≤ k), (p.treeSize : ℕ∞)

/-- **Pass-by-pass characterization of `TreeOpt`** (`main.tex:1209-1211`): at pass `k`, the
shortest-path distance under `treeOptWeights G k` equals the exact minimum tree size over all
proof trees of congruence depth at most `k`. -/
theorem weightedDist_treeOptWeights_eq_minTreeSizeDepth (G : CGraph V E) (k : ℕ) (u v : V) :
    G.weightedDist (G.treeOptWeights k) u v = G.minTreeSizeDepth k u v := by
  induction k generalizing u v with
  | zero =>
    refine le_antisymm ?_ ?_
    · rw [minTreeSizeDepth]
      refine le_iInf₂ fun p hp ↦ ?_
      induction p with
      | refl u => simp
      | eqEdge e hl hj =>
        simpa [hl.edge_mem, hj] using G.weightedDist_le (G.treeOptWeights 0) (.single e hl)
      | congEdge _ _ _ _ _ => simp at hp
      | trans p₁ p₂ ih₁ ih₂ =>
        simp only [ProofTree.depth_trans, Nat.max_le] at hp
        calc G.weightedDist (G.treeOptWeights 0) _ _
            ≤ G.weightedDist (G.treeOptWeights 0) _ _ +
                G.weightedDist (G.treeOptWeights 0) _ _ := G.weightedDist_triangle _ _ _ _
          _ ≤ (p₁.treeSize : ℕ∞) + (p₂.treeSize : ℕ∞) := add_le_add (ih₁ hp.1) (ih₂ hp.2)
          _ = ((p₁.trans p₂).treeSize : ℕ∞) := by simp
    · rw [le_weightedDist_iff]
      intro q
      induction q with
      | nil u =>
        rw [minTreeSizeDepth]
        exact iInf_le_of_le (ProofTree.refl (G := G) u) (iInf_le_of_le (by simp) (by simp))
      | cons e hl rest ih =>
        cases hj : G.just e with
        | cong c₁ c₂ => rw [CWalk.weight_cons, treeOptWeights_zero_cong hj]; simp
        | eq =>
          simp only [CWalk.weight_cons, treeOptWeights_zero_eq hl.edge_mem hj]
          rw [minTreeSizeDepth] at ih ⊢
          calc ⨅ (p : ProofTree G _ _) (_ : p.depth ≤ 0), (p.treeSize : ℕ∞)
              ≤ 1 + ⨅ (r : ProofTree G _ _) (_ : r.depth ≤ 0), (r.treeSize : ℕ∞) := by
                rw [ENat.add_iInf]
                refine le_iInf fun r ↦ ?_
                rw [ENat.add_iInf]
                refine le_iInf fun hr ↦ ?_
                have hd : ((ProofTree.eqEdge e hl hj).trans r).depth ≤ 0 := by simp [hr]
                exact iInf_le_of_le ((ProofTree.eqEdge e hl hj).trans r)
                  (iInf_le_of_le hd (by simp))
            _ ≤ 1 + rest.weight (G.treeOptWeights 0) := add_le_add le_rfl ih
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · rw [minTreeSizeDepth]
      refine le_iInf₂ fun p hp ↦ ?_
      induction p with
      | refl u => simp
      | eqEdge e hl hj =>
        simpa [hl.edge_mem, hj] using G.weightedDist_le (G.treeOptWeights (k + 1)) (.single e hl)
      | @congEdge e u' v' c₁ c₂ hl hj sub _ =>
        simp only [ProofTree.depth_congEdge] at hp
        have hsub_le : G.weightedDist (G.treeOptWeights k) c₁ c₂ ≤ (sub.treeSize : ℕ∞) := by
          rw [ih, minTreeSizeDepth]
          exact iInf_le_of_le sub (iInf_le_of_le (by omega) le_rfl)
        calc G.weightedDist (G.treeOptWeights (k + 1)) u' v'
            ≤ (CWalk.single e hl).weight (G.treeOptWeights (k + 1)) :=
              G.weightedDist_le _ (.single e hl)
          _ = G.weightedDist (G.treeOptWeights k) c₁ c₂ := by
              rw [CWalk.weight_single, treeOptWeights_succ_cong k hl.edge_mem hj]
          _ ≤ ((ProofTree.congEdge e hl hj sub).treeSize : ℕ∞) := by simpa using hsub_le
      | trans p₁ p₂ ih₁ ih₂ =>
        simp only [ProofTree.depth_trans, Nat.max_le] at hp
        calc G.weightedDist (G.treeOptWeights (k + 1)) _ _
            ≤ G.weightedDist (G.treeOptWeights (k + 1)) _ _ +
                G.weightedDist (G.treeOptWeights (k + 1)) _ _ := G.weightedDist_triangle _ _ _ _
          _ ≤ (p₁.treeSize : ℕ∞) + (p₂.treeSize : ℕ∞) := add_le_add (ih₁ hp.1) (ih₂ hp.2)
          _ = ((p₁.trans p₂).treeSize : ℕ∞) := by simp
    · rw [le_weightedDist_iff]
      intro q
      induction q with
      | nil u =>
        rw [minTreeSizeDepth]
        exact iInf_le_of_le (ProofTree.refl (G := G) u) (iInf_le_of_le (by simp) (by simp))
      | cons e hl rest ihr =>
        simp only [CWalk.weight_cons]
        cases hj : G.just e with
        | eq =>
          rw [treeOptWeights_eq (k + 1) hl.edge_mem hj]
          rw [minTreeSizeDepth] at ihr ⊢
          calc ⨅ (p : ProofTree G _ _) (_ : p.depth ≤ k + 1), (p.treeSize : ℕ∞)
              ≤ 1 + ⨅ (r : ProofTree G _ _) (_ : r.depth ≤ k + 1), (r.treeSize : ℕ∞) := by
                rw [ENat.add_iInf]
                refine le_iInf fun r ↦ ?_
                rw [ENat.add_iInf]
                refine le_iInf fun hr ↦ ?_
                have hd : ((ProofTree.eqEdge e hl hj).trans r).depth ≤ k + 1 := by simp [hr]
                exact iInf_le_of_le ((ProofTree.eqEdge e hl hj).trans r)
                  (iInf_le_of_le hd (by simp))
            _ ≤ 1 + rest.weight (G.treeOptWeights (k + 1)) := add_le_add le_rfl ihr
        | cong c₁ c₂ =>
          rw [treeOptWeights_succ_cong k hl.edge_mem hj, ih c₁ c₂]
          rw [minTreeSizeDepth] at ihr ⊢
          calc ⨅ (p : ProofTree G _ _) (_ : p.depth ≤ k + 1), (p.treeSize : ℕ∞)
              ≤ (⨅ (sub : ProofTree G c₁ c₂) (_ : sub.depth ≤ k), (sub.treeSize : ℕ∞)) +
                  (⨅ (r : ProofTree G _ _) (_ : r.depth ≤ k + 1), (r.treeSize : ℕ∞)) := by
                rw [ENat.iInf_add]
                refine le_iInf fun sub ↦ ?_
                rw [ENat.iInf_add]
                refine le_iInf fun hsub ↦ ?_
                rw [ENat.add_iInf]
                refine le_iInf fun r ↦ ?_
                rw [ENat.add_iInf]
                refine le_iInf fun hr ↦ ?_
                have hd : ((ProofTree.congEdge e hl hj sub).trans r).depth ≤ k + 1 := by
                  simp only [ProofTree.depth_trans, ProofTree.depth_congEdge]
                  exact max_le (Nat.succ_le_succ hsub) hr
                exact iInf_le_of_le ((ProofTree.congEdge e hl hj sub).trans r)
                  (iInf_le_of_le hd (by simp))
            _ ≤ (⨅ (sub : ProofTree G c₁ c₂) (_ : sub.depth ≤ k), (sub.treeSize : ℕ∞)) +
                  rest.weight (G.treeOptWeights (k + 1)) := add_le_add le_rfl ihr

/-- For every `k ≥ |C|`, depth-`k` minimum tree size equals unconstrained `minTreeSize`. -/
theorem minTreeSizeDepth_eq_minTreeSize (G : CGraph V E) {k : ℕ}
    (hk : G.congEdges.card ≤ k) (u v : V) :
    G.minTreeSizeDepth k u v = G.minTreeSize u v := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_minTreeSize_iff]
    intro p
    obtain ⟨q, ha, hts, _, _, _⟩ := p.exists_isAcyclic_le
    have hd : q.depth ≤ k := ha.depth_le_card_congEdges.trans hk
    rw [minTreeSizeDepth]
    exact iInf_le_of_le q (iInf_le_of_le hd (ENat.natCast_le_natCast.mpr hts))
  · rw [minTreeSizeDepth]
    exact le_iInf₂ fun p _ ↦ G.minTreeSize_le p

/-- **Fixed-point theorem for `TreeOpt`** (`main.tex:1254-1257`): after `|C|` passes, the
edge-weight vector has reached a fixed point and no subsequent pass changes any weight. -/
theorem treeOptWeights_fixedPoint (G : CGraph V E) {k : ℕ}
    (hk : G.congEdges.card ≤ k) :
    G.treeOptWeights k = G.treeOptWeights G.congEdges.card := by
  classical
  funext e
  refine le_antisymm (G.treeOptWeights_antitone hk e) ?_
  by_cases he : e ∈ G.edges
  · cases hj : G.just e with
    | eq => simp [he, hj]
    | cong c₁ c₂ =>
      cases k with
      | zero =>
        have hc0 : G.congEdges.card = 0 := Nat.eq_zero_of_le_zero hk
        have hmem : e ∈ G.congEdges := mem_congEdges.mpr ⟨he, by simp [hj]⟩
        have hpos : 0 < G.congEdges.card := Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      | succ m =>
        rw [treeOptWeights_succ_cong m he hj,
          weightedDist_treeOptWeights_eq_minTreeSizeDepth]
        cases hc : G.congEdges.card with
        | zero =>
          have hmem : e ∈ G.congEdges := mem_congEdges.mpr ⟨he, by simp [hj]⟩
          have hpos : 0 < G.congEdges.card := Finset.card_pos.mpr ⟨e, hmem⟩
          omega
        | succ c =>
          rw [treeOptWeights_succ_cong c he hj,
            weightedDist_treeOptWeights_eq_minTreeSizeDepth]
          rw [minTreeSizeDepth, minTreeSizeDepth]
          refine le_iInf₂ fun p _ ↦ ?_
          let P : ℕ → Prop := fun n ↦ ∃ q : ProofTree G c₁ c₂, q.nodeCount = n ∧
            q.treeSize ≤ p.treeSize
          have hex : ∃ n, P n := ⟨p.nodeCount, p, rfl, le_rfl⟩
          obtain ⟨q₀, hnc₀, hts₀⟩ := Nat.find_spec hex
          obtain ⟨q, ha, htsq, _, hncq, _⟩ := q₀.exists_isAcyclic_le
          have hnotmem : e ∉ q.usedEdges := by
            intro hme
            obtain ⟨sub, hlt, htss, _, _⟩ := ProofTree.exists_smaller_of_mem_usedEdges hj q hme
            have hmin : q₀.nodeCount ≤ sub.nodeCount :=
              hnc₀.symm ▸ Nat.find_min' hex ⟨sub, rfl, htss.trans (htsq.trans hts₀)⟩
            omega
          have hsub_erase : q.usedEdges ∩ G.congEdges ⊆ G.congEdges.erase e := by
            intro x hx
            rw [Finset.mem_erase]
            rcases Finset.mem_inter.mp hx with ⟨hxq, hxc⟩
            exact ⟨fun hxe ↦ hnotmem (hxe ▸ hxq), hxc⟩
          have hcard_lt : (q.usedEdges ∩ G.congEdges).card ≤ c := by
            have hmem : e ∈ G.congEdges := mem_congEdges.mpr ⟨he, by simp [hj]⟩
            have h1 := Finset.card_le_card hsub_erase
            have h2 := Finset.card_erase_of_mem hmem
            omega
          have hd : q.depth ≤ c := ha.depth_le_card_usedCongEdges.trans hcard_lt
          exact iInf_le_of_le q (iInf_le_of_le hd (ENat.natCast_le_natCast.mpr (htsq.trans hts₀)))
  · cases k <;> cases hc : G.congEdges.card <;> simp [treeOptWeights, he]

/-- **Optimality of `TreeOpt`** (Section 4.1, `main.tex:1214-1216`): `optimalTreeSize G s t`
equals the exact minimum proof tree size `minTreeSize G s t` over all valid proofs of `s = t`. -/
theorem optimalTreeSize_eq_minTreeSize (G : CGraph V E) (s t : V) :
    G.optimalTreeSize s t = G.minTreeSize s t := by
  rw [optimalTreeSize, weightedDist_treeOptWeights_eq_minTreeSizeDepth,
    minTreeSizeDepth_eq_minTreeSize G le_rfl]

/-- Shortest-path distance under the converged `TreeOpt` weights `treeOptWeights |C|` equals
exact `minTreeSize`. -/
theorem weightedDist_treeOptWeights_card_eq_minTreeSize (G : CGraph V E) (s t : V) :
    G.weightedDist (G.treeOptWeights G.congEdges.card) s t = G.minTreeSize s t :=
  G.optimalTreeSize_eq_minTreeSize s t

/-- `optimalTreeSize G s t` is finite iff `s` and `t` are e-connected in `G`. -/
theorem optimalTreeSize_lt_top_iff [DecidableEq E] (G : CGraph V E) (s t : V) :
    G.optimalTreeSize s t < ⊤ ↔ G.EConnected s t := by
  rw [optimalTreeSize_eq_minTreeSize, minTreeSize_lt_top_iff]

/-- **Proof extraction & Definition 8 solution** (`main.tex:1182-1186, 1218-1219`): whenever `s`
and `t` are e-connected in `G`, there exists an acyclic proof tree achieving `optimalTreeSize`
whose induced valid sub-c-graph solves the Minimum Tree Size Problem (Definition 8). -/
theorem exists_minTreeSize_solution [DecidableEq E] {G : CGraph V E} {s t : V}
    (h : G.EConnected s t) :
    ∃ (p : ProofTree G s t), p.IsAcyclic ∧
      (p.treeSize : ℕ∞) = G.optimalTreeSize s t ∧
      G.IsMinTreeSize (G.withEdges p.usedEdges) s t := by
  obtain ⟨p, ha, hts⟩ := G.exists_proofTree_eq_minTreeSize h
  refine ⟨p, ha, hts.trans (G.optimalTreeSize_eq_minTreeSize s t).symm, ?_⟩
  refine ⟨ha.isSubCGraph_usedEdges.1, ha.isSubCGraph_usedEdges.2, fun G'' hsub'' _ ↦ ?_⟩
  have hle_G : (G.withEdges p.usedEdges).minTreeSize s t ≤ (p.treeSize : ℕ∞) := by
    simpa using (G.withEdges p.usedEdges).minTreeSize_le (p.restrictTo Finset.Subset.rfl)
  calc (G.withEdges p.usedEdges).minTreeSize s t
      ≤ (p.treeSize : ℕ∞) := hle_G
    _ = G.minTreeSize s t := hts
    _ ≤ G''.minTreeSize s t := by
      rw [le_minTreeSize_iff]
      intro q
      simpa [ProofTree.treeSize_map] using G.minTreeSize_le (q.map hsub''.edgeSubset)

/-! ### Verified Bridge to `CslibFrontier.Algorithms.Lean.Dijkstra` -/

/-- Convert a finite c-graph `G : CGraph (Fin n) E` with edge weights `w : E → ℕ∞` and source
`src : Fin n` into a `Cslib.Algorithms.Dijkstra.ListInstance` by orienting each finite-weight
undirected edge in both directions. -/
@[expose]
noncomputable def toDijkstraListInstance {n : ℕ} (G : CGraph (Fin n) E) (w : E → ℕ∞)
    (src : Fin n) : Cslib.Algorithms.Dijkstra.ListInstance where
  n := n
  adj u :=
    G.edges.toList.filterMap fun e ↦
      match w e with
      | ⊤ => none
      | (c : ℕ) =>
        if G.fst e = u then some (G.snd e, c)
        else if G.snd e = u then some (G.fst e, c)
        else none
  source := src

/-- Adjacency characterization for `toDijkstraListInstance`. -/
private theorem mem_toDijkstraListInstance_adj {n : ℕ} (G : CGraph (Fin n) E)
    (w : E → ℕ∞) (src u v : Fin n) (c : ℕ) :
    (v, c) ∈ (G.toDijkstraListInstance w src).adj u ↔
      ∃ e : E, G.Links e u v ∧ w e = (c : ℕ∞) := by
  change (v, c) ∈ G.edges.toList.filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hmatch⟩
    have he' : e ∈ G.edges := Finset.mem_toList.mp he
    cases hw : w e with
    | top =>
      rw [hw] at hmatch
      change none = some (v, c) at hmatch
      cases hmatch
    | coe d =>
      simp only [hw] at hmatch
      split_ifs at hmatch with h1 h2
      · injection hmatch with hpair
        injection hpair with hv hc
        subst hv; subst hc
        exact ⟨e, Links.mk he' (Or.inl ⟨h1, rfl⟩), hw⟩
      · injection hmatch with hpair
        injection hpair with hv hc
        subst hv; subst hc
        exact ⟨e, Links.mk he' (Or.inr ⟨rfl, h2⟩), hw⟩
  · rintro ⟨e, hl, hw⟩
    refine ⟨e, Finset.mem_toList.mpr hl.edge_mem, ?_⟩
    rw [hw]
    rcases hl.endpoints with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · by_cases hfst : G.fst e = u
      · have hsnd : G.snd e = v := by
          have : u = v := hfst.symm.trans h1
          exact h2.trans this
        simp [hfst, hsnd]
      · have hvu : v ≠ u := fun h ↦ hfst (h1.trans h)
        simp [h1, h2, hvu]

private theorem dijkstra_path_addWeight_comp (I : Cslib.Algorithms.Dijkstra.Instance)
    {a b c : I.Vertex} (q₁ : Quiver.Path a b) (q₂ : Quiver.Path b c) :
    (q₁.comp q₂).addWeight I.arrowWeight =
      q₁.addWeight I.arrowWeight + q₂.addWeight I.arrowWeight := by
  induction q₂ with
  | nil => simp [Quiver.Path.comp, Quiver.Path.addWeight_nil]
  | cons p' arr' ih' =>
    simp [Quiver.Path.comp, Quiver.Path.addWeight_cons, ih', add_assoc]

private theorem dijkstra_dist_triangle (I : Cslib.Algorithms.Dijkstra.Instance)
    (a b c : I.Vertex) : I.dist a c ≤ I.dist a b + I.dist b c := by
  change (⨅ q : Quiver.Path (V := I.Vertex) a c, q.addWeight I.arrowWeight) ≤
    (⨅ q₁ : Quiver.Path (V := I.Vertex) a b, q₁.addWeight I.arrowWeight) +
    (⨅ q₂ : Quiver.Path (V := I.Vertex) b c, q₂.addWeight I.arrowWeight)
  rw [ENat.iInf_add]
  refine le_iInf fun q₁ ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q₂ ↦ ?_
  rw [← dijkstra_path_addWeight_comp I q₁ q₂]
  exact iInf_le _ (q₁.comp q₂)

/-- **Distance equivalence with `CslibFrontier` Dijkstra**: the shortest-path distance in
`G.toDijkstraListInstance w src` coincides identically with `G.weightedDist w`. -/
theorem toDijkstraListInstance_dist_eq_weightedDist {n : ℕ}
    (G : CGraph (Fin n) E) (w : E → ℕ∞) (src u v : Fin n) :
    (G.toDijkstraListInstance w src).dist u v = G.weightedDist w u v := by
  let L := G.toDijkstraListInstance w src
  let I := L.toInstance
  change I.dist u v = G.weightedDist w u v
  refine le_antisymm ?_ ?_
  · rw [le_weightedDist_iff]
    intro p
    induction p with
    | nil a =>
      have h0 : I.dist a a = 0 := I.dist_self a
      simp [h0]
    | @cons a b x e hl rest ih =>
      cases hw : w e with
      | top => simp [hw]
      | coe c =>
        simp only [CWalk.weight_cons, hw]
        have hadj : (b, c) ∈ L.adj a :=
          (mem_toDijkstraListInstance_adj G w src a b c).mpr ⟨e, hl, hw⟩
        let aL : Fin L.n := a
        let bL : Fin L.n := b
        have hlight : ∃ c', L.lightest aL bL = some c' ∧ c' ≤ c := by
          cases hlt : L.lightest aL bL with
          | none =>
            have hnone := (L.lightest_eq_none_iff (u := aL) (v := bL)).mp hlt
            exact (hnone c hadj).elim
          | some c' =>
            have hsome := (L.lightest_eq_some_iff (u := aL) (v := bL) (c := c')).mp hlt
            exact ⟨c', rfl, hsome.2 c hadj⟩
        obtain ⟨c', hc', hle⟩ := hlight
        have hI_ab : I.dist a b ≤ (c' : ℕ∞) := by
          let a' : I.Vertex := a
          let b' : I.Vertex := b
          let arr : Quiver.Hom (V := I.Vertex) a' b' := ⟨c', hc'⟩
          have h1 : I.dist a' b' ≤
              (Quiver.Path.nil.cons arr).addWeight I.arrowWeight :=
            iInf_le _ (Quiver.Path.nil.cons arr)
          rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add] at h1
          exact h1
        calc I.dist a x ≤ I.dist a b + I.dist b x := dijkstra_dist_triangle I a b x
          _ ≤ (c' : ℕ∞) + rest.weight w := add_le_add hI_ab ih
          _ ≤ (c : ℕ∞) + rest.weight w := add_le_add (ENat.natCast_le_natCast.mpr hle) le_rfl
  · have hdir : ∀ (a b : I.Vertex) (q : Quiver.Path a b),
        G.weightedDist w a b ≤ q.addWeight I.arrowWeight := by
      intro a b q
      induction q with
      | nil => simp [G.weightedDist_self w a]
      | @cons b' x' q arr ih =>
        rw [Quiver.Path.addWeight_cons]
        let bL : Fin L.n := b'
        let xL : Fin L.n := x'
        have hlight : L.lightest bL xL = some arr.1 := arr.2
        have hsome := (L.lightest_eq_some_iff (u := bL) (v := xL) (c := arr.1)).mp hlight
        let bF : Fin n := b'
        let xF : Fin n := x'
        obtain ⟨e, hl, hwe⟩ := (mem_toDijkstraListInstance_adj G w src bF xF arr.1).mp hsome.1
        have hedge : G.weightedDist w bF xF ≤ (arr.1 : ℕ∞) :=
          (G.weightedDist_le w (.single e hl)).trans_eq (by rw [CWalk.weight_single, hwe])
        calc G.weightedDist w a x'
            ≤ G.weightedDist w a b' + G.weightedDist w b' x' := G.weightedDist_triangle w a b' x'
          _ ≤ q.addWeight I.arrowWeight + I.arrowWeight arr :=
            add_le_add ih (by simpa [Cslib.Algorithms.Dijkstra.Instance.arrowWeight] using hedge)
    change G.weightedDist w u v ≤
      ⨅ q : Quiver.Path (V := I.Vertex) u v, q.addWeight I.arrowWeight
    exact le_iInf fun q ↦ hdir u v q

/-- **Verified Dijkstra pass execution**: running `Cslib.Algorithms.Lean.Dijkstra.dijkstra` on
`G.toDijkstraListInstance w src` computes exact `G.weightedDist w src v` for every vertex `v`,
with weighted operation count bounded by `Cslib.Algorithms.Lean.Dijkstra.rateBound`. -/
theorem dijkstra_computes_weightedDist {n : ℕ} {K Vcap : ℕ}
    (G : CGraph (Fin n) E) (w : E → ℕ∞) (src : Fin n)
    (hK : n * (G.toDijkstraListInstance w src).maxWeight ≤ K)
    (hV : n * (G.toDijkstraListInstance w src).maxWeight < Vcap) :
    let L := G.toDijkstraListInstance w src
    let sFinal := (Cslib.Algorithms.Lean.Dijkstra.spec n K Vcap).clientState
      (Cslib.Algorithms.Lean.Dijkstra.init L) (Cslib.Algorithms.Lean.Dijkstra.dijkstra src)
    Cslib.Algorithms.Lean.Dijkstra.HasDistances L sFinal ∧
    (∀ v : Fin n, L.dist src v = G.weightedDist w src v) ∧
    (∀ rate, (((Cslib.Algorithms.Lean.Dijkstra.spec n K Vcap).clientHistory
      (Cslib.Algorithms.Lean.Dijkstra.init L)
      (Cslib.Algorithms.Lean.Dijkstra.dijkstra src)).map
        fun o ↦ rate (Cslib.Algorithms.Lean.Dijkstra.kind o)).sum ≤
      Cslib.Algorithms.Lean.Dijkstra.rateBound rate n L.m) := by
  let L := G.toDijkstraListInstance w src
  have hcorr := Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct (K := K) (V := Vcap) L hK hV
  exact ⟨hcorr.2, fun v ↦ G.toDijkstraListInstance_dist_eq_weightedDist w src src v,
    fun rate ↦
      Cslib.Algorithms.Lean.Dijkstra.sum_rate_dijkstra_le (K := K) (V := Vcap) L hK hV rate⟩

end CGraph

/-! ### Asymptotic Complexity Bounds for `TreeOpt` (`main.tex:1258-1265`) -/

/-- Exact number of shortest-path calls in Figure 4 (`|C|` outer passes × `|C|` congruence edges
plus `1` final query = `|C|^2 + 1`, `main.tex:1236-1239, 1260`). -/
def treeOptShortestPathCalls {V : Type u} {E : Type v} (G : CGraph V E) : ℕ :=
  G.congEdges.card * G.congEdges.card + 1

/-- **Sparse-congruence `O(n^3)` bound** (`main.tex:1264-1265`): when `|C| ≤ c₁ * n` and
`|E| ≤ c₂ * n`, the per-edge shortest-path work `|C|^2 * |E|` is bounded by
`(c₁^2 * c₂) * n^3`. -/
theorem treeOpt_sparse_bound_n3 {c e n c₁ c₂ : ℕ} (hc : c ≤ c₁ * n) (he : e ≤ c₂ * n) :
    c * c * e ≤ c₁ * c₁ * c₂ * (n * n * n) := by
  have hcc : c * c ≤ (c₁ * n) * (c₁ * n) := Nat.mul_le_mul hc hc
  have hmul : c * c * e ≤ (c₁ * n) * (c₁ * n) * (c₂ * n) := Nat.mul_le_mul hcc he
  calc c * c * e ≤ (c₁ * n) * (c₁ * n) * (c₂ * n) := hmul
    _ = c₁ * c₁ * c₂ * (n * n * n) := by ring

/-- **All-pairs-per-pass `O(n^5)` bound** (`main.tex:1262-1263`): computing all-pairs shortest
paths (cost `O(n^3)` per pass) once per pass over `|C| ≤ n^2` passes yields total cost at most
`n^5`. -/
theorem treeOpt_apsp_bound_n5 {c n : ℕ} (hc : c ≤ n * n) :
    c * (n * n * n) ≤ n ^ 5 := by
  have h1 : c * (n * n * n) ≤ (n * n) * (n * n * n) := Nat.mul_le_mul_right _ hc
  calc c * (n * n * n) ≤ (n * n) * (n * n * n) := h1
    _ = n ^ 5 := by ring

/-- **Dense-graph note (`main.tex:1258-1263`)**: since `C ⊆ E` implies `|C| ≤ |E|`, the naive
per-edge shortest-path product `|C|^2 * |E|` is at least `|C|^3`; on dense graphs with
`|C| = n * (n - 1) / 2`, this product grows as `Ω(n^6)` rather than `O(n^5)` (exceeding
`K * n^5` for every constant `K` once `n` is large enough). -/
theorem treeOpt_dense_product_exceeds_n5 (K : ℕ) :
    ∃ n : ℕ, ∃ c e : ℕ, c = n * (n - 1) / 2 ∧ c ≤ e ∧ K * n ^ 5 < c * c * e := by
  let n : ℕ := 64 * K + 10
  let c : ℕ := n * (n - 1) / 2
  refine ⟨n, c, c, rfl, le_rfl, ?_⟩
  have h2c : 2 * c = n * (n - 1) := by
    have heven : n = 2 * (32 * K + 5) := by omega
    have hmul : n * (n - 1) = 2 * ((32 * K + 5) * (n - 1)) := by
      rw [heven, Nat.mul_assoc]
    change 2 * (n * (n - 1) / 2) = n * (n - 1)
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have hge : n * n ≤ 4 * c := by
    have h1 : n * (n - 1) + n = n * n := by
      cases hn : n with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have h2 : n ≤ n * (n - 1) := by
      have : 1 ≤ n - 1 := by omega
      exact Nat.le_mul_of_pos_right n this
    omega
  have hcub : (n * n) ^ 3 ≤ (4 * c) ^ 3 := Nat.pow_le_pow_left hge 3
  have hleft : (n * n) ^ 3 = n * n ^ 5 := by ring
  have hright : (4 * c) ^ 3 = 64 * (c * c * c) := by ring
  rw [hleft, hright] at hcub
  have hnpos : 0 < n ^ 5 := Nat.pow_pos (by omega)
  have hkn : 64 * K * n ^ 5 < n * n ^ 5 :=
    Nat.mul_lt_mul_of_pos_right (by omega : 64 * K < n) hnpos
  have hlt64 : 64 * (K * n ^ 5) < 64 * (c * c * c) := by
    calc 64 * (K * n ^ 5) = 64 * K * n ^ 5 := by ring
      _ < n * n ^ 5 := hkn
      _ ≤ 64 * (c * c * c) := hcub
  omega

end Papers.arxiv_2209_03398
