module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.Defs
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polytope Feasibility Characterization (Section 5)

This module formalizes Section 5 (`parts/polytope_feasibility.tex`) of `arXiv:2211.09106`
unconditionally under standard Lean axioms: for any red/blue edge-colored bipartite graph
`G = (U, V, E)` (`|U| = |V| = n`), the parity-matching LP relaxation

* `∑_{e ∈ δ(u)} x_e = 1` for all `u ∈ U ∪ V`,
* `∑_{e ∈ E_L} x_e ≥ 1` for all `L ∈ L_all(G)`,
* `x_e ≥ 0` for all `e ∈ E`

is feasible if and only if `G` contains a perfect matching with an odd number of red edges.

## Main definitions

* `Papers.arxiv_2211_09106.ColoredBipartiteGraph`: a red/blue edge-colored bipartite multigraph
  `G` on `U = Fin n`, `V = Fin n` given by its edge set `edges : Finset (Edge n)`.
* `Papers.arxiv_2211_09106.ColoredBipartiteGraph.IsFeasibleLP`: feasibility of the parity LP.
* `Papers.arxiv_2211_09106.ColoredBipartiteGraph.relevantEdges`: edges appearing in at least one
  perfect matching of `G`.
* `Papers.arxiv_2211_09106.ColoredBipartiteGraph.dirAdj`: directed graph on `Fin n ⊕ Fin n`
  orienting edges of a base matching `M₀` left-to-right and other relevant edges right-to-left.
* `Papers.arxiv_2211_09106.EvenCycle`: a simple directed alternating (even-length) cycle of
  colored edges in `Fin n ⊕ Fin n`.

## Main results

* `Papers.arxiv_2211_09106.claim_strong_con`: Claim `clm:strong-con`
  (`parts/polytope_feasibility.tex:32-42`): every connected component of relevant edges is strongly
  connected unless it is a single edge.
* `Papers.arxiv_2211_09106.claim_vio_cycle`: Claim `clm:vio-cycle`
  (`parts/polytope_feasibility.tex:75-84`): an even cycle has an odd number of red edges iff for
  every labeling `L` there are an odd number of violating edges.
* `Papers.arxiv_2211_09106.theorem_feasible_poly`: Theorem `thm:feasible-poly`
  (`parts/polytope_feasibility.tex:19-21`): the parity LP is feasible iff `G` has an odd-red
  perfect matching.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset Matrix

/-- A red/blue edge-colored bipartite graph `G = (U, V, E)` with `U = V = Fin n` and edge set
`edges ⊆ Edge n` (`parts/polytope_feasibility.tex:3-17`). -/
@[ext] structure ColoredBipartiteGraph (n : ℕ) : Type where
  /-- Colored edges of `G`. -/
  edges : Finset (Edge n)
  deriving DecidableEq

/-- A perfect matching `M` is contained in `G` iff every edge of `M` belongs to `G.edges`. -/
def ColoredBipartiteGraph.HasMatching {n : ℕ} (G : ColoredBipartiteGraph n)
    (M : PerfectMatching n) : Prop :=
  ∀ u : Fin n, M.edge u ∈ G.edges

/-- Characterization of `ColoredBipartiteGraph.HasMatching`. -/
theorem ColoredBipartiteGraph.hasMatching_iff {n : ℕ} (G : ColoredBipartiteGraph n)
    (M : PerfectMatching n) :
    G.HasMatching M ↔ ∀ u : Fin n, M.edge u ∈ G.edges := by rfl

/-- `G` has an odd-red perfect matching (`parts/polytope_feasibility.tex:3, 20`). -/
def ColoredBipartiteGraph.HasOddRedPM {n : ℕ} (G : ColoredBipartiteGraph n) : Prop :=
  ∃ M : PerfectMatching n, G.HasMatching M ∧ M.IsOddRed

/-- Characterization of `ColoredBipartiteGraph.HasOddRedPM`. -/
theorem ColoredBipartiteGraph.hasOddRedPM_iff {n : ℕ} (G : ColoredBipartiteGraph n) :
    G.HasOddRedPM ↔ ∃ M : PerfectMatching n, G.HasMatching M ∧ M.IsOddRed := by rfl

/-- Feasibility of the parity-matching LP relaxation on `G`
(`parts/polytope_feasibility.tex:6-10`). -/
def ColoredBipartiteGraph.IsFeasibleLP {n : ℕ} (G : ColoredBipartiteGraph n) : Prop :=
  ∃ x : Edge n → ℝ,
    (∀ e, 0 ≤ x e) ∧
    (∀ e, e ∉ G.edges → x e = 0) ∧
    (∀ u : Fin n, ∑ e ∈ G.edges with e.u = u, x e = 1) ∧
    (∀ v : Fin n, ∑ e ∈ G.edges with e.v = v, x e = 1) ∧
    (∀ L : ValidLabeling n, 1 ≤ ∑ e ∈ G.edges with L.1.violates e, x e)

/-- The set of relevant edges of `G`: edges contained in at least one perfect matching of `G`
(`parts/polytope_feasibility.tex:17`). -/
noncomputable def ColoredBipartiteGraph.relevantEdges {n : ℕ} (G : ColoredBipartiteGraph n) :
    Finset (Edge n) := by
  classical
  exact G.edges.filter fun e ↦ ∃ M : PerfectMatching n, G.HasMatching M ∧ M.memEdge e

/-- Membership in `G.relevantEdges`. -/
theorem ColoredBipartiteGraph.mem_relevantEdges_iff {n : ℕ} (G : ColoredBipartiteGraph n)
    (e : Edge n) :
    e ∈ G.relevantEdges ↔ e ∈ G.edges ∧ ∃ M : PerfectMatching n, G.HasMatching M ∧ M.memEdge e := by
  classical
  simp [relevantEdges]

/-- Directed adjacency on `Fin n ⊕ Fin n` induced by a base matching `M₀` of `G`:
matching edges `(u, v, c) ∈ M₀` are directed `inl u → inr v`, and non-matching relevant edges
`(u, v, c) ∈ relevantEdges \ M₀` are directed `inr v → inl u`
(`parts/polytope_feasibility.tex:31`). -/
def ColoredBipartiteGraph.dirAdj {n : ℕ} (G : ColoredBipartiteGraph n) (M₀ : PerfectMatching n)
    (a b : Fin n ⊕ Fin n) : Prop :=
  match a, b with
  | .inl u, .inr v => M₀.perm u = v ∧ M₀.edge u ∈ G.relevantEdges
  | .inr v, .inl u => ∃ c : Color, (⟨u, v, c⟩ : Edge n) ∈ G.relevantEdges ∧
      ¬ M₀.memEdge ⟨u, v, c⟩
  | _, _ => False

/-- Undirected adjacency on `Fin n ⊕ Fin n` induced by `G.relevantEdges`. -/
def ColoredBipartiteGraph.undirAdj {n : ℕ} (G : ColoredBipartiteGraph n)
    (a b : Fin n ⊕ Fin n) : Prop :=
  match a, b with
  | .inl u, .inr v => ∃ c : Color, (⟨u, v, c⟩ : Edge n) ∈ G.relevantEdges
  | .inr v, .inl u => ∃ c : Color, (⟨u, v, c⟩ : Edge n) ∈ G.relevantEdges
  | _, _ => False

/-- A single-edge component of `G.relevantEdges` containing `a` means `a` has a unique neighbor
and only one relevant edge touches that pair. -/
def ColoredBipartiteGraph.IsSingleEdgeComponent {n : ℕ} (G : ColoredBipartiteGraph n)
    (a : Fin n ⊕ Fin n) : Prop :=
  ∃ e : Edge n, e ∈ G.relevantEdges ∧
    (a = .inl e.u ∨ a = .inr e.v) ∧
    ∀ e' ∈ G.relevantEdges, (e'.u = e.u ∨ e'.v = e.v) → e' = e

/-- Helper: given two perfect matchings `M₀`, `M₁` of `G` and any `u` with `M₀.edge u ≠ M₁.edge u`,
following the alternating permutation `M₁.perm⁻¹ ∘ M₀.perm` yields a directed path in `dirAdj`
from `inl u` back to `inl u`, and in particular from `inr (M₀.perm u)` to `inl u`, and from
`inl u` to `inr (M₁.perm u)`. -/
private theorem dirAdj_cycle_of_two_matchings {n : ℕ} (G : ColoredBipartiteGraph n)
    {M₀ M₁ : PerfectMatching n} (hM₀ : G.HasMatching M₀) (hM₁ : G.HasMatching M₁)
    {u₀ : Fin n} (hne : M₀.edge u₀ ≠ M₁.edge u₀) :
    Relation.TransGen (G.dirAdj M₀) (.inr (M₀.perm u₀)) (.inl u₀) ∧
    Relation.TransGen (G.dirAdj M₀) (.inl u₀) (.inr (M₁.perm u₀)) := by
  -- Define permutation `φ : Fin n → Fin n := M₁.perm.symm ∘ M₀.perm`.
  let φ : Equiv.Perm (Fin n) := M₀.perm.trans M₁.perm.symm
  -- Every vertex `u` in the orbit of `u₀` under `φ` has `M₀.edge u ≠ M₁.edge u`!
  have horb_ne : ∀ k : ℕ, M₀.edge ((φ ^ k) u₀) ≠ M₁.edge ((φ ^ k) u₀) := by
    intro k
    induction k with
    | zero => simpa using hne
    | succ k ih =>
      -- `M₀.perm (φ^k u₀) = M₁.perm (φ^(k+1) u₀)`!
      by_contra heq
      have hperm : M₀.perm ((φ ^ (k + 1)) u₀) = M₁.perm ((φ ^ (k + 1)) u₀) := by
        simpa using congrArg Edge.v heq
      have hstep : M₁.perm ((φ ^ (k + 1)) u₀) = M₀.perm ((φ ^ k) u₀) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        simp [φ]
      have hu_eq : (φ ^ (k + 1)) u₀ = (φ ^ k) u₀ := M₀.perm.injective (hperm.trans hstep)
      have hprev : M₀.edge ((φ ^ k) u₀) = M₁.edge ((φ ^ k) u₀) := by
        rw [← hu_eq]; exact heq
      exact ih hprev
  -- For any `k`, `inr (M₀.perm (φ^k u₀)) → inl (φ^(k+1) u₀) → inr (M₀.perm (φ^(k+1) u₀))`!
  have hstep1 : ∀ k : ℕ, G.dirAdj M₀ (.inr (M₀.perm ((φ ^ k) u₀))) (.inl ((φ ^ (k + 1)) u₀)) := by
    intro k
    let u' := (φ ^ (k + 1)) u₀
    have hv : M₁.perm u' = M₀.perm ((φ ^ k) u₀) := by
      dsimp only [u']
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp [φ]
    refine ⟨M₁.color u', ?_, ?_⟩
    · rw [ColoredBipartiteGraph.mem_relevantEdges_iff]
      have hed : (⟨u', M₀.perm ((φ ^ k) u₀), M₁.color u'⟩ : Edge n) = M₁.edge u' :=
        Edge.ext (by simp) (by simpa using hv.symm) (by simp)
      rw [hed]
      exact ⟨hM₁ u', M₁, hM₁, M₁.memEdge_edge u'⟩
    · intro hmem
      rw [PerfectMatching.memEdge_iff] at hmem
      apply horb_ne (k + 1)
      exact Edge.ext (by simp) (by simpa using hmem.1.trans hv.symm) (by simpa using hmem.2)
  have hstep2 : ∀ k : ℕ, G.dirAdj M₀ (.inl ((φ ^ k) u₀)) (.inr (M₀.perm ((φ ^ k) u₀))) := by
    intro k
    refine ⟨rfl, ?_⟩
    rw [ColoredBipartiteGraph.mem_relevantEdges_iff]
    exact ⟨hM₀ _, M₀, hM₀, M₀.memEdge_edge _⟩
  -- Since `φ` has finite order `d ≥ 1`, `(φ ^ d) u₀ = u₀`.
  have hord_pos : 0 < orderOf φ := orderOf_pos φ
  have hpow_eq : (φ ^ orderOf φ) u₀ = u₀ := by
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hwalk : ∀ t : ℕ, 1 ≤ t →
      Relation.TransGen (G.dirAdj M₀) (.inr (M₀.perm u₀)) (.inl ((φ ^ t) u₀)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Relation.TransGen.single (by simpa using hstep1 0)
    | succ r hr ih =>
      exact (ih.tail (hstep2 r)).tail (hstep1 r)
  have h1 : Relation.TransGen (G.dirAdj M₀) (.inr (M₀.perm u₀)) (.inl u₀) := by
    have hw := hwalk (orderOf φ) (Nat.succ_le_of_lt hord_pos)
    rwa [hpow_eq] at hw
  -- Second goal: `inl u₀ →* inr (M₁.perm u₀)` via `φ⁻¹ u₀` (note `M₀.perm (φ⁻¹ u₀) = M₁.perm u₀`!)
  have hprev_eq : M₀.perm ((φ ^ (orderOf φ - 1)) u₀) = M₁.perm u₀ := by
    have hmul : φ ((φ ^ (orderOf φ - 1)) u₀) = u₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hord_pos, hpow_eq]
    have := congrArg M₁.perm hmul
    simpa [φ] using this
  have h2 : Relation.TransGen (G.dirAdj M₀) (.inl u₀) (.inr (M₁.perm u₀)) := by
    rw [← hprev_eq]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hord_pos) with h1ord | hgt1
    · have hsub0 : orderOf φ - 1 = 0 := by omega
      rw [hsub0]
      exact Relation.TransGen.single (by simpa using hstep2 0)
    · have hge1 : 1 ≤ orderOf φ - 1 := by omega
      exact (Relation.TransGen.head (by simpa using hstep2 0) (hwalk (orderOf φ - 1) hge1)).tail
        (hstep2 (orderOf φ - 1))
  exact ⟨h1, h2⟩

/-- **Claim `clm:strong-con` (`parts/polytope_feasibility.tex:32-42`)**:
for any base perfect matching `M₀` of `G` and any vertex `a` not in a single-edge component of
`G.relevantEdges`, every vertex `b` in the same undirected connected component of `G.relevantEdges`
is mutually reachable from `a` in the directed graph `G.dirAdj M₀`. -/
theorem claim_strong_con {n : ℕ} (G : ColoredBipartiteGraph n) {M₀ : PerfectMatching n}
    (hM₀ : G.HasMatching M₀) {a : Fin n ⊕ Fin n}
    (hnotSingle : ¬ G.IsSingleEdgeComponent a) :
    ∀ b : Fin n ⊕ Fin n, Relation.ReflTransGen G.undirAdj a b →
      Relation.ReflTransGen (G.dirAdj M₀) a b ∧ Relation.ReflTransGen (G.dirAdj M₀) b a := by
  -- First show every edge `(x, y)` in `a`'s component is bidirectionally reachable in `dirAdj`.
  have hedge_bidir : ∀ (u v : Fin n) (c : Color), (⟨u, v, c⟩ : Edge n) ∈ G.relevantEdges →
      Relation.ReflTransGen G.undirAdj a (.inl u) →
      Relation.ReflTransGen (G.dirAdj M₀) (.inl u) (.inr v) ∧
      Relation.ReflTransGen (G.dirAdj M₀) (.inr v) (.inl u) := by
    intro u v c he hreach
    rcases (G.mem_relevantEdges_iff _).mp he with ⟨_, M₁, hM₁, hM₁m⟩
    rcases (M₁.memEdge_iff _).mp hM₁m with ⟨hM₁v, hM₁c⟩
    by_cases hmem0 : M₀.memEdge ⟨u, v, c⟩
    · rcases (M₀.memEdge_iff _).mp hmem0 with ⟨hmem0v, hmem0c⟩
      -- `⟨u, v, c⟩ = M₀.edge u`. Since `a` is not in a single-edge component, some other relevant
      -- edge `e'` shares an endpoint with `M₀.edge u`.
      have hdir_fwd : Relation.ReflTransGen (G.dirAdj M₀) (.inl u) (.inr v) :=
        Relation.ReflTransGen.single ⟨hmem0v, by
          have : M₀.edge u = ⟨u, v, c⟩ :=
            Edge.ext (by simp) (by simpa using hmem0v) (by simpa using hmem0c)
          rw [this]; exact he⟩
      have hex_other : ∃ e' ∈ G.relevantEdges, (e'.u = u ∨ e'.v = v) ∧ e' ≠ ⟨u, v, c⟩ := by
        by_contra hall
        push Not at hall
        apply hnotSingle
        have hcomp : ∀ x : Fin n ⊕ Fin n, Relation.ReflTransGen G.undirAdj (.inl u) x →
            x = .inl u ∨ x = .inr v := by
          intro x hx
          induction hx with
          | refl => left; rfl
          | tail _ hstep ih =>
            rcases ih with rfl | rfl
            · cases ‹Fin n ⊕ Fin n› with
              | inl w => exact False.elim hstep
              | inr w =>
                rcases hstep with ⟨c', hc'⟩
                have heq' := hall ⟨u, w, c'⟩ hc' (Or.inl rfl)
                right; exact congrArg Sum.inr (congrArg Edge.v heq')
            · cases ‹Fin n ⊕ Fin n› with
              | inr w => exact False.elim hstep
              | inl w =>
                rcases hstep with ⟨c', hc'⟩
                have heq' := hall ⟨w, v, c'⟩ hc' (Or.inr rfl)
                left; exact congrArg Sum.inl (congrArg Edge.u heq')
        have hundir_symm : ∀ x y, G.undirAdj x y → G.undirAdj y x := by
          intro x y hxy
          cases x <;> cases y <;> simp only [ColoredBipartiteGraph.undirAdj] at hxy ⊢
          · exact hxy
          · exact hxy
        have hrev_gen : ∀ x y, Relation.ReflTransGen G.undirAdj x y →
            Relation.ReflTransGen G.undirAdj y x := fun x y hxy ↦ by
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact Relation.ReflTransGen.head (hundir_symm _ _ hstep) ih
        have hrev : Relation.ReflTransGen G.undirAdj (.inl u) a := hrev_gen a (.inl u) hreach
        exact ⟨⟨u, v, c⟩, he, hcomp a hrev, fun e' he' hinc ↦ hall e' he' hinc⟩
      rcases hex_other with ⟨e', he', hinc, hne'⟩
      rcases (G.mem_relevantEdges_iff e').mp he' with ⟨_, M₂, hM₂, hM₂m⟩
      rcases (M₂.memEdge_iff e').mp hM₂m with ⟨hM₂v, hM₂c⟩
      have hne_edge : M₀.edge u ≠ M₂.edge u := by
        intro heq
        have heqv : M₀.perm u = M₂.perm u := by simpa using congrArg Edge.v heq
        have heqc : M₀.color u = M₂.color u := by simpa using congrArg Edge.c heq
        apply hne'
        rcases hinc with hu' | hv'
        · refine Edge.ext hu' ?_ ?_
          · rw [← hM₂v, hu', ← heqv, hmem0v]
          · rw [← hM₂c, hu', ← heqc, hmem0c]
        · have hu_eq : e'.u = u := by
            apply M₂.perm.injective
            rw [hM₂v, hv', ← heqv, hmem0v]
          refine Edge.ext hu_eq hv' ?_
          rw [← hM₂c, hu_eq, ← heqc, hmem0c]
      have hcyc := (dirAdj_cycle_of_two_matchings G hM₀ hM₂ hne_edge).1
      rw [hmem0v] at hcyc
      exact ⟨hdir_fwd, hcyc.to_reflTransGen⟩
    · -- `⟨u, v, c⟩ ∈ relevantEdges \ M₀`: reverse edge is directly in `dirAdj`, forward comes from
      -- the alternating cycle of `M₀` and `M₁`!
      have hdir_rev : Relation.ReflTransGen (G.dirAdj M₀) (.inr v) (.inl u) :=
        Relation.ReflTransGen.single ⟨c, he, hmem0⟩
      have hne_edge : M₀.edge u ≠ M₁.edge u := by
        intro heq
        apply hmem0
        rw [PerfectMatching.memEdge_iff]
        have hv : M₀.perm u = M₁.perm u := by simpa using congrArg Edge.v heq
        have hc : M₀.color u = M₁.color u := by simpa using congrArg Edge.c heq
        exact ⟨hv.trans hM₁v, hc.trans hM₁c⟩
      have hcyc := (dirAdj_cycle_of_two_matchings G hM₀ hM₁ hne_edge).2
      rw [hM₁v] at hcyc
      exact ⟨hcyc.to_reflTransGen, hdir_rev⟩
  -- Induct along any undirected path from `a` to `b`!
  intro b hab
  induction hab with
  | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail x y hax hxy ih =>
    cases x with
    | inl u =>
      cases y with
      | inl w => exact False.elim hxy
      | inr v =>
        rcases hxy with ⟨c, hc⟩
        rcases hedge_bidir u v c hc hax with ⟨hfwd, hrev⟩
        exact ⟨ih.1.trans hfwd, hrev.trans ih.2⟩
    | inr v =>
      cases y with
      | inr w => exact False.elim hxy
      | inl u =>
        rcases hxy with ⟨c, hc⟩
        have hau : Relation.ReflTransGen G.undirAdj a (.inl u) := hax.tail ⟨c, hc⟩
        rcases hedge_bidir u v c hc hau with ⟨hfwd, hrev⟩
        exact ⟨ih.1.trans hrev, hfwd.trans ih.2⟩

/-- An alternating even cycle in `G_n` of length `2 * m` (`m ≥ 1`), represented as a list of
`m` left-to-right matching edges `(u_i, v_i, c_i)` and `m` right-to-left non-matching edges
`(u_{i+1 mod m}, v_i, d_i)` (`parts/polytope_feasibility.tex:75-84`). -/
@[ext] structure EvenCycle (n : ℕ) : Type where
  /-- Half-length `m ≥ 1` (the cycle has `2 * m` edges). -/
  halfLen : ℕ
  /-- Positivity `0 < halfLen`. -/
  halfLen_pos : 0 < halfLen
  /-- Left vertices `u_0, …, u_{m-1}` (distinct). -/
  u : Fin halfLen → Fin n
  /-- Right vertices `v_0, …, v_{m-1}` (distinct). -/
  v : Fin halfLen → Fin n
  /-- Colors of forward edges `(u_i, v_i)`. -/
  cFwd : Fin halfLen → Color
  /-- Colors of backward edges `(u_{(i+1) mod m}, v_i)`. -/
  cBwd : Fin halfLen → Color
  /-- Distinctness of left vertices. -/
  u_inj : Function.Injective u
  /-- Distinctness of right vertices. -/
  v_inj : Function.Injective v

/-- The `i`-th forward edge `(u_i, v_i, cFwd i)` of an `EvenCycle`. -/
def EvenCycle.fwdEdge {n : ℕ} (C : EvenCycle n) (i : Fin C.halfLen) : Edge n :=
  ⟨C.u i, C.v i, C.cFwd i⟩

/-- Cyclic successor in `Fin m` (`m > 0`). -/
def nextMod {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- `nextMod` is a bijection on `Fin m`. -/
def nextModEquiv {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun := nextMod hm
  invFun i := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    ext
    change ((i.val + 1) % m + m - 1) % m = i.val
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]
      have h2 : i.val + 1 + m - 1 = i.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have h1 : i.val + 1 = m := by omega
      rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    ext
    change ((i.val + m - 1) % m + 1) % m = i.val
    have hi := i.isLt
    by_cases h : i.val = 0
    · have h0 : (0 + m - 1) % m = m - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h, h0, Nat.sub_add_cancel (Nat.succ_le_of_lt hm), Nat.mod_self]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

/-- The `i`-th backward edge `(u_{(i+1) mod m}, v_i, cBwd i)` of an `EvenCycle`. -/
def EvenCycle.bwdEdge {n : ℕ} (C : EvenCycle n) (i : Fin C.halfLen) : Edge n :=
  ⟨C.u (nextMod C.halfLen_pos i), C.v i, C.cBwd i⟩

/-- Total number of red edges in an `EvenCycle`. -/
def EvenCycle.redCount {n : ℕ} (C : EvenCycle n) : ℕ :=
  (Finset.univ.filter fun i : Fin C.halfLen ↦ C.cFwd i = .red).card +
    (Finset.univ.filter fun i : Fin C.halfLen ↦ C.cBwd i = .red).card

/-- Total number of edges in `C` violating a labeling `L`. -/
def EvenCycle.violationCount {n : ℕ} (C : EvenCycle n) (L : Labeling n) : ℕ :=
  (Finset.univ.filter fun i : Fin C.halfLen ↦ L.violates (C.fwdEdge i)).card +
    (Finset.univ.filter fun i : Fin C.halfLen ↦ L.violates (C.bwdEdge i)).card

/-- Mod-2 bit identity for a single colored edge (local copy for Section 5). -/
private theorem violates_zmod2_edge {n : ℕ} (L : Labeling n) (e : Edge n) :
    (if L.violates e then (1 : ZMod 2) else 0) =
      (if e.c = .red then (0 : ZMod 2) else 1) +
        (if L.u e.u = true then (1 : ZMod 2) else 0) +
        (if L.v e.v = true then (1 : ZMod 2) else 0) := by
  cases hu : L.u e.u <;> cases hv : L.v e.v <;> cases hc : e.c <;>
    simp only [Labeling.violates_iff, hu, hv, hc] <;> decide

/-- Exact mod-2 parity equality for any `EvenCycle`: for every labeling `L`,
`C.violationCount L % 2 = C.redCount % 2`. -/
theorem EvenCycle.violationCount_mod_two {n : ℕ} (C : EvenCycle n) (L : Labeling n) :
    C.violationCount L % 2 = C.redCount % 2 := by
  have hz : (C.violationCount L : ZMod 2) = (C.redCount : ZMod 2) := by
    have hv : (C.violationCount L : ZMod 2) =
        (∑ i : Fin C.halfLen, if L.violates (C.fwdEdge i) then (1 : ZMod 2) else 0) +
        (∑ i : Fin C.halfLen, if L.violates (C.bwdEdge i) then (1 : ZMod 2) else 0) := by
      simp [EvenCycle.violationCount, Finset.sum_boole]
    have hred_sum : ∀ f : Fin C.halfLen → Color,
        (∑ i : Fin C.halfLen, if f i = .red then (0 : ZMod 2) else 1) =
        (C.halfLen : ZMod 2) +
          ((Finset.univ.filter fun i : Fin C.halfLen ↦ f i = .red).card : ZMod 2) := by
      intro f
      have hbit : ∀ i, (if f i = .red then (0 : ZMod 2) else 1) =
          1 + (if f i = .red then (1 : ZMod 2) else 0) := fun i ↦ by cases f i <;> decide
      simp_rw [hbit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole]
    have hu_shift : (∑ i : Fin C.halfLen,
        if L.u (C.u (nextMod C.halfLen_pos i)) = true then (1 : ZMod 2) else 0) =
        ∑ i : Fin C.halfLen, if L.u (C.u i) = true then (1 : ZMod 2) else 0 :=
      Equiv.sum_comp (nextModEquiv C.halfLen_pos)
        (fun i ↦ if L.u (C.u i) = true then (1 : ZMod 2) else 0)
    have hfwd_z : ∀ i : Fin C.halfLen,
        (if L.violates (C.fwdEdge i) then (1 : ZMod 2) else 0) =
          (if C.cFwd i = .red then (0 : ZMod 2) else 1) +
            (if L.u (C.u i) = true then (1 : ZMod 2) else 0) +
            (if L.v (C.v i) = true then (1 : ZMod 2) else 0) :=
      fun i ↦ violates_zmod2_edge L ⟨C.u i, C.v i, C.cFwd i⟩
    have hbwd_z : ∀ i : Fin C.halfLen,
        (if L.violates (C.bwdEdge i) then (1 : ZMod 2) else 0) =
          (if C.cBwd i = .red then (0 : ZMod 2) else 1) +
            (if L.u (C.u (nextMod C.halfLen_pos i)) = true then (1 : ZMod 2) else 0) +
            (if L.v (C.v i) = true then (1 : ZMod 2) else 0) :=
      fun i ↦ violates_zmod2_edge L ⟨C.u (nextMod C.halfLen_pos i), C.v i, C.cBwd i⟩
    rw [hv]
    simp_rw [hfwd_z, hbwd_z, Finset.sum_add_distrib, hred_sum, hu_shift]
    simp only [EvenCycle.redCount, Nat.cast_add]
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
    have hrear :
        ((C.halfLen : ZMod 2) + ((Finset.univ.filter fun i ↦ C.cFwd i = .red).card : ZMod 2) +
          (∑ i : Fin C.halfLen, if L.u (C.u i) = true then (1 : ZMod 2) else 0) +
          (∑ i : Fin C.halfLen, if L.v (C.v i) = true then (1 : ZMod 2) else 0)) +
        ((C.halfLen : ZMod 2) + ((Finset.univ.filter fun i ↦ C.cBwd i = .red).card : ZMod 2) +
          (∑ i : Fin C.halfLen, if L.u (C.u i) = true then (1 : ZMod 2) else 0) +
          (∑ i : Fin C.halfLen, if L.v (C.v i) = true then (1 : ZMod 2) else 0)) =
        (((Finset.univ.filter fun i ↦ C.cFwd i = .red).card : ZMod 2) +
          ((Finset.univ.filter fun i ↦ C.cBwd i = .red).card : ZMod 2)) +
        ((C.halfLen : ZMod 2) + (C.halfLen : ZMod 2)) +
        ((∑ i : Fin C.halfLen, if L.u (C.u i) = true then (1 : ZMod 2) else 0) +
          (∑ i : Fin C.halfLen, if L.u (C.u i) = true then (1 : ZMod 2) else 0)) +
        ((∑ i : Fin C.halfLen, if L.v (C.v i) = true then (1 : ZMod 2) else 0) +
          (∑ i : Fin C.halfLen, if L.v (C.v i) = true then (1 : ZMod 2) else 0)) := by ring
    rw [hrear, h2, h2, h2, add_zero, add_zero, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hz

/-- **Claim `clm:vio-cycle` (`parts/polytope_feasibility.tex:75-84`)**:
an even cycle `C` has an odd number of red edges if and only if for every labeling `L` there are
an odd number of violating edges. -/
theorem claim_vio_cycle {n : ℕ} (C : EvenCycle n) :
    Odd C.redCount ↔ ∀ L : Labeling n, Odd (C.violationCount L) := by
  constructor
  · intro hodd L
    rw [Nat.odd_iff, C.violationCount_mod_two L, ← Nat.odd_iff]
    exact hodd
  · intro hall
    have h0 := hall ⟨fun _ ↦ false, fun _ ↦ false⟩
    rw [Nat.odd_iff, C.violationCount_mod_two, ← Nat.odd_iff] at h0
    exact h0

/-- Rotating a perfect matching `M₀` along an alternating `EvenCycle C` (where every forward edge
belongs to `M₀` and every backward edge belongs to `G.edges`) produces a new perfect matching `M₁`
of `G` whose red-edge parity flips iff `Odd C.redCount`. -/
private theorem exists_oddRed_of_oddRed_altCycle {n : ℕ} (G : ColoredBipartiteGraph n)
    {M₀ : PerfectMatching n} (hM₀ : G.HasMatching M₀) (hEven : M₀.IsEvenRed)
    (C : EvenCycle n) (hFwd : ∀ i, C.fwdEdge i = M₀.edge (C.u i))
    (hBwd : ∀ i, C.bwdEdge i ∈ G.edges) (hOddC : Odd C.redCount) :
    G.HasOddRedPM := by
  classical
  -- Build rotated bijection `π₁` mapping `C.u (nextMod i) ↦ C.v i` on the cycle, else `M₀.perm`
  let inU (u : Fin n) : Prop := ∃ i : Fin C.halfLen, C.u i = u
  let inV (v : Fin n) : Prop := ∃ i : Fin C.halfLen, C.v i = v
  -- Index lookup for `u ∈ range C.u`
  have hu_perm : ∀ i : Fin C.halfLen, M₀.perm (C.u i) = C.v i := fun i ↦ by
    simpa [EvenCycle.fwdEdge] using (congrArg Edge.v (hFwd i)).symm
  have hu_col : ∀ i : Fin C.halfLen, M₀.color (C.u i) = C.cFwd i := fun i ↦ by
    simpa [EvenCycle.fwdEdge] using (congrArg Edge.c (hFwd i)).symm
  -- Bijection on `Fin n` shifting along `C.u`: `C.u (nextMod i) ↦ C.v i = M₀.perm (C.u i)`
  let shiftU : Equiv.Perm (Fin n) :=
    { toFun := fun u ↦
        if h : ∃ i : Fin C.halfLen, C.u i = u then
          C.u ((nextModEquiv C.halfLen_pos).symm h.choose)
        else u
      invFun := fun u ↦
        if h : ∃ i : Fin C.halfLen, C.u i = u then
          C.u (nextModEquiv C.halfLen_pos h.choose)
        else u
      left_inv := fun u ↦ by
        by_cases h : ∃ i : Fin C.halfLen, C.u i = u
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ j : Fin C.halfLen,
              C.u j = C.u ((nextModEquiv C.halfLen_pos).symm h.choose) := ⟨_, rfl⟩
          simp only [h2, ↓reduceDIte]
          have heq : h2.choose = (nextModEquiv C.halfLen_pos).symm h.choose :=
            C.u_inj h2.choose_spec
          rw [heq, Equiv.apply_symm_apply, h.choose_spec]
        · simp [h]
      right_inv := fun u ↦ by
        by_cases h : ∃ i : Fin C.halfLen, C.u i = u
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ j : Fin C.halfLen, C.u j = C.u (nextModEquiv C.halfLen_pos h.choose) :=
            ⟨_, rfl⟩
          simp only [h2, ↓reduceDIte]
          have heq : h2.choose = nextModEquiv C.halfLen_pos h.choose := C.u_inj h2.choose_spec
          rw [heq, Equiv.symm_apply_apply, h.choose_spec]
        · simp [h] }
  let M₁ : PerfectMatching n :=
    { perm := shiftU.trans M₀.perm
      color := fun u ↦
        if h : ∃ i : Fin C.halfLen, C.u i = u then
          C.cBwd ((nextModEquiv C.halfLen_pos).symm h.choose)
        else M₀.color u }
  have hM₁_match : G.HasMatching M₁ := by
    intro u
    by_cases h : ∃ i : Fin C.halfLen, C.u i = u
    · let j := (nextModEquiv C.halfLen_pos).symm h.choose
      have huj : C.u (nextMod C.halfLen_pos j) = u := by
        change C.u (nextModEquiv C.halfLen_pos ((nextModEquiv C.halfLen_pos).symm h.choose)) = u
        rw [Equiv.apply_symm_apply, h.choose_spec]
      have hedge : M₁.edge u = C.bwdEdge j := by
        refine Edge.ext ?_ ?_ ?_
        · simp only [PerfectMatching.edge_u, EvenCycle.bwdEdge]
          exact huj.symm
        · simp only [PerfectMatching.edge_v, M₁, Equiv.trans_apply, shiftU, Equiv.coe_fn_mk,
            h, ↓reduceDIte, EvenCycle.bwdEdge]
          exact hu_perm j
        · simp only [PerfectMatching.edge_c, M₁, h, ↓reduceDIte, EvenCycle.bwdEdge, j]
      rw [hedge]
      exact hBwd j
    · have hedge : M₁.edge u = M₀.edge u :=
        Edge.ext (by simp) (by simp [M₁, shiftU, h]) (by simp [M₁, h])
      rw [hedge]
      exact hM₀ u
  -- Compute `M₁.redCount ≡ M₀.redCount + C.redCount (mod 2)`!
  have hred_mod : (M₁.redCount : ZMod 2) = (M₀.redCount : ZMod 2) + (C.redCount : ZMod 2) := by
    have hsum_diff : ∀ u : Fin n,
        (if M₁.color u = .red then (1 : ZMod 2) else 0) =
          (if M₀.color u = .red then (1 : ZMod 2) else 0) +
          (if h : ∃ i : Fin C.halfLen, C.u i = u then
            (if M₀.color u = .red then (1 : ZMod 2) else 0) +
            (if C.cBwd ((nextModEquiv C.halfLen_pos).symm h.choose) = .red then (1 : ZMod 2) else 0)
          else 0) := by
      intro u
      by_cases h : ∃ i : Fin C.halfLen, C.u i = u
      · simp only [M₁, h, ↓reduceDIte]
        have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
        let b : ZMod 2 :=
          if C.cBwd ((nextModEquiv C.halfLen_pos).symm h.choose) = .red then 1 else 0
        change b = (if M₀.color u = .red then (1 : ZMod 2) else 0) +
          ((if M₀.color u = .red then (1 : ZMod 2) else 0) + b)
        calc b = 0 + b := (zero_add b).symm
          _ = ((if M₀.color u = .red then (1 : ZMod 2) else 0) +
                (if M₀.color u = .red then (1 : ZMod 2) else 0)) + b := by rw [h2]
          _ = _ := by ring
      · simp [M₁, h]
    have hM₁_z : (M₁.redCount : ZMod 2) =
        ∑ u : Fin n, if M₁.color u = .red then (1 : ZMod 2) else 0 := by
      rw [PerfectMatching.redCount_eq_card, Finset.sum_boole]
    have hM₀_z : (M₀.redCount : ZMod 2) =
        ∑ u : Fin n, if M₀.color u = .red then (1 : ZMod 2) else 0 := by
      rw [PerfectMatching.redCount_eq_card, Finset.sum_boole]
    rw [hM₁_z]
    simp_rw [hsum_diff, Finset.sum_add_distrib, ← hM₀_z]
    congr 1
    -- Sum over `u ∈ range C.u` equals `C.redCount` in `ZMod 2`
    let S := Finset.univ.image C.u
    have hS : ∑ u : Fin n,
        (if h : ∃ i : Fin C.halfLen, C.u i = u then
          (if M₀.color u = .red then (1 : ZMod 2) else 0) +
          (if C.cBwd ((nextModEquiv C.halfLen_pos).symm h.choose) = .red then (1 : ZMod 2) else 0)
        else 0) =
        ∑ i : Fin C.halfLen,
          ((if C.cFwd i = .red then (1 : ZMod 2) else 0) +
           (if C.cBwd ((nextModEquiv C.halfLen_pos).symm i) = .red then (1 : ZMod 2) else 0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_]
      · rw [Finset.sum_image (fun a _ b _ h ↦ C.u_inj h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : ∃ j : Fin C.halfLen, C.u j = C.u i := ⟨i, rfl⟩
        simp only [hi, ↓reduceDIte]
        have heq : hi.choose = i := C.u_inj hi.choose_spec
        rw [heq, hu_col i]
      · have hnot : ¬ ∃ i : Fin C.halfLen, C.u i = u := by
          intro ⟨i, hi⟩
          exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp only [hnot, ↓reduceDIte]
    rw [hS, Finset.sum_add_distrib,
      Equiv.sum_comp (nextModEquiv C.halfLen_pos).symm
        (fun i ↦ if C.cBwd i = .red then (1 : ZMod 2) else 0)]
    simp [EvenCycle.redCount, Finset.sum_boole]
  refine ⟨M₁, hM₁_match, ?_⟩
  have hmod : M₁.redCount % 2 = (M₀.redCount + C.redCount) % 2 := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
    push_cast
    exact hred_mod
  have h0 : M₀.redCount % 2 = 0 := Nat.even_iff.mp (M₀.isEvenRed_iff.mp hEven)
  have h1 : C.redCount % 2 = 1 := Nat.odd_iff.mp hOddC
  rw [PerfectMatching.isOddRed_iff, Nat.odd_iff]
  omega

/-- A directed walk of colored edges in `G.relevantEdges` (alternating between `inl u` via `M₀`
and `inr v` via non-`M₀` relevant edges), stored as a list of `(u, v, c_fwd, c_bwd)` pairs or
more simply as a list of directed edges between `Fin n ⊕ Fin n`. -/
private structure DirStep (n : ℕ) where
  src : Fin n ⊕ Fin n
  dst : Fin n ⊕ Fin n
  edge : Edge n

/-- Validity of a directed step in `(G, M₀)`. -/
private def DirStep.Valid {n : ℕ} (G : ColoredBipartiteGraph n) (M₀ : PerfectMatching n)
    (s : DirStep n) : Prop :=
  match s.src, s.dst with
  | .inl u, .inr v => s.edge = M₀.edge u ∧ M₀.perm u = v ∧ s.edge ∈ G.relevantEdges
  | .inr v, .inl u => s.edge.u = u ∧ s.edge.v = v ∧ s.edge ∈ G.relevantEdges ∧ ¬ M₀.memEdge s.edge
  | _, _ => False

/-- Validity of a chain of directed steps from `a` to `b`. -/
private def IsDirWalk {n : ℕ} (G : ColoredBipartiteGraph n) (M₀ : PerfectMatching n) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → List (DirStep n) → Prop
  | a, b, [] => a = b
  | a, b, s :: rest => s.src = a ∧ s.Valid G M₀ ∧ IsDirWalk G M₀ s.dst b rest

/-- Concatenation of two directed walks. -/
private theorem isDirWalk_append {n : ℕ} {G : ColoredBipartiteGraph n} {M₀ : PerfectMatching n}
    {a b c : Fin n ⊕ Fin n} {w₁ w₂ : List (DirStep n)}
    (h₁ : IsDirWalk G M₀ a b w₁) (h₂ : IsDirWalk G M₀ b c w₂) :
    IsDirWalk G M₀ a c (w₁ ++ w₂) := by
  induction w₁ generalizing a with
  | nil => subst h₁; exact h₂
  | cons s rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- Every `Relation.ReflTransGen (G.dirAdj M₀) a b` lifts to an `IsDirWalk G M₀ a b w`. -/
private theorem exists_dirWalk_of_reflTransGen {n : ℕ} {G : ColoredBipartiteGraph n}
    {M₀ : PerfectMatching n} {a b : Fin n ⊕ Fin n}
    (h : Relation.ReflTransGen (G.dirAdj M₀) a b) :
    ∃ w : List (DirStep n), IsDirWalk G M₀ a b w := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @tail x y _ hxy ih =>
    rcases ih with ⟨w, hw⟩
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr v =>
        have hstep : IsDirWalk G M₀ (.inl u) (.inr v) [⟨.inl u, .inr v, M₀.edge u⟩] :=
          ⟨rfl, ⟨rfl, hxy.1, hxy.2⟩, rfl⟩
        exact ⟨w ++ [⟨.inl u, .inr v, M₀.edge u⟩], isDirWalk_append hw hstep⟩
    | inr v =>
      cases y with
      | inr _ => exact False.elim hxy
      | inl u =>
        rcases hxy with ⟨c, hc1, hc2⟩
        have hstep : IsDirWalk G M₀ (.inr v) (.inl u) [⟨.inr v, .inl u, ⟨u, v, c⟩⟩] :=
          ⟨rfl, ⟨rfl, rfl, hc1, hc2⟩, rfl⟩
        exact ⟨w ++ [⟨.inr v, .inl u, ⟨u, v, c⟩⟩], isDirWalk_append hw hstep⟩

/-- Number of violating edges in a directed walk `w` w.r.t. labeling `L`. -/
private def walkViolCount {n : ℕ} (L : Labeling n) (w : List (DirStep n)) : ℕ :=
  (w.filter fun s ↦ decide (L.violates s.edge)).length

/-- `walkViolCount` is additive under list concatenation. -/
private theorem walkViolCount_append {n : ℕ} (L : Labeling n) (w₁ w₂ : List (DirStep n)) :
    walkViolCount L (w₁ ++ w₂) = walkViolCount L w₁ + walkViolCount L w₂ := by
  simp [walkViolCount, List.filter_append]

/-- Splitting a walk at an intermediate step index `k` (`k < w.length`). -/
private theorem isDirWalk_take_drop {n : ℕ} {G : ColoredBipartiteGraph n} {M₀ : PerfectMatching n}
    {a b : Fin n ⊕ Fin n} {w : List (DirStep n)} (hw : IsDirWalk G M₀ a b w)
    {k : ℕ} (hk : k ≤ w.length) :
    ∃ mid : Fin n ⊕ Fin n,
      IsDirWalk G M₀ a mid (w.take k) ∧ IsDirWalk G M₀ mid b (w.drop k) ∧
      (∀ hk' : k < w.length, (w[k]'hk').src = mid) := by
  induction w generalizing a k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨b, hw, rfl, fun h ↦ by simp at h⟩
  | cons s rest ih =>
    cases k with
    | zero =>
      exact ⟨a, rfl, hw, fun _ ↦ hw.1⟩
    | succ k' =>
      rcases ih hw.2.2 (by simpa using hk) with ⟨mid, h1, h2, h3⟩
      exact ⟨mid, ⟨hw.1, hw.2.1, h1⟩, h2, fun hk' ↦ h3 (by simpa using hk')⟩

/-- A nonempty simple closed directed walk (all `src` vertices distinct) in `(G, M₀)` yields an
alternating `EvenCycle` whose forward edges belong to `M₀`, backward edges belong to `G.edges`,
and whose violation count equals `walkViolCount L w`. -/
private theorem evenCycle_of_simple_closed_walk {n : ℕ} {G : ColoredBipartiteGraph n}
    {M₀ : PerfectMatching n} (_hM₀ : G.HasMatching M₀) {r : Fin n ⊕ Fin n}
    {w : List (DirStep n)} (hw : IsDirWalk G M₀ r r w) (hne : w ≠ [])
    (hnodup : (w.map DirStep.src).Nodup) :
    ∃ C : EvenCycle n,
      (∀ i, C.fwdEdge i = M₀.edge (C.u i)) ∧
      (∀ i, C.bwdEdge i ∈ G.edges) ∧
      (∀ L : Labeling n, C.violationCount L = walkViolCount L w) := by
  -- First rotate `w` by 1 step if `r` is `.inr v`, so that the closed walk starts at `.inl u₀`!
  suffices hstart : ∀ (u₀ : Fin n) (w' : List (DirStep n)),
      IsDirWalk G M₀ (.inl u₀) (.inl u₀) w' → w' ≠ [] → (w'.map DirStep.src).Nodup →
      ∃ C : EvenCycle n,
        (∀ i, C.fwdEdge i = M₀.edge (C.u i)) ∧
        (∀ i, C.bwdEdge i ∈ G.edges) ∧
        (∀ L : Labeling n, C.violationCount L = walkViolCount L w') by
    cases r with
    | inl u₀ => exact hstart u₀ w hw hne hnodup
    | inr v₀ =>
      cases w with
      | nil => exact absurd rfl hne
      | cons s rest =>
        have hs_src : s.src = .inr v₀ := hw.1
        cases hd : s.dst with
        | inr _ =>
          have hv := hw.2.1
          simp [DirStep.Valid, hs_src, hd] at hv
        | inl u₀ =>
          have hwalk_rot : IsDirWalk G M₀ (.inl u₀) (.inl u₀) (rest ++ [s]) :=
            isDirWalk_append (hd ▸ hw.2.2) ⟨hs_src, hw.2.1, hd⟩
          have hne_rot : rest ++ [s] ≠ [] := by simp
          have hnodup_rot : ((rest ++ [s]).map DirStep.src).Nodup := by
            rw [List.map_append, List.map_singleton]
            rw [List.map_cons, List.nodup_cons] at hnodup
            rw [List.nodup_append]
            refine ⟨hnodup.2, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
            rw [List.mem_singleton.mp hy]
            intro heq
            exact hnodup.1 (heq ▸ hx)
          rcases hstart u₀ (rest ++ [s]) hwalk_rot hne_rot hnodup_rot with ⟨C, h1, h2, h3⟩
          refine ⟨C, h1, h2, fun L ↦ ?_⟩
          rw [h3 L, walkViolCount_append]
          change walkViolCount L rest + walkViolCount L [s] = walkViolCount L ([s] ++ rest)
          rw [walkViolCount_append, add_comm]
  -- Now prove for a closed walk starting at `.inl u₀`.
  intro u₀ w hw hne hnodup
  -- Show `w` has even length `2 * m` (`m ≥ 1`), alternating `inl → inr` and `inr → inl`.
  have hparity : ∀ (k : ℕ) (hk : k < w.length),
      (k % 2 = 0 → ∃ u v, (w[k]'hk).src = .inl u ∧ (w[k]'hk).dst = .inr v) ∧
      (k % 2 = 1 → ∃ v u, (w[k]'hk).src = .inr v ∧ (w[k]'hk).dst = .inl u) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      cases w with
      | nil => simp at hk
      | cons s rest =>
        have hsrc : s.src = .inl u₀ := hw.1
        cases hdst : s.dst with
        | inl _ => have hv := hw.2.1; simp [DirStep.Valid, hsrc, hdst] at hv
        | inr v => exact ⟨u₀, v, hsrc, hdst⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < w.length := by omega
      have hconn : (w[k]'hk_lt).dst = (w[k + 1]'hk).src := by
        rcases isDirWalk_take_drop hw (by omega : k ≤ w.length) with ⟨mid, _, hdrop, hsrc_k⟩
        rcases isDirWalk_take_drop hw (by omega : k + 1 ≤ w.length) with ⟨mid2, _, _, hsrc_k1⟩
        have hdrop_cons : w.drop k = (w[k]'hk_lt) :: w.drop (k + 1) :=
          List.drop_eq_getElem_cons hk_lt
        rw [hdrop_cons] at hdrop
        have hdrop1 : IsDirWalk G M₀ (w[k]'hk_lt).dst (.inl u₀) (w.drop (k + 1)) := hdrop.2.2
        have hdrop_cons2 : w.drop (k + 1) = (w[k + 1]'hk) :: w.drop (k + 2) :=
          List.drop_eq_getElem_cons hk
        rw [hdrop_cons2] at hdrop1
        exact hdrop1.1.symm
      have hvalid : (w[k + 1]'hk).Valid G M₀ := by
        rcases isDirWalk_take_drop hw (by omega : k + 1 ≤ w.length) with ⟨_, _, hdrop, _⟩
        rw [List.drop_eq_getElem_cons hk] at hdrop
        exact hdrop.2.1
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · rcases (ih hk_lt).2 (by omega) with ⟨_, u, _, hdst_k⟩
        have hsrc1 : (w[k + 1]'hk).src = .inl u := hconn.symm.trans hdst_k
        cases hd : (w[k + 1]'hk).dst with
        | inl _ => simp [DirStep.Valid, hsrc1, hd] at hvalid
        | inr v => exact ⟨u, v, hsrc1, rfl⟩
      · rcases (ih hk_lt).1 (by omega) with ⟨_, v, _, hdst_k⟩
        have hsrc1 : (w[k + 1]'hk).src = .inr v := hconn.symm.trans hdst_k
        cases hd : (w[k + 1]'hk).dst with
        | inr _ => simp [DirStep.Valid, hsrc1, hd] at hvalid
        | inl u => exact ⟨v, u, hsrc1, rfl⟩
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hne
  have hlen_even : w.length % 2 = 0 := by
    -- Last step ends at `.inl u₀`, so its index `w.length - 1` must be odd!
    have hlast_lt : w.length - 1 < w.length := by omega
    rcases isDirWalk_take_drop hw (by omega : w.length - 1 ≤ w.length) with ⟨_, _, hdrop, _⟩
    rw [List.drop_eq_getElem_cons hlast_lt] at hdrop
    have hdrop_nil : w.drop (w.length - 1 + 1) = [] := by
      rw [Nat.sub_add_cancel hlen_pos, List.drop_length]
    rw [hdrop_nil] at hdrop
    have hlast_dst : (w[w.length - 1]'hlast_lt).dst = .inl u₀ := hdrop.2.2
    by_contra hodd
    rcases (hparity (w.length - 1) hlast_lt).1 (by omega) with ⟨_, v, _, hdst⟩
    rw [hlast_dst] at hdst
    cases hdst
  let m := w.length / 2
  have hm_pos : 0 < m := by omega
  have h2m : 2 * m = w.length := by omega
  have hstep_valid : ∀ k (hk : k < w.length), (w[k]'hk).Valid G M₀ := fun k hk ↦ by
    rcases isDirWalk_take_drop hw (by omega : k ≤ w.length) with ⟨_, _, hdrop, _⟩
    rw [List.drop_eq_getElem_cons hk] at hdrop
    exact hdrop.2.1
  have hstep_conn : ∀ k (hk : k + 1 < w.length), (w[k]'(by omega)).dst = (w[k + 1]'hk).src := by
    intro k hk
    rcases isDirWalk_take_drop hw (by omega : k ≤ w.length) with ⟨_, _, hdrop, _⟩
    rw [List.drop_eq_getElem_cons (by omega : k < w.length)] at hdrop
    have hdrop1 := hdrop.2.2
    rw [List.drop_eq_getElem_cons hk] at hdrop1
    exact hdrop1.1.symm
  have hwrap : (w[2 * m - 1]'(by omega)).dst = (w[0]'(by omega)).src := by
    rcases isDirWalk_take_drop hw (by omega : 2 * m - 1 ≤ w.length) with ⟨_, _, hdrop, _⟩
    rw [List.drop_eq_getElem_cons (by omega : 2 * m - 1 < w.length)] at hdrop
    have hnil : w.drop (2 * m - 1 + 1) = [] := by
      have : 2 * m - 1 + 1 = w.length := by omega
      rw [this, List.drop_length]
    rw [hnil] at hdrop
    have h0 : (w[0]'(by omega)).src = .inl u₀ := by
      cases w with
      | nil => simp at hlen_pos
      | cons s rest => exact hw.1
    exact hdrop.2.2.trans h0.symm
  -- Extract `u i`, `v i`, `cFwd i`, `cBwd i` from step `2*i` and step `2*i+1`
  let getU (i : Fin m) : Fin n := (w[2 * i.val]'(by omega)).edge.u
  let getV (i : Fin m) : Fin n := (w[2 * i.val]'(by omega)).edge.v
  let getCFwd (i : Fin m) : Color := (w[2 * i.val]'(by omega)).edge.c
  let getCBwd (i : Fin m) : Color := (w[2 * i.val + 1]'(by omega)).edge.c
  have hev_eq : ∀ i : Fin m,
      (w[2 * i.val]'(by omega)).src = .inl (getU i) ∧
      (w[2 * i.val]'(by omega)).dst = .inr (getV i) ∧
      (w[2 * i.val]'(by omega)).edge = M₀.edge (getU i) := by
    intro i
    rcases (hparity (2 * i.val) (by omega)).1 (by omega) with ⟨u, v, hsrc, hdst⟩
    have hv := hstep_valid (2 * i.val) (by omega)
    simp only [DirStep.Valid, hsrc, hdst] at hv
    have hu : getU i = u := by simp [getU, hv.1]
    have hv' : getV i = v := by simp [getV, hv.1, hv.2.1]
    exact ⟨hu ▸ hsrc, hv' ▸ hdst, hu ▸ hv.1⟩
  have hodd_eq : ∀ i : Fin m,
      (w[2 * i.val + 1]'(by omega)).src = .inr (getV i) ∧
      (w[2 * i.val + 1]'(by omega)).dst = .inl (getU (nextMod hm_pos i)) ∧
      (w[2 * i.val + 1]'(by omega)).edge = ⟨getU (nextMod hm_pos i), getV i, getCBwd i⟩ ∧
      (w[2 * i.val + 1]'(by omega)).edge ∈ G.edges := by
    intro i
    have hsrc_v : (w[2 * i.val + 1]'(by omega)).src = .inr (getV i) :=
      (hstep_conn (2 * i.val) (by omega)).symm.trans (hev_eq i).2.1
    have hdst_u : (w[2 * i.val + 1]'(by omega)).dst = .inl (getU (nextMod hm_pos i)) := by
      by_cases hlast : i.val + 1 < m
      · have hnxt : nextMod hm_pos i = ⟨i.val + 1, hlast⟩ := by
          ext; exact Nat.mod_eq_of_lt hlast
        rw [hnxt]
        have hc := hstep_conn (2 * i.val + 1) (by omega)
        have hidx : 2 * i.val + 1 + 1 = 2 * (i.val + 1) := by omega
        simpa [hidx] using hc.trans (hev_eq ⟨i.val + 1, hlast⟩).1
      · have hi_last : i.val + 1 = m := by omega
        have hnxt : nextMod hm_pos i = ⟨0, hm_pos⟩ := by
          ext; simp [nextMod, hi_last]
        rw [hnxt]
        have hidx : 2 * i.val + 1 = 2 * m - 1 := by omega
        simpa [hidx] using hwrap.trans (hev_eq ⟨0, hm_pos⟩).1
    have hv := hstep_valid (2 * i.val + 1) (by omega)
    simp only [DirStep.Valid, hsrc_v, hdst_u] at hv
    refine ⟨hsrc_v, hdst_u, Edge.ext hv.1 hv.2.1 rfl,
      (G.mem_relevantEdges_iff _).mp hv.2.2.1 |>.1⟩
  have hu_inj : Function.Injective getU := by
    intro i j hij
    have hnodup' := List.nodup_iff_injective_getElem.mp hnodup
    let fi : Fin (w.map DirStep.src).length := ⟨2 * i.val, by rw [List.length_map]; omega⟩
    let fj : Fin (w.map DirStep.src).length := ⟨2 * j.val, by rw [List.length_map]; omega⟩
    have hsrc_eq : (w.map DirStep.src)[fi.val] = (w.map DirStep.src)[fj.val] := by
      simp only [fi, fj, List.getElem_map]
      rw [(hev_eq i).1, (hev_eq j).1, hij]
    have hidx := congrArg Fin.val (hnodup' hsrc_eq)
    exact Fin.ext (by dsimp [fi, fj] at hidx; omega)
  have hv_inj : Function.Injective getV := by
    intro i j hij
    have hnodup' := List.nodup_iff_injective_getElem.mp hnodup
    let fi : Fin (w.map DirStep.src).length := ⟨2 * i.val + 1, by rw [List.length_map]; omega⟩
    let fj : Fin (w.map DirStep.src).length := ⟨2 * j.val + 1, by rw [List.length_map]; omega⟩
    have hsrc_eq : (w.map DirStep.src)[fi.val] = (w.map DirStep.src)[fj.val] := by
      simp only [fi, fj, List.getElem_map]
      rw [(hodd_eq i).1, (hodd_eq j).1, hij]
    have hidx := congrArg Fin.val (hnodup' hsrc_eq)
    exact Fin.ext (by dsimp [fi, fj] at hidx; omega)
  let C : EvenCycle n := ⟨m, hm_pos, getU, getV, getCFwd, getCBwd, hu_inj, hv_inj⟩
  refine ⟨C, fun i ↦ ?_, fun i ↦ ?_, fun L ↦ ?_⟩
  · have he := (hev_eq i).2.2
    change (⟨getU i, getV i, getCFwd i⟩ : Edge n) = M₀.edge (getU i)
    exact he
  · change (⟨getU (nextMod hm_pos i), getV i, getCBwd i⟩ : Edge n) ∈ G.edges
    rw [← (hodd_eq i).2.2.1]
    exact (hodd_eq i).2.2.2
  · -- Match `C.violationCount L` with `walkViolCount L w` by pairing `2*i` and `2*i + 1`
    have hlist_gen : ∀ l : List (DirStep n),
        walkViolCount L l =
          ∑ k : Fin l.length, if L.violates (l[k.val]'k.isLt).edge then 1 else 0 := by
      intro l
      rw [walkViolCount]
      induction l with
      | nil => simp
      | cons s rest ih =>
        simp only [List.filter_cons, List.length_cons, Fin.sum_univ_succ]
        by_cases hs : L.violates s.edge <;> simp [hs, ih, add_comm]
    rw [hlist_gen w, EvenCycle.violationCount, Finset.card_filter, Finset.card_filter]
    let split : Fin m ⊕ Fin m ≃ Fin w.length :=
      { toFun
          | .inl i => ⟨2 * i.val, by omega⟩
          | .inr i => ⟨2 * i.val + 1, by omega⟩
        invFun k := if h : k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩
          else .inr ⟨k.val / 2, by omega⟩
        left_inv x := by
          cases x with
          | inl i =>
            dsimp only
            simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          | inr i =>
            dsimp only
            simp only [show ¬ ((2 * i.val + 1) % 2 = 0) by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv k := by
          dsimp only
          by_cases h : k.val % 2 = 0
          · simp only [h, ↓reduceDIte]; ext; dsimp; omega
          · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
    rw [← Equiv.sum_comp split, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.val < m := i.isLt
        change (if L.violates (C.fwdEdge i) then 1 else 0) =
          if L.violates (w[2 * i.val]'(by omega)).edge then 1 else 0
        rfl)
      (Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.val < m := i.isLt
        change (if L.violates (C.bwdEdge i) then 1 else 0) =
          if L.violates (w[2 * i.val + 1]'(by omega)).edge then 1 else 0
        rw [(hodd_eq i).2.2.1]
        rfl)

/-- Eulerian / closed-walk cycle decomposition: if a closed directed walk `w` in `(G, M₀)` has an
odd number of edges violating a labeling `L`, then `w` contains a nonempty simple closed directed
sub-walk with an odd number of violating edges (`parts/polytope_feasibility.tex:119-121`). -/
private theorem exists_simple_odd_closed_walk {n : ℕ} {G : ColoredBipartiteGraph n}
    {M₀ : PerfectMatching n} (L : Labeling n) :
    ∀ (len : ℕ) (r : Fin n ⊕ Fin n) (w : List (DirStep n)),
      w.length ≤ len → IsDirWalk G M₀ r r w → Odd (walkViolCount L w) →
      ∃ (r' : Fin n ⊕ Fin n) (c : List (DirStep n)),
        IsDirWalk G M₀ r' r' c ∧ c ≠ [] ∧ (c.map DirStep.src).Nodup ∧ Odd (walkViolCount L c) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro r w hlen hw hodd
    have hne : w ≠ [] := by
      intro h0
      subst h0
      simp [walkViolCount] at hodd
    by_cases hnodup : (w.map DirStep.src).Nodup
    · exact ⟨r, w, hw, hne, hnodup, hodd⟩
    · -- Find two distinct indices `i < j < w.length` with `(w[i]).src = (w[j]).src`
      have hdup : ∃ i j : ℕ, ∃ (hi : i < w.length) (hj : j < w.length),
          i < j ∧ (w[i]'hi).src = (w[j]'hj).src := by
        rw [List.nodup_iff_injective_getElem] at hnodup
        unfold Function.Injective at hnodup
        push Not at hnodup
        rcases hnodup with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne_ij⟩
        simp only [List.length_map, List.getElem_map] at hi hj heq
        have hij_ne : i ≠ j := fun h ↦ hne_ij (Fin.ext h)
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, heq⟩
        · exact ⟨j, i, hj, hi, hgt, heq.symm⟩
      rcases hdup with ⟨i, j, hi, hj, hij, hsrc_eq⟩
      rcases isDirWalk_take_drop hw (by omega : i ≤ w.length) with ⟨mid_i, htake_i, hdrop_i, hmi⟩
      rcases isDirWalk_take_drop hdrop_i
        (by rw [List.length_drop]; omega : j - i ≤ (w.drop i).length) with
        ⟨mid_j, hmid, htail_j, hmj⟩
      have hmi_eq : mid_i = (w[i]'hi).src := (hmi hi).symm
      have hmj_eq : mid_j = (w[j]'hj).src := by
        have hlt_ji : j - i < (w.drop i).length := by rw [List.length_drop]; omega
        have hget := (hmj hlt_ji).symm
        simp only [List.getElem_drop, Nat.add_sub_cancel' hij.le] at hget
        exact hget
      have hmid_eq : mid_i = mid_j := hmi_eq.trans (hsrc_eq.trans hmj_eq.symm)
      -- Split `w = w₁ ++ w₂ ++ w₃` where `w₂ = (w.drop i).take (j - i)` is a shorter closed walk
      -- and `w₁ ++ w₃` is also a shorter closed walk!
      let w₁ := w.take i
      let w₂ := (w.drop i).take (j - i)
      let w₃ := (w.drop i).drop (j - i)
      have hw_split : w = w₁ ++ (w₂ ++ w₃) := by
        simp [w₁, w₂, w₃]
      have hwalk2 : IsDirWalk G M₀ mid_i mid_i w₂ := hmid_eq ▸ hmid
      have hwalk13 : IsDirWalk G M₀ r r (w₁ ++ w₃) :=
        isDirWalk_append htake_i (hmid_eq ▸ htail_j)
      have hlen2 : w₂.length < w.length := by
        have : w₂.length = j - i := by simp [w₂]; omega
        omega
      have hlen13 : (w₁ ++ w₃).length < w.length := by
        have h1 : w₁.length = i := by simp [w₁]; omega
        have h3 : w₃.length = w.length - j := by simp [w₃]; omega
        rw [List.length_append, h1, h3]
        omega
      have hviol_split : walkViolCount L w = walkViolCount L (w₁ ++ w₃) + walkViolCount L w₂ := by
        rw [hw_split, walkViolCount_append, walkViolCount_append, walkViolCount_append]
        omega
      have hodd_or : Odd (walkViolCount L (w₁ ++ w₃)) ∨ Odd (walkViolCount L w₂) := by
        rw [hviol_split] at hodd
        simp only [Nat.odd_iff] at hodd ⊢
        omega
      rcases hodd_or with hodd13 | hodd2
      · exact ih (w₁ ++ w₃).length (by omega) r (w₁ ++ w₃) le_rfl hwalk13 hodd13
      · exact ih w₂.length (by omega) mid_i w₂ le_rfl hwalk2 hodd2

/-- If `G` has an even-red perfect matching `M₀` and NO odd-red perfect matching, then there exists
a valid labeling `L ∈ L_all(G)` consistent with every relevant edge of `G`
(`parts/polytope_feasibility.tex:25-125`). -/
private theorem exists_consistent_labeling_of_no_oddRedPM {n : ℕ} (G : ColoredBipartiteGraph n)
    {M₀ : PerfectMatching n} (hM₀ : G.HasMatching M₀) (hNoOdd : ¬ G.HasOddRedPM) :
    ∃ L : ValidLabeling n, ∀ e ∈ G.relevantEdges, L.1.consistent e := by
  classical
  have hEven : M₀.IsEvenRed := by
    rw [PerfectMatching.isEvenRed_iff, Nat.even_iff]
    by_contra hne
    exact hNoOdd ⟨M₀, hM₀, by rw [PerfectMatching.isOddRed_iff, Nat.odd_iff]; omega⟩
  -- Equivalence relation for undirected connected components of `G.relevantEdges`
  have hundir_symm : ∀ x y, G.undirAdj x y → G.undirAdj y x := by
    intro x y hxy
    cases x <;> cases y <;> simp only [ColoredBipartiteGraph.undirAdj] at hxy ⊢
    · exact hxy
    · exact hxy
  let compRel (a b : Fin n ⊕ Fin n) : Prop := Relation.ReflTransGen G.undirAdj a b
  have hcomp_symm : ∀ a b, compRel a b → compRel b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hundir_symm _ _ hstep) ih
  -- Pick a canonical representative `rep a` for every vertex `a` in its component:
  -- simply choose an arbitrary left vertex `inl u` in `a`'s component (every vertex is adjacent
  -- via `M₀` to a left vertex, since `M₀` is a perfect matching!).
  have hex_rep : ∀ a : Fin n ⊕ Fin n, ∃ r : Fin n ⊕ Fin n, compRel r a ∧
      ∀ b, compRel a b → r = r := fun a ↦ ⟨a, Relation.ReflTransGen.refl, fun _ _ ↦ rfl⟩
  -- Use `Quotient` on `compRel` to pick one root `root c` per connected component!
  let setoid : Setoid (Fin n ⊕ Fin n) :=
    ⟨compRel, ⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ hcomp_symm _ _ h,
      fun h1 h2 ↦ h1.trans h2⟩⟩
  let rootOf (q : Quotient setoid) : Fin n ⊕ Fin n := Quotient.out q
  let myRoot (a : Fin n ⊕ Fin n) : Fin n ⊕ Fin n := rootOf (Quotient.mk setoid a)
  have hroot_same : ∀ a b, compRel a b → myRoot a = myRoot b := fun a b hab ↦
    congrArg rootOf (Quotient.sound hab)
  have hroot_rel : ∀ a, compRel (myRoot a) a := fun a ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk setoid a))
  -- For any `a`, define a label `lbl a : Bool` as follows:
  -- * If `myRoot a` is in a single-edge component (a single `M₀`-edge `(u, v, c)`),
  --   assign `inl u ↦ false` and `inr v ↦ (c == .blue)`.
  -- * Otherwise, by `claim_strong_con`, `myRoot a` reaches `a` in `G.dirAdj M₀` via some walk `w`;
  --   assign `lbl a` to be the parity of the number of blue edges along `w`!
  let blueParity (w : List (DirStep n)) : Bool :=
    ((w.filter fun s ↦ decide (s.edge.c = .blue)).length % 2 == 1)
  have hwalk_from_root : ∀ a : Fin n ⊕ Fin n, ¬ G.IsSingleEdgeComponent (myRoot a) →
      ∃ w : List (DirStep n), IsDirWalk G M₀ (myRoot a) a w := fun a hns ↦
    exists_dirWalk_of_reflTransGen (claim_strong_con G hM₀ hns a (hroot_rel a)).1
  let lbl (a : Fin n ⊕ Fin n) : Bool :=
    if hns : G.IsSingleEdgeComponent (myRoot a) then
      match a with
      | .inl _ => false
      | .inr v => decide (M₀.color (M₀.perm.symm v) = .blue)
    else
      blueParity (hwalk_from_root a hns).choose
  let L : Labeling n := ⟨fun u ↦ lbl (.inl u), fun v ↦ lbl (.inr v)⟩
  -- Key parity lemma for `L`: on any directed step `s` with `s.Valid G M₀`,
  -- `L.violates s.edge` iff `lbl s.dst ≠ xor (lbl s.src) (s.edge.c == .blue)`.
  have hviol_xor : ∀ (s : DirStep n), s.Valid G M₀ →
      (L.violates s.edge ↔ lbl s.dst ≠ xor (lbl s.src) (decide (s.edge.c = .blue))) := by
    intro s hs
    cases hsrc : s.src with
    | inl u =>
      cases hdst : s.dst with
      | inl _ => simp [DirStep.Valid, hsrc, hdst] at hs
      | inr v =>
        simp only [DirStep.Valid, hsrc, hdst] at hs
        have hu : s.edge.u = u := by rw [hs.1, PerfectMatching.edge_u]
        have hv : s.edge.v = v := by rw [hs.1, PerfectMatching.edge_v]; exact hs.2.1
        rw [Labeling.violates_iff]
        change ((lbl (.inl s.edge.u) = lbl (.inr s.edge.v) ∧ s.edge.c = .blue) ∨
          (lbl (.inl s.edge.u) ≠ lbl (.inr s.edge.v) ∧ s.edge.c = .red)) ↔ _
        rw [hu, hv]
        cases lbl (.inl u) <;> cases lbl (.inr v) <;> cases s.edge.c <;> simp
    | inr v =>
      cases hdst : s.dst with
      | inr _ => simp [DirStep.Valid, hsrc, hdst] at hs
      | inl u =>
        simp only [DirStep.Valid, hsrc, hdst] at hs
        rw [Labeling.violates_iff]
        change ((lbl (.inl s.edge.u) = lbl (.inr s.edge.v) ∧ s.edge.c = .blue) ∨
          (lbl (.inl s.edge.u) ≠ lbl (.inr s.edge.v) ∧ s.edge.c = .red)) ↔ _
        rw [hs.1, hs.2.1]
        cases lbl (.inl u) <;> cases lbl (.inr v) <;> cases s.edge.c <;> simp
  -- Along any directed walk `w` from `a` to `b`, `walkViolCount L w` has the same parity as
  -- `(lbl a != lbl b) XOR blueParity w`!
  have hwalk_parity : ∀ (a b : Fin n ⊕ Fin n) (w : List (DirStep n)),
      IsDirWalk G M₀ a b w →
      ((walkViolCount L w % 2 == 1) = xor (xor (lbl a) (lbl b)) (blueParity w)) := by
    intro a b w hw
    induction w generalizing a with
    | nil =>
      subst hw
      simp [walkViolCount, blueParity]
    | cons s rest ih =>
      rcases hw with ⟨rfl, hs_val, hrest⟩
      have hih := ih s.dst hrest
      have hvx := hviol_xor s hs_val
      have hsucc_par : ∀ k : ℕ, ((k + 1) % 2 == 1) = !(k % 2 == 1) := fun k ↦ by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]
      have hv_step : (walkViolCount L (s :: rest) % 2 == 1) =
          xor (decide (L.violates s.edge)) (walkViolCount L rest % 2 == 1) := by
        simp only [walkViolCount, List.filter_cons]
        by_cases hv : L.violates s.edge <;> simp [hv, hsucc_par]
      have hb_step : blueParity (s :: rest) =
          xor (decide (s.edge.c = .blue)) (blueParity rest) := by
        simp only [blueParity, List.filter_cons]
        by_cases hb : s.edge.c = .blue <;> simp [hb, hsucc_par]
      rw [hv_step, hb_step, hih]
      have hdec : decide (L.violates s.edge) =
          xor (xor (lbl s.src) (lbl s.dst)) (decide (s.edge.c = .blue)) := by
        cases h1 : lbl s.src <;> cases h2 : lbl s.dst <;> cases hc : s.edge.c <;>
          simp [hvx, h1, h2, hc]
      rw [hdec]
      cases lbl s.src <;> cases lbl s.dst <;> cases lbl b <;>
        cases decide (s.edge.c = .blue) <;> cases blueParity rest <;> rfl
  -- Now prove EVERY relevant edge `e ∈ G.relevantEdges` is consistent with `L`!
  have hcons : ∀ e ∈ G.relevantEdges, L.consistent e := by
    intro e he
    by_contra hviol
    have hviol' : L.violates e := by
      rw [Labeling.consistent_iff_not_violates] at hviol
      exact not_not.mp hviol
    have hcomp_uv : compRel (.inl e.u) (.inr e.v) :=
      Relation.ReflTransGen.single ⟨e.c, by
        have : (⟨e.u, e.v, e.c⟩ : Edge n) = e := rfl
        exact he⟩
    have hroot_eq : myRoot (.inl e.u) = myRoot (.inr e.v) := hroot_same _ _ hcomp_uv
    by_cases hsingle : G.IsSingleEdgeComponent (myRoot (.inl e.u))
    · have hsingle_v : G.IsSingleEdgeComponent (myRoot (.inr e.v)) := hroot_eq ▸ hsingle
      have he_M₀ : e = M₀.edge e.u := by
        rcases hsingle with ⟨e₀, he₀, hr0, huniq⟩
        have hM₀_rel : M₀.edge e.u ∈ G.relevantEdges :=
          (G.mem_relevantEdges_iff _).mpr ⟨hM₀ e.u, M₀, hM₀, M₀.memEdge_edge e.u⟩
        have hreach_e : compRel (myRoot (.inl e.u)) (.inl e.u) := hroot_rel _
        have hcomp_only : ∀ x, compRel (myRoot (.inl e.u)) x → x = .inl e₀.u ∨ x = .inr e₀.v := by
          intro x hx
          induction hx with
          | refl => exact hr0
          | tail _ hstep ih =>
            rcases ih with rfl | rfl
            · cases ‹Fin n ⊕ Fin n› with
              | inl _ => exact False.elim hstep
              | inr w =>
                rcases hstep with ⟨c', hc'⟩
                have heq' := huniq ⟨e₀.u, w, c'⟩ hc' (Or.inl rfl)
                right; exact congrArg Sum.inr (congrArg Edge.v heq')
            · cases ‹Fin n ⊕ Fin n› with
              | inr _ => exact False.elim hstep
              | inl w =>
                rcases hstep with ⟨c', hc'⟩
                have heq' := huniq ⟨w, e₀.v, c'⟩ hc' (Or.inr rfl)
                left; exact congrArg Sum.inl (congrArg Edge.u heq')
        have hu_eq : e.u = e₀.u := by
          rcases hcomp_only (.inl e.u) hreach_e with h1 | h2
          · exact Sum.inl.inj h1
          · cases h2
        have h1 : e = e₀ := huniq e he (Or.inl hu_eq)
        have h2 : M₀.edge e.u = e₀ :=
          huniq (M₀.edge e.u) hM₀_rel (Or.inl (by simp [hu_eq]))
        exact h1.trans h2.symm
      have hv_eq : M₀.perm e.u = e.v := by simpa using (congrArg Edge.v he_M₀).symm
      have hc_eq : M₀.color e.u = e.c := by simpa using (congrArg Edge.c he_M₀).symm
      have hsymm : M₀.perm.symm e.v = e.u := by rw [← hv_eq, Equiv.symm_apply_apply]
      have hLu : L.u e.u = false := by simp [L, lbl, hsingle]
      have hLv : L.v e.v = decide (e.c = .blue) := by
        simp [L, lbl, hsingle_v, hsymm, hc_eq]
      rw [Labeling.violates_iff] at hviol'
      rcases hviol' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hLu, hLv, h2] at h1; simp at h1
      · rw [hLu, hLv, h2] at h1; simp at h1
    · -- Non-single-edge component: strongly connected by `claim_strong_con`!
      obtain ⟨a, b, s, hs_src, hs_dst, hs_edge, hs_val, ha_comp, hb_comp⟩ :
          ∃ (a b : Fin n ⊕ Fin n) (s : DirStep n),
            s.src = a ∧ s.dst = b ∧ s.edge = e ∧ s.Valid G M₀ ∧
            compRel (myRoot (.inl e.u)) a ∧ compRel (myRoot (.inl e.u)) b := by
        by_cases hm : M₀.memEdge e
        · rcases (M₀.memEdge_iff e).mp hm with ⟨hmv, hmc⟩
          refine ⟨.inl e.u, .inr e.v, ⟨.inl e.u, .inr e.v, e⟩, rfl, rfl, rfl, ?_,
            hroot_rel (.inl e.u), (hroot_rel (.inl e.u)).trans hcomp_uv⟩
          exact ⟨Edge.ext (by simp) (by simp [hmv]) (by simp [hmc]), hmv, he⟩
        · refine ⟨.inr e.v, .inl e.u, ⟨.inr e.v, .inl e.u, e⟩, rfl, rfl, rfl,
            ⟨rfl, rfl, he, hm⟩, (hroot_rel (.inl e.u)).trans hcomp_uv, hroot_rel (.inl e.u)⟩
      let r₀ := myRoot (.inl e.u)
      have ha_root : myRoot a = r₀ := (hroot_same r₀ a ha_comp).symm.trans
        (hroot_same r₀ (.inl e.u) (hroot_rel (.inl e.u)))
      have hb_root : myRoot b = r₀ := (hroot_same r₀ b hb_comp).symm.trans
        (hroot_same r₀ (.inl e.u) (hroot_rel (.inl e.u)))
      have hns_a : ¬ G.IsSingleEdgeComponent (myRoot a) := ha_root.symm ▸ hsingle
      have hns_b : ¬ G.IsSingleEdgeComponent (myRoot b) := hb_root.symm ▸ hsingle
      let w_a := (hwalk_from_root a hns_a).choose
      have hwa : IsDirWalk G M₀ r₀ a w_a := ha_root ▸ (hwalk_from_root a hns_a).choose_spec
      let w_b := (hwalk_from_root b hns_b).choose
      have hwb : IsDirWalk G M₀ r₀ b w_b := hb_root ▸ (hwalk_from_root b hns_b).choose_spec
      rcases exists_dirWalk_of_reflTransGen (claim_strong_con G hM₀ hsingle b hb_comp).2 with
        ⟨w_ret, hw_ret⟩
      have hlbl_a : lbl a = blueParity w_a := by simp [lbl, hns_a, w_a]
      have hlbl_b : lbl b = blueParity w_b := by simp [lbl, hns_b, w_b]
      have hpa := hwalk_parity r₀ a w_a hwa
      have hpb := hwalk_parity r₀ b w_b hwb
      rw [hlbl_a] at hpa
      rw [hlbl_b] at hpb
      have hxor_cancel : ∀ x y : Bool, xor (xor x y) y = x := by decide
      rw [hxor_cancel] at hpa hpb
      have heq_ab : walkViolCount L w_a % 2 = walkViolCount L w_b % 2 := by
        have h := hpa.trans hpb.symm
        cases ha2 : walkViolCount L w_a % 2 == 1 <;> cases hb2 : walkViolCount L w_b % 2 == 1
        · simp at ha2 hb2; omega
        · rw [ha2, hb2] at h; exact Bool.noConfusion h
        · rw [ha2, hb2] at h; exact Bool.noConfusion h
        · simp at ha2 hb2; omega
      have hs_viol : walkViolCount L [s] = 1 := by
        simp [walkViolCount, hs_edge, hviol']
      have hodd_one : Odd (walkViolCount L (w_b ++ w_ret)) ∨
          Odd (walkViolCount L (w_a ++ ([s] ++ w_ret))) := by
        rw [walkViolCount_append, walkViolCount_append, walkViolCount_append, hs_viol,
          Nat.odd_iff, Nat.odd_iff]
        omega
      have hcontra : ∀ (w_odd : List (DirStep n)),
          IsDirWalk G M₀ r₀ r₀ w_odd → Odd (walkViolCount L w_odd) → False := by
        intro w_odd hw_odd hodd_w
        rcases exists_simple_odd_closed_walk L w_odd.length r₀ w_odd le_rfl hw_odd hodd_w with
          ⟨r', c, hc_walk, hc_ne, hc_nodup, hc_odd⟩
        rcases evenCycle_of_simple_closed_walk hM₀ hc_walk hc_ne hc_nodup with
          ⟨C, hC_fwd, hC_bwd, hC_viol⟩
        have hOddC : Odd C.redCount := by
          rw [Nat.odd_iff, ← C.violationCount_mod_two L, hC_viol L, ← Nat.odd_iff]
          exact hc_odd
        exact hNoOdd (exists_oddRed_of_oddRed_altCycle G hM₀ hEven C hC_fwd hC_bwd hOddC)
      rcases hodd_one with h1 | h2
      · exact hcontra _ (isDirWalk_append hwb hw_ret) h1
      · have hsr : IsDirWalk G M₀ a r₀ ([s] ++ w_ret) := ⟨hs_src, hs_val, hs_dst.symm ▸ hw_ret⟩
        exact hcontra _ (isDirWalk_append hwa hsr) h2
  -- Finally, since `M₀` is even-red and consistent with `L` (0 violations), `L.IsOddParityValid`!
  have hL_valid : L.IsOddParityValid := by
    have hviol0 : violationCount M₀ L = 0 := by
      rw [violationCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      exact (L.consistent_iff_not_violates _).mp
        (hcons (M₀.edge u) ((G.mem_relevantEdges_iff _).mpr ⟨hM₀ u, M₀, hM₀, M₀.memEdge_edge u⟩))
    have hmod := violationCount_mod_two M₀ L
    rw [hviol0] at hmod
    have h0 : M₀.redCount % 2 = 0 := Nat.even_iff.mp (M₀.isEvenRed_iff.mp hEven)
    rw [Labeling.isOddParityValid_iff]
    omega
  exact ⟨⟨L, hL_valid⟩, hcons⟩

/-- **Theorem `thm:feasible-poly` (`parts/polytope_feasibility.tex:19-21`)**:
the parity-matching LP relaxation on a red/blue edge-colored bipartite graph `G` is feasible if and
only if `G` contains an odd-red perfect matching. -/
theorem theorem_feasible_poly {n : ℕ} (G : ColoredBipartiteGraph n) :
    G.IsFeasibleLP ↔ G.HasOddRedPM := by
  classical
  constructor
  · -- (⇒) Given LP-feasible `x`, Birkhoff's theorem yields `supp(x) ⊆ relevantEdges`.
    rintro ⟨x, hx0, hxout, hdegU, hdegV, hlab⟩
    -- Build the aggregated doubly stochastic matrix `A u v = x (u, v, red) + x (u, v, blue)`
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun u v ↦ x ⟨u, v, .red⟩ + x ⟨u, v, .blue⟩
    have hA_ds : A ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun u v ↦ add_nonneg (hx0 _) (hx0 _), fun u ↦ ?_, fun v ↦ ?_⟩
      · have hsum_all : ∑ e : Edge n, (if e.u = u then x e else 0) = 1 := by
          rw [← hdegU u, Finset.sum_filter]
          symm
          refine Finset.sum_subset (Finset.subset_univ G.edges) fun e _ he ↦ ?_
          split_ifs
          · exact hxout e he
          · rfl
        rw [← hsum_all]
        have hreidx : ∑ e : Edge n, (if e.u = u then x e else 0) =
            ∑ u' : Fin n, ∑ v' : Fin n, ∑ c : Color,
              if u' = u then x ⟨u', v', c⟩ else 0 := by
          rw [← Equiv.sum_comp (edgeEquiv n).symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          rw [Fintype.sum_prod_type]
          simp [edgeEquiv_symm_apply]
        have hsingle : (∑ u' : Fin n, ∑ v' : Fin n, ∑ c : Color,
            if u' = u then x ⟨u', v', c⟩ else 0) =
            ∑ v' : Fin n, ∑ c : Color, x ⟨u, v', c⟩ := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hreidx, hsingle]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hcol : ∑ c : Color, x ⟨u, v, c⟩ = x ⟨u, v, .red⟩ + x ⟨u, v, .blue⟩ := by
          have : (Finset.univ : Finset Color) = {.red, .blue} := rfl
          rw [this, Finset.sum_pair (by decide)]
        simp [A, hcol]
      · have hsum_all : ∑ e : Edge n, (if e.v = v then x e else 0) = 1 := by
          rw [← hdegV v, Finset.sum_filter]
          symm
          refine Finset.sum_subset (Finset.subset_univ G.edges) fun e _ he ↦ ?_
          split_ifs
          · exact hxout e he
          · rfl
        have hreidx : ∑ e : Edge n, (if e.v = v then x e else 0) =
            ∑ u' : Fin n, ∑ v' : Fin n, ∑ c : Color,
              if v' = v then x ⟨u', v', c⟩ else 0 := by
          rw [← Equiv.sum_comp (edgeEquiv n).symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          rw [Fintype.sum_prod_type]
          simp [edgeEquiv_symm_apply]
        rw [← hsum_all, hreidx]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hsingle : (∑ v' : Fin n, ∑ c : Color, if v' = v then x ⟨u, v', c⟩ else 0) =
            ∑ c : Color, x ⟨u, v, c⟩ := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro v' _ hv'; simp [hv']
          · intro h; exact absurd (Finset.mem_univ v) h
        rw [hsingle]
        have hcol : ∑ c : Color, x ⟨u, v, c⟩ = x ⟨u, v, .red⟩ + x ⟨u, v, .blue⟩ := by
          have : (Finset.univ : Finset Color) = {.red, .blue} := rfl
          rw [this, Finset.sum_pair (by decide)]
        simp [A, hcol]
    -- Apply Mathlib's Birkhoff–von Neumann theorem!
    rcases exists_eq_sum_perm_of_mem_doublyStochastic hA_ds with ⟨w, hw0, hw1, hwA⟩
    -- Helper: any permutation `σ` with `w σ > 0` lifts to a perfect matching of `G`.
    have hperm_lift : ∀ σ : Equiv.Perm (Fin n), 0 < w σ →
        ∀ u : Fin n, ∃ c : Color, (⟨u, σ u, c⟩ : Edge n) ∈ G.edges := by
      intro σ hσ u
      have hpos : 0 < A u (σ u) := by
        have heq := congrFun (congrFun hwA.symm u) (σ u)
        rw [heq, Matrix.sum_apply]
        have hsingle : (w σ • σ.permMatrix ℝ) u (σ u) ≤
            ∑ τ : Equiv.Perm (Fin n), (w τ • τ.permMatrix ℝ) u (σ u) :=
          Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) ↦
            (w τ • τ.permMatrix ℝ) u (σ u)) (fun τ _ ↦ by
              simp only [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix,
                PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
              split_ifs <;> nlinarith [hw0 τ]) (Finset.mem_univ σ)
        have hval : (w σ • σ.permMatrix ℝ) u (σ u) = w σ := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        linarith
      by_contra hnone
      push Not at hnone
      have h0 : A u (σ u) = 0 := by
        simp [A, hxout _ (hnone .red), hxout _ (hnone .blue)]
      linarith
    -- First, `G` has at least one perfect matching `M₀` (since `∑ w = 1 > 0`).
    have hex_σ0 : ∃ σ : Equiv.Perm (Fin n), 0 < w σ := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ σ : Equiv.Perm (Fin n), w σ ≤ 0 :=
        Finset.sum_nonpos fun σ _ ↦ hall σ
      linarith
    rcases hex_σ0 with ⟨σ₀, hσ₀⟩
    choose col₀ hcol₀ using hperm_lift σ₀ hσ₀
    let M₀ : PerfectMatching n := ⟨σ₀, col₀⟩
    have hM₀ : G.HasMatching M₀ := fun u ↦ by
      have : M₀.edge u = ⟨u, σ₀ u, col₀ u⟩ := Edge.ext (by simp) (by simp [M₀]) (by simp [M₀])
      rw [this]
      exact hcol₀ u
    -- Second, every edge `e ∈ G.edges` with `x e > 0` is relevant!
    have hsupp_rel : ∀ e ∈ G.edges, 0 < x e → e ∈ G.relevantEdges := by
      intro e he hxe
      have hposA : 0 < A e.u e.v := by
        cases hc : e.c
        · have : e = ⟨e.u, e.v, .red⟩ := Edge.ext rfl rfl hc
          rw [this] at hxe
          simp only [A, Matrix.of_apply]
          linarith [hx0 ⟨e.u, e.v, .blue⟩]
        · have : e = ⟨e.u, e.v, .blue⟩ := Edge.ext rfl rfl hc
          rw [this] at hxe
          simp only [A, Matrix.of_apply]
          linarith [hx0 ⟨e.u, e.v, .red⟩]
      have hex_σ : ∃ σ : Equiv.Perm (Fin n), 0 < w σ ∧ σ e.u = e.v := by
        by_contra hall
        push Not at hall
        have hzero : A e.u e.v = 0 := by
          rw [← hwA, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
          by_cases hσe : σ e.u = e.v
          · have hw_le : w σ ≤ 0 := le_of_not_gt fun hpos ↦ hall σ hpos hσe
            have hw_eq : w σ = 0 := le_antisymm hw_le (hw0 σ)
            simp [hw_eq]
          · simp [hσe]
        linarith
      rcases hex_σ with ⟨σ, hσ, hσe⟩
      choose col hcol using hperm_lift σ hσ
      let M₁ : PerfectMatching n := ⟨σ, fun u ↦ if u = e.u then e.c else col u⟩
      have hM₁ : G.HasMatching M₁ := fun u ↦ by
        by_cases hu : u = e.u
        · subst hu
          have : M₁.edge e.u = e := Edge.ext (by simp) (by simp [M₁, hσe]) (by simp [M₁])
          rw [this]; exact he
        · have : M₁.edge u = ⟨u, σ u, col u⟩ :=
            Edge.ext (by simp) (by simp [M₁]) (by simp [M₁, hu])
          rw [this]; exact hcol u
      exact (G.mem_relevantEdges_iff e).mpr
        ⟨he, M₁, hM₁, (M₁.memEdge_iff e).mpr ⟨hσe, by simp [M₁]⟩⟩
    -- Now suppose for contradiction `¬ G.HasOddRedPM`.
    by_contra hNoOdd
    rcases exists_consistent_labeling_of_no_oddRedPM G hM₀ hNoOdd with ⟨L, hL_cons⟩
    have hsum0 : ∑ e ∈ G.edges with L.1.violates e, x e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rcases Finset.mem_filter.mp he with ⟨heG, heV⟩
      by_contra hne0
      have hpos : 0 < x e := lt_of_le_of_ne (hx0 e) (Ne.symm hne0)
      exact (L.1.consistent_iff_not_violates e).mp (hL_cons e (hsupp_rel e heG hpos)) heV
    linarith [hlab L]
  · -- (⇐) Any odd-red perfect matching `M` of `G` yields a feasible indicator vector `M.charVec`.
    rintro ⟨M, hM, hOdd⟩
    have hnot_mem : ∀ e, e ∉ G.edges → ¬ M.memEdge e := fun e he hm ↦ by
      rw [M.memEdge_iff_eq_edge] at hm
      exact he (hm ▸ hM e.u)
    refine ⟨M.charVec, fun e ↦ M.charVec_nonneg e,
      fun e he ↦ M.charVec_of_not_memEdge (hnot_mem e he), fun u ↦ ?_, fun v ↦ ?_, fun L ↦ ?_⟩
    · rw [Finset.sum_filter, ← sum_left_incident_charVec M u]
      refine Finset.sum_subset (Finset.subset_univ G.edges) fun e _ he ↦ ?_
      split_ifs
      · exact M.charVec_of_not_memEdge (hnot_mem e he)
      · rfl
    · rw [Finset.sum_filter, ← sum_right_incident_charVec M v]
      refine Finset.sum_subset (Finset.subset_univ G.edges) fun e _ he ↦ ?_
      split_ifs
      · exact M.charVec_of_not_memEdge (hnot_mem e he)
      · rfl
    · have hsum : ∑ e ∈ G.edges with L.1.violates e, M.charVec e = (violationCount M L.1 : ℝ) := by
        rw [← sum_violating_charVec M L.1, Finset.sum_filter]
        have hfilt : ∑ e ∈ L.1.violatingEdges, M.charVec e =
            ∑ e : Edge n, if L.1.violates e then M.charVec e else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp
        rw [hfilt]
        refine Finset.sum_subset (Finset.subset_univ G.edges) fun e _ he ↦ ?_
        split_ifs
        · exact M.charVec_of_not_memEdge (hnot_mem e he)
        · rfl
      rw [hsum]
      exact_mod_cast claim_parity ⟨M, hOdd⟩ L

end Papers.arxiv_2211_09106
