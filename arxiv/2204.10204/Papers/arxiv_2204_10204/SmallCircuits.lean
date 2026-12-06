/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.RauzyGraph
import Papers.arxiv_2204_10204.Defs

/-!
# Total Rauzy Graphs, Directed Elementary Circuits, and Small-Circuit Classification

Formalizes the first part of Section 3 (`Rauzy graph and small circuits`) of S. Brlek and S. Li,
*"On the number of squares in a finite word"* (`arXiv:2204.10204v2`,
`number-of-squares-2.tex:1-20`): the union Rauzy graph
$\Gamma(w) = \bigcup_{n=1}^{|w|} \Gamma_n(w)$, directed elementary circuits and small circuits on
$\Gamma_r(w)$, canonical small circuits $C(q, r)$, and Lemma 5 under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_10204.rauzyTotalGraph`, `Papers.arxiv_2204_10204.IsRauzyDirectedCircuit`,
  `Papers.arxiv_2204_10204.isRauzyDirectedCircuit_iff_exists_fin`,
  `Papers.arxiv_2204_10204.IsRauzySmallCircuit`, `Papers.arxiv_2204_10204.rauzySmallCircuit`
* `Papers.arxiv_2204_10204.existsUnique_isRauzySmallCircuit_param`,
  `Papers.arxiv_2204_10204.small_circuit_classification`

## Source correspondence

* `number-of-squares-2.tex:4-6` — `rauzyTotalGraph`, `IsRauzyDirectedCircuit`,
  `isRauzyDirectedCircuit_iff_exists_fin`, `IsRauzySmallCircuit`,
  `isRauzySmallCircuit_iff_exists_fin`.
* `number-of-squares-2.tex:8-20` — `rauzySmallCircuit`,
  `existsUnique_isRauzySmallCircuit_param`, `small_circuit_classification`.
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Total Rauzy Graph $\Gamma(w)$ and Directed Elementary Circuits -/

section TotalGraphAndCircuits

variable {α : Type*}

/-- The union Rauzy graph $\Gamma(w) = \bigcup_{n=1}^{|w|} \Gamma_n(w)$ of `w : List α`. -/
def rauzyTotalGraph (w : List α) : Graph (List α) (List α) where
  vertexSet := ⋃ n ∈ Set.Icc 1 w.length, V(w.rauzyGraph n)
  edgeSet := ⋃ n ∈ Set.Icc 1 w.length, E(w.rauzyGraph n)
  IsLink e x y := ∃ n ∈ Set.Icc 1 w.length, (w.rauzyGraph n).IsLink e x y
  isLink_symm _ _ := { symm := fun _ _ ⟨n, hn, hlink⟩ ↦ ⟨n, hn, hlink.symm⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hxy hvz := by
    obtain ⟨n₁, _, h₁⟩ := hxy; obtain ⟨n₂, _, h₂⟩ := hvz
    obtain rfl : n₁ = n₂ := by
      have := (rauzyGraph_isLink.mp h₁).2.1; have := (rauzyGraph_isLink.mp h₂).2.1; omega
    exact h₁.left_eq_or_eq h₂
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_iUnion, mem_edgeSet_rauzyGraph, exists_prop]
    refine ⟨fun ⟨n, hn, he⟩ ↦ ?_, fun ⟨_, _, n, hn, h⟩ ↦
      ⟨n, hn, mem_edgeSet_rauzyGraph.mp h.edge_mem⟩⟩
    obtain ⟨x, y, h⟩ := Graph.exists_isLink_of_mem_edgeSet (mem_edgeSet_rauzyGraph.mpr he)
    exact ⟨x, y, n, hn, h⟩
  left_mem_of_isLink _ _ _ := fun ⟨n, hn, h⟩ ↦ Set.mem_iUnion₂.mpr ⟨n, hn, h.left_mem⟩

/-- Unfolding characterization of `rauzyTotalGraph`. -/
theorem rauzyTotalGraph_def (w : List α) :
    V(rauzyTotalGraph w) = (⋃ n ∈ Set.Icc 1 w.length, V(w.rauzyGraph n)) ∧
      E(rauzyTotalGraph w) = (⋃ n ∈ Set.Icc 1 w.length, E(w.rauzyGraph n)) ∧
      ∀ e x y, (rauzyTotalGraph w).IsLink e x y ↔
        ∃ n ∈ Set.Icc 1 w.length, (w.rauzyGraph n).IsLink e x y := by
  refine ⟨rfl, rfl, fun _ _ _ ↦ ?_⟩; dsimp [rauzyTotalGraph]; rfl
/-- Vertex membership in `rauzyTotalGraph w`. -/
@[simp, grind =] theorem mem_vertexSet_rauzyTotalGraph {w v : List α} :
    v ∈ V(rauzyTotalGraph w) ↔ v <:+: w ∧ 1 ≤ v.length ∧ v.length ≤ w.length := by
  rw [(rauzyTotalGraph_def w).1, Set.mem_iUnion₂]
  refine ⟨fun ⟨n, ⟨hn1, hnw⟩, hv⟩ ↦ ?_, fun ⟨hv, h1, hlen⟩ ↦
    ⟨v.length, ⟨h1, hlen⟩, mem_vertexSet_rauzyGraph.mpr ⟨hv, rfl⟩⟩⟩
  rw [mem_vertexSet_rauzyGraph] at hv; exact ⟨hv.1, hv.2 ▸ hn1, hv.2 ▸ hnw⟩
/-- Edge membership in `rauzyTotalGraph w`. -/
@[simp, grind =] theorem mem_edgeSet_rauzyTotalGraph {w e : List α} :
    e ∈ E(rauzyTotalGraph w) ↔ e <:+: w ∧ 2 ≤ e.length ∧ e.length ≤ w.length + 1 := by
  rw [(rauzyTotalGraph_def w).2.1, Set.mem_iUnion₂]
  refine ⟨fun ⟨n, ⟨_, _⟩, he⟩ ↦ ?_, fun ⟨he, _, _⟩ ↦
    ⟨e.length - 1, ⟨by omega, by omega⟩, mem_edgeSet_rauzyGraph.mpr ⟨he, by omega⟩⟩⟩
  rw [mem_edgeSet_rauzyGraph] at he; exact ⟨he.1, by omega, by omega⟩
/-- Incidence-link characterization in `rauzyTotalGraph w`. -/
@[simp, grind =] theorem rauzyTotalGraph_isLink {w e x y : List α} :
    (rauzyTotalGraph w).IsLink e x y ↔ ∃ n ∈ Set.Icc 1 w.length, (w.rauzyGraph n).IsLink e x y :=
  (rauzyTotalGraph_def w).2.2 e x y
/-- For `1 ≤ n ≤ w.length`, `w.rauzyGraph n ≤ rauzyTotalGraph w`. -/
theorem rauzyGraph_le_rauzyTotalGraph {w : List α} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ w.length) :
    w.rauzyGraph n ≤ rauzyTotalGraph w :=
  ⟨fun _ hv ↦ (rauzyTotalGraph_def w).1 ▸ Set.mem_iUnion₂.mpr ⟨n, ⟨h1, hn⟩, hv⟩,
    fun _ _ _ hlink ↦ ((rauzyTotalGraph_def w).2.2 _ _ _).mpr ⟨n, ⟨h1, hn⟩, hlink⟩⟩

/-- Directed elementary circuit in `w.rauzyGraph r` traced by an oriented cycle. -/
def IsRauzyDirectedCircuit (w : List α) (r : ℕ) (C : Graph (List α) (List α)) : Prop :=
  ∃ (u : List α) (c : (w.rauzyGraph r).Walk u u),
    c.IsCycle ∧ c.FollowsOrientation (w.rauzyOrientation r) ∧ C = (w.rauzyGraph r).walkGraph c
/-- Unfolding characterization of `IsRauzyDirectedCircuit`. -/
theorem isRauzyDirectedCircuit_def (w : List α) (r : ℕ) (C : Graph (List α) (List α)) :
    IsRauzyDirectedCircuit w r C ↔ ∃ (u : List α) (c : (w.rauzyGraph r).Walk u u),
      c.IsCycle ∧ c.FollowsOrientation (w.rauzyOrientation r) ∧
        C = (w.rauzyGraph r).walkGraph c := by rfl
/-- Extracts a representative oriented cycle tracing `C`. -/
theorem IsRauzyDirectedCircuit.exists_cycle {w : List α} {r : ℕ} {C : Graph (List α) (List α)}
    (hC : IsRauzyDirectedCircuit w r C) : ∃ (u : List α) (c : (w.rauzyGraph r).Walk u u),
      c.IsCycle ∧ c.FollowsOrientation (w.rauzyOrientation r) ∧
        C = (w.rauzyGraph r).walkGraph c := hC
/-- Every directed circuit of `w.rauzyGraph r` is a subgraph of `w.rauzyGraph r`. -/
theorem IsRauzyDirectedCircuit.le {w : List α} {r : ℕ} {C : Graph (List α) (List α)}
    (hC : IsRauzyDirectedCircuit w r C) : C ≤ w.rauzyGraph r := by
  obtain ⟨u, c, hc, _, rfl⟩ := hC
  exact c.walkGraph_le_of_pos
    (Nat.pos_of_ne_zero fun h ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h))
/-- Every directed circuit of `w.rauzyGraph r` has finite edge set. -/
theorem IsRauzyDirectedCircuit.finite_edgeSet {w : List α} {r : ℕ} {C : Graph (List α) (List α)}
    (hC : IsRauzyDirectedCircuit w r C) : E(C).Finite :=
  (finite_edgeSet_rauzyGraph w r).subset hC.le.edgeSet_mono

private lemma mem_support_of_pos_closed_walk {β : Type*} {G : Graph α β} {u : α}
    (c : G.Walk u u) (hc : c ≠ .nil) {a : α} :
    a ∈ c.support ↔ ∃ e ∈ c.edges, G.Inc e a := by
  refine ⟨fun ha ↦ ?_, fun ⟨e, he, x, hx⟩ ↦ c.mem_support_of_isLink_of_mem_edges hx he⟩
  cases c with
  | nil => exact absurd rfl hc
  | @cons _ y _ e h q =>
    have hq : ∀ {z w : α} (p : G.Walk z w) {x : α}, x ∈ p.support →
        x = w ∨ ∃ f ∈ p.edges, G.Inc f x := by
      intro z w p x hx; induction p with
      | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hx; exact Or.inl hx
      | @cons _ _ _ f hf _ ih =>
        rcases List.mem_cons.mp (by rwa [Graph.Walk.support_cons] at hx) with rfl | hx
        · exact Or.inr ⟨f, by simp, hf.inc_left⟩
        · exact (ih hx).imp id fun ⟨g, hg, hgi⟩ ↦ ⟨g, by simp [hg], hgi⟩
    rcases List.mem_cons.mp (by rwa [Graph.Walk.support_cons] at ha) with rfl | ha
    · exact ⟨e, by simp, h.inc_left⟩
    · rcases hq q ha with rfl | ⟨f, hf, hfi⟩
      · exact ⟨e, by simp, h.inc_left⟩
      · exact ⟨f, by simp [hf], hfi⟩

/-- Two directed circuits in `w.rauzyGraph r` with the same edge set are equal. -/
theorem IsRauzyDirectedCircuit.ext_edgeSet {w : List α} {r : ℕ} {C₁ C₂ : Graph (List α) (List α)}
    (hC₁ : IsRauzyDirectedCircuit w r C₁) (hC₂ : IsRauzyDirectedCircuit w r C₂)
    (hE : E(C₁) = E(C₂)) : C₁ = C₂ := by
  refine (Graph.Compatible.of_le_le hC₁.le hC₂.le).ext (Set.ext fun a ↦ ?_) hE
  obtain ⟨u₁, c₁, hc₁, _, rfl⟩ := hC₁; obtain ⟨u₂, c₂, hc₂, _, rfl⟩ := hC₂
  simp only [Graph.Walk.vertexSet_walkGraph, Set.mem_ofPred_eq,
    mem_support_of_pos_closed_walk c₁ hc₁.ne_nil, mem_support_of_pos_closed_walk c₂ hc₂.ne_nil,
    show ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges from fun e ↦ by
      simpa only [Graph.Walk.mem_edgeSet_walkGraph] using Set.ext_iff.mp hE e]

private lemma ncard_setOf_mem_list {β : Type*} {l : List β} (hl : l.Nodup) :
    {x : β | x ∈ l}.ncard = l.length := by
  classical
  rw [show {x : β | x ∈ l} = (l.toFinset : Set β) by ext x; simp, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hl]

/-- Vertex and edge cardinalities of `walkGraph c` equal `c.length` for a cycle `c`. -/
theorem IsRauzyDirectedCircuit.ncard_eq_length {w : List α} {r : ℕ} {u : List α}
    {c : (w.rauzyGraph r).Walk u u} (hc : c.IsCycle) :
    V((w.rauzyGraph r).walkGraph c).ncard = c.length ∧
      E((w.rauzyGraph r).walkGraph c).ncard = c.length := by
  have hE : E((w.rauzyGraph r).walkGraph c).ncard = c.length := by
    rw [Graph.Walk.edgeSet_walkGraph,
      ncard_setOf_mem_list ((Graph.Walk.isTrail_def c).mp hc.isTrail), Graph.Walk.length_edges]
  have hV : V((w.rauzyGraph r).walkGraph c) = {a : List α | a ∈ c.support.tail} := by
    ext a; simp only [Graph.Walk.vertexSet_walkGraph, Set.mem_ofPred_eq]
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ _ q =>
      rw [Graph.Walk.support_cons, List.tail_cons]
      exact ⟨fun ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ q.end_mem_support) id,
        List.mem_cons_of_mem _⟩
  refine ⟨?_, hE⟩; rw [hV, ncard_setOf_mem_list hc.support_tail_nodup]
  have hsup := c.length_support
  cases c with | nil => exact absurd rfl hc.ne_nil | cons _ _ _ => simp at hsup ⊢
/-- Every directed circuit has at least one edge. -/
theorem IsRauzyDirectedCircuit.one_le_ncard_edgeSet {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzyDirectedCircuit w r C) : 1 ≤ E(C).ncard := by
  obtain ⟨u, c, hc, _, rfl⟩ := hC; rw [(IsRauzyDirectedCircuit.ncard_eq_length hc).2]
  cases c with | nil => exact absurd rfl hc.ne_nil | cons => simp
/-- Every directed circuit has nonempty edge set. -/
theorem IsRauzyDirectedCircuit.edgeSet_nonempty {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzyDirectedCircuit w r C) : E(C).Nonempty :=
  (Set.ncard_pos hC.finite_edgeSet).mp hC.one_le_ncard_edgeSet

/-- A *small circuit* in `w.rauzyGraph r` is a directed circuit of size `E(C).ncard ≤ r`. -/
def IsRauzySmallCircuit (w : List α) (r : ℕ) (C : Graph (List α) (List α)) : Prop :=
  IsRauzyDirectedCircuit w r C ∧ E(C).ncard ≤ r
/-- Unfolding characterization of `IsRauzySmallCircuit`. -/
theorem isRauzySmallCircuit_def (w : List α) (r : ℕ) (C : Graph (List α) (List α)) :
    IsRauzySmallCircuit w r C ↔ IsRauzyDirectedCircuit w r C ∧ E(C).ncard ≤ r := by rfl
/-- Every small circuit is a directed elementary circuit. -/
theorem IsRauzySmallCircuit.isRauzyDirectedCircuit {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) :
    IsRauzyDirectedCircuit w r C := hC.1
/-- Every small circuit in `w.rauzyGraph r` has at most `r` edges. -/
theorem IsRauzySmallCircuit.ncard_edgeSet_le {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) : E(C).ncard ≤ r := hC.2
/-- Any small circuit in `w.rauzyGraph r` forces `1 ≤ r`. -/
theorem IsRauzySmallCircuit.one_le_r {w : List α} {r : ℕ} {C : Graph (List α) (List α)}
    (hC : IsRauzySmallCircuit w r C) : 1 ≤ r :=
  hC.isRauzyDirectedCircuit.one_le_ncard_edgeSet.trans hC.ncard_edgeSet_le
/-- No small circuits exist at order `r = 0`. -/
theorem not_isRauzySmallCircuit_zero (w : List α) (C : Graph (List α) (List α)) :
    ¬ IsRauzySmallCircuit w 0 C := fun h ↦ by have := h.one_le_r; omega
/-- No small circuits exist in `w.rauzyGraph r` when `w.length ≤ r`. -/
theorem not_isRauzySmallCircuit_of_length_le {w : List α} {r : ℕ} (hr : w.length ≤ r)
    (C : Graph (List α) (List α)) : ¬ IsRauzySmallCircuit w r C := fun hC ↦ by
  obtain ⟨e, he⟩ := hC.isRauzyDirectedCircuit.edgeSet_nonempty
  have heG := hC.isRauzyDirectedCircuit.le.edgeSet_mono he
  rw [edgeSet_rauzyGraph_eq_empty_of_le hr] at heG; exact heG
/-- Every small circuit of `w` is a subgraph of `rauzyTotalGraph w`. -/
theorem IsRauzySmallCircuit.le_rauzyTotalGraph {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) : C ≤ rauzyTotalGraph w := by
  have hrw : r ≤ w.length := by
    by_contra hlt; exact not_isRauzySmallCircuit_of_length_le (by omega) C hC
  exact hC.isRauzyDirectedCircuit.le.trans (rauzyGraph_le_rauzyTotalGraph hC.one_le_r hrw)

private lemma walk_step_oriented {w : List α} {r : ℕ} {u z : List α} :
    ∀ (p : (w.rauzyGraph r).Walk u z), p.FollowsOrientation (w.rauzyOrientation r) →
      ∀ k (hk : k < p.length),
        (w.rauzyGraph r).IsLink (p.edges[k]'(by rw [Graph.Walk.length_edges]; exact hk))
          (p.support[k]'(by rw [Graph.Walk.length_support]; omega))
          (p.support[k + 1]'(by rw [Graph.Walk.length_support]; omega)) ∧
        (p.edges[k]'(by rw [Graph.Walk.length_edges]; exact hk)).take r =
          p.support[k]'(by rw [Graph.Walk.length_support]; omega) ∧
        (p.edges[k]'(by rw [Graph.Walk.length_edges]; exact hk)).drop 1 =
          p.support[k + 1]'(by rw [Graph.Walk.length_support]; omega) := by
  intro p hp k hk; induction p generalizing k with
  | nil => simp at hk
  | @cons x m z e h q ih =>
    rw [followsOrientation_rauzyOrientation_cons_iff] at hp
    cases k with
    | zero =>
      simp only [Graph.Walk.edges_cons, List.getElem_cons_zero, Graph.Walk.support_cons,
        Nat.zero_add, List.getElem_cons_succ]
      rw [show q.support[0]'(by rw [Graph.Walk.length_support]; omega) = m from
        (List.head_eq_getElem _).symm.trans q.head_support]; exact ⟨h, hp.1, hp.2.1⟩
    | succ k =>
      simp only [Graph.Walk.edges_cons, List.getElem_cons_succ, Graph.Walk.support_cons]
      exact ih hp.2.2 k (by simp only [Graph.Walk.length_cons] at hk; omega)

private lemma followsOrientation_copy {β : Type*} {G : Graph α β} {o : G.Orientation}
    {x y x' y' : α} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).FollowsOrientation o ↔ p.FollowsOrientation o := by subst hx hy; simp
private lemma getElem_congr_idx {xs : List α} {i k : ℕ} (hik : i = k)
    (hi : i < xs.length) (hk : k < xs.length) : xs[i]'hi = xs[k]'hk := by subst hik; rfl

private def buildCycleWalk {w : List α} {r j : ℕ} (hj : 1 ≤ j) (v e : Fin j → List α)
    (hstep : ∀ k : Fin j,
      (w.rauzyGraph r).IsLink (e k) (v k) (v ⟨(k.1 + 1) % j, Nat.mod_lt _ hj⟩) ∧
        (e k).take r = v k ∧ (e k).drop 1 = v ⟨(k.1 + 1) % j, Nat.mod_lt _ hj⟩) :
    ∀ d, d ≤ j → { p : (w.rauzyGraph r).Walk (v ⟨0, hj⟩) (v ⟨d % j, Nat.mod_lt _ hj⟩) //
      p.length = d ∧ p.FollowsOrientation (w.rauzyOrientation r) ∧
      p.edges = (List.range d).map (fun m ↦ e ⟨m % j, Nat.mod_lt _ hj⟩) ∧
      p.support = v ⟨0, hj⟩ :: (List.range d).map (fun m ↦ v ⟨(m + 1) % j, Nat.mod_lt _ hj⟩) }
  | 0, _ => ⟨(Graph.Walk.nil : (w.rauzyGraph r).Walk (v ⟨0, hj⟩) _).copy rfl
      (congrArg v (Fin.ext (Nat.zero_mod j).symm)), by simp,
      (followsOrientation_copy _ _ _).mpr (Graph.Walk.followsOrientation_nil _), by simp, by simp⟩
  | d + 1, hd =>
    let ⟨p, hp_len, hp_ori, hp_edg, hp_sup⟩ := buildCycleWalk hj v e hstep d (by omega)
    let k : Fin j := ⟨d, by omega⟩
    let q := (p.copy rfl (congrArg v (Fin.ext (Nat.mod_eq_of_lt (by omega : d < j))))).append
      (hstep k).1.toWalk
    ⟨q, by simp [q, hp_len], by
      rw [Graph.Walk.followsOrientation_append, followsOrientation_copy,
        Graph.IsLink.followsOrientation_toWalk_iff, coe_rauzyOrientation_tail,
        coe_rauzyOrientation_head]; exact ⟨hp_ori, (hstep k).2⟩, by
      rw [Graph.Walk.edges_append, Graph.Walk.edges_copy, hp_edg, Graph.IsLink.edges_toWalk,
        List.range_succ, List.map_append, List.map_singleton]
      congr 2; exact congrArg e (Fin.ext (Nat.mod_eq_of_lt (by omega : d < j)).symm), by
      rw [Graph.Walk.support_append, Graph.Walk.support_copy, hp_sup, Graph.IsLink.support_toWalk,
        List.tail_cons, List.cons_append, List.range_succ, List.map_append, List.map_singleton]⟩

/-- Equivalence between `IsRauzyDirectedCircuit w r C` and explicit cyclic parametrization. -/
theorem isRauzyDirectedCircuit_iff_exists_fin {w : List α} {r : ℕ} {C : Graph (List α) (List α)} :
    IsRauzyDirectedCircuit w r C ↔
      ∃ (j : ℕ) (v e : Fin j → List α), 1 ≤ j ∧ Function.Injective v ∧ Function.Injective e ∧
        (∀ k : Fin j,
          (w.rauzyGraph r).IsLink (e k) (v k)
            (v ⟨(k.1 + 1) % j, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) ∧
          (e k).take r = v k ∧
          (e k).drop 1 = v ⟨(k.1 + 1) % j, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) ∧
        V(C) = Set.range v ∧ E(C) = Set.range e ∧ C ≤ w.rauzyGraph r := by
  constructor
  · intro hC; have hle := hC.le; obtain ⟨u, c, hc, hori, rfl⟩ := hC
    set j := c.length
    have hj : 1 ≤ j := by cases c with | nil => exact absurd rfl hc.ne_nil | cons => simp [j]
    let v : Fin j → List α :=
      fun k ↦ c.support[k.1]'(by rw [Graph.Walk.length_support]; exact Nat.lt_succ_of_lt k.2)
    let e : Fin j → List α := fun k ↦ c.edges[k.1]'(by rw [Graph.Walk.length_edges]; exact k.2)
    have hv_last : c.support[j]'(by rw [Graph.Walk.length_support]; omega) = v ⟨0, hj⟩ := by
      have hgl := c.getLast_support; rw [List.getLast_eq_getElem] at hgl
      exact (getElem_congr_idx (by rw [Graph.Walk.length_support]; simp [j]) _ _).trans
        (hgl.trans ((List.head_eq_getElem _).symm.trans c.head_support).symm)
    have hsup_mod : ∀ k : Fin j,
        c.support[k.1 + 1]'(by rw [Graph.Walk.length_support]; exact Nat.succ_lt_succ k.2) =
          v ⟨(k.1 + 1) % j, Nat.mod_lt _ hj⟩ := fun k ↦ by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt k.2) with hlt | heq
      · exact getElem_congr_idx (Nat.mod_eq_of_lt hlt).symm _ _
      · exact (getElem_congr_idx heq _ _).trans (hv_last.trans (congrArg v (Fin.ext (by
          dsimp; rw [show k.1 + 1 = j from heq, Nat.mod_self]))))
    have htl : c.support.tail.length = j := by simp [Graph.Walk.length_support, j]
    have hnod_v := List.nodup_iff_injective_getElem.mp hc.support_tail_nodup
    let idx : Fin j → Fin c.support.tail.length := fun k ↦
      ⟨if k.1 = 0 then j - 1 else k.1 - 1, by rw [htl]; have := k.2; split_ifs <;> omega⟩
    have hv_idx : ∀ k : Fin j, c.support.tail[(idx k).1]'(idx k).2 = v k := fun k ↦ by
      dsimp [idx]; split_ifs with hk0
      · rw [List.getElem_tail]; exact (getElem_congr_idx (by omega) _ _).trans
          (hv_last.trans (congrArg v (show ⟨0, hj⟩ = k from Fin.ext hk0.symm)))
      · rw [List.getElem_tail]; exact getElem_congr_idx (by have := k.2; omega) _ _
    have hv_inj : Function.Injective v := fun k₁ k₂ hveq ↦ by
      have hi := congrArg Fin.val (@hnod_v (idx k₁) (idx k₂)
        ((hv_idx k₁).trans (hveq.trans (hv_idx k₂).symm)))
      dsimp [idx] at hi; have := k₁.2; have := k₂.2; split_ifs at hi <;> exact Fin.ext (by omega)
    have he_inj : Function.Injective e := fun k₁ k₂ heeq ↦ by
      have hle_e : c.edges.length = j := Graph.Walk.length_edges c
      have hnod := List.nodup_iff_injective_getElem.mp ((Graph.Walk.isTrail_def c).mp hc.isTrail)
      exact Fin.ext (congrArg (@Fin.val c.edges.length)
        (@hnod ⟨k₁.1, by rw [hle_e]; exact k₁.2⟩ ⟨k₂.1, by rw [hle_e]; exact k₂.2⟩ heeq))
    refine ⟨j, v, e, hj, hv_inj, he_inj, fun k ↦ hsup_mod k ▸ walk_step_oriented c hori k.1 k.2,
      ?_, ?_, hle⟩
    · ext x; simp only [Graph.Walk.vertexSet_walkGraph, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hkx⟩ ↦ hkx ▸ List.getElem_mem _⟩
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rcases lt_or_eq_of_le (show t ≤ j by rw [Graph.Walk.length_support] at ht; omega)
        with hlt | rfl
      · exact ⟨⟨t, hlt⟩, rfl⟩
      · exact ⟨⟨0, hj⟩, hv_last.symm⟩
    · ext x; simp only [Graph.Walk.mem_edgeSet_walkGraph, Set.mem_range]
      exact ⟨fun hx ↦ let ⟨t, ht, htx⟩ := List.getElem_of_mem hx
        ⟨⟨t, by rw [Graph.Walk.length_edges] at ht; exact ht⟩, htx⟩,
        fun ⟨k, hkx⟩ ↦ hkx ▸ List.getElem_mem _⟩
  · rintro ⟨j, v, e, hj, hv_inj, he_inj, hstep, hV, hE, hle⟩
    obtain ⟨c0, hlen0, hori0, hedg0, hsup0⟩ := buildCycleWalk hj v e hstep j le_rfl
    let c : (w.rauzyGraph r).Walk (v ⟨0, hj⟩) (v ⟨0, hj⟩) :=
      c0.copy rfl (congrArg v (Fin.ext (Nat.mod_self j)))
    have hc_len : c.length = j := (Graph.Walk.length_copy _ _ _).trans hlen0
    have hc_edg : c.edges = List.ofFn e := by
      rw [Graph.Walk.edges_copy, hedg0]; refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
      simp only [List.length_map, List.length_range] at ht; simp [Nat.mod_eq_of_lt ht]
    have hc_sup : c.support =
        v ⟨0, hj⟩ :: (List.range j).map (fun m ↦ v ⟨(m + 1) % j, Nat.mod_lt _ hj⟩) :=
      (Graph.Walk.support_copy _ _ _).trans hsup0
    have hc_tail_nodup : c.support.tail.Nodup := by
      rw [show c.support.tail = List.ofFn (fun k : Fin j ↦ v ⟨(k.1 + 1) % j, Nat.mod_lt _ hj⟩) by
        rw [hc_sup, List.tail_cons]; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
      rw [List.nodup_ofFn]; intro a b hab
      have hmod := congrArg Fin.val (hv_inj hab); dsimp at hmod
      rcases lt_or_eq_of_le (show a.1 + 1 ≤ j from a.2) with ha1 | ha1 <;>
        rcases lt_or_eq_of_le (show b.1 + 1 ≤ j from b.2) with hb1 | hb1
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt ha1, hb1, Nat.mod_self] at hmod; omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
      · exact Fin.ext (by omega)
    have hc_cyc : c.IsCycle := (Graph.Walk.isCycle_def c).mpr
      ⟨fun hnil ↦ by have hl0 := congrArg Graph.Walk.length hnil; simp [hc_len] at hl0; omega,
        by rw [hc_edg, List.nodup_ofFn]; exact he_inj, hc_tail_nodup⟩
    refine ⟨v ⟨0, hj⟩, c, hc_cyc, (followsOrientation_copy _ _ _).mpr hori0,
      (Graph.Compatible.of_le_le hle (c.walkGraph_le_of_pos (hc_len.symm ▸ hj))).ext ?_ ?_⟩
    · rw [hV, Graph.Walk.vertexSet_walkGraph]; ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq, hc_sup, List.mem_cons, List.mem_map,
        List.mem_range]
      refine ⟨?_, fun h ↦ h.elim (fun hx ↦ ⟨⟨0, hj⟩, hx.symm⟩) fun ⟨_, _, hx⟩ ↦ ⟨_, hx⟩⟩
      rintro ⟨k, rfl⟩; rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · exact Or.inl (congrArg v (show k = ⟨0, hj⟩ from Fin.ext hk0))
      · refine Or.inr ⟨k.1 - 1, by omega,
          congrArg v (show (⟨(k.1 - 1 + 1) % j, _⟩ : Fin j) = k from Fin.ext ?_)⟩
        dsimp; rw [Nat.sub_add_cancel hkpos, Nat.mod_eq_of_lt k.2]
    · rw [hE]; ext x
      simp only [Set.mem_range, Graph.Walk.mem_edgeSet_walkGraph, hc_edg, List.mem_ofFn]

/-- Equivalence between `IsRauzySmallCircuit w r C` and an explicit circuit of size `1 ≤ j ≤ r`. -/
theorem isRauzySmallCircuit_iff_exists_fin {w : List α} {r : ℕ} {C : Graph (List α) (List α)} :
    IsRauzySmallCircuit w r C ↔
      ∃ (j : ℕ) (v e : Fin j → List α), 1 ≤ j ∧ j ≤ r ∧ Function.Injective v ∧
        Function.Injective e ∧
        (∀ k : Fin j,
          (w.rauzyGraph r).IsLink (e k) (v k)
            (v ⟨(k.1 + 1) % j, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) ∧
          (e k).take r = v k ∧
          (e k).drop 1 = v ⟨(k.1 + 1) % j, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) ∧
        V(C) = Set.range v ∧ E(C) = Set.range e ∧ C ≤ w.rauzyGraph r := by
  rw [isRauzySmallCircuit_def, isRauzyDirectedCircuit_iff_exists_fin]
  refine ⟨fun ⟨⟨j, v, e, hj, hv, he, hs, hV, hE, hle⟩, hnc⟩ ↦ ?_,
    fun ⟨j, v, e, hj, hjr, hv, he, hs, hV, hE, hle⟩ ↦ ?_⟩ <;>
    have hcard : E(C).ncard = j := by rw [hE, Set.ncard_range_of_injective he, Nat.card_fin]
  · exact ⟨j, v, e, hj, hcard ▸ hnc, hv, he, hs, hV, hE, hle⟩
  · exact ⟨⟨j, v, e, hj, hv, he, hs, hV, hE, hle⟩, hcard ▸ hjr⟩

end TotalGraphAndCircuits

/-! ### 2. Canonical Small Circuits $C(q, r)$ -/

section CanonicalSmallCircuits

variable {α : Type*}

private lemma take_periodicPrefix {p : List α} (hp : p ≠ []) {m n : ℕ} (h : m ≤ n) :
    (p.periodicPrefix n).take m = p.periodicPrefix m := by
  have hpre := periodicPrefix_isPrefix_of_le p h
  rw [prefix_iff_eq_take, length_periodicPrefix hp] at hpre; exact hpre.symm

/-- Taking the first `r` letters of `p.periodicPrefix (r + 1)` yields `p.periodicPrefix r`. -/
theorem take_periodicPrefix_succ {p : List α} (hp : p ≠ []) (r : ℕ) :
    (p.periodicPrefix (r + 1)).take r = p.periodicPrefix r := take_periodicPrefix hp (Nat.le_succ r)

/-- Dropping `1` letter of `p.periodicPrefix (r + 1)` gives `(p.rotate 1).periodicPrefix r`. -/
theorem drop_periodicPrefix_succ {p : List α} (hp : p ≠ []) (r : ℕ) :
    (p.periodicPrefix (r + 1)).drop 1 = (p.rotate 1).periodicPrefix r := by
  have hp1 : p.rotate 1 ≠ [] := by simpa [rotate_eq_nil_iff] using hp
  refine ext_getElem (by simp [length_periodicPrefix hp, length_periodicPrefix hp1]) fun i hi _ ↦ ?_
  have hi' : i < r := by simpa [length_periodicPrefix hp] using hi
  rw [getElem_drop, getElem_periodicPrefix hp (by rw [length_periodicPrefix hp]; omega),
    getElem_periodicPrefix hp1 (by rw [length_periodicPrefix hp1]; exact hi'),
    periodicWord_rotate, Nat.add_comm i 1]

/-- The canonical small circuit $C(q, r)$ on conjugates of `q`. -/
def rauzySmallCircuit (q : List α) (r : ℕ) : Graph (List α) (List α) where
  vertexSet := {v : List α | v.length = r ∧ ∃ p : List α, p ~r q ∧ v = p.periodicPrefix r}
  edgeSet := {e : List α | e.length = r + 1 ∧ ∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1)}
  IsLink e x y :=
    (e.length = r + 1 ∧ ∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1)) ∧
      ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r))
  isLink_symm _ _ := { symm _ _ h := ⟨h.1, by rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.take r, e.drop 1, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink e _ _ h := by
    obtain ⟨⟨helen, p, hpq, rfl⟩, hxy⟩ := h
    have hp_ne : p ≠ [] := fun hnil ↦ by subst hnil; simp at helen
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨by simp [helen], p, hpq, take_periodicPrefix_succ hp_ne r⟩
    · exact ⟨by simp [helen], p.rotate 1, (IsRotated.forall p 1).trans hpq,
        drop_periodicPrefix_succ hp_ne r⟩
/-- Unfolding characterization of `rauzySmallCircuit`. -/
theorem rauzySmallCircuit_def (q : List α) (r : ℕ) :
    V(rauzySmallCircuit q r) =
      {v : List α | v.length = r ∧ ∃ p : List α, p ~r q ∧ v = p.periodicPrefix r} ∧
      E(rauzySmallCircuit q r) =
        {e : List α | e.length = r + 1 ∧ ∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1)} ∧
      ∀ e x y, (rauzySmallCircuit q r).IsLink e x y ↔
        (e.length = r + 1 ∧ ∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1)) ∧
          ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r)) := by
  refine ⟨rfl, rfl, fun _ _ _ ↦ ?_⟩; dsimp [rauzySmallCircuit]; rfl
/-- Vertex membership in `rauzySmallCircuit q r` for nonempty `q`. -/
@[simp, grind =] theorem mem_vertexSet_rauzySmallCircuit_iff {q : List α} (hq : q ≠ []) {r : ℕ}
    {v : List α} :
    v ∈ V(rauzySmallCircuit q r) ↔ ∃ p : List α, p ~r q ∧ v = p.periodicPrefix r := by
  rw [(rauzySmallCircuit_def q r).1]; simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.2, fun ⟨p, hpq, hv⟩ ↦ ?_⟩
  have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
  exact ⟨by rw [hv, length_periodicPrefix hp_ne], p, hpq, hv⟩
/-- Edge membership in `rauzySmallCircuit q r` for nonempty `q`. -/
@[simp, grind =] theorem mem_edgeSet_rauzySmallCircuit_iff {q : List α} (hq : q ≠ []) {r : ℕ}
    {e : List α} :
    e ∈ E(rauzySmallCircuit q r) ↔ ∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1) := by
  rw [(rauzySmallCircuit_def q r).2.1]; simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.2, fun ⟨p, hpq, he⟩ ↦ ?_⟩
  have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
  exact ⟨by rw [he, length_periodicPrefix hp_ne], p, hpq, he⟩
/-- Incidence-link characterization in `rauzySmallCircuit q r` for nonempty `q`. -/
@[simp] theorem rauzySmallCircuit_isLink_iff {q : List α} (hq : q ≠ []) {r : ℕ} {e x y : List α} :
    (rauzySmallCircuit q r).IsLink e x y ↔
      (∃ p : List α, p ~r q ∧ e = p.periodicPrefix (r + 1)) ∧
        ((x = e.take r ∧ y = e.drop 1) ∨ (x = e.drop 1 ∧ y = e.take r)) := by
  rw [(rauzySmallCircuit_def q r).2.2]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2⟩, fun ⟨⟨p, hpq, he⟩, h2⟩ ↦ ⟨⟨?_, p, hpq, he⟩, h2⟩⟩
  have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
  rw [he, length_periodicPrefix hp_ne]
/-- At `q = []`, `E(rauzySmallCircuit [] r) = ∅`. -/
theorem edgeSet_rauzySmallCircuit_nil (r : ℕ) : E(rauzySmallCircuit ([] : List α) r) = ∅ := by
  rw [(rauzySmallCircuit_def [] r).2.1]
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hl, p, hp, rfl⟩; rw [hp.perm.eq_nil, periodicPrefix_nil] at hl; simp at hl
/-- Cyclic conjugates define the same canonical small circuit `C(p, r) = C(q, r)`. -/
theorem rauzySmallCircuit_congr_isRotated {p q : List α} (h : p ~r q) (r : ℕ) :
    rauzySmallCircuit p r = rauzySmallCircuit q r := by
  have heq : ∀ s, s ~r p ↔ s ~r q := fun s ↦ ⟨fun hsp ↦ hsp.trans h, fun hsq ↦ hsq.trans h.symm⟩
  refine Graph.ext (Set.ext fun v ↦ ?_) (fun e x y ↦ ?_)
  · rw [(rauzySmallCircuit_def p r).1, (rauzySmallCircuit_def q r).1]; simp_rw [heq]
  · rw [(rauzySmallCircuit_def p r).2.2, (rauzySmallCircuit_def q r).2.2]; simp_rw [heq]
/-- Every edge of `rauzySmallCircuit q r` has length `r + 1`. -/
theorem length_eq_of_mem_edgeSet_rauzySmallCircuit {q : List α} {r : ℕ} {e : List α}
    (he : e ∈ E(rauzySmallCircuit q r)) : e.length = r + 1 :=
  ((rauzySmallCircuit_def q r).2.1 ▸ he).1
/-- Subgraph criterion `rauzySmallCircuit q r ≤ w.rauzyGraph r` for nonempty `q`. -/
theorem rauzySmallCircuit_le_rauzyGraph_iff {w q : List α} (hq : q ≠ []) {r : ℕ} :
    rauzySmallCircuit q r ≤ w.rauzyGraph r ↔
      ∀ p : List α, p ~r q → p.periodicPrefix (r + 1) <:+: w := by
  refine ⟨fun hle p hpq ↦ (mem_edgeSet_rauzyGraph.mp (hle.edgeSet_mono
    ((mem_edgeSet_rauzySmallCircuit_iff hq).mpr ⟨p, hpq, rfl⟩))).1, fun hsub ↦ ⟨?_, ?_⟩⟩
  · intro v hv; rw [mem_vertexSet_rauzySmallCircuit_iff hq] at hv; obtain ⟨p, hpq, rfl⟩ := hv
    have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
    exact mem_vertexSet_rauzyGraph.mpr ⟨(periodicPrefix_isPrefix_of_le p
      (Nat.le_succ r)).isInfix.trans (hsub p hpq), length_periodicPrefix hp_ne r⟩
  · intro e x y hlink; rw [rauzySmallCircuit_isLink_iff hq] at hlink
    obtain ⟨⟨p, hpq, rfl⟩, hxy⟩ := hlink
    have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
    exact rauzyGraph_isLink.mpr ⟨hsub p hpq, length_periodicPrefix hp_ne (r + 1), hxy⟩

private lemma inj_rotate_periodicPrefix {q : List α} (hq : q.IsPrimitive) {m : ℕ}
    (hm : q.length ≤ m) :
    Function.Injective (fun d : Fin q.length ↦ (q.rotate d.1).periodicPrefix m) :=
  fun d₁ d₂ heq ↦ by
    have hrot := periodicPrefix_injOn_isRotated (IsRotated.forall q d₁.1)
      (IsRotated.forall q d₂.1) hm heq
    have hnod := List.nodup_iff_injective_getElem.mp hq.nodup_map_range_rotate
    exact Fin.ext (congrArg (@Fin.val ((List.range q.length).map q.rotate).length)
      (@hnod ⟨d₁.1, by simp [d₁.2]⟩ ⟨d₂.1, by simp [d₂.2]⟩ (by simpa using hrot)))
private lemma range_rotate_periodicPrefix {q : List α} (hq : q ≠ []) (m : ℕ) :
    {x : List α | ∃ p : List α, p ~r q ∧ x = p.periodicPrefix m} =
      Set.range (fun d : Fin q.length ↦ (q.rotate d.1).periodicPrefix m) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨p, hpq, hx⟩ ↦ ?_, fun ⟨d, hx⟩ ↦ ⟨q.rotate d.1, IsRotated.forall q d.1, hx.symm⟩⟩
  obtain ⟨d, hd⟩ := hpq.symm
  exact ⟨⟨d % q.length, Nat.mod_lt d (length_pos_of_ne_nil hq)⟩, by rw [rotate_mod, hd, hx]⟩
/-- For primitive `q` with `q.length ≤ r`, `V(rauzySmallCircuit q r).ncard = q.length`. -/
theorem ncard_vertexSet_rauzySmallCircuit {q : List α} (hq : q.IsPrimitive) {r : ℕ}
    (hr : q.length ≤ r) : V(rauzySmallCircuit q r).ncard = q.length := by
  rw [(Set.ext fun _ ↦ mem_vertexSet_rauzySmallCircuit_iff hq.ne_nil).trans
    (range_rotate_periodicPrefix hq.ne_nil r),
    Set.ncard_range_of_injective (inj_rotate_periodicPrefix hq hr), Nat.card_fin]
/-- For primitive `q` with `q.length ≤ r`, `E(rauzySmallCircuit q r).ncard = q.length`. -/
theorem ncard_edgeSet_rauzySmallCircuit {q : List α} (hq : q.IsPrimitive) {r : ℕ}
    (hr : q.length ≤ r) : E(rauzySmallCircuit q r).ncard = q.length := by
  rw [(Set.ext fun _ ↦ mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).trans
    (range_rotate_periodicPrefix hq.ne_nil (r + 1)),
    Set.ncard_range_of_injective (inj_rotate_periodicPrefix hq (hr.trans (Nat.le_succ r))),
    Nat.card_fin]
/-- Uniqueness criterion for canonical small circuits. -/
theorem rauzySmallCircuit_eq_iff {p q : List α} (hp : p.IsPrimitive) (hq : q.IsPrimitive)
    {r₁ r₂ : ℕ} (hr₁ : p.length ≤ r₁) (hr₂ : q.length ≤ r₂) :
    rauzySmallCircuit p r₁ = rauzySmallCircuit q r₂ ↔ p ~r q ∧ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hpq, hr⟩ ↦ hr ▸ rauzySmallCircuit_congr_isRotated hpq r₁⟩
  have he2 : p.periodicPrefix (r₁ + 1) ∈ E(rauzySmallCircuit q r₂) :=
    heq ▸ (mem_edgeSet_rauzySmallCircuit_iff hp.ne_nil).mpr ⟨p, IsRotated.refl p, rfl⟩
  obtain rfl : r₁ = r₂ := by
    have := length_periodicPrefix hp.ne_nil (r₁ + 1)
    have := length_eq_of_mem_edgeSet_rauzySmallCircuit he2; omega
  have hlen_eq : p.length = q.length := by
    rw [← ncard_vertexSet_rauzySmallCircuit hp hr₁, ← ncard_vertexSet_rauzySmallCircuit hq hr₂, heq]
  have hv2 : p.periodicPrefix r₁ ∈ V(rauzySmallCircuit q r₁) :=
    heq ▸ (mem_vertexSet_rauzySmallCircuit_iff hp.ne_nil).mpr ⟨p, IsRotated.refl p, rfl⟩
  rw [mem_vertexSet_rauzySmallCircuit_iff hq.ne_nil] at hv2; obtain ⟨q', hq'q, hv_eq⟩ := hv2
  have hlen_q' : q'.length = p.length := hq'q.perm.length_eq.trans hlen_eq.symm
  have h1 := periodicPrefix_isPrefix_of_le p hr₁
  have h2 := periodicPrefix_isPrefix_of_le q' (hlen_q' ▸ hr₁)
  rw [← Nat.one_mul p.length, periodicPrefix_mul_length p 1, wordPow_one, hv_eq,
    prefix_iff_eq_take] at h1
  rw [← Nat.one_mul q'.length, periodicPrefix_mul_length q' 1, wordPow_one,
    prefix_iff_eq_take, hlen_q'] at h2
  exact ⟨(h1.trans h2.symm) ▸ hq'q, rfl⟩
end CanonicalSmallCircuits

/-! ### 3. Lyndon–Schützenberger Classification of Small Circuits -/

section SmallCircuitClassification
variable {α : Type*}

/-- Sufficient condition for `rauzySmallCircuit q r` to be a small circuit in `w.rauzyGraph r`. -/
theorem isRauzySmallCircuit_rauzySmallCircuit {w q : List α} (hq : q.IsPrimitive) {r : ℕ}
    (hr : q.length ≤ r) (hsub : ∀ p : List α, p ~r q → p.periodicPrefix (r + 1) <:+: w) :
    IsRauzySmallCircuit w r (rauzySmallCircuit q r) := by
  refine isRauzySmallCircuit_iff_exists_fin.mpr
    ⟨q.length, fun k ↦ (q.rotate k.1).periodicPrefix r,
      fun k ↦ (q.rotate k.1).periodicPrefix (r + 1), hq.length_pos, hr,
      inj_rotate_periodicPrefix hq hr, inj_rotate_periodicPrefix hq (hr.trans (Nat.le_succ r)),
      fun k ↦ ?_, (Set.ext fun _ ↦ mem_vertexSet_rauzySmallCircuit_iff hq.ne_nil).trans
        (range_rotate_periodicPrefix hq.ne_nil r),
      (Set.ext fun _ ↦ mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).trans
        (range_rotate_periodicPrefix hq.ne_nil (r + 1)),
      (rauzySmallCircuit_le_rauzyGraph_iff hq.ne_nil).mpr hsub⟩
  have hqk : q.rotate k.1 ≠ [] := by simpa [rotate_eq_nil_iff] using hq.ne_nil
  have htake := take_periodicPrefix_succ hqk r
  have hdrop : ((q.rotate k.1).periodicPrefix (r + 1)).drop 1 =
      (q.rotate ((k.1 + 1) % q.length)).periodicPrefix r := by
    rw [drop_periodicPrefix_succ hqk r, rotate_rotate, rotate_mod]
  exact ⟨rauzyGraph_isLink.mpr ⟨hsub _ (IsRotated.forall q k.1),
    length_periodicPrefix hqk (r + 1), Or.inl ⟨htake.symm, hdrop.symm⟩⟩, htake, hdrop⟩
/-- Exact small-circuit membership criterion for `rauzySmallCircuit q r`. -/
theorem isRauzySmallCircuit_rauzySmallCircuit_iff {w q : List α} (hq : q.IsPrimitive) {r : ℕ}
    (hr : q.length ≤ r) : IsRauzySmallCircuit w r (rauzySmallCircuit q r) ↔
      ∀ p : List α, p ~r q → p.periodicPrefix (r + 1) <:+: w :=
  ⟨fun hC ↦ (rauzySmallCircuit_le_rauzyGraph_iff hq.ne_nil).mp hC.isRauzyDirectedCircuit.le,
    isRauzySmallCircuit_rauzySmallCircuit hq hr⟩

private lemma periodicPrefix_of_wordPow_append {u q a b : List α} {k r : ℕ}
    (hq_eq : q = a ++ b) (hq_pos : 0 < q.length)
    (hu_eq : u = q.wordPow k ++ a) (hu_len : u.length = r) : u = q.periodicPrefix r := by
  have hlen_ab : a.length + b.length = q.length := by rw [← List.length_append, ← hq_eq]
  have hlen_u : k * q.length + a.length = r := by
    have := congrArg List.length hu_eq; rw [List.length_append, length_wordPow, hu_len] at this
    exact this.symm
  by_cases hlt : a.length < q.length
  · rw [periodicPrefix_def, show r / q.length = k by
        rw [← hlen_u, Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt hlt,
          Nat.zero_add],
      show r % q.length = a.length by
        rw [← hlen_u, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt], hu_eq]
    congr 1; conv_rhs => rw [hq_eq]
    exact List.take_left.symm
  · obtain rfl : b = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.append_nil] at hq_eq
    rw [show r = (k + 1) * q.length by rw [Nat.succ_mul]; omega, periodicPrefix_mul_length,
      wordPow_succ', hu_eq, hq_eq]

private lemma drop_periodicPrefix {p : List α} (hp : p ≠ []) (m t : ℕ) :
    (p.periodicPrefix (m + t)).drop t = (p.rotate t).periodicPrefix m := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    have hp1 : p.rotate 1 ≠ [] := by simpa [rotate_eq_nil_iff] using hp
    rw [show m + (t + 1) = (m + t) + 1 by omega, Nat.add_comm t 1, ← List.drop_drop,
      drop_periodicPrefix_succ hp (m + t), ih hp1, rotate_rotate, Nat.add_comm 1 t]

/-- Every small circuit `C` in `w.rauzyGraph r` arises from a primitive word `q` with
`q.length ≤ r`, unique up to cyclic conjugacy `~r`, as `C = rauzySmallCircuit q r`. -/
theorem existsUnique_isRauzySmallCircuit_param {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) :
    ∃ q : List α, q.IsPrimitive ∧ q.length ≤ r ∧ C = rauzySmallCircuit q r ∧
      (∀ p : List α, p.IsPrimitive → p.length ≤ r → C = rauzySmallCircuit p r → p ~r q) := by
  obtain ⟨l, v, e, hl_pos, hl_le, hv_inj, _, hstep, _, hEC, _⟩ :=
    isRauzySmallCircuit_iff_exists_fin.mp hC
  have hr_pos : 1 ≤ r := hl_pos.trans hl_le
  have he_mem : ∀ k : Fin l, e k <:+: w ∧ (e k).length = r + 1 := fun k ↦
    mem_edgeSet_rauzyGraph.mp (hstep k).1.edge_mem
  set u := v ⟨0, hl_pos⟩
  have hu_len : u.length = r := (mem_vertexSet_rauzyGraph.mp (hstep ⟨0, hl_pos⟩).1.left_mem).2
  let stepWord : List α := List.ofFn fun k : Fin l ↦
    (e k).getLast (List.ne_nil_of_length_pos (by rw [(he_mem k).2]; omega))
  have hstep_len : stepWord.length = l := by simp [stepWord]
  have he_decomp : ∀ k : Fin l, e k = v k ++ [stepWord[k.1]'(by rw [hstep_len]; exact k.2)] :=
    fun k ↦ by
      have hdrop_r : (e k).drop r = [stepWord[k.1]'(by rw [hstep_len]; exact k.2)] := by
        refine List.ext_getElem (by simp [(he_mem k).2]) fun j hj _ ↦ ?_
        obtain rfl : j = 0 := by simp [(he_mem k).2] at hj; omega
        simp [stepWord, List.getLast_eq_getElem, (he_mem k).2]
      rw [← (hstep k).2.1, ← hdrop_r, List.take_append_drop]
  have hvert : ∀ t (ht : t ≤ l),
      v ⟨t % l, Nat.mod_lt _ hl_pos⟩ = (u ++ stepWord.take t).drop t := by
    intro t ht; induction t with
    | zero => simp [u]
    | succ t ih =>
      have ht_lt : t < l := by omega
      let k : Fin l := ⟨t, ht_lt⟩
      have hvk : v k = (u ++ stepWord.take t).drop t :=
        (congrArg v (Fin.ext (Nat.mod_eq_of_lt ht_lt))).symm.trans (ih (by omega))
      have hlen_ut : (u ++ stepWord.take t).length = r + t := by
        simp [hu_len, List.length_take, hstep_len, ht_lt.le]
      rw [← (hstep k).2.2, he_decomp k, hvk,
        List.drop_append_of_le_length (by rw [List.length_drop, hlen_ut]; omega), List.drop_drop,
        ← List.drop_append_of_le_length (by rw [hlen_ut]; omega), List.append_assoc,
        ← List.take_succ_eq_append_getElem]
  have hu_end : u = u.drop l ++ stepWord := by
    have hl_eq := hvert l le_rfl
    rw [show v ⟨l % l, Nat.mod_lt _ hl_pos⟩ = u from congrArg v (Fin.ext (Nat.mod_self l)),
      List.take_of_length_le hstep_len.le,
      List.drop_append_of_le_length (by rw [hu_len]; exact hl_le)] at hl_eq; exact hl_eq
  let q := u.take l; have hq_len : q.length = l := by simp [q, hu_len, hl_le]
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcomm : q ++ u = u ++ stepWord := by
    calc q ++ u = q ++ (u.drop l ++ stepWord) := by rw [← hu_end]
      _ = u ++ stepWord := by rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨a, b, _, k, hq_eq, hu_eq, _⟩ := eq_append_of_append_eq_append hcomm hq_ne hu_ne
  have hu_per : u = q.periodicPrefix r :=
    periodicPrefix_of_wordPow_append hq_eq (by omega) (hq_eq ▸ hu_eq) hu_len
  have hbig_per : u ++ stepWord = q.periodicPrefix (r + l) := by
    rw [← hcomm, hu_per, periodicPrefix_def, periodicPrefix_def, ← hq_len,
      Nat.add_div_right r (length_pos_of_ne_nil hq_ne), Nat.add_mod_right, wordPow_succ,
      List.append_assoc]
  have he_rot : ∀ m : Fin l, e m = (q.rotate m.1).periodicPrefix (r + 1) := fun m ↦ by
    have hvm : v m = (u ++ stepWord.take m.1).drop m.1 :=
      (congrArg v (Fin.ext (Nat.mod_eq_of_lt m.2))).symm.trans (hvert m.1 m.2.le)
    have hlen_m : (u ++ stepWord.take m.1).length = r + m.1 := by
      simp [hu_len, List.length_take, hstep_len]
    have hem : e m = (u ++ stepWord.take (m.1 + 1)).drop m.1 := by
      rw [he_decomp m, hvm, ← List.drop_append_of_le_length (by rw [hlen_m]; omega),
        List.append_assoc, ← List.take_succ_eq_append_getElem]
    rw [hem, show u ++ stepWord.take (m.1 + 1) = (u ++ stepWord).take (r + 1 + m.1) by
      rw [show r + 1 + m.1 = u.length + (m.1 + 1) by omega, List.take_append]; simp,
      hbig_per, take_periodicPrefix hq_ne (by omega), drop_periodicPrefix hq_ne]
  have hv_rot : ∀ m : Fin l, v m = (q.rotate m.1).periodicPrefix r := fun m ↦ by
    have hqm : q.rotate m.1 ≠ [] := by simpa [rotate_eq_nil_iff] using hq_ne
    rw [← (hstep m).2.1, he_rot m, take_periodicPrefix_succ hqm r]
  have hq_prim : q.IsPrimitive := isPrimitive_iff.mpr ⟨hq_ne, fun d hd0 hdl hrot ↦ by
    rw [hq_len] at hdl
    have hveq : v ⟨d, hdl⟩ = v ⟨0, hl_pos⟩ := by rw [hv_rot ⟨d, hdl⟩, hrot, ← hu_per]
    exact absurd (congrArg Fin.val (hv_inj hveq)) (by dsimp; omega)⟩
  have hsub : ∀ p : List α, p ~r q → p.periodicPrefix (r + 1) <:+: w := fun p hpq ↦ by
    obtain ⟨d, hd⟩ := hpq.symm; let m : Fin l := ⟨d % l, Nat.mod_lt d hl_pos⟩
    exact (show e m = p.periodicPrefix (r + 1) from
      (he_rot m).trans (by dsimp [m]; rw [← hq_len, rotate_mod, hd])) ▸ (he_mem m).1
  have hC_q := isRauzySmallCircuit_rauzySmallCircuit hq_prim (hq_len ▸ hl_le) hsub
  have hE_eq : E(C) = E(rauzySmallCircuit q r) := by
    rw [hEC]; ext x; simp only [Set.mem_range, mem_edgeSet_rauzySmallCircuit_iff hq_ne]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨q.rotate m.1, IsRotated.forall q m.1, hm ▸ he_rot m⟩, ?_⟩
    rintro ⟨p, hpq, rfl⟩; obtain ⟨d, hd⟩ := hpq.symm
    exact ⟨⟨d % l, Nat.mod_lt d hl_pos⟩,
      (he_rot ⟨d % l, Nat.mod_lt d hl_pos⟩).trans (by dsimp; rw [← hq_len, rotate_mod, hd])⟩
  have hC_eq := hC.isRauzyDirectedCircuit.ext_edgeSet hC_q.isRauzyDirectedCircuit hE_eq
  exact ⟨q, hq_prim, hq_len ▸ hl_le, hC_eq, fun p hp hpr heq ↦
    ((rauzySmallCircuit_eq_iff hp hq_prim hpr (hq_len ▸ hl_le)).mp (heq.symm.trans hC_eq)).1⟩
/-- Complete characterization of small circuits in `w.rauzyGraph r`. -/
theorem isRauzySmallCircuit_iff_exists_rauzySmallCircuit {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} : IsRauzySmallCircuit w r C ↔
      ∃ q : List α, q.IsPrimitive ∧ q.length ≤ r ∧
        (∀ p : List α, p ~r q → p.periodicPrefix (r + 1) <:+: w) ∧
        C = rauzySmallCircuit q r := by
  refine ⟨fun hC ↦ ?_,
    fun ⟨q, hq, hqr, hsub, hC⟩ ↦ hC ▸ isRauzySmallCircuit_rauzySmallCircuit hq hqr hsub⟩
  obtain ⟨q, hq, hqr, rfl, _⟩ := existsUnique_isRauzySmallCircuit_param hC
  exact ⟨q, hq, hqr, (isRauzySmallCircuit_rauzySmallCircuit_iff hq hqr).mp hC, rfl⟩
private lemma periodicPrefix_set_eq_ratPow_set {q : List α} (hq : q ≠ []) (m : ℕ) :
    {x : List α | ∃ p : List α, p ~r q ∧ x = p.periodicPrefix m} =
      {x : List α | ∃ p : List α, p ~r q ∧ x = p.ratPow ((m : ℚ) / p.length)} := by
  ext x; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨p, hpq, rfl⟩ <;>
    have hp_ne : p ≠ [] := fun hnil ↦ hq (hnil ▸ hpq).symm.perm.eq_nil
  · exact ⟨p, hpq, (ratPow_div_length hp_ne m).symm⟩
  · exact ⟨p, hpq, ratPow_div_length hp_ne m⟩
/-- Rational-power classification of small circuits on `w.rauzyGraph r`. -/
theorem small_circuit_classification {w : List α} {r : ℕ} {C : Graph (List α) (List α)}
    (hC : IsRauzySmallCircuit w r C) :
    ∃ q : List α, q.IsPrimitive ∧ q.length ≤ r ∧ C = rauzySmallCircuit q r ∧
      V(C) = {v : List α | ∃ p : List α, p ~r q ∧ v = p.ratPow ((r : ℚ) / p.length)} ∧
      E(C) = {e : List α | ∃ p : List α, p ~r q ∧ e = p.ratPow (((r + 1 : ℕ) : ℚ) / p.length)} ∧
      (∀ q' : List α, q'.IsPrimitive ∧ q'.length ≤ r ∧
        V(C) = {v : List α | ∃ p : List α, p ~r q' ∧ v = p.ratPow ((r : ℚ) / p.length)} ∧
        E(C) = {e : List α | ∃ p : List α, p ~r q' ∧
          e = p.ratPow (((r + 1 : ℕ) : ℚ) / p.length)} → q' ~r q) := by
  obtain ⟨q, hq, hqr, hCeq, huniq⟩ := existsUnique_isRauzySmallCircuit_param hC
  have hV_set : ∀ s : List α, s ≠ [] → V(rauzySmallCircuit s r) =
      {v : List α | ∃ p : List α, p ~r s ∧ v = p.ratPow ((r : ℚ) / p.length)} := fun s hs ↦
    (Set.ext fun _ ↦ mem_vertexSet_rauzySmallCircuit_iff hs).trans
      (periodicPrefix_set_eq_ratPow_set hs r)
  have hE_set : ∀ s : List α, s ≠ [] → E(rauzySmallCircuit s r) =
      {e : List α | ∃ p : List α, p ~r s ∧ e = p.ratPow (((r + 1 : ℕ) : ℚ) / p.length)} :=
    fun s hs ↦ (Set.ext fun _ ↦ mem_edgeSet_rauzySmallCircuit_iff hs).trans
      (periodicPrefix_set_eq_ratPow_set hs (r + 1))
  refine ⟨q, hq, hqr, hCeq, hCeq ▸ hV_set q hq.ne_nil, hCeq ▸ hE_set q hq.ne_nil, ?_⟩
  rintro q' ⟨hq', hq'r, _, hE'⟩
  have hE_eq : E(C) = E(rauzySmallCircuit q' r) := hE'.trans (hE_set q' hq'.ne_nil).symm
  have hC' := isRauzySmallCircuit_rauzySmallCircuit hq' hq'r fun p hpq' ↦
    (mem_edgeSet_rauzyGraph.mp (hC.isRauzyDirectedCircuit.le.edgeSet_mono
      (hE_eq ▸ (mem_edgeSet_rauzySmallCircuit_iff hq'.ne_nil).mpr ⟨p, hpq', rfl⟩))).1
  exact huniq q' hq' hq'r (hC.isRauzyDirectedCircuit.ext_edgeSet hC'.isRauzyDirectedCircuit hE_eq)
end SmallCircuitClassification
end Papers.arxiv_2204_10204
