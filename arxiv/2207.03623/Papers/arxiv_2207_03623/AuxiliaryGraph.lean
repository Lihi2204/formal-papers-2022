module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.Preliminaries
public import Papers.arxiv_2207_03623.Defs

/-!
# Auxiliary Graphs $L_n^H(G)$ and $L_n(G)$

This module formalizes (under standard Lean axioms) the auxiliary simple graphs `L_n^H(G)` and
Harary--Nash-Williams auxiliary graphs `L_n(G)` used to relate closed Euler dynamic `H`-trails
in an `H`-colored multigraph `G` to Hamiltonian cycles and factorizations:

1. **Vertex carriers (`L2Vert`, `edgeEndsPair`, `LnVert`)**: endpoint-edge pairs `f(u, e)` for
   `L_2^H(G)` and `L_2(G)`, canonical endpoint pair choice `edgeEndsPair`, cardinality
   `Nat.card (L2Vert G) = 2 * Nat.card E(G)`, and subdivision vertices `LnVert G n` of size
   `n * Nat.card E(G)` for `n ≥ 2`.
2. **Colored auxiliary graphs (`L2H`, `LnH`)**: definitions, adjacency characterizations,
   `LnH G H c 2 ≃g L2H G H c`, and exact degree-2 neighborhoods `{prevVert, nextVert}` of
   intermediate subdivision vertices when `G` is loopless.
3. **Joint matching (`jointMatching`) and edge decomposition**: the perfect matching `M_J` of
   `L2H G H c`, the transition graph embedding `transitionGraphEmb`, and the partition of
   `(L2H G H c).edgeSet` into transition-graph edges, parallel cross-edges, and `jointMatching`.
4. **Harary--Nash-Williams graphs (`L2Graph`, `LnGraph`)**: definitions, `LnGraph G 2 ≃g L2Graph G`,
   degree-2 intermediate neighborhoods, and the isomorphism `LnGraph G n ≃g LnH G H c n` when `G`
   is simple and `H = Graph.bouquet () Set.univ`.

## Main declarations

* `L2Vert`, `edgeEndsPair`, `l2VertEquivProdBool`, `card_l2Vert`, `LnVert`, `card_lnVert`: vertex
  sets of the auxiliary graphs and their cardinalities.
* `L2H`, `LnH`, `lnH_two_iso`, `prevVert`, `nextVert`, `lnH_neighborSet_inr`,
  `ncard_neighborSet_inr_eq_two`: the auxiliary simple graphs `L_2^H(G)` and `L_n^H(G)`.
* `jointMatching`, `jointMatching_isPerfectMatching`, `transitionGraphEmb`,
  `mem_jointMatching_edgeSet_not_in_transitionGraph`, `transitionEdgeSet`, `parallelCrossEdgeSet`,
  `l2H_edgeSet_eq_union`: the joint matching `M_J`, transition embeddings, and edge partition.
* `L2Graph`, `LnGraph`, `lnGraph_two_iso`, `lnGraph_neighborSet_inr`,
  `ncard_lnGraph_neighborSet_inr_eq_two`, `lnGraph_iso_lnH_of_simple`: Harary--Nash-Williams
  auxiliary graphs `L_2(G)` and `L_n(G)` and their specialization from `L_n^H(G)`.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`):

* Section 1 (line 54): `L2Vert`, `LnVert`, `L2Graph`, `LnGraph`, `lnGraph_two_iso`,
  `lnGraph_neighborSet_inr`.
* Section 3 (lines 244--259): `L2H`, `LnH`, `lnH_two_iso`, `lnH_neighborSet_inr`, `jointMatching`,
  `jointMatching_isPerfectMatching`, `transitionGraphEmb`, `l2H_edgeSet_eq_union`,
  `l2H_isCompleteBetween_parallel`, `lnGraph_iso_lnH_of_simple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph

variable {α β γ δ : Type*}

/-! ### Vertex Carriers and Cardinalities -/

section Vertices

/-- A vertex `f(u, e)` of `L₂^H(G)` or `L₂(G)`, consisting of an edge `e` of `G` and an
endpoint `u` incident with `e`. -/
@[ext]
structure L2Vert (G : Graph α β) where
  /-- The incident endpoint `u` of `f(u, e)`. -/
  fst : α
  /-- The edge `e` of `G` in `f(u, e)`. -/
  edge : β
  /-- Witness that `e` is incident with `u` in `G`. -/
  inc : G.Inc edge fst

namespace L2Vert

/-- The underlying edge of `v : L2Vert G` belongs to `E(G)`. -/
theorem edge_mem {G : Graph α β} (v : L2Vert G) : v.edge ∈ E(G) :=
  v.inc.edge_mem

/-- The endpoint `v.fst` of `v : L2Vert G` belongs to `V(G)`. -/
theorem fst_mem {G : Graph α β} (v : L2Vert G) : v.fst ∈ V(G) :=
  v.inc.vertex_mem

end L2Vert

/-- A fixed ordered choice of the two endpoints `(x, y)` of an edge `e : E(G)`. -/
noncomputable def edgeEndsPair (G : Graph α β) (e : E(G)) : α × α :=
  ((G.exists_isLink_of_mem_edgeSet e.2).choose,
    (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose)

/-- The canonical endpoint pair `edgeEndsPair G e` is linked by `e.1` in `G`. -/
theorem edgeEndsPair_isLink (G : Graph α β) (e : E(G)) :
    G.IsLink e.1 (edgeEndsPair G e).1 (edgeEndsPair G e).2 :=
  (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec

/-- In a loopless multigraph, the two endpoints of `edgeEndsPair G e` are distinct. -/
theorem edgeEndsPair_ne (G : Graph α β) [G.Loopless] (e : E(G)) :
    (edgeEndsPair G e).1 ≠ (edgeEndsPair G e).2 :=
  (edgeEndsPair_isLink G e).ne

/-- Every vertex `v : L2Vert G` has `v.fst` equal to one of the two entries of
`edgeEndsPair G ⟨v.edge, v.edge_mem⟩`. -/
theorem edgeEndsPair_eq_or_eq {G : Graph α β} (v : L2Vert G) :
    v.fst = (edgeEndsPair G ⟨v.edge, v.edge_mem⟩).1 ∨
      v.fst = (edgeEndsPair G ⟨v.edge, v.edge_mem⟩).2 :=
  v.inc.eq_or_eq_of_isLink (edgeEndsPair_isLink G ⟨v.edge, v.edge_mem⟩)

/-- For a loopless multigraph `G`, `L2Vert G` is equivalent to `E(G) × Bool`, mapping the two
ordered endpoints of `edgeEndsPair G e` to `(e, false)` and `(e, true)`. -/
noncomputable def l2VertEquivProdBool (G : Graph α β) [G.Loopless] :
    L2Vert G ≃ E(G) × Bool where
  toFun v :=
    (⟨v.edge, v.edge_mem⟩, by
      classical
      exact if v.fst = (edgeEndsPair G ⟨v.edge, v.edge_mem⟩).1 then false else true)
  invFun p :=
    if p.2 then ⟨(edgeEndsPair G p.1).2, p.1.1, (edgeEndsPair_isLink G p.1).inc_right⟩
    else ⟨(edgeEndsPair G p.1).1, p.1.1, (edgeEndsPair_isLink G p.1).inc_left⟩
  left_inv v := by
    classical
    dsimp only
    by_cases h1 : v.fst = (edgeEndsPair G ⟨v.edge, v.edge_mem⟩).1
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
      exact L2Vert.ext h1.symm rfl
    · simp only [h1, ↓reduceIte]
      exact L2Vert.ext ((edgeEndsPair_eq_or_eq v).resolve_left h1).symm rfl
  right_inv p := by
    classical
    rcases p with ⟨e, b⟩
    cases b with
    | false => simp
    | true =>
      have hne : (edgeEndsPair G e).2 ≠ (edgeEndsPair G e).1 := (edgeEndsPair_ne G e).symm
      simp [hne]

/-- The first component of `l2VertEquivProdBool G v` is `⟨v.edge, v.edge_mem⟩`. -/
@[simp]
theorem l2VertEquivProdBool_fst (G : Graph α β) [G.Loopless] (v : L2Vert G) :
    (l2VertEquivProdBool G v).1 = ⟨v.edge, v.edge_mem⟩ := rfl

/-- Backward application of `l2VertEquivProdBool` on `(e, false)`. -/
@[simp]
theorem l2VertEquivProdBool_symm_false (G : Graph α β) [G.Loopless] (e : E(G)) :
    (l2VertEquivProdBool G).symm (e, false) =
      ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩ := rfl

/-- Backward application of `l2VertEquivProdBool` on `(e, true)`. -/
@[simp]
theorem l2VertEquivProdBool_symm_true (G : Graph α β) [G.Loopless] (e : E(G)) :
    (l2VertEquivProdBool G).symm (e, true) =
      ⟨(edgeEndsPair G e).2, e.1, (edgeEndsPair_isLink G e).inc_right⟩ := rfl

instance instFiniteL2Vert (G : Graph α β) [G.Loopless] [Finite E(G)] : Finite (L2Vert G) :=
  Finite.of_equiv (E(G) × Bool) (l2VertEquivProdBool G).symm

noncomputable instance instFintypeL2Vert (G : Graph α β) [G.Loopless] [Fintype E(G)] :
    Fintype (L2Vert G) :=
  Fintype.ofEquiv (E(G) × Bool) (l2VertEquivProdBool G).symm

/-- For a loopless multigraph `G`, `L2Vert G` has cardinality `2 * Nat.card E(G)`. -/
theorem card_l2Vert (G : Graph α β) [G.Loopless] :
    Nat.card (L2Vert G) = 2 * Nat.card E(G) := by
  rw [Nat.card_congr (l2VertEquivProdBool G), Nat.card_prod]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [hbool, mul_comm]

/-- Vertex set of `L_n^H(G)` and `L_n(G)`: `L2Vert G` together with `n - 2` intermediate
subdivision vertices for each edge `e : E(G)`. -/
abbrev LnVert (G : Graph α β) (n : ℕ) : Type _ :=
  L2Vert G ⊕ (E(G) × Fin (n - 2))

/-- For a loopless multigraph `G` with finitely many edges and `n ≥ 2`, `LnVert G n` has
cardinality `n * Nat.card E(G)`. -/
theorem card_lnVert (G : Graph α β) [G.Loopless] [Finite E(G)] {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (LnVert G n) = n * Nat.card E(G) := by
  rw [Nat.card_sum, card_l2Vert, Nat.card_prod, Nat.card_fin]
  have hsub : 2 + (n - 2) = n := by omega
  calc
    2 * Nat.card E(G) + Nat.card E(G) * (n - 2)
      = Nat.card E(G) * 2 + Nat.card E(G) * (n - 2) := by rw [mul_comm 2]
    _ = Nat.card E(G) * (2 + (n - 2)) := by rw [Nat.mul_add]
    _ = n * Nat.card E(G) := by rw [hsub, mul_comm]

/-- Canonical equivalence `LnVert G 2 ≃ L2Vert G` (as `Fin (2 - 2)` is empty). -/
def lnVertTwoEquiv (G : Graph α β) : LnVert G 2 ≃ L2Vert G where
  toFun
    | .inl u => u
    | .inr (_, i) => Fin.elim0 i
  invFun u := .inl u
  left_inv
    | .inl _ => rfl
    | .inr (_, i) => Fin.elim0 i
  right_inv _ := rfl

/-- Evaluation of `lnVertTwoEquiv` on `.inl u`. -/
@[simp]
theorem lnVertTwoEquiv_inl (G : Graph α β) (u : L2Vert G) :
    lnVertTwoEquiv G (.inl u) = u := rfl

/-- Evaluation of `(lnVertTwoEquiv G).symm` on `u`. -/
@[simp]
theorem lnVertTwoEquiv_symm_apply (G : Graph α β) (u : L2Vert G) :
    (lnVertTwoEquiv G).symm u = .inl u := rfl

end Vertices

/-! ### Auxiliary Simple Graphs `L₂^H(G)` and `L_n^H(G)` -/

section L2HAndLnH

private theorem isLink_both_of_parallel_of_fst_ne {G : Graph α β} {u v : L2Vert G}
    (hne : u.fst ≠ v.fst) (hpar : Parallel G u.edge v.edge) :
    G.IsLink u.edge u.fst v.fst ∧ G.IsLink v.edge u.fst v.fst := by
  obtain ⟨x, y, hu, hv⟩ := (parallel_def G u.edge v.edge).mp hpar
  rcases u.inc.eq_or_eq_of_isLink hu with hux | huy <;>
    rcases v.inc.eq_or_eq_of_isLink hv with hvx | hvy
  · exact (hne (hux.trans hvx.symm)).elim
  · exact ⟨hux ▸ hvy ▸ hu, hux ▸ hvy ▸ hv⟩
  · exact ⟨huy ▸ hvx ▸ hu.symm, huy ▸ hvx ▸ hv.symm⟩
  · exact (hne (huy.trans hvy.symm)).elim

/-- The auxiliary simple graph `L₂^H(G)` on `L2Vert G`: two vertices `f(u, e)` and `f(v, g)` are
adjacent iff either `u = v`, `e ≠ g`, and `c(e)` is adjacent to `c(g)` in `H`, or `u ≠ v` and
`e` is parallel to `g` in `G`. -/
def L2H (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : SimpleGraph (L2Vert G) where
  Adj u v :=
    (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
      H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
    (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hfst, hedge, hadj⟩ | ⟨hfst, hpar⟩
    · exact Or.inl ⟨hfst.symm, hedge.symm, hadj.symm⟩
    · exact Or.inr ⟨hfst.symm, hpar.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hedge, _⟩ | ⟨hfst, _⟩
    · exact hedge rfl
    · exact hfst rfl⟩

/-- Unfolding characterization of adjacency in `L2H`. -/
theorem l2H_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u v : L2Vert G) :
    (L2H G H c).Adj u v ↔
      (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
        H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
      (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge) := Iff.rfl

/-- Simp/grind characterization of adjacency in `L2H`. -/
@[simp, grind =]
theorem l2H_adj (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u v : L2Vert G) :
    (L2H G H c).Adj u v ↔
      (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
        H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
      (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge) := Iff.rfl

/-- When `u.fst ≠ v.fst`, `u` and `v` are adjacent in `L2H G H c` iff both `u.edge` and `v.edge`
link `u.fst` and `v.fst` in `G`. -/
theorem l2H_adj_iff_isLink_of_fst_ne {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    {u v : L2Vert G} (hne : u.fst ≠ v.fst) :
    (L2H G H c).Adj u v ↔ G.IsLink u.edge u.fst v.fst ∧ G.IsLink v.edge u.fst v.fst := by
  constructor
  · intro hadj
    rcases (l2H_adj G H c u v).mp hadj with ⟨hfst, _⟩ | ⟨_, hpar⟩
    · exact (hne hfst).elim
    · exact isLink_both_of_parallel_of_fst_ne hne hpar
  · rintro ⟨hu, hv⟩
    exact Or.inr ⟨hne, (parallel_def G u.edge v.edge).mpr ⟨u.fst, v.fst, hu, hv⟩⟩

/-- For distinct vertices `x ≠ y` in `G`, the edge-endpoint copies `{f(x, e) : e ∈ E_{xy}}` and
`{f(y, e) : e ∈ E_{xy}}` form a complete bipartite subgraph of `L2H G H c`. -/
theorem l2H_isCompleteBetween_parallel (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    {x y : α} (hxy : x ≠ y) :
    (L2H G H c).IsCompleteBetween
      {v : L2Vert G | v.fst = x ∧ G.IsLink v.edge x y}
      {v : L2Vert G | v.fst = y ∧ G.IsLink v.edge x y} := by
  intro u hu v hv
  have hne : u.fst ≠ v.fst := by rw [hu.1, hv.1]; exact hxy
  exact (l2H_adj_iff_isLink_of_fst_ne hne).mpr ⟨hu.1 ▸ hv.1 ▸ hu.2, hu.1 ▸ hv.1 ▸ hv.2⟩

/-- The auxiliary simple graph `L_n^H(G)` on `LnVert G n`, obtained from `L₂^H(G)` by subdividing
each matching edge `f(x, e)f(y, e)` into a path with `n - 2` intermediate vertices. -/
noncomputable def LnH (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ) :
    SimpleGraph (LnVert G n) where
  Adj u v := match u, v with
    | .inl u, .inl v =>
        (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
          H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
        (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ (n = 2 ∨ u.edge ≠ v.edge))
    | .inl u, .inr (e, i) =>
        u.edge = e.1 ∧
          ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
            (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
    | .inr (e, i), .inl u =>
        u.edge = e.1 ∧
          ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
            (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
    | .inr (e, i), .inr (g, j) =>
        e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rcases h with ⟨hfst, hedge, hadj⟩ | ⟨hfst, hpar, hn⟩
        · exact Or.inl ⟨hfst.symm, hedge.symm, hadj.symm⟩
        · exact Or.inr ⟨hfst.symm, hpar.symm, hn.imp id Ne.symm⟩
      | inr p => exact h
    | inr p =>
      cases b with
      | inl v => exact h
      | inr q => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u =>
      rcases h with ⟨_, hedge, _⟩ | ⟨hfst, _⟩
      · exact hedge rfl
      · exact hfst rfl
    | inr p =>
      rcases h with ⟨_, hi | hi⟩ <;> omega⟩

/-- Unfolding characterization of adjacency in `LnH`. -/
theorem lnH_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (u v : LnVert G n) :
    (LnH G H c n).Adj u v ↔ match u, v with
      | .inl u, .inl v =>
          (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
            H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
          (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ (n = 2 ∨ u.edge ≠ v.edge))
      | .inl u, .inr (e, i) =>
          u.edge = e.1 ∧
            ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
              (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
      | .inr (e, i), .inl u =>
          u.edge = e.1 ∧
            ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
              (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
      | .inr (e, i), .inr (g, j) =>
          e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := Iff.rfl

/-- Adjacency in `LnH G H c n` between two endpoint-edge vertices `.inl u` and `.inl v`. -/
@[simp]
theorem lnH_adj_inl_inl (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (u v : L2Vert G) :
    (LnH G H c n).Adj (.inl u) (.inl v) ↔
      (u.fst = v.fst ∧ u.edge ≠ v.edge ∧
        H.Adj (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1) ∨
      (u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ (n = 2 ∨ u.edge ≠ v.edge)) := Iff.rfl

/-- Adjacency in `LnH G H c n` between `.inl u` and an intermediate vertex `.inr (e, i)`. -/
@[simp]
theorem lnH_adj_inl_inr (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (u : L2Vert G) (e : E(G)) (i : Fin (n - 2)) :
    (LnH G H c n).Adj (.inl u) (.inr (e, i)) ↔
      u.edge = e.1 ∧
        ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
          (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2)) := Iff.rfl

/-- Adjacency in `LnH G H c n` between an intermediate vertex `.inr (e, i)` and `.inl u`. -/
@[simp]
theorem lnH_adj_inr_inl (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (e : E(G)) (i : Fin (n - 2)) (u : L2Vert G) :
    (LnH G H c n).Adj (.inr (e, i)) (.inl u) ↔
      u.edge = e.1 ∧
        ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
          (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2)) := Iff.rfl

/-- Adjacency in `LnH G H c n` between two intermediate vertices `.inr (e, i)` and `.inr (g, j)`. -/
@[simp]
theorem lnH_adj_inr_inr (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (e : E(G)) (i : Fin (n - 2)) (g : E(G)) (j : Fin (n - 2)) :
    (LnH G H c n).Adj (.inr (e, i)) (.inr (g, j)) ↔
      e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := Iff.rfl

/-- Canonical graph isomorphism `LnH G H c 2 ≃g L2H G H c`. -/
noncomputable def lnH_two_iso (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    LnH G H c 2 ≃g L2H G H c where
  toEquiv := lnVertTwoEquiv G
  map_rel_iff' {a b} := by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        change (L2H G H c).Adj u v ↔ (LnH G H c 2).Adj (.inl u) (.inl v)
        rw [l2H_adj, lnH_adj_inl_inl]
        simp
      | inr p => exact Fin.elim0 p.2
    | inr p => exact Fin.elim0 p.2

/-- Forward application of `lnH_two_iso`. -/
@[simp]
theorem lnH_two_iso_apply (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : L2Vert G) :
    lnH_two_iso G H c (.inl u) = u := rfl

/-- Backward application of `lnH_two_iso`. -/
@[simp]
theorem lnH_two_iso_symm_apply (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : L2Vert G) :
    (lnH_two_iso G H c).symm u = .inl u := rfl

/-- Predecessor vertex along the `n`-subdivision path of `e : E(G)` at `i : Fin (n - 2)`. -/
noncomputable def prevVert (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) : LnVert G n :=
  if i.1 = 0 then
    .inl ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩
  else
    .inr (e, ⟨i.1 - 1, by omega⟩)

/-- Unfolding characterization of `prevVert`. -/
theorem prevVert_def (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    prevVert G n e i =
      if i.1 = 0 then
        .inl ⟨(edgeEndsPair G e).1, e.1, (edgeEndsPair_isLink G e).inc_left⟩
      else
        .inr (e, ⟨i.1 - 1, by omega⟩) := rfl

/-- The successor vertex along the `n`-subdivision path of `e : E(G)` at index `i : Fin (n - 2)`. -/
noncomputable def nextVert (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) : LnVert G n :=
  if hlast : i.1 + 1 = n - 2 then
    .inl ⟨(edgeEndsPair G e).2, e.1, (edgeEndsPair_isLink G e).inc_right⟩
  else
    .inr (e, ⟨i.1 + 1, by omega⟩)

/-- Unfolding characterization of `nextVert`. -/
theorem nextVert_def (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    nextVert G n e i =
      if hlast : i.1 + 1 = n - 2 then
        .inl ⟨(edgeEndsPair G e).2, e.1, (edgeEndsPair_isLink G e).inc_right⟩
      else
        .inr (e, ⟨i.1 + 1, by omega⟩) := rfl

/-- In a loopless multigraph, `prevVert G n e i` and `nextVert G n e i` are distinct. -/
theorem prevVert_ne_nextVert (G : Graph α β) [G.Loopless] (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    prevVert G n e i ≠ nextVert G n e i := by
  rw [prevVert_def, nextVert_def]
  split_ifs with h0 hlast
  · intro heq
    exact edgeEndsPair_ne G e (congrArg L2Vert.fst (Sum.inl.inj heq))
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · intro heq
    have hfin := congrArg Prod.snd (Sum.inr.inj heq)
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega

private theorem adj_inr_iff_eq_prev_or_next {G : Graph α β} {n : ℕ} {e : E(G)} {i : Fin (n - 2)}
    {Adj : LnVert G n → LnVert G n → Prop}
    (h_inl : ∀ u : L2Vert G, Adj (.inr (e, i)) (.inl u) ↔ u.edge = e.1 ∧
      ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
        (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2)))
    (h_inr : ∀ (g : E(G)) (j : Fin (n - 2)), Adj (.inr (e, i)) (.inr (g, j)) ↔
      e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (w : LnVert G n) :
    Adj (.inr (e, i)) w ↔ w = prevVert G n e i ∨ w = nextVert G n e i := by
  rw [prevVert_def, nextVert_def]
  cases w with
  | inl u =>
    rw [h_inl]
    split_ifs with h0 hlast hlast'
    · simp only [Sum.inl.injEq]
      constructor
      · rintro ⟨hed, ⟨hfst, _⟩ | ⟨hfst, _⟩⟩
        · exact Or.inl (L2Vert.ext hfst hed)
        · exact Or.inr (L2Vert.ext hfst hed)
      · rintro (rfl | rfl)
        · exact ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, hlast⟩⟩
    · simp only [Sum.inl.injEq, or_false]
      constructor
      · rintro ⟨hed, ⟨hfst, _⟩ | ⟨_, hbad⟩⟩
        · exact L2Vert.ext hfst hed
        · exact (hlast hbad).elim
      · rintro rfl
        exact ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
    · simp only [Sum.inl.injEq, false_or]
      constructor
      · rintro ⟨hed, ⟨_, hbad⟩ | ⟨hfst, _⟩⟩
        · exact (h0 hbad).elim
        · exact L2Vert.ext hfst hed
      · rintro rfl
        exact ⟨rfl, Or.inr ⟨rfl, hlast'⟩⟩
    · simp only [iff_false, or_self]
      rintro ⟨_, ⟨_, hbad⟩ | ⟨_, hbad⟩⟩
      · exact h0 hbad
      · exact hlast' hbad
  | inr p =>
    rcases p with ⟨g, j⟩
    rw [h_inr]
    have hjlt : j.1 < n - 2 := j.isLt
    split_ifs with h0 hlast hlast'
    · constructor
      · rintro ⟨_, hj | hj⟩ <;> omega
      · rintro (h | h) <;> cases h
    · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, false_or]
      constructor
      · rintro ⟨heg, hj | hj⟩
        · exact ⟨heg.symm, hj.symm⟩
        · omega
      · rintro ⟨heg, hj⟩
        exact ⟨heg.symm, Or.inl hj.symm⟩
    · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, or_false]
      constructor
      · rintro ⟨heg, hj | hj⟩
        · omega
        · exact ⟨heg.symm, by omega⟩
      · rintro ⟨heg, hj⟩
        exact ⟨heg.symm, Or.inr (by omega)⟩
    · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨heg, hj | hj⟩
        · exact Or.inr ⟨heg.symm, hj.symm⟩
        · exact Or.inl ⟨heg.symm, by omega⟩
      · rintro (⟨heg, hj⟩ | ⟨heg, hj⟩)
        · exact ⟨heg.symm, Or.inr (by omega)⟩
        · exact ⟨heg.symm, Or.inl hj.symm⟩

/-- Every intermediate vertex `.inr (e, i)` in `LnH G H c n` has exact neighbor set
`{prevVert G n e i, nextVert G n e i}`. -/
theorem lnH_neighborSet_inr (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (e : E(G)) (i : Fin (n - 2)) :
    (LnH G H c n).neighborSet (.inr (e, i)) = {prevVert G n e i, nextVert G n e i} := by
  ext w
  simpa [SimpleGraph.mem_neighborSet] using adj_inr_iff_eq_prev_or_next
    (lnH_adj_inr_inl G H c n e i) (lnH_adj_inr_inr G H c n e i) w

/-- Every intermediate vertex `.inr (e, i)` of `LnH G H c n` is adjacent to `prevVert G n e i`. -/
theorem lnH_adj_prevVert (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (e : E(G)) (i : Fin (n - 2)) :
    (LnH G H c n).Adj (.inr (e, i)) (prevVert G n e i) := by
  rw [← SimpleGraph.mem_neighborSet, lnH_neighborSet_inr]
  exact Set.mem_insert _ _

/-- Every intermediate vertex `.inr (e, i)` of `LnH G H c n` is adjacent to `nextVert G n e i`. -/
theorem lnH_adj_nextVert (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (n : ℕ)
    (e : E(G)) (i : Fin (n - 2)) :
    (LnH G H c n).Adj (.inr (e, i)) (nextVert G n e i) := by
  rw [← SimpleGraph.mem_neighborSet, lnH_neighborSet_inr]
  exact Set.mem_insert_of_mem _ rfl

/-- In a loopless multigraph `G`, every intermediate vertex `.inr (e, i)` of `LnH G H c n` has
degree `2`. -/
theorem ncard_neighborSet_inr_eq_two (G : Graph α β) [G.Loopless] (H : Graph γ δ)
    (c : E(G) → V(H)) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    ((LnH G H c n).neighborSet (.inr (e, i))).ncard = 2 := by
  rw [lnH_neighborSet_inr, Set.ncard_pair (prevVert_ne_nextVert G n e i)]

end L2HAndLnH

/-! ### Joint Matching and Edge Partition of `L₂^H(G)` -/

section JointMatchingAndPartition

/-- The joint matching `M_J` of `L₂^H(G)`, pairing `f(x, e)` with `f(y, e)` for each edge `e`
linking `x ≠ y`. -/
def jointMatching (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : (L2H G H c).Subgraph where
  verts := Set.univ
  Adj u v := u.fst ≠ v.fst ∧ u.edge = v.edge
  adj_sub {u _} h := Or.inr ⟨h.1, h.2 ▸ parallel_self_of_mem u.edge_mem⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- Unfolding characterization of `jointMatching`. -/
theorem jointMatching_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    jointMatching G H c =
      { verts := Set.univ
        Adj := fun u v ↦ u.fst ≠ v.fst ∧ u.edge = v.edge
        adj_sub := fun {u _} h ↦ Or.inr ⟨h.1, h.2 ▸ parallel_self_of_mem u.edge_mem⟩
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ } := rfl

/-- The vertex set of `jointMatching G H c` is `Set.univ`. -/
@[simp]
theorem jointMatching_verts (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    (jointMatching G H c).verts = Set.univ := rfl

/-- Adjacency characterization for `jointMatching`. -/
@[simp]
theorem jointMatching_adj (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (u v : L2Vert G) :
    (jointMatching G H c).Adj u v ↔ u.fst ≠ v.fst ∧ u.edge = v.edge := Iff.rfl

/-- Pair membership in the edge set of `jointMatching`. -/
theorem jointMatching_mem_edgeSet_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (u v : L2Vert G) :
    s(u, v) ∈ (jointMatching G H c).edgeSet ↔ u.fst ≠ v.fst ∧ u.edge = v.edge := Iff.rfl

/-- General edge membership characterization for `jointMatching`. -/
theorem mem_jointMatching_edgeSet_iff {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    (e : Sym2 (L2Vert G)) :
    e ∈ (jointMatching G H c).edgeSet ↔
      ∃ u v : L2Vert G, e = s(u, v) ∧ u.fst ≠ v.fst ∧ u.edge = v.edge := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [jointMatching_mem_edgeSet_iff]
    constructor
    · exact fun h ↦ ⟨u, v, rfl, h.1, h.2⟩
    · rintro ⟨a, b, hab, hfst, hedge⟩
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hfst, hedge⟩
      · exact ⟨hfst.symm, hedge.symm⟩

/-- When `G` is loopless, `jointMatching G H c` is a perfect matching of `L2H G H c`. -/
theorem jointMatching_isPerfectMatching (G : Graph α β) [G.Loopless] (H : Graph γ δ)
    (c : E(G) → V(H)) : (jointMatching G H c).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  refine ⟨⟨u.inc.other, u.edge, u.inc.inc_other⟩,
    ⟨u.inc.isLink_other.ne, rfl⟩, fun w ⟨hfst, hedge⟩ ↦ ?_⟩
  have hwinc : G.Inc u.edge w.fst := hedge ▸ w.inc
  exact L2Vert.ext (hwinc.eq_of_isLink_of_ne_left u.inc.isLink_other hfst.symm) hedge.symm

/-- Canonical graph embedding of the vertex transition graph `G_u` into `L₂^H(G)`. -/
def transitionGraphEmb (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α) :
    transitionGraph G H c u ↪g L2H G H c where
  toFun e := ⟨u, e.1, e.2⟩
  inj' e g h := Subtype.ext (congrArg L2Vert.edge h)
  map_rel_iff' {e g} := by
    simp only [l2H_adj, transitionGraph_adj, ne_eq, Subtype.ext_iff]
    constructor
    · rintro (⟨_, hne, hadj⟩ | ⟨hne, _⟩)
      · exact ⟨hne, hadj⟩
      · exact (hne rfl).elim
    · rintro ⟨hne, hadj⟩
      exact Or.inl ⟨rfl, hne, hadj⟩

/-- Application formula for `transitionGraphEmb`. -/
@[simp]
theorem transitionGraphEmb_apply (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α)
    (e : G.incidenceSet u) :
    transitionGraphEmb G H c u e = ⟨u, e.1, e.2⟩ := rfl

/-- No edge of `jointMatching G H c` lies in the image of `transitionGraphEmb G H c u`. -/
theorem mem_jointMatching_edgeSet_not_in_transitionGraph {G : Graph α β} {H : Graph γ δ}
    {c : E(G) → V(H)} {e : Sym2 (L2Vert G)} (he : e ∈ (jointMatching G H c).edgeSet)
    (u : α) (e' : Sym2 (G.incidenceSet u)) :
    e ≠ e'.map (transitionGraphEmb G H c u) := by
  induction e using Sym2.ind with
  | _ v w =>
    induction e' using Sym2.ind with
    | _ a b =>
      rw [jointMatching_mem_edgeSet_iff] at he
      intro h
      simp only [Sym2.map_mk, transitionGraphEmb_apply, Sym2.eq_iff] at h
      rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;>
        exact he.1 ((congrArg L2Vert.fst hv).trans (congrArg L2Vert.fst hw).symm)

/-- The image of the edge set of `transitionGraph G H c u` inside `(L2H G H c).edgeSet`. -/
def transitionEdgeSet (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α) :
    Set (Sym2 (L2Vert G)) :=
  Sym2.map (transitionGraphEmb G H c u) '' (transitionGraph G H c u).edgeSet

/-- Unfolding characterization of `transitionEdgeSet`. -/
theorem transitionEdgeSet_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α) :
    transitionEdgeSet G H c u =
      Sym2.map (transitionGraphEmb G H c u) '' (transitionGraph G H c u).edgeSet := rfl

/-- Membership characterization for pairs in `transitionEdgeSet`. -/
@[simp]
theorem mem_transitionEdgeSet_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) (u : α)
    (v w : L2Vert G) :
    s(v, w) ∈ transitionEdgeSet G H c u ↔
      v.fst = u ∧ w.fst = u ∧ v.edge ≠ w.edge ∧
        H.Adj (c ⟨v.edge, v.edge_mem⟩).1 (c ⟨w.edge, w.edge_mem⟩).1 := by
  constructor
  · rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, transitionGraph_adj] at he'
      simp only [Sym2.map_mk, transitionGraphEmb_apply, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, fun h ↦ he'.1 (Subtype.ext h), he'.2⟩
      · exact ⟨rfl, rfl, fun h ↦ he'.1 (Subtype.ext h.symm), he'.2.symm⟩
  · rintro ⟨rfl, hw, hne, hadj⟩
    refine ⟨s(⟨v.edge, v.inc⟩, ⟨w.edge, hw ▸ w.inc⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, transitionGraph_adj]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), hadj⟩
    · simp only [Sym2.map_mk, transitionGraphEmb_apply, Sym2.eq_iff, true_and]
      exact Or.inl (L2Vert.ext hw.symm rfl)

/-- Parallel cross-edges between distinct vertices of `G` and distinct parallel edges of `G`
(i.e., the `K_{m,m}` edges of `L2H G H c` outside `jointMatching G H c`). -/
def parallelCrossEdgeSet (G : Graph α β) : Set (Sym2 (L2Vert G)) :=
  {e | ∃ u v : L2Vert G, e = s(u, v) ∧ u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ u.edge ≠ v.edge}

/-- Unfolding characterization of `parallelCrossEdgeSet`. -/
theorem parallelCrossEdgeSet_def (G : Graph α β) :
    parallelCrossEdgeSet G =
      {e | ∃ u v : L2Vert G,
        e = s(u, v) ∧ u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ u.edge ≠ v.edge} := rfl

/-- Membership characterization for pairs in `parallelCrossEdgeSet`. -/
@[simp]
theorem mem_parallelCrossEdgeSet_iff (G : Graph α β) (u v : L2Vert G) :
    s(u, v) ∈ parallelCrossEdgeSet G ↔
      u.fst ≠ v.fst ∧ Parallel G u.edge v.edge ∧ u.edge ≠ v.edge := by
  constructor
  · rintro ⟨a, b, hab, hfst, hpar, hedge⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfst, hpar, hedge⟩
    · exact ⟨hfst.symm, hpar.symm, hedge.symm⟩
  · rintro ⟨hfst, hpar, hedge⟩
    exact ⟨u, v, rfl, hfst, hpar, hedge⟩

/-- The edge sets `transitionEdgeSet G H c u` are pairwise disjoint across vertices `u : α`. -/
theorem pairwise_disjoint_transitionEdgeSet (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Pairwise fun u v ↦ Disjoint (transitionEdgeSet G H c u) (transitionEdgeSet G H c v) := by
  intro u v huv
  refine Set.disjoint_left.mpr fun e heu hev ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_transitionEdgeSet_iff] at heu hev
    exact huv (heu.1.symm.trans hev.1)

/-- Transition-graph edges are disjoint from parallel cross-edges. -/
theorem disjoint_iUnion_transitionEdgeSet_parallelCrossEdgeSet (G : Graph α β) (H : Graph γ δ)
    (c : E(G) → V(H)) :
    Disjoint (⋃ u : α, transitionEdgeSet G H c u) (parallelCrossEdgeSet G) := by
  refine Set.disjoint_left.mpr fun e het hep ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp het
    rw [mem_transitionEdgeSet_iff] at hu
    rw [mem_parallelCrossEdgeSet_iff] at hep
    exact hep.1 (hu.1.trans hu.2.1.symm)

/-- Transition-graph edges are disjoint from `jointMatching`. -/
theorem disjoint_iUnion_transitionEdgeSet_jointMatching (G : Graph α β) (H : Graph γ δ)
    (c : E(G) → V(H)) :
    Disjoint (⋃ u : α, transitionEdgeSet G H c u) (jointMatching G H c).edgeSet := by
  refine Set.disjoint_left.mpr fun e het hej ↦ ?_
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp het
  obtain ⟨e', _, rfl⟩ := hu
  exact mem_jointMatching_edgeSet_not_in_transitionGraph hej u e' rfl

/-- Parallel cross-edges are disjoint from `jointMatching`. -/
theorem disjoint_parallelCrossEdgeSet_jointMatching (G : Graph α β) (H : Graph γ δ)
    (c : E(G) → V(H)) :
    Disjoint (parallelCrossEdgeSet G) (jointMatching G H c).edgeSet := by
  refine Set.disjoint_left.mpr fun e hep hej ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_parallelCrossEdgeSet_iff] at hep
    rw [jointMatching_mem_edgeSet_iff] at hej
    exact hep.2.2 hej.2

/-- Partition of `(L2H G H c).edgeSet` into vertex transition-graph edges, parallel cross-edges,
and the joint matching `jointMatching G H c`. -/
theorem l2H_edgeSet_eq_union (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    (L2H G H c).edgeSet =
      (⋃ u : α, transitionEdgeSet G H c u) ∪ parallelCrossEdgeSet G ∪
        (jointMatching G H c).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, l2H_adj, Set.mem_union, Set.mem_iUnion,
      mem_transitionEdgeSet_iff, mem_parallelCrossEdgeSet_iff, jointMatching_mem_edgeSet_iff]
    constructor
    · rintro (⟨hfst, hedge, hadj⟩ | ⟨hfst, hpar⟩)
      · exact Or.inl (Or.inl ⟨a.fst, rfl, hfst.symm, hedge, hadj⟩)
      · by_cases hedge : a.edge = b.edge
        · exact Or.inr ⟨hfst, hedge⟩
        · exact Or.inl (Or.inr ⟨hfst, hpar, hedge⟩)
    · rintro ((⟨u, rfl, hu, hedge, hadj⟩ | ⟨hfst, hpar, _⟩) | ⟨hfst, hedge⟩)
      · exact Or.inl ⟨hu.symm, hedge, hadj⟩
      · exact Or.inr ⟨hfst, hpar⟩
      · exact Or.inr ⟨hfst, hedge ▸ parallel_self_of_mem a.edge_mem⟩

end JointMatchingAndPartition

/-! ### Harary--Nash-Williams Auxiliary Graphs `L₂(G)` and `L_n(G)` -/

section HararyNashWilliams

/-- Harary--Nash-Williams auxiliary simple graph `L₂(G)` on `L2Vert G`: two vertices `f(u, e)` and
`f(v, g)` are adjacent iff `u = v` and `e ≠ g`, or `u ≠ v` and `e = g`. -/
def L2Graph (G : Graph α β) : SimpleGraph (L2Vert G) where
  Adj u v := (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (u.fst ≠ v.fst ∧ u.edge = v.edge)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a.symm, b.symm⟩)
    (fun ⟨a, b⟩ ↦ Or.inr ⟨a.symm, b.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, b⟩ ↦ b rfl) (fun ⟨a, _⟩ ↦ a rfl)⟩

/-- Unfolding characterization of adjacency in `L2Graph`. -/
theorem l2Graph_def (G : Graph α β) (u v : L2Vert G) :
    (L2Graph G).Adj u v ↔ (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (u.fst ≠ v.fst ∧ u.edge = v.edge) :=
  Iff.rfl

/-- Simp/grind characterization of adjacency in `L2Graph`. -/
@[simp, grind =]
theorem l2Graph_adj (G : Graph α β) (u v : L2Vert G) :
    (L2Graph G).Adj u v ↔ (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (u.fst ≠ v.fst ∧ u.edge = v.edge) :=
  Iff.rfl

/-- Harary--Nash-Williams auxiliary simple graph `L_n(G)` on `LnVert G n`, obtained from `L₂(G)` by
subdividing each edge `f(u, e)f(v, e)` into a path with `n - 2` intermediate vertices. -/
noncomputable def LnGraph (G : Graph α β) (n : ℕ) : SimpleGraph (LnVert G n) where
  Adj u v := match u, v with
    | .inl u, .inl v =>
        (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (n = 2 ∧ u.fst ≠ v.fst ∧ u.edge = v.edge)
    | .inl u, .inr (e, i) =>
        u.edge = e.1 ∧
          ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
            (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
    | .inr (e, i), .inl u =>
        u.edge = e.1 ∧
          ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
            (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
    | .inr (e, i), .inr (g, j) =>
        e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rcases h with ⟨hfst, hedge⟩ | ⟨hn, hfst, hedge⟩
        · exact Or.inl ⟨hfst.symm, hedge.symm⟩
        · exact Or.inr ⟨hn, hfst.symm, hedge.symm⟩
      | inr p => exact h
    | inr p =>
      cases b with
      | inl v => exact h
      | inr q => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u =>
      rcases h with ⟨_, hedge⟩ | ⟨_, hfst, _⟩
      · exact hedge rfl
      · exact hfst rfl
    | inr p =>
      rcases h with ⟨_, hi | hi⟩ <;> omega⟩

/-- Unfolding characterization of adjacency in `LnGraph`. -/
theorem lnGraph_def (G : Graph α β) (n : ℕ) (u v : LnVert G n) :
    (LnGraph G n).Adj u v ↔ match u, v with
      | .inl u, .inl v =>
          (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (n = 2 ∧ u.fst ≠ v.fst ∧ u.edge = v.edge)
      | .inl u, .inr (e, i) =>
          u.edge = e.1 ∧
            ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
              (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
      | .inr (e, i), .inl u =>
          u.edge = e.1 ∧
            ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
              (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2))
      | .inr (e, i), .inr (g, j) =>
          e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := Iff.rfl

/-- Adjacency in `LnGraph G n` between `.inl u` and `.inl v`. -/
@[simp]
theorem lnGraph_adj_inl_inl (G : Graph α β) (n : ℕ) (u v : L2Vert G) :
    (LnGraph G n).Adj (.inl u) (.inl v) ↔
      (u.fst = v.fst ∧ u.edge ≠ v.edge) ∨ (n = 2 ∧ u.fst ≠ v.fst ∧ u.edge = v.edge) := Iff.rfl

/-- Adjacency in `LnGraph G n` between `.inl u` and `.inr (e, i)`. -/
@[simp]
theorem lnGraph_adj_inl_inr (G : Graph α β) (n : ℕ) (u : L2Vert G) (e : E(G))
    (i : Fin (n - 2)) :
    (LnGraph G n).Adj (.inl u) (.inr (e, i)) ↔
      u.edge = e.1 ∧
        ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
          (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2)) := Iff.rfl

/-- Adjacency in `LnGraph G n` between `.inr (e, i)` and `.inl u`. -/
@[simp]
theorem lnGraph_adj_inr_inl (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2))
    (u : L2Vert G) :
    (LnGraph G n).Adj (.inr (e, i)) (.inl u) ↔
      u.edge = e.1 ∧
        ((u.fst = (edgeEndsPair G e).1 ∧ i.1 = 0) ∨
          (u.fst = (edgeEndsPair G e).2 ∧ i.1 + 1 = n - 2)) := Iff.rfl

/-- Adjacency in `LnGraph G n` between `.inr (e, i)` and `.inr (g, j)`. -/
@[simp]
theorem lnGraph_adj_inr_inr (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2))
    (g : E(G)) (j : Fin (n - 2)) :
    (LnGraph G n).Adj (.inr (e, i)) (.inr (g, j)) ↔
      e = g ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := Iff.rfl

/-- Canonical graph isomorphism `LnGraph G 2 ≃g L2Graph G`. -/
noncomputable def lnGraph_two_iso (G : Graph α β) : LnGraph G 2 ≃g L2Graph G where
  toEquiv := lnVertTwoEquiv G
  map_rel_iff' {a b} := by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        change (L2Graph G).Adj u v ↔ (LnGraph G 2).Adj (.inl u) (.inl v)
        rw [l2Graph_adj, lnGraph_adj_inl_inl]
        simp
      | inr p => exact Fin.elim0 p.2
    | inr p => exact Fin.elim0 p.2

/-- Forward application of `lnGraph_two_iso`. -/
@[simp]
theorem lnGraph_two_iso_apply (G : Graph α β) (u : L2Vert G) :
    lnGraph_two_iso G (.inl u) = u := rfl

/-- Backward application of `lnGraph_two_iso`. -/
@[simp]
theorem lnGraph_two_iso_symm_apply (G : Graph α β) (u : L2Vert G) :
    (lnGraph_two_iso G).symm u = .inl u := rfl

/-- Every intermediate vertex `.inr (e, i)` in `LnGraph G n` has exact neighbor set
`{prevVert G n e i, nextVert G n e i}`. -/
theorem lnGraph_neighborSet_inr (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    (LnGraph G n).neighborSet (.inr (e, i)) = {prevVert G n e i, nextVert G n e i} := by
  ext w
  simpa [SimpleGraph.mem_neighborSet] using adj_inr_iff_eq_prev_or_next
    (lnGraph_adj_inr_inl G n e i) (lnGraph_adj_inr_inr G n e i) w

/-- Every intermediate vertex `.inr (e, i)` of `LnGraph G n` is adjacent to `prevVert G n e i`. -/
theorem lnGraph_adj_prevVert (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    (LnGraph G n).Adj (.inr (e, i)) (prevVert G n e i) := by
  rw [← SimpleGraph.mem_neighborSet, lnGraph_neighborSet_inr]
  exact Set.mem_insert _ _

/-- Every intermediate vertex `.inr (e, i)` of `LnGraph G n` is adjacent to `nextVert G n e i`. -/
theorem lnGraph_adj_nextVert (G : Graph α β) (n : ℕ) (e : E(G)) (i : Fin (n - 2)) :
    (LnGraph G n).Adj (.inr (e, i)) (nextVert G n e i) := by
  rw [← SimpleGraph.mem_neighborSet, lnGraph_neighborSet_inr]
  exact Set.mem_insert_of_mem _ rfl

/-- In a loopless multigraph `G`, every intermediate vertex `.inr (e, i)` of `LnGraph G n` has
degree `2`. -/
theorem ncard_lnGraph_neighborSet_inr_eq_two (G : Graph α β) [G.Loopless] (n : ℕ) (e : E(G))
    (i : Fin (n - 2)) :
    ((LnGraph G n).neighborSet (.inr (e, i))).ncard = 2 := by
  rw [lnGraph_neighborSet_inr, Set.ncard_pair (prevVert_ne_nextVert G n e i)]

/-- When `G` is simple and `H = Graph.bouquet () (Set.univ : Set Unit)`, `L₂(G)` is canonically
isomorphic to `L₂^H(G)`. -/
def l2Graph_iso_l2H_of_simple (G : Graph α β) [G.Simple]
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) :
    L2Graph G ≃g L2H G (Graph.bouquet () (Set.univ : Set Unit)) c where
  toEquiv := Equiv.refl (L2Vert G)
  map_rel_iff' {u v} := by
    simp only [Equiv.refl_apply, l2H_adj, l2Graph_adj]
    have hbouq : (Graph.bouquet () (Set.univ : Set Unit)).Adj
        (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1 := by
      rw [Graph.bouquet_adj]
      refine ⟨⟨(), Set.mem_univ ()⟩, ?_, ?_⟩
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    constructor
    · rintro (⟨hfst, hedge, _⟩ | ⟨hfst, hpar⟩)
      · exact Or.inl ⟨hfst, hedge⟩
      · obtain ⟨hu, hv⟩ := isLink_both_of_parallel_of_fst_ne hfst hpar
        exact Or.inr ⟨hfst, hu.eq hv⟩
    · rintro (⟨hfst, hedge⟩ | ⟨hfst, hedge⟩)
      · exact Or.inl ⟨hfst, hedge, hbouq⟩
      · exact Or.inr ⟨hfst, hedge ▸ parallel_self_of_mem u.edge_mem⟩

/-- Application of `l2Graph_iso_l2H_of_simple`. -/
@[simp]
theorem l2Graph_iso_l2H_of_simple_apply (G : Graph α β) [G.Simple]
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) (u : L2Vert G) :
    l2Graph_iso_l2H_of_simple G c u = u := rfl

/-- Symm application of `l2Graph_iso_l2H_of_simple`. -/
@[simp]
theorem l2Graph_iso_l2H_of_simple_symm_apply (G : Graph α β) [G.Simple]
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) (u : L2Vert G) :
    (l2Graph_iso_l2H_of_simple G c).symm u = u := rfl

/-- When `G` is simple and `H = Graph.bouquet () (Set.univ : Set Unit)`, `L_n(G)` is canonically
isomorphic to `L_n^H(G)`. -/
noncomputable def lnGraph_iso_lnH_of_simple (G : Graph α β) [G.Simple] (n : ℕ)
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) :
    LnGraph G n ≃g LnH G (Graph.bouquet () (Set.univ : Set Unit)) c n where
  toEquiv := Equiv.refl (LnVert G n)
  map_rel_iff' {a b} := by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [Equiv.refl_apply, lnH_adj_inl_inl, lnGraph_adj_inl_inl]
        have hbouq : (Graph.bouquet () (Set.univ : Set Unit)).Adj
            (c ⟨u.edge, u.edge_mem⟩).1 (c ⟨v.edge, v.edge_mem⟩).1 := by
          rw [Graph.bouquet_adj]
          exact ⟨⟨(), Set.mem_univ ()⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        constructor
        · rintro (⟨hfst, hedge, _⟩ | ⟨hfst, hpar, hn⟩)
          · exact Or.inl ⟨hfst, hedge⟩
          · obtain ⟨hu, hv⟩ := isLink_both_of_parallel_of_fst_ne hfst hpar
            have hedge := hu.eq hv
            rcases hn with rfl | hne
            · exact Or.inr ⟨rfl, hfst, hedge⟩
            · exact (hne hedge).elim
        · rintro (⟨hfst, hedge⟩ | ⟨rfl, hfst, hedge⟩)
          · exact Or.inl ⟨hfst, hedge, hbouq⟩
          · exact Or.inr ⟨hfst, hedge ▸ parallel_self_of_mem u.edge_mem, Or.inl rfl⟩
      | inr p =>
        rcases p with ⟨e, i⟩
        simp only [Equiv.refl_apply, lnH_adj_inl_inr, lnGraph_adj_inl_inr]
    | inr p =>
      rcases p with ⟨e, i⟩
      cases b with
      | inl v =>
        simp only [Equiv.refl_apply, lnH_adj_inr_inl, lnGraph_adj_inr_inl]
      | inr q =>
        rcases q with ⟨g, j⟩
        simp only [Equiv.refl_apply, lnH_adj_inr_inr, lnGraph_adj_inr_inr]

/-- Application of `lnGraph_iso_lnH_of_simple`. -/
@[simp]
theorem lnGraph_iso_lnH_of_simple_apply (G : Graph α β) [G.Simple] (n : ℕ)
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) (u : LnVert G n) :
    lnGraph_iso_lnH_of_simple G n c u = u := rfl

/-- Symm application of `lnGraph_iso_lnH_of_simple`. -/
@[simp]
theorem lnGraph_iso_lnH_of_simple_symm_apply (G : Graph α β) [G.Simple] (n : ℕ)
    (c : E(G) → V(Graph.bouquet () (Set.univ : Set Unit))) (u : LnVert G n) :
    (lnGraph_iso_lnH_of_simple G n c).symm u = u := rfl

end HararyNashWilliams

end Papers.arxiv_2207_03623
