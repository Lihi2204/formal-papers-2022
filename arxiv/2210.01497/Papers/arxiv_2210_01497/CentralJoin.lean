module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A. V., "On the distance
   spectrum and distance-based topological indices of central vertex-edge join of three graphs",
   arXiv:2210.01497v1, https://arxiv.org/abs/2210.01497v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Central Graph and Central Vertex-Edge Join

This file defines the central graph `Papers.arxiv_2210_01497.centralGraph` of a simple graph and
the central vertex-edge join `Papers.arxiv_2210_01497.centralVertexEdgeJoin` of three simple
graphs, together with their decidable adjacency, isomorphism functoriality, vertex and edge
counts, exact vertex degrees, connectedness, and exact pairwise shortest-path distances (including
the specialization to triangle-free base graphs).

## Main declarations

* `Papers.arxiv_2210_01497.centralGraph` — central graph `C(G)` on `V ⊕ G.edgeSet`.
* `Papers.arxiv_2210_01497.centralGraph_def` — defining adjacency characterization of `C(G)`.
* `Papers.arxiv_2210_01497.Iso.centralGraph` — graph isomorphism functoriality for `C(G)`.
* `Papers.arxiv_2210_01497.degree_centralGraph_inl`,
  `Papers.arxiv_2210_01497.degree_centralGraph_inr` — vertex degrees in `C(G)`.
* `Papers.arxiv_2210_01497.card_edgeFinset_centralGraph` — edge count of `C(G)`.
* `Papers.arxiv_2210_01497.connected_centralGraph` — connectedness of `C(G)` from connectedness
  of `G`.
* `Papers.arxiv_2210_01497.centralVertexEdgeJoin` — central vertex-edge join
  `G₁^C ▷ (G₂^V ∪ G₃^E)` on `(V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)`.
* `Papers.arxiv_2210_01497.centralVertexEdgeJoin_def` — defining adjacency characterization of
  the CVE-join.
* `Papers.arxiv_2210_01497.Iso.centralVertexEdgeJoin` — graph isomorphism functoriality for the
  CVE-join.
* `Papers.arxiv_2210_01497.card_verts_centralVertexEdgeJoin`,
  `Papers.arxiv_2210_01497.card_edgeFinset_centralVertexEdgeJoin` — order and size of the CVE-join.
* `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inl_inl`,
  `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inl_inr`,
  `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inr_inl`,
  `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inr_inr` — exact vertex degrees in the
  CVE-join.
* `Papers.arxiv_2210_01497.forall_incidenceSet_nonempty_of_connected`,
  `Papers.arxiv_2210_01497.edgeSet_nonempty_of_forall_incidenceSet_nonempty` — nonemptiness helpers.
* `Papers.arxiv_2210_01497.connected_centralVertexEdgeJoin` — connectedness of the CVE-join.
* `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inl_inl_inl`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inl_inl_inr`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inr_inl_inr`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inl_inr_inl`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inl_inr_inr`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inr_inr_inl`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inr_inr_inr`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inr_inl_inr_inl`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inr_inl_inr_inr`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inr_inr_inr_inr` — all 10 pairwise distance
  formulas.
* `Papers.arxiv_2210_01497.cliqueFree_three_iff_forall_not_triangle_edge`,
  `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree` —
  triangle-free specialization.

## Source correspondence

* Source: `arXiv:2210.01497v1` (2022-10-04).
* Section 1 (Introduction and central vertex-edge join): central graph `C(G)`, central
  vertex-edge join `G₁^C ▷ (G₂^V ∪ G₃^E)`, and order/size formulas.
* Section 2 (Distance matrix): block entries of the distance matrix `D(G₁^C ▷ (G₂^V ∪ G₃^E))`.
* Section 3 (Equation (9)): exact vertex degrees in each of the four vertex blocks.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2210_01497

open SimpleGraph

/-! ## Central graph -/

section CentralGraph

variable {V W : Type*}

/-- The central graph `C(G)` of a simple graph `G`, obtained by adding a subdivision vertex
`Sum.inr e` for each edge `e : G.edgeSet` and joining all pairs of distinct non-adjacent original
vertices `Sum.inl u` and `Sum.inl v`. -/
def centralGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl u, .inl v => u ≠ v ∧ ¬G.Adj u v
    | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V)
    | .inr _, .inr _ => False
  symm := by
    refine ⟨fun x y h ↦ ?_⟩
    cases x <;> cases y
    · exact ⟨h.1.symm, fun hvu ↦ h.2 hvu.symm⟩
    · exact h
    · exact h
    · exact h.elim
  loopless := by
    refine ⟨fun x h ↦ ?_⟩
    cases x
    · exact h.1 rfl
    · exact h

/-- Defining characterization of adjacency in `centralGraph`. -/
theorem centralGraph_def (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    (centralGraph G).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v ∧ ¬G.Adj u v
      | .inl u, .inr e => u ∈ (e : Sym2 V)
      | .inr e, .inl u => u ∈ (e : Sym2 V)
      | .inr _, .inr _ => False :=
  Iff.rfl

/-- Adjacency in `centralGraph G` is decidable when equality on `V` and adjacency in `G` are
decidable. -/
instance instDecidableRelCentralGraphAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (centralGraph G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v ∧ ¬G.Adj u v))
  | .inl u, .inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e, .inl u => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr _, .inr _ => isFalse id

@[simp, grind =]
theorem centralGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (centralGraph G).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ ¬G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inl_inr (G : SimpleGraph V) (u : V) (e : G.edgeSet) :
    (centralGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet) (u : V) :
    (centralGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp, grind =]
theorem centralGraph_adj_inr_inr (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (centralGraph G).Adj (.inr e₁) (.inr e₂) ↔ False :=
  Iff.rfl

/-- A graph isomorphism `G ≃g H` induces a graph isomorphism `centralGraph G ≃g centralGraph H`. -/
def Iso.centralGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    centralGraph G ≃g centralGraph H where
  toEquiv := e.toEquiv.sumCongr e.mapEdgeSet
  map_rel_iff' := by
    intro x y
    rcases x with u | x <;> rcases y with v | y
    · simp [e.map_adj_iff, e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · simp

@[simp]
theorem Iso.centralGraph_apply_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    Iso.centralGraph e (.inl u) = .inl (e u) :=
  rfl

@[simp]
theorem Iso.centralGraph_apply_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : G.edgeSet) : Iso.centralGraph e (.inr x) = .inr (e.mapEdgeSet x) :=
  rfl

@[simp]
theorem Iso.centralGraph_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.centralGraph e).symm = Iso.centralGraph e.symm := by
  ext (u | x) <;> rfl

/-- Every original vertex `Sum.inl u` in `centralGraph G` has degree `Fintype.card V - 1`. -/
theorem degree_centralGraph_inl [Fintype V] (G : SimpleGraph V) (u : V)
    [Fintype ((centralGraph G).neighborSet (.inl u))] :
    (centralGraph G).degree (.inl u) = Fintype.card V - 1 := by
  classical
  let eqv : (centralGraph G).neighborSet (.inl u) ≃ {v : V // v ≠ u} :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl v => ⟨v, (centralGraph_adj_inl_inl G u v).mp hx |>.1.symm⟩
        | .inr e =>
          ⟨Sym2.Mem.other ((centralGraph_adj_inl_inr G u e).mp hx),
            G.edge_other_ne e.2 ((centralGraph_adj_inl_inr G u e).mp hx)⟩
      invFun := fun ⟨v, hv⟩ ↦
        if hadj : G.Adj u v then
          ⟨.inr ⟨s(u, v), hadj⟩, by simp⟩
        else
          ⟨.inl v, by simp [hv.symm, hadj]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | inl v =>
          have h := (centralGraph_adj_inl_inl G u v).mp hx
          simp [h.2]
        | inr e =>
          have h := (centralGraph_adj_inl_inr G u e).mp hx
          have hadj : G.Adj u (Sym2.Mem.other h) := by
            rw [← mem_edgeSet, Sym2.other_spec h]
            exact e.2
          simp only [hadj, ↓reduceDIte, Subtype.mk.injEq, Sum.inr.injEq]
          exact Subtype.ext (Sym2.other_spec h)
      right_inv := by
        rintro ⟨v, hv⟩
        dsimp only
        by_cases hadj : G.Adj u v
        · have hinv :
              (if h : G.Adj u v then
                  (⟨.inr ⟨s(u, v), h⟩, by simp⟩ : (centralGraph G).neighborSet (.inl u))
                else ⟨.inl v, by simp [hv.symm, h]⟩) =
                ⟨.inr ⟨s(u, v), hadj⟩, by simp⟩ := by
            simp [hadj]
          rw [hinv]
          ext
          have hmem : u ∈ (⟨s(u, v), hadj⟩ : G.edgeSet).val := Sym2.mem_mk_left u v
          have hspec : s(u, Sym2.Mem.other hmem) = s(u, v) := Sym2.other_spec hmem
          rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1.symm hv
        · have hinv :
              (if h : G.Adj u v then
                  (⟨.inr ⟨s(u, v), h⟩, by simp⟩ : (centralGraph G).neighborSet (.inl u))
                else ⟨.inl v, by simp [hv.symm, h]⟩) =
                ⟨.inl v, by simp [hv.symm, hadj]⟩ := by
            simp [hadj]
          rw [hinv] }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv]
  simp

/-- Every subdivision vertex `Sum.inr e` in `centralGraph G` has degree `2`. -/
theorem degree_centralGraph_inr (G : SimpleGraph V) (e : G.edgeSet)
    [Fintype ((centralGraph G).neighborSet (.inr e))] :
    (centralGraph G).degree (.inr e) = 2 := by
  classical
  let eqv : (centralGraph G).neighborSet (.inr e) ≃ (e : Sym2 V).toFinset :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl u =>
          ⟨u, Sym2.mem_toFinset.mpr ((centralGraph_adj_inr_inl G e u).mp hx)⟩
        | .inr e' => False.elim ((centralGraph_adj_inr_inr G e e').mp hx)
      invFun := fun ⟨u, hu⟩ ↦
        ⟨.inl u, (centralGraph_adj_inr_inl G e u).mpr (Sym2.mem_toFinset.mp hu)⟩
      left_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | inl u => rfl
        | inr e' => exact False.elim ((centralGraph_adj_inr_inr G e e').mp hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_coe]
  exact Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)

private lemma exists_two_mul_eq_mul_pred (n : ℕ) : ∃ m, n * (n - 1) = 2 * m := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (n - 1), ?_⟩
    rw [hk, ← two_mul, mul_assoc]
  · refine ⟨n * k, ?_⟩
    rw [hk, Nat.add_sub_cancel, mul_left_comm]

/-- The number of edges of `centralGraph G` is `#G.edgeFinset + (Fintype.card V).choose 2`. -/
theorem card_edgeFinset_centralGraph [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype (centralGraph G).edgeSet] :
    #(centralGraph G).edgeFinset = #G.edgeFinset + (Fintype.card V).choose 2 := by
  classical
  have hsum :
      ∑ x : V ⊕ G.edgeSet, (centralGraph G).degree x = 2 * #(centralGraph G).edgeFinset := by
    convert (centralGraph G).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  have hinl :
      ∑ u : V, (centralGraph G).degree (.inl u) = Fintype.card V * (Fintype.card V - 1) := by
    simp [degree_centralGraph_inl]
  have hinr : ∑ e : G.edgeSet, (centralGraph G).degree (.inr e) = 2 * #G.edgeFinset := by
    simp [degree_centralGraph_inr, G.card_edgeSet, mul_comm]
  rw [hinl, hinr] at hsum
  obtain ⟨m, hm⟩ := exists_two_mul_eq_mul_pred (Fintype.card V)
  rw [hm] at hsum
  rw [Nat.choose_two_right, hm, Nat.mul_div_cancel_left _ zero_lt_two]
  omega

/-- If `G` is preconnected, then `centralGraph G` is preconnected. -/
theorem preconnected_centralGraph {G : SimpleGraph V} (hG : G.Preconnected) :
    (centralGraph G).Preconnected := by
  have hwalk : ∀ u v : V, (centralGraph G).Reachable (.inl u) (.inl v) := by
    intro u v
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact Reachable.rfl
    | @cons a b c hab _ ih =>
      have h1 : (centralGraph G).Adj (.inl a) (.inr ⟨s(a, b), hab⟩) := by simp
      have h2 : (centralGraph G).Adj (.inr ⟨s(a, b), hab⟩) (.inl b) := by simp
      exact (h1.reachable.trans h2.reachable).trans ih
  intro x y
  rcases x with u | e₁ <;> rcases y with v | e₂
  · exact hwalk u v
  · rcases e₂ with ⟨⟨a, b⟩, hab⟩
    have ha : (centralGraph G).Adj (.inl a) (.inr ⟨s(a, b), hab⟩) := by simp
    exact (hwalk u a).trans ha.reachable
  · rcases e₁ with ⟨⟨a, b⟩, hab⟩
    have ha : (centralGraph G).Adj (.inr ⟨s(a, b), hab⟩) (.inl a) := by simp
    exact ha.reachable.trans (hwalk a v)
  · rcases e₁ with ⟨⟨a₁, b₁⟩, hab₁⟩
    rcases e₂ with ⟨⟨a₂, b₂⟩, hab₂⟩
    have ha₁ : (centralGraph G).Adj (.inr ⟨s(a₁, b₁), hab₁⟩) (.inl a₁) := by simp
    have ha₂ : (centralGraph G).Adj (.inl a₂) (.inr ⟨s(a₂, b₂), hab₂⟩) := by simp
    exact (ha₁.reachable.trans (hwalk a₁ a₂)).trans ha₂.reachable

/-- If `G` is connected, then `centralGraph G` is connected. -/
theorem connected_centralGraph {G : SimpleGraph V} (hG : G.Connected) :
    (centralGraph G).Connected := by
  have : Nonempty V := hG.nonempty
  exact ⟨preconnected_centralGraph hG.preconnected⟩

end CentralGraph

/-! ## Central vertex-edge join -/

section CentralVertexEdgeJoin

variable {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}

/-- The central vertex-edge join `G₁^C ▷ (G₂^V ∪ G₃^E)` of three simple graphs `G₁`, `G₂`, `G₃`.
Its left summand induces `G₁.centralGraph`, its right summand induces `G₂ ⊕g G₃`, every original
vertex of `G₁` (`Sum.inl (Sum.inl u)`) is joined to every vertex of `G₂` (`Sum.inr (Sum.inl v)`),
and every edge-subdivision vertex of `G₁` (`Sum.inl (Sum.inr e)`) is joined to every vertex of `G₃`
(`Sum.inr (Sum.inr w)`). -/
def centralVertexEdgeJoin (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) where
  Adj
    | .inl a, .inl b => (centralGraph G₁).Adj a b
    | .inr a, .inr b => (G₂ ⊕g G₃).Adj a b
    | .inl (.inl _), .inr (.inl _) => True
    | .inr (.inl _), .inl (.inl _) => True
    | .inl (.inr _), .inr (.inr _) => True
    | .inr (.inr _), .inl (.inr _) => True
    | _, _ => False
  symm := by
    refine ⟨fun x y h ↦ ?_⟩
    rcases x with (u | e) | (v | w) <;> rcases y with (u' | e') | (v' | w')
    · exact (centralGraph G₁).symm.symm _ _ h
    · exact (centralGraph G₁).symm.symm _ _ h
    · exact h
    · exact h
    · exact (centralGraph G₁).symm.symm _ _ h
    · exact (centralGraph G₁).symm.symm _ _ h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact (G₂ ⊕g G₃).symm.symm _ _ h
    · exact (G₂ ⊕g G₃).symm.symm _ _ h
    · exact h
    · exact h
    · exact (G₂ ⊕g G₃).symm.symm _ _ h
    · exact (G₂ ⊕g G₃).symm.symm _ _ h
  loopless := by
    refine ⟨fun x h ↦ ?_⟩
    rcases x with a | b
    · exact (centralGraph G₁).loopless.irrefl a h
    · exact (G₂ ⊕g G₃).loopless.irrefl b h

/-- Defining characterization of adjacency in `centralVertexEdgeJoin`. -/
theorem centralVertexEdgeJoin_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (x y : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj x y ↔
      match x, y with
      | .inl a, .inl b => (centralGraph G₁).Adj a b
      | .inr a, .inr b => (G₂ ⊕g G₃).Adj a b
      | .inl (.inl _), .inr (.inl _) => True
      | .inr (.inl _), .inl (.inl _) => True
      | .inl (.inr _), .inr (.inr _) => True
      | .inr (.inr _), .inl (.inr _) => True
      | _, _ => False :=
  Iff.rfl

/-- Adjacency in `centralVertexEdgeJoin G₁ G₂ G₃` is decidable when equality on `V₁` and
adjacencies in `G₁`, `G₂`, `G₃` are decidable. -/
instance instDecidableRelCentralVertexEdgeJoinAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₃.Adj] : DecidableRel (centralVertexEdgeJoin G₁ G₂ G₃).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable ((centralGraph G₁).Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable ((G₂ ⊕g G₃).Adj a b))
  | .inl (.inl _), .inr (.inl _) => isTrue trivial
  | .inr (.inl _), .inl (.inl _) => isTrue trivial
  | .inl (.inr _), .inr (.inr _) => isTrue trivial
  | .inr (.inr _), .inl (.inr _) => isTrue trivial
  | .inl (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr _), .inl (.inl _) => isFalse id
  | .inl (.inr _), .inr (.inl _) => isFalse id
  | .inr (.inl _), .inl (.inr _) => isFalse id

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (a b : V₁ ⊕ G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl a) (.inl b) ↔ (centralGraph G₁).Adj a b :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (a b : V₂ ⊕ V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr a) (.inr b) ↔ (G₂ ⊕g G₃).Adj a b :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inl_inl_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (u : V₁) (v : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl u)) (.inr (.inl v)) ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inr_inl_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (v : V₂) (u : V₁) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inl v)) (.inl (.inl u)) ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inl_inl_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (u : V₁) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl u)) (.inr (.inr w)) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inr_inr_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (w : V₃) (u : V₁) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inr w)) (.inl (.inl u)) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inl_inr_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (e : G₁.edgeSet) (v : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inr e)) (.inr (.inl v)) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inr_inl_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (v : V₂) (e : G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inl v)) (.inl (.inr e)) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inl_inr_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (e : G₁.edgeSet) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inr e)) (.inr (.inr w)) ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem centralVertexEdgeJoin_adj_inr_inr_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (w : V₃) (e : G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inr w)) (.inl (.inr e)) ↔ True :=
  Iff.rfl

/-- Cross-block adjacency from the central graph summand to the disjoint sum summand. -/
theorem centralVertexEdgeJoin_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (a : V₁ ⊕ G₁.edgeSet) (b : V₂ ⊕ V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl a) (.inr b) ↔
      (a.isLeft ∧ b.isLeft) ∨ (a.isRight ∧ b.isRight) := by
  cases a <;> cases b <;> simp

/-- Cross-block adjacency from the disjoint sum summand to the central graph summand. -/
theorem centralVertexEdgeJoin_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (G₃ : SimpleGraph V₃) (b : V₂ ⊕ V₃) (a : V₁ ⊕ G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr b) (.inl a) ↔
      (a.isLeft ∧ b.isLeft) ∨ (a.isRight ∧ b.isRight) := by
  cases a <;> cases b <;> simp

/-- Graph isomorphisms on the three factors induce a graph isomorphism between their central
vertex-edge joins. -/
def Iso.centralVertexEdgeJoin {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} {G₃ : SimpleGraph V₃} {H₃ : SimpleGraph W₃}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (e₃ : G₃ ≃g H₃) :
    centralVertexEdgeJoin G₁ G₂ G₃ ≃g centralVertexEdgeJoin H₁ H₂ H₃ where
  toEquiv := (Iso.centralGraph e₁).toEquiv.sumCongr (Iso.sumCongr e₂ e₃).toEquiv
  map_rel_iff' := by
    intro x y
    rcases x with a | b <;> rcases y with a' | b'
    · simp [(Iso.centralGraph e₁).map_rel_iff]
    · rcases a with u | e <;> rcases b' with v | w <;> simp
    · rcases b with v | w <;> rcases a' with u | e <;> simp
    · rcases b with v | w <;> rcases b' with v' | w'
      · simp [e₂.map_adj_iff]
      · simp
      · simp
      · simp [e₃.map_adj_iff]

@[simp]
theorem Iso.centralVertexEdgeJoin_apply_inl {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} {G₃ : SimpleGraph V₃} {H₃ : SimpleGraph W₃}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (e₃ : G₃ ≃g H₃) (a : V₁ ⊕ G₁.edgeSet) :
    Iso.centralVertexEdgeJoin e₁ e₂ e₃ (.inl a) = .inl (Iso.centralGraph e₁ a) :=
  rfl

@[simp]
theorem Iso.centralVertexEdgeJoin_apply_inr {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} {G₃ : SimpleGraph V₃} {H₃ : SimpleGraph W₃}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (e₃ : G₃ ≃g H₃) (b : V₂ ⊕ V₃) :
    Iso.centralVertexEdgeJoin e₁ e₂ e₃ (.inr b) = .inr ((Iso.sumCongr e₂ e₃) b) :=
  rfl

/-- The number of vertices of `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem card_verts_centralVertexEdgeJoin [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G₁ : SimpleGraph V₁) [Fintype G₁.edgeSet] :
    Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) =
      Fintype.card V₁ + #G₁.edgeFinset + Fintype.card V₂ + Fintype.card V₃ := by
  simp [G₁.card_edgeSet, add_assoc]

/-! ### Exact vertex degrees (Equation (9)) -/

/-- Degree of an original vertex `Sum.inl (Sum.inl u)` in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem degree_centralVertexEdgeJoin_inl_inl [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (u : V₁)
    [Fintype ((centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inl (.inl u)))] :
    (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inl (.inl u)) =
      Fintype.card V₁ + Fintype.card V₂ - 1 := by
  classical
  let eqv :
      (centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inl (.inl u)) ≃
        (centralGraph G₁).neighborSet (.inl u) ⊕ V₂ :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl a => .inl ⟨a, (centralVertexEdgeJoin_adj_inl_inl G₁ G₂ G₃ (.inl u) a).mp hx⟩
        | .inr (.inl v) => .inr v
        | .inr (.inr w) =>
          False.elim ((centralVertexEdgeJoin_adj_inl_inl_inr_inr G₁ G₂ G₃ u w).mp hx)
      invFun
        | .inl ⟨a, ha⟩ => ⟨.inl a, ha⟩
        | .inr v => ⟨.inr (.inl v), trivial⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases x with a | (v | w)
        · rfl
        · rfl
        · exact False.elim ((centralVertexEdgeJoin_adj_inl_inl_inr_inr G₁ G₂ G₃ u w).mp hx)
      right_inv := by
        rintro (⟨_, _⟩ | _) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_sum,
    card_neighborSet_eq_degree, degree_centralGraph_inl]
  have hpos : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

/-- Degree of an edge-subdivision vertex `Sum.inl (Sum.inr e)` in
`centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem degree_centralVertexEdgeJoin_inl_inr [Fintype V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (e : G₁.edgeSet)
    [Fintype ((centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inl (.inr e)))] :
    (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inl (.inr e)) = Fintype.card V₃ + 2 := by
  classical
  let eqv :
      (centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inl (.inr e)) ≃
        (e : Sym2 V₁).toFinset ⊕ V₃ :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl (.inl u) =>
          .inl ⟨u, Sym2.mem_toFinset.mpr (by simpa using hx)⟩
        | .inl (.inr e') => False.elim (by simp at hx)
        | .inr (.inl v) =>
          False.elim ((centralVertexEdgeJoin_adj_inl_inr_inr_inl G₁ G₂ G₃ e v).mp hx)
        | .inr (.inr w) => .inr w
      invFun
        | .inl ⟨u, hu⟩ => ⟨.inl (.inl u), by simpa using Sym2.mem_toFinset.mp hu⟩
        | .inr w => ⟨.inr (.inr w), trivial⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases x with (u | e') | (v | w)
        · rfl
        · exact False.elim (by simp at hx)
        · exact False.elim ((centralVertexEdgeJoin_adj_inl_inr_inr_inl G₁ G₂ G₃ e v).mp hx)
        · rfl
      right_inv := by
        rintro (⟨_, _⟩ | _) <;> rfl }
  have hcard : (e : Sym2 V₁).toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e.1 (G₁.not_isDiag_of_mem_edgeSet e.2)
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_sum,
    Fintype.card_coe, hcard, add_comm]

/-- Degree of a `G₂`-vertex `Sum.inr (Sum.inl v)` in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem degree_centralVertexEdgeJoin_inr_inl [Fintype V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (v : V₂)
    [Fintype (G₂.neighborSet v)]
    [Fintype ((centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inr (.inl v)))] :
    (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inr (.inl v)) =
      G₂.degree v + Fintype.card V₁ := by
  classical
  let eqv :
      (centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inr (.inl v)) ≃ V₁ ⊕ G₂.neighborSet v :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl (.inl u) => .inl u
        | .inl (.inr e) =>
          False.elim ((centralVertexEdgeJoin_adj_inr_inl_inl_inr G₁ G₂ G₃ v e).mp hx)
        | .inr (.inl v') => .inr ⟨v', by simpa using hx⟩
        | .inr (.inr w) => False.elim (by simp at hx)
      invFun
        | .inl u => ⟨.inl (.inl u), trivial⟩
        | .inr ⟨v', hv'⟩ => ⟨.inr (.inl v'), by simpa using hv'⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases x with (u | e) | (v' | w)
        · rfl
        · exact False.elim ((centralVertexEdgeJoin_adj_inr_inl_inl_inr G₁ G₂ G₃ v e).mp hx)
        · rfl
        · exact False.elim (by simp at hx)
      right_inv := by
        rintro (u | ⟨v', hv'⟩) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_sum,
    card_neighborSet_eq_degree, add_comm]

/-- Degree of a `G₃`-vertex `Sum.inr (Sum.inr w)` in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem degree_centralVertexEdgeJoin_inr_inr
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (w : V₃)
    [Fintype G₁.edgeSet] [Fintype (G₃.neighborSet w)]
    [Fintype ((centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inr (.inr w)))] :
    (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inr (.inr w)) = G₃.degree w + #G₁.edgeFinset := by
  classical
  let eqv :
      (centralVertexEdgeJoin G₁ G₂ G₃).neighborSet (.inr (.inr w)) ≃
        G₁.edgeSet ⊕ G₃.neighborSet w :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | .inl (.inl u) =>
          False.elim ((centralVertexEdgeJoin_adj_inr_inr_inl_inl G₁ G₂ G₃ w u).mp hx)
        | .inl (.inr e) => .inl e
        | .inr (.inl v) => False.elim (by simp at hx)
        | .inr (.inr w') => .inr ⟨w', by simpa using hx⟩
      invFun
        | .inl e => ⟨.inl (.inr e), trivial⟩
        | .inr ⟨w', hw'⟩ => ⟨.inr (.inr w'), by simpa using hw'⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases x with (u | e) | (v | w')
        · exact False.elim ((centralVertexEdgeJoin_adj_inr_inr_inl_inl G₁ G₂ G₃ w u).mp hx)
        · rfl
        · exact False.elim (by simp at hx)
        · rfl
      right_inv := by
        rintro (e | ⟨w', hw'⟩) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_sum,
    card_neighborSet_eq_degree, G₁.card_edgeSet, add_comm]

/-- The number of edges of `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem card_edgeFinset_centralVertexEdgeJoin [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [Fintype G₃.edgeSet]
    [Fintype (centralVertexEdgeJoin G₁ G₂ G₃).edgeSet] :
    #(centralVertexEdgeJoin G₁ G₂ G₃).edgeFinset =
      #G₁.edgeFinset + #G₂.edgeFinset + #G₃.edgeFinset +
        Fintype.card V₁ * Fintype.card V₂ + #G₁.edgeFinset * Fintype.card V₃ +
        (Fintype.card V₁).choose 2 := by
  classical
  have hsum :
      ∑ x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃), (centralVertexEdgeJoin G₁ G₂ G₃).degree x =
        2 * #(centralVertexEdgeJoin G₁ G₂ G₃).edgeFinset := by
    convert (centralVertexEdgeJoin G₁ G₂ G₃).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
  have hs1 :
      ∑ u : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inl (.inl u)) =
        Fintype.card V₁ * (Fintype.card V₁ - 1) + Fintype.card V₁ * Fintype.card V₂ := by
    have heq :
        ∀ u : V₁,
          (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inl (.inl u)) =
            Fintype.card V₁ - 1 + Fintype.card V₂ := fun u ↦ by
      rw [degree_centralVertexEdgeJoin_inl_inl]
      have hpos : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    simp [Finset.sum_congr rfl fun u _ ↦ heq u, mul_add]
  have hs2 :
      ∑ e : G₁.edgeSet, (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inl (.inr e)) =
        #G₁.edgeFinset * Fintype.card V₃ + 2 * #G₁.edgeFinset := by
    simp [degree_centralVertexEdgeJoin_inl_inr, G₁.card_edgeSet, add_mul, mul_comm]
  have hs3 :
      ∑ v : V₂, (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inr (.inl v)) =
        2 * #G₂.edgeFinset + Fintype.card V₂ * Fintype.card V₁ := by
    have hG₂ : ∑ v : V₂, G₂.degree v = 2 * #G₂.edgeFinset := by
      convert G₂.sum_degrees_eq_twice_card_edges
    simp [degree_centralVertexEdgeJoin_inr_inl, Finset.sum_add_distrib, hG₂]
  have hs4 :
      ∑ w : V₃, (centralVertexEdgeJoin G₁ G₂ G₃).degree (.inr (.inr w)) =
        2 * #G₃.edgeFinset + Fintype.card V₃ * #G₁.edgeFinset := by
    have hG₃ : ∑ w : V₃, G₃.degree w = 2 * #G₃.edgeFinset := by
      convert G₃.sum_degrees_eq_twice_card_edges
    simp [degree_centralVertexEdgeJoin_inr_inr, Finset.sum_add_distrib, hG₃]
  rw [hs1, hs2, hs3, hs4] at hsum
  obtain ⟨m, hm⟩ := exists_two_mul_eq_mul_pred (Fintype.card V₁)
  have hcomm1 : Fintype.card V₂ * Fintype.card V₁ = Fintype.card V₁ * Fintype.card V₂ :=
    mul_comm _ _
  have hcomm2 : Fintype.card V₃ * #G₁.edgeFinset = #G₁.edgeFinset * Fintype.card V₃ :=
    mul_comm _ _
  rw [hm, hcomm1, hcomm2] at hsum
  rw [Nat.choose_two_right, hm, Nat.mul_div_cancel_left _ zero_lt_two]
  omega

/-! ### Connectedness and pairwise shortest-path distances -/

/-- In a connected graph on a nontrivial vertex type, every vertex has a nonempty incidence set. -/
theorem forall_incidenceSet_nonempty_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : ∀ u : V, (G.incidenceSet u).Nonempty := by
  intro u
  obtain ⟨v, hne⟩ := exists_ne u
  obtain ⟨w, hw⟩ := (hG u v).nonempty_neighborSet_left hne.symm
  exact ⟨s(u, w), G.mk'_mem_incidenceSet_left_iff.mpr hw⟩

/-- If `V` is nonempty and every vertex of `G` has a nonempty incidence set, then `G.edgeSet` is
nonempty. -/
theorem edgeSet_nonempty_of_forall_incidenceSet_nonempty {V : Type*} [Nonempty V]
    {G : SimpleGraph V} (h : ∀ u : V, (G.incidenceSet u).Nonempty) : G.edgeSet.Nonempty := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨e, he⟩ := h u
  exact ⟨e, G.incidenceSet_subset u he⟩

/-- If `x ≠ y` are non-adjacent in `H` and share a common neighbor `z`, then `H.dist x y = 2`. -/
private lemma dist_eq_two_of_commonNeighbor {α : Type*} {H : SimpleGraph α} {x y z : α}
    (hne : x ≠ y) (hnadj : ¬H.Adj x y) (hxz : H.Adj x z) (hzy : H.Adj z y) :
    H.dist x y = 2 := by
  have hr : H.Reachable x y := hxz.reachable.trans hzy.reachable
  have he : H.edist x y = 2 := edist_eq_two_iff.mpr ⟨hne, hnadj, z, hxz, hzy.symm⟩
  exact Nat.cast_injective (hr.coe_dist_eq_edist.trans he)

/-- If `x ≠ y` are non-adjacent in `H`, share no common neighbor, and are joined by a walk of
length `3`, then `H.dist x y = 3`. -/
private lemma dist_eq_three_of_walk {α : Type*} {H : SimpleGraph α} {x y : α}
    (hne : x ≠ y) (hnadj : ¬H.Adj x y) (hcn : H.commonNeighbors x y = ∅)
    (p : H.Walk x y) (hp : p.length = 3) : H.dist x y = 3 := by
  have h2 : 2 < H.edist x y := two_lt_edist_iff.mpr ⟨hne, hnadj, hcn⟩
  have hle : H.dist x y ≤ 3 := hp ▸ dist_le p
  have hgt : 2 < H.dist x y := by
    rw [← Nat.cast_lt (α := ℕ∞), p.reachable.coe_dist_eq_edist]
    exact h2
  omega

/-- The central vertex-edge join `centralVertexEdgeJoin G₁ G₂ G₃` is connected whenever `V₁`,
`V₂`, `V₃` are nonempty and every vertex of `G₁` has at least one incident edge. -/
theorem connected_centralVertexEdgeJoin [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) :
    (centralVertexEdgeJoin G₁ G₂ G₃).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  obtain ⟨w₀⟩ := ‹Nonempty V₃›
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨e₀, he₀⟩ := h₁ u₀
  have hto :
      ∀ x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃),
        (centralVertexEdgeJoin G₁ G₂ G₃).Reachable x (.inr (.inl v₀)) := by
    rintro ((u | e) | (v | w))
    · exact Adj.reachable (by simp)
    · rcases e with ⟨⟨a, b⟩, hab⟩
      have h1 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inr ⟨s(a, b), hab⟩)) (.inl (.inl a)) :=
        by simp
      have h2 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl a)) (.inr (.inl v₀)) := by simp
      exact h1.reachable.trans h2.reachable
    · have h1 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inl v)) (.inl (.inl u₀)) := by simp
      have h2 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl u₀)) (.inr (.inl v₀)) := by simp
      exact h1.reachable.trans h2.reachable
    · have h1 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inr w))
          (.inl (.inr ⟨e₀, G₁.incidenceSet_subset u₀ he₀⟩)) := by simp
      have h2 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj
          (.inl (.inr ⟨e₀, G₁.incidenceSet_subset u₀ he₀⟩)) (.inl (.inl u₀)) := by
        simpa using he₀.2
      have h3 : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl u₀)) (.inr (.inl v₀)) := by simp
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩

/-- Exact distance between two `V₁`-vertices in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inl [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ : V₁) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u₁)) (.inl (.inl u₂)) =
      if u₁ = u₂ then 0 else if G₁.Adj u₁ u₂ then 2 else 1 := by
  by_cases h1 : u₁ = u₂
  · subst h1
    simp
  · by_cases h2 : G₁.Adj u₁ u₂
    · simp only [h1, ↓reduceIte, h2]
      refine dist_eq_two_of_commonNeighbor (z := .inl (.inr ⟨s(u₁, u₂), h2⟩)) ?_ ?_ ?_ ?_
      · simp [h1]
      · simp [h2]
      · simp
      · simp
    · simp only [h1, ↓reduceIte, h2]
      rw [dist_eq_one_iff_adj]
      simp [h1, h2]

/-- Distance between a `V₁`-vertex and an `I₁`-vertex when the vertex is incident to the edge. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_mem
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    {u : V₁} {e : G₁.edgeSet} (hmem : u ∈ (e : Sym2 V₁)) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e)) = 1 := by
  rw [dist_eq_one_iff_adj]
  simp [hmem]

/-- Distance between a `V₁`-vertex and an `I₁`-vertex when `u ∉ e` and `u` is not adjacent in
`G₁` to both endpoints of `e`. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_notMem_of_not_forall_adj
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    {u : V₁} {e : G₁.edgeSet} (hnmem : u ∉ (e : Sym2 V₁))
    (hnadj : ¬∀ a ∈ (e : Sym2 V₁), G₁.Adj u a) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e)) = 2 := by
  push Not at hnadj
  obtain ⟨a, ha, hna⟩ := hnadj
  have hne : u ≠ a := fun h ↦ hnmem (h ▸ ha)
  refine dist_eq_two_of_commonNeighbor (z := .inl (.inl a)) ?_ ?_ ?_ ?_
  · simp
  · simp [hnmem]
  · simp [hne, hna]
  · simp [ha]

/-- Distance between a `V₁`-vertex and an `I₁`-vertex when `u` is adjacent in `G₁` to both
endpoints of `e` (forming a triangle). -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_forall_adj
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    {u : V₁} {e : G₁.edgeSet} (hadj : ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e)) = 3 := by
  have hnmem : u ∉ (e : Sym2 V₁) := fun h ↦ G₁.irrefl (hadj u h)
  rcases e with ⟨⟨a, b⟩, hab⟩
  have ha : a ∈ s(a, b) := Sym2.mem_mk_left a b
  have hua : G₁.Adj u a := hadj a ha
  let p : (centralVertexEdgeJoin G₁ G₂ G₃).Walk (.inl (.inl u)) (.inl (.inr ⟨s(a, b), hab⟩)) :=
    Walk.cons (by simp : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inl (.inl u))
        (.inl (.inr ⟨s(u, a), hua⟩)))
      (Walk.cons (by simp : (centralVertexEdgeJoin G₁ G₂ G₃).Adj
          (.inl (.inr ⟨s(u, a), hua⟩)) (.inl (.inl a)))
        (Walk.cons (by simp [ha] : (centralVertexEdgeJoin G₁ G₂ G₃).Adj
            (.inl (.inl a)) (.inl (.inr ⟨s(a, b), hab⟩)))
          Walk.nil))
  refine dist_eq_three_of_walk (by simp) (by simp [hnmem]) ?_ p rfl
  ext x
  rcases x with (x₁ | e₁) | (v | w)
  · simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    simp only [centralVertexEdgeJoin_adj_inl_inl, centralGraph_adj_inl_inl] at h1
    simp only [centralVertexEdgeJoin_adj_inl_inl] at h2
    exact h1.2 (hadj x₁ h2)
  · simp [mem_commonNeighbors]
  · simp [mem_commonNeighbors]
  · simp [mem_commonNeighbors]

/-- Exact distance between a `V₁`-vertex and an `I₁`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inr
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u : V₁) (e : G₁.edgeSet) [Decidable (u ∈ (e : Sym2 V₁))]
    [Decidable (∀ a ∈ (e : Sym2 V₁), G₁.Adj u a)] :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e)) =
      if u ∈ (e : Sym2 V₁) then 1
      else if ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a then 3 else 2 := by
  split_ifs with hmem hadj
  · exact dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_mem G₁ G₂ G₃ hmem
  · exact dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_forall_adj G₁ G₂ G₃ hadj
  · exact dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_notMem_of_not_forall_adj
      G₁ G₂ G₃ hmem hadj

/-- Exact distance between two `I₁`-vertices in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inr_inl_inr [Nonempty V₃] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (e₁ e₂ : G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e₁)) (.inl (.inr e₂)) =
      if e₁ = e₂ then 0 else 2 := by
  by_cases h : e₁ = e₂
  · subst h
    simp
  · obtain ⟨w₀⟩ := ‹Nonempty V₃›
    simp only [h, ↓reduceIte]
    exact dist_eq_two_of_commonNeighbor (z := .inr (.inr w₀)) (by simp [h]) (by simp)
      (by simp) (by simp)

/-- Exact distance between a `V₁`-vertex and a `V₂`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inr_inl
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) (u : V₁) (v : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inr (.inl v)) = 1 := by
  rw [dist_eq_one_iff_adj]
  simp

/-- Exact distance between a `V₁`-vertex and a `V₃`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inr_inr
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (u : V₁) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inr (.inr w)) = 2 := by
  obtain ⟨e, he⟩ := h₁ u
  have heEdge : e ∈ G₁.edgeSet := G₁.incidenceSet_subset u he
  have hmem : u ∈ ((⟨e, heEdge⟩ : G₁.edgeSet) : Sym2 V₁) := G₁.edge_mem_incidenceSet_iff.mp he
  exact dist_eq_two_of_commonNeighbor (z := .inl (.inr ⟨e, heEdge⟩)) (by simp) (by simp)
    (by simp [hmem]) (by simp)

/-- Exact distance between an `I₁`-vertex and a `V₂`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inr_inr_inl
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (e : G₁.edgeSet) (v : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inr (.inl v)) = 2 := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  exact dist_eq_two_of_commonNeighbor (z := .inl (.inl a)) (by simp) (by simp)
    (by simp) (by simp)

/-- Exact distance between an `I₁`-vertex and a `V₃`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inl_inr_inr_inr
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (e : G₁.edgeSet) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inr (.inr w)) = 1 := by
  rw [dist_eq_one_iff_adj]
  simp

/-- Exact distance between two `V₂`-vertices in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inr_inl_inr_inl [Nonempty V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (G₃ : SimpleGraph V₃)
    (v₁ v₂ : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v₁)) (.inr (.inl v₂)) =
      if v₁ = v₂ then 0 else if G₂.Adj v₁ v₂ then 1 else 2 := by
  by_cases h1 : v₁ = v₂
  · subst h1
    simp
  · by_cases h2 : G₂.Adj v₁ v₂
    · simp only [h1, ↓reduceIte, h2]
      rw [dist_eq_one_iff_adj]
      simp [h2]
    · obtain ⟨u₀⟩ := ‹Nonempty V₁›
      simp only [h1, ↓reduceIte, h2]
      exact dist_eq_two_of_commonNeighbor (z := .inl (.inl u₀)) (by simp [h1])
        (by simp [h2]) (by simp) (by simp)

/-- Exact distance between a `V₂`-vertex and a `V₃`-vertex in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inr_inl_inr_inr [Nonempty V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (v : V₂) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v)) (.inr (.inr w)) = 3 := by
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_forall_incidenceSet_nonempty h₁
  rcases e₀ with ⟨a, b⟩
  let p : (centralVertexEdgeJoin G₁ G₂ G₃).Walk (.inr (.inl v)) (.inr (.inr w)) :=
    Walk.cons (by simp : (centralVertexEdgeJoin G₁ G₂ G₃).Adj (.inr (.inl v)) (.inl (.inl a)))
      (Walk.cons (by simp : (centralVertexEdgeJoin G₁ G₂ G₃).Adj
          (.inl (.inl a)) (.inl (.inr ⟨s(a, b), he₀⟩)))
        (Walk.cons (by simp : (centralVertexEdgeJoin G₁ G₂ G₃).Adj
            (.inl (.inr ⟨s(a, b), he₀⟩)) (.inr (.inr w)))
          Walk.nil))
  refine dist_eq_three_of_walk (by simp) (by simp) ?_ p rfl
  ext x
  rcases x with (u | e) | (v' | w') <;> simp [mem_commonNeighbors]

/-- Exact distance between two `V₃`-vertices in `centralVertexEdgeJoin G₁ G₂ G₃`. -/
theorem dist_centralVertexEdgeJoin_inr_inr_inr_inr [Nonempty V₁] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (w₁ w₂ : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inr w₁)) (.inr (.inr w₂)) =
      if w₁ = w₂ then 0 else if G₃.Adj w₁ w₂ then 1 else 2 := by
  by_cases h1 : w₁ = w₂
  · subst h1
    simp
  · by_cases h2 : G₃.Adj w₁ w₂
    · simp only [h1, ↓reduceIte, h2]
      rw [dist_eq_one_iff_adj]
      simp [h2]
    · obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_forall_incidenceSet_nonempty h₁
      simp only [h1, ↓reduceIte, h2]
      exact dist_eq_two_of_commonNeighbor (z := .inl (.inr ⟨e₀, he₀⟩)) (by simp [h1])
        (by simp [h2]) (by simp) (by simp)

/-! ### Triangle-free specialization -/

/-- A simple graph is triangle-free (`CliqueFree 3`) if and only if no vertex `u` is adjacent to
both endpoints of any edge `e`. -/
theorem cliqueFree_three_iff_forall_not_triangle_edge {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ (u : V) (e : G.edgeSet), ¬∀ a ∈ (e : Sym2 V), G.Adj u a := by
  classical
  constructor
  · intro hcf u e hadj
    rcases e with ⟨⟨a, b⟩, hab⟩
    have hua : G.Adj u a := hadj a (Sym2.mem_mk_left a b)
    have hub : G.Adj u b := hadj b (Sym2.mem_mk_right a b)
    exact hcf {u, a, b} (is3Clique_triple_iff.mpr ⟨hua, hub, hab⟩)
  · intro h t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
    refine h a ⟨s(b, c), hbc⟩ fun x hx ↦ ?_
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hab
    · exact hac

/-- In a triangle-free base graph `G₁`, the distance between `Sum.inl (Sum.inl u)` and
`Sum.inl (Sum.inr e)` in `centralVertexEdgeJoin G₁ G₂ G₃` is `1` if `u ∈ (e : Sym2 V₁)` and `2`
otherwise. -/
theorem dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (hcf : G₁.CliqueFree 3) (u : V₁) (e : G₁.edgeSet) [Decidable (u ∈ (e : Sym2 V₁))] :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e)) =
      if u ∈ (e : Sym2 V₁) then 1 else 2 := by
  by_cases hmem : u ∈ (e : Sym2 V₁)
  · simp [hmem, dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_mem G₁ G₂ G₃ hmem]
  · have hno : ¬∀ a ∈ (e : Sym2 V₁), G₁.Adj u a :=
      (cliqueFree_three_iff_forall_not_triangle_edge G₁).mp hcf u e
    simp [hmem,
      dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_notMem_of_not_forall_adj
        G₁ G₂ G₃ hmem hno]

end CentralVertexEdgeJoin

end Papers.arxiv_2210_01497
