module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Papers.arxiv_2207_02664.SignedHypergraph

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Cyclomatic Numbers, Tree-Like Vertices, Supertrees, and Edge-Difference Forms

This module formalizes the combinatorial prerequisites of Section 5 of Zhang–Hou
(`arXiv:2207.02664v2`): the hypergraph cyclomatic number `cyclomaticNum` and strong-edge
cyclomatic number `strongCyclomaticNum` (Definition 5.1), tree-like vertices `IsTreeLikeVertex`
(Definition 5.2), preservation of tree-like vertices under vertex-and-incident-edge deletion
(Proposition 5.3(i)), a `Fin 3` path counterexample to Proposition 5.3(ii)'s claimed `+ d_y`
formula, the Fiedler zero set `fiedlerZeroSet` and its complement `fiedlerZeroComplement`
(Definition 5.4), Berge's cyclomatic characterization of supertrees, and linear independence of
`∑ (|e| - 1)` edge-difference linear forms in a supertree (Lemma 5.8).

## Main declarations

- `SignedHypergraph.cyclomaticNum`, `SignedHypergraph.strongSubhypergraph`,
  `SignedHypergraph.strongCyclomaticNum`: hypergraph cyclomatic number `l(H)` and strong-edge
  cyclomatic number `l_+(H, σ, f)` (Definition 5.1).
- `SignedHypergraph.deleteVertexEdges`, `SignedHypergraph.IsTreeLikeVertex`,
  `SignedHypergraph.isTreeLikeVertex_iff`, `SignedHypergraph.isTreeLikeVertex_deleteVertexEdges`,
  `SignedHypergraph.cyclomaticNum_induceCompl_counterexample`: tree-like vertices (Definition 5.2),
  preservation under vertex-and-incident-edge deletion (Proposition 5.3(i)), and the `P₃`
  counterexample to Proposition 5.3(ii).
- `SignedHypergraph.fiedlerZeroSet`, `SignedHypergraph.fiedlerZeroComplement`: Fiedler zero set
  and its complement in `{x | f x = 0}` (Definition 5.4).
- `SignedHypergraph.IsSupertree`, `SignedHypergraph.isAcyclic_iff_cyclomaticNum_eq_zero`,
  `SignedHypergraph.isSupertree_iff_sum_card_sub_one`: supertrees and Berge's cyclomatic
  characterization.
- `SignedHypergraph.simpleGraph_isAcyclic_edgeDiff_linearIndependent`,
  `SignedHypergraph.supertree_starDiff_linearIndependent`: linear independence of edge-difference
  forms in acyclic simple graphs and supertrees (Lemma 5.8).

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Definition 5.1: `SignedHypergraph.cyclomaticNum`,
    `SignedHypergraph.strongSubhypergraph`, `SignedHypergraph.strongCyclomaticNum`.
  - Definition 5.2: `SignedHypergraph.IsTreeLikeVertex`.
  - Proposition 5.3: `SignedHypergraph.isTreeLikeVertex_deleteVertexEdges`,
    `SignedHypergraph.cyclomaticNum_induceCompl_counterexample`.
  - Definition 5.4: `SignedHypergraph.fiedlerZeroSet`,
    `SignedHypergraph.fiedlerZeroComplement`.
  - Unnumbered Supertree Definition & Proposition (Berge 1976): `SignedHypergraph.IsSupertree`,
    `SignedHypergraph.isSupertree_iff_sum_card_sub_one`.
  - Lemma 5.8: `SignedHypergraph.supertree_starDiff_linearIndependent`.

## Formalization Notes

Proposition 5.3(ii) claims `l(H') = l(H) + ∑_{y ∈ Y} d_y` for a set `Y` of tree-like vertices,
which fails already on the `3`-vertex path `P₃` with `Y = {1}` (`l(H') = 0 ≠ 2`, witnessed by
`cyclomaticNum_induceCompl_counterexample`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset

namespace SignedHypergraph

/-! ### 1. Cyclomatic Numbers, Vertex Deletion, Tree-Like Vertices, and Fiedler Zeros -/

section DefsBasic

variable {V : Type*}

/-- A *supertree* (Section 5) is a connected, Berge-acyclic signed hypergraph with nonempty
hyperedges. -/
def IsSupertree (Γ : SignedHypergraph V) : Prop :=
  Γ.toHypergraph.IsHypertree

lemma isSupertree_def (Γ : SignedHypergraph V) :
    Γ.IsSupertree ↔ Γ.toHypergraph.IsHypertree := Iff.rfl

end DefsBasic

section DefsFintype

variable {V : Type*} [Fintype V]

/-- Hypergraph cyclomatic number `l(H) = ∑_{e ∈ E} (|e| - 1) - |V| + c(H)` (Definition 5.1),
evaluated in `ℤ` to guard natural subtraction. -/
noncomputable def cyclomaticNum (Γ : SignedHypergraph V) : ℤ :=
  (∑ e ∈ Γ.edges, ((e.card : ℤ) - 1)) - (Fintype.card V : ℤ) + (Γ.componentCount : ℤ)

lemma cyclomaticNum_def (Γ : SignedHypergraph V) :
    Γ.cyclomaticNum =
      (∑ e ∈ Γ.edges, ((e.card : ℤ) - 1)) - (Fintype.card V : ℤ) + (Γ.componentCount : ℤ) := rfl

end DefsFintype

section DefsDecidable

variable {V : Type*} [DecidableEq V]

/-- The strong subhypergraph `H₁ = (V, E₁)` of `Γ` for `f : V → ℝ` (Definition 5.1): hyperedges
`e ∈ Γ.edges` all of whose distinct vertex pairs satisfy `f x * sgn(e) * f y > 0`. -/
noncomputable def strongSubhypergraph (Γ : SignedHypergraph V) (f : V → ℝ) :
    SignedHypergraph V := by
  classical
  let E₁ : Finset (Finset V) :=
    Γ.edges.filter fun e ↦ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → 0 < f x * Γ.edgeSign e * f y
  exact
    { edges := E₁
      incidenceSign := fun v e ↦ if e ∈ E₁ ∧ v ∈ e then Γ.incidenceSign v e else 0
      incidenceSign_mem := by
        intro e he v hv
        simp only [he, hv, and_self, ↓reduceIte]
        exact Γ.incidenceSign_mem (Finset.mem_filter.mp he).1 hv
      incidenceSign_eq_zero_of_notMem := by
        intro e v h
        simp only [h, ↓reduceIte] }

theorem mem_strongSubhypergraph_edges_iff (Γ : SignedHypergraph V) (f : V → ℝ) {e : Finset V} :
    e ∈ (Γ.strongSubhypergraph f).edges ↔
      e ∈ Γ.edges ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → 0 < f x * Γ.edgeSign e * f y := by
  classical
  simp only [strongSubhypergraph, Finset.mem_filter]

end DefsDecidable

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The strong cyclomatic number `l_+(H, σ, f)` (Definition 5.1). -/
noncomputable def strongCyclomaticNum (Γ : SignedHypergraph V) (f : V → ℝ) : ℤ :=
  (Γ.strongSubhypergraph f).cyclomaticNum

lemma strongCyclomaticNum_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.strongCyclomaticNum f = (Γ.strongSubhypergraph f).cyclomaticNum := rfl

/-- Deletion of a vertex `y` and all hyperedges incident to `y` (`H \ {y}` in Proposition 5.3). -/
noncomputable def deleteVertexEdges (Γ : SignedHypergraph V) (y : V) :
    SignedHypergraph {v : V // v ≠ y} := by
  classical
  exact
    { edges := (Γ.edges.filter (y ∉ ·)).image
        fun e ↦ Finset.univ.filter fun x : {v : V // v ≠ y} ↦ x.1 ∈ e
      incidenceSign := fun x e ↦
        if h : ∃ e₀ ∈ Γ.edges, y ∉ e₀ ∧
            Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e₀) = e ∧ x.1 ∈ e₀ then
          Γ.incidenceSign x.1 h.choose
        else 0
      incidenceSign_mem := by
        intro e he x hx
        rw [Finset.mem_image] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        rw [Finset.mem_filter] at he₀
        have hx0 : x.1 ∈ e₀ := by simpa using hx
        have hex : ∃ e' ∈ Γ.edges, y ∉ e' ∧
            Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e') =
              Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e₀) ∧ x.1 ∈ e' :=
          ⟨e₀, he₀.1, he₀.2, rfl, hx0⟩
        simp only [hex, ↓reduceDIte]
        exact Γ.incidenceSign_mem hex.choose_spec.1 hex.choose_spec.2.2.2
      incidenceSign_eq_zero_of_notMem := by
        intro e x hnot
        by_cases hex : ∃ e₀ ∈ Γ.edges, y ∉ e₀ ∧
            Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e₀) = e ∧ x.1 ∈ e₀
        · exfalso
          apply hnot
          refine ⟨Finset.mem_image.mpr ⟨hex.choose, Finset.mem_filter.mpr
            ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩, hex.choose_spec.2.2.1⟩, ?_⟩
          rw [← hex.choose_spec.2.2.1]
          simpa using hex.choose_spec.2.2.2
        · simp [hex] }

theorem mem_deleteVertexEdges_edges_iff (Γ : SignedHypergraph V) (y : V)
    {e : Finset {v : V // v ≠ y}} :
    e ∈ (Γ.deleteVertexEdges y).edges ↔
      ∃ e₀ ∈ Γ.edges, y ∉ e₀ ∧ Finset.univ.filter (fun z : {v : V // v ≠ y} ↦ z.1 ∈ e₀) = e := by
  classical
  simp only [deleteVertexEdges, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨e₀, ⟨he₀, hy⟩, h⟩ ↦ ⟨e₀, he₀, hy, h⟩, fun ⟨e₀, he₀, hy, h⟩ ↦ ⟨e₀, ⟨he₀, hy⟩, h⟩⟩

/-- A vertex `x` is *tree-like* in `Γ` (Definition 5.2, using the induced subhypergraph of
Definition 2.3) if removing `x` changes the component count by `deg(x) - 1`:
`c(H[V \ {x}]) + 1 = c(H) + deg(x)`. -/
noncomputable def IsTreeLikeVertex (Γ : SignedHypergraph V) (x : V) : Prop :=
  ((Γ.induceHypergraph (Finset.univ.erase x)).componentCount : ℤ) + 1 =
    (Γ.componentCount : ℤ) + (Γ.degree x : ℤ)

lemma isTreeLikeVertex_def (Γ : SignedHypergraph V) (x : V) :
    Γ.IsTreeLikeVertex x ↔
      ((Γ.induceHypergraph (Finset.univ.erase x)).componentCount : ℤ) + 1 =
        (Γ.componentCount : ℤ) + (Γ.degree x : ℤ) := Iff.rfl

/-- The Fiedler zero set `\mathcal{F}(H, f)` (Definition 5.4): zero vertices `x` that either
have `f y = 0` for all neighbors `y` sharing a hyperedge with `x`, or are not tree-like. -/
def fiedlerZeroSet (Γ : SignedHypergraph V) (f : V → ℝ) : Set V :=
  {x : V | f x = 0 ∧ ((∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y = 0) ∨ ¬ Γ.IsTreeLikeVertex x)}

lemma fiedlerZeroSet_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.fiedlerZeroSet f =
      {x : V | f x = 0 ∧ ((∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y = 0) ∨ ¬ Γ.IsTreeLikeVertex x)} :=
  rfl

/-- Complement `\mathcal{F}^c(H, f)` of the Fiedler zero set in `{x | f x = 0}`
(Definition 5.4): tree-like zeros adjacent to at least one nonzero vertex. -/
def fiedlerZeroComplement (Γ : SignedHypergraph V) (f : V → ℝ) : Set V :=
  {x : V | f x = 0 ∧ Γ.IsTreeLikeVertex x ∧ ∃ e ∈ Γ.edges, x ∈ e ∧ ∃ y ∈ e, f y ≠ 0}

lemma fiedlerZeroComplement_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.fiedlerZeroComplement f =
      {x : V | f x = 0 ∧ Γ.IsTreeLikeVertex x ∧ ∃ e ∈ Γ.edges, x ∈ e ∧ ∃ y ∈ e, f y ≠ 0} := rfl

theorem fiedlerZeroSet_union_compl (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.fiedlerZeroSet f ∪ Γ.fiedlerZeroComplement f = {x : V | f x = 0} := by
  ext x
  simp only [Set.mem_union, fiedlerZeroSet_def, fiedlerZeroComplement_def, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    by_cases ht : Γ.IsTreeLikeVertex x
    · by_cases hall : ∀ e ∈ Γ.edges, x ∈ e → ∀ y ∈ e, f y = 0
      · exact Or.inl ⟨hx, Or.inl hall⟩
      · push Not at hall
        exact Or.inr ⟨hx, ht, hall⟩
    · exact Or.inl ⟨hx, Or.inr ht⟩

theorem disjoint_fiedlerZeroSet_compl (Γ : SignedHypergraph V) (f : V → ℝ) :
    Disjoint (Γ.fiedlerZeroSet f) (Γ.fiedlerZeroComplement f) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hall | hnt⟩ ⟨-, ht, e, he, hxe, y, hye, hfy⟩
  · exact hfy (hall e he hxe y hye)
  · exact hnt ht

end Defs

/-! ### 2. Tree-Like Vertex Characterization and Proposition 5.3 -/

section TreeLikeProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induceHypergraph_erase_adj_iff (Γ : SignedHypergraph V) (x u v : V) :
    (Γ.induceHypergraph (Finset.univ.erase x)).Adj u v ↔
      u ≠ x ∧ v ≠ x ∧ ∃ e ∈ Γ.edges, u ∈ e ∧ v ∈ e := by
  constructor
  · rintro ⟨_, ⟨e', he', rfl⟩, hu, hv⟩
    rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
    obtain ⟨⟨e, he, rfl⟩, -⟩ := he'
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      at hu hv
    exact ⟨hu.2, hv.2, e, he, hu.1, hv.1⟩
  · rintro ⟨hux, hvx, e, he, hue, hve⟩
    refine ⟨((e ∩ Finset.univ.erase x : Finset V) : Set V), ⟨e ∩ Finset.univ.erase x, ?_, rfl⟩,
      ?_, ?_⟩
    · rw [induceEdges_def, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨e, he, rfl⟩, ⟨u, Finset.mem_inter.mpr ⟨hue, Finset.mem_erase.mpr ⟨hux, by simp⟩⟩⟩⟩
    · simp [hue, hux]
    · simp [hve, hvx]

private lemma induceHypergraph_erase_vertReachable_imp (Γ : SignedHypergraph V) (x : V) {u v : V}
    (h : (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable u v) :
    Γ.toHypergraph.VertReachable u v := by
  refine ⟨by simp, by simp, ?_⟩
  suffices key : ∀ {a b : V},
      Relation.ReflTransGen (Γ.induceHypergraph (Finset.univ.erase x)).Adj a b →
      Relation.ReflTransGen Γ.toHypergraph.Adj a b from key h.2.2
  intro a b hrel
  induction hrel with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨-, -, e, he, ha, hb⟩ := (induceHypergraph_erase_adj_iff Γ x _ _).mp hadj
    exact ih.tail (Γ.toHypergraph_adj_iff.mpr ⟨e, he, ha, hb⟩)

private lemma vertReachable_of_ne_componentOf_erase (Γ : SignedHypergraph V) (x : V) {u v : V}
    (hu : ¬ Γ.toHypergraph.VertReachable x u) (huv : Γ.toHypergraph.VertReachable u v) :
    (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable u v := by
  have hux : u ≠ x := fun h ↦ hu (h ▸ Hypergraph.VertReachable.refl (by simp))
  have hvx : v ≠ x := fun h ↦ hu (h ▸ huv.symm)
  refine ⟨by simp [induceHypergraph_def, hux], by simp [induceHypergraph_def, hvx], ?_⟩
  suffices ∀ {a b : V}, Relation.ReflTransGen Γ.toHypergraph.Adj a b →
      ¬ Γ.toHypergraph.VertReachable x a →
      Relation.ReflTransGen (Γ.induceHypergraph (Finset.univ.erase x)).Adj a b from
    this huv.2.2 hu
  intro a b hr ha
  induction hr with
  | refl => exact .refl
  | @tail c d hbc hadj ih =>
    have hac : Γ.toHypergraph.VertReachable a c := ⟨by simp, by simp, hbc⟩
    have hc : ¬ Γ.toHypergraph.VertReachable x c := fun hxc ↦ ha (hxc.trans hac.symm)
    have hcd : Γ.toHypergraph.VertReachable c d := Hypergraph.VertReachable.of_adj hadj
    have hd : ¬ Γ.toHypergraph.VertReachable x d := fun hxd ↦ hc (hxd.trans hcd.symm)
    have hcx : c ≠ x := fun h ↦ hc (h ▸ Hypergraph.VertReachable.refl (by simp))
    have hdx : d ≠ x := fun h ↦ hd (h ▸ Hypergraph.VertReachable.refl (by simp))
    obtain ⟨e, he, hce, hde⟩ := Γ.toHypergraph_adj_iff.mp hadj
    exact ih.tail ((induceHypergraph_erase_adj_iff Γ x c d).mpr ⟨hcx, hdx, e, he, hce, hde⟩)

private lemma exists_edge_vertReachable_erase_of_vertReachable (Γ : SignedHypergraph V) (x : V)
    {u : V} (hux : u ≠ x) (hr : Γ.toHypergraph.VertReachable u x) :
    ∃ e ∈ Γ.edges, x ∈ e ∧ ∃ w ∈ e.erase x,
      (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable u w := by
  suffices ∀ {a b : V}, Relation.ReflTransGen Γ.toHypergraph.Adj a b → b = x → a ≠ x →
      ∃ e ∈ Γ.edges, x ∈ e ∧ ∃ w ∈ e.erase x,
        (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable a w from
    this hr.2.2 rfl hux
  intro a b hrel
  refine Relation.ReflTransGen.head_induction_on hrel (fun hbx hax ↦ absurd hbx hax) ?_
  intro a' c hadj hcb ih hbx ha'x
  obtain ⟨e, he, ha'e, hce⟩ := Γ.toHypergraph_adj_iff.mp hadj
  by_cases hxe : x ∈ e
  · exact ⟨e, he, hxe, a', Finset.mem_erase.mpr ⟨ha'x, ha'e⟩,
      Hypergraph.VertReachable.refl (by simp [induceHypergraph_def, ha'x])⟩
  · have hcx : c ≠ x := fun h ↦ hxe (h ▸ hce)
    obtain ⟨e', he', hxe', w, hw, hcw⟩ := ih hbx hcx
    have ha'c : (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable a' c :=
      Hypergraph.VertReachable.of_adj
        ((induceHypergraph_erase_adj_iff Γ x a' c).mpr ⟨ha'x, hcx, e, he, ha'e, hce⟩)
    exact ⟨e', he', hxe', w, hw, ha'c.trans hcw⟩

/-- Exact characterization of tree-like vertices (Definition 5.2): a vertex `x` is tree-like
if and only if no singleton edge `{x}` belongs to `Γ.edges` and the punctured edges `e \ {x}`
for distinct incident edges `e ∋ x` lie in distinct connected components of `H[V \ {x}]`. -/
theorem isTreeLikeVertex_iff (Γ : SignedHypergraph V) (x : V) :
    Γ.IsTreeLikeVertex x ↔
      (∀ e ∈ Γ.edges, x ∈ e → (e.erase x).Nonempty) ∧
      (∀ e₁ ∈ Γ.edges, ∀ e₂ ∈ Γ.edges, x ∈ e₁ → x ∈ e₂ → e₁ ≠ e₂ →
        ∀ u ∈ e₁.erase x, ∀ v ∈ e₂.erase x,
          ¬ (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable u v) := by
  classical
  let H := Γ.toHypergraph
  let Hx := Γ.induceHypergraph (Finset.univ.erase x)
  let Cx : Set V := H.componentOf x
  let C_other : Set (Set V) := H.components \ {Cx}
  let C_sub : Set (Set V) := {K ∈ Hx.components | K ⊆ Cx}
  have hCx_mem : Cx ∈ H.components := H.componentOf_mem_components (by simp [H])
  have hHx_part : Hx.components = C_other ∪ C_sub := by
    ext K
    simp only [Set.mem_union, C_other, C_sub, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hK
      obtain ⟨u, huV, rfl⟩ := Hypergraph.mem_components_iff.mp hK
      have hux : u ≠ x := by simpa [Hx, induceHypergraph_def] using huV
      by_cases hreach : H.VertReachable x u
      · right
        refine ⟨hK, fun v hv ↦ ?_⟩
        exact Hypergraph.mem_componentOf_iff.mpr
          (hreach.trans (induceHypergraph_erase_vertReachable_imp Γ x
            (Hypergraph.mem_componentOf_iff.mp hv)))
      · left
        have heq : Hx.componentOf u = H.componentOf u := by
          ext v
          simp only [Hypergraph.mem_componentOf_iff]
          exact ⟨induceHypergraph_erase_vertReachable_imp Γ x,
            vertReachable_of_ne_componentOf_erase Γ x hreach⟩
        rw [heq]
        refine ⟨H.componentOf_mem_components (by simp [H]), fun hEq ↦ hreach ?_⟩
        exact (H.componentOf_eq_componentOf_iff (by simp [H])).mp hEq.symm
    · rintro (⟨hK, hne⟩ | ⟨hK, -⟩)
      · obtain ⟨u, -, rfl⟩ := Hypergraph.mem_components_iff.mp hK
        have hreach : ¬ H.VertReachable x u := fun hr ↦
          hne ((H.componentOf_eq_componentOf_iff (by simp [H])).mpr hr).symm
        have hux : u ≠ x := fun h ↦ hreach (h ▸ Hypergraph.VertReachable.refl (by simp [H]))
        have heq : Hx.componentOf u = H.componentOf u := by
          ext v
          simp only [Hypergraph.mem_componentOf_iff]
          exact ⟨induceHypergraph_erase_vertReachable_imp Γ x,
            vertReachable_of_ne_componentOf_erase Γ x hreach⟩
        rw [← heq]
        exact Hx.componentOf_mem_components (by simp [Hx, induceHypergraph_def, hux])
      · exact hK
  have hdisj : Disjoint C_other C_sub := by
    rw [Set.disjoint_left]
    rintro K ⟨hK, hne⟩ ⟨hKx, hsub⟩
    obtain ⟨u, huK⟩ := Hx.nonempty_of_mem_components hKx
    have h1 : H.componentOf u = K := H.componentOf_eq_of_mem_components hK huK
    have h2 : H.componentOf u = Cx := H.componentOf_eq_of_mem_components hCx_mem (hsub huK)
    exact hne (h1.symm.trans h2)
  have hcard_eq : Hx.componentCount + 1 = Γ.componentCount + C_sub.ncard := by
    have hfin1 : C_other.Finite := Set.toFinite _
    have hfin2 : C_sub.Finite := Set.toFinite _
    have hfinH : H.components.Finite := Set.toFinite _
    have hnc1 : Hx.componentCount = C_other.ncard + C_sub.ncard := by
      rw [Hypergraph.componentCount_def, hHx_part, Set.ncard_union_eq hdisj hfin1 hfin2]
    have hnc2 : C_other.ncard + 1 = Γ.componentCount := by
      rw [componentCount_def, Hypergraph.componentCount_def]
      change C_other.ncard + 1 = H.components.ncard
      have hdiff : C_other.ncard = H.components.ncard - 1 := by
        simpa [C_other] using Set.ncard_sdiff_singleton_of_mem hCx_mem
      have hpos : 0 < H.components.ncard := (Set.ncard_pos hfinH).mpr ⟨Cx, hCx_mem⟩
      omega
    omega
  let incE : Finset (Finset V) := Γ.edges.filter (x ∈ ·)
  let incE_ne : Finset (Finset V) := incE.filter fun e ↦ (e.erase x).Nonempty
  have hdeg_eq : Γ.degree x = incE.card := by
    rw [degree_def]
    exact congrArg Finset.card (by ext e; simp [incE])
  let mapE : {e : Finset V // e ∈ incE_ne} → Set V := fun e ↦
    Hx.componentOf ((Finset.mem_filter.mp e.2).2.choose)
  have hmapE_eq : ∀ (e : {e : Finset V // e ∈ incE_ne}) {w : V}, w ∈ e.1.erase x →
      mapE e = Hx.componentOf w := by
    intro e w hw
    have hspec := (Finset.mem_filter.mp e.2).2.choose_spec
    have heE : e.1 ∈ Γ.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).1
    have h1 : (Finset.mem_filter.mp e.2).2.choose ≠ x := (Finset.mem_erase.mp hspec).1
    have h2 : w ≠ x := (Finset.mem_erase.mp hw).1
    exact (Hx.componentOf_eq_componentOf_iff (by simp [Hx, induceHypergraph_def, h1])).mpr
      (Hypergraph.VertReachable.of_adj ((induceHypergraph_erase_adj_iff Γ x _ _).mpr
        ⟨h1, h2, e.1, heE, (Finset.mem_erase.mp hspec).2, (Finset.mem_erase.mp hw).2⟩))
  have hmapE_mem : ∀ e : {e : Finset V // e ∈ incE_ne}, mapE e ∈ C_sub := by
    intro e
    have hspec := (Finset.mem_filter.mp e.2).2.choose_spec
    have he_inc := Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1
    have h1 : (Finset.mem_filter.mp e.2).2.choose ≠ x := (Finset.mem_erase.mp hspec).1
    refine ⟨Hx.componentOf_mem_components (by simp [Hx, induceHypergraph_def, h1]), fun v hv ↦ ?_⟩
    have hxv : H.VertReachable x (Finset.mem_filter.mp e.2).2.choose :=
      Hypergraph.VertReachable.of_adj (Γ.toHypergraph_adj_iff.mpr
        ⟨e.1, he_inc.1, he_inc.2, (Finset.mem_erase.mp hspec).2⟩)
    exact Hypergraph.mem_componentOf_iff.mpr
      (hxv.trans (induceHypergraph_erase_vertReachable_imp Γ x
        (Hypergraph.mem_componentOf_iff.mp hv)))
  have hmapE_surj : Set.range mapE = C_sub := by
    ext K
    constructor
    · rintro ⟨e, rfl⟩
      exact hmapE_mem e
    · intro hK
      obtain ⟨u, huV, rfl⟩ := Hypergraph.mem_components_iff.mp hK.1
      have hux : u ≠ x := by simpa [Hx, induceHypergraph_def] using huV
      have huCx : u ∈ Cx := hK.2 (Hx.mem_componentOf_self huV)
      have hrux : H.VertReachable u x := (Hypergraph.mem_componentOf_iff.mp huCx).symm
      obtain ⟨e, heE, hxe, w, hwe, huw⟩ :=
        exists_edge_vertReachable_erase_of_vertReachable Γ x hux hrux
      have he_ne : e ∈ incE_ne :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hxe⟩, ⟨w, hwe⟩⟩
      refine ⟨⟨e, he_ne⟩, ?_⟩
      rw [hmapE_eq ⟨e, he_ne⟩ hwe]
      exact ((Hx.componentOf_eq_componentOf_iff huV).mpr huw).symm
  have hCsub_le : C_sub.ncard ≤ incE_ne.card := by
    rw [← hmapE_surj, ← Set.image_univ]
    have h := Set.ncard_image_le (f := mapE) (s := Set.univ) (Set.finite_univ)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] using h
  have hine_le : incE_ne.card ≤ incE.card := Finset.card_filter_le _ _
  rw [isTreeLikeVertex_def]
  have hiff_card : ((Hx.componentCount : ℤ) + 1 = (Γ.componentCount : ℤ) + (Γ.degree x : ℤ)) ↔
      C_sub.ncard = incE.card := by
    rw [hdeg_eq]
    omega
  rw [hiff_card]
  constructor
  · intro heq
    have hne_eq : incE_ne.card = incE.card := by omega
    have hsub_eq : incE_ne = incE := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by omega)
    have hnonempty : ∀ e ∈ Γ.edges, x ∈ e → (e.erase x).Nonempty := by
      intro e he hxe
      have hmem : e ∈ incE_ne := hsub_eq ▸ Finset.mem_filter.mpr ⟨he, hxe⟩
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨hnonempty, fun e₁ he₁ e₂ he₂ hx₁ hx₂ hne u hu v hv hr ↦ ?_⟩
    have hcard_img : (mapE '' Set.univ).ncard =
        (Set.univ : Set {e : Finset V // e ∈ incE_ne}).ncard := by
      rw [Set.image_univ, hmapE_surj, heq, ← hne_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_coe]
    have hinj : Function.Injective mapE := by
      have hbij := Set.injOn_of_ncard_image_eq hcard_img Set.finite_univ
      intro a b hab
      exact hbij (Set.mem_univ a) (Set.mem_univ b) hab
    have hm1 : e₁ ∈ incE_ne := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₁, hx₁⟩, ⟨u, hu⟩⟩
    have hm2 : e₂ ∈ incE_ne := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₂, hx₂⟩, ⟨v, hv⟩⟩
    have hmap_eq : mapE ⟨e₁, hm1⟩ = mapE ⟨e₂, hm2⟩ := by
      rw [hmapE_eq ⟨e₁, hm1⟩ hu, hmapE_eq ⟨e₂, hm2⟩ hv]
      exact (Hx.componentOf_eq_componentOf_iff
        (by simp [Hx, induceHypergraph_def, (Finset.mem_erase.mp hu).1])).mpr hr
    exact hne (congrArg Subtype.val (hinj hmap_eq))
  · rintro ⟨hnonempty, hdisj_e⟩
    have hsub_eq : incE_ne = incE := by
      ext e
      simp only [incE_ne, incE, Finset.mem_filter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnonempty e h.1 h.2⟩⟩
    have hinj : Function.Injective mapE := by
      intro a b hab
      by_contra hne
      have ha_inc := Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1
      have hb_inc := Finset.mem_filter.mp (Finset.mem_filter.mp b.2).1
      have hu := (Finset.mem_filter.mp a.2).2.choose_spec
      have hv := (Finset.mem_filter.mp b.2).2.choose_spec
      have hux : (Finset.mem_filter.mp a.2).2.choose ≠ x := (Finset.mem_erase.mp hu).1
      have hr : Hx.VertReachable (Finset.mem_filter.mp a.2).2.choose
          (Finset.mem_filter.mp b.2).2.choose :=
        (Hx.componentOf_eq_componentOf_iff (by simp [Hx, induceHypergraph_def, hux])).mp hab
      exact hdisj_e a.1 ha_inc.1 b.1 hb_inc.1 ha_inc.2 hb_inc.2
        (fun h ↦ hne (Subtype.ext h)) _ hu _ hv hr
    rw [← hmapE_surj, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_coe, hsub_eq]

/-- **Proposition 5.3(i)**: If `x` is a tree-like vertex in `Γ` and `y ≠ x`, then `x` remains a
tree-like vertex in `Γ.deleteVertexEdges y` (`H \ {y}`). -/
theorem isTreeLikeVertex_deleteVertexEdges (Γ : SignedHypergraph V) {x y : V} (hxy : x ≠ y)
    (hx : Γ.IsTreeLikeVertex x) :
    (Γ.deleteVertexEdges y).IsTreeLikeVertex ⟨x, hxy⟩ := by
  classical
  obtain ⟨hne_e, hdisj_e⟩ := (Γ.isTreeLikeVertex_iff x).mp hx
  rw [(Γ.deleteVertexEdges y).isTreeLikeVertex_iff ⟨x, hxy⟩]
  refine ⟨?_, ?_⟩
  · intro e he hxe
    obtain ⟨e₀, he₀, hy₀, rfl⟩ := (Γ.mem_deleteVertexEdges_edges_iff y).mp he
    have hx0 : x ∈ e₀ := by simpa using hxe
    obtain ⟨w, hw⟩ := hne_e e₀ he₀ hx0
    have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
    have hwe₀ : w ∈ e₀ := (Finset.mem_erase.mp hw).2
    have hwy : w ≠ y := fun h ↦ hy₀ (h ▸ hwe₀)
    refine ⟨⟨w, hwy⟩, Finset.mem_erase.mpr ⟨fun h ↦ hwx (congrArg Subtype.val h), ?_⟩⟩
    simpa using hwe₀
  · intro e₁ he₁ e₂ he₂ hx₁ hx₂ hne u hu v hv hr
    obtain ⟨e₁₀, he₁₀, hy₁₀, rfl⟩ := (Γ.mem_deleteVertexEdges_edges_iff y).mp he₁
    obtain ⟨e₂₀, he₂₀, hy₂₀, rfl⟩ := (Γ.mem_deleteVertexEdges_edges_iff y).mp he₂
    have hne₀ : e₁₀ ≠ e₂₀ := fun h ↦ hne (by subst h; rfl)
    have hx₁₀ : x ∈ e₁₀ := by simpa using hx₁
    have hx₂₀ : x ∈ e₂₀ := by simpa using hx₂
    have hu₀ : u.1 ∈ e₁₀.erase x := Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
        by simpa using (Finset.mem_erase.mp hu).2⟩
    have hv₀ : v.1 ∈ e₂₀.erase x := Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h),
        by simpa using (Finset.mem_erase.mp hv).2⟩
    have hr₀ : (Γ.induceHypergraph (Finset.univ.erase x)).VertReachable u.1 v.1 := by
      refine ⟨by simp [induceHypergraph_def, (Finset.mem_erase.mp hu₀).1],
        by simp [induceHypergraph_def, (Finset.mem_erase.mp hv₀).1], ?_⟩
      suffices key : ∀ {a b : {w : V // w ≠ y}},
          Relation.ReflTransGen
            ((Γ.deleteVertexEdges y).induceHypergraph (Finset.univ.erase ⟨x, hxy⟩)).Adj a b →
          Relation.ReflTransGen (Γ.induceHypergraph (Finset.univ.erase x)).Adj a.1 b.1 from
        key hr.2.2
      intro a b hrel
      induction hrel with
      | refl => exact .refl
      | tail _ hadj ih =>
        obtain ⟨ha_ne, hb_ne, e', he', hae', hbe'⟩ :=
          (induceHypergraph_erase_adj_iff (Γ.deleteVertexEdges y) ⟨x, hxy⟩ _ _).mp hadj
        obtain ⟨f₀, hf₀, -, rfl⟩ := (Γ.mem_deleteVertexEdges_edges_iff y).mp he'
        exact ih.tail ((induceHypergraph_erase_adj_iff Γ x _ _).mpr
          ⟨fun h ↦ ha_ne (Subtype.ext h), fun h ↦ hb_ne (Subtype.ext h),
            f₀, hf₀, by simpa using hae', by simpa using hbe'⟩)
    exact hdisj_e e₁₀ he₁₀ e₂₀ he₂₀ hx₁₀ hx₂₀ hne₀ u.1 hu₀ v.1 hv₀ hr₀

/-- **Proposition 5.3(ii) counterexample**: On the `3`-vertex path graph `P₃` (`0 - 1 - 2`),
vertex `1` is tree-like with `deg(1) = 2`, `l(P₃) = 0`, and both the induced subhypergraph on
`V \ {1}` (Definition 2.3) and `P₃.deleteVertexEdges 1` have cyclomatic number `0 ≠ 0 + 2`. -/
theorem cyclomaticNum_induceCompl_counterexample :
    ∃ (Γ : SignedHypergraph (Fin 3)) (y : Fin 3),
      Γ.IsTreeLikeVertex y ∧ 0 < Γ.degree y ∧ Γ.cyclomaticNum = 0 ∧
      ((∑ e ∈ Γ.induceEdges (Finset.univ.erase y), ((e.card : ℤ) - 1)) -
        ((Finset.univ.erase y).card : ℤ) +
        ((Γ.induceHypergraph (Finset.univ.erase y)).componentCount : ℤ)) ≠
        Γ.cyclomaticNum + (Γ.degree y : ℤ) ∧
      (Γ.deleteVertexEdges y).cyclomaticNum ≠ Γ.cyclomaticNum + (Γ.degree y : ℤ) := by
  let e₀₁ : Finset (Fin 3) := {0, 1}
  let e₁₂ : Finset (Fin 3) := {1, 2}
  let Γ : SignedHypergraph (Fin 3) :=
    { edges := {e₀₁, e₁₂}
      incidenceSign := fun v e ↦ if e ∈ ({e₀₁, e₁₂} : Finset (Finset (Fin 3))) ∧ v ∈ e then 1 else 0
      incidenceSign_mem := fun e he v hv ↦ by left; simp [he, hv]
      incidenceSign_eq_zero_of_notMem := fun e v h ↦ by simp only [h, ↓reduceIte] }
  have hc_full : Γ.componentCount = 1 := by
    rw [componentCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one,
      Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    have h01 : Γ.toHypergraph.VertReachable 0 1 :=
      Hypergraph.VertReachable.of_mem_edgeSet ((Γ.coe_mem_toHypergraph_edgeSet_iff e₀₁).mpr
        (by simp [Γ])) (by simp [e₀₁]) (by simp [e₀₁])
    have h12 : Γ.toHypergraph.VertReachable 1 2 :=
      Hypergraph.VertReachable.of_mem_edgeSet ((Γ.coe_mem_toHypergraph_edgeSet_iff e₁₂).mpr
        (by simp [Γ])) (by simp [e₁₂]) (by simp [e₁₂])
    have h1x : ∀ x : Fin 3, Γ.toHypergraph.VertReachable 1 x := fun x ↦ by
      fin_cases x
      · exact h01.symm
      · exact Hypergraph.VertReachable.refl (by simp)
      · exact h12
    exact (h1x u).symm.trans (h1x v)
  have hd1 : Γ.degree 1 = 2 := by
    rw [degree_def]
    have hfilt : (Γ.edges.filter (1 ∈ ·)) = {e₀₁, e₁₂} := by
      ext e
      simp only [Γ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, by simp [he, e₀₁]⟩)
        (fun he ↦ ⟨Or.inr he, by simp [he, e₁₂]⟩)⟩
    exact (congrArg Finset.card (by convert hfilt)).trans (Finset.card_pair (by decide))
  have hH'_adj_eq : ∀ u v : Fin 3,
      (Γ.induceHypergraph (Finset.univ.erase 1)).Adj u v → u = v := by
    intro u v hadj
    obtain ⟨hu1, hv1, e, he, hue, hve⟩ := (induceHypergraph_erase_adj_iff Γ 1 u v).mp hadj
    have he' : e = e₀₁ ∨ e = e₁₂ := by simpa [Γ] using he
    rcases he' with rfl | rfl
    · fin_cases u <;> fin_cases v <;> simp_all [e₀₁]
    · fin_cases u <;> fin_cases v <;> simp_all [e₁₂]
  have hH'_reach : ∀ u v : Fin 3,
      (Γ.induceHypergraph (Finset.univ.erase 1)).VertReachable u v → u = v := by
    rintro u v ⟨-, -, hrel⟩
    induction hrel with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hH'_adj_eq _ _ hadj)
  have hc_ind : (Γ.induceHypergraph (Finset.univ.erase 1)).componentCount = 2 := by
    let H' := Γ.induceHypergraph (Finset.univ.erase 1)
    have hcomp_eq : ∀ u : Fin 3, u ≠ 1 → H'.componentOf u = {u} := fun u hu ↦ by
      ext v
      simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ (hH'_reach u v hr).symm, fun hv ↦ by
        subst hv
        exact Hypergraph.VertReachable.refl (by simp [H', induceHypergraph_def, hu])⟩
    have hcomps : H'.components = {{(0 : Fin 3)}, {(2 : Fin 3)}} := by
      ext C
      simp only [Hypergraph.mem_components_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu1 : u ≠ 1 := by simpa [H', induceHypergraph_def] using hu
        rw [hcomp_eq u hu1]
        fin_cases u
        · left; rfl
        · exact (hu1 rfl).elim
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [H', induceHypergraph_def], hcomp_eq 0 (by decide)⟩
        · exact ⟨2, by simp [H', induceHypergraph_def], hcomp_eq 2 (by decide)⟩
    rw [Hypergraph.componentCount_def, hcomps, Set.ncard_pair (by
      intro h; have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ rfl; simp at this)]
  have hl_full : Γ.cyclomaticNum = 0 := by
    rw [cyclomaticNum_def, hc_full, Fintype.card_fin]
    have hsum : ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) = 2 := by
      change ∑ e ∈ ({e₀₁, e₁₂} : Finset (Finset (Fin 3))), ((e.card : ℤ) - 1) = 2
      rw [Finset.sum_pair (by decide : e₀₁ ≠ e₁₂)]
      have h1 : e₀₁.card = 2 := by decide
      have h2 : e₁₂.card = 2 := by decide
      omega
    omega
  have hind_edges : Γ.induceEdges (Finset.univ.erase 1) = {{0}, {2}} := by
    ext e
    simp only [induceEdges_def, Γ, Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨f, rfl | rfl, rfl⟩, -⟩
      · left; decide
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨⟨e₀₁, Or.inl rfl, by decide⟩, by simp⟩
      · exact ⟨⟨e₁₂, Or.inr rfl, by decide⟩, by simp⟩
  have hdel_edges : (Γ.deleteVertexEdges 1).edges = ∅ := by
    ext e
    simp only [mem_deleteVertexEdges_edges_iff, Γ, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro e₀ (rfl | rfl) hy
    · exact absurd (by simp [e₀₁]) hy
    · exact absurd (by simp [e₁₂]) hy
  have hdel_cc : (Γ.deleteVertexEdges 1).componentCount = 2 := by
    have htriv : (Γ.deleteVertexEdges 1).toHypergraph = Hypergraph.trivialOn Set.univ := by
      ext x
      · simp
      · simp [toHypergraph_def, hdel_edges]
    rw [componentCount_def, htriv, Hypergraph.trivialOn_componentCount, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  refine ⟨Γ, 1, ?_, by omega, hl_full, ?_, ?_⟩
  · rw [isTreeLikeVertex_def, hc_ind, hc_full, hd1]
    norm_num
  · rw [hind_edges, hc_ind, hl_full, hd1]
    have hsum : ∑ e ∈ ({{0}, {2}} : Finset (Finset (Fin 3))), ((e.card : ℤ) - 1) = 0 := by
      rw [Finset.sum_pair (by decide)]
      norm_num
    have hcard : (Finset.univ.erase (1 : Fin 3)).card = 2 := by decide
    omega
  · rw [cyclomaticNum_def, hdel_edges, Finset.sum_empty, hdel_cc, hl_full, hd1,
      Fintype.card_subtype_compl, Fintype.card_fin]
    norm_num

end TreeLikeProperties

section TwoUniformInduce

variable {V : Type*} [DecidableEq V]

/-- On a `2`-uniform signed hypergraph, `induceHypergraph A` and `toHypergraph.induce A` have
identical vertex reachability and component counts (singleton trace edges add no off-diagonal
adjacencies). -/
theorem twoUniform_induceHypergraph_vertReachable_iff (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) {u v : V} :
    (Γ.induceHypergraph A).VertReachable u v ↔
      (Γ.toHypergraph.induce (A : Set V)).VertReachable u v := by
  have hadj_iff : ∀ a b : V, a ≠ b →
      ((Γ.induceHypergraph A).Adj a b ↔ (Γ.toHypergraph.induce (A : Set V)).Adj a b) := by
    intro a b hab
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, ha, hb⟩
      rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
      obtain ⟨⟨e, he, rfl⟩, -⟩ := he'
      simp only [Finset.mem_coe, Finset.mem_inter] at ha hb
      have hsub : ({a, b} : Finset V) ⊆ e := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.elim (fun h ↦ h ▸ ha.1) (fun h ↦ h ▸ hb.1)
      have heq : e = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [h2 e he, Finset.card_pair hab])).symm
      refine ⟨(e : Set V), ⟨(Γ.coe_mem_toHypergraph_edgeSet_iff e).mpr he, ?_⟩, ha.1, hb.1⟩
      intro w hw
      rw [heq] at hw
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.elim (fun h ↦ h ▸ ha.2) (fun h ↦ h ▸ hb.2)
    · rintro ⟨_, ⟨⟨e, he, rfl⟩, hsub⟩, ha, hb⟩
      have heA : e ∩ A = e := Finset.inter_eq_left.mpr (fun w hw ↦ hsub hw)
      refine ⟨(e : Set V), ⟨e, ?_, rfl⟩, ha, hb⟩
      rw [induceEdges_def, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨e, he, heA⟩, ⟨a, ha⟩⟩
  constructor
  · rintro ⟨hu, hv, hrel⟩
    refine ⟨⟨by simp, hu⟩, ⟨by simp, hv⟩, ?_⟩
    clear hv
    induction hrel with
    | refl => exact .refl
    | @tail a b _ hadj ih =>
      by_cases hab : a = b
      · subst hab; exact ih
      · exact ih.tail ((hadj_iff a b hab).mp hadj)
  · rintro ⟨⟨-, hu⟩, ⟨-, hv⟩, hrel⟩
    refine ⟨hu, hv, ?_⟩
    clear hv
    induction hrel with
    | refl => exact .refl
    | @tail a b _ hadj ih =>
      by_cases hab : a = b
      · subst hab; exact ih
      · exact ih.tail ((hadj_iff a b hab).mpr hadj)

theorem twoUniform_induceHypergraph_componentCount_eq (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (A : Finset V) :
    (Γ.induceHypergraph A).componentCount = (Γ.toHypergraph.induce (A : Set V)).componentCount := by
  have hcomps : (Γ.induceHypergraph A).components =
      (Γ.toHypergraph.induce (A : Set V)).components := by
    ext C
    simp only [Hypergraph.mem_components_iff, Hypergraph.induce_vertexSet,
      toHypergraph_vertexSet, Set.univ_inter]
    have hV : (Γ.induceHypergraph A).vertexSet = (A : Set V) := rfl
    rw [hV]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : (Γ.induceHypergraph A).componentOf u =
        (Γ.toHypergraph.induce (A : Set V)).componentOf u := by
      ext v
      simp only [Hypergraph.mem_componentOf_iff]
      exact Γ.twoUniform_induceHypergraph_vertReachable_iff h2 A
    rw [hc]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hcomps]

end TwoUniformInduce

/-! ### 3. Berge's Supertree Characterization and Edge-Difference Linear Independence -/

section SupertreeLeviHelpers

variable {V : Type*}

private lemma leviGraph_connectedComponent_card_eq (Γ : SignedHypergraph V)
    (hne : ∀ e ∈ Γ.edges, e.Nonempty) :
    Nat.card Γ.toHypergraph.leviGraph.ConnectedComponent = Γ.componentCount := by
  classical
  let H := Γ.toHypergraph
  let G := H.leviGraph
  have hHne : H.HasNonemptyEdges := by
    rintro _ ⟨e, he, rfl⟩
    exact hne e he
  let repVert : H.vertexSet ⊕ H.edgeSet → V := fun x ↦
    match x with
    | Sum.inl v => v.1
    | Sum.inr e => (hHne e.1 e.2).choose
  have hrep_reach : ∀ x : H.vertexSet ⊕ H.edgeSet,
      G.Reachable x (Sum.inl ⟨repVert x, by simp [H]⟩) := by
    rintro (v | e)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        (Hypergraph.leviGraph_adj_inr_inl.mpr (hHne e.1 e.2).choose_spec)
  have hG_to_H : ∀ {x y : H.vertexSet ⊕ H.edgeSet},
      G.Reachable x y → H.VertReachable (repVert x) (repVert y) := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact Hypergraph.VertReachable.refl (by simp [H])
    | @cons a b c hadj _ ih =>
      have hab : H.VertReachable (repVert a) (repVert b) := by
        cases a with
        | inl v =>
          cases b with
          | inl _ => exact hadj.elim
          | inr e =>
            exact Hypergraph.VertReachable.of_mem_edgeSet e.2 hadj (hHne e.1 e.2).choose_spec
        | inr e =>
          cases b with
          | inl v =>
            exact Hypergraph.VertReachable.of_mem_edgeSet e.2 (hHne e.1 e.2).choose_spec hadj
          | inr _ => exact hadj.elim
      exact hab.trans ih
  have hH_to_G : ∀ {u v : V}, H.VertReachable u v →
      G.Reachable (Sum.inl ⟨u, by simp [H]⟩) (Sum.inl ⟨v, by simp [H]⟩) := by
    intro u v h
    obtain ⟨w⟩ := Hypergraph.vertReachable_iff_exists_walk.mp h
    exact ⟨w.toLeviWalk⟩
  let toComp : G.ConnectedComponent → H.components :=
    Quot.lift (fun x ↦ ⟨H.componentOf (repVert x), H.componentOf_mem_components (by simp [H])⟩)
      fun x y hr ↦ Subtype.ext ((H.componentOf_eq_componentOf_iff (by simp [H])).mpr (hG_to_H hr))
  have hbij : Function.Bijective toComp := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ y =>
          have hcomp : H.componentOf (repVert x) = H.componentOf (repVert y) :=
            congrArg Subtype.val heq
          have hrH : H.VertReachable (repVert x) (repVert y) :=
            (H.componentOf_eq_componentOf_iff (by simp [H])).mp hcomp
          exact SimpleGraph.ConnectedComponent.sound
            ((hrep_reach x).trans ((hH_to_G hrH).trans (hrep_reach y).symm))
    · rintro ⟨C, hC⟩
      obtain ⟨u, -, rfl⟩ := Hypergraph.mem_components_iff.mp hC
      exact ⟨G.connectedComponentMk (Sum.inl ⟨u, by simp [H]⟩), Subtype.ext rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective toComp hbij), Nat.card_coe_set_eq, componentCount_def,
    Hypergraph.componentCount_def]

private lemma leviGraph_edgeFinset_card_eq (Γ : SignedHypergraph V)
    [Fintype Γ.toHypergraph.leviGraph.edgeSet] :
    Γ.toHypergraph.leviGraph.edgeFinset.card = ∑ e ∈ Γ.edges, e.card := by
  classical
  let H := Γ.toHypergraph
  let G := H.leviGraph
  let pairType := Σ e : Γ.edges, {v : V // v ∈ e.1}
  let toEdge : pairType → G.edgeSet := fun ⟨e, v⟩ ↦
    ⟨s(Sum.inl ⟨v.1, by simp [H]⟩,
        Sum.inr ⟨(e.1 : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e.1).mpr e.2⟩),
      v.2⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, v₁⟩ ⟨e₂, v₂⟩ heq
      have hs := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases hs with ⟨hv, he⟩ | ⟨habs, -⟩
      · have hv' : v₁.1 = v₂.1 := congrArg Subtype.val (Sum.inl.inj hv)
        have he' : e₁.1 = e₂.1 := Finset.coe_injective (congrArg Subtype.val (Sum.inr.inj he))
        have he_sub : e₁ = e₂ := Subtype.ext he'
        subst he_sub
        exact congrArg (Sigma.mk e₁) (Subtype.ext hv')
      · cases habs
    · rintro ⟨m, hm⟩
      induction m using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp hm
        cases a with
        | inl v =>
          cases b with
          | inl _ => exact hadj.elim
          | inr e =>
            have hve : v.1 ∈ e.1 := hadj
            obtain ⟨e₀, he₀, heeq⟩ := e.2
            have hv0 : v.1 ∈ e₀ := Finset.mem_coe.mp (heeq ▸ hve)
            have he_sub : (⟨(e₀ : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e₀).mpr he₀⟩ :
                H.edgeSet) = e := Subtype.ext heeq
            refine ⟨⟨⟨e₀, he₀⟩, ⟨v.1, hv0⟩⟩, Subtype.ext ?_⟩
            change s(Sum.inl ⟨v.1, by simp [H]⟩,
                Sum.inr ⟨(e₀ : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e₀).mpr he₀⟩) =
              s(Sum.inl v, Sum.inr e)
            rw [he_sub]
        | inr e =>
          cases b with
          | inl v =>
            have hve : v.1 ∈ e.1 := hadj
            obtain ⟨e₀, he₀, heeq⟩ := e.2
            have hv0 : v.1 ∈ e₀ := Finset.mem_coe.mp (heeq ▸ hve)
            have he_sub : (⟨(e₀ : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e₀).mpr he₀⟩ :
                H.edgeSet) = e := Subtype.ext heeq
            refine ⟨⟨⟨e₀, he₀⟩, ⟨v.1, hv0⟩⟩, Subtype.ext ?_⟩
            change s(Sum.inl ⟨v.1, by simp [H]⟩,
                Sum.inr ⟨(e₀ : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e₀).mpr he₀⟩) =
              s(Sum.inr e, Sum.inl v)
            rw [he_sub, Sym2.eq_swap]
          | inr _ => exact hadj.elim
  have hcard : Fintype.card G.edgeSet = Fintype.card pairType :=
    (Fintype.card_congr (Equiv.ofBijective toEdge hbij)).symm
  rw [← SimpleGraph.edgeFinset_card] at hcard
  rw [hcard, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.univ_eq_attach, Finset.sum_attach Γ.edges (fun e ↦ e.card)]

end SupertreeLeviHelpers

section SupertreeFintype

variable {V : Type*} [Fintype V]

/-- **Hyperforest cyclomatic characterization**: a finite signed hypergraph with nonempty
hyperedges is Berge acyclic if and only if `Γ.cyclomaticNum = 0`. -/
theorem isAcyclic_iff_cyclomaticNum_eq_zero (Γ : SignedHypergraph V)
    (hne : ∀ e ∈ Γ.edges, e.Nonempty) :
    Γ.toHypergraph.IsAcyclic ↔ Γ.cyclomaticNum = 0 := by
  classical
  let H := Γ.toHypergraph
  let G := H.leviGraph
  have hV : Fintype.card (H.vertexSet ⊕ H.edgeSet) = Fintype.card V + Γ.edges.card := by
    rw [Fintype.card_sum]
    have h1 : Fintype.card H.vertexSet = Fintype.card V :=
      Fintype.card_congr (Equiv.Set.univ V)
    have h2 : Fintype.card H.edgeSet = Γ.edges.card := by
      let f : Γ.edges → H.edgeSet := fun e ↦
        ⟨(e.1 : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e.1).mpr e.2⟩
      have hbij : Function.Bijective f :=
        ⟨fun a b hab ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val hab)),
          fun ⟨s, hs⟩ ↦ by
            obtain ⟨e, he, rfl⟩ := hs
            exact ⟨⟨e, he⟩, rfl⟩⟩
      simpa [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
    omega
  have hE : G.edgeFinset.card = ∑ e ∈ Γ.edges, e.card := leviGraph_edgeFinset_card_eq Γ
  have hC : Nat.card G.ConnectedComponent = Γ.componentCount :=
    leviGraph_connectedComponent_card_eq Γ hne
  have hcyc : (G.cyclomaticNumber : ℤ) = Γ.cyclomaticNum := by
    have hadd := G.cyclomaticNumber_add_card_verts
    rw [hV, hE, hC] at hadd
    rw [cyclomaticNum_def]
    have hsum : (∑ e ∈ Γ.edges, ((e.card : ℤ) - 1)) =
        ((∑ e ∈ Γ.edges, e.card : ℕ) : ℤ) - (Γ.edges.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_sum]
    omega
  rw [Hypergraph.isAcyclic_iff_leviGraph_isAcyclic,
    ← SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic]
  exact ⟨fun h ↦ by rw [← hcyc, h]; rfl, fun h ↦ Int.ofNat.inj (hcyc.trans h)⟩

/-- Every finite signed hypergraph with nonempty hyperedges has `0 ≤ Γ.cyclomaticNum`. -/
theorem cyclomaticNum_nonneg (Γ : SignedHypergraph V) (hne : ∀ e ∈ Γ.edges, e.Nonempty) :
    0 ≤ Γ.cyclomaticNum := by
  classical
  let H := Γ.toHypergraph
  let G := H.leviGraph
  have hV : Fintype.card (H.vertexSet ⊕ H.edgeSet) = Fintype.card V + Γ.edges.card := by
    rw [Fintype.card_sum]
    have h1 : Fintype.card H.vertexSet = Fintype.card V :=
      Fintype.card_congr (Equiv.Set.univ V)
    have h2 : Fintype.card H.edgeSet = Γ.edges.card := by
      let f : Γ.edges → H.edgeSet := fun e ↦
        ⟨(e.1 : Set V), (Γ.coe_mem_toHypergraph_edgeSet_iff e.1).mpr e.2⟩
      have hbij : Function.Bijective f :=
        ⟨fun a b hab ↦ Subtype.ext (Finset.coe_injective (congrArg Subtype.val hab)),
          fun ⟨s, hs⟩ ↦ by obtain ⟨e, he, rfl⟩ := hs; exact ⟨⟨e, he⟩, rfl⟩⟩
      simpa [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
    omega
  have hle := SimpleGraph.card_verts_le_card_edgeFinset_add_card_connectedComponent G
  rw [hV, leviGraph_edgeFinset_card_eq Γ, leviGraph_connectedComponent_card_eq Γ hne] at hle
  rw [cyclomaticNum_def]
  have hsum : (∑ e ∈ Γ.edges, ((e.card : ℤ) - 1)) =
      ((∑ e ∈ Γ.edges, e.card : ℕ) : ℤ) - (Γ.edges.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_sum]
  omega

/-- **Berge's supertree characterization (1976)**: a connected signed hypergraph with nonempty
hyperedges is a supertree if and only if `∑_{e ∈ E} (|e| - 1) = |V| - 1`. -/
theorem isSupertree_iff_sum_card_sub_one (Γ : SignedHypergraph V) (hconn : Γ.IsConnected)
    (hne : ∀ e ∈ Γ.edges, e.Nonempty) :
    Γ.IsSupertree ↔ ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) = (Fintype.card V : ℤ) - 1 := by
  have hHne : Γ.toHypergraph.HasNonemptyEdges := by
    rintro _ ⟨e, he, rfl⟩
    exact hne e he
  have hc : Γ.componentCount = 1 :=
    (Hypergraph.isConnected_iff_componentCount_eq_one Γ.toHypergraph).mp hconn
  rw [isSupertree_def, Hypergraph.isHypertree_def, ← isConnected_def]
  simp only [hconn, hHne, true_and, Γ.isAcyclic_iff_cyclomaticNum_eq_zero hne, cyclomaticNum_def,
    hc, Nat.cast_one]
  constructor <;> intro h <;> linarith

end SupertreeFintype

section EdgeDiffSimpleGraph

variable {V : Type*} [Fintype V]

/-- Linear independence of edge-difference linear forms in any finite acyclic simple graph. -/
theorem simpleGraph_isAcyclic_edgeDiff_linearIndependent (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (u v : G.edgeFinset → V)
    (huv : ∀ e : G.edgeFinset, s(u e, v e) = e.1) :
    LinearIndependent ℝ
      (fun (e : G.edgeFinset) ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (u e) -
          LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (v e))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne_all
  push Not at hne_all
  let S : Finset G.edgeFinset := Finset.univ.filter fun e ↦ c e ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hne_all
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  let F : SimpleGraph V :=
    { Adj := fun a b ↦ ∃ e ∈ S, s(a, b) = e.1
      symm := ⟨fun a b ⟨e, he, h⟩ ↦ ⟨e, he, Sym2.eq_swap.trans h⟩⟩
      loopless := ⟨fun a ⟨e, _, h⟩ ↦ by
        have hadj : G.Adj a a := G.mem_edgeSet.mp (h ▸ G.mem_edgeFinset.mp e.2)
        exact G.loopless.irrefl a hadj⟩ }
  have hF_le : F ≤ G := fun a b ⟨e, _, h⟩ ↦
    G.mem_edgeSet.mp (h ▸ G.mem_edgeFinset.mp e.2)
  have hF_acyc : F.IsAcyclic := hG.anti hF_le
  obtain ⟨e₀, he₀S⟩ := hSne
  have he₀_adj : F.Adj (u e₀) (v e₀) := ⟨e₀, he₀S, huv e₀⟩
  let C : F.ConnectedComponent := F.connectedComponentMk (u e₀)
  have hC_tree : C.toSimpleGraph.IsTree := hF_acyc.isTree_connectedComponent C
  have hC_nontriv : Nontrivial C.supp := by
    have hu_mem : u e₀ ∈ C.supp := rfl
    have hv_mem : v e₀ ∈ C.supp :=
      SimpleGraph.ConnectedComponent.sound he₀_adj.reachable.symm
    have huv_ne : u e₀ ≠ v e₀ := he₀_adj.ne
    exact ⟨⟨⟨u e₀, hu_mem⟩, ⟨v e₀, hv_mem⟩, fun h ↦ huv_ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨z, _, _, hz_deg, _⟩ := hC_tree.exists_ne_and_degree_eq_one
  have hz_degF : F.degree z.1 = 1 := by
    have hbij : F.neighborFinset z.1 =
        (C.toSimpleGraph.neighborFinset z).image Subtype.val := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      constructor
      · intro hadj
        have hwC : w ∈ C.supp := by
          have hzC : F.connectedComponentMk z.1 = C := z.2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hzC]
          exact SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
        exact ⟨⟨w, hwC⟩, hadj, rfl⟩
      · rintro ⟨⟨w, _⟩, hadj, rfl⟩
        exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree, hz_deg]
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree] : (F.neighborFinset z.1).card = 1)
  have hzw₀ : F.Adj z.1 w₀ :=
    (SimpleGraph.mem_neighborFinset F z.1 w₀).mp (hw₀ ▸ Finset.mem_singleton_self _)
  obtain ⟨e₁, he₁S, he₁_eq⟩ := hzw₀
  have huniq : ∀ e ∈ S, z.1 ∈ e.1 → e = e₁ := by
    intro e heS hz_in
    rw [← huv e] at hz_in
    have hmem : z.1 = u e ∨ z.1 = v e := Sym2.mem_iff.mp hz_in
    have hother : ∃ w, F.Adj z.1 w ∧ s(z.1, w) = e.1 := by
      rcases hmem with hzu | hzv
      · refine ⟨v e, ⟨e, heS, ?_⟩, ?_⟩ <;> rw [hzu, huv e]
      · refine ⟨u e, ⟨e, heS, ?_⟩, ?_⟩ <;> rw [hzv, Sym2.eq_swap, huv e]
    obtain ⟨w, hzw, hse⟩ := hother
    have hw_eq : w = w₀ := Finset.mem_singleton.mp
      (hw₀ ▸ (SimpleGraph.mem_neighborFinset F z.1 w).mpr hzw)
    exact Subtype.ext (hse.symm.trans (hw_eq ▸ he₁_eq))
  let δ : V → ℝ := Pi.single z.1 (1 : ℝ)
  have heval := congrArg (fun φ : (V → ℝ) →ₗ[ℝ] ℝ ↦ φ δ) hc
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.zero_apply] at heval
  have hsum_eq : ∑ e : G.edgeFinset, c e * (δ (u e) - δ (v e)) =
      c e₁ * (δ (u e₁) - δ (v e₁)) := by
    rw [Finset.sum_eq_single e₁]
    · intro e _ hene
      by_cases hce : c e = 0
      · simp [hce]
      · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩
        have hz_not : z.1 ∉ e.1 := fun hmem ↦ hene (huniq e heS hmem)
        rw [← huv e] at hz_not
        have h1 : u e ≠ z.1 := fun h ↦ hz_not (Sym2.mem_iff.mpr (Or.inl h.symm))
        have h2 : v e ≠ z.1 := fun h ↦ hz_not (Sym2.mem_iff.mpr (Or.inr h.symm))
        simp [δ, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · intro h; exact absurd (Finset.mem_univ e₁) h
  rw [hsum_eq] at heval
  have hz_in_e₁ : z.1 ∈ s(u e₁, v e₁) := by
    rw [huv e₁, ← he₁_eq]; exact Sym2.mem_mk_left _ _
  have huv_ne₁ : u e₁ ≠ v e₁ := by
    intro h
    have hadj : G.Adj (u e₁) (v e₁) := by
      rw [← G.mem_edgeSet, huv e₁]
      exact G.mem_edgeFinset.mp e₁.2
    exact hadj.ne h
  have hdiff_ne : δ (u e₁) - δ (v e₁) ≠ 0 := by
    rcases Sym2.mem_iff.mp hz_in_e₁ with hzu | hzv
    · have hu1 : δ (u e₁) = 1 := by simp [δ, ← hzu]
      have hv0 : δ (v e₁) = 0 := by simp [δ, Pi.single_eq_of_ne (hzu ▸ huv_ne₁.symm)]
      linarith
    · have hu0 : δ (u e₁) = 0 := by simp [δ, Pi.single_eq_of_ne (hzv ▸ huv_ne₁)]
      have hv1 : δ (v e₁) = 1 := by simp [δ, ← hzv]
      linarith
  have hc₁ : c e₁ = 0 := (mul_eq_zero.mp heval).resolve_right hdiff_ne
  exact (Finset.mem_filter.mp he₁S).2 hc₁

end EdgeDiffSimpleGraph

section EdgeDiffSupertree

variable {V : Type*} [DecidableEq V]

/-- **Lemma 5.8**: In a supertree `Γ`, choosing one root vertex `root e ∈ e` for each hyperedge
`e ∈ Γ.edges` yields `∑_{e ∈ E} (|e| - 1)` linearly independent edge-difference linear forms
`x ↦ x (root e) - x w` (`w ∈ e \ {root e}`). -/
theorem supertree_starDiff_linearIndependent (Γ : SignedHypergraph V) (hT : Γ.IsSupertree)
    (root : Γ.edges → V) (hroot : ∀ e : Γ.edges, root e ∈ e.1) :
    LinearIndependent ℝ
      (fun (p : Σ e : Γ.edges, {w : V // w ∈ e.1.erase (root e)}) ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (root p.1) -
          LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) p.2.1)) := by
  classical
  have hfinV : Finite V := by
    obtain ⟨v₀, _⟩ := hT.isConnected.1
    let S : Finset V := insert v₀ (Γ.edges.biUnion id)
    have huniv : (Set.univ : Set V) ⊆ (S : Set V) := fun v _ ↦ by
      have hr : Γ.toHypergraph.VertReachable v₀ v := hT.isConnected.2 (by simp) (by simp)
      have hrel := hr.2.2
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_biUnion, id_eq]
      induction hrel with
      | refl => exact Or.inl rfl
      | tail _ hadj _ =>
        obtain ⟨e, he, _, hv⟩ := Γ.toHypergraph_adj_iff.mp hadj
        exact Or.inr ⟨e, he, hv⟩
    exact Set.finite_univ_iff.mp (S.finite_toSet.subset huniv)
  have : Fintype V := Fintype.ofFinite V
  let G : SimpleGraph V :=
    { Adj := fun a b ↦ ∃ e : Γ.edges, (a = root e ∧ b ∈ e.1.erase (root e)) ∨
        (b = root e ∧ a ∈ e.1.erase (root e))
      symm := ⟨fun a b ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
      loopless := ⟨fun a ⟨e, h⟩ ↦ by
        rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> exact (Finset.mem_erase.mp ha).1 rfl⟩ }
  have hG_conn : G.Connected := by
    have hneV : Nonempty V := by
      obtain ⟨v, _⟩ := hT.isConnected.1
      exact ⟨v⟩
    refine ⟨fun u v ↦ ?_⟩
    suffices key : ∀ {a b : V}, Relation.ReflTransGen Γ.toHypergraph.Adj a b → G.Reachable a b from
      key (hT.isConnected.2 (by simp) (by simp)).2.2
    intro a b hrel
    induction hrel with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hadj ih =>
      obtain ⟨e, he, hxe, hye⟩ := Γ.toHypergraph_adj_iff.mp hadj
      have hre : ∀ w ∈ e, G.Reachable (root ⟨e, he⟩) w := fun w hw ↦ by
        by_cases hwr : w = root ⟨e, he⟩
        · exact hwr ▸ SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨⟨e, he⟩, Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨hwr, hw⟩⟩⟩
      exact ih.trans ((hre x hxe).symm.trans (hre y hye))
  let pairType := Σ e : Γ.edges, {w : V // w ∈ e.1.erase (root e)}
  let toEdge : pairType → G.edgeFinset := fun p ↦
    ⟨s(root p.1, p.2.1), SimpleGraph.mem_edgeFinset.mpr ⟨p.1, Or.inl ⟨rfl, p.2.2⟩⟩⟩
  have hlin : Γ.toHypergraph.IsLinear := hT.isLinear
  have hbij : Function.Bijective toEdge := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, w₁⟩ ⟨e₂, w₂⟩ heq
      have hpair : s(root e₁, w₁.1) = s(root e₂, w₂.1) := congrArg Subtype.val heq
      have he₁₂ : e₁ = e₂ := by
        by_contra hne
        have hr1 : root e₁ ∈ (e₁.1 : Set V) := hroot e₁
        have hw1 : w₁.1 ∈ (e₁.1 : Set V) := (Finset.mem_erase.mp w₁.2).2
        have h12 : (root e₁ = root e₂ ∧ w₁.1 = w₂.1) ∨ (root e₁ = w₂.1 ∧ w₁.1 = root e₂) :=
          Sym2.eq_iff.mp hpair
        have hsub : (e₁.1 : Set V) ≠ (e₂.1 : Set V) := fun h ↦
          hne (Subtype.ext (Finset.coe_injective h))
        have hr2 : root e₁ ∈ (e₂.1 : Set V) := by
          rcases h12 with ⟨hr, -⟩ | ⟨hr, -⟩
          · exact hr ▸ hroot e₂
          · exact hr ▸ (Finset.mem_erase.mp w₂.2).2
        have hw2 : w₁.1 ∈ (e₂.1 : Set V) := by
          rcases h12 with ⟨-, hw⟩ | ⟨-, hw⟩
          · exact hw ▸ (Finset.mem_erase.mp w₂.2).2
          · exact hw ▸ hroot e₂
        have heq_rw := hlin.inter_subsingleton
          ((Γ.coe_mem_toHypergraph_edgeSet_iff e₁.1).mpr e₁.2)
          ((Γ.coe_mem_toHypergraph_edgeSet_iff e₂.1).mpr e₂.2) hsub ⟨hr1, hr2⟩ ⟨hw1, hw2⟩
        exact (Finset.mem_erase.mp w₁.2).1 heq_rw.symm
      subst he₁₂
      have hw12 : w₁.1 = w₂.1 := by
        rcases Sym2.eq_iff.mp hpair with ⟨-, hw⟩ | ⟨habs, -⟩
        · exact hw
        · exact ((Finset.mem_erase.mp w₂.2).1 habs.symm).elim
      exact congrArg (Sigma.mk e₁) (Subtype.ext hw12)
    · rintro ⟨m, hm⟩
      induction m using Sym2.ind with
      | _ a b =>
        obtain ⟨e, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩ := SimpleGraph.mem_edgeFinset.mp hm
        · exact ⟨⟨e, ⟨b, hb⟩⟩, Subtype.ext rfl⟩
        · exact ⟨⟨e, ⟨a, ha⟩⟩, Subtype.ext Sym2.eq_swap⟩
  have hne_edges : ∀ e ∈ Γ.edges, e.Nonempty := fun e he ↦ ⟨root ⟨e, he⟩, hroot ⟨e, he⟩⟩
  have hsum_card : G.edgeFinset.card + 1 = Fintype.card V := by
    have hberge := (Γ.isSupertree_iff_sum_card_sub_one hT.isConnected hne_edges).mp hT
    have hcard_p : Fintype.card pairType = G.edgeFinset.card := by
      have hc := Fintype.card_congr (Equiv.ofBijective toEdge hbij)
      rwa [Fintype.card_coe] at hc
    rw [← hcard_p, Fintype.card_sigma]
    have hsum_nat : ∑ e : Γ.edges, Fintype.card {w : V // w ∈ e.1.erase (root e)} =
        ∑ e ∈ Γ.edges, (e.card - 1) := by
      simp only [Fintype.card_coe]
      rw [Finset.univ_eq_attach]
      trans (∑ e ∈ Γ.edges.attach, (e.1.card - 1))
      · refine Finset.sum_congr rfl fun e _ ↦ Finset.card_erase_of_mem (hroot e)
      · exact Finset.sum_attach Γ.edges (fun e ↦ e.card - 1)
    rw [hsum_nat]
    have hcast : ((∑ e ∈ Γ.edges, (e.card - 1) : ℕ) : ℤ) =
        ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hpos : 1 ≤ e.card := Finset.card_pos.mpr (hne_edges e he)
      omega
    omega
  have hG_tree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨hG_conn, by rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card]; exact hsum_card⟩
  let eEquiv : pairType ≃ G.edgeFinset := Equiv.ofBijective toEdge hbij
  have hli := simpleGraph_isAcyclic_edgeDiff_linearIndependent G hG_tree.isAcyclic
    (fun e ↦ root (eEquiv.symm e).1) (fun e ↦ (eEquiv.symm e).2.1)
    (fun e ↦ by
      have h := eEquiv.apply_symm_apply e
      exact congrArg Subtype.val h)
  have heq_fn : (fun p : pairType ↦
      (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (root p.1) -
        LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) p.2.1)) =
      (fun e : G.edgeFinset ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (root (eEquiv.symm e).1) -
          LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (eEquiv.symm e).2.1)) ∘ eEquiv := by
    ext p : 1
    simp only [Function.comp_apply]
    have hp : eEquiv.symm (eEquiv p) = p := eEquiv.symm_apply_apply p
    rw [hp]
  rw [heq_fn]
  exact hli.comp eEquiv eEquiv.injective

end EdgeDiffSupertree

end SignedHypergraph

end Papers.arxiv_2207_02664
