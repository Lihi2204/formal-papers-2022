module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898v1, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Data.Finset.Card

/-!
# Core Definitions and Structural API for Asymmetric Ramsey Equivalence

This module defines the graph constructions, Ramsey equivalence relations, tree classes, and
open problems studied in Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, and Jonathan Rollin,
*Ramsey equivalence for asymmetric pairs of graphs* (`arXiv:2206.03898v1`,
DOI `10.1137/23m1558239`, CC BY 4.0), reusing canonical `SimpleGraph`, `IsEdgeRamsey₂`,
`edgeRamseyNumber₂`, `cliqueNum`, `diam`, `center`, `starGraph`, `IsLeaf`, and `caterpillarGraph`
carriers from `Mathlib` and `PaperLib`.

## Main declarations

- `Papers.arxiv_2206_03898.AreRamseyEquiv`,
  `Papers.arxiv_2206_03898.AreSymmRamseyEquiv`,
  `Papers.arxiv_2206_03898.IsRamseyMinimal`,
  `Papers.arxiv_2206_03898.exists_isRamseyMinimal_le`,
  `Papers.arxiv_2206_03898.areRamseyEquiv_iff_ramseyMinimal`,
  `Papers.arxiv_2206_03898.IsRamseyMinimal.exists_adj`: asymmetric and symmetric Ramsey equivalence
  and Ramsey-minimality over all proper subgraphs, with universe transfer and isolation exclusion.
- `Papers.arxiv_2206_03898.cliqueAttachedCliques`: the graph `K_t · a K_b` obtained from `K_t`
  by attaching `a` vertex-disjoint copies of `K_b` at distinct vertices of `K_t`.
- `Papers.arxiv_2206_03898.IsSuitableCaterpillarFor`,
  `Papers.arxiv_2206_03898.IsSuitableCaterpillar`: `s`-suitable caterpillars and their
  isomorphism characterization via `SimpleGraph.caterpillarGraph ![s, s', s]`.
- `Papers.arxiv_2206_03898.IsKWoven`: `k`-woven graphs.
- `Papers.arxiv_2206_03898.OnLongestPath`, `Papers.arxiv_2206_03898.InClassT`,
  `Papers.arxiv_2206_03898.InClassT'`: the tree classes `\mathcal{T}` and `\mathcal{T}'`.
- `Papers.arxiv_2206_03898.IsDeterminer`,
  `Papers.arxiv_2206_03898.IsWellBehavedDeterminer`: `(G, H, β)`-determiners and
  well-behaved determiners.
- `Papers.arxiv_2206_03898.QuestMain`, `Papers.arxiv_2206_03898.QuestClique`:
  Questions 1.2 and 5.1 stated as canonical `Prop` definitions.

## Source correspondence

- `paper.tex:147-149`, `167`, `169-173`: `AreSymmRamseyEquiv`, `AreRamseyEquiv`,
  `IsRamseyMinimal`, `areRamseyEquiv_iff_ramseyMinimal`.
- `paper.tex:156-158` (Question 1.2): `QuestMain`.
- `paper.tex:206`: `cliqueAttachedCliques`.
- `paper.tex:207`: `IsSuitableCaterpillarFor`, `IsSuitableCaterpillar`.
- `paper.tex:233-237`: `InClassT`.
- `paper.tex:515-518`: `IsKWoven`.
- `paper.tex:687-691`: `InClassT'` (literal source definition, without `3 ≤ T.diam`).
- `paper.tex:827-828`: `IsDeterminer`, `IsWellBehavedDeterminer`.
- `paper.tex:869-871` (Question 5.1): `QuestClique`.

## Formalization notes

None in this definitions module; `InClassT'` faithfully records the literal definition at
`paper.tex:687-691` (whose missing `3 ≤ T.diam` hypothesis in Theorem 4.1 is analyzed in
`DiameterTreesEven.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Ramsey Equivalence and Minimality -/

section RamseyEquivalence

/-- Two pairs of graphs `(G, H)` and `(G', H')` are **Ramsey equivalent** if every finite graph
`F` satisfies `F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H'`. -/
@[nolint defsWithUnderscore]
def AreRamseyEquiv {W₀ W₁ W₀' W₁' : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (G' : SimpleGraph W₀') (H' : SimpleGraph W₁') : Prop :=
  ∀ {V : Type} [Finite V] (F : SimpleGraph V),
    F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H'

/-- Definitional unfolding of `AreRamseyEquiv`. -/
lemma areRamseyEquiv_def {W₀ W₁ W₀' W₁' : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (G' : SimpleGraph W₀') (H' : SimpleGraph W₁') :
    AreRamseyEquiv G H G' H' =
      (∀ {V : Type} [Finite V] (F : SimpleGraph V),
        F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H') := by rfl

/-- Characterization of `AreRamseyEquiv`. -/
@[simp, grind =]
lemma areRamseyEquiv_iff {W₀ W₁ W₀' W₁' : Type*} {G : SimpleGraph W₀} {H : SimpleGraph W₁}
    {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'} :
    AreRamseyEquiv G H G' H' ↔
      ∀ {V : Type} [Finite V] (F : SimpleGraph V),
        F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H' := by rfl

/-- Two graphs `H` and `H'` are **(symmetrically) Ramsey equivalent** if `H` and `H'` have the
same finite Ramsey graphs. -/
@[nolint defsWithUnderscore]
def AreSymmRamseyEquiv {W W' : Type*} (H : SimpleGraph W) (H' : SimpleGraph W') : Prop :=
  AreRamseyEquiv H H H' H'

/-- Definitional unfolding of `AreSymmRamseyEquiv`. -/
lemma areSymmRamseyEquiv_def {W W' : Type*} (H : SimpleGraph W) (H' : SimpleGraph W') :
    AreSymmRamseyEquiv H H' = AreRamseyEquiv H H H' H' := by rfl

/-- Characterization of `AreSymmRamseyEquiv`. -/
@[simp, grind =]
lemma areSymmRamseyEquiv_iff {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} :
    AreSymmRamseyEquiv H H' ↔ AreRamseyEquiv H H H' H' := by rfl

/-- Reflexivity of `AreRamseyEquiv`. -/
theorem AreRamseyEquiv.refl {W₀ W₁ : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    AreRamseyEquiv G H G H :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `AreRamseyEquiv`. -/
theorem AreRamseyEquiv.symm {W₀ W₁ W₀' W₁' : Type*} {G : SimpleGraph W₀} {H : SimpleGraph W₁}
    {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'} (h : AreRamseyEquiv G H G' H') :
    AreRamseyEquiv G' H' G H :=
  fun F ↦ (h F).symm

/-- Transitivity of `AreRamseyEquiv`. -/
theorem AreRamseyEquiv.trans {W₀ W₁ W₀' W₁' W₀'' W₁'' : Type*}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'}
    {G'' : SimpleGraph W₀''} {H'' : SimpleGraph W₁''}
    (h₁ : AreRamseyEquiv G H G' H') (h₂ : AreRamseyEquiv G' H' G'' H'') :
    AreRamseyEquiv G H G'' H'' :=
  fun F ↦ (h₁ F).trans (h₂ F)

/-- Swapping the two target graphs yields a Ramsey-equivalent pair. -/
theorem areRamseyEquiv_swap {W₀ W₁ : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    AreRamseyEquiv G H H G :=
  fun _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Invariance of `AreRamseyEquiv` under target-graph isomorphisms. -/
theorem areRamseyEquiv_of_iso {W₀ W₁ W₀' W₁' : Type*}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'}
    (e₀ : G ≃g G') (e₁ : H ≃g H') :
    AreRamseyEquiv G H G' H' :=
  fun _ ↦ isEdgeRamsey₂_iff_of_target_iso e₀ e₁

/-- Ramsey equivalence over `Type` transfers to finite graphs in any universe `Type u`. -/
theorem AreRamseyEquiv.isEdgeRamsey₂_iff {W₀ W₁ W₀' W₁' : Type*}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'}
    (h : AreRamseyEquiv G H G' H') {V : Type*} [Finite V] (F : SimpleGraph V) :
    F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H' := by
  classical
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := F.map e.toEmbedding
  let iso : F ≃g F' := Iso.map e F
  rw [iso.isEdgeRamsey₂_iff, iso.isEdgeRamsey₂_iff]
  exact h F'

/-- Ramsey equivalence is equivalent to agreeing on all `SimpleGraph (Fin n)`. -/
theorem areRamseyEquiv_iff_forall_fin {W₀ W₁ W₀' W₁' : Type*}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'} :
    AreRamseyEquiv G H G' H' ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.IsEdgeRamsey₂ G H ↔ F.IsEdgeRamsey₂ G' H' := by
  refine ⟨fun h n F ↦ h F, fun h V _ F ↦ ?_⟩
  classical
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := F.map e.toEmbedding
  let iso : F ≃g F' := Iso.map e F
  rw [iso.isEdgeRamsey₂_iff, iso.isEdgeRamsey₂_iff]
  exact h (Fintype.card V) F'

/-- A graph `F` is **Ramsey-minimal** for `(G, H)` if `F` is edge-Ramsey for `(G, H)` and no
proper subgraph `F' < ⊤` of `F` is edge-Ramsey for `(G, H)`. -/
@[nolint defsWithUnderscore]
def IsRamseyMinimal {V W₀ W₁ : Type*} (F : SimpleGraph V) (G : SimpleGraph W₀)
    (H : SimpleGraph W₁) : Prop :=
  F.IsEdgeRamsey₂ G H ∧ ∀ F' : F.Subgraph, F' < ⊤ → ¬ F'.coe.IsEdgeRamsey₂ G H

/-- Definitional unfolding of `IsRamseyMinimal`. -/
lemma isRamseyMinimal_def {V W₀ W₁ : Type*} (F : SimpleGraph V) (G : SimpleGraph W₀)
    (H : SimpleGraph W₁) :
    IsRamseyMinimal F G H =
      (F.IsEdgeRamsey₂ G H ∧ ∀ F' : F.Subgraph, F' < ⊤ → ¬ F'.coe.IsEdgeRamsey₂ G H) := by
  rfl

/-- Characterization of `IsRamseyMinimal`. -/
@[grind =]
lemma isRamseyMinimal_iff {V W₀ W₁ : Type*} {F : SimpleGraph V} {G : SimpleGraph W₀}
    {H : SimpleGraph W₁} :
    IsRamseyMinimal F G H ↔
      F.IsEdgeRamsey₂ G H ∧ ∀ F' : F.Subgraph, F' < ⊤ → ¬ F'.coe.IsEdgeRamsey₂ G H := by
  rfl

private def subgraphLift {V : Type*} {F : SimpleGraph V} {K : F.Subgraph}
    (M : K.coe.Subgraph) : F.Subgraph where
  verts := {v : V | ∃ hv : v ∈ K.verts, ⟨v, hv⟩ ∈ M.verts}
  Adj u v := ∃ hu : u ∈ K.verts, ∃ hv : v ∈ K.verts, M.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub h := by
    obtain ⟨_, _, hadj⟩ := h
    exact K.adj_sub (M.adj_sub hadj)
  edge_vert h := by
    obtain ⟨hu, _, hadj⟩ := h
    exact ⟨hu, M.edge_vert hadj⟩
  symm := ⟨fun _ _ h ↦ by
    obtain ⟨hu, hv, hadj⟩ := h
    exact ⟨hv, hu, M.symm.symm _ _ hadj⟩⟩

private lemma subgraphLift_le {V : Type*} {F : SimpleGraph V} {K : F.Subgraph}
    (M : K.coe.Subgraph) : subgraphLift M ≤ K :=
  ⟨fun _ h ↦ h.1, fun {u v} h ↦ by
    obtain ⟨_, _, hadj⟩ := h
    exact M.adj_sub hadj⟩

private lemma subgraphLift_lt_of_lt_top {V : Type*} {F : SimpleGraph V} {K : F.Subgraph}
    {M : K.coe.Subgraph} (hM : M < ⊤) : subgraphLift M < K := by
  refine lt_of_le_of_ne (subgraphLift_le M) fun heq ↦ hM.ne ?_
  ext x y
  · constructor
    · intro _; trivial
    · intro _
      have hx : x.1 ∈ (subgraphLift M).verts := heq.symm ▸ x.2
      obtain ⟨_, hxm⟩ := hx
      exact hxm
  · constructor
    · intro h
      exact M.adj_sub h
    · intro h
      have hadj : (subgraphLift M).Adj x.1 y.1 := by
        rw [heq]
        exact h
      obtain ⟨_, _, hadj'⟩ := hadj
      exact hadj'

private def subgraphLiftIso {V : Type*} {F : SimpleGraph V} {K : F.Subgraph}
    (M : K.coe.Subgraph) : M.coe ≃g (subgraphLift M).coe where
  toEquiv :=
    { toFun := fun ⟨⟨v, hv⟩, hm⟩ ↦ ⟨v, ⟨hv, hm⟩⟩
      invFun := fun ⟨v, h⟩ ↦ ⟨⟨v, h.1⟩, h.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro ⟨⟨u, hu⟩, hm⟩ ⟨⟨v, hv⟩, hm'⟩
    constructor
    · intro h
      obtain ⟨_, _, hadj⟩ := h
      exact hadj
    · intro h
      exact ⟨hu, hv, h⟩

private noncomputable def subgraphMeasure {V : Type*} [Fintype V] {F : SimpleGraph V}
    (K : F.Subgraph) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ v ∈ K.verts).card +
    (Finset.univ.filter fun e : Sym2 V ↦ e ∈ K.edgeSet).card

private lemma subgraphMeasure_lt_of_lt {V : Type*} [Fintype V] {F : SimpleGraph V}
    {K' K : F.Subgraph} (hlt : K' < K) : subgraphMeasure K' < subgraphMeasure K := by
  classical
  let V' : Finset V := Finset.univ.filter fun v : V ↦ v ∈ K'.verts
  let V₀ : Finset V := Finset.univ.filter fun v : V ↦ v ∈ K.verts
  let E' : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ e ∈ K'.edgeSet
  let E₀ : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ e ∈ K.edgeSet
  have hV_sub : V' ⊆ V₀ := by
    intro v hv
    simp only [V', V₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact Subgraph.verts_mono hlt.le hv
  have hE_sub : E' ⊆ E₀ := by
    intro e he
    simp only [E', E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases e with ⟨u, v⟩
    exact hlt.le.2 he
  have hV_card : V'.card ≤ V₀.card := Finset.card_le_card hV_sub
  have hE_card : E'.card ≤ E₀.card := Finset.card_le_card hE_sub
  by_contra hnot
  have hV_eq_card : V'.card = V₀.card := by
    change ¬ (V'.card + E'.card < V₀.card + E₀.card) at hnot
    omega
  have hE_eq_card : E'.card = E₀.card := by
    change ¬ (V'.card + E'.card < V₀.card + E₀.card) at hnot
    omega
  have hV_eq : V' = V₀ := Finset.eq_of_subset_of_card_le hV_sub (by omega)
  have hE_eq : E' = E₀ := Finset.eq_of_subset_of_card_le hE_sub (by omega)
  apply hlt.ne
  ext u v
  · have hu := Finset.ext_iff.mp hV_eq u
    simpa [V', V₀] using hu
  · have he := Finset.ext_iff.mp hE_eq s(u, v)
    simpa [E', E₀, Subgraph.mem_edgeSet] using he

private lemma exists_isRamseyMinimal_le_aux {V W₀ W₁ : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W₀} {H : SimpleGraph W₁} :
    ∀ (m : ℕ) (K : F.Subgraph),
      subgraphMeasure K ≤ m → K.coe.IsEdgeRamsey₂ G H →
      ∃ K' : F.Subgraph, IsRamseyMinimal K'.coe G H := by
  intro m
  induction m with
  | zero =>
    intro K hm hR
    refine ⟨K, hR, fun M hM hMR ↦ ?_⟩
    have hlt := subgraphLift_lt_of_lt_top hM
    have hm_lt := subgraphMeasure_lt_of_lt hlt
    omega
  | succ m ih =>
    intro K hm hR
    by_cases hmin : ∀ K' : F.Subgraph, K' < K → ¬ K'.coe.IsEdgeRamsey₂ G H
    · refine ⟨K, hR, fun M hM hMR ↦ ?_⟩
      exact hmin (subgraphLift M) (subgraphLift_lt_of_lt_top hM)
        ((subgraphLiftIso M).isEdgeRamsey₂_iff.mp hMR)
    · push Not at hmin
      obtain ⟨K', hlt, hR'⟩ := hmin
      have hm' : subgraphMeasure K' ≤ m := by
        have hlt_m := subgraphMeasure_lt_of_lt hlt
        omega
      exact ih K' hm' hR'

/-- Every finite Ramsey graph contains a Ramsey-minimal subgraph. -/
theorem exists_isRamseyMinimal_le {V W₀ W₁ : Type*} [Finite V] {F : SimpleGraph V}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} (hR : F.IsEdgeRamsey₂ G H) :
    ∃ F' : F.Subgraph, IsRamseyMinimal F'.coe G H := by
  classical
  have := Fintype.ofFinite V
  let iso : (⊤ : F.Subgraph).coe ≃g F :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by intro a b; rfl }
  exact exists_isRamseyMinimal_le_aux (subgraphMeasure (⊤ : F.Subgraph)) ⊤ le_rfl
    (iso.isEdgeRamsey₂_iff.mpr hR)

/-- Two pairs of graphs are Ramsey equivalent if and only if they have the same finite
Ramsey-minimal graphs. -/
theorem areRamseyEquiv_iff_ramseyMinimal {W₀ W₁ W₀' W₁' : Type*}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {G' : SimpleGraph W₀'} {H' : SimpleGraph W₁'} :
    AreRamseyEquiv G H G' H' ↔
      ∀ {V : Type} [Finite V] (F : SimpleGraph V),
        IsRamseyMinimal F G H ↔ IsRamseyMinimal F G' H' := by
  refine ⟨fun h V _ F ↦ ?_, fun h V _ F ↦ ?_⟩
  · constructor <;> rintro ⟨hR, hmin⟩
    · refine ⟨(h F).mp hR, fun F' hlt hR' ↦ ?_⟩
      exact hmin F' hlt ((h.isEdgeRamsey₂_iff F'.coe).mpr hR')
    · refine ⟨(h F).mpr hR, fun F' hlt hR' ↦ ?_⟩
      exact hmin F' hlt ((h.isEdgeRamsey₂_iff F'.coe).mp hR')
  · constructor <;> intro hR
    · obtain ⟨F', hmin⟩ := exists_isRamseyMinimal_le hR
      have hmin' := (h F'.coe).mp hmin
      exact (⟨F'.hom, Subtype.val_injective⟩ : F'.coe.Copy F).isContained.isEdgeRamsey₂ hmin'.1
    · obtain ⟨F', hmin⟩ := exists_isRamseyMinimal_le hR
      have hmin' := (h F'.coe).mpr hmin
      exact (⟨F'.hom, Subtype.val_injective⟩ : F'.coe.Copy F).isContained.isEdgeRamsey₂ hmin'.1

/-- Every Ramsey-minimal graph for graphs without isolated vertices has no isolated vertices. -/
theorem IsRamseyMinimal.exists_adj {V W₀ W₁ : Type*} {F : SimpleGraph V}
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} (hmin : IsRamseyMinimal F G H)
    (hG : ∀ x : W₀, ∃ y : W₀, G.Adj x y) (hH : ∀ x : W₁, ∃ y : W₁, H.Adj x y)
    (v : V) : ∃ u : V, F.Adj v u := by
  by_contra hvis
  push Not at hvis
  let F' : F.Subgraph :=
    { verts := {w : V | w ≠ v}
      Adj := fun x y ↦ F.Adj x y
      adj_sub := id
      edge_vert := by
        intro x y hxy hxv
        subst hxv
        exact hvis y hxy
      symm := ⟨fun _ _ hxy ↦ hxy.symm⟩ }
  have hlt : F' < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have hv : v ∈ F'.verts := by
      rw [heq]
      trivial
    exact hv rfl
  refine hmin.2 F' hlt (isEdgeRamsey₂_iff.mpr fun C' ↦ ?_)
  let C : F.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun x y hxy ↦
      have hx : x ∈ F'.verts := fun hx ↦ hvis y (hx ▸ hxy)
      have hy : y ∈ F'.verts := fun hy ↦ hvis x (hy ▸ hxy.symm)
      C'.get ⟨x, hx⟩ ⟨y, hy⟩ hxy)
      (by
        intro x y hxy
        simp [EdgeLabeling.get, Sym2.eq_swap])
  rcases isEdgeRamsey₂_iff.mp hmin.1 C with h0 | h1
  · obtain ⟨f⟩ := h0
    refine Or.inl ⟨⟨⟨fun x ↦ ⟨f x, ?_⟩, ?_⟩, ?_⟩⟩
    · obtain ⟨y, hxy⟩ := hG x
      have hf : (C.labelGraph 0).Adj (f x) (f y) := f.toHom.map_rel hxy
      have hadj : F.Adj (f x) (f y) := (EdgeLabeling.labelGraph_adj (f x) (f y)).mp hf |>.1
      intro hfx
      exact hvis (f y) (hfx ▸ hadj)
    · intro x y hxy
      have hf : (C.labelGraph 0).Adj (f x) (f y) := f.toHom.map_rel hxy
      obtain ⟨hF, hc⟩ := (EdgeLabeling.labelGraph_adj (f x) (f y)).mp hf
      exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hF, hc⟩
    · intro x y hxy
      exact f.injective (Subtype.ext_iff.mp hxy)
  · obtain ⟨f⟩ := h1
    refine Or.inr ⟨⟨⟨fun x ↦ ⟨f x, ?_⟩, ?_⟩, ?_⟩⟩
    · obtain ⟨y, hxy⟩ := hH x
      have hf : (C.labelGraph 1).Adj (f x) (f y) := f.toHom.map_rel hxy
      have hadj : F.Adj (f x) (f y) := (EdgeLabeling.labelGraph_adj (f x) (f y)).mp hf |>.1
      intro hfx
      exact hvis (f y) (hfx ▸ hadj)
    · intro x y hxy
      have hf : (C.labelGraph 1).Adj (f x) (f y) := f.toHom.map_rel hxy
      obtain ⟨hF, hc⟩ := (EdgeLabeling.labelGraph_adj (f x) (f y)).mp hf
      exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hF, hc⟩
    · intro x y hxy
      exact f.injective (Subtype.ext_iff.mp hxy)

end RamseyEquivalence

/-! ### 2. Attached-Clique Graphs `K_t · a K_b` -/

section CliqueAttachedCliques

/-- The graph `K_t · a K_b`, consisting of a base `t`-clique on `Fin t` and `a` pairwise
vertex-disjoint `b`-cliques sharing their first `min a t` vertices with distinct vertices of `Fin t`
(and having `b - 1` private vertices each). -/
@[nolint defsWithUnderscore]
def cliqueAttachedCliques (t a b : ℕ) : SimpleGraph (Fin t ⊕ (Fin a × Fin (b - 1))) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (k, _) => i.val = k.val
    | .inr (k, _), .inl j => k.val = j.val
    | .inr (k₁, x₁), .inr (k₂, x₂) => k₁ = k₂ ∧ x₁ ≠ x₂
  symm := ⟨fun {u v} h ↦ by
    rcases u with i | ⟨k₁, x₁⟩ <;> rcases v with j | ⟨k₂, x₂⟩
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | ⟨k, x⟩
    · exact h rfl
    · exact h.2 rfl⟩

/-- Decidability of adjacency in `cliqueAttachedCliques`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCliqueAttachedCliquesAdj (t a b : ℕ) :
    DecidableRel (cliqueAttachedCliques t a b).Adj := by
  intro u v
  rcases u with i | ⟨k₁, x₁⟩ <;> rcases v with j | ⟨k₂, x₂⟩
  · exact inferInstanceAs (Decidable (i ≠ j))
  · exact inferInstanceAs (Decidable (i.val = k₂.val))
  · exact inferInstanceAs (Decidable (k₁.val = j.val))
  · exact inferInstanceAs (Decidable (k₁ = k₂ ∧ x₁ ≠ x₂))

@[simp]
lemma cliqueAttachedCliques_adj_inl_inl {t a b : ℕ} {i j : Fin t} :
    (cliqueAttachedCliques t a b).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl

@[simp]
lemma cliqueAttachedCliques_adj_inl_inr {t a b : ℕ} {i : Fin t} {p : Fin a × Fin (b - 1)} :
    (cliqueAttachedCliques t a b).Adj (.inl i) (.inr p) ↔ i.val = p.1.val := by rfl

@[simp]
lemma cliqueAttachedCliques_adj_inr_inl {t a b : ℕ} {p : Fin a × Fin (b - 1)} {j : Fin t} :
    (cliqueAttachedCliques t a b).Adj (.inr p) (.inl j) ↔ p.1.val = j.val := by rfl

@[simp]
lemma cliqueAttachedCliques_adj_inr_inr {t a b : ℕ} {p q : Fin a × Fin (b - 1)} :
    (cliqueAttachedCliques t a b).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- For `a ≤ t`, the base `t`-clique embeds into `cliqueAttachedCliques t a b`. -/
theorem top_isContained_cliqueAttachedCliques (t a b : ℕ) :
    (⊤ : SimpleGraph (Fin t)) ⊑ cliqueAttachedCliques t a b :=
  ⟨⟨⟨Sum.inl, fun hadj ↦ cliqueAttachedCliques_adj_inl_inl.mpr hadj⟩, Sum.inl_injective⟩⟩

/-- When `a ≤ t` and `1 ≤ t`, `cliqueAttachedCliques t a b` is connected. -/
theorem connected_cliqueAttachedCliques {t a b : ℕ} (ht : 1 ≤ t) (hat : a ≤ t) :
    (cliqueAttachedCliques t a b).Connected := by
  have hne : Nonempty (Fin t ⊕ (Fin a × Fin (b - 1))) := ⟨.inl ⟨0, ht⟩⟩
  refine Connected.mk (fun u v ↦ ?_)
  have hreach_inl :
      ∀ i j : Fin t, (cliqueAttachedCliques t a b).Reachable (.inl i) (.inl j) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Reachable.refl _
    · exact Adj.reachable (cliqueAttachedCliques_adj_inl_inl.mpr hij)
  have hreach_to_inl : ∀ p : Fin a × Fin (b - 1),
      (cliqueAttachedCliques t a b).Reachable (.inr p)
        (.inl ⟨p.1.val, lt_of_lt_of_le p.1.isLt hat⟩) :=
    fun p ↦ Adj.reachable (cliqueAttachedCliques_adj_inr_inl.mpr rfl)
  rcases u with i | p <;> rcases v with j | q
  · exact hreach_inl i j
  · exact (hreach_inl i ⟨q.1.val, lt_of_lt_of_le q.1.isLt hat⟩).trans (hreach_to_inl q).symm
  · exact (hreach_to_inl p).trans (hreach_inl ⟨p.1.val, lt_of_lt_of_le p.1.isLt hat⟩ j)
  · exact ((hreach_to_inl p).trans
      (hreach_inl ⟨p.1.val, lt_of_lt_of_le p.1.isLt hat⟩
        ⟨q.1.val, lt_of_lt_of_le q.1.isLt hat⟩)).trans (hreach_to_inl q).symm

/-- For `1 ≤ a` and `2 ≤ b`, `cliqueAttachedCliques t a b` is not isomorphic to `K_t`. -/
theorem cliqueAttachedCliques_isEmpty_iso_top {t a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    IsEmpty (cliqueAttachedCliques t a b ≃g (⊤ : SimpleGraph (Fin t))) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at hcard
  have hpos : 0 < a * (b - 1) := Nat.mul_pos ha (by omega)
  omega

/-- Every `t`-clique inside `cliqueAttachedCliques t a b` (`b ≤ t`, `a ≤ t`, `2 ≤ t`) has size
at most `t`, so `(cliqueAttachedCliques t a b).cliqueNum = t`. -/
theorem cliqueAttachedCliques_cliqueNum {t a b : ℕ} (ht : 2 ≤ t) (hat : a ≤ t) (hbt : b ≤ t) :
    (cliqueAttachedCliques t a b).cliqueNum = t := by
  classical
  apply le_antisymm
  · refine csSup_le' fun n ⟨s, hs⟩ ↦ ?_
    rw [← hs.card_eq]
    by_cases hinr : ∃ p : Fin a × Fin (b - 1), Sum.inr p ∈ s
    · obtain ⟨⟨k, x⟩, hmem⟩ := hinr
      let root : Fin t := ⟨k.val, lt_of_lt_of_le k.isLt hat⟩
      let box : Finset (Fin t ⊕ Fin a × Fin (b - 1)) :=
        insert (.inl root) ((Finset.univ : Finset (Fin (b - 1))).image (fun y ↦ .inr (k, y)))
      have hsub : s ⊆ box := by
        intro z hz
        rcases eq_or_ne z (.inr (k, x)) with rfl | hzne
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
        · have hadj := hs.isClique hz hmem hzne
          rcases z with i | ⟨k', y⟩
          · simp only [cliqueAttachedCliques_adj_inl_inr] at hadj
            exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inl (Fin.ext hadj)))
          · simp only [cliqueAttachedCliques_adj_inr_inr] at hadj
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨y, Finset.mem_univ _, by simp [hadj.1]⟩)
      calc s.card ≤ box.card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Fin (b - 1))).image (fun y ↦ Sum.inr (k, y))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin (b - 1))).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = (b - 1) + 1 := by simp
        _ ≤ t := by omega
    · push Not at hinr
      have hsub : s ⊆ (Finset.univ : Finset (Fin t)).image Sum.inl := by
        intro z hz
        rcases z with i | p
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        · exact (hinr p hz).elim
      calc s.card ≤ ((Finset.univ : Finset (Fin t)).image Sum.inl).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := Fintype.card_fin t
  · let base : Finset (Fin t ⊕ (Fin a × Fin (b - 1))) :=
      (Finset.univ : Finset (Fin t)).image Sum.inl
    have hK : base.card = t := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hcl : (cliqueAttachedCliques t a b).IsClique base := by
      intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact cliqueAttachedCliques_adj_inl_inl.mpr (fun h ↦ hxy (congrArg Sum.inl h))
    calc t = base.card := hK.symm
      _ ≤ (cliqueAttachedCliques t a b).cliqueNum := hcl.card_le_cliqueNum

/-- In any connected finite graph `H` of clique number `t` not isomorphic to `K_t` (`1 ≤ t`),
there exists a copy of `K_t · K_2` inside `H`. -/
theorem cliqueAttachedCliques_one_two_isContained_of_connected {V : Type*} [Finite V]
    {H : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hconn : H.Connected)
    (hω : H.cliqueNum = t) (hniso : IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t)))) :
    cliqueAttachedCliques t 1 2 ⊑ H := by
  classical
  have := Fintype.ofFinite V
  have ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  rw [hω] at hs
  have hne_univ : s ≠ Finset.univ := by
    intro heq
    have hcard : Fintype.card V = t := by
      rw [← Finset.card_univ, ← heq, hs.card_eq]
    have htop : H = ⊤ := H.cliqueNum_eq_natCard.mp (by rw [hω, Nat.card_eq_fintype_card, hcard])
    let e : V ≃ Fin t := Fintype.equivFinOfCardEq hcard
    refine hniso.false ⟨e, fun {u v} ↦ ?_⟩
    simp [htop, e.injective.ne_iff]
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ s := by
    by_contra! h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  let eqvS : Fin t ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
  let zeroFin : Fin t := ⟨0, ht⟩
  let u₀ : V := (eqvS zeroFin).1
  obtain ⟨p⟩ := hconn.preconnected u₀ w
  have exists_exit : ∀ {a b : V} (q : H.Walk a b), a ∈ s → b ∉ s →
      ∃ x ∈ s, ∃ y ∉ s, H.Adj x y := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y z hxy rest ih =>
      intro hx hz
      by_cases hy : y ∈ s
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := exists_exit p (eqvS zeroFin).2 hw
  let swap0 : Equiv.Perm s := Equiv.swap (eqvS zeroFin) ⟨x₀, hx₀⟩
  let fInl : Fin t → V := fun i ↦ (swap0 (eqvS i)).1
  have hfInl_inj : Function.Injective fInl := fun i j h ↦
    eqvS.injective (swap0.injective (Subtype.ext h))
  have hfInl_zero : fInl zeroFin = x₀ := by
    simp [fInl, swap0]
  have hfInl_mem : ∀ i : Fin t, fInl i ∈ s := fun i ↦ (swap0 (eqvS i)).2
  let f : Fin t ⊕ (Fin 1 × Fin 1) → V
    | .inl i => fInl i
    | .inr _ => y₀
  have hf_inj : Function.Injective f := by
    rintro (i | ⟨a₁, b₁⟩) (j | ⟨a₂, b₂⟩) h
    · exact congrArg Sum.inl (hfInl_inj h)
    · have heq : fInl i = y₀ := h
      exact (hy₀ (heq ▸ hfInl_mem i)).elim
    · have heq : fInl j = y₀ := h.symm
      exact (hy₀ (heq ▸ hfInl_mem j)).elim
    · simp [Fin.eq_zero a₁, Fin.eq_zero b₁, Fin.eq_zero a₂, Fin.eq_zero b₂]
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  rintro (i | ⟨a₁, b₁⟩) (j | ⟨a₂, b₂⟩) hadj
  · exact hs.isClique (hfInl_mem i) (hfInl_mem j) (fun h ↦ hadj (hfInl_inj h))
  · simp only [cliqueAttachedCliques_adj_inl_inr] at hadj
    have hi0 : i = zeroFin := Fin.ext (hadj.trans (congrArg Fin.val (Fin.eq_zero a₂)))
    rw [hi0]
    change H.Adj (fInl zeroFin) y₀
    rw [hfInl_zero]
    exact hxy₀
  · simp only [cliqueAttachedCliques_adj_inr_inl] at hadj
    have hj0 : j = zeroFin := Fin.ext (hadj.symm.trans (congrArg Fin.val (Fin.eq_zero a₁)))
    rw [hj0]
    change H.Adj y₀ (fInl zeroFin)
    rw [hfInl_zero]
    exact hxy₀.symm
  · simp only [cliqueAttachedCliques_adj_inr_inr, Fin.eq_zero b₁, Fin.eq_zero b₂,
      ne_self_iff_false, and_false] at hadj

end CliqueAttachedCliques

/-! ### 3. Suitable Caterpillars -/

section SuitableCaterpillars

/-- A finite tree `T` is an **`s`-suitable caterpillar** if it consists of a path `a - b - c` on
three vertices together with pendant leaves such that `a` and `c` have degree `s + 1`, `b` has
degree at most `s + 1`, and every vertex outside `{a, b, c}` is a leaf. -/
@[nolint defsWithUnderscore]
def IsSuitableCaterpillarFor {V : Type*} (T : SimpleGraph V) (s : ℕ) : Prop :=
  Finite V ∧ T.IsTree ∧ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    T.Adj a b ∧ T.Adj b c ∧
    (T.neighborSet a).ncard = s + 1 ∧
    (T.neighborSet c).ncard = s + 1 ∧
    (T.neighborSet b).ncard ≤ s + 1 ∧
    ∀ v : V, v ≠ a → v ≠ b → v ≠ c → T.IsLeaf v

/-- Definitional unfolding of `IsSuitableCaterpillarFor`. -/
lemma isSuitableCaterpillarFor_def {V : Type*} (T : SimpleGraph V) (s : ℕ) :
    IsSuitableCaterpillarFor T s =
      (Finite V ∧ T.IsTree ∧ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        T.Adj a b ∧ T.Adj b c ∧
        (T.neighborSet a).ncard = s + 1 ∧
        (T.neighborSet c).ncard = s + 1 ∧
        (T.neighborSet b).ncard ≤ s + 1 ∧
        ∀ v : V, v ≠ a → v ≠ b → v ≠ c → T.IsLeaf v) := by rfl

/-- A finite tree `T` is a **suitable caterpillar** if it is `s`-suitable for some `s`. -/
@[nolint defsWithUnderscore]
def IsSuitableCaterpillar {V : Type*} (T : SimpleGraph V) : Prop :=
  ∃ s : ℕ, IsSuitableCaterpillarFor T s

/-- Definitional unfolding of `IsSuitableCaterpillar`. -/
lemma isSuitableCaterpillar_def {V : Type*} (T : SimpleGraph V) :
    IsSuitableCaterpillar T = ∃ s : ℕ, IsSuitableCaterpillarFor T s := by rfl

/-- Every `s`-suitable caterpillar has `1 ≤ s`. -/
theorem IsSuitableCaterpillarFor.one_le {V : Type*} {T : SimpleGraph V} {s : ℕ}
    (hT : IsSuitableCaterpillarFor T s) : 1 ≤ s := by
  obtain ⟨_, _, a, b, c, _, _, hac, hab, hbc, _, _, hdegb, _⟩ := hT
  have hsub : ({a, c} : Set V) ⊆ T.neighborSet b := by
    rintro v (rfl | rfl)
    · exact hab.symm
    · exact hbc
  have h2 : 2 ≤ (T.neighborSet b).ncard := by
    rw [← Set.ncard_pair hac]
    exact Set.ncard_le_ncard hsub
  omega

/-- Every `s`-suitable caterpillar is isomorphic to `SimpleGraph.caterpillarGraph ![s, s', s]`
for some `s' < s`, and conversely for `1 ≤ s` and `s' < s`. -/
theorem isSuitableCaterpillarFor_iff_exists_iso_caterpillarGraph {V : Type*} [Finite V]
    {T : SimpleGraph V} {s : ℕ} :
    IsSuitableCaterpillarFor T s ↔
      1 ≤ s ∧ ∃ s' : ℕ, s' < s ∧ Nonempty (T ≃g caterpillarGraph ![s, s', s]) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hT
    have hs1 : 1 ≤ s := hT.one_le
    obtain ⟨_, hTree, a, b, c, hab_ne, hbc_ne, hac_ne, hab, hbc, hdega, hdegc, hdegb, hleaves⟩ := hT
    have hcard3 : 3 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
      exact h3 ▸ Finset.card_le_card hsub
    have ha_nl : T.IsNonLeaf a := by
      rw [isNonLeaf_iff_two_le_degree, ← card_neighborSet_eq_degree, ← Set.toFinset_card]
      have hcard_a : (T.neighborSet a).toFinset.card = s + 1 :=
        (Set.ncard_eq_toFinset_card' _).symm.trans hdega
      omega
    have hb_nl : T.IsNonLeaf b := by
      rw [isNonLeaf_iff]
      exact ⟨a, hab.symm, c, hbc, hac_ne⟩
    have hc_nl : T.IsNonLeaf c := by
      rw [isNonLeaf_iff_two_le_degree, ← card_neighborSet_eq_degree, ← Set.toFinset_card]
      have hcard_c : (T.neighborSet c).toFinset.card = s + 1 :=
        (Set.ncard_eq_toFinset_card' _).symm.trans hdegc
      omega
    have hleaf_eq : ∀ v : V, T.IsLeaf v ↔ v ≠ a ∧ v ≠ b ∧ v ≠ c := fun v ↦ by
      refine ⟨fun hv ↦ ⟨fun h ↦ ha_nl.not_isLeaf (h ▸ hv),
        fun h ↦ hb_nl.not_isLeaf (h ▸ hv), fun h ↦ hc_nl.not_isLeaf (h ▸ hv)⟩,
        fun ⟨h1, h2, h3⟩ ↦ hleaves v h1 h2 h3⟩
    have hnb_a : T.neighborFinset a = insert b (Set.toFinset (T.leafNeighbors a)) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Set.mem_toFinset, mem_leafNeighbors_iff]
      refine ⟨fun hav ↦ ?_, ?_⟩
      · by_cases hvb : v = b
        · exact Or.inl hvb
        · have hva : v ≠ a := (T.ne_of_adj hav).symm
          have hvc : v ≠ c := fun h ↦ by
            subst h
            exact hTree.isAcyclic (.cons hav (.cons hbc.symm (.cons hab.symm .nil))) (by
              simp [Walk.cons_isCycle_iff, hab_ne, hac_ne, hab_ne.symm, hbc_ne.symm,
                hac_ne.symm])
          exact Or.inr ⟨hav, (hleaf_eq v).mpr ⟨hva, hvb, hvc⟩⟩
      · rintro (rfl | ⟨hav, _⟩)
        · exact hab
        · exact hav
    have hnb_c : T.neighborFinset c = insert b (Set.toFinset (T.leafNeighbors c)) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Set.mem_toFinset, mem_leafNeighbors_iff]
      refine ⟨fun hcv ↦ ?_, ?_⟩
      · by_cases hvb : v = b
        · exact Or.inl hvb
        · have hvc : v ≠ c := (T.ne_of_adj hcv).symm
          have hva : v ≠ a := fun h ↦ by
            subst h
            exact hTree.isAcyclic (.cons hcv (.cons hab (.cons hbc .nil))) (by
              simp [Walk.cons_isCycle_iff, hab_ne, hbc_ne, hac_ne, hbc_ne.symm, hac_ne.symm])
          exact Or.inr ⟨hcv, (hleaf_eq v).mpr ⟨hva, hvb, hvc⟩⟩
      · rintro (rfl | ⟨hcv, _⟩)
        · exact hbc.symm
        · exact hcv
    have hnb_b : T.neighborFinset b = insert a (insert c (Set.toFinset (T.leafNeighbors b))) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_insert, Set.mem_toFinset, mem_leafNeighbors_iff]
      refine ⟨fun hbv ↦ ?_, ?_⟩
      · by_cases hva : v = a
        · exact Or.inl hva
        · by_cases hvc : v = c
          · exact Or.inr (Or.inl hvc)
          · exact Or.inr (Or.inr ⟨hbv, (hleaf_eq v).mpr ⟨hva, (T.ne_of_adj hbv).symm, hvc⟩⟩)
      · rintro (rfl | rfl | ⟨hbv, _⟩)
        · exact hab.symm
        · exact hbc
        · exact hbv
    have hb_not_leaf : ¬ T.IsLeaf b := hb_nl.not_isLeaf
    have ha_not_leaf : ¬ T.IsLeaf a := ha_nl.not_isLeaf
    have hc_not_leaf : ¬ T.IsLeaf c := hc_nl.not_isLeaf
    have hcard_fin_eq : ∀ u : V, (T.neighborFinset u).card = (T.neighborSet u).ncard := fun u ↦ by
      rw [← Set.ncard_coe_finset, coe_neighborFinset]
    have hcard_la : (T.leafNeighbors a).ncard = s := by
      have hcard_fin : (T.neighborFinset a).card = s + 1 := (hcard_fin_eq a).trans hdega
      have hnot : b ∉ (T.leafNeighbors a).toFinset := fun h ↦
        hb_not_leaf (Set.mem_toFinset.mp h).2
      rw [hnb_a, Finset.card_insert_of_notMem hnot] at hcard_fin
      rw [Set.ncard_eq_toFinset_card']
      omega
    have hcard_lc : (T.leafNeighbors c).ncard = s := by
      have hcard_fin : (T.neighborFinset c).card = s + 1 := (hcard_fin_eq c).trans hdegc
      have hnot : b ∉ (T.leafNeighbors c).toFinset := fun h ↦
        hb_not_leaf (Set.mem_toFinset.mp h).2
      rw [hnb_c, Finset.card_insert_of_notMem hnot] at hcard_fin
      rw [Set.ncard_eq_toFinset_card']
      omega
    let s' : ℕ := (T.leafNeighbors b).ncard
    have hs'_lt : s' < s := by
      have hcard_fin : (T.neighborFinset b).card ≤ s + 1 := (hcard_fin_eq b).le.trans hdegb
      have hnot_c : c ∉ (T.leafNeighbors b).toFinset := fun h ↦
        hc_not_leaf (Set.mem_toFinset.mp h).2
      have hnot_a : a ∉ insert c (T.leafNeighbors b).toFinset := fun h ↦ by
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact hac_ne heq
        · exact ha_not_leaf (Set.mem_toFinset.mp hmem).2
      rw [hnb_b, Finset.card_insert_of_notMem hnot_a,
        Finset.card_insert_of_notMem hnot_c] at hcard_fin
      have hs'_eq : (T.leafNeighbors b).toFinset.card = s' := (Set.ncard_eq_toFinset_card' _).symm
      omega
    refine ⟨hs1, s', hs'_lt, ?_⟩
    let p : Fin 3 → ℕ := ![s, s', s]
    let spine : Fin 3 → V := ![a, b, c]
    have hspine_inj : Function.Injective spine := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [spine] at hij
      exacts [rfl, (hab_ne hij).elim, (hac_ne hij).elim, (hab_ne.symm hij).elim, rfl,
        (hbc_ne hij).elim, (hac_ne.symm hij).elim, (hbc_ne.symm hij).elim, rfl]
    let eq0 : Fin (p 0) ≃ (Set.toFinset (T.leafNeighbors a)) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card', hcard_la]; rfl)).symm
    let eq1 : Fin (p 1) ≃ (Set.toFinset (T.leafNeighbors b)) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card']; rfl)).symm
    let eq2 : Fin (p 2) ≃ (Set.toFinset (T.leafNeighbors c)) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card', hcard_lc]; rfl)).symm
    let f : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i)) → V
      | .inl i => spine i
      | .inr ⟨0, k⟩ => (eq0 k).1
      | .inr ⟨1, k⟩ => (eq1 k).1
      | .inr ⟨2, k⟩ => (eq2 k).1
    have hf_leaf_mem : ∀ (i : Fin 3) (k : Fin (p i)),
        f (.inr ⟨i, k⟩) ∈ T.leafNeighbors (spine i) := by
      intro i k
      fin_cases i
      · exact Set.mem_toFinset.mp (eq0 k).2
      · exact Set.mem_toFinset.mp (eq1 k).2
      · exact Set.mem_toFinset.mp (eq2 k).2
    have hf_inj : Function.Injective f := by
      rintro (i | ⟨i, k₁⟩) (j | ⟨j, k₂⟩) h
      · exact congrArg Sum.inl (hspine_inj h)
      · have hmem := (hf_leaf_mem j k₂).2
        have heq : f (.inr ⟨j, k₂⟩) = spine i := h.symm
        rw [heq] at hmem
        fin_cases i
        · exact (ha_not_leaf hmem).elim
        · exact (hb_not_leaf hmem).elim
        · exact (hc_not_leaf hmem).elim
      · have hmem := (hf_leaf_mem i k₁).2
        have heq : f (.inr ⟨i, k₁⟩) = spine j := h
        rw [heq] at hmem
        fin_cases j
        · exact (ha_not_leaf hmem).elim
        · exact (hb_not_leaf hmem).elim
        · exact (hc_not_leaf hmem).elim
      · have hij : i = j := by
          by_contra hne
          have h1 := hf_leaf_mem i k₁
          have h2 := hf_leaf_mem j k₂
          have heq : f (.inr ⟨i, k₁⟩) = f (.inr ⟨j, k₂⟩) := h
          rw [heq] at h1
          exact Set.disjoint_left.mp (T.disjoint_leafNeighbors_of_ne (hspine_inj.ne hne)) h1 h2
        subst hij
        fin_cases i
        · have hk : k₁ = k₂ := eq0.injective (Subtype.ext h)
          subst hk; rfl
        · have hk : k₁ = k₂ := eq1.injective (Subtype.ext h)
          subst hk; rfl
        · have hk : k₁ = k₂ := eq2.injective (Subtype.ext h)
          subst hk; rfl
    have hf_surj : Function.Surjective f := by
      intro v
      by_cases hva : v = a
      · exact ⟨.inl 0, hva.symm⟩
      · by_cases hvb : v = b
        · exact ⟨.inl 1, hvb.symm⟩
        · by_cases hvc : v = c
          · exact ⟨.inl 2, hvc.symm⟩
          · have hv_leaf : T.IsLeaf v := hleaves v hva hvb hvc
            obtain ⟨u, huv⟩ := hv_leaf.nonempty_neighborSet
            have hu_nl : T.IsNonLeaf u :=
              hTree.connected.isNonLeaf_of_adj_isLeaf hcard3 huv.symm hv_leaf
            have hu_abc : u = a ∨ u = b ∨ u = c := by
              by_contra! hnot
              exact hu_nl.not_isLeaf (hleaves u hnot.1 hnot.2.1 hnot.2.2)
            rcases hu_abc with rfl | rfl | rfl
            · obtain ⟨k, hk⟩ := eq0.surjective ⟨v, Set.mem_toFinset.mpr ⟨huv.symm, hv_leaf⟩⟩
              exact ⟨.inr ⟨0, k⟩, congrArg Subtype.val hk⟩
            · obtain ⟨k, hk⟩ := eq1.surjective ⟨v, Set.mem_toFinset.mpr ⟨huv.symm, hv_leaf⟩⟩
              exact ⟨.inr ⟨1, k⟩, congrArg Subtype.val hk⟩
            · obtain ⟨k, hk⟩ := eq2.surjective ⟨v, Set.mem_toFinset.mpr ⟨huv.symm, hv_leaf⟩⟩
              exact ⟨.inr ⟨2, k⟩, congrArg Subtype.val hk⟩
    let eqV : (Fin 3 ⊕ (Σ i : Fin 3, Fin (p i))) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    refine ⟨⟨eqV.symm, ?_⟩⟩
    intro x y
    rw [← eqV.apply_symm_apply x, ← eqV.apply_symm_apply y]
    generalize eqV.symm x = x'
    generalize eqV.symm y = y'
    simp only [Equiv.symm_apply_apply]
    change (caterpillarGraph p).Adj x' y' ↔ T.Adj (f x') (f y')
    rw [iff_comm]
    rcases x' with i | ⟨i, k₁⟩ <;> rcases y' with j | ⟨j, k₂⟩
    · rw [caterpillarGraph_adj_inl_inl]
      have h_not_ac : ¬ T.Adj a c := fun hac ↦
        hTree.isAcyclic (.cons hab (.cons hbc (.cons hac.symm .nil))) (by
          simp [Walk.cons_isCycle_iff, hab_ne, hbc_ne, hac_ne, hab_ne.symm, hac_ne.symm])
      have h_not_ca : ¬ T.Adj c a := fun hca ↦ h_not_ac hca.symm
      fin_cases i <;> fin_cases j <;>
        simp [f, spine, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, h_not_ac, h_not_ca]
    · rw [caterpillarGraph_adj_inl_inr]
      have hmem := hf_leaf_mem j k₂
      refine ⟨fun hadj ↦ ?_, fun hij ↦ hij ▸ hmem.1⟩
      exact hspine_inj (hmem.2.eq_of_adj hmem.1.symm hadj.symm).symm
    · rw [caterpillarGraph_adj_inr_inl]
      have hmem := hf_leaf_mem i k₁
      refine ⟨fun hadj ↦ ?_, fun hij ↦ hij ▸ hmem.1.symm⟩
      exact hspine_inj (hmem.2.eq_of_adj hmem.1.symm hadj)
    · rw [caterpillarGraph_adj_inr_inr]
      exact ⟨fun hadj ↦ hTree.connected.not_adj_of_isLeaf_of_isLeaf hcard3
        (hf_leaf_mem i k₁).2 (hf_leaf_mem j k₂).2 hadj, False.elim⟩
  · rintro ⟨hs1, s', hs'_lt, ⟨e⟩⟩
    let p : Fin 3 → ℕ := ![s, s', s]
    have htree_p : (caterpillarGraph p).IsTree := isTree_caterpillarGraph p (by omega)
    have : Nonempty V := ⟨e.symm (.inl 0)⟩
    have htree_T : T.IsTree :=
      { connected := ⟨fun u v ↦ by
          obtain ⟨w⟩ := htree_p.connected (e u) (e v)
          exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩⟩
        isAcyclic := htree_p.isAcyclic.comap e.toEmbedding e.injective }
    have hcard_eq : ∀ u : Fin 3 ⊕ (Σ i : Fin 3, Fin (p i)),
        (T.neighborSet (e.symm u)).ncard = (caterpillarGraph p).degree u := fun u ↦ by
      rw [← e.symm.image_neighborSet, Set.ncard_image_of_injective _ e.symm.injective,
        Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
    refine ⟨inferInstance, htree_T, e.symm (.inl 0), e.symm (.inl 1), e.symm (.inl 2), ?_⟩
    refine ⟨e.symm.injective.ne (fun h ↦ by cases h),
      e.symm.injective.ne (fun h ↦ by cases h),
      e.symm.injective.ne (fun h ↦ by cases h),
      e.symm.map_adj_iff.mpr (by simp [caterpillarGraph_adj_inl_inl, pathGraph_adj]),
      e.symm.map_adj_iff.mpr (by simp [caterpillarGraph_adj_inl_inl, pathGraph_adj]),
      ?_, ?_, ?_, ?_⟩
    · rw [hcard_eq (.inl 0), degree_caterpillarGraph_inl_of_endpoint p (by omega) (Or.inl rfl)]
      simp [p]
    · rw [hcard_eq (.inl 2), degree_caterpillarGraph_inl_of_endpoint p (by omega) (Or.inr rfl)]
      simp [p]
    · rw [hcard_eq (.inl 1), degree_caterpillarGraph_inl_of_interior p (by decide) (by decide)]
      simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega
    · intro v hva hvb hvc
      obtain ⟨x, rfl⟩ := e.symm.surjective v
      rw [← e.symm.isLeaf_iff x]
      rcases x with i | ⟨i, k⟩
      · fin_cases i
        · exact (hva rfl).elim
        · exact (hvb rfl).elim
        · exact (hvc rfl).elim
      · exact isLeaf_caterpillarGraph_inr p i k

end SuitableCaterpillars

/-! ### 4. Woven Graphs -/

section Woven

/-- A graph `G` is **`k`-woven** if, whenever `F` is a finite graph and `uv` is an edge of `F`
contained in every copy of `G` in `F`, there exists a set `Y ⊆ E(F) \ {uv}` of edges incident to
`u` or `v`, with at most `k` incident to `u` and at most `k` incident to `v`, meeting every copy
of `G` in `F`. -/
@[nolint defsWithUnderscore]
def IsKWoven {W : Type*} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (F : SimpleGraph V) (u v : V),
    F.Adj u v →
    (∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) = s(u, v)) →
    ∃ Y : Set (Sym2 V),
      Y ⊆ F.edgeSet \ {s(u, v)} ∧
      (∀ e ∈ Y, u ∈ e ∨ v ∈ e) ∧
      {e ∈ Y | u ∈ e}.ncard ≤ k ∧
      {e ∈ Y | v ∈ e}.ncard ≤ k ∧
      ∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) ∈ Y

/-- Definitional unfolding of `IsKWoven`. -/
lemma isKWoven_def {W : Type*} (G : SimpleGraph W) (k : ℕ) :
    IsKWoven G k =
      (∀ {V : Type} [Finite V] (F : SimpleGraph V) (u v : V),
        F.Adj u v →
        (∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) = s(u, v)) →
        ∃ Y : Set (Sym2 V),
          Y ⊆ F.edgeSet \ {s(u, v)} ∧
          (∀ e ∈ Y, u ∈ e ∨ v ∈ e) ∧
          {e ∈ Y | u ∈ e}.ncard ≤ k ∧
          {e ∈ Y | v ∈ e}.ncard ≤ k ∧
          ∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) ∈ Y) := by rfl

/-- Transfer of `IsKWoven` to finite graphs in any universe `Type u`. -/
theorem IsKWoven.elim {W : Type*} {G : SimpleGraph W} {k : ℕ} (hk : IsKWoven G k)
    {V : Type*} [Finite V] (F : SimpleGraph V) (u v : V) (huv : F.Adj u v)
    (hall : ∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) = s(u, v)) :
    ∃ Y : Set (Sym2 V),
      Y ⊆ F.edgeSet \ {s(u, v)} ∧
      (∀ e ∈ Y, u ∈ e ∨ v ∈ e) ∧
      {e ∈ Y | u ∈ e}.ncard ≤ k ∧
      {e ∈ Y | v ∈ e}.ncard ≤ k ∧
      ∀ f : G.Copy F, ∃ x y : W, G.Adj x y ∧ s(f x, f y) ∈ Y := by
  classical
  have := Fintype.ofFinite V
  let equiv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := F.map equiv.toEmbedding
  let iso : F ≃g F' := Iso.map equiv F
  have hall' : ∀ f : G.Copy F', ∃ x y : W, G.Adj x y ∧ s(f x, f y) = s(equiv u, equiv v) := by
    intro f
    obtain ⟨x, y, hxy, heq⟩ := hall (iso.symm.toCopy.comp f)
    refine ⟨x, y, hxy, ?_⟩
    have hmap := congrArg (Sym2.map equiv) heq
    change s(equiv (equiv.symm (f x)), equiv (equiv.symm (f y))) =
      s(equiv u, equiv v) at hmap
    simpa only [Equiv.apply_symm_apply] using hmap
  obtain ⟨Y', hYsub, hYinc, hYu, hYv, hYcov⟩ :=
    hk F' (equiv u) (equiv v) (iso.map_adj_iff.mpr huv) hall'
  let Y : Set (Sym2 V) := Sym2.map equiv.symm '' Y'
  refine ⟨Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨he'E, he'ne⟩ := hYsub he'
    refine ⟨?_, fun heq ↦ he'ne ?_⟩
    · induction e' using Sym2.inductionOn with | hf x y =>
      rw [Sym2.map_mk] at *
      change F.Adj (equiv.symm x) (equiv.symm y)
      rw [mem_edgeSet] at he'E
      exact iso.symm.map_adj_iff.mpr he'E
    · have hmap := congrArg (Sym2.map equiv) heq
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id] at hmap
      simpa using hmap
  · intro e he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.inductionOn with | hf x y =>
    simp only [Sym2.map_mk, Sym2.mem_iff]
    have hmem := hYinc s(x, y) he'
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with (hx | hy) | (hx | hy)
    · exact Or.inl (Or.inl (equiv.eq_symm_apply.mpr hx))
    · exact Or.inl (Or.inr (equiv.eq_symm_apply.mpr hy))
    · exact Or.inr (Or.inl (equiv.eq_symm_apply.mpr hx))
    · exact Or.inr (Or.inr (equiv.eq_symm_apply.mpr hy))
  · have hinj : Function.Injective (Sym2.map equiv.symm) :=
      fun e₁ e₂ h ↦ by simpa [Sym2.map_map] using congrArg (Sym2.map equiv) h
    have hsub : {e ∈ Y | u ∈ e} = Sym2.map equiv.symm '' {e' ∈ Y' | equiv u ∈ e'} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, Y]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hue⟩
        refine ⟨e', ⟨he', ?_⟩, rfl⟩
        induction e' using Sym2.inductionOn with | hf x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hue ⊢
        rcases hue with rfl | rfl <;> simp
      · rintro ⟨e', ⟨he', hue'⟩, rfl⟩
        refine ⟨⟨e', he', rfl⟩, ?_⟩
        induction e' using Sym2.inductionOn with | hf x y =>
        simp only [Sym2.mem_iff, Sym2.map_mk] at hue' ⊢
        rcases hue' with rfl | rfl <;> simp
    rw [hsub, Set.ncard_image_of_injective _ hinj]
    exact hYu
  · have hinj : Function.Injective (Sym2.map equiv.symm) :=
      fun e₁ e₂ h ↦ by simpa [Sym2.map_map] using congrArg (Sym2.map equiv) h
    have hsub : {e ∈ Y | v ∈ e} = Sym2.map equiv.symm '' {e' ∈ Y' | equiv v ∈ e'} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, Y]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hve⟩
        refine ⟨e', ⟨he', ?_⟩, rfl⟩
        induction e' using Sym2.inductionOn with | hf x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hve ⊢
        rcases hve with rfl | rfl <;> simp
      · rintro ⟨e', ⟨he', hve'⟩, rfl⟩
        refine ⟨⟨e', he', rfl⟩, ?_⟩
        induction e' using Sym2.inductionOn with | hf x y =>
        simp only [Sym2.mem_iff, Sym2.map_mk] at hve' ⊢
        rcases hve' with rfl | rfl <;> simp
    rw [hsub, Set.ncard_image_of_injective _ hinj]
    exact hYv
  · intro f
    obtain ⟨x, y, hxy, hmem⟩ := hYcov (iso.toCopy.comp f)
    refine ⟨x, y, hxy, ⟨s(equiv (f x), equiv (f y)), hmem, ?_⟩⟩
    simp [Sym2.map_mk]

end Woven

/-! ### 5. Tree Classes `\mathcal{T}` and `\mathcal{T}'` -/

section TreeClasses

/-- A vertex `v` lies on a longest path of `T` if there exists a path in `T` of length `T.diam`
whose vertex support contains `v`. -/
@[nolint defsWithUnderscore]
def OnLongestPath {V : Type*} (T : SimpleGraph V) (v : V) : Prop :=
  ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ p.length = T.diam ∧ v ∈ p.support

/-- Definitional unfolding of `OnLongestPath`. -/
lemma onLongestPath_def {V : Type*} (T : SimpleGraph V) (v : V) :
    OnLongestPath T v =
      (∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ p.length = T.diam ∧ v ∈ p.support) := by rfl

/-- Characterization of `OnLongestPath`. -/
@[simp, grind =]
lemma onLongestPath_iff {V : Type*} {T : SimpleGraph V} {v : V} :
    OnLongestPath T v ↔
      ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ p.length = T.diam ∧ v ∈ p.support := by rfl

/-- The tree class `\mathcal{T}`: finite trees `T` of diameter at least `3` such that whenever
`T.diam` is even, every neighbor of a central vertex has degree at most `2`, and if `T.diam = 4`
then every central vertex has degree at least `3`. -/
@[nolint defsWithUnderscore]
def InClassT {V : Type*} (T : SimpleGraph V) : Prop :=
  Finite V ∧ T.IsTree ∧ 3 ≤ T.diam ∧
    (Even T.diam →
      (∀ x ∈ T.center, ∀ y : V, T.Adj x y → (T.neighborSet y).ncard ≤ 2) ∧
      (T.diam = 4 → ∀ x ∈ T.center, 3 ≤ (T.neighborSet x).ncard))

/-- Definitional unfolding of `InClassT`. -/
lemma inClassT_def {V : Type*} (T : SimpleGraph V) :
    InClassT T =
      (Finite V ∧ T.IsTree ∧ 3 ≤ T.diam ∧
        (Even T.diam →
          (∀ x ∈ T.center, ∀ y : V, T.Adj x y → (T.neighborSet y).ncard ≤ 2) ∧
          (T.diam = 4 → ∀ x ∈ T.center, 3 ≤ (T.neighborSet x).ncard))) := by rfl

/-- The slightly larger tree class `\mathcal{T}'` from Section 4 (`paper.tex:687-691`), recorded
literally without the `3 ≤ T.diam` lower bound: finite trees `T` of odd diameter, or of even
diameter such that each central vertex has at most one neighbor of degree at least `3` lying on a
longest path and (when `T.diam = 4`) has degree at least `3`. -/
@[nolint defsWithUnderscore]
def InClassT' {V : Type*} (T : SimpleGraph V) : Prop :=
  Finite V ∧ T.IsTree ∧
    (Odd T.diam ∨
      (Even T.diam ∧
        (∀ x ∈ T.center,
          {y : V | T.Adj x y ∧ 3 ≤ (T.neighborSet y).ncard ∧ OnLongestPath T y}.ncard ≤ 1) ∧
        (T.diam = 4 → ∀ x ∈ T.center, 3 ≤ (T.neighborSet x).ncard)))

/-- Definitional unfolding of `InClassT'`. -/
lemma inClassT'_def {V : Type*} (T : SimpleGraph V) :
    InClassT' T =
      (Finite V ∧ T.IsTree ∧
        (Odd T.diam ∨
          (Even T.diam ∧
            (∀ x ∈ T.center,
              {y : V | T.Adj x y ∧ 3 ≤ (T.neighborSet y).ncard ∧ OnLongestPath T y}.ncard ≤ 1) ∧
            (T.diam = 4 → ∀ x ∈ T.center, 3 ≤ (T.neighborSet x).ncard)))) := by rfl

/-- Every tree in `\mathcal{T}` belongs to `\mathcal{T}'` and has diameter at least `3`. -/
theorem InClassT.inClassT' {V : Type*} {T : SimpleGraph V} (hT : InClassT T) :
    InClassT' T ∧ 3 ≤ T.diam := by
  refine ⟨⟨hT.1, hT.2.1, ?_⟩, hT.2.2.1⟩
  rcases Nat.even_or_odd T.diam with heven | hodd
  · right
    obtain ⟨hdeg2, hdeg4⟩ := hT.2.2.2 heven
    refine ⟨heven, fun x hx ↦ ?_, hdeg4⟩
    have hemp : {y : V | T.Adj x y ∧ 3 ≤ (T.neighborSet y).ncard ∧ OnLongestPath T y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxy h3 _
      have hle := hdeg2 x hx y hxy
      omega
    rw [hemp, Set.ncard_empty]
    omega
  · exact Or.inl hodd

end TreeClasses

/-! ### 6. Determiners -/

section Determiners

/-- A graph `D` with a distinguished edge `uv` (`D.Adj u v`) is a **`(G, H, uv)`-determiner**
if `D` is not edge-Ramsey for `(G, H)` and every `(G, H)`-free two-coloring of `E(D)` colors
`uv` red (color `0`). -/
@[nolint defsWithUnderscore]
def IsDeterminer {V W₀ W₁ : Type*} (D : SimpleGraph V) (u v : V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : Prop :=
  ∃ huv : D.Adj u v, ¬ D.IsEdgeRamsey₂ G H ∧
    ∀ C : D.EdgeLabeling (Fin 2),
      ¬ G ⊑ C.labelGraph 0 → ¬ H ⊑ C.labelGraph 1 → C.get u v huv = 0

/-- Definitional unfolding of `IsDeterminer`. -/
lemma isDeterminer_def {V W₀ W₁ : Type*} (D : SimpleGraph V) (u v : V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    IsDeterminer D u v G H =
      (∃ huv : D.Adj u v, ¬ D.IsEdgeRamsey₂ G H ∧
        ∀ C : D.EdgeLabeling (Fin 2),
          ¬ G ⊑ C.labelGraph 0 → ¬ H ⊑ C.labelGraph 1 → C.get u v huv = 0) := by rfl

/-- A `(G, H, uv)`-determiner `D` is **well-behaved** if it admits a `(G, H)`-free two-coloring
in which every edge incident to `uv` (other than `uv` itself) is colored blue (color `1`). -/
@[nolint defsWithUnderscore]
def IsWellBehavedDeterminer {V W₀ W₁ : Type*} (D : SimpleGraph V) (u v : V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : Prop :=
  IsDeterminer D u v G H ∧
    ∃ C : D.EdgeLabeling (Fin 2),
      ¬ G ⊑ C.labelGraph 0 ∧ ¬ H ⊑ C.labelGraph 1 ∧
      ∀ x y : V, (hxy : D.Adj x y) → s(x, y) ≠ s(u, v) →
        (x = u ∨ x = v ∨ y = u ∨ y = v) → C.get x y hxy = 1

/-- Definitional unfolding of `IsWellBehavedDeterminer`. -/
lemma isWellBehavedDeterminer_def {V W₀ W₁ : Type*} (D : SimpleGraph V) (u v : V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    IsWellBehavedDeterminer D u v G H =
      (IsDeterminer D u v G H ∧
        ∃ C : D.EdgeLabeling (Fin 2),
          ¬ G ⊑ C.labelGraph 0 ∧ ¬ H ⊑ C.labelGraph 1 ∧
          ∀ x y : V, (hxy : D.Adj x y) → s(x, y) ≠ s(u, v) →
            (x = u ∨ x = v ∨ y = u ∨ y = v) → C.get x y hxy = 1) := by rfl

end Determiners

/-! ### 7. Open Questions -/

section OpenQuestions

/-- **Question 1.2** (Fox, Grinshpun, Liebenau, Person, and Szabó 2014):
Are there two non-isomorphic connected finite graphs that are symmetrically Ramsey equivalent? -/
@[nolint defsWithUnderscore]
def QuestMain : Prop :=
  ∃ (V₁ V₂ : Type) (_ : Finite V₁) (_ : Finite V₂)
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
    H₁.Connected ∧ H₂.Connected ∧ IsEmpty (H₁ ≃g H₂) ∧ AreSymmRamseyEquiv H₁ H₂

/-- **Question 5.1**: Are there connected finite graphs `G` and `H`
forming an asymmetric pair (`G ≄g H`) and an integer `t ≥ 3` such that `(G, H) ~ (K_t, K_t)`? -/
@[nolint defsWithUnderscore]
def QuestClique : Prop :=
  ∃ (t : ℕ) (V₁ V₂ : Type) (_ : Finite V₁) (_ : Finite V₂)
    (G : SimpleGraph V₁) (H : SimpleGraph V₂),
    3 ≤ t ∧ G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧
      AreRamseyEquiv G H (⊤ : SimpleGraph (Fin t)) (⊤ : SimpleGraph (Fin t))

end OpenQuestions

end Papers.arxiv_2206_03898
