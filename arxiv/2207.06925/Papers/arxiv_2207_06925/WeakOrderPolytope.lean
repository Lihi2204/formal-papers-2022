module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.FacetAdjacency
public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Finset.Powerset

/-!
# Flow Polytope for the Weak Order Polytope

Formalization of Section 9.1 of Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering
polytopes and flow polytopes* (`arXiv:2207.06925v1`), constructing the weak order flow network
$D_{\mathrm{WO}}^{\mathcal{C}}$ and flow polytope $\mathcal{F}(D_{\mathrm{WO}}^{\mathcal{C}})$,
establishing the path-to-weak-order bijection, vertex adjacency, exact diameter characterization,
repaired facet characterization and pairwise facet adjacency, and explicit counterexamples for the
un-repaired edge cases in `arXiv:2207.06925v1`.

## Main declarations

- `Papers.«arxiv-2207.06925».woDigraph`, `Papers.«arxiv-2207.06925».WeakOrdering`,
  `Papers.«arxiv-2207.06925».IsWOBeginningSet`, `Papers.«arxiv-2207.06925».WOCoincideOn`,
  `Papers.«arxiv-2207.06925».woPathEquiv`, `Papers.«arxiv-2207.06925».eq_char_wo`: the weak order
  network, weak orderings on `Order.IsPreferenceRel`, beginning sets, path-to-weak-order
  bijection, and equivalence-class decomposition along path arcs.
- `Papers.«arxiv-2207.06925».ex_weak_order`, `Papers.«arxiv-2207.06925».prop_WO_vertex_adj`,
  `Papers.«arxiv-2207.06925».universalWeakOrdering`,
  `Papers.«arxiv-2207.06925».isAdjacentVertices_universalWeakOrdering`,
  `Papers.«arxiv-2207.06925».diam_vertexGraph_wo_eq_two_iff`,
  `Papers.«arxiv-2207.06925».prop_WO_facet_adj`,
  `Papers.«arxiv-2207.06925».prop_WO_vertex_and_facet_adj_witness`: the `Fin 2` triangle example,
  vertex adjacency characterization, universal-vertex adjacency, exact diameter `2 ↔ 4 ≤ |C|`,
  repaired facet characterization and pairwise facet adjacency, and non-degenerate witnesses.
- `Papers.«arxiv-2207.06925».wo_beginning_set_literal_counterexample`,
  `Papers.«arxiv-2207.06925».wo_diam_fin3_counterexample`,
  `Papers.«arxiv-2207.06925».wo_facet_fin3_counterexamples`: counterexamples to the reversed-order
  beginning-set typo, the `|C| = 3` diameter-`2` claim, and the `S ≠ ∅ ∧ T ≠ C` facet condition.

## Source correspondence

- Section 9.1 (`Eq_char_wo`, `fig_weak_order`, `ex_weak_order`, `prop_WO_vertex_adj`,
  `prop_WO_facet_adj`): `woDigraph`, `WeakOrdering`, `IsWOBeginningSet`, `woPathEquiv`,
  `eq_char_wo`, `ex_weak_order`, `prop_WO_vertex_adj`, `universalWeakOrdering`,
  `isAdjacentVertices_universalWeakOrdering`, `diam_vertexGraph_wo_eq_two_iff`,
  `prop_WO_facet_adj`, `prop_WO_vertex_and_facet_adj_witness`,
  `wo_beginning_set_literal_counterexample`, `wo_diam_fin3_counterexample`,
  `wo_facet_fin3_counterexamples`.

## Formalization notes

- Section 9.1 defines a beginning set of `V` via `i ∈ S ∧ i ≥_V j → j ∈ S`, reversing the
  inequality of `Eq_char_wo` and `Eq_infty` (`wo_beginning_set_literal_counterexample`).
- For `|C| = 3`, every two distinct weak orders coincide on any singleton or its complement, so the
  vertex graph of `F(D_WO^C)` is complete (`diam = 1`, `wo_diam_fin3_counterexample`).
- For `|C| ≥ 3`, arcs `(∅, T)` with `|T| ≥ 2` and `(S, C)` with `|C \ S| ≥ 2` also define facets
  of `F(D_WO^C)` (`prop_WO_facet_adj`, `wo_facet_fin3_counterexamples`).
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Shared reduced-network, degree, and corridor helpers -/

section SharedHelpers

variable {N : Type*}

/-- An acyclic digraph with distinct source `s ≠ t` such that every vertex `v` lies on a directed
walk `s →* v →* t` is reduced on `(s, t)`. -/
lemma isReduced_of_reach {D : Digraph N} (hD : D.IsAcyclic) {s t : N} (hst : s ≠ t)
    (hreach : ∀ v : N, Relation.ReflTransGen D.Adj s v ∧ Relation.ReflTransGen D.Adj v t) :
    IsReduced D s t := by
  have harc : ∀ a : Arc D, a ∈ redArcs D s t := by
    intro a
    obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreach a.1.1).1
    obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreach a.1.2).2
    let q : ArrowWalk D.AdjHom s t := (p₁.cons ⟨a.2⟩).comp p₂
    refine ⟨arcSetOfWalk q, isSTPath_arcSetOfWalk hD hst q, ?_⟩
    rw [arcSetOfWalk_comp, arcSetOfWalk_cons]; exact Or.inl (Set.mem_insert _ _)
  refine ⟨fun v ↦ ?_, harc⟩
  obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreach v).1
  obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hreach v).2
  cases p₁ with
  | nil =>
    obtain ⟨x, y, e, _, hxs, _⟩ := ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂
      (Set.mem_singleton s) (by simpa [Set.mem_singleton_iff] using hst.symm)
    rw [Set.mem_singleton_iff] at hxs
    exact ⟨⟨(x, y), e.down⟩, harc _, Or.inl hxs⟩
  | @cons u _ _ e => exact ⟨⟨(u, v), e.down⟩, harc _, Or.inr rfl⟩

/-- In a reduced network, the reduced in-degree at `v` equals `D.inDegree v`. -/
lemma redInDeg_eq_inDegree_of_isReduced [Fintype N] {D : Digraph N} {s t : N}
    (hred : IsReduced D s t) (v : N) : redInDeg D s t v = D.inDegree v := by
  classical
  rw [redInDeg_def, D.inDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨a, _, hav⟩ ↦ ⟨a.1.1, hav ▸ a.2⟩
      invFun := fun ⟨u, huv⟩ ↦ ⟨⟨(u, v), huv⟩, hred.2 _, rfl⟩
      left_inv := fun ⟨a, _, hav⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl hav.symm))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- In a reduced network, the reduced out-degree at `v` equals `D.outDegree v`. -/
lemma redOutDeg_eq_outDegree_of_isReduced [Fintype N] {D : Digraph N} {s t : N}
    (hred : IsReduced D s t) (v : N) : redOutDeg D s t v = D.outDegree v := by
  classical
  rw [redOutDeg_def, D.outDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨a, _, hav⟩ ↦ ⟨a.1.2, hav ▸ a.2⟩
      invFun := fun ⟨w, hvw⟩ ↦ ⟨⟨(v, w), hvw⟩, hred.2 _, rfl⟩
      left_inv := fun ⟨a, _, hav⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext hav.symm rfl))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- If an acyclic network has no vertex of reduced in-degree `1` and reduced out-degree `1`, then
every corridor between `u₁` and `uₘ` is a single arc `{((u₁, uₘ), _)}` of cardinality `1`. -/
lemma isCorridorBetween_singleton_of_no_deg_one_one {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N}
    (hno : ∀ v : N, ¬ (redInDeg D s t v = 1 ∧ redOutDeg D s t v = 1))
    {u₁ uₘ : N} {K : Set (Arc D)} (hK : IsCorridorBetween D s t u₁ uₘ K) :
    ∃ e : D.AdjHom u₁ uₘ, K = {⟨(u₁, uₘ), e.down⟩} ∧ K.ncard = 1 := by
  obtain ⟨p, hp_pos, _, rfl, _, hint, _⟩ := hK
  cases p with
  | nil => simp at hp_pos
  | @cons w _ q e =>
    change ArrowWalk D.AdjHom u₁ w at q
    change D.AdjHom w uₘ at e
    cases q with
    | nil =>
      refine ⟨e, ?_, ?_⟩
      · rw [arcSetOfWalk_cons, arcSetOfWalk_nil]; ext x; simp
      · rw [arcSetOfWalk_cons, arcSetOfWalk_nil]
        have heq : (insert ⟨(u₁, uₘ), e.down⟩ ∅ : Set (Arc D)) = {⟨(u₁, uₘ), e.down⟩} := by
          ext x; simp
        rw [heq, Set.ncard_singleton]
    | @cons z _ q' e' =>
      exfalso
      let _ : Quiver N := ⟨D.AdjHom⟩
      have hw_mem : w ∈ ((q'.cons e').cons e).vertices := by
        change w ∈ (ArrowWalk.cons (ArrowWalk.cons q' e') e).vertices
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl (Quiver.Path.end_mem_vertices (q'.cons e'))
      have hwu1 : w ≠ u₁ := fun h ↦
        false_of_cycle_mid hD e'.down
          (h ▸ (reach_of_mem_vertices q' (Quiver.Path.end_mem_vertices q')).1)
      have hwum : w ≠ uₘ := hD.isLoopless.ne_of_adj e.down
      exact hno w (hint w hw_mem hwu1 hwum)

/-- If an acyclic network has no vertex of reduced in-degree `1` and reduced out-degree `1`, then
the corridor of every reduced arc `a` is `{a}` with endpoints `a.1.1` and `a.1.2`. -/
lemma corridorOf_singleton_of_no_deg_one_one [Finite N] {D : Digraph N}
    (hD : D.IsAcyclic) {s t : N}
    (hno : ∀ v : N, ¬ (redInDeg D s t v = 1 ∧ redOutDeg D s t v = 1))
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    corridorOf D s t a = {a} ∧ corridorInit D s t a = a.1.1 ∧ corridorTerm D s t a = a.1.2 := by
  have hc := corridorOf_spec hD ha
  obtain ⟨e, heq, _⟩ := isCorridorBetween_singleton_of_no_deg_one_one hD hno hc.1
  have ha_mem := hc.2
  rw [heq, Set.mem_singleton_iff] at ha_mem
  have hinit : a.1.1 = corridorInit D s t a := congrArg (fun x : Arc D ↦ x.1.1) ha_mem
  have hterm : a.1.2 = corridorTerm D s t a := congrArg (fun x : Arc D ↦ x.1.2) ha_mem
  exact ⟨heq ▸ congrArg singleton ha_mem.symm, hinit.symm, hterm.symm⟩

/-- A digraph admitting a strictly increasing `ℕ`-valued level function along arcs is acyclic. -/
lemma isAcyclic_of_level {V : Type*} (D : Digraph V) (lvl : V → ℕ)
    (hlvl : ∀ {u v}, D.Adj u v → lvl u < lvl v) : D.IsAcyclic := by
  have htrans : ∀ {u v}, Relation.TransGen D.Adj u v → lvl u < lvl v := fun h ↦ by
    induction h with
    | single h => exact hlvl h
    | tail _ h ih => exact ih.trans (hlvl h)
  exact fun v hv ↦ lt_irrefl (lvl v) (htrans hv)

private lemma two_pow_sub_one_ne_two (k : ℕ) : 2 ^ k - 1 ≠ 2 := by
  rcases k with _ | _ | k
  · decide
  · decide
  · have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma two_le_two_pow_sub_one_iff (k : ℕ) : 2 ≤ 2 ^ k - 1 ↔ 2 ≤ k := by
  rcases k with _ | _ | m
  · norm_num
  · norm_num
  · have h4 : 4 ≤ 2 ^ (m + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨fun _ ↦ Nat.le_add_left 2 m, fun _ ↦ ?_⟩
    calc 2 ≤ 4 - 1 := by decide
      _ ≤ 2 ^ (m + 2) - 1 := Nat.sub_le_sub_right h4 1

end SharedHelpers

/-! ### Section 9.1: Flow Polytope for the Weak Order Polytope -/

section WeakOrderFlowPolytope

/-- The weak order network $D_{\mathrm{WO}}^{\mathcal{C}}$ on subsets `Finset C`, with arcs
`S ⊂ T`, source `∅`, and sink `Finset.univ`. -/
def woDigraph (C : Type*) : Digraph (Finset C) where
  Adj S T := S ⊂ T

lemma woDigraph_def (C : Type*) : woDigraph C = ⟨fun S T ↦ S ⊂ T⟩ := rfl

@[simp, grind =] theorem woDigraph_adj (C : Type*) (S T : Finset C) :
    (woDigraph C).Adj S T ↔ S ⊂ T := .rfl

/-- Decidable adjacency instance for `woDigraph C`. -/
instance instDecidableRelWoDigraphAdj {C : Type*} [DecidableEq C] :
    DecidableRel (woDigraph C).Adj := fun S T ↦
  inferInstanceAs (Decidable (S ⊂ T))

/-- Finite arc type instance for `woDigraph C`. -/
instance instFintypeArcWoDigraph {C : Type*} [Fintype C] [DecidableEq C] :
    Fintype (Arc (woDigraph C)) :=
  Subtype.fintype (fun p : Finset C × Finset C ↦ (woDigraph C).Adj p.1 p.2)

/-- `woDigraph C` is acyclic for every type `C`. -/
theorem woDigraph_isAcyclic (C : Type*) : (woDigraph C).IsAcyclic :=
  isAcyclic_of_level (woDigraph C) Finset.card fun h ↦ Finset.card_lt_card h

private lemma reflTransGen_woDigraph_iff {C : Type*} {S T : Finset C} :
    Relation.ReflTransGen (woDigraph C).Adj S T ↔ S ⊆ T := by
  constructor
  · intro h; induction h with
    | refl => exact Finset.Subset.rfl
    | tail _ h ih => exact ih.trans (subset_of_ssubset h)
  · intro h
    rcases eq_or_ssubset_of_subset h with rfl | hlt
    · exact .refl
    · exact .single hlt

/-- For every finite nonempty type `C`, `(woDigraph C, ∅, Finset.univ)` is reduced. -/
theorem isReduced_woDigraph {C : Type*} [Fintype C] [Nonempty C] :
    IsReduced (woDigraph C) (∅ : Finset C) Finset.univ :=
  isReduced_of_reach (woDigraph_isAcyclic C) Finset.univ_nonempty.ne_empty.symm fun S ↦
    ⟨reflTransGen_woDigraph_iff.mpr (Finset.empty_subset S),
      reflTransGen_woDigraph_iff.mpr (Finset.subset_univ S)⟩

/-- Total preorders (weak orderings) on `C`, built on `Order.IsPreferenceRel` with the convention
that `W.1 a b` means `a ≤_W b` (`b ≥_W a`), so strict preference `i ≻_W j` is
`W.1 j i ∧ ¬ W.1 i j`. -/
abbrev WeakOrdering (C : Type*) : Type _ := {W : C → C → Prop // Order.IsPreferenceRel W}

/-- A subset `S : Finset C` is a beginning set of `W` if it is upward closed under `W.1`, i.e.,
`i ∈ S` and `W.1 i j` (`j ≥_W i`) implies `j ∈ S`. -/
def IsWOBeginningSet {C : Type*} (W : WeakOrdering C) (S : Finset C) : Prop :=
  ∀ i ∈ S, ∀ j : C, W.1 i j → j ∈ S

lemma isWOBeginningSet_def {C : Type*} (W : WeakOrdering C) (S : Finset C) :
    IsWOBeginningSet W S = (∀ i ∈ S, ∀ j : C, W.1 i j → j ∈ S) := rfl

@[simp, grind =] theorem mem_isWOBeginningSet_iff {C : Type*} {W : WeakOrdering C}
    {S : Finset C} : IsWOBeginningSet W S ↔ ∀ i ∈ S, ∀ j : C, W.1 i j → j ∈ S := .rfl

/-- Two weak orderings `W₁` and `W₂` coincide on `S : Finset C` if their preference relations agree
on all pairs in `S`. -/
def WOCoincideOn {C : Type*} (W₁ W₂ : WeakOrdering C) (S : Finset C) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, W₁.1 i j ↔ W₂.1 i j

lemma woCoincideOn_def {C : Type*} (W₁ W₂ : WeakOrdering C) (S : Finset C) :
    WOCoincideOn W₁ W₂ S = (∀ i ∈ S, ∀ j ∈ S, W₁.1 i j ↔ W₂.1 i j) := rfl

@[simp, grind =] theorem woCoincideOn_iff {C : Type*} {W₁ W₂ : WeakOrdering C}
    {S : Finset C} : WOCoincideOn W₁ W₂ S ↔ ∀ i ∈ S, ∀ j ∈ S, W₁.1 i j ↔ W₂.1 i j := .rfl

/-- The set of subsets visited by an `∅`–`Finset.univ` path `P` in `woDigraph C`. -/
def woPathNodes {C : Type*} [Fintype C] (P : Set (Arc (woDigraph C))) : Set (Finset C) :=
  {S | S = ∅ ∨ S = Finset.univ ∨ ∃ a ∈ P, a.1.1 = S ∨ a.1.2 = S}

lemma woPathNodes_def {C : Type*} [Fintype C] (P : Set (Arc (woDigraph C))) :
    woPathNodes P = {S | S = ∅ ∨ S = Finset.univ ∨ ∃ a ∈ P, a.1.1 = S ∨ a.1.2 = S} := rfl

private lemma mem_woPathNodes_iff_mem_vertices {C : Type*} [Fintype C]
    {p : ArrowWalk (woDigraph C).AdjHom (∅ : Finset C) Finset.univ} {S : Finset C} :
    S ∈ woPathNodes (arcSetOfWalk p) ↔ S ∈ p.vertices := by
  constructor
  · rintro (rfl | rfl | ⟨a, ha, rfl | rfl⟩)
    · exact @Quiver.Path.start_mem_vertices (Finset C) ⟨(woDigraph C).AdjHom⟩ _ _ p
    · exact @Quiver.Path.end_mem_vertices (Finset C) ⟨(woDigraph C).AdjHom⟩ _ _ p
    · exact (endpoints_mem_walk ha).1
    · exact (endpoints_mem_walk ha).2
  · intro hS
    rcases eq_or_ne S ∅ with rfl | h0
    · exact Or.inl rfl
    · rcases eq_or_ne S Finset.univ with rfl | hu
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨p₁, _, hp_split, _⟩ := walk_split_at_vertex p hS
        cases hp1 : p₁ with
        | nil => exact absurd (by subst hp1; rfl) h0.symm
        | @cons Z _ _ e =>
          refine Or.inr (Or.inr ⟨⟨(Z, S), e.down⟩, ?_, Or.inr rfl⟩)
          rw [hp_split, arcSetOfWalk_comp, hp1, arcSetOfWalk_cons]
          exact Or.inl (Set.mem_insert _ _)

private lemma walk_vertices_chain {C : Type*} {U V : Finset C}
    (p : ArrowWalk (woDigraph C).AdjHom U V) :
    ∀ X ∈ p.vertices, ∀ Y ∈ p.vertices, X ⊆ Y ∨ Y ⊆ X := by
  intro X hX Y hY
  obtain ⟨p₁, p₂, hp, _⟩ := walk_split_at_vertex p hX
  have hp_sub : ∀ Z ∈ p.vertices, Z ∈ p₁.vertices ∨ Z ∈ p₂.vertices := fun Z hZ ↦ by
    have hverts : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
      conv_lhs => rw [hp, ArrowWalk.vertices_comp]
    rw [hverts, List.mem_append] at hZ
    exact hZ.imp (fun h ↦ List.mem_of_mem_dropLast h) id
  rcases hp_sub Y hY with hY1 | hY2
  · right; exact reflTransGen_woDigraph_iff.mp (reach_of_mem_vertices p₁ hY1).2
  · left; exact reflTransGen_woDigraph_iff.mp (reach_of_mem_vertices p₂ hY2).1

private lemma arcSetOfWalk_wo_iff {C : Type*} {U V : Finset C}
    (p : ArrowWalk (woDigraph C).AdjHom U V) (a : Arc (woDigraph C)) :
    a ∈ arcSetOfWalk p ↔
      a.1.1 ∈ p.vertices ∧ a.1.2 ∈ p.vertices ∧
        ∀ X ∈ p.vertices, a.1.1 ⊂ X → a.1.2 ⊆ X := by
  constructor
  · intro ha
    refine ⟨(endpoints_mem_walk ha).1, (endpoints_mem_walk ha).2, fun X hX haX ↦ ?_⟩
    obtain ⟨p₁, p₂, hp, _⟩ := walk_split_at_arc p ha
    have hverts : p.vertices = p₁.vertices.dropLast ++ (a.1.1 :: p₂.vertices) := by
      conv_lhs => rw [hp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    rw [hverts, List.mem_append, List.mem_cons] at hX
    rcases hX with h1 | rfl | h2
    · have hle := reflTransGen_woDigraph_iff.mp
        (reach_of_mem_vertices p₁ (List.mem_of_mem_dropLast h1)).2
      exact absurd (lt_of_lt_of_le haX hle) (lt_irrefl _)
    · exact absurd haX (lt_irrefl _)
    · exact reflTransGen_woDigraph_iff.mp (reach_of_mem_vertices p₂ h2).1
  · rintro ⟨ha1, ha2, hmin⟩
    obtain ⟨p₁, p₂, hp, hsplit⟩ := walk_split_at_vertex p ha1
    have ha1_ne_V : a.1.1 ≠ V := fun heq ↦ by
      have hV : a.1.2 ⊆ V := reflTransGen_woDigraph_iff.mp (reach_of_mem_vertices p ha2).2
      exact (lt_irrefl a.1.1) (lt_of_lt_of_le a.2 (heq ▸ hV))
    obtain ⟨x, W, e, he_arr, hxa, _⟩ := ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂
      (Set.mem_singleton a.1.1) (by simpa [Set.mem_singleton_iff] using ha1_ne_V.symm)
    rw [Set.mem_singleton_iff] at hxa
    subst hxa
    let arc_e : Arc (woDigraph C) := ⟨(a.1.1, W), e.down⟩
    have he_p2 : arc_e ∈ arcSetOfWalk p₂ := (mem_arcSetOfWalk_iff p₂ arc_e).mpr he_arr
    have hW_p2 : W ∈ p₂.vertices := (endpoints_mem_walk he_p2).2
    have hW_p : W ∈ p.vertices := by
      rw [hp, ArrowWalk.vertices_comp, List.mem_append]; exact Or.inr hW_p2
    have ha2_p2 : a.1.2 ∈ p₂.vertices := by
      have hverts : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
        conv_lhs => rw [hp, ArrowWalk.vertices_comp]
      rw [hverts, List.mem_append] at ha2
      rcases ha2 with h1 | h2
      · have hle := reflTransGen_woDigraph_iff.mp
          (reach_of_mem_vertices p₁ (List.mem_of_mem_dropLast h1)).2
        exact absurd (lt_of_lt_of_le a.2 hle) (lt_irrefl _)
      · exact h2
    obtain ⟨q₁, q₂, hq_eq, _⟩ := walk_split_at_arc p₂ he_p2
    have ha2_q2 : a.1.2 ∈ q₂.vertices := by
      have hlen : q₁.length = 0 :=
        Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp (woDigraph_isAcyclic C) a.1.1 q₁
      cases q₁ with
      | nil =>
        have hverts : p₂.vertices = [a.1.1] ++ q₂.vertices := by
          conv_lhs => rw [hq_eq, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
          rfl
        rw [hverts, List.singleton_append, List.mem_cons] at ha2_p2
        rcases ha2_p2 with heq | hq2
        · exact absurd (heq ▸ a.2 : a.1.1 ⊂ a.1.1) (lt_irrefl _)
        · exact hq2
      | cons _ _ => simp at hlen
    have hW_le_a2 : W ⊆ a.1.2 := reflTransGen_woDigraph_iff.mp (reach_of_mem_vertices q₂ ha2_q2).1
    have ha2_le_W : a.1.2 ⊆ W := hmin W hW_p e.down
    have hWeq : W = a.1.2 := Finset.Subset.antisymm hW_le_a2 ha2_le_W
    have ha_eq : a = arc_e := Subtype.ext (Prod.ext rfl hWeq.symm)
    rw [ha_eq, hsplit]; exact Or.inr he_p2

private lemma woBeginning_chain {C : Type*} (W : WeakOrdering C) :
    ∀ S T : Finset C, IsWOBeginningSet W S → IsWOBeginningSet W T → S ⊆ T ∨ T ⊆ S := by
  intro S T hS hT
  by_contra hnot
  rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
  obtain ⟨⟨a, haS, haT⟩, ⟨b, hbT, hbS⟩⟩ := hnot
  rcases W.2.1 a b with hab | hba
  · exact hbS (hS a haS b hab)
  · exact haT (hT b hbT a hba)

private lemma exists_walk_of_chain {C : Type*} [Fintype C] [DecidableEq C]
    (B : Finset (Finset C)) (hchain : ∀ U ∈ B, ∀ V ∈ B, U ⊆ V ∨ V ⊆ U)
    (huniv : Finset.univ ∈ B) :
    ∀ (k : ℕ) (S : Finset C), S ∈ B → (B.filter (fun U ↦ S ⊂ U)).card ≤ k →
      ∃ p : ArrowWalk (woDigraph C).AdjHom S Finset.univ,
        (∀ U, U ∈ p.vertices ↔ U ∈ B ∧ S ⊆ U) ∧
        (∀ a : Arc (woDigraph C), a ∈ arcSetOfWalk p ↔
          a.1.1 ∈ B ∧ a.1.2 ∈ B ∧ S ⊆ a.1.1 ∧ ∀ U ∈ B, a.1.1 ⊂ U → a.1.2 ⊆ U) := by
  have hnil : ∀ S ∈ B, B.filter (fun U ↦ S ⊂ U) = ∅ →
      ∃ p : ArrowWalk (woDigraph C).AdjHom S Finset.univ,
        (∀ U, U ∈ p.vertices ↔ U ∈ B ∧ S ⊆ U) ∧
        (∀ a : Arc (woDigraph C), a ∈ arcSetOfWalk p ↔
          a.1.1 ∈ B ∧ a.1.2 ∈ B ∧ S ⊆ a.1.1 ∧ ∀ U ∈ B, a.1.1 ⊂ U → a.1.2 ⊆ U) := by
    intro S _ hEmp
    have hSuniv : S = Finset.univ := by
      by_contra hne
      have hmem : Finset.univ ∈ B.filter (fun U ↦ S ⊂ U) := by
        rw [Finset.mem_filter]; exact ⟨huniv, Finset.ssubset_univ_iff.mpr hne⟩
      rw [hEmp] at hmem; exact Finset.notMem_empty _ hmem
    subst hSuniv
    refine ⟨ArrowWalk.nil Finset.univ, fun U ↦ ?_, fun a ↦ ?_⟩
    · simp only [ArrowWalk.vertices_nil, List.mem_singleton, Finset.univ_subset_iff]
      exact ⟨fun h ↦ ⟨h.symm ▸ huniv, h⟩, fun h ↦ h.2⟩
    · simp only [arcSetOfWalk_nil, Set.mem_empty_iff_false, false_iff]
      rintro ⟨_, _, hsub, _⟩; exact (lt_of_le_of_lt hsub a.2).not_subset (Finset.subset_univ _)
  intro k; induction k with
  | zero => intro S hSB hk; exact hnil S hSB (Finset.card_eq_zero.mp (by omega))
  | succ k ih =>
    intro S hSB hk
    let Above := B.filter (fun U ↦ S ⊂ U)
    rcases Above.eq_empty_or_nonempty with hEmp | hAne
    · exact hnil S hSB hEmp
    · obtain ⟨T, hTA, hTmin⟩ := Above.exists_min_image Finset.card hAne
      have hTB : T ∈ B := (Finset.mem_filter.mp hTA).1
      have hST : S ⊂ T := (Finset.mem_filter.mp hTA).2
      have hTleast : ∀ U ∈ B, S ⊂ U → T ⊆ U := fun U hUB hSU ↦ by
        rcases hchain T hTB U hUB with hTU | hUT
        · exact hTU
        · rcases eq_or_ssubset_of_subset hUT with rfl | hlt
          · exact Finset.Subset.rfl
          · have h1 := hTmin U (Finset.mem_filter.mpr ⟨hUB, hSU⟩)
            have h2 := Finset.card_lt_card hlt; omega
      have hss_above : B.filter (fun U ↦ T ⊂ U) ⊂ Above := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun U hU ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Above, Finset.mem_filter] at hU ⊢; exact ⟨hU.1, lt_trans hST hU.2⟩
        · exact (lt_irrefl T) (Finset.mem_filter.mp (heq ▸ hTA)).2
      have hcard_lt : (B.filter (fun U ↦ T ⊂ U)).card ≤ k := by
        have := Finset.card_lt_card hss_above; dsimp only [Above] at this hk; omega
      obtain ⟨q, hqv, hqa⟩ := ih T hTB hcard_lt
      refine ⟨((ArrowWalk.nil S).cons ⟨hST⟩).comp q, fun U ↦ ?_, fun a ↦ ?_⟩
      · rw [ArrowWalk.vertices_nil_cons_comp, List.mem_cons, hqv]
        exact ⟨by rintro (rfl | ⟨hUB, hTU⟩); exacts [⟨hSB, Finset.Subset.rfl⟩,
            ⟨hUB, (subset_of_ssubset hST).trans hTU⟩],
          by rintro ⟨hUB, hSU⟩; rcases eq_or_ssubset_of_subset hSU with rfl | hlt
             · exact Or.inl rfl
             · exact Or.inr ⟨hUB, hTleast U hUB hlt⟩⟩
      · rw [arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_nil]
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, hqa]
        constructor
        · rintro (rfl | ⟨ha1, ha2, hTa1, hmin⟩)
          · exact ⟨hSB, hTB, Finset.Subset.rfl, hTleast⟩
          · exact ⟨ha1, ha2, (subset_of_ssubset hST).trans hTa1, hmin⟩
        · rintro ⟨ha1, ha2, hSa1, hmin⟩
          rcases eq_or_ssubset_of_subset hSa1 with heq | hlt
          · left; exact Subtype.ext (Prod.ext heq.symm
              (Finset.Subset.antisymm (hmin T hTB (heq ▸ hST)) (hTleast a.1.2 ha2 (heq ▸ a.2))))
          · right; exact ⟨ha1, ha2, hTleast a.1.1 ha1 hlt, hmin⟩

private lemma woWalkOfBeginning {C : Type*} [Fintype C] (W : WeakOrdering C) :
    ∃ p : ArrowWalk (woDigraph C).AdjHom ∅ Finset.univ,
      (∀ U, U ∈ p.vertices ↔ IsWOBeginningSet W U) ∧
      arcSetOfWalk p = {a : Arc (woDigraph C) | IsWOBeginningSet W a.1.1 ∧
        IsWOBeginningSet W a.1.2 ∧
        ∀ U : Finset C, IsWOBeginningSet W U → a.1.1 ⊂ U → a.1.2 ⊆ U} := by
  classical
  let B : Finset (Finset C) := Finset.univ.filter (fun S ↦ IsWOBeginningSet W S)
  have h0B : (∅ : Finset C) ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp at hi⟩
  have huB : Finset.univ ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ j _ ↦ Finset.mem_univ j⟩
  obtain ⟨p, hpv, hpa⟩ := exists_walk_of_chain B
    (fun U hU V hV ↦ woBeginning_chain W U V (Finset.mem_filter.mp hU).2
      (Finset.mem_filter.mp hV).2)
    huB B.card ∅ h0B (Finset.card_filter_le _ _)
  refine ⟨p, fun U ↦ ?_, ?_⟩
  · rw [hpv U]; simp [B, Finset.empty_subset]
  · ext a; rw [hpa a]; simp [B, Finset.empty_subset]

lemma woPathNodes_isPrefRel {C : Type*} [Fintype C]
    {P : Set (Arc (woDigraph C))} (hP : IsSTPath (woDigraph C) (∅ : Finset C) Finset.univ P) :
    Order.IsPreferenceRel (fun i j ↦ ∀ S : Finset C, S ∈ woPathNodes P → i ∈ S → j ∈ S) := by
  refine ⟨fun i j ↦ ?_, fun i j k hij hjk S hS hiS ↦ hjk S hS (hij S hS hiS)⟩
  by_contra hnot; push Not at hnot
  obtain ⟨⟨S₁, hS₁, hi1, hj1⟩, ⟨S₂, hS₂, hj2, hi2⟩⟩ := hnot
  obtain ⟨p, _, _, hp_eq⟩ := hP
  rw [hp_eq, mem_woPathNodes_iff_mem_vertices] at hS₁ hS₂
  rcases walk_vertices_chain p S₁ hS₁ S₂ hS₂ with h12 | h21
  · exact hi2 (h12 hi1)
  · exact hj1 (h21 hj2)

/-- Canonical bijection between weak orderings on `C` and `∅`–`Finset.univ` paths in
`woDigraph C`. -/
noncomputable def woPathEquiv (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    WeakOrdering C ≃ {P : Set (Arc (woDigraph C)) // IsSTPath (woDigraph C) ∅ Finset.univ P} where
  toFun W :=
    ⟨{a : Arc (woDigraph C) | IsWOBeginningSet W a.1.1 ∧ IsWOBeginningSet W a.1.2 ∧
        ∀ U : Finset C, IsWOBeginningSet W U → a.1.1 ⊂ U → a.1.2 ⊆ U}, by
      classical obtain ⟨p, _, heq⟩ := woWalkOfBeginning W
      exact heq ▸ isSTPath_arcSetOfWalk (woDigraph_isAcyclic C)
        Finset.univ_nonempty.ne_empty.symm p⟩
  invFun P :=
    ⟨fun i j ↦ ∀ S : Finset C, S ∈ woPathNodes P.1 → i ∈ S → j ∈ S, woPathNodes_isPrefRel P.2⟩
  left_inv W := by
    classical
    apply Subtype.ext; funext i j; apply propext
    constructor
    · intro h
      let S_i : Finset C := Finset.univ.filter (fun x ↦ W.1 i x)
      have hSi_beg : IsWOBeginningSet W S_i := fun x hx y hxy ↦ by
        simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact W.2.2 i x y hx hxy
      obtain ⟨p, hpv, heq⟩ := woWalkOfBeginning W
      have hSi_mem : S_i ∈ woPathNodes
          ({a : Arc (woDigraph C) | IsWOBeginningSet W a.1.1 ∧ IsWOBeginningSet W a.1.2 ∧
            ∀ U : Finset C, IsWOBeginningSet W U → a.1.1 ⊂ U → a.1.2 ⊆ U}) := by
        rw [← heq, mem_woPathNodes_iff_mem_vertices, hpv]; exact hSi_beg
      exact (Finset.mem_filter.mp (h S_i hSi_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (W.2.1 i i).elim id id⟩))).2
    · intro h S hS hiS
      rcases hS with rfl | rfl | ⟨a, ha, rfl | rfl⟩
      · simp at hiS
      · exact Finset.mem_univ j
      · exact ha.1 i hiS j h
      · exact ha.2.1 i hiS j h
  right_inv P := by
    classical
    apply Subtype.ext
    obtain ⟨p, _, _, hp_eq⟩ := P.2
    let W_P : WeakOrdering C :=
      ⟨fun i j ↦ ∀ U : Finset C, U ∈ woPathNodes P.1 → i ∈ U → j ∈ U, woPathNodes_isPrefRel P.2⟩
    have hbeg_iff : ∀ S : Finset C, IsWOBeginningSet W_P S ↔ S ∈ p.vertices := by
      intro S; refine ⟨fun hS ↦ ?_, fun hS i hiS j hij ↦
        hij S (hp_eq ▸ mem_woPathNodes_iff_mem_vertices.mpr hS) hiS⟩
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact @Quiver.Path.start_mem_vertices (Finset C) ⟨(woDigraph C).AdjHom⟩ _ _ p
      · have hex_min : ∀ i ∈ S, ∃ U ∈ p.vertices.toFinset, i ∈ U ∧
            ∀ V ∈ p.vertices, i ∈ V → U ⊆ V := fun i _ ↦ by
          let C_i := p.vertices.toFinset.filter (fun V ↦ i ∈ V)
          have hCi_ne : C_i.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (@Quiver.Path.end_mem_vertices _ ⟨(woDigraph C).AdjHom⟩ _ _ p),
              Finset.mem_univ i⟩⟩
          obtain ⟨U, hUC, hUmin⟩ := C_i.exists_min_image Finset.card hCi_ne
          refine ⟨U, (Finset.mem_filter.mp hUC).1, (Finset.mem_filter.mp hUC).2,
            fun V hVp hiV ↦ ?_⟩
          rcases walk_vertices_chain p U (List.mem_toFinset.mp (Finset.mem_filter.mp hUC).1)
              V hVp with hUV | hVU
          · exact hUV
          · rcases eq_or_ssubset_of_subset hVU with rfl | hlt
            · exact Finset.Subset.rfl
            · have := hUmin V (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hVp, hiV⟩)
              have := Finset.card_lt_card hlt; omega
        choose U hUp hiU hUmin using fun i (hi : i ∈ S) ↦ hex_min i hi
        have hUsubS : ∀ (i : C) (hi : i ∈ S), U i hi ⊆ S := fun i hi j hjU ↦
          hS i hi j fun V hV hiV ↦ hUmin i hi V (mem_woPathNodes_iff_mem_vertices.mp
            (hp_eq ▸ hV)) hiV hjU
        let Img : Finset (Finset C) := S.attach.image fun i ↦ U i.1 i.2
        obtain ⟨i₀, hi₀⟩ := hSne
        obtain ⟨M, hM_mem, hM_max⟩ := Img.exists_max_image Finset.card
          ⟨U i₀ hi₀, Finset.mem_image.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩⟩
        obtain ⟨⟨j₀, hj₀⟩, _, rfl⟩ := Finset.mem_image.mp hM_mem
        have hSM : S = U j₀ hj₀ := Finset.Subset.antisymm (fun j hj ↦ by
          have hj_img : U j hj ∈ Img :=
            Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
          rcases walk_vertices_chain p (U j hj) (List.mem_toFinset.mp (hUp j hj))
              (U j₀ hj₀) (List.mem_toFinset.mp (hUp j₀ hj₀)) with hle | hge
          · exact hle (hiU j hj)
          · rcases eq_or_ssubset_of_subset hge with heq | hlt
            · exact heq ▸ hiU j hj
            · have hmx : (U j hj).card ≤ (U j₀ hj₀).card := hM_max (U j hj) hj_img
              have hltc := Finset.card_lt_card hlt; omega) (hUsubS j₀ hj₀)
        rw [hSM]; exact List.mem_toFinset.mp (hUp j₀ hj₀)
    ext a; simp only [Set.mem_ofPred_eq]
    change (IsWOBeginningSet W_P a.1.1 ∧ IsWOBeginningSet W_P a.1.2 ∧
      ∀ U : Finset C, IsWOBeginningSet W_P U → a.1.1 ⊂ U → a.1.2 ⊆ U) ↔ a ∈ P.1
    simp_rw [hbeg_iff, ← arcSetOfWalk_wo_iff p a, hp_eq]

theorem isWOBeginningSet_woPathEquiv_iff {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (W : WeakOrdering C) (S : Finset C) :
    IsWOBeginningSet W S ↔ S ∈ woPathNodes (woPathEquiv C W).1 := by
  constructor
  · intro hS
    obtain ⟨p, _, _, hp_eq⟩ := (woPathEquiv C W).2
    rw [hp_eq, mem_woPathNodes_iff_mem_vertices]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact @Quiver.Path.start_mem_vertices _ ⟨(woDigraph C).AdjHom⟩ _ _ p
    · rcases eq_or_ne S Finset.univ with rfl | hSu
      · exact @Quiver.Path.end_mem_vertices _ ⟨(woDigraph C).AdjHom⟩ _ _ p
      · by_contra hnot
        let Below := p.vertices.toFinset.filter (fun V ↦ V ⊆ S)
        have hBne : Below.Nonempty := ⟨∅, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (@Quiver.Path.start_mem_vertices _ ⟨(woDigraph C).AdjHom⟩ _ _ p),
            Finset.empty_subset S⟩⟩
        obtain ⟨U, hUB, hUmax⟩ := Below.exists_max_image Finset.card hBne
        have hUp : U ∈ p.vertices := List.mem_toFinset.mp (Finset.mem_filter.mp hUB).1
        have hUS : U ⊆ S := (Finset.mem_filter.mp hUB).2
        have hUS_ss : U ⊂ S := lt_of_le_of_ne hUS fun h ↦ hnot (h ▸ hUp)
        have hU_ne_univ : U ≠ Finset.univ := fun h ↦ hSu (Finset.univ_subset_iff.mp (h ▸ hUS))
        obtain ⟨p₁, p₂, hp_split, _⟩ := walk_split_at_vertex p hUp
        obtain ⟨x, V, e, he_arr, hxU, _⟩ :=
          ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂ (Set.mem_singleton U)
            (by simpa [Set.mem_singleton_iff] using hU_ne_univ.symm)
        rw [Set.mem_singleton_iff] at hxU
        let arc_e : Arc (woDigraph C) := ⟨(x, V), e.down⟩
        have hxU_eq : x = U := hxU
        have he_p2 : arc_e ∈ arcSetOfWalk p₂ := (mem_arcSetOfWalk_iff p₂ arc_e).mpr he_arr
        have he_P : arc_e ∈ (woPathEquiv C W).1 := by
          rw [hp_eq, hp_split, arcSetOfWalk_comp]; exact Or.inr he_p2
        have hVp : V ∈ p.vertices := by
          rw [hp_split, ArrowWalk.vertices_comp, List.mem_append]
          exact Or.inr (endpoints_mem_walk he_p2).2
        have hVS : V ⊆ S := by
          by_contra hVsub
          obtain ⟨i, hiS, hiU⟩ := Finset.exists_of_ssubset hUS_ss
          obtain ⟨j, hjV, hjS⟩ := Finset.not_subset.mp hVsub
          have hW_ij : ¬ W.1 i j := fun hij ↦ hjS (hS i hiS j hij)
          have hW_ji : W.1 j i := (W.2.1 i j).resolve_left hW_ij
          have hV_beg : IsWOBeginningSet W V := he_P.2.1
          have hiV : i ∈ V := hV_beg j hjV i hW_ji
          have hmin : V ⊆ S := by
            refine he_P.2.2 S hS ?_
            change x ⊂ S; exact hxU_eq ▸ hUS_ss
          exact hjS (hmin hjV)
        have hle := hUmax V (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hVp, hVS⟩)
        have hlt := Finset.card_lt_card (hxU_eq.symm ▸ e.down : U ⊂ V); omega
  · rintro (rfl | rfl | ⟨a, ha, rfl | rfl⟩)
    · intro i hi; simp at hi
    · intro _ _ j _; exact Finset.mem_univ j
    · exact ha.1
    · exact ha.2.1

theorem mem_woPathNodes_woPathEquiv_iff {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (W : WeakOrdering C) (S : Finset C) :
    S ∈ woPathNodes (woPathEquiv C W).1 ↔ IsWOBeginningSet W S :=
  (isWOBeginningSet_woPathEquiv_iff W S).symm

/-- **Equivalence-class characterization (`Eq_char_wo`)**: for every arc `a = (S, T)` in the path
`(woPathEquiv C W).1` corresponding to a weak ordering `W`, the increment `T \ S` is nonempty,
forms an equivalence class of `W`, lies strictly below every element of `S` (`i ≻_W j`, i.e.
`W.1 j i ∧ ¬ W.1 i j`), and lies strictly above every element outside `T`. -/
theorem eq_char_wo {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (W : WeakOrdering C) {a : Arc (woDigraph C)} (ha : a ∈ (woPathEquiv C W).1) :
    let S := a.1.1
    let T := a.1.2
    (T \ S).Nonempty ∧
      (∀ i ∈ T \ S, ∀ j : C, (W.1 i j ∧ W.1 j i) ↔ j ∈ T \ S) ∧
      (∀ i ∈ S, ∀ j ∈ T \ S, W.1 j i ∧ ¬ W.1 i j) ∧
      (∀ i ∈ T \ S, ∀ j ∉ T, W.1 j i ∧ ¬ W.1 i j) := by
  classical
  intro S T
  obtain ⟨hS_beg, hT_beg, hmin⟩ := ha
  have hrel : ∀ x ∈ T \ S, ∀ y ∈ T \ S, W.1 x y := fun x hx y hy ↦ by
    by_contra hxy
    let U : Finset C := Finset.univ.filter (fun z ↦ W.1 x z)
    have hU_mem : ∀ z, z ∈ U ↔ W.1 x z := fun z ↦ by simp [U]
    have hU_beg : IsWOBeginningSet W U := fun u hu v huv ↦
      (hU_mem v).mpr (W.2.2 x u v ((hU_mem u).mp hu) huv)
    have hSU : S ⊂ U := ssubset_of_subset_of_ne
      (fun s hs ↦ (hU_mem s).mpr ((W.2.1 s x).resolve_left
        fun h ↦ (Finset.mem_sdiff.mp hx).2 (hS_beg s hs x h)))
      (fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ (hU_mem x).mpr ((W.2.1 x x).elim id id)))
    exact hxy ((hU_mem y).mp (hmin U hU_beg hSU (Finset.mem_sdiff.mp hy).1))
  refine ⟨Finset.sdiff_nonempty.mpr (not_subset_of_ssubset a.2),
    fun i hi j ↦ ⟨fun ⟨hij, hji⟩ ↦ ?_, fun hj ↦ ⟨hrel i hi j hj, hrel j hj i hi⟩⟩,
    fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [Finset.mem_sdiff] at hi ⊢
    exact ⟨hT_beg i hi.1 j hij, fun hjS ↦ hi.2 (hS_beg j hjS i hji)⟩
  · have hij : ¬ W.1 i j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (hS_beg i hi j h)
    exact ⟨(W.2.1 i j).resolve_left hij, hij⟩
  · have hij : ¬ W.1 i j := fun h ↦ hj (hT_beg i (Finset.mem_sdiff.mp hi).1 j h)
    exact ⟨(W.2.1 i j).resolve_left hij, hij⟩

theorem inDegree_woDigraph {C : Type*} [Fintype C] (S : Finset C) :
    (woDigraph C).inDegree S = 2 ^ S.card - 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hfilt : (Finset.univ.filter fun T : Finset C ↦ (woDigraph C).Adj T S) =
      S.powerset.erase S := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, woDigraph_adj, Finset.mem_erase,
      Finset.mem_powerset, ssubset_iff_subset_ne, ne_comm, and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
    Finset.card_powerset]

theorem outDegree_woDigraph {C : Type*} [Fintype C] [DecidableEq C] (S : Finset C) :
    (woDigraph C).outDegree S = 2 ^ (Finset.univ \ S).card - 1 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hbij : (Finset.univ.filter fun T : Finset C ↦ (woDigraph C).Adj S T).card =
      ((Finset.univ \ S).powerset.erase ∅).card := by
    refine Finset.card_bij (fun T _ ↦ T \ S) ?_ ?_ ?_
    · intro T hT
      have hST : S ⊂ T := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨mt Finset.sdiff_eq_empty_iff_subset.mp hST.not_subset, ?_⟩
      intro x hx; rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : S ⊆ T₁ := subset_of_ssubset (Finset.mem_filter.mp hT₁).2
      have h2 : S ⊆ T₂ := subset_of_ssubset (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro U hU
      rw [Finset.mem_erase, Finset.mem_powerset] at hU
      refine ⟨S ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [woDigraph_adj, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq ↦ hU.1 ?_⟩
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hxU
        have hxS : x ∈ S := heq ▸ Finset.mem_union_right S hxU
        exact (Finset.mem_sdiff.mp (hU.2 hxU)).2 hxS
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_left hnx,
          fun hxU ↦ ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hU.2 hxU)).2⟩⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    Finset.card_powerset]

theorem redInDeg_woDigraph {C : Type*} [Fintype C] [Nonempty C] (S : Finset C) :
    redInDeg (woDigraph C) (∅ : Finset C) Finset.univ S = 2 ^ S.card - 1 := by
  rw [redInDeg_eq_inDegree_of_isReduced isReduced_woDigraph S, inDegree_woDigraph]

theorem redOutDeg_woDigraph {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] (S : Finset C) :
    redOutDeg (woDigraph C) (∅ : Finset C) Finset.univ S = 2 ^ (Finset.univ \ S).card - 1 := by
  rw [redOutDeg_eq_outDegree_of_isReduced isReduced_woDigraph S, outDegree_woDigraph]

private lemma no_deg_one_one_woDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) (S : Finset C) :
    ¬ (redInDeg (woDigraph C) (∅ : Finset C) Finset.univ S = 1 ∧
      redOutDeg (woDigraph C) (∅ : Finset C) Finset.univ S = 1) := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  rw [redInDeg_woDigraph, redOutDeg_woDigraph]
  rintro ⟨hin, hout⟩
  have h1 : S.card = 1 := by
    rcases hsc : S.card with _ | _ | m
    · rw [hsc] at hin; norm_num at hin
    · rfl
    · have h4 : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hsc] at hin; omega
  have h2 : (Finset.univ \ S).card = 1 := by
    rcases hsc : (Finset.univ \ S).card with _ | _ | m
    · rw [hsc] at hout; norm_num at hout
    · rfl
    · have h4 : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hsc] at hout; omega
  have hsum : S.card + (Finset.univ \ S).card = Fintype.card C := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : S.card ≤ Fintype.card C := Finset.card_le_univ S
    omega
  omega

/-- For `3 ≤ Fintype.card C`, every corridor of `woDigraph C` is a singleton `{a}`. -/
theorem ncard_corridor_woDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) {K : Set (Arc (woDigraph C))}
    (hK : IsCorridor (woDigraph C) (∅ : Finset C) Finset.univ K) : K.ncard = 1 := by
  obtain ⟨_, _, hKb⟩ := hK
  obtain ⟨_, _, hcard⟩ := isCorridorBetween_singleton_of_no_deg_one_one (woDigraph_isAcyclic C)
    (no_deg_one_one_woDigraph hC) hKb
  exact hcard

theorem corridorOf_woDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) (a : Arc (woDigraph C)) :
    corridorOf (woDigraph C) (∅ : Finset C) Finset.univ a = {a} ∧
      corridorInit (woDigraph C) (∅ : Finset C) Finset.univ a = a.1.1 ∧
      corridorTerm (woDigraph C) (∅ : Finset C) Finset.univ a = a.1.2 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  exact corridorOf_singleton_of_no_deg_one_one (woDigraph_isAcyclic C)
    (no_deg_one_one_woDigraph hC) (isReduced_woDigraph.2 a)

private lemma isAdjacentVertices_wo_iff {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {W₁ W₂ : WeakOrdering C} (hne : W₁ ≠ W₂) :
    IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ)
      (charVec (woPathEquiv C W₁).1) (charVec (woPathEquiv C W₂).1) ↔
      ∀ S : Finset C, S.Nonempty → S ≠ Finset.univ →
        IsWOBeginningSet W₁ S → IsWOBeginningSet W₂ S →
        WOCoincideOn W₁ W₂ S ∨ WOCoincideOn W₁ W₂ Sᶜ := by
  let P₁ := woPathEquiv C W₁
  let P₂ := woPathEquiv C W₂
  have hPne : P₁.1 ≠ P₂.1 := fun h ↦ hne ((woPathEquiv C).injective (Subtype.ext h))
  rw [prop_path_adj (woDigraph_isAcyclic C) P₁.2 P₂.2 hPne, pathAdjCond_def]
  have hnode_iff : ∀ (W : WeakOrdering C) (S : Finset C), S ≠ ∅ → S ≠ Finset.univ →
      ((∃ a ∈ (woPathEquiv C W).1, a.1.1 = S ∨ a.1.2 = S) ↔ IsWOBeginningSet W S) := by
    intro W S h0 hu
    rw [isWOBeginningSet_woPathEquiv_iff W S, woPathNodes_def]
    simp [h0, hu]
  have hbef_iff : ∀ S : Finset C, IsWOBeginningSet W₁ S → IsWOBeginningSet W₂ S →
      ((∀ a : Arc (woDigraph C),
        Relation.ReflTransGen (woDigraph C).Adj a.1.2 S → (a ∈ P₁.1 ↔ a ∈ P₂.1)) ↔
        WOCoincideOn W₁ W₂ S) := by
    intro S hS₁ hS₂
    constructor
    · intro heq
      have hnodes : ∀ U : Finset C, U ⊆ S →
          (U ∈ woPathNodes P₁.1 ↔ U ∈ woPathNodes P₂.1) := by
        intro U hUS
        have hstep : ∀ (A B : WeakOrdering C),
            (∀ a : Arc (woDigraph C), a.1.2 ⊆ S →
              (a ∈ (woPathEquiv C A).1 ↔ a ∈ (woPathEquiv C B).1)) →
            U ∈ woPathNodes (woPathEquiv C A).1 → U ∈ woPathNodes (woPathEquiv C B).1 := by
          intro A B hab hUA
          rcases eq_or_ne U ∅ with rfl | hU0
          · exact Or.inl rfl
          · obtain ⟨p, _, _, hp_eq⟩ := (woPathEquiv C A).2
            rw [hp_eq, mem_woPathNodes_iff_mem_vertices] at hUA
            obtain ⟨p₁, _, hp_split, _⟩ := walk_split_at_vertex p hUA
            cases hp1 : p₁ with
            | nil => exact absurd (by subst hp1; rfl) hU0.symm
            | @cons Z _ _ e =>
              let a : Arc (woDigraph C) := ⟨(Z, U), e.down⟩
              have haA : a ∈ (woPathEquiv C A).1 := by
                rw [hp_eq, hp_split, arcSetOfWalk_comp, hp1, arcSetOfWalk_cons]
                exact Or.inl (Set.mem_insert _ _)
              have haB : a ∈ (woPathEquiv C B).1 := (hab a hUS).mp haA
              exact Or.inr (Or.inr ⟨a, haB, Or.inr rfl⟩)
        exact ⟨hstep W₁ W₂ (fun a ha ↦ heq a (reflTransGen_woDigraph_iff.mpr ha)),
          hstep W₂ W₁ (fun a ha ↦ (heq a (reflTransGen_woDigraph_iff.mpr ha)).symm)⟩
      intro i hi j hj
      have hW_sub : ∀ W : WeakOrdering C, IsWOBeginningSet W S →
          (W.1 i j ↔
            ∀ U : Finset C, U ∈ woPathNodes (woPathEquiv C W).1 → U ⊆ S → i ∈ U → j ∈ U) := by
        intro W hWS
        constructor
        · intro hij U hU _ hiU
          exact (mem_woPathNodes_woPathEquiv_iff W U).mp hU i hiU j hij
        · intro hall
          have hw1 : (woPathEquiv C).symm (woPathEquiv C W) = W := (woPathEquiv C).left_inv W
          rw [← hw1]
          intro U hU hiU
          rcases woBeginning_chain W U S ((mem_woPathNodes_woPathEquiv_iff W U).mp hU) hWS with
            hUS | hSU
          · exact hall U hU hUS hiU
          · exact hSU hj
      rw [hW_sub W₁ hS₁, hW_sub W₂ hS₂]
      exact ⟨fun h U hU hUS hiU ↦ h U ((hnodes U hUS).mpr hU) hUS hiU,
        fun h U hU hUS hiU ↦ h U ((hnodes U hUS).mp hU) hUS hiU⟩
    · intro hcoin a ha_le
      have haS : a.1.2 ⊆ S := reflTransGen_woDigraph_iff.mp ha_le
      have hbeg_sub : ∀ U : Finset C, U ⊆ S → (IsWOBeginningSet W₁ U ↔ IsWOBeginningSet W₂ U) := by
        intro U hUS
        have hdir : ∀ (A B : WeakOrdering C), WOCoincideOn A B S → IsWOBeginningSet B S →
            IsWOBeginningSet A U → IsWOBeginningSet B U := by
          intro A B hAB hBS hAU i hiU j hij
          have hjS : j ∈ S := hBS i (hUS hiU) j hij
          exact hAU i hiU j ((hAB i (hUS hiU) j hjS).mpr hij)
        exact ⟨hdir W₁ W₂ hcoin hS₂,
          hdir W₂ W₁ (fun x hx y hy ↦ (hcoin x hx y hy).symm) hS₁⟩
      have ha_arc : ∀ W : WeakOrdering C, a ∈ (woPathEquiv C W).1 ↔
          IsWOBeginningSet W a.1.1 ∧ IsWOBeginningSet W a.1.2 ∧
          ∀ U : Finset C, IsWOBeginningSet W U → a.1.1 ⊂ U → a.1.2 ⊆ U := fun _ ↦ Iff.rfl
      rw [ha_arc W₁, ha_arc W₂]
      have hcong : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Prop}, (A₁ ↔ A₂) → (B₁ ↔ B₂) →
          (B₁ → B₂ → (C₁ ↔ C₂)) → (A₁ ∧ B₁ ∧ C₁ ↔ A₂ ∧ B₂ ∧ C₂) := by tauto
      refine hcong (hbeg_sub a.1.1 ((subset_of_ssubset a.2).trans haS)) (hbeg_sub a.1.2 haS)
        fun hb1 hb2 ↦ ⟨fun h U hU haU ↦ ?_, fun h U hU haU ↦ ?_⟩
      · rcases woBeginning_chain W₂ U a.1.2 hU hb2 with hUa | haU'
        · exact h U ((hbeg_sub U (hUa.trans haS)).mpr hU) haU
        · exact haU'
      · rcases woBeginning_chain W₁ U a.1.2 hU hb1 with hUa | haU'
        · exact h U ((hbeg_sub U (hUa.trans haS)).mp hU) haU
        · exact haU'
  have haft_iff : ∀ S : Finset C, IsWOBeginningSet W₁ S → IsWOBeginningSet W₂ S →
      ((∀ a : Arc (woDigraph C),
        Relation.ReflTransGen (woDigraph C).Adj S a.1.1 → (a ∈ P₁.1 ↔ a ∈ P₂.1)) ↔
        WOCoincideOn W₁ W₂ Sᶜ) := by
    intro S hS₁ hS₂
    constructor
    · intro heq
      have hnodes : ∀ U : Finset C, S ⊆ U →
          (U ∈ woPathNodes P₁.1 ↔ U ∈ woPathNodes P₂.1) := by
        intro U hSU
        have hstep : ∀ (A B : WeakOrdering C), IsWOBeginningSet A S → IsWOBeginningSet B S →
            (∀ a : Arc (woDigraph C), S ⊆ a.1.1 →
              (a ∈ (woPathEquiv C A).1 ↔ a ∈ (woPathEquiv C B).1)) →
            U ∈ woPathNodes (woPathEquiv C A).1 → U ∈ woPathNodes (woPathEquiv C B).1 := by
          intro A B hAS hBS hab hUA
          rcases eq_or_ne U S with rfl | hUS
          · exact (mem_woPathNodes_woPathEquiv_iff B U).mpr hBS
          · obtain ⟨p, _, _, hp_eq⟩ := (woPathEquiv C A).2
            rw [hp_eq, mem_woPathNodes_iff_mem_vertices] at hUA
            have hSp : S ∈ p.vertices :=
              mem_woPathNodes_iff_mem_vertices.mp
                (hp_eq ▸ (mem_woPathNodes_woPathEquiv_iff A S).mpr hAS)
            obtain ⟨p₁, p₂, hp_split, _⟩ := walk_split_at_vertex p hSp
            have hUp2 : U ∈ p₂.vertices := by
              have hverts : p.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
                conv_lhs => rw [hp_split, ArrowWalk.vertices_comp]
              rw [hverts, List.mem_append] at hUA
              rcases hUA with h1 | h2
              · have hle := reflTransGen_woDigraph_iff.mp
                  (reach_of_mem_vertices p₁ (List.mem_of_mem_dropLast h1)).2
                exact absurd (Finset.Subset.antisymm hle hSU) hUS
              · exact h2
            obtain ⟨q₁, q₂, hq_split, _⟩ := walk_split_at_vertex p₂ hUp2
            cases hq1 : q₁ with
            | nil => exact absurd (by subst hq1; rfl) hUS.symm
            | @cons Z _ q₁' e =>
              let a : Arc (woDigraph C) := ⟨(Z, U), e.down⟩
              have hSZ : S ⊆ Z := reflTransGen_woDigraph_iff.mp
                (reach_of_mem_vertices q₁' (@Quiver.Path.end_mem_vertices _
                  ⟨(woDigraph C).AdjHom⟩ _ _ q₁')).1
              have haA : a ∈ (woPathEquiv C A).1 := by
                rw [hp_eq, hp_split, arcSetOfWalk_comp, hq_split, arcSetOfWalk_comp, hq1,
                  arcSetOfWalk_cons]
                exact Or.inr (Or.inl (Or.inl rfl))
              have haB : a ∈ (woPathEquiv C B).1 := (hab a hSZ).mp haA
              exact Or.inr (Or.inr ⟨a, haB, Or.inr rfl⟩)
        exact ⟨hstep W₁ W₂ hS₁ hS₂ (fun a ha ↦ heq a (reflTransGen_woDigraph_iff.mpr ha)),
          hstep W₂ W₁ hS₂ hS₁ (fun a ha ↦ (heq a (reflTransGen_woDigraph_iff.mpr ha)).symm)⟩
      intro i hi j hj
      rw [Finset.mem_compl] at hi hj
      have hW_sup : ∀ W : WeakOrdering C, IsWOBeginningSet W S →
          (W.1 i j ↔
            ∀ U : Finset C, U ∈ woPathNodes (woPathEquiv C W).1 → S ⊆ U → i ∈ U → j ∈ U) := by
        intro W hWS
        constructor
        · intro hij U hU _ hiU
          exact (mem_woPathNodes_woPathEquiv_iff W U).mp hU i hiU j hij
        · intro hall
          have hw1 : (woPathEquiv C).symm (woPathEquiv C W) = W := (woPathEquiv C).left_inv W
          rw [← hw1]
          intro U hU hiU
          rcases woBeginning_chain W U S ((mem_woPathNodes_woPathEquiv_iff W U).mp hU) hWS with
            hUS | hSU
          · exact absurd (hUS hiU) hi
          · exact hall U hU hSU hiU
      rw [hW_sup W₁ hS₁, hW_sup W₂ hS₂]
      exact ⟨fun h U hU hSU hiU ↦ h U ((hnodes U hSU).mpr hU) hSU hiU,
        fun h U hU hSU hiU ↦ h U ((hnodes U hSU).mp hU) hSU hiU⟩
    · intro hcoin a ha_le
      have hSa : S ⊆ a.1.1 := reflTransGen_woDigraph_iff.mp ha_le
      have hbeg_sup : ∀ U : Finset C, S ⊆ U → (IsWOBeginningSet W₁ U ↔ IsWOBeginningSet W₂ U) := by
        intro U hSU
        have hdir : ∀ (A B : WeakOrdering C), WOCoincideOn A B Sᶜ → IsWOBeginningSet B S →
            IsWOBeginningSet A U → IsWOBeginningSet B U := by
          intro A B hAB hBS hAU i hiU j hij
          by_cases hjS : j ∈ S
          · exact hSU hjS
          · have hiS : i ∉ S := fun hiS' ↦ hjS (hBS i hiS' j hij)
            exact hAU i hiU j
              ((hAB i (Finset.mem_compl.mpr hiS) j (Finset.mem_compl.mpr hjS)).mpr hij)
        exact ⟨hdir W₁ W₂ hcoin hS₂,
          hdir W₂ W₁ (fun x hx y hy ↦ (hcoin x hx y hy).symm) hS₁⟩
      have ha_arc : ∀ W : WeakOrdering C, a ∈ (woPathEquiv C W).1 ↔
          IsWOBeginningSet W a.1.1 ∧ IsWOBeginningSet W a.1.2 ∧
          ∀ U : Finset C, IsWOBeginningSet W U → a.1.1 ⊂ U → a.1.2 ⊆ U := fun _ ↦ Iff.rfl
      rw [ha_arc W₁, ha_arc W₂]
      refine and_congr (hbeg_sup a.1.1 hSa)
        (and_congr (hbeg_sup a.1.2 (hSa.trans (subset_of_ssubset a.2)))
          ⟨fun h U hU haU ↦ h U ((hbeg_sup U (hSa.trans (subset_of_ssubset haU))).mpr hU) haU,
           fun h U hU haU ↦ h U ((hbeg_sup U (hSa.trans (subset_of_ssubset haU))).mp hU) haU⟩)
  constructor
  · intro h S hSne hSu hS1 hS2
    have h1 := (hnode_iff W₁ S hSne.ne_empty hSu).mpr hS1
    have h2 := (hnode_iff W₂ S hSne.ne_empty hSu).mpr hS2
    rcases h S hSne.ne_empty hSu h1 h2 with hbef | haft
    · exact Or.inl ((hbef_iff S hS1 hS2).mp hbef)
    · exact Or.inr ((haft_iff S hS1 hS2).mp haft)
  · intro h S hS0 hSu h1 h2
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
    have hS1 := (hnode_iff W₁ S hS0 hSu).mp h1
    have hS2 := (hnode_iff W₂ S hS0 hSu).mp h2
    rcases h S hSne hSu hS1 hS2 with hbef | haft
    · exact Or.inl ((hbef_iff S hS1 hS2).mpr hbef)
    · exact Or.inr ((haft_iff S hS1 hS2).mpr haft)

/-- **Vertex adjacency on the weak order flow polytope**: for distinct weak orderings `W₁ ≠ W₂`,
their vertices in `flowPolytope (woDigraph C) ∅ univ` are adjacent iff whenever a nontrivial subset
`S` is a beginning set of both `W₁` and `W₂`, `W₁` and `W₂` coincide on `S` or on `Sᶜ`. (The
source formulation assumes `3 ≤ |C|`, while the equivalence holds for every finite nonempty `C`.) -/
theorem prop_WO_vertex_adj {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {W₁ W₂ : WeakOrdering C} (hne : W₁ ≠ W₂) :
    IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ)
      (charVec (woPathEquiv C W₁).1) (charVec (woPathEquiv C W₂).1) ↔
      ∀ S : Finset C, S.Nonempty → S ≠ Finset.univ →
        IsWOBeginningSet W₁ S → IsWOBeginningSet W₂ S →
        WOCoincideOn W₁ W₂ S ∨ WOCoincideOn W₁ W₂ Sᶜ :=
  isAdjacentVertices_wo_iff hne

/-- On `Fin 2`, `woDigraph (Fin 2)` has `4` nodes, `5` arcs, `3` `s`–`t` paths, `3` vertices, and
affine dimension `2` (a triangle). -/
theorem ex_weak_order :
    Fintype.card (Finset (Fin 2)) = 4 ∧
      Fintype.card (Arc (woDigraph (Fin 2))) = 5 ∧
      {P : Set (Arc (woDigraph (Fin 2))) | IsSTPath (woDigraph (Fin 2)) ∅ Finset.univ P}.ncard = 3 ∧
      ((flowPolytope (woDigraph (Fin 2)) ∅ Finset.univ).extremePoints ℝ).ncard = 3 ∧
      Convex.affineDim (flowPolytope (woDigraph (Fin 2)) ∅ Finset.univ) = 2 := by
  have hnodes : Fintype.card (Finset (Fin 2)) = 4 := by decide
  have harcs : Fintype.card (Arc (woDigraph (Fin 2))) = 5 := by decide
  let W_eq : WeakOrdering (Fin 2) :=
    ⟨fun _ _ ↦ True, ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩⟩
  let W_01 : WeakOrdering (Fin 2) :=
    ⟨fun i j ↦ i ≤ j, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
  let W_10 : WeakOrdering (Fin 2) :=
    ⟨fun i j ↦ j ≤ i, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h2.trans h1⟩⟩
  have hW_cases : ∀ W : WeakOrdering (Fin 2), W = W_eq ∨ W = W_01 ∨ W = W_10 := fun W ↦ by
    have hrefl : ∀ i : Fin 2, W.1 i i := fun i ↦ (W.2.1 i i).elim id id
    have h01' : W.1 0 1 ∨ W.1 1 0 := W.2.1 0 1
    by_cases h01 : W.1 0 1 <;> by_cases h10 : W.1 1 0
    · left; apply Subtype.ext; funext i j; apply propext
      fin_cases i <;> fin_cases j <;> simp [W_eq, h01, h10, hrefl]
    · right; left; apply Subtype.ext; funext i j; apply propext
      fin_cases i <;> fin_cases j <;> simp [W_01, h01, h10, hrefl]
    · right; right; apply Subtype.ext; funext i j; apply propext
      fin_cases i <;> fin_cases j <;> simp [W_10, h01, h10, hrefl]
    · exact absurd h01' (by simp [h01, h10])
  have hne12 : W_eq ≠ W_01 := fun h ↦ by
    have : W_01.1 1 0 := congrArg (fun W : WeakOrdering (Fin 2) ↦ W.1 1 0) h ▸ trivial
    exact absurd this (by decide)
  have hne13 : W_eq ≠ W_10 := fun h ↦ by
    have : W_10.1 0 1 := congrArg (fun W : WeakOrdering (Fin 2) ↦ W.1 0 1) h ▸ trivial
    exact absurd this (by decide)
  have hne23 : W_01 ≠ W_10 := fun h ↦ by
    have : W_10.1 0 1 :=
      congrArg (fun W : WeakOrdering (Fin 2) ↦ W.1 0 1) h ▸ (by decide : W_01.1 0 1)
    exact absurd this (by decide)
  let P1 := (woPathEquiv (Fin 2) W_eq).1
  let P2 := (woPathEquiv (Fin 2) W_01).1
  let P3 := (woPathEquiv (Fin 2) W_10).1
  have hPset : {P : Set (Arc (woDigraph (Fin 2))) | IsSTPath (woDigraph (Fin 2)) ∅ Finset.univ P} =
      {P1, P2, P3} := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hP ↦ ?_, ?_⟩
    · let W := (woPathEquiv (Fin 2)).symm ⟨P, hP⟩
      have hW_eq : (woPathEquiv (Fin 2) W).1 = P :=
        congrArg Subtype.val ((woPathEquiv (Fin 2)).apply_symm_apply ⟨P, hP⟩)
      rcases hW_cases W with h | h | h
      · left; dsimp only [P1]; exact hW_eq ▸ congrArg (fun X ↦ (woPathEquiv (Fin 2) X).1) h
      · right; left; dsimp only [P2]
        exact hW_eq ▸ congrArg (fun X ↦ (woPathEquiv (Fin 2) X).1) h
      · right; right; dsimp only [P3]
        exact hW_eq ▸ congrArg (fun X ↦ (woPathEquiv (Fin 2) X).1) h
    · rintro (rfl | rfl | rfl)
      exacts [(woPathEquiv (Fin 2) W_eq).2, (woPathEquiv (Fin 2) W_01).2,
        (woPathEquiv (Fin 2) W_10).2]
  have hP12 : P1 ≠ P2 := fun h ↦ hne12 ((woPathEquiv (Fin 2)).injective (Subtype.ext h))
  have hP13 : P1 ≠ P3 := fun h ↦ hne13 ((woPathEquiv (Fin 2)).injective (Subtype.ext h))
  have hP23 : P2 ≠ P3 := fun h ↦ hne23 ((woPathEquiv (Fin 2)).injective (Subtype.ext h))
  have hPcard : {P : Set (Arc (woDigraph (Fin 2))) |
      IsSTPath (woDigraph (Fin 2)) ∅ Finset.univ P}.ncard = 3 := by
    rw [hPset, Set.ncard_insert_of_notMem (by rintro (h | h) <;> contradiction),
      Set.ncard_pair hP23]
  have hext_card :
      ((flowPolytope (woDigraph (Fin 2)) ∅ Finset.univ).extremePoints ℝ).ncard = 3 := by
    rw [thm_geometric_reformulation (woDigraph_isAcyclic (Fin 2))]
    have hset : {charVec P | (P : Set (Arc (woDigraph (Fin 2))))
        (_ : IsSTPath (woDigraph (Fin 2)) ∅ Finset.univ P)} =
        {charVec P1, charVec P2, charVec P3} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨P, hP, hx⟩ ↦ ?_, by rintro (rfl | rfl | rfl); exacts
        [⟨P1, (woPathEquiv (Fin 2) W_eq).2, rfl⟩, ⟨P2, (woPathEquiv (Fin 2) W_01).2, rfl⟩,
         ⟨P3, (woPathEquiv (Fin 2) W_10).2, rfl⟩]⟩
      have hmem : P ∈ ({P1, P2, P3} : Set _) := hPset ▸ hP
      rcases hmem with rfl | rfl | rfl <;> simp [hx]
    rw [hset, Set.ncard_insert_of_notMem (by
        rintro (h | h) <;> [exact hP12 (charVec_injective h); exact hP13 (charVec_injective h)]),
      Set.ncard_pair (fun h ↦ hP23 (charVec_injective h))]
  have hdim : Convex.affineDim (flowPolytope (woDigraph (Fin 2)) ∅ Finset.univ) = 2 := by
    have hdim' := affineDim_flowPolytope_eq (woDigraph_isAcyclic (Fin 2))
      ⟨P1, (woPathEquiv (Fin 2) W_eq).2⟩
    have hred := isReduced_woDigraph (C := Fin 2)
    have hA : (redArcs (woDigraph (Fin 2)) ∅ Finset.univ).ncard = 5 := by
      rw [show redArcs (woDigraph (Fin 2)) ∅ Finset.univ = Set.univ from
        Set.eq_univ_of_forall hred.2, Set.ncard_univ, Nat.card_eq_fintype_card, harcs]
    have hN : (redNodes (woDigraph (Fin 2)) ∅ Finset.univ).ncard = 4 := by
      rw [show redNodes (woDigraph (Fin 2)) ∅ Finset.univ = Set.univ from
        Set.eq_univ_of_forall hred.1, Set.ncard_univ, Nat.card_eq_fintype_card, hnodes]
    rw [hA, hN] at hdim'; omega
  exact ⟨hnodes, harcs, hPcard, hext_card, hdim⟩

/-- The universal weak ordering `C × C` on `C` (with `C` as its single equivalence class), where
`i ≤_W j` holds for all `i, j : C`. -/
def universalWeakOrdering (C : Type*) : WeakOrdering C :=
  ⟨fun _ _ ↦ True, ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩⟩

/-- **Universal-vertex adjacency**: for `2 ≤ Fintype.card C`, the vertex of
`flowPolytope (woDigraph C) ∅ univ` corresponding to `universalWeakOrdering C` is adjacent to
every other vertex `charVec (woPathEquiv C W).1` (`W ≠ universalWeakOrdering C`). -/
theorem isAdjacentVertices_universalWeakOrdering {C : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (hC : 2 ≤ Fintype.card C) {W : WeakOrdering C}
    (hne : W ≠ universalWeakOrdering C) :
    IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ)
      (charVec (woPathEquiv C (universalWeakOrdering C)).1)
      (charVec (woPathEquiv C W).1) := by
  have _ := hC
  rw [isAdjacentVertices_wo_iff hne.symm]
  intro S hSne hSu hS0 _
  exfalso; apply hSu; obtain ⟨i, hiS⟩ := hSne
  ext j; simp only [Finset.mem_univ, iff_true]; exact hS0 i hiS j trivial

private lemma woVertexGraph_ediam_le_two {C : Type*} [Fintype C] [Nonempty C] :
    (vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)).ediam ≤ 2 := by
  classical
  let G := vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)
  let W₀ := universalWeakOrdering C
  have hx₀_mem : charVec (woPathEquiv C W₀).1 ∈
      (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := by
    rw [thm_geometric_reformulation (woDigraph_isAcyclic C)]; exact ⟨_, (woPathEquiv C W₀).2, rfl⟩
  let x₀ : (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := ⟨_, hx₀_mem⟩
  have hadj_W0 : ∀ x, x ≠ x₀ → G.Adj x x₀ := fun ⟨vx, hvx⟩ hne ↦ by
    rw [thm_geometric_reformulation (woDigraph_isAcyclic C)] at hvx
    obtain ⟨P, hP, rfl⟩ := hvx
    let W := (woPathEquiv C).symm ⟨P, hP⟩
    have hWP : (woPathEquiv C W).1 = P :=
      congrArg Subtype.val ((woPathEquiv C).apply_symm_apply ⟨P, hP⟩)
    have hWne : W ≠ W₀ := fun h ↦ hne (Subtype.ext (congrArg charVec (by rw [← hWP, h])))
    by_cases hC2 : 2 ≤ Fintype.card C
    · change IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ)
        (charVec P) (charVec (woPathEquiv C W₀).1)
      rw [← hWP]
      obtain ⟨h0, h1, hne01, hedge⟩ := isAdjacentVertices_universalWeakOrdering hC2 hWne
      exact ⟨h1, h0, hne01.symm, by simpa only [Set.pair_comm] using hedge⟩
    · have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exfalso; apply hWne; apply Subtype.ext; funext i j; apply propext
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [Subsingleton.elim i j]; exact (W.2.1 j j).elim id id
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  by_cases hu : u = x₀
  · subst hu; by_cases hv : v = x₀
    · subst hv; simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_W0 v hv).symm).le.trans (by norm_num)
  · by_cases hv : v = x₀
    · subst hv; exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_W0 u hu)).le.trans (by norm_num)
    · calc G.edist u v ≤ G.edist u x₀ + G.edist x₀ v := SimpleGraph.edist_triangle
        _ = 1 + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_W0 u hu),
            SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_W0 v hv).symm]
        _ = 2 := by norm_num

private lemma woVertexGraph_diam_fin3_eq_one {C : Type*} [Fintype C] (hC : Fintype.card C = 3) :
    (vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)).diam = 1 := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let G := vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)
  have hall_adj : ∀ u v : (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ,
      u ≠ v → G.Adj u v := by
    rintro ⟨pu, hpu⟩ ⟨pv, hpv⟩ hne
    rw [thm_geometric_reformulation (woDigraph_isAcyclic C)] at hpu hpv
    obtain ⟨P, hP, rfl⟩ := hpu; obtain ⟨Q, hQ, rfl⟩ := hpv
    let W₁ := (woPathEquiv C).symm ⟨P, hP⟩; let W₂ := (woPathEquiv C).symm ⟨Q, hQ⟩
    have h1 : (woPathEquiv C W₁).1 = P :=
      congrArg Subtype.val ((woPathEquiv C).apply_symm_apply ⟨P, hP⟩)
    have h2 : (woPathEquiv C W₂).1 = Q :=
      congrArg Subtype.val ((woPathEquiv C).apply_symm_apply ⟨Q, hQ⟩)
    have hWne : W₁ ≠ W₂ := fun h ↦ hne (Subtype.ext (congrArg charVec (by rw [← h1, ← h2, h])))
    change IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ) (charVec P) (charVec Q)
    rw [← h1, ← h2, isAdjacentVertices_wo_iff hWne]
    intro S hSne hSu _ _
    have hpos : 0 < S.card := hSne.card_pos
    have hlt : S.card < 3 := by
      rw [← hC, ← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSu)
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1c | h2c
    · left; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1c
      intro i hi j hj; simp only [Finset.mem_singleton] at hi hj; subst hi hj
      exact ⟨fun _ ↦ (W₂.2.1 _ _).elim id id, fun _ ↦ (W₁.2.1 _ _).elim id id⟩
    · right; have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, hC, h2c]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      intro i hi j hj; rw [ha, Finset.mem_singleton] at hi hj; subst hi hj
      exact ⟨fun _ ↦ (W₂.2.1 _ _).elim id id, fun _ ↦ (W₁.2.1 _ _).elim id id⟩
  have hediam_le : G.ediam ≤ 1 := SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
    by_cases heq : u = v; · subst heq; simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hall_adj u v heq)).le
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card C)
  let W₀ : WeakOrdering C :=
    ⟨fun _ _ ↦ True, ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩⟩
  let W₁ : WeakOrdering C :=
    ⟨fun x y ↦ x = a → y = a, ⟨fun x y ↦ by by_cases hx : x = a <;> by_cases hy : y = a <;> tauto,
      fun _ _ _ h1 h2 hx ↦ h2 (h1 hx)⟩⟩
  have hW01 : W₀ ≠ W₁ := fun h ↦ by
    have : W₁.1 a b := congrArg (fun W : WeakOrdering C ↦ W.1 a b) h ▸ trivial
    exact hab.symm (this rfl)
  have hu_mem : charVec (woPathEquiv C W₀).1 ∈
      (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := by
    rw [thm_geometric_reformulation (woDigraph_isAcyclic C)]; exact ⟨_, (woPathEquiv C W₀).2, rfl⟩
  have hv_mem : charVec (woPathEquiv C W₁).1 ∈
      (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := by
    rw [thm_geometric_reformulation (woDigraph_isAcyclic C)]; exact ⟨_, (woPathEquiv C W₁).2, rfl⟩
  have huv_ne : (⟨_, hu_mem⟩ : (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ) ≠
      ⟨_, hv_mem⟩ := fun h ↦ hW01 ((woPathEquiv C).injective (Subtype.ext (charVec_injective
        (congrArg Subtype.val h))))
  have hediam_ge : (1 : ℕ∞) ≤ G.ediam :=
    (SimpleGraph.edist_eq_one_iff_adj.mpr (hall_adj _ _ huv_ne)).symm.trans_le
      SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, le_antisymm hediam_le hediam_ge]; rfl

/-- **Repaired diameter theorem for $\mathcal{F}(D_{\mathrm{WO}}^{\mathcal{C}})$**: for
`3 ≤ Fintype.card C`, the vertex graph of `flowPolytope (woDigraph C) ∅ univ` has diameter `2` if
and only if `4 ≤ Fintype.card C` (at `|C| = 3`, the graph is complete of diameter `1`). -/
theorem diam_vertexGraph_wo_eq_two_iff {C : Type*} [Fintype C] (hC : 3 ≤ Fintype.card C) :
    (vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)).diam = 2 ↔ 4 ≤ Fintype.card C := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let G := vertexGraph (flowPolytope (woDigraph C) ∅ Finset.univ)
  refine ⟨fun hdiam ↦ ?_, fun h4 ↦ ?_⟩
  · by_contra hlt; rw [woVertexGraph_diam_fin3_eq_one (by omega)] at hdiam; omega
  · have hex4 : ∃ a b c d : C, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      have hcard : 4 ≤ (Finset.univ : Finset C).card := by simpa using h4
      obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset C).card)
      have hc1 : 3 ≤ ((Finset.univ : Finset C).erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset C).erase a).card)
      have hc2 : 2 ≤ (((Finset.univ : Finset C).erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by omega : 0 < (((Finset.univ : Finset C).erase a).erase b).card)
      have hc3 : 1 ≤ ((((Finset.univ : Finset C).erase a).erase b).erase c).card := by
        rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp
        (by omega : 0 < ((((Finset.univ : Finset C).erase a).erase b).erase c).card)
      rw [Finset.mem_erase] at hb hc hd; rw [Finset.mem_erase] at hc hd; rw [Finset.mem_erase] at hd
      exact ⟨a, b, c, d, hb.1.symm, hc.2.1.symm, hd.2.2.1.symm, hc.1.symm, hd.2.1.symm, hd.1.symm⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := hex4
    let u₁ : C → ℕ := fun x ↦ if x = a then 3 else if x = b then 2 else if x = c then 1 else 0
    let u₂ : C → ℕ := fun x ↦ if x = b then 3 else if x = a then 2 else if x = d then 1 else 0
    let W₁ : WeakOrdering C :=
      ⟨fun x y ↦ u₁ x ≤ u₁ y, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
    let W₂ : WeakOrdering C :=
      ⟨fun x y ↦ u₂ x ≤ u₂ y, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
    have hWne : W₁ ≠ W₂ := fun h ↦ by
      have := congrArg (fun W : WeakOrdering C ↦ W.1 b a) h
      have h1 : W₁.1 b a := by simp [W₁, u₁, hab.symm]
      have h2 : ¬ W₂.1 b a := by simp [W₂, u₂, hab]
      exact h2 (this ▸ h1)
    let S : Finset C := {a, b}
    have hSne : S.Nonempty := ⟨a, by simp [S]⟩
    have hSu : S ≠ Finset.univ := fun h ↦ by
      have : c ∈ S := h ▸ Finset.mem_univ c
      simp [S, hac.symm, hbc.symm] at this
    have hS1 : IsWOBeginningSet W₁ S := fun i hi j hij ↦ by
      have hi2 : 2 ≤ u₁ i := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [u₁, hab.symm]
      have hj2 : 2 ≤ u₁ j := hi2.trans hij
      simp only [S, Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; push Not at hnot
      have hj1 : u₁ j ≤ 1 := by simp [u₁, hnot.1, hnot.2]; split_ifs <;> omega
      omega
    have hS2 : IsWOBeginningSet W₂ S := fun i hi j hij ↦ by
      have hi2 : 2 ≤ u₂ i := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [u₂, hab]
      have hj2 : 2 ≤ u₂ j := hi2.trans hij
      simp only [S, Finset.mem_insert, Finset.mem_singleton]; by_contra hnot; push Not at hnot
      have hj1 : u₂ j ≤ 1 := by simp [u₂, hnot.1, hnot.2]; split_ifs <;> omega
      omega
    have hnc1 : ¬ WOCoincideOn W₁ W₂ S := fun h ↦ by
      have h1 : W₁.1 b a := by simp [W₁, u₁, hab.symm]
      have h2 : ¬ W₂.1 b a := by simp [W₂, u₂, hab]
      exact h2 ((h b (by simp [S]) a (by simp [S])).mp h1)
    have hnc2 : ¬ WOCoincideOn W₁ W₂ Sᶜ := fun h ↦ by
      have hcS : c ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hac.symm, hbc.symm])
      have hdS : d ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, had.symm, hbd.symm])
      have h1 : W₁.1 d c := by simp [W₁, u₁, had.symm, hbd.symm, hcd.symm, hac.symm, hbc.symm]
      have h2 : ¬ W₂.1 d c := by simp [W₂, u₂, hcd, hac.symm, hbc.symm, had.symm, hbd.symm]
      exact h2 ((h d hdS c hcS).mp h1)
    have hnadj : ¬ IsAdjacentVertices (flowPolytope (woDigraph C) ∅ Finset.univ)
        (charVec (woPathEquiv C W₁).1) (charVec (woPathEquiv C W₂).1) := by
      rw [prop_WO_vertex_adj hWne]; intro hall; exact (hall S hSne hSu hS1 hS2).elim hnc1 hnc2
    have hx1 : charVec (woPathEquiv C W₁).1 ∈
        (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := by
      rw [thm_geometric_reformulation (woDigraph_isAcyclic C)]; exact ⟨_, (woPathEquiv C W₁).2, rfl⟩
    have hx2 : charVec (woPathEquiv C W₂).1 ∈
        (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := by
      rw [thm_geometric_reformulation (woDigraph_isAcyclic C)]; exact ⟨_, (woPathEquiv C W₂).2, rfl⟩
    let v₁ : (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := ⟨_, hx1⟩
    let v₂ : (flowPolytope (woDigraph C) ∅ Finset.univ).extremePoints ℝ := ⟨_, hx2⟩
    have hvne : v₁ ≠ v₂ := fun h ↦ hWne ((woPathEquiv C).injective (Subtype.ext (charVec_injective
      (congrArg Subtype.val h))))
    have hdist0 : G.edist v₁ v₂ ≠ 0 := by
      rw [ne_eq, SimpleGraph.edist_eq_zero_iff]; exact hvne
    have hdist1 : G.edist v₁ v₂ ≠ 1 := by
      rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact hnadj
    have hediam_ge : (2 : ℕ∞) ≤ G.ediam := by
      have h2le : (2 : ℕ∞) ≤ G.edist v₁ v₂ := by
        rcases le_or_gt (2 : ℕ∞) (G.edist v₁ v₂) with h | h
        · exact h
        · exfalso; cases hval : G.edist v₁ v₂ with
          | top => simp [hval] at h
          | coe n =>
            have hn : n < 2 := by simpa [hval] using h
            rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
            exacts [hdist0 hval, hdist1 hval]
      exact h2le.trans SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, le_antisymm woVertexGraph_ediam_le_two hediam_ge]; rfl

private lemma exists_two_stPaths_woDigraph {C : Type*} [Fintype C] (hC : 3 ≤ Fintype.card C) :
    ∃ P Q : Set (Arc (woDigraph C)),
      IsSTPath (woDigraph C) ∅ Finset.univ P ∧
      IsSTPath (woDigraph C) ∅ Finset.univ Q ∧ P ≠ Q := by
  classical
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C)
  have : Nonempty C := ⟨c⟩
  let a0 : Arc (woDigraph C) := ⟨(∅, Finset.univ), Finset.empty_ssubset.mpr Finset.univ_nonempty⟩
  let P : Set (Arc (woDigraph C)) := {a0}
  have hP : IsSTPath (woDigraph C) ∅ Finset.univ P := by
    refine ⟨(ArrowWalk.nil ∅).cons ⟨a0.2⟩, by simp, (woDigraph_isAcyclic C).isPath_arrowWalk _, ?_⟩
    dsimp only [P, a0]; rw [arcSetOfWalk_cons, arcSetOfWalk_nil]; ext x; simp
  have h0c : (∅ : Finset C) ⊂ {c} := Finset.empty_ssubset.mpr (Finset.singleton_nonempty c)
  have hcu : ({c} : Finset C) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]; intro h
    have hc : ({c} : Finset C).card = Fintype.card C := by rw [h, Finset.card_univ]
    rw [Finset.card_singleton] at hc; omega
  let q : ArrowWalk (woDigraph C).AdjHom (∅ : Finset C) Finset.univ :=
    ((ArrowWalk.nil ∅).cons ⟨h0c⟩).cons ⟨hcu⟩
  have hQ : IsSTPath (woDigraph C) ∅ Finset.univ (arcSetOfWalk q) :=
    isSTPath_arcSetOfWalk (woDigraph_isAcyclic C) Finset.univ_nonempty.ne_empty.symm q
  have hPQ : P ≠ arcSetOfWalk q := fun h ↦ by
    have ha0 : a0 ∈ arcSetOfWalk q := h ▸ (by simp [P])
    rw [arcSetOfWalk_cons, arcSetOfWalk_cons, arcSetOfWalk_nil] at ha0
    rcases ha0 with h1 | h2 | h3
    · have h1' := congrArg (fun x : Arc (woDigraph C) ↦ x.1.1) h1
      dsimp only [a0] at h1'
      exact Finset.singleton_ne_empty c h1'.symm
    · have h2' := congrArg (fun x : Arc (woDigraph C) ↦ x.1.2) h2
      dsimp only [a0] at h2'
      have hc : ({c} : Finset C).card = Fintype.card C := by rw [← h2', Finset.card_univ]
      rw [Finset.card_singleton] at hc; omega
    · exact h3
  exact ⟨P, arcSetOfWalk q, hP, hQ, hPQ⟩

/-- **Repaired facet characterization and pairwise facet adjacency on
$\mathcal{F}(D_{\mathrm{WO}}^{\mathcal{C}})$**: for `3 ≤ Fintype.card C`,
`x(a) ≥ 0` on `a = (S, T)` defines a facet iff `2 ≤ T.card ∧ 2 ≤ (Finset.univ \ S).card`, and
any two distinct facets of `flowPolytope (woDigraph C) ∅ univ` are adjacent. -/
theorem prop_WO_facet_adj {C : Type*} [Fintype C] [DecidableEq C] (hC : 3 ≤ Fintype.card C) :
    (∀ a : Arc (woDigraph C),
      IsPaperFacet (flowPolytope (woDigraph C) ∅ Finset.univ)
        (arcZeroFace (woDigraph C) ∅ Finset.univ a) ↔
        2 ≤ a.1.2.card ∧ 2 ≤ (Finset.univ \ a.1.1).card) ∧
    (∀ F G : Set (Arc (woDigraph C) → ℝ),
      IsPaperFacet (flowPolytope (woDigraph C) ∅ Finset.univ) F →
      IsPaperFacet (flowPolytope (woDigraph C) ∅ Finset.univ) G →
      F ≠ G →
      IsAdjacentFacets (flowPolytope (woDigraph C) ∅ Finset.univ) F G) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have h2 := exists_two_stPaths_woDigraph hC
  have hnot1 : ¬ ∃! P : Set (Arc (woDigraph C)), IsSTPath (woDigraph C) ∅ Finset.univ P := by
    rintro ⟨R, _, hR⟩; obtain ⟨P, Q, hP, hQ, hPQ⟩ := h2
    exact hPQ ((hR P hP).trans (hR Q hQ).symm)
  constructor
  · intro a
    rw [prop_FDI (woDigraph_isAcyclic C)]
    have ha_red : a ∈ redArcs (woDigraph C) ∅ Finset.univ := isReduced_woDigraph.2 a
    rw [isGoodArc_iff (woDigraph_isAcyclic C) ha_red]
    have hcor := corridorOf_woDigraph hC a
    rw [hcor.2.1, hcor.2.2, redOutDeg_woDigraph, redInDeg_woDigraph,
      two_le_two_pow_sub_one_iff, two_le_two_pow_sub_one_iff]
    exact ⟨fun ⟨_, hor⟩ ↦ (hor.resolve_left hnot1).symm,
      fun h ↦ ⟨ha_red, Or.inr h.symm⟩⟩
  · intro F G hF hG hne
    refine rem_many_networks (woDigraph_isAcyclic C) (fun v ↦ ?_) hF hG hne
    rw [redInDeg_woDigraph, redOutDeg_woDigraph]
    exact ⟨two_pow_sub_one_ne_two _, two_pow_sub_one_ne_two _⟩

/-- Unconditional non-degenerate witness for `prop_WO_vertex_adj` and `prop_WO_facet_adj`: on
`Fin 3` there exist distinct adjacent weak-order vertices, distinct adjacent facet-defining arcs,
and a non-facet arc, while on `Fin 4` there exist distinct non-adjacent weak-order vertices. -/
theorem prop_WO_vertex_and_facet_adj_witness :
    (∃ W₁ W₂ : WeakOrdering (Fin 3),
      W₁ ≠ W₂ ∧
      charVec (woPathEquiv (Fin 3) W₁).1 ≠ charVec (woPathEquiv (Fin 3) W₂).1 ∧
      IsAdjacentVertices (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
        (charVec (woPathEquiv (Fin 3) W₁).1) (charVec (woPathEquiv (Fin 3) W₂).1)) ∧
    (∃ W₃ W₄ : WeakOrdering (Fin 4),
      W₃ ≠ W₄ ∧
      charVec (woPathEquiv (Fin 4) W₃).1 ≠ charVec (woPathEquiv (Fin 4) W₄).1 ∧
      ¬ IsAdjacentVertices (flowPolytope (woDigraph (Fin 4)) ∅ Finset.univ)
        (charVec (woPathEquiv (Fin 4) W₃).1) (charVec (woPathEquiv (Fin 4) W₄).1)) ∧
    (∃ a₁ a₂ a₃ : Arc (woDigraph (Fin 3)),
      IsPaperFacet (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
        (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁) ∧
      IsPaperFacet (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
        (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₂) ∧
      arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁ ≠
        arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₂ ∧
      IsAdjacentFacets (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
        (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁)
        (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₂) ∧
      ¬ IsPaperFacet (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
        (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₃)) := by
  let W₁ := universalWeakOrdering (Fin 3)
  let W₂ : WeakOrdering (Fin 3) :=
    ⟨fun i j ↦ i ≤ j, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
  have hW12 : W₁ ≠ W₂ := fun h ↦ by
    have h10 : W₂.1 1 0 := congrArg (fun W : WeakOrdering (Fin 3) ↦ W.1 1 0) h ▸ trivial
    exact absurd h10 (by decide)
  let u₃ : Fin 4 → ℕ := fun x ↦ if x = 0 then 3 else if x = 1 then 2 else if x = 2 then 1 else 0
  let u₄ : Fin 4 → ℕ := fun x ↦ if x = 1 then 3 else if x = 0 then 2 else if x = 3 then 1 else 0
  let W₃ : WeakOrdering (Fin 4) :=
    ⟨fun x y ↦ u₃ x ≤ u₃ y, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
  let W₄ : WeakOrdering (Fin 4) :=
    ⟨fun x y ↦ u₄ x ≤ u₄ y, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩⟩
  have hW34 : W₃ ≠ W₄ := fun h ↦
    absurd (congrArg (fun W : WeakOrdering (Fin 4) ↦ W.1 1 0) h ▸ (by decide : W₃.1 1 0))
      (by decide)
  have hS3 : IsWOBeginningSet W₃ {0, 1} := fun i hi j hij ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    fin_cases i <;> fin_cases j <;> simp_all [W₃, u₃]
  have hS4 : IsWOBeginningSet W₄ {0, 1} := fun i hi j hij ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    fin_cases i <;> fin_cases j <;> simp_all [W₄, u₄]
  have hnadj34 : ¬ IsAdjacentVertices (flowPolytope (woDigraph (Fin 4)) ∅ Finset.univ)
      (charVec (woPathEquiv (Fin 4) W₃).1) (charVec (woPathEquiv (Fin 4) W₄).1) := by
    rw [prop_WO_vertex_adj hW34]; intro hall
    rcases hall {0, 1} (by decide) (by decide) hS3 hS4 with h1 | h2
    · exact absurd ((h1 1 (by decide) 0 (by decide)).mp (by decide : W₃.1 1 0)) (by decide)
    · exact absurd ((h2 3 (by decide) 2 (by decide)).mp (by decide : W₃.1 3 2)) (by decide)
  let a₁ : Arc (woDigraph (Fin 3)) := ⟨(∅, {0, 1}), by decide⟩
  let a₂ : Arc (woDigraph (Fin 3)) := ⟨({0}, Finset.univ), by decide⟩
  let a₃ : Arc (woDigraph (Fin 3)) := ⟨(∅, {0}), by decide⟩
  have hfac := (prop_WO_facet_adj (C := Fin 3) (by decide)).1
  have hF1 := (hfac a₁).mpr ⟨by decide, by decide⟩
  have hF2 := (hfac a₂).mpr ⟨by decide, by decide⟩
  have hF12_ne : arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁ ≠
      arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₂ := by
    let q : ArrowWalk (woDigraph (Fin 3)).AdjHom (∅ : Finset (Fin 3)) Finset.univ :=
      ((ArrowWalk.nil ∅).cons ⟨(by decide : (∅ : Finset (Fin 3)) ⊂ {0})⟩).cons
        ⟨(by decide : ({0} : Finset (Fin 3)) ⊂ Finset.univ)⟩
    have hQ := isSTPath_arcSetOfWalk (woDigraph_isAcyclic (Fin 3)) (by decide) q
    have ha2Q : a₂ ∈ arcSetOfWalk q := by rw [arcSetOfWalk_cons]; exact Or.inl rfl
    have ha1Q : a₁ ∉ arcSetOfWalk q := by
      rw [arcSetOfWalk_cons, arcSetOfWalk_cons, arcSetOfWalk_nil]
      rintro (h | h | h) <;> [exact absurd (congrArg (fun x : Arc _ ↦ x.1.2) h) (by decide);
        exact absurd (congrArg (fun x : Arc _ ↦ x.1.2) h) (by decide); exact h]
    intro heq
    have hmem1 : charVec (arcSetOfWalk q) ∈ arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁ :=
      ⟨charVec_mem_flowPolytope hQ, by simp [charVec_apply, ha1Q]⟩
    have hzero := (heq ▸ hmem1).2
    simp [charVec_apply, ha2Q] at hzero
  refine ⟨⟨W₁, W₂, hW12, fun h ↦ hW12 ((woPathEquiv (Fin 3)).injective (Subtype.ext
      (charVec_injective h))), isAdjacentVertices_universalWeakOrdering (by decide) hW12.symm⟩,
    ⟨W₃, W₄, hW34, fun h ↦ hW34 ((woPathEquiv (Fin 4)).injective (Subtype.ext
      (charVec_injective h))), hnadj34⟩,
    ⟨a₁, a₂, a₃, hF1, hF2, hF12_ne,
      (prop_WO_facet_adj (C := Fin 3) (by decide)).2 _ _ hF1 hF2 hF12_ne,
      fun h ↦ by have := (hfac a₃).mp h; revert this; decide⟩⟩

/-! ### Section 9.1 Counterexamples -/

/-- Counterexample to the reversed-order beginning-set typo: on `Fin 2`, `W` with `{0} ≻ {1}`
satisfies `IsWOBeginningSet W {0}`, whereas the reversed condition `i ∈ S → W.1 j i → j ∈ S` fails
on `S = {0}`. -/
theorem wo_beginning_set_literal_counterexample :
    ∃ W : WeakOrdering (Fin 2),
      W.1 1 0 ∧ ¬ W.1 0 1 ∧
      IsWOBeginningSet W {0} ∧
      ¬ (∀ i ∈ ({0} : Finset (Fin 2)), ∀ j : Fin 2, W.1 j i →
        j ∈ ({0} : Finset (Fin 2))) := by
  let W : WeakOrdering (Fin 2) :=
    ⟨fun i j ↦ j ≤ i, ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h2.trans h1⟩⟩
  refine ⟨W, by decide, by decide, fun i hi j hij ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_singleton] at hi ⊢; subst hi; fin_cases j <;> simp_all [W]
  · have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
      h 0 (Finset.mem_singleton_self 0) 1 (by decide)
    simp at hmem

/-- Counterexample showing that on `Fin 3`, the vertex graph of `flowPolytope (woDigraph (Fin 3)) ∅
univ` has diameter `1`, not `2`. -/
theorem wo_diam_fin3_counterexample :
    (vertexGraph (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)).diam = 1 ∧
      (vertexGraph (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)).diam ≠ 2 := by
  have h1 := woVertexGraph_diam_fin3_eq_one (C := Fin 3) (by decide)
  exact ⟨h1, by omega⟩

/-- Counterexamples showing that on `Fin 3`, both `(∅, {0, 1})` (with `S = ∅`) and
`({0}, Finset.univ)` (with `T = Finset.univ`) define genuine facets of
`flowPolytope (woDigraph (Fin 3)) ∅ univ`. -/
theorem wo_facet_fin3_counterexamples :
    let a₁ : Arc (woDigraph (Fin 3)) := ⟨(∅, {0, 1}), by decide⟩
    let a₂ : Arc (woDigraph (Fin 3)) := ⟨({0}, Finset.univ), by decide⟩
    a₁.1.1 = ∅ ∧
    IsPaperFacet (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
      (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₁) ∧
    a₂.1.2 = Finset.univ ∧
    IsPaperFacet (flowPolytope (woDigraph (Fin 3)) ∅ Finset.univ)
      (arcZeroFace (woDigraph (Fin 3)) ∅ Finset.univ a₂) := by
  intro a₁ a₂
  have hfac := (prop_WO_facet_adj (C := Fin 3) (by decide)).1
  refine ⟨rfl, (hfac a₁).mpr ⟨by decide, by decide⟩, rfl, (hfac a₂).mpr ⟨by decide, by decide⟩⟩

end WeakOrderFlowPolytope

end Papers.arxiv_2207_06925
