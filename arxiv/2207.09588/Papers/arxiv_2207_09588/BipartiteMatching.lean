module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
public import Papers.arxiv_2207_09588.Termination
public import Papers.arxiv_2207_09588.NetworkTransport
public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Bipartite Matching-to-Fixed-Flow Reduction via Multi-Phase APC

Formalization of the Section 5.1 bipartite matching-to-fixed-flow reduction: constructing
`bipartiteFlowDigraph` with unit capacities, proving equivalence between `BipartiteAssignment`
perfect matchings, `SimpleGraph.Subgraph.IsPerfectMatching`, integral `IsEdgeSupportedCoupling`,
and integral unit-capacity `IsFixedFlow` of value `card α`, and proving `n`-phase sequential APC
termination with reduced-graph updates and price reuse (`Auction_Path_Planning.tex` L725-733).

## Main declarations
- `Papers.arxiv_2207_09588.bfSource`, `Papers.arxiv_2207_09588.bfSink`,
  `Papers.arxiv_2207_09588.bfPerson`, `Papers.arxiv_2207_09588.bfObject`
- `Papers.arxiv_2207_09588.bipartiteFlowDigraph`,
  `Papers.arxiv_2207_09588.bipartiteFlowCap`,
  `Papers.arxiv_2207_09588.bipartiteSimpleGraph`
- `Papers.arxiv_2207_09588.bipartite_isPerfectMatching_iff_subgraph`,
  `Papers.arxiv_2207_09588.bipartite_isPerfectMatching_iff_coupling`,
  `Papers.arxiv_2207_09588.bipartiteFlow_fixedFlow_iff_isPerfectMatching`,
  `Papers.arxiv_2207_09588.bipartiteFlow_apc_n_phases`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 5.1 (L725-733): conversion of an `n × n` matching problem into a unit-capacity
    fixed-flow problem solved by `n` sequential APC path constructions with price reuse.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section GeneralMatching
variable {α β : Type*}

/-- Source node `s` in the bipartite flow network `Bool ⊕ (α ⊕ β)`. -/
abbrev bfSource {α β : Type*} : Bool ⊕ (α ⊕ β) := Sum.inl false

/-- Sink node `t` in the bipartite flow network `Bool ⊕ (α ⊕ β)`. -/
abbrev bfSink {α β : Type*} : Bool ⊕ (α ⊕ β) := Sum.inl true

/-- Person node `i : α` in the bipartite flow network `Bool ⊕ (α ⊕ β)`. -/
abbrev bfPerson {α β : Type*} (i : α) : Bool ⊕ (α ⊕ β) := Sum.inr (Sum.inl i)

/-- Object node `j : β` in the bipartite flow network `Bool ⊕ (α ⊕ β)`. -/
abbrev bfObject {α β : Type*} (j : β) : Bool ⊕ (α ⊕ β) := Sum.inr (Sum.inr j)

/-- Arc predicate for the bipartite matching flow network (L728-733): source to persons,
relation `R` from persons to objects, objects to sink. -/
def bipartiteFlowAdj (R : α → β → Prop) : (Bool ⊕ (α ⊕ β)) → (Bool ⊕ (α ⊕ β)) → Prop
  | .inl false, .inr (.inl _) => True
  | .inr (.inl i), .inr (.inr j) => R i j
  | .inr (.inr _), .inl true => True
  | _, _ => False

/-- Directed bipartite flow graph associated with relation `R : α → β → Prop`. -/
def bipartiteFlowDigraph (R : α → β → Prop) : Digraph (Bool ⊕ (α ⊕ β)) where
  Adj := bipartiteFlowAdj R

@[simp] lemma bipartiteFlowDigraph_adj_source_person (R : α → β → Prop) (i : α) :
    (bipartiteFlowDigraph R).Adj bfSource (bfPerson i) := trivial

@[simp] lemma bipartiteFlowDigraph_adj_person_object (R : α → β → Prop) (i : α) (j : β) :
    (bipartiteFlowDigraph R).Adj (bfPerson i) (bfObject j) ↔ R i j := Iff.rfl

@[simp] lemma bipartiteFlowDigraph_adj_object_sink (R : α → β → Prop) (j : β) :
    (bipartiteFlowDigraph R).Adj (bfObject j) bfSink := trivial

lemma bipartiteFlowDigraph_adj_iff (R : α → β → Prop) (u v : Bool ⊕ (α ⊕ β)) :
    (bipartiteFlowDigraph R).Adj u v ↔
      match u, v with
      | .inl false, .inr (.inl _) => True
      | .inr (.inl i), .inr (.inr j) => R i j
      | .inr (.inr _), .inl true => True
      | _, _ => False := Iff.rfl

lemma bipartiteFlowDigraph_isLoopless (R : α → β → Prop) :
    (bipartiteFlowDigraph R).IsLoopless := by
  intro u hu
  rcases u with (_ | _) | (_ | _) <;> exact hu

/-- Classical decidability of adjacency in `bipartiteFlowDigraph R`. -/
noncomputable instance instDecidableRelBipartiteFlowDigraphAdj (R : α → β → Prop) :
    DecidableRel (bipartiteFlowDigraph R).Adj :=
  Classical.decRel _

/-- Unit capacities `1` on every arc of `bipartiteFlowDigraph R` (L729). -/
def bipartiteFlowCap (R : α → β → Prop) : Assignment (bipartiteFlowDigraph R).AdjHom ℝ :=
  fun _ _ _ ↦ 1

@[simp] lemma bipartiteFlowCap_apply (R : α → β → Prop) {u v : Bool ⊕ (α ⊕ β)}
    (e : (bipartiteFlowDigraph R).AdjHom u v) : bipartiteFlowCap R e = 1 := by
  unfold bipartiteFlowCap; rfl

lemma bipartiteFlowCap_nonneg (R : α → β → Prop) :
    (0 : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) ≤ bipartiteFlowCap R := by
  intro u v e; rw [bipartiteFlowCap_apply]; exact zero_le_one

/-- Canonical bipartite `SimpleGraph (α ⊕ β)` induced by `R : α → β → Prop`. -/
def bipartiteSimpleGraph (R : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj u v :=
    (∃ i j, u = .inl i ∧ v = .inr j ∧ R i j) ∨ (∃ i j, u = .inr j ∧ v = .inl i ∧ R i j)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, j, h1, h2, hr⟩ ↦ Or.inr ⟨i, j, h2, h1, hr⟩)
    (fun ⟨i, j, h1, h2, hr⟩ ↦ Or.inl ⟨i, j, h2, h1, hr⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, h1, h2, _⟩ | ⟨_, _, h1, h2, _⟩ <;> cases h1.symm.trans h2⟩

@[simp, grind =] lemma bipartiteSimpleGraph_adj_inl_inr (R : α → β → Prop) (i : α) (j : β) :
    (bipartiteSimpleGraph R).Adj (.inl i) (.inr j) ↔ R i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨i, j, rfl, rfl, h⟩⟩
  rcases h with ⟨i', j', h1, h2, hr⟩ | ⟨_, _, h1, _, _⟩
  · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact hr
  · cases h1

/-- Equivalence between `BipartiteAssignment.IsPerfectMatching` and Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching` on `bipartiteSimpleGraph R`. -/
theorem bipartite_isPerfectMatching_iff_subgraph (R : α → β → Prop) :
    (∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m) ↔
      ∃ M : (bipartiteSimpleGraph R).Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨m, hm⟩
    let M : (bipartiteSimpleGraph R).Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦
          (∃ i, u = .inl i ∧ v = .inr (m i)) ∨ (∃ i, u = .inr (m i) ∧ v = .inl i)
        adj_sub := by
          intro _ _ h
          rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
          · exact Or.inl ⟨i, m i, rfl, rfl, hm i⟩
          · exact Or.inr ⟨i, m i, rfl, rfl, hm i⟩
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, h1, h2⟩ ↦ Or.inr ⟨i, h2, h1⟩)
          (fun ⟨i, h1, h2⟩ ↦ Or.inl ⟨i, h2, h1⟩)⟩ }
    refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    rcases v with i | j
    · refine ⟨.inr (m i), Or.inl ⟨i, rfl, rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨i', h1, h2⟩ | ⟨_, h1, _⟩
      · cases Sum.inl.inj h1; exact h2
      · cases h1
    · refine ⟨.inl (m.symm j), Or.inr ⟨m.symm j, congrArg Sum.inr (m.apply_symm_apply j).symm,
        rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, h1, _⟩ | ⟨i', h1, h2⟩
      · cases h1
      · have hij : m i' = j := Sum.inr.inj h1.symm
        subst hij
        rw [Equiv.symm_apply_apply]; exact h2
  · rintro ⟨M, hM⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    have hL : ∀ i : α, ∃! j : β, M.Adj (.inl i) (.inr j) := fun i ↦ by
      obtain ⟨w, hw, hu⟩ := hM (.inl i)
      rcases M.adj_sub hw with ⟨_, j, _, h2, _⟩ | ⟨_, _, h1, _, _⟩
      · subst h2; refine ⟨j, hw, fun j' hj' ↦ Sum.inr.inj (hu (.inr j') hj')⟩
      · cases h1
    have hR : ∀ j : β, ∃! i : α, M.Adj (.inl i) (.inr j) := fun j ↦ by
      obtain ⟨w, hw, hu⟩ := hM (.inr j)
      rcases M.adj_sub hw with ⟨_, _, h1, _, _⟩ | ⟨i, _, _, h2, _⟩
      · cases h1
      · subst h2
        refine ⟨i, hw.symm, fun i' hi' ↦ Sum.inl.inj (hu (.inl i') hi'.symm)⟩
    classical
    let f : α → β := fun i ↦ Classical.choose (hL i).exists
    let g : β → α := fun j ↦ Classical.choose (hR j).exists
    have hf : ∀ i, M.Adj (.inl i) (.inr (f i)) := fun i ↦ Classical.choose_spec (hL i).exists
    have hg : ∀ j, M.Adj (.inl (g j)) (.inr j) := fun j ↦ Classical.choose_spec (hR j).exists
    refine ⟨⟨f, g, fun i ↦ (hR (f i)).unique (hg (f i)) (hf i),
      fun j ↦ (hL (g j)).unique (hf (g j)) (hg j)⟩, fun i ↦ ?_⟩
    exact (bipartiteSimpleGraph_adj_inl_inr R i (f i)).mp (M.adj_sub (hf i))

/-- Equivalence between `BipartiteAssignment.IsPerfectMatching` and integral `0`-`1`
edge-supported couplings (`TauCeti.IsEdgeSupportedCoupling R 1 1`) over `ℝ`. -/
theorem bipartite_isPerfectMatching_iff_coupling [Fintype α] [Fintype β] (R : α → β → Prop) :
    (∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m) ↔
      ∃ f : α → β → ℝ, IsEdgeSupportedCoupling R (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) f ∧
        ∀ x y, f x y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    let f : α → β → ℝ := fun i j ↦ if j = m i then 1 else 0
    refine ⟨f, ⟨fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num,
      fun i j h ↦ by
        dsimp [f]
        split_ifs with hij
        · exact absurd (hij ▸ hm i) h
        · rfl,
      fun i ↦ by simp [f], fun j ↦ ?_⟩, fun i j ↦ by
        dsimp [f]; split_ifs
        · exact ⟨1, by simp⟩
        · exact zero_mem _⟩
    dsimp only [f]
    have heq : ∀ i : α, (if j = m i then (1 : ℝ) else 0) =
        if i = m.symm j then 1 else 0 := fun i ↦ by
      simp only [eq_comm (a := j), ← Equiv.eq_symm_apply]
    rw [Fintype.sum_congr _ _ heq]
    simp
  · rintro ⟨f, hf, hf_int⟩
    have hf01 : ∀ x y, f x y = 0 ∨ f x y = 1 := fun x y ↦ by
      have h0 : 0 ≤ f x y := hf.nonneg x y
      have h1 : f x y ≤ 1 := by
        calc f x y ≤ ∑ y' : β, f x y' :=
              Finset.single_le_sum (fun y' _ ↦ hf.nonneg x y') (Finset.mem_univ y)
          _ = 1 := hf.sum_right x
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf_int x y)
      rw [zsmul_eq_mul, mul_one] at hz
      have hz0 : 0 ≤ z := by exact_mod_cast hz.symm ▸ h0
      have hz1 : z ≤ 1 := by exact_mod_cast hz.symm ▸ h1
      have hzc : z = 0 ∨ z = 1 := by omega
      rcases hzc with rfl | rfl <;> [left; right] <;> simpa using hz.symm
    have hL : ∀ i : α, ∃! j : β, f i j = 1 := fun i ↦ by
      by_contra hnone
      have hex : ∃ j : β, f i j = 1 := by
        by_contra hno; push Not at hno
        have h0 : ∀ j : β, f i j = 0 := fun j ↦ (hf01 i j).resolve_right (hno j)
        have hs := hf.sum_right i
        simp [h0] at hs
      obtain ⟨j, hj⟩ := hex
      have huniq : ∀ j', f i j' = 1 → j' = j := fun j' hj' ↦ by
        by_contra hne
        have hsum := hf.sum_right i
        have hle : f i j + f i j' ≤ ∑ y : β, f i y :=
          Finset.add_le_sum (fun y _ ↦ hf.nonneg i y) (Finset.mem_univ j)
            (Finset.mem_univ j') (Ne.symm hne)
        linarith
      exact hnone ⟨j, hj, huniq⟩
    have hR : ∀ j : β, ∃! i : α, f i j = 1 := fun j ↦ by
      have hex : ∃ i : α, f i j = 1 := by
        by_contra hno; push Not at hno
        have h0 : ∀ i : α, f i j = 0 := fun i ↦ (hf01 i j).resolve_right (hno i)
        have hs := hf.sum_left j
        simp [h0] at hs
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, hi, fun i' hi' ↦ ?_⟩
      by_contra hne
      have hsum := hf.sum_left j
      have hle : f i j + f i' j ≤ ∑ x : α, f x j :=
        Finset.add_le_sum (fun x _ ↦ hf.nonneg x j) (Finset.mem_univ i)
          (Finset.mem_univ i') (Ne.symm hne)
      linarith
    let toF : α → β := fun i ↦ Classical.choose (hL i).exists
    let invF : β → α := fun j ↦ Classical.choose (hR j).exists
    have htf : ∀ i, f i (toF i) = 1 := fun i ↦ Classical.choose_spec (hL i).exists
    have hif : ∀ j, f (invF j) j = 1 := fun j ↦ Classical.choose_spec (hR j).exists
    refine ⟨⟨toF, invF, fun i ↦ (hR (toF i)).unique (hif (toF i)) (htf i),
      fun j ↦ (hL (invF j)).unique (htf (invF j)) (hif j)⟩, fun i ↦ ?_⟩
    by_contra hnr
    have h0 := hf.eq_zero_of_not_rel hnr
    dsimp at h0
    linarith [htf i]

private noncomputable def bfArrowVal {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) (u v : Bool ⊕ (α ⊕ β)) : ℝ := by
  classical
  exact if h : (bipartiteFlowDigraph R).Adj u v then g ⟨h⟩ else 0

private lemma sum_bfAdjHom {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) (u v : Bool ⊕ (α ⊕ β)) :
    (∑ e : (bipartiteFlowDigraph R).AdjHom u v, g e) = bfArrowVal g u v := by
  classical
  dsimp only [bfArrowVal]
  split_ifs with h
  · have : Unique ((bipartiteFlowDigraph R).AdjHom u v) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    exact Fintype.sum_unique _
  · have : IsEmpty ((bipartiteFlowDigraph R).AdjHom u v) := ⟨fun e ↦ h e.down⟩
    exact Fintype.sum_empty _

private lemma excessAt_bfSource [Fintype α] [Fintype β] {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) :
    excessAt g bfSource = -(∑ i : α, g ⟨bipartiteFlowDigraph_adj_source_person R i⟩) := by
  rw [excessAt_def]
  have hin : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom w bfSource, g e = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    rcases w with (_ | _) | (_ | _) <;> exact absurd e.down (by simp [bipartiteFlowDigraph,
      bipartiteFlowAdj])
  have hout : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom bfSource w, g e =
      ∑ i : α, g ⟨bipartiteFlowDigraph_adj_source_person R i⟩ := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h0 : ∑ e : (bipartiteFlowDigraph R).AdjHom bfSource (Sum.inl true), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have h1 : ∑ e : (bipartiteFlowDigraph R).AdjHom bfSource (Sum.inl false), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have h2 : ∑ j : β, ∑ e : (bipartiteFlowDigraph R).AdjHom bfSource (bfObject j), g e = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun e _ ↦
        absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [h0, h1, h2, add_zero, zero_add]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    rw [sum_bfAdjHom]; simp [bfArrowVal, bipartiteFlowDigraph_adj_source_person]
  rw [hin, hout, zero_sub]

private lemma excessAt_bfSink [Fintype α] [Fintype β] {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) :
    excessAt g bfSink = ∑ j : β, g ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ := by
  rw [excessAt_def]
  have hout : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom bfSink w, g e = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    rcases w with (_ | _) | (_ | _) <;> exact absurd e.down (by simp [bipartiteFlowDigraph,
      bipartiteFlowAdj])
  have hin : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom w bfSink, g e =
      ∑ j : β, g ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h0 : ∑ e : (bipartiteFlowDigraph R).AdjHom (Sum.inl true) bfSink, g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have h1 : ∑ e : (bipartiteFlowDigraph R).AdjHom (Sum.inl false) bfSink, g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have h2 : ∑ i : α, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) bfSink, g e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e _ ↦
        absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [h0, h1, h2, add_zero, zero_add]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    rw [sum_bfAdjHom]; simp [bfArrowVal, bipartiteFlowDigraph_adj_object_sink]
  rw [hin, hout, sub_zero]

private lemma excessAt_bfPerson [Fintype α] [Fintype β] {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) (i : α) :
    excessAt g (bfPerson i) =
      g ⟨bipartiteFlowDigraph_adj_source_person R i⟩ -
        ∑ j : β, bfArrowVal g (bfPerson i) (bfObject j) := by
  classical
  rw [excessAt_def]
  have hin : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom w (bfPerson i), g e =
      g ⟨bipartiteFlowDigraph_adj_source_person R i⟩ := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have ht : ∑ e : (bipartiteFlowDigraph R).AdjHom (Sum.inl true) (bfPerson i), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hl : ∑ i' : α, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i') (bfPerson i), g e =
        0 := Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hr : ∑ j : β, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j) (bfPerson i), g e =
        0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [ht, hl, hr, add_zero, zero_add]
    rw [sum_bfAdjHom]; simp [bfArrowVal, bipartiteFlowDigraph_adj_source_person]
  have hout : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) w, g e =
      ∑ j : β, bfArrowVal g (bfPerson i) (bfObject j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have ht : ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) (Sum.inl true), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hf : ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) (Sum.inl false), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hl : ∑ i' : α, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) (bfPerson i'), g e =
        0 := Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [ht, hf, hl, add_zero, zero_add]
    exact Fintype.sum_congr _ _ fun j ↦ sum_bfAdjHom g (bfPerson i) (bfObject j)
  rw [hin, hout]

private lemma excessAt_bfObject [Fintype α] [Fintype β] {R : α → β → Prop}
    (g : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) (j : β) :
    excessAt g (bfObject j) =
      (∑ i : α, bfArrowVal g (bfPerson i) (bfObject j)) -
        g ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ := by
  classical
  rw [excessAt_def]
  have hin : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom w (bfObject j), g e =
      ∑ i : α, bfArrowVal g (bfPerson i) (bfObject j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have ht : ∑ e : (bipartiteFlowDigraph R).AdjHom (Sum.inl true) (bfObject j), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hf : ∑ e : (bipartiteFlowDigraph R).AdjHom (Sum.inl false) (bfObject j), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hr : ∑ j' : β, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j') (bfObject j), g e =
        0 := Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [ht, hf, hr, add_zero, zero_add]
    exact Fintype.sum_congr _ _ fun i ↦ sum_bfAdjHom g (bfPerson i) (bfObject j)
  have hout : ∑ w, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j) w, g e =
      g ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have hf : ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j) (Sum.inl false), g e = 0 :=
      Finset.sum_eq_zero fun e _ ↦ absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hl : ∑ i : α, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j) (bfPerson i), g e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e _ ↦
        absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    have hr : ∑ j' : β, ∑ e : (bipartiteFlowDigraph R).AdjHom (bfObject j) (bfObject j'), g e =
        0 := Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (by simp [bipartiteFlowDigraph, bipartiteFlowAdj])
    simp only [hf, hl, hr, add_zero]
    rw [sum_bfAdjHom]; simp [bfArrowVal, bipartiteFlowDigraph_adj_object_sink]
  rw [hin, hout]

private noncomputable def matchingAssign (R : α → β → Prop) (m : α ≃ β) :
    Assignment (bipartiteFlowDigraph R).AdjHom ℝ := by
  classical
  exact fun u v _ ↦
    match u, v with
    | .inl false, .inr (.inl _) => 1
    | .inr (.inl i), .inr (.inr j) => if j = m i then 1 else 0
    | .inr (.inr _), .inl true => 1
    | _, _ => 0

private lemma matchingAssign_source_person (R : α → β → Prop) (m : α ≃ β) (i : α) :
    matchingAssign R m ⟨bipartiteFlowDigraph_adj_source_person R i⟩ = 1 := by
  unfold matchingAssign; rfl

private lemma matchingAssign_person_object (R : α → β → Prop) (m : α ≃ β) (i : α) (j : β)
    (e : (bipartiteFlowDigraph R).AdjHom (bfPerson i) (bfObject j)) :
    matchingAssign R m e = @ite ℝ (j = m i) (Classical.propDecidable _) 1 0 := by
  unfold matchingAssign; rfl

private lemma matchingAssign_object_sink (R : α → β → Prop) (m : α ≃ β) (j : β) :
    matchingAssign R m ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ = 1 := by
  unfold matchingAssign; rfl

private lemma matchingAssign_mem_zmultiples (R : α → β → Prop) (m : α ≃ β)
    {u v : Bool ⊕ (α ⊕ β)} (e : (bipartiteFlowDigraph R).AdjHom u v) :
    matchingAssign R m e ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  unfold matchingAssign
  rcases u with (_ | _) | (_ | _) <;> rcases v with (_ | _) | (_ | _) <;>
    first
    | exact zero_mem _
    | exact AddSubgroup.mem_zmultiples 1
    | (dsimp only; split_ifs <;> [exact AddSubgroup.mem_zmultiples 1; exact zero_mem _])

private lemma matchingAssign_nonneg_le_one (R : α → β → Prop) (m : α ≃ β)
    {u v : Bool ⊕ (α ⊕ β)} (e : (bipartiteFlowDigraph R).AdjHom u v) :
    0 ≤ matchingAssign R m e ∧ matchingAssign R m e ≤ 1 := by
  unfold matchingAssign
  rcases u with (_ | _) | (_ | _) <;> rcases v with (_ | _) | (_ | _) <;>
    first
    | exact ⟨le_rfl, zero_le_one⟩
    | exact ⟨zero_le_one, le_rfl⟩
    | (dsimp only; split_ifs <;> norm_num)

/-- Constructs the integral fixed flow of value `Fintype.card α` on `bipartiteFlowDigraph R`
corresponding to a perfect matching `m : α ≃ β`. -/
noncomputable def matchingToFlow [Fintype α] [Fintype β] {R : α → β → Prop}
    (_hcard : Fintype.card α = Fintype.card β) {m : α ≃ β}
    (hm : BipartiteAssignment.IsPerfectMatching R m) :
    Flow (bipartiteFlowCap R) bfSource bfSink := by
  classical
  let g := matchingAssign R m
  have hmem : g ∈ Set.Icc (0 : Assignment (bipartiteFlowDigraph R).AdjHom ℝ) (bipartiteFlowCap R) :=
    ⟨fun _ _ e ↦ (matchingAssign_nonneg_le_one R m e).1,
     fun _ _ e ↦ by rw [bipartiteFlowCap_apply]; exact (matchingAssign_nonneg_le_one R m e).2⟩
  have hcons : ∀ v, v ≠ bfSource → v ≠ bfSink → excessAt g v = 0 := fun v hvs hvt ↦ by
    rcases v with (bv | (i | j))
    · cases bv <;> [exact absurd rfl hvs; exact absurd rfl hvt]
    · rw [excessAt_bfPerson]
      have hsum : (∑ j : β, bfArrowVal g (bfPerson i) (bfObject j)) = 1 := by
        have : ∀ j : β, bfArrowVal g (bfPerson i) (bfObject j) = if j = m i then 1 else 0 :=
          fun j ↦ by
            dsimp only [bfArrowVal]
            by_cases hadj : (bipartiteFlowDigraph R).Adj (bfPerson i) (bfObject j)
            · simp only [hadj, ↓reduceDIte]
              simpa [g] using matchingAssign_person_object R m i j ⟨hadj⟩
            · simp only [hadj, ↓reduceDIte]
              by_cases hjm : j = m i
              · exact absurd (hjm ▸ hm i) hadj
              · simp [hjm]
        simp [this]
      rw [hsum]; dsimp only [g]; rw [matchingAssign_source_person]; ring
    · rw [excessAt_bfObject]
      have hsum : (∑ i : α, bfArrowVal g (bfPerson i) (bfObject j)) = 1 := by
        have : ∀ i : α, bfArrowVal g (bfPerson i) (bfObject j) =
            if i = m.symm j then 1 else 0 := fun i ↦ by
          dsimp only [bfArrowVal]
          by_cases hadj : (bipartiteFlowDigraph R).Adj (bfPerson i) (bfObject j)
          · simp only [hadj, ↓reduceDIte]
            simpa [g, eq_comm (a := j), Equiv.eq_symm_apply] using
              matchingAssign_person_object R m i j ⟨hadj⟩
          · simp only [hadj, ↓reduceDIte]
            by_cases him : i = m.symm j
            · subst him; exact absurd (by simpa using hm (m.symm j)) hadj
            · simp [him]
        simp [this]
      rw [hsum]; dsimp only [g]; rw [matchingAssign_object_sink]; ring
  have hsink : 0 ≤ excessAt g bfSink := by
    rw [excessAt_bfSink]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    dsimp only [g]; rw [matchingAssign_object_sink]; exact zero_le_one
  exact ⟨⟨g, hmem, hcons⟩, hsink⟩

private lemma matchingToFlow_toFun [Fintype α] [Fintype β] {R : α → β → Prop}
    (hcard : Fintype.card α = Fintype.card β) {m : α ≃ β}
    (hm : BipartiteAssignment.IsPerfectMatching R m) :
    (matchingToFlow hcard hm).toFun = matchingAssign R m := by
  unfold matchingToFlow; rfl

theorem matchingToFlow_isFixedFlow [Fintype α] [Fintype β] {R : α → β → Prop}
    (hcard : Fintype.card α = Fintype.card β) {m : α ≃ β}
    (hm : BipartiteAssignment.IsPerfectMatching R m) :
    IsFixedFlow (bipartiteFlowCap R) bfSource bfSink (Fintype.card α)
      (matchingToFlow hcard hm) := by
  rw [isFixedFlow_iff, BoundedFlow.val_def, excessAt_bfSink, matchingToFlow_toFun]
  simp [matchingAssign_object_sink, hcard]

theorem matchingToFlow_mem_zmultiples [Fintype α] [Fintype β] {R : α → β → Prop}
    (hcard : Fintype.card α = Fintype.card β) {m : α ≃ β}
    (hm : BipartiteAssignment.IsPerfectMatching R m) :
    ∀ ⦃u v : Bool ⊕ (α ⊕ β)⦄ (e : (bipartiteFlowDigraph R).AdjHom u v),
      (matchingToFlow hcard hm).toFun e ∈ AddSubgroup.zmultiples (1 : ℝ) := fun _ _ e ↦ by
  rw [matchingToFlow_toFun]; exact matchingAssign_mem_zmultiples R m e

/-- **Section 5.1 Equivalence of `n × n` Matching and Unit-Capacity Fixed Flow (L728-733)**:
for `Fintype.card α = Fintype.card β`, existence of a perfect matching for `R : α → β → Prop` is
equivalent to an integral fixed flow of value `card α`. -/
theorem bipartiteFlow_fixedFlow_iff_isPerfectMatching [Fintype α] [Fintype β] {R : α → β → Prop}
    (hcard : Fintype.card α = Fintype.card β) :
    (∃ f : Flow (bipartiteFlowCap R) bfSource bfSink,
        IsFixedFlow (bipartiteFlowCap R) bfSource bfSink (Fintype.card α) f ∧
        (∀ ⦃u v⦄ (e : (bipartiteFlowDigraph R).AdjHom u v),
          f.toFun e ∈ AddSubgroup.zmultiples (1 : ℝ))) ↔
      ∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m := by
  constructor
  · rintro ⟨f, hval, hf_int⟩
    have hsat_s : ∀ i : α, f.toFun ⟨bipartiteFlowDigraph_adj_source_person R i⟩ = 1 := by
      have hsum : ∑ i : α, f.toFun ⟨bipartiteFlowDigraph_adj_source_person R i⟩ =
          (Fintype.card α : ℝ) := by
        have hs := f.toBoundedFlow.excessAt_source
        rw [excessAt_bfSource, (isFixedFlow_iff _ _ _ _ _).mp hval] at hs
        linarith
      intro i
      by_contra hne
      have hle_i : f.toFun ⟨bipartiteFlowDigraph_adj_source_person R i⟩ < 1 :=
        lt_of_le_of_ne (by simpa using f.toBoundedFlow.le_upper _) hne
      have hsum_lt : ∑ i' : α, f.toFun ⟨bipartiteFlowDigraph_adj_source_person R i'⟩ <
          ∑ _i' : α, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i' _ ↦ by simpa using f.toBoundedFlow.le_upper _)
          ⟨i, Finset.mem_univ _, hle_i⟩
      simp at hsum_lt; linarith
    have hsat_t : ∀ j : β, f.toFun ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ = 1 := by
      have hsum : ∑ j : β, f.toFun ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ =
          (Fintype.card β : ℝ) := by
        have ht := f.toBoundedFlow.val_def
        rw [excessAt_bfSink, (isFixedFlow_iff _ _ _ _ _).mp hval, hcard] at ht
        exact ht.symm
      intro j
      by_contra hne
      have hle_j : f.toFun ⟨bipartiteFlowDigraph_adj_object_sink R j⟩ < 1 :=
        lt_of_le_of_ne (by simpa using f.toBoundedFlow.le_upper _) hne
      have hsum_lt : ∑ j' : β, f.toFun ⟨bipartiteFlowDigraph_adj_object_sink R j'⟩ <
          ∑ _j' : β, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j' _ ↦ by simpa using f.toBoundedFlow.le_upper _)
          ⟨j, Finset.mem_univ _, hle_j⟩
      simp at hsum_lt; linarith
    let c : α → β → ℝ := fun i j ↦ bfArrowVal f.toFun (bfPerson i) (bfObject j)
    have hc_coup : IsEdgeSupportedCoupling R (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) c := by
      refine ⟨fun i j ↦ ?_, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [c, bfArrowVal]; split_ifs with h
        · exact f.nonneg ⟨h⟩
        · exact le_rfl
      · dsimp only [c, bfArrowVal]; split_ifs with h
        · exact absurd h hnr
        · rfl
      · have hc := f.conserve (bfPerson i) (by simp) (by simp)
        rw [excessAt_bfPerson, hsat_s i, sub_eq_zero] at hc
        exact hc.symm
      · have hc := f.conserve (bfObject j) (by simp) (by simp)
        rw [excessAt_bfObject, hsat_t j, sub_eq_zero] at hc
        exact hc
    have hc_int : ∀ i j, c i j ∈ AddSubgroup.zmultiples (1 : ℝ) := fun i j ↦ by
      dsimp only [c, bfArrowVal]; split_ifs with h
      · exact hf_int ⟨h⟩
      · exact zero_mem _
    exact (bipartite_isPerfectMatching_iff_coupling R).mpr ⟨c, hc_coup, hc_int⟩
  · rintro ⟨m, hm⟩
    exact ⟨matchingToFlow hcard hm, matchingToFlow_isFixedFlow hcard hm,
      matchingToFlow_mem_zmultiples hcard hm⟩

/-- **Section 5.1 Unweighted Matching `n`-Phase APC Theorem (L732-733)**:
starting from `Flow.zero` and arbitrary initial prices `p₀`, the bipartite matching fixed-flow
algorithm performs `n = Fintype.card α` sequential APC path constructions on `reducedDigraph`
with price reuse across phases, either yielding `n` unit-augmented flows `f₀, f₁, ..., fₙ`
(`fₖ.val = k`) culminating in a perfect matching `m : α ≃ β` or certifying infeasibility via
a divergent APC run on `reducedDigraph` (saturated `s`-`t` min-cut). -/
theorem bipartiteFlow_apc_n_phases [Fintype α] [Fintype β] {R : α → β → Prop}
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) {ε : ℝ} (hε : 0 < ε)
    (p₀ : Bool ⊕ (α ⊕ β) → ℝ) :
    (∃ (fs : Fin (Fintype.card α + 1) → Flow (bipartiteFlowCap R) bfSource bfSink)
       (ps : Fin (Fintype.card α + 1) → Bool ⊕ (α ⊕ β) → ℝ)
       (m : α ≃ β),
      fs 0 = Flow.zero (bipartiteFlowCap_nonneg R) ∧ ps 0 = p₀ ∧
      (∀ i : Fin (Fintype.card α + 1), (fs i).val = i.1) ∧
      (∀ i : Fin (Fintype.card α), ∃ (step : ℕ)
          (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) (fs i.castSucc))
            bfSource)
          (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
          (hP_nd : P.arrows.Nodup)
          (hle : ∀ a ∈ P.arrows,
            1 ≤ residualCapacity 0 (bipartiteFlowCap R) (fs i.castSucc).toFun a.2.2),
        IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) (fs i.castSucc)) ε bfSource bfSink
          (ps i.castSucc) seq ∧
        (seq step).term = bfSink ∧ (seq step).walk.IsPath ∧
        (∀ v, (ps i.castSucc v : WithTop ℝ) ≤ (seq step).price v) ∧
        (∀ v, ps i.castSucc v ≤ ps i.succ v) ∧
        (∀ v, (seq step).price v ≠ ⊤ →
          (seq step).price v = (ps i.succ v : WithTop ℝ)) ∧
        fs i.succ = (fs i.castSucc).augmentWalk P hP_nd zero_le_one hle) ∧
      BipartiteAssignment.IsPerfectMatching R m) ∨
    (∃ (f : Flow (bipartiteFlowCap R) bfSource bfSink) (S : Finset (Bool ⊕ (α ⊕ β)))
       (p : Bool ⊕ (α ⊕ β) → ℝ)
       (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) f) bfSource),
      IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) f) ε bfSource bfSink p seq ∧
      (∀ v, p₀ v ≤ p v) ∧
      (∀ m, (seq m).term ≠ bfSink) ∧ bfSource ∈ divergentNodes seq ∧
      bfSink ∉ divergentNodes seq ∧
      bfSource ∈ S ∧ bfSink ∉ S ∧ f.val = arrowSum (bipartiteFlowCap R) S Sᶜ ∧
      arrowSum (bipartiteFlowCap R) S Sᶜ < Fintype.card α ∧
      ¬ ∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m) := by
  classical
  have hst : (bfSource (α := α) (β := β)) ≠ bfSink := fun h ↦ by cases h
  have hstep : ∀ (f : Flow (bipartiteFlowCap R) bfSource bfSink) (p : Bool ⊕ (α ⊕ β) → ℝ)
      {k : ℕ} (hk : k < Fintype.card α) (hf_val : f.val = k)
      (hf_int : ∀ ⦃u v⦄ (e : (bipartiteFlowDigraph R).AdjHom u v),
        f.toFun e ∈ AddSubgroup.zmultiples (1 : ℝ)),
      (∃ (step : ℕ) (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) f) bfSource)
         (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
         (hP_nd : P.arrows.Nodup)
         (hle : ∀ a ∈ P.arrows,
           1 ≤ residualCapacity 0 (bipartiteFlowCap R) f.toFun a.2.2)
         (p' : Bool ⊕ (α ⊕ β) → ℝ),
        IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) f) ε bfSource bfSink p seq ∧
        (seq step).term = bfSink ∧ (seq step).walk.IsPath ∧
        (∀ v, (p v : WithTop ℝ) ≤ (seq step).price v) ∧
        (∀ v, p v ≤ p' v) ∧
        (∀ v, (seq step).price v ≠ ⊤ → (seq step).price v = (p' v : WithTop ℝ)) ∧
        (f.augmentWalk P hP_nd zero_le_one hle).val = (k + 1 : ℕ) ∧
        (∀ ⦃u v⦄ (e : (bipartiteFlowDigraph R).AdjHom u v),
          (f.augmentWalk P hP_nd zero_le_one hle).toFun e ∈ AddSubgroup.zmultiples (1 : ℝ))) ∨
      (∃ (S : Finset (Bool ⊕ (α ⊕ β)))
         (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) f) bfSource),
        IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) f) ε bfSource bfSink p seq ∧
        (∀ m, (seq m).term ≠ bfSink) ∧ bfSource ∈ divergentNodes seq ∧
        bfSink ∉ divergentNodes seq ∧
        bfSource ∈ S ∧ bfSink ∉ S ∧ f.val = arrowSum (bipartiteFlowCap R) S Sᶜ ∧
        arrowSum (bipartiteFlowCap R) S Sᶜ < Fintype.card α ∧
        ¬ ∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m) := by
    intro f p k hk hf_val hf_int
    obtain ⟨seq, hrun0⟩ := exists_isAWPCRun (D := reducedDigraph (bipartiteFlowCap R) f)
      (fun _ _ ↦ 0) ε bfSource bfSink p
    have hrun : IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) f) ε bfSource bfSink p seq :=
      (isAPCRun_iff _ _ _ _ _).mpr hrun0
    have hlt_n : f.val < (Fintype.card α : ℝ) := by rw [hf_val]; exact_mod_cast hk
    by_cases hreach : PositiveReachable (residualCapacity 0 (bipartiteFlowCap R) f.toFun)
        bfSource bfSink
    · left
      obtain ⟨step, hm⟩ := apc_terminates (reducedDigraph_isLoopless (bipartiteFlowCap R) f)
        hε hrun ((positiveReachable_iff_nonempty_reducedWalk (bipartiteFlowCap R) f).mp hreach)
      have hinv := (awpcInvariant_iff _ _).mp
        (hrun0.invariant (reducedDigraph_isLoopless _ f) (nonnegCycleWeights_zero _) hε.le step)
      have hres1 : ∀ {u v : Bool ⊕ (α ⊕ β)} (a : ResidualHom (bipartiteFlowDigraph R).AdjHom u v),
          0 < residualCapacity 0 (bipartiteFlowCap R) f.toFun a →
          1 ≤ residualCapacity 0 (bipartiteFlowCap R) f.toFun a := fun a ha ↦ by
        have hcap : ∀ ⦃x y : Bool ⊕ (α ⊕ β)⦄ (e : (bipartiteFlowDigraph R).AdjHom x y),
            bipartiteFlowCap R e ∈ AddSubgroup.zmultiples (1 : ℝ) := fun _ _ e ↦ by
          rw [bipartiteFlowCap_apply]; exact AddSubgroup.mem_zmultiples 1
        have hmem := residualCapacity_mem (AddSubgroup.zmultiples (1 : ℝ))
          (fun _ _ _ ↦ zero_mem _) hcap hf_int a
        obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
        rw [zsmul_eq_mul, mul_one] at hz
        have hz_pos : (0 : ℤ) < z := by exact_mod_cast hz.symm ▸ ha
        have hz1 : (1 : ℤ) ≤ z := by omega
        calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
          _ ≤ (z : ℝ) := by exact_mod_cast hz1
          _ = residualCapacity 0 (bipartiteFlowCap R) f.toFun a := hz
      have hwalk : ∀ {u} (w : ArrowWalk (reducedDigraph (bipartiteFlowCap R) f).AdjHom bfSource u),
          u = bfSink → w.IsPath →
          ∃ (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
            (hP_nd : P.arrows.Nodup)
            (hle : ∀ a ∈ P.arrows,
              1 ≤ residualCapacity 0 (bipartiteFlowCap R) f.toFun a.2.2),
            (f.augmentWalk P hP_nd zero_le_one hle).val = (k + 1 : ℕ) ∧
            (∀ ⦃x y⦄ (e : (bipartiteFlowDigraph R).AdjHom x y),
              (f.augmentWalk P hP_nd zero_le_one hle).toFun e ∈
                AddSubgroup.zmultiples (1 : ℝ)) := by
        rintro _ w rfl hw_path
        let P := liftReducedWalk (bipartiteFlowCap R) f w
        have hP_nd := (liftReducedWalk_isPath (bipartiteFlowCap R) f hw_path).nodup_arrows
        have hle : ∀ a ∈ P.arrows, 1 ≤ residualCapacity 0 (bipartiteFlowCap R) f.toFun a.2.2 :=
          fun a ha ↦ hres1 a.2.2 (liftReducedWalk_pos (bipartiteFlowCap R) f w a ha)
        refine ⟨P, hP_nd, hle, ?_,
          fun _ _ e ↦ f.augmentWalk_mem hf_int (AddSubgroup.mem_zmultiples 1) e⟩
        rw [f.val_augmentWalk hst, hf_val]; push_cast; ring
      obtain ⟨P, hP_nd, hle, hval', hint'⟩ := hwalk (seq step).walk hm hinv.2.1
      let p' : Bool ⊕ (α ⊕ β) → ℝ := fun v ↦ WithTop.untopD (p v) ((seq step).price v)
      have hmono : ∀ v, (p v : WithTop ℝ) ≤ (seq step).price v := fun v ↦ by
        have h0 : (seq 0).price v = (p v : WithTop ℝ) := by
          rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun0).1, AuctionIterate.init_price]
        exact h0 ▸ hrun0.price_mono_of_le (reducedDigraph_isLoopless _ f)
          (nonnegCycleWeights_zero _) hε.le (Nat.zero_le step) v
      have hp' : ∀ v, p v ≤ p' v := fun v ↦ by
        dsimp only [p']; cases hpx : (seq step).price v with
        | top => simp
        | coe b =>
          have hb := hmono v; rw [hpx, WithTop.coe_le_coe] at hb; simpa using hb
      have hfin : ∀ v, (seq step).price v ≠ ⊤ → (seq step).price v = (p' v : WithTop ℝ) :=
        fun v hv ↦ by
          obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hv
          dsimp only [p']; rw [← hb]; rfl
      exact ⟨step, seq, P, hP_nd, hle, p', hrun, hm, hinv.2.1, hmono, hp', hfin, hval', hint'⟩
    · right
      rcases fixedFlow_apc_step_dichotomy hst f hlt_n hε p hrun with
        ⟨_, P, _, _, _, hP_pos, _⟩ | ⟨hnt, hsd, htd, S, hsS, htS, hval_cut, hlt_cut, hno⟩
      · exact absurd (positiveReachable_def.mpr ⟨P, hP_pos⟩) hreach
      · refine ⟨S, seq, hrun, hnt, hsd, htd, hsS, htS, hval_cut, hlt_cut, fun ⟨m, hm⟩ ↦ ?_⟩
        exact hno (matchingToFlow hcard hm) (matchingToFlow_isFixedFlow hcard hm)
  have hbuild : ∀ k ≤ Fintype.card α,
      (∃ (fs : Fin (k + 1) → Flow (bipartiteFlowCap R) bfSource bfSink)
         (ps : Fin (k + 1) → Bool ⊕ (α ⊕ β) → ℝ),
        fs 0 = Flow.zero (bipartiteFlowCap_nonneg R) ∧ ps 0 = p₀ ∧
        (∀ i : Fin (k + 1), (fs i).val = i.1) ∧
        (∀ i : Fin (k + 1), ∀ ⦃u v⦄ (e : (bipartiteFlowDigraph R).AdjHom u v),
          (fs i).toFun e ∈ AddSubgroup.zmultiples (1 : ℝ)) ∧
        (∀ i : Fin (k + 1), ∀ v, p₀ v ≤ ps i v) ∧
        (∀ i : Fin k, ∃ (step : ℕ)
            (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) (fs i.castSucc))
              bfSource)
            (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
            (hP_nd : P.arrows.Nodup)
            (hle : ∀ a ∈ P.arrows,
              1 ≤ residualCapacity 0 (bipartiteFlowCap R) (fs i.castSucc).toFun a.2.2),
          IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) (fs i.castSucc)) ε bfSource bfSink
            (ps i.castSucc) seq ∧
          (seq step).term = bfSink ∧ (seq step).walk.IsPath ∧
          (∀ v, (ps i.castSucc v : WithTop ℝ) ≤ (seq step).price v) ∧
          (∀ v, ps i.castSucc v ≤ ps i.succ v) ∧
          (∀ v, (seq step).price v ≠ ⊤ →
            (seq step).price v = (ps i.succ v : WithTop ℝ)) ∧
          fs i.succ = (fs i.castSucc).augmentWalk P hP_nd zero_le_one hle)) ∨
      (∃ (f : Flow (bipartiteFlowCap R) bfSource bfSink) (S : Finset (Bool ⊕ (α ⊕ β)))
         (p : Bool ⊕ (α ⊕ β) → ℝ)
         (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R) f) bfSource),
        IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) f) ε bfSource bfSink p seq ∧
        (∀ v, p₀ v ≤ p v) ∧
        (∀ m, (seq m).term ≠ bfSink) ∧ bfSource ∈ divergentNodes seq ∧
        bfSink ∉ divergentNodes seq ∧
        bfSource ∈ S ∧ bfSink ∉ S ∧ f.val = arrowSum (bipartiteFlowCap R) S Sᶜ ∧
        arrowSum (bipartiteFlowCap R) S Sᶜ < Fintype.card α ∧
        ¬ ∃ m : α ≃ β, BipartiteAssignment.IsPerfectMatching R m) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      refine ⟨fun _ ↦ Flow.zero (bipartiteFlowCap_nonneg R), fun _ ↦ p₀, rfl, rfl,
        fun i ↦ by simp [Fin.eq_zero i, Flow.val_zero],
        fun _ _ _ _ ↦ by rw [Flow.zero_toFun]; exact zero_mem _,
        fun _ _ ↦ le_rfl, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨fs, ps, hf0, hp0, hvals, hints, hmonos, htrans⟩ | hdiv
      · let fLast := fs (Fin.last k)
        let pLast := ps (Fin.last k)
        rcases hstep fLast pLast hk (hvals (Fin.last k)) (hints (Fin.last k)) with
          ⟨step, seq, P, hP_nd, hle, pNext, hrun, hm, hpath, hsc, hp_le, hfin, hval', hint'⟩ |
          ⟨S, seq, hrun, hnt, hsd, htd, hsS, htS, hval_cut, hlt_cut, hno⟩
        · left
          let fNext := fLast.augmentWalk P hP_nd zero_le_one hle
          let fs' : Fin (k + 2) → Flow (bipartiteFlowCap R) bfSource bfSink := Fin.snoc fs fNext
          let ps' : Fin (k + 2) → Bool ⊕ (α ⊕ β) → ℝ := Fin.snoc ps pNext
          refine ⟨fs', ps', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [fs', Fin.snoc_castSucc] using hf0
          · simpa [ps', Fin.snoc_castSucc] using hp0
          · intro i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [fs', fNext, hval']
            · simpa [fs'] using hvals j
          · intro i u v e
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [fs', fNext] using hint' e
            · simpa [fs'] using hints j e
          · intro i v
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [ps'] using (hmonos (Fin.last k) v).trans (hp_le v)
            · simpa [ps'] using hmonos j v
          · intro i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · have hcs : fs' (Fin.last k).castSucc = fLast := by simp [fs', fLast]
              have hpcs : ps' (Fin.last k).castSucc = pLast := by simp [ps', pLast]
              have hsuc : fs' (Fin.last k).succ = fNext := by simp [fs']
              have hpsuc : ps' (Fin.last k).succ = pNext := by simp [ps']
              change ∃ (step : ℕ)
                  (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R)
                    (fs' (Fin.last k).castSucc)) bfSource)
                  (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
                  (hP_nd : P.arrows.Nodup)
                  (hle : ∀ a ∈ P.arrows,
                    1 ≤ residualCapacity 0 (bipartiteFlowCap R)
                      (fs' (Fin.last k).castSucc).toFun a.2.2),
                IsAPCRun (D := reducedDigraph (bipartiteFlowCap R) (fs' (Fin.last k).castSucc))
                  ε bfSource bfSink (ps' (Fin.last k).castSucc) seq ∧ _
              rw [hcs, hpcs, hsuc, hpsuc]
              exact ⟨step, seq, P, hP_nd, hle, hrun, hm, hpath, hsc, hp_le, hfin, rfl⟩
            · have hj_eq : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
              have h1 : fs' j.castSucc.castSucc = fs j.castSucc := by simp [fs']
              have h2 : ps' j.castSucc.castSucc = ps j.castSucc := by simp [ps']
              have h3 : fs' j.castSucc.succ = fs j.succ := by
                dsimp only [fs']; rw [hj_eq, Fin.snoc_castSucc]
              have h4 : ps' j.castSucc.succ = ps j.succ := by
                dsimp only [ps']; rw [hj_eq, Fin.snoc_castSucc]
              obtain ⟨stepj, seqj, Pj, hPj_nd, hlej, hrunj, hmj, hpathj, hscj, hp_lej, hfinj,
                  haugj⟩ := htrans j
              change ∃ (step : ℕ)
                  (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap R)
                    (fs' j.castSucc.castSucc)) bfSource)
                  (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph R).AdjHom) bfSource bfSink)
                  (hP_nd : P.arrows.Nodup)
                  (hle : ∀ a ∈ P.arrows,
                    1 ≤ residualCapacity 0 (bipartiteFlowCap R)
                      (fs' j.castSucc.castSucc).toFun a.2.2), _
              rw [h1, h2, h3, h4]
              exact ⟨stepj, seqj, Pj, hPj_nd, hlej, hrunj, hmj, hpathj, hscj, hp_lej, hfinj, haugj⟩
        · right
          exact ⟨fLast, S, pLast, seq, hrun, hmonos (Fin.last k),
            hnt, hsd, htd, hsS, htS, hval_cut, hlt_cut, hno⟩
      · exact Or.inr hdiv
  rcases hbuild (Fintype.card α) le_rfl with ⟨fs, ps, hf0, hp0, hvals, hints, _, htrans⟩ | hdiv
  · obtain ⟨m, hm⟩ := (bipartiteFlow_fixedFlow_iff_isPerfectMatching hcard).mp
      ⟨fs ⟨Fintype.card α, Nat.lt_succ_self _⟩,
        (isFixedFlow_iff _ _ _ _ _).mpr (by simpa using hvals ⟨Fintype.card α, Nat.lt_succ_self _⟩),
        hints ⟨Fintype.card α, Nat.lt_succ_self _⟩⟩
    exact Or.inl ⟨fs, ps, m, hf0, hp0, hvals, htrans, hm⟩
  · exact Or.inr hdiv

end GeneralMatching

end Papers.arxiv_2207_09588
