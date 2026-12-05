module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Foundations for $(n,k,t)$-Graphs and Extremal Variants

Foundational definitions and structural API for $(n,k,t)$-graphs and $(n,k,t,r)$-graphs from
Baumann and Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`), built
on Mathlib's `SimpleGraph`, `TauCeti`'s disjoint sum `⊕g`, and `PaperLib`'s
`SimpleGraph.IsClusterGraph` and `indepNum` APIs.

## Main declarations

- **Independence number and edge counting**: `indepNum_induce_le`, `indepNum_le_natCard`,
  `indepNum_le_card`, `indepNum_le_iff_indepSetFree`, `indepNum_le_iff_compl_cliqueFree`,
  `indepNum_deleteEdges_singleton_le`, `indepNum_deleteEdges_edge_le`,
  `indepNum_deleteIncidenceSet_le`, `card_edgeFinset_compl`, `card_edgeFinset_sum`.
- **`(n,k,t)`-graphs and extremal variants**: `IsNKTGraph`, `IsMinNKTGraph`, `IsNKTRGraph`,
  `IsMinNKTRGraph`, `IsMinNKTLeIndepGraph`, `IsInclusionMinimalNKTGraph`, together with
  `_def`/`_iff`, isomorphism-invariance, cross-type comparison, finite existence, monotonicity,
  and boundary lemmas (`isNKTGraph_iff_induce_not_cliqueFree`, `isNKTGraph_iff_compl_indepSetFree`,
  `isNKTGraph_two_iff_indepSetFree`, `isNKTGraph_two_iff_compl_cliqueFree`).

## Source correspondence

Corresponds to `main.tex` Sections 1, 3, and 4 (`main.tex` lines
152--156, 317--321, and 802).
-/

public section

open Finset

namespace Papers.arxiv_2210_08370

open SimpleGraph

/-! ### 1. Independence Number and Edge-Counting API -/

section IndepNumAndEdges

variable {V W : Type*}

/-- The independence number of an induced subgraph is at most that of the ambient finite graph. -/
theorem indepNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).indepNum ≤ G.indepNum :=
  indepNum_mono_embedding (Embedding.induce s)

/-- The independence number of a finite graph is at most `Nat.card V`. -/
theorem indepNum_le_natCard [Finite V] (G : SimpleGraph V) : G.indepNum ≤ Nat.card V := by
  rw [← cliqueNum_compl]; exact cliqueNum_le_natCard _

/-- The independence number of a `Fintype` graph is at most `Fintype.card V`. -/
theorem indepNum_le_card [Fintype V] (G : SimpleGraph V) : G.indepNum ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using indepNum_le_natCard G

/-- A finite graph has independence number at most `a` if and only if it is `(a + 1)`-independent
set free. -/
theorem indepNum_le_iff_indepSetFree [Finite V] (G : SimpleGraph V) (a : ℕ) :
    G.indepNum ≤ a ↔ G.IndepSetFree (a + 1) := by
  classical
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · have hle : a + 1 ≤ G.indepNum := ht.card_eq ▸ ht.isIndepSet.card_le_indepNum; lia
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    by_contra! hlt
    obtain ⟨t, hts, htc⟩ := s.exists_subset_card_eq (hs.card_eq ▸ hlt : a + 1 ≤ #s)
    exact h t ⟨hs.isIndepSet.mono hts, htc⟩

/-- A finite graph has independence number at most `a` if and only if its complement is
`(a + 1)`-clique-free. -/
theorem indepNum_le_iff_compl_cliqueFree [Finite V] (G : SimpleGraph V) (a : ℕ) :
    G.indepNum ≤ a ↔ Gᶜ.CliqueFree (a + 1) := by
  rw [indepNum_le_iff_indepSetFree, cliqueFree_compl]

/-- Deleting a single pair `{s(u, v)}` increases `indepNum` of a finite graph by at most `1`. -/
theorem indepNum_deleteEdges_singleton_le [Finite V] (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)}).indepNum ≤ G.indepNum + 1 := by
  classical
  obtain ⟨s, hs⟩ := (G.deleteEdges {s(u, v)}).exists_isNIndepSet_indepNum
  have hind : G.IsIndepSet (s.erase u) := by
    intro a ha b hb hab hadj
    obtain ⟨hau, has⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbu, hbs⟩ := Finset.mem_erase.mp hb
    have hnot : s(a, b) ∉ ({s(u, v)} : Set (Sym2 V)) := by
      intro hmem
      have hu : u ∈ s(a, b) := Set.mem_singleton_iff.mp hmem ▸ Sym2.mem_mk_left u v
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> contradiction
    exact hs.isIndepSet has hbs hab (deleteEdges_adj.mpr ⟨hadj, hnot⟩)
  have hle : #s ≤ #(s.erase u) + 1 := by
    by_cases hu : u ∈ s
    · rw [Finset.card_erase_add_one hu]
    · rw [Finset.erase_eq_of_notMem hu]; exact Nat.le_succ _
  calc (G.deleteEdges {s(u, v)}).indepNum = #s := hs.card_eq.symm
    _ ≤ #(s.erase u) + 1 := hle
    _ ≤ G.indepNum + 1 := Nat.add_le_add_right hind.card_le_indepNum 1

/-- Deleting a single edge `e : Sym2 V` increases `indepNum` of a finite graph by at most `1`. -/
theorem indepNum_deleteEdges_edge_le [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).indepNum ≤ G.indepNum + 1 := by
  induction e using Sym2.ind with
  | _ u v => exact indepNum_deleteEdges_singleton_le G u v

/-- Deleting all edges incident to `x` increases `indepNum` of a finite graph by at most `1`. -/
theorem indepNum_deleteIncidenceSet_le [Finite V] (G : SimpleGraph V) (x : V) :
    (G.deleteIncidenceSet x).indepNum ≤ G.indepNum + 1 := by
  classical
  obtain ⟨s, hs⟩ := (G.deleteIncidenceSet x).exists_isNIndepSet_indepNum
  have hind : G.IsIndepSet (s.erase x) := by
    intro a ha b hb hab hadj
    obtain ⟨hax, has⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbx, hbs⟩ := Finset.mem_erase.mp hb
    exact hs.isIndepSet has hbs hab (deleteIncidenceSet_adj.mpr ⟨hadj, hax, hbx⟩)
  have hle : #s ≤ #(s.erase x) + 1 := by
    by_cases hx : x ∈ s
    · rw [Finset.card_erase_add_one hx]
    · rw [Finset.erase_eq_of_notMem hx]; exact Nat.le_succ _
  calc (G.deleteIncidenceSet x).indepNum = #s := hs.card_eq.symm
    _ ≤ #(s.erase x) + 1 := hle
    _ ≤ G.indepNum + 1 := Nat.add_le_add_right hind.card_le_indepNum 1

/-- For any finite graph `G`, `#Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2`. -/
theorem card_edgeFinset_compl [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype Gᶜ.edgeSet] :
    #Gᶜ.edgeFinset + #G.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  let e : Gᶜ.edgeSet ⊕ G.edgeSet ≃ (⊤ : SimpleGraph V).edgeSet :=
    { toFun := fun
        | .inl x => ⟨x.1, edgeSet_mono le_top x.2⟩
        | .inr x => ⟨x.1, edgeSet_mono le_top x.2⟩
      invFun := fun x ↦ if h : x.1 ∈ G.edgeSet then .inr ⟨x.1, h⟩ else .inl ⟨x.1, by
        rcases x with ⟨ed, hed⟩
        induction ed using Sym2.ind with
        | _ u v => exact ⟨(top_adj u v).mp hed, fun hadj ↦ h hadj⟩⟩
      left_inv := fun
        | .inl x => by
          have hnot : x.1 ∉ G.edgeSet :=
            (Set.disjoint_left.mp (disjoint_edgeSet.mpr disjoint_compl_left)) x.2
          simp [hnot]
        | .inr x => by simp [x.2]
      right_inv := fun x ↦ by by_cases h : x.1 ∈ G.edgeSet <;> simp [h] }
  rw [edgeFinset_card, edgeFinset_card, ← Fintype.card_sum, Fintype.card_congr e,
    ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]

/-- For finite edge sets, `#(G ⊕g H).edgeFinset = #G.edgeFinset + #H.edgeFinset`. -/
theorem card_edgeFinset_sum {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype (G ⊕g H).edgeSet] [Fintype G.edgeSet] [Fintype H.edgeSet] :
    #(G ⊕g H).edgeFinset = #G.edgeFinset + #H.edgeFinset := by
  rw [edgeFinset_card, edgeFinset_card, edgeFinset_card,
    Fintype.card_congr edgeSetSumEquiv, Fintype.card_sum]

end IndepNumAndEdges

/-! ### 2. `(n,k,t)`-Graphs, `(n,k,t,r)`-Graphs, and Extremal Variants -/

section NKTGraphs

variable {V W : Type*}

/-- A graph `G` on `V` is an **`(n, k, t)`-graph** if `Fintype.card V = n` and every `k`-element
subset of vertices contains a `t`-clique of `G`. -/
def IsNKTGraph [Fintype V] (G : SimpleGraph V) (n k t : ℕ) : Prop :=
  Fintype.card V = n ∧ ∀ s : Finset V, s.card = k → ∃ c ⊆ s, G.IsNClique t c

/-- Definitional equality for `IsNKTGraph`. -/
theorem isNKTGraph_def [Fintype V] (G : SimpleGraph V) (n k t : ℕ) :
    IsNKTGraph G n k t =
      (Fintype.card V = n ∧ ∀ s : Finset V, s.card = k → ∃ c ⊆ s, G.IsNClique t c) := by rfl

/-- Logical characterization of `IsNKTGraph`. -/
theorem isNKTGraph_iff [Fintype V] {G : SimpleGraph V} {n k t : ℕ} :
    IsNKTGraph G n k t ↔
      Fintype.card V = n ∧ ∀ s : Finset V, s.card = k → ∃ c ⊆ s, G.IsNClique t c := by rfl

/-- A graph `G` is a **minimum `(n, k, t)`-graph** if it is an `(n, k, t)`-graph with the fewest
edges among all `(n, k, t)`-graphs on `V`. -/
def IsMinNKTGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k t : ℕ) : Prop :=
  IsNKTGraph G n k t ∧
    ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      IsNKTGraph G' n k t → #G.edgeFinset ≤ #G'.edgeFinset

/-- Definitional equality for `IsMinNKTGraph`. -/
theorem isMinNKTGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k t : ℕ) :
    IsMinNKTGraph G n k t =
      (IsNKTGraph G n k t ∧ ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        IsNKTGraph G' n k t → #G.edgeFinset ≤ #G'.edgeFinset) := by rfl

/-- Logical characterization of `IsMinNKTGraph`. -/
theorem isMinNKTGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k t : ℕ} :
    IsMinNKTGraph G n k t ↔
      IsNKTGraph G n k t ∧ ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        IsNKTGraph G' n k t → #G.edgeFinset ≤ #G'.edgeFinset := by rfl

/-- A graph `G` is an **`(n, k, t, r)`-graph** if it is an `(n, k, t)`-graph with `indepNum = r`.
-/
def IsNKTRGraph [Fintype V] (G : SimpleGraph V) (n k t r : ℕ) : Prop :=
  IsNKTGraph G n k t ∧ G.indepNum = r

/-- Definitional equality for `IsNKTRGraph`. -/
theorem isNKTRGraph_def [Fintype V] (G : SimpleGraph V) (n k t r : ℕ) :
    IsNKTRGraph G n k t r = (IsNKTGraph G n k t ∧ G.indepNum = r) := by rfl

/-- Logical characterization of `IsNKTRGraph`. -/
theorem isNKTRGraph_iff [Fintype V] {G : SimpleGraph V} {n k t r : ℕ} :
    IsNKTRGraph G n k t r ↔ IsNKTGraph G n k t ∧ G.indepNum = r := by rfl

/-- A graph `G` is a **minimum `(n, k, t, r)`-graph** if it is an `(n, k, t, r)`-graph with the
fewest edges among all `(n, k, t, r)`-graphs on `V`. -/
def IsMinNKTRGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k t r : ℕ) : Prop :=
  IsNKTRGraph G n k t r ∧
    ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      IsNKTRGraph G' n k t r → #G.edgeFinset ≤ #G'.edgeFinset

/-- Definitional equality for `IsMinNKTRGraph`. -/
theorem isMinNKTRGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k t r : ℕ) :
    IsMinNKTRGraph G n k t r =
      (IsNKTRGraph G n k t r ∧ ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        IsNKTRGraph G' n k t r → #G.edgeFinset ≤ #G'.edgeFinset) := by rfl

/-- Logical characterization of `IsMinNKTRGraph`. -/
theorem isMinNKTRGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k t r : ℕ} :
    IsMinNKTRGraph G n k t r ↔
      IsNKTRGraph G n k t r ∧ ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        IsNKTRGraph G' n k t r → #G.edgeFinset ≤ #G'.edgeFinset := by rfl

/-- A graph `G` is a **minimum `(n, k, t)`-graph with independence number at most `a`** if it
satisfies `IsNKTGraph G n k t` and `G.indepNum ≤ a` and minimizes `#G.edgeFinset`. -/
def IsMinNKTLeIndepGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k t a : ℕ) : Prop :=
  (IsNKTGraph G n k t ∧ G.indepNum ≤ a) ∧
    ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      IsNKTGraph G' n k t → G'.indepNum ≤ a → #G.edgeFinset ≤ #G'.edgeFinset

/-- Definitional equality for `IsMinNKTLeIndepGraph`. -/
theorem isMinNKTLeIndepGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k t a : ℕ) :
    IsMinNKTLeIndepGraph G n k t a =
      ((IsNKTGraph G n k t ∧ G.indepNum ≤ a) ∧
        ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
          IsNKTGraph G' n k t → G'.indepNum ≤ a → #G.edgeFinset ≤ #G'.edgeFinset) := by rfl

/-- Logical characterization of `IsMinNKTLeIndepGraph`. -/
theorem isMinNKTLeIndepGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k t a : ℕ} :
    IsMinNKTLeIndepGraph G n k t a ↔
      (IsNKTGraph G n k t ∧ G.indepNum ≤ a) ∧
        ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
          IsNKTGraph G' n k t → G'.indepNum ≤ a → #G.edgeFinset ≤ #G'.edgeFinset := by rfl

/-- A graph `G` is an **inclusion-minimal `(n, k, t)`-graph** if it is an `(n, k, t)`-graph and
removing any edge destroys the `(n, k, t)`-graph property. -/
def IsInclusionMinimalNKTGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k t : ℕ) : Prop :=
  IsNKTGraph G n k t ∧ ∀ e ∈ G.edgeFinset, ¬ (IsNKTGraph (G.deleteEdges {e})) n k t

/-- Definitional equality for `IsInclusionMinimalNKTGraph`. -/
theorem isInclusionMinimalNKTGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k t : ℕ) :
    IsInclusionMinimalNKTGraph G n k t =
      (IsNKTGraph G n k t ∧ ∀ e ∈ G.edgeFinset, ¬ (IsNKTGraph (G.deleteEdges {e})) n k t) := by rfl

/-- Logical characterization of `IsInclusionMinimalNKTGraph`. -/
theorem isInclusionMinimalNKTGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k t : ℕ} :
    IsInclusionMinimalNKTGraph G n k t ↔
      IsNKTGraph G n k t ∧ ∀ e ∈ G.edgeFinset, ¬ (IsNKTGraph (G.deleteEdges {e})) n k t := by rfl

section Projections

variable [Fintype V] {G : SimpleGraph V} {n k t r a : ℕ}

/-- An `(n, k, t)`-graph on `V` has `Fintype.card V = n`. -/
theorem IsNKTGraph.card_eq (h : IsNKTGraph G n k t) : Fintype.card V = n := by exact h.1

/-- Every minimum `(n, k, t)`-graph is an `(n, k, t)`-graph. -/
theorem IsMinNKTGraph.isNKTGraph [DecidableRel G.Adj] (h : IsMinNKTGraph G n k t) :
    IsNKTGraph G n k t := by exact h.1

/-- Every `(n, k, t, r)`-graph is an `(n, k, t)`-graph. -/
theorem IsNKTRGraph.isNKTGraph (h : IsNKTRGraph G n k t r) : IsNKTGraph G n k t := by exact h.1

/-- An `(n, k, t, r)`-graph has independence number `r`. -/
theorem IsNKTRGraph.indepNum_eq (h : IsNKTRGraph G n k t r) : G.indepNum = r := by exact h.2

/-- Every minimum `(n, k, t, r)`-graph is an `(n, k, t, r)`-graph. -/
theorem IsMinNKTRGraph.isNKTRGraph [DecidableRel G.Adj] (h : IsMinNKTRGraph G n k t r) :
    IsNKTRGraph G n k t r := by exact h.1

/-- Every minimum `(n, k, t)`-graph with independence number at most `a` is an `(n, k, t)`-graph. -/
theorem IsMinNKTLeIndepGraph.isNKTGraph [DecidableRel G.Adj]
    (h : IsMinNKTLeIndepGraph G n k t a) : IsNKTGraph G n k t := by exact h.1.1

/-- A minimum `(n, k, t)`-graph with independence number at most `a` satisfies `G.indepNum ≤ a`. -/
theorem IsMinNKTLeIndepGraph.indepNum_le [DecidableRel G.Adj]
    (h : IsMinNKTLeIndepGraph G n k t a) : G.indepNum ≤ a := by exact h.1.2

/-- Every inclusion-minimal `(n, k, t)`-graph is an `(n, k, t)`-graph. -/
theorem IsInclusionMinimalNKTGraph.isNKTGraph [DecidableRel G.Adj]
    (h : IsInclusionMinimalNKTGraph G n k t) : IsNKTGraph G n k t := by exact h.1

end Projections

section Equivalences

variable [Fintype V] {G : SimpleGraph V} {n k t : ℕ}

/-- `G` is an `(n, k, t)`-graph if and only if `Fintype.card V = n` and no `k`-vertex induced
subgraph of `G` is `t`-clique-free. -/
theorem isNKTGraph_iff_induce_not_cliqueFree :
    IsNKTGraph G n k t ↔
      Fintype.card V = n ∧ ∀ s : Finset V, s.card = k → ¬ (G.induce (s : Set V)).CliqueFree t := by
  classical
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨c, hcs, hc⟩ hcf
    refine hcf (c.subtype (· ∈ (s : Set V))) ?_
    rw [isNClique_induce_iff]
    convert hc
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hy'⟩ ↦ hy' ▸ hy, fun hx ↦ ⟨⟨x, hcs hx⟩, hx, rfl⟩⟩
  · rw [CliqueFree] at hnot
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot
    rw [isNClique_induce_iff] at hc
    exact ⟨c.map (.subtype _), fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩; exact y.2, hc⟩

/-- `G` is an `(n, k, t)`-graph if and only if `Fintype.card V = n` and no `k`-vertex induced
subgraph of `Gᶜ` is `t`-independent-set-free. -/
theorem isNKTGraph_iff_compl_indepSetFree :
    IsNKTGraph G n k t ↔
      Fintype.card V = n ∧
        ∀ s : Finset V, s.card = k → ¬ (Gᶜ.induce (s : Set V)).IndepSetFree t := by
  rw [isNKTGraph_iff_induce_not_cliqueFree]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [← compl_induce, indepSetFree_compl]

/-- `G` is an `(n, k, 2)`-graph if and only if `Fintype.card V = n` and `G` has no independent set
of size `k`. -/
theorem isNKTGraph_two_iff_indepSetFree :
    IsNKTGraph G n k 2 ↔ Fintype.card V = n ∧ G.IndepSetFree k := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h t ht ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨c, hct, hc⟩ := h t ht.card_eq
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hc.card_eq ▸ by decide : 1 < #c)
    exact ht.isIndepSet (hct hu) (hct hv) huv (hc.isClique hu hv huv)
  · have hnot : ¬ G.IsNIndepSet k s := h s
    have hnp : ¬ (s : Set V).Pairwise (fun v w ↦ ¬ G.Adj v w) := fun hp ↦ hnot ⟨hp, hs⟩
    simp only [Set.Pairwise, not_forall, not_not] at hnp
    obtain ⟨u, hu, v, hv, huv, hadj⟩ := hnp
    exact ⟨{u, v}, Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
      ⟨by simp [hadj], Finset.card_pair huv⟩⟩

/-- `G` is an `(n, k, 2)`-graph if and only if `Fintype.card V = n` and `Gᶜ` is `k`-clique-free.
-/
theorem isNKTGraph_two_iff_compl_cliqueFree :
    IsNKTGraph G n k 2 ↔ Fintype.card V = n ∧ Gᶜ.CliqueFree k := by
  rw [isNKTGraph_two_iff_indepSetFree, cliqueFree_compl]

end Equivalences

section IsoInvariance

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {n k t r a : ℕ}

private lemma isNKTGraph_of_iso (e : G ≃g H) (h : IsNKTGraph G n k t) : IsNKTGraph H n k t := by
  refine ⟨e.card_eq.symm.trans h.1, fun s hs ↦ ?_⟩
  let s' := s.map e.symm.toEquiv.toEmbedding
  obtain ⟨c, hcs', hc⟩ := h.2 s' (by simp [s', hs])
  refine ⟨c.map e.toEquiv.toEmbedding, fun x hx ↦ ?_, ⟨?_, by simp [hc.card_eq]⟩⟩
  · rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (hcs' ha) with ⟨b, hb, hba⟩
    simpa [← hba] using hb
  · rintro _ hx _ hy hne
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact e.map_adj_iff.mpr (hc.isClique ha hb (fun hab ↦ hne (congrArg e hab)))

/-- The `(n, k, t)`-graph property is invariant under graph isomorphisms. -/
theorem Iso.isNKTGraph_iff (e : G ≃g H) : IsNKTGraph G n k t ↔ IsNKTGraph H n k t :=
  ⟨isNKTGraph_of_iso e, isNKTGraph_of_iso e.symm⟩

private lemma isMinNKTGraph_of_iso [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (h : IsMinNKTGraph G n k t) : IsMinNKTGraph H n k t := by
  refine ⟨(Iso.isNKTGraph_iff e).mp h.1, fun H' _ hH' ↦ ?_⟩
  have iso' : H'.comap e ≃g H' := Iso.comap e.toEquiv H'
  rw [← e.card_edgeFinset_eq, ← iso'.card_edgeFinset_eq]
  exact h.2 ((Iso.isNKTGraph_iff iso').mpr hH')

/-- Being a minimum `(n, k, t)`-graph is invariant under graph isomorphisms. -/
theorem Iso.isMinNKTGraph_iff [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsMinNKTGraph G n k t ↔ IsMinNKTGraph H n k t :=
  ⟨isMinNKTGraph_of_iso e, isMinNKTGraph_of_iso e.symm⟩

/-- The `(n, k, t, r)`-graph property is invariant under graph isomorphisms. -/
theorem Iso.isNKTRGraph_iff (e : G ≃g H) : IsNKTRGraph G n k t r ↔ IsNKTRGraph H n k t r := by
  rw [Papers.arxiv_2210_08370.isNKTRGraph_iff, Papers.arxiv_2210_08370.isNKTRGraph_iff,
    Iso.isNKTGraph_iff e, indepNum_eq_of_iso e]

private lemma isMinNKTRGraph_of_iso [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (h : IsMinNKTRGraph G n k t r) : IsMinNKTRGraph H n k t r := by
  refine ⟨(Iso.isNKTRGraph_iff e).mp h.1, fun H' _ hH' ↦ ?_⟩
  have iso' : H'.comap e ≃g H' := Iso.comap e.toEquiv H'
  rw [← e.card_edgeFinset_eq, ← iso'.card_edgeFinset_eq]
  exact h.2 ((Iso.isNKTRGraph_iff iso').mpr hH')

/-- Being a minimum `(n, k, t, r)`-graph is invariant under graph isomorphisms. -/
theorem Iso.isMinNKTRGraph_iff [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsMinNKTRGraph G n k t r ↔ IsMinNKTRGraph H n k t r :=
  ⟨isMinNKTRGraph_of_iso e, isMinNKTRGraph_of_iso e.symm⟩

private lemma isMinNKTLeIndepGraph_of_iso [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (h : IsMinNKTLeIndepGraph G n k t a) : IsMinNKTLeIndepGraph H n k t a := by
  refine ⟨⟨(Iso.isNKTGraph_iff e).mp h.1.1, (indepNum_eq_of_iso e).symm.trans_le h.1.2⟩,
    fun H' _ hH' ha' ↦ ?_⟩
  have iso' : H'.comap e ≃g H' := Iso.comap e.toEquiv H'
  rw [← e.card_edgeFinset_eq, ← iso'.card_edgeFinset_eq]
  exact h.2 ((Iso.isNKTGraph_iff iso').mpr hH') ((indepNum_eq_of_iso iso').trans_le ha')

/-- Being a minimum `(n, k, t)`-graph with independence number at most `a` is invariant under
graph isomorphisms. -/
theorem Iso.isMinNKTLeIndepGraph_iff [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsMinNKTLeIndepGraph G n k t a ↔ IsMinNKTLeIndepGraph H n k t a :=
  ⟨isMinNKTLeIndepGraph_of_iso e, isMinNKTLeIndepGraph_of_iso e.symm⟩

private def isoDeleteEdgesSingleton (e : G ≃g H) (ed : Sym2 V) :
    G.deleteEdges {ed} ≃g H.deleteEdges {ed.map e} where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    change H.Adj (e u) (e v) ∧ s(e u, e v) ≠ ed.map e ↔ G.Adj u v ∧ s(u, v) ≠ ed
    rw [e.map_adj_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    change Sym2.map e s(u, v) = ed.map e ↔ s(u, v) = ed
    exact (Sym2.map.injective e.injective).eq_iff

private lemma isInclusionMinimalNKTGraph_of_iso [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (h : IsInclusionMinimalNKTGraph G n k t) :
    IsInclusionMinimalNKTGraph H n k t := by
  refine ⟨(Iso.isNKTGraph_iff e).mp h.1, fun ed hed hdel ↦ ?_⟩
  let ed₀ : Sym2 V := ed.map e.symm
  have hed₀ : ed₀ ∈ G.edgeFinset :=
    mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp hed))
  have heq : ed₀.map e = ed := by simp [ed₀, Sym2.map_map]
  have iso' : G.deleteEdges {ed₀} ≃g H.deleteEdges {ed} := heq ▸ isoDeleteEdgesSingleton e ed₀
  exact h.2 ed₀ hed₀ ((Iso.isNKTGraph_iff iso').mpr hdel)

/-- Being an inclusion-minimal `(n, k, t)`-graph is invariant under graph isomorphisms. -/
theorem Iso.isInclusionMinimalNKTGraph_iff [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsInclusionMinimalNKTGraph G n k t ↔ IsInclusionMinimalNKTGraph H n k t :=
  ⟨isInclusionMinimalNKTGraph_of_iso e, isInclusionMinimalNKTGraph_of_iso e.symm⟩

end IsoInvariance

section CrossTypeAndExistence

variable [Fintype V] [Fintype W]

/-- A minimum `(n, k, t)`-graph on `V` has at most as many edges as any `(n, k, t)`-graph on `W`.
-/
theorem IsMinNKTGraph.card_edgeFinset_le_of_isNKTGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {n k t : ℕ} (hG : IsMinNKTGraph G n k t)
    (hH : IsNKTGraph H n k t) : #G.edgeFinset ≤ #H.edgeFinset := by
  have iso : H.comap (Fintype.equivOfCardEq (hG.isNKTGraph.card_eq.trans hH.card_eq.symm)) ≃g H :=
    Iso.comap _ H
  rw [← iso.card_edgeFinset_eq]; exact hG.2 ((Iso.isNKTGraph_iff iso).mpr hH)

/-- A minimum `(n, k, t, r)`-graph on `V` has at most as many edges as any `(n, k, t, r)`-graph on
`W`. -/
theorem IsMinNKTRGraph.card_edgeFinset_le_of_isNKTRGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {n k t r : ℕ} (hG : IsMinNKTRGraph G n k t r)
    (hH : IsNKTRGraph H n k t r) : #G.edgeFinset ≤ #H.edgeFinset := by
  have iso : H.comap (Fintype.equivOfCardEq
      (hG.isNKTRGraph.isNKTGraph.card_eq.trans hH.isNKTGraph.card_eq.symm)) ≃g H := Iso.comap _ H
  rw [← iso.card_edgeFinset_eq]; exact hG.2 ((Iso.isNKTRGraph_iff iso).mpr hH)

/-- A minimum `(n, k, t)`-graph with independence number at most `a` on `V` has at most as many
edges as any `(n, k, t)`-graph on `W` with independence number at most `a`. -/
theorem IsMinNKTLeIndepGraph.card_edgeFinset_le_of_isNKTGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {n k t a : ℕ}
    (hG : IsMinNKTLeIndepGraph G n k t a) (hH : IsNKTGraph H n k t) (ha : H.indepNum ≤ a) :
    #G.edgeFinset ≤ #H.edgeFinset := by
  have iso : H.comap (Fintype.equivOfCardEq
      (hG.isNKTGraph.card_eq.trans hH.card_eq.symm)) ≃g H := Iso.comap _ H
  rw [← iso.card_edgeFinset_eq]
  exact hG.2 ((Iso.isNKTGraph_iff iso).mpr hH) ((indepNum_eq_of_iso iso).trans_le ha)

private lemma exists_min_edgeFinset_of_exists (p : SimpleGraph V → Prop)
    (h : ∃ G : SimpleGraph V, p G) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, p G ∧
      ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj], p G' → #G.edgeFinset ≤ #G'.edgeFinset := by
  classical
  obtain ⟨G₀, hG₀⟩ := h
  have hne : (Finset.univ.filter p : Finset (SimpleGraph V)).Nonempty :=
    ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀⟩⟩
  obtain ⟨G, hGmem, hmin⟩ := Finset.exists_min_image _ (#·.edgeFinset) hne
  refine ⟨G, inferInstanceAs (DecidableRel G.Adj), (Finset.mem_filter.mp hGmem).2, ?_⟩
  intro G' _ hG'
  convert hmin G' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'⟩)

/-- If an `(n, k, t)`-graph exists on `V`, then a minimum `(n, k, t)`-graph exists on `V`. -/
theorem exists_isMinNKTGraph_of_exists {n k t : ℕ} (h : ∃ G : SimpleGraph V, IsNKTGraph G n k t) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, IsMinNKTGraph G n k t :=
  exists_min_edgeFinset_of_exists (fun G : SimpleGraph V ↦ IsNKTGraph G n k t) h

/-- If an `(n, k, t, r)`-graph exists on `V`, then a minimum `(n, k, t, r)`-graph exists on `V`. -/
theorem exists_isMinNKTRGraph_of_exists {n k t r : ℕ}
    (h : ∃ G : SimpleGraph V, IsNKTRGraph G n k t r) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, IsMinNKTRGraph G n k t r :=
  exists_min_edgeFinset_of_exists (fun G : SimpleGraph V ↦ IsNKTRGraph G n k t r) h

/-- If an `(n, k, t)`-graph on `V` with independence number at most `a` exists, then a minimum one
exists on `V`. -/
theorem exists_isMinNKTLeIndepGraph_of_exists {n k t a : ℕ}
    (h : ∃ G : SimpleGraph V, IsNKTGraph G n k t ∧ G.indepNum ≤ a) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, IsMinNKTLeIndepGraph G n k t a := by
  obtain ⟨G, hdec, ⟨h1, h2⟩, hmin⟩ :=
    exists_min_edgeFinset_of_exists (fun G : SimpleGraph V ↦ IsNKTGraph G n k t ∧ G.indepNum ≤ a) h
  exact ⟨G, hdec, ⟨h1, h2⟩, fun G' _ h1' h2' ↦ hmin ⟨h1', h2'⟩⟩

/-- If an `(n, k, t)`-graph that is a cluster graph exists on `V`, then there exists one with the
minimum number of edges among all `(n, k, t)`-cluster-graphs on `V`. -/
theorem exists_isMinClusterNKTGraph_of_exists {n k t : ℕ}
    (h : ∃ G : SimpleGraph V, G.IsClusterGraph ∧ IsNKTGraph G n k t) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.IsClusterGraph ∧ IsNKTGraph G n k t ∧
      ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
        G'.IsClusterGraph → IsNKTGraph G' n k t → #G.edgeFinset ≤ #G'.edgeFinset := by
  obtain ⟨G, hdec, ⟨h1, h2⟩, hmin⟩ := exists_min_edgeFinset_of_exists
    (fun G : SimpleGraph V ↦ G.IsClusterGraph ∧ IsNKTGraph G n k t) h
  exact ⟨G, hdec, h1, h2, fun G' _ h1' h2' ↦ hmin ⟨h1', h2'⟩⟩

end CrossTypeAndExistence

section BasicNKTLemmas

variable [Fintype V] {G H : SimpleGraph V} {n k k' t t' a : ℕ}

/-- Decreasing `t` preserves the `(n, k, t)`-graph property. -/
theorem IsNKTGraph.mono_right (h : IsNKTGraph G n k t) (ht : t' ≤ t) : IsNKTGraph G n k t' := by
  refine ⟨h.1, fun s hs ↦ ?_⟩
  obtain ⟨c, hcs, hc⟩ := h.2 s hs
  obtain ⟨c', hc'c, hc'card⟩ := Finset.exists_subset_card_eq (ht.trans_eq hc.card_eq.symm)
  exact ⟨c', hc'c.trans hcs, ⟨hc.isClique.subset hc'c, hc'card⟩⟩

/-- Increasing `k` preserves the `(n, k, t)`-graph property. -/
theorem IsNKTGraph.mono_k (h : IsNKTGraph G n k t) (hk : k ≤ k') : IsNKTGraph G n k' t := by
  refine ⟨h.1, fun s hs ↦ ?_⟩
  obtain ⟨s', hs's, hs'card⟩ := Finset.exists_subset_card_eq (hk.trans_eq hs.symm)
  obtain ⟨c, hcs', hc⟩ := h.2 s' hs'card
  exact ⟨c, hcs'.trans hs's, hc⟩

/-- Adding edges preserves the `(n, k, t)`-graph property. -/
theorem IsNKTGraph.mono_adj (h : IsNKTGraph G n k t) (hle : G ≤ H) : IsNKTGraph H n k t :=
  ⟨h.1, fun s hs ↦ let ⟨c, hcs, hc⟩ := h.2 s hs; ⟨c, hcs, hc.mono hle⟩⟩

/-- A graph is an `(n, k, 1)`-graph if and only if it has `n` vertices and `1 ≤ k`. -/
theorem isNKTGraph_one_right : IsNKTGraph G n k 1 ↔ Fintype.card V = n ∧ 1 ≤ k := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hn, hk⟩ ↦ ⟨hn, fun s hs ↦ ?_⟩⟩
  · by_contra hk0
    obtain ⟨c, hcsub, hc⟩ := h.2 ∅ (by simp [show k = 0 by lia])
    have hc0 : c = ∅ := Finset.subset_empty.mp hcsub
    subst hc0; simp at hc
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (hs.symm ▸ hk)
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, isNClique_singleton.mpr rfl⟩

/-- Every graph on `n` vertices is an `(n, k, 0)`-graph. -/
theorem isNKTGraph_zero_right : IsNKTGraph G n k 0 ↔ Fintype.card V = n :=
  ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, fun _ _ ↦ ⟨∅, Finset.empty_subset _, isNClique_zero.mpr rfl⟩⟩⟩

/-- If `n < k`, then every graph on `n` vertices is vacuously an `(n, k, t)`-graph. -/
theorem isNKTGraph_of_card_lt (hn : Fintype.card V = n) (hk : n < k) : IsNKTGraph G n k t :=
  ⟨hn, fun s hs ↦ absurd (hs ▸ s.card_le_univ) (by lia)⟩

/-- If `k ≤ n` and `k < t`, then no graph on `V` is an `(n, k, t)`-graph. -/
theorem not_isNKTGraph_of_le_of_lt (hkn : k ≤ n) (hkt : k < t) : ¬ IsNKTGraph G n k t := by
  intro h
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa [h.1] using hkn)
  obtain ⟨c, hcs, hc⟩ := h.2 s hs
  have hle : #c ≤ #s := Finset.card_le_card hcs
  have hc' := hc.card_eq; lia

/-- A graph `G` is inclusion-minimal `(n, k, t)` if and only if it is `(n, k, t)` and no proper
spanning subgraph `G' < G` is `(n, k, t)`. -/
theorem isInclusionMinimalNKTGraph_iff_forall_lt [DecidableRel G.Adj] :
    IsInclusionMinimalNKTGraph G n k t ↔
      IsNKTGraph G n k t ∧ ∀ ⦃G' : SimpleGraph V⦄, G' < G → ¬ IsNKTGraph G' n k t := by
  refine and_congr_right fun _ ↦ ⟨fun h G' hlt hG' ↦ ?_, fun h e he hdel ↦ ?_⟩
  · obtain ⟨e, heG, heG'⟩ := Set.exists_of_ssubset (edgeSet_strict_mono hlt)
    have hle : G' ≤ G.deleteEdges {e} := by
      rw [← edgeSet_subset_edgeSet, edgeSet_deleteEdges]
      exact Set.subset_sdiff_singleton (edgeSet_mono hlt.le) heG'
    exact h e (mem_edgeFinset.mpr heG) (hG'.mono_adj hle)
  · have hlt : G.deleteEdges {e} < G := by
      rw [← edgeSet_ssubset_edgeSet, edgeSet_deleteEdges]
      exact Set.sdiff_singleton_ssubset.mpr (mem_edgeFinset.mp he)
    exact h hlt hdel

/-- Every minimum `(n, k, t)`-graph is inclusion-minimal `(n, k, t)`. -/
theorem IsMinNKTGraph.isInclusionMinimalNKTGraph [DecidableRel G.Adj]
    (h : IsMinNKTGraph G n k t) : IsInclusionMinimalNKTGraph G n k t := by
  classical
  refine ⟨h.1, fun e he hdel ↦ ?_⟩
  have hle : #G.edgeFinset ≤ #(G.deleteEdges {e}).edgeFinset :=
    (isMinNKTGraph_iff.mp h).2 hdel
  have hlt : #(G.deleteEdges {e}).edgeFinset < #G.edgeFinset :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (edgeFinset_mono (deleteEdges_le _))).mpr
      ⟨e, he, by simp [mem_edgeFinset]⟩)
  lia

/-- Any minimum `(n, k, t)`-graph is a minimum `(n, k, t, G.indepNum)`-graph. -/
theorem IsMinNKTGraph.isMinNKTRGraph [DecidableRel G.Adj] (h : IsMinNKTGraph G n k t) :
    IsMinNKTRGraph G n k t G.indepNum :=
  isMinNKTRGraph_iff.mpr
    ⟨isNKTRGraph_iff.mpr ⟨h.isNKTGraph, rfl⟩,
      fun _ _ hG' ↦ (isMinNKTGraph_iff.mp h).2 hG'.isNKTGraph⟩

/-- Any minimum `(n, k, t)`-graph with independence number at most `a` is a minimum
`(n, k, t, G.indepNum)`-graph. -/
theorem IsMinNKTLeIndepGraph.isMinNKTRGraph [DecidableRel G.Adj]
    (h : IsMinNKTLeIndepGraph G n k t a) : IsMinNKTRGraph G n k t G.indepNum :=
  isMinNKTRGraph_iff.mpr
    ⟨isNKTRGraph_iff.mpr ⟨h.isNKTGraph, rfl⟩,
      fun _ _ hG' ↦ (isMinNKTLeIndepGraph_iff.mp h).2 hG'.isNKTGraph
        (hG'.indepNum_eq.symm ▸ h.indepNum_le)⟩

end BasicNKTLemmas

end NKTGraphs

end Papers.arxiv_2210_08370
