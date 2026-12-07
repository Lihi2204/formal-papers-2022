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
public import Papers.arxiv_2207_03623.CycleBijection

/-!
# Matching Criteria for Closed Dynamic $H$-Trail Partitions

This module formalizes under standard Lean axioms the vertex-localized matching restrictions `M_x`
and the four-way parallel-edge partitions `A_{xy}^M`, `B_{xy}^M`, `C_{xy}^M`, `D_{xy}^M`, together
with the matching characterization of partitioning `E(G)` into non-single-block closed dynamic
`H`-trails.

## Main declarations

* `matchingAt`: restriction of a matching `M` of `L₂^H(G)` to the vertex transition graph `G_x`.
* `parallelEdges`, `matchingSetA`, `matchingSetB`, `matchingSetC`, `matchingSetD`: parallel edge
  sets `E_{xy}` and their four-way partition induced by a matching `M`.
* `exists_partition_nonSingleBlock_iff_matching`: equivalence between partitioning a nonempty edge
  set `E(G)` into non-single-block closed dynamic `H`-trails and nonempty matchings in `L₂^H(G)`.
* `exists_partition_nonSingleBlock_iff_matching_allowEmpty`: unconditional matching criterion
  covering `E(G) = ∅` as well as nonempty edge sets.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`), Section 3:

* Definition of `M_x` and `A_{xy}^M, B_{xy}^M, C_{xy}^M, D_{xy}^M` (lines 542–544):
  `matchingAt`, `parallelEdges`, `matchingSetA`, `matchingSetB`, `matchingSetC`, `matchingSetD`.
*  (lines 546–691): `exists_partition_nonSingleBlock_iff_matching`,
  `exists_partition_nonSingleBlock_iff_matching_allowEmpty`.

## Formalization Notes

In Section 3 (, `main.tex` lines 546--548, `arXiv:2207.03623v2`), the statement
asks for a nonempty matching `M` in `L₂^H(G)` without assuming `E(G).Nonempty`. On `K₁`
(`k1Graph` in `Counterexamples.lean`, `k1Graph_partition_and_no_nonempty_matching`), `E(K₁) = ∅`
admits the trivial `0`-part partition while `L₂^H(K₁)` has no edges and hence no nonempty
matching. Adding `(hE : E(G).Nonempty)` repairs the nonempty-matching statement
(`exists_partition_nonSingleBlock_iff_matching`), while dropping both nonempty assumptions gives
the unconditional equivalence (`exists_partition_nonSingleBlock_iff_matching_allowEmpty`).
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph Sym2

variable {α β γ δ : Type*}

/-! ### Restriction of a Matching to Vertex Transition Graphs -/

section MatchingAt

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Restriction of a subgraph `M` of `L₂^H(G)` to the vertex transition graph `G_x`. -/
def matchingAt (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) : (transitionGraph G H c x).Subgraph where
  verts := { e : G.incidenceSet x | ∃ g : G.incidenceSet x,
    M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g) }
  Adj e g := M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g)
  adj_sub {_ _} h := (transitionGraphEmb G H c x).map_rel_iff.mp (M.adj_sub h)
  edge_vert {_ _} h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

/-- Unfolding characterization of `matchingAt`. -/
theorem matchingAt_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) :
    matchingAt G H c M x =
      { verts := { e : G.incidenceSet x | ∃ g : G.incidenceSet x,
          M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g) }
        Adj := fun e g ↦ M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g)
        adj_sub := fun h ↦ (transitionGraphEmb G H c x).map_rel_iff.mp (M.adj_sub h)
        edge_vert := fun h ↦ ⟨_, h⟩
        symm := ⟨fun _ _ h ↦ h.symm⟩ } := by rfl

@[simp] theorem matchingAt_verts (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) :
    (matchingAt G H c M x).verts = { e : G.incidenceSet x | ∃ g : G.incidenceSet x,
      M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g) } := by rfl

@[simp] theorem matchingAt_adj (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) (e g : G.incidenceSet x) :
    (matchingAt G H c M x).Adj e g ↔
      M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g) := by rfl

theorem mem_matchingAt_support_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) (e : G.incidenceSet x) :
    e ∈ (matchingAt G H c M x).support ↔ ∃ g : G.incidenceSet x,
      M.Adj (transitionGraphEmb G H c x e) (transitionGraphEmb G H c x g) := by rfl

theorem matchingAt_support_eq_verts (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x : α) :
    (matchingAt G H c M x).support = (matchingAt G H c M x).verts := by rfl

/-- When every edge of `M` preserves `.fst`, support in `matchingAt` equals support in `M`. -/
theorem mem_matchingAt_support_iff_of_fst_eq {M : (L2H G H c).Subgraph}
    (hfst : ∀ u v : L2Vert G, M.Adj u v → u.fst = v.fst) {x : α} (e : G.incidenceSet x) :
    e ∈ (matchingAt G H c M x).support ↔ transitionGraphEmb G H c x e ∈ M.support := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, hg⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  have hwx : x = w.fst := hfst _ _ hw
  subst hwx
  refine ⟨⟨w.edge, w.inc⟩, ?_⟩
  have heq : transitionGraphEmb G H c w.fst ⟨w.edge, w.inc⟩ = w := L2Vert.ext rfl rfl
  change M.Adj _ _
  rw [heq]; exact hw

/-- The restriction of a matching `M` of `L₂^H(G)` to `G_x` is a matching of `G_x`. -/
theorem IsMatching.matchingAt {M : (L2H G H c).Subgraph} (hM : M.IsMatching) (x : α) :
    (matchingAt G H c M x).IsMatching := by
  intro e he
  rw [matchingAt_verts, Set.mem_ofPred_eq] at he
  obtain ⟨g, hg⟩ := he
  obtain ⟨w, _, huniq⟩ := hM (M.edge_vert hg)
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact (transitionGraphEmb G H c x).injective ((huniq _ hg').trans (huniq _ hg).symm)

private theorem mem_matchingAt_support_cast {M : (L2H G H c).Subgraph} {x x' : α} (hx : x = x')
    {e : β} (h : G.Inc e x) (h' : G.Inc e x') :
    ((⟨e, h⟩ : G.incidenceSet x) ∈ (matchingAt G H c M x).support) ↔
      ((⟨e, h'⟩ : G.incidenceSet x') ∈ (matchingAt G H c M x').support) := by
  subst hx; rfl

end MatchingAt

/-! ### Parallel Edge Sets and Matching Partitions `A, B, C, D` -/

section ParallelMatchingSets

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Set `E_{xy}` of edges in `G` linking vertices `x` and `y`. -/
def parallelEdges (G : Graph α β) (x y : α) : Set β := {e : β | G.IsLink e x y}

theorem parallelEdges_def (G : Graph α β) (x y : α) :
    parallelEdges G x y = {e : β | G.IsLink e x y} := by rfl

@[simp] theorem mem_parallelEdges_iff (G : Graph α β) (x y : α) (e : β) :
    e ∈ parallelEdges G x y ↔ G.IsLink e x y := by rfl

theorem parallelEdges_comm (G : Graph α β) (x y : α) :
    parallelEdges G x y = parallelEdges G y x := by ext e; exact Graph.isLink_comm

theorem parallelEdges_subset_edgeSet (G : Graph α β) (x y : α) :
    parallelEdges G x y ⊆ E(G) := by exact fun _ he ↦ he.edge_mem

theorem ne_of_nonempty_parallelEdges [G.Loopless] {x y : α}
    (hne : (parallelEdges G x y).Nonempty) : x ≠ y := by exact hne.choose_spec.ne

/-- Set `A_{xy}^M` of `xy`-edges saturated at `x` and unsaturated at `y` by `M_x` and `M_y`. -/
def matchingSetA (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) : Set β :=
  {e : β | ∃ h : G.IsLink e x y,
    ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
    ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support}

/-- Set `B_{xy}^M` of `xy`-edges saturated at `y` and unsaturated at `x` by `M_y` and `M_x`. -/
def matchingSetB (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) : Set β :=
  {e : β | ∃ h : G.IsLink e x y,
    ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support ∧
    ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support}

/-- Set `C_{xy}^M` of `xy`-edges saturated at both `x` and `y` by `M_x` and `M_y`. -/
def matchingSetC (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) : Set β :=
  {e : β | ∃ h : G.IsLink e x y,
    ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
    ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support}

/-- Set `D_{xy}^M` of `xy`-edges unsaturated at both `x` and `y` by `M_x` and `M_y`. -/
def matchingSetD (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) : Set β :=
  {e : β | ∃ h : G.IsLink e x y,
    ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support ∧
    ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support}

theorem matchingSetA_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetA G H c M x y = {e : β | ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support} := by rfl

theorem matchingSetB_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetB G H c M x y = {e : β | ∃ h : G.IsLink e x y,
      ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support ∧
      ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support} := by rfl

theorem matchingSetC_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetC G H c M x y = {e : β | ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support} := by rfl

theorem matchingSetD_def (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetD G H c M x y = {e : β | ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support} := by rfl

theorem mem_matchingSetA_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) (e : β) :
    e ∈ matchingSetA G H c M x y ↔ ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support := by rfl

theorem mem_matchingSetB_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) (e : β) :
    e ∈ matchingSetB G H c M x y ↔ ∃ h : G.IsLink e x y,
      ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support ∧
      ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support := by rfl

theorem mem_matchingSetC_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) (e : β) :
    e ∈ matchingSetC G H c M x y ↔ ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∈ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∈ (matchingAt G H c M y).support := by rfl

theorem mem_matchingSetD_iff (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) (e : β) :
    e ∈ matchingSetD G H c M x y ↔ ∃ h : G.IsLink e x y,
      ⟨e, h.inc_left⟩ ∉ (matchingAt G H c M x).support ∧
      ⟨e, h.inc_right⟩ ∉ (matchingAt G H c M y).support := by rfl

theorem matchingSetA_subset_parallelEdges (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetA G H c M x y ⊆ parallelEdges G x y := by exact fun _ ⟨h, _⟩ ↦ h

theorem matchingSetB_subset_parallelEdges (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetB G H c M x y ⊆ parallelEdges G x y := by exact fun _ ⟨h, _⟩ ↦ h

theorem matchingSetC_subset_parallelEdges (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetC G H c M x y ⊆ parallelEdges G x y := by exact fun _ ⟨h, _⟩ ↦ h

theorem matchingSetD_subset_parallelEdges (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetD G H c M x y ⊆ parallelEdges G x y := by exact fun _ ⟨h, _⟩ ↦ h

theorem matchingSetB_eq_matchingSetA_swap (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetB G H c M x y = matchingSetA G H c M y x := by
  ext e; exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h1, h2⟩, fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h1, h2⟩⟩

theorem matchingSetC_comm (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetC G H c M x y = matchingSetC G H c M y x := by
  ext e; exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩, fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩

theorem matchingSetD_comm (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetD G H c M x y = matchingSetD G H c M y x := by
  ext e; exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩, fun ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩

theorem disjoint_matchingSetA_matchingSetB (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetA G H c M x y) (matchingSetB G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, _, h2⟩ ↦ h2 h1

theorem disjoint_matchingSetA_matchingSetC (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetA G H c M x y) (matchingSetC G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ h1 h2

theorem disjoint_matchingSetA_matchingSetD (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetA G H c M x y) (matchingSetD G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ ↦ h2 h1

theorem disjoint_matchingSetB_matchingSetC (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetB G H c M x y) (matchingSetC G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2, _⟩ ↦ h1 h2

theorem disjoint_matchingSetB_matchingSetD (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetB G H c M x y) (matchingSetD G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, _, h2⟩ ↦ h2 h1

theorem disjoint_matchingSetC_matchingSetD (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    Disjoint (matchingSetC G H c M x y) (matchingSetD G H c M x y) := by
  exact Set.disjoint_left.mpr fun _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ ↦ h2 h1

/-- The four sets `A_{xy}^M`, `B_{xy}^M`, `C_{xy}^M`, `D_{xy}^M` cover `E_{xy}`. -/
theorem matchingSet_union_eq_parallelEdges (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) (x y : α) :
    matchingSetA G H c M x y ∪ matchingSetB G H c M x y ∪
        matchingSetC G H c M x y ∪ matchingSetD G H c M x y = parallelEdges G x y := by
  ext e
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro (((ha | hb) | hc) | hd)
    exacts [matchingSetA_subset_parallelEdges _ _ _ _ _ _ ha,
      matchingSetB_subset_parallelEdges _ _ _ _ _ _ hb,
      matchingSetC_subset_parallelEdges _ _ _ _ _ _ hc,
      matchingSetD_subset_parallelEdges _ _ _ _ _ _ hd]
  · classical
    by_cases hx : ⟨e, he.inc_left⟩ ∈ (matchingAt G H c M x).support <;>
      by_cases hy : ⟨e, he.inc_right⟩ ∈ (matchingAt G H c M y).support
    · exact Or.inl (Or.inr ⟨he, hx, hy⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨he, hx, hy⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨he, hy, hx⟩))
    · exact Or.inr ⟨he, hx, hy⟩

end ParallelMatchingSets

/-! ### Theorem 4: Matching Criterion for Non-Single-Block Partitions -/

section Theorem4

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

private theorem list_getLast_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private theorem list_head_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private theorem list_getElem_congr {X : Type*} {l₁ l₂ : List X} (h : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) : l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

private theorem adj_of_consec_darts [G.Loopless] (U : DynamicHWalk G H c)
    (htr : U.IsTrail) (hcl : U.IsClosed) (M : (L2H G H c).Subgraph)
    (hM_adj : ∀ u v : L2Vert G,
      s(u, v) ∈ (trailToCycle U htr hcl).edgeSet → s(u, v) ∉ (jointMatching G H c).edgeSet →
        M.Adj u v)
    {t : ℕ} (ht : t < U.darts.length) {d₁ d₂ : α × α × β}
    (hd₁ : U.darts[t]'ht = d₁)
    (hd₂ : U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = d₂)
    (h1 : G.Inc d₁.2.2 d₁.2.1) (h2 : G.Inc d₂.2.2 d₂.1) :
    M.Adj ⟨d₁.2.1, d₁.2.2, h1⟩ ⟨d₂.1, d₂.2.2, h2⟩ := by
  let D := toDartSeq U htr hcl
  have hD : D.darts = U.darts := toDartSeq_darts U htr hcl
  have htD : t < D.darts.length := hD.symm ▸ ht
  have hmD : (t + 1) % D.darts.length < D.darts.length := Nat.mod_lt _ (Nat.zero_lt_of_lt htD)
  obtain ⟨hed_eq, hnotMJ⟩ := dartSeqToCycle_edges_odd D htD
  have htr_edges : (trailToCycle U htr hcl).edges = (dartSeqToCycle D).edges := by
    rw [trailToCycle_eq_copy, SimpleGraph.Walk.edges_copy]
  have hmem_edge : (dartSeqToCycle D).edges[2 * t + 1]'(by simp [dartSeqToCycle_length]; omega) ∈
      (trailToCycle U htr hcl).edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet, htr_edges]; exact List.getElem_mem _
  rw [hed_eq] at hmem_edge hnotMJ
  have hdt1 : D.darts[t]'htD = d₁ := (list_getElem_congr hD rfl htD ht).trans hd₁
  have hdt2 : D.darts[(t + 1) % D.darts.length]'hmD = d₂ :=
    (list_getElem_congr hD (by rw [hD]) hmD (Nat.mod_lt _ (Nat.zero_lt_of_lt ht))).trans hd₂
  have hu : (⟨D.darts[t].2.1, D.darts[t].2.2,
      (D.valid.2.2.1 _ (List.getElem_mem htD)).inc_right⟩ : L2Vert G) = ⟨d₁.2.1, d₁.2.2, h1⟩ :=
    L2Vert.ext (congrArg (fun d ↦ d.2.1) hdt1) (congrArg (fun d ↦ d.2.2) hdt1)
  have hv : (⟨(D.darts[(t + 1) % D.darts.length]'hmD).1,
      (D.darts[(t + 1) % D.darts.length]'hmD).2.2,
      (D.valid.2.2.1 _ (List.getElem_mem hmD)).inc_left⟩ : L2Vert G) = ⟨d₂.1, d₂.2.2, h2⟩ :=
    L2Vert.ext (congrArg Prod.fst hdt2) (congrArg (fun d ↦ d.2.2) hdt2)
  rw [← hu, ← hv]
  exact hM_adj _ _ hmem_edge hnotMJ

private theorem list_split_at {X : Type*} (l : List X) {r : ℕ} (hr : r < l.length) :
    l = l.take r ++ l[r] :: l.drop (r + 1) := by
  conv_lhs => rw [← List.take_append_drop r l]
  rw [List.drop_eq_getElem_cons hr]

private theorem list_split_pair {X : Type*} (l : List X) {r : ℕ} (hr : r + 1 < l.length) :
    l = l.take r ++ l[r] :: l[r + 1] :: l.drop (r + 2) := by
  conv_lhs => rw [list_split_at l (Nat.lt_of_succ_lt hr)]
  rw [List.drop_eq_getElem_cons hr]

private theorem list_getElem_mid_pair {X : Type*} (L A B C : List X) (hL : L = A ++ B ++ C)
    {j : ℕ} (hj : j + 1 < B.length) :
    ∃ (t : ℕ) (ht : t < L.length), L[t]'ht = B[j] ∧
      L[(t + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = B[j + 1] := by
  subst hL
  have hlt1 : A.length + j < (A ++ B ++ C).length := by simp; omega
  have hlt2 : A.length + j + 1 < (A ++ B ++ C).length := by simp; omega
  refine ⟨A.length + j, hlt1, ?_, ?_⟩
  · simp [List.getElem_append_left (by omega : j < B.length)]
  · have hmod : (A.length + j + 1) % (A ++ B ++ C).length = A.length + (j + 1) := by
      rw [Nat.mod_eq_of_lt hlt2]; omega
    simp only [hmod]
    simp [List.getElem_append_left hj]

private theorem list_getElem_join_pair {X : Type*} (L A B C : List X) (hL : L = A ++ B ++ C)
    (hA : A ≠ []) (hB : B ≠ []) :
    ∃ (t : ℕ) (ht : t < L.length), L[t]'ht = A.getLast hA ∧
      L[(t + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = B.head hB := by
  subst hL
  have hAlen : 0 < A.length := List.length_pos_of_ne_nil hA
  have hBlen : 0 < B.length := List.length_pos_of_ne_nil hB
  have hlt1 : A.length - 1 < (A ++ B ++ C).length := by simp; omega
  have hlt2 : A.length < (A ++ B ++ C).length := by simp; omega
  refine ⟨A.length - 1, hlt1, ?_, ?_⟩
  · simp [List.getLast_eq_getElem, List.getElem_append_left (by omega : A.length - 1 < A.length)]
  · have hmod : (A.length - 1 + 1) % (A ++ B ++ C).length = A.length := by
      rw [Nat.sub_add_cancel hAlen, Nat.mod_eq_of_lt hlt2]
    simp only [hmod]
    simp [List.head_eq_getElem_zero, List.getElem_append_left hBlen]

private theorem block_consec_internal (U : DynamicHWalk G H c) {r s : ℕ}
    (hr : r < U.blocks.length) (hs : s + 1 < U.blocks[r].edges.length) :
    ∃ (t : ℕ) (ht : t < U.darts.length),
      U.darts[t]'ht = (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].edges[s]) ∧
      U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].edges[s + 1]) := by
  let b := U.blocks[r]
  have hdarts : U.darts = (U.blocks.take r).flatMap ParallelBlock.darts ++ b.darts ++
      (U.blocks.drop (r + 1)).flatMap ParallelBlock.darts := by
    rw [DynamicHWalk.darts_eq_flatMap_darts]
    conv_lhs => rw [list_split_at U.blocks hr]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, b]
  obtain ⟨t, ht, h1, h2⟩ := list_getElem_mid_pair U.darts _ b.darts _ hdarts
    (by simpa [ParallelBlock.length_darts] using hs)
  refine ⟨t, ht, by simpa [ParallelBlock.darts_def, b] using h1,
    by simpa [ParallelBlock.darts_def, b] using h2⟩

private theorem block_consec_prev (U : DynamicHWalk G H c) (hfst : U.fst = U.snd)
    {r : ℕ} (hr : r < U.blocks.length) :
    ∃ (bprev : ParallelBlock G) (t : ℕ) (ht : t < U.darts.length),
      bprev.snd = U.blocks[r].fst ∧
      U.darts[t]'ht = (bprev.fst, bprev.snd, bprev.lastEdge) ∧
      U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].headEdge) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hpos : 0 < U.darts.length := List.length_pos_of_ne_nil U.darts_ne_nil
    have ht : U.darts.length - 1 < U.darts.length := Nat.sub_lt hpos zero_lt_one
    have h0 : U.blocks[0] = U.headBlock := by
      rw [DynamicHWalk.headBlock_def, List.head_eq_getElem_zero]
    have hfm_ne : U.blocks.flatMap ParallelBlock.darts ≠ [] :=
      U.darts_eq_flatMap_darts ▸ U.darts_ne_nil
    refine ⟨U.lastBlock, U.darts.length - 1, ht, ?_, ?_, ?_⟩
    · rw [h0, ← DynamicHWalk.fst_def, ← DynamicHWalk.snd_def, hfst]
    · rw [← List.getLast_eq_getElem U.darts_ne_nil]
      refine (list_getLast_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
      rw [DynamicHWalk.getLast_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
        fun b _ ↦ b.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map,
        DynamicHWalk.lastBlock_def]
    · have hmod : (U.darts.length - 1 + 1) % U.darts.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simp only [hmod]
      rw [← List.head_eq_getElem_zero U.darts_ne_nil]
      refine (list_head_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
      rw [DynamicHWalk.head_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
        fun b _ ↦ b.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map, h0,
        DynamicHWalk.headBlock_def]
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    let bprev := U.blocks[r']
    let b := U.blocks[r' + 1]
    have hdarts : U.darts = ((U.blocks.take r').flatMap ParallelBlock.darts ++ bprev.darts) ++
        b.darts ++ (U.blocks.drop (r' + 2)).flatMap ParallelBlock.darts := by
      rw [DynamicHWalk.darts_eq_flatMap_darts]
      conv_lhs => rw [list_split_pair U.blocks hr]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, bprev, b]
    have hneAB : (U.blocks.take r').flatMap ParallelBlock.darts ++ bprev.darts ≠ [] := by
      simp [bprev.darts_ne_nil]
    obtain ⟨t, ht, h1, h2⟩ := list_getElem_join_pair U.darts _ b.darts _ hdarts hneAB b.darts_ne_nil
    refine ⟨bprev, t, ht, (List.isChain_iff_getElem.mp U.chain_adj r' hr).1, ?_, ?_⟩
    · rw [h1, List.getLast_append_of_ne_nil _ bprev.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map]
    · rw [h2]; simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map, b]

private theorem block_consec_next (U : DynamicHWalk G H c) (hfst : U.fst = U.snd)
    {r : ℕ} (hr : r < U.blocks.length) :
    ∃ (bnext : ParallelBlock G) (t : ℕ) (ht : t < U.darts.length),
      U.blocks[r].snd = bnext.fst ∧
      U.darts[t]'ht = (U.blocks[r].fst, U.blocks[r].snd, U.blocks[r].lastEdge) ∧
      U.darts[(t + 1) % U.darts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        (bnext.fst, bnext.snd, bnext.headEdge) := by
  by_cases hlast : r + 1 < U.blocks.length
  · let b := U.blocks[r]
    let bnext := U.blocks[r + 1]
    have hdarts : U.darts = ((U.blocks.take r).flatMap ParallelBlock.darts ++ b.darts) ++
        bnext.darts ++ (U.blocks.drop (r + 2)).flatMap ParallelBlock.darts := by
      rw [DynamicHWalk.darts_eq_flatMap_darts]
      conv_lhs => rw [list_split_pair U.blocks hlast]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, b, bnext]
    have hneAB : (U.blocks.take r).flatMap ParallelBlock.darts ++ b.darts ≠ [] := by
      simp [b.darts_ne_nil]
    obtain ⟨t, ht, h1, h2⟩ :=
      list_getElem_join_pair U.darts _ bnext.darts _ hdarts hneAB bnext.darts_ne_nil
    refine ⟨bnext, t, ht, (List.isChain_iff_getElem.mp U.chain_adj r hlast).1, ?_, ?_⟩
    · rw [h1, List.getLast_append_of_ne_nil _ b.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map, b]
    · rw [h2]; simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map]
  · have hr_eq : r = U.blocks.length - 1 := by omega
    have hpos : 0 < U.darts.length := List.length_pos_of_ne_nil U.darts_ne_nil
    have hrl : U.blocks[r] = U.lastBlock := by
      rw [DynamicHWalk.lastBlock_def, List.getLast_eq_getElem]; congr 1
    have hfm_ne : U.blocks.flatMap ParallelBlock.darts ≠ [] :=
      U.darts_eq_flatMap_darts ▸ U.darts_ne_nil
    refine ⟨U.headBlock, U.darts.length - 1, Nat.sub_lt hpos zero_lt_one, ?_, ?_, ?_⟩
    · rw [hrl, ← DynamicHWalk.snd_def, ← DynamicHWalk.fst_def, hfst]
    · rw [← List.getLast_eq_getElem U.darts_ne_nil]
      refine (list_getLast_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
      rw [DynamicHWalk.getLast_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
        fun b _ ↦ b.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.lastEdge_def, List.getLast_map,
        DynamicHWalk.lastBlock_def, hrl]
    · have hmod : (U.darts.length - 1 + 1) % U.darts.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simp only [hmod]
      rw [← List.head_eq_getElem_zero U.darts_ne_nil]
      refine (list_head_congr U.darts_eq_flatMap_darts U.darts_ne_nil hfm_ne).trans ?_
      rw [DynamicHWalk.head_flatMap_of_ne_nil ParallelBlock.darts U.blocks U.blocks_ne_nil
        fun b _ ↦ b.darts_ne_nil]
      simp [ParallelBlock.darts_def, ParallelBlock.headEdge_def, List.head_map,
        DynamicHWalk.headBlock_def]

private theorem notMem_matchingAt_support_of_adj_ne_fst {M : (L2H G H c).Subgraph}
    (hM : M.IsMatching) {x y : α} (hxy : x ≠ y) {e g : β} (he : G.Inc e x) (hg : G.Inc g y)
    (hadj : M.Adj ⟨x, e, he⟩ ⟨y, g, hg⟩) :
    (⟨e, he⟩ : G.incidenceSet x) ∉ (matchingAt G H c M x).support := by
  rintro ⟨g', hg'⟩
  exact hxy.symm (congrArg L2Vert.fst (hM.eq_of_adj_left hadj hg'))

private theorem block_edge_classification [G.Loopless] (U : DynamicHWalk G H c)
    (htr : U.IsTrail) (hcl : U.IsClosed) (hfst : U.fst = U.snd)
    {M : (L2H G H c).Subgraph} (hM : M.IsMatching)
    (hM_adj : ∀ u v : L2Vert G,
      s(u, v) ∈ (trailToCycle U htr hcl).edgeSet → s(u, v) ∉ (jointMatching G H c).edgeSet →
        M.Adj u v)
    {r s : ℕ} (hr : r < U.blocks.length) (hs : s < U.blocks[r].edges.length) :
    let b := U.blocks[r]
    let e := b.edges[s]
    have hl : G.IsLink e b.fst b.snd := b.isLink_mem e (List.getElem_mem hs)
    (s = 0 ↔ ⟨e, hl.inc_left⟩ ∈ (matchingAt G H c M b.fst).support) ∧
      (s + 1 = b.edges.length ↔ ⟨e, hl.inc_right⟩ ∈ (matchingAt G H c M b.snd).support) := by
  intro b e hl
  have hne : b.fst ≠ b.snd := hl.ne
  refine ⟨⟨fun h0 ↦ ?_, fun hmem ↦ by_contra fun hs0 ↦ ?_⟩,
    ⟨fun hlast ↦ ?_, fun hmem ↦ by_contra fun hnl ↦ ?_⟩⟩
  · obtain ⟨bprev, t, ht, hp_snd, hdt, hdt'⟩ := block_consec_prev U hfst hr
    have he_head : b.headEdge = e := by
      simp [e, h0, ParallelBlock.headEdge_def, List.head_eq_getElem_zero]
    have hadj := (adj_of_consec_darts U htr hcl M hM_adj ht hdt hdt'
      bprev.lastEdge_isLink.inc_right b.headEdge_isLink.inc_left).symm
    have h1 : (⟨b.fst, b.headEdge, b.headEdge_isLink.inc_left⟩ : L2Vert G) =
        ⟨b.fst, e, hl.inc_left⟩ := L2Vert.ext rfl he_head
    have h2 : (⟨bprev.snd, bprev.lastEdge, bprev.lastEdge_isLink.inc_right⟩ : L2Vert G) =
        ⟨b.fst, bprev.lastEdge, hp_snd ▸ bprev.lastEdge_isLink.inc_right⟩ :=
      L2Vert.ext hp_snd rfl
    rw [h1, h2] at hadj
    exact ⟨⟨bprev.lastEdge, hp_snd ▸ bprev.lastEdge_isLink.inc_right⟩, hadj⟩
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    obtain ⟨t, ht, hdt, hdt'⟩ := block_consec_internal U hr hs
    have hadj := (adj_of_consec_darts U htr hcl M hM_adj ht hdt hdt'
      (b.isLink_mem _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).inc_right hl.inc_left).symm
    exact notMem_matchingAt_support_of_adj_ne_fst hM hne hl.inc_left _ hadj hmem
  · obtain ⟨bnext, t, ht, hn_fst, hdt, hdt'⟩ := block_consec_next U hfst hr
    have he_last : b.lastEdge = e := by
      have hs_eq : s = b.edges.length - 1 := by omega
      simp only [e, hs_eq, ParallelBlock.lastEdge_def, List.getLast_eq_getElem]
    have hadj := adj_of_consec_darts U htr hcl M hM_adj ht hdt hdt'
      b.lastEdge_isLink.inc_right bnext.headEdge_isLink.inc_left
    have h1 : (⟨b.snd, b.lastEdge, b.lastEdge_isLink.inc_right⟩ : L2Vert G) =
        ⟨b.snd, e, hl.inc_right⟩ := L2Vert.ext rfl he_last
    have h2 : (⟨bnext.fst, bnext.headEdge, bnext.headEdge_isLink.inc_left⟩ : L2Vert G) =
        ⟨b.snd, bnext.headEdge, hn_fst ▸ bnext.headEdge_isLink.inc_left⟩ :=
      L2Vert.ext hn_fst.symm rfl
    rw [h1, h2] at hadj
    exact ⟨⟨bnext.headEdge, hn_fst ▸ bnext.headEdge_isLink.inc_left⟩, hadj⟩
  · have hlt : s + 1 < b.edges.length := Nat.lt_of_le_of_ne hs hnl
    obtain ⟨t, ht, hdt, hdt'⟩ := block_consec_internal U hr hlt
    have hadj := adj_of_consec_darts U htr hcl M hM_adj ht hdt hdt'
      hl.inc_right (b.isLink_mem _ (List.getElem_mem hlt)).inc_left
    exact notMem_matchingAt_support_of_adj_ne_fst hM hne.symm hl.inc_right _ hadj hmem

private theorem disjoint_blocks_edges_of_isTrail (U : DynamicHWalk G H c) (htr : U.IsTrail)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < U.blocks.length) (hr₂ : r₂ < U.blocks.length) (hne : r₁ ≠ r₂) :
    List.Disjoint U.blocks[r₁].edges U.blocks[r₂].edges := by
  have hpw := (List.nodup_flatMap.mp ((DynamicHWalk.isTrail_def U).mp htr)).2
  rw [List.pairwise_iff_getElem] at hpw
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact hpw r₁ r₂ hr₁ hr₂ h
  · exact (hne h).elim
  · exact (hpw r₂ r₁ hr₂ hr₁ h).symm

private theorem exists_block_edge_of_mem_edges {U : DynamicHWalk G H c} {e : β} (he : e ∈ U.edges) :
    ∃ (r : ℕ) (hr : r < U.blocks.length) (s : ℕ) (hs : s < U.blocks[r].edges.length),
      U.blocks[r].edges[s] = e := by
  rw [DynamicHWalk.edges_def, List.mem_flatMap] at he
  obtain ⟨b, hb, heb⟩ := he
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨s, hs, hse⟩ := List.getElem_of_mem heb
  exact ⟨r, hr, s, hs, hse⟩

private def mapMultiBlockEdgeVal [DecidableEq α] (k : ℕ) (W : Fin k → DynamicHWalk G H c)
    (x : α) (p : { p : (i : Fin k) × Fin (W i).blocks.length //
      2 ≤ ((W p.1).blocks[p.2.1]'p.2.2).edges.length ∧
        ∃ y, s(((W p.1).blocks[p.2.1]'p.2.2).fst, ((W p.1).blocks[p.2.1]'p.2.2).snd) = s(x, y) }) :
    β :=
  if ((W p.1.1).blocks[p.1.2.1]'p.1.2.2).fst = x then
    ((W p.1.1).blocks[p.1.2.1]'p.1.2.2).edges[0]'(Nat.lt_of_lt_of_le (by decide) p.2.1)
  else
    ((W p.1.1).blocks[p.1.2.1]'p.1.2.2).edges[((W p.1.1).blocks[p.1.2.1]'p.1.2.2).edges.length - 1]'
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) p.2.1) zero_lt_one)

private theorem mapMultiBlockEdgeVal_mem [DecidableEq α] (k : ℕ)
    (W : Fin k → DynamicHWalk G H c) (x : α)
    (p : { p : (i : Fin k) × Fin (W i).blocks.length //
      2 ≤ ((W p.1).blocks[p.2.1]'p.2.2).edges.length ∧
        ∃ y, s(((W p.1).blocks[p.2.1]'p.2.2).fst, ((W p.1).blocks[p.2.1]'p.2.2).snd) = s(x, y) }) :
    mapMultiBlockEdgeVal k W x p ∈ ((W p.1.1).blocks[p.1.2.1]'p.1.2.2).edges := by
  dsimp only [mapMultiBlockEdgeVal]; split_ifs <;> exact List.getElem_mem _

private theorem matchingSetA_equiv_multiBlocks [G.Loopless] (k : ℕ)
    (W : Fin k → DynamicHWalk G H c)
    (hW : ∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ (W i).fst = (W i).snd)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (W i).edges (W j).edges)
    (hcov : ∀ e ∈ E(G), ∃ i, e ∈ (W i).edges)
    {M : (L2H G H c).Subgraph} (hM : M.IsMatching)
    (hM_adj : ∀ i u v, s(u, v) ∈ (trailToCycle (W i) (hW i).1 (hW i).2.1).edgeSet →
      s(u, v) ∉ (jointMatching G H c).edgeSet → M.Adj u v)
    {x y : α} (hxy : x ≠ y) :
    Nonempty ({ p : (i : Fin k) × Fin (W i).blocks.length //
        2 ≤ ((W p.1).blocks[p.2.1]'p.2.2).edges.length ∧
          s(((W p.1).blocks[p.2.1]'p.2.2).fst, ((W p.1).blocks[p.2.1]'p.2.2).snd) = s(x, y) } ≃
      matchingSetA G H c M x y) := by
  classical
  let B := { p : (i : Fin k) × Fin (W i).blocks.length //
    2 ≤ ((W p.1).blocks[p.2.1]'p.2.2).edges.length ∧
      s(((W p.1).blocks[p.2.1]'p.2.2).fst, ((W p.1).blocks[p.2.1]'p.2.2).snd) = s(x, y) }
  have hclass : ∀ (i : Fin k) (r s : ℕ) (hr : r < (W i).blocks.length)
      (hs : s < (W i).blocks[r].edges.length),
      let b := (W i).blocks[r]
      let e := b.edges[s]
      have hl : G.IsLink e b.fst b.snd := b.isLink_mem e (List.getElem_mem hs)
      (s = 0 ↔ ⟨e, hl.inc_left⟩ ∈ (matchingAt G H c M b.fst).support) ∧
        (s + 1 = b.edges.length ↔ ⟨e, hl.inc_right⟩ ∈ (matchingAt G H c M b.snd).support) :=
    fun i r s hr hs ↦
      block_edge_classification (W i) (hW i).1 (hW i).2.1 (hW i).2.2 hM (hM_adj i) hr hs
  let fVal : B → β := fun p ↦ mapMultiBlockEdgeVal k W x ⟨p.1, p.2.1, y, p.2.2⟩
  have hf_memA : ∀ p : B, fVal p ∈ matchingSetA G H c M x y := by
    intro ⟨⟨i, r, hr⟩, hlen, hsym⟩
    change mapMultiBlockEdgeVal k W x ⟨⟨i, ⟨r, hr⟩⟩, hlen, y, hsym⟩ ∈ matchingSetA G H c M x y
    dsimp only at hlen hsym ⊢
    by_cases hbx : ((W i).blocks[r]'hr).fst = x
    · have h0 : (0 : ℕ) < ((W i).blocks[r]'hr).edges.length := by omega
      have hval_eq : mapMultiBlockEdgeVal k W x ⟨⟨i, ⟨r, hr⟩⟩, hlen, y, hsym⟩ =
          ((W i).blocks[r]'hr).edges[0]'h0 := by
        dsimp only [mapMultiBlockEdgeVal]; simp only [hbx, ↓reduceIte]
      rw [hval_eq]
      have hl : G.IsLink (((W i).blocks[r]'hr).edges[0]'h0)
          ((W i).blocks[r]'hr).fst ((W i).blocks[r]'hr).snd :=
        ((W i).blocks[r]'hr).isLink_mem _ (List.getElem_mem h0)
      have hby : ((W i).blocks[r]'hr).snd = y := (Sym2.eq_iff.mp hsym).elim (·.2)
        (fun h ↦ absurd (hbx.symm.trans h.1) hxy)
      have hc := hclass i r 0 hr h0
      have hlxy : G.IsLink (((W i).blocks[r]'hr).edges[0]'h0) x y := by
        rw [← hbx, ← hby]; exact hl
      refine ⟨hlxy,
        (mem_matchingAt_support_cast hbx _ _).mp (hc.1.mp rfl),
        fun hy ↦ absurd ((mem_matchingAt_support_cast hby.symm _ _).mp hy)
          (mt hc.2.mpr (by omega))⟩
    · have hlt : ((W i).blocks[r]'hr).edges.length - 1 < ((W i).blocks[r]'hr).edges.length := by
        omega
      have hval_eq : mapMultiBlockEdgeVal k W x ⟨⟨i, ⟨r, hr⟩⟩, hlen, y, hsym⟩ =
          ((W i).blocks[r]'hr).edges[((W i).blocks[r]'hr).edges.length - 1]'hlt := by
        dsimp only [mapMultiBlockEdgeVal]; simp only [hbx, ↓reduceIte]
      rw [hval_eq]
      have hl : G.IsLink (((W i).blocks[r]'hr).edges[((W i).blocks[r]'hr).edges.length - 1]'hlt)
          ((W i).blocks[r]'hr).fst ((W i).blocks[r]'hr).snd :=
        ((W i).blocks[r]'hr).isLink_mem _ (List.getElem_mem hlt)
      have hpair : ((W i).blocks[r]'hr).fst = y ∧ ((W i).blocks[r]'hr).snd = x :=
        (Sym2.eq_iff.mp hsym).elim (fun h ↦ absurd h.1 hbx) id
      have hc := hclass i r (((W i).blocks[r]'hr).edges.length - 1) hr hlt
      have hlxy : G.IsLink (((W i).blocks[r]'hr).edges[((W i).blocks[r]'hr).edges.length - 1]'hlt)
          x y := by
        rw [← hpair.2, ← hpair.1]; exact hl.symm
      refine ⟨hlxy,
        (mem_matchingAt_support_cast hpair.2 _ _).mp (hc.2.mp (by omega)),
        fun hy ↦ absurd ((mem_matchingAt_support_cast hpair.1.symm _ _).mp hy)
          (mt hc.1.mpr (by omega))⟩
  let f : B → matchingSetA G H c M x y := fun p ↦ ⟨fVal p, hf_memA p⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ heq
    have hval : fVal p₁ = fVal p₂ := congrArg Subtype.val heq
    have hm1 : fVal p₁ ∈ ((W p₁.1.1).blocks[p₁.1.2.1]'p₁.1.2.2).edges :=
      mapMultiBlockEdgeVal_mem k W x ⟨p₁.1, p₁.2.1, y, p₁.2.2⟩
    have hm2 : fVal p₂ ∈ ((W p₂.1.1).blocks[p₂.1.2.1]'p₂.1.2.2).edges :=
      mapMultiBlockEdgeVal_mem k W x ⟨p₂.1, p₂.2.1, y, p₂.2.2⟩
    have he1 : fVal p₁ ∈ (W p₁.1.1).edges := by
      rw [DynamicHWalk.edges_def, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hm1⟩
    have he2 : fVal p₂ ∈ (W p₂.1.1).edges := by
      rw [DynamicHWalk.edges_def, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hm2⟩
    have hi : p₁.1.1 = p₂.1.1 := by
      by_contra hne
      rw [hval] at he1
      exact hdisj hne he1 he2
    rcases p₁ with ⟨⟨i₁, r₁⟩, hp₁⟩
    rcases p₂ with ⟨⟨i₂, r₂⟩, hp₂⟩
    dsimp only at hi; subst hi
    have hr : r₁ = r₂ := by
      by_contra hne
      rw [hval] at hm1
      exact disjoint_blocks_edges_of_isTrail (W i₁) (hW i₁).1 r₁.2 r₂.2 (fun h ↦ hne (Fin.ext h))
        hm1 hm2
    subst hr; rfl
  have hf_surj : Function.Surjective f := by
    intro ⟨e, hl, hx_sat, hy_unsat⟩
    obtain ⟨i, hei⟩ := hcov e hl.edge_mem
    obtain ⟨r, hr, s, hs, rfl⟩ := exists_block_edge_of_mem_edges hei
    have hl' : G.IsLink ((W i).blocks[r].edges[s]) (W i).blocks[r].fst (W i).blocks[r].snd :=
      (W i).blocks[r].isLink_mem _ (List.getElem_mem hs)
    have hs_sym : s((W i).blocks[r].fst, (W i).blocks[r].snd) = s(x, y) :=
      Sym2.eq_iff.mpr (hl'.eq_and_eq_or_eq_and_eq hl)
    have hc := hclass i r s hr hs
    rcases Sym2.eq_iff.mp hs_sym with ⟨hbx, hby⟩ | ⟨hby, hbx⟩
    · have hs0 : s = 0 := hc.1.mpr ((mem_matchingAt_support_cast hbx.symm _ _).mp hx_sat)
      have hns : s + 1 ≠ (W i).blocks[r].edges.length := fun hbad ↦
        hy_unsat ((mem_matchingAt_support_cast hby _ _).mp (hc.2.mp hbad))
      have hlen : 2 ≤ (W i).blocks[r].edges.length := by omega
      refine ⟨⟨⟨i, ⟨r, hr⟩⟩, hlen, hs_sym⟩, Subtype.ext ?_⟩
      change mapMultiBlockEdgeVal k W x _ = (W i).blocks[r].edges[s]
      dsimp only [mapMultiBlockEdgeVal]
      simp only [hbx, ↓reduceIte, hs0]
    · have hlast : s + 1 = (W i).blocks[r].edges.length :=
        hc.2.mpr ((mem_matchingAt_support_cast hbx.symm _ _).mp hx_sat)
      have hs0 : s ≠ 0 := fun hbad ↦
        hy_unsat ((mem_matchingAt_support_cast hby _ _).mp (hc.1.mp hbad))
      have hlen : 2 ≤ (W i).blocks[r].edges.length := by omega
      have hne_bx : (W i).blocks[r].fst ≠ x := by rw [hby]; exact hxy.symm
      refine ⟨⟨⟨i, ⟨r, hr⟩⟩, hlen, hs_sym⟩, Subtype.ext ?_⟩
      change mapMultiBlockEdgeVal k W x _ = (W i).blocks[r].edges[s]
      dsimp only [mapMultiBlockEdgeVal]
      simp only [hne_bx, ↓reduceIte]
      have hs_eq : (W i).blocks[r].edges.length - 1 = s := by omega
      simp only [hs_eq]
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

private theorem forward_theo4 [G.Loopless] [Finite E(G)] (hE : E(G).Nonempty)
    (k : ℕ) (W : Fin k → DynamicHWalk G H c)
    (hW : ∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (W i).edges (W j).edges)
    (hcov : ∀ e ∈ E(G), ∃ i, e ∈ (W i).edges) :
    ∃ M : (L2H G H c).Subgraph, M.IsMatching ∧ M.edgeSet.Nonempty ∧
      ∀ x y : α, (parallelEdges G x y).Nonempty →
        matchingSetC G H c M x y = parallelEdges G x y ∨
          ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
            1 ≤ (matchingSetA G H c M x y).ncard ∧
            (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard) := by
  classical
  let W' : Fin k → DynamicHWalk G H c := fun i ↦
    (W i).rotateToVert (hW i).2.1 (hW i).2.2 (W i).fst
      ⟨(W i).headBlock, (W i).headBlock_def.symm ▸ List.head_mem (W i).blocks_ne_nil,
        (W i).fst_def.symm⟩
  have hW' : ∀ i, (W' i).IsTrail ∧ (W' i).IsClosed ∧ (W' i).fst = (W' i).snd := fun i ↦
    ⟨((W i).rotateToVert_isTrail_iff _ _ _ _).mpr (hW i).1,
     (W i).rotateToVert_isClosed _ _ _ _,
     ((W i).rotateToVert_fst _ _ _ _).trans ((W i).rotateToVert_snd _ _ _ _).symm⟩
  have hperm : ∀ i, (W' i).edges.Perm (W i).edges :=
    fun i ↦ (W i).rotateToVert_edges_perm _ _ _ _
  have hdisj' : Pairwise fun i j ↦ List.Disjoint (W' i).edges (W' j).edges := fun i j hij e h1 h2 ↦
    hdisj hij ((hperm i).mem_iff.mp h1) ((hperm j).mem_iff.mp h2)
  have hcov' : ∀ e ∈ E(G), ∃ i, e ∈ (W' i).edges := fun e he ↦
    let ⟨i, hi⟩ := hcov e he; ⟨i, (hperm i).mem_iff.mpr hi⟩
  obtain ⟨M, hM, _, hM_adj⟩ :=
    perfectMatching_of_partition k W' (fun i ↦ ⟨(hW' i).1, (hW' i).2.1⟩) hdisj' hcov'
  have hMne : M.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hE
    obtain ⟨x, _, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨w, hw, -⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM ⟨x, e, hlink.inc_left⟩
    exact ⟨s(⟨x, e, hlink.inc_left⟩, w), hw⟩
  refine ⟨M, hM.1, hMne, fun x y hne ↦ ?_⟩
  have hxy : x ≠ y := ne_of_nonempty_parallelEdges hne
  have hM_sub : ∀ i u v, s(u, v) ∈ (trailToCycle (W' i) (hW' i).1 (hW' i).2.1).edgeSet →
      s(u, v) ∉ (jointMatching G H c).edgeSet → M.Adj u v :=
    fun i u v h1 h2 ↦ (hM_adj u v).mpr ⟨i, h1, h2⟩
  obtain ⟨eA⟩ := matchingSetA_equiv_multiBlocks k W' hW' hdisj' hcov' hM.1 hM_sub hxy
  obtain ⟨eB⟩ := matchingSetA_equiv_multiBlocks k W' hW' hdisj' hcov' hM.1 hM_sub hxy.symm
  let B := { p : (i : Fin k) × Fin (W' i).blocks.length //
    2 ≤ ((W' p.1).blocks[p.2.1]'p.2.2).edges.length ∧
      s(((W' p.1).blocks[p.2.1]'p.2.2).fst, ((W' p.1).blocks[p.2.1]'p.2.2).snd) = s(x, y) }
  let B' := { p : (i : Fin k) × Fin (W' i).blocks.length //
    2 ≤ ((W' p.1).blocks[p.2.1]'p.2.2).edges.length ∧
      s(((W' p.1).blocks[p.2.1]'p.2.2).fst, ((W' p.1).blocks[p.2.1]'p.2.2).snd) = s(y, x) }
  let eSwap : B ≃ B' :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.trans Sym2.eq_swap⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.trans Sym2.eq_swap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eB_sw : B ≃ matchingSetB G H c M x y := eSwap.trans (eB.trans
    { toFun := fun a ↦ ⟨a.1, by rw [matchingSetB_eq_matchingSetA_swap]; exact a.2⟩
      invFun := fun b ↦ ⟨b.1, by rw [← matchingSetB_eq_matchingSetA_swap]; exact b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
  by_cases hB_emp : IsEmpty B
  · left
    refine Subset.antisymm (matchingSetC_subset_parallelEdges _ _ _ _ _ _) fun e he ↦ ?_
    obtain ⟨i, hei⟩ := hcov' e he.edge_mem
    obtain ⟨r, hr, s, hs, rfl⟩ := exists_block_edge_of_mem_edges hei
    have hl' : G.IsLink ((W' i).blocks[r].edges[s]) (W' i).blocks[r].fst (W' i).blocks[r].snd :=
      (W' i).blocks[r].isLink_mem _ (List.getElem_mem hs)
    have hsym : s((W' i).blocks[r].fst, (W' i).blocks[r].snd) = s(x, y) :=
      Sym2.eq_iff.mpr (hl'.eq_and_eq_or_eq_and_eq he)
    have hlen1 : (W' i).blocks[r].edges.length = 1 := by
      have hpos : 1 ≤ (W' i).blocks[r].edges.length :=
        List.length_pos_of_ne_nil (W' i).blocks[r].edges_ne_nil
      by_contra hne1
      exact hB_emp.false ⟨⟨i, ⟨r, hr⟩⟩, by dsimp; omega, hsym⟩
    have hc := block_edge_classification (W' i) (hW' i).1 (hW' i).2.1 (hW' i).2.2 hM.1
      (hM_sub i) hr hs
    have hs0 : s = 0 := by omega
    have hsl : s + 1 = (W' i).blocks[r].edges.length := by omega
    rcases Sym2.eq_iff.mp hsym with ⟨hbx, hby⟩ | ⟨hby, hbx⟩
    · exact ⟨he, (mem_matchingAt_support_cast hbx _ _).mp (hc.1.mp hs0),
        (mem_matchingAt_support_cast hby _ _).mp (hc.2.mp hsl)⟩
    · exact ⟨he, (mem_matchingAt_support_cast hbx _ _).mp (hc.2.mp hsl),
        (mem_matchingAt_support_cast hby _ _).mp (hc.1.mp hs0)⟩
  · right
    rw [not_isEmpty_iff] at hB_emp
    have hcardA : (matchingSetA G H c M x y).ncard = Fintype.card B := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr eA, Nat.card_eq_fintype_card]
    have hcardB : (matchingSetB G H c M x y).ncard = Fintype.card B := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr eB_sw, Nat.card_eq_fintype_card]
    have hpos : 1 ≤ Fintype.card B := Fintype.card_pos
    have hC_ssub : matchingSetC G H c M x y ⊂ parallelEdges G x y := by
      refine ssubset_iff_subset_ne.mpr
        ⟨matchingSetC_subset_parallelEdges _ _ _ _ _ _, fun heq ↦ ?_⟩
      exact Set.disjoint_left.mp (disjoint_matchingSetA_matchingSetC G H c M x y)
        (eA hB_emp.some).2 (heq ▸ matchingSetA_subset_parallelEdges _ _ _ _ _ _ (eA hB_emp.some).2)
    have hfinE : (parallelEdges G x y).Finite :=
      (Set.toFinite E(G)).subset (parallelEdges_subset_edgeSet G x y)
    exact ⟨Set.ncard_lt_ncard hC_ssub hfinE, by omega, hcardA.trans hcardB.symm⟩

private noncomputable def sumEquivUnion {X : Type*} {U V : Set X} (hUV : Disjoint U V) :
    U ⊕ V ≃ (U ∪ V : Set X) where
  toFun
    | .inl u => ⟨u.1, Set.mem_union_left V u.2⟩
    | .inr v => ⟨v.1, Set.mem_union_right U v.2⟩
  invFun w := by
    classical
    exact if h : w.1 ∈ U then .inl ⟨w.1, h⟩ else .inr ⟨w.1, w.2.resolve_left h⟩
  left_inv x := by
    classical
    rcases x with ⟨u, hu⟩ | ⟨v, hv⟩
    · simp [hu]
    · have hnv : v ∉ U := fun h ↦ Set.disjoint_left.mp hUV h hv
      simp [hnv]
  right_inv w := by
    classical
    rcases w with ⟨w, hw⟩; dsimp only; split_ifs <;> rfl

private def bipartiteMatchingOfEquiv {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (f : s ≃ t) (hadj : ∀ v : s, G.Adj v (f v)) : G.Subgraph where
  verts := s ∪ t
  Adj v w := (∃ hv : v ∈ s, (f ⟨v, hv⟩ : V) = w) ∨ (∃ hw : w ∈ s, (f ⟨w, hw⟩ : V) = v)
  adj_sub := by rintro _ _ (⟨hv, rfl⟩ | ⟨hw, rfl⟩); exacts [hadj ⟨_, hv⟩, (hadj ⟨_, hw⟩).symm]
  edge_vert := by rintro _ _ (⟨hv, _⟩ | ⟨hw, rfl⟩); exacts [Or.inl hv, Or.inr (f ⟨_, hw⟩).2]
  symm := ⟨by rintro _ _ (⟨hv, hvw⟩ | ⟨hw, hwv⟩); exacts [Or.inr ⟨hv, hvw⟩, Or.inl ⟨hw, hwv⟩]⟩

private theorem bipartiteMatchingOfEquiv_isMatching {V : Type*} {G : SimpleGraph V}
    {s t : Set V} (h : Disjoint s t) (f : s ≃ t) (hadj : ∀ v : s, G.Adj v (f v)) :
    (bipartiteMatchingOfEquiv f hadj).IsMatching := by
  intro v hv
  rcases hv with hl | hr
  · refine ⟨(f ⟨v, hl⟩).1, Or.inl ⟨hl, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨_, rfl⟩ | ⟨hy, hfy⟩
    · rfl
    · exact (Set.disjoint_left.mp h hl (hfy ▸ (f ⟨y, hy⟩).2)).elim
  · refine ⟨(f.symm ⟨v, hr⟩).1, Or.inr ⟨(f.symm ⟨v, hr⟩).2, by simp⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨hy, _⟩ | ⟨_, rfl⟩
    · exact (Set.disjoint_left.mp h hy hr).elim
    · simp

private def localMatchingUnion (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H))
    (M : (L2H G H c).Subgraph) : (L2H G H c).Subgraph :=
  ⨆ x : α, (matchingAt G H c M x).map (transitionGraphEmb G H c x).toHom

private theorem localMatchingUnion_isMatching {M : (L2H G H c).Subgraph} (hM : M.IsMatching) :
    (localMatchingUnion G H c M).IsMatching := by
  refine SimpleGraph.Subgraph.IsMatching.iSup
    (fun x ↦ (IsMatching.matchingAt hM x).map _ (transitionGraphEmb G H c x).injective) ?_
  intro x y hxy
  refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
  rcases hu1 with ⟨_, _, _, _, h1, _⟩
  rcases hu2 with ⟨_, _, _, _, h2, _⟩
  exact hxy ((congrArg L2Vert.fst h1).trans (congrArg L2Vert.fst h2).symm)

private theorem localMatchingUnion_adj_fst_eq {M : (L2H G H c).Subgraph} {u v : L2Vert G}
    (h : (localMatchingUnion G H c M).Adj u v) : u.fst = v.fst := by
  rw [localMatchingUnion, SimpleGraph.Subgraph.iSup_adj] at h
  obtain ⟨x, _, _, _, rfl, rfl⟩ := h
  rfl

private theorem mem_localMatchingUnion_support_iff {M : (L2H G H c).Subgraph} (u : L2Vert G) :
    u ∈ (localMatchingUnion G H c M).support ↔
      ⟨u.edge, u.inc⟩ ∈ (matchingAt G H c M u.fst).support := by
  constructor
  · rintro ⟨w, hw⟩
    change (localMatchingUnion G H c M).Adj u w at hw
    rw [localMatchingUnion, SimpleGraph.Subgraph.iSup_adj] at hw
    obtain ⟨x, a, b, hab, hax, _⟩ := hw
    have hux : u.fst = x := (congrArg L2Vert.fst hax).symm
    subst hux
    exact ⟨b, (Subtype.ext (congrArg L2Vert.edge hax) : a = ⟨u.edge, u.inc⟩) ▸ hab⟩
  · rintro ⟨b, hb⟩
    refine ⟨transitionGraphEmb G H c u.fst b, ?_⟩
    change (localMatchingUnion G H c M).Adj u _
    rw [localMatchingUnion, SimpleGraph.Subgraph.iSup_adj]
    exact ⟨u.fst, ⟨u.edge, u.inc⟩, b, hb, L2Vert.ext rfl rfl, rfl⟩

private def cyclicShiftEquiv (t s : ℕ) (ht : 1 ≤ t) (hs : 0 < s) :
    Fin t ⊕ Fin s ≃ Fin t ⊕ Fin s where
  toFun
    | .inl i => if i.1 = 0 then .inr ⟨0, hs⟩ else .inl i
    | .inr j => if h : j.1 + 1 < s then .inr ⟨j.1 + 1, h⟩ else .inl ⟨0, ht⟩
  invFun
    | .inl i => if i.1 = 0 then .inr ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩ else .inl i
    | .inr j => if j.1 = 0 then .inl ⟨0, ht⟩ else .inr ⟨j.1 - 1, by omega⟩
  left_inv z := by
    rcases z with ⟨i, hi⟩ | ⟨j, hj⟩ <;> dsimp only
    · by_cases h0 : i = 0
      · subst h0; rfl
      · simp only [h0, ↓reduceIte]
    · by_cases hlt : j + 1 < s
      · simp only [hlt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rfl
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv z := by
    rcases z with ⟨i, hi⟩ | ⟨j, hj⟩ <;> dsimp only
    · by_cases h0 : i = 0
      · subst h0
        have hlt : ¬ (s - 1 + 1 < s) := by omega
        simp only [↓reduceIte, hlt, ↓reduceDIte]
      · simp only [h0, ↓reduceIte]
    · by_cases h0 : j = 0
      · subst h0; rfl
      · simp only [h0, ↓reduceIte]
        have hlt : j - 1 + 1 < s := by omega
        simp only [hlt, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private theorem crossMatching_exists [Finite E(G)] [G.Loopless] {M : (L2H G H c).Subgraph}
    (hcond : ∀ x y : α, (parallelEdges G x y).Nonempty →
      matchingSetC G H c M x y = parallelEdges G x y ∨
        ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
          1 ≤ (matchingSetA G H c M x y).ncard ∧
          (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard))
    (p : Sym2 α) :
    let x := p.out.1; let y := p.out.2
    let A := matchingSetA G H c M x y; let B := matchingSetB G H c M x y
    let C := matchingSetC G H c M x y; let D := matchingSetD G H c M x y
    ∃ Np : (L2H G H c).Subgraph, Np.IsMatching ∧
      (∀ u v : L2Vert G, Np.Adj u v → s(u.fst, v.fst) = p ∧ u.edge ≠ v.edge) ∧
      (∀ u : L2Vert G, u ∈ Np.support → u.edge ∈ parallelEdges G x y ∧
        ((u.fst = x ∧ u.edge ∈ B ∪ D) ∨ (u.fst = y ∧ u.edge ∈ A ∪ D))) ∧
      ((¬ p.IsDiag ∧ (parallelEdges G x y).Nonempty ∧ C ≠ parallelEdges G x y) →
        (∀ u : L2Vert G, (u.fst = x ∧ u.edge ∈ B ∪ D) ∨ (u.fst = y ∧ u.edge ∈ A ∪ D) →
          u ∈ Np.verts) ∧
        ∃ (s : ℕ) (eD : Fin s ≃ D), ∀ (e₁ e₂ : β) (he₁ : G.Inc e₁ y) (he₂ : G.Inc e₂ x)
          (hd₁ : e₁ ∈ D) (hd₂ : e₂ ∈ D),
          Np.Adj ⟨y, e₁, he₁⟩ ⟨x, e₂, he₂⟩ →
            (eD.symm ⟨e₂, hd₂⟩).1 = (eD.symm ⟨e₁, hd₁⟩).1 + 1) := by
  classical
  intro x y A B C D
  by_cases hact : ¬ p.IsDiag ∧ (parallelEdges G x y).Nonempty ∧ C ≠ parallelEdges G x y
  · obtain ⟨hnd, hne, hCne⟩ := hact
    have hxy : x ≠ y := ne_of_nonempty_parallelEdges hne
    have hcond_xy := (hcond x y hne).resolve_left hCne
    have ht_pos : 1 ≤ A.ncard := hcond_xy.2.1
    have hAB : A.ncard = B.ncard := hcond_xy.2.2
    let t := A.ncard; let s := D.ncard
    have hEfin := Set.toFinite E(G)
    have hAfin : A.Finite := hEfin.subset
      ((matchingSetA_subset_parallelEdges G H c M x y).trans (parallelEdges_subset_edgeSet G x y))
    have hBfin : B.Finite := hEfin.subset
      ((matchingSetB_subset_parallelEdges G H c M x y).trans (parallelEdges_subset_edgeSet G x y))
    have hDfin : D.Finite := hEfin.subset
      ((matchingSetD_subset_parallelEdges G H c M x y).trans (parallelEdges_subset_edgeSet G x y))
    let _ : Fintype A := hAfin.fintype
    let _ : Fintype B := hBfin.fintype
    let _ : Fintype D := hDfin.fintype
    let eA : Fin t ≃ A := (Fintype.equivFin A |>.trans
      (finCongr (Fintype.card_eq_nat_card.trans (Nat.card_coe_set_eq A)))).symm
    let eB : Fin t ≃ B := (Fintype.equivFin B |>.trans
      (finCongr (Fintype.card_eq_nat_card.trans ((Nat.card_coe_set_eq B).trans hAB.symm)))).symm
    let eD : Fin s ≃ D := (Fintype.equivFin D |>.trans
      (finCongr (Fintype.card_eq_nat_card.trans (Nat.card_coe_set_eq D)))).symm
    let σ : Fin t ⊕ Fin s ≃ Fin t ⊕ Fin s :=
      if hs : 0 < s then cyclicShiftEquiv t s ht_pos hs else Equiv.refl _
    let ψ : (A ∪ D : Set β) ≃ (B ∪ D : Set β) :=
      (sumEquivUnion (disjoint_matchingSetA_matchingSetD G H c M x y)).symm.trans
        ((Equiv.sumCongr eA.symm eD.symm).trans (σ.trans ((Equiv.sumCongr eB eD).trans
          (sumEquivUnion (disjoint_matchingSetB_matchingSetD G H c M x y)))))
    let Sy : Set (L2Vert G) := { v | v.fst = y ∧ v.edge ∈ A ∪ D }
    let Sx : Set (L2Vert G) := { u | u.fst = x ∧ u.edge ∈ B ∪ D }
    have hSy_sub : ∀ e ∈ A ∪ D, G.IsLink e x y := fun _ he ↦
      he.elim (matchingSetA_subset_parallelEdges _ _ _ _ _ _ ·)
        (matchingSetD_subset_parallelEdges _ _ _ _ _ _ ·)
    have hSx_sub : ∀ e ∈ B ∪ D, G.IsLink e x y := fun _ he ↦
      he.elim (matchingSetB_subset_parallelEdges _ _ _ _ _ _ ·)
        (matchingSetD_subset_parallelEdges _ _ _ _ _ _ ·)
    let eSy : Sy ≃ (A ∪ D : Set β) :=
      { toFun := fun v ↦ ⟨v.1.edge, v.2.2⟩
        invFun := fun e ↦ ⟨⟨y, e.1, (hSy_sub e.1 e.2).inc_right⟩, rfl, e.2⟩
        left_inv := fun v ↦ Subtype.ext (L2Vert.ext v.2.1.symm rfl)
        right_inv := fun _ ↦ rfl }
    let eSx : Sx ≃ (B ∪ D : Set β) :=
      { toFun := fun u ↦ ⟨u.1.edge, u.2.2⟩
        invFun := fun e ↦ ⟨⟨x, e.1, (hSx_sub e.1 e.2).inc_left⟩, rfl, e.2⟩
        left_inv := fun u ↦ Subtype.ext (L2Vert.ext u.2.1.symm rfl)
        right_inv := fun _ ↦ rfl }
    let φ : Sy ≃ Sx := eSy.trans (ψ.trans eSx.symm)
    have hφ_ne : ∀ v : Sy, v.1.edge ≠ (φ v).1.edge := fun v ↦ by
      change v.1.edge ≠ (ψ ⟨v.1.edge, v.2.2⟩).1
      by_cases hs : 0 < s
      · have hσ : σ = cyclicShiftEquiv t s ht_pos hs := dite_eq_left_of_eq_true (eq_true hs)
        rcases v.2.2 with hA | hD
        · intro heq
          have hmem := (ψ ⟨v.1.edge, v.2.2⟩).2; rw [← heq] at hmem
          rcases hmem with hB | hD'
          · exact Set.disjoint_left.mp (disjoint_matchingSetA_matchingSetB G H c M x y) hA hB
          · exact Set.disjoint_left.mp (disjoint_matchingSetA_matchingSetD G H c M x y) hA hD'
        · have hdisjAD := disjoint_matchingSetA_matchingSetD G H c M x y
          have hnotA : v.1.edge ∉ matchingSetA G H c M x y :=
            fun ha ↦ Set.disjoint_left.mp hdisjAD ha hD
          have hsym_eq : (sumEquivUnion hdisjAD).symm ⟨v.1.edge, v.2.2⟩ = .inr ⟨v.1.edge, hD⟩ := by
            dsimp only [sumEquivUnion, Equiv.coe_fn_symm_mk]
            simp only [hnotA, ↓reduceDIte]
          dsimp only [ψ, Equiv.trans_apply]
          simp only [hsym_eq, Equiv.sumCongr_apply, Sum.map_inr, hσ]
          dsimp only [cyclicShiftEquiv, Equiv.coe_fn_mk]
          split_ifs with hj_lt
          · simp only [Sum.map_inr, sumEquivUnion, Equiv.coe_fn_mk]
            intro heq
            have h1 : (⟨v.1.edge, hD⟩ : D) =
                eD ⟨(eD.symm ⟨v.1.edge, hD⟩).1 + 1, hj_lt⟩ := Subtype.ext heq
            have hjeq := congrArg Fin.val (eD.symm_apply_eq.mpr h1)
            dsimp at hjeq; omega
          · simp only [Sum.map_inl, sumEquivUnion, Equiv.coe_fn_mk]
            intro heq
            exact Set.disjoint_left.mp (disjoint_matchingSetB_matchingSetD G H c M x y)
              (heq ▸ (eB ⟨0, ht_pos⟩).2) hD
      · have hD_emp : D = ∅ := (Set.ncard_eq_zero hDfin).mp (by omega)
        have hA : v.1.edge ∈ A := v.2.2.resolve_right (by simp [hD_emp])
        have hB : (ψ ⟨v.1.edge, v.2.2⟩).1 ∈ B :=
          (ψ ⟨v.1.edge, v.2.2⟩).2.resolve_right (by simp [hD_emp])
        exact fun heq ↦ Set.disjoint_left.mp (disjoint_matchingSetA_matchingSetB G H c M x y) hA
          (heq ▸ hB)
    have hadj : ∀ v : Sy, (L2H G H c).Adj v.1 (φ v).1 := fun v ↦ by
      have hne_fst : v.1.fst ≠ (φ v).1.fst := by rw [v.2.1, (φ v).2.1]; exact hxy.symm
      refine (l2H_adj_iff_isLink_of_fst_ne hne_fst).mpr ?_
      rw [v.2.1, (φ v).2.1]
      exact ⟨(hSy_sub _ v.2.2).symm, (hSx_sub _ (φ v).2.2).symm⟩
    have hdisj_Sy_Sx : Disjoint Sy Sx := Set.disjoint_left.mpr fun u hu1 hu2 ↦
      hxy.symm (hu1.1.symm.trans hu2.1)
    let Np := bipartiteMatchingOfEquiv φ hadj
    have hp_xy : s(x, y) = p := by
      change Quot.mk _ (p.out.1, p.out.2) = p
      rw [Prod.mk.eta]
      exact p.out_eq
    refine ⟨Np, bipartiteMatchingOfEquiv_isMatching hdisj_Sy_Sx φ hadj, ?_, ?_,
      fun _ ↦ ⟨?_, s, eD, ?_⟩⟩
    · intro u v huv
      rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨by rw [hu.1, (φ ⟨u, hu⟩).2.1, Sym2.eq_swap, hp_xy], hφ_ne ⟨u, hu⟩⟩
      · exact ⟨by rw [hv.1, (φ ⟨v, hv⟩).2.1, hp_xy], (hφ_ne ⟨v, hv⟩).symm⟩
    · intro u hu
      rcases Np.support_subset_verts hu with hy' | hx'
      · exact ⟨hSy_sub _ hy'.2, Or.inr hy'⟩
      · exact ⟨hSx_sub _ hx'.2, Or.inl hx'⟩
    · intro u hu; rcases hu with hx' | hy'; exacts [Or.inr hx', Or.inl hy']
    · intro e₁ e₂ he₁ he₂ hd₁ hd₂ hNp
      have hs : 0 < s := (Set.ncard_pos hDfin).mpr ⟨e₁, hd₁⟩
      have hσ : σ = cyclicShiftEquiv t s ht_pos hs := dite_eq_left_of_eq_true (eq_true hs)
      have hdisjAD := disjoint_matchingSetA_matchingSetD G H c M x y
      have hSy1 : (⟨y, e₁, he₁⟩ : L2Vert G) ∈ Sy := ⟨rfl, Or.inr hd₁⟩
      have hφ_eq : φ ⟨⟨y, e₁, he₁⟩, hSy1⟩ = ⟨⟨x, e₂, he₂⟩, ⟨rfl, Or.inr hd₂⟩⟩ := by
        rcases hNp with ⟨_, h1⟩ | ⟨hx_in, _⟩
        · exact Subtype.ext h1
        · exact (hxy hx_in.1).elim
      have he2_eq : (ψ ⟨e₁, Or.inr hd₁⟩).1 = e₂ := congrArg (fun u : Sx ↦ u.1.edge) hφ_eq
      have hnotA : e₁ ∉ matchingSetA G H c M x y :=
        fun ha ↦ Set.disjoint_left.mp hdisjAD ha hd₁
      have hsym_eq : (sumEquivUnion hdisjAD).symm ⟨e₁, Or.inr hd₁⟩ = .inr ⟨e₁, hd₁⟩ := by
        dsimp only [sumEquivUnion, Equiv.coe_fn_symm_mk]
        simp only [hnotA, ↓reduceDIte]
      dsimp only [ψ, Equiv.trans_apply] at he2_eq
      simp only [hsym_eq, Equiv.sumCongr_apply, Sum.map_inr, hσ] at he2_eq
      dsimp only [cyclicShiftEquiv, Equiv.coe_fn_mk] at he2_eq
      split_ifs at he2_eq with hj_lt
      · simp only [Sum.map_inr, sumEquivUnion, Equiv.coe_fn_mk] at he2_eq
        have h1 : (⟨e₂, hd₂⟩ : D) = eD ⟨(eD.symm ⟨e₁, hd₁⟩).1 + 1, hj_lt⟩ :=
          Subtype.ext he2_eq.symm
        exact congrArg Fin.val (eD.symm_apply_eq.mpr h1)
      · simp only [Sum.map_inl, sumEquivUnion, Equiv.coe_fn_mk] at he2_eq
        exact (Set.disjoint_left.mp (disjoint_matchingSetB_matchingSetD G H c M x y)
          (he2_eq ▸ (eB ⟨0, ht_pos⟩).2) hd₂).elim
  · exact ⟨⊥, fun _ hv ↦ (Set.notMem_empty _ hv).elim, fun _ _ h ↦ h.elim,
      fun _ hu ↦ (Set.notMem_empty _ (SimpleGraph.Subgraph.support_subset_verts _ hu)).elim,
      fun h ↦ (hact h).elim⟩

private theorem no_cyclic_succ_nat {m : ℕ} (hm : 0 < m) (g : Fin m → ℕ)
    (hstep : ∀ r : Fin m, g ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩ = g r + 1) : False := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r₀, _, hr₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m)) g Finset.univ_nonempty
  have h1 := hr₀ ⟨(r₀.1 + 1) % m, Nat.mod_lt _ hm⟩ (Finset.mem_univ _)
  have h2 := hstep r₀; omega

private theorem no_cyclic_pred_nat {m : ℕ} (hm : 0 < m) (g : Fin m → ℕ)
    (hstep : ∀ r : Fin m, g r = g ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩ + 1) : False := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r₀, _, hr₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin m)) g Finset.univ_nonempty
  have h1 := hr₀ ⟨(r₀.1 + 1) % m, Nat.mod_lt _ hm⟩ (Finset.mem_univ _)
  have h2 := hstep r₀; omega

private theorem backward_theo4 [G.Loopless] [Finite E(G)]
    {M : (L2H G H c).Subgraph} (hM : M.IsMatching)
    (hcond : ∀ x y : α, (parallelEdges G x y).Nonempty →
      matchingSetC G H c M x y = parallelEdges G x y ∨
        ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
          1 ≤ (matchingSetA G H c M x y).ncard ∧
          (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard)) :
    ∃ (k : ℕ) (W : Fin k → DynamicHWalk G H c),
      (∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock) ∧
      Pairwise (fun i j ↦ List.Disjoint (W i).edges (W j).edges) ∧
      (∀ e ∈ E(G), ∃ i, e ∈ (W i).edges) := by
  classical
  let N₀ := localMatchingUnion G H c M
  have hN₀_match : N₀.IsMatching := localMatchingUnion_isMatching hM
  obtain ⟨Np, hNp⟩ := Classical.axiomOfChoice (fun p : Sym2 α ↦ crossMatching_exists hcond p)
  let Ncross : (L2H G H c).Subgraph := ⨆ p : Sym2 α, Np p
  have hNp_pw : Pairwise fun p q : Sym2 α ↦ Disjoint (Np p).support (Np q).support := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun u hup huq ↦ hpq ?_
    have h1 := ((hNp p).2.2.1 u hup).1
    have h2 := ((hNp q).2.2.1 u huq).1
    rw [mem_parallelEdges_iff] at h1 h2
    have hp_eq : s(p.out.1, p.out.2) = p := by
      change Quot.mk _ (p.out.1, p.out.2) = p; rw [Prod.mk.eta]; exact p.out_eq
    have hq_eq : s(q.out.1, q.out.2) = q := by
      change Quot.mk _ (q.out.1, q.out.2) = q; rw [Prod.mk.eta]; exact q.out_eq
    rw [← hp_eq, ← hq_eq, Sym2.eq_iff]
    exact h1.eq_and_eq_or_eq_and_eq h2
  have hN₀_disj : Disjoint N₀.support Ncross.support := by
    refine Set.disjoint_left.mpr fun u hu₀ hu_cross ↦ ?_
    obtain ⟨w, hw⟩ := hu_cross
    change Ncross.Adj u w at hw
    rw [SimpleGraph.Subgraph.iSup_adj] at hw
    obtain ⟨p, hp⟩ := hw
    have hu₀' := (mem_localMatchingUnion_support_iff u).mp hu₀
    rcases ((hNp p).2.2.1 u ⟨w, hp⟩).2 with ⟨hux, hBD⟩ | ⟨huy, hAD⟩
    · have hinc : G.Inc u.edge p.out.1 := by rw [← hux]; exact u.inc
      have hu_x := (mem_matchingAt_support_cast hux u.inc hinc).mp hu₀'
      rcases hBD with ⟨_, _, hnot⟩ | ⟨_, hnot, _⟩ <;> exact hnot hu_x
    · have hinc : G.Inc u.edge p.out.2 := by rw [← huy]; exact u.inc
      have hu_y := (mem_matchingAt_support_cast huy u.inc hinc).mp hu₀'
      rcases hAD with ⟨_, _, hnot⟩ | ⟨_, _, hnot⟩ <;> exact hnot hu_y
  let N : (L2H G H c).Subgraph := N₀ ⊔ Ncross
  have hN_match : N.IsMatching :=
    hN₀_match.sup (SimpleGraph.Subgraph.IsMatching.iSup (fun p ↦ (hNp p).1) hNp_pw) hN₀_disj
  have hN_span : N.IsSpanning := by
    intro u
    have hlink := u.inc.isLink_other
    let p := s(u.fst, u.inc.other)
    have hnd : ¬ p.IsDiag := Sym2.mk_isDiag_iff.not.mpr hlink.ne
    have hsym : s(p.out.1, p.out.2) = s(u.fst, u.inc.other) := by
      change Quot.mk _ (p.out.1, p.out.2) = p; rw [Prod.mk.eta]; exact p.out_eq
    have hlink_out : G.IsLink u.edge p.out.1 p.out.2 := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hlink
      · rw [h1, h2]; exact hlink.symm
    have add_N₀ : ∀ z (hz : u.fst = z) (einc : G.Inc u.edge z),
        (⟨u.edge, einc⟩ : G.incidenceSet z) ∈ (matchingAt G H c M z).support → u ∈ N.verts :=
      fun z hz einc hs ↦ Or.inl (N₀.support_subset_verts
        ((mem_localMatchingUnion_support_iff u).mpr
          ((mem_matchingAt_support_cast hz.symm einc u.inc).mp hs)))
    by_cases hC : matchingSetC G H c M p.out.1 p.out.2 = parallelEdges G p.out.1 p.out.2
    · obtain ⟨_, hs1, hs2⟩ : u.edge ∈ matchingSetC G H c M p.out.1 p.out.2 := hC ▸ hlink_out
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact add_N₀ p.out.1 h1.symm _ hs1
      · exact add_N₀ p.out.2 h2.symm _ hs2
    · have hact := (hNp p).2.2.2 ⟨hnd, ⟨u.edge, hlink_out⟩, hC⟩
      have hu_mem : u.edge ∈ matchingSetA G H c M p.out.1 p.out.2 ∪
          matchingSetB G H c M p.out.1 p.out.2 ∪ matchingSetC G H c M p.out.1 p.out.2 ∪
          matchingSetD G H c M p.out.1 p.out.2 :=
        (matchingSet_union_eq_parallelEdges G H c M p.out.1 p.out.2) ▸ hlink_out
      have add_Np : ((u.fst = p.out.1 ∧ u.edge ∈ matchingSetB G H c M p.out.1 p.out.2 ∪
            matchingSetD G H c M p.out.1 p.out.2) ∨
          (u.fst = p.out.2 ∧ u.edge ∈ matchingSetA G H c M p.out.1 p.out.2 ∪
            matchingSetD G H c M p.out.1 p.out.2)) → u ∈ N.verts := fun h ↦ by
        refine Or.inr ?_
        rw [SimpleGraph.Subgraph.verts_iSup]
        exact Set.mem_iUnion.mpr ⟨p, hact.1 u h⟩
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · rcases hu_mem with ((hA | hB) | hC') | hD
        · exact add_N₀ p.out.1 h1.symm _ hA.choose_spec.1
        · exact add_Np (Or.inl ⟨h1.symm, Or.inl hB⟩)
        · exact add_N₀ p.out.1 h1.symm _ hC'.choose_spec.1
        · exact add_Np (Or.inl ⟨h1.symm, Or.inr hD⟩)
      · rcases hu_mem with ((hA | hB) | hC') | hD
        · exact add_Np (Or.inr ⟨h2.symm, Or.inl hA⟩)
        · exact add_N₀ p.out.2 h2.symm _ hB.choose_spec.1
        · exact add_N₀ p.out.2 h2.symm _ hC'.choose_spec.2
        · exact add_Np (Or.inr ⟨h2.symm, Or.inr hD⟩)
  have hN_disj : Disjoint N.edgeSet (jointMatching G H c).edgeSet := by
    rw [Set.disjoint_left]
    intro e heN heJ
    induction e using Sym2.ind with | _ u v =>
    rw [jointMatching_mem_edgeSet_iff] at heJ
    rcases SimpleGraph.Subgraph.sup_adj.mp heN with h0 | hc
    · exact heJ.1 (localMatchingUnion_adj_fst_eq h0)
    · rw [SimpleGraph.Subgraph.iSup_adj] at hc
      obtain ⟨p, hp⟩ := hc
      exact ((hNp p).2.1 u v hp).2 heJ.2
  obtain ⟨k, W, hdisj_W, hcov_W, _, hnonMJ, _⟩ :=
    partition_of_perfectMatching_disjoint ⟨hN_match, hN_span⟩ hN_disj
  have hno_single : ∀ i : Fin k, ¬ (W i).1.IsSingleBlock := by
    intro i hsingle
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ((DynamicHWalk.isSingleBlock_def _).mp hsingle)
    let m := b.edges.length
    have hm2 : 2 ≤ m := by
      have hlen := ((DynamicHWalk.isClosed_def (W i).1).mp (W i).2.2).1
      simpa [DynamicHWalk.edges_def, hb, m] using hlen
    have hm0 : 0 < m := by omega
    have hdarts_eq : (W i).1.darts = b.darts := by simp [DynamicHWalk.darts_eq_flatMap_darts, hb]
    have hdarts_len : (W i).1.darts.length = m := by rw [hdarts_eq, ParallelBlock.length_darts]
    have hne_bst : b.fst ≠ b.snd := b.headEdge_isLink.ne
    generalize hp_def : s(b.fst, b.snd) = p
    have hp_sym : s(p.out.1, p.out.2) = s(b.fst, b.snd) := by
      rw [hp_def]; change Quot.mk _ (p.out.1, p.out.2) = p; rw [Prod.mk.eta]; exact p.out_eq
    have hp_nd : ¬ p.IsDiag := by rw [← hp_def]; exact Sym2.mk_isDiag_iff.not.mpr hne_bst
    have hp_ne : (parallelEdges G p.out.1 p.out.2).Nonempty := by
      refine ⟨b.headEdge, ?_⟩
      rcases Sym2.eq_iff.mp hp_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact b.headEdge_isLink
      · rw [h1, h2]; exact b.headEdge_isLink.symm
    have hstep_adj : ∀ r : Fin m,
        let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ hm0⟩
        (Np p).Adj
          ⟨b.snd, b.edges[r.1], (b.isLink_mem _ (List.getElem_mem r.2)).inc_right⟩
          ⟨b.fst, b.edges[r'.1], (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left⟩ := by
      intro r r'
      have ht : r.1 < (W i).1.darts.length := by rw [hdarts_len]; exact r.2
      have hbd : r.1 < b.darts.length := by rw [ParallelBlock.length_darts]; exact r.2
      have hbdr' : r'.1 < b.darts.length := by rw [ParallelBlock.length_darts]; exact r'.2
      have hdt1 : (W i).1.darts[r.1]'ht = (b.fst, b.snd, b.edges[r.1]) := by
        rw [list_getElem_congr hdarts_eq rfl ht hbd]
        simp [ParallelBlock.darts_def]
      have hdt2 : (W i).1.darts[(r.1 + 1) % (W i).1.darts.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt ht)) = (b.fst, b.snd, b.edges[r'.1]) := by
        rw [list_getElem_congr hdarts_eq (by simp [hdarts_len, r'])
          (Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) hbdr']
        simp [ParallelBlock.darts_def]
      have hW_adj := adj_of_consec_darts (W i).1 (W i).2.1 (W i).2.2 N
        (fun u v h1 h2 ↦ hnonMJ i s(u, v) h1 h2) ht hdt1 hdt2
        (b.isLink_mem _ (List.getElem_mem r.2)).inc_right
        (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left
      rcases SimpleGraph.Subgraph.sup_adj.mp hW_adj with h0 | hc
      · exact (hne_bst.symm (localMatchingUnion_adj_fst_eq h0)).elim
      · rw [SimpleGraph.Subgraph.iSup_adj] at hc
        obtain ⟨q, hq⟩ := hc
        have hqp : q = p := (((hNp q).2.1 _ _ hq).1).symm.trans (Sym2.eq_swap.trans hp_def)
        exact hqp ▸ hq
    have hCne : matchingSetC G H c M p.out.1 p.out.2 ≠ parallelEdges G p.out.1 p.out.2 := by
      intro hCeq
      have hmem_supp : (⟨b.snd, b.edges[0],
          (b.isLink_mem _ (List.getElem_mem hm0)).inc_right⟩ : L2Vert G) ∈ (Np p).support :=
        ⟨_, hstep_adj ⟨0, hm0⟩⟩
      have he_C : b.edges[0] ∈ matchingSetC G H c M p.out.1 p.out.2 :=
        hCeq ▸ ((hNp p).2.2.1 _ hmem_supp).1
      rcases ((hNp p).2.2.1 _ hmem_supp).2 with ⟨_, hB | hD⟩ | ⟨_, hA | hD⟩
      · exact Set.disjoint_left.mp
          (disjoint_matchingSetB_matchingSetC G H c M p.out.1 p.out.2) hB he_C
      · exact Set.disjoint_left.mp
          (disjoint_matchingSetC_matchingSetD G H c M p.out.1 p.out.2) he_C hD
      · exact Set.disjoint_left.mp
          (disjoint_matchingSetA_matchingSetC G H c M p.out.1 p.out.2) hA he_C
      · exact Set.disjoint_left.mp
          (disjoint_matchingSetC_matchingSetD G H c M p.out.1 p.out.2) he_C hD
    obtain ⟨_, s, eD, heD⟩ := (hNp p).2.2.2 ⟨hp_nd, hp_ne, hCne⟩
    have hmem_D : ∀ r : Fin m, b.edges[r.1] ∈ matchingSetD G H c M p.out.1 p.out.2 := by
      intro r
      let r_prev : Fin m := ⟨(r.1 + (m - 1)) % m, Nat.mod_lt _ hm0⟩
      have hrp_next : (r_prev.1 + 1) % m = r.1 := by
        dsimp [r_prev]
        rw [Nat.mod_add_mod, show r.1 + (m - 1) + 1 = r.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
      have hsupp1 : (⟨b.snd, b.edges[r.1],
          (b.isLink_mem _ (List.getElem_mem r.2)).inc_right⟩ : L2Vert G) ∈ (Np p).support :=
        ⟨_, hstep_adj r⟩
      have hidx : b.edges[(r_prev.1 + 1) % m]'(Nat.mod_lt _ hm0) = b.edges[r.1] := by
        simp only [hrp_next]
      have hu_eq : (⟨b.fst, b.edges[(r_prev.1 + 1) % m]'(Nat.mod_lt _ hm0),
          (b.isLink_mem _ (List.getElem_mem (Nat.mod_lt _ hm0))).inc_left⟩ : L2Vert G) =
          ⟨b.fst, b.edges[r.1], (b.isLink_mem _ (List.getElem_mem r.2)).inc_left⟩ :=
        L2Vert.ext rfl hidx
      have hsupp2 : (⟨b.fst, b.edges[r.1],
          (b.isLink_mem _ (List.getElem_mem r.2)).inc_left⟩ : L2Vert G) ∈ (Np p).support :=
        ⟨_, hu_eq ▸ (hstep_adj r_prev).symm⟩
      have hc1 := ((hNp p).2.2.1 _ hsupp1).2
      have hc2 := ((hNp p).2.2.1 _ hsupp2).2
      have hAD : b.edges[r.1] ∈ matchingSetA G H c M p.out.1 p.out.2 ∪
          matchingSetD G H c M p.out.1 p.out.2 := by
        rcases Sym2.eq_iff.mp hp_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hc1.resolve_left fun h ↦ hne_bst (h.1.trans h1).symm).2
        · exact (hc2.resolve_left fun h ↦ hne_bst (h.1.trans h1)).2
      have hBD : b.edges[r.1] ∈ matchingSetB G H c M p.out.1 p.out.2 ∪
          matchingSetD G H c M p.out.1 p.out.2 := by
        rcases Sym2.eq_iff.mp hp_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hc2.resolve_right fun h ↦ hne_bst (h.1.trans h2)).2
        · exact (hc1.resolve_right fun h ↦ hne_bst (h.1.trans h2).symm).2
      rcases hAD with hA | hD
      · rcases hBD with hB | hD
        · exact (Set.disjoint_left.mp
            (disjoint_matchingSetA_matchingSetB G H c M p.out.1 p.out.2) hA hB).elim
        · exact hD
      · exact hD
    let g : Fin m → ℕ := fun r ↦ (eD.symm ⟨b.edges[r.1], hmem_D r⟩).1
    rcases Sym2.eq_iff.mp hp_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine no_cyclic_succ_nat hm0 g fun r ↦ ?_
      let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ hm0⟩
      have he₁ : G.Inc b.edges[r.1] p.out.2 := by
        rw [h2]; exact (b.isLink_mem _ (List.getElem_mem r.2)).inc_right
      have he₂ : G.Inc b.edges[r'.1] p.out.1 := by
        rw [h1]; exact (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left
      have hu1 : (⟨b.snd, b.edges[r.1],
          (b.isLink_mem _ (List.getElem_mem r.2)).inc_right⟩ : L2Vert G) =
          ⟨p.out.2, b.edges[r.1], he₁⟩ := L2Vert.ext h2.symm rfl
      have hu2 : (⟨b.fst, b.edges[r'.1],
          (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left⟩ : L2Vert G) =
          ⟨p.out.1, b.edges[r'.1], he₂⟩ := L2Vert.ext h1.symm rfl
      have hadj : (Np p).Adj ⟨p.out.2, b.edges[r.1], he₁⟩ ⟨p.out.1, b.edges[r'.1], he₂⟩ := by
        rw [← hu1, ← hu2]; exact hstep_adj r
      exact heD _ _ he₁ he₂ (hmem_D r) (hmem_D r') hadj
    · refine no_cyclic_pred_nat hm0 g fun r ↦ ?_
      let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ hm0⟩
      have he₁ : G.Inc b.edges[r'.1] p.out.2 := by
        rw [h2]; exact (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left
      have he₂ : G.Inc b.edges[r.1] p.out.1 := by
        rw [h1]; exact (b.isLink_mem _ (List.getElem_mem r.2)).inc_right
      have hu1 : (⟨b.fst, b.edges[r'.1],
          (b.isLink_mem _ (List.getElem_mem r'.2)).inc_left⟩ : L2Vert G) =
          ⟨p.out.2, b.edges[r'.1], he₁⟩ := L2Vert.ext h2.symm rfl
      have hu2 : (⟨b.snd, b.edges[r.1],
          (b.isLink_mem _ (List.getElem_mem r.2)).inc_right⟩ : L2Vert G) =
          ⟨p.out.1, b.edges[r.1], he₂⟩ := L2Vert.ext h1.symm rfl
      have hadj : (Np p).Adj ⟨p.out.2, b.edges[r'.1], he₁⟩ ⟨p.out.1, b.edges[r.1], he₂⟩ := by
        rw [← hu1, ← hu2]; exact (hstep_adj r).symm
      exact heD _ _ he₁ he₂ (hmem_D r') (hmem_D r) hadj
  exact ⟨k, fun i ↦ (W i).1, fun i ↦ ⟨(W i).2.1, (W i).2.2, hno_single i⟩, hdisj_W, hcov_W⟩

/-- **Matching Criterion for Non-Single-Block Closed Dynamic `H`-Trail Partitions**: a nonempty
edge set `E(G)` can be partitioned into closed dynamic `H`-trails none of which is a single
parallel block if and only if `L₂^H(G)` has a nonempty matching `M` satisfying at every nonempty
`E_{xy}` either `C_{xy}^M = E_{xy}` or `|C_{xy}^M| < |E_{xy}|` with
`1 ≤ |A_{xy}^M| = |B_{xy}^M|`. -/
theorem exists_partition_nonSingleBlock_iff_matching
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty) :
    (∃ (k : ℕ) (W : Fin k → DynamicHWalk G H c),
        (∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock) ∧
        Pairwise (fun i j ↦ List.Disjoint (W i).edges (W j).edges) ∧
        (∀ e ∈ E(G), ∃ i, e ∈ (W i).edges)) ↔
      ∃ M : (L2H G H c).Subgraph, M.IsMatching ∧ M.edgeSet.Nonempty ∧
        ∀ x y : α, (parallelEdges G x y).Nonempty →
          matchingSetC G H c M x y = parallelEdges G x y ∨
            ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
              1 ≤ (matchingSetA G H c M x y).ncard ∧
              (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard) := by
  exact ⟨fun ⟨k, W, hW, hdisj, hcov⟩ ↦ forward_theo4 hE k W hW hdisj hcov,
    fun ⟨_, hM, _, hcond⟩ ↦ backward_theo4 hM hcond⟩

/-- **Unconditional Matching Criterion for Non-Single-Block Closed Dynamic `H`-Trail Partitions**:
`E(G)` (possibly empty) can be partitioned into closed dynamic `H`-trails none of which is a single
parallel block if and only if `L₂^H(G)` has a matching `M` satisfying at every nonempty `E_{xy}`
either `C_{xy}^M = E_{xy}` or `|C_{xy}^M| < |E_{xy}|` with `1 ≤ |A_{xy}^M| = |B_{xy}^M|`. -/
theorem exists_partition_nonSingleBlock_iff_matching_allowEmpty
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [Finite E(G)] [G.Loopless] :
    (∃ (k : ℕ) (W : Fin k → DynamicHWalk G H c),
        (∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock) ∧
        Pairwise (fun i j ↦ List.Disjoint (W i).edges (W j).edges) ∧
        (∀ e ∈ E(G), ∃ i, e ∈ (W i).edges)) ↔
      ∃ M : (L2H G H c).Subgraph, M.IsMatching ∧
        ∀ x y : α, (parallelEdges G x y).Nonempty →
          matchingSetC G H c M x y = parallelEdges G x y ∨
            ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
              1 ≤ (matchingSetA G H c M x y).ncard ∧
              (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard) := by
  rcases E(G).eq_empty_or_nonempty with hemp | hE
  · refine ⟨fun _ ↦ ⟨⊥, fun _ hv ↦ (Set.notMem_empty _ hv).elim, fun x y ⟨e, he⟩ ↦
      (Set.notMem_empty e (hemp ▸ he.edge_mem)).elim⟩,
      fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun e he ↦ (Set.notMem_empty e (hemp ▸ he)).elim⟩⟩
  · refine ⟨fun ⟨k, W, hW, hdisj, hcov⟩ ↦ ?_, fun ⟨_, hM, hcond⟩ ↦ backward_theo4 hM hcond⟩
    obtain ⟨M, hM, _, hcond⟩ := forward_theo4 hE k W hW hdisj hcov
    exact ⟨M, hM, hcond⟩

end Theorem4

end Papers.arxiv_2207_03623
