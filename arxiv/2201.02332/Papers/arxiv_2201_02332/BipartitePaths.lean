module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeDecompositionConjecture
public import Papers.arxiv_2201_02332.Defs

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Section 4: Decomposition of Bipartite Graphs into Paths

This module formalizes Section 4 (*Decomposition of Bipartite Graphs into Paths*,
`main.tex:192-242`) of Plantholt, Habibi, and Mussell, *On f-Derangements and Decomposing
Bipartite Graphs into Paths* (`arXiv:2201.02332v1`):

1. **Tree and path decomposition conjectures** (`main.tex:197-211`):
   Links Ringel's conjecture (`SimpleGraph.RingelConjecture`), the bipartite Ringel conjecture
   (`SimpleGraph.BipartiteRingelConjecture`), and the regular and bipartite Graham--Häggkvist
   conjectures (`SimpleGraph.GrahamHaggkvistRegularConjecture`,
   `SimpleGraph.GrahamHaggkvistBipartiteConjecture`, `SimpleGraph.GrahamHaggkvistConjecture`) to
   decompositions into paths of length `s` (`SimpleGraph.pathGraph (s + 1)`) via
   `(SimpleGraph.pathGraph (s + 1)).IsTree`.
2. **Three-step heuristic for decomposing 5-regular bipartite graphs into length-5 paths**
   (`main.tex:213-221, 238-240`):
   * Perfect matching graph `matchingGraph g`, König's perfect-matching and `5`-matching
     decomposition theorems (`exists_perfectMatching_of_isRegularOfDegree`,
     `exists_isFiveMatchingDecomp`) via Hall's Marriage Theorem, and the `4`-regular residual
     graph `residualGraph G g`.
   * Step-2 decomposition `IsStep2Decomp G g P` of `G* = G \ M` into directed length-4 paths
     starting and ending in `X`, with every `X`-vertex occurring once as start, once as center,
     and once as end.
   * Exact fiber identity `|y₁⁻¹(y)| + |y₃⁻¹(y)| = 2`, proving that the fourth-vertex map
     `fourthVertexMap P` is always a 2-max function (`IsKMax 2 (fourthVertexMap P)`).
   * Step-3 start-attachment always partitions the `5n` edges of `G` into `n` 5-edge subgraphs,
     and yields a valid `SimpleGraph.pathGraph 6`-design of `G` if and only if
     `g ∈ permFDerangements (fourthVertexMap P)`.
   * End-attachment variant (`endTargetMap`), its 2-max property and `f`-derangement criterion,
     and the `5 * 2 = 10` options theorem connected to `IsFiveMatchingDecomp`.

Concrete `K_{5,5}` Examples 1 and 2 (`main.tex:221-238`) are formalized in
`Papers.«arxiv-2201.02332».BipartiteExamples`.

## Main declarations

* `Papers.«arxiv-2201.02332».ringelConjecture_pathGraph`,
  `Papers.«arxiv-2201.02332».bipartiteRingelConjecture_pathGraph`,
  `Papers.«arxiv-2201.02332».grahamHaggkvistBipartiteConjecture_pathGraph`:
  specialization of the Ringel and Graham--Häggkvist conjectures to paths of length `s`.
* `Papers.«arxiv-2201.02332».matchingGraph`, `Papers.«arxiv-2201.02332».residualGraph`,
  `Papers.«arxiv-2201.02332».isRegularOfDegree_residualGraph`,
  `Papers.«arxiv-2201.02332».exists_perfectMatching_of_isRegularOfDegree`,
  `Papers.«arxiv-2201.02332».IsFiveMatchingDecomp`,
  `Papers.«arxiv-2201.02332».exists_isFiveMatchingDecomp`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp`, `Papers.«arxiv-2201.02332».fourthVertexMap`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp.isKMax_two_fourthVertexMap`:
  Step 1–2 graph-decomposition model, König's matching theorems, and the 2-max property.
* `Papers.«arxiv-2201.02332».IsStep2Decomp.injective_extendedWalkVert_iff`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp.isGraphDesign_extended_iff_mem_permFDerangements`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp.hasGraphDesign_of_mem_permFDerangements`:
  Step 3 `f`-derangement criterion for decomposing `G` into paths of length 5.
* `Papers.«arxiv-2201.02332».IsStep2Decomp.endTargetMap`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp.isKMax_two_endTargetMap`,
  `Papers.«arxiv-2201.02332».IsStep2Decomp.isGraphDesign_endExtended_iff_mem_permFDerangements`,
  `Papers.«arxiv-2201.02332».hasGraphDesign_of_exists_option`,
  `Papers.«arxiv-2201.02332».hasGraphDesign_of_fiveRegular_bipartite_options`:
  end-attachment variant and `5 * 2 = 10` options theorems.

## Source correspondence

* `main.tex` (`arXiv:2201.02332v1`), Section 4 (`L192-220, 238-242`;
  concrete `K_{5,5}` examples `L221-238` in `Papers.«arxiv-2201.02332».BipartiteExamples`).

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2201_02332

/-! ### 1. Tree and Path Decomposition Conjectures -/

section TreeAndPathConjectures

private theorem isTree_pathGraph_succ (s : ℕ) : (SimpleGraph.pathGraph (s + 1)).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (Nat.succ_ne_zero s)

/-- Specialization of Ringel's conjecture to paths of length `s`: `K_{2s+1}` decomposes into
`2s + 1` edge-disjoint copies of `pathGraph (s + 1)`. -/
theorem ringelConjecture_pathGraph (hR : SimpleGraph.RingelConjecture) (s : ℕ) :
    SimpleGraph.HasGraphDesign (⊤ : SimpleGraph (Fin (2 * s + 1)))
      (SimpleGraph.pathGraph (s + 1)) (2 * s + 1) :=
  hR s (SimpleGraph.pathGraph (s + 1)) (isTree_pathGraph_succ s)

/-- Specialization of the bipartite Ringel conjecture to paths of length `s`: `K_{s,s}`
decomposes into `s` edge-disjoint copies of `pathGraph (s + 1)`. -/
theorem bipartiteRingelConjecture_pathGraph (hBR : SimpleGraph.BipartiteRingelConjecture)
    (s : ℕ) :
    SimpleGraph.HasGraphDesign (completeBipartiteGraph (Fin s) (Fin s))
      (SimpleGraph.pathGraph (s + 1)) s :=
  hBR s (SimpleGraph.pathGraph (s + 1)) (isTree_pathGraph_succ s)

/-- Specialization of Part 1 of the Graham--Häggkvist conjecture to paths of length `s`: every
finite `2s`-regular graph decomposes into copies of `pathGraph (s + 1)`. -/
theorem grahamHaggkvistRegularConjecture_pathGraph
    (hGH : SimpleGraph.GrahamHaggkvistRegularConjecture) (s n : ℕ) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (hReg : Γ.IsRegularOfDegree (2 * s)) :
    SimpleGraph.HasFiniteGraphDesign Γ (SimpleGraph.pathGraph (s + 1)) :=
  hGH s n (SimpleGraph.pathGraph (s + 1)) Γ (isTree_pathGraph_succ s) hReg

/-- Specialization of Part 2 of the Graham--Häggkvist conjecture to paths of length `s`: every
finite `s`-regular bipartite graph decomposes into copies of `pathGraph (s + 1)`. -/
theorem grahamHaggkvistBipartiteConjecture_pathGraph
    (hGH : SimpleGraph.GrahamHaggkvistBipartiteConjecture) (s n : ℕ) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (hBip : Γ.IsBipartite) (hReg : Γ.IsRegularOfDegree s) :
    SimpleGraph.HasFiniteGraphDesign Γ (SimpleGraph.pathGraph (s + 1)) :=
  hGH s n (SimpleGraph.pathGraph (s + 1)) Γ (isTree_pathGraph_succ s) hBip hReg

/-- The combined Graham--Häggkvist conjecture implies that `K_{s,s}` decomposes into copies of
`pathGraph (s + 1)`. -/
theorem grahamHaggkvistConjecture_completeBipartiteGraph_pathGraph
    (hGH : SimpleGraph.GrahamHaggkvistConjecture) (s : ℕ) :
    SimpleGraph.HasFiniteGraphDesign (completeBipartiteGraph (Fin s) (Fin s))
      (SimpleGraph.pathGraph (s + 1)) :=
  hGH.2.hasFiniteGraphDesign_completeBipartiteGraph s (SimpleGraph.pathGraph (s + 1))
    (isTree_pathGraph_succ s)

end TreeAndPathConjectures

/-! ### 2. Matching Graph, Residual Graph, and Path Subgraphs -/

section MatchingAndPaths

variable {n : ℕ}

/-- The unique mate of a vertex in `Fin n ⊕ Fin n` under a perfect matching
`g : Equiv.Perm (Fin n)` connecting `Sum.inl x` with `Sum.inr (g x)`. -/
@[expose] def matchingMate (g : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl x => Sum.inr (g x)
  | Sum.inr y => Sum.inl (g.symm y)

/-- Evaluation of `matchingMate` on the left part `X`. -/
@[simp]
theorem matchingMate_inl (g : Equiv.Perm (Fin n)) (x : Fin n) :
    matchingMate g (Sum.inl x) = Sum.inr (g x) :=
  rfl

/-- Evaluation of `matchingMate` on the right part `Y`. -/
@[simp]
theorem matchingMate_inr (g : Equiv.Perm (Fin n)) (y : Fin n) :
    matchingMate g (Sum.inr y) = Sum.inl (g.symm y) :=
  rfl

/-- The perfect matching on `Fin n ⊕ Fin n` induced by a bijection `g : Equiv.Perm (Fin n)`,
joining `Sum.inl x` to `Sum.inr (g x)`. -/
@[expose] def matchingGraph (g : Equiv.Perm (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => g x = y
    | Sum.inr y, Sum.inl x => g x = y
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Decidability of adjacency in `matchingGraph g`. -/
instance instDecidableRelMatchingGraph (g : Equiv.Perm (Fin n)) :
    DecidableRel (matchingGraph g).Adj := by
  rintro (x | y) (x' | y') <;> dsimp [matchingGraph] <;> infer_instance

/-- Adjacency in `matchingGraph g` between `Sum.inl x` and `Sum.inr y`. -/
@[simp]
theorem matchingGraph_adj_inl_inr (g : Equiv.Perm (Fin n)) (x y : Fin n) :
    (matchingGraph g).Adj (Sum.inl x) (Sum.inr y) ↔ g x = y :=
  Iff.rfl

/-- Adjacency in `matchingGraph g` between `Sum.inr y` and `Sum.inl x`. -/
@[simp]
theorem matchingGraph_adj_inr_inl (g : Equiv.Perm (Fin n)) (y x : Fin n) :
    (matchingGraph g).Adj (Sum.inr y) (Sum.inl x) ↔ g x = y :=
  Iff.rfl

/-- No edge of `matchingGraph g` lies inside `X`. -/
@[simp]
theorem matchingGraph_adj_inl_inl (g : Equiv.Perm (Fin n)) (x x' : Fin n) :
    ¬ (matchingGraph g).Adj (Sum.inl x) (Sum.inl x') :=
  id

/-- No edge of `matchingGraph g` lies inside `Y`. -/
@[simp]
theorem matchingGraph_adj_inr_inr (g : Equiv.Perm (Fin n)) (y y' : Fin n) :
    ¬ (matchingGraph g).Adj (Sum.inr y) (Sum.inr y') :=
  id

/-- Adjacency in `matchingGraph g` is equality with `matchingMate g`. -/
theorem matchingGraph_adj_iff_eq_matchingMate (g : Equiv.Perm (Fin n))
    (u v : Fin n ⊕ Fin n) :
    (matchingGraph g).Adj u v ↔ v = matchingMate g u := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp
  · simp [eq_comm]
  · simp [Equiv.eq_symm_apply, eq_comm]
  · simp

/-- Every matching graph is a subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem matchingGraph_le_completeBipartiteGraph (g : Equiv.Perm (Fin n)) :
    matchingGraph g ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  rintro (x | y) (x' | y') h <;> simp [completeBipartiteGraph_adj] at h ⊢

/-- `matchingGraph g` is a `1`-regular graph (a perfect matching). -/
theorem matchingGraph_isRegularOfDegree_one (g : Equiv.Perm (Fin n)) :
    (matchingGraph g).IsRegularOfDegree 1 := by
  intro v
  have hnb : (matchingGraph g).neighborFinset v = {matchingMate g v} := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, matchingGraph_adj_iff_eq_matchingMate]
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]

/-- The residual graph `G* = G \ M` obtained by deleting the perfect matching `matchingGraph g`
from a bipartite graph `G`. -/
@[expose] def residualGraph (G : SimpleGraph (Fin n ⊕ Fin n)) (g : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n ⊕ Fin n) :=
  G \ matchingGraph g

/-- Definitional expansion of `residualGraph`. -/
theorem residualGraph_def (G : SimpleGraph (Fin n ⊕ Fin n)) (g : Equiv.Perm (Fin n)) :
    residualGraph G g = G \ matchingGraph g :=
  rfl

/-- Decidability of adjacency in `residualGraph G g`. -/
instance instDecidableRelResidualGraph (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (g : Equiv.Perm (Fin n)) : DecidableRel (residualGraph G g).Adj := by
  intro u v
  change Decidable (G.Adj u v ∧ ¬ (matchingGraph g).Adj u v)
  infer_instance

/-- Adjacency characterization of `residualGraph G g`. -/
@[simp]
theorem residualGraph_adj_iff (G : SimpleGraph (Fin n ⊕ Fin n)) (g : Equiv.Perm (Fin n))
    (u v : Fin n ⊕ Fin n) :
    (residualGraph G g).Adj u v ↔ G.Adj u v ∧ ¬ (matchingGraph g).Adj u v :=
  Iff.rfl

/-- Deleting a perfect matching `matchingGraph g ≤ G` reduces every vertex degree by `1`. -/
theorem degree_residualGraph (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (g : Equiv.Perm (Fin n)) (hM : matchingGraph g ≤ G) (v : Fin n ⊕ Fin n) :
    (residualGraph G g).degree v = G.degree v - 1 := by
  have hmem : matchingMate g v ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hM ((matchingGraph_adj_iff_eq_matchingMate g v (matchingMate g v)).mpr rfl)
  have hnb : (residualGraph G g).neighborFinset v =
      (G.neighborFinset v).erase (matchingMate g v) := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, matchingGraph_adj_iff_eq_matchingMate, and_comm]
  rw [SimpleGraph.degree, SimpleGraph.degree, hnb, Finset.card_erase_of_mem hmem]

/-- Step 1: Deleting a perfect matching from a `5`-regular graph yields a `4`-regular residual
graph `G*`. -/
theorem isRegularOfDegree_residualGraph (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (g : Equiv.Perm (Fin n)) (hReg : G.IsRegularOfDegree 5) (hM : matchingGraph g ≤ G) :
    (residualGraph G g).IsRegularOfDegree 4 := by
  intro v
  rw [degree_residualGraph G g hM v, hReg v]

/-- The subgraph of `Γ` traced by a vertex sequence `v : Fin (k + 1) → V` whose consecutive
vertices are adjacent in `Γ`. -/
@[expose] def pathSubgraph {V : Type*} {k : ℕ} (Γ : SimpleGraph V) (v : Fin (k + 1) → V)
    (hAdj : ∀ i : Fin k, Γ.Adj (v i.castSucc) (v i.succ)) : Γ.Subgraph where
  verts := Set.range v
  Adj a b := ∃ i : Fin k,
    (a = v i.castSucc ∧ b = v i.succ) ∨ (a = v i.succ ∧ b = v i.castSucc)
  adj_sub := by
    rintro a b ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hAdj i
    · exact (hAdj i).symm
  edge_vert := by
    rintro a b ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact ⟨i.castSucc, rfl⟩
    · exact ⟨i.succ, rfl⟩
  symm.symm := by
    rintro a b ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

private lemma pathGraph_adj_iff_exists_fin {k : ℕ} (a b : Fin (k + 1)) :
    (SimpleGraph.pathGraph (k + 1)).Adj a b ↔
      ∃ i : Fin k, (a = i.castSucc ∧ b = i.succ) ∨ (a = i.succ ∧ b = i.castSucc) := by
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · rintro (h | h)
    · refine ⟨⟨a.1, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩
    · refine ⟨⟨b.1, by omega⟩, Or.inr ⟨Fin.ext h.symm, Fin.ext rfl⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- When the vertex sequence `v : Fin (k + 1) → V` is injective, `pathSubgraph Γ v hAdj` is
isomorphic to `SimpleGraph.pathGraph (k + 1)`. -/
noncomputable def pathSubgraphCoeIso {V : Type*} {k : ℕ} (Γ : SimpleGraph V)
    (v : Fin (k + 1) → V) (hAdj : ∀ i : Fin k, Γ.Adj (v i.castSucc) (v i.succ))
    (hv : Function.Injective v) :
    (pathSubgraph Γ v hAdj).coe ≃g SimpleGraph.pathGraph (k + 1) where
  toFun x := x.2.choose
  invFun i := ⟨v i, i, rfl⟩
  left_inv x := Subtype.ext x.2.choose_spec
  right_inv i := hv (⟨v i, i, rfl⟩ : (pathSubgraph Γ v hAdj).verts).2.choose_spec
  map_rel_iff' {a b} := by
    change (SimpleGraph.pathGraph (k + 1)).Adj a.2.choose b.2.choose ↔
      ∃ i : Fin k, (a.1 = v i.castSucc ∧ b.1 = v i.succ) ∨
        (a.1 = v i.succ ∧ b.1 = v i.castSucc)
    rw [pathGraph_adj_iff_exists_fin]
    constructor
    · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨i, Or.inl ⟨a.2.choose_spec.symm.trans (congrArg v ha),
          b.2.choose_spec.symm.trans (congrArg v hb)⟩⟩
      · exact ⟨i, Or.inr ⟨a.2.choose_spec.symm.trans (congrArg v ha),
          b.2.choose_spec.symm.trans (congrArg v hb)⟩⟩
    · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨i, Or.inl ⟨hv (a.2.choose_spec.trans ha), hv (b.2.choose_spec.trans hb)⟩⟩
      · exact ⟨i, Or.inr ⟨hv (a.2.choose_spec.trans ha), hv (b.2.choose_spec.trans hb)⟩⟩

/-- `(pathSubgraph Γ v hAdj).coe` is isomorphic to `SimpleGraph.pathGraph (k + 1)`
if and only if the vertex map `v` is injective. -/
theorem nonempty_pathSubgraphCoeIso_iff_injective {V : Type*} {k : ℕ} (Γ : SimpleGraph V)
    (v : Fin (k + 1) → V) (hAdj : ∀ i : Fin k, Γ.Adj (v i.castSucc) (v i.succ)) :
    Nonempty ((pathSubgraph Γ v hAdj).coe ≃g SimpleGraph.pathGraph (k + 1)) ↔
      Function.Injective v := by
  classical
  constructor
  · rintro ⟨e⟩
    have hcard : (Finset.univ.image v).card = (Finset.univ : Finset (Fin (k + 1))).card := by
      have hRange : (Set.range v).toFinset = Finset.univ.image v := by
        ext x
        simp
      have hEquiv : (Set.range v) ≃ Fin (k + 1) := e.toEquiv
      have hcard' : Fintype.card (Set.range v) = Fintype.card (Fin (k + 1)) :=
        Fintype.card_congr hEquiv
      rw [← hRange, Set.toFinset_card, hcard', Finset.card_univ]
    have hinjOn : Set.InjOn v (Finset.univ : Finset (Fin (k + 1))) :=
      Finset.card_image_iff.mp hcard
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  · intro hv
    exact ⟨pathSubgraphCoeIso Γ v hAdj hv⟩

/-- Vertex sequence `(Sum.inl x₀, Sum.inr y₁, Sum.inl x₂, Sum.inr y₃, Sum.inl x₄)` of a directed
bipartite length-4 path encoded as a 5-tuple `(x₀, y₁, x₂, y₃, x₄)`. -/
@[expose] def path4Vert (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 5 → Fin n ⊕ Fin n
  | 0 => Sum.inl p.1
  | 1 => Sum.inr p.2.1
  | 2 => Sum.inl p.2.2.1
  | 3 => Sum.inr p.2.2.2.1
  | 4 => Sum.inl p.2.2.2.2

/-- The four bipartite `(X, Y)`-edges of a directed length-4 path `(x₀, y₁, x₂, y₃, x₄)`. -/
@[expose] def path4Edge (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 4 → Fin n × Fin n
  | 0 => (p.1, p.2.1)
  | 1 => (p.2.2.1, p.2.1)
  | 2 => (p.2.2.1, p.2.2.2.1)
  | 3 => (p.2.2.2.2, p.2.2.2.1)

/-- A 5-tuple `(x₀, y₁, x₂, y₃, x₄)` represents a simple bipartite path of length 4 if its three
`X`-vertices are pairwise distinct and its two `Y`-vertices are distinct. -/
@[expose] def IsSimplePath4 (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Prop :=
  p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2.2 ∧ p.2.1 ≠ p.2.2.2.1

/-- Characterization of `IsSimplePath4`. -/
@[simp, grind =]
theorem isSimplePath4_iff (p : Fin n × Fin n × Fin n × Fin n × Fin n) :
    IsSimplePath4 p ↔
      p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2.2 ∧ p.2.1 ≠ p.2.2.2.1 :=
  Iff.rfl

/-- `IsSimplePath4 p` holds if and only if `path4Vert p` is injective. -/
theorem isSimplePath4_iff_injective_path4Vert (p : Fin n × Fin n × Fin n × Fin n × Fin n) :
    IsSimplePath4 p ↔ Function.Injective (path4Vert p) := by
  constructor
  · rintro ⟨h02, h04, h24, h13⟩ a b hab
    fin_cases a <;> fin_cases b <;>
      simp [path4Vert, h02, h02.symm, h04, h04.symm, h24, h24.symm, h13, h13.symm] at hab ⊢
  · intro hinj
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (hinj (by simp [path4Vert, h] : path4Vert p 0 = path4Vert p 2)) (by decide)
    · exact absurd (hinj (by simp [path4Vert, h] : path4Vert p 0 = path4Vert p 4)) (by decide)
    · exact absurd (hinj (by simp [path4Vert, h] : path4Vert p 2 = path4Vert p 4)) (by decide)
    · exact absurd (hinj (by simp [path4Vert, h] : path4Vert p 1 = path4Vert p 3)) (by decide)

/-- The 6-vertex walk `(g x₀, x₀, y₁, x₂, y₃, x₄)` obtained in Step 3 by attaching the matching
edge `{Sum.inr (g x₀), Sum.inl x₀}` to the start of `(x₀, y₁, x₂, y₃, x₄)`. -/
@[expose] def extendedWalkVert (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 6 → Fin n ⊕ Fin n
  | 0 => Sum.inr (g p.1)
  | 1 => Sum.inl p.1
  | 2 => Sum.inr p.2.1
  | 3 => Sum.inl p.2.2.1
  | 4 => Sum.inr p.2.2.2.1
  | 5 => Sum.inl p.2.2.2.2

/-- The five bipartite `(X, Y)`-edges of the start-extended walk `extendedWalkVert g p`. -/
@[expose] def extendedWalkEdge (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 5 → Fin n × Fin n
  | 0 => (p.1, g p.1)
  | 1 => (p.1, p.2.1)
  | 2 => (p.2.2.1, p.2.1)
  | 3 => (p.2.2.1, p.2.2.2.1)
  | 4 => (p.2.2.2.2, p.2.2.2.1)

/-- Start-extension yields a simple length-5 path if and only if `p` is a simple length-4 path and
the attached `Y`-vertex `g x₀` avoids both `y₁` and `y₃`. -/
theorem injective_extendedWalkVert_iff (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) :
    Function.Injective (extendedWalkVert g p) ↔
      IsSimplePath4 p ∧ g p.1 ≠ p.2.1 ∧ g p.1 ≠ p.2.2.2.1 := by
  constructor
  · intro hinj
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 1 = extendedWalkVert g p 3)) (by decide)
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 1 = extendedWalkVert g p 5)) (by decide)
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 3 = extendedWalkVert g p 5)) (by decide)
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 2 = extendedWalkVert g p 4)) (by decide)
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 0 = extendedWalkVert g p 2)) (by decide)
    · exact absurd (hinj (by simp [extendedWalkVert, h] :
        extendedWalkVert g p 0 = extendedWalkVert g p 4)) (by decide)
  · rintro ⟨⟨h02, h04, h24, h13⟩, hg1, hg3⟩ a b hab
    fin_cases a <;> fin_cases b <;>
      simp [extendedWalkVert, h02, h02.symm, h04, h04.symm, h24, h24.symm,
        h13, h13.symm, hg1, hg1.symm, hg3, hg3.symm] at hab ⊢

/-- The 6-vertex walk `(x₀, y₁, x₂, y₃, x₄, g x₄)` obtained by attaching the matching edge
`{Sum.inl x₄, Sum.inr (g x₄)}` to the end of `(x₀, y₁, x₂, y₃, x₄)`. -/
@[expose] def endExtendedWalkVert (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 6 → Fin n ⊕ Fin n
  | 0 => Sum.inl p.1
  | 1 => Sum.inr p.2.1
  | 2 => Sum.inl p.2.2.1
  | 3 => Sum.inr p.2.2.2.1
  | 4 => Sum.inl p.2.2.2.2
  | 5 => Sum.inr (g p.2.2.2.2)

/-- The five bipartite `(X, Y)`-edges of the end-extended walk `endExtendedWalkVert g p`. -/
@[expose] def endExtendedWalkEdge (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) : Fin 5 → Fin n × Fin n
  | 0 => (p.1, p.2.1)
  | 1 => (p.2.2.1, p.2.1)
  | 2 => (p.2.2.1, p.2.2.2.1)
  | 3 => (p.2.2.2.2, p.2.2.2.1)
  | 4 => (p.2.2.2.2, g p.2.2.2.2)

/-- End-extension yields a simple length-5 path if and only if `p` is a simple length-4 path and
the attached `Y`-vertex `g x₄` avoids both `y₁` and `y₃`. -/
theorem injective_endExtendedWalkVert_iff (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) :
    Function.Injective (endExtendedWalkVert g p) ↔
      IsSimplePath4 p ∧ g p.2.2.2.2 ≠ p.2.1 ∧ g p.2.2.2.2 ≠ p.2.2.2.1 := by
  constructor
  · intro hinj
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 0 = endExtendedWalkVert g p 2)) (by decide)
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 0 = endExtendedWalkVert g p 4)) (by decide)
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 2 = endExtendedWalkVert g p 4)) (by decide)
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 1 = endExtendedWalkVert g p 3)) (by decide)
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 5 = endExtendedWalkVert g p 1)) (by decide)
    · exact absurd (hinj (by simp [endExtendedWalkVert, h] :
        endExtendedWalkVert g p 5 = endExtendedWalkVert g p 3)) (by decide)
  · rintro ⟨⟨h02, h04, h24, h13⟩, hg1, hg3⟩ a b hab
    fin_cases a <;> fin_cases b <;>
      simp [endExtendedWalkVert, h02, h02.symm, h04, h04.symm, h24, h24.symm,
        h13, h13.symm, hg1, hg1.symm, hg3, hg3.symm] at hab ⊢

end MatchingAndPaths

/-! ### 3. Step-2 Decomposition, 2-Max Property, and the `f`-Derangement Criterion -/

section HeuristicAlgorithm

variable {n : ℕ}

/-- The second-vertex map `x ↦ y₁(x)` sending each path's start vertex in `X` to its second
vertex (first `Y`-vertex). -/
@[expose] def secondVertexMap (P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n) (x : Fin n) :
    Fin n :=
  (P x).2.1

/-- Evaluation of `secondVertexMap`. -/
@[simp]
theorem secondVertexMap_apply (P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n) (x : Fin n) :
    secondVertexMap P x = (P x).2.1 :=
  rfl

/-- The fourth-vertex map `f : X → Y` (`x ↦ y₃(x)`) sending each path's start vertex in `X` to
its fourth vertex (second `Y`-vertex). -/
@[expose] def fourthVertexMap (P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n) (x : Fin n) :
    Fin n :=
  (P x).2.2.2.1

/-- Evaluation of `fourthVertexMap`. -/
@[simp]
theorem fourthVertexMap_apply (P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n) (x : Fin n) :
    fourthVertexMap P x = (P x).2.2.2.1 :=
  rfl

/-- A Step-2 length-4 path decomposition of the residual `4`-regular bipartite graph
`G* = G \ M` (where `G` is a `5`-regular bipartite graph on `Fin n ⊕ Fin n` and `M` is the
perfect matching `matchingGraph g`), with every `X`-vertex occurring once as start, once as
center, and once as end. -/
structure IsStep2Decomp (G : SimpleGraph (Fin n ⊕ Fin n)) (g : Equiv.Perm (Fin n))
    (P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n) : Prop where
  /-- Every edge of `G` joins `X` (`Sum.inl`) to `Y` (`Sum.inr`). -/
  bipartite : G ≤ completeBipartiteGraph (Fin n) (Fin n)
  /-- `G` is `5`-regular. -/
  regular : ∀ [DecidableRel G.Adj], G.IsRegularOfDegree 5
  /-- The matching `M` is a subgraph of `G`. -/
  matching_sub : matchingGraph g ≤ G
  /-- Path `P x` starts at vertex `x ∈ X`. -/
  start_eq : ∀ x : Fin n, (P x).1 = x
  /-- Each `P x` is a simple path of length 4. -/
  simple : ∀ x : Fin n, IsSimplePath4 (P x)
  /-- Each vertex of `X` is the center vertex of a unique path. -/
  center_bijective : Function.Bijective (fun x : Fin n ↦ (P x).2.2.1)
  /-- Each vertex of `X` is the end vertex of a unique path. -/
  end_bijective : Function.Bijective (fun x : Fin n ↦ (P x).2.2.2.2)
  /-- The `4n` edges across all paths and slots are pairwise distinct. -/
  edge_injective : Function.Injective (fun p : Fin n × Fin 4 ↦ path4Edge (P p.1) p.2)
  /-- The edges of `P` are precisely the edges of the residual graph `G* = G \ M`. -/
  edge_iff_residual : ∀ x y : Fin n,
    (residualGraph G g).Adj (Sum.inl x) (Sum.inr y) ↔
      ∃ (i : Fin n) (k : Fin 4), path4Edge (P i) k = (x, y)

namespace IsStep2Decomp

variable {G : SimpleGraph (Fin n ⊕ Fin n)} {g : Equiv.Perm (Fin n)}
  {P : Fin n → Fin n × Fin n × Fin n × Fin n × Fin n}

/-- Every edge of `P i` belongs to the residual graph `G* = G \ M`. -/
theorem path4Edge_adj_residual (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 4) :
    (residualGraph G g).Adj (Sum.inl (path4Edge (P i) k).1) (Sum.inr (path4Edge (P i) k).2) :=
  (hP.edge_iff_residual _ _).mpr ⟨i, k, rfl⟩

/-- Every edge of `P i` belongs to `G`. -/
theorem path4Edge_adj (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 4) :
    G.Adj (Sum.inl (path4Edge (P i) k).1) (Sum.inr (path4Edge (P i) k).2) :=
  (hP.path4Edge_adj_residual i k).1

/-- Every edge of `P i` is disjoint from the matching `M`. -/
theorem path4Edge_ne_matching (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 4) :
    g (path4Edge (P i) k).1 ≠ (path4Edge (P i) k).2 :=
  (hP.path4Edge_adj_residual i k).2

/-- In particular, for every `x : Fin n`, `g x ≠ y₁(x)` because `{x, y₁(x)}` lies in `G*`. -/
theorem matching_ne_secondVertex (hP : IsStep2Decomp G g P) (x : Fin n) :
    g x ≠ secondVertexMap P x := by
  have h := hP.path4Edge_ne_matching x 0
  simpa [path4Edge, hP.start_eq x, secondVertexMap] using h

/-- Likewise, for every `x : Fin n`, `g (x₄(x)) ≠ y₃(x)` because `{x₄(x), y₃(x)}` lies in `G*`. -/
theorem matching_end_ne_fourthVertex (hP : IsStep2Decomp G g P) (x : Fin n) :
    g (P x).2.2.2.2 ≠ fourthVertexMap P x := by
  have h := hP.path4Edge_ne_matching x 3
  simpa [path4Edge, fourthVertexMap] using h

/-- Consecutive vertices of `path4Vert (P i)` are adjacent in the residual graph `G*`. -/
theorem path4Vert_adj_residual (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 4) :
    (residualGraph G g).Adj (path4Vert (P i) k.castSucc) (path4Vert (P i) k.succ) := by
  fin_cases k
  · exact hP.path4Edge_adj_residual i 0
  · exact (hP.path4Edge_adj_residual i 1).symm
  · exact hP.path4Edge_adj_residual i 2
  · exact (hP.path4Edge_adj_residual i 3).symm

/-- The length-4 path subgraph of `G*` corresponding to `P i`. -/
def path4Subgraph (hP : IsStep2Decomp G g P) (i : Fin n) : (residualGraph G g).Subgraph :=
  pathSubgraph (residualGraph G g) (path4Vert (P i)) (hP.path4Vert_adj_residual i)

private lemma path4Subgraph_adj_iff (hP : IsStep2Decomp G g P) (i : Fin n)
    (u v : Fin n ⊕ Fin n) :
    (hP.path4Subgraph i).Adj u v ↔
      ∃ k : Fin 4,
        (u = Sum.inl (path4Edge (P i) k).1 ∧ v = Sum.inr (path4Edge (P i) k).2) ∨
        (u = Sum.inr (path4Edge (P i) k).2 ∧ v = Sum.inl (path4Edge (P i) k).1) := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩

/-- Step 2 yields a `SimpleGraph.pathGraph 5`-design of the `4`-regular residual graph `G*`. -/
theorem isGraphDesign_residual (hP : IsStep2Decomp G g P) :
    SimpleGraph.IsGraphDesign (residualGraph G g) (SimpleGraph.pathGraph 5) hP.path4Subgraph := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun u v huv ↦ ?_⟩
  · exact ⟨pathSubgraphCoeIso _ _ _ ((isSimplePath4_iff_injective_path4Vert (P i)).mp
      (hP.simple i))⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet, path4Subgraph_adj_iff] at he1 he2
    rcases he1 with ⟨k₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases he2 with ⟨k₂, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have hpair : path4Edge (P i) k₁ = path4Edge (P j) k₂ :=
        Prod.ext (Sum.inl.inj hu) (Sum.inr.inj hv)
      exact hij (congrArg Prod.fst (hP.edge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))
    · exact Sum.inl_ne_inr hu
    · exact Sum.inr_ne_inl hu
    · have hpair : path4Edge (P i) k₁ = path4Edge (P j) k₂ :=
        Prod.ext (Sum.inl.inj hv) (Sum.inr.inj hu)
      exact hij (congrArg Prod.fst (hP.edge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))
  · have hb : (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := hP.bipartite huv.1
    rcases u with x | y <;> rcases v with x' | y'
    · simp [completeBipartiteGraph_adj] at hb
    · obtain ⟨i, k, hik⟩ := (hP.edge_iff_residual x y').mp huv
      exact ⟨i, (path4Subgraph_adj_iff hP i _ _).mpr
        ⟨k, Or.inl ⟨by rw [hik], by rw [hik]⟩⟩⟩
    · obtain ⟨i, k, hik⟩ := (hP.edge_iff_residual x' y).mp huv.symm
      exact ⟨i, (path4Subgraph_adj_iff hP i _ _).mpr
        ⟨k, Or.inr ⟨by rw [hik], by rw [hik]⟩⟩⟩
    · simp [completeBipartiteGraph_adj] at hb

/-- Existence form of Step 2: `G*` admits an `n`-part `pathGraph 5`-design. -/
theorem hasGraphDesign_residual (hP : IsStep2Decomp G g P) :
    SimpleGraph.HasGraphDesign (residualGraph G g) (SimpleGraph.pathGraph 5) n :=
  ⟨hP.path4Subgraph, hP.isGraphDesign_residual⟩

/-- Exact incidence identity at each `y ∈ Y`: since `G*` is `4`-regular and every internal
occurrence of `y` (as either a second vertex `y₁` or fourth vertex `y₃`) contributes `2`
distinct incident edges at `y`, the fiber sizes sum to `2`. -/
theorem card_fiber_second_add_fourth (hP : IsStep2Decomp G g P) (y : Fin n) :
    (fiberFinset (secondVertexMap P) y).card + (fiberFinset (fourthVertexMap P) y).card = 2 := by
  classical
  let S := (fiberFinset (secondVertexMap P) y × Fin 2) ⊕
    (fiberFinset (fourthVertexMap P) y × Fin 2)
  let T := (residualGraph G g).neighborFinset (Sum.inr y)
  let slotOf : S → Fin n × Fin 4
    | Sum.inl (i, 0) => (i.1, 0)
    | Sum.inl (i, 1) => (i.1, 1)
    | Sum.inr (i, 0) => (i.1, 2)
    | Sum.inr (i, 1) => (i.1, 3)
  have hslot_snd : ∀ s : S, (path4Edge (P (slotOf s).1) (slotOf s).2).2 = y := by
    rintro (⟨⟨i, hi⟩, k⟩ | ⟨⟨i, hi⟩, k⟩) <;> fin_cases k <;>
      · have h := mem_fiberFinset_iff.mp hi
        exact h
  have hslot_inj : Function.Injective slotOf := by
    rintro (⟨⟨i₁, hi₁⟩, k₁⟩ | ⟨⟨i₁, hi₁⟩, k₁⟩) (⟨⟨i₂, hi₂⟩, k₂⟩ | ⟨⟨i₂, hi₂⟩, k₂⟩) h <;>
      fin_cases k₁ <;> fin_cases k₂ <;>
      rcases Prod.mk.inj h with ⟨hi, hk⟩
    all_goals first
      | exact absurd hk (by decide)
      | (subst hi; rfl)
  let φ : S → T := fun s ↦
    ⟨Sum.inl (path4Edge (P (slotOf s).1) (slotOf s).2).1, by
      rw [SimpleGraph.mem_neighborFinset]
      have hadj := hP.path4Edge_adj_residual (slotOf s).1 (slotOf s).2
      rw [hslot_snd s] at hadj
      exact hadj.symm⟩
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    have hx : (path4Edge (P (slotOf s₁).1) (slotOf s₁).2).1 =
        (path4Edge (P (slotOf s₂).1) (slotOf s₂).2).1 :=
      Sum.inl.inj (congrArg Subtype.val h)
    have hpair : path4Edge (P (slotOf s₁).1) (slotOf s₁).2 =
        path4Edge (P (slotOf s₂).1) (slotOf s₂).2 :=
      Prod.ext hx ((hslot_snd s₁).trans (hslot_snd s₂).symm)
    exact hslot_inj (hP.edge_injective hpair)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hb : (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inr y) w := hP.bipartite hw.1
    rcases w with x | y'
    · obtain ⟨i, k, hik⟩ := (hP.edge_iff_residual x y).mp hw.symm
      fin_cases k
      · refine ⟨Sum.inl (⟨i, mem_fiberFinset_iff.mpr (congrArg Prod.snd hik)⟩, 0), ?_⟩
        exact Subtype.ext (congrArg Sum.inl (congrArg Prod.fst hik))
      · refine ⟨Sum.inl (⟨i, mem_fiberFinset_iff.mpr (congrArg Prod.snd hik)⟩, 1), ?_⟩
        exact Subtype.ext (congrArg Sum.inl (congrArg Prod.fst hik))
      · refine ⟨Sum.inr (⟨i, mem_fiberFinset_iff.mpr (congrArg Prod.snd hik)⟩, 0), ?_⟩
        exact Subtype.ext (congrArg Sum.inl (congrArg Prod.fst hik))
      · refine ⟨Sum.inr (⟨i, mem_fiberFinset_iff.mpr (congrArg Prod.snd hik)⟩, 1), ?_⟩
        exact Subtype.ext (congrArg Sum.inl (congrArg Prod.fst hik))
    · simp [completeBipartiteGraph_adj] at hb
  have hcard : Fintype.card S = Fintype.card T :=
    Fintype.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  have hdeg : Fintype.card T = 4 := by
    rw [Fintype.card_coe]
    exact isRegularOfDegree_residualGraph G g hP.regular hP.matching_sub (Sum.inr y)
  rw [hdeg] at hcard
  simp only [S, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  omega

/-- Key 2-max property: the fourth-vertex map `fourthVertexMap P` is always a `2`-max function. -/
theorem isKMax_two_fourthVertexMap (hP : IsStep2Decomp G g P) :
    IsKMax 2 (fourthVertexMap P) := by
  intro y
  have h := hP.card_fiber_second_add_fourth y
  omega

/-- Symmetry: the second-vertex map `secondVertexMap P` is also always a `2`-max function. -/
theorem isKMax_two_secondVertexMap (hP : IsStep2Decomp G g P) :
    IsKMax 2 (secondVertexMap P) := by
  intro y
  have h := hP.card_fiber_second_add_fourth y
  omega

/-! #### Step 3: Start-Attachment and the `f`-Derangement Criterion -/

private lemma extendedWalkEdge_succ (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) (k : Fin 4) :
    extendedWalkEdge g p k.succ = path4Edge p k := by
  fin_cases k <;> rfl

/-- The `5n` edges produced by Step 3 start-attachment are always pairwise distinct. -/
theorem extendedWalkEdge_injective (hP : IsStep2Decomp G g P) :
    Function.Injective (fun p : Fin n × Fin 5 ↦ extendedWalkEdge g (P p.1) p.2) := by
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
  dsimp only at h
  revert h
  refine Fin.cases ?_ (fun j₁ ↦ ?_) k₁
  · refine Fin.cases ?_ (fun j₂ ↦ ?_) k₂
    · intro h'
      dsimp [extendedWalkEdge] at h'
      have hi : (P i₁).1 = (P i₂).1 := (Prod.mk.inj h').1
      rw [hP.start_eq i₁, hP.start_eq i₂] at hi
      exact Prod.ext hi rfl
    · intro h'
      exfalso
      rw [extendedWalkEdge_succ] at h'
      have hm := hP.path4Edge_ne_matching i₂ j₂
      rw [← h'] at hm
      exact hm rfl
  · refine Fin.cases ?_ (fun j₂ ↦ ?_) k₂
    · intro h'
      exfalso
      rw [extendedWalkEdge_succ] at h'
      have hm := hP.path4Edge_ne_matching i₁ j₁
      rw [h'] at hm
      exact hm rfl
    · intro h'
      rw [extendedWalkEdge_succ, extendedWalkEdge_succ] at h'
      rcases Prod.mk.inj (hP.edge_injective (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h') with ⟨rfl, rfl⟩
      rfl

/-- The `5n` edges of Step 3 start-attachment are precisely the edges of `G`. -/
theorem extendedWalkEdge_iff_adj (hP : IsStep2Decomp G g P) (x y : Fin n) :
    G.Adj (Sum.inl x) (Sum.inr y) ↔
      ∃ (i : Fin n) (k : Fin 5), extendedWalkEdge g (P i) k = (x, y) := by
  constructor
  · intro hadj
    by_cases hgy : g x = y
    · exact ⟨x, 0, by simp [extendedWalkEdge, hP.start_eq x, hgy]⟩
    · have hres : (residualGraph G g).Adj (Sum.inl x) (Sum.inr y) :=
        ⟨hadj, (matchingGraph_adj_inl_inr g x y).not.mpr hgy⟩
      obtain ⟨i, k, hik⟩ := (hP.edge_iff_residual x y).mp hres
      exact ⟨i, k.succ, by rw [extendedWalkEdge_succ, hik]⟩
  · rintro ⟨i, k, hik⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k hik
    · intro h0
      have hx : (P i).1 = x := congrArg Prod.fst h0
      have hy : g (P i).1 = y := congrArg Prod.snd h0
      rw [← hx, ← hy]
      exact hP.matching_sub ((matchingGraph_adj_inl_inr g (P i).1 (g (P i).1)).mpr rfl)
    · intro hj
      rw [extendedWalkEdge_succ] at hj
      have hadj := hP.path4Edge_adj i j
      rw [hj] at hadj
      exact hadj

/-- Consecutive vertices of `extendedWalkVert g (P i)` are adjacent in `G`. -/
theorem extendedWalkVert_adj (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 5) :
    G.Adj (extendedWalkVert g (P i) k.castSucc) (extendedWalkVert g (P i) k.succ) := by
  fin_cases k
  · exact (hP.matching_sub ((matchingGraph_adj_inl_inr g (P i).1 (g (P i).1)).mpr rfl)).symm
  · exact hP.path4Edge_adj i 0
  · exact (hP.path4Edge_adj i 1).symm
  · exact hP.path4Edge_adj i 2
  · exact (hP.path4Edge_adj i 3).symm

/-- The 5-edge subgraph of `G` produced in Step 3 by attaching the matching edge at the start of
path `P i`. -/
def extendedSubgraph (hP : IsStep2Decomp G g P) (i : Fin n) : G.Subgraph :=
  pathSubgraph G (extendedWalkVert g (P i)) (hP.extendedWalkVert_adj i)

private lemma extendedSubgraph_adj_iff (hP : IsStep2Decomp G g P) (i : Fin n)
    (u v : Fin n ⊕ Fin n) :
    (hP.extendedSubgraph i).Adj u v ↔
      ∃ k : Fin 5,
        (u = Sum.inl (extendedWalkEdge g (P i) k).1 ∧
          v = Sum.inr (extendedWalkEdge g (P i) k).2) ∨
        (u = Sum.inr (extendedWalkEdge g (P i) k).2 ∧
          v = Sum.inl (extendedWalkEdge g (P i) k).1) := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩

/-- The `n` start-extended subgraphs are always pairwise edge-disjoint. -/
theorem extendedSubgraph_pairwise_disjoint (hP : IsStep2Decomp G g P) :
    Pairwise (fun i j ↦
      Disjoint (hP.extendedSubgraph i).edgeSet (hP.extendedSubgraph j).edgeSet) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.Subgraph.mem_edgeSet, extendedSubgraph_adj_iff] at he1 he2
  rcases he1 with ⟨k₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases he2 with ⟨k₂, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · have hpair : extendedWalkEdge g (P i) k₁ = extendedWalkEdge g (P j) k₂ :=
      Prod.ext (Sum.inl.inj hu) (Sum.inr.inj hv)
    exact hij (congrArg Prod.fst
      (hP.extendedWalkEdge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))
  · exact Sum.inl_ne_inr hu
  · exact Sum.inr_ne_inl hu
  · have hpair : extendedWalkEdge g (P i) k₁ = extendedWalkEdge g (P j) k₂ :=
      Prod.ext (Sum.inl.inj hv) (Sum.inr.inj hu)
    exact hij (congrArg Prod.fst
      (hP.extendedWalkEdge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))

/-- The `n` start-extended subgraphs always cover every edge of `G`. -/
theorem extendedSubgraph_covers (hP : IsStep2Decomp G g P) {u v : Fin n ⊕ Fin n}
    (huv : G.Adj u v) : ∃ i : Fin n, (hP.extendedSubgraph i).Adj u v := by
  have hb : (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := hP.bipartite huv
  rcases u with x | y <;> rcases v with x' | y'
  · simp [completeBipartiteGraph_adj] at hb
  · obtain ⟨i, k, hik⟩ := (hP.extendedWalkEdge_iff_adj x y').mp huv
    exact ⟨i, (extendedSubgraph_adj_iff hP i _ _).mpr
      ⟨k, Or.inl ⟨by rw [hik], by rw [hik]⟩⟩⟩
  · obtain ⟨i, k, hik⟩ := (hP.extendedWalkEdge_iff_adj x' y).mp huv.symm
    exact ⟨i, (extendedSubgraph_adj_iff hP i _ _).mpr
      ⟨k, Or.inr ⟨by rw [hik], by rw [hik]⟩⟩⟩
  · simp [completeBipartiteGraph_adj] at hb

/-- Single-path simplicity criterion: because `g x ≠ y₁(x)` already holds by disjointness of `M`
and `G*`, the extended walk at `x` is a simple path of length `5` if and only if
`g x ≠ fourthVertexMap P x`. -/
theorem injective_extendedWalkVert_iff (hP : IsStep2Decomp G g P) (x : Fin n) :
    Function.Injective (extendedWalkVert g (P x)) ↔ g x ≠ fourthVertexMap P x := by
  rw [Papers.arxiv_2201_02332.injective_extendedWalkVert_iff, hP.start_eq x]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hP.simple x, hP.matching_ne_secondVertex x, h⟩⟩

/-- Main criterion of Section 4 (walk form): every start-extended walk is a simple length-5 path
if and only if `g` is an `f`-derangement of the `2`-max function `fourthVertexMap P`. -/
theorem forall_simple_extendedWalk_iff_mem_permFDerangements (hP : IsStep2Decomp G g P) :
    (∀ x : Fin n, Function.Injective (extendedWalkVert g (P x))) ↔
      g ∈ permFDerangements (fourthVertexMap P) := by
  simp [hP.injective_extendedWalkVert_iff]

/-- Main criterion of Section 4 (graph-design form): Step 3 yields a `SimpleGraph.pathGraph 6`-
design of `G` if and only if `g ∈ permFDerangements (fourthVertexMap P)`. -/
theorem isGraphDesign_extended_iff_mem_permFDerangements (hP : IsStep2Decomp G g P) :
    SimpleGraph.IsGraphDesign G (SimpleGraph.pathGraph 6) hP.extendedSubgraph ↔
      g ∈ permFDerangements (fourthVertexMap P) := by
  rw [SimpleGraph.isGraphDesign_iff]
  constructor
  · rintro ⟨hiso, -, -⟩ x
    exact (hP.injective_extendedWalkVert_iff x).mp
      ((nonempty_pathSubgraphCoeIso_iff_injective G _ _).mp (hiso x))
  · intro hg
    refine ⟨fun x ↦ ?_, hP.extendedSubgraph_pairwise_disjoint, fun _ _ huv ↦
      hP.extendedSubgraph_covers huv⟩
    exact (nonempty_pathSubgraphCoeIso_iff_injective G _ _).mpr
      ((hP.injective_extendedWalkVert_iff x).mpr (hg x))

/-- Whenever `g` is an `f`-derangement of `fourthVertexMap P`, the 3-step heuristic produces an
`n`-part `SimpleGraph.pathGraph 6`-design of `G`. -/
theorem hasGraphDesign_of_mem_permFDerangements (hP : IsStep2Decomp G g P)
    (hg : g ∈ permFDerangements (fourthVertexMap P)) :
    SimpleGraph.HasGraphDesign G (SimpleGraph.pathGraph 6) n :=
  ⟨hP.extendedSubgraph, hP.isGraphDesign_extended_iff_mem_permFDerangements.mpr hg⟩

/-! #### End-Attachment Variant -/

/-- The reverse-attachment target map `z ↦ y₁(x₄⁻¹(z))` sending each path's end vertex in `X` to
its second vertex `y₁`. -/
noncomputable def endTargetMap (hP : IsStep2Decomp G g P) (z : Fin n) : Fin n :=
  secondVertexMap P ((Equiv.ofBijective (fun x : Fin n ↦ (P x).2.2.2.2) hP.end_bijective).symm z)

/-- Evaluation of `endTargetMap` on the end vertex `(P x).2.2.2.2` of path `P x`. -/
@[simp]
theorem endTargetMap_end (hP : IsStep2Decomp G g P) (x : Fin n) :
    hP.endTargetMap (P x).2.2.2.2 = secondVertexMap P x := by
  dsimp [endTargetMap]
  rw [show (P x).2.2.2.2 = (Equiv.ofBijective (fun i : Fin n ↦ (P i).2.2.2.2) hP.end_bijective) x
    from rfl, Equiv.symm_apply_apply]

/-- The end-attachment target map `hP.endTargetMap` is also always a `2`-max function. -/
theorem isKMax_two_endTargetMap (hP : IsStep2Decomp G g P) :
    IsKMax 2 hP.endTargetMap := by
  intro y
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun x : Fin n ↦ (P x).2.2.2.2) hP.end_bijective
  have hEq : fiberFinset hP.endTargetMap y =
      (fiberFinset (secondVertexMap P) y).map e.toEmbedding := by
    ext z
    simp only [mem_fiberFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [endTargetMap, e] using hx
  rw [hEq, Finset.card_map]
  exact hP.isKMax_two_secondVertexMap y

private lemma endExtendedWalkEdge_castSucc (g : Equiv.Perm (Fin n))
    (p : Fin n × Fin n × Fin n × Fin n × Fin n) (k : Fin 4) :
    endExtendedWalkEdge g p k.castSucc = path4Edge p k := by
  fin_cases k <;> rfl

/-- The `5n` edges produced by end-attachment are always pairwise distinct. -/
theorem endExtendedWalkEdge_injective (hP : IsStep2Decomp G g P) :
    Function.Injective (fun p : Fin n × Fin 5 ↦ endExtendedWalkEdge g (P p.1) p.2) := by
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
  dsimp only at h
  revert h
  refine Fin.lastCases ?_ (fun j₁ ↦ ?_) k₁
  · refine Fin.lastCases ?_ (fun j₂ ↦ ?_) k₂
    · intro h'
      exact Prod.ext (hP.end_bijective.1 (congrArg Prod.fst h')) rfl
    · intro h'
      exfalso
      rw [endExtendedWalkEdge_castSucc] at h'
      have hm := hP.path4Edge_ne_matching i₂ j₂
      rw [← h'] at hm
      exact hm rfl
  · refine Fin.lastCases ?_ (fun j₂ ↦ ?_) k₂
    · intro h'
      exfalso
      rw [endExtendedWalkEdge_castSucc] at h'
      have hm := hP.path4Edge_ne_matching i₁ j₁
      rw [h'] at hm
      exact hm rfl
    · intro h'
      rw [endExtendedWalkEdge_castSucc, endExtendedWalkEdge_castSucc] at h'
      rcases Prod.mk.inj (hP.edge_injective (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h') with ⟨rfl, rfl⟩
      rfl

/-- The `5n` edges of end-attachment are precisely the edges of `G`. -/
theorem endExtendedWalkEdge_iff_adj (hP : IsStep2Decomp G g P) (x y : Fin n) :
    G.Adj (Sum.inl x) (Sum.inr y) ↔
      ∃ (i : Fin n) (k : Fin 5), endExtendedWalkEdge g (P i) k = (x, y) := by
  constructor
  · intro hadj
    by_cases hgy : g x = y
    · obtain ⟨i, hi⟩ := hP.end_bijective.2 x
      exact ⟨i, Fin.last 4, by simp [endExtendedWalkEdge, hi, hgy]⟩
    · have hres : (residualGraph G g).Adj (Sum.inl x) (Sum.inr y) :=
        ⟨hadj, (matchingGraph_adj_inl_inr g x y).not.mpr hgy⟩
      obtain ⟨i, k, hik⟩ := (hP.edge_iff_residual x y).mp hres
      exact ⟨i, k.castSucc, by rw [endExtendedWalkEdge_castSucc, hik]⟩
  · rintro ⟨i, k, hik⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k hik
    · intro h4
      have hx : (P i).2.2.2.2 = x := congrArg Prod.fst h4
      have hy : g (P i).2.2.2.2 = y := congrArg Prod.snd h4
      rw [← hx, ← hy]
      exact hP.matching_sub
        ((matchingGraph_adj_inl_inr g (P i).2.2.2.2 (g (P i).2.2.2.2)).mpr rfl)
    · intro hj
      rw [endExtendedWalkEdge_castSucc] at hj
      have hadj := hP.path4Edge_adj i j
      rw [hj] at hadj
      exact hadj

/-- Consecutive vertices of `endExtendedWalkVert g (P i)` are adjacent in `G`. -/
theorem endExtendedWalkVert_adj (hP : IsStep2Decomp G g P) (i : Fin n) (k : Fin 5) :
    G.Adj (endExtendedWalkVert g (P i) k.castSucc) (endExtendedWalkVert g (P i) k.succ) := by
  fin_cases k
  · exact hP.path4Edge_adj i 0
  · exact (hP.path4Edge_adj i 1).symm
  · exact hP.path4Edge_adj i 2
  · exact (hP.path4Edge_adj i 3).symm
  · exact hP.matching_sub
      ((matchingGraph_adj_inl_inr g (P i).2.2.2.2 (g (P i).2.2.2.2)).mpr rfl)

/-- The 5-edge subgraph of `G` produced by attaching the matching edge at the end of `P i`. -/
def endExtendedSubgraph (hP : IsStep2Decomp G g P) (i : Fin n) : G.Subgraph :=
  pathSubgraph G (endExtendedWalkVert g (P i)) (hP.endExtendedWalkVert_adj i)

private lemma endExtendedSubgraph_adj_iff (hP : IsStep2Decomp G g P) (i : Fin n)
    (u v : Fin n ⊕ Fin n) :
    (hP.endExtendedSubgraph i).Adj u v ↔
      ∃ k : Fin 5,
        (u = Sum.inl (endExtendedWalkEdge g (P i) k).1 ∧
          v = Sum.inr (endExtendedWalkEdge g (P i) k).2) ∨
        (u = Sum.inr (endExtendedWalkEdge g (P i) k).2 ∧
          v = Sum.inl (endExtendedWalkEdge g (P i) k).1) := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩

/-- End-attachment yields a simple length-5 path at `x` if and only if
`g (x₄(x)) ≠ y₁(x)`. -/
theorem injective_endExtendedWalkVert_iff (hP : IsStep2Decomp G g P) (x : Fin n) :
    Function.Injective (endExtendedWalkVert g (P x)) ↔
      g (P x).2.2.2.2 ≠ secondVertexMap P x := by
  rw [Papers.arxiv_2201_02332.injective_endExtendedWalkVert_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hP.simple x, h, hP.matching_end_ne_fourthVertex x⟩⟩

/-- End-attachment yields simple length-5 paths for all `x` if and only if `g` is an
`f`-derangement of the `2`-max function `hP.endTargetMap`. -/
theorem forall_simple_endExtendedWalk_iff_mem_permFDerangements (hP : IsStep2Decomp G g P) :
    (∀ x : Fin n, Function.Injective (endExtendedWalkVert g (P x))) ↔
      g ∈ permFDerangements hP.endTargetMap := by
  simp only [hP.injective_endExtendedWalkVert_iff, mem_permFDerangements_iff]
  constructor
  · intro h z
    obtain ⟨x, rfl⟩ := hP.end_bijective.2 z
    rw [hP.endTargetMap_end x]
    exact h x
  · intro h x
    simpa [hP.endTargetMap_end x] using h (P x).2.2.2.2

/-- Graph-design criterion for end-attachment: `hP.endExtendedSubgraph` is a
`SimpleGraph.pathGraph 6`-design of `G` if and only if `g ∈ permFDerangements hP.endTargetMap`. -/
theorem isGraphDesign_endExtended_iff_mem_permFDerangements (hP : IsStep2Decomp G g P) :
    SimpleGraph.IsGraphDesign G (SimpleGraph.pathGraph 6) hP.endExtendedSubgraph ↔
      g ∈ permFDerangements hP.endTargetMap := by
  rw [SimpleGraph.isGraphDesign_iff]
  constructor
  · rintro ⟨hiso, -, -⟩
    exact hP.forall_simple_endExtendedWalk_iff_mem_permFDerangements.mp fun x ↦
      (nonempty_pathSubgraphCoeIso_iff_injective G _ _).mp (hiso x)
  · intro hg
    have hsimp := hP.forall_simple_endExtendedWalk_iff_mem_permFDerangements.mpr hg
    refine ⟨fun x ↦ (nonempty_pathSubgraphCoeIso_iff_injective G _ _).mpr (hsimp x),
      fun i j hij ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp only
      rw [Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, endExtendedSubgraph_adj_iff] at he1 he2
      rcases he1 with ⟨k₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        rcases he2 with ⟨k₂, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have hpair : endExtendedWalkEdge g (P i) k₁ = endExtendedWalkEdge g (P j) k₂ :=
          Prod.ext (Sum.inl.inj hu) (Sum.inr.inj hv)
        exact hij (congrArg Prod.fst
          (hP.endExtendedWalkEdge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))
      · exact Sum.inl_ne_inr hu
      · exact Sum.inr_ne_inl hu
      · have hpair : endExtendedWalkEdge g (P i) k₁ = endExtendedWalkEdge g (P j) k₂ :=
          Prod.ext (Sum.inl.inj hv) (Sum.inr.inj hu)
        exact hij (congrArg Prod.fst
          (hP.endExtendedWalkEdge_injective (a₁ := (i, k₁)) (a₂ := (j, k₂)) hpair))
    · have hb : (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := hP.bipartite huv
      rcases u with x | y <;> rcases v with x' | y'
      · simp [completeBipartiteGraph_adj] at hb
      · obtain ⟨i, k, hik⟩ := (hP.endExtendedWalkEdge_iff_adj x y').mp huv
        exact ⟨i, (endExtendedSubgraph_adj_iff hP i _ _).mpr
          ⟨k, Or.inl ⟨by rw [hik], by rw [hik]⟩⟩⟩
      · obtain ⟨i, k, hik⟩ := (hP.endExtendedWalkEdge_iff_adj x' y).mp huv.symm
        exact ⟨i, (endExtendedSubgraph_adj_iff hP i _ _).mpr
          ⟨k, Or.inr ⟨by rw [hik], by rw [hik]⟩⟩⟩
      · simp [completeBipartiteGraph_adj] at hb

/-- Whenever `g` is an `f`-derangement of `hP.endTargetMap`, end-attachment produces an `n`-part
`SimpleGraph.pathGraph 6`-design of `G`. -/
theorem hasGraphDesign_of_mem_permFDerangements_end (hP : IsStep2Decomp G g P)
    (hg : g ∈ permFDerangements hP.endTargetMap) :
    SimpleGraph.HasGraphDesign G (SimpleGraph.pathGraph 6) n :=
  ⟨hP.endExtendedSubgraph, hP.isGraphDesign_endExtended_iff_mem_permFDerangements.mpr hg⟩

end IsStep2Decomp

/-- **König's Perfect Matching Theorem** for regular bipartite graphs (`main.tex:215`): every
`d`-regular bipartite graph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` with `d ≥ 1` contains a
perfect matching `matchingGraph g ≤ G`. -/
theorem exists_perfectMatching_of_isRegularOfDegree {d : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hBip : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (hReg : G.IsRegularOfDegree d) :
    ∃ g : Equiv.Perm (Fin n), matchingGraph g ≤ G := by
  let t : Fin n → Finset (Fin n) :=
    fun x ↦ Finset.univ.filter (fun y ↦ G.Adj (Sum.inl x) (Sum.inr y))
  have ht_card : ∀ x : Fin n, (t x).card = d := fun x ↦ by
    have hnb : G.neighborFinset (Sum.inl x) = (t x).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w; rcases w with a | b
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro hadj; have := hBip hadj; simp [completeBipartiteGraph_adj] at this
      · simp [t, SimpleGraph.mem_neighborFinset]
    have hdeg := hReg (Sum.inl x)
    rw [SimpleGraph.degree, hnb, Finset.card_map] at hdeg
    exact hdeg
  have ht_in : ∀ y : Fin n, (Finset.univ.filter (fun x : Fin n ↦ y ∈ t x)).card = d := fun y ↦ by
    have hnb : G.neighborFinset (Sum.inr y) =
        (Finset.univ.filter (fun x : Fin n ↦ y ∈ t x)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w; rcases w with a | b
      · simp [t, SimpleGraph.mem_neighborFinset, G.adj_comm]
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro hadj; have := hBip hadj; simp [completeBipartiteGraph_adj] at this
    have hdeg := hReg (Sum.inr y)
    rw [SimpleGraph.degree, hnb, Finset.card_map] at hdeg
    exact hdeg
  have hHall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := fun s ↦ by
    have h1 : d * s.card = ∑ x ∈ s, ∑ y ∈ s.biUnion t, if y ∈ t x then 1 else 0 := by
      calc d * s.card = ∑ _x ∈ s, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ x ∈ s, (t x).card := Finset.sum_congr rfl fun x _ ↦ (ht_card x).symm
        _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, if y ∈ t x then 1 else 0 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun hy ↦ ⟨⟨x, hx, hy⟩, hy⟩, fun h ↦ h.2⟩
    have h2 : ∑ y ∈ s.biUnion t, ∑ x ∈ s, (if y ∈ t x then 1 else 0) ≤
        d * (s.biUnion t).card := by
      calc ∑ y ∈ s.biUnion t, ∑ x ∈ s, (if y ∈ t x then 1 else 0)
          ≤ ∑ y ∈ s.biUnion t, ∑ x ∈ Finset.univ, (if y ∈ t x then 1 else 0) :=
            Finset.sum_le_sum fun y _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                (fun _ _ _ ↦ Nat.zero_le _)
        _ = ∑ _y ∈ s.biUnion t, d := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id, ht_in y]
        _ = d * (s.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_comm] at h1
    exact Nat.le_of_mul_le_mul_left (h1 ▸ h2) (by omega)
  obtain ⟨f, hfInj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let g : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
  refine ⟨g, ?_⟩
  rintro (x | y) (x' | y') h
  · exact h.elim
  · have hEq : f x = y' := h
    have hmem : y' ∈ t x := hEq ▸ hft x
    exact (Finset.mem_filter.mp hmem).2
  · have hEq : f x' = y := h
    have hmem : y ∈ t x' := hEq ▸ hft x'
    exact (Finset.mem_filter.mp hmem).2.symm
  · exact h.elim

private lemma exists_kMatchingDecomp_of_isRegularOfDegree :
    ∀ (d : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G ≤ completeBipartiteGraph (Fin n) (Fin n) → G.IsRegularOfDegree d →
      ∃ M : Fin d → Equiv.Perm (Fin n),
        Pairwise (fun i j ↦ ∀ x : Fin n, M i x ≠ M j x) ∧
          ∀ x y : Fin n, G.Adj (Sum.inl x) (Sum.inr y) ↔ ∃ i : Fin d, M i x = y := by
  intro d
  induction d with
  | zero =>
    intro G _ _ hReg
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun x y ↦ ?_⟩
    constructor
    · intro hadj
      have hpos : 0 < G.degree (Sum.inl x) :=
        Finset.card_pos.mpr ⟨Sum.inr y, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩
      rw [hReg (Sum.inl x)] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ d ih =>
    intro G _ hBip hReg
    obtain ⟨g, hg⟩ := exists_perfectMatching_of_isRegularOfDegree (Nat.succ_pos d) G hBip hReg
    have hBip' : residualGraph G g ≤ completeBipartiteGraph (Fin n) (Fin n) :=
      fun _ _ h ↦ hBip h.1
    have hReg' : (residualGraph G g).IsRegularOfDegree d := fun v ↦ by
      rw [degree_residualGraph G g hg v, hReg v]; omega
    obtain ⟨M', hPair', hAdj'⟩ := ih (residualGraph G g) hBip' hReg'
    let M : Fin (d + 1) → Equiv.Perm (Fin n) := Fin.cons g M'
    have hNeG : ∀ (j : Fin d) (x : Fin n), M' j x ≠ g x := fun j x hEq ↦ by
      have hadj : (residualGraph G g).Adj (Sum.inl x) (Sum.inr (M' j x)) :=
        (hAdj' x (M' j x)).mpr ⟨j, rfl⟩
      exact hadj.2 (by simpa [matchingGraph_adj_inl_inr] using hEq.symm)
    refine ⟨M, ?_, ?_⟩
    · intro i j hij x
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simpa [M] using (hNeG j' x).symm
      | succ i' =>
        cases j using Fin.cases with
        | zero => simpa [M] using hNeG i' x
        | succ j' =>
          have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          simpa [M] using hPair' hne x
    · intro x y
      constructor
      · intro hadj
        by_cases hgx : g x = y
        · exact ⟨0, hgx⟩
        · have hadj' : (residualGraph G g).Adj (Sum.inl x) (Sum.inr y) :=
            ⟨hadj, by simpa [matchingGraph_adj_inl_inr] using hgx⟩
          obtain ⟨i, hi⟩ := (hAdj' x y).mp hadj'
          exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact hg (by simpa [M, matchingGraph_adj_inl_inr] using hi)
        | succ i' => exact ((hAdj' x y).mpr ⟨i', hi⟩).1

/-- A decomposition of a bipartite graph `G` into `5` edge-disjoint perfect matchings. -/
@[expose] def IsFiveMatchingDecomp (G : SimpleGraph (Fin n ⊕ Fin n))
    (M : Fin 5 → Equiv.Perm (Fin n)) : Prop :=
  G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
    Pairwise (fun i j ↦ ∀ x : Fin n, M i x ≠ M j x) ∧
    ∀ x y : Fin n, G.Adj (Sum.inl x) (Sum.inr y) ↔ ∃ i : Fin 5, M i x = y

/-- Characterization of `IsFiveMatchingDecomp`. -/
@[simp, grind =]
theorem isFiveMatchingDecomp_iff (G : SimpleGraph (Fin n ⊕ Fin n))
    (M : Fin 5 → Equiv.Perm (Fin n)) :
    IsFiveMatchingDecomp G M ↔
      G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
        Pairwise (fun i j ↦ ∀ x : Fin n, M i x ≠ M j x) ∧
        ∀ x y : Fin n, G.Adj (Sum.inl x) (Sum.inr y) ↔ ∃ i : Fin 5, M i x = y :=
  Iff.rfl

/-- **König's 5-Matching Decomposition Theorem** (`main.tex:215, 240`): every `5`-regular bipartite
graph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` decomposes into `5` edge-disjoint perfect
matchings. -/
theorem exists_isFiveMatchingDecomp (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hBip : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (hReg : G.IsRegularOfDegree 5) :
    ∃ M : Fin 5 → Equiv.Perm (Fin n), IsFiveMatchingDecomp G M := by
  obtain ⟨M, hPair, hAdj⟩ := exists_kMatchingDecomp_of_isRegularOfDegree 5 G hBip hReg
  exact ⟨M, hBip, hPair, hAdj⟩

/-- Every matching in a `5`-matching decomposition is a subgraph of `G`. -/
theorem IsFiveMatchingDecomp.matchingGraph_le {G : SimpleGraph (Fin n ⊕ Fin n)}
    {M : Fin 5 → Equiv.Perm (Fin n)} (hM : IsFiveMatchingDecomp G M) (i : Fin 5) :
    matchingGraph (M i) ≤ G := by
  rintro (x | y) (x' | y') h
  · exact h.elim
  · exact (hM.2.2 x y').mpr ⟨i, h⟩
  · exact ((hM.2.2 x' y).mpr ⟨i, h⟩).symm
  · exact h.elim

/-- Any graph admitting a `5`-matching decomposition is `5`-regular. -/
theorem IsFiveMatchingDecomp.isRegularOfDegree_five {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] {M : Fin 5 → Equiv.Perm (Fin n)} (hM : IsFiveMatchingDecomp G M) :
    G.IsRegularOfDegree 5 := by
  intro v
  rcases v with x | y
  · have hnb : G.neighborFinset (Sum.inl x) =
        Finset.univ.image (fun i : Fin 5 ↦ Sum.inr (M i x)) := by
      ext w
      rcases w with a | b
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
          true_and, reduceCtorEq, exists_false, iff_false]
        intro hadj; have := hM.1 hadj; simp [completeBipartiteGraph_adj] at this
      · simp [SimpleGraph.mem_neighborFinset, hM.2.2]
    rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective]
    · simp
    · intro i j hEq
      by_contra hne
      exact hM.2.1 hne x (Sum.inr.inj hEq)
  · have hnb : G.neighborFinset (Sum.inr y) =
        Finset.univ.image (fun i : Fin 5 ↦ Sum.inl ((M i).symm y)) := by
      ext w
      rcases w with a | b
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
          Sum.inl.injEq, G.adj_comm, hM.2.2]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Equiv.symm_apply_eq (M i)).mpr hi.symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, ((Equiv.symm_apply_eq (M i)).mp hi).symm⟩⟩
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
          true_and, reduceCtorEq, exists_false, iff_false]
        intro hadj; have := hM.1 hadj; simp [completeBipartiteGraph_adj] at this
    rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective]
    · simp
    · intro i j hEq
      by_contra hne
      have hx : (M i).symm y = (M j).symm y := Sum.inl.inj hEq
      have hMi : M i ((M i).symm y) = y := (M i).apply_symm_apply y
      have hMj : M j ((M i).symm y) = y := by rw [hx, (M j).apply_symm_apply]
      exact hM.2.1 hne ((M i).symm y) (hMi.trans hMj.symm)

/-- Removing any matching `M i` of a `5`-matching decomposition leaves a `4`-regular residual
bipartite graph (`main.tex:215`). -/
theorem IsFiveMatchingDecomp.isRegularOfDegree_residualGraph {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] {M : Fin 5 → Equiv.Perm (Fin n)} (hM : IsFiveMatchingDecomp G M)
    (i : Fin 5) : (residualGraph G (M i)).IsRegularOfDegree 4 :=
  Papers.arxiv_2201_02332.isRegularOfDegree_residualGraph G (M i)
    hM.isRegularOfDegree_five (hM.matchingGraph_le i)

/-- If any of the `5 * 2 = 10` options `(i, attachEnd) : Fin 5 × Bool` satisfies the corresponding
`f`-derangement condition, then `G` admits an `n`-part `SimpleGraph.pathGraph 6`-design
(`main.tex:240`). -/
theorem hasGraphDesign_of_exists_option {G : SimpleGraph (Fin n ⊕ Fin n)}
    {M : Fin 5 → Equiv.Perm (Fin n)}
    {P : Fin 5 → Fin n → Fin n × Fin n × Fin n × Fin n × Fin n}
    (hP : ∀ i : Fin 5, IsStep2Decomp G (M i) (P i))
    (hOpt : ∃ opt : Fin 5 × Bool,
      if opt.2 then M opt.1 ∈ permFDerangements (hP opt.1).endTargetMap
      else M opt.1 ∈ permFDerangements (fourthVertexMap (P opt.1))) :
    SimpleGraph.HasGraphDesign G (SimpleGraph.pathGraph 6) n := by
  rcases hOpt with ⟨⟨i, b⟩, hb⟩
  cases b
  · exact (hP i).hasGraphDesign_of_mem_permFDerangements hb
  · exact (hP i).hasGraphDesign_of_mem_permFDerangements_end hb

/-- End-to-end `5 * 2 = 10` options theorem (`main.tex:215, 240`): every `5`-regular bipartite
graph `G ≤ completeBipartiteGraph (Fin n) (Fin n)` admits a `5`-matching decomposition `M` whose
`10 = Fintype.card (Fin 5 × Bool)` start/end-attachment options each yield a `pathGraph 6`-design
whenever the corresponding `2`-max `f`-derangement condition holds. -/
theorem hasGraphDesign_of_fiveRegular_bipartite_options (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] (hBip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hReg : G.IsRegularOfDegree 5) :
    ∃ M : Fin 5 → Equiv.Perm (Fin n),
      IsFiveMatchingDecomp G M ∧
        Fintype.card (Fin 5 × Bool) = 5 * 2 ∧
        ∀ (P : Fin 5 → Fin n → Fin n × Fin n × Fin n × Fin n × Fin n)
          (hP : ∀ i : Fin 5, IsStep2Decomp G (M i) (P i)),
          (∃ opt : Fin 5 × Bool,
            if opt.2 then M opt.1 ∈ permFDerangements (hP opt.1).endTargetMap
            else M opt.1 ∈ permFDerangements (fourthVertexMap (P opt.1))) →
          SimpleGraph.HasGraphDesign G (SimpleGraph.pathGraph 6) n := by
  obtain ⟨M, hM⟩ := exists_isFiveMatchingDecomp G hBip hReg
  exact ⟨M, hM, by simp, fun _ hP hOpt ↦ hasGraphDesign_of_exists_option hP hOpt⟩

/-- Concrete witness for `IsFiveMatchingDecomp`: the five cyclic-shift permutations decompose
`K_{5,5}` into `5` edge-disjoint perfect matchings. -/
theorem isFiveMatchingDecomp_completeBipartiteGraph_five :
    IsFiveMatchingDecomp (completeBipartiteGraph (Fin 5) (Fin 5))
      (fun i : Fin 5 ↦ Equiv.addRight i) := by
  refine ⟨le_rfl, fun i j hij x hEq ↦ ?_, fun x y ↦ ?_⟩
  · exact hij (add_left_cancel hEq)
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
      Sum.isRight_inl, Sum.isLeft_inr, Equiv.coe_addRight]
    exact ⟨fun _ ↦ ⟨y - x, add_sub_cancel x y⟩, fun _ ↦ Or.inl trivial⟩

end HeuristicAlgorithm

end Papers.arxiv_2201_02332
