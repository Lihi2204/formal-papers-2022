module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Deborah Olayide Ajayi, "On the Maximum Induced Matching Number of a Stacked-book
   graph", arXiv:2209.10855v2, https://arxiv.org/abs/2209.10855. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Stacked-Book Graphs and Distance Compatibility for Induced Matchings

This module defines the finite star graph `finStarGraph m` on `Fin m` centered at vertex `0`, the
stacked-book graph `stackedBookGraph m n = finStarGraph m □ pathGraph n` on `Fin m × Fin n` from
`arXiv:2209.10855v2`, canonical structural embeddings of factor stars, leaf paths, and contiguous
column slices, the isomorphism `stackedBookGraph 3 n ≃g pathGraph 3 □ pathGraph n`, and the
distance-compatibility criterion for two-edge induced matchings.

## Main declarations

- **Finite star and stacked-book graphs**:
  `Papers.arxiv_2209_10855.finStarGraph`, `Papers.arxiv_2209_10855.stackedBookGraph`,
  `Papers.arxiv_2209_10855.connected_finStarGraph`,
  `Papers.arxiv_2209_10855.diam_finStarGraph`,
  `Papers.arxiv_2209_10855.connected_stackedBookGraph`,
  `Papers.arxiv_2209_10855.edist_stackedBookGraph`,
  `Papers.arxiv_2209_10855.dist_stackedBookGraph`.
- **Structural embeddings and isomorphisms**:
  `Papers.arxiv_2209_10855.factorStarEmbedding`,
  `Papers.arxiv_2209_10855.leafPathEmbedding`,
  `Papers.arxiv_2209_10855.pathSliceEmbedding`,
  `Papers.arxiv_2209_10855.columnSliceEmbedding`,
  `Papers.arxiv_2209_10855.columnRevIso`,
  `Papers.arxiv_2209_10855.stackedBookOneIsoStar`,
  `Papers.arxiv_2209_10855.finStarThreeIsoPathThree`,
  `Papers.arxiv_2209_10855.stackedBookThreeIsoGrid`.
- **Pairwise distance criterion for induced matchings**:
  `Papers.arxiv_2209_10855.isInducedMatching_pair_of_edist`,
  `Papers.arxiv_2209_10855.isInducedMatching_pair_of_dist`,
  `Papers.arxiv_2209_10855.lem2_fixed_matching_counterexample`,
  `Papers.arxiv_2209_10855.lem2_same_endpoint_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.10855v2`):
- Section 2.1: `finStarGraph`, `stackedBookGraph`, `factorStarEmbedding`,
  `leafPathEmbedding`, `columnSliceEmbedding`, `stackedBookOneIsoStar`,
  `stackedBookThreeIsoGrid`.
- Section 3, Lemma 3.2: `isInducedMatching_pair_of_edist`,
  `isInducedMatching_pair_of_dist`, `lem2_fixed_matching_counterexample`,
  `lem2_same_endpoint_counterexample`.
-/

public section

namespace Papers.arxiv_2209_10855

open SimpleGraph

/-! ### 1. Finite Star Graph `S_m` on `Fin m` -/

/-- The finite star graph `S_m` on `Fin m` with central vertex `0` and `m - 1` pendant leaves
`{1, ..., m - 1}` when `0 < m` (and `⊥` when `m = 0`). -/
def finStarGraph (m : ℕ) : SimpleGraph (Fin m) :=
  if hm : 0 < m then SimpleGraph.starGraph ⟨0, hm⟩ else ⊥

/-- Definitional expansion of `finStarGraph`. -/
lemma finStarGraph_def (m : ℕ) :
    finStarGraph m = if hm : 0 < m then SimpleGraph.starGraph ⟨0, hm⟩ else ⊥ := (rfl)

/-- For `0 < m`, `finStarGraph m` coincides with `SimpleGraph.starGraph ⟨0, hm⟩`. -/
theorem finStarGraph_eq_starGraph_of_pos {m : ℕ} (hm : 0 < m) :
    finStarGraph m = SimpleGraph.starGraph ⟨0, hm⟩ := by
  simp [finStarGraph_def, hm]

/-- When `[NeZero m]`, `finStarGraph m` coincides with `SimpleGraph.starGraph (0 : Fin m)`. -/
@[simp]
theorem finStarGraph_eq_starGraph (m : ℕ) [NeZero m] :
    finStarGraph m = SimpleGraph.starGraph (0 : Fin m) := by
  have hm : 0 < m := NeZero.pos m
  rw [finStarGraph_eq_starGraph_of_pos hm]
  rfl

/-- On `0` vertices, `finStarGraph 0 = ⊥`. -/
@[simp]
theorem finStarGraph_zero : finStarGraph 0 = ⊥ := (rfl)

/-- Decidability of adjacency in `finStarGraph m`. -/
instance instDecidableRelFinStarGraphAdj (m : ℕ) : DecidableRel (finStarGraph m).Adj := by
  intro u v
  rw [finStarGraph_def]
  split_ifs with hm
  · exact inferInstanceAs (Decidable ((SimpleGraph.starGraph ⟨0, hm⟩).Adj u v))
  · exact inferInstanceAs (Decidable ((⊥ : SimpleGraph (Fin m)).Adj u v))

/-- Adjacency characterization in `finStarGraph m`: two vertices `u, v : Fin m` are adjacent if and
only if `u ≠ v` and one of `u, v` is the central vertex `0`. -/
@[simp, grind =]
theorem finStarGraph_adj {m : ℕ} {u v : Fin m} :
    (finStarGraph m).Adj u v ↔ u ≠ v ∧ (u.val = 0 ∨ v.val = 0) := by
  rw [finStarGraph_def]
  split_ifs with hm
  · simp [Fin.ext_iff]
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hm ▸ u)

/-- For `1 ≤ m`, `finStarGraph m` is connected. -/
theorem connected_finStarGraph {m : ℕ} (hm : 1 ≤ m) : (finStarGraph m).Connected := by
  rw [finStarGraph_eq_starGraph_of_pos hm]
  exact SimpleGraph.connected_starGraph (⟨0, hm⟩ : Fin m)

/-- For `3 ≤ m`, `finStarGraph m` has diameter `2`. -/
theorem diam_finStarGraph {m : ℕ} (hm : 3 ≤ m) : (finStarGraph m).diam = 2 := by
  have hpos : 0 < m := by omega
  rw [finStarGraph_eq_starGraph_of_pos hpos]
  refine SimpleGraph.diam_starGraph_eq_two (⟨0, hpos⟩ : Fin m) ?_
  refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]

/-! ### 2. Stacked-Book Graph `G_{m,n} = S_m □ P_n` -/

/-- The **stacked-book graph** `G_{m,n} = S_m □ P_n` on `Fin m × Fin n`, defined as the Cartesian
(box) product of `finStarGraph m` and `SimpleGraph.pathGraph n`. -/
def stackedBookGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  finStarGraph m □ SimpleGraph.pathGraph n

/-- Definitional expansion of `stackedBookGraph`. -/
lemma stackedBookGraph_def (m n : ℕ) :
    stackedBookGraph m n = finStarGraph m □ SimpleGraph.pathGraph n := (rfl)

/-- For `[NeZero m]`, `stackedBookGraph m n` is `starGraph (0 : Fin m) □ pathGraph n`. -/
theorem stackedBookGraph_eq_boxProd_starGraph (m n : ℕ) [NeZero m] :
    stackedBookGraph m n = SimpleGraph.starGraph (0 : Fin m) □ SimpleGraph.pathGraph n := by
  rw [stackedBookGraph_def, finStarGraph_eq_starGraph]

/-- Decidability of adjacency in `stackedBookGraph m n`. -/
instance instDecidableRelStackedBookGraphAdj (m n : ℕ) :
    DecidableRel (stackedBookGraph m n).Adj := by
  intro x y
  rw [stackedBookGraph_def]
  exact decidable_of_iff' _ SimpleGraph.boxProd_adj

/-- Explicit coordinatewise adjacency characterization of `stackedBookGraph m n`. -/
@[simp, grind =]
theorem stackedBookGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (stackedBookGraph m n).Adj x y ↔
      ((x.1 ≠ y.1 ∧ (x.1.val = 0 ∨ y.1.val = 0)) ∧ x.2 = y.2) ∨
        ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1) := by
  rw [stackedBookGraph_def, SimpleGraph.boxProd_adj, finStarGraph_adj, SimpleGraph.pathGraph_adj]

/-- Adjacency within a single factor star `S_m(j)` of `stackedBookGraph m n`. -/
theorem stackedBookGraph_adj_left {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n} :
    (stackedBookGraph m n).Adj (i₁, j) (i₂, j) ↔ (finStarGraph m).Adj i₁ i₂ := by
  rw [stackedBookGraph_def, SimpleGraph.boxProd_adj_left]

/-- Adjacency along a single horizontal `P_n`-fiber of `stackedBookGraph m n`. -/
theorem stackedBookGraph_adj_right {m n : ℕ} {i : Fin m} {j₁ j₂ : Fin n} :
    (stackedBookGraph m n).Adj (i, j₁) (i, j₂) ↔ (SimpleGraph.pathGraph n).Adj j₁ j₂ := by
  rw [stackedBookGraph_def, SimpleGraph.boxProd_adj_right]

/-- For `1 ≤ m` and `1 ≤ n`, `stackedBookGraph m n` is connected. -/
theorem connected_stackedBookGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (stackedBookGraph m n).Connected := by
  rw [stackedBookGraph_def]
  exact (connected_finStarGraph hm).boxProd (SimpleGraph.connected_pathGraph.mpr (by omega))

/-- Extended distance in `stackedBookGraph m n` decomposes additively across coordinates. -/
theorem edist_stackedBookGraph {m n : ℕ} (x y : Fin m × Fin n) :
    (stackedBookGraph m n).edist x y =
      (finStarGraph m).edist x.1 y.1 + (SimpleGraph.pathGraph n).edist x.2 y.2 := by
  rw [stackedBookGraph_def, SimpleGraph.edist_boxProd]

/-- For `1 ≤ m` and `1 ≤ n`, integer-valued graph distance in `stackedBookGraph m n` decomposes
additively across the star and path coordinates. -/
theorem dist_stackedBookGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x y : Fin m × Fin n) :
    (stackedBookGraph m n).dist x y =
      (finStarGraph m).dist x.1 y.1 + (SimpleGraph.pathGraph n).dist x.2 y.2 := by
  have hconn := connected_stackedBookGraph hm hn
  have hconnS := connected_finStarGraph hm
  have hconnP : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hEq : ((stackedBookGraph m n).dist x y : ℕ∞) =
      ((finStarGraph m).dist x.1 y.1 + (SimpleGraph.pathGraph n).dist x.2 y.2 : ℕ) := by
    push_cast
    rw [(hconn x y).coe_dist_eq_edist, (hconnS x.1 y.1).coe_dist_eq_edist,
      (hconnP x.2 y.2).coe_dist_eq_edist, edist_stackedBookGraph]
  exact_mod_cast hEq

/-! ### 3. Canonical Factor, Path, and Slice Embeddings -/

/-- Canonical induced embedding of the `j`-th factor star `S_m(j)` into `stackedBookGraph m n`. -/
def factorStarEmbedding (m : ℕ) {n : ℕ} (j : Fin n) :
    finStarGraph m ↪g stackedBookGraph m n :=
  (finStarGraph m).boxProdLeft (SimpleGraph.pathGraph n) j

/-- Application of `factorStarEmbedding`. -/
@[simp]
theorem factorStarEmbedding_apply (m : ℕ) {n : ℕ} (j : Fin n) (i : Fin m) :
    factorStarEmbedding m j i = (i, j) := (rfl)

/-- Canonical induced embedding of the `i`-th horizontal path `P_n(i)` into
`stackedBookGraph m n`. -/
def leafPathEmbedding {m : ℕ} (n : ℕ) (i : Fin m) :
    SimpleGraph.pathGraph n ↪g stackedBookGraph m n :=
  (finStarGraph m).boxProdRight (SimpleGraph.pathGraph n) i

/-- Application of `leafPathEmbedding`. -/
@[simp]
theorem leafPathEmbedding_apply {m : ℕ} (n : ℕ) (i : Fin m) (j : Fin n) :
    leafPathEmbedding n i j = (i, j) := (rfl)

/-- Induced embedding of `pathGraph k` into `pathGraph n` as the contiguous subinterval
`{a, a + 1, ..., a + k - 1}`. -/
def pathSliceEmbedding {k n : ℕ} (a : ℕ) (h : a + k ≤ n) :
    SimpleGraph.pathGraph k ↪g SimpleGraph.pathGraph n where
  toFun j := ⟨a + j.val, by omega⟩
  inj' j₁ j₂ hEq := by
    simp only [Fin.ext_iff] at hEq ⊢
    omega
  map_rel_iff' {j₁ j₂} := by
    change (SimpleGraph.pathGraph n).Adj ⟨a + j₁.val, _⟩ ⟨a + j₂.val, _⟩ ↔
      (SimpleGraph.pathGraph k).Adj j₁ j₂
    simp only [SimpleGraph.pathGraph_adj]
    omega

/-- Application of `pathSliceEmbedding`. -/
@[simp]
theorem pathSliceEmbedding_apply {k n : ℕ} (a : ℕ) (h : a + k ≤ n) (j : Fin k) :
    pathSliceEmbedding a h j = ⟨a + j.val, by omega⟩ := (rfl)

/-- Induced embedding of `stackedBookGraph m k` into `stackedBookGraph m n` on columns
`{a, a + 1, ..., a + k - 1}`. -/
def columnSliceEmbedding (m : ℕ) {k n : ℕ} (a : ℕ) (h : a + k ≤ n) :
    stackedBookGraph m k ↪g stackedBookGraph m n where
  toFun x := (x.1, pathSliceEmbedding a h x.2)
  inj' x y hEq := by
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext h1 ((pathSliceEmbedding a h).injective h2)
  map_rel_iff' {x y} := by
    change (stackedBookGraph m n).Adj (x.1, pathSliceEmbedding a h x.2)
      (y.1, pathSliceEmbedding a h y.2) ↔ (stackedBookGraph m k).Adj x y
    simp only [stackedBookGraph_def, SimpleGraph.boxProd_adj,
      (pathSliceEmbedding a h).map_adj_iff, (pathSliceEmbedding a h).injective.eq_iff]

/-- Application of `columnSliceEmbedding`. -/
@[simp]
theorem columnSliceEmbedding_apply (m : ℕ) {k n : ℕ} (a : ℕ) (h : a + k ≤ n)
    (x : Fin m × Fin k) :
    columnSliceEmbedding m a h x = (x.1, ⟨a + x.2.val, by omega⟩) := (rfl)

/-- Graph automorphism of `stackedBookGraph m n` reversing the column order `j ↦ j.rev`. -/
def columnRevIso (m n : ℕ) : stackedBookGraph m n ≃g stackedBookGraph m n where
  toFun x := (x.1, TauCeti.pathGraphRevIso n x.2)
  invFun x := (x.1, (TauCeti.pathGraphRevIso n).symm x.2)
  left_inv x := Prod.ext rfl ((TauCeti.pathGraphRevIso n).symm_apply_apply x.2)
  right_inv x := Prod.ext rfl ((TauCeti.pathGraphRevIso n).apply_symm_apply x.2)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, stackedBookGraph_def, SimpleGraph.boxProd_adj,
      (TauCeti.pathGraphRevIso n).map_adj_iff, (TauCeti.pathGraphRevIso n).injective.eq_iff]

/-- Application of `columnRevIso`. -/
@[simp]
theorem columnRevIso_apply (m n : ℕ) (x : Fin m × Fin n) :
    columnRevIso m n x = (x.1, x.2.rev) := by
  change (x.1, TauCeti.pathGraphRevIso n x.2) = (x.1, x.2.rev)
  rw [TauCeti.pathGraphRevIso_apply]

/-- Inverse application of `columnRevIso`. -/
@[simp]
theorem columnRevIso_symm_apply (m n : ℕ) (x : Fin m × Fin n) :
    (columnRevIso m n).symm x = (x.1, x.2.rev) := by
  apply (columnRevIso m n).injective
  simp

/-- Canonical graph isomorphism `stackedBookGraph m 1 ≃g finStarGraph m`. -/
def stackedBookOneIsoStar (m : ℕ) : stackedBookGraph m 1 ≃g finStarGraph m where
  toFun x := x.1
  invFun i := (i, 0)
  left_inv x := Prod.ext rfl (Subsingleton.elim 0 x.2)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hx : x.2 = 0 := Subsingleton.elim x.2 0
    have hy : y.2 = 0 := Subsingleton.elim y.2 0
    simp [stackedBookGraph_def, SimpleGraph.boxProd_adj, hx, hy]

/-- Application of `stackedBookOneIsoStar`. -/
@[simp]
theorem stackedBookOneIsoStar_apply (m : ℕ) (x : Fin m × Fin 1) :
    stackedBookOneIsoStar m x = x.1 := (rfl)

/-- Inverse application of `stackedBookOneIsoStar`. -/
@[simp]
theorem stackedBookOneIsoStar_symm_apply (m : ℕ) (i : Fin m) :
    (stackedBookOneIsoStar m).symm i = (i, 0) := (rfl)

private def swapZeroOneFin3 : Fin 3 ≃ Fin 3 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical isomorphism between the `3`-vertex star `finStarGraph 3` (centered at `0`) and
`pathGraph 3` (centered at `1`). -/
def finStarThreeIsoPathThree : finStarGraph 3 ≃g SimpleGraph.pathGraph 3 where
  toEquiv := swapZeroOneFin3
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

/-- Canonical graph isomorphism `stackedBookGraph 3 n ≃g pathGraph 3 □ pathGraph n` identifying
the `m = 3` stacked-book graph with the `3 × n` rectangular grid. -/
def stackedBookThreeIsoGrid (n : ℕ) :
    stackedBookGraph 3 n ≃g (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n) where
  toFun x := (finStarThreeIsoPathThree x.1, x.2)
  invFun x := (finStarThreeIsoPathThree.symm x.1, x.2)
  left_inv x := Prod.ext (finStarThreeIsoPathThree.symm_apply_apply x.1) rfl
  right_inv x := Prod.ext (finStarThreeIsoPathThree.apply_symm_apply x.1) rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, stackedBookGraph_def, SimpleGraph.boxProd_adj,
      finStarThreeIsoPathThree.map_adj_iff, finStarThreeIsoPathThree.injective.eq_iff]

/-! ### 4. Pairwise Distance Compatibility Criterion (Lemma 3.2) -/

private lemma not_eq_and_not_adj_of_two_le_edist {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : 2 ≤ G.edist x y) : x ≠ y ∧ ¬ G.Adj x y := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp at h
  · intro hadj
    have h1 : G.edist x y = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at h
    exact absurd h (by decide)

/-- Extended-distance pairwise compatibility criterion for two-edge induced matchings: if
`e₁ = s(v₁, v₂)` and `e₂ = s(u₁, u₂)` are edges of `G` with `3 ≤ G.edist v₁ u₁` and
`2 ≤ G.edist v₂ u₂`, then `e₁ ≠ e₂` and `{e₁, e₂}` is an induced matching of `G`. -/
theorem isInducedMatching_pair_of_edist {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ u₁ u₂ : V} (he₁ : G.Adj v₁ v₂) (he₂ : G.Adj u₁ u₂)
    (hd₁ : 3 ≤ G.edist v₁ u₁) (hd₂ : 2 ≤ G.edist v₂ u₂) :
    s(v₁, v₂) ≠ s(u₁, u₂) ∧ G.IsInducedMatching {s(v₁, v₂), s(u₁, u₂)} := by
  have hv₁u₂ : 2 ≤ G.edist v₁ u₂ := by
    have htri : G.edist v₁ u₁ ≤ G.edist v₁ u₂ + G.edist u₂ u₁ := SimpleGraph.edist_triangle
    have hu₂u₁ : G.edist u₂ u₁ = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr he₂.symm
    have hsum : (3 : ℕ∞) ≤ G.edist v₁ u₂ + 1 := hd₁.trans (hu₂u₁ ▸ htri)
    cases hval : G.edist v₁ u₂ with
    | top => simp
    | coe k =>
      rw [hval] at hsum
      have hk : 3 ≤ k + 1 := by exact_mod_cast hsum
      exact_mod_cast (by omega : 2 ≤ k)
  have hv₂u₁ : 2 ≤ G.edist v₂ u₁ := by
    have htri : G.edist v₁ u₁ ≤ G.edist v₁ v₂ + G.edist v₂ u₁ := SimpleGraph.edist_triangle
    have hv₁v₂ : G.edist v₁ v₂ = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr he₁
    have hsum : (3 : ℕ∞) ≤ 1 + G.edist v₂ u₁ := hd₁.trans (hv₁v₂ ▸ htri)
    cases hval : G.edist v₂ u₁ with
    | top => simp
    | coe k =>
      rw [hval] at hsum
      have hk : 3 ≤ 1 + k := by exact_mod_cast hsum
      exact_mod_cast (by omega : 2 ≤ k)
  have h11 := not_eq_and_not_adj_of_two_le_edist ((by decide : (2 : ℕ∞) ≤ 3).trans hd₁)
  have h12 := not_eq_and_not_adj_of_two_le_edist hv₁u₂
  have h21 := not_eq_and_not_adj_of_two_le_edist hv₂u₁
  have h22 := not_eq_and_not_adj_of_two_le_edist hd₂
  refine ⟨?_, ?_⟩
  · intro hEq
    have hmem : v₁ ∈ s(u₁, u₂) := hEq ▸ Sym2.mem_mk_left v₁ v₂
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact h11.1 rfl
    · exact h12.1 rfl
  · refine SimpleGraph.isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact he₁
      · rw [Set.mem_singleton_iff.mp he]
        exact he₂
    · intro a ha b hb hne x hx y hy
      rcases Set.mem_insert_iff.mp ha with rfl | ha <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact absurd rfl hne
      · rw [Set.mem_singleton_iff.mp hb] at hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact h11
        · exact h12
        · exact h21
        · exact h22
      · rw [Set.mem_singleton_iff.mp ha] at hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact ⟨h11.1.symm, fun h ↦ h11.2 h.symm⟩
        · exact ⟨h21.1.symm, fun h ↦ h21.2 h.symm⟩
        · exact ⟨h12.1.symm, fun h ↦ h12.2 h.symm⟩
        · exact ⟨h22.1.symm, fun h ↦ h22.2 h.symm⟩
      · exact absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm) hne

/-- Connected-graph distance criterion for `2`-edge induced matchings: on a connected graph `G`, if
edges `s(v₁, v₂)` and `s(u₁, u₂)` satisfy `3 ≤ G.dist v₁ u₁` and `2 ≤ G.dist v₂ u₂`, then
`s(v₁, v₂) ≠ s(u₁, u₂)` and `{s(v₁, v₂), s(u₁, u₂)}` is an induced matching of `G`. -/
theorem isInducedMatching_pair_of_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v₁ v₂ u₁ u₂ : V} (he₁ : G.Adj v₁ v₂) (he₂ : G.Adj u₁ u₂)
    (hd₁ : 3 ≤ G.dist v₁ u₁) (hd₂ : 2 ≤ G.dist v₂ u₂) :
    s(v₁, v₂) ≠ s(u₁, u₂) ∧ G.IsInducedMatching {s(v₁, v₂), s(u₁, u₂)} := by
  refine isInducedMatching_pair_of_edist he₁ he₂ ?_ ?_
  · rw [← (hconn v₁ u₁).coe_dist_eq_edist]
    exact_mod_cast hd₁
  · rw [← (hconn v₂ u₂).coe_dist_eq_edist]
    exact_mod_cast hd₂

private lemma dist_pathGraph_eq_sub {n : ℕ} (u v : Fin n) (huv : u.val ≤ v.val) :
    (SimpleGraph.pathGraph n).dist u v = v.val - u.val := by
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by have := v.isLt; omega)
  apply le_antisymm
  · obtain ⟨k, hk⟩ : ∃ k, v.val = u.val + k := ⟨v.val - u.val, (Nat.add_sub_cancel' huv).symm⟩
    have hwalk : ∀ m (w : Fin n), w.val = u.val + m →
        (SimpleGraph.pathGraph n).dist u w ≤ m := by
      intro m
      induction m with
      | zero =>
        intro w hw
        have hwu : w = u := Fin.ext (by omega)
        subst hwu
        simp
      | succ m ih =>
        intro w hw
        let w' : Fin n := ⟨u.val + m, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj w' w := by
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl (by dsimp [w']; omega)
        calc (SimpleGraph.pathGraph n).dist u w
            ≤ (SimpleGraph.pathGraph n).dist u w' + (SimpleGraph.pathGraph n).dist w' w :=
              hconn.dist_triangle
          _ ≤ m + 1 := Nat.add_le_add (ih w' rfl) (SimpleGraph.dist_le hadj.toWalk)
    simpa [hk] using hwalk k v hk
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    have hstep : ∀ {x y : Fin n} (q : (SimpleGraph.pathGraph n).Walk x y),
        y.val - x.val ≤ q.length := by
      intro x y q
      induction q with
      | nil => simp
      | @cons a b c hab q ih =>
        rw [SimpleGraph.Walk.length_cons]
        have hab' := SimpleGraph.pathGraph_adj.mp hab
        omega
    rw [← hp]
    exact hstep p

/-- On the connected graph `pathGraph 6`, `M = {s(0, 1), s(3, 4)}` is a maximum induced matching
containing `e₁ = s(0, 1)`, and `e₂ = s(4, 5) ∈ (pathGraph 6).edgeSet` satisfies `3 ≤ dist 0 5` and
`2 ≤ dist 1 4` on distinct endpoints, yet `e₂ ∉ M` (so compatibility gives a `2`-edge induced
matching `{e₁, e₂}` rather than membership in every fixed `M`). -/
theorem lem2_fixed_matching_counterexample :
    ∃ (M : Set (Sym2 (Fin 6))),
      (SimpleGraph.pathGraph 6).Connected ∧
      (SimpleGraph.pathGraph 6).IsMaximumInducedMatching M ∧
      s((0 : Fin 6), 1) ∈ M ∧
      s((4 : Fin 6), 5) ∈ (SimpleGraph.pathGraph 6).edgeSet ∧
      3 ≤ (SimpleGraph.pathGraph 6).dist 0 5 ∧
      2 ≤ (SimpleGraph.pathGraph 6).dist 1 4 ∧
      s((4 : Fin 6), 5) ∉ M := by
  let M : Set (Sym2 (Fin 6)) := {s(0, 1), s(3, 4)}
  have hM : (SimpleGraph.pathGraph 6).IsInducedMatching M := by
    refine SimpleGraph.isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact (by decide : (SimpleGraph.pathGraph 6).Adj 0 1)
      · rw [Set.mem_singleton_iff.mp he]
        exact (by decide : (SimpleGraph.pathGraph 6).Adj 3 4)
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
        rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
      · exact absurd rfl hne
      · rw [Set.mem_singleton_iff.mp he₂] at hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> decide
      · rw [Set.mem_singleton_iff.mp he₁] at hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> decide
      · exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm) hne
  have hM_card : M.ncard = 2 := Set.ncard_pair (by decide)
  have him6 : (SimpleGraph.pathGraph 6).inducedMatchingNumber = 2 := by
    apply le_antisymm
    · rw [SimpleGraph.inducedMatchingNumber_le_iff]
      intro M' hM'
      let A : Set (Sym2 (Fin 6)) := {s(0, 1), s(1, 2)}
      let B : Set (Sym2 (Fin 6)) := {s(2, 3), s(3, 4), s(4, 5)}
      have hsub : M' ⊆ A ∪ B := by
        intro e he
        have hadj := hM'.subset_edgeSet he
        induction e using Sym2.ind with
        | _ u v =>
          revert hadj
          fin_cases u <;> fin_cases v <;>
            simp [A, B, SimpleGraph.pathGraph_adj, Sym2.eq_swap]
      have hA_le : (M' ∩ A).ncard ≤ 1 := by
        by_contra! hgt
        have hle2 : 2 ≤ (M' ∩ A).ncard := by omega
        obtain ⟨S, hSsub, hScard⟩ := Set.exists_subset_card_eq hle2
        obtain ⟨e₁, e₂, hne, rfl⟩ := Set.ncard_eq_two.mp hScard
        have he₁ : e₁ ∈ M' ∩ A := hSsub (Set.mem_insert _ _)
        have he₂ : e₂ ∈ M' ∩ A := hSsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h1_mem1 : (1 : Fin 6) ∈ e₁ := by
          rcases he₁.2 with rfl | heq
          · exact Sym2.mem_mk_right _ _
          · rw [Set.mem_singleton_iff.mp heq]
            exact Sym2.mem_mk_left _ _
        have h1_mem2 : (1 : Fin 6) ∈ e₂ := by
          rcases he₂.2 with rfl | heq
          · exact Sym2.mem_mk_right _ _
          · rw [Set.mem_singleton_iff.mp heq]
            exact Sym2.mem_mk_left _ _
        exact hM'.not_mem_of_ne he₁.1 he₂.1 hne h1_mem1 h1_mem2
      have hB_le : (M' ∩ B).ncard ≤ 1 := by
        let f := pathSliceEmbedding (k := 4) (n := 6) 2 (by decide)
        let P : Set (Sym2 (Fin 4)) := Sym2.map f ⁻¹' (M' ∩ B)
        have hP : (SimpleGraph.pathGraph 4).IsInducedMatching P := by
          refine SimpleGraph.isInducedMatching_iff.mpr ⟨?_, ?_⟩
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              have hadj : (SimpleGraph.pathGraph 6).Adj (f u) (f v) := hM'.subset_edgeSet he.1
              exact f.map_adj_iff.mp hadj
          · intro e₁ he₁ e₂ he₂ hne u hu v hv
            have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ :=
              fun h ↦ hne (Sym2.map.injective f.injective h)
            have hu' : f u ∈ Sym2.map f e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
            have hv' : f v ∈ Sym2.map f e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
            exact ⟨fun hEq ↦ hM'.not_mem_of_ne he₁.1 he₂.1 hne' hu' (hEq ▸ hv'),
              fun hadj ↦ hM'.not_adj he₁.1 he₂.1 hne' hu' hv' (f.map_adj_iff.mpr hadj)⟩
        have himg : Sym2.map f '' P = M' ∩ B := by
          ext e
          simp only [Set.mem_image, P, Set.mem_preimage]
          refine ⟨by rintro ⟨e₀, he₀, rfl⟩; exact he₀, fun he ↦ ?_⟩
          rcases he.2 with rfl | rfl | heq
          · exact ⟨s(0, 1), he, rfl⟩
          · exact ⟨s(1, 2), he, rfl⟩
          · rw [Set.mem_singleton_iff.mp heq] at he ⊢
            exact ⟨s(2, 3), he, rfl⟩
        rw [← himg, Set.ncard_image_of_injective P (Sym2.map.injective f.injective)]
        simpa [SimpleGraph.inducedMatchingNumber_pathGraph_four] using
          hP.ncard_le_inducedMatchingNumber
      calc M'.ncard
          = ((M' ∩ A) ∪ (M' ∩ B)).ncard := by
              congr 1
              ext e
              exact ⟨fun he ↦ (hsub he).elim (fun h ↦ Or.inl ⟨he, h⟩) (fun h ↦ Or.inr ⟨he, h⟩),
                fun h ↦ h.elim And.left And.left⟩
        _ ≤ (M' ∩ A).ncard + (M' ∩ B).ncard := Set.ncard_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hA_le hB_le
    · rw [← hM_card]
      exact hM.ncard_le_inducedMatchingNumber
  refine ⟨M, SimpleGraph.connected_pathGraph.mpr (by decide),
    SimpleGraph.isMaximumInducedMatching_iff_ncard_eq.mpr ⟨hM, hM_card.trans him6.symm⟩,
    Set.mem_insert _ _, (by decide : (SimpleGraph.pathGraph 6).Adj 4 5), ?_, ?_, ?_⟩
  · rw [dist_pathGraph_eq_sub 0 5 (by decide)]
    decide
  · rw [dist_pathGraph_eq_sub 1 4 (by decide)]
    decide
  · simp [M]

/-- On the connected graph `pathGraph 4`, `e₁ = s(0, 1)` and `e₂ = s(2, 3)` satisfy `0 ∈ e₁`,
`3 ∈ e₂`, `3 ≤ dist 0 3`, and `2 ∈ e₂`, `2 ≤ dist 0 2` (reusing the same endpoint `0` of `e₁`), yet
`{e₁, e₂}` is not an induced matching, showing that distinctness `v₁ ≠ v₂` of the chosen endpoints
is essential. -/
theorem lem2_same_endpoint_counterexample :
    (SimpleGraph.pathGraph 4).Connected ∧
    s((0 : Fin 4), 1) ∈ (SimpleGraph.pathGraph 4).edgeSet ∧
    s((2 : Fin 4), 3) ∈ (SimpleGraph.pathGraph 4).edgeSet ∧
    3 ≤ (SimpleGraph.pathGraph 4).dist 0 3 ∧
    2 ≤ (SimpleGraph.pathGraph 4).dist 0 2 ∧
    ¬ (SimpleGraph.pathGraph 4).IsInducedMatching {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} := by
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide),
    (by decide : (SimpleGraph.pathGraph 4).Adj 0 1),
    (by decide : (SimpleGraph.pathGraph 4).Adj 2 3), ?_, ?_, fun h ↦ ?_⟩
  · rw [dist_pathGraph_eq_sub 0 3 (by decide)]
    decide
  · rw [dist_pathGraph_eq_sub 0 2 (by decide)]
    decide
  · exact SimpleGraph.not_exists_isInducedMatching_card_two_pathGraph_four
      ⟨s(0, 1), s(2, 3), by decide, h⟩

end Papers.arxiv_2209_10855
