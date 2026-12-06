module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Shared Definitions for Restricted Size Ramsey Numbers of Cycle Pairs

This module defines the shared pseudorandom and Szemerédi-regularity objects used throughout the
formalization of Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey
number for a pair of cycles* (`arXiv:2208.08350v1`):

- `IsNFit`: `n`-fit pseudorandom graphs (Definition 3.1 (A)–(D) in Section 3) together with
  basic degree, edge-count, and cross-density properties.
- `IsAlmostComplete`: almost-complete graphs `K_s^ε` missing at most `ε * s ^ 2` edges.
- `HasNonBipartiteMatching`: property `M_t` (a matching saturating at least `⌈t⌉₊` vertices inside
  a single non-bipartite connected component).
- `reducedGraph` and `reducedColoring`: the `ε`-reduced graph `K_s^ε` and majority two-coloring
  `G_s^ε` induced by an equipartition `P` of a two-edge-colored graph.

## Main declarations

- `Papers.arxiv_2208_08350.IsNFit` (with `_def`, `_iff`, `.one_le`, `.card_verts`, `.card_edges`,
  `.min_deg`, `.common_neighbors`, `.interedges_bound`, `.three_le`, `.degree_le_add_two`).
- `Papers.arxiv_2208_08350.IsAlmostComplete` (with `_def`, `_iff`).
- `Papers.arxiv_2208_08350.HasNonBipartiteMatching` (with `_def`, `_iff`, `.mono_threshold`,
  `.mono_graph`).
- `Papers.arxiv_2208_08350.reducedGraph`, `Papers.arxiv_2208_08350.reducedColoring`,
  `Papers.arxiv_2208_08350.isAlmostComplete_reducedGraph`,
  `Papers.arxiv_2208_08350.edgeDensity_ge_one_fifth_of_reducedColoring`.

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 3, Definition 3.1 (A)–(D) (lines 286–299): `IsNFit`.
  - Section 4 (lines 456–463, 501): `reducedGraph`, `reducedColoring`, `IsAlmostComplete`,
    `HasNonBipartiteMatching`, `isAlmostComplete_reducedGraph`,
    `edgeDensity_ge_one_fifth_of_reducedColoring`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Pseudorandom `n`-Fit Graphs -/

section NFit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` on `V` is **`n`-fit** (`main.tex`, Section 3, Definition 3.1
(A)–(D), lines 286–299) if `1 ≤ n` and:
- `(A)` `Fintype.card V = 2 * n - 1` and `#G.edgeFinset = ⌈((n + 1 : ℝ) * (2 * n - 1 : ℝ)) / 2⌉₊`;
- `(B)` every vertex `v` has degree at least `n + 1`;
- `(C)` every distinct pair `v ≠ w` satisfies
  `|(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - n / 2| ≤ (n : ℝ) ^ (0.7 : ℝ)`;
- `(D)` every pair of vertex subsets `S, T : Finset V` satisfies
  `|(#(G.interedges S T) : ℝ) - #S * #T / 2| ≤ (n : ℝ) ^ (1.7 : ℝ)`. -/
def IsNFit (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ n ∧
  Fintype.card V = 2 * n - 1 ∧
  #G.edgeFinset = ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ ∧
  (∀ v : V, n + 1 ≤ G.degree v) ∧
  (∀ ⦃v w : V⦄, v ≠ w →
    |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ (0.7 : ℝ)) ∧
  (∀ S T : Finset V,
    |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.7 : ℝ))

/-- Definitional unfolding of `IsNFit`. -/
theorem isNFit_def (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNFit n G =
      (1 ≤ n ∧
      Fintype.card V = 2 * n - 1 ∧
      #G.edgeFinset = ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ ∧
      (∀ v : V, n + 1 ≤ G.degree v) ∧
      (∀ ⦃v w : V⦄, v ≠ w →
        |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤
          (n : ℝ) ^ (0.7 : ℝ)) ∧
      (∀ S T : Finset V,
        |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.7 : ℝ))) := by
  rfl

@[simp, grind =]
theorem isNFit_iff {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsNFit n G ↔
      1 ≤ n ∧
      Fintype.card V = 2 * n - 1 ∧
      #G.edgeFinset = ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ ∧
      (∀ v : V, n + 1 ≤ G.degree v) ∧
      (∀ ⦃v w : V⦄, v ≠ w →
        |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤
          (n : ℝ) ^ (0.7 : ℝ)) ∧
      (∀ S T : Finset V,
        |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.7 : ℝ)) := by
  rfl

/-- Arithmetic formula for the `n`-fit edge count `⌈(n + 1)(2n - 1) / 2⌉₊`. -/
theorem ceil_fitEdgeCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ = ((n + 1) * (2 * n - 1) + 1) / 2 := by
  set m : ℕ := (n + 1) * (2 * n - 1)
  have hm_cast : ((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) = (m : ℝ) := by
    dsimp [m]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ 2 * n),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hm_cast]
  apply le_antisymm
  · rw [Nat.ceil_le]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hd : (m + 1) / 2 = k := by omega
      rw [hd, hk]; push_cast; linarith
    · have hd : (m + 1) / 2 = k + 1 := by omega
      rw [hd, hk]; push_cast; linarith
  · have hpos : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
    have hlt := Nat.ceil_lt_add_one hpos
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hd : (m + 1) / 2 = k := by omega
      have hge : (k : ℝ) ≤ ⌈(m : ℝ) / 2⌉₊ := by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [hk]; push_cast; linarith
      rw [hd]; exact_mod_cast hge
    · have hd : (m + 1) / 2 = k + 1 := by omega
      have hgt : (k : ℝ) + 1 / 2 ≤ ⌈(m : ℝ) / 2⌉₊ := by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [hk]; push_cast; linarith
      have hk_lt : k < ⌈(m : ℝ) / 2⌉₊ := by
        exact_mod_cast (by linarith : (k : ℝ) < ⌈(m : ℝ) / 2⌉₊)
      omega

section Projections

variable {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Positivity `1 ≤ n` of the parameter of an `n`-fit graph. -/
theorem IsNFit.one_le (h : IsNFit n G) : 1 ≤ n := h.1

/-- Vertex count `Fintype.card V = 2 * n - 1` of an `n`-fit graph. -/
theorem IsNFit.card_verts (h : IsNFit n G) : Fintype.card V = 2 * n - 1 := h.2.1

/-- Edge count `#G.edgeFinset = ⌈((n + 1) * (2n - 1)) / 2⌉₊` of an `n`-fit graph. -/
theorem IsNFit.card_edges (h : IsNFit n G) :
    #G.edgeFinset = ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ := h.2.2.1

/-- Natural-number division form of the edge count of an `n`-fit graph. -/
theorem IsNFit.card_edges_nat (h : IsNFit n G) :
    #G.edgeFinset = ((n + 1) * (2 * n - 1) + 1) / 2 :=
  h.card_edges.trans (ceil_fitEdgeCount_eq h.one_le)

/-- Minimum degree `n + 1 ≤ G.degree v` of an `n`-fit graph. -/
theorem IsNFit.min_deg (h : IsNFit n G) (v : V) : n + 1 ≤ G.degree v := h.2.2.2.1 v

/-- Codegree concentration of an `n`-fit graph. -/
theorem IsNFit.common_neighbors (h : IsNFit n G) {v w : V} (hvw : v ≠ w) :
    |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ (0.7 : ℝ) :=
  h.2.2.2.2.1 hvw

/-- Directed edge discrepancy bound of an `n`-fit graph. -/
theorem IsNFit.interedges_bound (h : IsNFit n G) (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤ (n : ℝ) ^ (1.7 : ℝ) :=
  h.2.2.2.2.2 S T

/-- Every `n`-fit graph satisfies `3 ≤ n` (since minimum degree `n + 1` requires `< 2n - 1`). -/
theorem IsNFit.three_le (h : IsNFit n G) : 3 ≤ n := by
  have h1 := h.one_le
  have hpos : 0 < Fintype.card V := by rw [h.card_verts]; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  have hlt := G.degree_lt_card_verts v
  have hmin := h.min_deg v
  rw [h.card_verts] at hlt
  omega

/-- Every vertex of an `n`-fit graph has degree `n + 1` or `n + 2` (and `n + 1` when `n` is odd). -/
theorem IsNFit.degree_le_add_two (h : IsNFit n G) (v : V) : G.degree v ≤ n + 2 := by
  have hsum : ∑ u : V, G.degree u = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hrest : ∑ u ∈ univ.erase v, (n + 1) ≤ ∑ u ∈ univ.erase v, G.degree u :=
    sum_le_sum fun u _ ↦ h.min_deg u
  have hsplit : G.degree v + ∑ u ∈ univ.erase v, G.degree u = ∑ u : V, G.degree u :=
    Finset.add_sum_erase univ (fun u ↦ G.degree u) (mem_univ v)
  have herase : #(univ.erase v) = 2 * n - 2 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, h.card_verts]; have := h.three_le; omega
  rw [sum_const, smul_eq_mul, herase] at hrest
  have hedge := h.card_edges_nat
  have hn3 := h.three_le
  have hdiv : 2 * #G.edgeFinset ≤ (n + 1) * (2 * n - 1) + 1 := by
    rw [hedge]; exact Nat.mul_div_le _ 2
  have hid : (2 * n - 2) * (n + 1) + (n + 1) = (n + 1) * (2 * n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show 2 * (m + 3) - 2 = 2 * m + 4 by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega]
    ring
  omega

end Projections

end NFit

/-! ### 2. Almost-Complete Graphs `K_s^ε` and Property `M_t` -/

section ReducedDefs

/-- A finite simple graph `K` on `W` is **`ε`-almost-complete** (`K_s^ε`, `main.tex` line 501) if
it misses at most `ε * s ^ 2` edges (`#Kᶜ.edgeFinset ≤ ε * (Fintype.card W) ^ 2`). -/
def IsAlmostComplete {W : Type*} [Fintype W] [DecidableEq W] (ε : ℝ) (K : SimpleGraph W)
    [DecidableRel K.Adj] : Prop :=
  (#(Kᶜ.edgeFinset) : ℝ) ≤ ε * (Fintype.card W : ℝ) ^ 2

/-- Definitional unfolding of `IsAlmostComplete`. -/
theorem isAlmostComplete_def {W : Type*} [Fintype W] [DecidableEq W] (ε : ℝ) (K : SimpleGraph W)
    [DecidableRel K.Adj] :
    IsAlmostComplete ε K = ((#(Kᶜ.edgeFinset) : ℝ) ≤ ε * (Fintype.card W : ℝ) ^ 2) := by
  rfl

@[simp, grind =]
theorem isAlmostComplete_iff {W : Type*} [Fintype W] [DecidableEq W] {ε : ℝ} {K : SimpleGraph W}
    [DecidableRel K.Adj] :
    IsAlmostComplete ε K ↔ (#(Kᶜ.edgeFinset) : ℝ) ≤ ε * (Fintype.card W : ℝ) ^ 2 := by
  rfl

/-- Property `M_t` (`main.tex` line 463): `H` contains a connected component `c` that is not
bipartite and a matching `M : H.Subgraph` contained in `c` saturating at least `⌈t⌉₊` vertices. -/
def HasNonBipartiteMatching {W : Type*} (t : ℝ) (H : SimpleGraph W) : Prop :=
  ∃ (c : H.ConnectedComponent) (M : H.Subgraph),
    ¬(H.induce c.supp).IsBipartite ∧ M.IsMatching ∧ M.verts ⊆ c.supp ∧ ⌈t⌉₊ ≤ M.verts.ncard

/-- Definitional unfolding of `HasNonBipartiteMatching`. -/
theorem hasNonBipartiteMatching_def {W : Type*} (t : ℝ) (H : SimpleGraph W) :
    HasNonBipartiteMatching t H =
      (∃ (c : H.ConnectedComponent) (M : H.Subgraph),
        ¬(H.induce c.supp).IsBipartite ∧ M.IsMatching ∧ M.verts ⊆ c.supp ∧
          ⌈t⌉₊ ≤ M.verts.ncard) := by
  rfl

@[simp, grind =]
theorem hasNonBipartiteMatching_iff {W : Type*} {t : ℝ} {H : SimpleGraph W} :
    HasNonBipartiteMatching t H ↔
      ∃ (c : H.ConnectedComponent) (M : H.Subgraph),
        ¬(H.induce c.supp).IsBipartite ∧ M.IsMatching ∧ M.verts ⊆ c.supp ∧
          ⌈t⌉₊ ≤ M.verts.ncard := by
  rfl

/-- Monotonicity of `HasNonBipartiteMatching` in the threshold `t`. -/
theorem HasNonBipartiteMatching.mono_threshold {W : Type*} {t₁ t₂ : ℝ} {H : SimpleGraph W}
    (ht : t₁ ≤ t₂) (h : HasNonBipartiteMatching t₂ H) : HasNonBipartiteMatching t₁ H := by
  rw [hasNonBipartiteMatching_iff] at h ⊢
  obtain ⟨c, M, hnb, hM, hsub, hcard⟩ := h
  exact ⟨c, M, hnb, hM, hsub, (Nat.ceil_mono ht).trans hcard⟩

/-- Monotonicity of `HasNonBipartiteMatching` under subgraph inclusion `H₁ ≤ H₂`. -/
theorem HasNonBipartiteMatching.mono_graph {W : Type*} {t : ℝ} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) (h : HasNonBipartiteMatching t H₁) : HasNonBipartiteMatching t H₂ := by
  rw [hasNonBipartiteMatching_iff] at h ⊢
  obtain ⟨c₁, M₁, hnb₁, hM₁, hsub₁, hcard₁⟩ := h
  obtain ⟨v₀, hv₀⟩ := c₁.nonempty_supp
  let c₂ : H₂.ConnectedComponent := H₂.connectedComponentMk v₀
  have hc_sub : c₁.supp ⊆ c₂.supp := by
    intro w hw
    rw [ConnectedComponent.mem_supp_iff] at hw hv₀ ⊢
    rw [← hv₀, ConnectedComponent.eq] at hw
    dsimp only [c₂]
    exact ConnectedComponent.eq.mpr (hw.mono hle)
  have hnb₂ : ¬(H₂.induce c₂.supp).IsBipartite := by
    intro hcol
    apply hnb₁
    obtain ⟨f⟩ := hcol
    exact ⟨f.comp ⟨fun x ↦ ⟨x.1, hc_sub x.2⟩, fun hxy ↦ hle hxy⟩⟩
  let M₂ : H₂.Subgraph := M₁.map (Hom.ofLE hle)
  have hverts : M₂.verts = M₁.verts := by ext x; simp [M₂]
  refine ⟨c₂, M₂, hnb₂, hM₁.map_ofLE hle, ?_, ?_⟩
  · rw [hverts]; exact hsub₁.trans hc_sub
  · rw [hverts]; exact hcard₁

end ReducedDefs

/-! ### 3. The `ε`-Reduced Graph `K_s^ε` and Majority 2-Coloring `G_s^ε` -/

section ReducedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **`ε`-reduced graph** (`K_s^ε`, `main.tex` lines 456–458) on the parts `P.parts` of a
partition `P` of `V` for a two-coloring `C : G.EdgeLabeling (Fin 2)`: distinct parts `U ≠ W` are
adjacent iff `(U, W)` is `ε`-uniform in both color graphs `C.labelGraph 0` and `C.labelGraph 1`. -/
def reducedGraph {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε : ℝ) : SimpleGraph P.parts where
  Adj U W := U ≠ W ∧ (C.labelGraph 0).IsUniform ε U.1 W.1 ∧ (C.labelGraph 1).IsUniform ε U.1 W.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem reducedGraph_adj {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε : ℝ) (U W : P.parts) :
    (reducedGraph C P ε).Adj U W ↔
      U ≠ W ∧ (C.labelGraph 0).IsUniform ε U.1 W.1 ∧ (C.labelGraph 1).IsUniform ε U.1 W.1 := by
  rfl

/-- Decidable adjacency on `reducedGraph` via classical decidability of real uniformity. -/
noncomputable scoped instance instDecidableRelReducedGraphAdj
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε : ℝ) :
    DecidableRel (reducedGraph C P ε).Adj :=
  Classical.decRel _

private lemma card_interedges_comm_local {α : Type*} (H : SimpleGraph α) [DecidableRel H.Adj]
    (A B : Finset α) : #(H.interedges B A) = #(H.interedges A B) :=
  Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp only [mem_interedges_iff] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ by
      simp only [mem_interedges_iff] at hp
      exact ⟨(p.2, p.1), by simp only [mem_interedges_iff]; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩)

/-- The majority two-coloring (`G_s^ε`, `main.tex` lines 457–458) of `reducedGraph C P ε`: an edge
`{U, W}` gets color `0` if `C.labelGraph 0` has at least as many interedges between `U` and `W` as
`C.labelGraph 1` (breaking ties in favor of color `0`), and color `1` otherwise. -/
def reducedColoring {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε : ℝ) : (reducedGraph C P ε).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun U W _ ↦
      if #((C.labelGraph 1).interedges U.1 W.1) ≤ #((C.labelGraph 0).interedges U.1 W.1)
      then 0 else 1)
    (fun U W _ ↦ by
      simp only [card_interedges_comm_local (C.labelGraph 1) U.1 W.1,
        card_interedges_comm_local (C.labelGraph 0) U.1 W.1])

@[simp]
theorem reducedColoring_get {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    (P : Finpartition (univ : Finset V)) (ε : ℝ) {U W : P.parts}
    (h : (reducedGraph C P ε).Adj U W) :
    (reducedColoring C P ε).get U W h =
      if #((C.labelGraph 1).interedges U.1 W.1) ≤ #((C.labelGraph 0).interedges U.1 W.1)
      then 0 else 1 :=
  EdgeLabeling.get_mk _ _ U W h

/-- If `P` is `ε`-uniform for both `C.labelGraph 0` and `C.labelGraph 1`, then `reducedGraph C P ε`
is `ε`-almost-complete (`main.tex` line 458: obtained from `K_s` by removing `≤ ε * s ^ 2`
edges). -/
theorem isAlmostComplete_reducedGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : G.EdgeLabeling (Fin 2)} {P : Finpartition (univ : Finset V)} {ε : ℝ} (hε : 0 ≤ ε)
    (hU₀ : P.IsUniform (C.labelGraph 0) ε) (hU₁ : P.IsUniform (C.labelGraph 1) ε) :
    IsAlmostComplete ε (reducedGraph C P ε) := by
  classical
  rw [isAlmostComplete_iff, Fintype.card_coe]
  let K := reducedGraph C P ε
  have htwo : 2 * #Kᶜ.edgeFinset = #(Kᶜ.interedges univ univ) := by
    rw [← Kᶜ.sum_degrees_eq_twice_card_edges]
    let f : P.parts → P.parts ↪ P.parts × P.parts :=
      fun u ↦ ⟨fun w ↦ (u, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have heq : Kᶜ.interedges univ univ =
        univ.biUnion fun u ↦ (Kᶜ.neighborFinset u).map (f u) := by
      ext ⟨u, w⟩
      simp only [f, mem_interedges_iff, mem_univ, true_and, mem_biUnion, mem_map,
        mem_neighborFinset]
      exact ⟨fun h ↦ ⟨u, w, h, rfl⟩,
        fun ⟨_, w', hw', hp⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact hw'⟩
    rw [heq, card_biUnion]
    · refine (sum_congr rfl fun u _ ↦ ?_).symm
      rw [card_map, card_neighborFinset_eq_degree]
    · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb; simp only [f, mem_map] at ha hb
      obtain ⟨_, _, ha'⟩ := ha; obtain ⟨_, _, hb'⟩ := hb
      exact huv ((Prod.mk.inj ha').1.trans (Prod.mk.inj hb').1.symm)
  let g : P.parts × P.parts ↪ Finset V × Finset V :=
    ⟨fun p ↦ (p.1.1, p.2.1), fun p q h ↦
      Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)⟩
  have hsub : (Kᶜ.interedges univ univ).map g ⊆
      P.nonUniforms (C.labelGraph 0) ε ∪ P.nonUniforms (C.labelGraph 1) ε := by
    rintro ⟨A, B⟩ hAB
    simp only [g, mem_map, mem_interedges_iff, mem_univ, true_and, compl_adj] at hAB
    obtain ⟨⟨U, W⟩, ⟨hne, hnot⟩, hpair⟩ := hAB
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hne' : U.1 ≠ W.1 := fun h ↦ hne (Subtype.ext h)
    rw [mem_union, Finpartition.mk_mem_nonUniforms, Finpartition.mk_mem_nonUniforms]
    by_cases h0 : (C.labelGraph 0).IsUniform ε U.1 W.1
    · exact Or.inr ⟨U.2, W.2, hne', fun h1 ↦ hnot ⟨hne, h0, h1⟩⟩
    · exact Or.inl ⟨U.2, W.2, hne', h0⟩
  have hcard_le : 2 * #Kᶜ.edgeFinset ≤
      #(P.nonUniforms (C.labelGraph 0) ε) + #(P.nonUniforms (C.labelGraph 1) ε) := by
    rw [htwo, ← card_map g]
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hcard_r : (2 : ℝ) * #Kᶜ.edgeFinset ≤
      #(P.nonUniforms (C.labelGraph 0) ε) + #(P.nonUniforms (C.labelGraph 1) ε) := by
    exact_mod_cast hcard_le
  have h0_le : (#(P.nonUniforms (C.labelGraph 0) ε) : ℝ) ≤ ε * (#P.parts : ℝ) ^ 2 := by
    refine hU₀.trans ?_
    have : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul_left #P.parts (Nat.sub_le #P.parts 1)
    linarith [mul_le_mul_of_nonneg_right this hε]
  have h1_le : (#(P.nonUniforms (C.labelGraph 1) ε) : ℝ) ≤ ε * (#P.parts : ℝ) ^ 2 := by
    refine hU₁.trans ?_
    have : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul_left #P.parts (Nat.sub_le #P.parts 1)
    linarith [mul_le_mul_of_nonneg_right this hε]
  linarith

/-- In an `n`-fit graph `G`, if an edge `U ~ W` of `reducedGraph C P ε` receives color `c` under
`reducedColoring C P ε` and `#U.1 * #W.1 ≥ 10 * n ^ 1.7`, then the edge density of `(U.1, W.1)` in
`C.labelGraph c` is at least `1 / 5` (`main.tex` lines 458–459). -/
theorem edgeDensity_ge_one_fifth_of_reducedColoring {n : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsNFit n G) {C : G.EdgeLabeling (Fin 2)}
    {P : Finpartition (univ : Finset V)} {ε : ℝ} {U W : P.parts} {c : Fin 2}
    (hadj : ((reducedColoring C P ε).labelGraph c).Adj U W)
    (hsize : 10 * (n : ℝ) ^ (1.7 : ℝ) ≤ (#U.1 : ℝ) * (#W.1 : ℝ)) :
    (1 / 5 : ℝ) ≤ ((C.labelGraph c).edgeDensity U.1 W.1 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hG.one_le
  have hprod_pos : (0 : ℝ) < (#U.1 : ℝ) * (#W.1 : ℝ) :=
    lt_of_lt_of_le (by positivity) hsize
  have hsplit : #(G.interedges U.1 W.1) =
      #((C.labelGraph 0).interedges U.1 W.1) + #((C.labelGraph 1).interedges U.1 W.1) := by
    have hunion : G.interedges U.1 W.1 =
        (C.labelGraph 0).interedges U.1 W.1 ∪ (C.labelGraph 1).interedges U.1 W.1 := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_union, EdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Fin.eq_zero_or_eq_succ (C ⟨s(x, y), hxy⟩) with hcol | ⟨j, hcol⟩
        · exact Or.inl ⟨hx, hy, hxy, hcol⟩
        · rw [Subsingleton.elim j 0] at hcol
          exact Or.inr ⟨hx, hy, hxy, hcol⟩
      · rcases h with ⟨hx, hy, ⟨hxy, _⟩⟩ | ⟨hx, hy, ⟨hxy, _⟩⟩ <;> exact ⟨hx, hy, hxy⟩
    have hdisj : Disjoint ((C.labelGraph 0).interedges U.1 W.1)
        ((C.labelGraph 1).interedges U.1 W.1) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h0 h1
      simp only [mem_interedges_iff, EdgeLabeling.labelGraph_adj] at h0 h1
      obtain ⟨_, _, hxy0, hc0⟩ := h0
      obtain ⟨_, _, _, hc1⟩ := h1
      exact absurd (hc0.symm.trans hc1) (by decide)
    rw [hunion, card_union_of_disjoint hdisj]
  have hG_lb : (#U.1 : ℝ) * (#W.1 : ℝ) / 2 - (n : ℝ) ^ (1.7 : ℝ) ≤ #(G.interedges U.1 W.1) := by
    have := (abs_sub_le_iff.mp (hG.interedges_bound U.1 W.1)).2
    linarith
  rw [EdgeLabeling.labelGraph_adj] at hadj
  obtain ⟨hUW, hcol⟩ := hadj
  have hget : (reducedColoring C P ε).get U W hUW = c := hcol
  rw [reducedColoring_get] at hget
  have hmaj : (#(G.interedges U.1 W.1) : ℝ) ≤ 2 * #((C.labelGraph c).interedges U.1 W.1) := by
    have hsplit_r : (#(G.interedges U.1 W.1) : ℝ) =
        #((C.labelGraph 0).interedges U.1 W.1) + #((C.labelGraph 1).interedges U.1 W.1) := by
      exact_mod_cast hsplit
    fin_cases c
    · simp only [Fin.zero_eta] at hget ⊢
      by_cases hle : #((C.labelGraph 1).interedges U.1 W.1) ≤
          #((C.labelGraph 0).interedges U.1 W.1)
      · have hle_r : (#((C.labelGraph 1).interedges U.1 W.1) : ℝ) ≤
            #((C.labelGraph 0).interedges U.1 W.1) := by exact_mod_cast hle
        linarith
      · simp [hle] at hget
    · simp only [Fin.mk_one] at hget ⊢
      by_cases hle : #((C.labelGraph 1).interedges U.1 W.1) ≤
          #((C.labelGraph 0).interedges U.1 W.1)
      · simp [hle] at hget
      · have hlt_r : (#((C.labelGraph 0).interedges U.1 W.1) : ℝ) ≤
            #((C.labelGraph 1).interedges U.1 W.1) := by exact_mod_cast le_of_not_ge hle
        linarith
  have hc_lb : (1 / 5 : ℝ) * ((#U.1 : ℝ) * (#W.1 : ℝ)) ≤
      #((C.labelGraph c).interedges U.1 W.1) := by linarith
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, le_div_iff₀ hprod_pos]
  exact hc_lb

end ReducedGraph

end Papers.arxiv_2208_08350
