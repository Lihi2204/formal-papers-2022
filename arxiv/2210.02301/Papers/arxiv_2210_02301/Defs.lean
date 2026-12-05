module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Non-Isomorphic Edge-Colorings, Graph Factors, Packing Bounds, and Binomial Tail Inequalities

This module formalizes the foundational graph-theoretic and probabilistic definitions and auxiliary
lemmas for studying the maximum number of pairwise non-isomorphic edge-color classes in finite
graphs and Erdős–Rényi random graphs:

1. **$H$-factors (`IsHFactor`)**: partitions of the vertex set of a graph `G` into parts each
   containing an isomorphic copy of `H` as a spanning subgraph, together with an explicit bijection
   characterization and the clique-partition specialization for `K_r`-factors.
2. **Pairwise non-isomorphic edge-colorings and $\tau(G)$ (`IsNonIsoEdgeColoring`,
   `colorCountSet`, `maxNonIsoColors`)**: surjective edge-labelings whose color-class subgraphs
   `C.labelGraph i` are pairwise non-isomorphic, edge-count decomposition across color classes,
   existence and attainment of the maximum color count `maxNonIsoColors G` on finite vertex types,
   graph-isomorphism invariance, and exact evaluations on `K_2` (`1`) and `K_3` (`2`).
3. **Support-induced isomorphism equivalence**: equivalence between isomorphism of spanning
   subgraphs `H₁, H₂ : SimpleGraph V` on a finite vertex type `V` and isomorphism of their
   isolated-vertex-free induced subgraphs `H₁.induce H₁.support` and `H₂.induce H₂.support`,
   together with the support bound `H.support.ncard ≤ 2 * H.edgeSet.ncard`.
4. **Deterministic subgraph-packing lower bounds**: lower bounds `s ≤ maxNonIsoColors G` (and
   `s + 1 ≤ maxNonIsoColors G` when the leftover graph is non-empty and non-isomorphic to all packed
   pieces) from edge-disjoint pairwise non-isomorphic subgraphs, including a self-contained bound
   requiring no hypothesis on leftover edges when all packed pieces share a common positive edge
   count `m ≥ 1`.
5. **Multiplicative and `2 ^ (-R)` Chernoff bounds for binomial laws**: upper-tail `exp (-μ δ² / 3)`
   and lower-tail `exp (-μ δ² / 2)` bounds for `δ ∈ (0, 1)` together with the large-deviation tail
   bound `P.real {ω | R ≤ (X ω : ℝ)} ≤ 2 ^ (-R)` whenever `2 * exp 1 * (n * p) ≤ R`.

## Main declarations

- `Papers.arxiv_2210_02301.IsHFactor`, `Papers.arxiv_2210_02301.isHFactor_def`,
  `Papers.arxiv_2210_02301.isHFactor_iff_exists_equiv`,
  `Papers.arxiv_2210_02301.isHFactor_top_iff_nonempty_equiv`,
  `Papers.arxiv_2210_02301.isHFactor_top_iff`: `$H$-factors` and `$K_r$-factor` clique
  characterizations.
- `Papers.arxiv_2210_02301.IsNonIsoEdgeColoring`,
  `Papers.arxiv_2210_02301.colorCountSet`, `Papers.arxiv_2210_02301.maxNonIsoColors`,
  `Papers.arxiv_2210_02301.labelGraph_ne_bot_of_isNonIsoEdgeColoring`,
  `Papers.arxiv_2210_02301.disjoint_labelGraph`,
  `Papers.arxiv_2210_02301.iSup_labelGraph_eq`,
  `Papers.arxiv_2210_02301.edgeSet_labelGraph`,
  `Papers.arxiv_2210_02301.sum_ncard_edgeSet_labelGraph`: pairwise non-isomorphic
  edge-colorings, color-class decomposition, and the extremal parameter $\tau(G)$.
- `Papers.arxiv_2210_02301.zero_mem_colorCountSet_iff`,
  `Papers.arxiv_2210_02301.one_mem_colorCountSet_of_ne_bot`,
  `Papers.arxiv_2210_02301.colorCountSet_nonempty`,
  `Papers.arxiv_2210_02301.le_ncard_edgeSet_of_mem_colorCountSet`,
  `Papers.arxiv_2210_02301.colorCountSet_bddAbove`,
  `Papers.arxiv_2210_02301.le_maxNonIsoColors`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_mem_colorCountSet`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_bot`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_eq_zero_iff`,
  `Papers.arxiv_2210_02301.one_le_maxNonIsoColors_of_ne_bot`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_le_ncard_edgeSet`,
  `Papers.arxiv_2210_02301.colorCountSet_eq_of_iso`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_eq_of_iso`: well-definedness, attainment, extremal
  bounds, and isomorphism invariance of `maxNonIsoColors`.
- `Papers.arxiv_2210_02301.nonempty_iso_of_ncard_edgeSet_eq_one`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_top_fin_two`,
  `Papers.arxiv_2210_02301.maxNonIsoColors_top_fin_three`: single-edge isomorphism and exact
  values $\tau(K_2) = 1$ and $\tau(K_3) = 2$.
- `Papers.arxiv_2210_02301.nonempty_iso_iff_nonempty_induce_support_iso`,
  `Papers.arxiv_2210_02301.ncard_support_le_two_mul_ncard_edgeSet`: support-induced
  isomorphism equivalence and vertex-support cardinality bound.
- `Papers.arxiv_2210_02301.add_one_le_maxNonIsoColors_of_packing`,
  `Papers.arxiv_2210_02301.le_maxNonIsoColors_of_packing`,
  `Papers.arxiv_2210_02301.le_maxNonIsoColors_of_packing_lt_leftover_edges`,
  `Papers.arxiv_2210_02301.le_maxNonIsoColors_of_packing_eq_ncard_edgeSet`: deterministic
  subgraph-packing lower bounds for `maxNonIsoColors`.
- `Papers.arxiv_2210_02301.measureReal_ge_le_two_rpow_neg_of_hasLaw_binomial`,
  `Papers.arxiv_2210_02301.chernoff_binomial_bounds`: binomial Chernoff bounds including the
  `2 ^ (-R)` upper-tail regime.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Abstract and Section 1
  (lines 247, 252–256):
  `IsHFactor`, `isHFactor_iff_exists_equiv`, `isHFactor_top_iff`, `IsNonIsoEdgeColoring`,
  `colorCountSet`, `maxNonIsoColors`, `one_le_maxNonIsoColors_of_ne_bot`,
  `nonempty_iso_of_ncard_edgeSet_eq_one`, `maxNonIsoColors_top_fin_two`,
  `maxNonIsoColors_top_fin_three`.
- `main.tex` (`arXiv:2210.02301`), Section 1, Lemma 1.5
  (lines 307–320):
  `measureReal_ge_le_two_rpow_neg_of_hasLaw_binomial`, `chernoff_binomial_bounds`.
- `main.tex` (`arXiv:2210.02301`), Section 2.1 (line 332) and
  Sections 2.2, 3.2, 4.4:
  `nonempty_iso_iff_nonempty_induce_support_iso`, `ncard_support_le_two_mul_ncard_edgeSet`,
  `add_one_le_maxNonIsoColors_of_packing`, `le_maxNonIsoColors_of_packing`,
  `le_maxNonIsoColors_of_packing_lt_leftover_edges`,
  `le_maxNonIsoColors_of_packing_eq_ncard_edgeSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open Set SimpleGraph
open scoped Function

/-! ### `H`-Factors and `K_r`-Factor Characterizations -/

section HFactor

/-- An `H`-factor of a simple graph `G` is a partition `P` of the vertex type of `G` such that the
induced subgraph on every part `s ∈ P` contains a spanning subgraph isomorphic to `H`. -/
def IsHFactor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  Setoid.IsPartition P ∧ ∀ s ∈ P, ∃ H' : SimpleGraph s, H' ≤ G.induce s ∧ Nonempty (H ≃g H')

/-- Definitional unfolding of `IsHFactor`. -/
theorem isHFactor_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (P : Set (Set V)) :
    IsHFactor H G P ↔
      Setoid.IsPartition P ∧
        ∀ s ∈ P, ∃ H' : SimpleGraph s, H' ≤ G.induce s ∧ Nonempty (H ≃g H') :=
  Iff.rfl

/-- A vertex collection `P` is an `H`-factor of `G` if and only if `P` partitions the vertices of
`G` and every part `s ∈ P` admits a bijection `e : W ≃ s` preserving adjacency from `H` to `G`. -/
theorem isHFactor_iff_exists_equiv {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (P : Set (Set V)) :
    IsHFactor H G P ↔
      Setoid.IsPartition P ∧
        ∀ s ∈ P, ∃ e : W ≃ s, ∀ x y, H.Adj x y → G.Adj (e x) (e y) := by
  rw [isHFactor_def]
  refine and_congr_right' (forall₂_congr fun s _hs ↦ ⟨?_, ?_⟩)
  · rintro ⟨H', hle, ⟨φ⟩⟩
    exact ⟨φ.toEquiv, fun x y hxy ↦ hle (φ.map_rel_iff.mpr hxy)⟩
  · rintro ⟨e, he⟩
    refine ⟨H.comap e.symm, fun u v huv ↦ ?_, ⟨(Iso.comap e.symm H).symm⟩⟩
    simpa only [induce_adj, Equiv.apply_symm_apply] using he (e.symm u) (e.symm v) huv

/-- A collection `P` is a `(⊤ : SimpleGraph W)`-factor of `G` if and only if `P` partitions the
vertices of `G` and every part `s ∈ P` is a clique of `G` in bijection with `W`. -/
theorem isHFactor_top_iff_nonempty_equiv {W V : Type*} (G : SimpleGraph V) (P : Set (Set V)) :
    IsHFactor (⊤ : SimpleGraph W) G P ↔
      Setoid.IsPartition P ∧ ∀ s ∈ P, Nonempty (W ≃ s) ∧ G.IsClique s := by
  rw [isHFactor_iff_exists_equiv]
  refine and_congr_right' (forall₂_congr fun s _hs ↦ ⟨?_, ?_⟩)
  · rintro ⟨e, he⟩
    refine ⟨⟨e⟩, fun u hu v hv huv ↦ ?_⟩
    have hne : e.symm ⟨u, hu⟩ ≠ e.symm ⟨v, hv⟩ := fun hEq ↦
      huv (congrArg Subtype.val (e.symm.injective hEq))
    simpa only [Equiv.apply_symm_apply] using he _ _ ((top_adj _ _).mpr hne)
  · rintro ⟨⟨e⟩, hcl⟩
    refine ⟨e, fun x y hxy ↦ hcl (e x).2 (e y).2 ?_⟩
    exact fun hEq ↦ ((top_adj _ _).mp hxy) (e.injective (Subtype.ext hEq))

/-- On a finite vertex type `V`, `P` is a `K_r`-factor (`(⊤ : SimpleGraph (Fin r))`-factor) of `G`
if and only if `P` partitions `V` and every part `s ∈ P` has cardinality `r` and forms a clique in
`G`. -/
theorem isHFactor_top_iff {V : Type*} [Finite V] {r : ℕ} (G : SimpleGraph V) (P : Set (Set V)) :
    IsHFactor (⊤ : SimpleGraph (Fin r)) G P ↔
      Setoid.IsPartition P ∧ ∀ s ∈ P, s.ncard = r ∧ G.IsClique s := by
  rw [isHFactor_top_iff_nonempty_equiv]
  refine and_congr_right' (forall₂_congr fun s _hs ↦ and_congr_left' ⟨?_, ?_⟩)
  · rintro ⟨e⟩
    classical
    let _ : Fintype V := Fintype.ofFinite V
    rw [ncard_eq_toFinset_card' s, Set.toFinset_card, ← Fintype.card_fin r]
    exact Fintype.card_congr e.symm
  · intro hcard
    classical
    let _ : Fintype V := Fintype.ofFinite V
    rw [ncard_eq_toFinset_card' s, Set.toFinset_card] at hcard
    exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

end HFactor

/-! ### Pairwise Non-Isomorphic Edge-Colorings and `maxNonIsoColors` -/

section EdgeColorings

/-- An edge-labeling `C : G.EdgeLabeling K` is a pairwise non-isomorphic edge-coloring if every
color in `K` is used on at least one edge (`Function.Surjective C`) and any two distinct color
classes `C.labelGraph i` and `C.labelGraph j` are non-isomorphic. -/
def IsNonIsoEdgeColoring {V K : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling K) : Prop :=
  Function.Surjective C ∧ Pairwise fun i j : K ↦ IsEmpty (C.labelGraph i ≃g C.labelGraph j)

/-- Definitional unfolding of `IsNonIsoEdgeColoring`. -/
theorem isNonIsoEdgeColoring_def {V K : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling K) :
    IsNonIsoEdgeColoring G C ↔
      Function.Surjective C ∧ Pairwise fun i j : K ↦ IsEmpty (C.labelGraph i ≃g C.labelGraph j) :=
  Iff.rfl

/-- The set of color counts `k : ℕ` for which `G` admits a pairwise non-isomorphic edge-coloring
with `k` non-empty color classes. -/
def colorCountSet {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ C : G.EdgeLabeling (Fin k), IsNonIsoEdgeColoring G C}

/-- Definitional unfolding of `colorCountSet`. -/
theorem colorCountSet_def {V : Type*} (G : SimpleGraph V) :
    colorCountSet G = {k : ℕ | ∃ C : G.EdgeLabeling (Fin k), IsNonIsoEdgeColoring G C} := by
  rw [colorCountSet]

@[simp, grind =]
theorem mem_colorCountSet_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    k ∈ colorCountSet G ↔ ∃ C : G.EdgeLabeling (Fin k), IsNonIsoEdgeColoring G C :=
  Iff.rfl

/-- The maximum number $\tau(G)$ of colors in an edge-coloring of `G` whose non-empty color classes
are pairwise non-isomorphic. -/
noncomputable def maxNonIsoColors {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (colorCountSet G)

/-- Definitional unfolding of `maxNonIsoColors`. -/
theorem maxNonIsoColors_def {V : Type*} (G : SimpleGraph V) :
    maxNonIsoColors G = sSup (colorCountSet G) := by
  rw [maxNonIsoColors]

/-- Every color class of a pairwise non-isomorphic edge-coloring is non-empty (`≠ ⊥`). -/
theorem labelGraph_ne_bot_of_isNonIsoEdgeColoring {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} (hC : IsNonIsoEdgeColoring G C) (i : K) :
    C.labelGraph i ≠ ⊥ := by
  obtain ⟨⟨e, he⟩, hCe⟩ := hC.1 i
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hbot
    have hadj : (C.labelGraph i).Adj x y := (EdgeLabeling.labelGraph_adj x y).mpr ⟨he, hCe⟩
    rw [hbot] at hadj
    exact hadj

/-- Distinct color classes of any edge-labeling are edge-disjoint. -/
theorem disjoint_labelGraph {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K) {i j : K}
    (hij : i ≠ j) : Disjoint (C.labelGraph i) (C.labelGraph j) :=
  EdgeLabeling.pairwise_disjoint_labelGraph hij

/-- The supremum of all color-class subgraphs of an edge-labeling `C` recovers `G`. -/
theorem iSup_labelGraph_eq {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K) :
    ⨆ i : K, C.labelGraph i = G :=
  C.iSup_labelGraph

/-- The edge set of `C.labelGraph i` is the image under `Subtype.val` of the fiber `{e | C e = i}`
inside `G.edgeSet`. -/
theorem edgeSet_labelGraph {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K) (i : K) :
    (C.labelGraph i).edgeSet = Subtype.val '' {e : G.edgeSet | C e = i} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_edgeSet, EdgeLabeling.labelGraph_adj, mem_image, mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨hxy, hC⟩ ↦ ⟨s(x, y), hxy, hC, rfl⟩, ?_⟩
    rintro ⟨_, he', hC, rfl⟩
    exact ⟨he', hC⟩

/-- On a finite vertex type `V` and finite label type `K`, the edge counts of the color classes
`C.labelGraph i` sum to the edge count of `G`. -/
theorem sum_ncard_edgeSet_labelGraph {V K : Type*} [Finite V] [Fintype K] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) :
    ∑ i : K, (C.labelGraph i).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfiber (i : K) :
      (C.labelGraph i).edgeSet.ncard = (Finset.univ.filter fun e : G.edgeSet ↦ C e = i).card := by
    rw [edgeSet_labelGraph, ncard_image_of_injective _ Subtype.val_injective]
    have hset : ({e : G.edgeSet | C e = i} : Set G.edgeSet) =
        ↑(Finset.univ.filter fun e : G.edgeSet ↦ C e = i) := by ext; simp
    rw [hset, ncard_coe_finset]
  simp_rw [hfiber]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun e : G.edgeSet ↦ C e)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    ncard_eq_toFinset_card' G.edgeSet, Set.toFinset_card, Finset.card_univ]

/-- Zero belongs to `colorCountSet G` if and only if `G` has no edges (`G = ⊥`). -/
theorem zero_mem_colorCountSet_iff {V : Type*} {G : SimpleGraph V} :
    0 ∈ colorCountSet G ↔ G = ⊥ := by
  rw [mem_colorCountSet_iff]
  refine ⟨fun ⟨C, _⟩ ↦ eq_bot_iff_forall_not_adj.mpr fun x y hxy ↦ (C ⟨s(x, y), hxy⟩).elim0, ?_⟩
  rintro rfl
  exact ⟨fun e ↦ False.elim (by simpa using e.2), fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Every graph `G ≠ ⊥` admits a monochromatic pairwise non-isomorphic edge-coloring (`1` color). -/
theorem one_mem_colorCountSet_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ∈ colorCountSet G := by
  have hex : ∃ x y : V, G.Adj x y := by
    by_contra! hall
    exact hG (eq_bot_iff_forall_not_adj.mpr hall)
  obtain ⟨x, y, hxy⟩ := hex
  refine ⟨fun _ ↦ 0, fun i ↦ ⟨⟨s(x, y), hxy⟩, Subsingleton.elim 0 i⟩, fun i j hij ↦ ?_⟩
  exact (hij (Subsingleton.elim i j)).elim

/-- For every simple graph `G`, `colorCountSet G` is non-empty. -/
theorem colorCountSet_nonempty {V : Type*} (G : SimpleGraph V) :
    (colorCountSet G).Nonempty := by
  by_cases hG : G = ⊥
  · exact ⟨0, zero_mem_colorCountSet_iff.mpr hG⟩
  · exact ⟨1, one_mem_colorCountSet_of_ne_bot hG⟩

/-- On a finite vertex type `V`, every achievable color count `k ∈ colorCountSet G` is at most
`G.edgeSet.ncard`. -/
theorem le_ncard_edgeSet_of_mem_colorCountSet {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ∈ colorCountSet G) : k ≤ G.edgeSet.ncard := by
  obtain ⟨C, hC⟩ := hk
  rw [← sum_ncard_edgeSet_labelGraph C]
  calc
    k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (C.labelGraph i).edgeSet.ncard := Finset.sum_le_sum fun i _ ↦
      (edgeSet_nonempty.mpr (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC i)).ncard_pos

/-- On a finite vertex type `V`, `colorCountSet G` is bounded above. -/
theorem colorCountSet_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (colorCountSet G) :=
  ⟨G.edgeSet.ncard, fun _ hk ↦ le_ncard_edgeSet_of_mem_colorCountSet hk⟩

/-- On a finite vertex type `V`, every `k ∈ colorCountSet G` is bounded above by
`maxNonIsoColors G`. -/
theorem le_maxNonIsoColors {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ∈ colorCountSet G) : k ≤ maxNonIsoColors G :=
  le_csSup (colorCountSet_bddAbove G) hk

/-- On a finite vertex type `V`, `maxNonIsoColors G` is attained in `colorCountSet G`. -/
theorem maxNonIsoColors_mem_colorCountSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    maxNonIsoColors G ∈ colorCountSet G :=
  Nat.sSup_mem (colorCountSet_nonempty G) (colorCountSet_bddAbove G)

/-- The empty graph `⊥` has `maxNonIsoColors ⊥ = 0`. -/
@[simp]
theorem maxNonIsoColors_bot {V : Type*} : maxNonIsoColors (⊥ : SimpleGraph V) = 0 := by
  have hset : colorCountSet (⊥ : SimpleGraph V) = {0} := by
    ext k
    simp only [mem_colorCountSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hk ↦ hk ▸ zero_mem_colorCountSet_iff.mpr rfl⟩
    by_contra hk
    obtain ⟨e, _⟩ := hC.1 ⟨0, Nat.pos_of_ne_zero hk⟩
    exact (by simpa using e.2 : False)
  rw [maxNonIsoColors_def, hset, csSup_singleton]

/-- On a finite vertex type `V`, `maxNonIsoColors G = 0` if and only if `G = ⊥`. -/
theorem maxNonIsoColors_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    maxNonIsoColors G = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hG ↦ hG ▸ maxNonIsoColors_bot⟩
  have hmem := maxNonIsoColors_mem_colorCountSet G
  rw [h0] at hmem
  exact zero_mem_colorCountSet_iff.mp hmem

/-- On a finite vertex type `V`, every non-empty graph `G ≠ ⊥` satisfies `1 ≤ maxNonIsoColors G`. -/
theorem one_le_maxNonIsoColors_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    1 ≤ maxNonIsoColors G :=
  le_maxNonIsoColors (one_mem_colorCountSet_of_ne_bot hG)

/-- On a finite vertex type `V`, `maxNonIsoColors G` does not exceed the number of edges of `G`. -/
theorem maxNonIsoColors_le_ncard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    maxNonIsoColors G ≤ G.edgeSet.ncard :=
  le_ncard_edgeSet_of_mem_colorCountSet (maxNonIsoColors_mem_colorCountSet G)

private lemma pullback_labelGraph_eq_comap {V₁ V₂ K : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (C : G₂.EdgeLabeling K) (i : K) :
    (C.pullback e.toHom).labelGraph i = (C.labelGraph i).comap e := by
  ext x y
  rw [EdgeLabeling.labelGraph_adj, comap_adj, EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨hxy, hC⟩ ↦ ⟨e.map_adj_iff.mpr hxy, hC⟩,
    fun ⟨hxy, hC⟩ ↦ ⟨e.map_adj_iff.mp hxy, hC⟩⟩

private lemma isNonIsoEdgeColoring_pullback_of_iso {V₁ V₂ K : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {C : G₂.EdgeLabeling K}
    (hC : IsNonIsoEdgeColoring G₂ C) :
    IsNonIsoEdgeColoring G₁ (C.pullback e.toHom) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hC.1 i
    refine ⟨e.mapEdgeSet.symm d, ?_⟩
    have hmap : e.toHom.mapEdgeSet (e.mapEdgeSet.symm d) = d := e.mapEdgeSet.apply_symm_apply d
    simpa only [EdgeLabeling.pullback_apply, hmap] using hd
  · dsimp only
    rw [pullback_labelGraph_eq_comap e C i, pullback_labelGraph_eq_comap e C j]
    refine ⟨fun φ ↦ (hC.2 hij).false ?_⟩
    exact ((Iso.comap e.toEquiv (C.labelGraph i)).symm.trans φ).trans
      (Iso.comap e.toEquiv (C.labelGraph j))

/-- Isomorphic graphs have identical sets of achievable non-isomorphic color counts. -/
theorem colorCountSet_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : colorCountSet G₁ = colorCountSet G₂ := by
  ext k
  simp only [mem_colorCountSet_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback e.symm.toHom, isNonIsoEdgeColoring_pullback_of_iso e.symm hC⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback e.toHom, isNonIsoEdgeColoring_pullback_of_iso e hC⟩⟩

/-- Graph isomorphisms preserve `maxNonIsoColors`. -/
theorem maxNonIsoColors_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : maxNonIsoColors G₁ = maxNonIsoColors G₂ := by
  rw [maxNonIsoColors_def, maxNonIsoColors_def, colorCountSet_eq_of_iso e]

/-- On any vertex type `V`, any two simple graphs satisfying `edgeSet.ncard = 1` are isomorphic. -/
theorem nonempty_iso_of_ncard_edgeSet_eq_one {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h₁ : H₁.edgeSet.ncard = 1) (h₂ : H₂.edgeSet.ncard = 1) :
    Nonempty (H₁ ≃g H₂) := by
  classical
  obtain ⟨e₁, he₁⟩ := ncard_eq_one.mp h₁
  obtain ⟨e₂, he₂⟩ := ncard_eq_one.mp h₂
  induction e₁ using Sym2.inductionOn with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with
    | _ a₂ b₂ =>
      have hadj₁ : H₁.Adj a₁ b₁ := by rw [← mem_edgeSet, he₁]; exact mem_singleton _
      have hadj₂ : H₂.Adj a₂ b₂ := by rw [← mem_edgeSet, he₂]; exact mem_singleton _
      let τ₁ : V ≃ V := Equiv.swap a₁ a₂
      let τ₂ : V ≃ V := Equiv.swap (τ₁ b₁) b₂
      let π : V ≃ V := τ₁.trans τ₂
      have hτ₁a : τ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
      have hτ₁b_ne : τ₁ b₁ ≠ a₂ := fun hEq ↦ hadj₁.ne (τ₁.injective (hτ₁a.trans hEq.symm))
      have hπa : π a₁ = a₂ := by
        change τ₂ (τ₁ a₁) = a₂
        rw [hτ₁a, Equiv.swap_apply_of_ne_of_ne hτ₁b_ne.symm hadj₂.ne]
      have hπb : π b₁ = b₂ := Equiv.swap_apply_left (τ₁ b₁) b₂
      refine ⟨{
        toEquiv := π
        map_rel_iff' := fun {u v} ↦ by
          rw [← mem_edgeSet, ← mem_edgeSet, he₁, he₂, mem_singleton_iff, mem_singleton_iff,
            ← hπa, ← hπb, ← Sym2.map_mk π u v, ← Sym2.map_mk π a₁ b₁]
          exact (Sym2.map.injective π.injective).eq_iff
      }⟩

/-- For the single-edge complete graph `K_2` on `Fin 2`, `maxNonIsoColors ⊤ = 1`. -/
theorem maxNonIsoColors_top_fin_two : maxNonIsoColors (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro hbot
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hle : maxNonIsoColors (⊤ : SimpleGraph (Fin 2)) ≤ 1 := by
    refine (maxNonIsoColors_le_ncard_edgeSet _).trans ?_
    have hsub : (⊤ : SimpleGraph (Fin 2)).edgeSet ⊆ {s(0, 1)} := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_edgeSet, top_adj] at he
        fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
    exact (ncard_le_ncard hsub).trans (by simp)
  exact le_antisymm hle (one_le_maxNonIsoColors_of_ne_bot hne)

/-- For the triangle `K_3` on `Fin 3`, `maxNonIsoColors ⊤ = 2`: coloring one edge with color `0` and
the remaining two edges with color `1` yields non-isomorphic color classes, whereas three
single-edge color classes cannot be pairwise non-isomorphic. -/
theorem maxNonIsoColors_top_fin_three : maxNonIsoColors (⊤ : SimpleGraph (Fin 3)) = 2 := by
  let K₃ : SimpleGraph (Fin 3) := ⊤
  have hge : 2 ≤ maxNonIsoColors K₃ := by
    let C0 : K₃.EdgeLabeling (Fin 2) := fun e ↦ if e.1 = s(0, 1) then 0 else 1
    refine le_maxNonIsoColors ⟨C0, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨⟨s(0, 1), by decide⟩, by simp [C0]⟩
      · exact ⟨⟨s(0, 2), by decide⟩, by decide⟩
    · have hnotIso : IsEmpty (C0.labelGraph 0 ≃g C0.labelGraph 1) := by
        refine ⟨fun φ ↦ ?_⟩
        have h20 : (C0.labelGraph 1).Adj 2 0 :=
          (EdgeLabeling.labelGraph_adj 2 0).mpr ⟨by decide, by decide⟩
        have h21 : (C0.labelGraph 1).Adj 2 1 :=
          (EdgeLabeling.labelGraph_adj 2 1).mpr ⟨by decide, by decide⟩
        let u : Fin 3 := φ.symm 2
        let v₀ : Fin 3 := φ.symm 0
        let v₁ : Fin 3 := φ.symm 1
        have huv₀ : (C0.labelGraph 0).Adj u v₀ := φ.symm.map_adj_iff.mpr h20
        have huv₁ : (C0.labelGraph 0).Adj u v₁ := φ.symm.map_adj_iff.mpr h21
        have hvne : v₀ ≠ v₁ := fun hEq ↦ by
          have : (0 : Fin 3) = 1 := φ.symm.injective hEq
          omega
        rw [EdgeLabeling.labelGraph_adj] at huv₀ huv₁
        obtain ⟨_, hc₀⟩ := huv₀
        obtain ⟨_, hc₁⟩ := huv₁
        dsimp only [C0] at hc₀ hc₁
        split_ifs at hc₀ hc₁ with he₀ he₁
        · rw [Sym2.eq_iff] at he₀ he₁
          rcases he₀ with ⟨hu, hv0⟩ | ⟨hu, hv0⟩ <;> rcases he₁ with ⟨hu', hv1⟩ | ⟨hu', hv1⟩ <;>
            omega
        · exact nomatch hc₁
        · exact nomatch hc₀
        · exact nomatch hc₀
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hnotIso
      · exact ⟨fun φ ↦ hnotIso.false φ.symm⟩
      · exact (hij rfl).elim
  have hcard3 : K₃.edgeSet.ncard = 3 := by
    dsimp only [K₃]
    rw [← coe_edgeFinset, ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  have hle : maxNonIsoColors K₃ ≤ 2 := by
    have hle3 : maxNonIsoColors K₃ ≤ 3 :=
      (maxNonIsoColors_le_ncard_edgeSet K₃).trans hcard3.le
    by_contra! hgt
    have heq3 : maxNonIsoColors K₃ = 3 := by omega
    have hmem3 := maxNonIsoColors_mem_colorCountSet K₃
    rw [heq3] at hmem3
    obtain ⟨C, hC⟩ := hmem3
    have hsum := sum_ncard_edgeSet_labelGraph C
    rw [hcard3, Fin.sum_univ_three] at hsum
    have hp0 : 1 ≤ (C.labelGraph 0).edgeSet.ncard :=
      (edgeSet_nonempty.mpr (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC 0)).ncard_pos
    have hp1 : 1 ≤ (C.labelGraph 1).edgeSet.ncard :=
      (edgeSet_nonempty.mpr (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC 1)).ncard_pos
    have hp2 : 1 ≤ (C.labelGraph 2).edgeSet.ncard :=
      (edgeSet_nonempty.mpr (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC 2)).ncard_pos
    obtain ⟨φ⟩ := nonempty_iso_of_ncard_edgeSet_eq_one (H₁ := C.labelGraph 0)
      (H₂ := C.labelGraph 1) (by omega) (by omega)
    exact (hC.2 (by decide : (0 : Fin 3) ≠ 1)).false φ
  exact le_antisymm hle hge

end EdgeColorings

/-! ### Support-Induced Isomorphism Equivalence and Support Cardinality Bound -/

section SupportIso

/-- On a finite vertex type `V`, two graphs `H₁, H₂ : SimpleGraph V` are isomorphic if and only if
their induced subgraphs on their non-isolated vertex supports `H₁.support` and `H₂.support` are
isomorphic. -/
theorem nonempty_iso_iff_nonempty_induce_support_iso {V : Type*} [Finite V]
    (H₁ H₂ : SimpleGraph V) :
    Nonempty (H₁ ≃g H₂) ↔ Nonempty (H₁.induce H₁.support ≃g H₂.induce H₂.support) := by
  constructor
  · rintro ⟨φ⟩
    have hbij : Set.BijOn φ H₁.support H₂.support := by
      refine ⟨fun v hv ↦ ?_, φ.injective.injOn, fun u hu ↦ ?_⟩
      · obtain ⟨w, hvw⟩ := H₁.mem_support.mp hv
        exact H₂.mem_support.mpr ⟨φ w, φ.map_adj_iff.mpr hvw⟩
      · obtain ⟨z, huz⟩ := H₂.mem_support.mp hu
        refine ⟨φ.symm u, H₁.mem_support.mpr ⟨φ.symm z, ?_⟩, φ.apply_symm_apply u⟩
        exact φ.map_adj_iff.mp (by simpa only [RelIso.apply_symm_apply] using huz)
    exact ⟨φ.induce hbij⟩
  · rintro ⟨ψ⟩
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hcard_supp : Fintype.card H₁.support = Fintype.card H₂.support :=
      Fintype.card_congr ψ.toEquiv
    have hcard_compl : Fintype.card (H₁.supportᶜ : Set V) = Fintype.card (H₂.supportᶜ : Set V) := by
      rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard_supp]
    let ψc : (H₁.supportᶜ : Set V) ≃ (H₂.supportᶜ : Set V) := Fintype.equivOfCardEq hcard_compl
    let π : V ≃ V :=
      (Equiv.Set.sumCompl H₁.support).symm.trans
        ((ψ.toEquiv.sumCongr ψc).trans (Equiv.Set.sumCompl H₂.support))
    have hπ_mem (v : V) (hv : v ∈ H₁.support) : π v = (ψ ⟨v, hv⟩).1 := by
      simp [π, Equiv.Set.sumCompl_symm_apply_of_mem hv]
    have hπ_notMem (v : V) (hv : v ∉ H₁.support) : π v ∉ H₂.support := by
      have hval : π v = (ψc ⟨v, hv⟩).1 := by
        simp [π, Equiv.Set.sumCompl_symm_apply_of_notMem hv]
      rw [hval]
      exact (ψc ⟨v, hv⟩).2
    refine ⟨{
      toEquiv := π
      map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ H₁.support
        · by_cases hv : v ∈ H₁.support
          · rw [hπ_mem u hu, hπ_mem v hv]
            exact ψ.map_adj_iff
          · exact ⟨fun hadj ↦ (hπ_notMem v hv hadj.right_mem_support).elim,
              fun hadj ↦ (hv hadj.right_mem_support).elim⟩
        · exact ⟨fun hadj ↦ (hπ_notMem u hu hadj.left_mem_support).elim,
            fun hadj ↦ (hu hadj.left_mem_support).elim⟩
    }⟩

/-- On a finite vertex type `V`, the number of non-isolated vertices of `H : SimpleGraph V` is at
most twice its number of edges (`H.support.ncard ≤ 2 * H.edgeSet.ncard`). -/
theorem ncard_support_le_two_mul_ncard_edgeSet {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let E : Finset (Sym2 V) := H.edgeSet.toFinset
  let S : Finset V := H.support.toFinset
  rw [ncard_eq_toFinset_card' H.support, ncard_eq_toFinset_card' H.edgeSet]
  have hsub : S ⊆ E.biUnion fun e ↦ {u : V | u ∈ e}.toFinset := by
    intro u hu
    rw [Set.mem_toFinset, H.mem_support] at hu
    obtain ⟨v, huv⟩ := hu
    exact Finset.mem_biUnion.mpr ⟨s(u, v), Set.mem_toFinset.mpr huv, by simp⟩
  have hedge_card : ∀ e ∈ E, {u : V | u ∈ e}.toFinset.card ≤ 2 := by
    intro e _he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hpair : {u : V | u ∈ s(x, y)}.toFinset ⊆ ({x, y} : Finset V) := by
        intro u hu
        simpa only [Set.mem_toFinset, mem_ofPred_eq, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton] using hu
      exact (Finset.card_le_card hpair).trans ((Finset.card_insert_le x {y}).trans (by simp))
  calc
    S.card ≤ (E.biUnion fun e ↦ {u : V | u ∈ e}.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E, {u : V | u ∈ e}.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum hedge_card
    _ = 2 * E.card := by simp [mul_comm]

end SupportIso

/-! ### Deterministic Subgraph-Packing Lower Bounds for `maxNonIsoColors` -/

section SubgraphPacking

private lemma mem_colorCountSet_of_partition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (F : Fin k → SimpleGraph V) (hsup : ⨆ i, F i = G) (hne : ∀ i, F i ≠ ⊥)
    (hdisj : Pairwise (Disjoint on F))
    (hnoniso : Pairwise fun i j : Fin k ↦ IsEmpty (F i ≃g F j)) :
    k ∈ colorCountSet G := by
  classical
  have hex : ∀ e : G.edgeSet, ∃ i : Fin k, e.1 ∈ (F i).edgeSet := by
    rintro ⟨e, he⟩
    rwa [← hsup, edgeSet_iSup, mem_iUnion] at he
  have huniq : ∀ {e : Sym2 V} {i j : Fin k},
      e ∈ (F i).edgeSet → e ∈ (F j).edgeSet → i = j := by
    intro e i j hi hj
    by_contra hij
    exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (hdisj hij)) hi hj
  let C : G.EdgeLabeling (Fin k) := fun e ↦ Classical.choose (hex e)
  have hC_spec : ∀ e : G.edgeSet, e.1 ∈ (F (C e)).edgeSet := fun e ↦
    Classical.choose_spec (hex e)
  have hlabel : ∀ i : Fin k, C.labelGraph i = F i := by
    intro i
    ext x y
    rw [EdgeLabeling.labelGraph_adj]
    refine ⟨fun ⟨hxy, hEq⟩ ↦ hEq ▸ hC_spec ⟨s(x, y), hxy⟩, fun hxy ↦ ?_⟩
    have hGxy : G.Adj x y := hsup ▸ iSup_adj.mpr ⟨i, hxy⟩
    exact ⟨hGxy, huniq (hC_spec ⟨s(x, y), hGxy⟩) hxy⟩
  refine ⟨C, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hex_adj : ∃ x y : V, (F i).Adj x y := by
      by_contra! hall
      exact hne i (eq_bot_iff_forall_not_adj.mpr hall)
    obtain ⟨x, y, hxy⟩ := hex_adj
    rw [← hlabel i, EdgeLabeling.labelGraph_adj] at hxy
    exact ⟨⟨s(x, y), hxy.1⟩, hxy.2⟩
  · dsimp only
    rw [hlabel i, hlabel j]
    exact hnoniso hij

private lemma iSup_sup_sdiff_eq {V ι : Type*} {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (hle : ∀ i, H i ≤ G) : (⨆ i, H i) ⊔ (G \ ⨆ i, H i) = G := by
  ext x y
  simp only [sup_adj, sdiff_adj, iSup_adj]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ hle i hi) And.left, fun hxy ↦ by tauto⟩

private lemma disjoint_leftover {V ι : Type*} (G : SimpleGraph V) (H : ι → SimpleGraph V) (i : ι) :
    Disjoint (H i) (G \ ⨆ j, H j) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hi hrem
  rw [sdiff_adj, iSup_adj] at hrem
  exact hrem.2 ⟨i, hi⟩

private lemma ncard_edgeSet_eq_of_iso {V : Type*} [Finite V] {A B : SimpleGraph V} (φ : A ≃g B) :
    A.edgeSet.ncard = B.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [ncard_eq_toFinset_card' A.edgeSet, Set.toFinset_card,
    ncard_eq_toFinset_card' B.edgeSet, Set.toFinset_card]
  exact Fintype.card_congr φ.mapEdgeSet

/-- **Leftover-augmented subgraph packing bound**: if `H : Fin s → SimpleGraph V` is a family of
non-empty, edge-disjoint, pairwise non-isomorphic subgraphs of `G` on a finite vertex type `V` whose
leftover graph `G \ ⨆ i, H i` is non-empty and isomorphic to none of the `H i`, then
`s + 1 ≤ maxNonIsoColors G`. -/
theorem add_one_le_maxNonIsoColors_of_packing {V : Type*} [Finite V] {G : SimpleGraph V} {s : ℕ}
    (H : Fin s → SimpleGraph V) (hle : ∀ i, H i ≤ G) (hne : ∀ i, H i ≠ ⊥)
    (hdisj : Pairwise (Disjoint on H))
    (hnoniso : Pairwise fun i j : Fin s ↦ IsEmpty (H i ≃g H j))
    (hrem_ne : G \ ⨆ i, H i ≠ ⊥)
    (hrem_noniso : ∀ i : Fin s, IsEmpty (H i ≃g (G \ ⨆ j, H j))) :
    s + 1 ≤ maxNonIsoColors G := by
  set R : SimpleGraph V := G \ ⨆ i, H i
  let F : Fin (s + 1) → SimpleGraph V := Fin.lastCases R H
  refine le_maxNonIsoColors (mem_colorCountSet_of_partition F ?_ ?_ ?_ ?_)
  · ext x y
    have hxy := congr_fun₂ (SimpleGraph.ext_iff.mp (iSup_sup_sdiff_eq hle)) x y
    simp only [sup_adj, iSup_adj] at hxy ⊢
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hG ↦ ?_⟩
    · refine k.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ?_) hk
      · simp only [F, Fin.lastCases_last] at hlast; exact hxy.mp (Or.inr hlast)
      · simp only [F, Fin.lastCases_castSucc] at hi; exact hxy.mp (Or.inl ⟨i, hi⟩)
    · rcases hxy.mpr hG with ⟨i, hi⟩ | hR
      · exact ⟨i.castSucc, by simpa only [F, Fin.lastCases_castSucc] using hi⟩
      · exact ⟨Fin.last s, by simpa only [F, Fin.lastCases_last] using hR⟩
  · intro k; refine k.lastCases ?_ fun i ↦ ?_
    · simpa only [F, Fin.lastCases_last] using hrem_ne
    · simpa only [F, Fin.lastCases_castSucc] using hne i
  · intro k l hkl
    change Disjoint (F k) (F l)
    refine k.lastCases ?_ (fun i ↦ ?_) hkl
    · refine l.lastCases (fun hEq ↦ (hEq rfl).elim) fun j _ ↦ ?_
      simpa only [F, Fin.lastCases_last, Fin.lastCases_castSucc] using
        (disjoint_leftover G H j).symm
    · refine l.lastCases (fun _ ↦ ?_) fun j hij ↦ ?_
      · simpa only [F, Fin.lastCases_castSucc, Fin.lastCases_last] using disjoint_leftover G H i
      · have hij' : i ≠ j := fun hEq ↦ hij (congrArg Fin.castSucc hEq)
        simpa only [F, Fin.lastCases_castSucc] using hdisj hij'
  · intro k l hkl
    refine k.lastCases ?_ (fun i ↦ ?_) hkl
    · refine l.lastCases (fun hEq ↦ (hEq rfl).elim) fun j _ ↦ ?_
      simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨fun φ : R ≃g H j ↦ (hrem_noniso j).false φ.symm⟩
    · refine l.lastCases (fun _ ↦ ?_) fun j hij ↦ ?_
      · simpa only [F, Fin.lastCases_castSucc, Fin.lastCases_last] using hrem_noniso i
      · have hij' : i ≠ j := fun hEq ↦ hij (congrArg Fin.castSucc hEq)
        simpa only [F, Fin.lastCases_castSucc] using hnoniso hij'

/-- **General subgraph packing lower bound for `maxNonIsoColors`**: if `H : Fin s → SimpleGraph V`
consists of non-empty, edge-disjoint, pairwise non-isomorphic subgraphs of `G` on a finite vertex
type `V`, and the leftover graph `G \ ⨆ i, H i` is either empty or non-isomorphic to every `H i`,
then `s ≤ maxNonIsoColors G`. -/
theorem le_maxNonIsoColors_of_packing {V : Type*} [Finite V] {G : SimpleGraph V} {s : ℕ}
    (H : Fin s → SimpleGraph V) (hle : ∀ i, H i ≤ G) (hne : ∀ i, H i ≠ ⊥)
    (hdisj : Pairwise (Disjoint on H))
    (hnoniso : Pairwise fun i j : Fin s ↦ IsEmpty (H i ≃g H j))
    (hrem : G \ ⨆ i, H i = ⊥ ∨ ∀ i : Fin s, IsEmpty (H i ≃g (G \ ⨆ j, H j))) :
    s ≤ maxNonIsoColors G := by
  by_cases hbot : G \ ⨆ i, H i = ⊥
  · have hsup : ⨆ i, H i = G := by
      have hcov := iSup_sup_sdiff_eq hle
      rwa [hbot, sup_bot_eq] at hcov
    exact le_maxNonIsoColors (mem_colorCountSet_of_partition H hsup hne hdisj hnoniso)
  · rcases hrem with hEq | hnoniso_rem
    · exact (hbot hEq).elim
    · exact Nat.le_of_succ_le
        (add_one_le_maxNonIsoColors_of_packing H hle hne hdisj hnoniso hbot hnoniso_rem)

/-- **Leftover-edge-count subgraph packing bound**: if `H : Fin s → SimpleGraph V` consists of
non-empty, edge-disjoint, pairwise non-isomorphic subgraphs of `G` on a finite vertex type `V`, and
either no edges remain or every `H i` has strictly fewer edges than the leftover graph
`G \ ⨆ j, H j`, then `s ≤ maxNonIsoColors G`. -/
theorem le_maxNonIsoColors_of_packing_lt_leftover_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {s : ℕ} (H : Fin s → SimpleGraph V) (hle : ∀ i, H i ≤ G) (hne : ∀ i, H i ≠ ⊥)
    (hdisj : Pairwise (Disjoint on H))
    (hnoniso : Pairwise fun i j : Fin s ↦ IsEmpty (H i ≃g H j))
    (hrem : G \ ⨆ i, H i = ⊥ ∨ ∀ i : Fin s, (H i).edgeSet.ncard < (G \ ⨆ j, H j).edgeSet.ncard) :
    s ≤ maxNonIsoColors G := by
  refine le_maxNonIsoColors_of_packing H hle hne hdisj hnoniso ?_
  rcases hrem with hbot | hlt
  · exact Or.inl hbot
  · exact Or.inr fun i ↦ ⟨fun φ ↦ (hlt i).ne (ncard_edgeSet_eq_of_iso φ)⟩

/-- **Equal-edge-count subgraph packing bound (no leftover hypothesis)**: if
`H : Fin s → SimpleGraph V` is a family of edge-disjoint, pairwise non-isomorphic subgraphs of `G`
on a finite vertex type `V` each having `m ≥ 1` edges, then `s ≤ maxNonIsoColors G` unconditionally
(merging any non-empty leftover subgraph into `H 0` strictly increases its edge count above `m`,
keeping it non-isomorphic to all `H i` with `i ≠ 0`). -/
theorem le_maxNonIsoColors_of_packing_eq_ncard_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {s m : ℕ} (hm : 1 ≤ m) (H : Fin s → SimpleGraph V) (hle : ∀ i, H i ≤ G)
    (hcard : ∀ i, (H i).edgeSet.ncard = m) (hdisj : Pairwise (Disjoint on H))
    (hnoniso : Pairwise fun i j : Fin s ↦ IsEmpty (H i ≃g H j)) :
    s ≤ maxNonIsoColors G := by
  have hne : ∀ i : Fin s, H i ≠ ⊥ := fun i hbot ↦ by
    have hc := hcard i; rw [hbot, edgeSet_bot, ncard_empty] at hc; omega
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  · set R : SimpleGraph V := G \ ⨆ i, H i
    by_cases hR : R = ⊥
    · exact le_maxNonIsoColors_of_packing H hle hne hdisj hnoniso (Or.inl hR)
    · classical
      let i₀ : Fin s := ⟨0, hs⟩
      let F : Fin s → SimpleGraph V := fun i ↦ if i = i₀ then H i₀ ⊔ R else H i
      have hR_pos : 1 ≤ R.edgeSet.ncard := (edgeSet_nonempty.mpr hR).ncard_pos
      have hF_card₀ : (H i₀ ⊔ R).edgeSet.ncard = m + R.edgeSet.ncard := by
        rw [edgeSet_sup, ncard_union_eq (disjoint_edgeSet.mpr (disjoint_leftover G H i₀)), hcard i₀]
      refine le_maxNonIsoColors (mem_colorCountSet_of_partition F ?_ ?_ ?_ ?_)
      · ext x y
        have hxy := congr_fun₂ (SimpleGraph.ext_iff.mp (iSup_sup_sdiff_eq hle)) x y
        simp only [sup_adj, iSup_adj] at hxy ⊢
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hG ↦ ?_⟩
        · dsimp only [F] at hi
          split_ifs at hi with hi₀
          · rw [sup_adj] at hi
            exact hi.elim (fun h0 ↦ hxy.mp (Or.inl ⟨i₀, h0⟩)) (hxy.mp ∘ Or.inr)
          · exact hxy.mp (Or.inl ⟨i, hi⟩)
        · rcases hxy.mpr hG with ⟨i, hi⟩ | hr
          · by_cases hi₀ : i = i₀
            · subst hi₀; exact ⟨i₀, by simp only [F, ↓reduceIte, sup_adj]; exact Or.inl hi⟩
            · exact ⟨i, by simp only [F, hi₀, ↓reduceIte]; exact hi⟩
          · exact ⟨i₀, by simp only [F, ↓reduceIte, sup_adj]; exact Or.inr hr⟩
      · intro i; dsimp only [F]; split_ifs with hi₀
        · exact fun hbot ↦ hne i₀ (le_bot_iff.mp (le_sup_left.trans hbot.le))
        · exact hne i
      · intro i j hij
        change Disjoint (F i) (F j)
        by_cases hi₀ : i = i₀ <;> by_cases hj₀ : j = i₀
        · exact (hij (hi₀.trans hj₀.symm)).elim
        · subst hi₀; simp only [F, ↓reduceIte, hj₀]
          exact (hdisj hij).sup_left (disjoint_leftover G H j).symm
        · subst hj₀; simp only [F, hi₀, ↓reduceIte]
          exact (hdisj hij).sup_right (disjoint_leftover G H i)
        · simp only [F, hi₀, hj₀, ↓reduceIte]; exact hdisj hij
      · intro i j hij
        by_cases hi₀ : i = i₀ <;> by_cases hj₀ : j = i₀
        · exact (hij (hi₀.trans hj₀.symm)).elim
        · subst hi₀; simp only [F, ↓reduceIte, hj₀]
          refine ⟨fun φ ↦ ?_⟩
          have heq := ncard_edgeSet_eq_of_iso φ; rw [hF_card₀, hcard j] at heq; omega
        · subst hj₀; simp only [F, hi₀, ↓reduceIte]
          refine ⟨fun φ ↦ ?_⟩
          have heq := ncard_edgeSet_eq_of_iso φ; rw [hF_card₀, hcard i] at heq; omega
        · simp only [F, hi₀, hj₀, ↓reduceIte]; exact hnoniso hij

end SubgraphPacking

/-! ### Multiplicative and `2 ^ (-R)` Chernoff Bounds for Binomial Laws -/

section BinomialChernoff

open scoped ProbabilityTheory

/-- **Large-deviation `2 ^ (-R)` binomial Chernoff bound**: if `X : Ω → ℕ` has law `Bin(n, p)` under
`P` and `2 * exp 1 * (n * p) ≤ R`, then `P.real {ω | R ≤ (X ω : ℝ)} ≤ (2 : ℝ) ^ (-R)`. -/
theorem measureReal_ge_le_two_rpow_neg_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    {R : ℝ} (hR : 2 * Real.exp 1 * ((n : ℝ) * (p : ℝ)) ≤ R) :
    P.real {ω | R ≤ (X ω : ℝ)} ≤ (2 : ℝ) ^ (-R) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hμ_nonneg : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
  rcases hμ_nonneg.eq_or_lt with hμ0 | hμ_pos
  · have hR_nonneg : 0 ≤ R := by
      have hR' := hR
      rw [← hμ0, mul_zero] at hR'
      exact hR'
    have hmeas_eq :
        P.real {ω | R ≤ (X ω : ℝ)} = Bin(n, p).real {k : ℕ | R ≤ (k : ℝ)} :=
      hX.measureReal_eq (p := fun k : ℕ ↦ R ≤ (k : ℝ))
        (DiscreteMeasurableSpace.forall_measurableSet _)
    rw [hmeas_eq]
    rcases hR_nonneg.eq_or_lt with rfl | hR_pos
    · simp only [neg_zero, Real.rpow_zero]
      exact MeasureTheory.measureReal_le_one
    · have hzero_prob : Bin(n, p).real ({0} : Set ℕ) = 1 := by
        rw [ProbabilityTheory.binomial_real_zero]
        rcases mul_eq_zero.mp hμ0.symm with hn0 | hp0
        · simp [Nat.cast_eq_zero.mp hn0]
        · simp [hp0]
      have hsub : {k : ℕ | R ≤ (k : ℝ)} ⊆ ({0} : Set ℕ)ᶜ := fun k hk hk0 ↦ by
        rw [mem_singleton_iff] at hk0; subst hk0
        simp only [mem_ofPred_eq, Nat.cast_zero] at hk; linarith
      have hcompl : Bin(n, p).real (({0} : Set ℕ)ᶜ) = 0 := by
        have hunion := MeasureTheory.measureReal_union
          (μ := Bin(n, p)) (disjoint_compl_right (a := ({0} : Set ℕ)))
          (measurableSet_singleton 0).compl
        rw [Set.union_compl_self, MeasureTheory.probReal_univ, hzero_prob] at hunion
        linarith
      exact ((MeasureTheory.measureReal_mono hsub).trans hcompl.le).trans
        (Real.rpow_nonneg (by norm_num) (-R))
  · have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hdiv_ge : 2 * Real.exp 1 ≤ R / μ := (le_div_iff₀ hμ_pos).mpr hR
    set δ : ℝ := R / μ - 1
    have hδ : 0 ≤ δ := by linarith
    have h1δ : 1 + δ = R / μ := by ring
    have hthresh : (1 + δ) * ((p : ℝ) * (n : ℝ)) = R := by
      rw [mul_comm (p : ℝ) (n : ℝ), h1δ, div_mul_cancel₀ R hμ_pos.ne']
    have hchern :=
      ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ
    rw [hthresh] at hchern
    refine hchern.trans ?_
    have hlog_ge : Real.log 2 + 1 ≤ Real.log (R / μ) := by
      have hlog_eq : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
      rw [← hlog_eq]
      exact Real.log_le_log (by positivity) hdiv_ge
    have hrate :
        -((p : ℝ) * (n : ℝ)) * ProbabilityTheory.bennettRate δ =
          -R * Real.log (R / μ) + R - μ := by
      rw [mul_comm (p : ℝ) (n : ℝ), ProbabilityTheory.bennettRate_def, h1δ]
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hexp_le :
        -((p : ℝ) * (n : ℝ)) * ProbabilityTheory.bennettRate δ ≤ -R * Real.log 2 := by
      rw [hrate]
      have hmul_log : R * (Real.log 2 + 1) ≤ R * Real.log (R / μ) :=
        mul_le_mul_of_nonneg_left hlog_ge hR_pos.le
      linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * -R = -R * Real.log 2 by ring]
    exact Real.exp_le_exp.mpr hexp_le

/-- **Combined binomial Chernoff bounds**: for `X : Ω → ℕ` with law `Bin(n, p)` under `P` and mean
`μ = n * p`:
1. for all `δ ∈ (0, 1)`, `P.real {ω | (1 + δ) * μ ≤ (X ω : ℝ)} ≤ exp (-μ * δ ^ 2 / 3)` and
   `P.real {ω | (X ω : ℝ) ≤ (1 - δ) * μ} ≤ exp (-μ * δ ^ 2 / 2)`;
2. for all `R ≥ 2 * exp 1 * μ`, `P.real {ω | R ≤ (X ω : ℝ)} ≤ 2 ^ (-R)`. -/
theorem chernoff_binomial_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P) :
    let μ : ℝ := (n : ℝ) * (p : ℝ)
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      P.real {ω | (1 + δ) * μ ≤ (X ω : ℝ)} ≤ Real.exp (-μ * δ ^ 2 / 3) ∧
      P.real {ω | (X ω : ℝ) ≤ (1 - δ) * μ} ≤ Real.exp (-μ * δ ^ 2 / 2)) ∧
    (∀ R : ℝ, 2 * Real.exp 1 * μ ≤ R →
      P.real {ω | R ≤ (X ω : ℝ)} ≤ (2 : ℝ) ^ (-R)) := by
  refine ⟨fun δ hδ0 hδ1 ↦ ?_, fun R hR ↦ measureReal_ge_le_two_rpow_neg_of_hasLaw_binomial hX hR⟩
  have hcomm : (n : ℝ) * (p : ℝ) = (p : ℝ) * (n : ℝ) := mul_comm _ _
  refine ⟨?_, ?_⟩
  · simpa only [hcomm] using
      ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
        hX hδ0.le hδ1.le
  · simpa only [hcomm] using
      ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0.le

end BinomialChernoff

end Papers.arxiv_2210_02301
