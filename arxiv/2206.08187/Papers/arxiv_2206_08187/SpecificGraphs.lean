module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2206_08187.GeneralApprox
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Building Blocks, Small Maximum Degree, Paths, and Cycles (Sections 2.3.1–2.3.2)

This module formalizes Sections 2.3.1 and 2.3.2 of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Building blocks (Section 2.3.1)**:
  - Proposition 1 (`prop:graph-union`, `main.tex:646-669`): `prop_graph_union` and
    `prop_graph_union_disjoint`.
  - Observation 2 (`obs:edge`, `main.tex:672-675`): `obs_single_edge`.
  - Corollary 1 (`main.tex:677-679`): `cor_matching`.
  - Corollary 2 (`cor:block-coloring`, `main.tex:682-687`): `cor_edge_colorable` and
    `cor_block_coloring`, reusing `TauCeti`'s `SimpleGraph.EdgeColorable` and
    `SimpleGraph.chromaticIndex`.
- **Small maximum degree, paths, and cycles (Section 2.3.2)**:
  - Proposition 2 (`prop:delta`, `main.tex:694-727`): `prop_max_degree`.
  - Corollary 3 (`cor:ratio_paths_cycles`, `main.tex:731-733`): `cor_ratio_paths_cycles`,
    `cor_ratio_pathGraph`, `cor_ratio_cycleGraph`.
  - Proposition 3 (`prop:tight-paths`, `main.tex:736-744`): `prop_tight_paths`.
  - Proposition 4 (`prop:tight-cycles`, `main.tex:745-753`): `prop_tight_cycles`.
  - Remark 1 (`main.tex:757-769`): `remark_three_cycle_bound` and `remark_three_cycle_tight`.
-/

public section

namespace Papers.arxiv_2206_08187

/-! ### 1. Building Blocks (Section 2.3.1, `main.tex:642-687`) -/

section BuildingBlocks

variable {V M ι : Type*}

/-- Adjacency characterization for a finite supremum of simple graphs. -/
theorem finset_sup_adj (s : Finset ι) (G : ι → SimpleGraph V) (u v : V) :
    (s.sup G).Adj u v ↔ ∃ t ∈ s, (G t).Adj u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.sup_insert, SimpleGraph.sup_adj, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Subadditivity of `costMax` over a finite union of graphs. -/
theorem costMax_finset_sup_le [Fintype V] [PseudoMetricSpace M]
    (U : V → Finset M) (s : Finset ι) (G : ι → SimpleGraph V) :
    costMax U (s.sup G) ≤ ∑ t ∈ s, costMax U (G t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (costMax_sup_le U (G a) (s.sup G)).trans (add_le_add le_rfl ih)

private theorem support_finset_sup_subset (s : Finset ι) (G : ι → SimpleGraph V) :
    (s.sup G).support ⊆ ⋃ t ∈ s, (G t).support := by
  intro v hv
  obtain ⟨w, hadj⟩ := hv
  obtain ⟨t, ht, htw⟩ := (finset_sup_adj s G v w).mp hadj
  exact Set.mem_biUnion ht ⟨w, htw⟩

private theorem robustCost_finset_sup_of_disjoint [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) (s : Finset ι) (G : ι → SimpleGraph V)
    (hdisj : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → Disjoint (G t).support (G t').support) :
    robustCost U (s.sup G) = ∑ t ∈ s, robustCost U (G t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (G a).support (s.sup G).support := by
      refine Disjoint.mono_right (support_finset_sup_subset s G) ?_
      rw [Set.disjoint_iUnion₂_right]
      intro t ht
      exact hdisj a (Finset.mem_insert_self a s) t (Finset.mem_insert_of_mem ht)
        (fun h ↦ ha (h ▸ ht))
    rw [robustCost_sup_of_disjoint_support hU hdisj_a, ih]
    intro t ht t' ht' hne
    exact hdisj t (Finset.mem_insert_of_mem ht) t' (Finset.mem_insert_of_mem ht') hne

/-- **Proposition 1, Part 1 (`prop:graph-union`, `main.tex:646-660`)**: For a nonempty finite family
of subgraphs `G t` with ratios `ρ t ≥ 1` satisfying `c^{max}(G_t) ≤ ρ_t c(G_t)`, their union
satisfies `c^{max}(⋃_t G_t) ≤ |s| * (max_t ρ_t) * c(⋃_t G_t)`. -/
theorem prop_graph_union [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) (s : Finset ι) (hs : s.Nonempty) (G : ι → SimpleGraph V)
    (ρ : ι → ℝ) (hρ : ∀ t ∈ s, 1 ≤ ρ t)
    (hbound : ∀ t ∈ s, costMax U (G t) ≤ ρ t * robustCost U (G t)) :
    costMax U (s.sup G) ≤ (s.card : ℝ) * s.sup' hs ρ * robustCost U (s.sup G) := by
  classical
  set ρmax := s.sup' hs ρ
  have hρmax_pos : 0 < ρmax := by
    obtain ⟨t0, ht0⟩ := hs
    exact lt_of_lt_of_le zero_lt_one ((hρ t0 ht0).trans (Finset.le_sup' ρ ht0))
  have hsum : costMax U (s.sup G) ≤ ∑ t ∈ s, ρmax * robustCost U (G t) := by
    refine (costMax_finset_sup_le U s G).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    exact (hbound t ht).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' ρ ht) (robustCost_nonneg U (G t)))
  have hmono : ∑ t ∈ s, robustCost U (G t) ≤ (s.card : ℝ) * robustCost U (s.sup G) := by
    calc ∑ t ∈ s, robustCost U (G t)
        ≤ ∑ _t ∈ s, robustCost U (s.sup G) :=
          Finset.sum_le_sum fun t ht ↦ robustCost_mono hU (Finset.le_sup ht)
      _ = (s.card : ℝ) * robustCost U (s.sup G) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum] at hsum
  calc costMax U (s.sup G)
      ≤ ρmax * ∑ t ∈ s, robustCost U (G t) := hsum
    _ ≤ ρmax * ((s.card : ℝ) * robustCost U (s.sup G)) :=
        mul_le_mul_of_nonneg_left hmono hρmax_pos.le
    _ = (s.card : ℝ) * ρmax * robustCost U (s.sup G) := by ring

/-- **Proposition 1, Part 2 (`prop:graph-union`, `main.tex:650-668`)**: When the subgraphs `G t`
have pairwise disjoint vertex supports, their union satisfies
`c^{max}(⋃_t G_t) ≤ (max_t ρ_t) * c(⋃_t G_t)`. (Generalizes `main.tex:647` by not requiring
`ρ t ≥ 1`.) -/
theorem prop_graph_union_disjoint [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) (s : Finset ι) (hs : s.Nonempty) (G : ι → SimpleGraph V)
    (ρ : ι → ℝ)
    (hbound : ∀ t ∈ s, costMax U (G t) ≤ ρ t * robustCost U (G t))
    (hdisj : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → Disjoint (G t).support (G t').support) :
    costMax U (s.sup G) ≤ s.sup' hs ρ * robustCost U (s.sup G) := by
  classical
  set ρmax := s.sup' hs ρ
  have hsum : costMax U (s.sup G) ≤ ∑ t ∈ s, ρmax * robustCost U (G t) := by
    refine (costMax_finset_sup_le U s G).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    exact (hbound t ht).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' ρ ht) (robustCost_nonneg U (G t)))
  rw [← Finset.mul_sum, ← robustCost_finset_sup_of_disjoint hU s G hdisj] at hsum
  exact hsum

/-- **Observation 2 (`obs:edge`, `main.tex:672-675`)**: For any single edge `{i, j}` (`i ≠ j`),
`c^{max}(e) = c(e)`. -/
theorem obs_single_edge [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {i j : V} (hij : i ≠ j) :
    costMax U (SimpleGraph.fromEdgeSet {s(i, j)}) =
      robustCost U (SimpleGraph.fromEdgeSet {s(i, j)}) := by
  classical
  apply le_antisymm _ (robustCost_le_costMax hU _)
  rw [costMax_edge_eq U hij]
  obtain ⟨xi, hxi, xj, hxj, hEq⟩ := exists_dmax_attained U (hU i) (hU j)
  let u : V → M := fun v ↦
    if v = i then xi else if v = j then xj else (hU v).choose
  have hu : IsRealization U u := (isRealization_iff _ _).mpr fun v ↦ by
    dsimp [u]
    split_ifs with hvi hvj
    · subst hvi; exact hxi
    · subst hvj; exact hxj
    · exact (hU v).choose_spec
  calc dmax U i j = dist xi xj := hEq.symm
    _ = dist (u i) (u j) := by simp [u, hij.symm]
    _ = graphCost u (SimpleGraph.fromEdgeSet {s(i, j)}) := (graphCost_edge_eq u hij).symm
    _ ≤ robustCost U (SimpleGraph.fromEdgeSet {s(i, j)}) := graphCost_le_robustCost hu _

/-- A simple graph `G` is a **matching** if every vertex has at most one incident edge. -/
def IsMatchingGraph (G : SimpleGraph V) : Prop :=
  ∀ v w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂

/-- Characterization of `IsMatchingGraph`. -/
theorem isMatchingGraph_iff (G : SimpleGraph V) :
    IsMatchingGraph G ↔ ∀ v w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ :=
  Iff.rfl

private theorem eq_sup_single_edges (G : SimpleGraph V) [Fintype G.edgeSet] :
    G = G.edgeFinset.sup (fun e ↦ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))) := by
  ext u v
  rw [finset_sup_adj]
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · intro hadj
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl, hadj.ne⟩
  · rintro ⟨e, he, rfl, _⟩
    exact SimpleGraph.mem_edgeFinset.mp he

/-- **Corollary 1 (`main.tex:677-679`)**: For any matching `G`, `c^{max}(G) = c(G)`. -/
theorem cor_matching [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} (hM : IsMatchingGraph G) :
    costMax U G = robustCost U G := by
  classical
  by_cases hE : G.edgeFinset.Nonempty
  · apply le_antisymm _ (robustCost_le_costMax hU G)
    have hsup := eq_sup_single_edges G
    rw [hsup]
    have hle := prop_graph_union_disjoint hU G.edgeFinset hE
      (fun e ↦ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))) (fun _ ↦ 1)
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ i j =>
          have hij : i ≠ j := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
          rw [one_mul, obs_single_edge hU hij])
      (fun e₁ he₁ e₂ he₂ hne ↦ by
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨w₁, hw₁⟩ := hv₁
        obtain ⟨w₂, hw₂⟩ := hv₂
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hw₁ hw₂
        have hadj₁ : G.Adj v w₁ := by
          rw [← SimpleGraph.mem_edgeSet, hw₁.1]
          exact SimpleGraph.mem_edgeFinset.mp he₁
        have hadj₂ : G.Adj v w₂ := by
          rw [← SimpleGraph.mem_edgeSet, hw₂.1]
          exact SimpleGraph.mem_edgeFinset.mp he₂
        have hw : w₁ = w₂ := (isMatchingGraph_iff G).mp hM v w₁ w₂ hadj₁ hadj₂
        subst hw
        exact hne (hw₁.1.symm.trans hw₂.1))
    have hsup1 : G.edgeFinset.sup' hE (fun _ ↦ (1 : ℝ)) = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le hE _ fun _ _ ↦ le_rfl
      · obtain ⟨e0, he0⟩ := hE
        exact Finset.le_sup' (fun _ : Sym2 V ↦ (1 : ℝ)) he0
    rw [hsup1, one_mul] at hle
    exact hle
  · have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      exact hE ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    subst hbot
    simp

/-- The color-class subgraph of edges receiving color `col` under an edge coloring `c`. -/
def colorClassGraph {C : Type*} (G : SimpleGraph V) (c : G.EdgeColoring C) (col : C) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = col}

/-- Adjacency characterization of `colorClassGraph`. -/
theorem colorClassGraph_adj {C : Type*} (G : SimpleGraph V) (c : G.EdgeColoring C) (col : C)
    (u v : V) :
    (colorClassGraph G c col).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = col := by
  simp only [colorClassGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1.ne⟩⟩

/-- Every color class of a proper edge coloring is a matching subgraph. -/
theorem isMatchingGraph_colorClassGraph {C : Type*} (G : SimpleGraph V)
    (c : G.EdgeColoring C) (col : C) : IsMatchingGraph (colorClassGraph G c col) := by
  rw [isMatchingGraph_iff]
  intro v w₁ w₂ h₁ h₂
  obtain ⟨he₁, hc₁⟩ := (colorClassGraph_adj G c col v w₁).mp h₁
  obtain ⟨he₂, hc₂⟩ := (colorClassGraph_adj G c col v w₂).mp h₂
  by_contra hne
  have hene : (⟨s(v, w₁), he₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), he₂⟩ := by
    intro heq
    have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact hne h
    · exact hne (h2.trans h1)
  have hcolne := c.ne_of_mem hene (x := v) (by simp) (by simp)
  exact hcolne (hc₁.trans hc₂.symm)

/-- **Corollary 2 (finite edge-colorability form, `cor:block-coloring`, `main.tex:682-687`)**:
If `G` is `k`-edge-colorable (`SimpleGraph.EdgeColorable G k`), then `c^{max}(G) ≤ k * c(G)`. -/
theorem cor_edge_colorable [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} {k : ℕ} (hk : G.EdgeColorable k) :
    costMax U G ≤ (k : ℝ) * robustCost U G := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hbot : G = ⊥ := SimpleGraph.edgeColorable_zero_iff.mp hk
    subst hbot; simp
  · obtain ⟨c⟩ := hk
    have hsup : G = (Finset.univ : Finset (Fin k)).sup (colorClassGraph G c) := by
      ext u v
      rw [finset_sup_adj]
      simp only [Finset.mem_univ, true_and, colorClassGraph_adj]
      exact ⟨fun hadj ↦ ⟨c ⟨s(u, v), hadj⟩, hadj, rfl⟩, fun ⟨_, hadj, _⟩ ↦ hadj⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
    rw [hsup]
    have hbound := prop_graph_union hU Finset.univ hne (colorClassGraph G c) (fun _ ↦ 1)
      (fun _ _ ↦ le_rfl)
      (fun col _ ↦ by
        rw [one_mul, cor_matching hU (isMatchingGraph_colorClassGraph G c col)])
    have hsup1 : (Finset.univ : Finset (Fin k)).sup' hne (fun _ ↦ (1 : ℝ)) = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le hne _ fun _ _ ↦ le_rfl
      · obtain ⟨a, ha⟩ := hne
        exact Finset.le_sup' (fun _ : Fin k ↦ (1 : ℝ)) ha
    simpa [hsup1, Finset.card_univ, Fintype.card_fin] using hbound

/-- **Corollary 2 (`cor:block-coloring`, `main.tex:682-687`)**: For any finite graph `G` with edge
chromatic number `G.chromaticIndex`, `c^{max}(G) ≤ χ(G) * c(G)`. -/
theorem cor_block_coloring [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) (G : SimpleGraph V) :
    costMax U G ≤ (G.chromaticIndex.toNat : ℝ) * robustCost U G := by
  classical
  have hfin : G.chromaticIndex ≠ ⊤ := by
    have hle : G.chromaticIndex ≤ (Fintype.card G.edgeSet : ℕ∞) := by
      rw [SimpleGraph.chromaticIndex_le_iff_edgeColorable,
        SimpleGraph.edgeColorable_iff_edgeColorableWith]
      refine ⟨SimpleGraph.EdgeColoring.mk (Fintype.equivFin G.edgeSet) ?_⟩
      intro e f _ hef _ _
      exact (Fintype.equivFin G.edgeSet).injective.ne hef
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hcol : G.EdgeColorable G.chromaticIndex.toNat := by
    rw [← SimpleGraph.chromaticIndex_le_iff_edgeColorable, ENat.natCast_toNat hfin]
  exact cor_edge_colorable hU hcol

end BuildingBlocks

/-! ### 2. Graphs with Small Maximum Degree, Paths, and Cycles (Section 2.3.2) -/

section MaxDegreeAndPaths

variable {V M : Type*}

/-- Core four-piece double-sum bound from the proof of Proposition 2 (`main.tex:709-722`). -/
private theorem neighbor_double_sum_ge [Fintype V] [PseudoMetricSpace M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uStar : V → V → M) {i j : V} (hadj : G.Adj i j)
    (hdeg : G.degree j ≤ G.degree i) :
    (G.degree j : ℝ) * dist (uStar i j) (uStar j i) ≤
      ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j, dist (uStar i ℓ₁) (uStar j ℓ₂) := by
  classical
  set Xi : Finset V := (G.neighborFinset i).erase j
  set Xj : Finset V := (G.neighborFinset j).erase i
  have hjNi : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i j).mpr hadj
  have hiNj : i ∈ G.neighborFinset j := (SimpleGraph.mem_neighborFinset G j i).mpr hadj.symm
  have hcard : Xj.card ≤ Xi.card := by
    have hci : Xi.card + 1 = G.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_add_one hjNi]
    have hcj : Xj.card + 1 = G.degree j := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_add_one hiNj]
    omega
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (α := Xj) (β := Xi) (by simpa using hcard)
  have hsplit :
      ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j, dist (uStar i ℓ₁) (uStar j ℓ₂) =
        dist (uStar i j) (uStar j i) +
        ∑ ℓ ∈ Xj, dist (uStar i j) (uStar j ℓ) +
        ∑ ℓ ∈ Xi, dist (uStar i ℓ) (uStar j i) +
        ∑ ℓ₁ ∈ Xi, ∑ ℓ₂ ∈ Xj, dist (uStar i ℓ₁) (uStar j ℓ₂) := by
    rw [← Finset.insert_erase hjNi, Finset.sum_insert (Finset.notMem_erase j _)]
    rw [← Finset.insert_erase hiNj, Finset.sum_insert (Finset.notMem_erase i _)]
    have hinner : ∀ ℓ₁ ∈ Xi,
        ∑ ℓ₂ ∈ insert i Xj, dist (uStar i ℓ₁) (uStar j ℓ₂) =
          dist (uStar i ℓ₁) (uStar j i) + ∑ ℓ₂ ∈ Xj, dist (uStar i ℓ₁) (uStar j ℓ₂) :=
      fun ℓ₁ _ ↦ Finset.sum_insert (Finset.notMem_erase i _)
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    ring
  have hbound3 : ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j i) ≤
      ∑ ℓ ∈ Xi, dist (uStar i ℓ) (uStar j i) := by
    let img : Finset Xi := Finset.univ.image φ
    have hsum_img : ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j i) =
        ∑ y ∈ img, dist (uStar i y.1) (uStar j i) := by
      rw [Finset.sum_image fun a _ b _ h ↦ φ.injective h]
    rw [hsum_img]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ img)
      (fun (y : Xi) _ _ ↦ dist_nonneg (x := uStar i y.1) (y := uStar j i))
    have hcoe : ∑ y : Xi, dist (uStar i y.1) (uStar j i) =
        ∑ ℓ ∈ Xi, dist (uStar i ℓ) (uStar j i) :=
      Finset.sum_coe_sort Xi (fun ℓ ↦ dist (uStar i ℓ) (uStar j i))
    exact hle.trans_eq hcoe
  have hbound4 :
      ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j ℓ.1) ≤
        ∑ ℓ₁ ∈ Xi, ∑ ℓ₂ ∈ Xj, dist (uStar i ℓ₁) (uStar j ℓ₂) := by
    rw [Finset.sum_comm]
    calc ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j ℓ.1)
        ≤ ∑ ℓ : Xj, ∑ ℓ₁ ∈ Xi, dist (uStar i ℓ₁) (uStar j ℓ.1) :=
          Finset.sum_le_sum fun ℓ _ ↦ Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (φ ℓ).2
      _ = ∑ ℓ₂ ∈ Xj, ∑ ℓ₁ ∈ Xi, dist (uStar i ℓ₁) (uStar j ℓ₂) :=
          Finset.sum_coe_sort Xj (fun ℓ₂ ↦ ∑ ℓ₁ ∈ Xi, dist (uStar i ℓ₁) (uStar j ℓ₂))
  have htri : ∀ ℓ : Xj,
      dist (uStar i j) (uStar j i) ≤
        dist (uStar i j) (uStar j ℓ.1) +
        dist (uStar i (φ ℓ).1) (uStar j ℓ.1) +
        dist (uStar i (φ ℓ).1) (uStar j i) := by
    intro ℓ
    have h1 := dist_triangle (uStar i j) (uStar j ℓ.1) (uStar i (φ ℓ).1)
    have h2 := dist_triangle (uStar i j) (uStar i (φ ℓ).1) (uStar j i)
    rw [dist_comm (uStar j ℓ.1) (uStar i (φ ℓ).1)] at h1
    linarith
  have hsum_tri :
      (Xj.card : ℝ) * dist (uStar i j) (uStar j i) ≤
        ∑ ℓ ∈ Xj, dist (uStar i j) (uStar j ℓ) +
        ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j ℓ.1) +
        ∑ ℓ : Xj, dist (uStar i (φ ℓ).1) (uStar j i) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Xj)) fun ℓ _ ↦ htri ℓ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      Finset.sum_add_distrib] at hsum
    have h1eq : ∑ ℓ : Xj, dist (uStar i j) (uStar j ℓ.1) =
        ∑ ℓ ∈ Xj, dist (uStar i j) (uStar j ℓ) :=
      Finset.sum_coe_sort Xj (fun ℓ ↦ dist (uStar i j) (uStar j ℓ))
    linarith
  have hcj : (G.degree j : ℝ) = 1 + (Xj.card : ℝ) := by
    have h : Xj.card + 1 = G.degree j := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_add_one hiNj]
    have hcast : ((Xj.card + 1 : ℕ) : ℝ) = (G.degree j : ℝ) := congrArg Nat.cast h
    push_cast at hcast
    linarith
  rw [hsplit, hcj]
  linarith

/-- Product-space expectation identity for selecting one element per coordinate from `α v`. -/
private theorem sum_pi_pair_avg [Fintype V] [DecidableEq V] (α : V → Type*)
    [∀ v, Fintype (α v)] {i j : V} (hij : i ≠ j) (g : α i → α j → ℝ) :
    (Fintype.card (α i) : ℝ) * (Fintype.card (α j) : ℝ) *
        (∑ ω : ∀ v, α v, g (ω i) (ω j)) =
      (Fintype.card (∀ v, α v) : ℝ) * ∑ a : α i, ∑ b : α j, g a b := by
  let S := {v : V // v ≠ i ∧ v ≠ j}
  let e : (∀ v, α v) ≃ α i × α j × (∀ v : S, α v.1) :=
    { toFun := fun ω ↦ (ω i, ω j, fun v ↦ ω v.1)
      invFun := fun ⟨ai, aj, rest⟩ v ↦
        if hv : v = i then hv ▸ ai
        else if hv' : v = j then hv' ▸ aj
        else rest ⟨v, hv, hv'⟩
      left_inv := fun ω ↦ by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp
        · by_cases hvj : v = j
          · subst hvj; simp [hvi]
          · simp [hvi, hvj]
      right_inv := fun ⟨ai, aj, rest⟩ ↦ by
        refine Prod.ext (by simp) (Prod.ext (by simp [hij.symm]) ?_)
        funext ⟨v, hvi, hvj⟩
        simp [hvi, hvj] }
  have hsum : ∑ ω : ∀ v, α v, g (ω i) (ω j) =
      ∑ p : α i × α j × (∀ v : S, α v.1), g p.1 p.2.1 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hcard : Fintype.card (∀ v, α v) =
      Fintype.card (α i) * Fintype.card (α j) * Fintype.card (∀ v : S, α v.1) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, mul_assoc]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : α i,
      ∑ y : α j × (∀ v : S, α v.1), g a y.1 =
        (Fintype.card (∀ v : S, α v.1) : ℝ) * ∑ b : α j, g a b := by
    intro a
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [← Finset.mul_sum, hcard]
  push_cast
  ring

/-- **Proposition 2 (`prop:delta`, `main.tex:694-727`)**: For any finite graph `G` with maximum
degree `Δ(G) = G.maxDegree` in any pseudometric space, `c^{max}(G) ≤ Δ(G) * c(G)`. -/
theorem prop_max_degree [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) (G : SimpleGraph V) [DecidableRel G.Adj] :
    costMax U G ≤ (G.maxDegree : ℝ) * robustCost U G := by
  classical
  by_cases hE : G.edgeFinset.Nonempty
  · have hΔpos : 0 < G.maxDegree := by
      obtain ⟨e, he⟩ := hE
      induction e using Sym2.ind with
      | _ i j =>
        have hadj : G.Adj i j := SimpleGraph.mem_edgeFinset.mp he
        have hdi : 0 < G.degree i := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset G i j).mpr hadj⟩
        exact lt_of_lt_of_le hdi (G.degree_le_maxDegree i)
    -- Choose symmetric optimal endpoints attaining `dmax U i j` on each pair `{i, j}`.
    let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hpair : ∀ i j : V, ∃ x ∈ U i, ∃ y ∈ U j, dist x y = dmax U i j :=
      fun i j ↦ exists_dmax_attained U (hU i) (hU j)
    let uStar : V → V → M := fun i j ↦
      if ord i ≤ ord j then (hpair i j).choose else (hpair j i).choose_spec.2.choose
    have huStar_mem : ∀ i j, uStar i j ∈ U i := by
      intro i j
      dsimp [uStar]
      split_ifs
      · exact (hpair i j).choose_spec.1
      · exact (hpair j i).choose_spec.2.choose_spec.1
    have huStar_dist : ∀ i j, i ≠ j → dist (uStar i j) (uStar j i) = dmax U i j := by
      intro i j hij
      have hne : ord i ≠ ord j := ord.injective.ne hij
      dsimp [uStar]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ord i ≤ ord j := hlt.le
        have hnot : ¬ ord j ≤ ord i := not_le.mpr hlt
        simp only [hle, ↓reduceIte, hnot]
        exact (hpair i j).choose_spec.2.choose_spec.2
      · have hle : ord j ≤ ord i := hgt.le
        have hnot : ¬ ord i ≤ ord j := not_le.mpr hgt
        simp only [hle, ↓reduceIte, hnot]
        rw [dist_comm, (hpair j i).choose_spec.2.choose_spec.2, dmax_comm]
    -- Nonempty choice finset per vertex: `neighborFinset v` when non-isolated, `{v}` otherwise.
    let Schoice (v : V) : Finset V :=
      if (G.neighborFinset v).Nonempty then G.neighborFinset v else {v}
    have hSchoice_ne : ∀ v, (Schoice v).Nonempty := fun v ↦ by
      dsimp [Schoice]
      split_ifs with hv
      · exact hv
      · exact Finset.singleton_nonempty v
    let Ω := ∀ v : V, {w : V // w ∈ Schoice v}
    have _hΩne : Nonempty Ω := ⟨fun v ↦ ⟨(hSchoice_ne v).choose, (hSchoice_ne v).choose_spec⟩⟩
    let f : Ω → V → M := fun ω v ↦ uStar v (ω v).1
    have hf : ∀ ω, IsRealization U (f ω) :=
      fun ω ↦ (isRealization_iff _ _).mpr fun v ↦ huStar_mem v (ω v).1
    have havg := avg_graphCost_le_robustCost f hf G
    have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_ub : ∑ ω : Ω, graphCost (f ω) G ≤ (Fintype.card Ω : ℝ) * robustCost U G := by
      linarith [(div_le_iff₀ hΩpos).mp havg]
    have hΔposR : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr hΔpos
    -- Lower bound each edge's expected distance by `dmax U i j / Δ(G)`.
    have hedge_lb : ∀ e ∈ G.edgeFinset,
        (Fintype.card Ω : ℝ) * Sym2.lift ⟨dmax U, dmax_comm U⟩ e ≤
          (G.maxDegree : ℝ) * ∑ ω : Ω, sym2Weight dist dist_comm (f ω) e := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        have hadj : G.Adj i j := SimpleGraph.mem_edgeFinset.mp he
        have hij : i ≠ j := G.ne_of_adj hadj
        have hNi : (G.neighborFinset i).Nonempty :=
          ⟨j, (SimpleGraph.mem_neighborFinset G i j).mpr hadj⟩
        have hNj : (G.neighborFinset j).Nonempty :=
          ⟨i, (SimpleGraph.mem_neighborFinset G j i).mpr hadj.symm⟩
        have hSi : Schoice i = G.neighborFinset i := by
          dsimp only [Schoice]; exact ite_eq_left hNi
        have hSj : Schoice j = G.neighborFinset j := by
          dsimp only [Schoice]; exact ite_eq_left hNj
        have hdi_pos : (0 : ℝ) < G.degree i := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr hNi)
        have hdj_pos : (0 : ℝ) < G.degree j := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr hNj)
        have hpi := sum_pi_pair_avg (fun v ↦ {w : V // w ∈ Schoice v}) hij
          (fun a b ↦ dist (uStar i a.1) (uStar j b.1))
        have hci : Fintype.card {w : V // w ∈ Schoice i} = G.degree i := by
          rw [Fintype.card_coe, hSi, SimpleGraph.card_neighborFinset_eq_degree]
        have hcj : Fintype.card {w : V // w ∈ Schoice j} = G.degree j := by
          rw [Fintype.card_coe, hSj, SimpleGraph.card_neighborFinset_eq_degree]
        have hdouble_eq :
            ∑ a : {w : V // w ∈ Schoice i}, ∑ b : {w : V // w ∈ Schoice j},
                dist (uStar i a.1) (uStar j b.1) =
              ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                dist (uStar i ℓ₁) (uStar j ℓ₂) := by
          have h1 : ∀ a : {w : V // w ∈ Schoice i},
              ∑ b : {w : V // w ∈ Schoice j}, dist (uStar i a.1) (uStar j b.1) =
                ∑ ℓ₂ ∈ G.neighborFinset j, dist (uStar i a.1) (uStar j ℓ₂) := fun a ↦ by
            rw [Finset.sum_coe_sort (Schoice j) (fun ℓ₂ ↦ dist (uStar i a.1) (uStar j ℓ₂)), hSj]
          simp_rw [h1]
          rw [Finset.sum_coe_sort (Schoice i)
            (fun ℓ₁ ↦ ∑ ℓ₂ ∈ G.neighborFinset j, dist (uStar i ℓ₁) (uStar j ℓ₂)), hSi]
        have hdouble_lb :
            (G.degree i : ℝ) * (G.degree j : ℝ) * dmax U i j ≤
              (G.maxDegree : ℝ) *
                ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                  dist (uStar i ℓ₁) (uStar j ℓ₂) := by
          rcases le_total (G.degree j) (G.degree i) with hle | hle
          · have hnb := neighbor_double_sum_ge G uStar hadj hle
            rw [huStar_dist i j hij] at hnb
            have hdi_le : (G.degree i : ℝ) ≤ G.maxDegree :=
              Nat.cast_le.mpr (G.degree_le_maxDegree i)
            calc (G.degree i : ℝ) * (G.degree j : ℝ) * dmax U i j
                = (G.degree i : ℝ) * ((G.degree j : ℝ) * dmax U i j) := by ring
              _ ≤ (G.maxDegree : ℝ) * ((G.degree j : ℝ) * dmax U i j) :=
                  mul_le_mul_of_nonneg_right hdi_le (mul_nonneg hdj_pos.le (dmax_nonneg U i j))
              _ ≤ (G.maxDegree : ℝ) *
                    ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                      dist (uStar i ℓ₁) (uStar j ℓ₂) :=
                  mul_le_mul_of_nonneg_left hnb hΔposR.le
          · have hnb := neighbor_double_sum_ge G uStar hadj.symm hle
            rw [huStar_dist j i hij.symm, dmax_comm] at hnb
            have hsym_sum :
                ∑ ℓ₁ ∈ G.neighborFinset j, ∑ ℓ₂ ∈ G.neighborFinset i,
                    dist (uStar j ℓ₁) (uStar i ℓ₂) =
                  ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                    dist (uStar i ℓ₁) (uStar j ℓ₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
              exact dist_comm _ _
            rw [hsym_sum] at hnb
            have hdj_le : (G.degree j : ℝ) ≤ G.maxDegree :=
              Nat.cast_le.mpr (G.degree_le_maxDegree j)
            calc (G.degree i : ℝ) * (G.degree j : ℝ) * dmax U i j
                = (G.degree j : ℝ) * ((G.degree i : ℝ) * dmax U i j) := by ring
              _ ≤ (G.maxDegree : ℝ) * ((G.degree i : ℝ) * dmax U i j) :=
                  mul_le_mul_of_nonneg_right hdj_le (mul_nonneg hdi_pos.le (dmax_nonneg U i j))
              _ ≤ (G.maxDegree : ℝ) *
                    ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                      dist (uStar i ℓ₁) (uStar j ℓ₂) :=
                  mul_le_mul_of_nonneg_left hnb hΔposR.le
        rw [hci, hcj, hdouble_eq] at hpi
        simp only [Sym2.lift_mk, sym2Weight_mk]
        have hdprod : (0 : ℝ) < (G.degree i : ℝ) * (G.degree j : ℝ) := mul_pos hdi_pos hdj_pos
        refine le_of_mul_le_mul_left ?_ hdprod
        calc (G.degree i : ℝ) * (G.degree j : ℝ) *
              ((Fintype.card Ω : ℝ) * dmax U i j)
            = (Fintype.card Ω : ℝ) *
                ((G.degree i : ℝ) * (G.degree j : ℝ) * dmax U i j) := by ring
          _ ≤ (Fintype.card Ω : ℝ) *
                ((G.maxDegree : ℝ) *
                  ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                    dist (uStar i ℓ₁) (uStar j ℓ₂)) :=
              mul_le_mul_of_nonneg_left hdouble_lb hΩpos.le
          _ = (G.maxDegree : ℝ) *
                ((Fintype.card Ω : ℝ) *
                  ∑ ℓ₁ ∈ G.neighborFinset i, ∑ ℓ₂ ∈ G.neighborFinset j,
                    dist (uStar i ℓ₁) (uStar j ℓ₂)) := by ring
          _ = (G.maxDegree : ℝ) *
                ((G.degree i : ℝ) * (G.degree j : ℝ) *
                  ∑ ω : Ω, dist (f ω i) (f ω j)) := by rw [← hpi]
          _ = (G.degree i : ℝ) * (G.degree j : ℝ) *
                ((G.maxDegree : ℝ) * ∑ ω : Ω, dist (f ω i) (f ω j)) := by ring
    have htotal : (Fintype.card Ω : ℝ) * costMax U G ≤
        (Fintype.card Ω : ℝ) * ((G.maxDegree : ℝ) * robustCost U G) := by
      calc (Fintype.card Ω : ℝ) * costMax U G
          = ∑ e ∈ G.edgeFinset,
              (Fintype.card Ω : ℝ) * Sym2.lift ⟨dmax U, dmax_comm U⟩ e := by
            rw [costMax_eq_sum, Finset.mul_sum]
        _ ≤ ∑ e ∈ G.edgeFinset,
              (G.maxDegree : ℝ) * ∑ ω : Ω, sym2Weight dist dist_comm (f ω) e :=
            Finset.sum_le_sum hedge_lb
        _ = (G.maxDegree : ℝ) * ∑ ω : Ω, graphCost (f ω) G := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [graphCost_eq_sum]
        _ ≤ (G.maxDegree : ℝ) * ((Fintype.card Ω : ℝ) * robustCost U G) :=
            mul_le_mul_of_nonneg_left hsum_ub hΔposR.le
        _ = (Fintype.card Ω : ℝ) * ((G.maxDegree : ℝ) * robustCost U G) := by ring
    exact le_of_mul_le_mul_left htotal hΩpos
  · have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      exact hE ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    subst hbot
    simp

/-- **Corollary 3 (`cor:ratio_paths_cycles`, `main.tex:731-733`)**: Any graph with maximum degree at
most `2` (in particular, any path or cycle) satisfies `c^{max}(G) ≤ 2 c(G)`. -/
theorem cor_ratio_paths_cycles [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ v, (U v).Nonempty) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) :
    costMax U G ≤ 2 * robustCost U G := by
  have hmax : G.maxDegree ≤ 2 := G.maxDegree_le_of_forall_degree_le 2 hdeg
  exact (prop_max_degree hU G).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hmax) (robustCost_nonneg U G))

/-- Specialization of Corollary 3 to `SimpleGraph.pathGraph n`. -/
theorem cor_ratio_pathGraph [PseudoMetricSpace M] {n : ℕ} {U : Fin n → Finset M}
    (hU : ∀ v, (U v).Nonempty) :
    costMax U (SimpleGraph.pathGraph n) ≤ 2 * robustCost U (SimpleGraph.pathGraph n) := by
  classical
  refine cor_ratio_paths_cycles hU (SimpleGraph.pathGraph n) fun v ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_pathGraph]
  have hle := Finset.card_union_le
    (if h : 0 < (v : ℕ) then ({⟨(v : ℕ) - 1, by omega⟩} : Finset (Fin n)) else ∅)
    (if h : (v : ℕ) + 1 < n then ({⟨(v : ℕ) + 1, h⟩} : Finset (Fin n)) else ∅)
  refine hle.trans ?_
  split_ifs <;> simp

/-- Specialization of Corollary 3 to `SimpleGraph.cycleGraph n`. -/
theorem cor_ratio_cycleGraph [PseudoMetricSpace M] {n : ℕ} {U : Fin n → Finset M}
    (hU : ∀ v, (U v).Nonempty) :
    costMax U (SimpleGraph.cycleGraph n) ≤ 2 * robustCost U (SimpleGraph.cycleGraph n) := by
  classical
  refine cor_ratio_paths_cycles hU (SimpleGraph.cycleGraph n) fun v ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have _hnz : NeZero n := v.neZero
  have hsub : (SimpleGraph.cycleGraph n).neighborFinset v ⊆ {v - 1, v + 1} := by
    intro w hw
    have hadj : (SimpleGraph.cycleGraph n).Adj v w :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · simp [h]
    · have : w = v - 1 := by rw [h]; abel
      simp [this]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem edgeFinset_pathGraph (n : ℕ) [Fintype (SimpleGraph.pathGraph n).edgeSet] :
    (SimpleGraph.pathGraph n).edgeFinset =
      (Finset.univ : Finset (Fin (n - 1))).image
        (fun i : Fin (n - 1) ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨a.1, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨b.1, by omega⟩, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> omega

private theorem sum_pathGraph_edges {n : ℕ} (f : Sym2 (Fin n) → ℝ)
    [Fintype (SimpleGraph.pathGraph n).edgeSet] :
    ∑ e ∈ (SimpleGraph.pathGraph n).edgeFinset, f e =
      ∑ i : Fin (n - 1), f s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
  rw [edgeFinset_pathGraph, Finset.sum_image]
  intro i _ j _ hij
  simp only [Sym2.eq_iff, Fin.ext_iff] at hij
  ext; omega

/-- **Proposition 3 (`prop:tight-paths`, `main.tex:736-744`)**: For every path graph on `n ≥ 3`
vertices, there exists a finite nonempty uncertainty set `U : Fin n → Finset ℝ` with
`c(G) = 1 > 0` and `c^{max}(G) = 2 = 2 c(G)`. -/
theorem prop_tight_paths {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Fin n → Finset ℝ, (∀ v, (U v).Nonempty) ∧
      robustCost U (SimpleGraph.pathGraph n) = 1 ∧
      costMax U (SimpleGraph.pathGraph n) = 2 ∧
      costMax U (SimpleGraph.pathGraph n) = 2 * robustCost U (SimpleGraph.pathGraph n) := by
  classical
  let U : Fin n → Finset ℝ := fun v ↦
    if v.1 = 0 then {0} else if v.1 = 1 then {0, 1} else {1}
  have hU : ∀ v, (U v).Nonempty := fun v ↦ by
    dsimp [U]; split_ifs <;> simp
  have hdmax : ∀ i : Fin (n - 1),
      dmax U ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = if i.1 = 0 ∨ i.1 = 1 then 1 else 0 := by
    intro i
    by_cases h0 : i.1 = 0
    · rw [ite_eq_left (Or.inl h0)]
      apply le_antisymm
      · rw [dmax_le_iff (hU _) (hU _)]
        intro x hx y hy
        have hx' : x = 0 := by simpa [U, h0] using hx
        have hy' : y = 0 ∨ y = 1 := by simpa [U, h0] using hy
        rcases hy' with rfl | rfl <;> norm_num [hx', Real.dist_eq]
      · have h0m : (0 : ℝ) ∈ U ⟨i.1, by omega⟩ := by simp [U, h0]
        have h1m : (1 : ℝ) ∈ U ⟨i.1 + 1, by omega⟩ := by simp [U, h0]
        calc (1 : ℝ) = dist (0 : ℝ) 1 := by norm_num [Real.dist_eq]
          _ ≤ dmax U ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := dist_le_dmax h0m h1m
    · by_cases h1 : i.1 = 1
      · rw [ite_eq_left (Or.inr h1)]
        apply le_antisymm
        · rw [dmax_le_iff (hU _) (hU _)]
          intro x hx y hy
          have hx' : x = 0 ∨ x = 1 := by simpa [U, h1] using hx
          have hy' : y = 1 := by simpa [U, h1] using hy
          rcases hx' with rfl | rfl <;> norm_num [hy', Real.dist_eq]
        · have h0m : (0 : ℝ) ∈ U ⟨i.1, by omega⟩ := by simp [U, h1]
          have h1m : (1 : ℝ) ∈ U ⟨i.1 + 1, by omega⟩ := by simp [U, h1]
          calc (1 : ℝ) = dist (0 : ℝ) 1 := by norm_num [Real.dist_eq]
            _ ≤ dmax U ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := dist_le_dmax h0m h1m
      · rw [ite_eq_right (by tauto)]
        apply le_antisymm _ (dmax_nonneg U _ _)
        rw [dmax_le_iff (hU _) (hU _)]
        intro x hx y hy
        have hx' : x = 1 := by simpa [U, h0, h1] using hx
        have hy' : y = 1 := by
          have hne0 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
          have hne1 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 1 := by dsimp; omega
          simpa [U, h0, hne0, hne1] using hy
        simp [hx', hy']
  have hcostMax : costMax U (SimpleGraph.pathGraph n) = 2 := by
    rw [costMax_eq_sum, sum_pathGraph_edges]
    simp_rw [Sym2.lift_mk, hdmax]
    have hfilt : (Finset.univ : Finset (Fin (n - 1))).filter (fun i ↦ i.1 = 0 ∨ i.1 = 1) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt,
      Finset.sum_pair (by simp [Fin.ext_iff])]
    norm_num
  have hcost_u : ∀ u, IsRealization U u → graphCost u (SimpleGraph.pathGraph n) = 1 := by
    intro u hu
    have hu' := (isRealization_iff U u).mp hu
    have hu0 : u ⟨0, by omega⟩ = 0 := by simpa [U] using hu' ⟨0, by omega⟩
    have hu1 : u ⟨1, by omega⟩ = 0 ∨ u ⟨1, by omega⟩ = 1 := by simpa [U] using hu' ⟨1, by omega⟩
    have hu_ge : ∀ v : Fin n, 2 ≤ v.1 → u v = 1 := fun v hv ↦ by
      have hne0 : v.1 ≠ 0 := by omega
      have hne1 : v.1 ≠ 1 := by omega
      simpa [U, hne0, hne1] using hu' v
    rw [graphCost_eq_sum, sum_pathGraph_edges]
    simp_rw [sym2Weight_mk]
    have hsplit : ∀ i : Fin (n - 1),
        dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) =
          if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
          else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
          else 0 := by
      intro i
      by_cases h0 : i.1 = 0
      · rw [ite_eq_left h0]
        have hi0 : (⟨i.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext h0
        have hi1 : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0, hi1, hu0]
      · by_cases h1 : i.1 = 1
        · rw [ite_eq_right h0, ite_eq_left h1]
          have hi1 : (⟨i.1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext h1
          have h2 : u ⟨i.1 + 1, by omega⟩ = 1 := hu_ge ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
          rw [hi1, h2]
        · rw [ite_eq_right h0, ite_eq_right h1]
          have hge1 : 2 ≤ (⟨i.1, by omega⟩ : Fin n).1 := by dsimp; omega
          have hge2 : 2 ≤ (⟨i.1 + 1, by omega⟩ : Fin n).1 := by dsimp; omega
          rw [hu_ge ⟨i.1, by omega⟩ hge1, hu_ge ⟨i.1 + 1, by omega⟩ hge2, dist_self]
    simp_rw [hsplit]
    let i0 : Fin (n - 1) := ⟨0, by omega⟩
    let i1 : Fin (n - 1) := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsub :
        ∑ i : Fin (n - 1),
          (if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
           else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
           else 0) =
        ∑ i ∈ ({i0, i1} : Finset (Fin (n - 1))),
          (if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
           else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
           else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
      simp [h0, h1]
    rw [hsub, Finset.sum_pair hne01]
    simp only [i0, i1, ↓reduceIte, one_ne_zero]
    rcases hu1 with h | h <;> norm_num [h, Real.dist_eq]
  have hrobust : robustCost U (SimpleGraph.pathGraph n) = 1 := by
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu
      exact (hcost_u u hu).le
    · obtain ⟨u, hu, hEq⟩ := exists_robustCost_attained hU (SimpleGraph.pathGraph n)
      rw [← hEq, hcost_u u hu]
  exact ⟨U, hU, hrobust, hcostMax, by linarith⟩

private theorem edgeFinset_cycleGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    [Fintype (SimpleGraph.cycleGraph n).edgeSet] :
    (SimpleGraph.cycleGraph n).edgeFinset =
      (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ s(i, i + 1)) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Sym2.eq_iff]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact ⟨a, Or.inl ⟨rfl, h.symm⟩⟩
      · exact ⟨b, Or.inr ⟨rfl, h.symm⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact TauCeti.cycleGraph_adj_add_one hn i
      · exact (TauCeti.cycleGraph_adj_add_one hn i).symm

private theorem sum_cycleGraph_edges {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Sym2 (Fin n) → ℝ)
    [Fintype (SimpleGraph.cycleGraph n).edgeSet] :
    ∑ e ∈ (SimpleGraph.cycleGraph n).edgeFinset, f e = ∑ i : Fin n, f s(i, i + 1) := by
  rw [edgeFinset_cycleGraph hn, Finset.sum_image]
  intro i _ j _ hij
  simp only [Sym2.eq_iff] at hij
  rcases hij with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h2' : j + (1 + 1) = j := by
      calc j + (1 + 1) = (j + 1) + 1 := (add_assoc _ _ _).symm
        _ = i + 1 := by rw [← h1]
        _ = j := h2
    have htwo : ((1 + 1 : Fin n) : ℕ) = 0 := by
      have : (1 + 1 : Fin n) = 0 := add_left_cancel (a := j) (by simpa using h2')
      simp [this]
    have hval : ((1 + 1 : Fin n) : ℕ) = 2 := by
      simp only [Fin.val_add, Fin.val_one']
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
    omega

/-- **Proposition 4 (`prop:tight-cycles`, `main.tex:745-753`)**: For every cycle graph on `n ≥ 4`
vertices, there exists a finite nonempty uncertainty set `U : Fin n → Finset ℝ` with
`c(G) = 2 > 0` and `c^{max}(G) = 4 = 2 c(G)`. -/
theorem prop_tight_cycles {n : ℕ} (hn : 4 ≤ n) :
    ∃ U : Fin n → Finset ℝ, (∀ v, (U v).Nonempty) ∧
      robustCost U (SimpleGraph.cycleGraph n) = 2 ∧
      costMax U (SimpleGraph.cycleGraph n) = 4 ∧
      costMax U (SimpleGraph.cycleGraph n) = 2 * robustCost U (SimpleGraph.cycleGraph n) := by
  classical
  have _hnz : NeZero n := ⟨by omega⟩
  let U : Fin n → Finset ℝ := fun v ↦
    if v.1 = 1 ∨ v.1 = 3 then {0, 1} else if v.1 = 2 then {1} else {0}
  have hU : ∀ v, (U v).Nonempty := fun v ↦ by
    dsimp [U]; split_ifs <;> simp
  have hsucc : ∀ i : Fin n, (i + 1 : Fin n).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
    intro i
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self]
  have hdmax : ∀ i : Fin n, dmax U i (i + 1) = if i.1 < 4 then 1 else 0 := by
    intro i
    have hsi := hsucc i
    by_cases hi0 : i.1 = 0
    · have hsi1 : (i + 1 : Fin n).1 = 1 := by rw [hsi, ite_eq_left (by omega)]; omega
      have hlt : i.1 < 4 := by omega
      simp only [hlt, ↓reduceIte]
      apply le_antisymm
      · rw [dmax_le_iff (hU _) (hU _)]
        intro x hx y hy
        have hx' : x = 0 := by simpa [U, hi0] using hx
        have hy' : y = 0 ∨ y = 1 := by simpa [U, hsi1] using hy
        rcases hy' with rfl | rfl <;> norm_num [hx', Real.dist_eq]
      · calc (1 : ℝ) = dist (0 : ℝ) 1 := by norm_num [Real.dist_eq]
          _ ≤ dmax U i (i + 1) := dist_le_dmax (by simp [U, hi0]) (by simp [U, hsi1])
    · by_cases hi1 : i.1 = 1
      · have hsi2 : (i + 1 : Fin n).1 = 2 := by rw [hsi, ite_eq_left (by omega)]; omega
        have hlt : i.1 < 4 := by omega
        simp only [hlt, ↓reduceIte]
        apply le_antisymm
        · rw [dmax_le_iff (hU _) (hU _)]
          intro x hx y hy
          have hx' : x = 0 ∨ x = 1 := by simpa [U, hi1] using hx
          have hy' : y = 1 := by simpa [U, hsi2] using hy
          rcases hx' with rfl | rfl <;> norm_num [hy', Real.dist_eq]
        · calc (1 : ℝ) = dist (0 : ℝ) 1 := by norm_num [Real.dist_eq]
            _ ≤ dmax U i (i + 1) := dist_le_dmax (by simp [U, hi1]) (by simp [U, hsi2])
      · by_cases hi2 : i.1 = 2
        · have hsi3 : (i + 1 : Fin n).1 = 3 := by rw [hsi, ite_eq_left (by omega)]; omega
          have hlt : i.1 < 4 := by omega
          simp only [hlt, ↓reduceIte]
          apply le_antisymm
          · rw [dmax_le_iff (hU _) (hU _)]
            intro x hx y hy
            have hx' : x = 1 := by simpa [U, hi2] using hx
            have hy' : y = 0 ∨ y = 1 := by simpa [U, hsi3] using hy
            rcases hy' with rfl | rfl <;> norm_num [hx', Real.dist_eq]
          · calc (1 : ℝ) = dist (1 : ℝ) 0 := by norm_num [Real.dist_eq]
              _ ≤ dmax U i (i + 1) := dist_le_dmax (by simp [U, hi2]) (by simp [U, hsi3])
        · by_cases hi3 : i.1 = 3
          · have hsi4 : (i + 1 : Fin n).1 ≠ 1 ∧ (i + 1 : Fin n).1 ≠ 2 ∧ (i + 1 : Fin n).1 ≠ 3 := by
              rw [hsi]; split_ifs <;> omega
            have hlt : i.1 < 4 := by omega
            simp only [hlt, ↓reduceIte]
            apply le_antisymm
            · rw [dmax_le_iff (hU _) (hU _)]
              intro x hx y hy
              have hx' : x = 0 ∨ x = 1 := by simpa [U, hi3] using hx
              have hy' : y = 0 := by simpa [U, hsi4.1, hsi4.2.1, hsi4.2.2] using hy
              rcases hx' with rfl | rfl <;> norm_num [hy', Real.dist_eq]
            · calc (1 : ℝ) = dist (1 : ℝ) 0 := by norm_num [Real.dist_eq]
                _ ≤ dmax U i (i + 1) :=
                    dist_le_dmax (by simp [U, hi3]) (by simp [U, hsi4.1, hsi4.2.1, hsi4.2.2])
          · have hge : ¬ i.1 < 4 := by omega
            have hsi_other :
                (i + 1 : Fin n).1 ≠ 1 ∧ (i + 1 : Fin n).1 ≠ 2 ∧ (i + 1 : Fin n).1 ≠ 3 := by
              rw [hsi]; split_ifs <;> omega
            simp only [hge, ↓reduceIte]
            apply le_antisymm _ (dmax_nonneg U _ _)
            rw [dmax_le_iff (hU _) (hU _)]
            intro x hx y hy
            have hx' : x = 0 := by simpa [U, hi1, hi2, hi3] using hx
            have hy' : y = 0 := by simpa [U, hsi_other.1, hsi_other.2.1, hsi_other.2.2] using hy
            simp [hx', hy']
  have hcostMax : costMax U (SimpleGraph.cycleGraph n) = 4 := by
    rw [costMax_eq_sum, sum_cycleGraph_edges (by omega)]
    simp_rw [Sym2.lift_mk, hdmax]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i ↦ i.1 < 4) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    norm_num
  have hcost_u : ∀ u, IsRealization U u → graphCost u (SimpleGraph.cycleGraph n) = 2 := by
    intro u hu
    have hu' := (isRealization_iff U u).mp hu
    have hu1 : u ⟨1, by omega⟩ = 0 ∨ u ⟨1, by omega⟩ = 1 := by simpa [U] using hu' ⟨1, by omega⟩
    have hu2 : u ⟨2, by omega⟩ = 1 := by simpa [U] using hu' ⟨2, by omega⟩
    have hu3 : u ⟨3, by omega⟩ = 0 ∨ u ⟨3, by omega⟩ = 1 := by simpa [U] using hu' ⟨3, by omega⟩
    have hu_other : ∀ v : Fin n, v.1 ≠ 1 → v.1 ≠ 2 → v.1 ≠ 3 → u v = 0 := fun v h1 h2 h3 ↦ by
      simpa [U, h1, h2, h3] using hu' v
    rw [graphCost_eq_sum, sum_cycleGraph_edges (by omega)]
    simp_rw [sym2Weight_mk]
    have hval : ∀ i : Fin n,
        dist (u i) (u (i + 1)) =
          if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
          else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
          else if i.1 = 2 then dist (1 : ℝ) (u ⟨3, by omega⟩)
          else if i.1 = 3 then dist (u ⟨3, by omega⟩) 0
          else 0 := by
      intro i
      have hsi := hsucc i
      by_cases hi0 : i.1 = 0
      · have h1 : i + 1 = ⟨1, by omega⟩ := by
          apply Fin.ext; rw [hsi, ite_eq_left (by omega)]; dsimp; omega
        rw [ite_eq_left hi0, h1, hu_other i (by omega) (by omega) (by omega)]
      · by_cases hi1 : i.1 = 1
        · have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
          have h2 : i + 1 = ⟨2, by omega⟩ := by
            apply Fin.ext; rw [hsi, ite_eq_left (by omega)]; dsimp; omega
          rw [ite_eq_right hi0, ite_eq_left hi1, h2, h1, hu2]
        · by_cases hi2 : i.1 = 2
          · have h2 : i = ⟨2, by omega⟩ := Fin.ext hi2
            have h3 : i + 1 = ⟨3, by omega⟩ := by
              apply Fin.ext; rw [hsi, ite_eq_left (by omega)]; dsimp; omega
            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi2, h3, h2, hu2]
          · by_cases hi3 : i.1 = 3
            · have h3 : i = ⟨3, by omega⟩ := Fin.ext hi3
              have h4 : u (i + 1) = 0 := hu_other (i + 1)
                (by rw [hsi]; split_ifs <;> omega) (by rw [hsi]; split_ifs <;> omega)
                (by rw [hsi]; split_ifs <;> omega)
              rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2, ite_eq_left hi3, h4, h3]
            · rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hi2, ite_eq_right hi3]
              have hu_i : u i = 0 := hu_other i hi1 hi2 hi3
              have hu_si : u (i + 1) = 0 := hu_other (i + 1)
                (by rw [hsi]; split_ifs <;> omega) (by rw [hsi]; split_ifs <;> omega)
                (by rw [hsi]; split_ifs <;> omega)
              rw [hu_i, hu_si, dist_self]
    simp_rw [hval]
    have hsub :
        ∑ i : Fin n,
          (if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
           else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
           else if i.1 = 2 then dist (1 : ℝ) (u ⟨3, by omega⟩)
           else if i.1 = 3 then dist (u ⟨3, by omega⟩) 0
           else 0) =
        ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)),
          (if i.1 = 0 then dist (0 : ℝ) (u ⟨1, by omega⟩)
           else if i.1 = 1 then dist (u ⟨1, by omega⟩) 1
           else if i.1 = 2 then dist (1 : ℝ) (u ⟨3, by omega⟩)
           else if i.1 = 3 then dist (u ⟨3, by omega⟩) 0
           else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hi
      simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff]
    rcases hu1 with h1 | h1 <;> rcases hu3 with h3 | h3 <;> norm_num [h1, h3, Real.dist_eq]
  have hrobust : robustCost U (SimpleGraph.cycleGraph n) = 2 := by
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu
      exact (hcost_u u hu).le
    · obtain ⟨u, hu, hEq⟩ := exists_robustCost_attained hU (SimpleGraph.cycleGraph n)
      rw [← hEq, hcost_u u hu]
  exact ⟨U, hU, hrobust, hcostMax, by linarith⟩

/-- **Remark 1, upper bound (`main.tex:757-765`)**: For the 3-cycle `cycleGraph 3`,
`c^{max}(G) ≤ (3 / 2) * c(G)` in any pseudometric space. -/
theorem remark_three_cycle_bound [PseudoMetricSpace M] {U : Fin 3 → Finset M}
    (hU : ∀ v, (U v).Nonempty) :
    costMax U (SimpleGraph.cycleGraph 3) ≤
      (3 / 2 : ℝ) * robustCost U (SimpleGraph.cycleGraph 3) := by
  classical
  have hsum_c : ∀ u : Fin 3 → M,
      graphCost u (SimpleGraph.cycleGraph 3) =
        dist (u 0) (u 1) + dist (u 1) (u 2) + dist (u 2) (u 0) := by
    intro u
    rw [graphCost_eq_sum, sum_cycleGraph_edges (by decide : 3 ≤ 3), Fin.sum_univ_three]
    simp only [sym2Weight_mk, Fin.isValue, Fin.reduceAdd]
  have hsum_m : costMax U (SimpleGraph.cycleGraph 3) =
      dmax U 0 1 + dmax U 1 2 + dmax U 2 0 := by
    rw [costMax_eq_sum, sum_cycleGraph_edges (by decide : 3 ≤ 3), Fin.sum_univ_three]
    simp only [Sym2.lift_mk, Fin.isValue, Fin.reduceAdd]
  have hge_edge : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      2 * dmax U a b ≤ robustCost U (SimpleGraph.cycleGraph 3) := by
    intro a b c hab hac hbc
    obtain ⟨xa, hxa, xb, hxb, hEq⟩ := exists_dmax_attained U (hU a) (hU b)
    obtain ⟨xc, hxc⟩ := hU c
    let u : Fin 3 → M := fun v ↦ if v = a then xa else if v = b then xb else xc
    have hu : IsRealization U u := (isRealization_iff _ _).mpr fun v ↦ by
      dsimp [u]
      split_ifs with hva hvb
      · subst hva; exact hxa
      · subst hvb; exact hxb
      · have hvc : v = c := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases v <;> simp_all
        subst hvc; exact hxc
    have hle := graphCost_le_robustCost hu (SimpleGraph.cycleGraph 3)
    rw [hsum_c] at hle
    have htri : 2 * dist (u a) (u b) ≤
        dist (u 0) (u 1) + dist (u 1) (u 2) + dist (u 2) (u 0) := by
      have ht := dist_triangle (u a) (u c) (u b)
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals
        first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ht ⊢
           linarith [dist_comm (u 0) (u 1), dist_comm (u 1) (u 2), dist_comm (u 2) (u 0)])
    have hua : u a = xa := by simp [u]
    have hub : u b = xb := by simp [u, hab.symm]
    rw [hua, hub, hEq] at htri
    linarith
  have h01 := hge_edge 0 1 2 (by decide) (by decide) (by decide)
  have h12 := hge_edge 1 2 0 (by decide) (by decide) (by decide)
  have h20 := hge_edge 2 0 1 (by decide) (by decide) (by decide)
  rw [hsum_m]
  linarith

/-- **Remark 1, tightness (`main.tex:766-769`)**: On the 3-cycle with `U_0 = {0}`, `U_1 = {0, 1}`,
`U_2 = {1}`, we have `c(G) = 2` and `c^{max}(G) = 3 = (3 / 2) * c(G)`. -/
theorem remark_three_cycle_tight :
    ∃ U : Fin 3 → Finset ℝ, (∀ v, (U v).Nonempty) ∧
      robustCost U (SimpleGraph.cycleGraph 3) = 2 ∧
      costMax U (SimpleGraph.cycleGraph 3) = 3 ∧
      costMax U (SimpleGraph.cycleGraph 3) =
        (3 / 2 : ℝ) * robustCost U (SimpleGraph.cycleGraph 3) := by
  classical
  let U : Fin 3 → Finset ℝ := fun v ↦
    if v.1 = 0 then {0} else if v.1 = 1 then {0, 1} else {1}
  have hU : ∀ v, (U v).Nonempty := fun v ↦ by dsimp [U]; split_ifs <;> simp
  have hd01 : dmax U 0 1 = 1 := by
    apply le_antisymm
    · rw [dmax_le_iff (hU 0) (hU 1)]
      intro x hx y hy
      have hx' : x = 0 := by simpa [U] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [U] using hy
      rcases hy' with rfl | rfl <;> norm_num [hx', Real.dist_eq]
    · exact (by norm_num [Real.dist_eq] : (1 : ℝ) = dist (0 : ℝ) 1).trans_le
        (dist_le_dmax (by simp [U]) (by simp [U]))
  have hd12 : dmax U 1 2 = 1 := by
    apply le_antisymm
    · rw [dmax_le_iff (hU 1) (hU 2)]
      intro x hx y hy
      have hx' : x = 0 ∨ x = 1 := by simpa [U] using hx
      have hy' : y = 1 := by simpa [U] using hy
      rcases hx' with rfl | rfl <;> norm_num [hy', Real.dist_eq]
    · exact (by norm_num [Real.dist_eq] : (1 : ℝ) = dist (0 : ℝ) 1).trans_le
        (dist_le_dmax (by simp [U]) (by simp [U]))
  have hd20 : dmax U 2 0 = 1 := by
    apply le_antisymm
    · rw [dmax_le_iff (hU 2) (hU 0)]
      intro x hx y hy
      have hx' : x = 1 := by simpa [U] using hx
      have hy' : y = 0 := by simpa [U] using hy
      norm_num [hx', hy', Real.dist_eq]
    · exact (by norm_num [Real.dist_eq] : (1 : ℝ) = dist (1 : ℝ) 0).trans_le
        (dist_le_dmax (by simp [U]) (by simp [U]))
  have hcostMax : costMax U (SimpleGraph.cycleGraph 3) = 3 := by
    rw [costMax_eq_sum, sum_cycleGraph_edges (by decide : 3 ≤ 3), Fin.sum_univ_three]
    simp only [Sym2.lift_mk, Fin.isValue, Fin.reduceAdd, hd01, hd12, hd20]
    norm_num
  have hcost_u : ∀ u, IsRealization U u → graphCost u (SimpleGraph.cycleGraph 3) = 2 := by
    intro u hu
    have hu' := (isRealization_iff U u).mp hu
    have h0 : u 0 = 0 := by simpa [U] using hu' 0
    have h1 : u 1 = 0 ∨ u 1 = 1 := by simpa [U] using hu' 1
    have h2 : u 2 = 1 := by simpa [U] using hu' 2
    rw [graphCost_eq_sum, sum_cycleGraph_edges (by decide : 3 ≤ 3), Fin.sum_univ_three]
    simp only [sym2Weight_mk, Fin.isValue, Fin.reduceAdd, h0, h2]
    rcases h1 with h1 | h1 <;> norm_num [h1, Real.dist_eq]
  have hrobust : robustCost U (SimpleGraph.cycleGraph 3) = 2 := by
    apply le_antisymm
    · rw [robustCost_le_iff hU]
      intro u hu; exact (hcost_u u hu).le
    · obtain ⟨u, hu, hEq⟩ := exists_robustCost_attained hU (SimpleGraph.cycleGraph 3)
      rw [← hEq, hcost_u u hu]
  exact ⟨U, hU, hrobust, hcostMax, by linarith⟩

end MaxDegreeAndPaths

end Papers.arxiv_2206_08187
