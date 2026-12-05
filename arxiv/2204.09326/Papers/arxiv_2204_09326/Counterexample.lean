module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "On
   generalisations of the Aharoni–Pouzet base exchange theorem", arXiv:2204.09326,
   https://arxiv.org/abs/2204.09326, DOI: https://doi.org/10.1112/blms.12808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2204_09326.CounterexampleGraph

import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Greene's Base-Exchange Counterexample for Infinite Matroids

This module formalizes the impossibility proof and negative theorems of Jankó and Joó
(`arXiv:2204.09326`), showing that Greene's symmetric subset base-exchange theorem fails for the
spanning trees of `greeneGraph`, for its finite-cycle matroid `greeneGraph.cycleMatroid`, and
for abstract countably infinite finitary matroids, together with an uncountable (`#B₀ = κ = ℵ₁`)
finitary-matroid counterexample with disjoint bases and nonempty finite partition blocks refuting
the literal unpermuted single-piece expression in `\label{thm: GreeneMagnanti}`
(`Base_exchange.tex:491`) and showing that `σ = id` cannot in general be chosen for `κ = ℵ₁`.

## Main declarations

* `Papers.arxiv_2204_09326.not_exists_compatible_isSpanningTree`: impossibility of compatible
  edge-disjoint spanning trees `S₀, S₁` of `greeneGraph` with `E(T₀) ∩ E(Sᵢ) = Xᵢ`.
* `Papers.arxiv_2204_09326.greene_base_exchange_fails_graph`: countably infinite simple graph
  counterexample to Greene's spanning-tree partition exchange.
* `Papers.arxiv_2204_09326.greene_base_exchange_fails_cycleMatroid`: cycle-matroid form on
  `greeneGraph.cycleMatroid`.
* `Papers.arxiv_2204_09326.greene_base_exchange_fails_finitary_matroid`: abstract finitary
  matroid form.
* `Papers.arxiv_2204_09326.not_greeneMagnanti_unpermuted_single`: uncountable (`#B₀ = κ = ℵ₁`)
  finitary-matroid counterexample with disjoint bases and nonempty finite partition blocks refuting
  the literal unpermuted `(B₀ \ X i) ∪ Y i` pairing alongside
  `(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j` in `Base_exchange.tex:491–492`.
* `Papers.arxiv_2204_09326.not_greeneMagnanti_id_aleph1`: sharpness of `κ ≤ ℵ₀` for choosing
  `σ = Equiv.refl _` in sequential partition base exchange with nonempty finite pieces.

## Source correspondence

Anchored to `Base_exchange.tex` (`\label{sec: counterex}` and
`\label{thm: GreeneMagnanti}`):

* `\label{thm: Greene fails}`: `greene_base_exchange_fails_graph`,
  `greene_base_exchange_fails_cycleMatroid`, `greene_base_exchange_fails_finitary_matroid`.
* `\label{thm: GreeneMagnanti}` (erratum counterexample to literal `X_i` at line 491 and sharpness
  of `κ ≤ ℵ₀` for `σ = id`): `not_greeneMagnanti_unpermuted_single`,
  `not_greeneMagnanti_id_aleph1`.

## Formalization Notes

See `README.md#formalization-notes` and `not_greeneMagnanti_unpermuted_single` for the omitted `σ`
in `(B₀ \ X_i) ∪ Y_i`
at `Base_exchange.tex:491` (in `\label{thm: Greene fails}`, the cut-set formula on line 358 works
directly).
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

open Function Graph Matroid Set
open scoped Cardinal Graph Matroid Sym2

section Impossibility

private theorem exists_isLink_of_isSpanningTree_cut {S : Graph ℕ (Sym2 ℕ)}
    (hS : S.IsSpanningTree greeneGraph) {U : Set ℕ} {x y : ℕ} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ E(S), ∃ u ∈ U, ∃ v ∉ U, greeneGraph.IsLink e u v := by
  have hxS : x ∈ V(S) := by rw [hS.vertexSet_eq, vertexSet_greeneGraph]; trivial
  have hyS : y ∈ V(S) := by rw [hS.vertexSet_eq, vertexSet_greeneGraph]; trivial
  obtain ⟨e, he⟩ := (hS.isTree.connected.reachable hxS hyS).edgeCut_nonempty hx hy
  obtain ⟨u, v, huv, hu, hv⟩ := mem_edgeCut_iff.mp he
  exact ⟨e, huv.edge_mem, u, hu, v, hv, huv.mono hS.le⟩

private def cutV (n : ℕ) : Set ℕ := {m | m ≤ 2 * n + 2 ∧ (2 * n + 2 - m) % 4 ≤ 1}

private def cutW (n : ℕ) : Set ℕ := {m | m ≤ 2 * n + 3}

private theorem greeneGraph_isLink_cutV {n : ℕ} {e : Sym2 ℕ} {u v : ℕ}
    (hlink : greeneGraph.IsLink e u v) (hu : u ∈ cutV n) (hv : v ∉ cutV n) :
    (∃ k, e = fEdge (2 * k)) ∨ (∃ k ≤ n, e = eEdge k) ∨ e = hEdge (n + 1) := by
  simp only [cutV, Set.mem_ofPred_eq, not_and, not_le] at hu hv
  have he : e ∈ E(greeneGraph) := hlink.edge_mem
  rw [mem_edgeSet_greeneGraph_iff] at he
  rw [greeneGraph_isLink_iff] at hlink
  rcases he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [fEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk_even : k % 2 = 0 := by
        by_cases hlt : k + 1 ≤ 2 * n + 2
        · have hmod := hv hlt
          omega
        · omega
      exact Or.inl ⟨k / 2, by congr 1; omega⟩
    · have hle : k ≤ 2 * n + 2 := by omega
      have hmod := hv hle
      have hk_even : k % 2 = 0 := by omega
      exact Or.inl ⟨k / 2, by congr 1; omega⟩
  · rw [eEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
    · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
  · rw [hEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = n + 1 := by
        by_contra hne
        have hlt : 2 * k + 3 ≤ 2 * n + 2 := by omega
        have hmod := hv hlt
        omega
      exact Or.inr (Or.inr (by subst hk; rfl))
    · have hle : 2 * k ≤ 2 * n + 2 := by omega
      have hmod := hv hle
      omega

private theorem greeneGraph_isLink_cutW {n : ℕ} {e : Sym2 ℕ} {u v : ℕ}
    (hlink : greeneGraph.IsLink e u v) (hu : u ∈ cutW n) (hv : v ∉ cutW n) :
    (∃ k, e = fEdge (2 * k + 1)) ∨ e = hEdge (n + 1) ∨ e = eEdge (n + 1) := by
  simp only [cutW, Set.mem_ofPred_eq, not_le] at hu hv
  have he : e ∈ E(greeneGraph) := hlink.edge_mem
  rw [mem_edgeSet_greeneGraph_iff] at he
  rw [greeneGraph_isLink_iff] at hlink
  rcases he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [fEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = 2 * (n + 1) + 1 := by omega
      exact Or.inl ⟨n + 1, by rw [hk]⟩
    · omega
  · rw [eEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = n + 1 := by omega
      exact Or.inr (Or.inr (by rw [hk]))
    · omega
  · rw [hEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk : k = n + 1 := by omega
      exact Or.inr (Or.inl (by rw [hk]))
    · omega

private theorem greene_forced_edges {S₀ S₁ : Graph ℕ (Sym2 ℕ)}
    (hS0 : S₀.IsSpanningTree greeneGraph) (hS1 : S₁.IsSpanningTree greeneGraph)
    (hdisj : Disjoint E(S₀) E(S₁))
    (hinter0 : E(greeneT0) ∩ E(S₀) = greeneX0)
    (hinter1 : E(greeneT0) ∩ E(S₁) = greeneX1) :
    ∀ n : ℕ, hEdge n ∈ E(S₁) ∧ eEdge n ∈ E(S₀) := by
  have hf0 : ∀ k, fEdge (2 * k) ∈ E(S₀) := fun k ↦ by
    have hm : fEdge (2 * k) ∈ E(greeneT0) ∩ E(S₀) :=
      hinter0.symm ▸ (mem_greeneX0_iff _).mpr ⟨k, rfl⟩
    exact hm.2
  have hf1 : ∀ k, fEdge (2 * k + 1) ∈ E(S₁) := fun k ↦ by
    have hm : fEdge (2 * k + 1) ∈ E(greeneT0) ∩ E(S₁) :=
      hinter1.symm ▸ (mem_greeneX1_iff _).mpr ⟨k, rfl⟩
    exact hm.2
  have hstrong : ∀ n : ℕ, ∀ i ≤ n, hEdge i ∈ E(S₁) ∧ eEdge i ∈ E(S₀) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      have hh0 : hEdge 0 ∈ E(S₁) := by
        obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS1 (U := {0}) (x := 0) (y := 1) rfl (by simp)
        rw [Set.mem_singleton_iff] at hu hv
        subst hu
        have heE : e ∈ E(greeneGraph) := hlink.edge_mem
        rw [mem_edgeSet_greeneGraph_iff] at heE
        rw [greeneGraph_isLink_iff] at hlink
        rcases heE with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [fEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨hk, -⟩ | ⟨hk, -⟩
          · subst hk
            exact False.elim (Set.disjoint_left.mp hdisj (hf0 0) heS1)
          · omega
        · rw [eEdge_def, Sym2.eq_iff] at hlink; omega
        · rw [hEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨hk, -⟩ | ⟨hk, -⟩
          · have hk0 : k = 0 := by omega
            rwa [← hk0]
          · omega
      have he0 : eEdge 0 ∈ E(S₀) := by
        obtain ⟨e, heS0, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS0 (U := {0, 1}) (x := 0) (y := 2)
            (by simp) (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
        have heE : e ∈ E(greeneGraph) := hlink.edge_mem
        rw [mem_edgeSet_greeneGraph_iff] at heE
        rw [greeneGraph_isLink_iff] at hlink
        rcases heE with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [fEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hk1 : k = 1 := by omega
            subst hk1
            exact False.elim (Set.disjoint_right.mp hdisj (hf1 0) heS0)
          · omega
        · rw [eEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hk0 : k = 0 := by omega
            rwa [← hk0]
          · omega
        · rw [hEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hk0 : k = 0 := by omega
            subst hk0
            exact False.elim (Set.disjoint_right.mp hdisj hh0 heS0)
          · omega
      exact ⟨hh0, he0⟩
    | succ n ih =>
      have hh_succ : hEdge (n + 1) ∈ E(S₁) := by
        have hx : 2 * n + 2 ∈ cutV n := by simp [cutV]
        have hy : 2 * n + 5 ∉ cutV n := by simp [cutV]
        obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS1 hx hy
        rcases greeneGraph_isLink_cutV hlink hu hv with
          ⟨k, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
        · exact False.elim (Set.disjoint_left.mp hdisj (hf0 k) heS1)
        · exact False.elim (Set.disjoint_left.mp hdisj (ih k hk).2 heS1)
        · exact heS1
      have he_succ : eEdge (n + 1) ∈ E(S₀) := by
        have hx : 0 ∈ cutW n := by simp [cutW]
        have hy : 2 * n + 4 ∉ cutW n := by simp [cutW]
        obtain ⟨e, heS0, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS0 hx hy
        rcases greeneGraph_isLink_cutW hlink hu hv with
          ⟨k, rfl⟩ | rfl | rfl
        · exact False.elim (Set.disjoint_right.mp hdisj (hf1 k) heS0)
        · exact False.elim (Set.disjoint_right.mp hdisj hh_succ heS0)
        · exact heS0
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact ⟨hh_succ, he_succ⟩
      · exact ih i (Nat.lt_succ_iff.mp hlt)
  exact fun n ↦ hstrong n n le_rfl

/-- No pair of edge-disjoint spanning trees `S₀, S₁` of `greeneGraph` satisfies
`E(greeneT0) ∩ E(Sᵢ) = greeneXᵢ` for both `i = 0, 1`. -/
theorem not_exists_compatible_isSpanningTree :
    ¬ ∃ S₀ S₁ : Graph ℕ (Sym2 ℕ),
      S₀.IsSpanningTree greeneGraph ∧ S₁.IsSpanningTree greeneGraph ∧ Disjoint E(S₀) E(S₁) ∧
        E(greeneT0) ∩ E(S₀) = greeneX0 ∧ E(greeneT0) ∩ E(S₁) = greeneX1 := by
  rintro ⟨S₀, S₁, hS0, hS1, hdisj, hinter0, hinter1⟩
  have hforced := greene_forced_edges hS0 hS1 hdisj hinter0 hinter1
  have hf0 : ∀ k, fEdge (2 * k) ∈ E(S₀) := fun k ↦ by
    have hm : fEdge (2 * k) ∈ E(greeneT0) ∩ E(S₀) :=
      hinter0.symm ▸ (mem_greeneX0_iff _).mpr ⟨k, rfl⟩
    exact hm.2
  let R : Set ℕ := {m | m % 4 = 0 ∨ m % 4 = 3}
  have h0R : (0 : ℕ) ∈ R := Or.inl rfl
  have h1R : (1 : ℕ) ∉ R := by simp [R]
  obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
    exists_isLink_of_isSpanningTree_cut hS1 h0R h1R
  have heE : e ∈ E(greeneGraph) := hlink.edge_mem
  rw [mem_edgeSet_greeneGraph_iff] at heE
  rw [greeneGraph_isLink_iff] at hlink
  rcases heE with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact Set.disjoint_left.mp hdisj (hf0 j) heS1
    · rw [fEdge_def, Sym2.eq_iff] at hlink
      simp only [R, Set.mem_ofPred_eq] at hu hv
      rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · exact Set.disjoint_left.mp hdisj (hforced k).2 heS1
  · rw [hEdge_def, Sym2.eq_iff] at hlink
    simp only [R, Set.mem_ofPred_eq] at hu hv
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **Jankó–Joó / Greene Counterexample (Graph Form)**: there exists a countably infinite simple
graph `G` with edge-disjoint spanning trees `T₀, T₁` and a bipartition `X₀ ∪ X₁ = E(T₀)` for
which no edge-disjoint spanning trees `S₀, S₁` satisfy `E(T₀) ∩ E(Sᵢ) = Xᵢ` for `i = 0, 1`. -/
theorem greene_base_exchange_fails_graph :
    ∃ G : Graph ℕ (Sym2 ℕ),
      G.Simple ∧ V(G).Countable ∧ E(G).Countable ∧ V(G).Infinite ∧
        ∃ T₀ T₁ : Graph ℕ (Sym2 ℕ),
          T₀.IsSpanningTree G ∧ T₁.IsSpanningTree G ∧ Disjoint E(T₀) E(T₁) ∧
            ∃ X₀ X₁ : Set (Sym2 ℕ),
              Disjoint X₀ X₁ ∧ X₀ ∪ X₁ = E(T₀) ∧
                ¬ ∃ S₀ S₁ : Graph ℕ (Sym2 ℕ),
                  S₀.IsSpanningTree G ∧ S₁.IsSpanningTree G ∧ Disjoint E(S₀) E(S₁) ∧
                    E(T₀) ∩ E(S₀) = X₀ ∧ E(T₀) ∩ E(S₁) = X₁ :=
  ⟨greeneGraph, greeneGraph_simple, greeneGraph_countable, greeneGraph_edgeSet_countable,
    greeneGraph_infinite,
    greeneT0, greeneT1, isSpanningTree_greeneT0, isSpanningTree_greeneT1,
    disjoint_edgeSet_greeneT0_greeneT1,
    greeneX0, greeneX1, disjoint_greeneX0_greeneX1, greeneX0_union_greeneX1,
    not_exists_compatible_isSpanningTree⟩

private theorem isBase_greeneT0_cycleMatroid :
    greeneGraph.cycleMatroid.IsBase E(greeneT0) := by
  rw [connected_greeneGraph.cycleMatroid_isBase_iff]
  refine ⟨isSpanningTree_greeneT0.le.edgeSet_mono, ?_⟩
  rw [edgeSet_greeneT0, ← greeneT0_def]
  exact isSpanningTree_greeneT0

private theorem isBase_greeneT1_cycleMatroid :
    greeneGraph.cycleMatroid.IsBase E(greeneT1) := by
  rw [connected_greeneGraph.cycleMatroid_isBase_iff]
  refine ⟨isSpanningTree_greeneT1.le.edgeSet_mono, ?_⟩
  rw [edgeSet_greeneT1, ← greeneT1_def]
  exact isSpanningTree_greeneT1

private theorem not_exists_compatible_cycleMatroid_base :
    ¬ ∃ S₀ S₁ : Set (Sym2 ℕ),
      greeneGraph.cycleMatroid.IsBase S₀ ∧ greeneGraph.cycleMatroid.IsBase S₁ ∧ Disjoint S₀ S₁ ∧
        E(greeneT0) ∩ S₀ = greeneX0 ∧ E(greeneT0) ∩ S₁ = greeneX1 := by
  rintro ⟨S₀, S₁, hS0, hS1, hdisj, hinter0, hinter1⟩
  rw [connected_greeneGraph.cycleMatroid_isBase_iff] at hS0 hS1
  have hE0 : E(greeneGraph.restrict S₀) = S₀ := by
    rw [edgeSet_restrict, Set.inter_eq_right.mpr hS0.1]
  have hE1 : E(greeneGraph.restrict S₁) = S₁ := by
    rw [edgeSet_restrict, Set.inter_eq_right.mpr hS1.1]
  exact not_exists_compatible_isSpanningTree
    ⟨greeneGraph.restrict S₀, greeneGraph.restrict S₁, hS0.2, hS1.2,
      by rwa [hE0, hE1], by rwa [hE0], by rwa [hE1]⟩

/-- **Jankó–Joó / Greene Counterexample (Cycle-Matroid Form)**: on the same countably infinite
simple graph `G`, the finitary cycle matroid `G.cycleMatroid` admits disjoint bases `B₀, B₁` and
a bipartition `X₀ ∪ X₁ = B₀` admitting no disjoint bases `S₀, S₁` with `B₀ ∩ Sᵢ = Xᵢ` for
`i = 0, 1`. -/
theorem greene_base_exchange_fails_cycleMatroid :
    ∃ G : Graph ℕ (Sym2 ℕ),
      G.Simple ∧ V(G).Countable ∧ V(G).Infinite ∧ G.cycleMatroid.Finitary ∧
        ∃ B₀ B₁ : Set (Sym2 ℕ),
          G.cycleMatroid.IsBase B₀ ∧ G.cycleMatroid.IsBase B₁ ∧ Disjoint B₀ B₁ ∧
            ∃ X₀ X₁ : Set (Sym2 ℕ),
              Disjoint X₀ X₁ ∧ X₀ ∪ X₁ = B₀ ∧
                ¬ ∃ S₀ S₁ : Set (Sym2 ℕ),
                  G.cycleMatroid.IsBase S₀ ∧ G.cycleMatroid.IsBase S₁ ∧ Disjoint S₀ S₁ ∧
                    B₀ ∩ S₀ = X₀ ∧ B₀ ∩ S₁ = X₁ :=
  ⟨greeneGraph, greeneGraph_simple, greeneGraph_countable, greeneGraph_infinite,
    inferInstance, E(greeneT0), E(greeneT1), isBase_greeneT0_cycleMatroid,
    isBase_greeneT1_cycleMatroid, disjoint_edgeSet_greeneT0_greeneT1,
    greeneX0, greeneX1, disjoint_greeneX0_greeneX1, greeneX0_union_greeneX1,
    not_exists_compatible_cycleMatroid_base⟩

/-- **Jankó–Joó / Greene Counterexample (Abstract Finitary Matroid Form)**: there exists a
finitary matroid `M` on a countably infinite ground set with disjoint bases `B₀, B₁` and a
bipartition `X₀ ∪ X₁ = B₀` for which no disjoint bases `S₀, S₁` satisfy `B₀ ∩ Sᵢ = Xᵢ` for
`i = 0, 1`. -/
theorem greene_base_exchange_fails_finitary_matroid :
    ∃ M : Matroid (Sym2 ℕ),
      M.Finitary ∧ M.E.Countable ∧ M.E.Infinite ∧
        ∃ B₀ B₁ : Set (Sym2 ℕ),
          M.IsBase B₀ ∧ M.IsBase B₁ ∧ Disjoint B₀ B₁ ∧
            ∃ X₀ X₁ : Set (Sym2 ℕ),
              Disjoint X₀ X₁ ∧ X₀ ∪ X₁ = B₀ ∧
                ¬ ∃ S₀ S₁ : Set (Sym2 ℕ),
                  M.IsBase S₀ ∧ M.IsBase S₁ ∧ Disjoint S₀ S₁ ∧
                    B₀ ∩ S₀ = X₀ ∧ B₀ ∩ S₁ = X₁ :=
  ⟨greeneGraph.cycleMatroid, inferInstance,
    by rw [cycleMatroid_ground]; exact greeneGraph_edgeSet_countable,
    by rw [cycleMatroid_ground]; exact greeneGraph_edgeSet_infinite,
    E(greeneT0), E(greeneT1), isBase_greeneT0_cycleMatroid, isBase_greeneT1_cycleMatroid,
    disjoint_edgeSet_greeneT0_greeneT1, greeneX0, greeneX1, disjoint_greeneX0_greeneX1,
    greeneX0_union_greeneX1, not_exists_compatible_cycleMatroid_base⟩

end Impossibility

section GreeneMagnantiErratum

private def greeneErratumX (i : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) : Set (Sym2 ℕ) :=
  {e | (∃ n : ℕ, i.1 = (n : Ordinal.{0}) ∧ e = fEdge (2 * n + 1)) ∨
       (∃ n : ℕ, i.1 = Ordinal.omega0.{0} + (n : Ordinal.{0}) ∧
         (e = fEdge (4 * n) ∨ e = fEdge (4 * n + 2)))}

private theorem greeneErratumX_nat {i : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord} {n : ℕ}
    (hi : i.1 = (n : Ordinal.{0})) :
    greeneErratumX i = {fEdge (2 * n + 1)} := by
  ext e
  simp only [greeneErratumX, hi, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_inj]
  constructor
  · rintro (⟨m, rfl, rfl⟩ | ⟨m, hm, _⟩)
    · rfl
    · exact absurd hm (ne_of_lt ((Ordinal.natCast_lt_omega0 n).trans_le le_self_add))
  · rintro rfl
    exact Or.inl ⟨n, rfl, rfl⟩

private theorem greeneErratumX_omega0_add {i : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    {n : ℕ} (hi : i.1 = Ordinal.omega0.{0} + (n : Ordinal.{0})) :
    greeneErratumX i = {fEdge (4 * n), fEdge (4 * n + 2)} := by
  ext e
  simp only [greeneErratumX, hi, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    add_right_inj, Nat.cast_inj]
  constructor
  · rintro (⟨m, hm, _⟩ | ⟨m, rfl, h⟩)
    · exact absurd hm.symm (ne_of_lt ((Ordinal.natCast_lt_omega0 m).trans_le le_self_add))
    · exact h
  · intro h
    exact Or.inr ⟨n, rfl, h⟩

private theorem greeneErratumX_disj : Pairwise (Disjoint on greeneErratumX) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun e hei hej ↦ hij (Subtype.ext ?_)
  rcases hei with ⟨m, hi, rfl⟩ | ⟨m, hi, rfl | rfl⟩ <;>
    rcases hej with ⟨n, hj, heq⟩ | ⟨n, hj, heq | heq⟩ <;>
    rw [fEdge_inj] at heq <;>
    first | omega | (have hmn : m = n := (by omega); rw [hi, hj, hmn])

private theorem greeneErratumX_eq_empty {i : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    (hi : ¬ i.1 < Ordinal.omega0.{0})
    (hex : ¬ ∃ n : ℕ, i.1 = Ordinal.omega0.{0} + (n : Ordinal.{0})) :
    greeneErratumX i = ∅ := by
  ext e
  simp only [greeneErratumX, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro (⟨n, hn, _⟩ | ⟨n, hn, _⟩)
  · exact hi (hn ▸ Ordinal.natCast_lt_omega0 n)
  · exact hex ⟨n, hn⟩

private theorem greeneErratumX_union_fin_ncard :
    let κ : Cardinal.{0} := Cardinal.aleph 1
    (⋃ i : Set.Iio κ.ord, greeneErratumX i) = E(greeneT0) ∧
    (∀ i : Set.Iio κ.ord, (greeneErratumX i).Finite) ∧
    (∀ i : Set.Iio κ.ord, (greeneErratumX i).ncard = 1 ↔ i.1 < Ordinal.omega0.{0}) := by
  intro κ
  dsimp only [κ]
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.2 zero_lt_one
  have hω_lt : Ordinal.omega0.{0} < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.2 hκ
  have hnat_lt : ∀ n : ℕ, (n : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := fun n ↦
    (Ordinal.natCast_lt_omega0 n).trans hω_lt
  have hom_lt : ∀ n : ℕ,
      Ordinal.omega0.{0} + (n : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := fun n ↦
    Ordinal.isPrincipal_add_ord hκ.le hω_lt (hnat_lt n)
  refine ⟨?_, ?_, ?_⟩
  · ext e
    simp only [Set.mem_iUnion, edgeSet_greeneT0, mem_greeneT0Edges_iff]
    constructor
    · rintro ⟨i, ⟨n, _, rfl⟩ | ⟨n, _, rfl | rfl⟩⟩
      · exact ⟨2 * n + 1, rfl⟩
      · exact ⟨4 * n, rfl⟩
      · exact ⟨4 * n + 2, rfl⟩
    · rintro ⟨k, rfl⟩
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · refine ⟨⟨Ordinal.omega0.{0} + ((m / 2 : ℕ) : Ordinal.{0}), hom_lt (m / 2)⟩,
          Or.inr ⟨m / 2, rfl, ?_⟩⟩
        rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
        · exact Or.inl (by congr 1; omega)
        · exact Or.inr (by congr 1; omega)
      · exact ⟨⟨(m : Ordinal.{0}), hnat_lt m⟩, Or.inl ⟨m, rfl, rfl⟩⟩
  · intro i
    by_cases hi : i.1 < Ordinal.omega0.{0}
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hi
      rw [greeneErratumX_nat hn]; exact Set.finite_singleton _
    · by_cases hex : ∃ n : ℕ, i.1 = Ordinal.omega0.{0} + (n : Ordinal.{0})
      · obtain ⟨n, hn⟩ := hex
        rw [greeneErratumX_omega0_add hn]; exact (Set.finite_singleton _).insert _
      · rw [greeneErratumX_eq_empty hi hex]; exact Set.finite_empty
  · intro i
    by_cases hi : i.1 < Ordinal.omega0.{0}
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hi
      rw [greeneErratumX_nat hn, Set.ncard_singleton]
      exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
    · refine ⟨fun h1 ↦ (hi ?_).elim, fun hlt ↦ (hi hlt).elim⟩
      by_cases hex : ∃ n : ℕ, i.1 = Ordinal.omega0.{0} + (n : Ordinal.{0})
      · obtain ⟨n, hn⟩ := hex
        have hne : fEdge (4 * n) ≠ fEdge (4 * n + 2) := by rw [ne_eq, fEdge_inj]; omega
        rw [greeneErratumX_omega0_add hn, Set.ncard_pair hne] at h1; omega
      · rw [greeneErratumX_eq_empty hi hex, Set.ncard_empty] at h1; omega

private theorem greeneErratumX_tail_eq_greeneX0
    {Y : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord → Set (Sym2 ℕ)}
    {σ : Equiv.Perm (Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord)}
    (hY_disj : Pairwise (Disjoint on Y))
    (hY_union : (⋃ i, Y i) = E(greeneT1))
    (h1 : ∀ i, greeneGraph.cycleMatroid.IsBase ((E(greeneT0) \ greeneErratumX i) ∪ Y i))
    (h2 : ∀ i, greeneGraph.cycleMatroid.IsBase
      ((E(greeneT0) \ ⋃ j ≥ i, greeneErratumX (σ j)) ∪ ⋃ j ≥ i, Y j))
    (hω_lt : Ordinal.omega0.{0} < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    (⋃ j ≥ (⟨Ordinal.omega0.{0}, hω_lt⟩ : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord),
      greeneErratumX (σ j)) = greeneX0 := by
  obtain ⟨hX_union, _, hX_ncard1⟩ := greeneErratumX_union_fin_ncard
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.2 zero_lt_one
  have hom_lt : ∀ n : ℕ,
      Ordinal.omega0.{0} + (n : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := fun n ↦
    Ordinal.isPrincipal_add_ord hκ.le hω_lt ((Ordinal.natCast_lt_omega0 n).trans hω_lt)
  have hκ_lim : Order.IsSuccLimit (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    Cardinal.isSuccLimit_ord hκ.le
  have hdisjB : Disjoint E(greeneT0) E(greeneT1) := disjoint_edgeSet_greeneT0_greeneT1
  have hX_sub : ∀ i, greeneErratumX i ⊆ E(greeneT0) := fun i ↦
    hX_union ▸ Set.subset_iUnion greeneErratumX i
  have hY_sub : ∀ i, Y i ⊆ E(greeneT1) := fun i ↦ hY_union ▸ Set.subset_iUnion Y i
  have hYX_ncard : ∀ i, (Y i).ncard = (greeneErratumX i).ncard := fun i ↦ by
    have hdisjY : Disjoint E(greeneT0) (Y i) := disjoint_of_subset_right (hY_sub i) hdisjB
    have hs1 : E(greeneT0) \ ((E(greeneT0) \ greeneErratumX i) ∪ Y i) = greeneErratumX i := by
      ext e; simp only [Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨hB, hn⟩ ↦ by_contra fun hX ↦ hn (Or.inl ⟨hB, hX⟩),
        fun hX ↦ ⟨hX_sub i hX,
          fun h ↦ h.elim (fun h' ↦ h'.2 hX) (Set.disjoint_left.mp hdisjY (hX_sub i hX))⟩⟩
    have hs2 : ((E(greeneT0) \ greeneErratumX i) ∪ Y i) \ E(greeneT0) = Y i := by
      ext e; simp only [Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨h, hn⟩ ↦ h.elim (fun h' ↦ (hn h'.1).elim) id,
        fun hY ↦ ⟨Or.inr hY, Set.disjoint_right.mp hdisjY hY⟩⟩
    have hcomm := (h1 i).ncard_sdiff_comm isBase_greeneT0_cycleMatroid
    rwa [hs2, hs1] at hcomm
  have hXσ_ncard : ∀ i, (greeneErratumX (σ i)).ncard = (Y i).ncard := fun i ↦ by
    let i' : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord :=
      ⟨Order.succ i.1, hκ_lim.succ_lt i.2⟩
    have hge_iff : ∀ j : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord,
        j ≥ i ↔ j = i ∨ j ≥ i' := fun j ↦ by
      change i.1 ≤ j.1 ↔ j = i ∨ Order.succ i.1 ≤ j.1
      rw [Order.succ_le_iff]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun heq ↦ Subtype.ext heq.symm) id,
        fun h ↦ h.elim (fun heq ↦ by rw [heq]) le_of_lt⟩
    let T := fun k : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord ↦
      (E(greeneT0) \ ⋃ j ≥ k, greeneErratumX (σ j)) ∪ ⋃ j ≥ k, Y j
    have hTsdiff1 : T i' \ T i = greeneErratumX (σ i) := by
      ext e
      simp only [T, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, hge_iff]
      constructor
      · rintro ⟨⟨heB₀, hnotX'⟩ | ⟨j, hji', heY⟩, hnotTi⟩
        · by_contra hnotXi
          refine hnotTi (Or.inl ⟨heB₀, ?_⟩)
          rintro ⟨j, rfl | hji', heXj⟩
          · exact hnotXi heXj
          · exact hnotX' ⟨j, hji', heXj⟩
        · exact (hnotTi (Or.inr ⟨j, Or.inr hji', heY⟩)).elim
      · intro heXi
        have heB₀ : e ∈ E(greeneT0) := hX_sub (σ i) heXi
        have hnotB₁ : e ∉ E(greeneT1) := Set.disjoint_left.mp hdisjB heB₀
        refine ⟨Or.inl ⟨heB₀, ?_⟩, ?_⟩
        · rintro ⟨j, hji', heXj⟩
          have hij : i ≠ j := fun h ↦ not_lt_of_ge hji' (h ▸ Order.lt_succ i.1)
          exact Set.disjoint_left.mp (greeneErratumX_disj fun h ↦ hij (σ.injective h)) heXi heXj
        · rintro (⟨_, hnotX⟩ | ⟨j, _, heYj⟩)
          · exact hnotX ⟨i, Or.inl rfl, heXi⟩
          · exact hnotB₁ (hY_sub j heYj)
    have hTsdiff2 : T i \ T i' = Y i := by
      ext e
      simp only [T, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, hge_iff]
      constructor
      · rintro ⟨⟨heB₀, hnotX⟩ | ⟨j, rfl | hji', heYj⟩, hnotTi'⟩
        · exact (hnotTi' (Or.inl ⟨heB₀, fun ⟨j, hji', heXj⟩ ↦
            hnotX ⟨j, Or.inr hji', heXj⟩⟩)).elim
        · exact heYj
        · exact (hnotTi' (Or.inr ⟨j, hji', heYj⟩)).elim
      · intro heYi
        have heB₁ : e ∈ E(greeneT1) := hY_sub i heYi
        have hnotB₀ : e ∉ E(greeneT0) := Set.disjoint_right.mp hdisjB heB₁
        refine ⟨Or.inr ⟨i, Or.inl rfl, heYi⟩, ?_⟩
        rintro (⟨heB₀, _⟩ | ⟨j, hji', heYj⟩)
        · exact hnotB₀ heB₀
        · have hne : i ≠ j := fun h ↦ not_lt_of_ge hji' (h ▸ Order.lt_succ i.1)
          exact Set.disjoint_left.mp (hY_disj hne) heYi heYj
    have hcomm := (h2 i').ncard_sdiff_comm (h2 i)
    rwa [hTsdiff1, hTsdiff2] at hcomm
  let w : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord := ⟨Ordinal.omega0.{0}, hω_lt⟩
  have hσ_ge_w : ∀ j : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord, σ j ≥ w ↔ j ≥ w := fun j ↦ by
    change Ordinal.omega0.{0} ≤ (σ j).1 ↔ Ordinal.omega0.{0} ≤ j.1
    rw [← not_lt, ← not_lt, ← hX_ncard1 (σ j), ← hX_ncard1 j, hXσ_ncard, hYX_ncard]
  ext e
  simp only [Set.mem_iUnion, mem_greeneX0_iff]
  constructor
  · rintro ⟨j, hjw, he⟩
    have hσw : Ordinal.omega0.{0} ≤ (σ j).1 := (hσ_ge_w j).2 hjw
    rcases he with ⟨n, hn, _⟩ | ⟨n, _, rfl | rfl⟩
    · exact absurd (hn ▸ hσw) (not_le_of_gt (Ordinal.natCast_lt_omega0 n))
    · exact ⟨2 * n, by congr 1; omega⟩
    · exact ⟨2 * n + 1, by congr 1; omega⟩
  · rintro ⟨m, rfl⟩
    let k : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord :=
      ⟨Ordinal.omega0.{0} + ((m / 2 : ℕ) : Ordinal.{0}), hom_lt (m / 2)⟩
    have hkw : k ≥ w :=
      (le_self_add : Ordinal.omega0.{0} ≤ Ordinal.omega0.{0} + ((m / 2 : ℕ) : Ordinal.{0}))
    refine ⟨σ.symm k, (hσ_ge_w (σ.symm k)).1 (by simpa using hkw), ?_⟩
    rw [σ.apply_symm_apply]
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · exact Or.inr ⟨_, rfl, Or.inl (by congr 1; omega)⟩
    · exact Or.inr ⟨_, rfl, Or.inr (by congr 1; omega)⟩

private theorem false_of_greeneX1_union_isBase {Yω : Set (Sym2 ℕ)}
    (hYω_sub : Yω ⊆ E(greeneT1))
    (hBaseω : greeneGraph.cycleMatroid.IsBase (greeneX1 ∪ Yω))
    (hnot_both : ∀ n : ℕ, ¬ (eEdge n ∈ Yω ∧ hEdge n ∈ Yω)) : False := by
  have ⟨hS1_subE, hS1_tree⟩ := connected_greeneGraph.cycleMatroid_isBase_iff.mp hBaseω
  let S₁ : Graph ℕ (Sym2 ℕ) := greeneGraph.restrict (greeneX1 ∪ Yω)
  have hES1 : E(S₁) = greeneX1 ∪ Yω := by
    rw [edgeSet_restrict, Set.inter_eq_right.mpr hS1_subE]
  have hf0_not : ∀ k : ℕ, fEdge (2 * k) ∉ E(S₁) := by
    intro k hmem
    rw [hES1] at hmem
    rcases hmem with ⟨m, hm⟩ | hY
    · rw [fEdge_inj] at hm; omega
    · exact Set.disjoint_left.mp disjoint_edgeSet_greeneT0_greeneT1
        (by rw [edgeSet_greeneT0, mem_greeneT0Edges_iff]; exact ⟨2 * k, rfl⟩) (hYω_sub hY)
  have hh_mem_iff : ∀ k : ℕ, hEdge k ∈ E(S₁) ↔ hEdge k ∈ Yω := by
    intro k; rw [hES1, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨m, hm⟩ ↦ (fEdge_ne_hEdge _ _ hm.symm).elim) id, Or.inr⟩
  have he_mem_iff : ∀ k : ℕ, eEdge k ∈ E(S₁) ↔ eEdge k ∈ Yω := by
    intro k; rw [hES1, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨m, hm⟩ ↦ (fEdge_ne_eEdge _ _ hm.symm).elim) id, Or.inr⟩
  have hstrong : ∀ n : ℕ, ∀ i ≤ n, hEdge i ∈ Yω ∧ eEdge i ∉ Yω := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      have hh0 : hEdge 0 ∈ Yω := by
        obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS1_tree (U := {0}) (x := 0) (y := 1) rfl (by simp)
        rw [Set.mem_singleton_iff] at hu hv; subst hu
        have heE : e ∈ E(greeneGraph) := hlink.edge_mem
        rw [mem_edgeSet_greeneGraph_iff] at heE
        rw [greeneGraph_isLink_iff] at hlink
        rcases heE with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [fEdge_def, Sym2.eq_iff] at hlink
          rcases hlink.1 with ⟨hk, -⟩ | ⟨hk, -⟩
          · subst hk; exact (hf0_not 0 heS1).elim
          · omega
        · rw [eEdge_def, Sym2.eq_iff] at hlink; omega
        · rw [hEdge_def, Sym2.eq_iff] at hlink
          have hk0 : k = 0 := by rcases hlink.1 with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
          subst hk0; exact (hh_mem_iff 0).mp heS1
      exact ⟨hh0, fun he0 ↦ hnot_both 0 ⟨he0, hh0⟩⟩
    | succ n ih =>
      have hh_succ : hEdge (n + 1) ∈ Yω := by
        obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
          exists_isLink_of_isSpanningTree_cut hS1_tree
            (U := cutV n) (x := 2 * n + 2) (y := 2 * n + 5) (by simp [cutV]) (by simp [cutV])
        rcases greeneGraph_isLink_cutV hlink hu hv with ⟨k, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
        · exact (hf0_not k heS1).elim
        · exact ((ih k hk).2 ((he_mem_iff k).mp heS1)).elim
        · exact (hh_mem_iff (n + 1)).mp heS1
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact ⟨hh_succ, fun he_succ ↦ hnot_both (n + 1) ⟨he_succ, hh_succ⟩⟩
      · exact ih i (Nat.lt_succ_iff.mp hlt)
  let R : Set ℕ := {m | m % 4 = 0 ∨ m % 4 = 3}
  obtain ⟨e, heS1, u, hu, v, hv, hlink⟩ :=
    exists_isLink_of_isSpanningTree_cut hS1_tree
      (U := R) (x := 0) (y := 1) (Or.inl rfl) (by simp [R])
  have heE : e ∈ E(greeneGraph) := hlink.edge_mem
  rw [mem_edgeSet_greeneGraph_iff] at heE
  rw [greeneGraph_isLink_iff] at hlink
  rcases heE with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact hf0_not j heS1
    · rw [fEdge_def, Sym2.eq_iff] at hlink
      simp only [R, Set.mem_ofPred_eq] at hu hv
      rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · exact (hstrong k k le_rfl).2 ((he_mem_iff k).mp heS1)
  · rw [hEdge_def, Sym2.eq_iff] at hlink
    simp only [R, Set.mem_ofPred_eq] at hu hv
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem not_greeneErratumX_exchange :
    let κ : Cardinal.{0} := Cardinal.aleph 1
    ¬ ∃ (Y : Set.Iio κ.ord → Set (Sym2 ℕ)) (σ : Equiv.Perm (Set.Iio κ.ord)),
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = E(greeneT1) ∧
      (∀ i, greeneGraph.cycleMatroid.IsBase ((E(greeneT0) \ greeneErratumX i) ∪ Y i)) ∧
      (∀ i, greeneGraph.cycleMatroid.IsBase
        ((E(greeneT0) \ ⋃ j ≥ i, greeneErratumX (σ j)) ∪ ⋃ j ≥ i, Y j)) := by
  intro κ
  rintro ⟨Y, σ, hY_disj, hY_union, h1, h2⟩
  have hκ : Cardinal.aleph0.{0} < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.2 zero_lt_one
  have hω_lt : Ordinal.omega0.{0} < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.2 hκ
  have hnat_lt : ∀ n : ℕ, (n : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := fun n ↦
    (Ordinal.natCast_lt_omega0 n).trans hω_lt
  have hY_sub : ∀ i, Y i ⊆ E(greeneT1) := fun i ↦ hY_union ▸ Set.subset_iUnion Y i
  let w : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord := ⟨Ordinal.omega0.{0}, hω_lt⟩
  have hXω_eq := greeneErratumX_tail_eq_greeneX0 hY_disj hY_union h1 h2 hω_lt
  have hB0_sdiff_X0 : E(greeneT0) \ greeneX0 = greeneX1 := by
    ext e
    have hunion := Set.ext_iff.mp greeneX0_union_greeneX1 e
    simp only [Set.mem_sdiff, Set.mem_union] at hunion ⊢
    have hdisjX := Set.disjoint_left.mp disjoint_greeneX0_greeneX1
    exact ⟨fun ⟨heB, hnot0⟩ ↦ (hunion.mpr heB).resolve_left hnot0,
      fun he1 ↦ ⟨hunion.mp (Or.inr he1), fun he0 ↦ hdisjX he0 he1⟩⟩
  let Yω : Set (Sym2 ℕ) := ⋃ j ≥ w, Y j
  have hBaseω : greeneGraph.cycleMatroid.IsBase (greeneX1 ∪ Yω) := by
    have hw2 := h2 w
    rwa [hXω_eq, hB0_sdiff_X0] at hw2
  refine false_of_greeneX1_union_isBase (Set.iUnion₂_subset fun j _ ↦ hY_sub j) hBaseω fun n ↦ ?_
  rintro ⟨hen, hhn⟩
  let i_n : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord := ⟨(n : Ordinal.{0}), hnat_lt n⟩
  have hBase_n : greeneGraph.cycleMatroid.IsBase
      ((E(greeneT0) \ {fEdge (2 * n + 1)}) ∪ Y i_n) := by
    have h1n := h1 i_n
    rwa [greeneErratumX_nat rfl] at h1n
  obtain ⟨hTn_subE, hTn_tree⟩ := connected_greeneGraph.cycleMatroid_isBase_iff.mp hBase_n
  obtain ⟨e, heTn, u, hu, v, hv, hlink⟩ :=
    exists_isLink_of_isSpanningTree_cut hTn_tree
      (U := {m : ℕ | m ≤ 2 * n + 1}) (x := 0) (y := 2 * n + 2) (by simp) (by simp)
  rw [edgeSet_restrict, Set.inter_eq_right.mpr hTn_subE] at heTn
  simp only [Set.mem_ofPred_eq, not_le] at hu hv
  have hdisj_in : Disjoint (Y i_n) Yω := by
    refine Set.disjoint_left.mpr fun x hxin hxω ↦ ?_
    obtain ⟨j, hjw, hxj⟩ := Set.mem_iUnion₂.mp hxω
    have hne : i_n ≠ j := fun h ↦
      not_lt_of_ge hjw (h ▸ Ordinal.natCast_lt_omega0 n)
    exact Set.disjoint_left.mp (hY_disj hne) hxin hxj
  rcases heTn with ⟨heB₀, hnef⟩ | heYin
  · rw [edgeSet_greeneT0, mem_greeneT0Edges_iff] at heB₀
    obtain ⟨k, rfl⟩ := heB₀
    rw [greeneGraph_isLink_iff, fEdge_def, Sym2.eq_iff] at hlink
    rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnef (Set.mem_singleton_iff.mpr (by congr 1; omega))
    · omega
  · have heB₁ := hY_sub i_n heYin
    rw [edgeSet_greeneT1, mem_greeneT1Edges_iff] at heB₁
    rw [greeneGraph_isLink_iff] at hlink
    rcases heB₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [eEdge_def, Sym2.eq_iff] at hlink
      have hk : k = n := by rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      subst hk; exact Set.disjoint_left.mp hdisj_in heYin hen
    · rw [hEdge_def, Sym2.eq_iff] at hlink
      have hk : k = n := by rcases hlink.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      subst hk; exact Set.disjoint_left.mp hdisj_in heYin hhn

/-- For `κ = ℵ₁`, there exists a finitary matroid `M` with disjoint bases `B₀, B₁` of cardinality
`#B₀ = κ` and a partition `B₀ = ⋃ i < κ, X i` into nonempty finite pieces admitting no partition
`B₁ = ⋃ i < κ, Y i` and permutation `σ` of `Set.Iio κ.ord` for which both the unpermuted
single-piece sets `(B₀ \ X i) ∪ Y i` and the permuted tail sets
`(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j` are bases for all `i`. -/
theorem not_greeneMagnanti_unpermuted_single :
    let κ : Cardinal.{0} := Cardinal.aleph 1
    ∃ (M : Matroid (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)))
      (B₀ B₁ : Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)))
      (X : Set.Iio κ.ord → Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2))),
      M.Finitary ∧ M.IsBase B₀ ∧ M.IsBase B₁ ∧ Disjoint B₀ B₁ ∧ #B₀ = κ ∧
      Pairwise (Disjoint on X) ∧ (⋃ i, X i) = B₀ ∧
      (∀ i, (X i).Nonempty) ∧ (∀ i, (X i).Finite) ∧
      ¬ ∃ (Y : Set.Iio κ.ord → Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)))
          (σ : Equiv.Perm (Set.Iio κ.ord)),
        Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
        (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
        (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j)) := by
  classical
  intro κ
  dsimp only [κ]
  let o := (Cardinal.aleph 1 : Cardinal.{0}).ord
  obtain ⟨hX_union, hX_fin, _⟩ := greeneErratumX_union_fin_ncard
  let N : Matroid (o.ToType × Fin 2) := Matroid.sum' fun x ↦
    if greeneErratumX (Ordinal.ToType.mk.symm x) = ∅ then Matroid.unif 1 2 else emptyOn (Fin 2)
  let M : Matroid (Sym2 ℕ ⊕ (o.ToType × Fin 2)) := greeneGraph.cycleMatroid.sum N
  let A₀ : Set (o.ToType × Fin 2) :=
    {p | greeneErratumX (Ordinal.ToType.mk.symm p.1) = ∅ ∧ p.2 = 0}
  let A₁ : Set (o.ToType × Fin 2) :=
    {p | greeneErratumX (Ordinal.ToType.mk.symm p.1) = ∅ ∧ p.2 = 1}
  let B₀ : Set (Sym2 ℕ ⊕ (o.ToType × Fin 2)) := (Sum.inl '' E(greeneT0)) ∪ (Sum.inr '' A₀)
  let B₁ : Set (Sym2 ℕ ⊕ (o.ToType × Fin 2)) := (Sum.inl '' E(greeneT1)) ∪ (Sum.inr '' A₁)
  let X : Set.Iio o → Set (Sym2 ℕ ⊕ (o.ToType × Fin 2)) := fun i ↦
    if greeneErratumX i = ∅ then {Sum.inr (Ordinal.ToType.mk i, 0)} else Sum.inl '' greeneErratumX i
  have hNF : N.Finitary := Matroid.Finitary.sum' fun _ ↦ by split_ifs <;> infer_instance
  have hMF : M.Finitary := ⟨fun I hI ↦ by
    rw [Matroid.sum_indep_iff]
    exact ⟨indep_of_forall_finite_subset_indep _ fun J hJ hJf ↦
        (Set.preimage_image_eq J Sum.inl_injective) ▸
          ((Matroid.sum_indep_iff _ _).mp
            (hI (.inl '' J) (Set.image_subset_iff.mpr hJ) (hJf.image _))).1,
      indep_of_forall_finite_subset_indep _ fun J hJ hJf ↦
        (Set.preimage_image_eq J Sum.inr_injective) ▸
          ((Matroid.sum_indep_iff _ _).mp
            (hI (.inr '' J) (Set.image_subset_iff.mpr hJ) (hJf.image _))).2⟩⟩
  have hNBase : ∀ b : Fin 2,
      N.IsBase {p : o.ToType × Fin 2 | greeneErratumX (Ordinal.ToType.mk.symm p.1) = ∅ ∧ p.2 = b} :=
    fun b ↦ Matroid.sum'_isBase_iff.mpr fun x ↦ by
      split_ifs with hx
      · have hpre : Prod.mk x ⁻¹'
            {p : o.ToType × Fin 2 | greeneErratumX (Ordinal.ToType.mk.symm p.1) = ∅ ∧ p.2 = b} =
            {b} := by ext c; simp [hx]
        rw [hpre, Matroid.unif_isBase_iff (by omega)]; exact Set.encard_singleton b
      · have hpre : Prod.mk x ⁻¹'
            {p : o.ToType × Fin 2 | greeneErratumX (Ordinal.ToType.mk.symm p.1) = ∅ ∧ p.2 = b} =
            ∅ := by ext c; simp [hx]
        rw [hpre, emptyOn_isBase_iff]
  have hB₀_inl : Sum.inl ⁻¹' B₀ = E(greeneT0) := by ext e; simp [B₀]
  have hB₁_inl : Sum.inl ⁻¹' B₁ = E(greeneT1) := by ext e; simp [B₁]
  have hB₀_inr : Sum.inr ⁻¹' B₀ = A₀ := by ext p; simp [B₀]
  have hB₁_inr : Sum.inr ⁻¹' B₁ = A₁ := by ext p; simp [B₁]
  have hB₀ : M.IsBase B₀ := Matroid.sum_isBase_iff.mpr
    ⟨hB₀_inl ▸ isBase_greeneT0_cycleMatroid, hB₀_inr ▸ hNBase 0⟩
  have hB₁ : M.IsBase B₁ := Matroid.sum_isBase_iff.mpr
    ⟨hB₁_inl ▸ isBase_greeneT1_cycleMatroid, hB₁_inr ▸ hNBase 1⟩
  have hdisjB : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun z hz0 hz1 ↦ by
    rcases hz0 with ⟨e, he0, rfl⟩ | ⟨p, hp0, rfl⟩
    · rcases hz1 with ⟨e', he1, hinj⟩ | ⟨p, _, hinj⟩
      · cases hinj; exact Set.disjoint_left.mp disjoint_edgeSet_greeneT0_greeneT1 he0 he1
      · cases hinj
    · rcases hz1 with ⟨e', _, hinj⟩ | ⟨p', hp1, hinj⟩
      · cases hinj
      · cases hinj; exact absurd (hp0.2.symm.trans hp1.2) (by decide)
  have hX_disj : Pairwise (Disjoint on X) := fun i j hij ↦ by
    change Disjoint (X i) (X j)
    dsimp only [X]; split_ifs with hi hj
    · exact Set.disjoint_singleton.mpr fun h ↦
        hij (Ordinal.ToType.mk.injective (Prod.mk.inj (Sum.inr.inj h)).1)
    · exact Set.disjoint_singleton_left.mpr fun ⟨_, _, h⟩ ↦ nomatch h
    · exact Set.disjoint_singleton_right.mpr fun ⟨_, _, h⟩ ↦ nomatch h
    · exact Set.disjoint_image_of_injective Sum.inl_injective (greeneErratumX_disj hij)
  have hX_U : (⋃ i, X i) = B₀ := by
    ext z; simp only [Set.mem_iUnion, B₀, Set.mem_union, Set.mem_image]
    cases z with
    | inl e =>
      simp only [Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      rw [← hX_union, Set.mem_iUnion]
      refine ⟨fun ⟨i, hz⟩ ↦ ?_, fun ⟨i, he⟩ ↦ ⟨i, ?_⟩⟩
      · dsimp only [X] at hz; split_ifs at hz with hi
        · cases Set.mem_singleton_iff.mp hz
        · rcases hz with ⟨e', he', hinj⟩; cases hinj; exact ⟨i, he'⟩
      · have hi : greeneErratumX i ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨e, he⟩
        simp [X, hi, he]
    | inr p =>
      simp only [reduceCtorEq, and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or,
        A₀, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, hz⟩ ↦ ?_, fun ⟨hp0, hp2⟩ ↦ ⟨Ordinal.ToType.mk.symm p.1, ?_⟩⟩
      · dsimp only [X] at hz; split_ifs at hz with hi
        · rcases Prod.mk.inj (Sum.inr.inj (Set.mem_singleton_iff.mp hz)) with ⟨hp1, hp2⟩
          exact ⟨by rw [hp1]; simpa using hi, hp2⟩
        · rcases hz with ⟨_, _, h⟩; cases h
      · rcases p with ⟨x, b⟩; dsimp only at hp0 hp2; subst hp2; simp [X, hp0]
  have hX_ne : ∀ i, (X i).Nonempty := fun i ↦ by
    dsimp only [X]; split_ifs with hi
    · exact Set.singleton_nonempty _
    · exact (Set.nonempty_iff_ne_empty.mpr hi).image _
  have hX_fin' : ∀ i, (X i).Finite := fun i ↦ by
    dsimp only [X]; split_ifs with hi
    · exact Set.finite_singleton _
    · exact (hX_fin i).image _
  have hcardB₀ : #B₀ = Cardinal.aleph 1 := by
    have hκ_inf : Cardinal.aleph0.{0} ≤ Cardinal.aleph 1 :=
      (Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.2 (zero_lt_one : (0 : Ordinal.{0}) < 1)).le
    refine le_antisymm ?_ ?_
    · refine (Cardinal.mk_subtype_le (· ∈ B₀)).trans ?_
      rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_ord_toType, Cardinal.mk_fintype (Fin 2)]
      simp only [Fintype.card_fin, Cardinal.lift_id]
      exact Cardinal.add_le_of_le hκ_inf (Cardinal.mk_le_aleph0.trans hκ_inf)
        (Cardinal.mul_le_of_le hκ_inf le_rfl
          ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hκ_inf))
    · let g : o.ToType → B₀ := fun x ↦
        ⟨(hX_ne (Ordinal.ToType.mk.symm x)).some,
          hX_U ▸ Set.mem_iUnion.mpr ⟨_, (hX_ne (Ordinal.ToType.mk.symm x)).some_mem⟩⟩
      have hg : Function.Injective g := fun x y hxy ↦ by
        have hx := (hX_ne (Ordinal.ToType.mk.symm x)).some_mem
        have hy : (g x).1 ∈ X (Ordinal.ToType.mk.symm y) :=
          congrArg Subtype.val hxy ▸ (hX_ne (Ordinal.ToType.mk.symm y)).some_mem
        exact Ordinal.ToType.mk.symm.injective
          (by_contra fun hne ↦ Set.disjoint_left.mp (hX_disj hne) hx hy)
      simpa [o, Cardinal.mk_ord_toType] using Cardinal.mk_le_of_injective hg
  have hX_inl : ∀ i, Sum.inl ⁻¹' X i = greeneErratumX i := fun i ↦ by
    dsimp only [X]; split_ifs with hi
    · ext e; simp [hi]
    · exact Set.preimage_image_eq _ Sum.inl_injective
  refine ⟨M, B₀, B₁, X, hMF, hB₀, hB₁, hdisjB, hcardB₀, hX_disj, hX_U, hX_ne, hX_fin', ?_⟩
  rintro ⟨Y, σ, hY_disj, hY_U, h1, h2⟩
  refine not_greeneErratumX_exchange ⟨fun i ↦ Sum.inl ⁻¹' Y i, σ,
    fun i j hij ↦ (hY_disj hij).preimage _,
    by rw [← Set.preimage_iUnion, hY_U, hB₁_inl], fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := (Matroid.sum_isBase_iff.mp (h1 i)).1
    rwa [Set.preimage_union, Set.preimage_sdiff, hB₀_inl, hX_inl] at h
  · have h := (Matroid.sum_isBase_iff.mp (h2 i)).1
    rw [Set.preimage_union, Set.preimage_sdiff, hB₀_inl, Set.preimage_iUnion₂,
      Set.preimage_iUnion₂] at h
    simpa only [hX_inl] using h

/-- **Sharpness of `κ ≤ ℵ₀` for Identity Permutation**: for `κ = ℵ₁`, there exists a finitary
matroid `M` with disjoint bases `B₀, B₁` of cardinality `#B₀ = κ` and a partition
`B₀ = ⋃ i < κ, X i` into nonempty finite pieces for which sequential partition base exchange cannot
hold with `σ = Equiv.refl _`. -/
theorem not_greeneMagnanti_id_aleph1 :
    let κ : Cardinal.{0} := Cardinal.aleph 1
    ∃ (M : Matroid (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)))
      (B₀ B₁ : Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)))
      (X : Set.Iio κ.ord → Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2))),
      M.Finitary ∧ M.IsBase B₀ ∧ M.IsBase B₁ ∧ Disjoint B₀ B₁ ∧ #B₀ = κ ∧
      Pairwise (Disjoint on X) ∧ (⋃ i, X i) = B₀ ∧
      (∀ i, (X i).Nonempty) ∧ (∀ i, (X i).Finite) ∧
      ¬ ∃ Y : Set.Iio κ.ord → Set (Sym2 ℕ ⊕ (κ.ord.ToType × Fin 2)),
        Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
        (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
        (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X j) ∪ ⋃ j ≥ i, Y j)) := by
  obtain ⟨M, B₀, B₁, X, hF, hB0, hB1, hdB, hc, hdX, hUX, hne, hfin, hnot⟩ :=
    not_greeneMagnanti_unpermuted_single
  exact ⟨M, B₀, B₁, X, hF, hB0, hB1, hdB, hc, hdX, hUX, hne, hfin,
    fun ⟨Y, hYd, hYu, h1, h2⟩ ↦ hnot ⟨Y, Equiv.refl _, hYd, hYu, h1, h2⟩⟩

end GreeneMagnantiErratum

end Papers.arxiv_2204_09326
